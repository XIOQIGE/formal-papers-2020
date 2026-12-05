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

public import PaperLib.Analysis.ODE.NavierBVP

/-!
# Fourth-Order Nonlinear Navier Integro-Differential Equations: Definitions and Operators

Core definitions, domain predicates, solution spaces, integral and differential operators,
continuous and discrete Picard iterations, and concrete example data for the fourth-order
nonlinear integro-differential boundary value problem (`arXiv:2012.11351v1`,
`Paper2toArchive.tex`).

## Main declarations

* **Kernel norm**: `Papers.arxiv_2012_11351.kernelL1Sup`,
  `Papers.arxiv_2012_11351.continuousOn_kernelL1Norm`,
  `Papers.arxiv_2012_11351.bddAbove_kernelL1Norm`, `Papers.arxiv_2012_11351.kernelL1Sup_nonneg`,
  `Papers.arxiv_2012_11351.integral_abs_kernel_le_kernelL1Sup`,
  `Papers.arxiv_2012_11351.exists_integral_abs_kernel_eq_kernelL1Sup`,
  `Papers.arxiv_2012_11351.kernelL1Sup_eq_zero_iff`,
  `Papers.arxiv_2012_11351.abs_integral_kernel_mul_le`,
  `Papers.arxiv_2012_11351.abs_integral_kernel_mul_navierGreenOp_lt`.
* **Solution domains and BVP predicate**: `Papers.arxiv_2012_11351.navierIDEDom`,
  `Papers.arxiv_2012_11351.navierIDEPosDom`,
  `Papers.arxiv_2012_11351.navierIDEPosDom_subset_navierIDEDom`,
  `Papers.arxiv_2012_11351.zero_mem_navierIDEDom`,
  `Papers.arxiv_2012_11351.zero_mem_navierIDEPosDom`,
  `Papers.arxiv_2012_11351.IsFourthOrderNavierIDESol`,
  `Papers.arxiv_2012_11351.isFourthOrderNavierIDESol_iff_Icc`.
* **Clamping and fixed-point operators**: `Papers.arxiv_2012_11351.clampUnit`,
  `Papers.arxiv_2012_11351.extendUnit`, `Papers.arxiv_2012_11351.navierIDERawOp`,
  `Papers.arxiv_2012_11351.continuousOn_navierGreenOp`,
  `Papers.arxiv_2012_11351.continuousOn_navierGreenDerivOp`,
  `Papers.arxiv_2012_11351.continuousOn_kernel_integral_navierGreenOp`,
  `Papers.arxiv_2012_11351.navierGreenOp_mem_navierIDEDom`,
  `Papers.arxiv_2012_11351.navierGreenOp_mem_navierIDEPosDom`,
  `Papers.arxiv_2012_11351.continuousOn_navierIDERawOp_of_dom`,
  `Papers.arxiv_2012_11351.continuousOn_navierIDERawOp_of_posDom`,
  `Papers.arxiv_2012_11351.continuousOn_navierIDERawOp_global`,
  `Papers.arxiv_2012_11351.navierIDEOp`, `Papers.arxiv_2012_11351.navierIDEBallOp`,
  `Papers.arxiv_2012_11351.navierPosCone`, `Papers.arxiv_2012_11351.isClosed_navierPosCone`,
  `Papers.arxiv_2012_11351.isComplete_navierPosCone`, `Papers.arxiv_2012_11351.navierIDEConeOp`.
* **Continuous and discrete iterations**: `Papers.arxiv_2012_11351.contIterPhi`,
  `Papers.arxiv_2012_11351.contIterU`, `Papers.arxiv_2012_11351.contIterV`,
  `Papers.arxiv_2012_11351.contIterZ`, `Papers.arxiv_2012_11351.contIterRadius`,
  `Papers.arxiv_2012_11351.contIterRadius_nonneg`,
  `Papers.arxiv_2012_11351.abs_contIterPhi_one_sub_zero_le`,
  `Papers.arxiv_2012_11351.contIterFactor`, `Papers.arxiv_2012_11351.gridNode`,
  `Papers.arxiv_2012_11351.trapWeight`,
  `Papers.arxiv_2012_11351.sum_trapWeight_eq_compositeTrapezoidal`,
  `Papers.arxiv_2012_11351.discIterPhi`, `Papers.arxiv_2012_11351.discIterU`,
  `Papers.arxiv_2012_11351.discIterV`, `Papers.arxiv_2012_11351.discIterZ`,
  `Papers.arxiv_2012_11351.discIterU_eq_compositeTrapezoidal`,
  `Papers.arxiv_2012_11351.discIterV_eq_compositeTrapezoidal`,
  `Papers.arxiv_2012_11351.discIterZ_eq_compositeTrapezoidal`.
* **Concrete examples**: `Papers.arxiv_2012_11351.ex1K`, `Papers.arxiv_2012_11351.ex1F`,
  `Papers.arxiv_2012_11351.ex2K`, `Papers.arxiv_2012_11351.ex2F`.

## Source correspondence

`Paper2toArchive.tex`:
* Problem Eq. (3): `Papers.arxiv_2012_11351.IsFourthOrderNavierIDESol`.
* Operator $A$ (Eq. (4)–Eq. (5)): `Papers.arxiv_2012_11351.navierIDERawOp`,
  `Papers.arxiv_2012_11351.navierIDEOp`, `Papers.arxiv_2012_11351.navierIDEBallOp`,
  `Papers.arxiv_2012_11351.navierIDEConeOp`.
* Kernel $L^\infty$–$L^1$ norm $M_2$ (Eq. (11)): `Papers.arxiv_2012_11351.kernelL1Sup`.
* Domains $\mathcal{D}_M$ (Eq. (13)) and $\mathcal{D}_M^+$ (Eq. (14)):
  `Papers.arxiv_2012_11351.navierIDEDom`, `Papers.arxiv_2012_11351.navierIDEPosDom`, and cone
  `Papers.arxiv_2012_11351.navierPosCone`.
* Continuous iteration (Eq. (15)–Eq. (17), Eq. (18)):
  `Papers.arxiv_2012_11351.contIterPhi`, `Papers.arxiv_2012_11351.contIterU`,
  `Papers.arxiv_2012_11351.contIterV`, `Papers.arxiv_2012_11351.contIterZ`,
  `Papers.arxiv_2012_11351.contIterRadius`, `Papers.arxiv_2012_11351.contIterFactor`.
* Discrete iteration (Eq. (19)–Eq. (21)): `Papers.arxiv_2012_11351.gridNode`,
  `Papers.arxiv_2012_11351.trapWeight`, `Papers.arxiv_2012_11351.discIterPhi`,
  `Papers.arxiv_2012_11351.discIterU`, `Papers.arxiv_2012_11351.discIterV`,
  `Papers.arxiv_2012_11351.discIterZ`.
* Examples 1 and 2 (Section 4, Eq. (29)): `Papers.arxiv_2012_11351.ex1K`,
  `Papers.arxiv_2012_11351.ex1F`, `Papers.arxiv_2012_11351.ex2K`, `Papers.arxiv_2012_11351.ex2F`.

## Formalization notes

* In Eq. (8), the Green's kernel `G_0(x, s)` is printed with factors `(x^2 - x + s^2)`
  and `(s^2 - s + x^2)` missing the coefficient `2` on the linear terms; the actual Navier
  Green's kernel uses `(x^2 - 2x + s^2)` and `(s^2 - 2s + x^2)` (matching Eq. (10)),
  provided by `ODE.navierGreen0`.
* Following Eq. (14), the cone `S_M` is written without the lower bound `0 ≤ φ`;
  here `Papers.arxiv_2012_11351.navierPosCone M` records `{φ | ∀ x, 0 ≤ φ x ∧ φ x ≤ M}` so
  `u = G_0 φ ≥ 0`.
-/

public section

open Filter MeasureTheory ODE Set
open scoped Interval Topology

namespace Papers.arxiv_2012_11351

/-! ### 1. Kernel $L^\infty$–$L^1$ Norm $M_2$ -/

section KernelNorm

/-- Kernel $L^\infty$–$L^1$ norm $M_2 = \sup_{x \in [0, 1]} \int_0^1 |k(x, t)|\,dt$. -/
@[expose] noncomputable def kernelL1Sup (k : ℝ → ℝ → ℝ) : ℝ :=
  sSup ((fun x : ℝ ↦ ∫ t in (0 : ℝ)..1, |k x t|) '' Icc (0 : ℝ) 1)
/-- Definitional formula for `ODE.kernelL1Sup`. -/
theorem kernelL1Sup_def (k : ℝ → ℝ → ℝ) :
    kernelL1Sup k = sSup ((fun x : ℝ ↦ ∫ t in (0 : ℝ)..1, |k x t|) '' Icc (0 : ℝ) 1) := rfl

private lemma continuousOn_integral_of_continuousOn {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    ContinuousOn (fun x : ℝ ↦ ∫ t in (0 : ℝ)..1, g x t) (Icc 0 1) := by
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
  have hdist : ∀ t ∈ Icc (0 : ℝ) 1, |g y t - g x t| ≤ ε / 2 := fun t ht ↦ by
    have hprod : dist (y, t) (x, t) < δ := by
      simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hxy
    exact (hδ (y, t) ⟨hy, ht⟩ (x, t) ⟨hx, ht⟩ hprod).le
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hint_y hint_x]
  calc |∫ t in (0 : ℝ)..1, (g y t - g x t)|
      ≤ ∫ t in (0 : ℝ)..1, |g y t - g x t| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _t in (0 : ℝ)..1, (ε / 2 : ℝ) :=
        intervalIntegral.integral_mono_on zero_le_one (hint_y.sub hint_x).abs
          intervalIntegrable_const hdist
    _ = ε / 2 := by simp
    _ < ε := by linarith

/-- Continuity of `x ↦ ∫ t in 0..1, |k x t|` on `[0, 1]` for jointly continuous `k` on
`[0, 1] × [0, 1]`. -/
theorem continuousOn_kernelL1Norm {k : ℝ → ℝ → ℝ}
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    ContinuousOn (fun x : ℝ ↦ ∫ t in (0 : ℝ)..1, |k x t|) (Icc 0 1) :=
  continuousOn_integral_of_continuousOn (continuous_abs.comp_continuousOn hk)

/-- Boundedness above of `{∫ t in 0..1, |k x t| | x ∈ [0, 1]}` for continuous `k`. -/
theorem bddAbove_kernelL1Norm {k : ℝ → ℝ → ℝ}
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    BddAbove ((fun x : ℝ ↦ ∫ t in (0 : ℝ)..1, |k x t|) '' Icc (0 : ℝ) 1) :=
  (isCompact_Icc.image_of_continuousOn (continuousOn_kernelL1Norm hk)).bddAbove

/-- Nonnegativity of `ODE.kernelL1Sup k`. -/
theorem kernelL1Sup_nonneg (k : ℝ → ℝ → ℝ) : 0 ≤ kernelL1Sup k := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨x, _, rfl⟩
  exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _

/-- Pointwise integral bound `∫ t in 0..1, |k x t| ≤ ODE.kernelL1Sup k` for `x ∈ [0, 1]`. -/
theorem integral_abs_kernel_le_kernelL1Sup {k : ℝ → ℝ → ℝ}
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : ∫ t in (0 : ℝ)..1, |k x t| ≤ kernelL1Sup k :=
  le_csSup (bddAbove_kernelL1Norm hk) (mem_image_of_mem _ hx)

/-- Attainment of `ODE.kernelL1Sup k` at some `x₀ ∈ [0, 1]` for continuous `k`. -/
theorem exists_integral_abs_kernel_eq_kernelL1Sup {k : ℝ → ℝ → ℝ}
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    ∃ x₀ ∈ Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..1, |k x₀ t| = kernelL1Sup k := by
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne (continuousOn_kernelL1Norm hk)
  refine ⟨x₀, hx₀, le_antisymm (integral_abs_kernel_le_kernelL1Sup hk hx₀) ?_⟩
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hmax hx

/-- Vanishing criterion: for continuous `k` on `[0, 1] × [0, 1]`, `ODE.kernelL1Sup k = 0` iff `k`
vanishes identically on `[0, 1] × [0, 1]`. -/
theorem kernelL1Sup_eq_zero_iff {k : ℝ → ℝ → ℝ}
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    kernelL1Sup k = 0 ↔ ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, k x t = 0 := by
  constructor
  · intro hk0 x hx t ht
    by_contra hne
    have hcont : ContinuousOn (fun s ↦ |k x s|) (Icc 0 1) :=
      continuous_abs.comp_continuousOn
        (hk.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦ ⟨hx, hs⟩)
    have hpos : (0 : ℝ) < ∫ s in (0 : ℝ)..1, |k x s| := by
      simpa only [intervalIntegral.integral_zero] using
        intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
          zero_lt_one continuousOn_const hcont (fun s _ ↦ abs_nonneg _)
          ⟨t, ht, abs_pos.mpr hne⟩
    linarith [(integral_abs_kernel_le_kernelL1Sup hk hx).trans_eq hk0]
  · intro hk0
    refine le_antisymm ?_ (kernelL1Sup_nonneg k)
    refine csSup_le ⟨_, 0, left_mem_Icc.mpr zero_le_one, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have h0 : ∫ t in (0 : ℝ)..1, |k x t| = 0 := by
      calc ∫ t in (0 : ℝ)..1, |k x t|
          = ∫ _t in (0 : ℝ)..1, (0 : ℝ) := intervalIntegral.integral_congr fun t ht ↦ by
              rw [hk0 x hx t (uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht), abs_zero]
        _ = 0 := intervalIntegral.integral_zero
    exact h0.le

/-- Kernel $L^\infty$–$L^1$ bound: `|∫ t in 0..1, k x t * u t| ≤ ODE.kernelL1Sup k * U`
for `x ∈ [0, 1]` and `|u| ≤ U` on `[0, 1]`. -/
theorem abs_integral_kernel_mul_le {k : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {x U : ℝ}
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hx : x ∈ Icc (0 : ℝ) 1) (hu : ContinuousOn u (Icc 0 1))
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, |u t| ≤ U) :
    |∫ t in (0 : ℝ)..1, k x t * u t| ≤ kernelL1Sup k * U := by
  have hk_x : ContinuousOn (k x) (Icc 0 1) :=
    hk.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hx, ht⟩
  have hU_nn : 0 ≤ U := (abs_nonneg _).trans (hU 0 (left_mem_Icc.mpr zero_le_one))
  have hint₁ : IntervalIntegrable (fun t ↦ |k x t * u t|) volume 0 1 :=
    (continuous_abs.comp_continuousOn (hk_x.mul hu)).intervalIntegrable_of_Icc zero_le_one
  have hint₂ : IntervalIntegrable (fun t ↦ |k x t| * U) volume 0 1 :=
    ((continuous_abs.comp_continuousOn hk_x).mul continuousOn_const).intervalIntegrable_of_Icc
      zero_le_one
  calc |∫ t in (0 : ℝ)..1, k x t * u t|
      ≤ ∫ t in (0 : ℝ)..1, |k x t * u t| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, |k x t| * U :=
        intervalIntegral.integral_mono_on zero_le_one hint₁ hint₂ fun t ht ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hU t ht) (abs_nonneg _)
    _ = (∫ t in (0 : ℝ)..1, |k x t|) * U := intervalIntegral.integral_mul_const U _
    _ ≤ kernelL1Sup k * U :=
        mul_le_mul_of_nonneg_right (integral_abs_kernel_le_kernelL1Sup hk hx) hU_nn

/-- Strict interior bound for the kernel integral composed with `ODE.navierGreenOp`: whenever
`0 < ODE.kernelL1Sup k` and `0 < M`, the uniform norm of
`x ↦ ∫ t in 0..1, k x t * navierGreenOp φ t` over `[0, 1]` is `< (5 / 384) * kernelL1Sup k * M`.
-/
theorem abs_integral_kernel_mul_navierGreenOp_lt {k : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {M : ℝ}
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hk_pos : 0 < kernelL1Sup k) (hM_pos : 0 < M)
    (hφ : ContinuousOn φ (Icc 0 1)) (hM : ∀ s ∈ Icc (0 : ℝ) 1, |φ s| ≤ M) :
    ∃ δ > 0, ∀ x ∈ Icc (0 : ℝ) 1,
      |∫ t in (0 : ℝ)..1, k x t * navierGreenOp φ t| ≤
        (5 / 384 : ℝ) * kernelL1Sup k * M - δ := by
  have hu : ContinuousOn (navierGreenOp φ) (Icc 0 1) :=
    (contDiffOn_four_navierGreenOp hφ).continuousOn
  have hg_cont : ContinuousOn (fun x : ℝ ↦ ∫ t in (0 : ℝ)..1, k x t * navierGreenOp φ t)
      (Icc 0 1) :=
    continuousOn_integral_of_continuousOn
      (hk.mul (hu.comp continuousOn_snd fun _ hp ↦ hp.2))
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hg_cont.abs
  have hstrict : |∫ t in (0 : ℝ)..1, k x₀ t * navierGreenOp φ t| <
      (5 / 384 : ℝ) * kernelL1Sup k * M := by
    by_cases hk0 : ∀ t ∈ Icc (0 : ℝ) 1, k x₀ t = 0
    · have hzero : ∫ t in (0 : ℝ)..1, k x₀ t * navierGreenOp φ t = 0 := by
        calc ∫ t in (0 : ℝ)..1, k x₀ t * navierGreenOp φ t
            = ∫ _t in (0 : ℝ)..1, (0 : ℝ) := intervalIntegral.integral_congr fun t ht ↦ by
                rw [hk0 t (uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht), zero_mul]
          _ = 0 := intervalIntegral.integral_zero
      rw [hzero, abs_zero]; positivity
    · push Not at hk0
      obtain ⟨t₀, ht₀, hkt₀⟩ := hk0
      have hkx₀ : ContinuousOn (k x₀) (Icc 0 1) :=
        hk.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hx₀, ht⟩
      obtain ⟨t₁, ht₁, hne_half, hkt₁⟩ : ∃ t₁ ∈ Icc (0 : ℝ) 1, t₁ ≠ 1 / 2 ∧ k x₀ t₁ ≠ 0 := by
        by_cases ht₀_half : t₀ = 1 / 2
        · subst ht₀_half
          obtain ⟨η, hη_pos, hη⟩ :=
            Metric.continuousOn_iff.mp hkx₀ (1 / 2 : ℝ) ht₀ (|k x₀ (1 / 2)|) (abs_pos.mpr hkt₀)
          let r : ℝ := min (1 / 4 : ℝ) (η / 2)
          have hr_pos : 0 < r := lt_min (by norm_num) (by linarith)
          refine ⟨1 / 2 + r, ⟨by linarith, by linarith [min_le_left (1 / 4 : ℝ) (η / 2)]⟩,
            by linarith, fun hzero ↦ ?_⟩
          have hdist : dist (1 / 2 + r) (1 / 2) < η := by
            rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hr_pos]
            exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
          have hball := hη (1 / 2 + r) ⟨by linarith, by linarith [min_le_left (1 / 4 : ℝ) (η / 2)]⟩
            hdist
          rw [Real.dist_eq, hzero, zero_sub, abs_neg] at hball
          exact lt_irrefl _ hball
        · exact ⟨t₀, ht₀, ht₀_half, hkt₀⟩
      have hcont_L : ContinuousOn (fun t ↦ |k x₀ t * navierGreenOp φ t|) (Icc 0 1) :=
        continuous_abs.comp_continuousOn (hkx₀.mul hu)
      have hcont_R : ContinuousOn (fun t ↦ |k x₀ t| * ((5 / 384 : ℝ) * M)) (Icc 0 1) :=
        (continuous_abs.comp_continuousOn hkx₀).mul continuousOn_const
      have hle_pt : ∀ t ∈ Ioc (0 : ℝ) 1,
          |k x₀ t * navierGreenOp φ t| ≤ |k x₀ t| * ((5 / 384 : ℝ) * M) := fun t ht ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_navierGreenOp_le hφ hM (Ioc_subset_Icc_self ht)) (abs_nonneg _)
      have hlt_pt : |k x₀ t₁ * navierGreenOp φ t₁| < |k x₀ t₁| * ((5 / 384 : ℝ) * M) := by
        rw [abs_mul]
        exact mul_lt_mul_of_pos_left
          (abs_navierGreenOp_lt_of_ne_half hφ hM hM_pos ht₁ hne_half) (abs_pos.mpr hkt₁)
      have hint_lt :=
        intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
          zero_lt_one hcont_L hcont_R hle_pt ⟨t₁, ht₁, hlt_pt⟩
      calc |∫ t in (0 : ℝ)..1, k x₀ t * navierGreenOp φ t|
          ≤ ∫ t in (0 : ℝ)..1, |k x₀ t * navierGreenOp φ t| :=
            intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ < ∫ t in (0 : ℝ)..1, |k x₀ t| * ((5 / 384 : ℝ) * M) := hint_lt
        _ = (∫ t in (0 : ℝ)..1, |k x₀ t|) * ((5 / 384 : ℝ) * M) :=
            intervalIntegral.integral_mul_const _ _
        _ ≤ kernelL1Sup k * ((5 / 384 : ℝ) * M) :=
            mul_le_mul_of_nonneg_right (integral_abs_kernel_le_kernelL1Sup hk hx₀) (by positivity)
        _ = (5 / 384 : ℝ) * kernelL1Sup k * M := by ring
  refine ⟨(5 / 384 : ℝ) * kernelL1Sup k * M - |∫ t in (0 : ℝ)..1, k x₀ t * navierGreenOp φ t|,
    sub_pos.mpr hstrict, fun x hx ↦ ?_⟩
  have hx_le : |∫ t in (0 : ℝ)..1, k x t * navierGreenOp φ t| ≤
      |∫ t in (0 : ℝ)..1, k x₀ t * navierGreenOp φ t| := hmax hx
  linarith

end KernelNorm

/-! ### 2. Domains $\mathcal{D}_M$ and $\mathcal{D}_M^+$ -/

section Domains

/-- Box domain $\mathcal{D}_M$ for the fourth-order integro-differential equation. -/
@[expose] noncomputable def navierIDEDom (M M₂ : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  Icc 0 1 ×ˢ Icc (-(5 / 384 : ℝ) * M) ((5 / 384 : ℝ) * M) ×ˢ
    Icc (-(1 / 24 : ℝ) * M) ((1 / 24 : ℝ) * M) ×ˢ
    Icc (-(5 / 384 : ℝ) * M₂ * M) ((5 / 384 : ℝ) * M₂ * M)
/-- Definitional formula for `ODE.navierIDEDom`. -/
theorem navierIDEDom_def (M M₂ : ℝ) :
    navierIDEDom M M₂ = Icc 0 1 ×ˢ Icc (-(5 / 384 : ℝ) * M) ((5 / 384 : ℝ) * M) ×ˢ
      Icc (-(1 / 24 : ℝ) * M) ((1 / 24 : ℝ) * M) ×ˢ
      Icc (-(5 / 384 : ℝ) * M₂ * M) ((5 / 384 : ℝ) * M₂ * M) := rfl

/-- Nonnegative-solution box domain $\mathcal{D}_M^+$. -/
@[expose] noncomputable def navierIDEPosDom (M M₂ : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  Icc 0 1 ×ˢ Icc 0 ((5 / 384 : ℝ) * M) ×ˢ
    Icc (-(1 / 24 : ℝ) * M) ((1 / 24 : ℝ) * M) ×ˢ
    Icc (-(5 / 384 : ℝ) * M₂ * M) ((5 / 384 : ℝ) * M₂ * M)
/-- Definitional formula for `ODE.navierIDEPosDom`. -/
theorem navierIDEPosDom_def (M M₂ : ℝ) :
    navierIDEPosDom M M₂ = Icc 0 1 ×ˢ Icc 0 ((5 / 384 : ℝ) * M) ×ˢ
      Icc (-(1 / 24 : ℝ) * M) ((1 / 24 : ℝ) * M) ×ˢ
      Icc (-(5 / 384 : ℝ) * M₂ * M) ((5 / 384 : ℝ) * M₂ * M) := rfl

@[simp, grind =]
theorem mem_navierIDEDom_iff (M M₂ x u v z : ℝ) :
    (x, u, v, z) ∈ navierIDEDom M M₂ ↔
      0 ≤ x ∧ x ≤ 1 ∧ |u| ≤ (5 / 384 : ℝ) * M ∧
        |v| ≤ (1 / 24 : ℝ) * M ∧ |z| ≤ (5 / 384 : ℝ) * M₂ * M := by
  simp only [navierIDEDom, mem_prod, mem_Icc, abs_le]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, ⟨hu0, hu1⟩, ⟨hv0, hv1⟩, ⟨hz0, hz1⟩⟩
    exact ⟨hx0, hx1, ⟨by linarith, hu1⟩, ⟨by linarith, hv1⟩, ⟨by linarith, hz1⟩⟩
  · rintro ⟨hx0, hx1, ⟨hu0, hu1⟩, ⟨hv0, hv1⟩, ⟨hz0, hz1⟩⟩
    exact ⟨⟨hx0, hx1⟩, ⟨by linarith, hu1⟩, ⟨by linarith, hv1⟩, ⟨by linarith, hz1⟩⟩

@[simp, grind =]
theorem mem_navierIDEPosDom_iff (M M₂ x u v z : ℝ) :
    (x, u, v, z) ∈ navierIDEPosDom M M₂ ↔
      0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ u ∧ u ≤ (5 / 384 : ℝ) * M ∧
        |v| ≤ (1 / 24 : ℝ) * M ∧ |z| ≤ (5 / 384 : ℝ) * M₂ * M := by
  simp only [navierIDEPosDom, mem_prod, mem_Icc, abs_le]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, ⟨hu0, hu1⟩, ⟨hv0, hv1⟩, ⟨hz0, hz1⟩⟩
    exact ⟨hx0, hx1, hu0, hu1, ⟨by linarith, hv1⟩, ⟨by linarith, hz1⟩⟩
  · rintro ⟨hx0, hx1, hu0, hu1, ⟨hv0, hv1⟩, ⟨hz0, hz1⟩⟩
    exact ⟨⟨hx0, hx1⟩, ⟨hu0, hu1⟩, ⟨by linarith, hv1⟩, ⟨by linarith, hz1⟩⟩

/-- Inclusion `ODE.navierIDEPosDom M M₂ ⊆ ODE.navierIDEDom M M₂`. -/
theorem navierIDEPosDom_subset_navierIDEDom (M M₂ : ℝ) :
    navierIDEPosDom M M₂ ⊆ navierIDEDom M M₂ := by
  rintro ⟨x, u, v, z⟩ h
  rw [mem_navierIDEPosDom_iff] at h
  rw [mem_navierIDEDom_iff]
  refine ⟨h.1, h.2.1, ?_, h.2.2.2.2⟩
  rw [abs_of_nonneg h.2.2.1]; exact h.2.2.2.1

/-- Origin membership in `ODE.navierIDEDom M M₂` for `0 ≤ M` and `0 ≤ M₂`. -/
theorem zero_mem_navierIDEDom {M M₂ : ℝ} (hM : 0 ≤ M) (hM₂ : 0 ≤ M₂) :
    (0 : ℝ × ℝ × ℝ × ℝ) ∈ navierIDEDom M M₂ := by
  change (0, 0, 0, 0) ∈ navierIDEDom M M₂
  rw [mem_navierIDEDom_iff]
  refine ⟨le_rfl, zero_le_one, ?_, ?_, ?_⟩ <;> · rw [abs_zero]; positivity

/-- Origin membership in `ODE.navierIDEPosDom M M₂` for `0 ≤ M` and `0 ≤ M₂`. -/
theorem zero_mem_navierIDEPosDom {M M₂ : ℝ} (hM : 0 ≤ M) (hM₂ : 0 ≤ M₂) :
    (0 : ℝ × ℝ × ℝ × ℝ) ∈ navierIDEPosDom M M₂ := by
  change (0, 0, 0, 0) ∈ navierIDEPosDom M M₂
  rw [mem_navierIDEPosDom_iff]
  refine ⟨le_rfl, zero_le_one, le_rfl, ?_, ?_, ?_⟩
  · positivity
  · rw [abs_zero]; positivity
  · rw [abs_zero]; positivity

end Domains

/-! ### 3. Fourth-Order Navier Integro-Differential BVP Predicate -/

section BVPPredicate

/-- Classical solution predicate for the fourth-order nonlinear Navier integro-differential
boundary value problem on `[0, 1]`. -/
@[expose] def IsFourthOrderNavierIDESol (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 4 u (Icc 0 1) ∧ u 0 = 0 ∧ u 1 = 0 ∧
    iteratedDerivWithin 2 u (Icc 0 1) 0 = 0 ∧ iteratedDerivWithin 2 u (Icc 0 1) 1 = 0 ∧
    ∀ x ∈ Ioo (0 : ℝ) 1,
      iteratedDeriv 4 u x = f x (u x) (deriv u x) (∫ t in (0 : ℝ)..1, k x t * u t)
/-- Definitional formula for `ODE.IsFourthOrderNavierIDESol`. -/
theorem isFourthOrderNavierIDESol_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    IsFourthOrderNavierIDESol f k u =
      (ContDiffOn ℝ 4 u (Icc 0 1) ∧ u 0 = 0 ∧ u 1 = 0 ∧
        iteratedDerivWithin 2 u (Icc 0 1) 0 = 0 ∧ iteratedDerivWithin 2 u (Icc 0 1) 1 = 0 ∧
        ∀ x ∈ Ioo (0 : ℝ) 1,
          iteratedDeriv 4 u x = f x (u x) (deriv u x) (∫ t in (0 : ℝ)..1, k x t * u t)) := rfl

@[simp, grind =]
theorem isFourthOrderNavierIDESol_iff (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    IsFourthOrderNavierIDESol f k u ↔
      ContDiffOn ℝ 4 u (Icc 0 1) ∧ u 0 = 0 ∧ u 1 = 0 ∧
        iteratedDerivWithin 2 u (Icc 0 1) 0 = 0 ∧ iteratedDerivWithin 2 u (Icc 0 1) 1 = 0 ∧
        ∀ x ∈ Ioo (0 : ℝ) 1,
          iteratedDeriv 4 u x = f x (u x) (deriv u x) (∫ t in (0 : ℝ)..1, k x t * u t) := Iff.rfl

/-- Equivalence between `ODE.IsFourthOrderNavierIDESol` and `ODE.IsNavierBVPSol` on `[0, 1]`
when the right-hand side with `derivWithin u (Icc 0 1)` is continuous on `[0, 1]`. -/
theorem isFourthOrderNavierIDESol_iff_Icc {f : ℝ → ℝ → ℝ → ℝ → ℝ} {k : ℝ → ℝ → ℝ}
    {u : ℝ → ℝ}
    (hf : ContinuousOn
      (fun x ↦ f x (u x) (derivWithin u (Icc 0 1) x) (∫ t in (0 : ℝ)..1, k x t * u t))
      (Icc 0 1)) :
    IsFourthOrderNavierIDESol f k u ↔
      IsNavierBVPSol
        (fun x ↦ f x (u x) (derivWithin u (Icc 0 1) x) (∫ t in (0 : ℝ)..1, k x t * u t)) u := by
  rw [isNavierBVPSol_iff_iteratedDeriv hf, isFourthOrderNavierIDESol_iff]
  have hcongr : ∀ x ∈ Ioo (0 : ℝ) 1, derivWithin u (Icc 0 1) x = deriv u x := fun x hx ↦
    derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
  refine ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, fun x hx ↦ ?_⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, fun x hx ↦ ?_⟩⟩
  · rw [hcongr x hx]; exact h6 x hx
  · rw [← hcongr x hx]; exact h6 x hx

end BVPPredicate

/-! ### 4. Continuous Clamping and Operator $A$ -/

section OperatorA

/-- Continuous clamping projection from `ℝ` onto `[0, 1]`. -/
@[expose] noncomputable def clampUnit (x : ℝ) : Icc (0 : ℝ) 1 := Set.projIcc 0 1 zero_le_one x
/-- Definitional formula for `ODE.clampUnit`. -/
theorem clampUnit_def (x : ℝ) : clampUnit x = Set.projIcc 0 1 zero_le_one x := rfl
/-- Continuity of `ODE.clampUnit`. -/
theorem continuous_clampUnit : Continuous clampUnit :=
  continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)
@[simp] theorem clampUnit_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : (clampUnit x : ℝ) = x := by
  simp [clampUnit, Set.projIcc_of_mem zero_le_one hx]
@[simp] theorem clampUnit_coe (x : Icc (0 : ℝ) 1) : clampUnit x = x :=
  Set.projIcc_val zero_le_one x

/-- Constant-tail continuous extension of `φ : C(Icc 0 1, ℝ)` to `ℝ` via `clampUnit`. -/
@[expose] noncomputable def extendUnit (φ : C(Icc (0 : ℝ) 1, ℝ)) (x : ℝ) : ℝ := φ (clampUnit x)
/-- Definitional formula for `ODE.extendUnit`. -/
theorem extendUnit_def (φ : C(Icc (0 : ℝ) 1, ℝ)) (x : ℝ) :
    extendUnit φ x = φ (clampUnit x) := rfl
/-- Continuity of `ODE.extendUnit φ` on `ℝ`. -/
theorem continuous_extendUnit (φ : C(Icc (0 : ℝ) 1, ℝ)) : Continuous (extendUnit φ) :=
  φ.continuous.comp continuous_clampUnit
@[simp] theorem extendUnit_of_mem (φ : C(Icc (0 : ℝ) 1, ℝ)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    extendUnit φ x = φ ⟨x, hx⟩ := congrArg φ (Subtype.ext (clampUnit_of_mem hx))

/-- Pointwise operator $A$ acting on raw functions `φ : ℝ → ℝ`. -/
@[expose] noncomputable def navierIDERawOp (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ)
    (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x (navierGreenOp φ x) (navierGreenDerivOp φ x) (∫ t in (0 : ℝ)..1, k x t * navierGreenOp φ t)
/-- Definitional formula for `ODE.navierIDERawOp`. -/
theorem navierIDERawOp_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    navierIDERawOp f k φ x =
      f x (navierGreenOp φ x) (navierGreenDerivOp φ x)
        (∫ t in (0 : ℝ)..1, k x t * navierGreenOp φ t) := rfl

/-- Continuity of `ODE.navierGreenOp φ` on `[0, 1]` for continuous `φ` on `[0, 1]`. -/
theorem continuousOn_navierGreenOp {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    ContinuousOn (navierGreenOp φ) (Icc 0 1) :=
  (contDiffOn_four_navierGreenOp hφ).continuousOn

/-- Continuity of `ODE.navierGreenDerivOp φ` on `[0, 1]` for continuous `φ` on `[0, 1]`. -/
theorem continuousOn_navierGreenDerivOp {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    ContinuousOn (navierGreenDerivOp φ) (Icc 0 1) :=
  (contDiffOn_navierGreenDerivOp 0 (contDiffOn_zero.mpr hφ)).continuousOn

/-- Continuity of `x ↦ ∫ t in 0..1, k x t * ODE.navierGreenOp φ t` on `[0, 1]`. -/
theorem continuousOn_kernel_integral_navierGreenOp {k : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hφ : ContinuousOn φ (Icc 0 1)) :
    ContinuousOn (fun x : ℝ ↦ ∫ t in (0 : ℝ)..1, k x t * navierGreenOp φ t) (Icc 0 1) :=
  continuousOn_integral_of_continuousOn
    (hk.mul ((continuousOn_navierGreenOp hφ).comp continuousOn_snd fun _ hp ↦ hp.2))

/-- Range membership in `ODE.navierIDEDom M (ODE.kernelL1Sup k)` when `|φ| ≤ M` on `[0, 1]`. -/
theorem navierGreenOp_mem_navierIDEDom {k : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {M x : ℝ}
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hφ : ContinuousOn φ (Icc 0 1)) (hM : ∀ s ∈ Icc (0 : ℝ) 1, |φ s| ≤ M)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    (x, navierGreenOp φ x, navierGreenDerivOp φ x,
      ∫ t in (0 : ℝ)..1, k x t * navierGreenOp φ t) ∈ navierIDEDom M (kernelL1Sup k) := by
  rw [mem_navierIDEDom_iff]
  refine ⟨hx.1, hx.2, abs_navierGreenOp_le hφ hM hx, abs_navierGreenDerivOp_le hφ hM hx, ?_⟩
  have hker := abs_integral_kernel_mul_le hk hx (continuousOn_navierGreenOp hφ)
    fun t ht ↦ abs_navierGreenOp_le hφ hM ht
  exact hker.trans_eq (by ring)

/-- Range membership in `ODE.navierIDEPosDom M (ODE.kernelL1Sup k)` when `0 ≤ φ ≤ M` on `[0, 1]`.
-/
theorem navierGreenOp_mem_navierIDEPosDom {k : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {M x : ℝ}
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hφ : ContinuousOn φ (Icc 0 1)) (hnn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ φ s)
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, φ s ≤ M) (hx : x ∈ Icc (0 : ℝ) 1) :
    (x, navierGreenOp φ x, navierGreenDerivOp φ x,
      ∫ t in (0 : ℝ)..1, k x t * navierGreenOp φ t) ∈ navierIDEPosDom M (kernelL1Sup k) := by
  have hM_abs : ∀ s ∈ Icc (0 : ℝ) 1, |φ s| ≤ M := fun s hs ↦
    (abs_of_nonneg (hnn s hs)).symm ▸ hM s hs
  have hdom := navierGreenOp_mem_navierIDEDom hk hφ hM_abs hx
  rw [mem_navierIDEDom_iff] at hdom
  rw [mem_navierIDEPosDom_iff]
  have hu_nn : 0 ≤ navierGreenOp φ x := by
    rw [navierGreenOp_apply]
    exact intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
      mul_nonneg (navierGreen0_nonneg hx hs) (hnn s hs)
  exact ⟨hdom.1, hdom.2.1, hu_nn, (abs_le.mp hdom.2.2.1).2, hdom.2.2.2⟩

private lemma continuousOn_navierIDERawOp_map {k : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hφ : ContinuousOn φ (Icc 0 1)) :
    ContinuousOn (fun x : ℝ ↦ (x, navierGreenOp φ x, navierGreenDerivOp φ x,
      ∫ t in (0 : ℝ)..1, k x t * navierGreenOp φ t)) (Icc 0 1) :=
  continuousOn_id.prodMk ((continuousOn_navierGreenOp hφ).prodMk
    ((continuousOn_navierGreenDerivOp hφ).prodMk
      (continuousOn_kernel_integral_navierGreenOp hk hφ)))

/-- Continuity of `ODE.navierIDERawOp f k φ` on `[0, 1]` when `f` is continuous on
`ODE.navierIDEDom M (ODE.kernelL1Sup k)` and `|φ| ≤ M` on `[0, 1]`. -/
theorem continuousOn_navierIDERawOp_of_dom {f : ℝ → ℝ → ℝ → ℝ → ℝ} {k : ℝ → ℝ → ℝ}
    {φ : ℝ → ℝ} {M : ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (navierIDEDom M (kernelL1Sup k)))
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hφ : ContinuousOn φ (Icc 0 1)) (hM : ∀ s ∈ Icc (0 : ℝ) 1, |φ s| ≤ M) :
    ContinuousOn (navierIDERawOp f k φ) (Icc 0 1) :=
  hf.comp (continuousOn_navierIDERawOp_map hk hφ)
    fun _ hx ↦ navierGreenOp_mem_navierIDEDom hk hφ hM hx

/-- Continuity of `ODE.navierIDERawOp f k φ` on `[0, 1]` when `f` is continuous on
`ODE.navierIDEPosDom M (ODE.kernelL1Sup k)` and `0 ≤ φ ≤ M` on `[0, 1]`. -/
theorem continuousOn_navierIDERawOp_of_posDom {f : ℝ → ℝ → ℝ → ℝ → ℝ} {k : ℝ → ℝ → ℝ}
    {φ : ℝ → ℝ} {M : ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (navierIDEPosDom M (kernelL1Sup k)))
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hφ : ContinuousOn φ (Icc 0 1)) (hnn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ φ s)
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, φ s ≤ M) :
    ContinuousOn (navierIDERawOp f k φ) (Icc 0 1) :=
  hf.comp (continuousOn_navierIDERawOp_map hk hφ)
    fun _ hx ↦ navierGreenOp_mem_navierIDEPosDom hk hφ hnn hM hx

/-- Continuity of `ODE.navierIDERawOp f k φ` on `[0, 1]` when `f` is continuous on
`[0, 1] × ℝ³`. -/
theorem continuousOn_navierIDERawOp_global {f : ℝ → ℝ → ℝ → ℝ → ℝ} {k : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set (ℝ × ℝ × ℝ))))
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hφ : ContinuousOn φ (Icc 0 1)) :
    ContinuousOn (navierIDERawOp f k φ) (Icc 0 1) :=
  hf.comp (continuousOn_navierIDERawOp_map hk hφ) fun _ hx ↦ ⟨hx, mem_univ _⟩

/-- Global operator $A$ on `C(Icc 0 1, ℝ)`. -/
@[expose] noncomputable def navierIDEOp (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set (ℝ × ℝ × ℝ))))
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (φ : C(Icc (0 : ℝ) 1, ℝ)) : C(Icc (0 : ℝ) 1, ℝ) where
  toFun x := navierIDERawOp f k (extendUnit φ) x
  continuous_toFun := continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_navierIDERawOp_global hf hk (continuous_extendUnit φ).continuousOn)
/-- Definitional formula for `ODE.navierIDEOp`. -/
theorem navierIDEOp_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set (ℝ × ℝ × ℝ))))
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (φ : C(Icc (0 : ℝ) 1, ℝ)) :
    ⇑(navierIDEOp f k hf hk φ) = fun x : Icc (0 : ℝ) 1 ↦
      navierIDERawOp f k (extendUnit φ) x := rfl
@[simp, grind =] theorem navierIDEOp_apply (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set (ℝ × ℝ × ℝ))))
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (φ : C(Icc (0 : ℝ) 1, ℝ)) (x : Icc (0 : ℝ) 1) :
    navierIDEOp f k hf hk φ x = navierIDERawOp f k (extendUnit φ) x := rfl

/-- Ball-restricted operator $A$ on `Metric.closedBall (0 : C(Icc 0 1, ℝ)) M`. -/
@[expose] noncomputable def navierIDEBallOp (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (M : ℝ)
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (navierIDEDom M (kernelL1Sup k)))
    (hbound : ∀ p ∈ navierIDEDom M (kernelL1Sup k), |f p.1 p.2.1 p.2.2.1 p.2.2.2| ≤ M)
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (φ : Metric.closedBall (0 : C(Icc (0 : ℝ) 1, ℝ)) M) :
    Metric.closedBall (0 : C(Icc (0 : ℝ) 1, ℝ)) M :=
  have hφ_norm : ‖φ.1‖ ≤ M := mem_closedBall_zero_iff.mp φ.2
  have hφ_bd : ∀ s ∈ Icc (0 : ℝ) 1, |extendUnit φ.1 s| ≤ M := fun s hs ↦ by
    rw [extendUnit_of_mem φ.1 hs]; exact (φ.1.norm_coe_le_norm ⟨s, hs⟩).trans hφ_norm
  let ψ : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ navierIDERawOp f k (extendUnit φ.1) x, continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_navierIDERawOp_of_dom hf hk (continuous_extendUnit φ.1).continuousOn hφ_bd)⟩
  ⟨ψ, mem_closedBall_zero_iff.mpr ((ContinuousMap.norm_le ψ
    ((norm_nonneg φ.1).trans hφ_norm)).mpr fun x ↦ hbound _
      (navierGreenOp_mem_navierIDEDom hk (continuous_extendUnit φ.1).continuousOn hφ_bd x.2))⟩
/-- Definitional formula for `ODE.navierIDEBallOp`. -/
theorem navierIDEBallOp_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (M : ℝ)
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (navierIDEDom M (kernelL1Sup k)))
    (hbound : ∀ p ∈ navierIDEDom M (kernelL1Sup k), |f p.1 p.2.1 p.2.2.1 p.2.2.2| ≤ M)
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (φ : Metric.closedBall (0 : C(Icc (0 : ℝ) 1, ℝ)) M) :
    ⇑(navierIDEBallOp f k M hf hbound hk φ).1 = fun x : Icc (0 : ℝ) 1 ↦
      navierIDERawOp f k (extendUnit φ.1) x := rfl
@[simp, grind =] theorem navierIDEBallOp_apply (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (M : ℝ)
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (navierIDEDom M (kernelL1Sup k)))
    (hbound : ∀ p ∈ navierIDEDom M (kernelL1Sup k), |f p.1 p.2.1 p.2.2.1 p.2.2.2| ≤ M)
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (φ : Metric.closedBall (0 : C(Icc (0 : ℝ) 1, ℝ)) M) (x : Icc (0 : ℝ) 1) :
    (navierIDEBallOp f k M hf hbound hk φ).1 x = navierIDERawOp f k (extendUnit φ.1) x := rfl

/-- Positive bounded cone `{φ ∈ C([0, 1], ℝ) | ∀ x, 0 ≤ φ x ∧ φ x ≤ M}`. -/
@[expose] def navierPosCone (M : ℝ) : Set C(Icc (0 : ℝ) 1, ℝ) := {φ | ∀ x, 0 ≤ φ x ∧ φ x ≤ M}
/-- Definitional formula for `ODE.navierPosCone`. -/
theorem navierPosCone_def (M : ℝ) :
    navierPosCone M = {φ : C(Icc (0 : ℝ) 1, ℝ) | ∀ x, 0 ≤ φ x ∧ φ x ≤ M} := rfl
@[simp, grind =] theorem mem_navierPosCone_iff (M : ℝ) (φ : C(Icc (0 : ℝ) 1, ℝ)) :
    φ ∈ navierPosCone M ↔ ∀ x, 0 ≤ φ x ∧ φ x ≤ M := Iff.rfl

/-- Closedness of `ODE.navierPosCone M` in `C(Icc 0 1, ℝ)`. -/
theorem isClosed_navierPosCone (M : ℝ) : IsClosed (navierPosCone M) := by
  have hEq : navierPosCone M = ⋂ x : Icc (0 : ℝ) 1,
      (fun φ : C(Icc (0 : ℝ) 1, ℝ) ↦ φ x) ⁻¹' Icc 0 M := by ext φ; simp [navierPosCone]
  rw [hEq]
  exact isClosed_iInter fun x ↦ isClosed_Icc.preimage (continuous_eval_const x)

/-- Completeness of `ODE.navierPosCone M` in `C(Icc 0 1, ℝ)`. -/
theorem isComplete_navierPosCone (M : ℝ) : IsComplete (navierPosCone M) :=
  (isClosed_navierPosCone M).isComplete

/-- Cone-restricted operator $A$ on `navierPosCone M`. -/
@[expose] noncomputable def navierIDEConeOp (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (M : ℝ)
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (navierIDEPosDom M (kernelL1Sup k)))
    (hbound : ∀ p ∈ navierIDEPosDom M (kernelL1Sup k),
      0 ≤ f p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ f p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ M)
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (φ : navierPosCone M) : navierPosCone M :=
  have hφ_nn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ extendUnit φ.1 s := fun s hs ↦ by
    rw [extendUnit_of_mem φ.1 hs]; exact (φ.2 ⟨s, hs⟩).1
  have hφ_le : ∀ s ∈ Icc (0 : ℝ) 1, extendUnit φ.1 s ≤ M := fun s hs ↦ by
    rw [extendUnit_of_mem φ.1 hs]; exact (φ.2 ⟨s, hs⟩).2
  let ψ : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ navierIDERawOp f k (extendUnit φ.1) x, continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_navierIDERawOp_of_posDom hf hk (continuous_extendUnit φ.1).continuousOn
        hφ_nn hφ_le)⟩
  ⟨ψ, fun x ↦ hbound _
    (navierGreenOp_mem_navierIDEPosDom hk (continuous_extendUnit φ.1).continuousOn
      hφ_nn hφ_le x.2)⟩
/-- Definitional formula for `ODE.navierIDEConeOp`. -/
theorem navierIDEConeOp_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (M : ℝ)
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (navierIDEPosDom M (kernelL1Sup k)))
    (hbound : ∀ p ∈ navierIDEPosDom M (kernelL1Sup k),
      0 ≤ f p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ f p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ M)
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (φ : navierPosCone M) :
    ⇑(navierIDEConeOp f k M hf hbound hk φ).1 = fun x : Icc (0 : ℝ) 1 ↦
      navierIDERawOp f k (extendUnit φ.1) x := rfl
@[simp, grind =] theorem navierIDEConeOp_apply (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (M : ℝ)
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (navierIDEPosDom M (kernelL1Sup k)))
    (hbound : ∀ p ∈ navierIDEPosDom M (kernelL1Sup k),
      0 ≤ f p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ f p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ M)
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (φ : navierPosCone M) (x : Icc (0 : ℝ) 1) :
    (navierIDEConeOp f k M hf hbound hk φ).1 x = navierIDERawOp f k (extendUnit φ.1) x := rfl

end OperatorA

/-! ### 5. Continuous and Discrete Iterations -/

section Iterations

/-- Continuous-level Picard iterate $\varphi_m(x)$. -/
@[expose] noncomputable def contIterPhi (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => f x 0 0 0
  | m + 1, x => navierIDERawOp f k (contIterPhi f k m) x
/-- Continuous-level solution iterate $u_m(x) = \int_0^1 G_0(x, t) \varphi_m(t)\,dt$. -/
@[expose] noncomputable def contIterU (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (m : ℕ) (x : ℝ) :
    ℝ :=
  navierGreenOp (contIterPhi f k m) x
/-- Continuous-level derivative iterate $v_m(x) = \int_0^1 G_1(x, t) \varphi_m(t)\,dt$. -/
@[expose] noncomputable def contIterV (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (m : ℕ) (x : ℝ) :
    ℝ :=
  navierGreenDerivOp (contIterPhi f k m) x
/-- Continuous-level integral-term iterate $z_m(x) = \int_0^1 k(x, t) u_m(t)\,dt$. -/
@[expose] noncomputable def contIterZ (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (m : ℕ) (x : ℝ) :
    ℝ :=
  ∫ t in (0 : ℝ)..1, k x t * contIterU f k m t

/-- Definitional formula for `ODE.contIterPhi`. -/
theorem contIterPhi_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (m : ℕ) (x : ℝ) :
    contIterPhi f k m x = match m with
      | 0 => f x 0 0 0
      | n + 1 => navierIDERawOp f k (contIterPhi f k n) x := by cases m <;> rfl
@[simp, grind =] theorem contIterPhi_zero (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (x : ℝ) :
    contIterPhi f k 0 x = f x 0 0 0 := rfl
@[simp, grind =] theorem contIterPhi_succ (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ)
    (m : ℕ) (x : ℝ) : contIterPhi f k (m + 1) x =
      f x (contIterU f k m x) (contIterV f k m x) (contIterZ f k m x) := rfl

/-- Definitional formula for `ODE.contIterU`. -/
theorem contIterU_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (m : ℕ) (x : ℝ) :
    contIterU f k m x = navierGreenOp (contIterPhi f k m) x := rfl
/-- Base step `m = 0` for `ODE.contIterU`. -/
theorem contIterU_zero (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (x : ℝ) :
    contIterU f k 0 x = navierGreenOp (fun t ↦ f t 0 0 0) x := rfl
/-- Inductive step `m + 1` for `ODE.contIterU`. -/
theorem contIterU_succ (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (m : ℕ) (x : ℝ) :
    contIterU f k (m + 1) x =
      navierGreenOp (fun t ↦ f t (contIterU f k m t) (contIterV f k m t) (contIterZ f k m t))
        x := rfl

/-- Definitional formula for `ODE.contIterV`. -/
theorem contIterV_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (m : ℕ) (x : ℝ) :
    contIterV f k m x = navierGreenDerivOp (contIterPhi f k m) x := rfl
/-- Base step `m = 0` for `ODE.contIterV`. -/
theorem contIterV_zero (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (x : ℝ) :
    contIterV f k 0 x = navierGreenDerivOp (fun t ↦ f t 0 0 0) x := rfl
/-- Inductive step `m + 1` for `ODE.contIterV`. -/
theorem contIterV_succ (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (m : ℕ) (x : ℝ) :
    contIterV f k (m + 1) x =
      navierGreenDerivOp
        (fun t ↦ f t (contIterU f k m t) (contIterV f k m t) (contIterZ f k m t)) x := rfl

/-- Definitional formula for `ODE.contIterZ`. -/
theorem contIterZ_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (m : ℕ) (x : ℝ) :
    contIterZ f k m x = ∫ t in (0 : ℝ)..1, k x t * contIterU f k m t := rfl
/-- Base step `m = 0` for `ODE.contIterZ`. -/
theorem contIterZ_zero (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (x : ℝ) :
    contIterZ f k 0 x = ∫ t in (0 : ℝ)..1, k x t * contIterU f k 0 t := rfl
/-- Inductive step `m + 1` for `ODE.contIterZ`. -/
theorem contIterZ_succ (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (m : ℕ) (x : ℝ) :
    contIterZ f k (m + 1) x = ∫ t in (0 : ℝ)..1, k x t * contIterU f k (m + 1) t := rfl

/-- Initial step radius $d = \|\varphi_1 - \varphi_0\|$ on `[0, 1]`. -/
@[expose] noncomputable def contIterRadius (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) : ℝ :=
  sSup ((fun x : ℝ ↦ |contIterPhi f k 1 x - contIterPhi f k 0 x|) '' Icc 0 1)
/-- Definitional formula for `ODE.contIterRadius`. -/
theorem contIterRadius_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) :
    contIterRadius f k =
      sSup ((fun x : ℝ ↦ |contIterPhi f k 1 x - contIterPhi f k 0 x|) '' Icc 0 1) := rfl
/-- Nonnegativity of `ODE.contIterRadius`. -/
theorem contIterRadius_nonneg (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) :
    0 ≤ contIterRadius f k := by
  refine Real.sSup_nonneg ?_; rintro _ ⟨x, _, rfl⟩; exact abs_nonneg _
/-- Pointwise bound `|φ₁(x) - φ₀(x)| ≤ ODE.contIterRadius f k` for `x ∈ [0, 1]`. -/
theorem abs_contIterPhi_one_sub_zero_le {f : ℝ → ℝ → ℝ → ℝ → ℝ} {k : ℝ → ℝ → ℝ}
    (h0 : ContinuousOn (contIterPhi f k 0) (Icc 0 1))
    (h1 : ContinuousOn (contIterPhi f k 1) (Icc 0 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |contIterPhi f k 1 x - contIterPhi f k 0 x| ≤ contIterRadius f k := by
  have hbdd : BddAbove ((fun y : ℝ ↦ |contIterPhi f k 1 y - contIterPhi f k 0 y|) '' Icc 0 1) :=
    (isCompact_Icc.image_of_continuousOn (h1.sub h0).abs).bddAbove
  exact le_csSup hbdd (mem_image_of_mem _ hx)

/-- Geometric contraction factor $p_m = q^m / (1 - q)$. -/
@[expose] noncomputable def contIterFactor (q : ℝ) (m : ℕ) : ℝ := q ^ m / (1 - q)
/-- Definitional formula for `ODE.contIterFactor`. -/
theorem contIterFactor_def (q : ℝ) (m : ℕ) : contIterFactor q m = q ^ m / (1 - q) := rfl

/-- Uniform grid node $x_i = i / N$ on `[0, 1]`. -/
@[expose] noncomputable def gridNode (N i : ℕ) : ℝ := intervalIntegral.trapezoidalNode 0 1 N i
/-- Definitional formula for `ODE.gridNode`. -/
theorem gridNode_def (N i : ℕ) : gridNode N i = intervalIntegral.trapezoidalNode 0 1 N i := rfl
/-- Membership `ODE.gridNode N i ∈ [0, 1]` for `0 < N` and `i ≤ N`. -/
theorem gridNode_mem_Icc {N i : ℕ} (hN : 0 < N) (hi : i ≤ N) :
    gridNode N i ∈ Icc (0 : ℝ) 1 :=
  intervalIntegral.trapezoidalNode_mem_Icc zero_le_one hN.ne' hi

/-- Composite trapezoidal quadrature weight $\rho_j$: `1/2` at `j = 0, N` and `1` inside. -/
@[expose] noncomputable def trapWeight (N j : ℕ) : ℝ := if j = 0 ∨ j = N then (1 / 2 : ℝ) else 1
/-- Definitional formula for `ODE.trapWeight`. -/
theorem trapWeight_def (N j : ℕ) :
    trapWeight N j = if j = 0 ∨ j = N then (1 / 2 : ℝ) else 1 := rfl

/-- Weighted trapezoidal grid sum equals `intervalIntegral.compositeTrapezoidal g 0 1 N`
for `0 < N`. -/
theorem sum_trapWeight_eq_compositeTrapezoidal (g : ℝ → ℝ) {N : ℕ} (hN : 0 < N) :
    ∑ j ∈ Finset.range (N + 1), (1 / (N : ℝ)) * trapWeight N j * g (gridNode N j) =
      intervalIntegral.compositeTrapezoidal g 0 1 N := by
  rw [intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico g 0 1 hN.ne',
    intervalIntegral.trapezoidalStep_def, sub_zero, Finset.sum_range_succ, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot hN]
  have hw0 : trapWeight N 0 = (1 / 2 : ℝ) := by simp [trapWeight]
  have hwN : trapWeight N N = (1 / 2 : ℝ) := by simp [trapWeight]
  have hx0 : gridNode N 0 = 0 := intervalIntegral.trapezoidalNode_zero 0 1 N
  have hxN : gridNode N N = 1 := intervalIntegral.trapezoidalNode_self 0 1 hN.ne'
  have hmid : ∑ j ∈ Finset.Ico 1 N, (1 / (N : ℝ)) * trapWeight N j * g (gridNode N j) =
      (1 / (N : ℝ)) * ∑ j ∈ Finset.Ico 1 N, g (intervalIntegral.trapezoidalNode 0 1 N j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases Finset.mem_Ico.mp hj with ⟨hj1, hjN⟩
    have hwij : trapWeight N j = 1 := by simp [trapWeight, Nat.pos_iff_ne_zero.mp hj1, hjN.ne]
    rw [hwij, mul_one, gridNode_def]
  rw [hw0, hwN, hx0, hxN, hmid]
  ring

/-- Discrete-level iterate $\Phi_m(x_i)$ on the uniform grid of size `N`. -/
@[expose] noncomputable def discIterPhi (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (N : ℕ) :
    ℕ → ℕ → ℝ
  | 0, i => f (gridNode N i) 0 0 0
  | m + 1, i =>
    let u : ℕ → ℝ := fun p ↦ ∑ j ∈ Finset.range (N + 1),
      (1 / (N : ℝ)) * trapWeight N j * navierGreen0 (gridNode N p) (gridNode N j) *
        discIterPhi f k N m j
    let v : ℝ := ∑ j ∈ Finset.range (N + 1),
      (1 / (N : ℝ)) * trapWeight N j * navierGreen1 (gridNode N i) (gridNode N j) *
        discIterPhi f k N m j
    let z : ℝ := ∑ j ∈ Finset.range (N + 1),
      (1 / (N : ℝ)) * trapWeight N j * k (gridNode N i) (gridNode N j) * u j
    f (gridNode N i) (u i) v z
/-- Discrete-level solution iterate $U_m(x_i)$ via composite trapezoidal quadrature. -/
@[expose] noncomputable def discIterU (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (N m i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1),
    (1 / (N : ℝ)) * trapWeight N j *
      navierGreen0 (gridNode N i) (gridNode N j) * discIterPhi f k N m j
/-- Discrete-level derivative iterate $V_m(x_i)$ via composite trapezoidal quadrature. -/
@[expose] noncomputable def discIterV (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (N m i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1),
    (1 / (N : ℝ)) * trapWeight N j *
      navierGreen1 (gridNode N i) (gridNode N j) * discIterPhi f k N m j
/-- Discrete-level integral-term iterate $Z_m(x_i)$ via composite trapezoidal quadrature. -/
@[expose] noncomputable def discIterZ (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (N m i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1),
    (1 / (N : ℝ)) * trapWeight N j * k (gridNode N i) (gridNode N j) * discIterU f k N m j

/-- Definitional formula for `ODE.discIterPhi`. -/
theorem discIterPhi_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (N m i : ℕ) :
    discIterPhi f k N m i = match m with
      | 0 => f (gridNode N i) 0 0 0
      | n + 1 => f (gridNode N i) (discIterU f k N n i)
          (discIterV f k N n i) (discIterZ f k N n i) := by cases m <;> rfl
@[simp, grind =] theorem discIterPhi_zero (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ)
    (N i : ℕ) : discIterPhi f k N 0 i = f (gridNode N i) 0 0 0 := rfl
@[simp, grind =] theorem discIterPhi_succ (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ)
    (N m i : ℕ) : discIterPhi f k N (m + 1) i =
      f (gridNode N i) (discIterU f k N m i) (discIterV f k N m i) (discIterZ f k N m i) := rfl

/-- Definitional formula for `ODE.discIterU`. -/
theorem discIterU_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (N m i : ℕ) :
    discIterU f k N m i = ∑ j ∈ Finset.range (N + 1),
      (1 / (N : ℝ)) * trapWeight N j *
        navierGreen0 (gridNode N i) (gridNode N j) * discIterPhi f k N m j := rfl
/-- Base step `m = 0` for `ODE.discIterU`. -/
theorem discIterU_zero (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (N i : ℕ) :
    discIterU f k N 0 i = ∑ j ∈ Finset.range (N + 1),
      (1 / (N : ℝ)) * trapWeight N j *
        navierGreen0 (gridNode N i) (gridNode N j) * f (gridNode N j) 0 0 0 := rfl
/-- Inductive step `m + 1` for `ODE.discIterU`. -/
theorem discIterU_succ (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (N m i : ℕ) :
    discIterU f k N (m + 1) i = ∑ j ∈ Finset.range (N + 1),
      (1 / (N : ℝ)) * trapWeight N j * navierGreen0 (gridNode N i) (gridNode N j) *
        f (gridNode N j) (discIterU f k N m j) (discIterV f k N m j) (discIterZ f k N m j) :=
  rfl

/-- Definitional formula for `ODE.discIterV`. -/
theorem discIterV_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (N m i : ℕ) :
    discIterV f k N m i = ∑ j ∈ Finset.range (N + 1),
      (1 / (N : ℝ)) * trapWeight N j *
        navierGreen1 (gridNode N i) (gridNode N j) * discIterPhi f k N m j := rfl
/-- Base step `m = 0` for `ODE.discIterV`. -/
theorem discIterV_zero (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (N i : ℕ) :
    discIterV f k N 0 i = ∑ j ∈ Finset.range (N + 1),
      (1 / (N : ℝ)) * trapWeight N j *
        navierGreen1 (gridNode N i) (gridNode N j) * f (gridNode N j) 0 0 0 := rfl
/-- Inductive step `m + 1` for `ODE.discIterV`. -/
theorem discIterV_succ (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (N m i : ℕ) :
    discIterV f k N (m + 1) i = ∑ j ∈ Finset.range (N + 1),
      (1 / (N : ℝ)) * trapWeight N j * navierGreen1 (gridNode N i) (gridNode N j) *
        f (gridNode N j) (discIterU f k N m j) (discIterV f k N m j) (discIterZ f k N m j) :=
  rfl

/-- Definitional formula for `ODE.discIterZ`. -/
theorem discIterZ_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (N m i : ℕ) :
    discIterZ f k N m i = ∑ j ∈ Finset.range (N + 1),
      (1 / (N : ℝ)) * trapWeight N j *
        k (gridNode N i) (gridNode N j) * discIterU f k N m j := rfl
/-- Base step `m = 0` for `ODE.discIterZ`. -/
theorem discIterZ_zero (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (N i : ℕ) :
    discIterZ f k N 0 i = ∑ j ∈ Finset.range (N + 1),
      (1 / (N : ℝ)) * trapWeight N j *
        k (gridNode N i) (gridNode N j) * discIterU f k N 0 j := rfl
/-- Inductive step `m + 1` for `ODE.discIterZ`. -/
theorem discIterZ_succ (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (N m i : ℕ) :
    discIterZ f k N (m + 1) i = ∑ j ∈ Finset.range (N + 1),
      (1 / (N : ℝ)) * trapWeight N j *
        k (gridNode N i) (gridNode N j) * discIterU f k N (m + 1) j := rfl

/-- Bridge from `ODE.discIterU` to `intervalIntegral.compositeTrapezoidal` for any function
interpolating `ODE.discIterPhi f k N m` at the grid nodes. -/
theorem discIterU_eq_compositeTrapezoidal (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ)
    {N : ℕ} (hN : 0 < N) (m i : ℕ) {Φ : ℝ → ℝ}
    (hΦ : ∀ j ≤ N, Φ (gridNode N j) = discIterPhi f k N m j) :
    discIterU f k N m i =
      intervalIntegral.compositeTrapezoidal
        (fun t ↦ navierGreen0 (gridNode N i) t * Φ t) 0 1 N := by
  rw [← sum_trapWeight_eq_compositeTrapezoidal _ hN, discIterU_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hΦ j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), mul_assoc]

/-- Bridge from `ODE.discIterV` to `intervalIntegral.compositeTrapezoidal` for any function
interpolating `ODE.discIterPhi f k N m` at the grid nodes. -/
theorem discIterV_eq_compositeTrapezoidal (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ)
    {N : ℕ} (hN : 0 < N) (m i : ℕ) {Φ : ℝ → ℝ}
    (hΦ : ∀ j ≤ N, Φ (gridNode N j) = discIterPhi f k N m j) :
    discIterV f k N m i =
      intervalIntegral.compositeTrapezoidal
        (fun t ↦ navierGreen1 (gridNode N i) t * Φ t) 0 1 N := by
  rw [← sum_trapWeight_eq_compositeTrapezoidal _ hN, discIterV_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hΦ j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), mul_assoc]

/-- Bridge from `ODE.discIterZ` to `intervalIntegral.compositeTrapezoidal` for any function
interpolating `ODE.discIterU f k N m` at the grid nodes. -/
theorem discIterZ_eq_compositeTrapezoidal (f : ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ)
    {N : ℕ} (hN : 0 < N) (m i : ℕ) {U : ℝ → ℝ}
    (hU : ∀ j ≤ N, U (gridNode N j) = discIterU f k N m j) :
    discIterZ f k N m i =
      intervalIntegral.compositeTrapezoidal
        (fun t ↦ k (gridNode N i) t * U t) 0 1 N := by
  rw [← sum_trapWeight_eq_compositeTrapezoidal _ hN, discIterZ_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hU j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), mul_assoc]

end Iterations

/-! ### 6. Example 1 and Example 2 Data Functions -/

section Examples

/-- Integral kernel `k(x, t) = e^x * sin(π t)` for Example 1. -/
@[expose] noncomputable def ex1K (x t : ℝ) : ℝ := Real.exp x * Real.sin (Real.pi * t)
/-- Definitional formula for `Papers.arxiv_2012_11351.ex1K`. -/
theorem ex1K_def (x t : ℝ) : ex1K x t = Real.exp x * Real.sin (Real.pi * t) := rfl

/-- Right-hand nonlinearity `f(x, u, v, z)` for Example 1. -/
@[expose] noncomputable def ex1F (x u v z : ℝ) : ℝ :=
  u ^ 2 * z + u * v - (1 / 2 : ℝ) * Real.exp x * Real.sin (Real.pi * x) ^ 2 +
    Real.pi ^ 4 * Real.sin (Real.pi * x) - (Real.pi / 2) * Real.sin (2 * Real.pi * x)
/-- Definitional formula for `Papers.arxiv_2012_11351.ex1F`. -/
theorem ex1F_def (x u v z : ℝ) :
    ex1F x u v z = u ^ 2 * z + u * v - (1 / 2 : ℝ) * Real.exp x * Real.sin (Real.pi * x) ^ 2 +
      Real.pi ^ 4 * Real.sin (Real.pi * x) - (Real.pi / 2) * Real.sin (2 * Real.pi * x) := rfl

/-- Integral kernel `k(x, t) = sin(π x) * t` for Example 2. -/
@[expose] noncomputable def ex2K (x t : ℝ) : ℝ := Real.sin (Real.pi * x) * t
/-- Definitional formula for `Papers.arxiv_2012_11351.ex2K`. -/
theorem ex2K_def (x t : ℝ) : ex2K x t = Real.sin (Real.pi * x) * t := rfl

/-- Right-hand nonlinearity `f(x, u, v, z) = (2 - u^2) * z + sin(π x)` for Example 2. -/
@[expose] noncomputable def ex2F (x u _v z : ℝ) : ℝ := (2 - u ^ 2) * z + Real.sin (Real.pi * x)
/-- Definitional formula for `Papers.arxiv_2012_11351.ex2F`. -/
theorem ex2F_def (x u v z : ℝ) :
    ex2F x u v z = (2 - u ^ 2) * z + Real.sin (Real.pi * x) := rfl

end Examples

end Papers.arxiv_2012_11351
