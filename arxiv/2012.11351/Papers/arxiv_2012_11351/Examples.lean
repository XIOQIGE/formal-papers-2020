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
public import Papers.arxiv_2012_11351.Discrete
public import Papers.arxiv_2012_11351.Existence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Total Discrete Iterative Error and Numerical Examples for Fourth-Order Navier IDEs

Formalization of Theorem 3.5 (Eq. (28), total grid error combining continuous contraction and
$O(h^2)$ trapezoidal discretization error) and Section 4 Examples 1 and 2 (Eq. (29)) of
`arXiv:2012.11351v1` (`Paper2toArchive.tex`).

## Main declarations

* **Total discrete iterative error (Theorem 3.5)**:
  * `Papers.arxiv_2012_11351.thm4_total_error`: uniform grid error bounds
    `|U_k(x_i) - u(x_i)| ≤ (5 / 384) * p_k * d + C / N^2` and
    `|V_k(x_i) - u'(x_i)| ≤ (1 / 24) * p_k * d + C / N^2` for `i ≤ N` and `N ≥ N₀`.
  * `Papers.arxiv_2012_11351.thm4_m2_counterexample`: genuine $C^2$ problem satisfying every
    hypothesis of Theorem 3.5 with `M_2 = Papers.arxiv_2012_11351.kernelL1Sup k = 0` on which the
    printed coefficient `M_2` in Eq. (28) fails at iteration `0`.
* **Section 4, Example 1 (`Papers.arxiv_2012_11351.ex1K`, `Papers.arxiv_2012_11351.ex1F`)**:
  * `Papers.arxiv_2012_11351.ex1_contDiffOn_k`, `Papers.arxiv_2012_11351.ex1_kernelL1Sup`,
    `Papers.arxiv_2012_11351.ex1_sin_pi_isSol`, `Papers.arxiv_2012_11351.ex1L₀Exact`,
    `Papers.arxiv_2012_11351.ex1L₀Exact_def`, `Papers.arxiv_2012_11351.ex1L₁Exact`,
    `Papers.arxiv_2012_11351.ex1L₁Exact_def`, `Papers.arxiv_2012_11351.ex1L₂Exact`,
    `Papers.arxiv_2012_11351.ex1L₂Exact_def`, `Papers.arxiv_2012_11351.ex1_contDiffOn_f`,
    `Papers.arxiv_2012_11351.ex1_abs_f_le_113`, `Papers.arxiv_2012_11351.ex1_lip_bound`,
    `Papers.arxiv_2012_11351.ex1_q_lt`, `Papers.arxiv_2012_11351.ex1_unique_solution`.
* **Section 4, Example 2 (`ex2K`, `ex2F`, Eq. (29))**:
  * `Papers.arxiv_2012_11351.ex2_contDiffOn_k`, `Papers.arxiv_2012_11351.ex2_kernelL1Sup`,
    `Papers.arxiv_2012_11351.ex2_isFourthOrderNavierIDESol_iff`,
    `Papers.arxiv_2012_11351.ex2L₀Exact`, `Papers.arxiv_2012_11351.ex2L₀Exact_def`,
    `Papers.arxiv_2012_11351.ex2_contDiffOn_f`, `Papers.arxiv_2012_11351.ex2_abs_f_le`,
    `Papers.arxiv_2012_11351.ex2_lip_bound`, `Papers.arxiv_2012_11351.ex2_q_lt`,
    `Papers.arxiv_2012_11351.ex2_existsUnique_solution`.

## Source correspondence

`Paper2toArchive.tex`:
* Theorem 3.5 (Eq. (28), lines 440–455): `Papers.arxiv_2012_11351.thm4_total_error`,
  `Papers.arxiv_2012_11351.thm4_m2_counterexample`.
* Section 4, Example 1 (lines 459–483): `Papers.arxiv_2012_11351.ex1_kernelL1Sup` through
  `Papers.arxiv_2012_11351.ex1_unique_solution`.
* Section 4, Example 2 (Eq. (29), Eq. (30), lines 530–552):
  `Papers.arxiv_2012_11351.ex2_kernelL1Sup` through
  `Papers.arxiv_2012_11351.ex2_existsUnique_solution`.

## Formalization notes

* In Theorem 3.5 (Eq. (28), line 444 of `arXiv:2012.11351v1`), the discrete derivative error
  bound is printed as `‖V_k - u'‖ ≤ M_2 p_k d + O(h^2)` with the kernel norm `M_2` in place of
  the derivative Green's constant `M_1 = 1 / 24` from Eq. (12) and Theorem 3.1
  (`‖u'_m - u'‖ ≤ M_1 p_m d`). When `k = 0`, `M_2 = 0` while the continuous iteration error
  `|v_0(0) - u'(0)|` can remain strictly positive (`thm4_m2_counterexample`).
  `Papers.arxiv_2012_11351.thm4_total_error` establishes the sharp bound with `M_1 = 1 / 24`. Also
  in lines 439 and 454, the proof text cites Theorem 2.2 in place of Theorem 3.1 and Eq. (24) in
  place of Eq. (23).
-/

public section

open Filter MeasureTheory ODE Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2012_11351

/-! ### 1. Theorem 3.5: Total Discrete Iterative Error and Source-Erratum Counterexample -/

section Theorem4

/-- **Theorem 3.5 (Eq. (28), repaired from `M_2` to `M_1 = 1 / 24`)**:
under $C^2$ regularity of `k` on `[0, 1] × [0, 1]` and `f` on
`navierIDEDom M (kernelL1Sup k)`, the box bound `|f| ≤ M`, the same-`x` Lipschitz bound,
and the contraction inequality `q < 1`, for every iteration index `k_iter : ℕ` there exist
`C ≥ 0` and `N₀ > 0` such that for all grids `N ≥ N₀` and nodes `i ≤ N`, the discrete iterates
`discIterU` and `discIterV` approximate the exact solution `u` and its derivative `u'`
within `(5 / 384) * p_{k_iter} * d + C / N^2` and `(1 / 24) * p_{k_iter} * d + C / N^2`. -/
theorem thm4_total_error
    {f : ℝ → ℝ → ℝ → ℝ → ℝ} {k : ℝ → ℝ → ℝ} {M L₀ L₁ L₂ : ℝ}
    (hk_c2 : ContDiffOn ℝ 2 (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hM : 0 < M) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hf_bound : ∀ p ∈ navierIDEDom M (kernelL1Sup k), |f p.1 p.2.1 p.2.2.1 p.2.2.2| ≤ M)
    (hf_lip : ∀ x u₁ v₁ z₁ u₂ v₂ z₂,
      (x, u₁, v₁, z₁) ∈ navierIDEDom M (kernelL1Sup k) →
      (x, u₂, v₂, z₂) ∈ navierIDEDom M (kernelL1Sup k) →
      |f x u₂ v₂ z₂ - f x u₁ v₁ z₁| ≤ L₀ * |u₂ - u₁| + L₁ * |v₂ - v₁| + L₂ * |z₂ - z₁|)
    (hf_c2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (navierIDEDom M (kernelL1Sup k)))
    (hq : L₀ * (5 / 384 : ℝ) + L₁ * (1 / 24 : ℝ) + L₂ * (5 / 384 : ℝ) * kernelL1Sup k < 1)
    (k_iter : ℕ) :
    let u := navierIDESolution hk_c2.continuousOn hM.le hL₀ hL₁ hL₂ hf_c2.continuousOn
      hf_bound hf_lip hq
    let q := L₀ * (5 / 384 : ℝ) + L₁ * (1 / 24 : ℝ) + L₂ * (5 / 384 : ℝ) * kernelL1Sup k
    let d := contIterRadius f k
    ∃ C ≥ 0, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, ∀ i ≤ N,
      |discIterU f k N k_iter i - u (gridNode N i)| ≤
        (5 / 384 : ℝ) * contIterFactor q k_iter * d + C / (N : ℝ) ^ 2 ∧
      |discIterV f k N k_iter i - derivWithin u (Icc 0 1) (gridNode N i)| ≤
        (1 / 24 : ℝ) * contIterFactor q k_iter * d + C / (N : ℝ) ^ 2 := by
  let u := navierIDESolution hk_c2.continuousOn hM.le hL₀ hL₁ hL₂ hf_c2.continuousOn
    hf_bound hf_lip hq
  let q := L₀ * (5 / 384 : ℝ) + L₁ * (1 / 24 : ℝ) + L₂ * (5 / 384 : ℝ) * kernelL1Sup k
  obtain ⟨C, hC, N₀, hN₀, hdisc⟩ :=
    prop3_discIter_error hk_c2 hM hL₀ hL₁ hL₂ hf_bound hf_lip hf_c2 k_iter
  refine ⟨C, hC, N₀, hN₀, fun N hN_ge i hi ↦ ?_⟩
  have hN : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  have hx : gridNode N i ∈ Icc (0 : ℝ) 1 := gridNode_mem_Icc hN hi
  obtain ⟨hcontU, hcontV_eq, hcontV⟩ := thm3_contIter_convergence hk_c2.continuousOn hM hL₀ hL₁ hL₂
    hf_c2.continuousOn hf_bound hf_lip hq k_iter hx
  obtain ⟨_, hdiscU, hdiscV, _, _, _⟩ := hdisc N hN_ge i hi
  constructor
  · calc |discIterU f k N k_iter i - u (gridNode N i)|
        ≤ |discIterU f k N k_iter i - contIterU f k k_iter (gridNode N i)| +
            |contIterU f k k_iter (gridNode N i) - u (gridNode N i)| := abs_sub_le _ _ _
      _ ≤ C / (N : ℝ) ^ 2 + (5 / 384 : ℝ) * contIterFactor q k_iter * contIterRadius f k :=
          add_le_add hdiscU hcontU
      _ = (5 / 384 : ℝ) * contIterFactor q k_iter * contIterRadius f k + C / (N : ℝ) ^ 2 :=
          add_comm _ _
  · rw [← hcontV_eq] at hcontV
    calc |discIterV f k N k_iter i - derivWithin u (Icc 0 1) (gridNode N i)|
        ≤ |discIterV f k N k_iter i - contIterV f k k_iter (gridNode N i)| +
            |contIterV f k k_iter (gridNode N i) - derivWithin u (Icc 0 1) (gridNode N i)| :=
          abs_sub_le _ _ _
      _ ≤ C / (N : ℝ) ^ 2 + (1 / 24 : ℝ) * contIterFactor q k_iter * contIterRadius f k :=
          add_le_add hdiscV hcontV
      _ = (1 / 24 : ℝ) * contIterFactor q k_iter * contIterRadius f k + C / (N : ℝ) ^ 2 :=
          add_comm _ _

/-- **Counterexample to the printed `M_2` coefficient in Theorem 4 (`\eqref{eqthm4}`)**:
for `k(x, t) = 0`, `f(x, u, v, z) = 1 + u`, `M = 2`, `L₀ = 1`, `L₁ = 0`, `L₂ = 0`, every
standing and local hypothesis of Theorem 4 holds and `M_2 = ODE.kernelL1Sup k = 0`, yet at
iteration `0` the discrete derivative error `|V_0(x_i) - u'(x_i)|` cannot be bounded by
`M_2 * p_0 * d + C / N^2` as `N → ∞`. -/
theorem thm4_m2_counterexample :
    let f : ℝ → ℝ → ℝ → ℝ → ℝ := fun _x u _v _z ↦ 1 + u
    let k : ℝ → ℝ → ℝ := fun _x _t ↦ 0
    let M : ℝ := 2
    let L₀ : ℝ := 1
    let L₁ : ℝ := 0
    let L₂ : ℝ := 0
    ∃ (hk_c2 : ContDiffOn ℝ 2 (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
      (hM : 0 < M) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
      (hf_bound : ∀ p ∈ navierIDEDom M (kernelL1Sup k), |f p.1 p.2.1 p.2.2.1 p.2.2.2| ≤ M)
      (hf_lip : ∀ x u₁ v₁ z₁ u₂ v₂ z₂,
        (x, u₁, v₁, z₁) ∈ navierIDEDom M (kernelL1Sup k) →
        (x, u₂, v₂, z₂) ∈ navierIDEDom M (kernelL1Sup k) →
        |f x u₂ v₂ z₂ - f x u₁ v₁ z₁| ≤ L₀ * |u₂ - u₁| + L₁ * |v₂ - v₁| + L₂ * |z₂ - z₁|)
      (hf_c2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
        (navierIDEDom M (kernelL1Sup k)))
      (hq : L₀ * (5 / 384 : ℝ) + L₁ * (1 / 24 : ℝ) + L₂ * (5 / 384 : ℝ) * kernelL1Sup k < 1),
      let u := navierIDESolution hk_c2.continuousOn hM.le hL₀ hL₁ hL₂ hf_c2.continuousOn
        hf_bound hf_lip hq
      let q := L₀ * (5 / 384 : ℝ) + L₁ * (1 / 24 : ℝ) + L₂ * (5 / 384 : ℝ) * kernelL1Sup k
      let d := contIterRadius f k
      kernelL1Sup k = 0 ∧
        ¬ ∃ C ≥ 0, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, ∀ i ≤ N,
          |discIterV f k N 0 i - derivWithin u (Icc 0 1) (gridNode N i)| ≤
            kernelL1Sup k * contIterFactor q 0 * d + C / (N : ℝ) ^ 2 := by
  let f : ℝ → ℝ → ℝ → ℝ → ℝ := fun _x u _v _z ↦ 1 + u
  let k : ℝ → ℝ → ℝ := fun _x _t ↦ 0
  have hk_c2 : ContDiffOn ℝ 2 (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    contDiffOn_const
  have hk0 : kernelL1Sup k = 0 :=
    (kernelL1Sup_eq_zero_iff hk_c2.continuousOn).mpr fun _ _ _ _ ↦ rfl
  have hM : (0 : ℝ) < 2 := by norm_num
  have hf_bound : ∀ p ∈ navierIDEDom 2 (kernelL1Sup k), |f p.1 p.2.1 p.2.2.1 p.2.2.2| ≤ 2 := by
    rintro ⟨_, u, _, _⟩ hp
    obtain ⟨hu0, hu1⟩ := abs_le.mp ((mem_navierIDEDom_iff _ _ _ _ _ _).mp hp).2.2.1
    dsimp only [f]; rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hf_lip : ∀ x u₁ v₁ z₁ u₂ v₂ z₂,
      (x, u₁, v₁, z₁) ∈ navierIDEDom 2 (kernelL1Sup k) →
      (x, u₂, v₂, z₂) ∈ navierIDEDom 2 (kernelL1Sup k) →
      |f x u₂ v₂ z₂ - f x u₁ v₁ z₁| ≤ 1 * |u₂ - u₁| + 0 * |v₂ - v₁| + 0 * |z₂ - z₁| := by
    intro _ u₁ v₁ z₁ u₂ v₂ z₂ _ _
    dsimp only [f]; rw [show (1 + u₂) - (1 + u₁) = u₂ - u₁ by ring]; linarith
  have hf_c2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (navierIDEDom 2 (kernelL1Sup k)) :=
    (by fun_prop : ContDiff ℝ 2 fun p : ℝ × ℝ × ℝ × ℝ ↦ 1 + p.2.1).contDiffOn
  have hq : 1 * (5 / 384 : ℝ) + 0 * (1 / 24 : ℝ) + 0 * (5 / 384 : ℝ) * kernelL1Sup k < 1 := by
    norm_num
  refine ⟨hk_c2, hM, zero_le_one, le_rfl, le_rfl, hf_bound, hf_lip, hf_c2, hq, hk0, ?_⟩
  let u := navierIDESolution hk_c2.continuousOn hM.le zero_le_one le_rfl le_rfl hf_c2.continuousOn
    hf_bound hf_lip hq
  have hsol : IsFourthOrderNavierIDESol f k u :=
    navierIDESolution_isSol hk_c2.continuousOn hM.le zero_le_one le_rfl le_rfl hf_c2.continuousOn
      hf_bound hf_lip hq
  have hu_cont : ContinuousOn u (Icc 0 1) :=
    ((isFourthOrderNavierIDESol_iff f k u).mp hsol).1.continuousOn
  obtain ⟨u_pos, hsol_pos, hbd_pos, hstrict_pos⟩ :=
    (thm2_positivity_sharp hk_c2.continuousOn hM zero_le_one le_rfl le_rfl
      (hf_c2.continuousOn.mono (navierIDEPosDom_subset_navierIDEDom _ _))
      (fun ⟨_, u₀, _, _⟩ hp ↦ by
        rw [mem_navierIDEPosDom_iff] at hp
        dsimp only [f]; exact ⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2.1]⟩)
      ⟨0, left_mem_Icc.mpr zero_le_one, by norm_num [f]⟩
      (fun x u₁ v₁ z₁ u₂ v₂ z₂ h₁ h₂ ↦ hf_lip x u₁ v₁ z₁ u₂ v₂ z₂
        (navierIDEPosDom_subset_navierIDEDom _ _ h₁) (navierIDEPosDom_subset_navierIDEDom _ _ h₂))
      hq).1
  have heq_pos : EqOn u_pos u (Icc 0 1) :=
    navierIDESolution_unique hk_c2.continuousOn hM.le zero_le_one le_rfl le_rfl hf_c2.continuousOn
      hf_bound hf_lip hq hsol_pos fun x hx ↦
        ⟨by rw [abs_of_nonneg (hbd_pos x hx).1]; exact (hbd_pos x hx).2.1, (hbd_pos x hx).2.2⟩
  have hu_nn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ u s := fun s hs ↦ heq_pos hs ▸ (hbd_pos s hs).1
  have hhalf_icc : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hu_half : 0 < u (1 / 2) :=
    heq_pos hhalf_icc ▸ hstrict_pos (1 / 2) ⟨by norm_num, by norm_num⟩
  let ψ : ℝ → ℝ := fun s ↦ 1 + u s
  have hψ_cont : ContinuousOn ψ (Icc 0 1) := continuousOn_const.add hu_cont
  have hu_green : EqOn u (navierGreenOp ψ) (Icc 0 1) :=
    (isNavierBVPSol_iff_eqOn_navierGreenOp hψ_cont).mp
      ((isFourthOrderNavierIDESol_iff_Icc hψ_cont).mp hsol)
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hdu0 : derivWithin u (Icc 0 1) 0 = navierGreenDerivOp ψ 0 :=
    (derivWithin_congr hu_green (hu_green h0_mem)).trans (derivWithin_navierGreenOp hψ_cont h0_mem)
  have hv0 : contIterV f k 0 0 = navierGreenDerivOp (fun _ ↦ 1) 0 := by
    simpa only [f, add_zero] using contIterV_zero f k 0
  have hdiff_eq : derivWithin u (Icc 0 1) 0 - contIterV f k 0 0 =
      ∫ s in (0 : ℝ)..1, navierGreen1 0 s * u s := by
    rw [hdu0, hv0, ← navierGreenDerivOp_sub (hψ_cont.intervalIntegrable_of_Icc zero_le_one)
      intervalIntegrable_const 0, navierGreenDerivOp_apply]
    exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [ψ]; ring
  have hg_cont : ContinuousOn (fun s ↦ navierGreen1 0 s * u s) (Icc 0 1) :=
    (continuous_navierGreen1.comp (continuous_const.prodMk continuous_id)).continuousOn.mul hu_cont
  have hg_nn : ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ navierGreen1 0 s * u s := fun s hs ↦ by
    have hs_icc := Ioc_subset_Icc_self hs
    rw [navierGreen1_zero_left hs_icc.1]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs_icc.1)
      (sub_nonneg.mpr hs_icc.2)) (by linarith [hs_icc.2])) (hu_nn s hs_icc)
  have hg_half : 0 < navierGreen1 0 (1 / 2) * u (1 / 2) := by
    rw [navierGreen1_zero_left hhalf_icc.1]; exact mul_pos (by norm_num) hu_half
  have hδ_pos : 0 < derivWithin u (Icc 0 1) 0 - contIterV f k 0 0 := by
    rw [hdiff_eq]
    simpa only [intervalIntegral.integral_zero] using
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
        continuousOn_const hg_cont hg_nn ⟨1 / 2, hhalf_icc, hg_half⟩
  obtain ⟨C₁, _, N₁, hN₁, hdisc⟩ :=
    prop3_discIter_error hk_c2 hM zero_le_one le_rfl le_rfl hf_bound hf_lip hf_c2 0
  rintro ⟨C₂, _, N₂, _, hbad⟩
  let δ : ℝ := derivWithin u (Icc 0 1) 0 - contIterV f k 0 0
  obtain ⟨K, hK⟩ := exists_nat_gt ((C₁ + C₂) / δ)
  let N : ℕ := max (max N₁ N₂) (max 1 K)
  have hN_ge₁ : N₁ ≤ N := (le_max_left N₁ N₂).trans (le_max_left _ _)
  have hN_ge₂ : N₂ ≤ N := (le_max_right N₁ N₂).trans (le_max_left _ _)
  have hN_pos : 0 < N := lt_of_lt_of_le hN₁ hN_ge₁
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (le_max_left 1 K).trans (le_max_right _ _)
  have hK_le_N : (K : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (le_max_right 1 K).trans (le_max_right _ _)
  have hnode0 : gridNode N 0 = 0 :=
    (gridNode_def N 0).trans (intervalIntegral.trapezoidalNode_zero 0 1 N)
  have hv_disc := (hdisc N hN_ge₁ 0 (Nat.zero_le N)).2.2.1
  have hv_bad := hbad N hN_ge₂ 0 (Nat.zero_le N)
  rw [hnode0] at hv_disc hv_bad
  have hv_bad' : |discIterV f k N 0 0 - derivWithin u (Icc 0 1) 0| ≤ C₂ / (N : ℝ) ^ 2 :=
    hv_bad.trans_eq (by rw [show kernelL1Sup (fun _x _t ↦ 0) = 0 from hk0,
      zero_mul, zero_mul, zero_add])
  have hsum_le : δ ≤ (C₁ + C₂) / (N : ℝ) ^ 2 := by
    calc δ ≤ |derivWithin u (Icc 0 1) 0 - contIterV f k 0 0| := le_abs_self _
      _ ≤ |discIterV f k N 0 0 - derivWithin u (Icc 0 1) 0| +
            |discIterV f k N 0 0 - contIterV f k 0 0| := by
          rw [abs_sub_comm (discIterV f k N 0 0)]; exact abs_sub_le _ _ _
      _ ≤ C₂ / (N : ℝ) ^ 2 + C₁ / (N : ℝ) ^ 2 := add_le_add hv_bad' hv_disc
      _ = (C₁ + C₂) / (N : ℝ) ^ 2 := by ring
  have hlt : (C₁ + C₂) / δ < (N : ℝ) ^ 2 := hK.trans_le (hK_le_N.trans (by nlinarith))
  linarith [((div_lt_iff₀ hδ_pos).mp hlt).trans_eq (mul_comm _ _),
    (le_div_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hN_pos))).mp hsum_le]

end Theorem4

/-! ### 2. Auxiliary Trigonometric and Polynomial Integrals -/

section AuxIntegrals

private lemma hasDerivAt_mul_const_left (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * s) c t :=
  ((hasDerivAt_const t c).mul (hasDerivAt_id t)).congr_deriv (by ring)

private lemma hasDerivAt_sin_pi_mul (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (Real.pi * s)) (Real.pi * Real.cos (Real.pi * t)) t :=
  ((Real.hasDerivAt_sin (Real.pi * t)).comp t (hasDerivAt_mul_const_left Real.pi t)).congr_deriv
    (by ring)

private lemma hasDerivAt_cos_pi_mul (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (Real.pi * s)) (-(Real.pi * Real.sin (Real.pi * t))) t :=
  ((Real.hasDerivAt_cos (Real.pi * t)).comp t (hasDerivAt_mul_const_left Real.pi t)).congr_deriv
    (by ring)

private lemma integral_sin_pi : ∫ t in (0 : ℝ)..1, Real.sin (Real.pi * t) = 2 / Real.pi := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ -Real.cos (Real.pi * s) / Real.pi) (Real.sin (Real.pi * t)) t := by
    intro t _
    exact ((hasDerivAt_cos_pi_mul t).neg.div_const Real.pi).congr_deriv (by field_simp)
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.sin (Real.pi * t)) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.sin (Real.pi * t)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_one, mul_zero, Real.cos_pi, Real.cos_zero]
  ring

private lemma integral_sin_pi_sq :
    ∫ t in (0 : ℝ)..1, Real.sin (Real.pi * t) ^ 2 = (1 / 2 : ℝ) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let F : ℝ → ℝ := fun s ↦ s / 2 - Real.sin (2 * Real.pi * s) / (4 * Real.pi)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (Real.sin (Real.pi * t) ^ 2) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2 : ℝ) t :=
      ((hasDerivAt_id t).div_const 2).congr_deriv (by ring)
    have h2_in : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t :=
      hasDerivAt_mul_const_left (2 * Real.pi) t
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s) / (4 * Real.pi))
        (Real.cos (2 * Real.pi * t) / 2) t := by
      refine (((Real.hasDerivAt_sin (2 * Real.pi * t)).comp t h2_in).div_const
        (4 * Real.pi)).congr_deriv ?_
      field_simp; ring
    refine (h1.sub h2).congr_deriv ?_
    have hcos : Real.cos (2 * Real.pi * t) = 1 - 2 * Real.sin (Real.pi * t) ^ 2 := by
      rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.cos_two_mul', Real.cos_sq']
      ring
    rw [hcos]; ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.sin (Real.pi * t) ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.sin (Real.pi * t) ^ 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [mul_one, mul_zero, Real.sin_two_pi, Real.sin_zero]
  ring

private lemma integral_id_zero_one : ∫ t in (0 : ℝ)..1, t = (1 / 2 : ℝ) := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := fun t _ ↦
    ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (continuous_id.intervalIntegrable 0 1)]
  norm_num

end AuxIntegrals

/-! ### 3. Section 4, Example 1: Exact Sinusoidal Solution and Contraction Verification -/

section Example1

/-- Joint $C^2$ regularity of `ODE.ex1K` on `[0, 1] × [0, 1]`. -/
theorem ex1_contDiffOn_k :
    ContDiffOn ℝ 2 (Function.uncurry ex1K) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  have hEq : Function.uncurry ex1K = fun p : ℝ × ℝ ↦ Real.exp p.1 * Real.sin (Real.pi * p.2) := by
    ext ⟨x, t⟩; exact ex1K_def x t
  rw [hEq]
  exact (by fun_prop : ContDiff ℝ 2 fun p : ℝ × ℝ ↦
    Real.exp p.1 * Real.sin (Real.pi * p.2)).contDiffOn

/-- Exact kernel $L^\infty$–$L^1$ norm `M_2 = 2 * e / π` for Example 1 (`ODE.ex1K`). -/
theorem ex1_kernelL1Sup : kernelL1Sup ex1K = 2 * Real.exp 1 / Real.pi := by
  have hslice : ∀ x : ℝ, ∫ t in (0 : ℝ)..1, |ex1K x t| = 2 * Real.exp x / Real.pi := fun x ↦ by
    have hcongr : ∫ t in (0 : ℝ)..1, |ex1K x t| =
        ∫ t in (0 : ℝ)..1, Real.exp x * Real.sin (Real.pi * t) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        have ht' : t ∈ Icc (0 : ℝ) 1 := uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht
        have hsin_nn : 0 ≤ Real.sin (Real.pi * t) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht'.1)
            (mul_le_of_le_one_right Real.pi_pos.le ht'.2)
        rw [ex1K_def, abs_of_nonneg (mul_nonneg (Real.exp_pos x).le hsin_nn)]
    rw [hcongr, intervalIntegral.integral_const_mul, integral_sin_pi]
    ring
  rw [kernelL1Sup_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, 0, left_mem_Icc.mpr zero_le_one, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [hslice x]
    have hexp : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.mpr hx.2
    exact div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le
  · refine le_csSup (bddAbove_kernelL1Norm ex1_contDiffOn_k.continuousOn)
      ⟨1, right_mem_Icc.mpr zero_le_one, ?_⟩
    exact hslice 1

/-- Exact solution verification for Example 1: `u(x) = sin(π x)` satisfies
`ODE.IsFourthOrderNavierIDESol ODE.ex1F ODE.ex1K`. -/
theorem ex1_sin_pi_isSol :
    IsFourthOrderNavierIDESol ex1F ex1K (fun x ↦ Real.sin (Real.pi * x)) := by
  let u : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * x)
  have hu_cd : ContDiff ℝ 4 u := by fun_prop
  have hu1 : ∀ t, deriv u t = Real.pi * Real.cos (Real.pi * t) := fun t ↦
    (hasDerivAt_sin_pi_mul t).deriv
  have hu2 : ∀ t, iteratedDeriv 2 u t = -(Real.pi ^ 2 * Real.sin (Real.pi * t)) := fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hu1]
    exact (((hasDerivAt_cos_pi_mul t).const_mul Real.pi).congr_deriv (by ring)).deriv
  have hu3 : ∀ t, iteratedDeriv 3 u t = -(Real.pi ^ 3 * Real.cos (Real.pi * t)) := fun t ↦ by
    rw [iteratedDeriv_succ, funext hu2]
    exact ((((hasDerivAt_sin_pi_mul t).const_mul (Real.pi ^ 2)).neg).congr_deriv (by ring)).deriv
  have hu4 : ∀ t, iteratedDeriv 4 u t = Real.pi ^ 4 * Real.sin (Real.pi * t) := fun t ↦ by
    rw [iteratedDeriv_succ, funext hu3]
    exact ((((hasDerivAt_cos_pi_mul t).const_mul (Real.pi ^ 3)).neg).congr_deriv (by ring)).deriv
  have hud := uniqueDiffOn_Icc (zero_lt_one (α := ℝ))
  have h2_within : ∀ t ∈ Icc (0 : ℝ) 1,
      iteratedDerivWithin 2 u (Icc 0 1) t = -(Real.pi ^ 2 * Real.sin (Real.pi * t)) :=
    fun t ht ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv hud (hu_cd.contDiffAt.of_le (by norm_num)) ht,
        hu2 t]
  rw [isFourthOrderNavierIDESol_iff]
  refine ⟨hu_cd.contDiffOn, ?_, ?_, ?_, ?_, fun x _ ↦ ?_⟩
  · simp
  · simp
  · rw [h2_within 0 (left_mem_Icc.mpr zero_le_one)]; simp
  · rw [h2_within 1 (right_mem_Icc.mpr zero_le_one)]; simp
  · have hint : ∫ t in (0 : ℝ)..1, ex1K x t * u t = (1 / 2 : ℝ) * Real.exp x := by
      have hcongr : (fun t : ℝ ↦ ex1K x t * u t) =
          fun t : ℝ ↦ Real.exp x * Real.sin (Real.pi * t) ^ 2 := by
        ext t; dsimp only [u]; rw [ex1K_def]; ring
      rw [hcongr, intervalIntegral.integral_const_mul, integral_sin_pi_sq]
      ring
    have hsin2 : Real.sin (2 * Real.pi * x) =
        2 * Real.sin (Real.pi * x) * Real.cos (Real.pi * x) := by
      rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.sin_two_mul]
    rw [hu4 x, hu1 x, hint, ex1F_def, hsin2]
    change Real.pi ^ 4 * Real.sin (Real.pi * x) =
      Real.sin (Real.pi * x) ^ 2 * (1 / 2 * Real.exp x) +
        Real.sin (Real.pi * x) * (Real.pi * Real.cos (Real.pi * x)) -
        1 / 2 * Real.exp x * Real.sin (Real.pi * x) ^ 2 +
        Real.pi ^ 4 * Real.sin (Real.pi * x) -
        Real.pi / 2 * (2 * Real.sin (Real.pi * x) * Real.cos (Real.pi * x))
    ring

/-- Exact Lipschitz constant `L₀` for Example 1 on `D_{113}` (`≈ 12.2010`). -/
@[expose] noncomputable def ex1L₀Exact : ℝ :=
  2 * ((5 / 384 : ℝ) * 113) * ((5 / 384 : ℝ) * (2 * Real.exp 1 / Real.pi) * 113) +
    (1 / 24 : ℝ) * 113
/-- Definitional formula for `ODE.ex1L₀Exact`. -/
theorem ex1L₀Exact_def :
    ex1L₀Exact =
      2 * ((5 / 384 : ℝ) * 113) * ((5 / 384 : ℝ) * (2 * Real.exp 1 / Real.pi) * 113) +
        (1 / 24 : ℝ) * 113 := rfl

/-- Exact Lipschitz constant `L₁ = (5 / 384) * 113` for Example 1 on `D_{113}` (`≈ 1.4714`). -/
@[expose] noncomputable def ex1L₁Exact : ℝ := (5 / 384 : ℝ) * 113
/-- Definitional formula for `ODE.ex1L₁Exact`. -/
theorem ex1L₁Exact_def : ex1L₁Exact = (5 / 384 : ℝ) * 113 := rfl

/-- Exact Lipschitz constant `L₂ = ((5 / 384) * 113)^2` for Example 1 on `D_{113}` (`≈ 2.1649`). -/
@[expose] noncomputable def ex1L₂Exact : ℝ := ((5 / 384 : ℝ) * 113) ^ 2
/-- Definitional formula for `ODE.ex1L₂Exact`. -/
theorem ex1L₂Exact_def : ex1L₂Exact = ((5 / 384 : ℝ) * 113) ^ 2 := rfl

private lemma ex1_two_exp_div_pi_lt :
    2 * Real.exp 1 / Real.pi < 2 * 2.7182818286 / 3.1415 := by
  have hexp : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpi : 3.1415 < Real.pi := Real.pi_gt_d4
  rw [div_lt_div_iff₀ Real.pi_pos (by norm_num)]
  nlinarith [Real.exp_pos 1]

/-- $C^2$ regularity of `ODE.ex1F` on `ODE.navierIDEDom 113 (ODE.kernelL1Sup ODE.ex1K)`. -/
theorem ex1_contDiffOn_f :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ × ℝ ↦ ex1F p.1 p.2.1 p.2.2.1 p.2.2.2)
      (navierIDEDom 113 (kernelL1Sup ex1K)) := by
  have hEq : (fun p : ℝ × ℝ × ℝ × ℝ ↦ ex1F p.1 p.2.1 p.2.2.1 p.2.2.2) =
      fun p : ℝ × ℝ × ℝ × ℝ ↦
        p.2.1 ^ 2 * p.2.2.2 + p.2.1 * p.2.2.1 -
          (1 / 2 : ℝ) * Real.exp p.1 * Real.sin (Real.pi * p.1) ^ 2 +
          Real.pi ^ 4 * Real.sin (Real.pi * p.1) -
          (Real.pi / 2) * Real.sin (2 * Real.pi * p.1) := by
    ext ⟨x, u, v, z⟩; exact ex1F_def x u v z
  rw [hEq]
  exact (by fun_prop : ContDiff ℝ 2 _).contDiffOn

/-- Box bound `|ex1F(x, u, v, z)| ≤ 113` on `D_{113}` for Example 1 (lines 475–478). -/
theorem ex1_abs_f_le_113 :
    ∀ p ∈ navierIDEDom 113 (kernelL1Sup ex1K), |ex1F p.1 p.2.1 p.2.2.1 p.2.2.2| ≤ 113 := by
  rintro ⟨x, u, v, z⟩ hp
  rw [mem_navierIDEDom_iff, ex1_kernelL1Sup] at hp
  rcases hp with ⟨_, hx1, hu, hv, hz⟩
  have hexp_x : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.mpr hx1
  have hexp_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hM2_lt : 2 * Real.exp 1 / Real.pi < 2 * 2.7182818286 / 3.1415 := ex1_two_exp_div_pi_lt
  have hsin_sq : Real.sin (Real.pi * x) ^ 2 ≤ 1 := by
    have hs := Real.abs_sin_le_one (Real.pi * x)
    nlinarith [abs_nonneg (Real.sin (Real.pi * x)), sq_abs (Real.sin (Real.pi * x))]
  have hu2 : u ^ 2 ≤ ((5 / 384 : ℝ) * 113) ^ 2 := by
    nlinarith [abs_nonneg u, sq_abs u]
  have ht1 : |u ^ 2 * z| ≤
      ((5 / 384 : ℝ) * 113) ^ 2 * ((5 / 384 : ℝ) * (2 * Real.exp 1 / Real.pi) * 113) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg u)]
    exact mul_le_mul hu2 hz (abs_nonneg z) (by positivity)
  have ht2 : |u * v| ≤ ((5 / 384 : ℝ) * 113) * ((1 / 24 : ℝ) * 113) := by
    rw [abs_mul]
    exact mul_le_mul hu hv (abs_nonneg v) (by positivity)
  have ht3 : |(1 / 2 : ℝ) * Real.exp x * Real.sin (Real.pi * x) ^ 2| ≤ Real.exp 1 / 2 := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos x).le) (sq_nonneg _))]
    nlinarith [Real.exp_pos x]
  have ht4 : |Real.pi ^ 4 * Real.sin (Real.pi * x)| ≤ Real.pi ^ 4 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi ^ 4)]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)).trans_eq (mul_one _)
  have ht5 : |(Real.pi / 2) * Real.sin (2 * Real.pi * x)| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 2)]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)).trans_eq (mul_one _)
  have hpi4 : Real.pi ^ 4 < 3.1416 ^ 4 := pow_lt_pow_left₀ hpi_lt hpi_pos.le (by norm_num)
  rw [ex1F_def]
  have htri : ∀ a b c d e : ℝ, |a + b - c + d - e| ≤ |a| + |b| + |c| + |d| + |e| := by
    intro a b c d e; simp only [sub_eq_add_neg]
    linarith [abs_add_le (a + b + -c + d) (-e), abs_add_le (a + b + -c) d,
      abs_add_le (a + b) (-c), abs_add_le a b, abs_neg c, abs_neg e]
  have hf_tri := htri (u ^ 2 * z) (u * v) ((1 / 2 : ℝ) * Real.exp x * Real.sin (Real.pi * x) ^ 2)
    (Real.pi ^ 4 * Real.sin (Real.pi * x)) ((Real.pi / 2) * Real.sin (2 * Real.pi * x))
  nlinarith

/-- Same-`x` Lipschitz estimate for `ODE.ex1F` on `D_{113}` with constants
`(ODE.ex1L₀Exact, ODE.ex1L₁Exact, ODE.ex1L₂Exact)`. -/
theorem ex1_lip_bound :
    ∀ x u₁ v₁ z₁ u₂ v₂ z₂,
      (x, u₁, v₁, z₁) ∈ navierIDEDom 113 (kernelL1Sup ex1K) →
      (x, u₂, v₂, z₂) ∈ navierIDEDom 113 (kernelL1Sup ex1K) →
      |ex1F x u₂ v₂ z₂ - ex1F x u₁ v₁ z₁| ≤
        ex1L₀Exact * |u₂ - u₁| + ex1L₁Exact * |v₂ - v₁| + ex1L₂Exact * |z₂ - z₁| := by
  intro x u₁ v₁ z₁ u₂ v₂ z₂ hp₁ hp₂
  rw [mem_navierIDEDom_iff, ex1_kernelL1Sup] at hp₁ hp₂
  rcases hp₁ with ⟨_, _, hu₁, hv₁, hz₁⟩
  rcases hp₂ with ⟨_, _, hu₂, _, _⟩
  have hsplit : ex1F x u₂ v₂ z₂ - ex1F x u₁ v₁ z₁ =
      ((u₂ + u₁) * z₁ + v₁) * (u₂ - u₁) + u₂ * (v₂ - v₁) + u₂ ^ 2 * (z₂ - z₁) := by
    rw [ex1F_def, ex1F_def]; ring
  have hc₀ : |(u₂ + u₁) * z₁ + v₁| ≤ ex1L₀Exact := by
    rw [ex1L₀Exact_def]
    have hsum : |u₂ + u₁| ≤ 2 * ((5 / 384 : ℝ) * 113) := by
      linarith [abs_add_le u₂ u₁]
    have hprod : |(u₂ + u₁) * z₁| ≤
        (2 * ((5 / 384 : ℝ) * 113)) * ((5 / 384 : ℝ) * (2 * Real.exp 1 / Real.pi) * 113) := by
      rw [abs_mul]
      exact mul_le_mul hsum hz₁ (abs_nonneg z₁) (by positivity)
    linarith [abs_add_le ((u₂ + u₁) * z₁) v₁]
  have hc₁ : |u₂| ≤ ex1L₁Exact := by rw [ex1L₁Exact_def]; exact hu₂
  have hc₂ : |u₂ ^ 2| ≤ ex1L₂Exact := by
    rw [ex1L₂Exact_def, abs_of_nonneg (sq_nonneg u₂)]
    nlinarith [abs_nonneg u₂, sq_abs u₂]
  rw [hsplit]
  calc |((u₂ + u₁) * z₁ + v₁) * (u₂ - u₁) + u₂ * (v₂ - v₁) + u₂ ^ 2 * (z₂ - z₁)|
      ≤ |((u₂ + u₁) * z₁ + v₁) * (u₂ - u₁) + u₂ * (v₂ - v₁)| + |u₂ ^ 2 * (z₂ - z₁)| :=
        abs_add_le _ _
    _ ≤ |((u₂ + u₁) * z₁ + v₁) * (u₂ - u₁)| + |u₂ * (v₂ - v₁)| + |u₂ ^ 2 * (z₂ - z₁)| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ = |(u₂ + u₁) * z₁ + v₁| * |u₂ - u₁| + |u₂| * |v₂ - v₁| + |u₂ ^ 2| * |z₂ - z₁| := by
        rw [abs_mul, abs_mul, abs_mul]
    _ ≤ ex1L₀Exact * |u₂ - u₁| + ex1L₁Exact * |v₂ - v₁| + ex1L₂Exact * |z₂ - z₁| :=
        add_le_add (add_le_add
          (mul_le_mul_of_nonneg_right hc₀ (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hc₁ (abs_nonneg _)))
          (mul_le_mul_of_nonneg_right hc₂ (abs_nonneg _))

/-- Contraction factor estimate `q < 0.2690` (hence `q < 1`) for Example 1 (line 480). -/
theorem ex1_q_lt :
    ex1L₀Exact * (5 / 384 : ℝ) + ex1L₁Exact * (1 / 24 : ℝ) +
      ex1L₂Exact * (5 / 384 : ℝ) * kernelL1Sup ex1K < 0.2690 := by
  rw [ex1_kernelL1Sup, ex1L₀Exact_def, ex1L₁Exact_def, ex1L₂Exact_def]
  have hM2_lt : 2 * Real.exp 1 / Real.pi < 2 * 2.7182818286 / 3.1415 := ex1_two_exp_div_pi_lt
  linarith

private lemma ex1L₀Exact_nonneg : 0 ≤ ex1L₀Exact := by
  rw [ex1L₀Exact_def]
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- **Example 1 main theorem (lines 459–483)**: `u₀(x) = sin(π x)` solves the Example 1 Navier IDE,
every $C^4[0, 1]$ solution `u` satisfying the `M = 113` box bounds
`|u(x)| ≤ (5 / 384) * 113` and `|u'(x)| ≤ (1 / 24) * 113` on `[0, 1]` agrees with `sin(π x)` on
`[0, 1]` and satisfies `|u(x)| ≤ 1.4714` and `|u'(x)| ≤ 4.7084`, and `ODE.thm4_total_error`
furnishes the $O(p_k d + N^{-2})$ discrete iterative error bounds for `(ODE.ex1F, ODE.ex1K)`
against both `ODE.navierIDESolution` and `sin(π x)`. -/
theorem ex1_unique_solution :
    let u₀ : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * x)
    let q : ℝ := ex1L₀Exact * (5 / 384 : ℝ) + ex1L₁Exact * (1 / 24 : ℝ) +
      ex1L₂Exact * (5 / 384 : ℝ) * kernelL1Sup ex1K
    let d : ℝ := contIterRadius ex1F ex1K
    IsFourthOrderNavierIDESol ex1F ex1K u₀ ∧
      (∀ u : ℝ → ℝ, IsFourthOrderNavierIDESol ex1F ex1K u →
        (∀ x ∈ Icc (0 : ℝ) 1,
          |u x| ≤ (5 / 384 : ℝ) * 113 ∧
            |derivWithin u (Icc 0 1) x| ≤ (1 / 24 : ℝ) * 113) →
        EqOn u u₀ (Icc 0 1) ∧
          ∀ x ∈ Icc (0 : ℝ) 1,
            |u x| ≤ 1.4714 ∧ |derivWithin u (Icc 0 1) x| ≤ 4.7084) ∧
      (∀ k_iter : ℕ, ∃ C ≥ 0, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, ∀ i ≤ N,
        |discIterU ex1F ex1K N k_iter i - u₀ (gridNode N i)| ≤
          (5 / 384 : ℝ) * contIterFactor q k_iter * d + C / (N : ℝ) ^ 2 ∧
        |discIterV ex1F ex1K N k_iter i - derivWithin u₀ (Icc 0 1) (gridNode N i)| ≤
          (1 / 24 : ℝ) * contIterFactor q k_iter * d + C / (N : ℝ) ^ 2) := by
  let u₀ : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * x)
  have hM : (0 : ℝ) < 113 := by norm_num
  have hL₁ : 0 ≤ ex1L₁Exact := by rw [ex1L₁Exact_def]; norm_num
  have hL₂ : 0 ≤ ex1L₂Exact := by rw [ex1L₂Exact_def]; positivity
  have hq1 : ex1L₀Exact * (5 / 384 : ℝ) + ex1L₁Exact * (1 / 24 : ℝ) +
      ex1L₂Exact * (5 / 384 : ℝ) * kernelL1Sup ex1K < 1 :=
    ex1_q_lt.trans (by norm_num)
  have hu₀_bd : ∀ x ∈ Icc (0 : ℝ) 1,
      |u₀ x| ≤ (5 / 384 : ℝ) * 113 ∧
        |derivWithin u₀ (Icc 0 1) x| ≤ (1 / 24 : ℝ) * 113 := by
    intro x hx
    have hdu₀ : derivWithin u₀ (Icc 0 1) x = Real.pi * Real.cos (Real.pi * x) :=
      (hasDerivAt_sin_pi_mul x).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc (zero_lt_one (α := ℝ)) x hx)
    refine ⟨(Real.abs_sin_le_one (Real.pi * x)).trans (by norm_num), ?_⟩
    rw [hdu₀, abs_mul, abs_of_nonneg Real.pi_pos.le]
    have hc := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (Real.pi * x)) Real.pi_pos.le
    linarith [Real.pi_lt_d4]
  have huniq := (thm1_existence_uniqueness ex1_contDiffOn_k.continuousOn hM
    ex1L₀Exact_nonneg hL₁ hL₂ ex1_contDiffOn_f.continuousOn ex1_abs_f_le_113
    ex1_lip_bound hq1).2
  refine ⟨ex1_sin_pi_isSol, fun u hsol hbd ↦ ⟨huniq u u₀ hsol hbd ex1_sin_pi_isSol hu₀_bd,
    fun x hx ↦ ⟨(hbd x hx).1.trans (by norm_num), (hbd x hx).2.trans (by norm_num)⟩⟩,
    fun k_iter ↦ ?_⟩
  let u_sol := navierIDESolution ex1_contDiffOn_k.continuousOn hM.le ex1L₀Exact_nonneg hL₁ hL₂
    ex1_contDiffOn_f.continuousOn ex1_abs_f_le_113 ex1_lip_bound hq1
  have heq_sol : EqOn u₀ u_sol (Icc 0 1) :=
    navierIDESolution_unique ex1_contDiffOn_k.continuousOn hM.le ex1L₀Exact_nonneg hL₁ hL₂
      ex1_contDiffOn_f.continuousOn ex1_abs_f_le_113 ex1_lip_bound hq1 ex1_sin_pi_isSol hu₀_bd
  obtain ⟨C, hC, N₀, hN₀, herr⟩ := thm4_total_error ex1_contDiffOn_k hM ex1L₀Exact_nonneg hL₁ hL₂
    ex1_abs_f_le_113 ex1_lip_bound ex1_contDiffOn_f hq1 k_iter
  refine ⟨C, hC, N₀, hN₀, fun N hN_ge i hi ↦ ?_⟩
  have hx : gridNode N i ∈ Icc (0 : ℝ) 1 := gridNode_mem_Icc (lt_of_lt_of_le hN₀ hN_ge) hi
  have hdu : derivWithin u₀ (Icc 0 1) (gridNode N i) =
      derivWithin u_sol (Icc 0 1) (gridNode N i) :=
    derivWithin_congr heq_sol (heq_sol hx)
  have hu₀_eq : Real.sin (Real.pi * gridNode N i) = u_sol (gridNode N i) := heq_sol hx
  dsimp only [u₀] at hdu ⊢
  rw [hu₀_eq, hdu]
  exact herr N hN_ge i hi

end Example1

/-! ### 4. Section 4, Example 2: Wang's Nonlinear Integro-Differential BVP (`\eqref{eq:E1}`) -/

section Example2

/-- Joint $C^2$ regularity of `ODE.ex2K` on `[0, 1] × [0, 1]`. -/
theorem ex2_contDiffOn_k :
    ContDiffOn ℝ 2 (Function.uncurry ex2K) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  have hEq : Function.uncurry ex2K = fun p : ℝ × ℝ ↦ Real.sin (Real.pi * p.1) * p.2 := by
    ext ⟨x, t⟩; exact ex2K_def x t
  rw [hEq]
  exact (by fun_prop : ContDiff ℝ 2 fun p : ℝ × ℝ ↦
    Real.sin (Real.pi * p.1) * p.2).contDiffOn

/-- Exact kernel $L^\infty$–$L^1$ norm `M_2 = 1 / 2` for Example 2 (`ODE.ex2K`, line 543). -/
theorem ex2_kernelL1Sup : kernelL1Sup ex2K = 1 / 2 := by
  have hslice : ∀ x ∈ Icc (0 : ℝ) 1,
      ∫ t in (0 : ℝ)..1, |ex2K x t| = Real.sin (Real.pi * x) * (1 / 2 : ℝ) := by
    intro x hx
    have hsin_nn : 0 ≤ Real.sin (Real.pi * x) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx.1)
        (mul_le_of_le_one_right Real.pi_pos.le hx.2)
    have hcongr : ∫ t in (0 : ℝ)..1, |ex2K x t| =
        ∫ t in (0 : ℝ)..1, Real.sin (Real.pi * x) * t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        have ht' : t ∈ Icc (0 : ℝ) 1 := uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht
        rw [ex2K_def, abs_of_nonneg (mul_nonneg hsin_nn ht'.1)]
    rw [hcongr, intervalIntegral.integral_const_mul, integral_id_zero_one]
  rw [kernelL1Sup_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, 0, left_mem_Icc.mpr zero_le_one, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [hslice x hx]
    linarith [Real.sin_le_one (Real.pi * x)]
  · refine le_csSup (bddAbove_kernelL1Norm ex2_contDiffOn_k.continuousOn)
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    dsimp only
    rw [hslice (1 / 2) ⟨by norm_num, by norm_num⟩,
      show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    ring

/-- Equivalence between `ODE.IsFourthOrderNavierIDESol ODE.ex2F ODE.ex2K u` and the explicit
fourth-order Navier boundary value problem `\eqref{eq:E1}` of Example 2 (lines 531–542). -/
theorem ex2_isFourthOrderNavierIDESol_iff (u : ℝ → ℝ) :
    IsFourthOrderNavierIDESol ex2F ex2K u ↔
      ContDiffOn ℝ 4 u (Icc 0 1) ∧ u 0 = 0 ∧ u 1 = 0 ∧
        iteratedDerivWithin 2 u (Icc 0 1) 0 = 0 ∧ iteratedDerivWithin 2 u (Icc 0 1) 1 = 0 ∧
        ∀ x ∈ Ioo (0 : ℝ) 1,
          iteratedDeriv 4 u x =
            Real.sin (Real.pi * x) * ((2 - u x ^ 2) * (∫ t in (0 : ℝ)..1, t * u t) + 1) := by
  rw [isFourthOrderNavierIDESol_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  have hint : ∫ t in (0 : ℝ)..1, ex2K x t * u t =
      Real.sin (Real.pi * x) * ∫ t in (0 : ℝ)..1, t * u t := by
    have hcongr : (fun t : ℝ ↦ ex2K x t * u t) =
        fun t : ℝ ↦ Real.sin (Real.pi * x) * (t * u t) := by
      ext t; rw [ex2K_def]; ring
    rw [hcongr, intervalIntegral.integral_const_mul]
  rw [ex2F_def, hint]
  constructor <;> · intro h; linear_combination h

/-- Exact Lipschitz constant `L₀` for Example 2 on `D_{1.1}` (`≈ 2.0515 × 10⁻⁴`, line 550). -/
@[expose] noncomputable def ex2L₀Exact : ℝ :=
  2 * ((5 / 384 : ℝ) * (11 / 10)) * ((5 / 384 : ℝ) * (1 / 2) * (11 / 10))
/-- Definitional formula for `ODE.ex2L₀Exact`. -/
theorem ex2L₀Exact_def :
    ex2L₀Exact =
      2 * ((5 / 384 : ℝ) * (11 / 10)) * ((5 / 384 : ℝ) * (1 / 2) * (11 / 10)) := rfl

/-- $C^2$ regularity of `ODE.ex2F` on `ODE.navierIDEDom (11 / 10) (ODE.kernelL1Sup ODE.ex2K)`. -/
theorem ex2_contDiffOn_f :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ × ℝ ↦ ex2F p.1 p.2.1 p.2.2.1 p.2.2.2)
      (navierIDEDom (11 / 10) (kernelL1Sup ex2K)) := by
  have hEq : (fun p : ℝ × ℝ × ℝ × ℝ ↦ ex2F p.1 p.2.1 p.2.2.1 p.2.2.2) =
      fun p : ℝ × ℝ × ℝ × ℝ ↦ (2 - p.2.1 ^ 2) * p.2.2.2 + Real.sin (Real.pi * p.1) := by
    ext ⟨x, u, v, z⟩; exact ex2F_def x u v z
  rw [hEq]
  exact (by fun_prop : ContDiff ℝ 2 _).contDiffOn

/-- Box bound `|ex2F(x, u, v, z)| ≤ 11 / 10` on `D_{1.1}` for Example 2 (lines 545–549). -/
theorem ex2_abs_f_le :
    ∀ p ∈ navierIDEDom (11 / 10) (kernelL1Sup ex2K),
      |ex2F p.1 p.2.1 p.2.2.1 p.2.2.2| ≤ 11 / 10 := by
  rintro ⟨x, u, v, z⟩ hp
  rw [mem_navierIDEDom_iff, ex2_kernelL1Sup] at hp
  rcases hp with ⟨_, _, hu, _, hz⟩
  have hu2 : u ^ 2 ≤ ((5 / 384 : ℝ) * (11 / 10)) ^ 2 := by
    nlinarith [abs_nonneg u, sq_abs u]
  have h2u : |2 - u ^ 2| ≤ 2 := by
    rw [abs_of_nonneg (by nlinarith)]; linarith [sq_nonneg u]
  have hprod : |(2 - u ^ 2) * z| ≤ 2 * ((5 / 384 : ℝ) * (1 / 2) * (11 / 10)) := by
    rw [abs_mul]
    exact mul_le_mul h2u hz (abs_nonneg z) (by norm_num)
  rw [ex2F_def]
  linarith [abs_add_le ((2 - u ^ 2) * z) (Real.sin (Real.pi * x)),
    Real.abs_sin_le_one (Real.pi * x)]

/-- Same-`x` Lipschitz estimate for `ODE.ex2F` on `D_{1.1}` with constants
`(ODE.ex2L₀Exact, 0, 2)` (line 550). -/
theorem ex2_lip_bound :
    ∀ x u₁ v₁ z₁ u₂ v₂ z₂,
      (x, u₁, v₁, z₁) ∈ navierIDEDom (11 / 10) (kernelL1Sup ex2K) →
      (x, u₂, v₂, z₂) ∈ navierIDEDom (11 / 10) (kernelL1Sup ex2K) →
      |ex2F x u₂ v₂ z₂ - ex2F x u₁ v₁ z₁| ≤
        ex2L₀Exact * |u₂ - u₁| + 0 * |v₂ - v₁| + 2 * |z₂ - z₁| := by
  intro x u₁ v₁ z₁ u₂ v₂ z₂ hp₁ hp₂
  rw [mem_navierIDEDom_iff, ex2_kernelL1Sup] at hp₁ hp₂
  rcases hp₁ with ⟨_, _, hu₁, _, hz₁⟩
  rcases hp₂ with ⟨_, _, hu₂, _, _⟩
  have hsplit : ex2F x u₂ v₂ z₂ - ex2F x u₁ v₁ z₁ =
      (-(u₂ + u₁) * z₁) * (u₂ - u₁) + (2 - u₂ ^ 2) * (z₂ - z₁) := by
    rw [ex2F_def, ex2F_def]; ring
  have hc₀ : |-(u₂ + u₁) * z₁| ≤ ex2L₀Exact := by
    rw [ex2L₀Exact_def, neg_mul, abs_neg, abs_mul]
    have hsum : |u₂ + u₁| ≤ 2 * ((5 / 384 : ℝ) * (11 / 10)) := by
      linarith [abs_add_le u₂ u₁]
    exact mul_le_mul hsum hz₁ (abs_nonneg z₁) (by norm_num)
  have hu₂_sq : u₂ ^ 2 ≤ ((5 / 384 : ℝ) * (11 / 10)) ^ 2 := by
    nlinarith [abs_nonneg u₂, sq_abs u₂]
  have hc₂ : |2 - u₂ ^ 2| ≤ 2 := by
    rw [abs_of_nonneg (by nlinarith)]; linarith [sq_nonneg u₂]
  rw [hsplit]
  calc |(-(u₂ + u₁) * z₁) * (u₂ - u₁) + (2 - u₂ ^ 2) * (z₂ - z₁)|
      ≤ |(-(u₂ + u₁) * z₁) * (u₂ - u₁)| + |(2 - u₂ ^ 2) * (z₂ - z₁)| := abs_add_le _ _
    _ = |-(u₂ + u₁) * z₁| * |u₂ - u₁| + |2 - u₂ ^ 2| * |z₂ - z₁| := by
        rw [abs_mul (-(u₂ + u₁) * z₁), abs_mul (2 - u₂ ^ 2)]
    _ ≤ ex2L₀Exact * |u₂ - u₁| + 0 * |v₂ - v₁| + 2 * |z₂ - z₁| := by
        nlinarith [abs_nonneg (u₂ - u₁), abs_nonneg (z₂ - z₁)]

/-- Contraction factor estimate `q < 0.0131` (hence `q < 1`) for Example 2 (line 550). -/
theorem ex2_q_lt :
    ex2L₀Exact * (5 / 384 : ℝ) + 0 * (1 / 24 : ℝ) +
      2 * (5 / 384 : ℝ) * kernelL1Sup ex2K < 0.0131 := by
  rw [ex2_kernelL1Sup, ex2L₀Exact_def]
  norm_num

/-- **Example 2 main theorem (`\eqref{eq:E1}`, lines 530–552)**: Theorem 1 yields existence and
`EqOn` uniqueness on `[0, 1]` of a $C^4[0, 1]$ solution `u` to Wang's fourth-order nonlinear
integro-differential BVP satisfying
`|u(x)| ≤ (5 / 384) * (11 / 10) ≤ 0.0144` and
`|u'(x)| ≤ (1 / 24) * (11 / 10) ≤ 0.0459` on `[0, 1]`, and `ODE.thm4_total_error` yields
$O(p_k d + N^{-2})$ discrete iterative convergence to `u` and `u'`. -/
theorem ex2_existsUnique_solution :
    let q : ℝ := ex2L₀Exact * (5 / 384 : ℝ) + 0 * (1 / 24 : ℝ) +
      2 * (5 / 384 : ℝ) * kernelL1Sup ex2K
    let d : ℝ := contIterRadius ex2F ex2K
    ∃ u : ℝ → ℝ,
      IsFourthOrderNavierIDESol ex2F ex2K u ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        |u x| ≤ (5 / 384 : ℝ) * (11 / 10) ∧ |u x| ≤ 0.0144 ∧
          |derivWithin u (Icc 0 1) x| ≤ (1 / 24 : ℝ) * (11 / 10) ∧
          |derivWithin u (Icc 0 1) x| ≤ 0.0459) ∧
      (∀ w : ℝ → ℝ, IsFourthOrderNavierIDESol ex2F ex2K w →
        (∀ x ∈ Icc (0 : ℝ) 1,
          |w x| ≤ (5 / 384 : ℝ) * (11 / 10) ∧
            |derivWithin w (Icc 0 1) x| ≤ (1 / 24 : ℝ) * (11 / 10)) →
        EqOn w u (Icc 0 1)) ∧
      (∀ k_iter : ℕ, ∃ C ≥ 0, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, ∀ i ≤ N,
        |discIterU ex2F ex2K N k_iter i - u (gridNode N i)| ≤
          (5 / 384 : ℝ) * contIterFactor q k_iter * d + C / (N : ℝ) ^ 2 ∧
        |discIterV ex2F ex2K N k_iter i - derivWithin u (Icc 0 1) (gridNode N i)| ≤
          (1 / 24 : ℝ) * contIterFactor q k_iter * d + C / (N : ℝ) ^ 2) := by
  have hM : (0 : ℝ) < 11 / 10 := by norm_num
  have hL₀ : 0 ≤ ex2L₀Exact := by rw [ex2L₀Exact_def]; norm_num
  have hL₁ : (0 : ℝ) ≤ 0 := le_rfl
  have hL₂ : (0 : ℝ) ≤ 2 := by norm_num
  have hq1 : ex2L₀Exact * (5 / 384 : ℝ) + 0 * (1 / 24 : ℝ) +
      2 * (5 / 384 : ℝ) * kernelL1Sup ex2K < 1 :=
    ex2_q_lt.trans (by norm_num)
  let u := navierIDESolution ex2_contDiffOn_k.continuousOn hM.le hL₀ hL₁ hL₂
    ex2_contDiffOn_f.continuousOn ex2_abs_f_le ex2_lip_bound hq1
  have hu_sol : IsFourthOrderNavierIDESol ex2F ex2K u :=
    navierIDESolution_isSol ex2_contDiffOn_k.continuousOn hM.le hL₀ hL₁ hL₂
      ex2_contDiffOn_f.continuousOn ex2_abs_f_le ex2_lip_bound hq1
  have hu_bd := navierIDESolution_bounds ex2_contDiffOn_k.continuousOn hM.le hL₀ hL₁ hL₂
    ex2_contDiffOn_f.continuousOn ex2_abs_f_le ex2_lip_bound hq1
  have huniq := (thm1_existence_uniqueness ex2_contDiffOn_k.continuousOn hM hL₀ hL₁ hL₂
    ex2_contDiffOn_f.continuousOn ex2_abs_f_le ex2_lip_bound hq1).2
  refine ⟨u, hu_sol, fun x hx ↦ ?_, fun w hw_sol hw_bd ↦ huniq w u hw_sol hw_bd hu_sol hu_bd,
    fun k_iter ↦ thm4_total_error ex2_contDiffOn_k hM hL₀ hL₁ hL₂ ex2_abs_f_le ex2_lip_bound
      ex2_contDiffOn_f hq1 k_iter⟩
  exact ⟨(hu_bd x hx).1, (hu_bd x hx).1.trans (by norm_num),
    (hu_bd x hx).2, (hu_bd x hx).2.trans (by norm_num)⟩

end Example2

end Papers.arxiv_2012_11351
