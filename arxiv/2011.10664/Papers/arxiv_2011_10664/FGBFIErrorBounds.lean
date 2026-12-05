module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander N. Pchelintsev, "An Accurate Numerical Method and Algorithm for Constructing Solutions
of Chaotic Systems", arXiv:2011.10664 (v1), https://arxiv.org/abs/2011.10664 (DOI:
10.5890/JAND.2020.06.004; Journal of Applied Nonlinear Dynamics 9(2) (2020) 207-221). Original
paper copyright (c) 2020 Alexander N. Pchelintsev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2011_10664.FGBFIAlgorithm

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# FGBFI Adaptive Polynomial Truncation, Return Criterion, and RK4 Comparison

Formalization of the adaptive polynomial truncation degree `QuadraticODE.truncationDeg`, discrete
Grönwall stability along FGBFI step sequences, the $\varepsilon_R$ forward-backward return
criterion (Section 3), the Section 4 return distance $\rho(t)$ and explicit 4th-order Runge--Kutta
error $\varepsilon^{\{\mathrm{rk4}\}}$, and concrete nonlinear 1D/3D witnesses.

## Main declarations

- `QuadraticODE.truncationDeg`, `fgbfi_polynomial_step_error`,
  `l1VecNorm_sub_le_exp_of_hasDerivWithinAt`, `l1_discrete_gronwall_exp`,
  `fgbfi_step_sequence_error_le`, `fgbfi_global_error_le`, `fgbfi_forward_backward_return_bound`,
  `fgbfi_polynomial_forward_backward_return`: adaptive truncation and $\varepsilon_R$ return bound.
- `trajectoryDist`, `trajectoryDist_fin_three`, `autonomousRK4Trajectory`, `rk4TerminalError`,
  `rk4TerminalError_fin_three`, `rk4TerminalError_eq_dist_to_fgbfi_exact`: Section 4 metrics and
  RK4 error comparison.
- `logisticScalarODE`, `logisticSol`, `logistic_fgbfi_witness`, `periodic3DODE`, `periodic3DSol`,
  `periodic3D_fgbfi_witness`: concrete nonlinear witnesses.

## Source correspondence

- `Pchelintsev_article_2020.tex` (`arXiv:2011.10664v1`, Sections 3
  and 4): return criterion $\varepsilon_R$ (lines 468--486), $\rho(t)$ (line 549), and
  $\varepsilon^{\{\mathrm{rk4}\}}$, (line 572).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2011_10664

section TruncationAndGronwall

namespace QuadraticODE

/-- Adaptive truncation degree existence: for any `δ > 0` and `εp > 0`, there exists `N ≥ 1`
such that the `N`-th Taylor partial sum approximates `ode.seriesSum` within `εp` on
`|t| ≤ ode.stepLength δ x₀`. -/
theorem exists_truncation_degree_ge_one {d : ℕ} (ode : QuadraticODE d) (x₀ : Fin d → ℝ)
    {δ εp : ℝ} (hδ : 0 < δ) (hε : 0 < εp) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ t : ℝ, |t| ≤ ode.stepLength δ x₀ →
      l1VecNorm (ode.seriesSum x₀ t - ode.partialSum x₀ N t) ≤ εp := by
  set q : ℝ := ode.h2 x₀ * ode.stepLength δ x₀
  have hq0 : 0 ≤ q := mul_nonneg (ode.h2_nonneg x₀) (ode.stepLength_pos hδ x₀).le
  have hq1 : q < 1 := ode.h2_mul_stepLength_lt_one hδ x₀
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  set C : ℝ := max 1 (l1VecNorm x₀) / (1 - q)
  have htend : Filter.Tendsto (fun N : ℕ ↦ C * q ^ N) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul C
  obtain ⟨N, hN, hN1⟩ :=
    ((htend.eventually (Iic_mem_nhds hε)).and (Filter.eventually_ge_atTop 1)).exists
  refine ⟨N, hN1, fun t ht ↦ ?_⟩
  have hr_le : ode.h2 x₀ * |t| ≤ q := mul_le_mul_of_nonneg_left ht (ode.h2_nonneg x₀)
  have hr0 : 0 ≤ ode.h2 x₀ * |t| := mul_nonneg (ode.h2_nonneg x₀) (abs_nonneg t)
  have hpow : (ode.h2 x₀ * |t|) ^ N ≤ q ^ N := pow_le_pow_left₀ hr0 hr_le N
  have hM0 : 0 ≤ max 1 (l1VecNorm x₀) := le_trans zero_le_one (le_max_left _ _)
  calc
    l1VecNorm (ode.seriesSum x₀ t - ode.partialSum x₀ N t)
        ≤ max 1 (l1VecNorm x₀) * (ode.h2 x₀ * |t|) ^ N / (1 - ode.h2 x₀ * |t|) :=
      ode.l1VecNorm_seriesSum_sub_partialSum_le x₀ hδ ht N
    _ ≤ max 1 (l1VecNorm x₀) * q ^ N / (1 - q) := by
      refine div_le_div₀ (mul_nonneg hM0 (pow_nonneg hq0 N))
        (mul_le_mul_of_nonneg_left hpow hM0) h1q (sub_le_sub_left hr_le 1)
    _ = C * q ^ N := by simp [C, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
    _ ≤ εp := hN

/-- Adaptive polynomial truncation degree $N(x) \ge 1$ ensuring local $\ell^1$ truncation error
at most $\varepsilon_p$ throughout $|t| \le \Delta t(x)$. -/
def truncationDeg {d : ℕ} (ode : QuadraticODE d) (δ εp : ℝ) (hδ : 0 < δ) (hε : 0 < εp)
    (x : Fin d → ℝ) : ℕ :=
  Classical.choose (ode.exists_truncation_degree_ge_one x hδ hε)

/-- Unfolding lemma for `QuadraticODE.truncationDeg`. -/
theorem truncationDeg_def {d : ℕ} (ode : QuadraticODE d) (δ εp : ℝ) (hδ : 0 < δ) (hε : 0 < εp)
    (x : Fin d → ℝ) :
    ode.truncationDeg δ εp hδ hε x =
      Classical.choose (ode.exists_truncation_degree_ge_one x hδ hε) := rfl

/-- Every adaptive truncation degree is at least `1`. -/
theorem one_le_truncationDeg {d : ℕ} (ode : QuadraticODE d) {δ εp : ℝ} (hδ : 0 < δ)
    (hε : 0 < εp) (x : Fin d → ℝ) :
    1 ≤ ode.truncationDeg δ εp hδ hε x :=
  (Classical.choose_spec (ode.exists_truncation_degree_ge_one x hδ hε)).1

/-- Adaptive polynomial truncation error bound on the step interval $|t| \le \Delta t(x)$. -/
theorem l1VecNorm_partialSum_truncationDeg_sub_seriesSum_le {d : ℕ} (ode : QuadraticODE d)
    {δ εp : ℝ} (hδ : 0 < δ) (hε : 0 < εp) (x : Fin d → ℝ) {t : ℝ}
    (ht : |t| ≤ ode.stepLength δ x) :
    l1VecNorm (ode.partialSum x (ode.truncationDeg δ εp hδ hε x) t - ode.seriesSum x t) ≤ εp := by
  have h := (Classical.choose_spec (ode.exists_truncation_degree_ge_one x hδ hε)).2 t ht
  rw [truncationDeg_def, show ode.partialSum x _ t - ode.seriesSum x t =
      -(ode.seriesSum x t - ode.partialSum x _ t) by ring, l1VecNorm_neg]
  exact h

end QuadraticODE

/-- Existence of an adaptive polynomial truncation degree assignment `deg : (Fin d → ℝ) → ℕ`
achieving local $\ell^1$ error at most $\varepsilon_p$ on every step $|t| \le \Delta t(x)$. -/
theorem fgbfi_polynomial_step_error {d : ℕ} (ode : QuadraticODE d) {δ εp : ℝ} (hδ : 0 < δ)
    (hε : 0 < εp) :
    ∃ deg : (Fin d → ℝ) → ℕ,
      (∀ x : Fin d → ℝ, 1 ≤ deg x) ∧
      (∀ x : Fin d → ℝ, ∀ t : ℝ, |t| ≤ ode.stepLength δ x →
        l1VecNorm (ode.partialSum x (deg x) t - ode.seriesSum x t) ≤ εp) :=
  ⟨ode.truncationDeg δ εp hδ hε,
    fun x ↦ ode.one_le_truncationDeg hδ hε x,
    fun x _ ht ↦ ode.l1VecNorm_partialSum_truncationDeg_sub_seriesSum_le hδ hε x ht⟩

private lemma l1VecNorm_sub_le_exp_of_lipschitzOn_nonneg {d : ℕ}
    {v : (Fin d → ℝ) → (Fin d → ℝ)} {s : Set (Fin d → ℝ)} {L b : ℝ} (hb : 0 ≤ b)
    (hv : ∀ x ∈ s, ∀ y ∈ s, l1VecNorm (v x - v y) ≤ L * l1VecNorm (x - y))
    {z w : ℝ → (Fin d → ℝ)}
    (hz : ∀ u ∈ Set.Icc 0 b, HasDerivWithinAt z (v (z u)) (Set.Icc 0 b) u)
    (hw : ∀ u ∈ Set.Icc 0 b, HasDerivWithinAt w (v (w u)) (Set.Icc 0 b) u)
    (hzs : ∀ u ∈ Set.Icc 0 b, z u ∈ s) (hws : ∀ u ∈ Set.Icc 0 b, w u ∈ s) :
    l1VecNorm (z b - w b) ≤ Real.exp (L * b) * l1VecNorm (z 0 - w 0) := by
  let e : (Fin d → ℝ) →L[ℝ] PiLp 1 (fun _ : Fin d ↦ ℝ) :=
    (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap
  have he_norm : ∀ u : Fin d → ℝ, ‖e u‖ = l1VecNorm u := fun u ↦ by
    change ‖WithLp.toLp 1 u‖ = l1VecNorm u
    rw [PiLp.norm_eq_of_L1, l1VecNorm_def]; simp [Real.norm_eq_abs]
  let f : ℝ → PiLp 1 (fun _ : Fin d ↦ ℝ) := fun u ↦ e (z u - w u)
  let f' : ℝ → PiLp 1 (fun _ : Fin d ↦ ℝ) := fun u ↦ e (v (z u) - v (w u))
  have hf_deriv : ∀ u ∈ Set.Icc 0 b, HasDerivWithinAt f (f' u) (Set.Icc 0 b) u := fun u hu ↦
    e.hasFDerivAt.comp_hasDerivWithinAt u ((hz u hu).sub (hw u hu))
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun u hu ↦ (hf_deriv u hu).continuousWithinAt)
    (fun u hu ↦ (hf_deriv u (Set.Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hu))
    le_rfl (fun u hu ↦ by
      have hu_cc := Set.Ico_subset_Icc_self hu
      rw [add_zero, he_norm, he_norm]; exact hv (z u) (hzs u hu_cc) (w u) (hws u hu_cc))
    b ⟨hb, le_rfl⟩
  rw [sub_zero, gronwallBound_ε0, he_norm, he_norm, mul_comm] at hgr; exact hgr

/-- Continuous $\ell^1$ Grönwall stability on `attractorBall d R` for both forward (`dt ≥ 0`) and
backward (`dt ≤ 0`) solution segments of `ode.rhs`. -/
theorem l1VecNorm_sub_le_exp_of_hasDerivWithinAt {d : ℕ} (ode : QuadraticODE d)
    {R dt : ℝ} {z w : ℝ → (Fin d → ℝ)}
    (hz : ∀ s ∈ Set.uIcc 0 dt, HasDerivWithinAt z (ode.rhs (z s)) (Set.uIcc 0 dt) s)
    (hw : ∀ s ∈ Set.uIcc 0 dt, HasDerivWithinAt w (ode.rhs (w s)) (Set.uIcc 0 dt) s)
    (hzBall : ∀ s ∈ Set.uIcc 0 dt, z s ∈ attractorBall d R)
    (hwBall : ∀ s ∈ Set.uIcc 0 dt, w s ∈ attractorBall d R) :
    l1VecNorm (z dt - w dt) ≤ Real.exp (ode.l1LipConst R * |dt|) * l1VecNorm (z 0 - w 0) := by
  have hv : ∀ x ∈ attractorBall d R, ∀ y ∈ attractorBall d R,
      l1VecNorm (ode.rhs x - ode.rhs y) ≤ ode.l1LipConst R * l1VecNorm (x - y) :=
    fun _ hx _ hy ↦ ode.l1VecNorm_rhs_sub_le_of_mem_attractorBall hx hy
  rcases le_total 0 dt with hdt | hdt
  · rw [Set.uIcc_of_le hdt] at hz hw hzBall hwBall; rw [abs_of_nonneg hdt]
    exact l1VecNorm_sub_le_exp_of_lipschitzOn_nonneg hdt hv hz hw hzBall hwBall
  · rw [Set.uIcc_of_ge hdt] at hz hw hzBall hwBall
    have hv_neg : ∀ x ∈ attractorBall d R, ∀ y ∈ attractorBall d R,
        l1VecNorm (-ode.rhs x - -ode.rhs y) ≤ ode.l1LipConst R * l1VecNorm (x - y) := by
      intro x hx y hy
      rw [show -ode.rhs x - -ode.rhs y = -(ode.rhs x - ode.rhs y) by ring, l1VecNorm_neg]
      exact hv x hx y hy
    have hmap : Set.MapsTo (fun v : ℝ ↦ -v) (Set.Icc 0 (-dt)) (Set.Icc dt 0) :=
      fun v hv' ↦ ⟨by linarith [hv'.2], by linarith [hv'.1]⟩
    have hgr := l1VecNorm_sub_le_exp_of_lipschitzOn_nonneg (neg_nonneg.mpr hdt) hv_neg
      (fun u hu ↦ by simpa only [Function.comp_def, neg_one_smul] using
        (hz (-u) (hmap hu)).scomp u (hasDerivAt_neg u).hasDerivWithinAt hmap)
      (fun u hu ↦ by simpa only [Function.comp_def, neg_one_smul] using
        (hw (-u) (hmap hu)).scomp u (hasDerivAt_neg u).hasDerivWithinAt hmap)
      (fun u hu ↦ hzBall (-u) (hmap hu)) (fun u hu ↦ hwBall (-u) (hmap hu))
    simpa only [neg_neg, neg_zero, abs_of_nonpos hdt] using hgr

/-- Pure discrete Grönwall lemma for exponential amplification factors along a nondecreasing
step-time sequence $0 = t_0 \le t_1 \le \dots \le t_K$. -/
theorem l1_discrete_gronwall_exp {e t : ℕ → ℝ} {L εp : ℝ} {K : ℕ}
    (hL : 0 ≤ L) (hε : 0 ≤ εp) (ht0 : t 0 = 0)
    (ht_mono : ∀ j < K, t j ≤ t (j + 1))
    (he_step : ∀ j < K, e (j + 1) ≤ Real.exp (L * (t (j + 1) - t j)) * e j + εp) :
    ∀ k ≤ K, e k ≤ Real.exp (L * t k) * e 0 + (k : ℝ) * Real.exp (L * t k) * εp := by
  have ht_nonneg : ∀ k ≤ K, 0 ≤ t k := fun k hk ↦ by
    induction k with
    | zero => rw [ht0]
    | succ j ih => exact (ih (Nat.le_of_succ_le hk)).trans (ht_mono j (Nat.lt_of_succ_le hk))
  intro k hk
  induction k with
  | zero => simp [ht0]
  | succ j ih =>
    have hjK : j < K := Nat.lt_of_succ_le hk
    have hexp_ge1 : 1 ≤ Real.exp (L * t (j + 1)) :=
      Real.one_le_exp (mul_nonneg hL (ht_nonneg (j + 1) hk))
    have hmul_exp : Real.exp (L * (t (j + 1) - t j)) * Real.exp (L * t j) =
        Real.exp (L * t (j + 1)) := by rw [← Real.exp_add]; congr 1; ring
    calc
      e (j + 1) ≤ Real.exp (L * (t (j + 1) - t j)) * e j + εp := he_step j hjK
      _ ≤ Real.exp (L * (t (j + 1) - t j)) *
            (Real.exp (L * t j) * e 0 + (j : ℝ) * Real.exp (L * t j) * εp) + εp := add_le_add
        (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) (Real.exp_pos _).le) le_rfl
      _ = Real.exp (L * t (j + 1)) * e 0 + (j : ℝ) * Real.exp (L * t (j + 1)) * εp + 1 * εp := by
        calc
          _ = (Real.exp (L * (t (j + 1) - t j)) * Real.exp (L * t j)) * e 0 + (j : ℝ) *
                (Real.exp (L * (t (j + 1) - t j)) * Real.exp (L * t j)) * εp + 1 * εp := by ring
          _ = _ := by rw [hmul_exp]
      _ ≤ Real.exp (L * t (j + 1)) * e 0 +
            (j : ℝ) * Real.exp (L * t (j + 1)) * εp + Real.exp (L * t (j + 1)) * εp :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hexp_ge1 hε)
      _ = Real.exp (L * t (j + 1)) * e 0 + ((j + 1 : ℕ) : ℝ) * Real.exp (L * t (j + 1)) * εp := by
        push_cast; ring

private lemma mul_mem_uIcc_of_abs_eq_one {way T t : ℝ} (hway : way = 1 ∨ way = -1)
    (ht0 : 0 ≤ t) (htT : t ≤ T) : way * t ∈ Set.uIcc 0 (way * T) := by
  rcases hway with rfl | rfl
  · rw [one_mul, one_mul, Set.uIcc_of_le (ht0.trans htT)]; exact ⟨ht0, htT⟩
  · rw [neg_one_mul, neg_one_mul, Set.uIcc_of_ge (neg_nonpos.mpr (ht0.trans htT))]
    exact ⟨neg_le_neg htT, neg_nonpos.mpr ht0⟩

private lemma fgbfi_seriesSum_stay_and_error_step {d : ℕ} (ode : QuadraticODE d)
    {R r₀ δ way T t tNext : ℝ} (hδ : 0 < δ) (hway : way = 1 ∨ way = -1)
    {x : Fin d → ℝ} {y : ℝ → (Fin d → ℝ)}
    (hy_deriv : ∀ s ∈ Set.uIcc 0 (way * T),
      HasDerivWithinAt y (ode.rhs (y s)) (Set.uIcc 0 (way * T)) s)
    (hy_ball : ∀ s ∈ Set.uIcc 0 (way * T), ‖WithLp.toLp 2 (y s)‖ ≤ r₀)
    (hr₀ : r₀ < R) (ht0 : 0 ≤ t) (ht_le : t ≤ tNext) (htNext : tNext ≤ T)
    (hdt_adm : tNext - t ≤ ode.stepLength δ x)
    (herr : Real.exp (ode.l1LipConst R * (tNext - t)) * l1VecNorm (x - y (way * t)) < R - r₀) :
    (∀ s ∈ Set.uIcc 0 (way * (tNext - t)), ‖WithLp.toLp 2 (ode.seriesSum x s)‖ < R) ∧
      l1VecNorm (ode.seriesSum x (way * (tNext - t)) - y (way * tNext)) ≤
        Real.exp (ode.l1LipConst R * (tNext - t)) * l1VecNorm (x - y (way * t)) := by
  have hR_nn : 0 ≤ R :=
    ((norm_nonneg (WithLp.toLp 2 (y 0))).trans (hy_ball 0 Set.left_mem_uIcc)).trans hr₀.le
  have hL_nn : 0 ≤ ode.l1LipConst R := ode.l1LipConst_nonneg hR_nn
  have hlen_nn : 0 ≤ tNext - t := sub_nonneg.mpr ht_le
  let z : ℝ → (Fin d → ℝ) := fun u ↦ ode.seriesSum x (way * u)
  let w : ℝ → (Fin d → ℝ) := fun u ↦ y (way * (t + u))
  let v : (Fin d → ℝ) → (Fin d → ℝ) := fun p ↦ way • ode.rhs p
  have hway_abs : |way| = 1 := by rcases hway with rfl | rfl <;> norm_num
  have hv_lip : ∀ p ∈ attractorBall d R, ∀ q ∈ attractorBall d R,
      l1VecNorm (v p - v q) ≤ ode.l1LipConst R * l1VecNorm (p - q) := fun p hp q hq ↦ by
    rw [show v p - v q = way • (ode.rhs p - ode.rhs q) by simp [v, smul_sub],
      l1VecNorm_smul, hway_abs, one_mul]
    exact ode.l1VecNorm_rhs_sub_le_of_mem_attractorBall hp hq
  have hz_deriv : ∀ u ∈ Set.Icc 0 (tNext - t),
      HasDerivWithinAt z (v (z u)) (Set.Icc 0 (tNext - t)) u := fun u hu ↦ by
    have hwu_le : |way * u| ≤ ode.stepLength δ x := by
      rw [abs_mul, hway_abs, one_mul, abs_of_nonneg hu.1]; exact hu.2.trans hdt_adm
    have hsd := ode.hasDerivAt_seriesSum_of_le_stepLength x hδ hwu_le
    have hmul : HasDerivAt (fun τ : ℝ ↦ way * τ) way u := by
      simpa only [mul_one] using (hasDerivAt_id' u).const_mul way
    simpa [Function.comp_def, smul_eq_mul, mul_comm, v, z] using
      (hsd.scomp u hmul).hasDerivWithinAt (s := Set.Icc 0 (tNext - t))
  have hw_deriv : ∀ u ∈ Set.Icc 0 (tNext - t),
      HasDerivWithinAt w (v (w u)) (Set.Icc 0 (tNext - t)) u := fun u hu ↦ by
    have hmem : way * (t + u) ∈ Set.uIcc 0 (way * T) :=
      mul_mem_uIcc_of_abs_eq_one hway (add_nonneg ht0 hu.1) (by linarith [hu.2, htNext])
    have hmap : Set.MapsTo (fun τ : ℝ ↦ way * (t + τ)) (Set.Icc 0 (tNext - t))
        (Set.uIcc 0 (way * T)) := fun τ hτ ↦
      mul_mem_uIcc_of_abs_eq_one hway (add_nonneg ht0 hτ.1) (by linarith [hτ.2, htNext])
    have haff : HasDerivWithinAt (fun τ : ℝ ↦ way * (t + τ)) way (Set.Icc 0 (tNext - t)) u := by
      simpa only [mul_one] using (((hasDerivAt_id' u).const_add t).const_mul way).hasDerivWithinAt
    simpa [Function.comp_def, v, w] using (hy_deriv (way * (t + u)) hmem).scomp u haff hmap
  have hw_ball : ∀ u ∈ Set.Icc 0 (tNext - t), w u ∈ attractorBall d R := fun u hu ↦
    (mem_attractorBall_iff).mpr ((hy_ball _ (mul_mem_uIcc_of_abs_eq_one hway (add_nonneg ht0 hu.1)
      (by linarith [hu.2, htNext]))).trans hr₀.le)
  have hz0_lt : ‖WithLp.toLp 2 (z 0)‖ < R := by
    have herr0 : l1VecNorm (z 0 - w 0) < R - r₀ := by
      have h1 : 1 ≤ Real.exp (ode.l1LipConst R * (tNext - t)) :=
        Real.one_le_exp (mul_nonneg hL_nn hlen_nn)
      rw [show z 0 - w 0 = x - y (way * t) by simp [z, w, ode.seriesSum_zero]]
      nlinarith [l1VecNorm_nonneg (x - y (way * t))]
    have hw0 : ‖WithLp.toLp 2 (w 0)‖ ≤ r₀ := by
      simpa [w] using hy_ball (way * t) (mul_mem_uIcc_of_abs_eq_one hway ht0 (ht_le.trans htNext))
    linarith [euclidean_norm_le_add_l1VecNorm (z 0) (w 0)]
  have hz_stay : ∀ u ∈ Set.Icc 0 (tNext - t), ‖WithLp.toLp 2 (z u)‖ < R := by
    by_contra hnot; push Not at hnot
    have hnorm_cont : ContinuousOn (fun u : ℝ ↦ ‖WithLp.toLp 2 (z u)‖) (Set.Icc 0 (tNext - t)) :=
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous.comp_continuousOn
        (fun u hu ↦ (hz_deriv u hu).continuousWithinAt)).norm
    obtain ⟨u₀, hu₀S, hu₀_min⟩ := (isCompact_Icc.of_isClosed_subset
      (hnorm_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      (fun _ hu ↦ hu.1)).exists_isMinOn hnot continuousOn_id
    have hu₀_pos : 0 < u₀ := by
      rcases hu₀S.1.1.eq_or_lt with h0 | hpos
      · exfalso; rw [← h0] at hu₀S; exact not_le.mpr hz0_lt hu₀S.2
      · exact hpos
    have hu₀_sub : Set.Icc 0 u₀ ⊆ Set.Icc 0 (tNext - t) := Set.Icc_subset_Icc_right hu₀S.1.2
    have hle_R_Ico : ∀ u ∈ Set.Ico 0 u₀, ‖WithLp.toLp 2 (z u)‖ ≤ R := fun u hu ↦ by
      by_contra hlt
      exact (not_le.mpr hu.2) (hu₀_min ⟨⟨hu.1, hu.2.le.trans hu₀S.1.2⟩, (not_le.mp hlt).le⟩)
    have hle_R_u0 : ‖WithLp.toLp 2 (z u₀)‖ ≤ R := ContinuousWithinAt.closure_le
      (by rw [closure_Ico hu₀_pos.ne]; exact ⟨hu₀_pos.le, le_rfl⟩)
      ((hnorm_cont u₀ hu₀S.1).mono (Set.Ico_subset_Icc_self.trans hu₀_sub))
      continuousWithinAt_const hle_R_Ico
    have hgr_u0 := l1VecNorm_sub_le_exp_of_lipschitzOn_nonneg hu₀_pos.le hv_lip
      (fun u hu ↦ (hz_deriv u (hu₀_sub hu)).mono hu₀_sub)
      (fun u hu ↦ (hw_deriv u (hu₀_sub hu)).mono hu₀_sub)
      (fun u hu ↦ (mem_attractorBall_iff).mpr (by
        rcases hu.2.eq_or_lt with rfl | hlt; exacts [hle_R_u0, hle_R_Ico u ⟨hu.1, hlt⟩]))
      (fun u hu ↦ hw_ball u (hu₀_sub hu))
    have hexp_mono := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu₀S.1.2 hL_nn)
    have herr_u0 : l1VecNorm (z u₀ - w u₀) < R - r₀ := calc
      l1VecNorm (z u₀ - w u₀) ≤ Real.exp (ode.l1LipConst R * u₀) * l1VecNorm (z 0 - w 0) := hgr_u0
      _ ≤ Real.exp (ode.l1LipConst R * (tNext - t)) * l1VecNorm (x - y (way * t)) := by
        simpa [z, w, ode.seriesSum_zero] using
          mul_le_mul_of_nonneg_right hexp_mono (l1VecNorm_nonneg (x - y (way * t)))
      _ < R - r₀ := herr
    have hw_u0 : ‖WithLp.toLp 2 (w u₀)‖ ≤ r₀ := hy_ball _
      (mul_mem_uIcc_of_abs_eq_one hway (add_nonneg ht0 hu₀S.1.1) (by linarith [hu₀S.1.2, htNext]))
    exact (not_le.mpr (by linarith [euclidean_norm_le_add_l1VecNorm (z u₀) (w u₀)])) hu₀S.2
  refine ⟨fun s hs ↦ ?_, ?_⟩
  · rcases hway with rfl | rfl
    · rw [one_mul, Set.uIcc_of_le hlen_nn] at hs; simpa only [z, one_mul] using hz_stay s hs
    · rw [neg_one_mul, Set.uIcc_of_ge (neg_nonpos.mpr hlen_nn)] at hs
      simpa only [z, neg_one_mul, neg_neg] using
        hz_stay (-s) ⟨neg_nonneg.mpr hs.2, by linarith [hs.1]⟩
  · have hgr := l1VecNorm_sub_le_exp_of_lipschitzOn_nonneg hlen_nn hv_lip hz_deriv hw_deriv
      (fun u hu ↦ (mem_attractorBall_iff).mpr (hz_stay u hu).le) hw_ball
    simpa only [z, w, mul_zero, add_zero, add_sub_cancel, ode.seriesSum_zero] using hgr

/-- Multi-step discrete Grönwall stability along any FGBFI step sequence
`0 = t 0 ≤ t 1 ≤ ... ≤ t K` staying inside `attractorBall d R` where each step has local
power-series defect at most `εp` relative to an exact ODE solution `y` in `attractorBall d R`. -/
theorem fgbfi_step_sequence_error_le {d : ℕ} (ode : QuadraticODE d) {R δ way T εp : ℝ}
    (hδ : 0 < δ) (hR : 0 ≤ R) (hε : 0 ≤ εp) (hway : way = 1 ∨ way = -1)
    (evalStep : (Fin d → ℝ) → ℝ → (Fin d → ℝ)) {y : ℝ → (Fin d → ℝ)}
    (hy_deriv : ∀ s ∈ Set.uIcc 0 (way * T),
      HasDerivWithinAt y (ode.rhs (y s)) (Set.uIcc 0 (way * T)) s)
    (hy_ball : ∀ s ∈ Set.uIcc 0 (way * T), y s ∈ attractorBall d R)
    {t : ℕ → ℝ} {x : ℕ → (Fin d → ℝ)} {K : ℕ}
    (ht0 : t 0 = 0) (ht_mono : ∀ k < K, t k ≤ t (k + 1)) (ht_leT : t K ≤ T)
    (hstep : ∀ k < K, x (k + 1) = evalStep (x k) (way * (t (k + 1) - t k)))
    (hadm : ∀ k < K, t (k + 1) - t k ≤ ode.stepLength δ (x k))
    (heval : ∀ k < K, l1VecNorm (evalStep (x k) (way * (t (k + 1) - t k)) -
        ode.seriesSum (x k) (way * (t (k + 1) - t k))) ≤ εp)
    (hseg_ball : ∀ k < K, ∀ s ∈ Set.uIcc 0 (way * (t (k + 1) - t k)),
      ode.seriesSum (x k) s ∈ attractorBall d R) :
    l1VecNorm (x K - y (way * t K)) ≤ Real.exp (ode.l1LipConst R * T) * l1VecNorm (x 0 - y 0) +
      (K : ℝ) * Real.exp (ode.l1LipConst R * T) * εp := by
  have hL : 0 ≤ ode.l1LipConst R := ode.l1LipConst_nonneg hR
  have ht_ge0 : ∀ k ≤ K, 0 ≤ t k := fun k hk ↦ by
    induction k with
    | zero => rw [ht0]
    | succ j ih => exact (ih (Nat.le_of_succ_le hk)).trans (ht_mono j (Nat.lt_of_succ_le hk))
  have ht_le_K : ∀ k ≤ K, t k ≤ t K := fun k hk ↦ by
    have hdiff : ∀ j, j ≤ K → k ≤ j → t k ≤ t j := fun j hj hkj ↦ by
      induction hkj with
      | refl => exact le_rfl
      | step _ ih => exact (ih (Nat.le_of_succ_le hj)).trans (ht_mono _ hj)
    exact hdiff K le_rfl hk
  have hway_abs : |way| = 1 := by rcases hway with rfl | rfl <;> norm_num
  let e : ℕ → ℝ := fun k ↦ l1VecNorm (x k - y (way * t k))
  have he_step : ∀ k < K,
      e (k + 1) ≤ Real.exp (ode.l1LipConst R * (t (k + 1) - t k)) * e k + εp := fun k hk ↦ by
    let dt := way * (t (k + 1) - t k)
    have hdt_abs : |dt| = t (k + 1) - t k := by
      rw [abs_mul, hway_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr (ht_mono k hk))]
    have hz_deriv : ∀ s ∈ Set.uIcc 0 dt,
        HasDerivWithinAt (ode.seriesSum (x k)) (ode.rhs (ode.seriesSum (x k) s))
          (Set.uIcc 0 dt) s := fun s hs ↦ by
      have hs_abs : |s| ≤ |dt| := by
        rcases le_total 0 dt with h0 | h0
        · rw [Set.uIcc_of_le h0] at hs; rw [abs_of_nonneg hs.1, abs_of_nonneg h0]; exact hs.2
        · rw [Set.uIcc_of_ge h0] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos h0]; linarith [hs.1]
      exact (ode.hasDerivAt_seriesSum_of_le_stepLength (x k) hδ
        (hs_abs.trans (hdt_abs ▸ hadm k hk))).hasDerivWithinAt
    let w : ℝ → (Fin d → ℝ) := fun s ↦ y (way * t k + s)
    have hw_mem : ∀ s ∈ Set.uIcc 0 dt, way * t k + s ∈ Set.uIcc 0 (way * T) := fun s hs ↦ by
      have h0 := mul_mem_uIcc_of_abs_eq_one hway (ht_ge0 k hk.le) ((ht_le_K k hk.le).trans ht_leT)
      have h1 :=
        mul_mem_uIcc_of_abs_eq_one hway (ht_ge0 (k + 1) hk) ((ht_le_K (k + 1) hk).trans ht_leT)
      rw [show way * t (k + 1) = way * t k + dt by dsimp [dt]; ring] at h1
      rcases Set.mem_uIcc.mp hs with ⟨_, _⟩ | ⟨_, _⟩
      · exact Set.uIcc_subset_uIcc h0 h1 (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩))
      · exact Set.uIcc_subset_uIcc h0 h1 (Set.mem_uIcc.mpr (Or.inr ⟨by linarith, by linarith⟩))
    have hw_deriv : ∀ s ∈ Set.uIcc 0 dt,
        HasDerivWithinAt w (ode.rhs (w s)) (Set.uIcc 0 dt) s := fun s hs ↦ by
      have hmap : Set.MapsTo (fun u : ℝ ↦ way * t k + u) (Set.uIcc 0 dt) (Set.uIcc 0 (way * T)) :=
        fun u hu ↦ hw_mem u hu
      simpa only [Function.comp_def, one_smul, w] using
        (hy_deriv (way * t k + s) (hw_mem s hs)).scomp s
          (((hasDerivAt_id s).const_add (way * t k)).hasDerivWithinAt) hmap
    have hgr := l1VecNorm_sub_le_exp_of_hasDerivWithinAt ode hz_deriv hw_deriv
      (hseg_ball k hk) (fun s hs ↦ hy_ball _ (hw_mem s hs))
    rw [show w 0 = y (way * t k) by simp [w],
      show w dt = y (way * t (k + 1)) by dsimp [w, dt]; ring_nf, ode.seriesSum_zero, hdt_abs] at hgr
    calc
      e (k + 1) = l1VecNorm ((evalStep (x k) dt - ode.seriesSum (x k) dt) +
            (ode.seriesSum (x k) dt - y (way * t (k + 1)))) := by
          dsimp only [e]; rw [hstep k hk]; congr 1; ring
      _ ≤ l1VecNorm (evalStep (x k) dt - ode.seriesSum (x k) dt) +
            l1VecNorm (ode.seriesSum (x k) dt - y (way * t (k + 1))) := l1VecNorm_add_le _ _
      _ ≤ Real.exp (ode.l1LipConst R * (t (k + 1) - t k)) * e k + εp := by linarith [heval k hk]
  have hgr_disc := l1_discrete_gronwall_exp hL hε ht0 ht_mono he_step K le_rfl
  have hexp_le := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_leT hL)
  calc
    l1VecNorm (x K - y (way * t K)) = e K := rfl
    _ ≤ Real.exp (ode.l1LipConst R * t K) * e 0 +
          (K : ℝ) * Real.exp (ode.l1LipConst R * t K) * εp := hgr_disc
    _ ≤ Real.exp (ode.l1LipConst R * T) * l1VecNorm (x 0 - y 0) +
          (K : ℝ) * Real.exp (ode.l1LipConst R * T) * εp := by
      simp only [e, ht0, mul_zero]
      exact add_le_add (mul_le_mul_of_nonneg_right hexp_le (l1VecNorm_nonneg _))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg K)) hε)

/-- Global discrete Grönwall error bound for the full FGBFI algorithm: if `y` solves
$\dot{y} = \mathrm{rhs}(y)$ on `Set.uIcc 0 (way * T)` inside the interior ball of radius `r₀ < R`,
and the step-accuracy budget satisfies
`exp (L * T) * ‖x₀ - y 0‖₁ + (⌊T / minBallStep R δ⌋₊ + 1) * exp (L * T) * εp < R - r₀`,
then the FGBFI run succeeds without leaving `attractorBall d R` and satisfies
`‖fgbfiFinalState - y (way * T)‖₁ ≤ exp (L * T) * ‖x₀ - y 0‖₁ + K * exp (L * T) * εp`. -/
theorem fgbfi_global_error_le {d : ℕ} (ode : QuadraticODE d) {R r₀ δ way T εp : ℝ}
    (hδ : 0 < δ) (hT : 0 ≤ T) (hε : 0 ≤ εp) (hway : way = 1 ∨ way = -1)
    (evalStep : (Fin d → ℝ) → ℝ → (Fin d → ℝ)) {x₀ : Fin d → ℝ} {y : ℝ → (Fin d → ℝ)}
    (hy_deriv : ∀ s ∈ Set.uIcc 0 (way * T),
      HasDerivWithinAt y (ode.rhs (y s)) (Set.uIcc 0 (way * T)) s)
    (hy_ball : ∀ s ∈ Set.uIcc 0 (way * T), ‖WithLp.toLp 2 (y s)‖ ≤ r₀) (hr₀ : r₀ < R)
    (heval : ∀ (x : Fin d → ℝ) (dt : ℝ), x ∈ attractorBall d R → |dt| ≤ ode.stepLength δ x →
      l1VecNorm (evalStep x dt - ode.seriesSum x dt) ≤ εp)
    (hbudget : Real.exp (ode.l1LipConst R * T) * l1VecNorm (x₀ - y 0) +
      ((Nat.floor (T / ode.minBallStep R δ) : ℝ) + 1) *
        Real.exp (ode.l1LipConst R * T) * εp < R - r₀) :
    fgbfiSucceeded ode R δ way T evalStep hδ x₀ = true ∧
    (∀ p ∈ fgbfiTrace ode R δ way T evalStep hδ x₀, p.2 ∈ attractorBall d R) ∧
    l1VecNorm (fgbfiFinalState ode R δ way T evalStep hδ x₀ - y (way * T)) ≤
      Real.exp (ode.l1LipConst R * T) * l1VecNorm (x₀ - y 0) +
        (fgbfiStepCount ode R δ way T evalStep hδ x₀ : ℝ) *
          Real.exp (ode.l1LipConst R * T) * εp := by
  have hR_nn : 0 ≤ R :=
    ((norm_nonneg (WithLp.toLp 2 (y 0))).trans (hy_ball 0 Set.left_mem_uIcc)).trans hr₀.le
  have hL_nn : 0 ≤ ode.l1LipConst R := ode.l1LipConst_nonneg hR_nn
  have hway_abs : |way| ≤ 1 := by rcases hway with rfl | rfl <;> norm_num
  have hx0_err : l1VecNorm (x₀ - y 0) < R - r₀ := by
    have h1 : 1 ≤ Real.exp (ode.l1LipConst R * T) := Real.one_le_exp (mul_nonneg hL_nn hT)
    have h2 : 0 ≤ ((Nat.floor (T / ode.minBallStep R δ) : ℝ) + 1) *
        Real.exp (ode.l1LipConst R * T) * εp := by positivity
    nlinarith [l1VecNorm_nonneg (x₀ - y 0)]
  have hx0_ball : x₀ ∈ attractorBall d R := (mem_attractorBall_iff).mpr
    (by linarith [hy_ball 0 Set.left_mem_uIcc, euclidean_norm_le_add_l1VecNorm x₀ (y 0)])
  rcases fgbfi_terminates ode (way := way) hδ hT hx0_ball evalStep with
    ⟨_, hK_le, htrace, hinv, _, hfinal, hsucc_iff, hfail_imp⟩
  let K := fgbfiStepCount ode R δ way T evalStep hδ x₀
  let seq := fun k : ℕ ↦ (fgbfiStepStatePair ode δ way T evalStep)^[k] (0, x₀)
  have hK_le_real : (K : ℝ) ≤ (Nat.floor (T / ode.minBallStep R δ) : ℝ) + 1 := by
    exact_mod_cast hK_le
  have hseq_prop : ∀ k ≤ K, 0 ≤ (seq k).1 ∧ (seq k).1 ≤ T ∧ (seq k).2 ∈ attractorBall d R ∧
      l1VecNorm ((seq k).2 - y (way * (seq k).1)) ≤
        Real.exp (ode.l1LipConst R * (seq k).1) * l1VecNorm (x₀ - y 0) +
          (k : ℝ) * Real.exp (ode.l1LipConst R * (seq k).1) * εp := by
    intro k hk
    induction k with
    | zero => refine ⟨le_rfl, hT, hx0_ball, by simp [seq]⟩
    | succ j ih =>
      have hjK : j < K := Nat.lt_of_succ_le hk
      rcases ih hjK.le with ⟨hj0, _, hj_ball, hj_err⟩
      have hjT : (seq j).1 ≤ T := (hinv j hjK).1
      have hsucc_pair : seq (j + 1) = (fgbfiNextTime ode δ T (seq j).1 (seq j).2,
          fgbfiStepState ode evalStep δ way T (seq j).1 (seq j).2) := by
        simp [seq, Function.iterate_succ_apply']; rfl
      have ht_le : (seq j).1 ≤ (seq (j + 1)).1 := hsucc_pair ▸ le_fgbfiNextTime ode hδ hjT (seq j).2
      have htNext_leT : (seq (j + 1)).1 ≤ T :=
        hsucc_pair ▸ fgbfiNextTime_le ode δ T (seq j).1 (seq j).2
      have hdt_adm : (seq (j + 1)).1 - (seq j).1 ≤ ode.stepLength δ (seq j).2 := by
        rw [hsucc_pair, fgbfiNextTime_eq_add_dtMag, add_sub_cancel_left]
        exact fgbfiDtMag_le_stepLength ode δ T (seq j).1 (seq j).2
      have hstep_exp : Real.exp (ode.l1LipConst R * ((seq (j + 1)).1 - (seq j).1)) *
            Real.exp (ode.l1LipConst R * (seq j).1) =
          Real.exp (ode.l1LipConst R * (seq (j + 1)).1) := by rw [← Real.exp_add]; congr 1; ring
      have hexp_T := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htNext_leT hL_nn)
      have hstep_budget : ∀ m : ℕ, m ≤ K → Real.exp (ode.l1LipConst R * (seq (j + 1)).1) *
            l1VecNorm (x₀ - y 0) + (m : ℝ) * Real.exp (ode.l1LipConst R * (seq (j + 1)).1) * εp <
          R - r₀ := fun m hm ↦ by
        have h1 := mul_le_mul_of_nonneg_right hexp_T (l1VecNorm_nonneg (x₀ - y 0))
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul (le_trans (Nat.cast_le.mpr hm)
          hK_le_real) hexp_T (Real.exp_pos _).le (by positivity)) hε
        linarith
      have herr_step_le : Real.exp (ode.l1LipConst R * ((seq (j + 1)).1 - (seq j).1)) *
            l1VecNorm ((seq j).2 - y (way * (seq j).1)) ≤
          Real.exp (ode.l1LipConst R * (seq (j + 1)).1) * l1VecNorm (x₀ - y 0) +
            (j : ℝ) * Real.exp (ode.l1LipConst R * (seq (j + 1)).1) * εp := calc
        _ ≤ Real.exp (ode.l1LipConst R * ((seq (j + 1)).1 - (seq j).1)) *
              (Real.exp (ode.l1LipConst R * (seq j).1) * l1VecNorm (x₀ - y 0) +
                (j : ℝ) * Real.exp (ode.l1LipConst R * (seq j).1) * εp) :=
          mul_le_mul_of_nonneg_left hj_err (Real.exp_pos _).le
        _ = (Real.exp (ode.l1LipConst R * ((seq (j + 1)).1 - (seq j).1)) *
              Real.exp (ode.l1LipConst R * (seq j).1)) * l1VecNorm (x₀ - y 0) +
            (j : ℝ) * (Real.exp (ode.l1LipConst R * ((seq (j + 1)).1 - (seq j).1)) *
              Real.exp (ode.l1LipConst R * (seq j).1)) * εp := by ring
        _ = _ := by rw [hstep_exp]
      have hboot := fgbfi_seriesSum_stay_and_error_step ode hδ hway hy_deriv hy_ball hr₀
        hj0 ht_le htNext_leT hdt_adm (herr_step_le.trans_lt (hstep_budget j hjK.le))
      let dt := fgbfiSignedDt ode δ way T (seq j).1 (seq j).2
      have hdt_eq : dt = way * ((seq (j + 1)).1 - (seq j).1) := by
        dsimp only [dt]
        rw [fgbfiSignedDt_def, hsucc_pair, fgbfiNextTime_eq_add_dtMag, add_sub_cancel_left]
      have hnext_err : l1VecNorm ((seq (j + 1)).2 - y (way * (seq (j + 1)).1)) ≤
            Real.exp (ode.l1LipConst R * (seq (j + 1)).1) * l1VecNorm (x₀ - y 0) +
              ((j + 1 : ℕ) : ℝ) * Real.exp (ode.l1LipConst R * (seq (j + 1)).1) * εp := by
        have htri : l1VecNorm ((seq (j + 1)).2 - y (way * (seq (j + 1)).1)) ≤
            εp + Real.exp (ode.l1LipConst R * ((seq (j + 1)).1 - (seq j).1)) *
              l1VecNorm ((seq j).2 - y (way * (seq j).1)) := by
          have hsnd : (seq (j + 1)).2 = evalStep (seq j).2 dt := by
            rw [hsucc_pair, fgbfiStepState_def]
          rw [hsnd, ← sub_add_sub_cancel (evalStep (seq j).2 dt) (ode.seriesSum (seq j).2 dt)
              (y (way * (seq (j + 1)).1))]
          refine (l1VecNorm_add_le _ _).trans (add_le_add (heval (seq j).2 dt hj_ball
            (abs_fgbfiSignedDt_le_stepLength ode hδ hjT hway_abs (seq j).2)) ?_)
          rw [hdt_eq]; exact hboot.2
        have h1_le : εp ≤ Real.exp (ode.l1LipConst R * (seq (j + 1)).1) * εp := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (Real.one_le_exp (mul_nonneg hL_nn (hj0.trans ht_le))) hε
        calc
          _ ≤ Real.exp (ode.l1LipConst R * (seq (j + 1)).1) * εp +
                (Real.exp (ode.l1LipConst R * (seq (j + 1)).1) * l1VecNorm (x₀ - y 0) +
                  (j : ℝ) * Real.exp (ode.l1LipConst R * (seq (j + 1)).1) * εp) := by linarith
          _ = Real.exp (ode.l1LipConst R * (seq (j + 1)).1) * l1VecNorm (x₀ - y 0) +
                ((j + 1 : ℕ) : ℝ) * Real.exp (ode.l1LipConst R * (seq (j + 1)).1) * εp := by
              push_cast; ring
      have hlt_margin := hnext_err.trans_lt (hstep_budget (j + 1) hk)
      have hnext_ball : (seq (j + 1)).2 ∈ attractorBall d R := (mem_attractorBall_iff).mpr (by
        have hwt := hy_ball (way * (seq (j + 1)).1)
          (mul_mem_uIcc_of_abs_eq_one hway (hj0.trans ht_le) htNext_leT)
        linarith [euclidean_norm_le_add_l1VecNorm (seq (j + 1)).2 (y (way * (seq (j + 1)).1))])
      exact ⟨hj0.trans ht_le, htNext_leT, hnext_ball, hnext_err⟩
  have hK_prop := hseq_prop K le_rfl
  have hsucc : fgbfiSucceeded ode R δ way T evalStep hδ x₀ = true := by
    by_contra hf; exact hfail_imp (Bool.eq_false_iff.mpr hf) hK_prop.2.2.1
  refine ⟨hsucc, fun p hp ↦ ?_, ?_⟩
  · rw [htrace, List.mem_ofFn] at hp; rcases hp with ⟨k, rfl⟩
    exact (hseq_prop (k.1 + 1) k.isLt).2.2.1
  · have hgoal := hK_prop.2.2.2; rw [(hsucc_iff.mp hsucc).2] at hgoal; rw [hfinal]; exact hgoal

/-- Backward-forward return criterion ($\varepsilon_R$ check): for any exact ODE solution `y`
on `[0, T]` strictly inside `{x | ‖WithLp.toLp 2 x‖ < R}` and any tolerance `εR > 0`, there
exists `εp > 0` such that any evaluator with step error `≤ εp` completes forward (`[0, T]`) and
backward (`way = -1`) FGBFI inside `attractorBall d R` with return error at most `εR`. -/
theorem fgbfi_forward_backward_return_bound {d : ℕ} (ode : QuadraticODE d) {R δ T εR : ℝ}
    (hδ : 0 < δ) (hT : 0 ≤ T) (hεR : 0 < εR) {x₀ : Fin d → ℝ} {y : ℝ → (Fin d → ℝ)}
    (hy0 : y 0 = x₀)
    (hy_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt y (ode.rhs (y s)) (Set.Icc 0 T) s)
    (hy_open : ∀ s ∈ Set.Icc 0 T, ‖WithLp.toLp 2 (y s)‖ < R) :
    ∃ εp > 0, ∀ evalStep : (Fin d → ℝ) → ℝ → (Fin d → ℝ),
      (∀ (x : Fin d → ℝ) (dt : ℝ), x ∈ attractorBall d R → |dt| ≤ ode.stepLength δ x →
        l1VecNorm (evalStep x dt - ode.seriesSum x dt) ≤ εp) →
      let xFwd := fgbfiFinalState ode R δ 1 T evalStep hδ x₀
      let xRet := fgbfiFinalState ode R δ (-1) T evalStep hδ xFwd
      fgbfiSucceeded ode R δ 1 T evalStep hδ x₀ = true ∧
      fgbfiSucceeded ode R δ (-1) T evalStep hδ xFwd = true ∧
      xFwd ∈ attractorBall d R ∧ xRet ∈ attractorBall d R ∧
      l1VecNorm (xRet - x₀) ≤ εR ∧ ‖WithLp.toLp 2 (xRet - x₀)‖ ≤ εR := by
  have hy_cont : ContinuousOn y (Set.Icc 0 T) := fun s hs ↦ (hy_deriv s hs).continuousWithinAt
  have hnorm_cont : ContinuousOn (fun s : ℝ ↦ ‖WithLp.toLp 2 (y s)‖) (Set.Icc 0 T) :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous.comp_continuousOn
      hy_cont).norm
  obtain ⟨sMax, hsMax, hsMax_isMax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT) hnorm_cont
  let r₀ : ℝ := ‖WithLp.toLp 2 (y sMax)‖
  have hr₀_lt : r₀ < R := hy_open sMax hsMax
  have hL_nn : 0 ≤ ode.l1LipConst R := ode.l1LipConst_nonneg ((norm_nonneg _).trans hr₀_lt.le)
  let Kmax : ℝ := (Nat.floor (T / ode.minBallStep R δ) : ℝ) + 1
  let E : ℝ := Real.exp (ode.l1LipConst R * T)
  let C : ℝ := (E + 1) * Kmax * E
  have hKmax_pos : 0 < Kmax := by positivity
  have hE_ge1 : 1 ≤ E := Real.one_le_exp (mul_nonneg hL_nn hT)
  have hC_pos : 0 < C := by positivity
  let εp : ℝ := min ((R - r₀) / 2) εR / C
  have hεp_pos : 0 < εp := div_pos (lt_min (half_pos (sub_pos.mpr hr₀_lt)) hεR) hC_pos
  have hC_mul : C * εp = min ((R - r₀) / 2) εR := mul_div_cancel₀ _ hC_pos.ne'
  have hC_lt_margin : C * εp < R - r₀ :=
    hC_mul ▸ (min_le_left _ _).trans_lt (half_lt_self (sub_pos.mpr hr₀_lt))
  refine ⟨εp, hεp_pos, fun evalStep heval ↦ ?_⟩
  have hy_fwd_deriv : ∀ s ∈ Set.uIcc 0 (1 * T),
      HasDerivWithinAt y (ode.rhs (y s)) (Set.uIcc 0 (1 * T)) s := by
    simpa only [one_mul, Set.uIcc_of_le hT] using hy_deriv
  have hy_fwd_ball : ∀ s ∈ Set.uIcc 0 (1 * T), ‖WithLp.toLp 2 (y s)‖ ≤ r₀ := fun s hs ↦ by
    rw [one_mul, Set.uIcc_of_le hT] at hs; exact hsMax_isMax hs
  have hbudget_fwd : E * l1VecNorm (x₀ - y 0) + Kmax * E * εp < R - r₀ := by
    rw [hy0, sub_self, l1VecNorm_zero, mul_zero, zero_add]
    have hK_le : Kmax * E ≤ C := by
      dsimp only [C]; nlinarith [mul_pos hKmax_pos (Real.exp_pos (ode.l1LipConst R * T))]
    nlinarith
  rcases fgbfi_global_error_le ode (way := 1) hδ hT hεp_pos.le (Or.inl rfl) evalStep
      hy_fwd_deriv hy_fwd_ball hr₀_lt heval hbudget_fwd with ⟨hfwd_succ, hfwd_mem, hfwd_err⟩
  let xFwd := fgbfiFinalState ode R δ 1 T evalStep hδ x₀
  have hx0_ball : x₀ ∈ attractorBall d R :=
    (mem_attractorBall_iff).mpr (hy0 ▸ (hy_open 0 ⟨le_rfl, hT⟩).le)
  have hfwd_steps : (fgbfiStepCount ode R δ 1 T evalStep hδ x₀ : ℝ) ≤ Kmax := by
    dsimp only [Kmax]; exact_mod_cast fgbfiStepCount_le ode (way := 1) hδ hT hx0_ball evalStep
  have hfwd_err_Kmax : l1VecNorm (xFwd - y T) ≤ Kmax * E * εp := by
    have h1 :
        l1VecNorm (xFwd - y T) ≤ (fgbfiStepCount ode R δ 1 T evalStep hδ x₀ : ℝ) * E * εp := by
      simpa only [hy0, sub_self, l1VecNorm_zero, mul_zero, zero_add, one_mul] using hfwd_err
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hfwd_steps (Real.exp_pos _).le) hεp_pos.le)
  have hxFwd_ball : xFwd ∈ attractorBall d R := by
    dsimp only [xFwd]; rw [fgbfiFinalState_eq_getLast]
    exact hfwd_mem _ (List.getLast_mem (fgbfiTrace_ne_nil ode R δ 1 T evalStep hδ x₀))
  let yb : ℝ → (Fin d → ℝ) := fun s ↦ y (T + s)
  have hyb_deriv : ∀ s ∈ Set.uIcc 0 ((-1) * T),
      HasDerivWithinAt yb (ode.rhs (yb s)) (Set.uIcc 0 ((-1) * T)) s := fun s hs ↦ by
    rw [neg_one_mul, Set.uIcc_of_ge (neg_nonpos.mpr hT)] at hs ⊢
    have hmap : Set.MapsTo (fun u : ℝ ↦ T + u) (Set.Icc (-T) 0) (Set.Icc 0 T) :=
      fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
    simpa only [Function.comp_def, one_smul, yb] using
      (hy_deriv (T + s) (hmap hs)).scomp s ((hasDerivAt_id s).const_add T).hasDerivWithinAt hmap
  have hyb_ball : ∀ s ∈ Set.uIcc 0 ((-1) * T), ‖WithLp.toLp 2 (yb s)‖ ≤ r₀ := fun s hs ↦ by
    rw [neg_one_mul, Set.uIcc_of_ge (neg_nonpos.mpr hT)] at hs
    exact hsMax_isMax ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmul : E * l1VecNorm (xFwd - yb 0) ≤ E * (Kmax * E * εp) := by
    rw [show yb 0 = y T by simp [yb]]
    exact mul_le_mul_of_nonneg_left hfwd_err_Kmax (Real.exp_pos (ode.l1LipConst R * T)).le
  have hC_eq : E * (Kmax * E * εp) + Kmax * E * εp = C * εp := by dsimp only [C]; ring
  rcases fgbfi_global_error_le ode (way := -1) hδ hT hεp_pos.le (Or.inr rfl) evalStep
      hyb_deriv hyb_ball hr₀_lt heval
      (by linarith : E * l1VecNorm (xFwd - yb 0) + Kmax * E * εp < R - r₀) with
    ⟨hbwd_succ, hbwd_mem, hbwd_err⟩
  let xRet := fgbfiFinalState ode R δ (-1) T evalStep hδ xFwd
  have hxRet_ball : xRet ∈ attractorBall d R := by
    dsimp only [xRet]; rw [fgbfiFinalState_eq_getLast]
    exact hbwd_mem _ (List.getLast_mem (fgbfiTrace_ne_nil ode R δ (-1) T evalStep hδ xFwd))
  have hbwd_steps : (fgbfiStepCount ode R δ (-1) T evalStep hδ xFwd : ℝ) ≤ Kmax := by
    dsimp only [Kmax]; exact_mod_cast fgbfiStepCount_le ode (way := -1) hδ hT hxFwd_ball evalStep
  have hbwd_l1 : l1VecNorm (xRet - x₀) ≤ εR := by
    rw [show x₀ = yb ((-1) * T) by simp [yb, hy0]]
    have hstep_bwd := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hbwd_steps (Real.exp_pos (ode.l1LipConst R * T)).le) hεp_pos.le
    have hC_le : C * εp ≤ εR := hC_mul ▸ min_le_right _ _
    linarith
  exact ⟨hfwd_succ, hbwd_succ, hxFwd_ball, hxRet_ball, hbwd_l1,
    (euclidean_norm_le_l1VecNorm _).trans hbwd_l1⟩

/-- Polynomial-truncation realization of the forward-backward return criterion: constructs `deg`
with `1 ≤ deg x` using `ode.partialSum` achieving return error at most `εR > 0`. -/
theorem fgbfi_polynomial_forward_backward_return {d : ℕ} (ode : QuadraticODE d)
    {R δ T εR : ℝ} (hδ : 0 < δ) (hT : 0 ≤ T) (hεR : 0 < εR) {x₀ : Fin d → ℝ}
    {y : ℝ → (Fin d → ℝ)} (hy0 : y 0 = x₀)
    (hy_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt y (ode.rhs (y s)) (Set.Icc 0 T) s)
    (hy_open : ∀ s ∈ Set.Icc 0 T, ‖WithLp.toLp 2 (y s)‖ < R) :
    ∃ (εp : ℝ) (deg : (Fin d → ℝ) → ℕ), 0 < εp ∧ (∀ x : Fin d → ℝ, 1 ≤ deg x) ∧
      let evalPoly := fun x dt ↦ ode.partialSum x (deg x) dt
      let xFwd := fgbfiFinalState ode R δ 1 T evalPoly hδ x₀
      let xRet := fgbfiFinalState ode R δ (-1) T evalPoly hδ xFwd
      fgbfiSucceeded ode R δ 1 T evalPoly hδ x₀ = true ∧
      fgbfiSucceeded ode R δ (-1) T evalPoly hδ xFwd = true ∧
      xFwd ∈ attractorBall d R ∧ xRet ∈ attractorBall d R ∧
      l1VecNorm (xRet - x₀) ≤ εR ∧ ‖WithLp.toLp 2 (xRet - x₀)‖ ≤ εR := by
  obtain ⟨εp, hεp, hret⟩ := fgbfi_forward_backward_return_bound ode hδ hT hεR hy0 hy_deriv hy_open
  obtain ⟨deg, hdeg1, hdeg_err⟩ := fgbfi_polynomial_step_error ode hδ hεp
  exact ⟨εp, deg, hεp, hdeg1,
    hret (fun x dt ↦ ode.partialSum x (deg x) dt) (fun x dt _ hdt ↦ hdeg_err x dt hdt)⟩

end TruncationAndGronwall

section Section4MetricsAndRK4

/-- Section 4 Euclidean trajectory return distance $\rho(t) = \|x(t) - x(t_0)\|_2$. -/
def trajectoryDist {d : ℕ} (x : ℝ → (Fin d → ℝ)) (t₀ t : ℝ) : ℝ := ‖WithLp.toLp 2 (x t - x t₀)‖

/-- Unfolding lemma for `trajectoryDist`. -/
theorem trajectoryDist_def {d : ℕ} (x : ℝ → (Fin d → ℝ)) (t₀ t : ℝ) :
    trajectoryDist x t₀ t = ‖WithLp.toLp 2 (x t - x t₀)‖ := rfl

/-- At the initial time `t₀`, `trajectoryDist x t₀ t₀ = 0`. -/
@[simp] theorem trajectoryDist_self {d : ℕ} (x : ℝ → (Fin d → ℝ)) (t₀ : ℝ) :
    trajectoryDist x t₀ t₀ = 0 := by simp [trajectoryDist_def]

/-- Nonnegativity of `trajectoryDist`. -/
theorem trajectoryDist_nonneg {d : ℕ} (x : ℝ → (Fin d → ℝ)) (t₀ t : ℝ) :
    0 ≤ trajectoryDist x t₀ t := norm_nonneg _

/-- Exact 3-dimensional Euclidean formula for $\rho(t)$ from Section 4 of the paper. -/
theorem trajectoryDist_fin_three (x : ℝ → (Fin 3 → ℝ)) (t₀ t : ℝ) :
    trajectoryDist x t₀ t = Real.sqrt ((x t 0 - x t₀ 0) ^ 2 +
      (x t 1 - x t₀ 1) ^ 2 + (x t 2 - x t₀ 2) ^ 2) := by
  rw [trajectoryDist_def, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

/-- Autonomous explicit 4th-order Runge--Kutta trajectory for `ode.rhs` with fixed step `h`,
built directly on `rk4Trajectory` from
`PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour`. -/
def autonomousRK4Trajectory {d : ℕ} (ode : QuadraticODE d) (h : ℝ) (x₀ : Fin d → ℝ) :
    ℕ → (Fin d → ℝ) := rk4Trajectory (fun _ ↦ ode.rhs) h 0 x₀

/-- Initial value of `autonomousRK4Trajectory`. -/
@[simp] theorem autonomousRK4Trajectory_zero {d : ℕ} (ode : QuadraticODE d) (h : ℝ)
    (x₀ : Fin d → ℝ) : autonomousRK4Trajectory ode h x₀ 0 = x₀ := rfl

/-- One-step update of `autonomousRK4Trajectory`. -/
@[simp] theorem autonomousRK4Trajectory_succ {d : ℕ} (ode : QuadraticODE d) (h : ℝ)
    (x₀ : Fin d → ℝ) (k : ℕ) : autonomousRK4Trajectory ode h x₀ (k + 1) =
      rk4Step (fun _ ↦ ode.rhs) h 0 (autonomousRK4Trajectory ode h x₀ k) := by
  rw [autonomousRK4Trajectory, rk4Trajectory_succ, rk4Step_autonomous_eq]

/-- Section 4 RK4 terminal Euclidean error
$\varepsilon^{\{\mathrm{rk4}\}} = \|X^{\mathrm{rk4}}_N - x_{\mathrm{ref}}\|_2$. -/
def rk4TerminalError {d : ℕ} (ode : QuadraticODE d) (h : ℝ) (x₀ xRef : Fin d → ℝ) (N : ℕ) : ℝ :=
  ‖WithLp.toLp 2 (autonomousRK4Trajectory ode h x₀ N - xRef)‖

/-- Unfolding lemma for `rk4TerminalError`. -/
theorem rk4TerminalError_def {d : ℕ} (ode : QuadraticODE d) (h : ℝ) (x₀ xRef : Fin d → ℝ)
    (N : ℕ) : rk4TerminalError ode h x₀ xRef N =
      ‖WithLp.toLp 2 (autonomousRK4Trajectory ode h x₀ N - xRef)‖ := rfl

/-- Nonnegativity of `rk4TerminalError`. -/
theorem rk4TerminalError_nonneg {d : ℕ} (ode : QuadraticODE d) (h : ℝ) (x₀ xRef : Fin d → ℝ)
    (N : ℕ) : 0 ≤ rk4TerminalError ode h x₀ xRef N := norm_nonneg _

/-- Exact 3-dimensional Euclidean formula for $\varepsilon^{\{\mathrm{rk4}\}}$ from Section 4. -/
theorem rk4TerminalError_fin_three (ode : QuadraticODE 3) (h : ℝ) (x₀ xRef : Fin 3 → ℝ) (N : ℕ) :
    let xRK := autonomousRK4Trajectory ode h x₀ N
    rk4TerminalError ode h x₀ xRef N = Real.sqrt ((xRK 0 - xRef 0) ^ 2 +
      (xRK 1 - xRef 1) ^ 2 + (xRK 2 - xRef 2) ^ 2) := by
  dsimp only; rw [rk4TerminalError_def, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

/-- Comparison against the exact FGBFI reference trajectory on `[0, T]` inside `attractorBall d R`.
-/
theorem rk4TerminalError_eq_dist_to_fgbfi_exact {d : ℕ} (ode : QuadraticODE d) {R δ T h : ℝ}
    (hδ : 0 < δ) (hT : 0 ≤ T) {x₀ : Fin d → ℝ} {y : ℝ → (Fin d → ℝ)} (hy0 : y 0 = x₀)
    (hy_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt y (ode.rhs (y s)) (Set.Icc 0 T) s)
    (hy_ball : ∀ s ∈ Set.Icc 0 T, y s ∈ attractorBall d R) (N : ℕ) :
    rk4TerminalError ode h x₀ (y T) N = ‖WithLp.toLp 2 (autonomousRK4Trajectory ode h x₀ N -
      fgbfiFinalState ode R δ 1 T ode.seriesSum hδ x₀)‖ := by
  have hfwd := fgbfi_exact_matches_ode_solution ode hδ hT (Or.inl rfl) hy0
    (by simpa [Set.uIcc_of_le hT] using hy_deriv) (by simpa [Set.uIcc_of_le hT] using hy_ball)
  rw [rk4TerminalError_def, show fgbfiFinalState ode R δ 1 T ode.seriesSum hδ x₀ = y T by
    simpa only [one_mul] using hfwd.2.2.2.2]

end Section4MetricsAndRK4

section ConcreteWitnesses

/-- Concrete 1-dimensional nonlinear logistic ODE $\dot{x} = x - x^2$. -/
def logisticScalarODE : QuadraticODE 1 where
  lin := Matrix.of fun _ _ ↦ 1
  quad _ := Matrix.of fun _ _ ↦ -1

/-- Exact logistic trajectory $y(t) = (1 + e^{-t})^{-1}$ starting at $x_0 = 1 / 2$. -/
def logisticSol (t : ℝ) : Fin 1 → ℝ := fun _ ↦ (1 + Real.exp (-t))⁻¹

/-- Derivative identity $\dot{y}(t) = \mathrm{rhs}(y(t))$ for the 1D logistic ODE. -/
theorem logisticSol_hasDerivAt (t : ℝ) :
    HasDerivAt logisticSol (logisticScalarODE.rhs (logisticSol t)) t := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  refine (((hasDerivAt_neg t).exp.const_add 1).inv (by positivity)).congr_deriv ?_
  dsimp only; simp only [logisticScalarODE, QuadraticODE.rhs_apply, QuadraticODE.quadMap_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, logisticSol]
  field_simp; ring

/-- The exact logistic trajectory stays strictly inside the unit Euclidean ball for all `t`. -/
theorem logisticSol_norm_lt_one (t : ℝ) : ‖WithLp.toLp 2 (logisticSol t)‖ < 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp only [Fin.isValue, Real.norm_eq_abs, sq_abs]
  change Real.sqrt ((1 + Real.exp (-t))⁻¹ ^ 2) < 1
  rw [Real.sqrt_sq (by positivity)]
  exact inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-t)])

/-- Non-vacuous 1D nonlinear witness instantiating `fgbfi_exact_matches_ode_solution` and
`fgbfi_polynomial_forward_backward_return` on `R = 2`, `δ = 1`, `T = 1`, `εR = 1 / 100`. -/
theorem logistic_fgbfi_witness :
    let x₀ : Fin 1 → ℝ := fun _ ↦ 1 / 2
    fgbfiSucceeded logisticScalarODE 2 1 1 1 logisticScalarODE.seriesSum one_pos x₀ = true ∧
    fgbfiFinalState logisticScalarODE 2 1 1 1 logisticScalarODE.seriesSum one_pos x₀ =
      logisticSol 1 ∧
    ∃ (εp : ℝ) (deg : (Fin 1 → ℝ) → ℕ), 0 < εp ∧ (∀ x, 1 ≤ deg x) ∧
      let evalPoly := fun x dt ↦ logisticScalarODE.partialSum x (deg x) dt
      let xFwd := fgbfiFinalState logisticScalarODE 2 1 1 1 evalPoly one_pos x₀
      let xRet := fgbfiFinalState logisticScalarODE 2 1 (-1) 1 evalPoly one_pos xFwd
      fgbfiSucceeded logisticScalarODE 2 1 1 1 evalPoly one_pos x₀ = true ∧
      fgbfiSucceeded logisticScalarODE 2 1 (-1) 1 evalPoly one_pos xFwd = true ∧
      ‖WithLp.toLp 2 (xRet - x₀)‖ ≤ 1 / 100 := by
  let x₀ : Fin 1 → ℝ := fun _ ↦ 1 / 2
  have hy0 : logisticSol 0 = x₀ := by ext i; norm_num [logisticSol, x₀]
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt logisticSol (logisticScalarODE.rhs (logisticSol s)) (Set.Icc 0 1) s :=
    fun s _ ↦ (logisticSol_hasDerivAt s).hasDerivWithinAt
  have hball : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖WithLp.toLp 2 (logisticSol s)‖ < 2 :=
    fun s _ ↦ (logisticSol_norm_lt_one s).trans one_lt_two
  have hex := fgbfi_exact_matches_ode_solution logisticScalarODE one_pos zero_le_one (Or.inl rfl)
    hy0 (by simpa [Set.uIcc_of_le zero_le_one] using hderiv) (fun s hs ↦
      (mem_attractorBall_iff).mpr (hball s (by simpa [Set.uIcc_of_le zero_le_one] using hs)).le)
  rcases fgbfi_polynomial_forward_backward_return logisticScalarODE
      one_pos zero_le_one (by norm_num : (0 : ℝ) < 1 / 100) hy0 hderiv hball with
    ⟨εp, deg, hεp, hdeg1, h1, h2, _, _, _, hnorm⟩
  exact ⟨hex.1, by simpa only [one_mul] using hex.2.2.2.2, εp, deg, hεp, hdeg1, h1, h2, hnorm⟩

/-- Concrete 3-dimensional nonlinear quadratic ODE
$\dot{x}_0 = -x_1,\ \dot{x}_1 = x_0,\ \dot{x}_2 = x_0 x_1$. -/
def periodic3DODE : QuadraticODE 3 where
  lin := Matrix.of fun i j ↦ match i, j with | 0, 1 => -1 | 1, 0 => 1 | _, _ => 0
  quad k := match k with
    | 2 => Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 / 2 | 1, 0 => 1 / 2 | _, _ => 0
    | _ => 0

/-- Exact $2\pi$-periodic trajectory $y(t) = (\cos t, \sin t, \frac{1}{2}\sin^2 t)$ starting at
$(1, 0, 0)$. -/
def periodic3DSol (t : ℝ) : Fin 3 → ℝ :=
  fun i ↦ match i with | 0 => Real.cos t | 1 => Real.sin t | 2 => (Real.sin t) ^ 2 / 2

/-- Derivative identity $\dot{y}(t) = \mathrm{rhs}(y(t))$ for `periodic3DODE`. -/
theorem periodic3DSol_hasDerivAt (t : ℝ) :
    HasDerivAt periodic3DSol (periodic3DODE.rhs (periodic3DSol t)) t := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · refine (Real.hasDerivAt_cos t).congr_deriv ?_
    dsimp only; simp [periodic3DODE, periodic3DSol, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · refine (Real.hasDerivAt_sin t).congr_deriv ?_
    dsimp only; simp [periodic3DODE, periodic3DSol, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · change HasDerivAt (fun s : ℝ ↦ (Real.sin s) ^ 2 / 2)
      (periodic3DODE.rhs (periodic3DSol t) 2) t
    rw [show (fun s : ℝ ↦ (Real.sin s) ^ 2 / 2) = fun s ↦ (Real.sin s * Real.sin s) / 2 by
      ext s; ring]
    refine (((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_sin t)).div_const 2).congr_deriv ?_
    simp [periodic3DODE, periodic3DSol, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- `periodic3DSol` stays strictly inside the open Euclidean ball of radius `2` for all `t`. -/
theorem periodic3DSol_norm_lt_two (t : ℝ) : ‖WithLp.toLp 2 (periodic3DSol t)‖ < 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Fin.isValue, Real.norm_eq_abs, sq_abs]
  change Real.sqrt ((Real.cos t) ^ 2 + (Real.sin t) ^ 2 + ((Real.sin t) ^ 2 / 2) ^ 2) < 2
  have hsum : (Real.cos t) ^ 2 + (Real.sin t) ^ 2 + ((Real.sin t) ^ 2 / 2) ^ 2 < 2 ^ 2 := by
    have hcs := Real.cos_sq_add_sin_sq t
    have hs1 : (Real.sin t) ^ 2 ≤ 1 := Real.sin_sq_le_one t
    have hs0 : 0 ≤ (Real.sin t) ^ 2 := sq_nonneg _
    nlinarith
  exact (Real.sqrt_lt' (by norm_num)).mpr hsum

/-- Exact $2\pi$-periodicity witnessed by the Section 4 metric $\rho(2\pi) = 0$. -/
@[simp] theorem periodic3DSol_periodic : trajectoryDist periodic3DSol 0 (2 * Real.pi) = 0 := by
  simp [trajectoryDist_fin_three, periodic3DSol]

/-- Non-vacuous 3D nonlinear periodic witness instantiating exact forward-backward return,
polynomial forward-backward return with $\varepsilon_R = 1/100$, and Section 4 RK4 comparison on
`R = 2`, `δ = 1`, `T = 2 * Real.pi`. -/
theorem periodic3D_fgbfi_witness (h : ℝ) (N : ℕ) :
    let x₀ : Fin 3 → ℝ := periodic3DSol 0
    let T : ℝ := 2 * Real.pi
    let xFwdEx := fgbfiFinalState periodic3DODE 2 1 1 T periodic3DODE.seriesSum one_pos x₀
    let xRetEx := fgbfiFinalState periodic3DODE 2 1 (-1) T periodic3DODE.seriesSum one_pos xFwdEx
    xFwdEx = x₀ ∧ xRetEx = x₀ ∧ rk4TerminalError periodic3DODE h x₀ (periodic3DSol T) N =
      ‖WithLp.toLp 2 (autonomousRK4Trajectory periodic3DODE h x₀ N - xFwdEx)‖ ∧
    ∃ (εp : ℝ) (deg : (Fin 3 → ℝ) → ℕ), 0 < εp ∧ (∀ x, 1 ≤ deg x) ∧
      let evalPoly := fun x dt ↦ periodic3DODE.partialSum x (deg x) dt
      let xFwd := fgbfiFinalState periodic3DODE 2 1 1 T evalPoly one_pos x₀
      let xRet := fgbfiFinalState periodic3DODE 2 1 (-1) T evalPoly one_pos xFwd
      fgbfiSucceeded periodic3DODE 2 1 1 T evalPoly one_pos x₀ = true ∧
      fgbfiSucceeded periodic3DODE 2 1 (-1) T evalPoly one_pos xFwd = true ∧
      ‖WithLp.toLp 2 (xRet - x₀)‖ ≤ 1 / 100 := by
  let x₀ : Fin 3 → ℝ := periodic3DSol 0
  let T : ℝ := 2 * Real.pi
  have hT : 0 ≤ T := by positivity
  have hderiv : ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt periodic3DSol (periodic3DODE.rhs (periodic3DSol s)) (Set.Icc 0 T) s :=
    fun s _ ↦ (periodic3DSol_hasDerivAt s).hasDerivWithinAt
  have hopen : ∀ s ∈ Set.Icc 0 T, ‖WithLp.toLp 2 (periodic3DSol s)‖ < 2 :=
    fun s _ ↦ periodic3DSol_norm_lt_two s
  have hex := fgbfi_exact_forward_backward_return periodic3DODE one_pos hT rfl hderiv
    (fun s hs ↦ (mem_attractorBall_iff).mpr (hopen s hs).le)
  have hper : periodic3DSol T = x₀ := by ext i; fin_cases i <;> simp [periodic3DSol, x₀, T]
  have hrk := rk4TerminalError_eq_dist_to_fgbfi_exact periodic3DODE (h := h) one_pos hT rfl hderiv
    (fun s hs ↦ (mem_attractorBall_iff).mpr (hopen s hs).le) N
  rcases fgbfi_polynomial_forward_backward_return periodic3DODE
      one_pos hT (by norm_num : (0 : ℝ) < 1 / 100) rfl hderiv hopen with
    ⟨εp, deg, hεp, hdeg1, h1, h2, _, _, _, hnorm⟩
  exact ⟨hex.1.trans hper, hex.2.1, hrk, εp, deg, hεp, hdeg1, h1, h2, hnorm⟩

end ConcreteWitnesses

end Papers.arxiv_2011_10664
