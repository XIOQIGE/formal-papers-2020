module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andronikos Paliathanasis, "New cosmological
   solutions in hybrid metric-Palatini gravity from dynamical symmetries", arXiv:2011.05615
   (v1), https://arxiv.org/abs/2011.05615, DOI: https://doi.org/10.1142/S0217732321501005.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2011_05615.HybridGravity
import PaperLib.Analysis.ODE.AnalyticSystem
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Singularity Analysis and Exact/Analytic Solutions for Potential $V_A$

This module formalizes Sections 3.2 and 4.1 of *New cosmological solutions in hybrid
metric-Palatini gravity from dynamical symmetries* (`arXiv:2011.05615v1`), under standard Lean
axioms.

## Main contents

1. **Ablowitz–Ramani–Segur (ARS) singularity analysis (Section 3.2)**:
   `HasLeadingOrderBalance`, `arsPerturbedResidual`, `arsLinearizedCoeff`, `IsARSResonance`,
   and `IsARSConsistentUpTo`, plus real-analytic inverse-solution existence (`w = 1 / r`) via
   `ODE.exists_analyticAt_autonomous_ode_cauchy`.
2. **Potential $V_A(\phi) = V_0 (1 + \phi)^2$ (Section 4.1, `Eqs. (30)`–`(40)`)**:
   Polar transformation `polarToHybrid`, `lagrangianA` pullback from `hybridGaugeLagrangian`,
   Euler–Lagrange equivalence `lagrangianA_el_iff`, conserved charge `phiA_polar`, reduced ODE
   `reducedOdeA`, FTC quadrature `quadratureA_integral`, both ARS branches (`p = -1` with
   repaired `V_0 = 6 / r_0^2` and `p = 1/2` with `Φ_A = -r_0^4`), resonance `s = -1`, explicit
   Laurent/Puiseux residuals (`r_6, r_{12}` and `r_3, r_6`), convergent analytic `1 / r`,
   leading angles `θ_A, θ_B`, and conformal metric scaling.
   (`Potential $V_B$` is formalized in `Papers.arxiv_2011_05615.SolutionsB`.)
-/

public section

namespace Papers.arxiv_2011_05615

open Filter Topology ContinuousLinearMap Set

/-! ### 1. ARS Singularity Analysis and Convergent Inverse-Laurent Helper -/

/-- Step 1 of the ARS algorithm for `F(r, r') = 0`: `r_0 ≠ 0` and `r(τ) = r_0 τ^p` cancels at
dominant singularity order `q` as `τ → 0⁺`. -/
def HasLeadingOrderBalance (F : ℝ → ℝ → ℝ) (r₀ p q : ℝ) : Prop :=
  r₀ ≠ 0 ∧
    Tendsto (fun τ : ℝ ↦ τ ^ (-q) * F (r₀ * τ ^ p) (r₀ * p * τ ^ (p - 1))) (𝓝[>] 0) (𝓝 0)

@[simp] theorem hasLeadingOrderBalance_iff (F : ℝ → ℝ → ℝ) (r₀ p q : ℝ) :
    HasLeadingOrderBalance F r₀ p q ↔ r₀ ≠ 0 ∧
      Tendsto (fun τ : ℝ ↦ τ ^ (-q) * F (r₀ * τ ^ p) (r₀ * p * τ ^ (p - 1))) (𝓝[>] 0) (𝓝 0) :=
  by rfl

/-- Perturbed ARS substitution `r(τ) = r_0 τ^p + m τ^(p + s)` evaluated in `F(r, r')`. -/
noncomputable def arsPerturbedResidual (F : ℝ → ℝ → ℝ) (r₀ p s τ m : ℝ) : ℝ :=
  F (r₀ * τ ^ p + m * τ ^ (p + s)) (r₀ * p * τ ^ (p - 1) + m * (p + s) * τ ^ (p + s - 1))

/-- Definitional formula for `arsPerturbedResidual`. -/
theorem arsPerturbedResidual_def (F : ℝ → ℝ → ℝ) (r₀ p s τ m : ℝ) :
    arsPerturbedResidual F r₀ p s τ m =
      F (r₀ * τ ^ p + m * τ ^ (p + s))
        (r₀ * p * τ ^ (p - 1) + m * (p + s) * τ ^ (p + s - 1)) := by rfl

@[simp] theorem arsPerturbedResidual_apply (F : ℝ → ℝ → ℝ) (r₀ p s τ m : ℝ) :
    arsPerturbedResidual F r₀ p s τ m =
      F (r₀ * τ ^ p + m * τ ^ (p + s))
        (r₀ * p * τ ^ (p - 1) + m * (p + s) * τ ^ (p + s - 1)) := by rfl

/-- Linearization of the perturbed ARS residual around `m = 0`. -/
noncomputable def arsLinearizedCoeff (F : ℝ → ℝ → ℝ) (r₀ p s τ : ℝ) : ℝ :=
  deriv (arsPerturbedResidual F r₀ p s τ) 0

/-- Definitional formula for `arsLinearizedCoeff`. -/
theorem arsLinearizedCoeff_def (F : ℝ → ℝ → ℝ) (r₀ p s τ : ℝ) :
    arsLinearizedCoeff F r₀ p s τ = deriv (arsPerturbedResidual F r₀ p s τ) 0 := by rfl

@[simp] theorem arsLinearizedCoeff_apply (F : ℝ → ℝ → ℝ) (r₀ p s τ : ℝ) :
    arsLinearizedCoeff F r₀ p s τ = deriv (arsPerturbedResidual F r₀ p s τ) 0 := by rfl

/-- Step 2 of the ARS algorithm: `(r_0, p, q)` has a leading-order balance and the linearized
perturbation coefficient at index `s` vanishes at order `q + s` as `τ → 0⁺`. -/
def IsARSResonance (F : ℝ → ℝ → ℝ) (r₀ p q s : ℝ) : Prop :=
  HasLeadingOrderBalance F r₀ p q ∧
    Tendsto (fun τ : ℝ ↦ τ ^ (-(q + s)) * arsLinearizedCoeff F r₀ p s τ) (𝓝[>] 0) (𝓝 0)

@[simp] theorem isARSResonance_iff (F : ℝ → ℝ → ℝ) (r₀ p q s : ℝ) :
    IsARSResonance F r₀ p q s ↔ HasLeadingOrderBalance F r₀ p q ∧
      Tendsto (fun τ : ℝ ↦ τ ^ (-(q + s)) * arsLinearizedCoeff F r₀ p s τ) (𝓝[>] 0) (𝓝 0) :=
  by rfl

/-- Step 3 (consistency) of the ARS algorithm: the residual of `(r, r')` is `O(τ^M)`. -/
def IsARSConsistentUpTo (F : ℝ → ℝ → ℝ) (r r' : ℝ → ℝ) (M : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ τ in 𝓝[>] 0, |F (r τ) (r' τ)| ≤ C * τ ^ M

@[simp] theorem isARSConsistentUpTo_iff (F : ℝ → ℝ → ℝ) (r r' : ℝ → ℝ) (M : ℝ) :
    IsARSConsistentUpTo F r r' M ↔
      ∃ C : ℝ, ∀ᶠ τ in 𝓝[>] 0, |F (r τ) (r' τ)| ≤ C * τ ^ M := by rfl

private theorem tendsto_add_rpow_eq_zero_iff {c d e : ℝ} (he : 0 < e) :
    Tendsto (fun τ : ℝ ↦ c + d * τ ^ e) (𝓝[>] 0) (𝓝 0) ↔ c = 0 := by
  have hlim : Tendsto (fun τ : ℝ ↦ c + d * τ ^ e) (𝓝[>] 0) (𝓝 c) := by
    have hp := (Real.continuousAt_rpow_const (0 : ℝ) e (Or.inr he.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [Real.zero_rpow he.ne'] at hp
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hp)
  exact ⟨fun h ↦ tendsto_nhds_unique hlim h, fun h ↦ h ▸ hlim⟩

private theorem rpow_prod_eq {τ a b c d : ℝ} (hτ : 0 < τ) (n : ℕ)
    (h : a + (n : ℝ) * b + c = d) : τ ^ a * ((τ ^ b) ^ n * τ ^ c) = τ ^ d := by
  rw [← Real.rpow_natCast (τ ^ b) n, ← Real.rpow_mul hτ.le, ← Real.rpow_add hτ,
    ← Real.rpow_add hτ, show a + (b * (n : ℝ) + c) = d by linarith]

private theorem rpow_div_eq {τ a b c d : ℝ} (hτ : 0 < τ) (n : ℕ)
    (h : a + c - (n : ℝ) * b = d) : τ ^ a * (τ ^ c / (τ ^ b) ^ n) = τ ^ d := by
  rw [← Real.rpow_natCast (τ ^ b) n, ← Real.rpow_mul hτ.le, ← Real.rpow_sub hτ,
    ← Real.rpow_add hτ, show a + (c - b * (n : ℝ)) = d by linarith]

private theorem rpow_prod_eq_one {τ a b c : ℝ} (hτ : 0 < τ) (n : ℕ)
    (h : a + (n : ℝ) * b + c = 0) : τ ^ a * ((τ ^ b) ^ n * τ ^ c) = 1 := by
  rw [rpow_prod_eq hτ n h, Real.rpow_zero]

private theorem analyticAt_sqrt_of_pos {a : ℝ} (ha : 0 < a) : AnalyticAt ℝ Real.sqrt a := by
  have hbin : AnalyticAt ℝ (fun y : ℝ ↦ (1 + y) ^ ((1 : ℝ) / 2)) 0 :=
    Real.one_add_rpow_hasFPowerSeriesAt_zero.analyticAt
  have hg : AnalyticAt ℝ (fun x : ℝ ↦ (x - a) / a) a :=
    (analyticAt_id.sub analyticAt_const).div analyticAt_const ha.ne'
  refine ((analyticAt_const : AnalyticAt ℝ (fun _ ↦ Real.sqrt a) a).mul
    (hbin.comp_of_eq hg (by simp))).congr ?_
  filter_upwards [Ioi_mem_nhds ha] with x (hx : 0 < x)
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [show 1 + (x - a) / a = x / a by field_simp [ha.ne']; ring,
    ← Real.sqrt_eq_rpow, Real.sqrt_div hx.le, mul_div_cancel₀ _ (Real.sqrt_pos.mpr ha).ne']

/-- Real-analytic `w = 1 / r` solution of `(r')^2 = (r₀⁻¹ ^ 2 + R(1 / r)) * r^4` near `t₀`
via `PaperLib.ODE.exists_analyticAt_autonomous_ode_cauchy`. -/
theorem exists_analytic_inv_ode_sol {r₀ : ℝ} (hr₀ : r₀ ≠ 0) {R : ℝ → ℝ}
    (hR_an : AnalyticAt ℝ R 0) (hR0 : R 0 = 0) (t₀ : ℝ) :
    ∃ δ > 0, ∃ w : ℝ → ℝ, w 0 = 0 ∧ deriv w 0 = r₀⁻¹ ∧ AnalyticOnNhd ℝ w (Ioo (-δ) δ) ∧
      (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ) \ {t₀},
        let r : ℝ → ℝ := fun s ↦ (w (s - t₀))⁻¹
        DifferentiableAt ℝ r t ∧ w (t - t₀) ≠ 0 ∧
          (deriv r t) ^ 2 = (r₀⁻¹ ^ 2 + R (w (t - t₀))) / w (t - t₀) ^ 4) ∧
      Tendsto (fun t ↦ (t - t₀) * (w (t - t₀))⁻¹) (𝓝[≠] t₀) (𝓝 r₀) := by
  let sgn : ℝ := if 0 < r₀ then 1 else -1
  let P : ℝ → ℝ := fun y ↦ sgn * Real.sqrt (r₀⁻¹ ^ 2 + R y)
  have hbase_pos : 0 < r₀⁻¹ ^ 2 := sq_pos_of_ne_zero (inv_ne_zero hr₀)
  have hbase0 : 0 < r₀⁻¹ ^ 2 + R 0 := by rw [hR0, add_zero]; exact hbase_pos
  have hP_an : AnalyticAt ℝ P 0 :=
    analyticAt_const.mul ((analyticAt_sqrt_of_pos hbase0).comp_of_eq
      (analyticAt_const.add hR_an) rfl)
  obtain ⟨δ₁, hδ₁, w, hw0, hw_an, hw_ode⟩ := ODE.exists_analyticAt_autonomous_ode_cauchy
    (t₀ := (0 : ℝ)) (z₀ := (0 : ℝ)) hP_an
  have h0₁ : (0 : ℝ) ∈ Ioo (0 - δ₁) (0 + δ₁) := ⟨by linarith, by linarith⟩
  have hcont : ContinuousAt (fun τ ↦ r₀⁻¹ ^ 2 + R (w τ)) 0 :=
    continuousAt_const.add (hR_an.continuousAt.comp_of_eq (hw_an 0 h0₁).continuousAt hw0)
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.eventually_nhds_iff.mp
    (hcont.eventually (Ioi_mem_nhds (by simpa [hw0] using hbase0)))
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hsub₁ : Ioo (-δ) δ ⊆ Ioo (0 - δ₁) (0 + δ₁) := fun τ hτ ↦
    ⟨by linarith [hτ.1, min_le_left δ₁ δ₂], by linarith [hτ.2, min_le_left δ₁ δ₂]⟩
  have hrad : ∀ τ ∈ Ioo (-δ) δ, 0 < r₀⁻¹ ^ 2 + R (w τ) := fun τ hτ ↦ hball (by
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hτ.1, min_le_right δ₁ δ₂], by linarith [hτ.2, min_le_right δ₁ δ₂]⟩)
  have hsgn2 : sgn ^ 2 = 1 := by simp only [sgn]; split_ifs <;> norm_num
  have hP0 : P (w 0) = r₀⁻¹ := by
    simp only [P, hw0, hR0, add_zero, Real.sqrt_sq_eq_abs, abs_inv]
    by_cases hp : 0 < r₀
    · simp [sgn, hp, abs_of_pos hp]
    · simp [sgn, hp, abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) hr₀)]
  have hne : ∀ τ ∈ Ioo (-δ) δ \ {0}, w τ ≠ 0 := by
    have hm : StrictMonoOn (fun u ↦ sgn * w u) (Ioo (-δ) δ) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo (-δ) δ)
        (continuousOn_const.mul (hw_an.mono hsub₁).continuousOn) fun x hx ↦ ?_
      rw [((hw_ode x (hsub₁ (interior_subset hx))).const_mul sgn).deriv]
      dsimp only [P]; rw [← mul_assoc, ← sq, hsgn2, one_mul]
      exact Real.sqrt_pos.mpr (hrad x (interior_subset hx))
    intro τ ⟨hτ, hτ0⟩ h0
    have h0mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
    rcases lt_or_gt_of_ne hτ0 with hlt | hgt
    · exact (hm hτ h0mem hlt).ne (by simp [h0, hw0])
    · exact (hm h0mem hτ hgt).ne (by simp [h0, hw0])
  have htend : Tendsto (fun t ↦ (t - t₀) * (w (t - t₀))⁻¹) (𝓝[≠] t₀) (𝓝 r₀) := by
    have hslope : Tendsto (fun τ : ℝ ↦ (w τ - w 0) / (τ - 0)) (𝓝[≠] 0) (𝓝 r₀⁻¹) := by
      have hd := (hw_ode 0 h0₁).tendsto_slope_zero; rw [hP0] at hd
      exact hd.congr' (by filter_upwards [self_mem_nhdsWithin] with τ _; simp [div_eq_inv_mul])
    have hinv : Tendsto (fun τ : ℝ ↦ τ * (w τ)⁻¹) (𝓝[≠] 0) (𝓝 r₀) := by
      simpa [inv_inv] using (hslope.inv₀ (inv_ne_zero hr₀)).congr'
        (by filter_upwards [self_mem_nhdsWithin] with τ _; simp [hw0, div_eq_mul_inv])
    exact hinv.comp (tendsto_nhdsWithin_iff.mpr ⟨by
      have h0 := ((continuous_id.sub (continuous_const : Continuous fun _ : ℝ ↦ t₀)
        ).continuousAt (x := t₀)).tendsto
      simp only [Pi.sub_apply, id_eq, sub_self] at h0
      exact h0.mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with t ht; exact sub_ne_zero.mpr ht⟩)
  refine ⟨δ, hδ, w, hw0, by rw [(hw_ode 0 h0₁).deriv, hP0], hw_an.mono hsub₁, ?_, htend⟩
  intro t ⟨ht_mem, ht0⟩
  have hτ_mem : t - t₀ ∈ Ioo (-δ) δ := ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
  have hwτ_ne : w (t - t₀) ≠ 0 := hne (t - t₀) ⟨hτ_mem, sub_ne_zero.mpr ht0⟩
  have hdr := ((hw_ode (t - t₀) (hsub₁ hτ_mem)).comp t ((hasDerivAt_id t).sub_const t₀)).inv
    hwτ_ne
  refine ⟨hdr.differentiableAt, hwτ_ne, ?_⟩
  change (deriv (w ∘ fun x ↦ id x - t₀)⁻¹ t) ^ 2 = _
  rw [hdr.deriv, mul_one, neg_div, neg_sq, div_pow, mul_pow, hsgn2, one_mul,
    Real.sq_sqrt (hrad (t - t₀) hτ_mem).le]
  simp only [Function.comp_apply, id_eq]
  rw [show (w (t - t₀) ^ 2) ^ 2 = w (t - t₀) ^ 4 by ring]

private theorem eventually_abs_le_of_continuous {Q : ℝ → ℝ} (hQ : Continuous Q) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), |Q τ| ≤ |Q 0| + 1 := by
  have hb := ((hQ.continuousAt (x := 0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))) (Metric.ball_mem_nhds (Q 0) zero_lt_one)
  filter_upwards [hb] with τ hτ
  change |Q τ - Q 0| < 1 at hτ
  linarith [(abs_sub_abs_le_abs_sub (Q τ) (Q 0)).trans hτ.le]

private theorem ars_consistent_of_poly_div {F : ℝ → ℝ} {r Q : ℝ → ℝ} {r₀ M k : ℝ}
    (hr₀ : r₀ ≠ 0) (hQ : Continuous Q)
    (heq : ∀ᶠ τ in 𝓝[>] (0 : ℝ), r τ ≠ 0 → 4 * r τ ^ 2 * F τ = τ ^ (M - 2 * k) * Q τ)
    (hlim : Tendsto (fun τ : ℝ ↦ τ ^ k * r τ) (𝓝[>] 0) (𝓝 r₀)) :
    ∃ C : ℝ, ∀ᶠ τ in 𝓝[>] 0, |F τ| ≤ C * τ ^ M := by
  have hbd : ∀ᶠ τ in 𝓝[>] (0 : ℝ), |r₀| / 2 ≤ |τ ^ k * r τ| := by
    filter_upwards [hlim (Metric.ball_mem_nhds r₀ (half_pos (abs_pos.mpr hr₀)))] with τ hτ
    change |τ ^ k * r τ - r₀| < |r₀| / 2 at hτ
    linarith [abs_sub_abs_le_abs_sub r₀ (τ ^ k * r τ), abs_sub_comm r₀ (τ ^ k * r τ)]
  refine ⟨(|Q 0| + 1) / r₀ ^ 2, ?_⟩
  filter_upwards [self_mem_nhdsWithin, heq, hbd, eventually_abs_le_of_continuous hQ] with
    τ (hτ : 0 < τ) hFeq hrb hQb
  have hsq : r₀ ^ 2 / 4 ≤ (τ ^ k * r τ) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hrb 2
    rw [div_pow, sq_abs, sq_abs] at h1; norm_num at h1; exact h1
  have hrne : r τ ≠ 0 := fun h0 ↦ by
    have : 0 < (τ ^ k * r τ) ^ 2 := lt_of_lt_of_le (by positivity) hsq; simp [h0] at this
  have hr2_pos : 0 < 4 * r τ ^ 2 := by positivity
  have hden : r₀ ^ 2 * τ ^ (-2 * k) ≤ 4 * r τ ^ 2 := by
    calc r₀ ^ 2 * τ ^ (-2 * k) ≤ 4 * (τ ^ k * r τ) ^ 2 * τ ^ (-2 * k) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hτ.le _)
      _ = 4 * r τ ^ 2 * ((τ ^ k) ^ 2 * τ ^ (-2 * k)) := by ring
      _ = 4 * r τ ^ 2 := by
          rw [← Real.rpow_natCast (τ ^ k) 2, ← Real.rpow_mul hτ.le, ← Real.rpow_add hτ,
            show k * (2 : ℕ) + -2 * k = 0 by push_cast; ring, Real.rpow_zero, mul_one]
  have hF_abs : |F τ| = |τ ^ (M - 2 * k) * Q τ| / |4 * r τ ^ 2| := by
    rw [← hFeq hrne, abs_mul, mul_div_cancel_left₀ _ (abs_ne_zero.mpr hr2_pos.ne')]
  rw [hF_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hτ _), abs_of_pos hr2_pos]
  calc τ ^ (M - 2 * k) * |Q τ| / (4 * r τ ^ 2)
      ≤ τ ^ (M - 2 * k) * (|Q 0| + 1) / (r₀ ^ 2 * τ ^ (-2 * k)) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hQb (Real.rpow_pos_of_pos hτ _).le)
          (mul_pos (sq_pos_of_ne_zero hr₀) (Real.rpow_pos_of_pos hτ _)) hden
    _ = ((|Q 0| + 1) / r₀ ^ 2) * (τ ^ (M - 2 * k) / τ ^ (-2 * k)) := by ring
    _ = ((|Q 0| + 1) / r₀ ^ 2) * τ ^ M := by rw [← Real.rpow_sub hτ]; congr 2; ring

/-! ### 2. Potential $V_A(\phi) = V_0 (1 + \phi)^2$ (Section 4.1, `Eqs. (30)`–`(40)`) -/

/-- Polar change of variables `(r, θ) ↦ (r cos θ, tan² θ)` from `Eq. (30)`. -/
noncomputable def polarToHybrid (r θ : ℝ) : Fin 2 → ℝ := ![r * Real.cos θ, Real.tan θ ^ 2]

/-- Definitional formula for `polarToHybrid`. -/
theorem polarToHybrid_def (r θ : ℝ) :
    polarToHybrid r θ = ![r * Real.cos θ, Real.tan θ ^ 2] := by rfl

@[simp] theorem polarToHybrid_zero (r θ : ℝ) : polarToHybrid r θ 0 = r * Real.cos θ := by
  simp [polarToHybrid]

@[simp] theorem polarToHybrid_one (r θ : ℝ) : polarToHybrid r θ 1 = Real.tan θ ^ 2 := by
  simp [polarToHybrid]

/-- `polarToHybrid r θ` lies in `hybridDomain` when `0 < r`, `0 < cos θ`, and `tan θ ≠ 0`. -/
theorem polarToHybrid_mem_hybridDomain {r θ : ℝ} (hr : 0 < r) (hc : 0 < Real.cos θ)
    (htan : Real.tan θ ≠ 0) : polarToHybrid r θ ∈ hybridDomain := by
  rw [mem_hybridDomain_iff]; exact ⟨mul_pos hr hc, sq_pos_of_ne_zero htan⟩

/-- Point-like polar Lagrangian `Eq. (31)`: `6 (r'^2 + r^2 θ'^2) + V_0 r^4`. -/
noncomputable def lagrangianA (V₀ r r' _θ θ' : ℝ) : ℝ :=
  6 * (r' ^ 2 + r ^ 2 * θ' ^ 2) + V₀ * r ^ 4

/-- Definitional formula for `lagrangianA`. -/
theorem lagrangianA_def (V₀ r r' _θ θ' : ℝ) :
    lagrangianA V₀ r r' _θ θ' = 6 * (r' ^ 2 + r ^ 2 * θ' ^ 2) + V₀ * r ^ 4 := by rfl

@[simp] theorem lagrangianA_apply (V₀ r r' _θ θ' : ℝ) :
    lagrangianA V₀ r r' _θ θ' = 6 * (r' ^ 2 + r ^ 2 * θ' ^ 2) + V₀ * r ^ 4 := by rfl

private theorem hasFDerivAt_polarToHybrid_pair {r θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    HasFDerivAt (fun p : Fin 2 → ℝ ↦ polarToHybrid (p 0) (p 1))
      (((Real.cos θ • proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
          (r * Real.sin θ) • proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).smulRight
          (Pi.single 0 1)) +
        (((2 * Real.tan θ / Real.cos θ ^ 2) •
          proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).smulRight (Pi.single 1 1)))
      ![r, θ] := by
  have hp0 := (proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt (x := ![r, θ])
  have hp1 := (proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt (x := ![r, θ])
  have hcos_d := (Real.hasDerivAt_cos θ).comp_hasFDerivAt ![r, θ] hp1
  have htan_d := ((Real.hasDerivAt_tan hcos).fun_pow 2).comp_hasFDerivAt ![r, θ] hp1
  refine (((hp0.fun_mul hcos_d).smul_const (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ)).fun_add
    (htan_d.smul_const (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ))).congr_of_eventuallyEq
    (Eventually.of_forall fun p ↦ ?_) |>.congr_fderiv ?_
  · ext i; fin_cases i <;> simp [polarToHybrid]
  · ext v i; fin_cases i
    · simp; ring
    · simp [div_eq_mul_inv]

/-- Pullback of `hybridGaugeLagrangian` for `V_A(φ) = V_0 (1 + φ)^2` along `polarToHybrid`
equals `lagrangianA` whenever `cos θ ≠ 0` and `tan θ ≠ 0`. -/
theorem hybridGaugeLagrangian_pullback_polarToHybrid (V₀ : ℝ) {r r' θ θ' : ℝ}
    (hcos : Real.cos θ ≠ 0) (htan : Real.tan θ ≠ 0) :
    hybridGaugeLagrangian (fun φ ↦ V₀ * (1 + φ) ^ 2)
        (polarToHybrid r θ,
          fderiv ℝ (fun p : Fin 2 → ℝ ↦ polarToHybrid (p 0) (p 1)) ![r, θ] ![r', θ']) =
      lagrangianA V₀ r r' θ θ' := by
  rw [(hasFDerivAt_polarToHybrid_pair hcos).fderiv]
  simp only [hybridGaugeLagrangian_apply, TauCeti.kineticLagrangian_apply,
    hybridMinisuperspaceMetric_apply, hybridEffPotential_apply, polarToHybrid_zero,
    polarToHybrid_one, Pi.add_apply, Pi.smul_apply, add_apply, smulRight_apply, sub_apply,
    smul_apply, proj_apply, smul_eq_mul, Pi.single_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue, Fin.reduceEq, ite_true, ite_false, lagrangianA_apply]
  have hsq : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  rw [Real.tan_eq_sin_div_cos] at htan ⊢
  have hsin : Real.sin θ ≠ 0 := fun h0 ↦ htan (by simp [h0])
  field_simp [hcos, hsin]
  rw [show Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 by linarith]
  linear_combination (12 * Real.cos θ ^ 8 * r ^ 2 * θ' ^ 2) * hsq

/-- On `hybridDomain`, `hybridLagrangian` at `N = a` pulled back along `polarToHybrid`
coincides with `lagrangianA`. -/
theorem hybridLagrangian_pullback_polarToHybrid (V₀ : ℝ) {r r' θ θ' : ℝ}
    (hr : 0 < r) (hc : 0 < Real.cos θ) (htan : Real.tan θ ≠ 0) :
    hybridLagrangian (fun φ ↦ V₀ * (1 + φ) ^ 2) (r * Real.cos θ) (r * Real.cos θ)
        (fderiv ℝ (fun p : Fin 2 → ℝ ↦ polarToHybrid (p 0) (p 1)) ![r, θ] ![r', θ'] 0)
        (Real.tan θ ^ 2)
        (fderiv ℝ (fun p : Fin 2 → ℝ ↦ polarToHybrid (p 0) (p 1)) ![r, θ] ![r', θ'] 1) =
      lagrangianA V₀ r r' θ θ' := by
  have h := hybridGaugeLagrangian_eq_hybridLagrangian (fun φ ↦ V₀ * (1 + φ) ^ 2)
    (v := fderiv ℝ (fun p : Fin 2 → ℝ ↦ polarToHybrid (p 0) (p 1)) ![r, θ] ![r', θ'])
    (polarToHybrid_mem_hybridDomain hr hc htan)
  simp only [polarToHybrid_zero, polarToHybrid_one] at h
  rw [← h]; exact hybridGaugeLagrangian_pullback_polarToHybrid V₀ hc.ne' htan

/-- Polar Euler–Lagrange equations `Eq. (32)`:
`r'' - r θ'^2 - (V_0 / 3) r^3 = 0` and `θ'' + 2 (r' / r) θ' = 0`. -/
def eulerLagrangeA (V₀ r r' r'' θ' θ'' : ℝ) : Prop :=
  r'' - r * θ' ^ 2 - V₀ / 3 * r ^ 3 = 0 ∧ θ'' + 2 * (r' / r) * θ' = 0

@[simp] theorem eulerLagrangeA_iff (V₀ r r' r'' θ' θ'' : ℝ) :
    eulerLagrangeA V₀ r r' r'' θ' θ'' ↔
      r'' - r * θ' ^ 2 - V₀ / 3 * r ^ 3 = 0 ∧ θ'' + 2 * (r' / r) * θ' = 0 := by rfl

/-- Polar Hamiltonian constraint for `V_A`: `6 (r'^2 + r^2 θ'^2) - V_0 r^4 = 0`. -/
def constraintA (V₀ r r' θ' : ℝ) : Prop := 6 * (r' ^ 2 + r ^ 2 * θ' ^ 2) - V₀ * r ^ 4 = 0

@[simp] theorem constraintA_iff (V₀ r r' θ' : ℝ) :
    constraintA V₀ r r' θ' ↔ 6 * (r' ^ 2 + r ^ 2 * θ' ^ 2) - V₀ * r ^ 4 = 0 := by rfl

/-- Conserved angular momentum / dynamical charge `Φ_A = 4 r^4 θ'^2` in polar coordinates. -/
noncomputable def phiA_polar (r θ' : ℝ) : ℝ := 4 * r ^ 4 * θ' ^ 2

/-- Definitional formula for `phiA_polar`. -/
theorem phiA_polar_def (r θ' : ℝ) : phiA_polar r θ' = 4 * r ^ 4 * θ' ^ 2 := by rfl

@[simp] theorem phiA_polar_apply (r θ' : ℝ) : phiA_polar r θ' = 4 * r ^ 4 * θ' ^ 2 := by rfl

/-- Compatibility of `phiA_polar` with `Φ_A = (a^4 / φ) (φ')^2` under `Eq. (30)`. -/
theorem phiA_polar_eq_cartesian {r θ θ' : ℝ} (hcos : Real.cos θ ≠ 0) (htan : Real.tan θ ≠ 0) :
    (r * Real.cos θ) ^ 4 / (Real.tan θ ^ 2) *
        (2 * Real.tan θ / Real.cos θ ^ 2 * θ') ^ 2 = phiA_polar r θ' := by
  rw [phiA_polar_def]; field_simp [hcos, htan]; ring

/-- Algebraic expression for `Eq. (33)`: `r'^2 + Φ_A / (4 r^2) - (V_0 / 6) r^4`. -/
noncomputable def reducedOdeAExpr (V₀ Φ_A r r' : ℝ) : ℝ :=
  r' ^ 2 + Φ_A / (4 * r ^ 2) - V₀ / 6 * r ^ 4

/-- Definitional formula for `reducedOdeAExpr`. -/
theorem reducedOdeAExpr_def (V₀ Φ_A r r' : ℝ) :
    reducedOdeAExpr V₀ Φ_A r r' = r' ^ 2 + Φ_A / (4 * r ^ 2) - V₀ / 6 * r ^ 4 := by rfl

@[simp] theorem reducedOdeAExpr_apply (V₀ Φ_A r r' : ℝ) :
    reducedOdeAExpr V₀ Φ_A r r' = r' ^ 2 + Φ_A / (4 * r ^ 2) - V₀ / 6 * r ^ 4 := by rfl

/-- Reduced first-order ODE `Eq. (33)`: `r'^2 + Φ_A / (4 r^2) - (V_0 / 6) r^4 = 0`. -/
def reducedOdeA (V₀ Φ_A r r' : ℝ) : Prop := reducedOdeAExpr V₀ Φ_A r r' = 0

@[simp] theorem reducedOdeA_iff (V₀ Φ_A r r' : ℝ) :
    reducedOdeA V₀ Φ_A r r' ↔ r' ^ 2 + Φ_A / (4 * r ^ 2) - V₀ / 6 * r ^ 4 = 0 := by rfl

private theorem deriv_mul_sq_add (a b x : ℝ) : deriv (fun u ↦ a * u ^ 2 + b) x = 2 * a * x :=
  ((((hasDerivAt_id x).fun_pow 2).const_mul a).add_const b).congr_deriv
    (by simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]; ring) |>.deriv

private theorem deriv_mul_pow4_add (a b x : ℝ) :
    deriv (fun u ↦ a * u ^ 4 + b) x = 4 * a * x ^ 3 :=
  ((((hasDerivAt_id x).fun_pow 4).const_mul a).add_const b).congr_deriv
    (by simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, mul_one]; ring) |>.deriv

/-- Equivalence of the Euler–Lagrange equations of `lagrangianA` with `eulerLagrangeA`. -/
theorem lagrangianA_el_iff (V₀ : ℝ) {r r' r'' θ θ' θ'' : ℝ → ℝ} {t : ℝ}
    (hr : HasDerivAt r (r' t) t) (hr' : HasDerivAt r' (r'' t) t)
    (hθ' : HasDerivAt θ' (θ'' t) t) (hr0 : r t ≠ 0) :
    (HasDerivAt (fun s ↦ deriv (fun u ↦ lagrangianA V₀ (r s) u (θ s) (θ' s)) (r' s))
        (deriv (fun u ↦ lagrangianA V₀ u (r' t) (θ t) (θ' t)) (r t)) t ∧
      HasDerivAt (fun s ↦ deriv (fun u ↦ lagrangianA V₀ (r s) (r' s) (θ s) u) (θ' s))
        (deriv (fun u ↦ lagrangianA V₀ (r t) (r' t) u (θ' t)) (θ t)) t) ↔
      eulerLagrangeA V₀ (r t) (r' t) (r'' t) (θ' t) (θ'' t) := by
  simp_rw [lagrangianA_apply]
  have hm_r (s : ℝ) : deriv (fun u ↦ 6 * (u ^ 2 + r s ^ 2 * θ' s ^ 2) + V₀ * r s ^ 4) (r' s) =
      12 * r' s := by
    rw [show (fun u ↦ 6 * (u ^ 2 + r s ^ 2 * θ' s ^ 2) + V₀ * r s ^ 4) =
      fun u ↦ 6 * u ^ 2 + (6 * r s ^ 2 * θ' s ^ 2 + V₀ * r s ^ 4) by funext u; ring,
      deriv_mul_sq_add]; ring
  have hd_r : deriv (fun u ↦ 6 * (r' t ^ 2 + u ^ 2 * θ' t ^ 2) + V₀ * u ^ 4) (r t) =
      12 * r t * θ' t ^ 2 + 4 * V₀ * r t ^ 3 :=
    (((((hasDerivAt_id (r t)).fun_pow 2).mul_const _).const_add _ |>.const_mul 6).add
      (((hasDerivAt_id (r t)).fun_pow 4).const_mul V₀)).congr_deriv (by simp; ring) |>.deriv
  have hm_θ (s : ℝ) : deriv (fun u ↦ 6 * (r' s ^ 2 + r s ^ 2 * u ^ 2) + V₀ * r s ^ 4) (θ' s) =
      12 * r s ^ 2 * θ' s := by
    rw [show (fun u ↦ 6 * (r' s ^ 2 + r s ^ 2 * u ^ 2) + V₀ * r s ^ 4) =
      fun u ↦ (6 * r s ^ 2) * u ^ 2 + (6 * r' s ^ 2 + V₀ * r s ^ 4) by funext u; ring,
      deriv_mul_sq_add]; ring
  have hdm_r : HasDerivAt (fun s ↦ 12 * r' s) (12 * r'' t) t := hr'.const_mul 12
  have hdm_θ : HasDerivAt (fun s ↦ 12 * r s ^ 2 * θ' s)
      (24 * r t * r' t * θ' t + 12 * r t ^ 2 * θ'' t) t :=
    (((hr.fun_pow 2).const_mul 12).fun_mul hθ').congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
  simp_rw [hm_r, hm_θ]; rw [hd_r, deriv_const, eulerLagrangeA_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have e1 := hdm_r.unique h1; have e2 := hdm_θ.unique h2
    have hθ_eq : 12 * r t ^ 2 * (θ'' t + 2 * (r' t / r t) * θ' t) = 0 := by
      have : 12 * r t ^ 2 * (θ'' t + 2 * (r' t / r t) * θ' t) =
          24 * r t * r' t * θ' t + 12 * r t ^ 2 * θ'' t := by field_simp [hr0]; ring
      linarith [this, e2]
    exact ⟨by linarith, (mul_eq_zero.mp hθ_eq).resolve_left
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hr0))⟩
  · rintro ⟨e1, e2⟩
    have hval2 : 24 * r t * r' t * θ' t + 12 * r t ^ 2 * θ'' t = 0 := by
      have : 24 * r t * r' t * θ' t + 12 * r t ^ 2 * θ'' t =
          12 * r t ^ 2 * (θ'' t + 2 * (r' t / r t) * θ' t) := by field_simp [hr0]; ring
      rw [this, e2, mul_zero]
    exact ⟨(by linarith : 12 * r'' t = 12 * r t * θ' t ^ 2 + 4 * V₀ * r t ^ 3) ▸ hdm_r,
      hval2 ▸ hdm_θ⟩

/-- Time derivative of `phiA_polar` vanishes along any solution of `θ'' + 2 (r'/r) θ' = 0`. -/
theorem hasDerivAt_phiA_polar_zero {r r' θ' θ'' : ℝ → ℝ} {t : ℝ}
    (hr : HasDerivAt r (r' t) t) (hθ' : HasDerivAt θ' (θ'' t) t) (hr0 : r t ≠ 0)
    (heq : θ'' t + 2 * (r' t / r t) * θ' t = 0) :
    HasDerivAt (fun s ↦ phiA_polar (r s) (θ' s)) 0 t := by
  refine (((hr.fun_pow 4).const_mul 4).fun_mul (hθ'.fun_pow 2)).congr_deriv ?_
  have : 4 * ((4 : ℕ) * r t ^ ((4 : ℕ) - 1) * r' t) * θ' t ^ 2 +
      4 * r t ^ 4 * ((2 : ℕ) * θ' t ^ ((2 : ℕ) - 1) * θ'' t) =
      8 * r t ^ 4 * θ' t * (θ'' t + 2 * (r' t / r t) * θ' t) := by field_simp [hr0]; ring
  simpa [Nat.cast_ofNat, heq] using this

/-- Conservation of `phiA_polar` along any solution on an open interval `(a, b)`. -/
theorem phiA_polar_const {r r' θ' θ'' : ℝ → ℝ} {a b : ℝ}
    (hsol : ∀ t ∈ Ioo a b,
      HasDerivAt r (r' t) t ∧ HasDerivAt θ' (θ'' t) t ∧ r t ≠ 0 ∧
        θ'' t + 2 * (r' t / r t) * θ' t = 0) :
    ∀ t₀ ∈ Ioo a b, ∀ t ∈ Ioo a b, phiA_polar (r t) (θ' t) = phiA_polar (r t₀) (θ' t₀) := by
  intro t₀ ht₀ t ht
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦
    let ⟨hr, hθ', hr0, heq⟩ := hsol s (ordConnected_Ioo.uIcc_subset ht₀ ht hs)
    hasDerivAt_phiA_polar_zero hr hθ' hr0 heq) intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hint; linarith

/-- Derivation of `Eq. (33)` from `constraintA` and `phiA_polar = Φ_A`. -/
theorem reducedOdeA_of_constraintA {V₀ Φ_A r r' θ' : ℝ}
    (hcon : constraintA V₀ r r' θ') (hphi : phiA_polar r θ' = Φ_A) (hr0 : r ≠ 0) :
    reducedOdeA V₀ Φ_A r r' := by
  rw [reducedOdeA_iff, ← hphi, phiA_polar_def]
  rw [constraintA_iff] at hcon
  rw [show 4 * r ^ 4 * θ' ^ 2 / (4 * r ^ 2) = r ^ 2 * θ' ^ 2 from by
    rw [show 4 * r ^ 4 * θ' ^ 2 = (r ^ 2 * θ' ^ 2) * (4 * r ^ 2) by ring,
      mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hr0))]]
  linarith

/-- Quadrature formula `Eq. (34)`: along a `C^1` strictly increasing solution of `Eq. (33)`,
`∫ u in r t₀..r t, (√(V_0 / 6 * u^4 - Φ_A / (4 u^2)))⁻¹ = t - t₀`. -/
theorem quadratureA_integral {V₀ Φ_A : ℝ} {r r' : ℝ → ℝ} {t₀ t : ℝ}
    (hr : ∀ s ∈ uIcc t₀ t, HasDerivAt r (r' s) s)
    (hr'_cont : ContinuousOn r' (uIcc t₀ t)) (hr'_pos : ∀ s ∈ uIcc t₀ t, 0 < r' s)
    (hr0 : ∀ s ∈ uIcc t₀ t, r s ≠ 0)
    (hode : ∀ s ∈ uIcc t₀ t, reducedOdeA V₀ Φ_A (r s) (r' s)) :
    ∫ u in r t₀..r t, (Real.sqrt (V₀ / 6 * u ^ 4 - Φ_A / (4 * u ^ 2)))⁻¹ = t - t₀ := by
  let g : ℝ → ℝ := fun u ↦ (Real.sqrt (V₀ / 6 * u ^ 4 - Φ_A / (4 * u ^ 2)))⁻¹
  have hrad (s) (hs : s ∈ uIcc t₀ t) : V₀ / 6 * r s ^ 4 - Φ_A / (4 * r s ^ 2) = r' s ^ 2 := by
    linarith [(reducedOdeA_iff V₀ Φ_A (r s) (r' s)).mp (hode s hs)]
  have hg_cont : ContinuousOn g (r '' uIcc t₀ t) := by
    rintro u ⟨s, hs, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    have hsqrt_ne : Real.sqrt (V₀ / 6 * r s ^ 4 - Φ_A / (4 * r s ^ 2)) ≠ 0 := by
      rw [hrad s hs, Real.sqrt_sq (hr'_pos s hs).le]; exact (hr'_pos s hs).ne'
    exact (((continuousAt_const.mul (continuousAt_id.pow 4)).sub
      (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 (hr0 s hs))))).sqrt.inv₀ hsqrt_ne)
  rw [← intervalIntegral.integral_comp_mul_deriv' hr hr'_cont hg_cont]
  have hcongr : ∫ s in t₀..t, (g ∘ r) s * r' s = ∫ _ in t₀..t, (1 : ℝ) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      simp only [Function.comp_apply, g, hrad s hs, Real.sqrt_sq (hr'_pos s hs).le]
      exact inv_mul_cancel₀ (hr'_pos s hs).ne'
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]

/-! ### 3. Section 4.1 ARS Singular Branches, Laurent/Puiseux Expansions, and Metric Scaling -/

/-- Linearized ARS coefficient formula for quartic-inverse ODEs. -/
theorem arsLinearizedCoeff_quartic (α β γ δ r₀ p s τ : ℝ) (hr₀ : r₀ ≠ 0) (hτ : 0 < τ) :
    arsLinearizedCoeff (fun r r' ↦ α * r' ^ 2 + β / (4 * r ^ 2) + γ * r ^ 4 + δ) r₀ p s τ =
      2 * α * (r₀ * p * τ ^ (p - 1)) * ((p + s) * τ ^ (p + s - 1)) -
        β * τ ^ (p + s) / (2 * (r₀ * τ ^ p) ^ 3) + 4 * γ * (r₀ * τ ^ p) ^ 3 * τ ^ (p + s) := by
  let A := r₀ * τ ^ p; let B := τ ^ (p + s)
  let C := r₀ * p * τ ^ (p - 1); let D := (p + s) * τ ^ (p + s - 1)
  have hA : A ≠ 0 := mul_ne_zero hr₀ (Real.rpow_pos_of_pos hτ p).ne'
  have hl1 : HasDerivAt (fun m : ℝ ↦ A + m * B) B 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const B).const_add A).congr_deriv (one_mul B)
  have hl2 : HasDerivAt (fun m : ℝ ↦ C + m * D) D 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const D).const_add C).congr_deriv (one_mul D)
  have ht1 : HasDerivAt (fun m : ℝ ↦ α * (C + m * D) ^ 2) (2 * α * C * D) 0 :=
    ((hl2.fun_pow 2).const_mul α).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
  have hden : HasDerivAt (fun m : ℝ ↦ 4 * (A + m * B) ^ 2) (8 * A * B) 0 :=
    ((hl1.fun_pow 2).const_mul 4).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
  have ht2 : HasDerivAt (fun m : ℝ ↦ β / (4 * (A + m * B) ^ 2)) (-(β * B) / (2 * A ^ 3)) 0 :=
    ((hasDerivAt_const (0 : ℝ) β).fun_div hden (by simp [hA])).congr_deriv
      (by field_simp [hA]; ring)
  have ht3 : HasDerivAt (fun m : ℝ ↦ γ * (A + m * B) ^ 4) (4 * γ * A ^ 3 * B) 0 :=
    ((hl1.fun_pow 4).const_mul γ).congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub]; ring)
  have htot : HasDerivAt (arsPerturbedResidual
      (fun r r' ↦ α * r' ^ 2 + β / (4 * r ^ 2) + γ * r ^ 4 + δ) r₀ p s τ)
      (2 * α * C * D + -(β * B) / (2 * A ^ 3) + 4 * γ * A ^ 3 * B) 0 :=
    (((ht1.fun_add ht2).fun_add ht3).add_const δ).congr_of_eventuallyEq
      (Eventually.of_forall fun m ↦ by simp only [arsPerturbedResidual_apply, A, B, C, D]; ring)
  rw [arsLinearizedCoeff_apply, htot.deriv]; simp only [A, B, C, D]; ring

/-- Leading-order balance for `Eq. (33)` at `p = -1`, `q = -4`: holds iff `V_0 = 6 / r_0^2`
(repaired from the paper's `6 / r_0^6`). -/
theorem hasLeadingOrderBalance_reducedOdeA_neg_one (V₀ Φ_A : ℝ) {r₀ : ℝ} (hr₀ : r₀ ≠ 0) :
    HasLeadingOrderBalance (reducedOdeAExpr V₀ Φ_A) r₀ (-1) (-4) ↔ V₀ = 6 / r₀ ^ 2 := by
  rw [hasLeadingOrderBalance_iff]
  have hev : (fun τ : ℝ ↦ τ ^ (-(-4 : ℝ)) *
      reducedOdeAExpr V₀ Φ_A (r₀ * τ ^ (-1 : ℝ)) (r₀ * (-1 : ℝ) * τ ^ ((-1 : ℝ) - 1))) =ᶠ[𝓝[>] 0]
      (fun τ : ℝ ↦ (r₀ ^ 2 - V₀ / 6 * r₀ ^ 4) + (Φ_A / (4 * r₀ ^ 2)) * τ ^ (6 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    simp only [reducedOdeAExpr_apply, neg_neg, show (-1 : ℝ) - 1 = -2 by norm_num]
    rw [Real.rpow_neg hτ.le, Real.rpow_neg hτ.le, Real.rpow_one,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp [hr₀, hτ.ne']; ring
  rw [tendsto_congr' hev, tendsto_add_rpow_eq_zero_iff (by norm_num : (0 : ℝ) < 6)]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨hr₀, by rw [h]; field_simp [hr₀]; ring⟩⟩
  have h2 := (mul_eq_zero.mp (by linarith : r₀ ^ 2 * (1 - V₀ / 6 * r₀ ^ 2) = 0)).resolve_left
    (pow_ne_zero 2 hr₀)
  field_simp [hr₀]; linarith

/-- Resonance index for `Eq. (33)` at `p = -1`, `q = -4`, `V_0 = 6 / r_0^2`:
holds iff `s = -1`. -/
theorem isARSResonance_reducedOdeA_neg_one (Φ_A : ℝ) {r₀ : ℝ} (hr₀ : r₀ ≠ 0) (s : ℝ) :
    IsARSResonance (reducedOdeAExpr (6 / r₀ ^ 2) Φ_A) r₀ (-1) (-4) s ↔ s = -1 := by
  rw [isARSResonance_iff, hasLeadingOrderBalance_reducedOdeA_neg_one (6 / r₀ ^ 2) Φ_A hr₀]
  have hev : (fun τ : ℝ ↦ τ ^ (-((-4 : ℝ) + s)) *
      arsLinearizedCoeff (reducedOdeAExpr (6 / r₀ ^ 2) Φ_A) r₀ (-1) s τ) =ᶠ[𝓝[>] 0]
      (fun τ : ℝ ↦ (-2 * r₀ * (s + 1)) + (-Φ_A / (2 * r₀ ^ 3)) * τ ^ (6 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    have hF : reducedOdeAExpr (6 / r₀ ^ 2) Φ_A =
        fun r r' ↦ 1 * r' ^ 2 + Φ_A / (4 * r ^ 2) + (-(6 / r₀ ^ 2) / 6) * r ^ 4 + 0 := by
      ext r r'; simp only [reducedOdeAExpr_apply]; ring
    rw [hF, arsLinearizedCoeff_quartic 1 Φ_A (-(6 / r₀ ^ 2) / 6) 0 r₀ (-1) s τ hr₀ hτ]
    have ha1 := rpow_prod_eq_one hτ 1 (b := (-1 : ℝ) - 1) (by ring : -((-4 : ℝ) + s) +
      (1 : ℕ) * ((-1 : ℝ) - 1) + ((-1 : ℝ) + s - 1) = 0)
    have ha2 := rpow_div_eq hτ 3
      (by ring : -((-4 : ℝ) + s) + ((-1 : ℝ) + s) - (3 : ℕ) * (-1 : ℝ) = 6)
    have ha3 := rpow_prod_eq_one hτ 3 (b := (-1 : ℝ)) (by ring : -((-4 : ℝ) + s) +
      (3 : ℕ) * (-1 : ℝ) + ((-1 : ℝ) + s) = 0)
    simp only [pow_one] at ha1
    calc _ = -2 * r₀ * ((-1 : ℝ) + s) * (τ ^ (-((-4 : ℝ) + s)) *
            (τ ^ ((-1 : ℝ) - 1) * τ ^ ((-1 : ℝ) + s - 1))) -
          Φ_A / (2 * r₀ ^ 3) * (τ ^ (-((-4 : ℝ) + s)) *
            (τ ^ ((-1 : ℝ) + s) / (τ ^ (-1 : ℝ)) ^ 3)) -
          4 * r₀ * (τ ^ (-((-4 : ℝ) + s)) * ((τ ^ (-1 : ℝ)) ^ 3 * τ ^ ((-1 : ℝ) + s))) := by
          rw [mul_pow]; field_simp [hr₀]; ring
      _ = _ := by rw [ha1, ha2, ha3]; ring
  rw [tendsto_congr' hev, tendsto_add_rpow_eq_zero_iff (by norm_num : (0 : ℝ) < 6)]
  constructor
  · rintro ⟨_, h⟩; linarith [(mul_eq_zero.mp (by linarith : r₀ * (s + 1) = 0)).resolve_left hr₀]
  · rintro rfl; exact ⟨rfl, by ring⟩

/-- Truncated 3-term Laurent expansion for `p = -1`:
`r_A(τ) = r_0 τ⁻¹ + r_6 τ^5 + r_{12} τ^{11}` with `r_6 = Φ_A / (56 r_0^3)` and
`r_{12} = -9 Φ_A^2 / (81536 r_0^7)`. -/
noncomputable def rA_laurent4 (r₀ Φ_A τ : ℝ) : ℝ :=
  r₀ * τ⁻¹ + (Φ_A / (56 * r₀ ^ 3)) * τ ^ 5 + (-9 * Φ_A ^ 2 / (81536 * r₀ ^ 7)) * τ ^ 11

/-- Formal derivative of `rA_laurent4`. -/
noncomputable def rA_laurent4_deriv (r₀ Φ_A τ : ℝ) : ℝ :=
  -r₀ * τ ^ (-2 : ℤ) + 5 * (Φ_A / (56 * r₀ ^ 3)) * τ ^ 4 +
    11 * (-9 * Φ_A ^ 2 / (81536 * r₀ ^ 7)) * τ ^ 10

/-- Definitional formula for `rA_laurent4`. -/
theorem rA_laurent4_def (r₀ Φ_A τ : ℝ) :
    rA_laurent4 r₀ Φ_A τ =
      r₀ * τ⁻¹ + (Φ_A / (56 * r₀ ^ 3)) * τ ^ 5 + (-9 * Φ_A ^ 2 / (81536 * r₀ ^ 7)) * τ ^ 11 :=
  by rfl

@[simp] theorem rA_laurent4_apply (r₀ Φ_A τ : ℝ) :
    rA_laurent4 r₀ Φ_A τ =
      r₀ * τ⁻¹ + (Φ_A / (56 * r₀ ^ 3)) * τ ^ 5 + (-9 * Φ_A ^ 2 / (81536 * r₀ ^ 7)) * τ ^ 11 :=
  by rfl

/-- Derivative relation `HasDerivAt (rA_laurent4 r₀ Φ_A) (rA_laurent4_deriv r₀ Φ_A τ) τ`. -/
theorem hasDerivAt_rA_laurent4 (r₀ Φ_A : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    HasDerivAt (rA_laurent4 r₀ Φ_A) (rA_laurent4_deriv r₀ Φ_A τ) τ := by
  refine (((hasDerivAt_inv hτ).const_mul r₀).fun_add
    (((hasDerivAt_id τ).fun_pow 5).const_mul (Φ_A / (56 * r₀ ^ 3))) |>.fun_add
    (((hasDerivAt_id τ).fun_pow 11).const_mul (-9 * Φ_A ^ 2 / (81536 * r₀ ^ 7)))).congr_deriv ?_
  simp only [rA_laurent4_deriv, id_eq, Nat.cast_ofNat, mul_one, zpow_neg, zpow_ofNat]; ring

/-- Exact polynomial clearing of the `τ^{-4}`, `τ^2`, and `τ^8` terms of `Eq. (33)` along
`rA_laurent4`: `4 r^2 · reducedOdeAExpr` vanishes through degree `11` (`τ^{12}` factor). -/
theorem rA_laurent4_residual_poly {r₀ : ℝ} (Φ_A : ℝ) (hr₀ : r₀ ≠ 0) :
    ∃ Q : ℝ → ℝ, Continuous Q ∧ ∀ τ : ℝ, τ ≠ 0 → rA_laurent4 r₀ Φ_A τ ≠ 0 →
      4 * (rA_laurent4 r₀ Φ_A τ) ^ 2 *
          reducedOdeAExpr (6 / r₀ ^ 2) Φ_A (rA_laurent4 r₀ Φ_A τ)
            (rA_laurent4_deriv r₀ Φ_A τ) = τ ^ 12 * Q τ := by
  let r₆ := Φ_A / (56 * r₀ ^ 3); let r₁₂ := -9 * Φ_A ^ 2 / (81536 * r₀ ^ 7)
  let A₀ := r₀ ^ 2; let A₁ := 2 * r₀ * r₆; let A₂ := 2 * r₀ * r₁₂ + r₆ ^ 2
  let E₁ : ℝ → ℝ := fun y ↦ 2 * r₆ * r₁₂ + r₁₂ ^ 2 * y
  let B₁ := -14 * r₀ * r₆; let B₂ := 19 * r₆ ^ 2 - 26 * r₀ * r₁₂
  let E₂ : ℝ → ℝ := fun y ↦ (110 * r₆ * r₁₂ + 121 * r₁₂ ^ 2 * y) -
    (6 * (2 * r₆ * r₁₂ + r₁₂ ^ 2 * y) +
      (4 * r₀ * (r₆ + r₁₂ * y) ^ 3 + (r₆ + r₁₂ * y) ^ 4 * y) / r₀ ^ 2)
  let Q₀ : ℝ → ℝ := fun y ↦ 4 * (A₀ * E₂ y + A₁ * (B₂ + y * E₂ y) +
    A₂ * (B₁ + y * B₂ + y ^ 2 * E₂ y) + E₁ y * (B₁ * y + B₂ * y ^ 2 + y ^ 3 * E₂ y))
  refine ⟨fun u ↦ Q₀ (u ^ 6), by fun_prop, fun τ hτ hrτ ↦ ?_⟩
  have hid₁ : (r₀ + r₆ * τ ^ 6 + r₁₂ * τ ^ 12) ^ 2 =
      A₀ + A₁ * τ ^ 6 + A₂ * (τ ^ 6) ^ 2 + (τ ^ 6) ^ 3 * E₁ (τ ^ 6) := by
    simp only [A₀, A₁, A₂, E₁]; ring
  have hid₂ : (-r₀ + 5 * r₆ * τ ^ 6 + 11 * r₁₂ * τ ^ 12) ^ 2 -
      (1 / r₀ ^ 2) * (r₀ + r₆ * τ ^ 6 + r₁₂ * τ ^ 12) ^ 4 =
      B₁ * τ ^ 6 + B₂ * (τ ^ 6) ^ 2 + (τ ^ 6) ^ 3 * E₂ (τ ^ 6) := by
    simp only [B₁, B₂, E₂]; field_simp [hr₀]; ring
  have hv1 : 4 * A₀ * B₁ + Φ_A = 0 := by simp only [A₀, B₁, r₆]; field_simp [hr₀]; ring
  have hv2 : 4 * (A₀ * B₂ + A₁ * B₁) = 0 := by
    simp only [A₀, A₁, B₁, B₂, r₆, r₁₂]; field_simp [hr₀]; ring
  have hmain : 4 * (r₀ + r₆ * τ ^ 6 + r₁₂ * τ ^ 12) ^ 2 *
      ((-r₀ + 5 * r₆ * τ ^ 6 + 11 * r₁₂ * τ ^ 12) ^ 2 -
        (1 / r₀ ^ 2) * (r₀ + r₆ * τ ^ 6 + r₁₂ * τ ^ 12) ^ 4) +
      Φ_A * τ ^ 6 = τ ^ 18 * Q₀ (τ ^ 6) := by
    rw [hid₁, hid₂]
    calc _ = (4 * A₀ * B₁ + Φ_A) * τ ^ 6 + 4 * (A₀ * B₂ + A₁ * B₁) * (τ ^ 6) ^ 2 +
            τ ^ 18 * Q₀ (τ ^ 6) := by simp only [Q₀]; ring
      _ = _ := by rw [hv1, hv2]; ring
  have hr_eq : rA_laurent4 r₀ Φ_A τ = (r₀ + r₆ * τ ^ 6 + r₁₂ * τ ^ 12) / τ := by
    simp only [rA_laurent4, r₆, r₁₂]; field_simp [hτ]
  have hr_num : r₀ + r₆ * τ ^ 6 + r₁₂ * τ ^ 12 ≠ 0 := fun h0 ↦ hrτ (by rw [hr_eq, h0, zero_div])
  have h4_ne : 4 * ((r₀ + r₆ * τ ^ 6 + r₁₂ * τ ^ 12) / τ) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (div_ne_zero hr_num hτ))
  simp only [rA_laurent4_deriv, reducedOdeAExpr_apply, zpow_neg, zpow_ofNat]
  rw [hr_eq, mul_sub, mul_add, mul_div_cancel₀ _ h4_ne]
  have hclear : 4 * ((r₀ + r₆ * τ ^ 6 + r₁₂ * τ ^ 12) / τ) ^ 2 *
        (-r₀ * (τ ^ 2)⁻¹ + 5 * r₆ * τ ^ 4 + 11 * r₁₂ * τ ^ 10) ^ 2 + Φ_A -
      4 * ((r₀ + r₆ * τ ^ 6 + r₁₂ * τ ^ 12) / τ) ^ 2 *
        (6 / r₀ ^ 2 / 6 * ((r₀ + r₆ * τ ^ 6 + r₁₂ * τ ^ 12) / τ) ^ 4) =
      (4 * (r₀ + r₆ * τ ^ 6 + r₁₂ * τ ^ 12) ^ 2 *
        ((-r₀ + 5 * r₆ * τ ^ 6 + 11 * r₁₂ * τ ^ 12) ^ 2 -
          (1 / r₀ ^ 2) * (r₀ + r₆ * τ ^ 6 + r₁₂ * τ ^ 12) ^ 4) + Φ_A * τ ^ 6) / τ ^ 6 := by
    field_simp [hr₀, hτ]; ring
  rw [hclear, hmain]; field_simp [hτ]

/-- Step 3 ARS consistency for `rA_laurent4`: `reducedOdeAExpr` residual is `O(τ^{14})`. -/
theorem isARSConsistentUpTo_rA_laurent4 (Φ_A : ℝ) {r₀ : ℝ} (hr₀ : r₀ ≠ 0) :
    IsARSConsistentUpTo (reducedOdeAExpr (6 / r₀ ^ 2) Φ_A)
      (rA_laurent4 r₀ Φ_A) (rA_laurent4_deriv r₀ Φ_A) 14 := by
  obtain ⟨Q, hQ, hpoly⟩ := rA_laurent4_residual_poly Φ_A hr₀
  have hlim : Tendsto (fun τ : ℝ ↦ τ ^ (1 : ℝ) * rA_laurent4 r₀ Φ_A τ) (𝓝[>] 0) (𝓝 r₀) := by
    have hcont : Continuous (fun τ : ℝ ↦ r₀ + (Φ_A / (56 * r₀ ^ 3)) * τ ^ 6 +
        (-9 * Φ_A ^ 2 / (81536 * r₀ ^ 7)) * τ ^ 12) := by fun_prop
    refine (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_ |>.trans (by simp)
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    simp only [Real.rpow_one, rA_laurent4]; field_simp [hτ.ne']
  refine ars_consistent_of_poly_div hr₀ hQ ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ) hrτ
  rw [show (14 : ℝ) - 2 * 1 = (12 : ℕ) by norm_num, Real.rpow_natCast]
  exact hpoly τ hτ.ne' hrτ

/-- Genuine convergent Laurent solution of `Eq. (33)` for `p = -1` via Cauchy majorants
(`ODE.exists_analyticAt_autonomous_ode_cauchy`): `w = 1 / r` is real-analytic near `0` with
`w(0) = 0`, `w'(0) = r_0⁻¹`, and `r(t) = 1 / w(t - t_0)` solves `reducedOdeA` near `t_0`. -/
theorem exists_analytic_inv_sol_reducedOdeA (Φ_A t₀ : ℝ) {r₀ : ℝ} (hr₀ : r₀ ≠ 0) :
    ∃ δ > 0, ∃ w : ℝ → ℝ, w 0 = 0 ∧ deriv w 0 = r₀⁻¹ ∧ AnalyticOnNhd ℝ w (Ioo (-δ) δ) ∧
      (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ) \ {t₀},
        let r : ℝ → ℝ := fun s ↦ (w (s - t₀))⁻¹
        DifferentiableAt ℝ r t ∧ reducedOdeA (6 / r₀ ^ 2) Φ_A (r t) (deriv r t)) ∧
      Tendsto (fun t ↦ (t - t₀) * (w (t - t₀))⁻¹) (𝓝[≠] t₀) (𝓝 r₀) := by
  obtain ⟨δ, hδ, w, hw0, hdw0, hw_an, hw_sol, htend⟩ := exists_analytic_inv_ode_sol hr₀
    (analyticAt_const.mul (analyticAt_id.pow 6) : AnalyticAt ℝ (fun y ↦ -(Φ_A / 4) * y ^ 6) 0)
    (by simp) t₀
  refine ⟨δ, hδ, w, hw0, hdw0, hw_an, fun t ht ↦ ?_, htend⟩
  obtain ⟨hd, hne, hsq⟩ := hw_sol t ht
  refine ⟨hd, ?_⟩
  dsimp only; rw [reducedOdeA_iff, hsq]; simp only [Pi.mul_apply]; field_simp [hr₀, hne]; ring

/-- Leading-order balance for `Eq. (33)` at `p = 1/2`, `q = -1`: holds iff `Φ_A = -r_0^4`. -/
theorem hasLeadingOrderBalance_reducedOdeA_half (V₀ Φ_A : ℝ) {r₀ : ℝ} (hr₀ : r₀ ≠ 0) :
    HasLeadingOrderBalance (reducedOdeAExpr V₀ Φ_A) r₀ (1 / 2) (-1) ↔ Φ_A = -r₀ ^ 4 := by
  rw [hasLeadingOrderBalance_iff]
  have hev : (fun τ : ℝ ↦ τ ^ (-(-1 : ℝ)) * reducedOdeAExpr V₀ Φ_A (r₀ * τ ^ ((1 : ℝ) / 2))
        (r₀ * ((1 : ℝ) / 2) * τ ^ ((1 : ℝ) / 2 - 1))) =ᶠ[𝓝[>] 0]
      (fun τ : ℝ ↦ (r₀ ^ 2 / 4 + Φ_A / (4 * r₀ ^ 2)) + (-(V₀ / 6) * r₀ ^ 4) * τ ^ (3 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    simp only [reducedOdeAExpr_apply, neg_neg, Real.rpow_one,
      show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by norm_num]
    have hsq : (τ ^ ((1 : ℝ) / 2)) ^ 2 = τ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]; norm_num
    have hsqn : (τ ^ (-(1 / 2 : ℝ))) ^ 2 = τ⁻¹ := by rw [Real.rpow_neg hτ.le, inv_pow, hsq]
    have hp4 : (τ ^ ((1 : ℝ) / 2)) ^ 4 = τ ^ 2 := by
      rw [show (τ ^ ((1 : ℝ) / 2)) ^ 4 = ((τ ^ ((1 : ℝ) / 2)) ^ 2) ^ 2 by ring, hsq]
    simp only [mul_pow, hsq, hsqn, hp4,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp [hr₀, hτ.ne']; ring
  rw [tendsto_congr' hev, tendsto_add_rpow_eq_zero_iff (by norm_num : (0 : ℝ) < 3)]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨hr₀, by rw [h]; field_simp [hr₀]; ring⟩⟩
  have := congrArg (fun x ↦ 4 * r₀ ^ 2 * x) h
  field_simp [hr₀] at this; linarith

/-- Resonance index for `Eq. (33)` at `p = 1/2`, `q = -1`, `Φ_A = -r_0^4`: holds iff `s = -1`. -/
theorem isARSResonance_reducedOdeA_half (V₀ : ℝ) {r₀ : ℝ} (hr₀ : r₀ ≠ 0) (s : ℝ) :
    IsARSResonance (reducedOdeAExpr V₀ (-r₀ ^ 4)) r₀ (1 / 2) (-1) s ↔ s = -1 := by
  rw [isARSResonance_iff, hasLeadingOrderBalance_reducedOdeA_half V₀ (-r₀ ^ 4) hr₀]
  have hev : (fun τ : ℝ ↦ τ ^ (-((-1 : ℝ) + s)) *
      arsLinearizedCoeff (reducedOdeAExpr V₀ (-r₀ ^ 4)) r₀ (1 / 2) s τ) =ᶠ[𝓝[>] 0]
      (fun τ : ℝ ↦ (r₀ * (s + 1)) + (-(2 * V₀ / 3) * r₀ ^ 3) * τ ^ (3 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    have hF : reducedOdeAExpr V₀ (-r₀ ^ 4) =
        fun r r' ↦ 1 * r' ^ 2 + (-r₀ ^ 4) / (4 * r ^ 2) + (-V₀ / 6) * r ^ 4 + 0 := by
      ext r r'; simp only [reducedOdeAExpr_apply]; ring
    rw [hF, arsLinearizedCoeff_quartic 1 (-r₀ ^ 4) (-V₀ / 6) 0 r₀ ((1 : ℝ) / 2) s τ hr₀ hτ]
    have ha1 := rpow_prod_eq_one hτ 1 (b := (1 : ℝ) / 2 - 1) (by ring : -((-1 : ℝ) + s) +
      (1 : ℕ) * ((1 : ℝ) / 2 - 1) + ((1 : ℝ) / 2 + s - 1) = 0)
    have ha2 := rpow_div_eq hτ 3 (by ring : -((-1 : ℝ) + s) + ((1 : ℝ) / 2 + s) -
      (3 : ℕ) * ((1 : ℝ) / 2) = 0)
    have ha3 := rpow_prod_eq hτ 3 (by ring : -((-1 : ℝ) + s) + (3 : ℕ) * ((1 : ℝ) / 2) +
      ((1 : ℝ) / 2 + s) = 3)
    simp only [pow_one] at ha1; rw [Real.rpow_zero] at ha2
    calc _ = r₀ * ((1 : ℝ) / 2 + s) * (τ ^ (-((-1 : ℝ) + s)) *
            (τ ^ ((1 : ℝ) / 2 - 1) * τ ^ ((1 : ℝ) / 2 + s - 1))) +
          r₀ / 2 * (τ ^ (-((-1 : ℝ) + s)) *
            (τ ^ ((1 : ℝ) / 2 + s) / (τ ^ ((1 : ℝ) / 2)) ^ 3)) -
          (2 * V₀ / 3 * r₀ ^ 3) * (τ ^ (-((-1 : ℝ) + s)) *
            ((τ ^ ((1 : ℝ) / 2)) ^ 3 * τ ^ ((1 : ℝ) / 2 + s))) := by
          rw [mul_pow]; field_simp [hr₀]; ring
      _ = _ := by rw [ha1, ha2, ha3]; ring
  rw [tendsto_congr' hev, tendsto_add_rpow_eq_zero_iff (by norm_num : (0 : ℝ) < 3)]
  constructor
  · rintro ⟨_, h⟩; linarith [(mul_eq_zero.mp (by linarith : r₀ * (s + 1) = 0)).resolve_left hr₀]
  · rintro rfl; exact ⟨rfl, by ring⟩

/-- Truncated 3-term Puiseux expansion in `s = (t - t_0)^{1/2}` for `p = 1/2`:
`r_B(s) = r_0 s + r_3 s^7 + r_6 s^{13}` with `r_3 = r_0^3 V_0 / 24`,
`r_6 = 9 r_3^2 / (14 r_0)`. -/
noncomputable def rB_puiseux3 (r₀ V₀ s : ℝ) : ℝ :=
  r₀ * s + (r₀ ^ 3 * V₀ / 24) * s ^ 7 + (9 * (r₀ ^ 3 * V₀ / 24) ^ 2 / (14 * r₀)) * s ^ 13

/-- Time-parameterized Puiseux expansion `τ ↦ rB_puiseux3 r₀ V₀ (√τ)`. -/
noncomputable def rB_puiseux3_time (r₀ V₀ τ : ℝ) : ℝ := rB_puiseux3 r₀ V₀ (Real.sqrt τ)

/-- Derivative `dr/dτ` of `rB_puiseux3` expressed in `s = √τ`. -/
noncomputable def rB_puiseux3_deriv_s (r₀ V₀ s : ℝ) : ℝ :=
  (r₀ + 7 * (r₀ ^ 3 * V₀ / 24) * s ^ 6 +
    13 * (9 * (r₀ ^ 3 * V₀ / 24) ^ 2 / (14 * r₀)) * s ^ 12) / (2 * s)

/-- Definitional formula for `rB_puiseux3`. -/
theorem rB_puiseux3_def (r₀ V₀ s : ℝ) :
    rB_puiseux3 r₀ V₀ s =
      r₀ * s + (r₀ ^ 3 * V₀ / 24) * s ^ 7 + (9 * (r₀ ^ 3 * V₀ / 24) ^ 2 / (14 * r₀)) * s ^ 13 :=
  by rfl

@[simp] theorem rB_puiseux3_apply (r₀ V₀ s : ℝ) :
    rB_puiseux3 r₀ V₀ s =
      r₀ * s + (r₀ ^ 3 * V₀ / 24) * s ^ 7 + (9 * (r₀ ^ 3 * V₀ / 24) ^ 2 / (14 * r₀)) * s ^ 13 :=
  by rfl

/-- Derivative relation `HasDerivAt (rB_puiseux3_time r₀ V₀) (rB_puiseux3_deriv_s r₀ V₀ (√τ)) τ`
for `0 < τ`. -/
theorem hasDerivAt_rB_puiseux3_time (r₀ V₀ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (rB_puiseux3_time r₀ V₀) (rB_puiseux3_deriv_s r₀ V₀ (Real.sqrt τ)) τ := by
  have hp1 := (hasDerivAt_id (Real.sqrt τ)).const_mul r₀
  have hp2 := ((hasDerivAt_id (Real.sqrt τ)).fun_pow 7).const_mul (r₀ ^ 3 * V₀ / 24)
  have hp3 := ((hasDerivAt_id (Real.sqrt τ)).fun_pow 13).const_mul
    (9 * (r₀ ^ 3 * V₀ / 24) ^ 2 / (14 * r₀))
  refine (((hp1.fun_add hp2).fun_add hp3).comp τ (Real.hasDerivAt_sqrt hτ.ne')).congr_deriv ?_
  simp only [rB_puiseux3_deriv_s, id_eq, Nat.cast_ofNat, mul_one]; ring

/-- Exact polynomial clearing of the `s^{-2}`, `s^4`, and `s^{10}` terms of `Eq. (33)` along
`rB_puiseux3`: `4 r^2 · reducedOdeAExpr` vanishes through degree `17` (`s^{18}` factor). -/
theorem rB_puiseux3_residual_poly (V₀ : ℝ) {r₀ : ℝ} (hr₀ : r₀ ≠ 0) :
    ∃ Q : ℝ → ℝ, Continuous Q ∧ ∀ s : ℝ, s ≠ 0 → rB_puiseux3 r₀ V₀ s ≠ 0 →
      4 * (rB_puiseux3 r₀ V₀ s) ^ 2 *
          reducedOdeAExpr V₀ (-r₀ ^ 4) (rB_puiseux3 r₀ V₀ s) (rB_puiseux3_deriv_s r₀ V₀ s) =
        s ^ 18 * Q s := by
  let r₃ := r₀ ^ 3 * V₀ / 24; let r₆ := 9 * r₃ ^ 2 / (14 * r₀)
  let A₀ := r₀ ^ 2; let A₁ := 8 * r₀ * r₃; let A₂ := 7 * r₃ ^ 2 + 14 * r₀ * r₆
  let E₁ : ℝ → ℝ := fun u ↦ 20 * r₃ * r₆ + 13 * r₆ ^ 2 * u
  let S : ℝ → ℝ := fun u ↦ r₃ + r₆ * u
  let E₂ : ℝ → ℝ := fun u ↦ 2 * A₀ * E₁ u + 2 * A₁ * (A₂ + u * E₁ u) + (A₂ + u * E₁ u) ^ 2 * u -
    (2 * V₀ / 3) * (6 * r₀ ^ 5 * r₆ + (15 * r₀ ^ 4 * S u ^ 2 + 20 * r₀ ^ 3 * S u ^ 3 * u +
      15 * r₀ ^ 2 * S u ^ 4 * u ^ 2 + 6 * r₀ * S u ^ 5 * u ^ 3 + S u ^ 6 * u ^ 4))
  refine ⟨fun s ↦ E₂ (s ^ 6), by fun_prop, fun s hs hrs ↦ ?_⟩
  have hr_eq : rB_puiseux3 r₀ V₀ s = s * (r₀ + r₃ * s ^ 6 + r₆ * s ^ 12) := by
    simp only [rB_puiseux3, r₃, r₆]; ring
  have h2rr : 2 * rB_puiseux3 r₀ V₀ s * rB_puiseux3_deriv_s r₀ V₀ s =
      (r₀ + r₃ * s ^ 6 + r₆ * s ^ 12) * (r₀ + 7 * r₃ * s ^ 6 + 13 * r₆ * s ^ 12) := by
    rw [hr_eq, rB_puiseux3_deriv_s]; dsimp only [r₃, r₆]; field_simp [hs]
  have hclear : 4 * (rB_puiseux3 r₀ V₀ s) ^ 2 *
        reducedOdeAExpr V₀ (-r₀ ^ 4) (rB_puiseux3 r₀ V₀ s) (rB_puiseux3_deriv_s r₀ V₀ s) =
      (2 * rB_puiseux3 r₀ V₀ s * rB_puiseux3_deriv_s r₀ V₀ s) ^ 2 - r₀ ^ 4 -
        (2 * V₀ / 3) * (rB_puiseux3 r₀ V₀ s) ^ 6 := by
    simp only [reducedOdeAExpr_apply]; field_simp [hrs]; ring
  have hprod : (r₀ + r₃ * s ^ 6 + r₆ * s ^ 12) * (r₀ + 7 * r₃ * s ^ 6 + 13 * r₆ * s ^ 12) =
      A₀ + A₁ * s ^ 6 + A₂ * (s ^ 6) ^ 2 + (s ^ 6) ^ 3 * E₁ (s ^ 6) := by
    simp only [A₀, A₁, A₂, E₁]; ring
  have hp6 : (r₀ + r₃ * s ^ 6 + r₆ * s ^ 12) ^ 6 =
      r₀ ^ 6 + 6 * r₀ ^ 5 * S (s ^ 6) * s ^ 6 +
        (s ^ 6) ^ 2 * (15 * r₀ ^ 4 * S (s ^ 6) ^ 2 + 20 * r₀ ^ 3 * S (s ^ 6) ^ 3 * s ^ 6 +
          15 * r₀ ^ 2 * S (s ^ 6) ^ 4 * (s ^ 6) ^ 2 + 6 * r₀ * S (s ^ 6) ^ 5 * (s ^ 6) ^ 3 +
          S (s ^ 6) ^ 6 * (s ^ 6) ^ 4) := by simp only [S]; ring
  have hv1 : 2 * A₀ * A₁ - (2 * V₀ / 3) * r₀ ^ 6 = 0 := by simp only [A₀, A₁, r₃]; ring
  have hv2 : A₁ ^ 2 + 2 * A₀ * A₂ - (2 * V₀ / 3) * (6 * r₀ ^ 5 * r₃) = 0 := by
    simp only [A₀, A₁, A₂, r₃, r₆]; field_simp [hr₀]; ring
  rw [hclear, h2rr, hprod, hr_eq, mul_pow, hp6]
  calc _ = (2 * A₀ * A₁ - (2 * V₀ / 3) * r₀ ^ 6) * s ^ 6 +
          (A₁ ^ 2 + 2 * A₀ * A₂ - (2 * V₀ / 3) * (6 * r₀ ^ 5 * r₃)) * (s ^ 6) ^ 2 +
          s ^ 18 * E₂ (s ^ 6) := by simp only [A₀, E₂, S]; ring
    _ = _ := by rw [hv1, hv2]; ring

/-- Step 3 ARS consistency for `rB_puiseux3`: `reducedOdeAExpr` residual is `O(τ^8)`. -/
theorem isARSConsistentUpTo_rB_puiseux3 (V₀ : ℝ) {r₀ : ℝ} (hr₀ : r₀ ≠ 0) :
    IsARSConsistentUpTo (reducedOdeAExpr V₀ (-r₀ ^ 4))
      (rB_puiseux3_time r₀ V₀) (fun τ ↦ rB_puiseux3_deriv_s r₀ V₀ (Real.sqrt τ)) 8 := by
  obtain ⟨Q, hQ, hpoly⟩ := rB_puiseux3_residual_poly V₀ hr₀
  have hlim : Tendsto (fun τ : ℝ ↦ τ ^ (-(1 / 2 : ℝ)) * rB_puiseux3_time r₀ V₀ τ)
      (𝓝[>] 0) (𝓝 r₀) := by
    let r₃ := r₀ ^ 3 * V₀ / 24; let r₆ := 9 * r₃ ^ 2 / (14 * r₀)
    have hcont : Continuous (fun τ : ℝ ↦ r₀ + r₃ * Real.sqrt τ ^ 6 + r₆ * Real.sqrt τ ^ 12) := by
      fun_prop
    refine (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_ |>.trans (by simp)
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    rw [Real.rpow_neg hτ.le, ← Real.sqrt_eq_rpow]
    simp only [rB_puiseux3_time, rB_puiseux3, r₃, r₆]; field_simp [(Real.sqrt_pos.mpr hτ).ne']
  refine ars_consistent_of_poly_div hr₀ (hQ.comp Real.continuous_sqrt) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ) hrτ
  rw [show (8 : ℝ) - 2 * (-(1 / 2 : ℝ)) = (9 : ℕ) by norm_num, Real.rpow_natCast,
    show τ ^ 9 = (Real.sqrt τ) ^ 18 by
      rw [show (Real.sqrt τ) ^ 18 = ((Real.sqrt τ) ^ 2) ^ 9 by ring, Real.sq_sqrt hτ.le]]
  exact hpoly (Real.sqrt τ) (Real.sqrt_pos.mpr hτ).ne' hrτ

/-- Leading-order angular solution `θ_A(t) = c (t - t_0)^3 + θ_1` for `r_A(t) = r_0 (t - t_0)⁻¹`,
satisfying `Φ_A = 36 c^2 r_0^4` and `a_A(t) / r_A(t) = cos(θ_A(t)) → cos θ_1` (`1` when
`θ_1 ∈ 2πℤ`). -/
theorem thetaA_leading_sol {r₀ : ℝ} (hr₀ : r₀ ≠ 0) (c θ₁ t₀ : ℝ) {t : ℝ} (ht : t ≠ t₀) :
    let r : ℝ → ℝ := fun s ↦ r₀ * (s - t₀)⁻¹
    let θ : ℝ → ℝ := fun s ↦ c * (s - t₀) ^ 3 + θ₁
    let θ' : ℝ → ℝ := fun s ↦ 3 * c * (s - t₀) ^ 2
    HasDerivAt θ (θ' t) t ∧ HasDerivAt θ' (6 * c * (t - t₀)) t ∧
      (6 * c * (t - t₀) + 2 * (deriv r t / r t) * θ' t = 0) ∧
      phiA_polar (r t) (θ' t) = 36 * c ^ 2 * r₀ ^ 4 ∧
      Tendsto (fun s ↦ polarToHybrid (r s) (θ s) 0 / r s) (𝓝[≠] t₀) (𝓝 (Real.cos θ₁)) := by
  intro r θ θ'
  have hsub : HasDerivAt (fun s ↦ s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
  have hdr : HasDerivAt r (-r₀ * ((t - t₀) ^ 2)⁻¹) t :=
    (((hasDerivAt_inv (sub_ne_zero.mpr ht)).comp t hsub).const_mul r₀).congr_deriv (by ring)
  refine ⟨(((hsub.fun_pow 3).const_mul c).add_const θ₁).congr_deriv
      (by simp only [θ', Nat.cast_ofNat, Nat.reduceSub, mul_one]; ring),
    ((hsub.fun_pow 2).const_mul (3 * c)).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]; ring), ?_, ?_, ?_⟩
  · rw [hdr.deriv]; simp only [r, θ']; field_simp [hr₀, sub_ne_zero.mpr ht]; ring
  · simp only [phiA_polar, r, θ']; field_simp [sub_ne_zero.mpr ht]; ring
  · have hcont : Continuous (fun s ↦ Real.cos (c * (s - t₀) ^ 3 + θ₁)) := by fun_prop
    have htend : Tendsto (fun s ↦ Real.cos (c * (s - t₀) ^ 3 + θ₁)) (𝓝[≠] t₀)
        (𝓝 (Real.cos θ₁)) := by
      simpa using (hcont.continuousAt (x := t₀)).tendsto.mono_left nhdsWithin_le_nhds
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ t₀)
    have hrs : r s ≠ 0 := mul_ne_zero hr₀ (inv_ne_zero (sub_ne_zero.mpr hs))
    simp only [polarToHybrid_def, Matrix.cons_val_zero, θ]
    rw [mul_div_cancel_left₀ _ hrs]

/-- Leading-order angular ODE solution `θ_B(t) = c log(t - t_0) + θ_1` for
`r_B(t) = r_0 (t - t_0)^{1/2}`. Note that `phiA_polar (r t) (θ' t) = 4 c^2 r_0^4 ≥ 0`, whereas the
`p = 1/2` balance requires `Φ_A = -r_0^4 < 0` (`thetaB_real_obstruction`). -/
theorem thetaB_leading_sol {r₀ : ℝ} (hr₀ : r₀ ≠ 0) (c θ₁ t₀ : ℝ) {t : ℝ} (ht : t₀ < t) :
    let r : ℝ → ℝ := fun s ↦ r₀ * (s - t₀) ^ ((1 : ℝ) / 2)
    let θ : ℝ → ℝ := fun s ↦ c * Real.log (s - t₀) + θ₁
    let θ' : ℝ → ℝ := fun s ↦ c * (s - t₀)⁻¹
    HasDerivAt θ (θ' t) t ∧ HasDerivAt θ' (-c * ((t - t₀) ^ 2)⁻¹) t ∧
      (-c * ((t - t₀) ^ 2)⁻¹ + 2 * (deriv r t / r t) * θ' t = 0) ∧
      phiA_polar (r t) (θ' t) = 4 * c ^ 2 * r₀ ^ 4 := by
  intro r θ θ'
  have hτ : 0 < t - t₀ := sub_pos.mpr ht
  have hsub := (hasDerivAt_id t).sub_const t₀
  have hlog := (Real.hasDerivAt_log hτ.ne').comp t hsub
  have hθ : HasDerivAt θ (θ' t) t :=
    ((hlog.const_mul c).add_const θ₁).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      |>.congr_deriv (by simp [θ'])
  have hrp := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (Or.inl hτ.ne')).comp t hsub
  have hdr : HasDerivAt r (r₀ * ((1 / 2 : ℝ) * (t - t₀) ^ ((1 : ℝ) / 2 - 1))) t :=
    (hrp.const_mul r₀).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      |>.congr_deriv (by simp)
  refine ⟨hθ, (((hasDerivAt_inv hτ.ne').comp t hsub).const_mul c).congr_deriv (by ring), ?_, ?_⟩
  · rw [hdr.deriv]; simp only [r, θ']
    rw [Real.rpow_sub hτ, Real.rpow_one, div_eq_mul_inv]
    field_simp [hr₀, hτ.ne', (Real.rpow_pos_of_pos hτ _).ne']; ring
  · simp only [phiA_polar, r, θ']
    rw [mul_pow, show ((t - t₀) ^ ((1 : ℝ) / 2)) ^ 4 = (t - t₀) ^ 2 by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]; norm_num]
    field_simp [hτ.ne']

/-- Real-domain obstruction for `Eqs. (36)`–`(37)` and Sec. 4.1 text: for
`r_B(t) = r_0 (t - t_0)^{1/2}` (`r_0 ≠ 0`), (a) no real `(c, θ_1)` realizes `Φ_A = -r_0^4`, and
(b) for any `c ≠ 0`, `cos(c ln(t - t_0) + θ_1)` does not converge to `1` as `t → t_0⁺`
(so `a_B(t) ≃ r_B(t)` fails). -/
theorem thetaB_real_obstruction :
    (∀ r₀ c _θ₁ t₀ t : ℝ, r₀ ≠ 0 → t₀ < t →
      phiA_polar (r₀ * (t - t₀) ^ ((1 : ℝ) / 2)) (c * (t - t₀)⁻¹) ≠ -r₀ ^ 4) ∧
    (∀ c θ₁ t₀ : ℝ, c ≠ 0 →
      ¬ Tendsto (fun s ↦ Real.cos (c * Real.log (s - t₀) + θ₁)) (𝓝[>] t₀) (𝓝 1)) := by
  refine ⟨fun r₀ c _θ₁ t₀ t hr₀ ht ↦ ?_, fun c θ₁ t₀ hc htend ↦ ?_⟩
  · have hτ : 0 < t - t₀ := sub_pos.mpr ht
    have h4 : (r₀ * (t - t₀) ^ ((1 : ℝ) / 2)) ^ 4 * (c * (t - t₀)⁻¹) ^ 2 = c ^ 2 * r₀ ^ 4 := by
      rw [mul_pow, show ((t - t₀) ^ ((1 : ℝ) / 2)) ^ 4 = (t - t₀) ^ 2 by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]; norm_num]
      field_simp [hτ.ne']
    rw [phiA_polar_def, mul_assoc, h4]
    intro h
    have hr4 : 0 < r₀ ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact sq_pos_of_pos (sq_pos_of_ne_zero hr₀)
    nlinarith [sq_nonneg c]
  · have hpos : ∀ᶠ s in 𝓝[>] t₀, 0 < Real.cos (c * Real.log (s - t₀) + θ₁) :=
      htend.eventually (isOpen_Ioi.mem_nhds one_pos)
    obtain ⟨δ, hδ, hmem⟩ := Metric.mem_nhdsWithin_iff.1 hpos
    have hstep : 0 < 2 * Real.pi / |c| := div_pos Real.two_pi_pos (abs_pos.mpr hc)
    obtain ⟨n, hn⟩ := exists_nat_gt (((Real.pi - θ₁) / c - Real.log δ) / (2 * Real.pi / |c|))
    have hexp_lt : (Real.pi - θ₁) / c - (n : ℝ) * (2 * Real.pi / |c|) < Real.log δ := by
      have h1 : (Real.pi - θ₁) / c - Real.log δ < (n : ℝ) * (2 * Real.pi / |c|) :=
        (div_lt_iff₀ hstep).1 hn
      linarith
    let s : ℝ := t₀ + Real.exp ((Real.pi - θ₁) / c - (n : ℝ) * (2 * Real.pi / |c|))
    have hs_gt : t₀ < s := lt_add_of_pos_right t₀ (Real.exp_pos _)
    have hs_dist : dist s t₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
      simpa [s] using (Real.exp_lt_exp.mpr hexp_lt).trans_eq (Real.exp_log hδ)
    have hcos_pos : 0 < Real.cos (c * Real.log (s - t₀) + θ₁) :=
      hmem ⟨Metric.mem_ball.mpr hs_dist, hs_gt⟩
    have hs_sub : s - t₀ = Real.exp ((Real.pi - θ₁) / c - (n : ℝ) * (2 * Real.pi / |c|)) := by
      dsimp [s]; ring
    have harg : c * Real.log (s - t₀) + θ₁ =
        Real.pi + ((if 0 < c then -(n : ℤ) else (n : ℤ)) : ℤ) * (2 * Real.pi) := by
      rw [hs_sub, Real.log_exp]
      split_ifs with hcp
      · rw [abs_of_pos hcp]; field_simp [hc]; push_cast; ring
      · have hcn : c < 0 := lt_of_le_of_ne (not_lt.1 hcp) hc
        rw [abs_of_neg hcn]; field_simp [hc]; push_cast; ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_pi] at hcos_pos
    linarith

/-- Conformal FLRW metric scaling `Eq. (40)`: `ds² = (t - t_0)^{2p} (-dt² + dx² + dy² + dz²)`
when `a(t) = N(t) = (t - t_0)^p` for `t > t_0`. -/
theorem conformal_flrwMetric_power_law (p t₀ : ℝ) {x : Fin 4 → ℝ} (hx : t₀ < x 0) :
    flrwMetric (fun t ↦ (t - t₀) ^ p) (fun t ↦ (t - t₀) ^ p) x =
      (x 0 - t₀) ^ (2 * p) • Matrix.diagonal ![-1, 1, 1, 1] := by
  have hsq : ((x 0 - t₀) ^ p) ^ 2 = (x 0 - t₀) ^ (2 * p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_pos.mpr hx).le, Nat.cast_ofNat, mul_comm]
  rw [flrwMetric_def]; ext μ ν; fin_cases μ <;> fin_cases ν <;> simp [hsq]


end Papers.arxiv_2011_05615
