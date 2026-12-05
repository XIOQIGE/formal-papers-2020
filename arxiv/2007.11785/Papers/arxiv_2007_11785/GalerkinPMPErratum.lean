module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Honghu Liu, "Optimal
   management of harvested population at the edge of extinction", arXiv:2007.11785v1,
   https://arxiv.org/abs/2007.11785v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2007_11785.GalerkinPMP

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Order.Interval.Set.ProjIcc

/-!
# Erratum 4: Counterexample to PMP Extremal Optimality in Remark 3.1

Formalizes the counterexample (Erratum 4) refuting Remark 3.1 of `arXiv:2007.11785v1`
(`KPP_optimal_control_arXiv.tex`, lines 650–657), which claims that
because `J_N` in eq. (3.9) is quadratic in `Γ` and eq. (3.6) is
linear in `Γ`, every PMP extremal `(ξ*, z*, Γ*)` solving eq. (3.18) is the
unique optimal control of eq. (3.12).

Because the state drift `f₀(ξ)` is nonlinear and non-convex in `ξ`, PMP extremals can be locally
trapped and strictly suboptimal:

- Constructs a genuine `N = K = 1` KPPH Galerkin instance on `Ω = (0, 1) ⊂ ℝ¹` (`μ ≡ 850`,
  `ν ≡ 17/2`, `δ = 100`, `ε = 1/10`, `ρ = sinHarvestFunc (1/10)`, constant `L²`-normalized
  Neumann eigenfunction `e₀ ≡ 1` with `λ₀ = -850`, `B₀₀₀ = -17/2`, `M = !![1]`, significant steady
  state `p₀ ≡ 100` giving `P = ![100]`, `ξ₀ = ![1/20]`, `κ = 1`, `C = ![70]` satisfying
  `C₀ ≤ δ₁`, `τ = 0`, `T = 2`).
- Uses a Banach contraction fixed point on `C([0, 2], [0, 1])` to construct a continuous classical
  PMP extremal `(ξ*, z*, Γ*)` satisfying eq. (3.18), eq. (3.27),
  and eq. (3.28) everywhere with `ξ*(t) ∈ [1/40, 3/40]` and cost `J₁ ≥ 9985`.
- Shows that the admissible constant control `Γ_alt ≡ ![70]` drives `ξ_alt(t)` into `[95, 100]`
  for `t ∈ [1/4, 2]`, achieving `J₁(ξ_alt, Γ_alt) < 6172 < 9985 ≤ J₁(ξ*, Γ*)`.

## Main declarations

- `erratum4Domain`
- `volume_erratum4Domain`
- `isFiniteMeasure_restrict_erratum4Domain`
- `erratum4_pmp_extremal_not_optimal`

## Source correspondence

- `arXiv:2007.11785v1`, Section 3.2, Remark 3.1 (`KPP_optimal_control_arXiv.tex`, lines 650–657):
  `erratum4_pmp_extremal_not_optimal`.

## Formalization notes

- **Erratum 4 (`arXiv:2007.11785v1`, Section 3.2, Remark 3.1, lines 650–657):** `Remark 3.1` claims
  that any PMP extremal `(ξ*, z*, Γ*)` of eq. (3.12) is automatically its unique
  optimal control; `erratum4_pmp_extremal_not_optimal` exhibits a strictly suboptimal classical PMP
  extremal under all standing PDE and Galerkin assumptions.
-/

public section

noncomputable section

namespace Papers.arxiv_2007_11785

open MeasureTheory Set Filter TopologicalSpace Matrix TauCeti
open scoped InnerProductSpace NNReal ENNReal Topology

/-! ### Erratum 4: Counterexample to Remark 3.1 (`KPP_optimal_control_arXiv.tex`, lines 650–657) -/

section Erratum4

/-- Open unit interval `Ω = (0, 1) ⊂ ℝ¹` used for the Erratum 4 PMP counterexample. -/
def erratum4Domain : Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨{x | x 0 ∈ Ioo (0 : ℝ) 1}, isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous⟩

private def erratum4CoordEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma volume_preserving_erratum4CoordEquiv :
    MeasurePreserving erratum4CoordEquiv volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

/-- The Erratum 4 domain `erratum4Domain` has Lebesgue volume `1`. -/
theorem volume_erratum4Domain :
    volume (erratum4Domain : Set (EuclideanSpace ℝ (Fin 1))) = 1 := by
  change volume (erratum4CoordEquiv ⁻¹' Ioo (0 : ℝ) 1) = 1
  rw [volume_preserving_erratum4CoordEquiv.measure_preimage measurableSet_Ioo.nullMeasurableSet,
    Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]

/-- Restricted Lebesgue measure on `erratum4Domain` is finite. -/
theorem isFiniteMeasure_restrict_erratum4Domain :
    IsFiniteMeasure (volume.restrict (erratum4Domain : Set (EuclideanSpace ℝ (Fin 1)))) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_erratum4Domain]; exact ENNReal.one_lt_top⟩

/-- Constant unit Neumann eigenfunction `e₀ ≡ 1 ∈ W^{1,2}(Ω)` on `erratum4Domain`. -/
def erratum4EigW1p : W1p volume erratum4Domain 2 :=
  let _ : IsFiniteMeasure _ := isFiniteMeasure_restrict_erratum4Domain
  TauCeti.W1p.const (1 : ℝ)

theorem erratum4EigW1p_def :
    let _ : IsFiniteMeasure _ := isFiniteMeasure_restrict_erratum4Domain
    erratum4EigW1p = TauCeti.W1p.const (1 : ℝ) := by
  intro _; rfl

/-- Constant steady-state target `p₀ ≡ 100 ∈ W^{1,2}(Ω)` on `erratum4Domain`. -/
def erratum4TargetW1p : W1p volume erratum4Domain 2 :=
  let _ : IsFiniteMeasure _ := isFiniteMeasure_restrict_erratum4Domain
  TauCeti.W1p.const (100 : ℝ)

theorem erratum4TargetW1p_def :
    let _ : IsFiniteMeasure _ := isFiniteMeasure_restrict_erratum4Domain
    erratum4TargetW1p = TauCeti.W1p.const (100 : ℝ) := by
  intro _; rfl

/-- Almost-everywhere constant value `1` of `erratum4EigW1p` on `erratum4Domain`. -/
theorem erratum4EigW1p_value_ae :
    (TauCeti.W1p.value erratum4EigW1p : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (erratum4Domain : Set (EuclideanSpace ℝ (Fin 1)))] fun _ ↦ 1 := by
  have : IsFiniteMeasure _ := isFiniteMeasure_restrict_erratum4Domain
  rw [erratum4EigW1p_def, TauCeti.W1p.value_const (1 : ℝ)]
  exact Lp.coeFn_const 2 _ (1 : ℝ)

/-- Zero weak gradient of `erratum4EigW1p`. -/
theorem erratum4EigW1p_gradient : TauCeti.W1p.gradient erratum4EigW1p = 0 := by
  have : IsFiniteMeasure _ := isFiniteMeasure_restrict_erratum4Domain
  rw [erratum4EigW1p_def, TauCeti.W1p.gradient_const (1 : ℝ)]

/-- Almost-everywhere constant value `100` of `erratum4TargetW1p` on `erratum4Domain`. -/
theorem erratum4TargetW1p_value_ae :
    (TauCeti.W1p.value erratum4TargetW1p : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (erratum4Domain : Set (EuclideanSpace ℝ (Fin 1)))] fun _ ↦ 100 := by
  have : IsFiniteMeasure _ := isFiniteMeasure_restrict_erratum4Domain
  rw [erratum4TargetW1p_def, TauCeti.W1p.value_const (100 : ℝ)]
  exact Lp.coeFn_const 2 _ (100 : ℝ)

/-- Zero weak gradient of `erratum4TargetW1p`. -/
theorem erratum4TargetW1p_gradient : TauCeti.W1p.gradient erratum4TargetW1p = 0 := by
  have : IsFiniteMeasure _ := isFiniteMeasure_restrict_erratum4Domain
  rw [erratum4TargetW1p_def, TauCeti.W1p.gradient_const (100 : ℝ)]

private lemma setIntegral_const_erratum4Domain (c : ℝ) :
    ∫ _ in (erratum4Domain : Set (EuclideanSpace ℝ (Fin 1))), c = c := by
  rw [setIntegral_const, Measure.real, volume_erratum4Domain, ENNReal.toReal_one, smul_eq_mul,
    one_mul]

private lemma coe_projIcc_mem_Icc {a b : ℝ} (h : a ≤ b) (x : ℝ) :
    (Set.projIcc a b h x : ℝ) ∈ Icc a b :=
  (Set.projIcc a b h x).2

private lemma coe_projIcc_of_mem {a b : ℝ} (h : a ≤ b) {x : ℝ} (hx : x ∈ Icc a b) :
    (Set.projIcc a b h x : ℝ) = x :=
  congrArg Subtype.val (Set.projIcc_of_mem h hx)

private lemma continuous_coe_projIcc {a b : ℝ} (h : a ≤ b) :
    Continuous fun x : ℝ ↦ (Set.projIcc a b h x : ℝ) :=
  continuous_subtype_val.comp (continuous_projIcc (h := h))

private lemma nonneg_of_isMaxOn_intervalIntegral {a b t₀ : ℝ} {g u : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b))
    (hu : ∀ t ∈ Icc a b, u t = u a + ∫ s in a..t, g s)
    (ht₀ : t₀ ∈ Ioc a b) (hmax : IsMaxOn u (Icc a b) t₀) :
    0 ≤ g t₀ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousOn_iff.mp hg t₀ ⟨ht₀.1.le, ht₀.2⟩
    (-(g t₀) / 2) (by linarith)
  let c : ℝ := max a (t₀ - δ / 2)
  have hac : a ≤ c := le_max_left _ _
  have hct : c < t₀ := max_lt ht₀.1 (by linarith)
  have hcIcc : c ∈ Icc a b := ⟨hac, hct.le.trans ht₀.2⟩
  have hdiff : u t₀ - u c = ∫ s in c..t₀, g s := by
    rw [hu t₀ ⟨ht₀.1.le, ht₀.2⟩, hu c hcIcc, add_sub_add_left_eq_sub]
    have h1 : IntervalIntegrable g volume a c :=
      (hg.mono (Icc_subset_Icc_right hcIcc.2)).intervalIntegrable_of_Icc hac
    have h2 : IntervalIntegrable g volume c t₀ :=
      (hg.mono (Icc_subset_Icc hac ht₀.2)).intervalIntegrable_of_Icc hct.le
    linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hint_le : (∫ s in c..t₀, g s) ≤ (t₀ - c) * (g t₀ / 2) := by
    have hmono : (∫ s in c..t₀, g s) ≤ ∫ _ in c..t₀, (g t₀ / 2) :=
      intervalIntegral.integral_mono_on hct.le
        ((hg.mono (Icc_subset_Icc hac ht₀.2)).intervalIntegrable_of_Icc hct.le)
        intervalIntegrable_const fun s hs ↦ by
          have hs_ab : s ∈ Icc a b := ⟨hac.trans hs.1, hs.2.trans ht₀.2⟩
          have hdist : dist s t₀ < δ := by
            rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)]
            have hc_ge : t₀ - δ / 2 ≤ c := le_max_right _ _
            linarith [hs.1]
          have hg_lt := hδ_spec s hs_ab hdist
          rw [Real.dist_eq, abs_lt] at hg_lt
          linarith
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hmono
  have hneg : (t₀ - c) * (g t₀ / 2) < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr hct) (by linarith)
  have hle : u c ≤ u t₀ := hmax hcIcc
  linarith

private lemma nonpos_of_isMinOn_intervalIntegral {a b t₀ : ℝ} {g u : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b))
    (hu : ∀ t ∈ Icc a b, u t = u a + ∫ s in a..t, g s)
    (ht₀ : t₀ ∈ Ioc a b) (hmin : IsMinOn u (Icc a b) t₀) :
    g t₀ ≤ 0 := by
  have hmax : IsMaxOn (fun t ↦ -u t) (Icc a b) t₀ := fun t ht ↦ neg_le_neg (hmin ht)
  have hneg := nonneg_of_isMaxOn_intervalIntegral hg.neg
    (fun t ht ↦ by simp only [Pi.neg_apply, hu t ht, intervalIntegral.integral_neg]; ring) ht₀ hmax
  dsimp only [Pi.neg_apply] at hneg
  linarith

private def e4Drift (x : ℝ) : ℝ :=
  850 * x - (17 / 2) * x ^ 2 - 100 * sinHarvestFunc (1 / 10) x

private def e4DriftDeriv (x : ℝ) : ℝ :=
  850 - 17 * x - 100 * deriv (sinHarvestFunc (1 / 10)) x

private def e4MidDeriv (x : ℝ) : ℝ :=
  850 - 17 * x - 500 * Real.pi * Real.cos (10 * Real.pi * (x - 1 / 20))

private lemma contDiff_e4Drift : ContDiff ℝ 1 e4Drift := by
  have hρ := isHarvestingFunc_sinHarvestFunc (by norm_num : (0 : ℝ) < 1 / 10)
  exact ((contDiff_const.mul contDiff_id).sub
    (contDiff_const.mul (contDiff_id.pow 2))).sub (contDiff_const.mul hρ.1)

private lemma hasDerivAt_e4Drift (x : ℝ) : HasDerivAt e4Drift (e4DriftDeriv x) x := by
  have hρ := isHarvestingFunc_sinHarvestFunc (by norm_num : (0 : ℝ) < 1 / 10)
  have hd : DifferentiableAt ℝ (sinHarvestFunc (1 / 10)) x := hρ.1.differentiable one_ne_zero x
  have hlin : HasDerivAt (fun s : ℝ ↦ 850 * s - (17 / 2) * s ^ 2) (850 - 17 * x) x := by
    have h1 := (hasDerivAt_id x).const_mul (850 : ℝ)
    have h2 := (hasDerivAt_pow 2 x).const_mul (17 / 2 : ℝ)
    exact (h1.sub h2).congr_deriv (by ring)
  exact hlin.sub (hd.hasDerivAt.const_mul (100 : ℝ))

private lemma e4DriftDeriv_eq_e4MidDeriv {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1 / 10)) :
    e4DriftDeriv x = e4MidDeriv x := by
  have hev : sinHarvestFunc (1 / 10) =ᶠ[𝓝 x]
      fun s ↦ (1 / 2 : ℝ) * Real.sin (Real.pi * (s - 1 / 20) / (1 / 10)) + 1 / 2 :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun s hs ↦ by
      simpa only [show (1 / 2 : ℝ) * (1 / 10 : ℝ) = 1 / 20 by norm_num] using
        sinHarvestFunc_of_mem_Ioo hs.1 hs.2
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * (s - 1 / 20) / (1 / 10)) (10 * Real.pi) x := by
    have h := (((hasDerivAt_id x).sub_const (1 / 20 : ℝ)).const_mul Real.pi).div_const (1 / 10 : ℝ)
    exact h.congr_deriv (by ring)
  have hm := ((hlin.sin.const_mul (1 / 2 : ℝ)).add_const (1 / 2 : ℝ)).congr_of_eventuallyEq hev
  have harg : Real.pi * (x - 1 / 20) / (1 / 10) = 10 * Real.pi * (x - 1 / 20) := by ring
  rw [e4DriftDeriv, e4MidDeriv, hm.deriv, harg]
  ring

private lemma hasDerivAt_e4MidDeriv (x : ℝ) :
    HasDerivAt e4MidDeriv
      (-17 + 5000 * Real.pi ^ 2 * Real.sin (10 * Real.pi * (x - 1 / 20))) x := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 10 * Real.pi * (s - 1 / 20)) (10 * Real.pi) x := by
    have h := ((hasDerivAt_id x).sub_const (1 / 20 : ℝ)).const_mul (10 * Real.pi)
    exact h.congr_deriv (by ring)
  have h1 : HasDerivAt (fun s : ℝ ↦ 850 - 17 * s) (-17 : ℝ) x := by
    have h := ((hasDerivAt_id x).const_mul (17 : ℝ)).const_sub (850 : ℝ)
    exact h.congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ 500 * Real.pi * Real.cos (10 * Real.pi * (s - 1 / 20)))
      (-(5000 * Real.pi ^ 2 * Real.sin (10 * Real.pi * (x - 1 / 20)))) x :=
    (hlin.cos.const_mul (500 * Real.pi)).congr_deriv (by ring)
  exact (h1.sub h2).congr_deriv (by ring)

private lemma sqrt_two_bounds : (1.414 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.415 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> by_contra h <;> push Not at h <;> nlinarith

private lemma e4Drift_at_quarter : 6 < e4Drift (1 / 40) := by
  have h1 := sinHarvestFunc_of_mem_Ioo (ε := (1 / 10 : ℝ)) (x := (1 / 40 : ℝ))
    (by norm_num) (by norm_num)
  have harg : Real.pi * ((1 / 40 : ℝ) - (1 / 2 : ℝ) * (1 / 10)) / (1 / 10) = -(Real.pi / 4) := by
    ring
  rw [e4Drift, h1, harg, Real.sin_neg, Real.sin_pi_div_four]
  have hsqrt := sqrt_two_bounds.1
  nlinarith

private lemma e4Drift_at_three_quarters : e4Drift (3 / 40) < -20 := by
  have h1 := sinHarvestFunc_of_mem_Ioo (ε := (1 / 10 : ℝ)) (x := (3 / 40 : ℝ))
    (by norm_num) (by norm_num)
  have harg : Real.pi * ((3 / 40 : ℝ) - (1 / 2 : ℝ) * (1 / 10)) / (1 / 10) = Real.pi / 4 := by
    ring
  rw [e4Drift, h1, harg, Real.sin_pi_div_four]
  have hsqrt := sqrt_two_bounds.1
  nlinarith

private lemma e4DriftDeriv_le_neg250 {x : ℝ} (hx : x ∈ Icc (1 / 40 : ℝ) (3 / 40)) :
    e4DriftDeriv x ≤ -250 := by
  rw [e4DriftDeriv_eq_e4MidDeriv ⟨by linarith [hx.1], by linarith [hx.2]⟩, e4MidDeriv]
  have harg : |10 * Real.pi * (x - 1 / 20)| ≤ Real.pi / 4 := by
    rw [abs_le]; constructor <;> nlinarith [hx.1, hx.2, Real.pi_pos]
  have hcos : Real.sqrt 2 / 2 ≤ Real.cos (10 * Real.pi * (x - 1 / 20)) := by
    rw [← Real.cos_pi_div_four, ← Real.cos_abs (10 * Real.pi * (x - 1 / 20))]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by linarith [Real.pi_pos]) harg
  have hprod : 1100 < 250 * Real.pi * Real.sqrt 2 := by
    have hpi := Real.pi_gt_d4
    have hsq := sqrt_two_bounds.1
    nlinarith
  nlinarith [hx.1, Real.pi_pos, hcos]

private lemma e4DriftDeriv_sub_abs_le {x y : ℝ}
    (hx : x ∈ Icc (1 / 40 : ℝ) (3 / 40)) (hy : y ∈ Icc (1 / 40 : ℝ) (3 / 40)) :
    |e4DriftDeriv x - e4DriftDeriv y| ≤ 50000 * |x - y| := by
  have hx0 : x ∈ Ioo (0 : ℝ) (1 / 10) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy0 : y ∈ Ioo (0 : ℝ) (1 / 10) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rw [e4DriftDeriv_eq_e4MidDeriv hx0, e4DriftDeriv_eq_e4MidDeriv hy0]
  have hbd := (convex_Icc (1 / 40 : ℝ) (3 / 40)).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (f := e4MidDeriv) (C := 50000)
    (fun z _ ↦ (hasDerivAt_e4MidDeriv z).differentiableAt)
    (fun z _ ↦ by
      rw [(hasDerivAt_e4MidDeriv z).deriv, Real.norm_eq_abs]
      have hsin := Real.abs_sin_le_one (10 * Real.pi * (z - 1 / 20))
      have hpi_hi := Real.pi_lt_d2
      have hpi_lo := Real.pi_gt_d4
      have hsq_pi : Real.pi ^ 2 < 3.15 ^ 2 := by nlinarith
      have hterm : |5000 * Real.pi ^ 2 * Real.sin (10 * Real.pi * (z - 1 / 20))| ≤
          5000 * 3.15 ^ 2 := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        calc 5000 * Real.pi ^ 2 * |Real.sin (10 * Real.pi * (z - 1 / 20))|
            ≤ 5000 * Real.pi ^ 2 * 1 := mul_le_mul_of_nonneg_left hsin (by positivity)
          _ ≤ 5000 * 3.15 ^ 2 := by linarith
      calc |-17 + 5000 * Real.pi ^ 2 * Real.sin (10 * Real.pi * (z - 1 / 20))|
          ≤ |-17| + |5000 * Real.pi ^ 2 * Real.sin (10 * Real.pi * (z - 1 / 20))| := abs_add_le _ _
        _ = 17 + |5000 * Real.pi ^ 2 * Real.sin (10 * Real.pi * (z - 1 / 20))| := by
            rw [abs_neg, abs_of_nonneg (by norm_num)]
        _ ≤ 17 + 5000 * 3.15 ^ 2 := by linarith [hterm]
        _ ≤ 50000 := by norm_num)
    hy hx
  simpa only [Real.norm_eq_abs] using hbd

private lemma e4Drift_sub_le_of_le {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ Icc (1 / 40 : ℝ) (3 / 40)) (hx₂ : x₂ ∈ Icc (1 / 40 : ℝ) (3 / 40))
    (hle : x₂ < x₁) :
    e4Drift x₁ - e4Drift x₂ ≤ -250 * (x₁ - x₂) := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope e4Drift e4DriftDeriv hle
    (contDiff_e4Drift.continuous.continuousOn) (fun z _ ↦ hasDerivAt_e4Drift z)
  have hc_mem : c ∈ Icc (1 / 40 : ℝ) (3 / 40) := ⟨hx₂.1.trans hc.1.le, hc.2.le.trans hx₁.2⟩
  have h1 : e4Drift x₁ - e4Drift x₂ = e4DriftDeriv c * (x₁ - x₂) := by
    rw [eq_div_iff (sub_ne_zero.mpr hle.ne')] at hslope; linarith
  rw [h1]
  exact mul_le_mul_of_nonneg_right (e4DriftDeriv_le_neg250 hc_mem) (sub_nonneg.mpr hle.le)

private lemma e4Drift_clamped_car {α β : ℝ} (hαβ : α ≤ β) {γ : ℝ → ℝ} (hγ : Continuous γ) :
    ∃ L : ℝ, 0 ≤ L ∧ ODE.IsCaratheodoryLipschitzOn
      (fun t x ↦ e4Drift (Set.projIcc α β hαβ x) + γ t) 0 2 (fun _ ↦ L) := by
  obtain ⟨L_raw, hL_raw⟩ := (isCompact_Icc (a := α) (b := β)).exists_bound_of_continuousOn
    (contDiff_one_iff_deriv.mp contDiff_e4Drift).2.continuousOn
  let L : ℝ := max L_raw 0
  have hL0 : 0 ≤ L := le_max_right _ _
  refine ⟨L, hL0, ?_⟩
  have hcont_zero : Continuous fun t : ℝ ↦ e4Drift (Set.projIcc α β hαβ 0) + γ t :=
    continuous_const.add hγ
  refine ⟨by norm_num, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ hL0,
    fun x ↦ (continuous_const.add hγ).aestronglyMeasurable,
    hcont_zero.continuousOn.integrableOn_Icc, Eventually.of_forall fun t x y ↦ ?_⟩
  rw [add_sub_add_right_eq_sub, Real.norm_eq_abs, Real.norm_eq_abs]
  have hlip := (convex_Icc α β).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := e4Drift) (C := L)
    (fun z _ ↦ (contDiff_e4Drift.differentiable one_ne_zero z))
    (fun z hz ↦ (hL_raw z hz).trans (le_max_left _ _))
    (coe_projIcc_mem_Icc hαβ y) (coe_projIcc_mem_Icc hαβ x)
  simp only [Real.norm_eq_abs] at hlip
  exact hlip.trans (mul_le_mul_of_nonneg_left (Set.abs_projIcc_sub_projIcc hαβ) hL0)

private def e4ClampedSol {α β : ℝ} (hαβ : α ≤ β) {γ : ℝ → ℝ} (hγ : Continuous γ)
    (x₀ : ℝ) : ℝ → ℝ :=
  ((e4Drift_clamped_car hαβ hγ).choose_spec.2).forwardSol x₀

private lemma e4ClampedSol_props {α β : ℝ} (hαβ : α ≤ β) {γ : ℝ → ℝ} (hγ : Continuous γ)
    (x₀ : ℝ) (hx₀ : x₀ ∈ Icc α β)
    (hlo : ∀ t ∈ Icc (0 : ℝ) 2, 0 < e4Drift α + γ t)
    (hhi : ∀ t ∈ Icc (0 : ℝ) 2, e4Drift β + γ t < 0) :
    let ξ := e4ClampedSol hαβ hγ x₀
    ContinuousOn ξ (Icc 0 2) ∧ ξ 0 = x₀ ∧ (∀ t ∈ Icc (0 : ℝ) 2, ξ t ∈ Icc α β) ∧
      (∀ t ∈ Icc (0 : ℝ) 2, ξ t = x₀ + ∫ s in (0 : ℝ)..t, (e4Drift (ξ s) + γ s)) := by
  intro ξ
  have hcar := (e4Drift_clamped_car hαβ hγ).choose_spec.2
  have hcont : ContinuousOn ξ (Icc 0 2) := hcar.continuousOn_forwardSol x₀
  have hinit : ξ 0 = x₀ := hcar.forwardSol_initial x₀
  have hsol : ∀ t ∈ Icc (0 : ℝ) 2,
      ξ t = x₀ + ∫ s in (0 : ℝ)..t, (e4Drift (Set.projIcc α β hαβ (ξ s)) + γ s) :=
    hcar.forwardSol_eq_add_intervalIntegral x₀
  have hfield_cont : ContinuousOn (fun s ↦ e4Drift (Set.projIcc α β hαβ (ξ s)) + γ s) (Icc 0 2) :=
    (contDiff_e4Drift.continuous.comp_continuousOn
      ((continuous_coe_projIcc hαβ).comp_continuousOn hcont)).add hγ.continuousOn
  have hin : ∀ t ∈ Icc (0 : ℝ) 2, ξ t ∈ Icc α β := fun t ht ↦ by
    obtain ⟨tMax, htMax, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by norm_num⟩ hcont
    obtain ⟨tMin, htMin, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, by norm_num⟩ hcont
    have hupper : ξ tMax ≤ β := by
      by_contra hgt
      push Not at hgt
      have htMax_pos : tMax ∈ Ioc (0 : ℝ) 2 := ⟨lt_of_le_of_ne htMax.1 fun h0 ↦ by
        rw [← h0, hinit] at hgt; linarith [hx₀.2], htMax.2⟩
      have hnneg := nonneg_of_isMaxOn_intervalIntegral hfield_cont
        (fun s hs ↦ by rw [hinit]; exact hsol s hs) htMax_pos hmax
      have hproj : Set.projIcc α β hαβ (ξ tMax) = ⟨β, right_mem_Icc.mpr hαβ⟩ :=
        Set.projIcc_of_right_le hαβ hgt.le
      rw [hproj] at hnneg
      linarith [hhi tMax htMax]
    have hlower : α ≤ ξ tMin := by
      by_contra hlt
      push Not at hlt
      have htMin_pos : tMin ∈ Ioc (0 : ℝ) 2 := ⟨lt_of_le_of_ne htMin.1 fun h0 ↦ by
        rw [← h0, hinit] at hlt; linarith [hx₀.1], htMin.2⟩
      have hnpos := nonpos_of_isMinOn_intervalIntegral hfield_cont
        (fun s hs ↦ by rw [hinit]; exact hsol s hs) htMin_pos hmin
      have hproj : Set.projIcc α β hαβ (ξ tMin) = ⟨α, left_mem_Icc.mpr hαβ⟩ :=
        Set.projIcc_of_le_left hαβ hlt.le
      rw [hproj] at hnpos
      linarith [hlo tMin htMin]
    exact ⟨hlower.trans (hmin ht), (hmax ht).trans hupper⟩
  refine ⟨hcont, hinit, hin, fun t ht ↦ ?_⟩
  rw [hsol t ht]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  rw [coe_projIcc_of_mem hαβ (hin s ⟨hs.1, hs.2.trans ht.2⟩)]

private abbrev e4TimeIcc : Set ℝ := Icc (0 : ℝ) 2

private def e4Ext (Γ : BoundedContinuousFunction e4TimeIcc ℝ) (t : ℝ) : ℝ :=
  Γ (Set.projIcc 0 2 (by norm_num) t)

private lemma continuous_e4Ext (Γ : BoundedContinuousFunction e4TimeIcc ℝ) : Continuous (e4Ext Γ) :=
  Γ.continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := 2) (h := by norm_num))

private lemma e4Ext_eq {Γ : BoundedContinuousFunction e4TimeIcc ℝ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 2) : e4Ext Γ t = Γ ⟨t, ht⟩ :=
  congrArg Γ (Set.projIcc_of_mem (by norm_num) ht)

private def e4CtrlSet : Set (BoundedContinuousFunction e4TimeIcc ℝ) :=
  {Γ | ∀ t, Γ t ∈ Icc (0 : ℝ) 1}

private def e4StateSol (Γ : BoundedContinuousFunction e4TimeIcc ℝ) : ℝ → ℝ :=
  e4ClampedSol (α := 1 / 40) (β := 3 / 40) (by norm_num) (continuous_e4Ext Γ) (1 / 20)

private lemma continuousOn_e4StateSol (Γ : BoundedContinuousFunction e4TimeIcc ℝ) :
    ContinuousOn (e4StateSol Γ) (Icc 0 2) :=
  ((e4Drift_clamped_car (α := 1 / 40) (β := 3 / 40) (by norm_num)
    (continuous_e4Ext Γ)).choose_spec.2).continuousOn_forwardSol (1 / 20)

private lemma e4StateSol_props {Γ : BoundedContinuousFunction e4TimeIcc ℝ} (hΓ : Γ ∈ e4CtrlSet) :
    let ξ := e4StateSol Γ
    ContinuousOn ξ (Icc 0 2) ∧ ξ 0 = 1 / 20 ∧
      (∀ t ∈ Icc (0 : ℝ) 2, ξ t ∈ Icc (1 / 40 : ℝ) (3 / 40)) ∧
      (∀ t ∈ Icc (0 : ℝ) 2, ξ t = 1 / 20 + ∫ s in (0 : ℝ)..t, (e4Drift (ξ s) + e4Ext Γ s)) :=
  e4ClampedSol_props (by norm_num) (continuous_e4Ext Γ) (1 / 20) (by norm_num)
    (fun t ht ↦ by rw [e4Ext_eq ht]; linarith [e4Drift_at_quarter, (hΓ ⟨t, ht⟩).1])
    (fun t ht ↦ by rw [e4Ext_eq ht]; linarith [e4Drift_at_three_quarters, (hΓ ⟨t, ht⟩).2])

private lemma e4StateSol_diff_le {Γ₁ Γ₂ : BoundedContinuousFunction e4TimeIcc ℝ}
    (hΓ₁ : Γ₁ ∈ e4CtrlSet) (hΓ₂ : Γ₂ ∈ e4CtrlSet) :
    ∀ t ∈ Icc (0 : ℝ) 2, |e4StateSol Γ₁ t - e4StateSol Γ₂ t| ≤ (1 / 250 : ℝ) * dist Γ₁ Γ₂ := by
  have hle_side : ∀ {H₁ H₂ : BoundedContinuousFunction e4TimeIcc ℝ},
      H₁ ∈ e4CtrlSet → H₂ ∈ e4CtrlSet →
      (∀ t ∈ Icc (0 : ℝ) 2, e4StateSol H₁ t - e4StateSol H₂ t ≤ (1 / 250 : ℝ) * dist H₁ H₂) := by
    intro H₁ H₂ hH₁ hH₂
    obtain ⟨hc1', h01', hin1', hsol1'⟩ := e4StateSol_props hH₁
    obtain ⟨hc2', h02', hin2', hsol2'⟩ := e4StateSol_props hH₂
    let Δ' : ℝ → ℝ := fun t ↦ e4StateSol H₁ t - e4StateSol H₂ t
    let g' : ℝ → ℝ := fun s ↦
      (e4Drift (e4StateSol H₁ s) - e4Drift (e4StateSol H₂ s)) + (e4Ext H₁ s - e4Ext H₂ s)
    have hcΔ' : ContinuousOn Δ' (Icc 0 2) := hc1'.sub hc2'
    have hcg' : ContinuousOn g' (Icc 0 2) :=
      ((contDiff_e4Drift.continuous.comp_continuousOn hc1').sub
        (contDiff_e4Drift.continuous.comp_continuousOn hc2')).add
        ((continuous_e4Ext H₁).continuousOn.sub (continuous_e4Ext H₂).continuousOn)
    have hΔ'_sol : ∀ t ∈ Icc (0 : ℝ) 2, Δ' t = Δ' 0 + ∫ s in (0 : ℝ)..t, g' s := fun t ht ↦ by
      have hi1 : IntervalIntegrable (fun s ↦ e4Drift (e4StateSol H₁ s) + e4Ext H₁ s) volume 0 t :=
        (((contDiff_e4Drift.continuous.comp_continuousOn hc1').add
          (continuous_e4Ext H₁).continuousOn).mono
          (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      have hi2 : IntervalIntegrable (fun s ↦ e4Drift (e4StateSol H₂ s) + e4Ext H₂ s) volume 0 t :=
        (((contDiff_e4Drift.continuous.comp_continuousOn hc2').add
          (continuous_e4Ext H₂).continuousOn).mono
          (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      rw [show Δ' 0 = 0 by simp [Δ', h01', h02'], zero_add]
      dsimp only [Δ']
      rw [hsol1' t ht, hsol2' t ht, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun s _ ↦ by dsimp only [g']; ring
    obtain ⟨tMax, htMax, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by norm_num⟩ hcΔ'
    have hbd : Δ' tMax ≤ (1 / 250 : ℝ) * dist H₁ H₂ := by
      by_contra hgt
      push Not at hgt
      have hpos : 0 < Δ' tMax := lt_of_le_of_lt (by positivity) hgt
      have htMax_pos : tMax ∈ Ioc (0 : ℝ) 2 := ⟨lt_of_le_of_ne htMax.1 fun h0 ↦ by
        rw [← h0] at hpos; simp [Δ', h01', h02'] at hpos, htMax.2⟩
      have hnneg := nonneg_of_isMaxOn_intervalIntegral hcg' hΔ'_sol htMax_pos hmax
      have hdrift := e4Drift_sub_le_of_le (hin1' tMax htMax) (hin2' tMax htMax)
        (sub_pos.mp hpos)
      have hH_bd : e4Ext H₁ tMax - e4Ext H₂ tMax ≤ dist H₁ H₂ := by
        rw [e4Ext_eq htMax, e4Ext_eq htMax]
        have hd := BoundedContinuousFunction.dist_coe_le_dist (x := (⟨tMax, htMax⟩ : e4TimeIcc))
          (f := H₁) (g := H₂)
        rw [Real.dist_eq] at hd
        exact (le_abs_self _).trans hd
      dsimp only [g', Δ'] at hnneg hgt ⊢
      linarith
    intro t ht
    exact (hmax ht).trans hbd
  intro t ht
  rw [abs_le]
  refine ⟨?_, hle_side hΓ₁ hΓ₂ t ht⟩
  have hrev := hle_side hΓ₂ hΓ₁ t ht
  rw [dist_comm] at hrev
  linarith

private lemma e4Costate_car {ξ : ℝ → ℝ} (hξ_cont : ContinuousOn ξ (Icc 0 2)) :
    let ξ_cl : ℝ → ℝ := fun r ↦ ξ (Set.projIcc 0 2 (by norm_num) r)
    ∃ L : ℝ, 0 ≤ L ∧ ODE.IsCaratheodoryLipschitzOn
      (fun s u ↦ (100 - ξ_cl (2 - s)) + e4DriftDeriv (ξ_cl (2 - s)) * u) 0 2 (fun _ ↦ L) := by
  intro ξ_cl
  have hξcl_cont : Continuous ξ_cl :=
    hξ_cont.comp_continuous (continuous_coe_projIcc (by norm_num))
      (coe_projIcc_mem_Icc (by norm_num))
  have hderiv_cont : Continuous fun s ↦ e4DriftDeriv (ξ_cl (2 - s)) := by
    have hcont_dd : Continuous e4DriftDeriv :=
      (contDiff_one_iff_deriv.mp contDiff_e4Drift).2.congr fun x ↦ (hasDerivAt_e4Drift x).deriv
    exact hcont_dd.comp (hξcl_cont.comp ((continuous_const (y := (2 : ℝ))).sub continuous_id))
  obtain ⟨L_raw, hL_raw⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hderiv_cont.continuousOn
  let L : ℝ := max L_raw 0
  have hL0 : 0 ≤ L := le_max_right _ _
  refine ⟨L, hL0, by norm_num, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ hL0, fun u ↦ ?_, ?_, ?_⟩
  · exact (((continuous_const (y := (100 : ℝ))).sub
      (hξcl_cont.comp ((continuous_const (y := (2 : ℝ))).sub continuous_id))).add
      (hderiv_cont.mul continuous_const)).aestronglyMeasurable
  · have hzero_cont : Continuous fun s ↦ 100 - ξ_cl (2 - s) :=
      (continuous_const (y := (100 : ℝ))).sub
        (hξcl_cont.comp ((continuous_const (y := (2 : ℝ))).sub continuous_id))
    exact hzero_cont.continuousOn.integrableOn_Icc.congr_fun
      (fun s _ ↦ by dsimp only; ring) measurableSet_Icc
  · rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun s hs u₁ u₂ ↦ ?_
    rw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hL_raw s hs).trans (le_max_left _ _)) (norm_nonneg _)

private def e4RevCostateSol (Γ : BoundedContinuousFunction e4TimeIcc ℝ) : ℝ → ℝ :=
  ((e4Costate_car (continuousOn_e4StateSol Γ)).choose_spec.2).forwardSol 0

private lemma continuousOn_e4RevCostateSol (Γ : BoundedContinuousFunction e4TimeIcc ℝ) :
    ContinuousOn (e4RevCostateSol Γ) (Icc 0 2) :=
  ((e4Costate_car (continuousOn_e4StateSol Γ)).choose_spec.2).continuousOn_forwardSol 0

private lemma e4DriftDeriv_rev_continuousOn {ξ : ℝ → ℝ}
    (hξc : ContinuousOn (fun r ↦ ξ (2 - r)) (Icc 0 2))
    (hξin : ∀ t ∈ Icc (0 : ℝ) 2, ξ t ∈ Icc (1 / 40 : ℝ) (3 / 40)) :
    ContinuousOn (fun r ↦ e4DriftDeriv (ξ (2 - r))) (Icc 0 2) := by
  have hmid : ContinuousOn (fun r ↦ e4MidDeriv (ξ (2 - r))) (Icc 0 2) := by
    dsimp only [e4MidDeriv]
    exact (continuousOn_const.sub (continuousOn_const.mul hξc)).sub
      (continuousOn_const.mul (Real.continuous_cos.comp_continuousOn
        (continuousOn_const.mul (hξc.sub continuousOn_const))))
  exact hmid.congr fun r hr ↦ by
    have hm := hξin (2 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
    exact e4DriftDeriv_eq_e4MidDeriv (x := ξ (2 - r)) ⟨by linarith [hm.1], by linarith [hm.2]⟩

private lemma e4RevCostateSol_props {Γ : BoundedContinuousFunction e4TimeIcc ℝ}
    (hΓ : Γ ∈ e4CtrlSet) :
    let u := e4RevCostateSol Γ
    let ξ := e4StateSol Γ
    ContinuousOn u (Icc 0 2) ∧ u 0 = 0 ∧ (∀ s ∈ Icc (0 : ℝ) 2, u s ∈ Icc (0 : ℝ) (9 / 20)) ∧
      (∀ s ∈ Icc (0 : ℝ) 2,
        u s = ∫ r in (0 : ℝ)..s, ((100 - ξ (2 - r)) + e4DriftDeriv (ξ (2 - r)) * u r)) := by
  intro u ξ
  have hcar := (e4Costate_car (continuousOn_e4StateSol Γ)).choose_spec.2
  have hcont : ContinuousOn u (Icc 0 2) := hcar.continuousOn_forwardSol 0
  have hinit : u 0 = 0 := hcar.forwardSol_initial 0
  have hξ_props := e4StateSol_props hΓ
  have hsol_cl : ∀ s ∈ Icc (0 : ℝ) 2, u s = 0 + ∫ r in (0 : ℝ)..s,
      ((100 - ξ (Set.projIcc 0 2 (by norm_num) (2 - r))) +
        e4DriftDeriv (ξ (Set.projIcc 0 2 (by norm_num) (2 - r))) * u r) :=
    hcar.forwardSol_eq_add_intervalIntegral 0
  have hsol : ∀ s ∈ Icc (0 : ℝ) 2,
      u s = ∫ r in (0 : ℝ)..s, ((100 - ξ (2 - r)) + e4DriftDeriv (ξ (2 - r)) * u r) := by
    intro s hs
    rw [hsol_cl s hs, zero_add]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hs.1] at hr
    have hr2 : 2 - r ∈ Icc (0 : ℝ) 2 := ⟨by linarith [hr.2, hs.2], by linarith [hr.1]⟩
    rw [coe_projIcc_of_mem (by norm_num) hr2]
  have hξcl_cont : ContinuousOn (fun r ↦ ξ (2 - r)) (Icc 0 2) :=
    hξ_props.1.comp (continuous_const.sub continuous_id).continuousOn
      fun r hr ↦ ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hderiv_cont := e4DriftDeriv_rev_continuousOn hξcl_cont hξ_props.2.2.1
  have hg_cont : ContinuousOn (fun r ↦ (100 - ξ (2 - r)) + e4DriftDeriv (ξ (2 - r)) * u r)
      (Icc 0 2) := (continuousOn_const.sub hξcl_cont).add (hderiv_cont.mul hcont)
  have hsol0 : ∀ s ∈ Icc (0 : ℝ) 2,
      u s = u 0 + ∫ r in (0 : ℝ)..s, ((100 - ξ (2 - r)) + e4DriftDeriv (ξ (2 - r)) * u r) :=
    fun s hs ↦ by rw [hinit, zero_add]; exact hsol s hs
  obtain ⟨sMax, hsMax, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by norm_num⟩ hcont
  obtain ⟨sMin, hsMin, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, by norm_num⟩ hcont
  have hlower : 0 ≤ u sMin := by
    by_contra hlt
    push Not at hlt
    have hsMin_pos : sMin ∈ Ioc (0 : ℝ) 2 := ⟨lt_of_le_of_ne hsMin.1 fun h0 ↦ by
      rw [← h0, hinit] at hlt; exact lt_irrefl 0 hlt, hsMin.2⟩
    have hnpos := nonpos_of_isMinOn_intervalIntegral hg_cont hsol0 hsMin_pos hmin
    have h2s : 2 - sMin ∈ Icc (0 : ℝ) 2 := ⟨by linarith [hsMin.2], by linarith [hsMin.1]⟩
    have hξm := hξ_props.2.2.1 (2 - sMin) h2s
    have hdm := e4DriftDeriv_le_neg250 hξm
    nlinarith [hξm.2]
  have hupper : u sMax ≤ 9 / 20 := by
    by_contra hgt
    push Not at hgt
    have hsMax_pos : sMax ∈ Ioc (0 : ℝ) 2 := ⟨lt_of_le_of_ne hsMax.1 fun h0 ↦ by
      rw [← h0, hinit] at hgt; linarith, hsMax.2⟩
    have hnneg := nonneg_of_isMaxOn_intervalIntegral hg_cont hsol0 hsMax_pos hmax
    have h2s : 2 - sMax ∈ Icc (0 : ℝ) 2 := ⟨by linarith [hsMax.2], by linarith [hsMax.1]⟩
    have hξm := hξ_props.2.2.1 (2 - sMax) h2s
    have hdm := e4DriftDeriv_le_neg250 hξm
    nlinarith [hξm.1]
  exact ⟨hcont, hinit, fun s hs ↦ ⟨hlower.trans (hmin hs), (hmax hs).trans hupper⟩, hsol⟩

private lemma e4RevCostateSol_diff_le {Γ₁ Γ₂ : BoundedContinuousFunction e4TimeIcc ℝ}
    (hΓ₁ : Γ₁ ∈ e4CtrlSet) (hΓ₂ : Γ₂ ∈ e4CtrlSet) :
    ∀ s ∈ Icc (0 : ℝ) 2,
      |e4RevCostateSol Γ₁ s - e4RevCostateSol Γ₂ s| ≤ (22501 / 62500 : ℝ) * dist Γ₁ Γ₂ := by
  have hle_side : ∀ {H₁ H₂ : BoundedContinuousFunction e4TimeIcc ℝ},
      H₁ ∈ e4CtrlSet → H₂ ∈ e4CtrlSet →
      (∀ s ∈ Icc (0 : ℝ) 2,
        e4RevCostateSol H₁ s - e4RevCostateSol H₂ s ≤ (22501 / 62500 : ℝ) * dist H₁ H₂) := by
    intro H₁ H₂ hH₁ hH₂
    obtain ⟨hc1, h01, hin1, hsol1⟩ := e4RevCostateSol_props hH₁
    obtain ⟨hc2, h02, hin2, hsol2⟩ := e4RevCostateSol_props hH₂
    obtain ⟨_, _, hinξ1, _⟩ := e4StateSol_props hH₁
    obtain ⟨_, _, hinξ2, _⟩ := e4StateSol_props hH₂
    let Δ : ℝ → ℝ := fun s ↦ e4RevCostateSol H₁ s - e4RevCostateSol H₂ s
    let g₁ : ℝ → ℝ := fun r ↦
      (100 - e4StateSol H₁ (2 - r)) + e4DriftDeriv (e4StateSol H₁ (2 - r)) * e4RevCostateSol H₁ r
    let g₂ : ℝ → ℝ := fun r ↦
      (100 - e4StateSol H₂ (2 - r)) + e4DriftDeriv (e4StateSol H₂ (2 - r)) * e4RevCostateSol H₂ r
    have hcont_g : ∀ {H : BoundedContinuousFunction e4TimeIcc ℝ}, H ∈ e4CtrlSet →
        ContinuousOn (fun r ↦ (100 - e4StateSol H (2 - r)) +
          e4DriftDeriv (e4StateSol H (2 - r)) * e4RevCostateSol H r) (Icc 0 2) := by
      intro H hH
      obtain ⟨hcu, _, _, _⟩ := e4RevCostateSol_props hH
      obtain ⟨hcξ, _, hinξ, _⟩ := e4StateSol_props hH
      have hcξr : ContinuousOn (fun r ↦ e4StateSol H (2 - r)) (Icc 0 2) :=
        hcξ.comp (continuous_const.sub continuous_id).continuousOn
          fun r hr ↦ ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have hcd := e4DriftDeriv_rev_continuousOn hcξr hinξ
      exact (continuousOn_const.sub hcξr).add (hcd.mul hcu)
    have hcg1 := hcont_g hH₁
    have hcg2 := hcont_g hH₂
    have hΔ_sol : ∀ s ∈ Icc (0 : ℝ) 2, Δ s = Δ 0 + ∫ r in (0 : ℝ)..s, (g₁ r - g₂ r) := by
      intro s hs
      have hi1 : IntervalIntegrable g₁ volume 0 s :=
        (hcg1.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
      have hi2 : IntervalIntegrable g₂ volume 0 s :=
        (hcg2.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
      rw [show Δ 0 = 0 by simp [Δ, h01, h02], zero_add]
      dsimp only [Δ]
      rw [hsol1 s hs, hsol2 s hs, ← intervalIntegral.integral_sub hi1 hi2]
    obtain ⟨sMax, hsMax, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by norm_num⟩ (hc1.sub hc2)
    have hbd : Δ sMax ≤ (22501 / 62500 : ℝ) * dist H₁ H₂ := by
      by_contra hgt
      push Not at hgt
      have hpos : 0 < Δ sMax := lt_of_le_of_lt (by positivity) hgt
      have hsMax_pos : sMax ∈ Ioc (0 : ℝ) 2 := ⟨lt_of_le_of_ne hsMax.1 fun h0 ↦ by
        rw [← h0] at hpos; simp [Δ, h01, h02] at hpos, hsMax.2⟩
      have hnneg := nonneg_of_isMaxOn_intervalIntegral (hcg1.sub hcg2) hΔ_sol hsMax_pos hmax
      change 0 ≤ g₁ sMax - g₂ sMax at hnneg
      have h2s : 2 - sMax ∈ Icc (0 : ℝ) 2 := ⟨by linarith [hsMax.2], by linarith [hsMax.1]⟩
      have hξ_diff := e4StateSol_diff_le hH₁ hH₂ (2 - sMax) h2s
      have hderiv_diff := e4DriftDeriv_sub_abs_le (hinξ1 (2 - sMax) h2s) (hinξ2 (2 - sMax) h2s)
      have hu2 := hin2 sMax hsMax
      have hdm1 := e4DriftDeriv_le_neg250 (hinξ1 (2 - sMax) h2s)
      have hterm1 : -(e4StateSol H₁ (2 - sMax) - e4StateSol H₂ (2 - sMax)) ≤
          (1 / 250 : ℝ) * dist H₁ H₂ :=
        (neg_le_abs _).trans (by rw [← abs_neg, neg_sub]; simpa only [abs_sub_comm] using hξ_diff)
      have hterm2 : (e4DriftDeriv (e4StateSol H₁ (2 - sMax)) -
            e4DriftDeriv (e4StateSol H₂ (2 - sMax))) * e4RevCostateSol H₂ sMax ≤
          90 * dist H₁ H₂ := by
        calc (e4DriftDeriv (e4StateSol H₁ (2 - sMax)) -
              e4DriftDeriv (e4StateSol H₂ (2 - sMax))) * e4RevCostateSol H₂ sMax
            ≤ |e4DriftDeriv (e4StateSol H₁ (2 - sMax)) -
                e4DriftDeriv (e4StateSol H₂ (2 - sMax))| * e4RevCostateSol H₂ sMax :=
              mul_le_mul_of_nonneg_right (le_abs_self _) hu2.1
          _ ≤ (50000 * |e4StateSol H₁ (2 - sMax) - e4StateSol H₂ (2 - sMax)|) * (9 / 20 : ℝ) :=
              mul_le_mul hderiv_diff hu2.2 hu2.1 (by positivity)
          _ ≤ (50000 * ((1 / 250 : ℝ) * dist H₁ H₂)) * (9 / 20 : ℝ) := by gcongr
          _ = 90 * dist H₁ H₂ := by ring
      have hterm3 : e4DriftDeriv (e4StateSol H₁ (2 - sMax)) * Δ sMax <
          -(22501 / 250 : ℝ) * dist H₁ H₂ := by
        have hdm1_neg : e4DriftDeriv (e4StateSol H₁ (2 - sMax)) < 0 := by linarith
        have := mul_lt_mul_of_neg_left hgt hdm1_neg
        have hcomp : e4DriftDeriv (e4StateSol H₁ (2 - sMax)) * ((22501 / 62500 : ℝ) * dist H₁ H₂) ≤
            (-250) * ((22501 / 62500 : ℝ) * dist H₁ H₂) :=
          mul_le_mul_of_nonneg_right hdm1 (by positivity)
        linarith
      have hsplit : g₁ sMax - g₂ sMax =
          -(e4StateSol H₁ (2 - sMax) - e4StateSol H₂ (2 - sMax)) +
          (e4DriftDeriv (e4StateSol H₁ (2 - sMax)) -
            e4DriftDeriv (e4StateSol H₂ (2 - sMax))) * e4RevCostateSol H₂ sMax +
          e4DriftDeriv (e4StateSol H₁ (2 - sMax)) * Δ sMax := by
        dsimp only [g₁, g₂, Δ]; ring
      linarith
    intro s hs
    exact (hmax hs).trans hbd
  intro s hs
  rw [abs_le]
  refine ⟨?_, hle_side hΓ₁ hΓ₂ s hs⟩
  have hrev := hle_side hΓ₂ hΓ₁ s hs
  rw [dist_comm] at hrev
  linarith

private lemma exists_e4FixedPoint :
    ∃ ΓStar ∈ e4CtrlSet,
      ∀ t ∈ Icc (0 : ℝ) 2, e4Ext ΓStar t = e4RevCostateSol ΓStar (2 - t) := by
  have : CompactSpace e4TimeIcc := isCompact_iff_compactSpace.mp isCompact_Icc
  let mapFn : BoundedContinuousFunction e4TimeIcc ℝ → BoundedContinuousFunction e4TimeIcc ℝ :=
    fun Γ ↦ BoundedContinuousFunction.mkOfCompact
      ⟨fun t ↦ e4RevCostateSol Γ (2 - t.1),
        (continuousOn_e4RevCostateSol Γ).comp_continuous
          (continuous_const.sub continuous_subtype_val)
          fun t ↦ ⟨by linarith [t.2.2], by linarith [t.2.1]⟩⟩
  have hmaps : MapsTo mapFn e4CtrlSet e4CtrlSet := fun Γ hΓ t ↦ by
    have h2 : 2 - t.1 ∈ Icc (0 : ℝ) 2 := ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
    have hmem := (e4RevCostateSol_props hΓ).2.2.1 (2 - t.1) h2
    simpa only [mapFn, BoundedContinuousFunction.mkOfCompact_apply,
      ContinuousMap.coe_mk] using ⟨hmem.1, hmem.2.trans (by norm_num)⟩
  have hclosed : IsClosed e4CtrlSet := by
    have hset : e4CtrlSet = ⋂ t : e4TimeIcc,
        (fun f : BoundedContinuousFunction e4TimeIcc ℝ ↦ f t) ⁻¹' Icc (0 : ℝ) 1 := by
      ext Γ; simp [e4CtrlSet]
    rw [hset]
    exact isClosed_iInter fun t ↦ isClosed_Icc.preimage (continuous_eval_const t)
  let K : ℝ≥0 := ⟨22501 / 62500, by norm_num⟩
  have hcontr : ContractingWith K (hmaps.restrict mapFn e4CtrlSet e4CtrlSet) := by
    refine ⟨NNReal.coe_lt_coe.mp (by change (22501 / 62500 : ℝ) < 1; norm_num),
      fun ⟨Γ₁, hΓ₁⟩ ⟨Γ₂, hΓ₂⟩ ↦ ?_⟩
    rw [Subtype.edist_eq, Subtype.edist_eq, edist_dist, edist_dist]
    have hdist_le : dist (mapFn Γ₁) (mapFn Γ₂) ≤ (22501 / 62500 : ℝ) * dist Γ₁ Γ₂ := by
      refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun t ↦ ?_
      have h2 : 2 - t.1 ∈ Icc (0 : ℝ) 2 := ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
      simpa only [mapFn, BoundedContinuousFunction.mkOfCompact_apply,
        ContinuousMap.coe_mk, Real.dist_eq] using e4RevCostateSol_diff_le hΓ₁ hΓ₂ (2 - t.1) h2
    calc ENNReal.ofReal (dist (mapFn Γ₁) (mapFn Γ₂))
        ≤ ENNReal.ofReal ((22501 / 62500 : ℝ) * dist Γ₁ Γ₂) := ENNReal.ofReal_le_ofReal hdist_le
      _ = (K : ℝ≥0∞) * ENNReal.ofReal (dist Γ₁ Γ₂) := by
          rw [ENNReal.ofReal_mul (by norm_num),
            show (22501 / 62500 : ℝ) = (K : ℝ) from rfl, ENNReal.ofReal_coe_nnreal]
  have h0_mem : (0 : BoundedContinuousFunction e4TimeIcc ℝ) ∈ e4CtrlSet :=
    fun _ ↦ ⟨le_rfl, zero_le_one⟩
  obtain ⟨ΓStar, hΓStar_mem, hfix, _⟩ :=
    hcontr.exists_fixedPoint' hclosed.isComplete hmaps h0_mem (edist_ne_top _ _)
  refine ⟨ΓStar, hΓStar_mem, fun t ht ↦ ?_⟩
  rw [e4Ext_eq ht]
  have hpt := congrArg (fun f : BoundedContinuousFunction e4TimeIcc ℝ ↦ f ⟨t, ht⟩) hfix.symm
  simpa only [mapFn, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk] using hpt

private lemma e4Alt_drift_low {x : ℝ} (hx : x ∈ Icc (1 / 20 : ℝ) (1 / 10)) :
    12 ≤ e4Drift x + 70 := by
  have hρ := (isHarvestingFunc_sinHarvestFunc (by norm_num : (0 : ℝ) < 1 / 10)).mem_Icc_zero_one x
  have hsq : x ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by nlinarith [hx.1, hx.2]
  rw [e4Drift]; nlinarith [hx.1, hρ.2, hsq]

private lemma e4Alt_drift_mid {x : ℝ} (hx : x ∈ Icc (1 / 10 : ℝ) 1) :
    45 ≤ e4Drift x + 70 := by
  have hρ : sinHarvestFunc (1 / 10) x = 1 := sinHarvestFunc_of_ge hx.1
  have hsq : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  rw [e4Drift, hρ]; nlinarith [hx.1, hsq]

private lemma e4Alt_drift_hi {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 95) :
    800 ≤ e4Drift x + 70 := by
  have hρ : sinHarvestFunc (1 / 10) x = 1 := sinHarvestFunc_of_ge (by linarith [hx.1])
  have hquad : 0 ≤ (17 / 2 : ℝ) * (x - 1) * (95 - x) := by
    have := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
    linarith
  rw [e4Drift, hρ]; nlinarith [hx.1, hquad]

private def e4AltScalar : ℝ → ℝ :=
  e4ClampedSol (α := 1 / 20) (β := 100) (by norm_num) (continuous_const (y := (70 : ℝ))) (1 / 20)

private lemma e4Alt_reach_95 :
    ContinuousOn e4AltScalar (Icc 0 2) ∧ e4AltScalar 0 = 1 / 20 ∧
      (∀ t ∈ Icc (0 : ℝ) 2, e4AltScalar t ∈ Icc (1 / 20 : ℝ) 100) ∧
      (∀ t ∈ Icc (0 : ℝ) 2,
        e4AltScalar t = 1 / 20 + ∫ s in (0 : ℝ)..t, (e4Drift (e4AltScalar s) + 70)) ∧
      (∀ t ∈ Icc (1 / 4 : ℝ) 2, e4AltScalar t ∈ Icc (95 : ℝ) 100) := by
  have hlo : ∀ _ ∈ Icc (0 : ℝ) 2, 0 < e4Drift (1 / 20) + 70 := fun _ _ ↦ by
    have hρ := sinHarvestFunc_of_mem_Ioo (ε := (1 / 10 : ℝ)) (x := (1 / 20 : ℝ))
      (by norm_num) (by norm_num)
    have harg : Real.pi * ((1 / 20 : ℝ) - (1 / 2 : ℝ) * (1 / 10)) / (1 / 10) = 0 := by ring
    rw [e4Drift, hρ, harg, Real.sin_zero]; norm_num
  have hhi : ∀ _ ∈ Icc (0 : ℝ) 2, e4Drift 100 + 70 < 0 := fun _ _ ↦ by
    rw [e4Drift, sinHarvestFunc_of_ge (by norm_num : (1 / 10 : ℝ) ≤ 100)]; norm_num
  obtain ⟨hcont, hinit, hin, hsol⟩ := e4ClampedSol_props (by norm_num)
    (continuous_const (y := (70 : ℝ))) (1 / 20) (by norm_num) hlo hhi
  have hcont : ContinuousOn e4AltScalar (Icc 0 2) := hcont
  have hinit : e4AltScalar 0 = 1 / 20 := hinit
  have hin : ∀ t ∈ Icc (0 : ℝ) 2, e4AltScalar t ∈ Icc (1 / 20 : ℝ) 100 := hin
  have hsol : ∀ t ∈ Icc (0 : ℝ) 2,
      e4AltScalar t = 1 / 20 + ∫ s in (0 : ℝ)..t, (e4Drift (e4AltScalar s) + 70) := hsol
  have hfg_cont : ContinuousOn (fun s ↦ e4Drift (e4AltScalar s) + 70) (Icc 0 2) :=
    (contDiff_e4Drift.continuous.comp_continuousOn hcont).add continuousOn_const
  have hdiff : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 2 → b ∈ Icc (0 : ℝ) 2 → a ≤ b →
      e4AltScalar b - e4AltScalar a = ∫ s in a..b, (e4Drift (e4AltScalar s) + 70) := by
    intro a b ha hb hab
    rw [hsol b hb, hsol a ha, add_sub_add_left_eq_sub]
    have h1 : IntervalIntegrable (fun s ↦ e4Drift (e4AltScalar s) + 70) volume 0 a :=
      (hfg_cont.mono (Icc_subset_Icc_right ha.2)).intervalIntegrable_of_Icc ha.1
    have h2 : IntervalIntegrable (fun s ↦ e4Drift (e4AltScalar s) + 70) volume a b :=
      (hfg_cont.mono (Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab
    linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hstay : ∀ {t₀ a : ℝ}, t₀ ∈ Icc (0 : ℝ) 2 → a ≤ 95 → a ≤ e4AltScalar t₀ →
      ∀ t ∈ Icc t₀ 2, a ≤ e4AltScalar t := by
    intro t₀ a ht₀ ha95 hξ₀ t ht
    obtain ⟨tMin, htMin, hmin⟩ := (isCompact_Icc (a := t₀) (b := 2)).exists_isMinOn
      ⟨t₀, left_mem_Icc.mpr ht₀.2⟩ (hcont.mono (Icc_subset_Icc_left ht₀.1))
    have htMin0 : tMin ∈ Icc (0 : ℝ) 2 := ⟨ht₀.1.trans htMin.1, htMin.2⟩
    have ha_min : a ≤ e4AltScalar tMin := by
      by_contra hlt
      push Not at hlt
      have htMin_pos : tMin ∈ Ioc t₀ 2 := ⟨lt_of_le_of_ne htMin.1 fun h0 ↦ by
        rw [← h0] at hlt; linarith, htMin.2⟩
      have hnpos := nonpos_of_isMinOn_intervalIntegral (hfg_cont.mono (Icc_subset_Icc_left ht₀.1))
        (fun s hs ↦ by rw [← hdiff t₀ s ht₀ ⟨ht₀.1.trans hs.1, hs.2⟩ hs.1]; ring) htMin_pos hmin
      have hpos_drift : 12 ≤ e4Drift (e4AltScalar tMin) + 70 := by
        have hmem := hin tMin htMin0
        rcases le_or_gt (e4AltScalar tMin) (1 / 10 : ℝ) with h1 | h1
        · exact e4Alt_drift_low ⟨hmem.1, h1⟩
        · rcases le_or_gt (e4AltScalar tMin) 1 with h2 | h2
          · exact (by norm_num : (12 : ℝ) ≤ 45).trans (e4Alt_drift_mid ⟨h1.le, h2⟩)
          · exact (by norm_num : (12 : ℝ) ≤ 800).trans
              (e4Alt_drift_hi ⟨h2.le, hlt.le.trans ha95⟩)
      linarith
    exact ha_min.trans (hmin ht)
  have hreach : ∀ {t₀ t₁ a₀ a₁ c : ℝ},
      0 ≤ t₀ → t₀ ≤ t₁ → t₁ ≤ 2 → a₁ ≤ 95 → a₁ ≤ a₀ + (t₁ - t₀) * c →
      (∀ t ∈ Icc t₀ 2, a₀ ≤ e4AltScalar t) → (∀ x ∈ Icc a₀ a₁, c ≤ e4Drift x + 70) →
      ∀ t ∈ Icc t₁ 2, a₁ ≤ e4AltScalar t := by
    intro t₀ t₁ a₀ a₁ c ht₀0 ht₀₁ ht₁2 ha₁95 hstep_bd ha₀ hdrift
    have hmem : a₁ ≤ e4AltScalar t₁ := by
      by_contra hlt
      push Not at hlt
      have hbelow : ∀ s ∈ Icc t₀ t₁, e4AltScalar s < a₁ := fun s hs ↦ by
        by_contra hge
        push Not at hge
        have hge2 := hstay ⟨ht₀0.trans hs.1, hs.2.trans ht₁2⟩ ha₁95 hge t₁ ⟨hs.2, ht₁2⟩
        linarith
      have hfg_sub : ContinuousOn (fun s ↦ e4Drift (e4AltScalar s) + 70) (Icc t₀ t₁) :=
        hfg_cont.mono (Icc_subset_Icc ht₀0 ht₁2)
      have hmono : (∫ _ in t₀..t₁, c) ≤ ∫ s in t₀..t₁, (e4Drift (e4AltScalar s) + 70) :=
        intervalIntegral.integral_mono_on ht₀₁ intervalIntegrable_const
          (hfg_sub.intervalIntegrable_of_Icc ht₀₁)
          fun s hs ↦ hdrift _ ⟨ha₀ s ⟨hs.1, hs.2.trans ht₁2⟩, (hbelow s hs).le⟩
      have hstep := hdiff t₀ t₁ ⟨ht₀0, ht₀₁.trans ht₁2⟩ ⟨ht₀0.trans ht₀₁, ht₁2⟩ ht₀₁
      have h0 := ha₀ t₀ ⟨le_rfl, ht₀₁.trans ht₁2⟩
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith
    exact hstay ⟨ht₀0.trans ht₀₁, ht₁2⟩ ha₁95 hmem
  have h1 : ∀ t ∈ Icc (1 / 240 : ℝ) 2, 1 / 10 ≤ e4AltScalar t :=
    hreach le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun s hs ↦ (hin s hs).1) (fun _ hx ↦ e4Alt_drift_low hx)
  have h2 : ∀ t ∈ Icc (1 / 40 : ℝ) 2, 1 ≤ e4AltScalar t :=
    hreach (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      h1 (fun _ hx ↦ e4Alt_drift_mid hx)
  have h3 : ∀ t ∈ Icc (1 / 4 : ℝ) 2, 95 ≤ e4AltScalar t :=
    hreach (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
      h2 (fun _ hx ↦ e4Alt_drift_hi hx)
  exact ⟨hcont, hinit, hin, hsol, fun t ht ↦ ⟨h3 t ht, (hin t ⟨by linarith [ht.1], ht.2⟩).2⟩⟩

private noncomputable def e4LiftCLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))

private lemma e4LiftCLM_apply (r : ℝ) : e4LiftCLM r = WithLp.toLp 2 fun _ : Fin 1 ↦ r := by
  ext i; simp [e4LiftCLM]

private lemma e4_model_props :
    let μ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 850
    let ν : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 17 / 2
    let ρ : ℝ → ℝ := sinHarvestFunc (1 / 10)
    let Λ : Fin 1 → Set (EuclideanSpace ℝ (Fin 1)) :=
      fun _ ↦ (erratum4Domain : Set (EuclideanSpace ℝ (Fin 1)))
    let eFun : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 1
    let B : Fin 1 → Fin 1 → Fin 1 → ℝ := galerkinCubicTensor erratum4Domain ν eFun
    let P : EuclideanSpace ℝ (Fin 1) :=
      WithLp.toLp 2 fun _ ↦
        ⟪TauCeti.W1p.value erratum4TargetW1p, TauCeti.W1p.value erratum4EigW1p⟫_ℝ
    ∃ (hmeas : ∀ j : Fin 1, MeasurableSet (Λ j))
      (hfin : ∀ j : Fin 1, volume (Λ j) ≠ ⊤),
      let φLp := fun j : Fin 1 ↦ controlBasisLp erratum4Domain (Λ j) (hmeas j) (hfin j)
      let eLp := fun _ : Fin 1 ↦ TauCeti.W1p.value erratum4EigW1p
      let M : Matrix (Fin 1) (Fin 1) ℝ := galerkinControlMatrix erratum4Domain φLp eLp
      IsHarvestingFunc (1 / 10) ρ ∧
      IsWeakEigenpairKPPH erratum4Domain 1 μ (-850) erratum4EigW1p ∧
      ‖TauCeti.W1p.value erratum4EigW1p‖ = 1 ∧
      IsWeakStationaryKPPH erratum4Domain 1 μ ν 0 ρ erratum4TargetW1p ∧
      IsSignificantOn erratum4Domain (1 / 10) 1 (TauCeti.W1p.value erratum4TargetW1p) ∧
      (70 : ℝ) ≤ thresholdDelta1 (-850) 1 (17 / 2) ∧
      P = (WithLp.toLp 2 fun _ ↦ (100 : ℝ)) ∧
      B 0 0 0 = -(17 / 2 : ℝ) ∧
      M 0 0 = 1 := by
  intro μ ν ρ Λ eFun B P
  have hmeas : ∀ j : Fin 1, MeasurableSet (Λ j) := fun _ ↦ erratum4Domain.isOpen.measurableSet
  have hfin : ∀ j : Fin 1, volume (Λ j) ≠ ⊤ := fun _ ↦ by
    dsimp only [Λ]; rw [volume_erratum4Domain]; exact ENNReal.one_ne_top
  refine ⟨hmeas, hfin, ?_⟩
  intro φLp eLp M
  have he₁_ae := erratum4EigW1p_value_ae
  have hp₀_ae := erratum4TargetW1p_value_ae
  have he₁_ne : erratum4EigW1p ≠ 0 := by
    intro h0
    have h1 : TauCeti.W1p.value erratum4EigW1p = 0 := by
      rw [h0, ← TauCeti.W1p.valueL_apply, map_zero]
    have hzero : ∀ᵐ x ∂volume.restrict (erratum4Domain : Set _),
        (TauCeti.W1p.value erratum4EigW1p : _ → ℝ) x = 0 := by
      rw [h1]; exact Lp.coeFn_zero ℝ 2 _
    have hfalse : ∀ᵐ _ ∂volume.restrict (erratum4Domain : Set (EuclideanSpace ℝ (Fin 1))),
        False := by
      filter_upwards [he₁_ae, hzero] with _ ha hb; linarith
    have hvol0 : volume (erratum4Domain : Set (EuclideanSpace ℝ (Fin 1))) = 0 := by
      simpa [Measure.restrict_apply_univ] using ae_iff.mp hfalse
    rw [volume_erratum4Domain] at hvol0
    exact one_ne_zero hvol0
  have heig : IsWeakEigenpairKPPH erratum4Domain 1 μ (-850) erratum4EigW1p := by
    refine ⟨he₁_ne, fun v ↦ ?_⟩
    rw [erratum4EigW1p_gradient, inner_zero_left, mul_zero, zero_sub,
      TauCeti.W1p.inner_value_eq_setIntegral]
    have hmul : ∫ x in (erratum4Domain : Set _),
        850 * TauCeti.W1p.value erratum4EigW1p x * TauCeti.W1p.value v x =
        850 * ∫ x in (erratum4Domain : Set _),
          TauCeti.W1p.value erratum4EigW1p x * TauCeti.W1p.value v x := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    dsimp only [μ]; rw [hmul]; ring
  have he₁_norm : ‖TauCeti.W1p.value erratum4EigW1p‖ = 1 := by
    have hsq : ‖TauCeti.W1p.value erratum4EigW1p‖ ^ 2 = 1 := by
      have hint : (fun x ↦ (TauCeti.W1p.value erratum4EigW1p : _ → ℝ) x ^ 2)
          =ᵐ[volume.restrict (erratum4Domain : Set _)] fun _ ↦ (1 : ℝ) :=
        he₁_ae.mono fun _ hx ↦ by dsimp only; rw [hx, one_pow]
      rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq, integral_congr_ae hint,
        setIntegral_const_erratum4Domain 1]
    nlinarith [norm_nonneg (TauCeti.W1p.value erratum4EigW1p)]
  have hp₀_stat : IsWeakStationaryKPPH erratum4Domain 1 μ ν 0 ρ erratum4TargetW1p := by
    intro v
    rw [erratum4TargetW1p_gradient, inner_zero_left, mul_zero]
    symm
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hp₀_ae] with x hx
    rw [hx]; dsimp only [μ, ν]; norm_num
  have hp₀_sig : IsSignificantOn erratum4Domain (1 / 10) 1 (TauCeti.W1p.value erratum4TargetW1p) :=
    hp₀_ae.mono fun _ hx ↦ by rw [hx]; norm_num
  have hC_res : (70 : ℝ) ≤ thresholdDelta1 (-850) 1 (17 / 2) := by
    rw [thresholdDelta1_def]; norm_num
  have hP_eq : P = WithLp.toLp 2 fun _ ↦ (100 : ℝ) := by
    ext i; obtain rfl := Subsingleton.elim i 0
    dsimp only [P]
    have hint : (fun x ↦ (TauCeti.W1p.value erratum4TargetW1p : _ → ℝ) x *
          (TauCeti.W1p.value erratum4EigW1p : _ → ℝ) x)
        =ᵐ[volume.restrict (erratum4Domain : Set _)] fun _ ↦ (100 : ℝ) :=
      (hp₀_ae.and he₁_ae).mono fun _ ⟨h1, h2⟩ ↦ by dsimp only; rw [h1, h2]; norm_num
    rw [TauCeti.W1p.inner_value_eq_setIntegral, integral_congr_ae hint,
      setIntegral_const_erratum4Domain 100]
  have hB_eq : B 0 0 0 = -(17 / 2 : ℝ) := by
    have hpt : (fun x ↦ ν x * eFun 0 x * eFun 0 x * eFun 0 x) = fun _ ↦ (17 / 2 : ℝ) := by
      funext x; dsimp only [ν, eFun]; norm_num
    dsimp only [B]
    rw [galerkinCubicTensor_def, hpt, setIntegral_const_erratum4Domain]
  have hM_eq : M 0 0 = 1 := by
    dsimp only [M]
    rw [galerkinControlMatrix_apply, L2.inner_def]
    have hφ_ae := controlBasisLp_coeFn_ae erratum4Domain (Λ 0) (hmeas 0) (hfin 0)
    have hfun : (fun x ↦ ⟪(φLp 0 : _ → ℝ) x, (eLp 0 : _ → ℝ) x⟫_ℝ)
        =ᵐ[volume.restrict (erratum4Domain : Set _)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hφ_ae, he₁_ae, ae_restrict_mem erratum4Domain.isOpen.measurableSet] with
        x hφx hex hxΩ
      dsimp only [φLp, eLp] at hφx hex ⊢
      rw [hφx, hex, RCLike.inner_apply, conj_trivial, controlBasisFun_apply]
      have hvol_real : volume.real (Λ 0) = 1 := by
        dsimp only [Λ]; rw [Measure.real, volume_erratum4Domain, ENNReal.toReal_one]
      have hxΛ : x ∈ Λ 0 := hxΩ
      rw [hvol_real, Real.sqrt_one, inv_one, Set.indicator_of_mem hxΛ]; ring
    rw [integral_congr_ae hfun, setIntegral_const_erratum4Domain 1]
  exact ⟨isHarvestingFunc_sinHarvestFunc (by norm_num), heig, he₁_norm, hp₀_stat, hp₀_sig,
    hC_res, hP_eq, hB_eq, hM_eq⟩

private lemma e4_field_eq {lam : Fin 1 → ℝ} {B : Fin 1 → Fin 1 → Fin 1 → ℝ}
    {eFun : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ} {M : Matrix (Fin 1) (Fin 1) ℝ}
    (hlam : lam 0 = -850) (hB : B 0 0 0 = -(17 / 2 : ℝ))
    (heFun : ∀ x, eFun 0 x = 1) (hM : M 0 0 = 1) (ξ Γ : EuclideanSpace ℝ (Fin 1)) :
    galerkinField erratum4Domain lam B 100 (sinHarvestFunc (1 / 10)) eFun M ξ Γ =
      WithLp.toLp 2 fun _ ↦ e4Drift (ξ 0) + Γ 0 := by
  ext i; obtain rfl := Subsingleton.elim i 0
  have hint : (∫ x in (erratum4Domain : Set _),
      sinHarvestFunc (1 / 10) (ξ 0 * eFun 0 x) * eFun 0 x) = sinHarvestFunc (1 / 10) (ξ 0) := by
    have hpt : (fun x ↦ sinHarvestFunc (1 / 10) (ξ 0 * eFun 0 x) * eFun 0 x) =
        fun _ ↦ sinHarvestFunc (1 / 10) (ξ 0) := by
      funext x; rw [heFun x, mul_one, mul_one]
    rw [hpt, setIntegral_const_erratum4Domain]
  rw [galerkinField_apply]
  simp only [Fin.sum_univ_one, hlam, hB, hM, one_mul, hint]
  dsimp only [e4Drift]; ring

private lemma e4_costate_eq {lam : Fin 1 → ℝ} {B : Fin 1 → Fin 1 → Fin 1 → ℝ}
    {eFun : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ} {P : EuclideanSpace ℝ (Fin 1)}
    (hlam : lam 0 = -850) (hB : B 0 0 0 = -(17 / 2 : ℝ))
    (heFun : ∀ x, eFun 0 x = 1) (hP : P = WithLp.toLp 2 fun _ ↦ (100 : ℝ))
    (ξ z : EuclideanSpace ℝ (Fin 1)) :
    galerkinCostateField erratum4Domain lam B 100 (sinHarvestFunc (1 / 10)) eFun P ξ z =
      WithLp.toLp 2 fun _ ↦ -(ξ 0 - 100) - z 0 * e4DriftDeriv (ξ 0) := by
  ext i; obtain rfl := Subsingleton.elim i 0
  have hint : (∫ x in (erratum4Domain : Set _),
      deriv (sinHarvestFunc (1 / 10)) (ξ 0 * eFun 0 x) * eFun 0 x * eFun 0 x) =
      deriv (sinHarvestFunc (1 / 10)) (ξ 0) := by
    have hpt : (fun x ↦ deriv (sinHarvestFunc (1 / 10)) (ξ 0 * eFun 0 x) * eFun 0 x * eFun 0 x) =
        fun _ ↦ deriv (sinHarvestFunc (1 / 10)) (ξ 0) := by
      funext x; rw [heFun x, mul_one, mul_one, mul_one]
    rw [hpt, setIntegral_const_erratum4Domain]
  rw [galerkinCostateField_apply, hP]
  simp only [Fin.sum_univ_one, ↓reduceIte, hlam, hB, hint]
  dsimp only [e4DriftDeriv]; ring

private lemma e4_star_z_deriv {lam : Fin 1 → ℝ} {B : Fin 1 → Fin 1 → Fin 1 → ℝ}
    {eFun : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ} {P : EuclideanSpace ℝ (Fin 1)}
    {ΓStar_bcf : BoundedContinuousFunction e4TimeIcc ℝ}
    (hlam : lam 0 = -850) (hB : B 0 0 0 = -(17 / 2 : ℝ))
    (heFun : ∀ x, eFun 0 x = 1) (hP : P = WithLp.toLp 2 fun _ ↦ (100 : ℝ))
    (hΓStar_mem : ΓStar_bcf ∈ e4CtrlSet)
    {ξ_star z_star : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hξs_val : ∀ t ∈ Icc (0 : ℝ) 2, ξ_star t 0 = e4StateSol ΓStar_bcf t)
    (hzs_def : ∀ s, z_star s =
      e4LiftCLM (-(e4RevCostateSol ΓStar_bcf (Set.projIcc 0 2 (by norm_num) (2 - s))))) :
    ∀ t ∈ Ioo (0 : ℝ) 2, HasDerivAt z_star
      (galerkinCostateField erratum4Domain lam B 100 (sinHarvestFunc (1 / 10)) eFun P
        (ξ_star t) (z_star t)) t := by
  intro t ht
  have hcostate := e4_costate_eq hlam hB heFun hP
  obtain ⟨hξc, _, hξin, _⟩ := e4StateSol_props hΓStar_mem
  obtain ⟨huc, _, _, husol⟩ := e4RevCostateSol_props hΓStar_mem
  have ht02 : t ∈ Icc (0 : ℝ) 2 := Ioo_subset_Icc_self ht
  have hs₀ : 2 - t ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hξr_cont : ContinuousOn (fun q ↦ e4StateSol ΓStar_bcf (2 - q)) (Icc 0 2) :=
    hξc.comp (continuous_const.sub continuous_id).continuousOn
      fun q hq ↦ ⟨by linarith [hq.2], by linarith [hq.1]⟩
  have hcd := e4DriftDeriv_rev_continuousOn hξr_cont hξin
  have hg_cont : ContinuousOn (fun q ↦
      (100 - e4StateSol ΓStar_bcf (2 - q)) +
        e4DriftDeriv (e4StateSol ΓStar_bcf (2 - q)) * e4RevCostateSol ΓStar_bcf q) (Icc 0 2) :=
    (continuousOn_const.sub hξr_cont).add (hcd.mul huc)
  have hftc := intervalIntegral.integral_hasDerivAt_right
    ((hg_cont.mono (Icc_subset_Icc_right hs₀.2.le)).intervalIntegrable_of_Icc hs₀.1.le)
    ((hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo (2 - t) hs₀)
    (hg_cont.continuousAt (Icc_mem_nhds hs₀.1 hs₀.2))
  have hu_deriv := hftc.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Icc_mem_nhds hs₀.1 hs₀.2) fun q hq ↦ husol q hq)
  have hsub_deriv : HasDerivAt (fun s : ℝ ↦ 2 - s) (-1 : ℝ) t :=
    ((hasDerivAt_id t).const_sub (2 : ℝ)).congr_deriv (by ring)
  have hcomp := (hu_deriv.comp t hsub_deriv).neg
  have hev : (fun s ↦ -(e4RevCostateSol ΓStar_bcf (Set.projIcc 0 2 (by norm_num) (2 - s))))
      =ᶠ[𝓝 t] fun s ↦ -(e4RevCostateSol ΓStar_bcf (2 - s)) :=
    Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun s hs ↦ by
      dsimp only; rw [coe_projIcc_of_mem (by norm_num) ⟨by linarith [hs.2], by linarith [hs.1]⟩]
  have hder := (hcomp.congr_of_eventuallyEq hev).congr_deriv (by rw [sub_sub_cancel])
  have hlift := (e4LiftCLM.hasFDerivAt.comp_hasDerivAt t hder).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ hzs_def s)
  refine hlift.congr_deriv ?_
  have hzs_val : z_star t 0 = -(e4RevCostateSol ΓStar_bcf (2 - t)) := by
    rw [hzs_def t, e4LiftCLM_apply,
      coe_projIcc_of_mem (by norm_num) ⟨by linarith [ht02.2], by linarith [ht02.1]⟩]
  rw [e4LiftCLM_apply, hcostate, hξs_val t ht02, hzs_val]
  ext i; ring

private lemma e4_star_bvp {lam : Fin 1 → ℝ} {B : Fin 1 → Fin 1 → Fin 1 → ℝ}
    {eFun : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ} {M : Matrix (Fin 1) (Fin 1) ℝ}
    {P : EuclideanSpace ℝ (Fin 1)}
    (hlam : lam 0 = -850) (hB : B 0 0 0 = -(17 / 2 : ℝ))
    (heFun : ∀ x, eFun 0 x = 1) (hM : M 0 0 = 1)
    (hP : P = WithLp.toLp 2 fun _ ↦ (100 : ℝ)) :
    let δ : ℝ := 100
    let κ : ℝ := 1
    let ρ : ℝ → ℝ := sinHarvestFunc (1 / 10)
    let C : Fin 1 → ℝ := fun _ ↦ 70
    let ξ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 20 : ℝ)
    ∃ (ξ_star z_star Γ_star : ℝ → EuclideanSpace ℝ (Fin 1)),
      Γ_star ∈ admissibleCoeffControls 0 2 C ∧
      ContinuousOn Γ_star (Icc 0 2) ∧
      (∀ t ∈ Icc (0 : ℝ) 2, Γ_star t ∈ controlBox C) ∧
      ContinuousOn ξ_star (Icc 0 2) ∧
      ξ_star 0 = ξ₀ ∧
      (∀ t ∈ Icc (0 : ℝ) 2,
        ξ_star t = ξ₀ + ∫ s in (0 : ℝ)..t, galerkinField erratum4Domain lam B δ ρ eFun M
          (ξ_star s) (Γ_star s)) ∧
      ContinuousOn z_star (Icc 0 2) ∧
      z_star 2 = 0 ∧
      (∀ t ∈ Ioo (0 : ℝ) 2,
        HasDerivAt ξ_star
          (galerkinField erratum4Domain lam B δ ρ eFun M (ξ_star t) (Γ_star t)) t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 2,
        HasDerivAt z_star
          (galerkinCostateField erratum4Domain lam B δ ρ eFun P (ξ_star t) (z_star t)) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 2,
        IsMinOn (fun Γ ↦ galerkinHamiltonian erratum4Domain lam B δ κ ρ eFun M P
          (ξ_star t) (z_star t) Γ) (controlBox C) (Γ_star t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 2,
        Γ_star t = galerkinControlLaw κ C
          (WithLp.toLp 2 (M *ᵥ WithLp.ofLp (z_star t)))) ∧
      (∀ t ∈ Ioo (0 : ℝ) 2,
        HasDerivAt ξ_star
          (galerkinField erratum4Domain lam B δ ρ eFun M (ξ_star t)
            (galerkinControlLaw κ C (WithLp.toLp 2 (M *ᵥ WithLp.ofLp (z_star t))))) t) ∧
      9985 ≤ galerkinCoordCost 0 2 κ P ξ_star Γ_star := by
  intro δ κ ρ C ξ₀
  have hfield := e4_field_eq hlam hB heFun hM
  obtain ⟨ΓStar_bcf, hΓStar_mem, hfix⟩ := exists_e4FixedPoint
  obtain ⟨hξc, hξ0, hξin, hξsol⟩ := e4StateSol_props hΓStar_mem
  obtain ⟨huc, hu0, huin, _⟩ := e4RevCostateSol_props hΓStar_mem
  let ξ_star : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ e4LiftCLM (e4StateSol ΓStar_bcf (Set.projIcc 0 2 (by norm_num) t))
  let z_star : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ e4LiftCLM (-(e4RevCostateSol ΓStar_bcf (Set.projIcc 0 2 (by norm_num) (2 - t))))
  let Γ_star : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ e4LiftCLM (e4Ext ΓStar_bcf t)
  have hξs_cont : ContinuousOn ξ_star (Icc 0 2) :=
    (e4LiftCLM.continuous.comp (hξc.comp_continuous (continuous_coe_projIcc (by norm_num))
      (coe_projIcc_mem_Icc (by norm_num)))).continuousOn
  have hzs_cont : ContinuousOn z_star (Icc 0 2) :=
    (e4LiftCLM.continuous.comp ((huc.comp_continuous (continuous_coe_projIcc (by norm_num))
      (coe_projIcc_mem_Icc (by norm_num))).comp
        (continuous_const.sub continuous_id)).neg).continuousOn
  have hΓs_cont : ContinuousOn Γ_star (Icc 0 2) :=
    (e4LiftCLM.continuous.comp (continuous_e4Ext ΓStar_bcf)).continuousOn
  have hξs_val : ∀ t ∈ Icc (0 : ℝ) 2, ξ_star t 0 = e4StateSol ΓStar_bcf t := fun t ht ↦ by
    dsimp only [ξ_star]; rw [e4LiftCLM_apply, coe_projIcc_of_mem (by norm_num) ht]
  have hzs_val : ∀ t ∈ Icc (0 : ℝ) 2, z_star t 0 = -(e4RevCostateSol ΓStar_bcf (2 - t)) :=
    fun t ht ↦ by
      dsimp only [z_star]; rw [e4LiftCLM_apply, coe_projIcc_of_mem (by norm_num)
        (⟨by linarith [ht.2], by linarith [ht.1]⟩ : 2 - t ∈ Icc (0 : ℝ) 2)]
  have hΓs_val : ∀ t ∈ Icc (0 : ℝ) 2, Γ_star t 0 = e4Ext ΓStar_bcf t := fun t _ ↦ by
    dsimp only [Γ_star]; rw [e4LiftCLM_apply]
  have hΓs_box : ∀ t ∈ Icc (0 : ℝ) 2, Γ_star t ∈ controlBox C := fun t ht j ↦ by
    obtain rfl := Subsingleton.elim j 0
    rw [hΓs_val t ht, e4Ext_eq ht]
    exact ⟨(hΓStar_mem _).1, (hΓStar_mem _).2.trans (by dsimp only [C]; norm_num)⟩
  have hΓs_adm : Γ_star ∈ admissibleCoeffControls 0 2 C :=
    ⟨memLp_two_iff_integrable_sq_norm (hΓs_cont.aestronglyMeasurable measurableSet_Icc) |>.mpr
        (hΓs_cont.norm.pow 2).integrableOn_Icc,
      (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hΓs_box)⟩
  have hξs_init : ξ_star 0 = ξ₀ := by
    ext i; obtain rfl := Subsingleton.elim i 0
    rw [hξs_val 0 (by norm_num), hξ0]
  have hzs_term : z_star 2 = 0 := by
    ext i; obtain rfl := Subsingleton.elim i 0
    rw [hzs_val 2 (by norm_num), sub_self, hu0, neg_zero, PiLp.zero_apply]
  have hξs_int : ∀ t ∈ Icc (0 : ℝ) 2, ξ_star t = ξ₀ +
      ∫ s in (0 : ℝ)..t, galerkinField erratum4Domain lam B δ ρ eFun M (ξ_star s) (Γ_star s) := by
    intro t ht
    have hsc_int : IntervalIntegrable
        (fun s ↦ e4Drift (e4StateSol ΓStar_bcf s) + e4Ext ΓStar_bcf s) volume 0 t :=
      (((contDiff_e4Drift.continuous.comp_continuousOn hξc).add
        (continuous_e4Ext ΓStar_bcf).continuousOn).mono
        (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hcomm := e4LiftCLM.intervalIntegral_comp_comm hsc_int
    have hsol_sc : ξ_star t = e4LiftCLM (1 / 20 +
        ∫ s in (0 : ℝ)..t, (e4Drift (e4StateSol ΓStar_bcf s) + e4Ext ΓStar_bcf s)) := by
      dsimp only [ξ_star]
      rw [coe_projIcc_of_mem (by norm_num) ht, hξsol t ht]
    have hcomm_Icc : ∀ s ∈ uIcc 0 t,
        e4LiftCLM (e4Drift (e4StateSol ΓStar_bcf s) + e4Ext ΓStar_bcf s) =
          galerkinField erratum4Domain lam B δ ρ eFun M (ξ_star s) (Γ_star s) := fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      have hs02 : s ∈ Icc (0 : ℝ) 2 := ⟨hs.1, hs.2.trans ht.2⟩
      rw [e4LiftCLM_apply, hfield, hξs_val s hs02, hΓs_val s hs02]
    rw [hsol_sc, map_add, e4LiftCLM_apply,
      show (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 20 : ℝ)) = ξ₀ from rfl,
      ← hcomm, intervalIntegral.integral_congr hcomm_Icc]
  have hξs_deriv : ∀ t ∈ Ioo (0 : ℝ) 2, HasDerivAt ξ_star
      (galerkinField erratum4Domain lam B δ ρ eFun M (ξ_star t) (Γ_star t)) t := by
    intro t ht
    have ht02 : t ∈ Icc (0 : ℝ) 2 := Ioo_subset_Icc_self ht
    have hg_cont : ContinuousOn
        (fun s ↦ e4Drift (e4StateSol ΓStar_bcf s) + e4Ext ΓStar_bcf s) (Icc 0 2) :=
      (contDiff_e4Drift.continuous.comp_continuousOn hξc).add
        (continuous_e4Ext ΓStar_bcf).continuousOn
    have hftc := (intervalIntegral.integral_hasDerivAt_right
      ((hg_cont.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      ((hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hg_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))).const_add (1 / 20 : ℝ)
    have hcongr : (fun r ↦ e4StateSol ΓStar_bcf (Set.projIcc 0 2 (by norm_num) r)) =ᶠ[𝓝 t]
        fun r ↦
          1 / 20 + ∫ s in (0 : ℝ)..r, (e4Drift (e4StateSol ΓStar_bcf s) + e4Ext ΓStar_bcf s) :=
      Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun r hr ↦ by
        dsimp only; rw [coe_projIcc_of_mem (by norm_num) hr, hξsol r hr]
    have hder := hftc.congr_of_eventuallyEq hcongr
    refine (e4LiftCLM.hasFDerivAt.comp_hasDerivAt t hder).congr_deriv ?_
    rw [e4LiftCLM_apply, hfield, hξs_val t ht02, hΓs_val t ht02]
  have hzs_deriv : ∀ t ∈ Ioo (0 : ℝ) 2, HasDerivAt z_star
      (galerkinCostateField erratum4Domain lam B δ ρ eFun P (ξ_star t) (z_star t)) t :=
    e4_star_z_deriv hlam hB heFun hP hΓStar_mem hξs_val (fun _ ↦ rfl)
  have hlaw : ∀ t ∈ Icc (0 : ℝ) 2, Γ_star t =
      galerkinControlLaw κ C (WithLp.toLp 2 (M *ᵥ WithLp.ofLp (z_star t))) := by
    intro t ht
    ext j; obtain rfl := Subsingleton.elim j 0
    have hw_neg : -(WithLp.toLp 2 (M *ᵥ WithLp.ofLp (z_star t)) 0) = Γ_star t 0 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hM, one_mul, hzs_val t ht, neg_neg,
        hΓs_val t ht, hfix t ht]
    have hmem := huin (2 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h0 : 0 ≤ -(WithLp.toLp 2 (M *ᵥ WithLp.ofLp (z_star t)) 0) := by
      rw [hw_neg, hΓs_val t ht, hfix t ht]; exact hmem.1
    have hC1 : -(WithLp.toLp 2 (M *ᵥ WithLp.ofLp (z_star t)) 0) ≤ κ * C 0 := by
      rw [hw_neg, hΓs_val t ht, hfix t ht]; dsimp only [κ, C]; linarith [hmem.2]
    simp only [galerkinControlLaw_apply, not_lt.mpr h0, ↓reduceIte, hC1]
    have hw_pos : (M *ᵥ WithLp.ofLp (z_star t)) 0 = -(Γ_star t 0) := by
      have : (WithLp.toLp 2 (M *ᵥ WithLp.ofLp (z_star t))) 0 =
          (M *ᵥ WithLp.ofLp (z_star t)) 0 := rfl
      linarith [hw_neg, this]
    rw [hw_pos]; dsimp only [κ]; ring
  have hmin : ∀ t ∈ Icc (0 : ℝ) 2,
      IsMinOn (fun Γ ↦ galerkinHamiltonian erratum4Domain lam B δ κ ρ eFun M P
        (ξ_star t) (z_star t) Γ) (controlBox C) (Γ_star t) := fun t ht ↦
    (isMinOn_galerkinHamiltonian_iff_controlLaw erratum4Domain lam B δ zero_lt_one ρ eFun M P
      (ξ_star t) (z_star t) (fun _ ↦ by dsimp only [C]; norm_num) (hΓs_box t ht)).mpr fun j ↦
      congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v j) (hlaw t ht)
  have hξs_bvp : ∀ t ∈ Ioo (0 : ℝ) 2, HasDerivAt ξ_star
      (galerkinField erratum4Domain lam B δ ρ eFun M (ξ_star t)
        (galerkinControlLaw κ C (WithLp.toLp 2 (M *ᵥ WithLp.ofLp (z_star t))))) t :=
    fun t ht ↦ by rw [← hlaw t (Ioo_subset_Icc_self ht)]; exact hξs_deriv t ht
  have hcost_star_ge : 9985 ≤ galerkinCoordCost 0 2 κ P ξ_star Γ_star := by
    rw [galerkinCoordCost_def]
    have h1 : 9985 ≤ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..2, ‖ξ_star t - P‖ ^ 2 := by
      have hi : IntervalIntegrable (fun t ↦ ‖ξ_star t - P‖ ^ 2) volume 0 2 :=
        ((hξs_cont.sub continuousOn_const).norm.pow 2).intervalIntegrable_of_Icc (by norm_num)
      have hmono : (∫ _ in (0 : ℝ)..2, (9985 : ℝ)) ≤ ∫ t in (0 : ℝ)..2, ‖ξ_star t - P‖ ^ 2 :=
        intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 2)
          intervalIntegrable_const hi fun t ht ↦ by
            have hmem := hξin t ht
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, PiLp.sub_apply, hP, hξs_val t ht,
              Real.norm_eq_abs, sq_abs]
            dsimp only
            have hsub : (3997 / 40 : ℝ) ≤ 100 - e4StateSol ΓStar_bcf t := by linarith [hmem.2]
            nlinarith
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      linarith
    have h2 : 0 ≤ (κ / 2 : ℝ) * ∫ t in (0 : ℝ)..2, ‖Γ_star t‖ ^ 2 :=
      mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
    linarith
  exact ⟨ξ_star, z_star, Γ_star, hΓs_adm, hΓs_cont, hΓs_box, hξs_cont, hξs_init, hξs_int,
    hzs_cont, hzs_term, hξs_deriv, hzs_deriv, hmin, hlaw, hξs_bvp, hcost_star_ge⟩

private lemma e4_alt_sol {lam : Fin 1 → ℝ} {B : Fin 1 → Fin 1 → Fin 1 → ℝ}
    {eFun : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ} {M : Matrix (Fin 1) (Fin 1) ℝ}
    {P : EuclideanSpace ℝ (Fin 1)}
    (hlam : lam 0 = -850) (hB : B 0 0 0 = -(17 / 2 : ℝ))
    (heFun : ∀ x, eFun 0 x = 1) (hM : M 0 0 = 1)
    (hP : P = WithLp.toLp 2 fun _ ↦ (100 : ℝ)) :
    let C : Fin 1 → ℝ := fun _ ↦ 70
    let ξ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 20 : ℝ)
    ∃ (ξ_alt Γ_alt : ℝ → EuclideanSpace ℝ (Fin 1)),
      Γ_alt ∈ admissibleCoeffControls 0 2 C ∧ ContinuousOn Γ_alt (Icc 0 2) ∧
      (∀ t ∈ Icc (0 : ℝ) 2, Γ_alt t ∈ controlBox C) ∧ ContinuousOn ξ_alt (Icc 0 2) ∧
      ξ_alt 0 = ξ₀ ∧
      (∀ t ∈ Icc (0 : ℝ) 2,
        ξ_alt t = ξ₀ + ∫ s in (0 : ℝ)..t, galerkinField erratum4Domain lam B 100
          (sinHarvestFunc (1 / 10)) eFun M (ξ_alt s) (Γ_alt s)) ∧
      (∀ t ∈ Ioo (0 : ℝ) 2,
        HasDerivAt ξ_alt
          (galerkinField erratum4Domain lam B 100
            (sinHarvestFunc (1 / 10)) eFun M (ξ_alt t) (Γ_alt t)) t) ∧
      galerkinCoordCost 0 2 1 P ξ_alt Γ_alt ≤ 6172 := by
  intro C ξ₀
  have hfield := e4_field_eq hlam hB heFun hM
  obtain ⟨hξac, hξa0, hξain, hξasol, hξa95⟩ := e4Alt_reach_95
  let ξ_alt : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ e4LiftCLM (e4AltScalar (Set.projIcc 0 2 (by norm_num) t))
  let Γ_alt : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 fun _ ↦ (70 : ℝ)
  have hξa_cont : ContinuousOn ξ_alt (Icc 0 2) :=
    (e4LiftCLM.continuous.comp (hξac.comp_continuous (continuous_coe_projIcc (by norm_num))
      (coe_projIcc_mem_Icc (by norm_num)))).continuousOn
  have hΓa_cont : ContinuousOn Γ_alt (Icc 0 2) := continuousOn_const
  have hΓa_box : ∀ t ∈ Icc (0 : ℝ) 2, Γ_alt t ∈ controlBox C := fun _ _ j ↦ by
    obtain rfl := Subsingleton.elim j 0; dsimp only [Γ_alt, C]; norm_num
  have hΓa_adm : Γ_alt ∈ admissibleCoeffControls 0 2 C :=
    ⟨memLp_two_iff_integrable_sq_norm (hΓa_cont.aestronglyMeasurable measurableSet_Icc) |>.mpr
        (hΓa_cont.norm.pow 2).integrableOn_Icc,
      (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hΓa_box)⟩
  have hξa_val : ∀ t ∈ Icc (0 : ℝ) 2, ξ_alt t 0 = e4AltScalar t := fun t ht ↦ by
    dsimp only [ξ_alt]; rw [e4LiftCLM_apply, coe_projIcc_of_mem (by norm_num) ht]
  have hξa_init : ξ_alt 0 = ξ₀ := by
    ext i; obtain rfl := Subsingleton.elim i 0; rw [hξa_val 0 (by norm_num), hξa0]
  have hξa_int : ∀ t ∈ Icc (0 : ℝ) 2, ξ_alt t = ξ₀ +
      ∫ s in (0 : ℝ)..t, galerkinField erratum4Domain lam B 100
        (sinHarvestFunc (1 / 10)) eFun M (ξ_alt s) (Γ_alt s) := by
    intro t ht
    have hsc_int : IntervalIntegrable (fun s ↦ e4Drift (e4AltScalar s) + 70) volume 0 t :=
      (((contDiff_e4Drift.continuous.comp_continuousOn hξac).add continuousOn_const).mono
        (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hcomm := e4LiftCLM.intervalIntegral_comp_comm hsc_int
    have hsol_sc : ξ_alt t =
        e4LiftCLM (1 / 20 + ∫ s in (0 : ℝ)..t, (e4Drift (e4AltScalar s) + 70)) := by
      dsimp only [ξ_alt]; rw [coe_projIcc_of_mem (by norm_num) ht, hξasol t ht]
    have hcomm_Icc : ∀ s ∈ uIcc 0 t,
        e4LiftCLM (e4Drift (e4AltScalar s) + 70) =
          galerkinField erratum4Domain lam B 100
            (sinHarvestFunc (1 / 10)) eFun M (ξ_alt s) (Γ_alt s) := fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      rw [e4LiftCLM_apply, hfield, hξa_val s ⟨hs.1, hs.2.trans ht.2⟩]
    rw [hsol_sc, map_add, e4LiftCLM_apply,
      show (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 20 : ℝ)) = ξ₀ from rfl,
      ← hcomm, intervalIntegral.integral_congr hcomm_Icc]
  have hξa_deriv : ∀ t ∈ Ioo (0 : ℝ) 2, HasDerivAt ξ_alt
      (galerkinField erratum4Domain lam B 100
        (sinHarvestFunc (1 / 10)) eFun M (ξ_alt t) (Γ_alt t)) t := by
    intro t ht
    have ht02 : t ∈ Icc (0 : ℝ) 2 := Ioo_subset_Icc_self ht
    have hg_cont : ContinuousOn (fun s ↦ e4Drift (e4AltScalar s) + 70) (Icc 0 2) :=
      (contDiff_e4Drift.continuous.comp_continuousOn hξac).add continuousOn_const
    have hftc := (intervalIntegral.integral_hasDerivAt_right
      ((hg_cont.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      ((hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hg_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))).const_add (1 / 20 : ℝ)
    have hcongr : (fun r ↦ e4AltScalar (Set.projIcc 0 2 (by norm_num) r)) =ᶠ[𝓝 t]
        fun r ↦ 1 / 20 + ∫ s in (0 : ℝ)..r, (e4Drift (e4AltScalar s) + 70) :=
      Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun r hr ↦ by
        dsimp only; rw [coe_projIcc_of_mem (by norm_num) hr, hξasol r hr]
    have hder := hftc.congr_of_eventuallyEq hcongr
    refine (e4LiftCLM.hasFDerivAt.comp_hasDerivAt t hder).congr_deriv ?_
    rw [e4LiftCLM_apply, hfield, hξa_val t ht02]
  have hcost_alt_le : galerkinCoordCost 0 2 1 P ξ_alt Γ_alt ≤ 6172 := by
    rw [galerkinCoordCost_def]
    have hi : IntervalIntegrable (fun t ↦ ‖ξ_alt t - P‖ ^ 2) volume 0 2 :=
      ((hξa_cont.sub continuousOn_const).norm.pow 2).intervalIntegrable_of_Icc (by norm_num)
    have hsplit : (∫ t in (0 : ℝ)..2, ‖ξ_alt t - P‖ ^ 2) =
        (∫ t in (0 : ℝ)..(1 / 4), ‖ξ_alt t - P‖ ^ 2) +
          ∫ t in (1 / 4 : ℝ)..2, ‖ξ_alt t - P‖ ^ 2 :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc ⟨by norm_num, by norm_num⟩))
        (hi.mono_set (uIcc_subset_uIcc ⟨by norm_num, by norm_num⟩ right_mem_uIcc))).symm
    have hi_lo : (∫ t in (0 : ℝ)..(1 / 4), ‖ξ_alt t - P‖ ^ 2) ≤ (1 / 4 : ℝ) * 10000 := by
      have hmono : (∫ t in (0 : ℝ)..(1 / 4), ‖ξ_alt t - P‖ ^ 2) ≤
          ∫ _ in (0 : ℝ)..(1 / 4), (10000 : ℝ) :=
        intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc ⟨by norm_num, by norm_num⟩))
          intervalIntegrable_const fun t ht ↦ by
            have hmem := hξain t ⟨ht.1, ht.2.trans (by norm_num)⟩
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, PiLp.sub_apply, hP,
              hξa_val t ⟨ht.1, ht.2.trans (by norm_num)⟩, Real.norm_eq_abs, sq_abs]
            dsimp only
            nlinarith [hmem.1, hmem.2]
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hmono
    have hi_hi : (∫ t in (1 / 4 : ℝ)..2, ‖ξ_alt t - P‖ ^ 2) ≤ (7 / 4 : ℝ) * 25 := by
      have hmono : (∫ t in (1 / 4 : ℝ)..2, ‖ξ_alt t - P‖ ^ 2) ≤
          ∫ _ in (1 / 4 : ℝ)..2, (25 : ℝ) :=
        intervalIntegral.integral_mono_on (by norm_num : (1 / 4 : ℝ) ≤ 2)
          (hi.mono_set (uIcc_subset_uIcc ⟨by norm_num, by norm_num⟩ right_mem_uIcc))
          intervalIntegrable_const fun t ht ↦ by
            have hmem := hξa95 t ht
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, PiLp.sub_apply, hP,
              hξa_val t ⟨by linarith [ht.1], ht.2⟩, Real.norm_eq_abs, sq_abs]
            dsimp only
            nlinarith [hmem.1, hmem.2]
      simpa only [intervalIntegral.integral_const, smul_eq_mul,
        show (2 : ℝ) - 1 / 4 = 7 / 4 by ring] using hmono
    have hctrl : ∫ t in (0 : ℝ)..2, ‖Γ_alt t‖ ^ 2 = 2 * 4900 := by
      have hpt : ∀ t, ‖Γ_alt t‖ ^ 2 = (4900 : ℝ) := fun t ↦ by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
        dsimp only [Γ_alt]; norm_num
      simp_rw [hpt, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    linarith
  exact ⟨ξ_alt, Γ_alt, hΓa_adm, hΓa_cont, hΓa_box, hξa_cont, hξa_init, hξa_int, hξa_deriv,
    hcost_alt_le⟩

/-- **Erratum 4 (`arXiv:2007.11785v1`, Section 3.2, Remark 3.1, lines 650–657):** refutes the claim
that every PMP extremal `(ξ*, z*, Γ*)` solving eq. (3.18) is the unique optimal
control of eq. (3.12). On `Ω = (0, 1) ⊂ ℝ¹` with `N = K = 1`, `μ ≡ 850`,
`ν ≡ 17/2`, `δ = 100`, `ρ = sinHarvestFunc (1/10)`, `e₀ ≡ 1` (`λ₀ = -850`, `B₀₀₀ = -17/2`,
`M = !![1]`), significant steady-state target `P = ![100]`, `ξ₀ = ![1/20]`, `κ = 1`,
`C = ![70]` (`≤ δ₁`), `τ = 0`, `T = 2`, there exist a continuous classical PMP extremal
`(ξ_star, z_star, Γ_star)` satisfying eq. (3.18), eq. (3.27), and
eq. (3.28) and an admissible constant control `Γ_alt ≡ ![70]` whose cost is
strictly lower
(`galerkinCoordCost 0 2 1 P ξ_alt Γ_alt < galerkinCoordCost 0 2 1 P ξ_star Γ_star`). -/
theorem erratum4_pmp_extremal_not_optimal :
    let μ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 850
    let ν : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 17 / 2
    let ρ : ℝ → ℝ := sinHarvestFunc (1 / 10)
    let Λ : Fin 1 → Set (EuclideanSpace ℝ (Fin 1)) :=
      fun _ ↦ (erratum4Domain : Set (EuclideanSpace ℝ (Fin 1)))
    let eFun : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 1
    let lam : Fin 1 → ℝ := fun _ ↦ -850
    let B : Fin 1 → Fin 1 → Fin 1 → ℝ := galerkinCubicTensor erratum4Domain ν eFun
    let δ : ℝ := 100
    let κ : ℝ := 1
    let C : Fin 1 → ℝ := fun _ ↦ 70
    let ξ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 20 : ℝ)
    let P : EuclideanSpace ℝ (Fin 1) :=
      WithLp.toLp 2 fun _ ↦
        ⟪TauCeti.W1p.value erratum4TargetW1p, TauCeti.W1p.value erratum4EigW1p⟫_ℝ
    ∃ (hmeas : ∀ j : Fin 1, MeasurableSet (Λ j))
      (hfin : ∀ j : Fin 1, volume (Λ j) ≠ ⊤),
      let φLp := fun j : Fin 1 ↦ controlBasisLp erratum4Domain (Λ j) (hmeas j) (hfin j)
      let eLp := fun _ : Fin 1 ↦ TauCeti.W1p.value erratum4EigW1p
      let M : Matrix (Fin 1) (Fin 1) ℝ := galerkinControlMatrix erratum4Domain φLp eLp
      IsHarvestingFunc (1 / 10) ρ ∧
      IsWeakEigenpairKPPH erratum4Domain 1 μ (-850) erratum4EigW1p ∧
      ‖TauCeti.W1p.value erratum4EigW1p‖ = 1 ∧
      IsWeakStationaryKPPH erratum4Domain 1 μ ν 0 ρ erratum4TargetW1p ∧
      IsSignificantOn erratum4Domain (1 / 10) 1 (TauCeti.W1p.value erratum4TargetW1p) ∧
      C 0 ≤ thresholdDelta1 (-850) 1 (17 / 2) ∧
      ∃ (ξ_star z_star : ℝ → EuclideanSpace ℝ (Fin 1))
        (Γ_star : ℝ → EuclideanSpace ℝ (Fin 1))
        (ξ_alt : ℝ → EuclideanSpace ℝ (Fin 1))
        (Γ_alt : ℝ → EuclideanSpace ℝ (Fin 1)),
        Γ_star ∈ admissibleCoeffControls 0 2 C ∧
        ContinuousOn Γ_star (Icc 0 2) ∧
        (∀ t ∈ Icc (0 : ℝ) 2, Γ_star t ∈ controlBox C) ∧
        ContinuousOn ξ_star (Icc 0 2) ∧
        ξ_star 0 = ξ₀ ∧
        (∀ t ∈ Icc (0 : ℝ) 2,
          ξ_star t = ξ₀ + ∫ s in (0 : ℝ)..t, galerkinField erratum4Domain lam B δ ρ eFun M
            (ξ_star s) (Γ_star s)) ∧
        ContinuousOn z_star (Icc 0 2) ∧
        z_star 2 = 0 ∧
        (∀ t ∈ Ioo (0 : ℝ) 2,
          HasDerivAt ξ_star
            (galerkinField erratum4Domain lam B δ ρ eFun M (ξ_star t) (Γ_star t)) t) ∧
        (∀ t ∈ Ioo (0 : ℝ) 2,
          HasDerivAt z_star
            (galerkinCostateField erratum4Domain lam B δ ρ eFun P (ξ_star t) (z_star t)) t) ∧
        (∀ t ∈ Icc (0 : ℝ) 2,
          IsMinOn (fun Γ ↦ galerkinHamiltonian erratum4Domain lam B δ κ ρ eFun M P
            (ξ_star t) (z_star t) Γ) (controlBox C) (Γ_star t)) ∧
        (∀ t ∈ Icc (0 : ℝ) 2,
          Γ_star t = galerkinControlLaw κ C
            (WithLp.toLp 2 (M *ᵥ WithLp.ofLp (z_star t)))) ∧
        (∀ t ∈ Ioo (0 : ℝ) 2,
          HasDerivAt ξ_star
            (galerkinField erratum4Domain lam B δ ρ eFun M (ξ_star t)
              (galerkinControlLaw κ C (WithLp.toLp 2 (M *ᵥ WithLp.ofLp (z_star t))))) t) ∧
        Γ_alt ∈ admissibleCoeffControls 0 2 C ∧
        ContinuousOn Γ_alt (Icc 0 2) ∧
        (∀ t ∈ Icc (0 : ℝ) 2, Γ_alt t ∈ controlBox C) ∧
        ContinuousOn ξ_alt (Icc 0 2) ∧
        ξ_alt 0 = ξ₀ ∧
        (∀ t ∈ Icc (0 : ℝ) 2,
          ξ_alt t = ξ₀ + ∫ s in (0 : ℝ)..t, galerkinField erratum4Domain lam B δ ρ eFun M
            (ξ_alt s) (Γ_alt s)) ∧
        (∀ t ∈ Ioo (0 : ℝ) 2,
          HasDerivAt ξ_alt
            (galerkinField erratum4Domain lam B δ ρ eFun M (ξ_alt t) (Γ_alt t)) t) ∧
        galerkinCoordCost 0 2 κ P ξ_alt Γ_alt <
          galerkinCoordCost 0 2 κ P ξ_star Γ_star := by
  intro μ ν ρ Λ eFun lam B δ κ C ξ₀ P
  obtain ⟨hmeas, hfin, hρ, heig, he₁_norm, hp₀_stat, hp₀_sig, hC_res, hP_eq, hB_eq, hM_eq⟩ :=
    e4_model_props
  obtain ⟨ξ_star, z_star, Γ_star, hΓs_adm, hΓs_cont, hΓs_box, hξs_cont, hξs_init, hξs_int,
    hzs_cont, hzs_term, hξs_deriv, hzs_deriv, hmin, hlaw, hξs_bvp, hcost_star_ge⟩ :=
    e4_star_bvp (lam := lam) (eFun := eFun) rfl hB_eq (fun _ ↦ rfl) hM_eq hP_eq
  obtain ⟨ξ_alt, Γ_alt, hΓa_adm, hΓa_cont, hΓa_box, hξa_cont, hξa_init, hξa_int, hξa_deriv,
    hcost_alt_le⟩ :=
    e4_alt_sol (lam := lam) (eFun := eFun) rfl hB_eq (fun _ ↦ rfl) hM_eq hP_eq
  exact ⟨hmeas, hfin, hρ, heig, he₁_norm, hp₀_stat, hp₀_sig, hC_res, ξ_star, z_star, Γ_star,
    ξ_alt, Γ_alt, hΓs_adm, hΓs_cont, hΓs_box, hξs_cont, hξs_init, hξs_int, hzs_cont, hzs_term,
    hξs_deriv, hzs_deriv, hmin, hlaw, hξs_bvp, hΓa_adm, hΓa_cont, hΓa_box, hξa_cont, hξa_init,
    hξa_int, hξa_deriv, by linarith⟩

end Erratum4

end Papers.arxiv_2007_11785
