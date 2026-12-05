module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Rocha, "Lp-improving properties of
   certain singular measures on the Heisenberg group", arXiv:2001.06936v2,
   https://arxiv.org/abs/2001.06936v2. Original paper copyright (c) 2020 Pablo Rocha, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.SimpleFunc.Basic

/-!
# Gaussian-Damped Hadamard Three-Lines Theorem and Stein Complex Interpolation

Self-contained Stein complex interpolation for analytic families of linear operators on simple
functions via the Gaussian-damped Hadamard three-lines theorem, supporting Section 3 of
Pablo Rocha, *"$L^p$-improving properties of certain singular measures on the Heisenberg group"*
(`arXiv:2001.06936v2`).

## Main declarations

- `Papers.arxiv_2001_06936.steinDampFactor`,
  `Papers.arxiv_2001_06936.steinDampFactor_def`,
  `Papers.arxiv_2001_06936.steinDampFactor_pos`,
  `Papers.arxiv_2001_06936.steinDampFactor_nonneg`.
- `Papers.arxiv_2001_06936.steinInterpolation_eLpNorm_le`.
-/

public section

open MeasureTheory Filter Complex TauCeti
open Complex.HadamardThreeLines (verticalStrip verticalClosedStrip)
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2001_06936

section DampedHadamard

/-- The Gaussian damping factor `exp (x ^ 2 + c ^ 2 / 4)` arising when multiplying a function of
exponential vertical growth `exp (c * |t|)` on a vertical strip by `exp ((z - θ) ^ 2)`. -/
noncomputable def steinDampFactor (x c : ℝ) : ℝ := Real.exp (x ^ 2 + c ^ 2 / 4)

/-- Definitional expansion of `steinDampFactor`. -/
theorem steinDampFactor_def (x c : ℝ) :
    steinDampFactor x c = Real.exp (x ^ 2 + c ^ 2 / 4) := by
  rfl

@[simp]
theorem steinDampFactor_zero_zero : steinDampFactor 0 0 = 1 := by
  simp [steinDampFactor_def]

@[simp]
theorem steinDampFactor_neg_left (x c : ℝ) : steinDampFactor (-x) c = steinDampFactor x c := by
  simp [steinDampFactor_def]

@[simp]
theorem steinDampFactor_neg_right (x c : ℝ) : steinDampFactor x (-c) = steinDampFactor x c := by
  simp [steinDampFactor_def]

/-- `steinDampFactor x c` is strictly positive for all `x, c ∈ ℝ`. -/
theorem steinDampFactor_pos (x c : ℝ) : 0 < steinDampFactor x c :=
  Real.exp_pos _

/-- `steinDampFactor x c` is nonnegative for all `x, c ∈ ℝ`. -/
theorem steinDampFactor_nonneg (x c : ℝ) : 0 ≤ steinDampFactor x c :=
  (steinDampFactor_pos x c).le

/-- Elementary completing-the-square inequality `c * |t| - δ * t ^ 2 ≤ c ^ 2 / (4 * δ)` for
`δ > 0`. -/
private theorem linear_sub_quad_le {δ : ℝ} (hδ : 0 < δ) (c t : ℝ) :
    c * |t| - δ * t ^ 2 ≤ c ^ 2 / (4 * δ) := by
  rw [le_div_iff₀ (by positivity)]
  have hsq : 0 ≤ (2 * δ * |t| - c) ^ 2 := sq_nonneg _
  have htsq : |t| ^ 2 = t ^ 2 := sq_abs t
  have hexp : (2 * δ * |t| - c) ^ 2 = 4 * δ ^ 2 * |t| ^ 2 - 4 * δ * c * |t| + c ^ 2 := by ring
  rw [htsq] at hexp
  nlinarith


/-- Closure of the open unit vertical strip is the closed unit vertical strip. -/
private theorem closure_verticalStrip_zero_one :
    closure (verticalStrip 0 1) = verticalClosedStrip 0 1 := by
  rw [verticalStrip, verticalClosedStrip, Complex.closure_preimage_re, closure_Ioo zero_ne_one]

/-- Real part of `δ * (z - θ) ^ 2` for real `δ, θ`. -/
private theorem re_mul_sub_sq (δ θ : ℝ) (z : ℂ) :
    ((δ : ℂ) * (z - (θ : ℂ)) ^ 2).re = δ * ((z.re - θ) ^ 2 - z.im ^ 2) := by
  simp only [sq, mul_re, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero, zero_mul, mul_im]

/-- **Gaussian-damped Hadamard three-lines theorem (scaled parameter `δ > 0`).** -/
private theorem norm_le_interp_of_expBoundary_scaled {Φ : ℂ → ℂ} {θ B₀ B₁ c₀ c₁ δ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hδ : 0 < δ)
    (hcont : ContinuousOn Φ (verticalClosedStrip 0 1))
    (hdiff : DifferentiableOn ℂ Φ (verticalStrip 0 1))
    (hgrow : ∃ C a : ℝ, 0 ≤ C ∧ 0 ≤ a ∧
      ∀ z ∈ verticalClosedStrip 0 1, ‖Φ z‖ ≤ C * Real.exp (a * |z.im|))
    (hb₀ : ∀ t : ℝ, ‖Φ (Complex.I * t)‖ ≤ B₀ * Real.exp (c₀ * |t|))
    (hb₁ : ∀ t : ℝ, ‖Φ (1 + Complex.I * t)‖ ≤ B₁ * Real.exp (c₁ * |t|)) :
    ‖Φ θ‖ ≤ (B₀ * Real.exp (δ * θ ^ 2 + c₀ ^ 2 / (4 * δ))) ^ (1 - θ) *
      (B₁ * Real.exp (δ * (1 - θ) ^ 2 + c₁ ^ 2 / (4 * δ))) ^ θ := by
  let g : ℂ → ℂ := fun z ↦ Complex.exp ((δ : ℂ) * (z - (θ : ℂ)) ^ 2)
  let Ψ : ℂ → ℂ := fun z ↦ Φ z * g z
  have hg_diff : Differentiable ℂ g :=
    Complex.differentiable_exp.comp (((differentiable_id.sub_const _).pow 2).const_mul _)
  have hΨ_dc : DiffContOnCl ℂ Ψ (verticalStrip 0 1) := by
    refine ⟨hdiff.mul hg_diff.differentiableOn, ?_⟩
    rw [closure_verticalStrip_zero_one]
    exact hcont.mul hg_diff.continuous.continuousOn
  have hnorm_g : ∀ z : ℂ, ‖g z‖ = Real.exp (δ * ((z.re - θ) ^ 2 - z.im ^ 2)) := fun z ↦ by
    rw [Complex.norm_exp, re_mul_sub_sq]
  have hΨ_bdd : BddAbove ((norm ∘ Ψ) '' verticalClosedStrip 0 1) := by
    obtain ⟨C, a, hC, _, hCa⟩ := hgrow
    refine ⟨C * Real.exp (δ + a ^ 2 / (4 * δ)), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simp only [Function.comp_apply, Ψ, norm_mul, hnorm_g]
    have hre_sq : (z.re - θ) ^ 2 ≤ 1 := by
      have h1 : -1 ≤ z.re - θ := by linarith [hz.1, hθ.2]
      have h2 : z.re - θ ≤ 1 := by linarith [hz.2, hθ.1]
      nlinarith
    calc ‖Φ z‖ * Real.exp (δ * ((z.re - θ) ^ 2 - z.im ^ 2))
        ≤ (C * Real.exp (a * |z.im|)) * Real.exp (δ * ((z.re - θ) ^ 2 - z.im ^ 2)) :=
          mul_le_mul_of_nonneg_right (hCa z hz) (Real.exp_pos _).le
      _ = C * Real.exp (a * |z.im| + δ * ((z.re - θ) ^ 2 - z.im ^ 2)) := by
          rw [mul_assoc, ← Real.exp_add]
      _ ≤ C * Real.exp (δ + a ^ 2 / (4 * δ)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
          have hsq := linear_sub_quad_le hδ a z.im
          nlinarith
  have hΨ_b₀ : ∀ z ∈ re ⁻¹' {(0 : ℝ)},
      ‖Ψ z‖ ≤ B₀ * Real.exp (δ * θ ^ 2 + c₀ ^ 2 / (4 * δ)) := by
    intro z hz
    have hre : z.re = 0 := hz
    have hz_eq : z = Complex.I * (z.im : ℂ) := by apply Complex.ext <;> simp [hre]
    have hΦz : ‖Φ z‖ ≤ B₀ * Real.exp (c₀ * |z.im|) := by
      conv_lhs => rw [hz_eq]
      exact hb₀ z.im
    simp only [Ψ, norm_mul, hnorm_g, hre, zero_sub, neg_sq]
    calc ‖Φ z‖ * Real.exp (δ * (θ ^ 2 - z.im ^ 2))
        ≤ (B₀ * Real.exp (c₀ * |z.im|)) * Real.exp (δ * (θ ^ 2 - z.im ^ 2)) :=
          mul_le_mul_of_nonneg_right hΦz (Real.exp_pos _).le
      _ = B₀ * Real.exp (c₀ * |z.im| + δ * (θ ^ 2 - z.im ^ 2)) := by
          rw [mul_assoc, ← Real.exp_add]
      _ ≤ B₀ * Real.exp (δ * θ ^ 2 + c₀ ^ 2 / (4 * δ)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB₀
          have hsq := linear_sub_quad_le hδ c₀ z.im
          linarith
  have hΨ_b₁ : ∀ z ∈ re ⁻¹' {(1 : ℝ)},
      ‖Ψ z‖ ≤ B₁ * Real.exp (δ * (1 - θ) ^ 2 + c₁ ^ 2 / (4 * δ)) := by
    intro z hz
    have hre : z.re = 1 := hz
    have hz_eq : z = 1 + Complex.I * (z.im : ℂ) := by apply Complex.ext <;> simp [hre]
    have hΦz : ‖Φ z‖ ≤ B₁ * Real.exp (c₁ * |z.im|) := by
      conv_lhs => rw [hz_eq]
      exact hb₁ z.im
    simp only [Ψ, norm_mul, hnorm_g, hre]
    calc ‖Φ z‖ * Real.exp (δ * ((1 - θ) ^ 2 - z.im ^ 2))
        ≤ (B₁ * Real.exp (c₁ * |z.im|)) * Real.exp (δ * ((1 - θ) ^ 2 - z.im ^ 2)) :=
          mul_le_mul_of_nonneg_right hΦz (Real.exp_pos _).le
      _ = B₁ * Real.exp (c₁ * |z.im| + δ * ((1 - θ) ^ 2 - z.im ^ 2)) := by
          rw [mul_assoc, ← Real.exp_add]
      _ ≤ B₁ * Real.exp (δ * (1 - θ) ^ 2 + c₁ ^ 2 / (4 * δ)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB₁
          have hsq := linear_sub_quad_le hδ c₁ z.im
          linarith
  have key := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f := Ψ) (z := (θ : ℂ)) zero_lt_one (by simp [verticalClosedStrip, hθ.1, hθ.2])
    hΨ_dc hΨ_bdd hΨ_b₀ hΨ_b₁
  simpa [Ψ, g] using key


/-- **Sharp Hadamard three-lines theorem under exponential strip growth (constant boundary).**
If `Φ : ℂ → ℂ` has exponential vertical growth on `0 ≤ Re z ≤ 1` and constant boundary bounds
`‖Φ (i t)‖ ≤ B₀` and `‖Φ (1 + i t)‖ ≤ B₁`, then sending the Gaussian damping parameter `δ → 0⁺`
recovers the exact undamped bound `‖Φ θ‖ ≤ B₀ ^ (1 - θ) * B₁ ^ θ`. -/
theorem norm_le_interp_of_constBoundary {Φ : ℂ → ℂ} {θ B₀ B₁ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hcont : ContinuousOn Φ (verticalClosedStrip 0 1))
    (hdiff : DifferentiableOn ℂ Φ (verticalStrip 0 1))
    (hgrow : ∃ C a : ℝ, 0 ≤ C ∧ 0 ≤ a ∧
      ∀ z ∈ verticalClosedStrip 0 1, ‖Φ z‖ ≤ C * Real.exp (a * |z.im|))
    (hb₀ : ∀ t : ℝ, ‖Φ (Complex.I * t)‖ ≤ B₀)
    (hb₁ : ∀ t : ℝ, ‖Φ (1 + Complex.I * t)‖ ≤ B₁) :
    ‖Φ θ‖ ≤ B₀ ^ (1 - θ) * B₁ ^ θ := by
  have hbound : ∀ δ : ℝ, 0 < δ →
      ‖Φ θ‖ ≤ B₀ ^ (1 - θ) * B₁ ^ θ *
        Real.exp (δ * ((1 - θ) * θ ^ 2 + θ * (1 - θ) ^ 2)) := by
    intro δ hδ
    have h := norm_le_interp_of_expBoundary_scaled hθ hB₀ hB₁ hδ hcont hdiff hgrow
      (c₀ := 0) (c₁ := 0) (fun t ↦ by simpa using hb₀ t) (fun t ↦ by simpa using hb₁ t)
    simp only [sq, mul_zero, zero_div, add_zero] at h
    have h0 : (B₀ * Real.exp (δ * (θ * θ))) ^ (1 - θ) =
        B₀ ^ (1 - θ) * Real.exp (δ * (θ * θ) * (1 - θ)) := by
      rw [Real.mul_rpow hB₀ (Real.exp_pos _).le, ← Real.exp_mul]
    have h1 : (B₁ * Real.exp (δ * ((1 - θ) * (1 - θ)))) ^ θ =
        B₁ ^ θ * Real.exp (δ * ((1 - θ) * (1 - θ)) * θ) := by
      rw [Real.mul_rpow hB₁ (Real.exp_pos _).le, ← Real.exp_mul]
    rw [h0, h1] at h
    refine h.trans_eq ?_
    have hexp : Real.exp (δ * (θ * θ) * (1 - θ)) * Real.exp (δ * ((1 - θ) * (1 - θ)) * θ) =
        Real.exp (δ * ((1 - θ) * θ ^ 2 + θ * (1 - θ) ^ 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc B₀ ^ (1 - θ) * Real.exp (δ * (θ * θ) * (1 - θ)) *
            (B₁ ^ θ * Real.exp (δ * ((1 - θ) * (1 - θ)) * θ))
        = B₀ ^ (1 - θ) * B₁ ^ θ *
            (Real.exp (δ * (θ * θ) * (1 - θ)) * Real.exp (δ * ((1 - θ) * (1 - θ)) * θ)) := by
          ring
      _ = B₀ ^ (1 - θ) * B₁ ^ θ * Real.exp (δ * ((1 - θ) * θ ^ 2 + θ * (1 - θ) ^ 2)) := by
          rw [hexp]
  have htend : Tendsto (fun δ : ℝ ↦ B₀ ^ (1 - θ) * B₁ ^ θ *
      Real.exp (δ * ((1 - θ) * θ ^ 2 + θ * (1 - θ) ^ 2))) (𝓝[>] 0)
      (𝓝 (B₀ ^ (1 - θ) * B₁ ^ θ * Real.exp (0 * ((1 - θ) * θ ^ 2 + θ * (1 - θ) ^ 2)))) := by
    have hcont' : Continuous (fun δ : ℝ ↦ B₀ ^ (1 - θ) * B₁ ^ θ *
        Real.exp (δ * ((1 - θ) * θ ^ 2 + θ * (1 - θ) ^ 2))) := by fun_prop
    exact hcont'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [zero_mul, Real.exp_zero, mul_one] at htend
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun δ hδ ↦ hbound δ hδ)

end DampedHadamard

/-! ### 2. Stein's Complex Interpolation Theorem for Simple Functions -/

namespace SteinInterpolation

variable {α β γ : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {mγ : MeasurableSpace γ} {μ : Measure α} {ν : Measure β} {ρ : Measure γ}

/-- `powSign w c = (c / |c|) * |c| ^ w`, with `powSign w 0 = 0`. -/
private noncomputable def powSign (w c : ℂ) : ℂ :=
  c / (‖c‖ : ℂ) * Complex.exp (w * (Real.log ‖c‖ : ℂ))

private theorem powSign_one (c : ℂ) : powSign 1 c = c := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [powSign]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    rw [powSign, one_mul, ← ofReal_exp, Real.exp_log hpos,
      div_mul_cancel₀ _ (ofReal_ne_zero.2 hpos.ne')]

private theorem powSign_zero_right (w : ℂ) : powSign w 0 = 0 := by simp [powSign]

private theorem norm_powSign_le (w c : ℂ) : ‖powSign w c‖ ≤ ‖c‖ ^ w.re := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [powSign_zero_right, Real.rpow_nonneg]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    rw [powSign, norm_mul, norm_div, Complex.norm_exp, norm_real, Real.norm_of_nonneg hpos.le,
      div_self hpos.ne', one_mul, Real.rpow_def_of_pos hpos]
    simp [mul_comm]

private theorem norm_powSign_le_exp (w c : ℂ) :
    ‖powSign w c‖ ≤ Real.exp (|w.re| * |Real.log ‖c‖|) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [powSign_zero_right]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    rw [powSign, norm_mul, norm_div, Complex.norm_exp, norm_real, Real.norm_of_nonneg hpos.le,
      div_self hpos.ne', one_mul]
    gcongr
    simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact (le_abs_self _).trans (abs_mul _ _).le

private noncomputable def slope (a₀ a₁ θ : ℝ) : ℝ := (a₁ - a₀) / ((1 - θ) * a₀ + θ * a₁)

private noncomputable def expo (a₀ a₁ θ : ℝ) (z : ℂ) : ℂ := 1 + (z - θ) * (slope a₀ a₁ θ : ℂ)

private theorem re_expo (a₀ a₁ θ : ℝ) (z : ℂ) :
    (expo a₀ a₁ θ z).re = 1 + (z.re - θ) * slope a₀ a₁ θ := by
  simp [expo]

private theorem expo_self (a₀ a₁ θ : ℝ) : expo a₀ a₁ θ θ = 1 := by simp [expo]

private theorem re_expo_mul {a₀ a₁ θ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (z : ℂ) :
    (expo a₀ a₁ θ z).re * ((1 - θ) * a₀ + θ * a₁) = (1 - z.re) * a₀ + z.re * a₁ := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  rw [re_expo, slope]
  rcases eq_or_ne ((1 - θ) * a₀ + θ * a₁) 0 with ha | ha
  · obtain ⟨rfl, rfl⟩ : a₀ = 0 ∧ a₁ = 0 := by
      constructor <;> nlinarith [mul_nonneg (sub_pos.2 hθ1).le ha₀, mul_nonneg hθ0.le ha₁]
    simp
  · rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ ha]
    ring

private theorem re_expo_nonneg {a₀ a₁ θ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ} (hz : z.re ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (expo a₀ a₁ θ z).re := by
  have h := re_expo_mul ha₀ ha₁ hθ z
  obtain ⟨hθ0, hθ1⟩ := hθ
  have ha : 0 ≤ (1 - θ) * a₀ + θ * a₁ := by
    have := sub_pos.2 hθ1
    positivity
  rcases ha.eq_or_lt with ha | ha
  · obtain ⟨rfl, rfl⟩ : a₀ = 0 ∧ a₁ = 0 := by
      constructor <;> nlinarith [mul_nonneg (sub_pos.2 hθ1).le ha₀, mul_nonneg hθ0.le ha₁]
    simp [re_expo, slope]
  · have : 0 ≤ (1 - z.re) * a₀ + z.re * a₁ := by
      have := hz.1
      have := sub_nonneg.2 hz.2
      positivity
    nlinarith

private theorem abs_re_expo_le {a₀ a₁ θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z.re ∈ Set.Icc (0 : ℝ) 1) :
    |(expo a₀ a₁ θ z).re| ≤ 1 + |slope a₀ a₁ θ| := by
  rw [re_expo]
  have h1 : |z.re - θ| ≤ 1 := abs_le.2 ⟨by linarith [hz.1, hθ.2], by linarith [hz.2, hθ.1]⟩
  calc _ ≤ |(1 : ℝ)| + |(z.re - θ) * slope a₀ a₁ θ| := abs_add_le _ _
    _ ≤ 1 + 1 * |slope a₀ a₁ θ| := by rw [abs_one, abs_mul]; gcongr
    _ = _ := by ring

private theorem norm_powSign_expo_le {a₀ a₁ θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z.re ∈ Set.Icc (0 : ℝ) 1) (c : ℂ) :
    ‖powSign (expo a₀ a₁ θ z) c‖ ≤ Real.exp ((1 + |slope a₀ a₁ θ|) * |Real.log ‖c‖|) :=
  (norm_powSign_le_exp _ _).trans (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right (abs_re_expo_le hθ hz) (abs_nonneg _)))

/-- The indicator of the fibre `u ⁻¹' {c}` of a simple function. -/
private noncomputable def fiberInd (u : SimpleFunc γ ℂ) (c : ℂ) : SimpleFunc γ ℂ :=
  (SimpleFunc.const γ (1 : ℂ)).restrict (u ⁻¹' {c})

private theorem fiberInd_apply (u : SimpleFunc γ ℂ) (c : ℂ) (x : γ) :
    fiberInd u c x = if u x = c then 1 else 0 := by
  simp only [fiberInd, SimpleFunc.restrict_apply _ (u.measurableSet_fiber c), SimpleFunc.coe_const]
  by_cases h : u x = c <;> simp [h]

private theorem smul_fiberInd (u : SimpleFunc γ ℂ) (a c : ℂ) :
    a • fiberInd u c = (SimpleFunc.const γ a).restrict (u ⁻¹' {c}) := by
  ext x
  simp [fiberInd_apply, SimpleFunc.restrict_apply _ (u.measurableSet_fiber c), Set.indicator]

private theorem map_eq_sum (u : SimpleFunc γ ℂ) (ψ : ℂ → ℂ) :
    u.map ψ = ∑ c ∈ u.range, ψ c • fiberInd u c := by
  simp_rw [smul_fiberInd]
  exact u.map_eq_sum_restrict_const ψ

private theorem map_apply_eq_sum (u : SimpleFunc γ ℂ) (ψ : ℂ → ℂ) (x : γ) :
    u.map ψ x = ∑ c ∈ u.range, ψ c * fiberInd u c x := by
  rw [u.map_apply_eq_sum_restrict_const]
  simp_rw [← smul_fiberInd, _root_.smul_apply, smul_eq_mul]

private theorem map_powSign_one (u : SimpleFunc γ ℂ) : u.map (powSign 1) = u :=
  SimpleFunc.ext fun x ↦ powSign_one (u x)

/-- Composing a simple function `u ∈ Lʳ` with `powSign w` preserves `MemLp _ r` for any
`r ∈ [0, ∞]`. -/
private theorem memLp_map_powSign {r : ℝ≥0∞} (u : SimpleFunc γ ℂ) (w : ℂ) (hu : MemLp u r ρ) :
    MemLp (u.map (powSign w)) r ρ := by
  classical
  set C : ℝ := ∑ c ∈ u.range, if c = 0 then 0 else ‖powSign w c‖ / ‖c‖
  refine hu.of_le_mul (u.map _).aestronglyMeasurable (c := C) (ae_of_all _ fun x ↦ ?_)
  rw [SimpleFunc.map_apply]
  rcases eq_or_ne (u x) 0 with hx | hx
  · rw [hx, powSign_zero_right, norm_zero, mul_zero]
  · have hmem : u x ∈ u.range := u.mem_range_self x
    have hle : ‖powSign w (u x)‖ / ‖u x‖ ≤ C := by
      have hterm : (if u x = 0 then (0 : ℝ) else ‖powSign w (u x)‖ / ‖u x‖) ≤ C :=
        Finset.single_le_sum (f := fun c ↦ if c = 0 then (0 : ℝ) else ‖powSign w c‖ / ‖c‖)
          (fun c _ ↦ by split_ifs <;> positivity) hmem
      simpa [hx] using hterm
    calc ‖powSign w (u x)‖ = (‖powSign w (u x)‖ / ‖u x‖) * ‖u x‖ :=
          (div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx)).symm
      _ ≤ C * ‖u x‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)

private theorem ofReal_re_expo_mul_inv {s₀ s₁ s : ℝ≥0∞} (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹) {z : ℂ}
    (hz : z.re ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal (expo (s₀⁻¹).toReal (s₁⁻¹).toReal θ z).re * s⁻¹ =
      ENNReal.ofReal (1 - z.re) * s₀⁻¹ + ENNReal.ofReal z.re * s₁⁻¹ := by
  have h₀ : s₀⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hs₀
  have h₁ : s₁⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hs₁
  have hz1 : 0 ≤ 1 - z.re := sub_nonneg.2 hz.2
  have hre := re_expo_mul (ENNReal.toReal_nonneg (a := s₀⁻¹)) (ENNReal.toReal_nonneg (a := s₁⁻¹))
    hθ z
  have hnn := re_expo_nonneg (ENNReal.toReal_nonneg (a := s₀⁻¹))
    (ENNReal.toReal_nonneg (a := s₁⁻¹)) hθ hz
  have h0 : (0 : ℝ) ≤ (s₀⁻¹).toReal := ENNReal.toReal_nonneg
  have h1 : (0 : ℝ) ≤ (s₁⁻¹).toReal := ENNReal.toReal_nonneg
  rw [inv_eq_ofReal_of_inv_eq hs₀ hs₁ (Set.Ioo_subset_Icc_self hθ) hs, ← ENNReal.ofReal_mul hnn,
    hre, ENNReal.ofReal_add (mul_nonneg hz1 h0) (mul_nonneg hz.1 h1),
    ENNReal.ofReal_mul hz1, ENNReal.ofReal_mul hz.1, ENNReal.ofReal_toReal h₀,
    ENNReal.ofReal_toReal h₁]

private theorem eLpNorm_map_powSign_le_one (u : SimpleFunc γ ℂ) {s t : ℝ≥0∞} {w : ℂ}
    (hw : 0 ≤ w.re) (ht : t⁻¹ = ENNReal.ofReal w.re * s⁻¹) (hu : eLpNorm u s ρ ≤ 1) :
    eLpNorm (u.map (powSign w)) t ρ ≤ 1 :=
  (eLpNorm_le_eLpNorm_rpow hw (u.map _).aestronglyMeasurable ht
    (ae_of_all _ fun x ↦ norm_powSign_le w (u x))).trans (ENNReal.rpow_le_one hu hw)

private theorem memLp_fiberInd (u : SimpleFunc γ ℂ) {t : ℝ≥0∞} {w c : ℂ} (hc : c ≠ 0)
    (hu : MemLp (u.map (powSign w)) t ρ) : MemLp (fiberInd u c) t ρ := by
  have hne : powSign w c ≠ 0 := by
    have : (c / (‖c‖ : ℂ)) ≠ 0 := div_ne_zero hc (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc))
    simpa [powSign] using this
  refine hu.of_le_mul (fiberInd u c).aestronglyMeasurable (c := ‖powSign w c‖⁻¹)
    (ae_of_all _ fun x ↦ ?_)
  rw [fiberInd_apply, SimpleFunc.map_apply]
  split_ifs with h
  · rw [h, norm_one, inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
  · simp only [norm_zero]
    positivity

private theorem eLpNorm_map_powSign_expo_le_one_of_re_eq_zero (u : SimpleFunc γ ℂ)
    {s₀ s₁ s : ℝ≥0∞} (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹)
    (hu : eLpNorm u s ρ ≤ 1) {z : ℂ} (hz : z.re = 0) :
    eLpNorm (u.map (powSign (expo (s₀⁻¹).toReal (s₁⁻¹).toReal θ z))) s₀ ρ ≤ 1 := by
  have hz' : z.re ∈ Set.Icc (0 : ℝ) 1 := by simp [hz]
  refine eLpNorm_map_powSign_le_one u (re_expo_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    hθ hz') ?_ hu
  rw [ofReal_re_expo_mul_inv hs₀ hs₁ hθ hs hz', hz]
  simp

private theorem eLpNorm_map_powSign_expo_le_one_of_re_eq_one (u : SimpleFunc γ ℂ)
    {s₀ s₁ s : ℝ≥0∞} (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹)
    (hu : eLpNorm u s ρ ≤ 1) {z : ℂ} (hz : z.re = 1) :
    eLpNorm (u.map (powSign (expo (s₀⁻¹).toReal (s₁⁻¹).toReal θ z))) s₁ ρ ≤ 1 := by
  have hz' : z.re ∈ Set.Icc (0 : ℝ) 1 := by simp [hz]
  refine eLpNorm_map_powSign_le_one u (re_expo_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    hθ hz') ?_ hu
  rw [ofReal_re_expo_mul_inv hs₀ hs₁ hθ hs hz', hz]
  simp

private theorem integral_map_powSign_eq_sum (T : SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ))
    (f : SimpleFunc α ℂ) (g : SimpleFunc β ℂ) (w w' : ℂ)
    (hint : ∀ c ∈ f.range, c ≠ 0 → ∀ d ∈ g.range, d ≠ 0 →
      Integrable (fun y ↦ T (fiberInd f c) y * fiberInd g d y) ν) :
    ∫ y, T (f.map (powSign w)) y * g.map (powSign w') y ∂ν =
      ∑ c ∈ f.range, ∑ d ∈ g.range,
        powSign w c * powSign w' d * ∫ y, T (fiberInd f c) y * fiberInd g d y ∂ν := by
  have hT : ⇑(T (f.map (powSign w))) =ᵐ[ν]
      fun y ↦ ∑ c ∈ f.range, powSign w c * T (fiberInd f c) y := by
    rw [map_eq_sum, map_sum]
    simp_rw [map_smul]
    filter_upwards [(AEEqFun.coeFn_finsetSum _ _).trans
      (eventuallyEq_sum fun c _ ↦ AEEqFun.coeFn_smul (powSign w c) (T (fiberInd f c)))]
      with y hy
    rw [hy, Finset.sum_apply]
    simp_rw [Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ c ∈ f.range, ∀ d ∈ g.range, Integrable (fun y ↦
      powSign w c * powSign w' d * (T (fiberInd f c) y * fiberInd g d y)) ν := by
    intro c hc d hd
    rcases eq_or_ne c 0 with rfl | hc0
    · simp [powSign_zero_right]
    rcases eq_or_ne d 0 with rfl | hd0
    · simp [powSign_zero_right]
    exact (hint c hc hc0 d hd hd0).const_mul _
  calc ∫ y, T (f.map (powSign w)) y * g.map (powSign w') y ∂ν
      = ∫ y, ∑ c ∈ f.range, ∑ d ∈ g.range,
          powSign w c * powSign w' d * (T (fiberInd f c) y * fiberInd g d y) ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [hT] with y hy
        rw [hy, map_apply_eq_sum g, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
    _ = ∑ c ∈ f.range, ∑ d ∈ g.range,
          powSign w c * powSign w' d * ∫ y, T (fiberInd f c) y * fiberInd g d y ∂ν := by
        rw [integral_finsetSum _ fun c hc ↦ integrable_finsetSum _ fun d hd ↦ hterm c hc d hd]
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        rw [integral_finsetSum _ fun d hd ↦ hterm c hc d hd]
        exact Finset.sum_congr rfl fun d _ ↦ integral_const_mul _ _

private theorem norm_integral_mul_le_of_eLpNorm_le_one (T : SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ))
    {s t t' rα : ℝ≥0∞} [t.HolderConjugate t'] {M : ℝ} (hM : 0 ≤ M)
    (hT : ∀ f : SimpleFunc α ℂ, MemLp f rα μ →
      eLpNorm (T f) t ν ≤ ENNReal.ofReal M * eLpNorm f s μ)
    {u : SimpleFunc α ℂ} {v : SimpleFunc β ℂ} (hur : MemLp u rα μ)
    (hu : eLpNorm u s μ ≤ 1) (hv : eLpNorm v t' ν ≤ 1) :
    ‖∫ y, T u y * v y ∂ν‖ ≤ M := by
  have h : ‖∫ y, T u y * v y ∂ν‖ₑ ≤ ENNReal.ofReal M := by
    calc ‖∫ y, T u y * v y ∂ν‖ₑ ≤ eLpNorm (T u) t ν * eLpNorm v t' ν :=
          enorm_integral_mul_le
      _ ≤ (ENNReal.ofReal M * eLpNorm u s μ) * 1 := by gcongr; exact hT u hur
      _ ≤ ENNReal.ofReal M * 1 * 1 := by gcongr
      _ = ENNReal.ofReal M := by simp
  rw [← ofReal_norm] at h
  exact (ENNReal.ofReal_le_ofReal_iff hM).1 h

private theorem integrable_mul_fiberInd (T : SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ))
    {p₀ p₁ p q₀ q₀' q₁' q' rα : ℝ≥0∞} [q₀.HolderConjugate q₀'] (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hq₀' : q₀' ≠ 0)
    (hq₁' : q₁' ≠ 0)
    (hq' : q'⁻¹ = ENNReal.ofReal (1 - θ) * q₀'⁻¹ + ENNReal.ofReal θ * q₁'⁻¹) {M : ℝ}
    (h₀ : ∀ f : SimpleFunc α ℂ, MemLp f rα μ →
      eLpNorm (T f) q₀ ν ≤ ENNReal.ofReal M * eLpNorm f p₀ μ)
    {f : SimpleFunc α ℂ} {g : SimpleFunc β ℂ} (hf : eLpNorm f p μ ≤ 1)
    (hg : eLpNorm g q' ν ≤ 1) (hfr : MemLp f rα μ) :
    ∀ c ∈ f.range, c ≠ 0 → ∀ d ∈ g.range, d ≠ 0 →
      Integrable (fun y ↦ T (fiberInd f c) y * fiberInd g d y) ν := by
  intro c _ hc d _ hd
  have hχ : MemLp (fiberInd f c) p₀ μ :=
    memLp_fiberInd f (w := expo (p₀⁻¹).toReal (p₁⁻¹).toReal θ 0) hc <| memLp_iff.2 <|
      (eLpNorm_map_powSign_expo_le_one_of_re_eq_zero f hp₀ hp₁ hθ hp hf (by simp)).trans_lt
        ENNReal.one_lt_top
  have hχr : MemLp (fiberInd f c) rα μ :=
    memLp_fiberInd f (w := 1) hc (by rwa [map_powSign_one])
  have hTχ : MemLp (T (fiberInd f c)) q₀ ν :=
    memLp_iff.2 ((h₀ _ hχr).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hχ.eLpNorm_lt_top))
  have hχ' : MemLp (fiberInd g d) q₀' ν :=
    memLp_fiberInd g (w := expo (q₀'⁻¹).toReal (q₁'⁻¹).toReal θ 0) hd <| memLp_iff.2 <|
      (eLpNorm_map_powSign_expo_le_one_of_re_eq_zero g hq₀' hq₁' hθ hq' hg (by simp)).trans_lt
        ENNReal.one_lt_top
  exact hTχ.integrable_mul hχ'

private theorem integrable_mul_fiberInd_of_re_eq_one (T : SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ))
    {p₀ p₁ p q₁ q₀' q₁' q' rα : ℝ≥0∞} [q₁.HolderConjugate q₁'] (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hq₀' : q₀' ≠ 0)
    (hq₁' : q₁' ≠ 0)
    (hq' : q'⁻¹ = ENNReal.ofReal (1 - θ) * q₀'⁻¹ + ENNReal.ofReal θ * q₁'⁻¹) {M : ℝ}
    (h₁ : ∀ f : SimpleFunc α ℂ, MemLp f rα μ →
      eLpNorm (T f) q₁ ν ≤ ENNReal.ofReal M * eLpNorm f p₁ μ)
    {f : SimpleFunc α ℂ} {g : SimpleFunc β ℂ} (hf : eLpNorm f p μ ≤ 1)
    (hg : eLpNorm g q' ν ≤ 1) (hfr : MemLp f rα μ) :
    ∀ c ∈ f.range, c ≠ 0 → ∀ d ∈ g.range, d ≠ 0 →
      Integrable (fun y ↦ T (fiberInd f c) y * fiberInd g d y) ν := by
  intro c _ hc d _ hd
  have hχ : MemLp (fiberInd f c) p₁ μ :=
    memLp_fiberInd f (w := expo (p₀⁻¹).toReal (p₁⁻¹).toReal θ 1) hc <| memLp_iff.2 <|
      (eLpNorm_map_powSign_expo_le_one_of_re_eq_one f hp₀ hp₁ hθ hp hf (by simp)).trans_lt
        ENNReal.one_lt_top
  have hχr : MemLp (fiberInd f c) rα μ :=
    memLp_fiberInd f (w := 1) hc (by rwa [map_powSign_one])
  have hTχ : MemLp (T (fiberInd f c)) q₁ ν :=
    memLp_iff.2 ((h₁ _ hχr).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hχ.eLpNorm_lt_top))
  have hχ' : MemLp (fiberInd g d) q₁' ν :=
    memLp_fiberInd g (w := expo (q₀'⁻¹).toReal (q₁'⁻¹).toReal θ 1) hd <| memLp_iff.2 <|
      (eLpNorm_map_powSign_expo_le_one_of_re_eq_one g hq₀' hq₁' hθ hq' hg (by simp)).trans_lt
        ENNReal.one_lt_top
  exact hTχ.integrable_mul hχ'

/-- Continuity on a set is closed under finite sums. -/
private theorem continuousOn_finsetSum {ι : Type*} (s : Finset ι) {S : Set ℂ} (F : ι → ℂ → ℂ)
    (hF : ∀ i ∈ s, ContinuousOn (F i) S) :
    ContinuousOn (fun z ↦ ∑ i ∈ s, F i z) S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuousOn_const : ContinuousOn (fun _ : ℂ ↦ (0 : ℂ)) S)
  | @insert j t hj ih =>
    have heq : (fun z ↦ ∑ i ∈ insert j t, F i z) = fun z ↦ F j z + ∑ i ∈ t, F i z := by
      ext z; exact Finset.sum_insert hj
    rw [heq]
    exact (hF j (Finset.mem_insert_self j t)).add (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Exponential vertical growth is closed under finite sums. -/
private theorem exists_exp_growth_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ i ∈ s, ∃ C a : ℝ, 0 ≤ C ∧ 0 ≤ a ∧
      ∀ z ∈ verticalClosedStrip 0 1, ‖F i z‖ ≤ C * Real.exp (a * |z.im|)) :
    ∃ C a : ℝ, 0 ≤ C ∧ 0 ≤ a ∧
      ∀ z ∈ verticalClosedStrip 0 1, ‖∑ i ∈ s, F i z‖ ≤ C * Real.exp (a * |z.im|) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, 0, le_rfl, le_rfl, fun z _ ↦ by simp⟩
  | @insert j t hj ih =>
    obtain ⟨C₁, a₁, hC₁, ha₁, hb₁⟩ := hF j (Finset.mem_insert_self j t)
    obtain ⟨C₂, a₂, hC₂, ha₂, hb₂⟩ := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    refine ⟨C₁ + C₂, max a₁ a₂, add_nonneg hC₁ hC₂, le_max_of_le_left ha₁, fun z hz ↦ ?_⟩
    rw [Finset.sum_insert hj]
    calc ‖F j z + ∑ i ∈ t, F i z‖
        ≤ ‖F j z‖ + ‖∑ i ∈ t, F i z‖ := norm_add_le _ _
      _ ≤ C₁ * Real.exp (a₁ * |z.im|) + C₂ * Real.exp (a₂ * |z.im|) :=
          add_le_add (hb₁ z hz) (hb₂ z hz)
      _ ≤ C₁ * Real.exp (max a₁ a₂ * |z.im|) + C₂ * Real.exp (max a₁ a₂ * |z.im|) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = (C₁ + C₂) * Real.exp (max a₁ a₂ * |z.im|) := by ring

/-- **The Stein three-lines pairing estimate** for unit-norm simple functions `f, g`, parameterized
by a Gaussian damping scale `δ > 0` and auxiliary membership exponents `rα, rβ`. -/
private theorem norm_integral_mul_le_of_le_one_scaled
    (T : ℂ → (SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ)))
    {p₀ p₁ p q₀ q₁ q₀' q₁' q' rα rβ : ℝ≥0∞} [hq₀ : q₀.HolderConjugate q₀']
    [hq₁ : q₁.HolderConjugate q₁'] (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq' : q'⁻¹ = ENNReal.ofReal (1 - θ) * q₀'⁻¹ + ENNReal.ofReal θ * q₁'⁻¹)
    {B₀ B₁ c₀ c₁ δ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hδ : 0 < δ)
    (hcont : ∀ (f : SimpleFunc α ℂ) (g : SimpleFunc β ℂ),
      MemLp f p₀ μ → MemLp f p₁ μ → MemLp f rα μ →
      MemLp g q₀' ν → MemLp g q₁' ν → MemLp g rβ ν →
      ContinuousOn (fun z ↦ ∫ y, T z f y * g y ∂ν) (verticalClosedStrip 0 1))
    (hdiff : ∀ (f : SimpleFunc α ℂ) (g : SimpleFunc β ℂ),
      MemLp f p₀ μ → MemLp f p₁ μ → MemLp f rα μ →
      MemLp g q₀' ν → MemLp g q₁' ν → MemLp g rβ ν →
      DifferentiableOn ℂ (fun z ↦ ∫ y, T z f y * g y ∂ν) (verticalStrip 0 1))
    (hgrow : ∀ (f : SimpleFunc α ℂ) (g : SimpleFunc β ℂ),
      MemLp f p₀ μ → MemLp f p₁ μ → MemLp f rα μ →
      MemLp g q₀' ν → MemLp g q₁' ν → MemLp g rβ ν →
      ∃ C a : ℝ, 0 ≤ C ∧ 0 ≤ a ∧ ∀ z ∈ verticalClosedStrip 0 1,
        ‖∫ y, T z f y * g y ∂ν‖ ≤ C * Real.exp (a * |z.im|))
    (h₀ : ∀ (t : ℝ) (f : SimpleFunc α ℂ), MemLp f rα μ →
      eLpNorm (T (Complex.I * t) f) q₀ ν ≤ ENNReal.ofReal (B₀ * Real.exp (c₀ * |t|)) *
        eLpNorm f p₀ μ)
    (h₁ : ∀ (t : ℝ) (f : SimpleFunc α ℂ), MemLp f rα μ →
      eLpNorm (T (1 + Complex.I * t) f) q₁ ν ≤ ENNReal.ofReal (B₁ * Real.exp (c₁ * |t|)) *
        eLpNorm f p₁ μ)
    {f : SimpleFunc α ℂ} {g : SimpleFunc β ℂ}
    (hf : eLpNorm f p μ ≤ 1) (hg : eLpNorm g q' ν ≤ 1)
    (hfr : MemLp f rα μ) (hgr : MemLp g rβ ν)
    (hintθ : ∀ c ∈ f.range, c ≠ 0 → ∀ d ∈ g.range, d ≠ 0 →
      Integrable (fun y ↦ T θ (fiberInd f c) y * fiberInd g d y) ν) :
    ‖∫ y, T θ f y * g y ∂ν‖ ≤
      (B₀ * Real.exp (δ * θ ^ 2 + c₀ ^ 2 / (4 * δ))) ^ (1 - θ) *
      (B₁ * Real.exp (δ * (1 - θ) ^ 2 + c₁ ^ 2 / (4 * δ))) ^ θ := by
  have hq₀' : q₀' ≠ 0 := hq₀.symm.ne_zero
  have hq₁' : q₁' ≠ 0 := hq₁.symm.ne_zero
  set P := expo (p₀⁻¹).toReal (p₁⁻¹).toReal θ with hP
  set Q := expo (q₀'⁻¹).toReal (q₁'⁻¹).toReal θ with hQ
  have hfib_f₀ : ∀ c ∈ f.range, c ≠ 0 → MemLp (fiberInd f c) p₀ μ := fun c _ hc ↦
    memLp_fiberInd f (w := P 0) hc <| memLp_iff.2 <|
      (eLpNorm_map_powSign_expo_le_one_of_re_eq_zero f hp₀ hp₁ hθ hp hf (by simp)).trans_lt
        ENNReal.one_lt_top
  have hfib_f₁ : ∀ c ∈ f.range, c ≠ 0 → MemLp (fiberInd f c) p₁ μ := fun c _ hc ↦
    memLp_fiberInd f (w := P 1) hc <| memLp_iff.2 <|
      (eLpNorm_map_powSign_expo_le_one_of_re_eq_one f hp₀ hp₁ hθ hp hf (by simp)).trans_lt
        ENNReal.one_lt_top
  have hfib_fr : ∀ c ∈ f.range, c ≠ 0 → MemLp (fiberInd f c) rα μ := fun c _ hc ↦
    memLp_fiberInd f (w := 1) hc (by rwa [map_powSign_one])
  have hfib_g₀ : ∀ d ∈ g.range, d ≠ 0 → MemLp (fiberInd g d) q₀' ν := fun d _ hd ↦
    memLp_fiberInd g (w := Q 0) hd <| memLp_iff.2 <|
      (eLpNorm_map_powSign_expo_le_one_of_re_eq_zero g hq₀' hq₁' hθ hq' hg (by simp)).trans_lt
        ENNReal.one_lt_top
  have hfib_g₁ : ∀ d ∈ g.range, d ≠ 0 → MemLp (fiberInd g d) q₁' ν := fun d _ hd ↦
    memLp_fiberInd g (w := Q 1) hd <| memLp_iff.2 <|
      (eLpNorm_map_powSign_expo_le_one_of_re_eq_one g hq₀' hq₁' hθ hq' hg (by simp)).trans_lt
        ENNReal.one_lt_top
  have hfib_gr : ∀ d ∈ g.range, d ≠ 0 → MemLp (fiberInd g d) rβ ν := fun d _ hd ↦
    memLp_fiberInd g (w := 1) hd (by rwa [map_powSign_one])
  set I : ℂ → ℂ → ℂ → ℂ := fun c d z ↦ ∫ y, T z (fiberInd f c) y * fiberInd g d y ∂ν
  set Φ : ℂ → ℂ := fun z ↦
    ∑ c ∈ f.range, ∑ d ∈ g.range, powSign (P z) c * powSign (Q z) d * I c d z with hΦ_def
  have hpow_diff : ∀ c : ℂ, Differentiable ℂ (fun z ↦ powSign (P z) c) := fun c ↦ by
    simp only [hP, expo, powSign]
    fun_prop
  have hpowQ_diff : ∀ d : ℂ, Differentiable ℂ (fun z ↦ powSign (Q z) d) := fun d ↦ by
    simp only [hQ, expo, powSign]
    fun_prop
  have hΦ_cont : ContinuousOn Φ (verticalClosedStrip 0 1) := by
    refine continuousOn_finsetSum f.range _ fun c hc ↦
      continuousOn_finsetSum g.range _ fun d hd ↦ ?_
    rcases eq_or_ne c 0 with rfl | hc0
    · simp only [powSign_zero_right, zero_mul]
      exact continuousOn_const
    rcases eq_or_ne d 0 with rfl | hd0
    · simp only [powSign_zero_right, mul_zero, zero_mul]
      exact continuousOn_const
    exact ((hpow_diff c).continuous.continuousOn.mul
      (hpowQ_diff d).continuous.continuousOn).mul
      (hcont _ _ (hfib_f₀ c hc hc0) (hfib_f₁ c hc hc0) (hfib_fr c hc hc0)
        (hfib_g₀ d hd hd0) (hfib_g₁ d hd hd0) (hfib_gr d hd hd0))
  have hΦ_diff : DifferentiableOn ℂ Φ (verticalStrip 0 1) := by
    refine DifferentiableOn.fun_sum fun c hc ↦ DifferentiableOn.fun_sum fun d hd ↦ ?_
    rcases eq_or_ne c 0 with rfl | hc0
    · simp only [powSign_zero_right, zero_mul]
      exact differentiableOn_const _
    rcases eq_or_ne d 0 with rfl | hd0
    · simp only [powSign_zero_right, mul_zero, zero_mul]
      exact differentiableOn_const _
    exact ((hpow_diff c).differentiableOn.mul (hpowQ_diff d).differentiableOn).mul
      (hdiff _ _ (hfib_f₀ c hc hc0) (hfib_f₁ c hc hc0) (hfib_fr c hc hc0)
        (hfib_g₀ d hd hd0) (hfib_g₁ d hd hd0) (hfib_gr d hd hd0))
  have hΦ_grow : ∃ C a : ℝ, 0 ≤ C ∧ 0 ≤ a ∧
      ∀ z ∈ verticalClosedStrip 0 1, ‖Φ z‖ ≤ C * Real.exp (a * |z.im|) := by
    refine exists_exp_growth_finset_sum f.range _ fun c hc ↦
      exists_exp_growth_finset_sum g.range _ fun d hd ↦ ?_
    rcases eq_or_ne c 0 with rfl | hc0
    · exact ⟨0, 0, le_rfl, le_rfl, fun z _ ↦ by simp [powSign_zero_right]⟩
    rcases eq_or_ne d 0 with rfl | hd0
    · exact ⟨0, 0, le_rfl, le_rfl, fun z _ ↦ by simp [powSign_zero_right]⟩
    obtain ⟨C₀, a₀, hC₀, ha₀, hCa₀⟩ :=
      hgrow _ _ (hfib_f₀ c hc hc0) (hfib_f₁ c hc hc0) (hfib_fr c hc hc0)
        (hfib_g₀ d hd hd0) (hfib_g₁ d hd hd0) (hfib_gr d hd hd0)
    set K₁ := Real.exp ((1 + |slope (p₀⁻¹).toReal (p₁⁻¹).toReal θ|) * |Real.log ‖c‖|)
    set K₂ := Real.exp ((1 + |slope (q₀'⁻¹).toReal (q₁'⁻¹).toReal θ|) * |Real.log ‖d‖|)
    refine ⟨K₁ * K₂ * C₀, a₀, by positivity, ha₀, fun z hz ↦ ?_⟩
    rw [norm_mul, norm_mul]
    have hz' : z.re ∈ Set.Icc (0 : ℝ) 1 := hz
    have hc_le : ‖powSign (P z) c‖ ≤ K₁ := norm_powSign_expo_le hθ hz' c
    have hd_le : ‖powSign (Q z) d‖ ≤ K₂ := norm_powSign_expo_le hθ hz' d
    have hI_le : ‖I c d z‖ ≤ C₀ * Real.exp (a₀ * |z.im|) := hCa₀ z hz
    calc ‖powSign (P z) c‖ * ‖powSign (Q z) d‖ * ‖I c d z‖
        ≤ K₁ * K₂ * (C₀ * Real.exp (a₀ * |z.im|)) := by gcongr
      _ = K₁ * K₂ * C₀ * Real.exp (a₀ * |z.im|) := by ring
  have hΦ_b₀ : ∀ t : ℝ, ‖Φ (Complex.I * t)‖ ≤ B₀ * Real.exp (c₀ * |t|) := by
    intro t
    have hint0 := integrable_mul_fiberInd (T (Complex.I * t)) hp₀ hp₁ hθ hp hq₀' hq₁' hq'
      (h₀ t) hf hg hfr
    have hEq : Φ (Complex.I * t) =
        ∫ y, T (Complex.I * t) (f.map (powSign (P (Complex.I * t)))) y *
          g.map (powSign (Q (Complex.I * t))) y ∂ν :=
      (integral_map_powSign_eq_sum (T (Complex.I * t)) f g _ _ hint0).symm
    rw [hEq]
    exact norm_integral_mul_le_of_eLpNorm_le_one (T (Complex.I * t)) (by positivity) (h₀ t)
      (memLp_map_powSign f _ hfr)
      (eLpNorm_map_powSign_expo_le_one_of_re_eq_zero f hp₀ hp₁ hθ hp hf (by simp))
      (eLpNorm_map_powSign_expo_le_one_of_re_eq_zero g hq₀' hq₁' hθ hq' hg (by simp))
  have hΦ_b₁ : ∀ t : ℝ, ‖Φ (1 + Complex.I * t)‖ ≤ B₁ * Real.exp (c₁ * |t|) := by
    intro t
    have hint1 := integrable_mul_fiberInd_of_re_eq_one (T (1 + Complex.I * t)) hp₀ hp₁ hθ hp
      hq₀' hq₁' hq' (h₁ t) hf hg hfr
    have hEq : Φ (1 + Complex.I * t) =
        ∫ y, T (1 + Complex.I * t) (f.map (powSign (P (1 + Complex.I * t)))) y *
          g.map (powSign (Q (1 + Complex.I * t))) y ∂ν :=
      (integral_map_powSign_eq_sum (T (1 + Complex.I * t)) f g _ _ hint1).symm
    rw [hEq]
    exact norm_integral_mul_le_of_eLpNorm_le_one (T (1 + Complex.I * t)) (by positivity) (h₁ t)
      (memLp_map_powSign f _ hfr)
      (eLpNorm_map_powSign_expo_le_one_of_re_eq_one f hp₀ hp₁ hθ hp hf (by simp))
      (eLpNorm_map_powSign_expo_le_one_of_re_eq_one g hq₀' hq₁' hθ hq' hg (by simp))
  have hΦθ : Φ θ = ∫ y, T θ f y * g y ∂ν := by
    have hEq := (integral_map_powSign_eq_sum (T θ) f g (P θ) (Q θ) hintθ).symm
    simpa [hΦ_def, hP, hQ, expo_self, map_powSign_one] using hEq
  have key := norm_le_interp_of_expBoundary_scaled (Set.Ioo_subset_Icc_self hθ) hB₀ hB₁ hδ
    hΦ_cont hΦ_diff hΦ_grow hΦ_b₀ hΦ_b₁
  rwa [hΦθ] at key

/-- Bilinear Stein estimate for simple functions `f, g` of finite norm at scale `δ > 0`. -/
private theorem enorm_integral_mul_le_mul_scaled
    (T : ℂ → (SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ)))
    {p₀ p₁ p q₀ q₁ q₀' q₁' q' rα rβ : ℝ≥0∞} [hq₀ : q₀.HolderConjugate q₀']
    [hq₁ : q₁.HolderConjugate q₁'] (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) (hp0 : p ≠ 0) (hq'0 : q' ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq' : q'⁻¹ = ENNReal.ofReal (1 - θ) * q₀'⁻¹ + ENNReal.ofReal θ * q₁'⁻¹)
    {B₀ B₁ c₀ c₁ δ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hδ : 0 < δ)
    (hcont : ∀ (f : SimpleFunc α ℂ) (g : SimpleFunc β ℂ),
      MemLp f p₀ μ → MemLp f p₁ μ → MemLp f rα μ →
      MemLp g q₀' ν → MemLp g q₁' ν → MemLp g rβ ν →
      ContinuousOn (fun z ↦ ∫ y, T z f y * g y ∂ν) (verticalClosedStrip 0 1))
    (hdiff : ∀ (f : SimpleFunc α ℂ) (g : SimpleFunc β ℂ),
      MemLp f p₀ μ → MemLp f p₁ μ → MemLp f rα μ →
      MemLp g q₀' ν → MemLp g q₁' ν → MemLp g rβ ν →
      DifferentiableOn ℂ (fun z ↦ ∫ y, T z f y * g y ∂ν) (verticalStrip 0 1))
    (hgrow : ∀ (f : SimpleFunc α ℂ) (g : SimpleFunc β ℂ),
      MemLp f p₀ μ → MemLp f p₁ μ → MemLp f rα μ →
      MemLp g q₀' ν → MemLp g q₁' ν → MemLp g rβ ν →
      ∃ C a : ℝ, 0 ≤ C ∧ 0 ≤ a ∧ ∀ z ∈ verticalClosedStrip 0 1,
        ‖∫ y, T z f y * g y ∂ν‖ ≤ C * Real.exp (a * |z.im|))
    (h₀ : ∀ (t : ℝ) (f : SimpleFunc α ℂ), MemLp f rα μ →
      eLpNorm (T (Complex.I * t) f) q₀ ν ≤ ENNReal.ofReal (B₀ * Real.exp (c₀ * |t|)) *
        eLpNorm f p₀ μ)
    (h₁ : ∀ (t : ℝ) (f : SimpleFunc α ℂ), MemLp f rα μ →
      eLpNorm (T (1 + Complex.I * t) f) q₁ ν ≤ ENNReal.ofReal (B₁ * Real.exp (c₁ * |t|)) *
        eLpNorm f p₁ μ)
    {f : SimpleFunc α ℂ} {g : SimpleFunc β ℂ}
    (hf : eLpNorm f p μ ≠ ∞) (hg : eLpNorm g q' ν ≠ ∞)
    (hfr : MemLp f rα μ) (hgr : MemLp g rβ ν)
    (hintθ : ∀ (u : SimpleFunc α ℂ) (v : SimpleFunc β ℂ),
      MemLp u p₀ μ → MemLp u p₁ μ → MemLp u rα μ →
      MemLp v q₀' ν → MemLp v q₁' ν → MemLp v rβ ν →
      Integrable (fun y ↦ T θ u y * v y) ν) :
    ‖∫ y, T θ f y * g y ∂ν‖ₑ ≤
      ENNReal.ofReal ((B₀ * Real.exp (δ * θ ^ 2 + c₀ ^ 2 / (4 * δ))) ^ (1 - θ) *
        (B₁ * Real.exp (δ * (1 - θ) ^ 2 + c₁ ^ 2 / (4 * δ))) ^ θ) *
        eLpNorm f p μ * eLpNorm g q' ν := by
  set M := (B₀ * Real.exp (δ * θ ^ 2 + c₀ ^ 2 / (4 * δ))) ^ (1 - θ) *
      (B₁ * Real.exp (δ * (1 - θ) ^ 2 + c₁ ^ 2 / (4 * δ))) ^ θ
  have hM : 0 ≤ M := by positivity
  rcases eq_or_ne (eLpNorm g q' ν) 0 with hg0 | hg0
  · have hg0' : g =ᵐ[ν] 0 := (eLpNorm_eq_zero_iff hq'0).1 hg0
    rw [integral_eq_zero_of_ae (hg0'.mono fun y hy ↦ by simp [hy])]
    simp
  rcases eq_or_ne (eLpNorm f p μ) 0 with hf0 | hf0
  · have hf0' : f =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff hp0).1 hf0
    have hf_p₀ : MemLp f p₀ μ := (MemLp.zero (p := p₀)).ae_eq hf0'.symm
    have hf_p₁ : MemLp f p₁ μ := (MemLp.zero (p := p₁)).ae_eq hf0'.symm
    obtain ⟨hg₀, hg₁⟩ : MemLp g q₀' ν ∧ MemLp g q₁' ν := by
      rcases eq_or_ne q' ∞ with hq't | hq't
      · obtain ⟨rfl, rfl⟩ := (eq_top_iff_of_inv_eq hθ hq').1 hq't
        exact ⟨g.memLp_top ν, g.memLp_top ν⟩
      · have hfib := SimpleFunc.measure_preimage_lt_top_of_memLp hq'0 hq't g (memLp_iff.2 hg.lt_top)
        exact ⟨SimpleFunc.memLp_of_finite_measure_preimage q₀' hfib,
          SimpleFunc.memLp_of_finite_measure_preimage q₁' hfib⟩
    have hzero : ‖∫ y, T θ f y * g y ∂ν‖ ≤ 0 := by
      have key := norm_le_interp_of_constBoundary (Φ := fun z ↦ ∫ y, T z f y * g y ∂ν)
        (Set.Ioo_subset_Icc_self hθ) le_rfl le_rfl
        (hcont f g hf_p₀ hf_p₁ hfr hg₀ hg₁ hgr) (hdiff f g hf_p₀ hf_p₁ hfr hg₀ hg₁ hgr)
        (hgrow f g hf_p₀ hf_p₁ hfr hg₀ hg₁ hgr) (fun t ↦ ?_) (fun t ↦ ?_)
      · simpa [Real.zero_rpow (sub_pos.2 hθ.2).ne', Real.zero_rpow hθ.1.ne'] using key
      · have hT0 : eLpNorm (T (Complex.I * t) f) q₀ ν = 0 :=
          nonpos_iff_eq_zero.1 ((h₀ t f hfr).trans_eq (by rw [eLpNorm_congr_ae hf0']; simp))
        have hT0' : ⇑(T (Complex.I * t) f) =ᵐ[ν] 0 := (eLpNorm_eq_zero_iff hq₀.ne_zero).1 hT0
        rw [integral_eq_zero_of_ae (hT0'.mono fun y hy ↦ by simp [hy]), norm_zero]
      · have hT1 : eLpNorm (T (1 + Complex.I * t) f) q₁ ν = 0 :=
          nonpos_iff_eq_zero.1 ((h₁ t f hfr).trans_eq (by rw [eLpNorm_congr_ae hf0']; simp))
        have hT1' : ⇑(T (1 + Complex.I * t) f) =ᵐ[ν] 0 := (eLpNorm_eq_zero_iff hq₁.ne_zero).1 hT1
        rw [integral_eq_zero_of_ae (hT1'.mono fun y hy ↦ by simp [hy]), norm_zero]
    rw [norm_le_zero_iff.1 hzero]
    simp
  set a := (eLpNorm f p μ).toReal
  set b := (eLpNorm g q' ν).toReal
  have ha : 0 < a := ENNReal.toReal_pos hf0 hf
  have hb : 0 < b := ENNReal.toReal_pos hg0 hg
  set f' : SimpleFunc α ℂ := ((a⁻¹ : ℝ) : ℂ) • f
  set g' : SimpleFunc β ℂ := ((b⁻¹ : ℝ) : ℂ) • g
  have hfr' : MemLp f' rα μ := hfr.const_smul _
  have hgr' : MemLp g' rβ ν := hgr.const_smul _
  have hfa : eLpNorm f' p μ ≤ 1 := by
    rw [FunLike.coe_smul, eLpNorm_const_smul, ← ofReal_norm, norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 ha.le), ENNReal.ofReal_inv_of_pos ha,
      ENNReal.ofReal_toReal hf, ENNReal.inv_mul_cancel hf0 hf]
  have hgb : eLpNorm g' q' ν ≤ 1 := by
    rw [FunLike.coe_smul, eLpNorm_const_smul, ← ofReal_norm, norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hb.le), ENNReal.ofReal_inv_of_pos hb,
      ENNReal.ofReal_toReal hg, ENNReal.inv_mul_cancel hg0 hg]
  have hq₀' : q₀' ≠ 0 := hq₀.symm.ne_zero
  have hq₁' : q₁' ≠ 0 := hq₁.symm.ne_zero
  have hint_norm : ∀ c ∈ f'.range, c ≠ 0 → ∀ d ∈ g'.range, d ≠ 0 →
      Integrable (fun y ↦ T θ (fiberInd f' c) y * fiberInd g' d y) ν := by
    intro c _ hc d _ hd
    refine hintθ _ _ ?_ ?_ ?_ ?_ ?_ ?_
    · exact memLp_fiberInd f' (w := expo (p₀⁻¹).toReal (p₁⁻¹).toReal θ 0) hc <| memLp_iff.2 <|
        (eLpNorm_map_powSign_expo_le_one_of_re_eq_zero f' hp₀ hp₁ hθ hp hfa (by simp)).trans_lt
          ENNReal.one_lt_top
    · exact memLp_fiberInd f' (w := expo (p₀⁻¹).toReal (p₁⁻¹).toReal θ 1) hc <| memLp_iff.2 <|
        (eLpNorm_map_powSign_expo_le_one_of_re_eq_one f' hp₀ hp₁ hθ hp hfa (by simp)).trans_lt
          ENNReal.one_lt_top
    · exact memLp_fiberInd f' (w := 1) hc (by rwa [map_powSign_one])
    · exact memLp_fiberInd g' (w := expo (q₀'⁻¹).toReal (q₁'⁻¹).toReal θ 0) hd <| memLp_iff.2 <|
        (eLpNorm_map_powSign_expo_le_one_of_re_eq_zero g' hq₀' hq₁' hθ hq' hgb (by simp)).trans_lt
          ENNReal.one_lt_top
    · exact memLp_fiberInd g' (w := expo (q₀'⁻¹).toReal (q₁'⁻¹).toReal θ 1) hd <| memLp_iff.2 <|
        (eLpNorm_map_powSign_expo_le_one_of_re_eq_one g' hq₀' hq₁' hθ hq' hgb (by simp)).trans_lt
          ENNReal.one_lt_top
    · exact memLp_fiberInd g' (w := 1) hd (by rwa [map_powSign_one])
  have key := norm_integral_mul_le_of_le_one_scaled T hp₀ hp₁ hθ hp hq' hB₀ hB₁ hδ
    hcont hdiff hgrow h₀ h₁ hfa hgb hfr' hgr' hint_norm
  have hscale : ∫ y, T θ f' y * g' y ∂ν = ((a⁻¹ * b⁻¹ : ℝ) : ℂ) * ∫ y, T θ f y * g y ∂ν := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [show ⇑(T θ f') =ᵐ[ν] ((a⁻¹ : ℝ) : ℂ) • ⇑(T θ f) by
      rw [map_smul]; exact AEEqFun.coeFn_smul _ _] with y hy
    rw [hy, _root_.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    push_cast
    ring
  rw [hscale, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)] at key
  have hle : ‖∫ y, T θ f y * g y ∂ν‖ ≤ M * a * b := by
    refine ((le_div_iff₀' (by positivity)).2 key).trans_eq ?_
    rw [div_eq_mul_inv, mul_inv, inv_inv, inv_inv]
    ring
  calc ‖∫ y, T θ f y * g y ∂ν‖ₑ = ENNReal.ofReal ‖∫ y, T θ f y * g y ∂ν‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (M * a * b) := ENNReal.ofReal_le_ofReal hle
    _ = ENNReal.ofReal M * eLpNorm f p μ * eLpNorm g q' ν := by
        rw [ENNReal.ofReal_mul (mul_nonneg hM ha.le), ENNReal.ofReal_mul hM,
          ENNReal.ofReal_toReal hf, ENNReal.ofReal_toReal hg]

/-- Core Stein interpolation bound for simple functions `f ∈ Lᵖ` at damping scale `δ > 0`,
assuming either `q ≠ ∞` or `SigmaFinite ν`. -/
private theorem eLpNorm_le_of_ne_top_or_sigmaFinite_scaled
    {T : ℂ → (SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ))} {p₀ p₁ p q₀ q₁ q : ℝ≥0∞}
    (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hν : q ≠ ∞ ∨ SigmaFinite ν)
    {B₀ B₁ c₀ c₁ δ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hδ : 0 < δ)
    (hcont : ∀ (f : SimpleFunc α ℂ) (g : SimpleFunc β ℂ),
      MemLp f p₀ μ → MemLp f p₁ μ → MemLp g q₀.conjExponent ν → MemLp g q₁.conjExponent ν →
      ContinuousOn (fun z ↦ ∫ y, T z f y * g y ∂ν) (verticalClosedStrip 0 1))
    (hdiff : ∀ (f : SimpleFunc α ℂ) (g : SimpleFunc β ℂ),
      MemLp f p₀ μ → MemLp f p₁ μ → MemLp g q₀.conjExponent ν → MemLp g q₁.conjExponent ν →
      DifferentiableOn ℂ (fun z ↦ ∫ y, T z f y * g y ∂ν) (verticalStrip 0 1))
    (hgrow : ∀ (f : SimpleFunc α ℂ) (g : SimpleFunc β ℂ),
      MemLp f p₀ μ → MemLp f p₁ μ → MemLp g q₀.conjExponent ν → MemLp g q₁.conjExponent ν →
      ∃ C a : ℝ, 0 ≤ C ∧ 0 ≤ a ∧ ∀ z ∈ verticalClosedStrip 0 1,
        ‖∫ y, T z f y * g y ∂ν‖ ≤ C * Real.exp (a * |z.im|))
    (h₀ : ∀ (t : ℝ) (f : SimpleFunc α ℂ),
      eLpNorm (T (Complex.I * t) f) q₀ ν ≤ ENNReal.ofReal (B₀ * Real.exp (c₀ * |t|)) *
        eLpNorm f p₀ μ)
    (h₁ : ∀ (t : ℝ) (f : SimpleFunc α ℂ),
      eLpNorm (T (1 + Complex.I * t) f) q₁ ν ≤ ENNReal.ofReal (B₁ * Real.exp (c₁ * |t|)) *
        eLpNorm f p₁ μ)
    (hmem : ∀ f : SimpleFunc α ℂ, MemLp f p₀ μ → MemLp f p₁ μ → MemLp (T θ f) q ν)
    (f : SimpleFunc α ℂ) (hf : MemLp f p μ) :
    eLpNorm (T θ f) q ν ≤
      ENNReal.ofReal ((B₀ * Real.exp (δ * θ ^ 2 + c₀ ^ 2 / (4 * δ))) ^ (1 - θ) *
        (B₁ * Real.exp (δ * (1 - θ) ^ 2 + c₁ ^ 2 / (4 * δ))) ^ θ) * eLpNorm f p μ := by
  have hθ' := Set.Ioo_subset_Icc_self hθ
  have hq1 := one_le_of_inv_eq hq₀ hq₁ hθ' hq
  have hq' := inv_conjExponent_eq_of_inv_eq hq₀ hq₁ hθ' hq
  have := ENNReal.HolderConjugate.conjExponent hq₀
  have := ENNReal.HolderConjugate.conjExponent hq₁
  have := ENNReal.HolderConjugate.conjExponent hq1
  have hp0 : p ≠ 0 := by
    rw [← ENNReal.inv_ne_top, inv_eq_ofReal_of_inv_eq hp₀ hp₁ hθ' hp]
    exact ENNReal.ofReal_ne_top
  have hf_ne : eLpNorm f p μ ≠ ∞ := hf.eLpNorm_lt_top.ne
  obtain ⟨hf₀, hf₁⟩ : MemLp f p₀ μ ∧ MemLp f p₁ μ := by
    rcases eq_or_ne p ∞ with hptop | hptop
    · obtain ⟨rfl, rfl⟩ := (eq_top_iff_of_inv_eq hθ hp).1 hptop
      exact ⟨f.memLp_top μ, f.memLp_top μ⟩
    · have hfib := SimpleFunc.measure_preimage_lt_top_of_memLp hp0 hptop f hf
      exact ⟨SimpleFunc.memLp_of_finite_measure_preimage p₀ hfib,
        SimpleFunc.memLp_of_finite_measure_preimage p₁ hfib⟩
  have hTq : MemLp (T θ f) q ν := hmem f hf₀ hf₁
  have hintθ : ∀ (u : SimpleFunc α ℂ) (v : SimpleFunc β ℂ),
      MemLp u p₀ μ → MemLp u p₁ μ → MemLp u 0 μ →
      MemLp v q₀.conjExponent ν → MemLp v q₁.conjExponent ν → MemLp v 0 ν →
      Integrable (fun y ↦ T θ u y * v y) ν := by
    intro u v hu₀ hu₁ _ hv₀ hv₁ _
    have hTu : MemLp (T θ u) q ν := hmem u hu₀ hu₁
    have hvq' : MemLp v q.conjExponent ν := by
      have hq₀'0 : q₀.conjExponent ≠ 0 := (ENNReal.HolderConjugate.conjExponent hq₀).symm.ne_zero
      have hq₁'0 : q₁.conjExponent ≠ 0 := (ENNReal.HolderConjugate.conjExponent hq₁).symm.ne_zero
      rcases Set.mem_uIcc.1 (mem_uIcc_of_inv_eq hθ' hq') with ⟨h₁', h₂'⟩ | ⟨h₁', h₂'⟩
      · exact hv₀.of_le_of_le hv₁ hq₀'0 h₁' h₂'
      · exact hv₁.of_le_of_le hv₀ hq₁'0 h₁' h₂'
    exact hTu.integrable_mul hvq'
  have key : ∀ g : SimpleFunc β ℂ, MemLp g q.conjExponent ν →
      ‖∫ y, T θ f y * g y ∂ν‖ₑ ≤
        ENNReal.ofReal ((B₀ * Real.exp (δ * θ ^ 2 + c₀ ^ 2 / (4 * δ))) ^ (1 - θ) *
          (B₁ * Real.exp (δ * (1 - θ) ^ 2 + c₁ ^ 2 / (4 * δ))) ^ θ) *
          eLpNorm f p μ * eLpNorm g q.conjExponent ν := fun g hg ↦
    enorm_integral_mul_le_mul_scaled (rα := 0) (rβ := 0) T hp₀ hp₁ hp0
      (ENNReal.HolderConjugate.ne_zero _ q) hθ hp hq' hB₀ hB₁ hδ
      (fun u v hu₀ hu₁ _ hv₀ hv₁ _ ↦ hcont u v hu₀ hu₁ hv₀ hv₁)
      (fun u v hu₀ hu₁ _ hv₀ hv₁ _ ↦ hdiff u v hu₀ hu₁ hv₀ hv₁)
      (fun u v hu₀ hu₁ _ hv₀ hv₁ _ ↦ hgrow u v hu₀ hu₁ hv₀ hv₁)
      (fun t u _ ↦ h₀ t u) (fun t u _ ↦ h₁ t u)
      hf_ne hg.eLpNorm_lt_top.ne
      (memLp_zero_iff_aestronglyMeasurable.2 f.aestronglyMeasurable)
      (memLp_zero_iff_aestronglyMeasurable.2 g.aestronglyMeasurable) hintθ
  rcases hν with hqtop | hν
  · exact hTq.eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top hqtop key
  · exact hTq.eLpNorm_le_of_forall_enorm_integral_mul_le key

end SteinInterpolation

section SteinTheorems

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β}


open SteinInterpolation in
/-- **Stein's complex interpolation theorem for analytic families of operators (`1 ≤ q ≤ ∞`).**
On a σ-finite target measure space `(β, ν)`, the interpolated `Lᵖ → L^q` bound holds for all
target exponents `q ∈ [1, ∞]`. -/
theorem steinInterpolation_eLpNorm_le [SigmaFinite ν]
    {T : ℂ → (SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ))} {p₀ p₁ p q₀ q₁ q : ℝ≥0∞}
    (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    {B₀ B₁ c₀ c₁ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hcont : ∀ (f : SimpleFunc α ℂ) (g : SimpleFunc β ℂ),
      MemLp f p₀ μ → MemLp f p₁ μ → MemLp g q₀.conjExponent ν → MemLp g q₁.conjExponent ν →
      ContinuousOn (fun z ↦ ∫ y, T z f y * g y ∂ν) (verticalClosedStrip 0 1))
    (hdiff : ∀ (f : SimpleFunc α ℂ) (g : SimpleFunc β ℂ),
      MemLp f p₀ μ → MemLp f p₁ μ → MemLp g q₀.conjExponent ν → MemLp g q₁.conjExponent ν →
      DifferentiableOn ℂ (fun z ↦ ∫ y, T z f y * g y ∂ν) (verticalStrip 0 1))
    (hgrow : ∀ (f : SimpleFunc α ℂ) (g : SimpleFunc β ℂ),
      MemLp f p₀ μ → MemLp f p₁ μ → MemLp g q₀.conjExponent ν → MemLp g q₁.conjExponent ν →
      ∃ C a : ℝ, 0 ≤ C ∧ 0 ≤ a ∧ ∀ z ∈ verticalClosedStrip 0 1,
        ‖∫ y, T z f y * g y ∂ν‖ ≤ C * Real.exp (a * |z.im|))
    (h₀ : ∀ (t : ℝ) (f : SimpleFunc α ℂ),
      eLpNorm (T (Complex.I * t) f) q₀ ν ≤ ENNReal.ofReal (B₀ * Real.exp (c₀ * |t|)) *
        eLpNorm f p₀ μ)
    (h₁ : ∀ (t : ℝ) (f : SimpleFunc α ℂ),
      eLpNorm (T (1 + Complex.I * t) f) q₁ ν ≤ ENNReal.ofReal (B₁ * Real.exp (c₁ * |t|)) *
        eLpNorm f p₁ μ)
    (hmem : ∀ f : SimpleFunc α ℂ, MemLp f p₀ μ → MemLp f p₁ μ → MemLp (T θ f) q ν)
    (f : SimpleFunc α ℂ) (hf : MemLp f p μ) :
    eLpNorm (T θ f) q ν ≤
      ENNReal.ofReal ((B₀ * steinDampFactor θ c₀) ^ (1 - θ) *
        (B₁ * steinDampFactor (1 - θ) c₁) ^ θ) * eLpNorm f p μ := by
  simpa [steinDampFactor_def] using
    eLpNorm_le_of_ne_top_or_sigmaFinite_scaled hp₀ hp₁ hq₀ hq₁ hθ hp hq (Or.inr ‹_›)
      hB₀ hB₁ one_pos hcont hdiff hgrow h₀ h₁ hmem f hf


end SteinTheorems

end Papers.arxiv_2001_06936
