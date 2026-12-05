module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Gournay, "Balancing non-rectangular
   tables", arXiv:2004.09260 (v3), https://arxiv.org/abs/2004.09260. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_09260.FiniteOrbitStabilization
public import Papers.arxiv_2004_09260.ThirdOrderExpansion

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Rational Tables on Degenerate Terrains (`arXiv:2004_09260v3`)

This module formalizes Section 5.4 (Proposition 5.4 and Corollary 5.5, `wobbly28.tex`, lines
856–889) of Antoine Gournay, *Balancing non-rectangular tables* (`arXiv:2004_09260v3`):

1. **Unit-circle Fourier coefficients (`unitCircleFourier`)**: Fourier inversion for `C^2`
   functions via integration by parts and `hasSum_fourier_series_of_summable`.
2. **Proposition 5.4 (`RigidTable.rational_thirdOrder_orbit_sum`)**: for a rational table of
   denominator `n ≥ 4` (`r = 1`) and a `C^2` terrain `g₁` whose unit-circle Fourier coefficients
   are supported in `𝒦_n`, `F_0^{(1)} ≡ 0`, the orbit sum `∑_j w_3(θ + 2π j / n) = 0`, and if
   `w_3 ≢ 0` then the table stabilizes on `ε g₁` for all sufficiently small `ε > 0`.
3. **Corollary 5.5 (`hexagonalRigidTable_thirdOrder_stabilization`)**: for `hexagonalRigidTable`,
   stabilization on `ε g₁` holds for all sufficiently small `ε > 0` whenever `F_0^{(1)} ≢ 0` or
   (`F_0^{(1)} ≡ 0` and `w_3 ≢ 0`).

## Main declarations

* `Papers.arxiv_2004_09260.unitCircleFourier`
* `Papers.arxiv_2004_09260.RigidTable.rational_thirdOrder_orbit_sum` (Proposition 5.4)
* `Papers.arxiv_2004_09260.hexagonalRigidTable_thirdOrder_stabilization` (Corollary 5.5)
-/

public section

namespace Papers.arxiv_2004_09260

open Filter Topology

/-! ### 4. Unit-Circle Fourier Coefficients, Proposition 5.4, and Corollary 5.5 -/

/-- The `k`-th Fourier coefficient of `φ ↦ g(e^{iφ})` on the unit circle (`§5.3`). -/
@[expose]
noncomputable def unitCircleFourier (g : ℂ → ℝ) (k : ℤ) : ℂ :=
  (2 * Real.pi)⁻¹ • ∫ φ in (0 : ℝ)..2 * Real.pi, (g (rot φ) : ℂ) * rot (-(k * φ))

private theorem rot_periodic : Function.Periodic rot (2 * Real.pi) :=
  rot_add_two_pi

private theorem unitCircleFourier_neg (g : ℂ → ℝ) (k : ℤ) :
    unitCircleFourier g (-k) = star (unitCircleFourier g k) := by
  have hstar_int : ∀ (f : ℝ → ℂ),
      star (∫ φ in (0 : ℝ)..2 * Real.pi, f φ) = ∫ φ in (0 : ℝ)..2 * Real.pi, star (f φ) := by
    intro f
    by_cases hf : IntervalIntegrable f MeasureTheory.volume 0 (2 * Real.pi)
    · change (Complex.conjCLE : ℂ →L[ℝ] ℂ) (∫ φ in (0 : ℝ)..2 * Real.pi, f φ) =
        ∫ φ in (0 : ℝ)..2 * Real.pi, (Complex.conjCLE : ℂ →L[ℝ] ℂ) (f φ)
      exact ((Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm hf).symm
    · have hnf : ¬ IntervalIntegrable (fun φ ↦ star (f φ))
          MeasureTheory.volume 0 (2 * Real.pi) := by
        intro h
        have h' : IntervalIntegrable (fun φ ↦ (Complex.conjCLE : ℂ →L[ℝ] ℂ) (star (f φ)))
            MeasureTheory.volume 0 (2 * Real.pi) :=
          ⟨(Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp h.1,
            (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp h.2⟩
        exact hf (by simpa [Complex.star_def] using h')
      rw [intervalIntegral.integral_undef hf, intervalIntegral.integral_undef hnf, star_zero]
  rw [unitCircleFourier, unitCircleFourier, star_smul, star_trivial, hstar_int]
  congr 1
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, ← rot_neg]
  congr 2; push_cast; ring

/-- Integration by parts for unit-circle Fourier coefficients of a `C^2` function gives
`Summable (unitCircleFourier g)`. -/
private theorem summable_unitCircleFourier_of_contDiff {g : ℂ → ℝ}
    (hg : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 g z) :
    Summable (unitCircleFourier g) := by
  let γ : ℝ → ℂ := fun φ ↦ (g (rot φ) : ℂ)
  have hγ_cd : ContDiff ℝ 2 γ := by
    rw [contDiff_iff_contDiffAt]
    intro φ
    have hrot_cd : ContDiffAt ℝ 2 rot φ := by
      have heq : rot = fun θ : ℝ ↦
          ((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
        funext θ; rw [rot_eq, Complex.exp_mul_I]; simp
      rw [heq]
      exact (((Complex.ofRealCLM.contDiff.comp Real.contDiff_cos).add
        ((Complex.ofRealCLM.contDiff.comp Real.contDiff_sin).mul contDiff_const)).of_le
        le_top).contDiffAt
    have hmem : rot φ ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_rot]
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp φ ((hg _ hmem).comp φ hrot_cd)
  let γ' : ℝ → ℂ := deriv γ
  let γ'' : ℝ → ℂ := deriv γ'
  have hγ'_cd : ContDiff ℝ 1 γ' := ((contDiff_succ_iff_deriv (n := 1)).mp hγ_cd).2.2
  have hγ''_cont : Continuous γ'' := hγ'_cd.continuous_deriv le_rfl
  have hγ_per : Function.Periodic γ (2 * Real.pi) := fun φ ↦ by simp [γ, rot_add_two_pi]
  have hγ'_per : Function.Periodic γ' (2 * Real.pi) := by
    intro φ
    have h1 : deriv (fun t ↦ γ (t + 2 * Real.pi)) φ = deriv γ (φ + 2 * Real.pi) :=
      deriv_comp_add_const γ (2 * Real.pi) φ
    have h2 : (fun t ↦ γ (t + 2 * Real.pi)) = γ := funext hγ_per
    change deriv γ (φ + 2 * Real.pi) = deriv γ φ
    rw [← h1, h2]
  have hrot_deriv : ∀ (k : ℤ) (φ : ℝ),
      HasDerivAt (fun t : ℝ ↦ rot (-(k * t))) ((-(k : ℂ) * Complex.I) * rot (-(k * φ))) φ := by
    intro k φ
    have h1 : HasDerivAt (fun t : ℝ ↦ ((-(k * t) : ℝ) : ℂ) * Complex.I)
        ((-(k : ℂ)) * Complex.I) φ := by
      have : (fun t : ℝ ↦ ((-(k * t) : ℝ) : ℂ) * Complex.I) =
          fun t : ℝ ↦ (t : ℂ) * (-(k : ℂ) * Complex.I) := by funext t; push_cast; ring
      rw [this]
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const (-(k : ℂ) * Complex.I)
    simpa [rot_eq, mul_comm] using h1.cexp
  have hibp : ∀ (f : ℝ → ℂ), ContDiff ℝ 1 f → Function.Periodic f (2 * Real.pi) →
      ∀ k : ℤ, k ≠ 0 →
        ∫ φ in (0 : ℝ)..2 * Real.pi, f φ * rot (-(k * φ)) =
          (1 / ((k : ℂ) * Complex.I)) *
            ∫ φ in (0 : ℝ)..2 * Real.pi, deriv f φ * rot (-(k * φ)) := by
    intro f hf hper k hk
    have hkI : (k : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have hrot_cont : Continuous (fun φ : ℝ ↦ rot (-(k * φ))) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id).neg).mul
          continuous_const)
    have hprod_deriv : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦ f t * rot (-(k * t)))
          (deriv f φ * rot (-(k * φ)) + f φ * ((-(k : ℂ) * Complex.I) * rot (-(k * φ)))) φ :=
      fun φ _ ↦ (hf.differentiable one_ne_zero φ).hasDerivAt.mul (hrot_deriv k φ)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv
      (((hf.continuous_deriv le_rfl).mul hrot_cont).add
        (hf.continuous.mul (continuous_const.mul hrot_cont)) |>.intervalIntegrable _ _)
    have hrot2pi : rot (-(k * (2 * Real.pi))) = 1 := by
      rw [rot_eq, show ((-(k * (2 * Real.pi)) : ℝ) : ℂ) * Complex.I =
        ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    have hbdry : f (2 * Real.pi) * rot (-(k * (2 * Real.pi))) - f 0 * rot (-(k * 0)) = 0 := by
      have hp0 := hper 0; rw [zero_add] at hp0
      rw [hp0, hrot2pi, mul_zero, neg_zero, rot_zero, sub_self]
    have hadd := intervalIntegral.integral_add (a := (0 : ℝ)) (b := 2 * Real.pi)
      (μ := MeasureTheory.volume)
      (f := fun φ : ℝ ↦ deriv f φ * rot (-(k * φ)))
      (g := fun φ : ℝ ↦ f φ * ((-(k : ℂ) * Complex.I) * rot (-(k * φ))))
      (((hf.continuous_deriv le_rfl).mul hrot_cont).intervalIntegrable _ _)
      ((hf.continuous.mul (continuous_const.mul hrot_cont)).intervalIntegrable _ _)
    rw [hbdry, hadd] at hftc
    have hpull : ∫ φ in (0 : ℝ)..2 * Real.pi, f φ * ((-(k : ℂ) * Complex.I) * rot (-(k * φ))) =
        (-(k : ℂ) * Complex.I) * ∫ φ in (0 : ℝ)..2 * Real.pi, f φ * rot (-(k * φ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ _ ↦ by ring
    rw [hpull] at hftc
    have hlin : ((k : ℂ) * Complex.I) * ∫ φ in (0 : ℝ)..2 * Real.pi, f φ * rot (-(k * φ)) =
        ∫ φ in (0 : ℝ)..2 * Real.pi, deriv f φ * rot (-(k * φ)) := by
      linear_combination -hftc
    rw [one_div, ← hlin, inv_mul_cancel_left₀ hkI]
  -- Uniform bound `M` on `‖γ'' φ‖` on `[0, 2π]`
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨φmax, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr h2pi.le) hγ''_cont.norm.continuousOn
  set M := ‖γ'' φmax‖
  have hbound : ∀ k : ℤ, k ≠ 0 → ‖unitCircleFourier g k‖ ≤ M / (k : ℝ) ^ 2 := by
    intro k hk
    have h1 := hibp γ (hγ_cd.of_le (by norm_num)) hγ_per k hk
    have h2 := hibp γ' hγ'_cd hγ'_per k hk
    rw [unitCircleFourier, h1, h2, norm_smul, Real.norm_of_nonneg (by positivity),
      norm_mul, norm_mul, one_div, norm_inv, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_intCast]
    have hint_le : ‖∫ φ in (0 : ℝ)..2 * Real.pi, γ'' φ * rot (-(k * φ))‖ ≤ (2 * Real.pi) * M := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
        (b := 2 * Real.pi) (f := fun φ : ℝ ↦ γ'' φ * rot (-(k * φ))) (C := M) fun φ hφ ↦ by
          rw [Set.uIoc_of_le h2pi.le] at hφ
          rw [norm_mul, norm_rot, mul_one]
          exact hmax ⟨hφ.1.le, hφ.2⟩
      simpa [sub_zero, abs_of_pos h2pi, mul_comm] using hle
    have hcast : (|(k : ℝ)|)⁻¹ * ((|(k : ℝ)|)⁻¹ * ((2 * Real.pi) * M)) =
        (2 * Real.pi) * (M / (k : ℝ) ^ 2) := by
      have hk0 : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      rw [← mul_assoc, ← mul_inv, ← sq, sq_abs]
      field_simp [hk0]
    have hmul : (2 * Real.pi)⁻¹ *
        ((|(k : ℝ)|)⁻¹ * ((|(k : ℝ)|)⁻¹ *
          ‖∫ φ in (0 : ℝ)..2 * Real.pi, γ'' φ * rot (-(k * φ))‖)) ≤
        (2 * Real.pi)⁻¹ * ((|(k : ℝ)|)⁻¹ * ((|(k : ℝ)|)⁻¹ * ((2 * Real.pi) * M))) := by
      gcongr
    calc
      (2 * Real.pi)⁻¹ *
          ((|(k : ℝ)|)⁻¹ * ((|(k : ℝ)|)⁻¹ *
            ‖∫ φ in (0 : ℝ)..2 * Real.pi, γ'' φ * rot (-(k * φ))‖))
        ≤ (2 * Real.pi)⁻¹ * ((|(k : ℝ)|)⁻¹ * ((|(k : ℝ)|)⁻¹ * ((2 * Real.pi) * M))) := hmul
      _ = M / (k : ℝ) ^ 2 := by rw [hcast, inv_mul_cancel_left₀ h2pi.ne']
  have hsum_inv : Summable (fun k : ℤ ↦ M / (k : ℝ) ^ 2) := by
    have hnat : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    have hint : Summable (fun k : ℤ ↦ (1 : ℝ) / (k : ℝ) ^ 2) := by
      rw [summable_int_iff_summable_nat_and_neg]
      exact ⟨hnat, by simp⟩
    simpa [div_eq_mul_inv] using hint.mul_left M
  refine Summable.of_norm_bounded_eventually (g := fun k : ℤ ↦ M / (k : ℝ) ^ 2) hsum_inv ?_
  have hfin : {k : ℤ | ¬ (k ≠ 0)}.Finite := by simp
  filter_upwards [Filter.eventually_cofinite.mpr hfin] with k hk
  exact hbound k hk

/-- Fourier inversion on the unit circle for a `C^2` terrain `g`. -/
private theorem hasSum_unitCircleFourier {g : ℂ → ℝ}
    (hg : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 g z) (φ : ℝ) :
    HasSum (fun k : ℤ ↦ unitCircleFourier g k * rot (k * φ)) (g (rot φ) : ℂ) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hrot_cont : Continuous rot :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have hg_cont : Continuous (fun θ : ℝ ↦ (g (rot θ) : ℂ)) := by
    refine Complex.continuous_ofReal.comp ?_
    rw [continuous_iff_continuousAt]
    intro θ
    have hmem : rot θ ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_rot]
    exact ((hg _ hmem).continuousAt).comp hrot_cont.continuousAt
  have hper : Function.Periodic (fun θ : ℝ ↦ (g (rot θ) : ℂ)) (2 * Real.pi) :=
    fun θ ↦ by dsimp only; rw [rot_add_two_pi]
  let F : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨Function.Periodic.lift hper, hg_cont.quotient_lift _⟩
  have hcoeff : ∀ k : ℤ, fourierCoeff F k = unitCircleFourier g k := fun k ↦ by
    have heq : (F : AddCircle (2 * Real.pi) → ℂ) = fun x ↦
        (g (Function.Periodic.lift rot_periodic x) : ℂ) := by
      funext x
      obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective x
      change Function.Periodic.lift hper (θ : AddCircle (2 * Real.pi)) =
        (g (Function.Periodic.lift rot_periodic (θ : AddCircle (2 * Real.pi))) : ℂ)
      rw [Function.Periodic.lift_coe, Function.Periodic.lift_coe]
    rw [heq, fourierCoeff_eq_intervalIntegral _ k 0, zero_add, one_div, unitCircleFourier]
    congr 1
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    have hfour : (@fourier (2 * Real.pi) (-k) (φ : AddCircle (2 * Real.pi)) : ℂ) =
        rot (-(k * φ)) := by
      rw [fourier_coe_apply, rot_eq]
      congr 1
      have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
        exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
      push_cast
      field_simp [h2pi]
    rw [smul_eq_mul, hfour, Function.Periodic.lift_coe, mul_comm]
  have hsum_coeff : Summable (fourierCoeff F) := by
    rw [show fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) = unitCircleFourier g from
      funext hcoeff]
    exact summable_unitCircleFourier_of_contDiff hg
  have hF := hasSum_fourier_series_of_summable hsum_coeff
  have heval := (ContinuousMap.evalCLM ℂ (φ : AddCircle (2 * Real.pi))).hasSum hF
  simp only [ContinuousMap.evalCLM_apply] at heval
  have hFval : F (φ : AddCircle (2 * Real.pi)) = (g (rot φ) : ℂ) := by
    change Function.Periodic.lift hper (φ : AddCircle (2 * Real.pi)) = _
    rw [Function.Periodic.lift_coe]
  rw [hFval] at heval
  refine heval.congr_fun fun k ↦ ?_
  change unitCircleFourier g k * rot (k * φ) =
    fourierCoeff F k * (@fourier (2 * Real.pi) k (φ : AddCircle (2 * Real.pi)) : ℂ)
  rw [hcoeff k, fourier_coe_apply, rot_eq]
  congr 2
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
  push_cast
  field_simp [h2pi]

/-- **Proposition 5.4** (`wobbly28.tex`, lines 862–879): if `T` is rational of denominator
`n ≥ 4` with `r = 1`, `g₁` is `C^2` on a neighborhood of the closed unit disc, and its unit-circle
Fourier coefficients are supported in `𝒦_n = {k ∈ ℤ | k ≡ 0, ±1 mod n}`, then:
1. `F_0^{(1)}(θ) = 0` for all `θ`,
2. `∑_{j : ZMod n} w_3(θ + 2π j / n) = 0` for all `θ`, and
3. if `w_3 ≢ 0`, then `T` can be stabilized on the radially extended terrain `ε g₁` for all
   sufficiently small `ε > 0`. -/
theorem RigidTable.rational_thirdOrder_orbit_sum (T : RigidTable) (hr : T.radius = 1)
    {n : ℕ} (hRat : T.IsRational n) {g₁ : ℂ → ℝ}
    (hg₁_cd : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 g₁ z)
    (hsupp : ∀ k : ℤ, unitCircleFourier g₁ k ≠ 0 →
      (n : ℤ) ∣ k ∨ (n : ℤ) ∣ (k - 1) ∨ (n : ℤ) ∣ (k + 1)) :
    (∀ θ : ℝ, T.idealWobble g₁ θ = 0) ∧
    (∀ θ : ℝ, ∑ j ∈ Finset.range n,
      T.thirdOrderWobble g₁ (θ + 2 * Real.pi * (j : ℝ) / (n : ℝ)) = 0) ∧
    ((∃ θ₀ : ℝ, T.thirdOrderWobble g₁ θ₀ ≠ 0) →
      ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        T.CanBeStabilized (radialExtend (fun z ↦ ε * g₁ z))) := by
  rcases hRat with ⟨hn4, idx, hidx⟩
  have : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_hat := summable_unitCircleFourier_of_contDiff hg₁_cd
  -- For any `θ`, build the exact affine fit `a₀ + ⟨p, v_i⟩` on the regular `n`-gon vertices `v_i`
  have haffine : ∀ θ : ℝ, ∃ (a₀ : ℝ) (p : ℂ), ∀ i : ZMod n,
      g₁ (rot (θ + 2 * Real.pi * (i.val : ℝ) / (n : ℝ))) =
        a₀ + inner ℝ p (rot (θ + 2 * Real.pi * (i.val : ℝ) / (n : ℝ))) := by
    intro θ
    let f0 : ℤ → ℂ := fun q ↦ unitCircleFourier g₁ ((n : ℤ) * q) * rot (((n : ℤ) * q : ℝ) * θ)
    let f1 : ℤ → ℂ := fun q ↦ unitCircleFourier g₁ ((n : ℤ) * q + 1) * rot (((n : ℤ) * q : ℝ) * θ)
    let fm1 : ℤ → ℂ := fun q ↦ unitCircleFourier g₁ ((n : ℤ) * q - 1) * rot (((n : ℤ) * q : ℝ) * θ)
    have hsum0 : Summable f0 := by
      have hinj : Function.Injective (fun q : ℤ ↦ (n : ℤ) * q) :=
        mul_right_injective₀ (Int.natCast_ne_zero.mpr (by omega))
      refine Summable.of_norm_bounded (g := fun q : ℤ ↦ ‖unitCircleFourier g₁ ((n : ℤ) * q)‖)
        (hsum_hat.norm.comp_injective hinj) fun q ↦ ?_
      simp [f0, norm_rot]
    have hsum1 : Summable f1 := by
      have hinj : Function.Injective (fun q : ℤ ↦ (n : ℤ) * q + 1) :=
        (add_left_injective 1).comp (mul_right_injective₀ (Int.natCast_ne_zero.mpr (by omega)))
      refine Summable.of_norm_bounded (g := fun q : ℤ ↦ ‖unitCircleFourier g₁ ((n : ℤ) * q + 1)‖)
        (hsum_hat.norm.comp_injective hinj) fun q ↦ ?_
      simp [f1, norm_rot]
    have hsumm1 : Summable fm1 := by
      have hn0 : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
      have hinj : Function.Injective (fun q : ℤ ↦ (n : ℤ) * q - 1) := fun a b h ↦ by
        dsimp only at h
        exact mul_left_cancel₀ hn0 (by linarith)
      refine Summable.of_norm_bounded (g := fun q : ℤ ↦ ‖unitCircleFourier g₁ ((n : ℤ) * q - 1)‖)
        (hsum_hat.norm.comp_injective hinj) fun q ↦ ?_
      simp [fm1, norm_rot]
    set a0 : ℂ := ∑' q : ℤ, f0 q
    set a1 : ℂ := ∑' q : ℤ, f1 q
    set am1 : ℂ := ∑' q : ℤ, fm1 q
    have ha0_real : a0.im = 0 := by
      have hconj : star a0 = a0 := by
        have hs : HasSum (fun q : ℤ ↦ star (f0 q)) (star a0) :=
          (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasSum hsum0.hasSum
        have hneg : HasSum (fun q : ℤ ↦ f0 (-q)) a0 :=
          (Equiv.neg ℤ).hasSum_iff.mpr hsum0.hasSum
        have heq : (fun q : ℤ ↦ star (f0 q)) = fun q : ℤ ↦ f0 (-q) := by
          funext q
          simp only [f0, star_mul', ← unitCircleFourier_neg, ← rot_neg]
          congr 2 <;> push_cast <;> ring
        rw [heq] at hs
        exact hs.unique hneg
      have := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    have ham1_eq : am1 = star a1 := by
      have hs : HasSum (fun q : ℤ ↦ star (f1 q)) (star a1) :=
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasSum hsum1.hasSum
      have hneg : HasSum (fun q : ℤ ↦ fm1 (-q)) am1 :=
        (Equiv.neg ℤ).hasSum_iff.mpr hsumm1.hasSum
      have heq : (fun q : ℤ ↦ star (f1 q)) = fun q : ℤ ↦ fm1 (-q) := by
        funext q
        simp only [f1, fm1, star_mul', ← unitCircleFourier_neg, ← rot_neg]
        congr 2 <;> push_cast <;> ring
      rw [heq] at hs
      exact hneg.unique hs
    refine ⟨a0.re, (2 : ℝ) • star a1, fun i ↦ ?_⟩
    set φ := θ + 2 * Real.pi * (i.val : ℝ) / (n : ℝ)
    have hrot_nq : ∀ q : ℤ, rot (((n : ℤ) * q : ℝ) * φ) = rot (((n : ℤ) * q : ℝ) * θ) := by
      intro q
      have harg : ((n : ℤ) * q : ℝ) * φ =
          ((n : ℤ) * q : ℝ) * θ + ((q * (i.val : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
        simp only [φ]; push_cast; field_simp [hn_pos.ne']
      rw [harg, rot_add]
      have h1 : rot (((q * (i.val : ℤ) : ℤ) : ℝ) * (2 * Real.pi)) = 1 := by
        rw [rot_eq, show ((((q * (i.val : ℤ) : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
          ((q * (i.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
      rw [h1, mul_one]
    -- Show `g₁ (rot φ) = a0 + a1 * rot φ + am1 * star (rot φ)` via `hasSum_unitCircleFourier`!
    have hfour := hasSum_unitCircleFourier hg₁_cd φ
    -- Split `ℤ` into the three disjoint residue classes `n*q`, `n*q+1`, `n*q-1` + zero outside
    let S0 : Set ℤ := Set.range fun q : ℤ ↦ (n : ℤ) * q
    let S1 : Set ℤ := Set.range fun q : ℤ ↦ (n : ℤ) * q + 1
    let Sm1 : Set ℤ := Set.range fun q : ℤ ↦ (n : ℤ) * q - 1
    have hdisj01 : Disjoint S0 S1 := by
      rw [Set.disjoint_left]
      rintro k ⟨q, rfl⟩ ⟨q', hq'⟩
      have hd : (n : ℤ) ∣ 1 := ⟨q - q', by linarith⟩
      have := Int.le_of_dvd one_pos hd; omega
    have hdisj0m1 : Disjoint S0 Sm1 := by
      rw [Set.disjoint_left]
      rintro k ⟨q, rfl⟩ ⟨q', hq'⟩
      have hd : (n : ℤ) ∣ 1 := ⟨q' - q, by linarith⟩
      have := Int.le_of_dvd one_pos hd; omega
    have hdisj1m1 : Disjoint S1 Sm1 := by
      rw [Set.disjoint_left]
      rintro k ⟨q, rfl⟩ ⟨q', hq'⟩
      have hd : (n : ℤ) ∣ 2 := ⟨q' - q, by linarith⟩
      have := Int.le_of_dvd (by norm_num) hd; omega
    let term : ℤ → ℂ := fun k ↦ unitCircleFourier g₁ k * rot (k * φ)
    have hsum_term : Summable term := hfour.summable
    have hterm_zero : ∀ k : ℤ, k ∉ S0 ∪ S1 ∪ Sm1 → term k = 0 := by
      intro k hk
      by_contra hne
      have hhat : unitCircleFourier g₁ k ≠ 0 := left_ne_zero_of_mul hne
      rcases hsupp k hhat with ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩
      · exact hk (Or.inl (Or.inl ⟨q, hq.symm⟩))
      · exact hk (Or.inl (Or.inr ⟨q, by linarith⟩))
      · exact hk (Or.inr ⟨q, by linarith⟩)
    have htsum_eq : ∑' k : ℤ, term k = a0 + a1 * rot φ + am1 * star (rot φ) := by
      have hn0 : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
      have h0 : HasSum (S0.indicator term) a0 := by
        have hinj : Function.Injective (fun q : ℤ ↦ (n : ℤ) * q) := mul_right_injective₀ hn0
        rw [← hasSum_subtype_iff_indicator]
        refine (Equiv.ofInjective (fun q : ℤ ↦ (n : ℤ) * q) hinj).hasSum_iff.mp ?_
        refine hsum0.hasSum.congr_fun fun q ↦ ?_
        change term ((n : ℤ) * q) = f0 q
        simp only [term, f0, Int.cast_mul]
        rw [hrot_nq q]
      have h1 : HasSum (S1.indicator term) (a1 * rot φ) := by
        have hinj : Function.Injective (fun q : ℤ ↦ (n : ℤ) * q + 1) :=
          (add_left_injective 1).comp (mul_right_injective₀ hn0)
        rw [← hasSum_subtype_iff_indicator]
        refine (Equiv.ofInjective (fun q : ℤ ↦ (n : ℤ) * q + 1) hinj).hasSum_iff.mp ?_
        refine (hsum1.hasSum.mul_right (rot φ)).congr_fun fun q ↦ ?_
        change term ((n : ℤ) * q + 1) = f1 q * rot φ
        dsimp only [term, f1]
        rw [mul_assoc]
        congr 1
        rw [← hrot_nq q, ← rot_add]; congr 1; push_cast; ring
      have hm1 : HasSum (Sm1.indicator term) (am1 * star (rot φ)) := by
        have hinj : Function.Injective (fun q : ℤ ↦ (n : ℤ) * q - 1) := fun a b h ↦ by
          dsimp only at h
          exact mul_left_cancel₀ hn0 (by linarith)
        rw [← hasSum_subtype_iff_indicator]
        refine (Equiv.ofInjective (fun q : ℤ ↦ (n : ℤ) * q - 1) hinj).hasSum_iff.mp ?_
        refine (hsumm1.hasSum.mul_right (star (rot φ))).congr_fun fun q ↦ ?_
        change term ((n : ℤ) * q - 1) = fm1 q * star (rot φ)
        dsimp only [term, fm1]
        rw [mul_assoc]
        congr 1
        rw [← hrot_nq q, ← rot_neg, ← rot_add]; congr 1; push_cast; ring
      have hpt : ∀ k : ℤ, term k =
          S0.indicator term k + S1.indicator term k + Sm1.indicator term k := by
        intro k
        by_cases hk0 : k ∈ S0
        · have hk1 : k ∉ S1 := Set.disjoint_left.mp hdisj01 hk0
          have hkm1 : k ∉ Sm1 := Set.disjoint_left.mp hdisj0m1 hk0
          simp [Set.indicator_of_mem hk0, Set.indicator_of_notMem hk1,
            Set.indicator_of_notMem hkm1]
        · by_cases hk1 : k ∈ S1
          · have hkm1 : k ∉ Sm1 := Set.disjoint_left.mp hdisj1m1 hk1
            simp [Set.indicator_of_notMem hk0, Set.indicator_of_mem hk1,
              Set.indicator_of_notMem hkm1]
          · by_cases hkm1 : k ∈ Sm1
            · simp [Set.indicator_of_notMem hk0, Set.indicator_of_notMem hk1,
                Set.indicator_of_mem hkm1]
            · simp [Set.indicator_of_notMem hk0, Set.indicator_of_notMem hk1,
                Set.indicator_of_notMem hkm1, hterm_zero k (by simp [hk0, hk1, hkm1])]
      have htotal : HasSum term (a0 + a1 * rot φ + am1 * star (rot φ)) :=
        ((h0.add h1).add hm1).congr_fun fun k ↦ hpt k
      exact htotal.tsum_eq
    have hg_eq_c : (g₁ (rot φ) : ℂ) = a0 + a1 * rot φ + star a1 * star (rot φ) := by
      rw [← hfour.tsum_eq, htsum_eq, ham1_eq]
    have hre := congrArg Complex.re hg_eq_c
    simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im] at hre
    rw [real_inner_smul_left, complex_inner_eq]
    simp only [Complex.star_def, Complex.conj_re, Complex.conj_im]
    linarith
  -- Step 2: deduce `F_0^{(1)} ≡ 0`, constant `q_0` along orbit, and vanishing orbit sum of `w_3`
  have hfoot_rot : ∀ (θ : ℝ) (j : ZMod n) (E : TableLeg),
      rot (θ + 2 * Real.pi * (j.val : ℝ) / (n : ℝ)) * T.foot E =
        rot (θ + 2 * Real.pi * ((idx E + j).val : ℝ) / (n : ℝ)) := by
    intro θ j E
    rw [T.foot_eq_radius_smul_unitFoot E, hr, one_smul, hidx E]
    have hmod : (((idx E + j).val : ℤ) : ℤ) ≡ (idx E).val + j.val [ZMOD (n : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]; simp
    rcases Int.modEq_iff_dvd.mp hmod.symm with ⟨q, hq⟩
    have hdiff : θ + 2 * Real.pi * ((idx E + j).val : ℝ) / (n : ℝ) =
        (θ + 2 * Real.pi * (j.val : ℝ) / (n : ℝ)) +
          2 * Real.pi * ((idx E).val : ℝ) / (n : ℝ) + (q : ℝ) * (2 * Real.pi) := by
      have hq' : ((idx E + j).val : ℝ) - ((idx E).val + (j.val : ℝ)) = (n : ℝ) * (q : ℝ) := by
        exact_mod_cast hq
      have hnum : 2 * Real.pi * ((idx E + j).val : ℝ) =
          2 * Real.pi * ((idx E).val : ℝ) + 2 * Real.pi * (j.val : ℝ) +
            (q : ℝ) * (2 * Real.pi) * (n : ℝ) := by
        have := congrArg (fun t ↦ 2 * Real.pi * t) hq'
        linarith
      field_simp [hn_pos.ne']
      linarith
    conv_rhs => rw [hdiff, rot_add, rot_add]
    have hq1 : rot ((q : ℝ) * (2 * Real.pi)) = 1 := by
      rw [rot_eq, show (((q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
        (q : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    rw [hq1, mul_one]
  have hF0_zero : ∀ θ : ℝ, T.idealWobble g₁ θ = 0 := by
    intro θ
    obtain ⟨a₀, p, haff⟩ := haffine θ
    have hfoot0 : ∀ E : TableLeg, rot θ * T.foot E =
        rot (θ + 2 * Real.pi * ((idx E).val : ℝ) / (n : ℝ)) := by
      intro E
      have h := hfoot_rot θ 0 E
      simpa using h
    rw [RigidTable.idealWobble_apply]
    have hsum_v : ∑ E : TableLeg, T.cWeight E • (rot θ * T.foot E) = 0 := by
      have h1 : ∑ E : TableLeg, T.cWeight E • (rot θ * T.foot E) =
          rot θ * ∑ E : TableLeg, (T.cWeight E : ℂ) * T.unitFoot E := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun E _ ↦ by
          rw [T.foot_eq_radius_smul_unitFoot E, hr, one_smul, Complex.real_smul]; ring
      rw [h1, T.sum_cWeight_mul_unitFoot, mul_zero]
    have hval : ∀ E : TableLeg, g₁ (rot θ * T.foot E) =
        a₀ + inner ℝ p (rot θ * T.foot E) := fun E ↦ by
      rw [hfoot0 E]; exact haff (idx E)
    simp_rw [hval, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, T.sum_cWeight, zero_mul,
      zero_add]
    have hinner : ∑ E : TableLeg, T.cWeight E * inner ℝ p (rot θ * T.foot E) =
        inner ℝ p (∑ E : TableLeg, T.cWeight E • (rot θ * T.foot E)) := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun E _ ↦ (real_inner_smul_right _ _ _).symm
    rw [hinner, hsum_v, inner_zero_right]
  have horbit_sum : ∀ θ : ℝ,
      ∑ j : ZMod n, T.thirdOrderWobble g₁ (θ + 2 * Real.pi * (j.val : ℝ) / (n : ℝ)) = 0 := by
    intro θ
    obtain ⟨a₀, p, haff⟩ := haffine θ
    have hq0_const : ∀ j : ZMod n,
        T.idealTilt g₁ (θ + 2 * Real.pi * (j.val : ℝ) / (n : ℝ)) = p := by
      intro j
      symm
      refine T.eq_idealTilt_of_inner ?_ ?_
      · rw [hfoot_rot θ j .A, hfoot_rot θ j .C, haff (idx .A + j), haff (idx .C + j),
          real_inner_comm, inner_sub_right]
        ring
      · rw [hfoot_rot θ j .B, hfoot_rot θ j .D, haff (idx .B + j), haff (idx .D + j),
          real_inner_comm, inner_sub_right]
        ring
    let G : ZMod n → ℝ := fun i ↦
      inner ℝ (gradC g₁ (rot (θ + 2 * Real.pi * (i.val : ℝ) / (n : ℝ)))) p *
        inner ℝ (rot (θ + 2 * Real.pi * (i.val : ℝ) / (n : ℝ))) p
    have hrew : ∀ j : ZMod n,
        T.thirdOrderWobble g₁ (θ + 2 * Real.pi * (j.val : ℝ) / (n : ℝ)) =
          -(1 / 2) * ∑ E : TableLeg, T.cWeight E * G (idx E + j) := fun j ↦ by
      rw [RigidTable.thirdOrderWobble_eq, hq0_const j]
      congr 1
      refine Finset.sum_congr rfl fun E _ ↦ by rw [hfoot_rot θ j E]; simp only [G]; ring
    simp_rw [hrew, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hshift : ∀ E : TableLeg, ∑ j : ZMod n, G (idx E + j) = ∑ i : ZMod n, G i := fun E ↦
      Fintype.sum_equiv (Equiv.addLeft (idx E)) _ _ fun _ ↦ rfl
    have : ∑ E : TableLeg, ∑ j : ZMod n, T.cWeight E * G (idx E + j) =
        (∑ E : TableLeg, T.cWeight E) * ∑ i : ZMod n, G i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun E _ ↦ by rw [← Finset.mul_sum, hshift E]
    rw [this, T.sum_cWeight, zero_mul, mul_zero]
  have horbit_range : ∀ θ : ℝ,
      ∑ j ∈ Finset.range n, T.thirdOrderWobble g₁ (θ + 2 * Real.pi * (j : ℝ) / (n : ℝ)) = 0 := by
    intro θ
    have heq : ∑ j ∈ Finset.range n,
        T.thirdOrderWobble g₁ (θ + 2 * Real.pi * (j : ℝ) / (n : ℝ)) =
        ∑ j : ZMod n, T.thirdOrderWobble g₁ (θ + 2 * Real.pi * (j.val : ℝ) / (n : ℝ)) := by
      refine Finset.sum_bij (fun j _ ↦ (j : ZMod n)) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro a ha b hb hab
        rw [Finset.mem_range] at ha hb
        have := congrArg ZMod.val hab
        rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this
      · intro b _
        exact ⟨b.val, Finset.mem_range.mpr b.val_lt, ZMod.natCast_zmod_val b⟩
      · intro j hj
        rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)]
    rw [heq, horbit_sum θ]
  refine ⟨hF0_zero, horbit_range, fun ⟨θ₀, hθ₀⟩ ↦ ?_⟩
  -- Find `θ₁, θ₂` where `w_3` is strictly positive and strictly negative
  have hsign : (∃ θ₁ : ℝ, 0 < T.thirdOrderWobble g₁ θ₁) ∧
      (∃ θ₂ : ℝ, T.thirdOrderWobble g₁ θ₂ < 0) := by
    have hsum0 := horbit_sum θ₀
    have hw0_pos_or_neg : 0 < T.thirdOrderWobble g₁ θ₀ ∨ T.thirdOrderWobble g₁ θ₀ < 0 :=
      lt_or_gt_of_ne (Ne.symm hθ₀)
    have hval0 : T.thirdOrderWobble g₁ (θ₀ + 2 * Real.pi * ((0 : ZMod n).val : ℝ) / (n : ℝ)) =
        T.thirdOrderWobble g₁ θ₀ := by simp
    constructor
    · rcases hw0_pos_or_neg with hpos | hneg
      · exact ⟨θ₀, hpos⟩
      · by_contra hall
        push Not at hall
        have hlt : ∑ j : ZMod n,
            T.thirdOrderWobble g₁ (θ₀ + 2 * Real.pi * (j.val : ℝ) / (n : ℝ)) < 0 := by
          refine Finset.sum_lt_sum (fun j _ ↦ hall _) ⟨0, Finset.mem_univ 0, by rwa [hval0]⟩
          |> lt_of_lt_of_eq <| by simp
        linarith
    · rcases hw0_pos_or_neg with hpos | hneg
      · by_contra hall
        push Not at hall
        have hgt : 0 < ∑ j : ZMod n,
            T.thirdOrderWobble g₁ (θ₀ + 2 * Real.pi * (j.val : ℝ) / (n : ℝ)) := by
          have := Finset.sum_lt_sum (f := fun _ : ZMod n ↦ (0 : ℝ))
            (g := fun j : ZMod n ↦ T.thirdOrderWobble g₁ (θ₀ + 2 * Real.pi * (j.val : ℝ) / (n : ℝ)))
            (fun j _ ↦ hall _) ⟨0, Finset.mem_univ 0, by rwa [hval0]⟩
          simpa using this
        linarith
      · exact ⟨θ₀, hneg⟩
  obtain ⟨⟨θ₁, hw₁⟩, ⟨θ₂, hw₂⟩⟩ := hsign
  -- Extract compact uniform bounds `L₁, M₁, P` for `g₁` on `closedBall 0 1`
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  have hne_cb : (Metric.closedBall (0 : ℂ) 1).Nonempty :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hgrad_cont : ContinuousOn (fun z : ℂ ↦ ‖gradC g₁ z‖) (Metric.closedBall (0 : ℂ) 1) := by
    refine ContinuousOn.congr (f := fun z : ℂ ↦ ‖fderiv ℝ g₁ z‖) ?_ (fun z _ ↦ norm_gradC_eq g₁ z)
    intro z hz
    exact ((hg₁_cd z hz).fderiv_right
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousAt.norm.continuousWithinAt
  have hD2_cont : ContinuousOn (fun z : ℂ ↦ ‖fderiv ℝ (fderiv ℝ g₁) z‖)
      (Metric.closedBall (0 : ℂ) 1) := by
    intro z hz
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ g₁) z :=
      (hg₁_cd z hz).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have h2 : ContinuousAt (fderiv ℝ (fderiv ℝ g₁)) z :=
      (h1.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt
    exact h2.norm.continuousWithinAt
  obtain ⟨zL, _, hzL⟩ := hcomp.exists_isMaxOn hne_cb hgrad_cont
  obtain ⟨zM, _, hzM⟩ := hcomp.exists_isMaxOn hne_cb hD2_cont
  set L₁ : ℝ := ‖gradC g₁ zL‖
  set M₁ : ℝ := ‖fderiv ℝ (fderiv ℝ g₁) zM‖
  have hL₁_nn : 0 ≤ L₁ := norm_nonneg _
  have hM₁_nn : 0 ≤ M₁ := norm_nonneg _
  have hgrad_le : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖gradC g₁ z‖ ≤ L₁ := fun z hz ↦ hzL hz
  have hD2_le : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖fderiv ℝ (fderiv ℝ g₁) z‖ ≤ M₁ :=
    fun z hz ↦ hzM hz
  let L₁_nn : NNReal := ⟨L₁, hL₁_nn⟩
  have hg₁_lip : LipschitzOnWith L₁_nn g₁ (Metric.closedBall 0 1) :=
    lipschitzOn_closedBall_of_gradC_le
      (fun z hz ↦ (hg₁_cd z hz).differentiableAt (by norm_num)) hgrad_le
  have hP_le : ∀ θ : ℝ, ‖T.idealTilt g₁ θ‖ ≤ L₁ * T.K := by
    intro θ
    have hg1_ext : LipschitzWith L₁_nn (radialExtend g₁) := lipschitzWith_radialExtend hg₁_lip
    have h1 := T.norm_hoverMap_le hg1_ext θ (by rw [norm_zero]; norm_num)
    have heq : T.hoverMap (radialExtend g₁) θ 0 = T.idealTilt g₁ θ := by
      simp only [RigidTable.idealTilt_eq, RigidTable.hoverMap_eq]
      have hfh : ∀ E : TableLeg, radialExtend g₁ (footHoriz (rot θ * T.foot E) 0) =
          g₁ (footHoriz (rot θ * T.foot E) 0) := fun E ↦ by
        apply radialExtend_eq_self
        simp [footHoriz_eq, tiltShift_eq, T.norm_foot, hr]
      simp_rw [hfh]
    rwa [heq] at h1
  set P : ℝ := L₁ * T.K
  have hP_nn : 0 ≤ P := mul_nonneg hL₁_nn T.K_pos.le
  obtain ⟨_, C, hC⟩ := T.thirdOrderRem_div_pow_five_monotone_and_tendsto hL₁_nn hM₁_nn le_rfl
    hP_nn le_rfl
  set m : ℝ := min (T.thirdOrderWobble g₁ θ₁) (-T.thirdOrderWobble g₁ θ₂)
  have hm_pos : 0 < m := lt_min hw₁ (neg_pos.mpr hw₂)
  -- Pick `ε₀ > 0` so that for `0 < ε ≤ ε₀`: `T.SmallL (ε * L₁)` AND `R(ε) < ε³ * m`!
  have hR_small : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      T.thirdOrderRem L₁ M₁ 0 P 0 ε / ε ^ 5 < (|C| + 1) := by
    have hlt : C < |C| + 1 := by linarith [le_abs_self C]
    exact hC.eventually (gt_mem_nhds hlt)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hR_small
  obtain ⟨δ₁, hδ₁, hR_lt⟩ := hR_small
  set M_L : ℝ := L₁ + 1
  set c1 : ℝ := 1 / (2 * M_L * T.K)
  set c2 : ℝ := Real.sqrt (Real.sqrt 3 * T.dMin / (8 * T.radius)) / (M_L * T.K)
  set c3 : ℝ := Real.sqrt (m / (2 * (|C| + 1)))
  have hc1_pos : 0 < c1 := by have := T.K_pos; positivity
  have hc2_pos : 0 < c2 := by have := T.K_pos; have := T.radius_pos; have := T.dMin_pos; positivity
  have hc3_pos : 0 < c3 := by positivity
  set ε₀ : ℝ := min (δ₁ / 2) (min c1 (min c2 c3))
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (lt_min hc1_pos (lt_min hc2_pos hc3_pos))
  refine ⟨ε₀, hε₀_pos, fun ε hε hε_le ↦ ?_⟩
  have hε_δ : ε < δ₁ := lt_of_le_of_lt (hε_le.trans (min_le_left _ _)) (by linarith)
  have hε_c1 : ε ≤ c1 := hε_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_c2 : ε ≤ c2 :=
    hε_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε_c3 : ε ≤ c3 :=
    hε_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let Lε : NNReal := ⟨ε * L₁, by positivity⟩
  have hgε_lip : LipschitzWith Lε (radialExtend (fun z ↦ ε * g₁ z)) := by
    refine lipschitzWith_radialExtend ?_
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have h1 := hg₁_lip.dist_le_mul x hx y hy
    simp only [Real.dist_eq, Lε] at h1 ⊢
    rw [← mul_sub, abs_mul, abs_of_pos hε]
    calc
      ε * |g₁ x - g₁ y| ≤ ε * (L₁ * dist x y) := mul_le_mul_of_nonneg_left h1 hε.le
      _ = ε * L₁ * dist x y := by ring
  have hLε_small : T.SmallL Lε := by
    have hK := T.K_pos; have hrad := T.radius_pos; have hd := T.dMin_pos
    have hL1_lt : L₁ < M_L := by simp [M_L]
    refine ⟨NNReal.coe_nonneg Lε, ?_, ?_⟩
    · have h1 : ε * M_L * T.K ≤ 1 / 2 := by
        have := (le_div_iff₀ (show 0 < 2 * M_L * T.K by positivity)).mp hε_c1; linarith
      change (ε * L₁) * T.K ≤ 1 / 2; nlinarith
    · have hsq : (ε * M_L * T.K) ^ 2 ≤ Real.sqrt 3 * T.dMin / (8 * T.radius) := by
        have h1 : ε * M_L * T.K ≤ Real.sqrt (Real.sqrt 3 * T.dMin / (8 * T.radius)) := by
          have := (le_div_iff₀ (show 0 < M_L * T.K by positivity)).mp hε_c2; linarith
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        rwa [Real.sq_sqrt (by positivity)] at h2
      have h3 : ((Lε : ℝ) * T.K) ^ 2 ≤ (ε * M_L * T.K) ^ 2 := by
        have : (Lε : ℝ) * T.K ≤ ε * M_L * T.K := by change (ε * L₁) * T.K ≤ _; nlinarith
        exact pow_le_pow_left₀ (by positivity) this 2
      have h4 : (4 / Real.sqrt 3) * (T.radius / T.dMin) * ((Lε : ℝ) * T.K) ^ 2 ≤
          (4 / Real.sqrt 3) * (T.radius / T.dMin) * (Real.sqrt 3 * T.dMin / (8 * T.radius)) := by
        gcongr; exact h3.trans hsq
      have h5 : (4 / Real.sqrt 3) * (T.radius / T.dMin) *
          (Real.sqrt 3 * T.dMin / (8 * T.radius)) = 1 / 2 := by
        have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hsq3, hrad.ne', hd.ne']; ring
      linarith
  have hR_lt_m : T.thirdOrderRem L₁ M₁ 0 P 0 ε < ε ^ 3 * m := by
    have hdiv_lt : T.thirdOrderRem L₁ M₁ 0 P 0 ε / ε ^ 5 < |C| + 1 :=
      hR_lt ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε]; exact hε_δ, hε⟩
    have hR_le : T.thirdOrderRem L₁ M₁ 0 P 0 ε < (|C| + 1) * ε ^ 5 :=
      (div_lt_iff₀ (by positivity)).mp hdiv_lt
    have hε2_le : ε ^ 2 ≤ m / (2 * (|C| + 1)) := by
      have h1 := pow_le_pow_left₀ hε.le hε_c3 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hmul : (|C| + 1) * ε ^ 2 ≤ m / 2 := by
      have := (le_div_iff₀ (show 0 < 2 * (|C| + 1) by positivity)).mp hε2_le; linarith
    have h5 : (|C| + 1) * ε ^ 5 ≤ ε ^ 3 * (m / 2) := by
      calc
        (|C| + 1) * ε ^ 5 = ε ^ 3 * ((|C| + 1) * ε ^ 2) := by ring
        _ ≤ ε ^ 3 * (m / 2) := mul_le_mul_of_nonneg_left hmul (by positivity)
    have hpos3 : 0 < ε ^ 3 * m := by positivity
    linarith
  have happ : ∀ θ : ℝ, |T.wobbleAC (radialExtend (fun z ↦ ε * g₁ z)) hgε_lip hLε_small θ -
      ε ^ 3 * T.thirdOrderWobble g₁ θ| ≤ T.thirdOrderRem L₁ M₁ 0 P 0 ε := by
    intro θ
    have h := T.abs_wobbleAC_sub_thirdOrder_le hr (g₃ := fun _ ↦ 0) hgε_lip hLε_small hε hL₁_nn
      hM₁_nn le_rfl hP_nn le_rfl (by change ε * L₁ = ε * L₁ + ε ^ 3 * 0; ring)
      (fun z hz ↦ by
        rw [radialExtend_eq_self _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)]
        ring)
      hg₁_cd hgrad_le hD2_le (fun _ _ _ _ ↦ by simp) hP_le
      (fun θ' ↦ by simp [RigidTable.idealTilt_eq, RigidTable.hoverMap_eq, solve2_eq]) θ
    have hF3 : T.idealWobble (fun _ ↦ 0) θ = 0 := by simp [RigidTable.idealWobble_apply]
    simpa only [hF0_zero θ, hF3, mul_zero, sub_zero, add_zero] using h
  have hwAC_pos : 0 < T.wobbleAC (radialExtend (fun z ↦ ε * g₁ z)) hgε_lip hLε_small θ₁ := by
    have h := abs_sub_le_iff.mp (happ θ₁)
    have hm1 : m ≤ T.thirdOrderWobble g₁ θ₁ := min_le_left _ _
    have : ε ^ 3 * m ≤ ε ^ 3 * T.thirdOrderWobble g₁ θ₁ :=
      mul_le_mul_of_nonneg_left hm1 (by positivity)
    linarith
  have hwAC_neg : T.wobbleAC (radialExtend (fun z ↦ ε * g₁ z)) hgε_lip hLε_small θ₂ < 0 := by
    have h := abs_sub_le_iff.mp (happ θ₂)
    have hm2 : m ≤ -T.thirdOrderWobble g₁ θ₂ := min_le_right _ _
    have : ε ^ 3 * m ≤ -(ε ^ 3 * T.thirdOrderWobble g₁ θ₂) := by
      have := mul_le_mul_of_nonneg_left hm2 (by positivity : 0 ≤ ε ^ 3); linarith
    linarith
  have hzero : ∃ θ : ℝ, T.wobbleAC (radialExtend (fun z ↦ ε * g₁ z)) hgε_lip hLε_small θ = 0 := by
    rcases le_total θ₁ θ₂ with h12 | h21
    · obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc' h12
        (T.continuous_wobbleAC hgε_lip hLε_small).continuousOn ⟨hwAC_neg.le, hwAC_pos.le⟩
      exact ⟨θ, hθ⟩
    · obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc h21
        (T.continuous_wobbleAC hgε_lip hLε_small).continuousOn ⟨hwAC_neg.le, hwAC_pos.le⟩
      exact ⟨θ, hθ⟩
  obtain ⟨θ, hθ⟩ := hzero
  obtain ⟨q, c, hground⟩ := (T.four_feet_iff_wobbleAC_eq_zero hgε_lip hLε_small θ).1.mpr hθ
  exact ⟨θ, q, c, hground⟩

/-- **Corollary 5.5** (`wobbly28.tex`, lines 881–886): for the hexagonal table (`r = 1`, feet at
`0, π/3, 2π/3, π`) and any `C^2` function `g₁` on a neighborhood of the closed unit disc, if
`F_0^{(1)} ≢ 0` or (`F_0^{(1)} ≡ 0` and `w_3 ≢ 0`), then the table can be stabilized on the
radially extended terrain `ε g₁` for all sufficiently small `ε > 0`. -/
theorem hexagonalRigidTable_thirdOrder_stabilization {g₁ : ℂ → ℝ}
    (hg₁_cd : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 g₁ z)
    (hnondeg : (∃ θ₀ : ℝ, hexagonalRigidTable.idealWobble g₁ θ₀ ≠ 0) ∨
      ((∀ θ : ℝ, hexagonalRigidTable.idealWobble g₁ θ = 0) ∧
        ∃ θ₀ : ℝ, hexagonalRigidTable.thirdOrderWobble g₁ θ₀ ≠ 0)) :
    ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      hexagonalRigidTable.CanBeStabilized (radialExtend (fun z ↦ ε * g₁ z)) := by
  obtain ⟨hnd, _, _, _⟩ := hexagonalRigidTable_params
  rcases hnondeg with hF0_ne | ⟨hF0_zero, hw3_ne⟩
  · -- Case 1: `F_0^{(1)} ≢ 0` → apply Corollary 4.11 to `radialExtend g₁`!
    have hcomp : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
    have hne_cb : (Metric.closedBall (0 : ℂ) 1).Nonempty :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    have hgrad_cont : ContinuousOn (fun z : ℂ ↦ ‖gradC g₁ z‖) (Metric.closedBall (0 : ℂ) 1) := by
      refine ContinuousOn.congr (f := fun z : ℂ ↦ ‖fderiv ℝ g₁ z‖) ?_ (fun z _ ↦ norm_gradC_eq g₁ z)
      intro z hz
      exact ((hg₁_cd z hz).fderiv_right
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousAt.norm.continuousWithinAt
    obtain ⟨zL, _, hzL⟩ := hcomp.exists_isMaxOn hne_cb hgrad_cont
    let L₁_nn : NNReal := ⟨‖gradC g₁ zL‖, norm_nonneg _⟩
    have hg₁_ext : LipschitzWith L₁_nn (radialExtend g₁) :=
      lipschitzWith_radialExtend (lipschitzOn_closedBall_of_gradC_le
        (fun z hz ↦ (hg₁_cd z hz).differentiableAt (by norm_num)) fun z hz ↦ hzL hz)
    have hF0_ext : ∀ θ : ℝ, hexagonalRigidTable.idealWobble (radialExtend g₁) θ =
        hexagonalRigidTable.idealWobble g₁ θ := by
      intro θ
      simp only [RigidTable.idealWobble_apply]
      refine Finset.sum_congr rfl fun E _ ↦ ?_
      rw [radialExtend_eq_self g₁ (by
        simp [hexagonalRigidTable.norm_foot, show hexagonalRigidTable.radius = 1 from rfl])]
    obtain ⟨ε₀, hε₀, hstab⟩ := hexagonalRigidTable.exists_stabilized_of_idealWobble_ne_zero hg₁_ext
      (by rcases hF0_ne with ⟨θ₀, hθ₀⟩; exact ⟨θ₀, by rwa [hF0_ext]⟩)
    refine ⟨ε₀, hε₀, fun ε hε hε_le ↦ ?_⟩
    have heq : radialExtend (fun z ↦ ε * g₁ z) = fun z ↦ ε * radialExtend g₁ z := by
      funext z; simp [radialExtend_eq]
    rw [heq]
    exact hstab ε hε hε_le
  · -- Case 2: `F_0^{(1)} ≡ 0` and `w_3 ≢ 0` → show `γ̂` is supported in `𝒦_6` and apply Prop 5.4!
    have hsupp : ∀ k : ℤ, unitCircleFourier g₁ k ≠ 0 →
        (6 : ℤ) ∣ k ∨ (6 : ℤ) ∣ (k - 1) ∨ (6 : ℤ) ∣ (k + 1) := by
      intro k hk
      -- Compute the `k`-th Fourier coefficient of `F_0^{(1)}`: it is `-m(k) * γ̂(k)`!
      have hmul0 : hexagonalRigidTable.modeMultiplier k * unitCircleFourier g₁ k = 0 := by
        have hF_int : ∫ θ in (0 : ℝ)..2 * Real.pi,
            (hexagonalRigidTable.idealWobble g₁ θ : ℂ) * rot (-(k * θ)) = 0 := by
          simp [hF0_zero]
        have hper_g : Function.Periodic (fun θ : ℝ ↦ (g₁ (rot θ) : ℂ) * rot (-(k * θ)))
            (2 * Real.pi) := by
          intro θ
          dsimp only
          rw [rot_add_two_pi]
          have h1 : rot (-(k * (θ + 2 * Real.pi))) = rot (-(k * θ)) := by
            rw [show -(k * (θ + 2 * Real.pi)) = -(k * θ) + ((-k : ℤ) : ℝ) * (2 * Real.pi) by
              push_cast; ring, rot_add]
            have h2 : rot (((-k : ℤ) : ℝ) * (2 * Real.pi)) = 1 := by
              rw [rot_eq, show ((((-k : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
                ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
                Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
            rw [h2, mul_one]
          rw [h1]
        have hshift_E : ∀ E : TableLeg,
            ∫ θ in (0 : ℝ)..2 * Real.pi, (g₁ (rot θ * hexagonalRigidTable.foot E) : ℂ) *
              rot (-(k * θ)) =
            hexagonalRigidTable.unitFoot E ^ k *
              ∫ φ in (0 : ℝ)..2 * Real.pi, (g₁ (rot φ) : ℂ) * rot (-(k * φ)) := by
          intro E
          set α := Complex.arg (hexagonalRigidTable.unitFoot E)
          have hu_eq : hexagonalRigidTable.unitFoot E = rot α := by
            have h := Complex.norm_mul_exp_arg_mul_I (hexagonalRigidTable.unitFoot E)
            rw [hexagonalRigidTable.norm_unitFoot E, Complex.ofReal_one, one_mul] at h
            exact h.symm
          have hfoot_eq : hexagonalRigidTable.foot E = rot α := by
            rw [hexagonalRigidTable.foot_eq_radius_smul_unitFoot E,
              show hexagonalRigidTable.radius = 1 from rfl, one_smul, hu_eq]
          have hpow : rot α ^ k = rot (k * α) := by
            rw [rot_eq, rot_eq, ← Complex.exp_int_mul]; congr 1; push_cast; ring
          rw [hu_eq, hpow, ← intervalIntegral.integral_const_mul]
          calc
            ∫ θ in (0 : ℝ)..2 * Real.pi, (g₁ (rot θ * hexagonalRigidTable.foot E) : ℂ) *
                rot (-(k * θ))
              = ∫ θ in (0 : ℝ)..2 * Real.pi, rot (k * α) *
                  ((g₁ (rot (θ + α)) : ℂ) * rot (-(k * (θ + α)))) := by
                  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
                  rw [hfoot_eq, ← rot_add]
                  have hr1 : rot (k * α) * rot (-(k * (θ + α))) = rot (-(k * θ)) := by
                    rw [← rot_add]; congr 1; ring
                  linear_combination (g₁ (rot (θ + α)) : ℂ) * hr1.symm
            _ = rot (k * α) * ∫ θ in (0 : ℝ)..2 * Real.pi,
                  (g₁ (rot (θ + α)) : ℂ) * rot (-(k * (θ + α))) :=
                  intervalIntegral.integral_const_mul _ _
            _ = rot (k * α) * ∫ φ in (0 + α)..(2 * Real.pi + α),
                  (g₁ (rot φ) : ℂ) * rot (-(k * φ)) := by
                  congr 1
                  exact intervalIntegral.integral_comp_add_right
                    (fun φ : ℝ ↦ (g₁ (rot φ) : ℂ) * rot (-(k * φ))) α
            _ = rot (k * α) * ∫ φ in (0 : ℝ)..2 * Real.pi,
                  (g₁ (rot φ) : ℂ) * rot (-(k * φ)) := by
                  congr 1
                  rw [zero_add, add_comm (2 * Real.pi) α]
                  simpa using hper_g.intervalIntegral_add_eq α 0
            _ = ∫ φ in (0 : ℝ)..2 * Real.pi,
                  rot (k * α) * ((g₁ (rot φ) : ℂ) * rot (-(k * φ))) :=
                  (intervalIntegral.integral_const_mul _ _).symm
        have hcont_E : ∀ E : TableLeg, Continuous (fun θ : ℝ ↦
            (hexagonalRigidTable.cWeight E : ℂ) *
              ((g₁ (rot θ * hexagonalRigidTable.foot E) : ℂ) * rot (-(k * θ)))) := by
          intro E
          have hrot_c : Continuous rot :=
            Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
          have hrot_k : Continuous (fun θ : ℝ ↦ rot (-(k * θ))) :=
            hrot_c.comp (continuous_const.mul continuous_id).neg
          have hg_c : Continuous (fun θ : ℝ ↦ g₁ (rot θ * hexagonalRigidTable.foot E)) := by
            rw [continuous_iff_continuousAt]
            intro θ
            have hmem : rot θ * hexagonalRigidTable.foot E ∈ Metric.closedBall (0 : ℂ) 1 := by
              rw [Metric.mem_closedBall, dist_zero_right, norm_rot_mul,
                hexagonalRigidTable.norm_foot, show hexagonalRigidTable.radius = 1 from rfl]
            exact ContinuousAt.comp (g := g₁) (hg₁_cd _ hmem).continuousAt
              (hrot_c.mul continuous_const).continuousAt
          exact continuous_const.mul ((Complex.continuous_ofReal.comp hg_c).mul hrot_k)
        have hsum_int : ∫ θ in (0 : ℝ)..2 * Real.pi,
            (hexagonalRigidTable.idealWobble g₁ θ : ℂ) * rot (-(k * θ)) =
            -hexagonalRigidTable.modeMultiplier k *
              ∫ φ in (0 : ℝ)..2 * Real.pi, (g₁ (rot φ) : ℂ) * rot (-(k * φ)) := by
          have huniv : (Finset.univ : Finset TableLeg) = {.A, .B, .C, .D} := rfl
          let termE : TableLeg → ℝ → ℂ := fun E θ ↦ (hexagonalRigidTable.cWeight E : ℂ) *
            ((g₁ (rot θ * hexagonalRigidTable.foot E) : ℂ) * rot (-(k * θ)))
          have hrew : (fun θ : ℝ ↦ (hexagonalRigidTable.idealWobble g₁ θ : ℂ) * rot (-(k * θ))) =
              fun θ ↦ termE .A θ + (termE .B θ + (termE .C θ + termE .D θ)) := by
            funext θ
            simp only [RigidTable.idealWobble_apply, huniv, Finset.sum_insert, Finset.mem_insert,
              Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true, Finset.sum_singleton,
              termE]
            push_cast; ring
          have hi : ∀ E : TableLeg, IntervalIntegrable (termE E) MeasureTheory.volume 0
              (2 * Real.pi) := fun E ↦ (hcont_E E).intervalIntegrable _ _
          have hsum4 : ∫ θ in (0 : ℝ)..2 * Real.pi,
              (termE .A θ + (termE .B θ + (termE .C θ + termE .D θ))) =
              ∑ E : TableLeg, ∫ θ in (0 : ℝ)..2 * Real.pi, termE E θ := by
            rw [intervalIntegral.integral_add (hi .A) ((hi .B).add ((hi .C).add (hi .D))),
              intervalIntegral.integral_add (hi .B) ((hi .C).add (hi .D)),
              intervalIntegral.integral_add (hi .C) (hi .D), huniv]
            simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
              or_self, not_false_eq_true, Finset.sum_singleton]
          rw [hrew, hsum4]
          simp_rw [termE, intervalIntegral.integral_const_mul, hshift_E, ← mul_assoc,
            ← Finset.sum_mul, hexagonalRigidTable.sum_cWeight_mul_unitFoot_zpow]
        rw [hsum_int] at hF_int
        have h2pi : (2 * Real.pi : ℝ) ≠ 0 := (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
        rw [unitCircleFourier, Complex.real_smul]
        have : hexagonalRigidTable.modeMultiplier k *
            ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi, (g₁ (rot φ) : ℂ) * rot (-(k * φ))) =
            -((2 * Real.pi : ℂ)⁻¹) * (-hexagonalRigidTable.modeMultiplier k *
              ∫ φ in (0 : ℝ)..2 * Real.pi, (g₁ (rot φ) : ℂ) * rot (-(k * φ))) := by
          push_cast; ring
        rw [this, hF_int, mul_zero]
      have hmk0 : hexagonalRigidTable.modeMultiplier k = 0 :=
        (mul_eq_zero.mp hmul0).resolve_right hk
      -- Reduce `k` modulo 6: `m(k) = m((k : ZMod 6).val)`
      let s : ZMod 6 := (k : ZMod 6)
      have hm_eq : hexagonalRigidTable.modeMultiplier k =
          hexagonalRigidTable.modeMultiplier (s.val : ℤ) := by
        have hmod : k ≡ (s.val : ℤ) [ZMOD ((6 : ℕ) : ℤ)] := by
          rw [← ZMod.intCast_eq_intCast_iff]; simp [s]
        rcases Int.modEq_iff_dvd.mp hmod.symm with ⟨q, hq⟩
        have h6 : ∀ E : TableLeg, hexagonalRigidTable.unitFoot E ^ (6 : ℤ) = 1 := by
          intro E
          rcases hnd.1 with ⟨_, idx, hidx⟩
          rw [hidx E, rot_eq, ← Complex.exp_int_mul]
          have harg6 : ((6 : ℤ) : ℂ) *
              (((2 * Real.pi * ((idx E).val : ℝ) / ((6 : ℕ) : ℝ)) : ℝ) * Complex.I) =
              ((idx E).val : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
          rw [harg6, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
        simp only [RigidTable.modeMultiplier_eq]
        congr 1; refine Finset.sum_congr rfl fun E _ ↦ ?_
        rw [show k = (s.val : ℤ) + 6 * q by push_cast at hq; linarith,
          zpow_add₀ (hexagonalRigidTable.unitFoot_ne_zero E), zpow_mul, h6 E, one_zpow, mul_one]
      rw [hm_eq] at hmk0
      have hs_cases : s = 0 ∨ s = 1 ∨ s = -1 := by
        by_contra h
        push Not at h
        exact hnd.2 s h.1 h.2.1 h.2.2 hmk0
      rcases hs_cases with hs0 | hs1 | hsm1
      · left; exact (ZMod.intCast_zmod_eq_zero_iff_dvd k 6).mp hs0
      · right; left
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (k - 1) 6).mp
          (by push_cast; exact sub_eq_zero.mpr hs1)
      · right; right
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (k + 1) 6).mp (by
          push_cast; exact add_eq_zero_iff_eq_neg.mpr hsm1)
    exact (hexagonalRigidTable.rational_thirdOrder_orbit_sum rfl hnd.1 hg₁_cd hsupp).2.2 hw3_ne

end Papers.arxiv_2004_09260
