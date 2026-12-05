module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Hennig, "Localised time-periodic
   solutions of discrete nonlinear Klein-Gordon systems with convex on-site potentials",
   arXiv:2011.09738 (v1), https://arxiv.org/abs/2011.09738v1. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09738.Potential
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Ring.Units

/-!
# Spatial Dispersion Relation, Lattice Shift Operators, and Spatial Plancherel Identity

This module formalizes the linear phonon dispersion relation (`\omega^2(k)`), non-resonance
condition (`eq:As`), spatial `ℓ^2(ℤ)` shift operators and mode-wise spectral inversion (`A_m^{-1}`),
and the spatial Fourier transform and Plancherel identity (`eq:FTspatial`, `eq:norml2`) from Dirk
Hennig, *Localised time-periodic solutions of discrete nonlinear Klein-Gordon systems with convex
on-site potentials* (`arXiv:2011.09738v1`, lines 109–260).

All declarations live strictly inside `namespace Papers.arxiv_2011_09738`.
-/

namespace Papers.arxiv_2011_09738

open Real Complex Filter Topology ENNReal MeasureTheory
open scoped NNReal ComplexConjugate InnerProductSpace

noncomputable section

public section

/-! ### 1. Dispersion Relation and Non-Resonance Condition (`eq:As`) -/

/-- Oscillation period `T = 2 * π / Ω` for angular frequency `Ω` (`main.tex:142`). -/
@[expose] def period (Ω : ℝ) : ℝ :=
  2 * Real.pi / Ω

lemma period_pos {Ω : ℝ} (hΩ : 0 < Ω) : 0 < period Ω := by
  unfold period
  positivity

/-- Squared phonon dispersion relation `ω^2(k) = 1 + 4 * κ * sin^2(k / 2)` (`main.tex:115`). -/
@[expose] def phononDispersionSq (κ k : ℝ) : ℝ :=
  1 + 4 * κ * (Real.sin (k / 2)) ^ 2

@[simp]
lemma phononDispersionSq_apply (κ k : ℝ) :
    phononDispersionSq κ k = 1 + 4 * κ * (Real.sin (k / 2)) ^ 2 := rfl

/-- Fourier symbol `ν_m(k) = -Ω^2 * m^2 + ω^2(k)` of the linear wave-lattice operator `M`
(`main.tex:229`). -/
@[expose] def fourierMultiplier (Ω κ : ℝ) (m : ℤ) (k : ℝ) : ℝ :=
  -Ω ^ 2 * (m : ℝ) ^ 2 + phononDispersionSq κ k

@[simp]
lemma fourierMultiplier_apply (Ω κ : ℝ) (m : ℤ) (k : ℝ) :
    fourierMultiplier Ω κ m k = -Ω ^ 2 * (m : ℝ) ^ 2 + phononDispersionSq κ k := rfl

private lemma int_sq_ge_one {m : ℤ} (hm : m ≠ 0) : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
  have h1 : (1 : ℤ) ≤ m ^ 2 := by
    rcases lt_trichotomy m 0 with hneg | rfl | hpos
    · nlinarith
    · exact absurd rfl hm
    · nlinarith
  exact_mod_cast h1

/-- Phonon band bounds `1 ≤ ω^2(k) ≤ 1 + 4 * κ` for `0 ≤ κ` (`main.tex:115-118`). -/
theorem phononDispersionSq_bounds {κ : ℝ} (hκ : 0 ≤ κ) (k : ℝ) :
    1 ≤ phononDispersionSq κ k ∧ phononDispersionSq κ k ≤ 1 + 4 * κ := by
  rw [phononDispersionSq_apply]
  have h0 : 0 ≤ (Real.sin (k / 2)) ^ 2 := sq_nonneg _
  have h1 : (Real.sin (k / 2)) ^ 2 ≤ 1 := Real.sin_sq_le_one (k / 2)
  exact ⟨by nlinarith, by nlinarith⟩

/-- Linearized plane-wave dispersion relation (`main.tex:110-116`):
`q_n(t) = exp(i(k n - ω t))` satisfies the linearized lattice equation
`q̈_n = κ (q_{n+1} - 2 q_n + q_{n-1}) - q_n` iff `ω ^ 2 = phononDispersionSq κ k`. -/
theorem phonon_plane_wave_complex (κ k ω : ℝ) (n : ℤ) (t : ℝ) :
    let q : ℤ → ℝ → ℂ := fun j s => Complex.exp (Complex.I * ↑(k * (j : ℝ) - ω * s))
    deriv (deriv (q n)) t = κ * (q (n + 1) t - 2 * q n t + q (n - 1) t) - q n t ↔
      ω ^ 2 = phononDispersionSq κ k := by
  intro q
  have hd1 : ∀ s : ℝ, HasDerivAt (q n) (-Complex.I * (ω : ℂ) * q n s) s := by
    intro s
    have harg : HasDerivAt (fun x : ℝ => Complex.I * ↑(k * (n : ℝ) - ω * x))
        (-Complex.I * (ω : ℂ)) s := by
      have hlin : HasDerivAt (fun x : ℝ => k * (n : ℝ) - ω * x) (0 - ω * 1) s :=
        (hasDerivAt_const s (k * (n : ℝ))).sub ((hasDerivAt_id s).const_mul ω)
      have hlin' : HasDerivAt (fun x : ℝ => k * (n : ℝ) - ω * x) (-ω) s := by
        simpa only [zero_sub, mul_one] using hlin
      convert (hlin'.ofReal_comp).const_mul Complex.I using 1
      push_cast
      ring
    convert harg.cexp using 1
    simp only [q]
    ring
  have hd1_eq : deriv (q n) = fun s => -Complex.I * (ω : ℂ) * q n s :=
    funext fun s => (hd1 s).deriv
  have hd2 : HasDerivAt (deriv (q n)) (-(ω : ℂ) ^ 2 * q n t) t := by
    rw [hd1_eq]
    convert (hd1 t).const_mul (-Complex.I * (ω : ℂ)) using 1
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    ring_nf
    rw [hI2]
    ring
  have hcos_id : Complex.exp (Complex.I * ↑k) + Complex.exp (-Complex.I * ↑k) =
      ↑(2 * Real.cos k) := by
    have hp : Complex.exp (↑k * Complex.I) + Complex.exp (-↑k * Complex.I) =
        2 * Complex.cos ↑k := by
      rw [Complex.cos]
      ring
    have h1 : Complex.I * ↑k = ↑k * Complex.I := mul_comm _ _
    have h2 : -Complex.I * ↑k = -↑k * Complex.I := by ring
    rw [h1, h2, hp, ← Complex.ofReal_cos]
    push_cast
    ring
  have hcos_sin : (1 : ℝ) - Real.cos k = 2 * (Real.sin (k / 2)) ^ 2 := by
    have hk : k = 2 * (k / 2) := by ring
    conv_lhs => rw [hk, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (k / 2)]
  have hexp_p : q (n + 1) t = Complex.exp (Complex.I * ↑k) * q n t := by
    simp only [q, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hexp_m : q (n - 1) t = Complex.exp (-Complex.I * ↑k) * q n t := by
    simp only [q, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hrhs : (κ : ℂ) * (q (n + 1) t - 2 * q n t + q (n - 1) t) - q n t =
      (-(phononDispersionSq κ k : ℂ)) * q n t := by
    rw [hexp_p, hexp_m]
    have hreal : κ * (2 * Real.cos k - 2) - 1 = -(1 + 4 * κ * (Real.sin (k / 2)) ^ 2) := by
      calc
        κ * (2 * Real.cos k - 2) - 1 = -2 * κ * (1 - Real.cos k) - 1 := by ring
        _ = -2 * κ * (2 * (Real.sin (k / 2)) ^ 2) - 1 := by rw [hcos_sin]
        _ = -(1 + 4 * κ * (Real.sin (k / 2)) ^ 2) := by ring
    have hcoef : (κ : ℂ) * (↑(2 * Real.cos k) - 2) - 1 =
        (-((1 + 4 * κ * (Real.sin (k / 2)) ^ 2 : ℝ) : ℂ)) := by
      exact_mod_cast hreal
    calc
      (κ : ℂ) * (Complex.exp (Complex.I * ↑k) * q n t - 2 * q n t +
          Complex.exp (-Complex.I * ↑k) * q n t) - q n t
          = ((κ : ℂ) * (Complex.exp (Complex.I * ↑k) + Complex.exp (-Complex.I * ↑k) - 2) - 1) *
              q n t := by ring
      _ = ((κ : ℂ) * (↑(2 * Real.cos k) - 2) - 1) * q n t := by rw [hcos_id]
      _ = (-((1 + 4 * κ * (Real.sin (k / 2)) ^ 2 : ℝ) : ℂ)) * q n t := by rw [hcoef]
      _ = (-(phononDispersionSq κ k : ℂ)) * q n t := by
            simp only [phononDispersionSq_apply]
  rw [hd2.deriv, hrhs]
  have hne : q n t ≠ 0 := Complex.exp_ne_zero _
  rw [mul_left_inj' hne]
  constructor
  · intro h
    have hcast : ((ω ^ 2 : ℝ) : ℂ) = ((phononDispersionSq κ k : ℝ) : ℂ) := by
      push_cast
      exact neg_inj.mp h
    exact Complex.ofReal_injective hcast
  · intro h
    rw [← Complex.ofReal_pow, h]

/-- Real plane-wave solutions `q_n(t) = cos(k n - ω t)` satisfy the linearized lattice ODE
`eq:system` (`V = harmonicPotential`) whenever `ω ^ 2 = phononDispersionSq κ k`. -/
theorem phonon_plane_wave_real {κ k ω : ℝ} (hω : ω ^ 2 = phononDispersionSq κ k) :
    IsClassicalLatticeSolution harmonicPotential κ
      (fun n t => Real.cos (k * (n : ℝ) - ω * t)) := by
  rw [isClassicalLatticeSolution_iff]
  intro n
  have hc2 : ContDiff ℝ 2 (fun t : ℝ => Real.cos (k * (n : ℝ) - ω * t)) :=
    Real.contDiff_cos.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  refine ⟨hc2, fun t => ?_⟩
  have hd1 : ∀ s : ℝ, HasDerivAt (fun x : ℝ => Real.cos (k * (n : ℝ) - ω * x))
      (ω * Real.sin (k * (n : ℝ) - ω * s)) s := by
    intro s
    have hlin : HasDerivAt (fun x : ℝ => k * (n : ℝ) - ω * x) (0 - ω * 1) s :=
      (hasDerivAt_const s (k * (n : ℝ))).sub ((hasDerivAt_id s).const_mul ω)
    refine ((Real.hasDerivAt_cos (k * (n : ℝ) - ω * s)).comp s hlin).congr_deriv ?_
    ring
  have hd1_eq : deriv (fun x : ℝ => Real.cos (k * (n : ℝ) - ω * x)) =
      fun s => ω * Real.sin (k * (n : ℝ) - ω * s) :=
    funext fun s => (hd1 s).deriv
  have hd2 : HasDerivAt (deriv (fun x : ℝ => Real.cos (k * (n : ℝ) - ω * x)))
      (-ω ^ 2 * Real.cos (k * (n : ℝ) - ω * t)) t := by
    rw [hd1_eq]
    have hlin : HasDerivAt (fun x : ℝ => k * (n : ℝ) - ω * x) (0 - ω * 1) t :=
      (hasDerivAt_const t (k * (n : ℝ))).sub ((hasDerivAt_id t).const_mul ω)
    refine (((Real.hasDerivAt_sin (k * (n : ℝ) - ω * t)).comp t hlin).const_mul ω).congr_deriv ?_
    ring
  have hderivV : ∀ x : ℝ, deriv harmonicPotential x = x := fun x => by
    have hfn : harmonicPotential = fun y : ℝ => (1 / 2 : ℝ) * y ^ 2 := rfl
    rw [hfn]
    convert ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).deriv using 1
    ring
  have hsum_cos :
      Real.cos (k * ((n + 1 : ℤ) : ℝ) - ω * t) + Real.cos (k * ((n - 1 : ℤ) : ℝ) - ω * t) =
        2 * Real.cos k * Real.cos (k * (n : ℝ) - ω * t) := by
    have h1 : k * ((n + 1 : ℤ) : ℝ) - ω * t = (k * (n : ℝ) - ω * t) + k := by push_cast; ring
    have h2 : k * ((n - 1 : ℤ) : ℝ) - ω * t = (k * (n : ℝ) - ω * t) - k := by push_cast; ring
    rw [h1, h2, Real.cos_add (k * (n : ℝ) - ω * t) k, Real.cos_sub (k * (n : ℝ) - ω * t) k]
    ring
  have hcos_sin : (1 : ℝ) - Real.cos k = 2 * (Real.sin (k / 2)) ^ 2 := by
    have hk : k = 2 * (k / 2) := by ring
    conv_lhs => rw [hk, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (k / 2)]
  rw [hd2.deriv, discreteLaplacian_apply, hderivV, hω, phononDispersionSq_apply]
  have hcos_eq : Real.cos k = 1 - 2 * (Real.sin (k / 2)) ^ 2 := by linarith
  have hdiff_cos :
      Real.cos (k * ((n + 1 : ℤ) : ℝ) - ω * t) - 2 * Real.cos (k * (n : ℝ) - ω * t) +
          Real.cos (k * ((n - 1 : ℤ) : ℝ) - ω * t) =
        (2 * Real.cos k - 2) * Real.cos (k * (n : ℝ) - ω * t) := by
    linarith [hsum_cos]
  rw [hdiff_cos, hcos_eq]
  ring

/-- Non-resonance against the phonon spectrum (`main.tex:117-118`):
when `0 ≤ κ` and `Ω ^ 2 > 1 + 4 * κ`, `Ω` avoids every subharmonic `|ω(k)| / m`. -/
theorem nonresonant_phonon_frequency {Ω κ : ℝ} (hκ : 0 ≤ κ)
    (hΩ : 1 + 4 * κ < Ω ^ 2) (k : ℝ) (m : ℕ+) :
    Ω ≠ Real.sqrt (phononDispersionSq κ k) / (m : ℝ) := by
  intro heq
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast m.2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hmul : Ω * (m : ℝ) = Real.sqrt (phononDispersionSq κ k) := by
    rw [heq, div_mul_cancel₀ _ hm_pos.ne']
  have hsq : (Ω * (m : ℝ)) ^ 2 = phononDispersionSq κ k := by
    rw [hmul, Real.sq_sqrt (by linarith [(phononDispersionSq_bounds hκ k).1])]
  have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hband := (phononDispersionSq_bounds hκ k).2
  nlinarith [sq_nonneg Ω]

/-- Strict negativity of `ν_m(k)` for `m ≠ 0` above the phonon band `Ω^2 > 1 + 4 * κ`
(`eq:As`). -/
theorem fourierMultiplier_neg {Ω κ : ℝ} (hκ : 0 ≤ κ) (hΩ : 1 + 4 * κ < Ω ^ 2)
    {m : ℤ} (hm : m ≠ 0) (k : ℝ) :
    fourierMultiplier Ω κ m k < 0 := by
  rw [fourierMultiplier_apply]
  have hm_sq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := int_sq_ge_one hm
  have hΩ_pos : 0 < Ω ^ 2 := by linarith
  have hband := (phononDispersionSq_bounds hκ k).2
  nlinarith

/-- Non-vanishing of `ν_m(k)` for all `m ∈ ℤ` when `0 ≤ κ` and `Ω^2 > 1 + 4 * κ`
(`main.tex:232`). -/
theorem fourierMultiplier_ne_zero {Ω κ : ℝ} (hκ : 0 ≤ κ) (hΩ : 1 + 4 * κ < Ω ^ 2)
    (m : ℤ) (k : ℝ) :
    fourierMultiplier Ω κ m k ≠ 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [fourierMultiplier_apply]
    simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add]
    linarith [(phononDispersionSq_bounds hκ k).1]
  · exact (fourierMultiplier_neg hκ hΩ hm k).ne

/-- Sharp upper bound on `1 / |ν_m(k)|` for `m ≠ 0` (`main.tex:251-255`, `eq:FcN`):
`1 / |ν_m(k)| ≤ 1 / (m^2 * (Ω^2 - (1 + 4 * κ))) ≤ 1 / (Ω^2 - (1 + 4 * κ))`. -/
theorem inv_fourierMultiplier_bound {Ω κ : ℝ} (hκ : 0 ≤ κ) (hΩ : 1 + 4 * κ < Ω ^ 2)
    {m : ℤ} (hm : m ≠ 0) (k : ℝ) :
    1 / |fourierMultiplier Ω κ m k| ≤ 1 / ((m : ℝ) ^ 2 * (Ω ^ 2 - (1 + 4 * κ))) ∧
    1 / ((m : ℝ) ^ 2 * (Ω ^ 2 - (1 + 4 * κ))) ≤ 1 / (Ω ^ 2 - (1 + 4 * κ)) := by
  have hm_sq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := int_sq_ge_one hm
  have hgap : 0 < Ω ^ 2 - (1 + 4 * κ) := sub_pos.mpr hΩ
  have hmgap : 0 < (m : ℝ) ^ 2 * (Ω ^ 2 - (1 + 4 * κ)) := by positivity
  have hneg : fourierMultiplier Ω κ m k < 0 := fourierMultiplier_neg hκ hΩ hm k
  have habs : (m : ℝ) ^ 2 * (Ω ^ 2 - (1 + 4 * κ)) ≤ |fourierMultiplier Ω κ m k| := by
    rw [abs_of_neg hneg, fourierMultiplier_apply]
    have hband := (phononDispersionSq_bounds hκ k).2
    nlinarith
  refine ⟨one_div_le_one_div_of_le hmgap habs, one_div_le_one_div_of_le hgap ?_⟩
  nlinarith

/-! ### 2. Spatial `ℓ^2(ℤ)` Shift Operators and Mode-Wise Spectral Inversion -/

/-- Canonical real Hilbert space `ℓ^2(ℤ)` of square-summable bi-infinite real sequences
(`eq:norm`). -/
abbrev L2Seq := lp (fun _ : ℤ => ℝ) 2

/-- Left shift operator `(L u)_n = u_{n+1}` on `ℓ^2(ℤ)`. -/
def shiftLeftL2 : L2Seq →L[ℝ] L2Seq :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun n => u (n + 1), by
        change Memℓp (fun n : ℤ => u (n + 1)) 2
        rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
        have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
        exact (Equiv.addRight (1 : ℤ)).summable_iff.mpr ((lp.memℓp u).summable hp2)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun u => by
      rw [one_mul]
      have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      refine le_of_eq (Real.rpow_left_injOn hp2.ne' (norm_nonneg _) (norm_nonneg _) ?_)
      dsimp only
      rw [lp.norm_rpow_eq_tsum hp2, lp.norm_rpow_eq_tsum hp2]
      exact (Equiv.addRight (1 : ℤ)).tsum_eq (fun n : ℤ => ‖u n‖ ^ (2 : ℝ≥0∞).toReal))

@[simp]
lemma shiftLeftL2_apply (u : L2Seq) (n : ℤ) : shiftLeftL2 u n = u (n + 1) := by
  unfold shiftLeftL2
  rw [LinearMap.mkContinuous_apply]
  rfl

lemma norm_shiftLeftL2_le : ‖shiftLeftL2‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Right shift operator `(R u)_n = u_{n-1}` on `ℓ^2(ℤ)`. -/
def shiftRightL2 : L2Seq →L[ℝ] L2Seq :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun n => u (n - 1), by
        change Memℓp (fun n : ℤ => u (n - 1)) 2
        rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
        have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
        exact (Equiv.subRight (1 : ℤ)).summable_iff.mpr ((lp.memℓp u).summable hp2)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun u => by
      rw [one_mul]
      have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      refine le_of_eq (Real.rpow_left_injOn hp2.ne' (norm_nonneg _) (norm_nonneg _) ?_)
      dsimp only
      rw [lp.norm_rpow_eq_tsum hp2, lp.norm_rpow_eq_tsum hp2]
      exact (Equiv.subRight (1 : ℤ)).tsum_eq (fun n : ℤ => ‖u n‖ ^ (2 : ℝ≥0∞).toReal))

@[simp]
lemma shiftRightL2_apply (u : L2Seq) (n : ℤ) : shiftRightL2 u n = u (n - 1) := by
  unfold shiftRightL2
  rw [LinearMap.mkContinuous_apply]
  rfl

lemma norm_shiftRightL2_le : ‖shiftRightL2‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Discrete 1D Laplacian as a bounded linear operator on `ℓ^2(ℤ)`. -/
def discreteLaplacianOp : L2Seq →L[ℝ] L2Seq :=
  shiftLeftL2 - (2 : ℝ) • ContinuousLinearMap.id ℝ L2Seq + shiftRightL2

@[simp]
lemma discreteLaplacianOp_apply (u : L2Seq) (n : ℤ) :
    discreteLaplacianOp u n = discreteLaplacian (fun j => u j) n := by
  simp only [discreteLaplacianOp, discreteLaplacian_apply, FunLike.coe_add, FunLike.coe_sub,
    FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    id_eq, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, smul_eq_mul, shiftLeftL2_apply,
    shiftRightL2_apply]

/-- Spatial operator `A_m = (1 - Ω^2 m^2) I - κ Δ_disc` on `ℓ^2(ℤ)` for temporal mode `m`. -/
def spatialModeOp (Ω κ : ℝ) (m : ℤ) : L2Seq →L[ℝ] L2Seq :=
  (1 + 2 * κ - Ω ^ 2 * (m : ℝ) ^ 2) • ContinuousLinearMap.id ℝ L2Seq -
    κ • (shiftLeftL2 + shiftRightL2)

lemma spatialModeOp_apply (Ω κ : ℝ) (m : ℤ) (u : L2Seq) (n : ℤ) :
    spatialModeOp Ω κ m u n =
      (1 - Ω ^ 2 * (m : ℝ) ^ 2) * u n - κ * discreteLaplacian (fun j => u j) n := by
  simp only [spatialModeOp, FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_add,
    ContinuousLinearMap.coe_id', Pi.sub_apply, Pi.smul_apply, Pi.add_apply, id_eq,
    lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_add, smul_eq_mul, shiftLeftL2_apply,
    shiftRightL2_apply, discreteLaplacian_apply]
  ring

private lemma spatialMode_alpha_pos {Ω κ : ℝ} (hκ : 0 ≤ κ) (hΩ : 1 + 4 * κ < Ω ^ 2)
    {m : ℤ} (hm : m ≠ 0) :
    2 * κ < Ω ^ 2 * (m : ℝ) ^ 2 - 1 - 2 * κ := by
  have hm_sq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := int_sq_ge_one hm
  have hΩ_pos : 0 < Ω ^ 2 := by linarith
  nlinarith

private lemma spatialMode_perturb_norm_lt_one {Ω κ : ℝ} (hκ : 0 ≤ κ) (hΩ : 1 + 4 * κ < Ω ^ 2)
    {m : ℤ} (hm : m ≠ 0) :
    ‖(-(κ / (Ω ^ 2 * (m : ℝ) ^ 2 - 1 - 2 * κ))) • (shiftLeftL2 + shiftRightL2)‖ < 1 := by
  set α := Ω ^ 2 * (m : ℝ) ^ 2 - 1 - 2 * κ
  have hα : 2 * κ < α := spatialMode_alpha_pos hκ hΩ hm
  have hα_pos : 0 < α := by linarith
  have hratio_nn : 0 ≤ κ / α := div_nonneg hκ hα_pos.le
  rw [norm_smul, norm_neg, Real.norm_of_nonneg hratio_nn]
  have hsum : ‖shiftLeftL2 + shiftRightL2‖ ≤ 2 :=
    (norm_add_le _ _).trans (by linarith [norm_shiftLeftL2_le, norm_shiftRightL2_le])
  calc
    (κ / α) * ‖shiftLeftL2 + shiftRightL2‖ ≤ (κ / α) * 2 := by gcongr
    _ = (2 * κ) / α := by ring
    _ < 1 := (div_lt_one hα_pos).mpr hα

/-- Bounded inverse `A_m^{-1} : ℓ^2(ℤ) →L[ℝ] ℓ^2(ℤ)` of `spatialModeOp Ω κ m` for `m ≠ 0`
constructed via the Neumann series `Units.oneSub` when `0 ≤ κ` and `Ω^2 > 1 + 4 * κ`. -/
def spatialModeInv (Ω κ : ℝ) (m : ℤ) : L2Seq →L[ℝ] L2Seq :=
  if h : 0 ≤ κ ∧ 1 + 4 * κ < Ω ^ 2 ∧ m ≠ 0 then
    (-(1 / (Ω ^ 2 * (m : ℝ) ^ 2 - 1 - 2 * κ))) •
      (↑(Units.oneSub
        ((-(κ / (Ω ^ 2 * (m : ℝ) ^ 2 - 1 - 2 * κ))) • (shiftLeftL2 + shiftRightL2))
        (spatialMode_perturb_norm_lt_one h.1 h.2.1 h.2.2))⁻¹ : L2Seq →L[ℝ] L2Seq)
  else 0

private lemma spatialModeOp_eq_neg_alpha_mul_oneSub {Ω κ : ℝ} (hκ : 0 ≤ κ)
    (hΩ : 1 + 4 * κ < Ω ^ 2) {m : ℤ} (hm : m ≠ 0) :
    let α := Ω ^ 2 * (m : ℝ) ^ 2 - 1 - 2 * κ
    let B := (-(κ / α)) • (shiftLeftL2 + shiftRightL2)
    spatialModeOp Ω κ m = (-α) • (Units.oneSub B (spatialMode_perturb_norm_lt_one hκ hΩ hm) :
      L2Seq →L[ℝ] L2Seq) := by
  intro α B
  have hα : 2 * κ < α := spatialMode_alpha_pos hκ hΩ hm
  have hα_ne : α ≠ 0 := by linarith
  ext x n
  simp only [Units.val_oneSub, B, spatialModeOp, sub_apply, smul_apply, add_apply,
    ContinuousLinearMap.id_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_add,
    Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  have hmul : (-α) * (κ / α) = -κ := by
    field_simp [hα_ne]
  have h1 : (1 + 2 * κ - Ω ^ 2 * (m : ℝ) ^ 2) * x n -
      κ * (shiftLeftL2 x n + shiftRightL2 x n) =
      (-α) * (x n - (-(κ / α)) * (shiftLeftL2 x n + shiftRightL2 x n)) := by
    calc
      (1 + 2 * κ - Ω ^ 2 * (m : ℝ) ^ 2) * x n - κ * (shiftLeftL2 x n + shiftRightL2 x n)
          = (-α) * x n + (-κ) * (shiftLeftL2 x n + shiftRightL2 x n) := by dsimp [α]; ring
      _ = (-α) * x n + ((-α) * (κ / α)) * (shiftLeftL2 x n + shiftRightL2 x n) := by rw [hmul]
      _ = (-α) * (x n - (-(κ / α)) * (shiftLeftL2 x n + shiftRightL2 x n)) := by ring
  simpa [α, div_eq_mul_inv, shiftLeftL2_apply, shiftRightL2_apply] using h1

theorem spatialModeOp_comp_inv {Ω κ : ℝ} (hκ : 0 ≤ κ) (hΩ : 1 + 4 * κ < Ω ^ 2)
    {m : ℤ} (hm : m ≠ 0) :
    (spatialModeOp Ω κ m).comp (spatialModeInv Ω κ m) = ContinuousLinearMap.id ℝ L2Seq := by
  have hcond : 0 ≤ κ ∧ 1 + 4 * κ < Ω ^ 2 ∧ m ≠ 0 := ⟨hκ, hΩ, hm⟩
  simp only [spatialModeInv, dite_eq_left_of_eq_true (eq_true hcond)]
  set α := Ω ^ 2 * (m : ℝ) ^ 2 - 1 - 2 * κ
  have hα : 2 * κ < α := spatialMode_alpha_pos hκ hΩ hm
  have hα_ne : α ≠ 0 := by linarith
  set B := (-(κ / α)) • (shiftLeftL2 + shiftRightL2)
  set u := Units.oneSub B (spatialMode_perturb_norm_lt_one hκ hΩ hm)
  have hA : spatialModeOp Ω κ m = (-α) • (u : L2Seq →L[ℝ] L2Seq) :=
    spatialModeOp_eq_neg_alpha_mul_oneSub hκ hΩ hm
  change spatialModeOp Ω κ m * (-(1 / α)) • (↑u⁻¹ : L2Seq →L[ℝ] L2Seq) = 1
  rw [hA, mul_smul_comm, smul_mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, smul_smul]
  have hsc : -(1 / α) * (-α) = 1 := by field_simp [hα_ne]
  rw [hsc, one_smul]

theorem spatialModeInv_comp_op {Ω κ : ℝ} (hκ : 0 ≤ κ) (hΩ : 1 + 4 * κ < Ω ^ 2)
    {m : ℤ} (hm : m ≠ 0) :
    (spatialModeInv Ω κ m).comp (spatialModeOp Ω κ m) = ContinuousLinearMap.id ℝ L2Seq := by
  have hcond : 0 ≤ κ ∧ 1 + 4 * κ < Ω ^ 2 ∧ m ≠ 0 := ⟨hκ, hΩ, hm⟩
  simp only [spatialModeInv, dite_eq_left_of_eq_true (eq_true hcond)]
  set α := Ω ^ 2 * (m : ℝ) ^ 2 - 1 - 2 * κ
  have hα : 2 * κ < α := spatialMode_alpha_pos hκ hΩ hm
  have hα_ne : α ≠ 0 := by linarith
  set B := (-(κ / α)) • (shiftLeftL2 + shiftRightL2)
  set u := Units.oneSub B (spatialMode_perturb_norm_lt_one hκ hΩ hm)
  have hA : spatialModeOp Ω κ m = (-α) • (u : L2Seq →L[ℝ] L2Seq) :=
    spatialModeOp_eq_neg_alpha_mul_oneSub hκ hΩ hm
  change (-(1 / α)) • (↑u⁻¹ : L2Seq →L[ℝ] L2Seq) * spatialModeOp Ω κ m = 1
  rw [hA, smul_mul_assoc, mul_smul_comm, ← Units.val_mul, inv_mul_cancel, Units.val_one, smul_smul]
  have hsc : -(1 / α) * -α = 1 := by field_simp [hα_ne]
  rw [hsc, one_smul]

@[simp]
lemma spatialModeOp_spatialModeInv {Ω κ : ℝ} (hκ : 0 ≤ κ) (hΩ : 1 + 4 * κ < Ω ^ 2)
    {m : ℤ} (hm : m ≠ 0) (u : L2Seq) :
    spatialModeOp Ω κ m (spatialModeInv Ω κ m u) = u :=
  DFunLike.congr_fun (spatialModeOp_comp_inv hκ hΩ hm) u

@[simp]
lemma spatialModeInv_spatialModeOp {Ω κ : ℝ} (hκ : 0 ≤ κ) (hΩ : 1 + 4 * κ < Ω ^ 2)
    {m : ℤ} (hm : m ≠ 0) (u : L2Seq) :
    spatialModeInv Ω κ m (spatialModeOp Ω κ m u) = u :=
  DFunLike.congr_fun (spatialModeInv_comp_op hκ hΩ hm) u

/-- Sharp operator norm bound on `spatialModeInv Ω κ m` for `m ≠ 0` (`main.tex:251-255`, `eq:FcN`):
`‖A_m^{-1}‖ ≤ 1 / (m^2 * (Ω^2 - (1 + 4 * κ))) ≤ 1 / (Ω^2 - (1 + 4 * κ))`. -/
theorem norm_spatialModeInv_le {Ω κ : ℝ} (hκ : 0 ≤ κ) (hΩ : 1 + 4 * κ < Ω ^ 2)
    {m : ℤ} (hm : m ≠ 0) :
    ‖spatialModeInv Ω κ m‖ ≤ 1 / ((m : ℝ) ^ 2 * (Ω ^ 2 - (1 + 4 * κ))) ∧
    1 / ((m : ℝ) ^ 2 * (Ω ^ 2 - (1 + 4 * κ))) ≤ 1 / (Ω ^ 2 - (1 + 4 * κ)) := by
  have hcond : 0 ≤ κ ∧ 1 + 4 * κ < Ω ^ 2 ∧ m ≠ 0 := ⟨hκ, hΩ, hm⟩
  simp only [spatialModeInv, dite_eq_left_of_eq_true (eq_true hcond)]
  set α := Ω ^ 2 * (m : ℝ) ^ 2 - 1 - 2 * κ
  have hα : 2 * κ < α := spatialMode_alpha_pos hκ hΩ hm
  have hα_pos : 0 < α := by linarith
  set B := (-(κ / α)) • (shiftLeftL2 + shiftRightL2)
  have hB_lt : ‖B‖ < 1 := spatialMode_perturb_norm_lt_one hκ hΩ hm
  have hB_le : ‖B‖ ≤ (2 * κ) / α := by
    have hratio_nn : 0 ≤ κ / α := div_nonneg hκ hα_pos.le
    rw [norm_smul, norm_neg, Real.norm_of_nonneg hratio_nn]
    have hsum : ‖shiftLeftL2 + shiftRightL2‖ ≤ 2 :=
      (norm_add_le _ _).trans (by linarith [norm_shiftLeftL2_le, norm_shiftRightL2_le])
    calc
      (κ / α) * ‖shiftLeftL2 + shiftRightL2‖ ≤ (κ / α) * 2 := by gcongr
      _ = (2 * κ) / α := by ring
  have hinv_le : ‖(↑(Units.oneSub B hB_lt)⁻¹ : L2Seq →L[ℝ] L2Seq)‖ ≤ (1 - ‖B‖)⁻¹ := by
    have h1 : ‖(1 : L2Seq →L[ℝ] L2Seq)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hinv_eq : (↑(Units.oneSub B hB_lt)⁻¹ : L2Seq →L[ℝ] L2Seq) = ∑' n : ℕ, B ^ n := by
      rw [← NormedRing.inverse_one_sub B hB_lt, ← geom_series_eq_inverse B hB_lt]
    rw [hinv_eq]
    exact (tsum_geometric_le_of_norm_lt_one B hB_lt).trans (by linarith)
  have h1m_le : (1 - ‖B‖)⁻¹ ≤ α / (α - 2 * κ) := by
    have hpos2 : 0 < 1 - (2 * κ) / α := sub_pos.mpr ((div_lt_one hα_pos).mpr hα)
    have hstep : (1 - ‖B‖)⁻¹ ≤ (1 - (2 * κ) / α)⁻¹ :=
      inv_anti₀ hpos2 (sub_le_sub_left hB_le 1)
    have heq : (1 - (2 * κ) / α)⁻¹ = α / (α - 2 * κ) := by
      have hne1 : α ≠ 0 := hα_pos.ne'
      have hne2 : α - 2 * κ ≠ 0 := sub_ne_zero.mpr hα.ne'
      field_simp [hne1, hne2]
    rwa [heq] at hstep
  have hm_sq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := int_sq_ge_one hm
  have hgap : 0 < Ω ^ 2 - (1 + 4 * κ) := sub_pos.mpr hΩ
  have hmgap : 0 < (m : ℝ) ^ 2 * (Ω ^ 2 - (1 + 4 * κ)) := by positivity
  rw [norm_smul, norm_neg, Real.norm_of_nonneg (one_div_nonneg.mpr hα_pos.le)]
  have hfirst : (1 / α) * ‖(↑(Units.oneSub B hB_lt)⁻¹ : L2Seq →L[ℝ] L2Seq)‖ ≤
      1 / ((m : ℝ) ^ 2 * (Ω ^ 2 - (1 + 4 * κ))) := by
    calc
      (1 / α) * ‖(↑(Units.oneSub B hB_lt)⁻¹ : L2Seq →L[ℝ] L2Seq)‖ ≤
          (1 / α) * (α / (α - 2 * κ)) := by gcongr; exact hinv_le.trans h1m_le
      _ = 1 / (α - 2 * κ) := by field_simp [hα_pos.ne', (sub_ne_zero.mpr hα.ne')]
      _ ≤ 1 / ((m : ℝ) ^ 2 * (Ω ^ 2 - (1 + 4 * κ))) := by
        refine one_div_le_one_div_of_le hmgap ?_
        dsimp [α]
        nlinarith
  refine ⟨hfirst, one_div_le_one_div_of_le hgap ?_⟩
  nlinarith

/-! ### 3. Spatial Fourier Transform and Plancherel Identity (`eq:FTspatial`) -/

/-- Complex sequence space `ℓ^2(ℤ; ℂ)`. -/
abbrev L2SeqC := lp (fun _ : ℤ => ℂ) 2

/-- Isometric complexification `ℓ^2(ℤ; ℝ) →ₗᵢ[ℝ] ℓ^2(ℤ; ℂ)`. -/
@[expose] def toComplexL2 : L2Seq →ₗᵢ[ℝ] L2SeqC where
  toLinearMap :=
    { toFun := fun u => ⟨fun n => (u n : ℂ), by
        change Memℓp (fun n : ℤ => (u n : ℂ)) 2
        rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
        have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
        simpa [Complex.norm_real] using (lp.memℓp u).summable hp2⟩
      map_add' := fun u v => by
        ext n
        exact Complex.ofReal_add (u n) (v n)
      map_smul' := fun c u => by
        ext n
        exact Complex.ofReal_mul c (u n) }
  norm_map' := fun u => by
    have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    refine Real.rpow_left_injOn hp2.ne' (norm_nonneg _) (norm_nonneg _) ?_
    dsimp only
    rw [lp.norm_rpow_eq_tsum hp2, lp.norm_rpow_eq_tsum hp2]
    simp [Complex.norm_real]

@[simp]
lemma toComplexL2_apply (u : L2Seq) (n : ℤ) : toComplexL2 u n = (u n : ℂ) := rfl

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Spatial Fourier transform `u ↦ \tilde{u}_k` in `L^2(AddCircle (2π); ℂ)` (`eq:FTspatial`,
`main.tex:198`). -/
@[expose] def spatialFourierLp (u : L2Seq) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
  (fourierBasis (T := 2 * Real.pi)).repr.symm (toComplexL2 u)

lemma spatialFourierLp_def (u : L2Seq) :
    spatialFourierLp u = (fourierBasis (T := 2 * Real.pi)).repr.symm (toComplexL2 u) := rfl

/-- Spatial Plancherel identity `(1 / 2π) ∫_0^{2π} |\tilde{u}_k|^2 dk = ‖u‖_{ℓ^2}^2`
(`eq:norml2`). -/
theorem plancherel_spatial (u : L2Seq) :
    ∫ k : AddCircle (2 * Real.pi), ‖spatialFourierLp u k‖ ^ 2 ∂AddCircle.haarAddCircle =
      ‖u‖ ^ 2 := by
  have hinner : ⟪spatialFourierLp u, spatialFourierLp u⟫_ℂ =
      ∫ k : AddCircle (2 * Real.pi), ⟪spatialFourierLp u k, spatialFourierLp u k⟫_ℂ
        ∂AddCircle.haarAddCircle := L2.inner_def _ _
  rw [inner_self_eq_norm_sq_to_K (spatialFourierLp u)] at hinner
  have hpt : ∀ k : AddCircle (2 * Real.pi),
      ⟪spatialFourierLp u k, spatialFourierLp u k⟫_ℂ =
        ((‖spatialFourierLp u k‖ ^ 2 : ℝ) : ℂ) := fun k => by
    simp
  have hφ : Integrable (fun k : AddCircle (2 * Real.pi) =>
      ⟪spatialFourierLp u k, spatialFourierLp u k⟫_ℂ) AddCircle.haarAddCircle :=
    L2.integrable_inner (𝕜 := ℂ) (spatialFourierLp u) (spatialFourierLp u)
  have hre := congrArg Complex.re hinner
  have hre2 := integral_re hφ
  change ∫ k : AddCircle (2 * Real.pi),
      (⟪spatialFourierLp u k, spatialFourierLp u k⟫_ℂ).re ∂AddCircle.haarAddCircle =
    (∫ k : AddCircle (2 * Real.pi),
      ⟪spatialFourierLp u k, spatialFourierLp u k⟫_ℂ ∂AddCircle.haarAddCircle).re at hre2
  rw [← hre2] at hre
  simp only [hpt, Complex.ofReal_re, ← RCLike.ofReal_pow] at hre
  have hnorm : ‖spatialFourierLp u‖ ^ 2 = ‖u‖ ^ 2 := by
    dsimp [spatialFourierLp]
    rw [LinearIsometryEquiv.norm_map, toComplexL2.norm_map]
  exact (hnorm.symm.trans hre).symm

end

end

end Papers.arxiv_2011_09738
