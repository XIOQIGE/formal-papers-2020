module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calin Iulian Martin, Ronald Quirchmayr,
   "Explicit and exact solutions concerning the Antarctic Circumpolar Current with variable
   density in spherical coordinates", arXiv:2010.09396 (v1), https://arxiv.org/abs/2010.09396,
   DOI: https://doi.org/10.1063/1.5120627. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2010_09396.Defs
public import Papers.arxiv_2010_09396.FreeSurfaceImplicit
public import Papers.arxiv_2010_09396.Monotonicity
public import Papers.arxiv_2010_09396.SphericalCharacteristics

/-!
# Explicit Velocity and Pressure Solutions of the Stratified ACC Euler System

Derives the continuity and partial derivatives of the characteristic forcing integral and explicit
pressure formula on the open spherical domain `(0, ∞) × (0, π)`, verifies that the explicit
azimuthal velocity and pressure satisfy the steady purely-azimuthal stratified Euler equations in
spherical coordinates, and connects the explicit solution family to the free-surface
pressure-elevation monotonicity relation.

## Main declarations

- `Papers.arxiv_2010_09396.continuousOn_charForcingIntegral`: continuity of the characteristic
  forcing integral `F(y, θ)` on `(0, ∞) × (0, π)`.
- `Papers.arxiv_2010_09396.hasDerivAt_charForcingIntegral_theta`: polar-angle derivative
  `∂_θ F(y, θ)` of the characteristic forcing integral.
- `Papers.arxiv_2010_09396.integral_deriv_charForcingIntegral`: change-of-variables identity
  converting the `y`-integral of `∂_θ F(y, θ)` into a radial integral of `g ρ_θ + H_r`.
- `Papers.arxiv_2010_09396.hasDerivAt_explicitPressure_r`,
  `Papers.arxiv_2010_09396.hasDerivAt_explicitPressure_theta`: exact radial and polar partial
  derivatives `p_r` and `p_θ` of the explicit pressure formula.
- `Papers.arxiv_2010_09396.explicitSolutions_satisfy_characteristicPDE`: verification that
  `U(r, θ) = F(r sin θ) + r sin θ · F(r sin θ, θ)` solves the first-order transport PDE.
- `Papers.arxiv_2010_09396.explicitSolutions_satisfy_azimuthalEuler`: verification that the
  explicit azimuthal velocity `w` and explicit pressure `p` solve the steady purely-azimuthal
  stratified Euler equations.
- `Papers.arxiv_2010_09396.explicitSolutions_satisfy_surfaceDerivRelation`: end-to-end
  derivation of the free-surface pressure-elevation ODE along `r = (1 + h(θ)) R`.

## Source correspondence

- `continuousOn_charForcingIntegral`, `hasDerivAt_charForcingIntegral_theta`,
  `integral_deriv_charForcingIntegral`: regularity and differentiation of `F(y, θ)` with respect
  to `θ` (`ACCdensity_final.tex`, Section 3.1, Eq. (3.24), lines 462–470).
- `hasDerivAt_explicitPressure_r`, `hasDerivAt_explicitPressure_theta`: pressure partial
  derivatives (Eqs. (3.21)–(3.22)).
- `explicitSolutions_satisfy_characteristicPDE`: reduced transport PDE (Eq. (3.8)).
- `explicitSolutions_satisfy_azimuthalEuler`: exact solution of the steady purely-azimuthal
  stratified Euler system (Eqs. (2.7), (3.20), (3.27)).
- `explicitSolutions_satisfy_surfaceDerivRelation`: free-surface derivative relation (Eq. (4.1)).
-/

public section

namespace Papers.arxiv_2010_09396

section ExplicitSolutions

private lemma charRadius_unit_half_cosh_charEndTime {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    (Real.exp (charEndTime θ) + Real.exp (-charEndTime θ)) / 2 = 1 / Real.sin θ := by
  have h1 : charRadius 1 θ (charEndTime θ) = 1 := charRadius_charEndTime 1 hθ0 hθπ
  rw [charRadius_def] at h1
  have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)
  field_simp at h1 ⊢
  linarith

private lemma continuous_charAngle : Continuous charAngle := by
  have heq : charAngle = fun s : ℝ ↦
      Real.arccos ((1 - Real.exp (2 * s)) / (1 + Real.exp (2 * s))) := by
    ext s
    rw [charAngle_def]
  rw [heq]
  refine Real.continuous_arccos.comp
    ((continuous_const.sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).div
      (continuous_const.add
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      (fun s ↦ ?_))
  have hpos : 0 < Real.exp (2 * s) := Real.exp_pos (2 * s)
  linarith

private lemma hasDerivAt_intervalIntegral_right_of_continuousOn {f : ℝ → ℝ} {s : Set ℝ} {a b : ℝ}
    (hs : IsOpen s) (hab : Set.uIcc a b ⊆ s) (hb : b ∈ s) (hf : ContinuousOn f s) :
    HasDerivAt (fun x ↦ ∫ t in a..x, f t) (f b) b :=
  intervalIntegral.integral_hasDerivAt_right
    (hf.mono hab).intervalIntegrable
    (hf.stronglyMeasurableAtFilter hs b hb)
    (hf.continuousAt (hs.mem_nhds hb))

/-- Continuity of the characteristic forcing integral `(y, θ) ↦ F(y, θ)` on `(0, ∞) × (0, π)`
whenever `ρ_θ` and `H_r` are continuous on `(0, ∞) × (0, π)`. -/
theorem continuousOn_charForcingIntegral {g : ℝ} {ρθ Hr : ℝ → ℝ → ℝ}
    (hρθ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ρθ p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioo 0 Real.pi))
    (hHr_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Hr p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioo 0 Real.pi)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ charForcingIntegral g ρθ Hr p.1 p.2)
      (Set.Ioi 0 ×ˢ Set.Ioo 0 Real.pi) := by
  let D : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.Ioo 0 Real.pi
  let ψ : ℝ × ℝ → ℝ → ℝ := fun p s ↦
    g * ρθ (p.1 * (Real.exp s + Real.exp (-s)) / 2) (charAngle s) +
      Hr (p.1 * (Real.exp s + Real.exp (-s)) / 2) (charAngle s)
  have hmap_cont : Continuous fun q : (ℝ × ℝ) × ℝ ↦
      (q.1.1 * (Real.exp q.2 + Real.exp (-q.2)) / 2, charAngle q.2) :=
    (((continuous_fst.comp continuous_fst).mul
        ((Real.continuous_exp.comp continuous_snd).add
          (Real.continuous_exp.comp continuous_snd.neg))).div_const 2).prodMk
      (continuous_charAngle.comp continuous_snd)
  have hmap_maps : Set.MapsTo
      (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1 * (Real.exp q.2 + Real.exp (-q.2)) / 2, charAngle q.2))
      (D ×ˢ Set.univ) D := by
    rintro ⟨⟨y, θ⟩, s⟩ ⟨⟨hy, _⟩, _⟩
    refine ⟨?_, charAngle_mem_Ioo s⟩
    change 0 < y * (Real.exp s + Real.exp (-s)) / 2
    have hy0 : 0 < y := hy
    positivity
  have hψ_cont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ ψ q.1 q.2) (D ×ˢ Set.univ) :=
    (continuousOn_const.mul (hρθ_cont.comp hmap_cont.continuousOn hmap_maps)).add
      (hHr_cont.comp hmap_cont.continuousOn hmap_maps)
  have hψ_slice : ∀ p ∈ D, Continuous (ψ p) := by
    intro p hp
    have hcomp := hψ_cont.comp_continuous (continuous_const.prodMk continuous_id)
      (fun s ↦ ⟨hp, Set.mem_univ s⟩)
    exact hcomp
  intro p₀ hp₀
  rcases p₀ with ⟨y₀, θ₀⟩
  rcases hp₀ with ⟨hy₀, hθ₀_lo, hθ₀_hi⟩
  change 0 < y₀ at hy₀
  change 0 < θ₀ at hθ₀_lo
  change θ₀ < Real.pi at hθ₀_hi
  have hcont_at : ContinuousAt (fun p : ℝ × ℝ ↦ charForcingIntegral g ρθ Hr p.1 p.2) (y₀, θ₀) := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let δp : ℝ := min (y₀ / 2) (min (θ₀ / 2) ((Real.pi - θ₀) / 2))
    have hδp : 0 < δp := lt_min (half_pos hy₀)
      (lt_min (half_pos hθ₀_lo) (half_pos (sub_pos.mpr hθ₀_hi)))
    let Kp : Set (ℝ × ℝ) := Set.Icc (y₀ - δp) (y₀ + δp) ×ˢ Set.Icc (θ₀ - δp) (θ₀ + δp)
    have hKp_sub : Kp ⊆ D := by
      rintro ⟨y, θ⟩ ⟨⟨hy1, _⟩, ⟨hθ1, hθ2⟩⟩
      dsimp only at hy1 hθ1 hθ2
      have h1 : δp ≤ y₀ / 2 := min_le_left _ _
      have h2 : δp ≤ θ₀ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have h3 : δp ≤ (Real.pi - θ₀) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      exact ⟨by change 0 < y; linarith, ⟨by linarith, by linarith⟩⟩
    have hp₀_Kp : (y₀, θ₀) ∈ Kp := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    let s₀ : ℝ := charEndTime θ₀
    let Rs : ℝ := |s₀| + 1
    let Ks : Set ℝ := Set.Icc (-Rs) Rs
    have hRs_pos : 0 < Rs := by dsimp [Rs]; positivity
    have h0_Ks : (0 : ℝ) ∈ Ks := ⟨by linarith, by linarith⟩
    have hs₀_Ks : s₀ ∈ Ks := by
      dsimp [Ks, Rs]
      rcases abs_le.mp (le_refl |s₀|) with ⟨hlo, hhi⟩
      exact ⟨by linarith, by linarith⟩
    let K : Set ((ℝ × ℝ) × ℝ) := Kp ×ˢ Ks
    have hK_compact : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
    have hK_ne : K.Nonempty := ⟨((y₀, θ₀), 0), hp₀_Kp, h0_Ks⟩
    have hK_sub : K ⊆ D ×ˢ Set.univ := Set.prod_mono hKp_sub (Set.subset_univ _)
    obtain ⟨qM, _, hmax⟩ := hK_compact.exists_isMaxOn hK_ne (hψ_cont.norm.mono hK_sub)
    let M : ℝ := ‖ψ qM.1 qM.2‖ + 1
    have hM_pos : 0 < M := by dsimp [M]; positivity
    have huc := Metric.uniformContinuousOn_iff.mp
      (hK_compact.uniformContinuousOn_of_continuous (hψ_cont.mono hK_sub))
    obtain ⟨η₁, hη₁, hclose⟩ := huc (ε / (2 * Rs)) (div_pos hε (by positivity))
    have hf_cont : ContinuousAt (fun p : ℝ × ℝ ↦ charEndTime p.2) (y₀, θ₀) :=
      (hasDerivAt_charEndTime hθ₀_lo hθ₀_hi).continuousAt.comp continuousAt_snd
    obtain ⟨η₂, hη₂, hf_close⟩ :=
      Metric.continuousAt_iff.mp hf_cont (min 1 (ε / (2 * M)))
        (lt_min one_pos (div_pos hε (by positivity)))
    refine ⟨min δp (min η₁ η₂), lt_min hδp (lt_min hη₁ hη₂), fun p hp ↦ ?_⟩
    have hp_δp : dist p (y₀, θ₀) < δp := lt_of_lt_of_le hp (min_le_left _ _)
    have hp_η₁ : dist p (y₀, θ₀) < η₁ :=
      lt_of_lt_of_le hp (le_trans (min_le_right _ _) (min_le_left _ _))
    have hp_η₂ : dist p (y₀, θ₀) < η₂ :=
      lt_of_lt_of_le hp (le_trans (min_le_right _ _) (min_le_right _ _))
    have hp_Kp : p ∈ Kp := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt] at hp_δp
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hp_D : p ∈ D := hKp_sub hp_Kp
    have hp₀_D : (y₀, θ₀) ∈ D := hKp_sub hp₀_Kp
    have hf_dist : |charEndTime p.2 - s₀| < min 1 (ε / (2 * M)) := by
      simpa [Real.dist_eq, s₀] using hf_close hp_η₂
    have hf_Ks : charEndTime p.2 ∈ Ks := by
      have h1 : |charEndTime p.2 - s₀| < 1 := lt_of_lt_of_le hf_dist (min_le_left _ _)
      rcases abs_lt.mp h1 with ⟨hl, hr⟩
      rcases abs_le.mp (le_refl |s₀|) with ⟨hsl, hsr⟩
      exact ⟨by dsimp [Rs]; linarith, by dsimp [Rs]; linarith⟩
    have hsplit : charForcingIntegral g ρθ Hr p.1 p.2 - charForcingIntegral g ρθ Hr y₀ θ₀ =
        (∫ s in (0 : ℝ)..s₀, (ψ p s - ψ (y₀, θ₀) s)) +
        (∫ s in s₀..charEndTime p.2, ψ p s) := by
      rw [charForcingIntegral_def, charForcingIntegral_def]
      have hi1 : IntervalIntegrable (ψ p) MeasureTheory.volume 0 s₀ :=
        (hψ_slice p hp_D).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (ψ p) MeasureTheory.volume s₀ (charEndTime p.2) :=
        (hψ_slice p hp_D).intervalIntegrable _ _
      have hi3 : IntervalIntegrable (ψ (y₀, θ₀)) MeasureTheory.volume 0 s₀ :=
        (hψ_slice (y₀, θ₀) hp₀_D).intervalIntegrable _ _
      have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have hsub := intervalIntegral.integral_sub hi1 hi3
      dsimp only [ψ, s₀] at hadj hsub ⊢
      linarith
    have hbound1 : ‖∫ s in (0 : ℝ)..s₀, (ψ p s - ψ (y₀, θ₀) s)‖ ≤ (ε / (2 * Rs)) * |s₀ - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      have hs_Ks : s ∈ Ks :=
        Set.uIcc_subset_Icc h0_Ks hs₀_Ks (Set.uIoc_subset_uIcc hs)
      have hdist_q : dist (p, s) ((y₀, θ₀), s) < η₁ := by
        simpa [Prod.dist_eq] using hp_η₁
      have hval := hclose (p, s) ⟨hp_Kp, hs_Ks⟩ ((y₀, θ₀), s) ⟨hp₀_Kp, hs_Ks⟩ hdist_q
      rw [dist_eq_norm] at hval
      exact hval.le
    have hterm1 : ‖∫ s in (0 : ℝ)..s₀, (ψ p s - ψ (y₀, θ₀) s)‖ < ε / 2 := by
      have hlt : |s₀ - 0| < Rs := by
        rw [sub_zero]
        dsimp [Rs]
        linarith
      calc ‖∫ s in (0 : ℝ)..s₀, (ψ p s - ψ (y₀, θ₀) s)‖
        _ ≤ (ε / (2 * Rs)) * |s₀ - 0| := hbound1
        _ < (ε / (2 * Rs)) * Rs := mul_lt_mul_of_pos_left hlt (div_pos hε (by positivity))
        _ = ε / 2 := by field_simp [hRs_pos.ne']
    have hbound2 : ‖∫ s in s₀..charEndTime p.2, ψ p s‖ ≤ M * |charEndTime p.2 - s₀| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      have hs_Ks : s ∈ Ks :=
        Set.uIcc_subset_Icc hs₀_Ks hf_Ks (Set.uIoc_subset_uIcc hs)
      have hle := hmax (show (p, s) ∈ K from ⟨hp_Kp, hs_Ks⟩)
      rw [Set.mem_ofPred_eq] at hle
      dsimp only [M]
      linarith [norm_nonneg (ψ p s)]
    have hterm2 : ‖∫ s in s₀..charEndTime p.2, ψ p s‖ < ε / 2 := by
      have hlt : |charEndTime p.2 - s₀| < ε / (2 * M) :=
        lt_of_lt_of_le hf_dist (min_le_right _ _)
      calc ‖∫ s in s₀..charEndTime p.2, ψ p s‖
        _ ≤ M * |charEndTime p.2 - s₀| := hbound2
        _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hlt hM_pos
        _ = ε / 2 := by field_simp [hM_pos.ne']
    rw [dist_eq_norm, hsplit]
    calc ‖(∫ s in (0 : ℝ)..s₀, (ψ p s - ψ (y₀, θ₀) s)) +
            (∫ s in s₀..charEndTime p.2, ψ p s)‖
      _ ≤ ‖∫ s in (0 : ℝ)..s₀, (ψ p s - ψ (y₀, θ₀) s)‖ +
            ‖∫ s in s₀..charEndTime p.2, ψ p s‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
      _ = ε := add_halves ε
  exact hcont_at.continuousWithinAt

/-- Polar-angle partial derivative `∂_θ F(y, θ) = (1 / sin θ) (g ρ_θ(y / sin θ, θ) +
H_r(y / sin θ, θ))` of the characteristic forcing integral on `θ ∈ (0, π)`. -/
theorem hasDerivAt_charForcingIntegral_theta {g y θ : ℝ} {ρθ Hr : ℝ → ℝ → ℝ}
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (hcont : Continuous fun s : ℝ ↦
      g * ρθ (y * (Real.exp s + Real.exp (-s)) / 2) (charAngle s) +
        Hr (y * (Real.exp s + Real.exp (-s)) / 2) (charAngle s)) :
    HasDerivAt (fun t ↦ charForcingIntegral g ρθ Hr y t)
      ((1 / Real.sin θ) * (g * ρθ (y / Real.sin θ) θ + Hr (y / Real.sin θ) θ)) θ := by
  let φ : ℝ → ℝ := fun s ↦
    g * ρθ (y * (Real.exp s + Real.exp (-s)) / 2) (charAngle s) +
      Hr (y * (Real.exp s + Real.exp (-s)) / 2) (charAngle s)
  have hint : IntervalIntegrable φ MeasureTheory.volume 0 (charEndTime θ) :=
    hcont.intervalIntegrable 0 (charEndTime θ)
  have hright : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, φ s)
      (φ (charEndTime θ)) (charEndTime θ) :=
    intervalIntegral.integral_hasDerivAt_right hint
      hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have hcomp := hright.comp θ (hasDerivAt_charEndTime hθ0 hθπ)
  have hcosh := charRadius_unit_half_cosh_charEndTime hθ0 hθπ
  have hang : charAngle (charEndTime θ) = θ := charAngle_charEndTime hθ0 hθπ
  have harg : y * (Real.exp (charEndTime θ) + Real.exp (-charEndTime θ)) / 2 =
      y / Real.sin θ := by
    calc
      y * (Real.exp (charEndTime θ) + Real.exp (-charEndTime θ)) / 2
        = y * ((Real.exp (charEndTime θ) + Real.exp (-charEndTime θ)) / 2) := by ring
      _ = y * (1 / Real.sin θ) := by rw [hcosh]
      _ = y / Real.sin θ := by ring
  refine (hcomp.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  · dsimp only [φ]
    rw [harg, hang]
    ring
  · dsimp only [Function.comp_apply, φ]
    rw [charForcingIntegral_def]

/-- Change-of-variables identity `∫_{a sin θ}^{r sin θ} ∂_θ F(y, θ) dy = ∫_a^r (g ρ_θ + H_r) dr'`
for `θ ∈ (0, π)`. -/
theorem integral_deriv_charForcingIntegral {g a r θ : ℝ} {ρθ Hr : ℝ → ℝ → ℝ}
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    (∫ y in (a * Real.sin θ)..(r * Real.sin θ),
      (1 / Real.sin θ) * (g * ρθ (y / Real.sin θ) θ + Hr (y / Real.sin θ) θ)) =
      ∫ r' in a..r, (g * ρθ r' θ + Hr r' θ) := by
  have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)
  have hsub := intervalIntegral.integral_comp_mul_right
    (f := fun y ↦ (1 / Real.sin θ) * (g * ρθ (y / Real.sin θ) θ + Hr (y / Real.sin θ) θ))
    (a := a) (b := r) hsin
  have hsimp :
      (∫ x in a..r, (1 / Real.sin θ) *
          (g * ρθ (x * Real.sin θ / Real.sin θ) θ + Hr (x * Real.sin θ / Real.sin θ) θ)) =
        (1 / Real.sin θ) * ∫ x in a..r, (g * ρθ x θ + Hr x θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [mul_div_cancel_right₀ x hsin]
  rw [hsimp] at hsub
  have hmul := congrArg (fun z ↦ Real.sin θ * z) hsub
  rw [smul_eq_mul, ← mul_assoc, mul_one_div_cancel hsin, one_mul,
    ← mul_assoc, mul_inv_cancel₀ hsin, one_mul] at hmul
  exact hmul.symm

/-- Exact radial partial derivative `p_r(r, θ)` of the explicit pressure formula (Eq. (3.21))
on `(0, ∞) × (0, π)`. -/
theorem hasDerivAt_explicitPressure_r {g a b r θ : ℝ} {ρ ρθ Hr : ℝ → ℝ → ℝ}
    {F : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    (ha : 0 < a) (hr : 0 < r)
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (hρ_cont : ContinuousOn (fun r' ↦ ρ r' θ) (Set.Ioi 0))
    (hF_cont : ContinuousOn (fun y ↦ F y / y + charForcingIntegral g ρθ Hr y θ) (Set.Ioi 0)) :
    HasDerivAt (fun r' ↦ explicitPressure g ρ ρθ Hr F H a b r' θ)
      (-g * ρ r θ + (1 / r) *
        (F (r * Real.sin θ) + r * Real.sin θ * charForcingIntegral g ρθ Hr (r * Real.sin θ) θ))
      r := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hsin : Real.sin θ ≠ 0 := ne_of_gt hsin_pos
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have har_sub : Set.uIcc a r ⊆ Set.Ioi (0 : ℝ) :=
    Set.ordConnected_Ioi.uIcc_subset ha hr
  have h1 : HasDerivAt (fun r' ↦ b - g * (∫ s in a..r', ρ s θ)) (-g * ρ r θ) r := by
    have hi := hasDerivAt_intervalIntegral_right_of_continuousOn isOpen_Ioi har_sub hr hρ_cont
    exact ((hasDerivAt_const r b).sub (hi.const_mul g)).congr_deriv (by ring)
  have h2 : HasDerivAt
      (fun r' ↦ ∫ y in (a * Real.sin θ)..(r' * Real.sin θ),
        (F y / y + charForcingIntegral g ρθ Hr y θ))
      ((F (r * Real.sin θ) / (r * Real.sin θ) +
        charForcingIntegral g ρθ Hr (r * Real.sin θ) θ) * Real.sin θ) r := by
    have hy_sub : Set.uIcc (a * Real.sin θ) (r * Real.sin θ) ⊆ Set.Ioi (0 : ℝ) :=
      Set.ordConnected_Ioi.uIcc_subset (mul_pos ha hsin_pos) (mul_pos hr hsin_pos)
    have hi := hasDerivAt_intervalIntegral_right_of_continuousOn isOpen_Ioi hy_sub
      (mul_pos hr hsin_pos) hF_cont
    have hmul : HasDerivAt (fun r' ↦ r' * Real.sin θ) (Real.sin θ) r := by
      simpa using (hasDerivAt_id r).mul_const (Real.sin θ)
    exact hi.comp r hmul
  have h3 : HasDerivAt
      (fun _ : ℝ ↦ ∫ θ' in (3 * Real.pi / 4)..θ,
        (F (a * Real.sin θ') * Real.cot θ' +
          charForcingIntegral g ρθ Hr (a * Real.sin θ') θ' * a * Real.cos θ' + H a θ'))
      0 r :=
    hasDerivAt_const r _
  refine (((h1.add h2).add h3).congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun r' ↦ ?_)
  · field_simp [hr_ne, hsin]
    ring
  · dsimp only [Pi.add_apply]
    rw [explicitPressure_def]

private lemma hasDerivAt_integral_const_bounds (u v : ℝ) {I : Set ℝ} {t₀ δ : ℝ}
    {Φ Φ' : ℝ → ℝ → ℝ}
    (hδ : 0 < δ)
    (huv : Set.uIcc u v ⊆ I)
    (hΦ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 p.2) (I ×ˢ Set.Icc (t₀ - δ) (t₀ + δ)))
    (hΦ'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Φ' p.1 p.2) (I ×ˢ Set.Icc (t₀ - δ) (t₀ + δ)))
    (hΦ_deriv : ∀ y ∈ I, ∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ),
      HasDerivAt (fun s ↦ Φ y s) (Φ' y t) t) :
    HasDerivAt (fun t ↦ ∫ y in u..v, Φ y t) (∫ y in u..v, Φ' y t₀) t₀ := by
  let K : Set (ℝ × ℝ) := Set.uIcc u v ×ˢ Set.Icc (t₀ - δ) (t₀ + δ)
  have hK : IsCompact K := isCompact_uIcc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(u, t₀), Set.left_mem_uIcc, ⟨by linarith, by linarith⟩⟩
  have hK_sub : K ⊆ I ×ˢ Set.Icc (t₀ - δ) (t₀ + δ) := Set.prod_mono huv le_rfl
  obtain ⟨⟨yM, tM⟩, _, hmax⟩ := hK.exists_isMaxOn hK_ne (hΦ'_cont.norm.mono hK_sub)
  let B : ℝ := ‖Φ' yM tM‖ + 1
  have hball : Metric.ball t₀ δ ∈ nhds t₀ := Metric.ball_mem_nhds t₀ hδ
  have hball_sub : ∀ t ∈ Metric.ball t₀ δ, t ∈ Set.Icc (t₀ - δ) (t₀ + δ) := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    exact ⟨by linarith, by linarith⟩
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun t y ↦ Φ' y t) (bound := fun _ ↦ B) hball ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hball] with t ht
    have ht_mem := hball_sub t ht
    have hslice : ContinuousOn (fun y ↦ Φ y t) (Set.uIoc u v) :=
      hΦ_cont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun y hy ↦ ⟨huv (Set.uIoc_subset_uIcc hy), ht_mem⟩)
    exact hslice.aestronglyMeasurable measurableSet_uIoc
  · have hslice0 : ContinuousOn (fun y ↦ Φ y t₀) (Set.uIcc u v) :=
      hΦ_cont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun y hy ↦ ⟨huv hy, ⟨by linarith, by linarith⟩⟩)
    exact hslice0.intervalIntegrable
  · have hslice' : ContinuousOn (fun y ↦ Φ' y t₀) (Set.uIoc u v) :=
      hΦ'_cont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun y hy ↦ ⟨huv (Set.uIoc_subset_uIcc hy), ⟨by linarith, by linarith⟩⟩)
    exact hslice'.aestronglyMeasurable measurableSet_uIoc
  · refine Filter.Eventually.of_forall fun y hy t ht ↦ ?_
    have hy' : (y, t) ∈ K := ⟨Set.uIoc_subset_uIcc hy, hball_sub t ht⟩
    have hle := hmax hy'
    rw [Set.mem_ofPred_eq] at hle
    dsimp only [B]
    linarith [norm_nonneg (Φ' y t)]
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun y hy t ht ↦ ?_
    exact hΦ_deriv y (huv (Set.uIoc_subset_uIcc hy)) t (hball_sub t ht)

private lemma hasDerivAt_integral_upper_var {I J : Set ℝ} {u₀ β' t₀ : ℝ} {β : ℝ → ℝ}
    {Φ : ℝ → ℝ → ℝ}
    (hI_open : IsOpen I) (hJ_open : IsOpen J)
    (hu₀ : u₀ ∈ I) (ht₀ : t₀ ∈ J)
    (hβ : HasDerivAt β β' t₀) (hβ0 : β t₀ = u₀)
    (hΦ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 p.2) (I ×ˢ J)) :
    HasDerivAt (fun t ↦ ∫ y in u₀..β t, Φ y t) (Φ u₀ t₀ * β') t₀ := by
  have hbase : HasDerivAt (fun t ↦ ∫ y in u₀..β t, Φ y t₀) (Φ u₀ t₀ * β') t₀ := by
    have hφ0 : ContinuousOn (fun y ↦ Φ y t₀) I :=
      hΦ_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun y hy ↦ ⟨hy, ht₀⟩)
    have hi : HasDerivAt (fun u ↦ ∫ x in u₀..u, Φ x t₀) (Φ u₀ t₀) u₀ :=
      hasDerivAt_intervalIntegral_right_of_continuousOn hI_open
        (by simpa [Set.uIcc_self] using Set.singleton_subset_iff.mpr hu₀) hu₀ hφ0
    have hi' : HasDerivAt (fun u ↦ ∫ x in u₀..u, Φ x t₀) (Φ u₀ t₀) (β t₀) := hβ0.symm ▸ hi
    exact hi'.comp t₀ hβ
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at hbase ⊢
  obtain ⟨εI, hεI, hballI⟩ := Metric.isOpen_iff.mp hI_open u₀ hu₀
  obtain ⟨εJ, hεJ, hballJ⟩ := Metric.isOpen_iff.mp hJ_open t₀ ht₀
  have hβ_cont : ContinuousAt β t₀ := hβ.continuousAt
  obtain ⟨δI, hδI, hβ_ballI⟩ := Metric.continuousAt_iff.mp hβ_cont εI hεI
  have hsmall_nhds : Metric.ball (0 : ℝ) (min δI εJ) ∈ nhds (0 : ℝ) :=
    Metric.ball_mem_nhds 0 (lt_min hδI hεJ)
  have hdiff_ev : (fun h ↦ (∫ y in u₀..β (t₀ + h), Φ y (t₀ + h)) -
      (∫ y in u₀..β t₀, Φ y t₀) - h • (Φ u₀ t₀ * β')) =ᶠ[nhds (0 : ℝ)]
      (fun h ↦ ((∫ y in u₀..β (t₀ + h), Φ y t₀) -
        (∫ y in u₀..β t₀, Φ y t₀) - h • (Φ u₀ t₀ * β')) +
        (∫ y in u₀..β (t₀ + h), (Φ y (t₀ + h) - Φ y t₀))) := by
    filter_upwards [hsmall_nhds] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have ht_mem : t₀ + h ∈ J := hballJ (by
      rw [Metric.mem_ball, Real.dist_eq]
      simpa using lt_of_lt_of_le hh (min_le_right _ _))
    have hβ_mem : β (t₀ + h) ∈ Metric.ball u₀ εI := by
      rw [Metric.mem_ball, ← hβ0]
      exact hβ_ballI (by
        rw [Real.dist_eq]
        simpa using lt_of_lt_of_le hh (min_le_left _ _))
    have huIcc_sub : Set.uIcc u₀ (β (t₀ + h)) ⊆ I := by
      refine Set.Subset.trans ?_ hballI
      intro y hy
      rw [Metric.mem_ball, Real.dist_eq] at hβ_mem ⊢
      rcases Set.mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases abs_lt.mp hβ_mem with ⟨hb1, hb2⟩ <;>
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hint1 : IntervalIntegrable (fun y ↦ Φ y (t₀ + h)) MeasureTheory.volume u₀ (β (t₀ + h)) :=
      (hΦ_cont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun y hy ↦ ⟨huIcc_sub hy, ht_mem⟩)).intervalIntegrable
    have hint2 : IntervalIntegrable (fun y ↦ Φ y t₀) MeasureTheory.volume u₀ (β (t₀ + h)) :=
      (hΦ_cont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun y hy ↦ ⟨huIcc_sub hy, ht₀⟩)).intervalIntegrable
    rw [intervalIntegral.integral_sub hint1 hint2]
    ring
  rw [Asymptotics.isLittleO_congr hdiff_ev Filter.EventuallyEq.rfl]
  refine hbase.add ?_
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hΦ_at : ContinuousAt (fun p : ℝ × ℝ ↦ Φ p.1 p.2) (u₀, t₀) :=
    hΦ_cont.continuousAt ((hI_open.prod hJ_open).mem_nhds ⟨hu₀, ht₀⟩)
  have hΦ0_at : ContinuousAt (fun p : ℝ × ℝ ↦ Φ p.1 t₀) (u₀, t₀) :=
    ContinuousAt.comp (g := fun p : ℝ × ℝ ↦ Φ p.1 p.2) (f := fun p : ℝ × ℝ ↦ (p.1, t₀))
      hΦ_at (continuousAt_fst.prodMk continuousAt_const)
  have hcont_at : ContinuousAt (fun p : ℝ × ℝ ↦ Φ p.1 p.2 - Φ p.1 t₀) (u₀, t₀) :=
    hΦ_at.sub hΦ0_at
  rw [Metric.continuousAt_iff] at hcont_at
  let C : ℝ := |β'| + 1
  have hC : 0 < C := by positivity
  obtain ⟨δ₁, hδ₁, hsmall⟩ := hcont_at (c / C) (div_pos hc hC)
  rw [Metric.continuousAt_iff] at hβ_cont
  obtain ⟨δ₂, hδ₂, hβ_close⟩ := hβ_cont (δ₁ / 2) (half_pos hδ₁)
  have hβ_lip : ∀ᶠ h in nhds (0 : ℝ), ‖β (t₀ + h) - β t₀‖ ≤ C * ‖h‖ := by
    have hev0 : ∀ᶠ h in nhds (0 : ℝ), ‖β (t₀ + h) - β t₀ - h • β'‖ ≤ 1 * ‖h‖ := by
      have ho := hasDerivAt_iff_isLittleO_nhds_zero.mp hβ
      rw [Asymptotics.isLittleO_iff] at ho
      exact ho zero_lt_one
    filter_upwards [hev0] with h hh
    have htri : ‖β (t₀ + h) - β t₀‖ ≤ ‖β (t₀ + h) - β t₀ - h • β'‖ + ‖h • β'‖ := by
      simpa using norm_add_le (β (t₀ + h) - β t₀ - h • β') (h • β')
    rw [norm_smul] at htri
    have hn1 : ‖β (t₀ + h) - β t₀‖ = |β (t₀ + h) - β t₀| := Real.norm_eq_abs _
    have hn2 : ‖β (t₀ + h) - β t₀ - h • β'‖ = |β (t₀ + h) - β t₀ - h • β'| :=
      Real.norm_eq_abs _
    have hn3 : ‖h‖ = |h| := Real.norm_eq_abs _
    have hn4 : ‖β'‖ = |β'| := Real.norm_eq_abs _
    rw [hn1, hn3]
    rw [hn2, hn3, hn4] at htri
    rw [hn2, hn3] at hh
    dsimp only [C]
    nlinarith [abs_nonneg h, abs_nonneg β']
  have hnhds : Metric.ball (0 : ℝ) (min δ₂ (δ₁ / 2)) ∈ nhds (0 : ℝ) :=
    Metric.ball_mem_nhds 0 (lt_min hδ₂ (half_pos hδ₁))
  filter_upwards [hnhds, hβ_lip] with h hh_ball hh_lip
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh_ball
  have hdist1 : dist (t₀ + h) t₀ < δ₂ := by
    rw [Real.dist_eq]
    simpa using lt_of_lt_of_le hh_ball (min_le_left _ _)
  have hdist2 : |h| < δ₁ / 2 := lt_of_lt_of_le hh_ball (min_le_right _ _)
  have hβ_near : dist (β (t₀ + h)) u₀ < δ₁ / 2 := by
    rw [← hβ0]
    exact hβ_close hdist1
  have hbound_int : ∀ y ∈ Set.uIoc u₀ (β (t₀ + h)), ‖Φ y (t₀ + h) - Φ y t₀‖ ≤ c / C := by
    intro y hy
    have hy_dist : dist y u₀ ≤ dist (β (t₀ + h)) u₀ := by
      rw [Real.dist_eq, Real.dist_eq]
      rcases le_total u₀ (β (t₀ + h)) with hle | hle
      · rw [Set.uIoc_of_le hle, Set.mem_Ioc] at hy
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [Set.uIoc_of_ge hle, Set.mem_Ioc] at hy
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
    have hp_dist : dist (y, t₀ + h) (u₀, t₀) < δ₁ := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨lt_of_le_of_lt hy_dist (lt_trans hβ_near (half_lt_self hδ₁)), ?_⟩
      rw [Real.dist_eq]
      simpa using lt_trans hdist2 (half_lt_self hδ₁)
    have hval := hsmall hp_dist
    rw [sub_self, dist_zero_right] at hval
    exact hval.le
  have hint_le : ‖∫ y in u₀..β (t₀ + h), (Φ y (t₀ + h) - Φ y t₀)‖ ≤
      (c / C) * ‖β (t₀ + h) - β t₀‖ := by
    have h0 := intervalIntegral.norm_integral_le_of_norm_le_const hbound_int
    simpa [← hβ0, Real.norm_eq_abs] using h0
  calc
    ‖∫ y in u₀..β (t₀ + h), (Φ y (t₀ + h) - Φ y t₀)‖
      ≤ (c / C) * ‖β (t₀ + h) - β t₀‖ := hint_le
    _ ≤ (c / C) * (C * ‖h‖) := mul_le_mul_of_nonneg_left hh_lip (div_nonneg hc.le hC.le)
    _ = c * ‖h‖ := by field_simp

private lemma hasDerivAt_intervalIntegral_varBounds {I J : Set ℝ} {α' β' t₀ δ : ℝ}
    {α β : ℝ → ℝ} {Φ Φ' : ℝ → ℝ → ℝ}
    (hI_open : IsOpen I) (hI_ord : I.OrdConnected) (hJ_open : IsOpen J)
    (hδ : 0 < δ) (hJ_sub : Set.Icc (t₀ - δ) (t₀ + δ) ⊆ J)
    (hα : HasDerivAt α α' t₀) (hβ : HasDerivAt β β' t₀)
    (hα0 : α t₀ ∈ I) (hβ0 : β t₀ ∈ I)
    (hΦ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 p.2) (I ×ˢ J))
    (hΦ'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Φ' p.1 p.2) (I ×ˢ Set.Icc (t₀ - δ) (t₀ + δ)))
    (hΦ_deriv : ∀ y ∈ I, ∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ),
      HasDerivAt (fun s ↦ Φ y s) (Φ' y t) t) :
    HasDerivAt (fun t ↦ ∫ y in α t..β t, Φ y t)
      (Φ (β t₀) t₀ * β' - Φ (α t₀) t₀ * α' + ∫ y in α t₀..β t₀, Φ' y t₀) t₀ := by
  have ht₀ : t₀ ∈ J := hJ_sub ⟨by linarith, by linarith⟩
  have h1 : HasDerivAt (fun t ↦ ∫ y in α t₀..α t, Φ y t) (Φ (α t₀) t₀ * α') t₀ :=
    hasDerivAt_integral_upper_var hI_open hJ_open hα0 ht₀ hα rfl hΦ_cont
  have h2 : HasDerivAt (fun t ↦ ∫ y in α t₀..β t₀, Φ y t) (∫ y in α t₀..β t₀, Φ' y t₀) t₀ :=
    hasDerivAt_integral_const_bounds (α t₀) (β t₀) hδ (hI_ord.uIcc_subset hα0 hβ0)
      (hΦ_cont.mono (Set.prod_mono le_rfl hJ_sub)) hΦ'_cont hΦ_deriv
  have h3 : HasDerivAt (fun t ↦ ∫ y in β t₀..β t, Φ y t) (Φ (β t₀) t₀ * β') t₀ :=
    hasDerivAt_integral_upper_var hI_open hJ_open hβ0 ht₀ hβ rfl hΦ_cont
  have hev_t : ∀ᶠ t in nhds t₀, t ∈ J ∧ α t ∈ I ∧ β t ∈ I :=
    Filter.Eventually.and (hJ_open.mem_nhds ht₀)
      (Filter.Eventually.and (hα.continuousAt.preimage_mem_nhds (hI_open.mem_nhds hα0))
        (hβ.continuousAt.preimage_mem_nhds (hI_open.mem_nhds hβ0)))
  refine (((h2.add h3).sub h1).congr_deriv ?_).congr_of_eventuallyEq ?_
  · ring
  · filter_upwards [hev_t] with t ⟨htJ, hαt, hβt⟩
    dsimp only [Pi.add_apply, Pi.sub_apply]
    have hslice : ∀ u v : ℝ, u ∈ I → v ∈ I →
        IntervalIntegrable (fun y ↦ Φ y t) MeasureTheory.volume u v := fun u v hu hv ↦
      (hΦ_cont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun y hy ↦ ⟨hI_ord.uIcc_subset hu hv hy, htJ⟩)).intervalIntegrable
    have hadj1 := intervalIntegral.integral_add_adjacent_intervals
      (hslice (α t₀) (β t₀) hα0 hβ0) (hslice (β t₀) (β t) hβ0 hβt)
    have hadj2 := intervalIntegral.integral_add_adjacent_intervals
      (hslice (α t₀) (α t) hα0 hαt) (hslice (α t) (β t) hαt hβt)
    linarith

/-- Exact polar-angle partial derivative `p_θ(r, θ)` of the explicit pressure formula
(Eq. (3.22)) on `(0, ∞) × (0, π)`. -/
theorem hasDerivAt_explicitPressure_theta {g a b r θ : ℝ} {ρ ρθ Hr : ℝ → ℝ → ℝ}
    {F : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    (ha : 0 < a) (hr : 0 < r)
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (hρ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ρ p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioo 0 Real.pi))
    (hρθ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ρθ p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioo 0 Real.pi))
    (hHr_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Hr p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioo 0 Real.pi))
    (hρ_deriv : ∀ r' ∈ Set.Ioi (0 : ℝ), ∀ θ' ∈ Set.Ioo (0 : ℝ) Real.pi,
      HasDerivAt (fun t ↦ ρ r' t) (ρθ r' θ') θ')
    (hF_cont : ContinuousOn F (Set.Ioi 0))
    (hH_cont : ContinuousOn (fun t ↦ H a t) (Set.Ioo 0 Real.pi))
    (hH_eq : H r θ - H a θ = ∫ r' in a..r, Hr r' θ) :
    HasDerivAt (fun θ' ↦ explicitPressure g ρ ρθ Hr F H a b r θ')
      (H r θ + Real.cot θ *
        (F (r * Real.sin θ) + r * Real.sin θ * charForcingIntegral g ρθ Hr (r * Real.sin θ) θ))
      θ := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hsin : Real.sin θ ≠ 0 := ne_of_gt hsin_pos
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hr_ne : r ≠ 0 := ne_of_gt hr
  let I : Set ℝ := Set.Ioi 0
  let J : Set ℝ := Set.Ioo 0 Real.pi
  let δ : ℝ := min (θ / 2) ((Real.pi - θ) / 2)
  have hδ : 0 < δ := lt_min (half_pos hθ0) (half_pos (sub_pos.mpr hθπ))
  have hIcc_sub : Set.Icc (θ - δ) (θ + δ) ⊆ J := by
    intro t ht
    refine ⟨?_, ?_⟩
    · linarith [ht.1, min_le_left (θ / 2) ((Real.pi - θ) / 2)]
    · linarith [ht.2, min_le_right (θ / 2) ((Real.pi - θ) / 2)]
  have h1 : HasDerivAt (fun t ↦ b - g * (∫ r' in a..r, ρ r' t))
      (-g * ∫ r' in a..r, ρθ r' θ) θ := by
    have hi := hasDerivAt_integral_const_bounds a r hδ
      (Set.ordConnected_Ioi.uIcc_subset ha hr)
      (hρ_cont.mono (Set.prod_mono le_rfl hIcc_sub))
      (hρθ_cont.mono (Set.prod_mono le_rfl hIcc_sub))
      (fun r' hr' t ht ↦ hρ_deriv r' hr' t (hIcc_sub ht))
    exact ((hasDerivAt_const θ b).sub (hi.const_mul g)).congr_deriv (by ring)
  have hFcal_cont : ContinuousOn (fun p : ℝ × ℝ ↦ charForcingIntegral g ρθ Hr p.1 p.2) (I ×ˢ J) :=
    continuousOn_charForcingIntegral hρθ_cont hHr_cont
  let Φ : ℝ → ℝ → ℝ := fun y t ↦ F y / y + charForcingIntegral g ρθ Hr y t
  let Φ' : ℝ → ℝ → ℝ := fun y t ↦
    (1 / Real.sin t) * (g * ρθ (y / Real.sin t) t + Hr (y / Real.sin t) t)
  have hF_div_on : ContinuousOn (fun y ↦ F y / y) I :=
    hF_cont.div continuousOn_id (fun y hy ↦ ne_of_gt hy)
  have hΦ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 p.2) (I ×ˢ J) :=
    (hF_div_on.comp (continuousOn_fst (s := I ×ˢ J)) (fun _ hp ↦ hp.1)).add hFcal_cont
  have hΦ'_on : ContinuousOn (fun p : ℝ × ℝ ↦ Φ' p.1 p.2) (I ×ˢ Set.Icc (θ - δ) (θ + δ)) := by
    rintro p ⟨hp1, hp2⟩
    have hp_bounds := hIcc_sub hp2
    have hpsin_pos : 0 < Real.sin p.2 := Real.sin_pos_of_pos_of_lt_pi hp_bounds.1 hp_bounds.2
    have hpsin : Real.sin p.2 ≠ 0 := ne_of_gt hpsin_pos
    have hdiv : ContinuousAt (fun q : ℝ × ℝ ↦ q.1 / Real.sin q.2) p :=
      continuousAt_fst.div (Real.continuous_sin.continuousAt.comp continuousAt_snd) hpsin
    have hpair : ContinuousAt (fun q : ℝ × ℝ ↦ (q.1 / Real.sin q.2, q.2)) p :=
      hdiv.prodMk continuousAt_snd
    have hp_mem : (p.1 / Real.sin p.2, p.2) ∈ I ×ˢ J :=
      ⟨div_pos hp1 hpsin_pos, hp_bounds⟩
    have hopen : IsOpen (I ×ˢ J) := isOpen_Ioi.prod isOpen_Ioo
    have hρθ_at : ContinuousAt (fun q : ℝ × ℝ ↦ ρθ (q.1 / Real.sin q.2) q.2) p :=
      ContinuousAt.comp (g := fun q : ℝ × ℝ ↦ ρθ q.1 q.2)
        (f := fun q : ℝ × ℝ ↦ (q.1 / Real.sin q.2, q.2))
        (hρθ_cont.continuousAt (hopen.mem_nhds hp_mem)) hpair
    have hHr_at : ContinuousAt (fun q : ℝ × ℝ ↦ Hr (q.1 / Real.sin q.2) q.2) p :=
      ContinuousAt.comp (g := fun q : ℝ × ℝ ↦ Hr q.1 q.2)
        (f := fun q : ℝ × ℝ ↦ (q.1 / Real.sin q.2, q.2))
        (hHr_cont.continuousAt (hopen.mem_nhds hp_mem)) hpair
    have hcont_at : ContinuousAt (fun q : ℝ × ℝ ↦ Φ' q.1 q.2) p :=
      ((continuousAt_const.div (Real.continuous_sin.continuousAt.comp continuousAt_snd)
        hpsin).mul ((continuousAt_const.mul hρθ_at).add hHr_at))
    exact hcont_at.continuousWithinAt
  have hΦ_deriv : ∀ y ∈ I, ∀ t ∈ Set.Icc (θ - δ) (θ + δ),
      HasDerivAt (fun s ↦ Φ y s) (Φ' y t) t := by
    intro y hy t ht
    have ht_bounds := hIcc_sub ht
    have hs_cont : Continuous fun s : ℝ ↦
        g * ρθ (y * (Real.exp s + Real.exp (-s)) / 2) (charAngle s) +
          Hr (y * (Real.exp s + Real.exp (-s)) / 2) (charAngle s) := by
      have hexp : Continuous fun s : ℝ ↦ y * (Real.exp s + Real.exp (-s)) / 2 :=
        (continuous_const.mul (Real.continuous_exp.add
          (Real.continuous_exp.comp continuous_neg))).div_const 2
      have hpair : Continuous fun s : ℝ ↦
          (y * (Real.exp s + Real.exp (-s)) / 2, charAngle s) :=
        hexp.prodMk continuous_charAngle
      have hmaps : ∀ s : ℝ, (y * (Real.exp s + Real.exp (-s)) / 2, charAngle s) ∈ I ×ˢ J :=
        fun s ↦ ⟨by
          change 0 < y * (Real.exp s + Real.exp (-s)) / 2
          have hy0 : 0 < y := hy
          positivity, charAngle_mem_Ioo s⟩
      exact (continuous_const.mul (hρθ_cont.comp_continuous hpair hmaps)).add
        (hHr_cont.comp_continuous hpair hmaps)
    have hd := hasDerivAt_charForcingIntegral_theta ht_bounds.1 ht_bounds.2 hs_cont
    exact (((hasDerivAt_const t (F y / y)).add hd).congr_deriv
      (by simp [Φ'])).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by dsimp only [Pi.add_apply, Φ])
  have hα : HasDerivAt (fun t ↦ a * Real.sin t) (a * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul a
  have hβ : HasDerivAt (fun t ↦ r * Real.sin t) (r * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul r
  have h2 := hasDerivAt_intervalIntegral_varBounds isOpen_Ioi Set.ordConnected_Ioi isOpen_Ioo
    hδ hIcc_sub hα hβ (mul_pos ha hsin_pos) (mul_pos hr hsin_pos) hΦ_cont hΦ'_on hΦ_deriv
  let ψ3 : ℝ → ℝ := fun t ↦
    F (a * Real.sin t) * Real.cot t +
      charForcingIntegral g ρθ Hr (a * Real.sin t) t * a * Real.cos t + H a t
  have hψ3_on : ContinuousOn ψ3 J := by
    have hsin_on : ContinuousOn (fun t ↦ a * Real.sin t) J :=
      continuousOn_const.mul Real.continuous_sin.continuousOn
    have hmaps_I : Set.MapsTo (fun t ↦ a * Real.sin t) J I := fun t ht ↦
      mul_pos ha (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)
    have hcot_on : ContinuousOn Real.cot J := by
      have hEq : Real.cot = fun t ↦ Real.cos t / Real.sin t := funext Real.cot_eq_cos_div_sin
      rw [hEq]
      exact Real.continuous_cos.continuousOn.div Real.continuous_sin.continuousOn
        (fun t ht ↦ ne_of_gt (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2))
    have hpair_on : ContinuousOn (fun t ↦ (a * Real.sin t, t)) J := hsin_on.prodMk continuousOn_id
    have hmaps_IJ : Set.MapsTo (fun t ↦ (a * Real.sin t, t)) J (I ×ˢ J) := fun t ht ↦
      ⟨hmaps_I ht, ht⟩
    exact (((hF_cont.comp hsin_on hmaps_I).mul hcot_on).add
      (((hFcal_cont.comp hpair_on hmaps_IJ).mul continuousOn_const).mul
        Real.continuous_cos.continuousOn)).add hH_cont
  have h3pi4_mem : 3 * Real.pi / 4 ∈ J := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h3 : HasDerivAt (fun t ↦ ∫ θ' in (3 * Real.pi / 4)..t, ψ3 θ') (ψ3 θ) θ :=
    hasDerivAt_intervalIntegral_right_of_continuousOn isOpen_Ioo
      (Set.ordConnected_Ioo.uIcc_subset h3pi4_mem ⟨hθ0, hθπ⟩) ⟨hθ0, hθπ⟩ hψ3_on
  have hint_cov :
      (∫ y in (a * Real.sin θ)..(r * Real.sin θ), Φ' y θ) =
        g * (∫ r' in a..r, ρθ r' θ) + (H r θ - H a θ) := by
    have hcov := integral_deriv_charForcingIntegral (g := g) (a := a) (r := r) (ρθ := ρθ) (Hr := Hr)
      hθ0 hθπ
    have har_sub : Set.uIcc a r ⊆ I := Set.ordConnected_Ioi.uIcc_subset ha hr
    have h1_int : IntervalIntegrable (fun r' ↦ g * ρθ r' θ) MeasureTheory.volume a r :=
      (continuousOn_const.mul
        (hρθ_cont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun r' hr' ↦ ⟨har_sub hr', ⟨hθ0, hθπ⟩⟩))).intervalIntegrable
    have h2_int : IntervalIntegrable (fun r' ↦ Hr r' θ) MeasureTheory.volume a r :=
      (hHr_cont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun r' hr' ↦ ⟨har_sub hr', ⟨hθ0, hθπ⟩⟩)).intervalIntegrable
    rw [hcov, intervalIntegral.integral_add h1_int h2_int, intervalIntegral.integral_const_mul,
      hH_eq]
  refine (((h1.add h2).add h3).congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ ?_)
  · rw [hint_cov]
    dsimp only [Φ, ψ3]
    rw [Real.cot_eq_cos_div_sin]
    field_simp [ha_ne, hr_ne, hsin]
    ring
  · dsimp only [Pi.add_apply, Φ, ψ3]
    rw [explicitPressure_def]

/-- The explicit azimuthal velocity `w` satisfies `U(r, θ) = ρ r Z = F(r sin θ) +
r sin θ · F(r sin θ, θ)` whenever `ρ(r, θ) > 0` and the radicand is non-negative. -/
theorem reducedU_explicitAzimuthalVel {Ω g r θ : ℝ} {ρ ρθ Hr : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (hr : r ≠ 0)
    (hρ : 0 < ρ r θ)
    (hnonneg : 0 ≤ F (r * Real.sin θ) +
      r * Real.sin θ * charForcingIntegral g ρθ Hr (r * Real.sin θ) θ) :
    reducedU ρ Ω (explicitAzimuthalVel Ω g ρ ρθ Hr F) r θ =
      F (r * Real.sin θ) + r * Real.sin θ * charForcingIntegral g ρθ Hr (r * Real.sin θ) θ := by
  rw [reducedU_def, reducedZ_def, explicitAzimuthalVel_def]
  have hcancel :
      (-Ω * r * Real.sin θ +
          Real.sqrt ((F (r * Real.sin θ) +
            r * Real.sin θ * charForcingIntegral g ρθ Hr (r * Real.sin θ) θ) / ρ r θ) +
          Ω * r * Real.sin θ) =
        Real.sqrt ((F (r * Real.sin θ) +
          r * Real.sin θ * charForcingIntegral g ρθ Hr (r * Real.sin θ) θ) / ρ r θ) := by
    ring
  rw [hcancel, Real.sq_sqrt (div_nonneg hnonneg hρ.le)]
  have hρ_ne : ρ r θ ≠ 0 := ne_of_gt hρ
  field_simp

/-- The explicit stream-function profile `U(r, θ) = F(r sin θ) + r sin θ · F(r sin θ, θ)`
solves the reduced first-order characteristic PDE (Eq. (3.8)). -/
theorem explicitSolutions_satisfy_characteristicPDE {g r θ F' Fcaly : ℝ}
    {ρθ Hr : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (hF_deriv : HasDerivAt F F' (r * Real.sin θ))
    (hFcal_deriv : HasFDerivAt (fun p : ℝ × ℝ ↦ charForcingIntegral g ρθ Hr p.1 p.2)
      (Fcaly • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((1 / Real.sin θ) * (g * ρθ r θ + Hr r θ)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (r * Real.sin θ, θ)) :
    let U : ℝ → ℝ → ℝ := fun r' θ' ↦
      F (r' * Real.sin θ') + r' * Real.sin θ' * charForcingIntegral g ρθ Hr (r' * Real.sin θ') θ'
    let Ur : ℝ → ℝ → ℝ := fun r' θ' ↦
      F' * Real.sin θ' + Real.sin θ' * charForcingIntegral g ρθ Hr (r' * Real.sin θ') θ' +
        r' * Real.sin θ' * (Fcaly * Real.sin θ')
    let Uθ : ℝ → ℝ → ℝ := fun r' θ' ↦
      F' * (r' * Real.cos θ') +
        r' * Real.cos θ' * charForcingIntegral g ρθ Hr (r' * Real.sin θ') θ' +
        r' * Real.sin θ' * (Fcaly * (r' * Real.cos θ') +
          (1 / Real.sin θ') * (g * ρθ r' θ' + Hr r' θ'))
    HasDerivAt (fun r' ↦ U r' θ) (Ur r θ) r ∧
      HasDerivAt (fun θ' ↦ U r θ') (Uθ r θ) θ ∧
      SatisfiesCharacteristicPDE Ur Uθ ρθ Hr g r θ := by
  intro U Ur Uθ
  have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)
  have hUr : HasDerivAt (fun r' ↦ U r' θ) (Ur r θ) r := by
    have hmul : HasDerivAt (fun r' ↦ r' * Real.sin θ) (Real.sin θ) r := by
      simpa using (hasDerivAt_id r).mul_const (Real.sin θ)
    have h1 : HasDerivAt (fun r' ↦ F (r' * Real.sin θ)) (F' * Real.sin θ) r :=
      hF_deriv.comp r hmul
    have hpair : HasDerivAt (fun r' ↦ (r' * Real.sin θ, θ)) (Real.sin θ, 0) r :=
      hmul.prodMk (hasDerivAt_const r θ)
    have hcomp2 : HasDerivAt (fun r' ↦ charForcingIntegral g ρθ Hr (r' * Real.sin θ) θ)
        (Fcaly * Real.sin θ) r := by
      have hc : HasDerivAt
          ((fun p : ℝ × ℝ ↦ charForcingIntegral g ρθ Hr p.1 p.2) ∘
            fun r' ↦ (r' * Real.sin θ, θ))
          ((Fcaly • ContinuousLinearMap.fst ℝ ℝ ℝ +
            ((1 / Real.sin θ) * (g * ρθ r θ + Hr r θ)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
            (Real.sin θ, 0)) r :=
        HasFDerivAt.comp_hasDerivAt r hFcal_deriv hpair
      exact hc.congr_deriv (by simp)
    refine ((h1.add (hmul.mul hcomp2)).congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r' ↦ ?_)
    · dsimp only [Ur]
      ring
    · dsimp only [Pi.add_apply, Pi.mul_apply, U]
  have hUθ : HasDerivAt (fun θ' ↦ U r θ') (Uθ r θ) θ := by
    have hmul : HasDerivAt (fun θ' ↦ r * Real.sin θ') (r * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).const_mul r
    have h1 : HasDerivAt (fun θ' ↦ F (r * Real.sin θ')) (F' * (r * Real.cos θ)) θ :=
      hF_deriv.comp θ hmul
    let gpair : ℝ → ℝ × ℝ := fun θ' ↦ (r * Real.sin θ', θ')
    have hpair : HasDerivAt gpair (r * Real.cos θ, 1) θ :=
      hmul.prodMk (hasDerivAt_id θ)
    have hcomp2 : HasDerivAt (fun θ' ↦ charForcingIntegral g ρθ Hr (r * Real.sin θ') θ')
        (Fcaly * (r * Real.cos θ) +
          (1 / Real.sin θ) * (g * ρθ r θ + Hr r θ)) θ := by
      have hc : HasDerivAt
          ((fun p : ℝ × ℝ ↦ charForcingIntegral g ρθ Hr p.1 p.2) ∘ gpair)
          ((Fcaly • ContinuousLinearMap.fst ℝ ℝ ℝ +
            ((1 / Real.sin θ) * (g * ρθ r θ + Hr r θ)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
            (r * Real.cos θ, 1)) θ :=
        HasFDerivAt.comp_hasDerivAt θ hFcal_deriv hpair
      exact hc.congr_deriv (by simp)
    refine ((h1.add (hmul.mul hcomp2)).congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun θ' ↦ ?_)
    · dsimp only [Uθ]
      ring
    · dsimp only [Pi.add_apply, Pi.mul_apply, U]
  refine ⟨hUr, hUθ, ?_⟩
  rw [satisfiesCharacteristicPDE_def]
  dsimp only [Ur, Uθ]
  field_simp
  ring

/-- Main theorem of Section 3.1: the explicit azimuthal velocity `w` (Eq. (3.20)) and
explicit pressure `p` (Eq. (3.27)) form an exact solution of the steady purely-azimuthal
stratified Euler equations (Eq. (2.7)) in spherical coordinates on `(0, ∞) × (0, π)`. -/
theorem explicitSolutions_satisfy_azimuthalEuler {Ω g a b r θ : ℝ}
    {ρ ρθ Hr G : ℝ → ℝ → ℝ} {F : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    (ha : 0 < a) (hr : 0 < r)
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (hρ : 0 < ρ r θ)
    (hnonneg : 0 ≤ F (r * Real.sin θ) +
      r * Real.sin θ * charForcingIntegral g ρθ Hr (r * Real.sin θ) θ)
    (hH_def : ∀ r' θ', H r' θ' = forcingTermH ρ G r' θ')
    (hρ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ρ p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioo 0 Real.pi))
    (hρθ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ρθ p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioo 0 Real.pi))
    (hHr_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Hr p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioo 0 Real.pi))
    (hρ_deriv : ∀ r' ∈ Set.Ioi (0 : ℝ), ∀ θ' ∈ Set.Ioo (0 : ℝ) Real.pi,
      HasDerivAt (fun t ↦ ρ r' t) (ρθ r' θ') θ')
    (hF_cont : ContinuousOn F (Set.Ioi 0))
    (hH_cont : ContinuousOn (fun t ↦ H a t) (Set.Ioo 0 Real.pi))
    (hH_eq : H r θ - H a θ = ∫ r' in a..r, Hr r' θ) :
    let w := explicitAzimuthalVel Ω g ρ ρθ Hr F
    let p := explicitPressure g ρ ρθ Hr F H a b
    let pr : ℝ → ℝ → ℝ := fun r' θ' ↦ deriv (fun s ↦ p s θ') r'
    let pθ : ℝ → ℝ → ℝ := fun r' θ' ↦ deriv (fun t ↦ p r' t) θ'
    SatisfiesAzimuthalEuler ρ g Ω G w pr pθ r θ := by
  intro w p pr pθ
  have hFcal_cont : ContinuousOn (fun p : ℝ × ℝ ↦ charForcingIntegral g ρθ Hr p.1 p.2)
      (Set.Ioi 0 ×ˢ Set.Ioo 0 Real.pi) :=
    continuousOn_charForcingIntegral hρθ_cont hHr_cont
  have hF_tot_cont : ContinuousOn (fun y ↦ F y / y + charForcingIntegral g ρθ Hr y θ) (Set.Ioi 0) :=
    (hF_cont.div continuousOn_id (fun y hy ↦ ne_of_gt hy)).add
      (hFcal_cont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun y hy ↦ ⟨hy, ⟨hθ0, hθπ⟩⟩))
  have hρ_slice : ContinuousOn (fun r' ↦ ρ r' θ) (Set.Ioi 0) :=
    hρ_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun r' hr' ↦ ⟨hr', ⟨hθ0, hθπ⟩⟩)
  have hpr_hd : HasDerivAt (fun r' ↦ explicitPressure g ρ ρθ Hr F H a b r' θ)
      (-g * ρ r θ + (1 / r) *
        (F (r * Real.sin θ) + r * Real.sin θ * charForcingIntegral g ρθ Hr (r * Real.sin θ) θ))
      r :=
    hasDerivAt_explicitPressure_r ha hr hθ0 hθπ hρ_slice hF_tot_cont
  have hpr : pr r θ = -g * ρ r θ + (1 / r) *
      (F (r * Real.sin θ) + r * Real.sin θ * charForcingIntegral g ρθ Hr (r * Real.sin θ) θ) :=
    hpr_hd.deriv
  have hpθ : pθ r θ = H r θ + Real.cot θ *
      (F (r * Real.sin θ) + r * Real.sin θ * charForcingIntegral g ρθ Hr (r * Real.sin θ) θ) :=
    (hasDerivAt_explicitPressure_theta ha hr hθ0 hθπ hρ_cont hρθ_cont hHr_cont hρ_deriv
      hF_cont hH_cont hH_eq).deriv
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hU := reducedU_explicitAzimuthalVel (Ω := Ω) hr_ne hρ hnonneg
  rw [reducedU_def, reducedZ_def] at hU
  have hρ_ne : ρ r θ ≠ 0 := ne_of_gt hρ
  have hsin_ne : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)
  rw [satisfiesAzimuthalEuler_def]
  refine ⟨?_, ?_⟩
  · rw [hpr, ← hU]
    field_simp
    ring
  · rw [hpθ, ← hU, hH_def r θ, forcingTermH_def, Real.cot_eq_cos_div_sin]
    field_simp
    ring

/-- End-to-end link between Sections 3.1 and 4: differentiating the dynamic free-surface boundary
condition `P(θ) = p((1 + h(θ)) R, θ) / P_a` along the explicit solution family produces the
exact differential relation (4.1). -/
theorem explicitSolutions_satisfy_surfaceDerivRelation {Ω g a b R Pa θ : ℝ}
    {ρ ρθ Hr G : ℝ → ℝ → ℝ} {F : ℝ → ℝ} {H : ℝ → ℝ → ℝ} {hcal Pcal : ℝ → ℝ}
    (ha : 0 < a) (hR : 0 < R)
    (hθ : θ ∈ accLatSet)
    (hPa : Pa ≠ 0)
    (hh1 : 0 < 1 + hcal θ)
    (hρ : 0 < ρ ((1 + hcal θ) * R) θ)
    (hnonneg : 0 ≤ F (((1 + hcal θ) * R) * Real.sin θ) +
      ((1 + hcal θ) * R) * Real.sin θ *
        charForcingIntegral g ρθ Hr (((1 + hcal θ) * R) * Real.sin θ) θ)
    (hH_def : ∀ r' θ', H r' θ' = forcingTermH ρ G r' θ')
    (hp_smooth : ContDiffAt ℝ 1 (Function.uncurry (explicitPressure g ρ ρθ Hr F H a b))
      ((1 + hcal θ) * R, θ))
    (hh_diff : DifferentiableAt ℝ hcal θ)
    (hP_eq : ∀ᶠ t in nhds θ,
      Pcal t = explicitPressure g ρ ρθ Hr F H a b ((1 + hcal t) * R) t / Pa)
    (hρ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ρ p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioo 0 Real.pi))
    (hρθ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ρθ p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioo 0 Real.pi))
    (hHr_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Hr p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioo 0 Real.pi))
    (hρ_deriv : ∀ r' ∈ Set.Ioi (0 : ℝ), ∀ θ' ∈ Set.Ioo (0 : ℝ) Real.pi,
      HasDerivAt (fun t ↦ ρ r' t) (ρθ r' θ') θ')
    (hF_cont : ContinuousOn F (Set.Ioi 0))
    (hH_cont : ContinuousOn (fun t ↦ H a t) (Set.Ioo 0 Real.pi))
    (hH_eq : H ((1 + hcal θ) * R) θ - H a θ = ∫ r' in a..((1 + hcal θ) * R), Hr r' θ) :
    SatisfiesSurfaceDerivRelation ρ g Ω G (explicitAzimuthalVel Ω g ρ ρθ Hr F)
      Pa R hcal Pcal θ := by
  let r₀ : ℝ := (1 + hcal θ) * R
  have hr₀_pos : 0 < r₀ := mul_pos hh1 hR
  have hr₀ : r₀ ≠ 0 := ne_of_gt hr₀_pos
  have hθ0 : 0 < θ := pos_of_mem_accLatSet hθ
  have hθπ : θ < Real.pi := lt_pi_of_mem_accLatSet hθ
  have hFcal_cont : ContinuousOn (fun p : ℝ × ℝ ↦ charForcingIntegral g ρθ Hr p.1 p.2)
      (Set.Ioi 0 ×ˢ Set.Ioo 0 Real.pi) :=
    continuousOn_charForcingIntegral hρθ_cont hHr_cont
  have hF_tot_cont : ContinuousOn (fun y ↦ F y / y + charForcingIntegral g ρθ Hr y θ) (Set.Ioi 0) :=
    (hF_cont.div continuousOn_id (fun y hy ↦ ne_of_gt hy)).add
      (hFcal_cont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun y hy ↦ ⟨hy, ⟨hθ0, hθπ⟩⟩))
  have hρ_slice : ContinuousOn (fun r' ↦ ρ r' θ) (Set.Ioi 0) :=
    hρ_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun r' hr' ↦ ⟨hr', ⟨hθ0, hθπ⟩⟩)
  have hpr : HasDerivAt (fun r' ↦ explicitPressure g ρ ρθ Hr F H a b r' θ)
      (-g * ρ r₀ θ + (1 / r₀) *
        (F (r₀ * Real.sin θ) + r₀ * Real.sin θ * charForcingIntegral g ρθ Hr (r₀ * Real.sin θ) θ))
      r₀ :=
    hasDerivAt_explicitPressure_r ha hr₀_pos hθ0 hθπ hρ_slice hF_tot_cont
  have hpθ : HasDerivAt (fun θ' ↦ explicitPressure g ρ ρθ Hr F H a b r₀ θ')
      (H r₀ θ + Real.cot θ *
        (F (r₀ * Real.sin θ) + r₀ * Real.sin θ * charForcingIntegral g ρθ Hr (r₀ * Real.sin θ) θ))
      θ :=
    hasDerivAt_explicitPressure_theta ha hr₀_pos hθ0 hθπ hρ_cont hρθ_cont hHr_cont hρ_deriv
      hF_cont hH_cont hH_eq
  have hU := reducedU_explicitAzimuthalVel (Ω := Ω) hr₀ hρ hnonneg
  rw [reducedU_def, reducedZ_def] at hU
  have hr₀_ne : r₀ ≠ 0 := hr₀
  have hpr_val : -g * ρ r₀ θ + (1 / r₀) *
      (F (r₀ * Real.sin θ) + r₀ * Real.sin θ * charForcingIntegral g ρθ Hr (r₀ * Real.sin θ) θ) =
      -g * ρ r₀ θ + (1 / r₀) * (ρ r₀ θ *
        (explicitAzimuthalVel Ω g ρ ρθ Hr F r₀ θ + Ω * r₀ * Real.sin θ) ^ 2) := by
    rw [← hU]
    field_simp
  have hpθ_val : H r₀ θ + Real.cot θ *
      (F (r₀ * Real.sin θ) + r₀ * Real.sin θ * charForcingIntegral g ρθ Hr (r₀ * Real.sin θ) θ) =
      H r₀ θ + Real.cot θ * (ρ r₀ θ *
        (explicitAzimuthalVel Ω g ρ ρθ Hr F r₀ θ + Ω * r₀ * Real.sin θ) ^ 2) := by
    rw [← hU]
    field_simp
  have hpr' := hpr.congr_deriv hpr_val
  have hpθ' := hpθ.congr_deriv hpθ_val
  let pr_fn : ℝ → ℝ → ℝ := fun r' θ' ↦
    -g * ρ r' θ' + (1 / r') * (ρ r' θ' *
      (explicitAzimuthalVel Ω g ρ ρθ Hr F r' θ' + Ω * r' * Real.sin θ') ^ 2)
  let pθ_fn : ℝ → ℝ → ℝ := fun r' θ' ↦
    H r' θ' + Real.cot θ' * (ρ r' θ' *
      (explicitAzimuthalVel Ω g ρ ρθ Hr F r' θ' + Ω * r' * Real.sin θ') ^ 2)
  have hFDeriv : HasFDerivAt (Function.uncurry (explicitPressure g ρ ρθ Hr F H a b))
      (pr_fn r₀ θ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        pθ_fn r₀ θ • ContinuousLinearMap.snd ℝ ℝ ℝ) (r₀, θ) := by
    obtain ⟨f', hf'⟩ := hp_smooth.differentiableAt one_ne_zero
    have h1 : HasDerivAt (fun r' ↦ Function.uncurry (explicitPressure g ρ ρθ Hr F H a b) (r', θ))
        (f' (1, 0)) r₀ := by
      have hp1 : HasDerivAt (fun r' : ℝ ↦ (r', θ)) (1, 0) r₀ :=
        (hasDerivAt_id r₀).prodMk (hasDerivAt_const r₀ θ)
      exact hf'.comp_hasDerivAt r₀ hp1
    have h2 : HasDerivAt (fun θ' ↦ Function.uncurry (explicitPressure g ρ ρθ Hr F H a b) (r₀, θ'))
        (f' (0, 1)) θ := by
      have hp2 : HasDerivAt (fun θ' : ℝ ↦ (r₀, θ')) (0, 1) θ :=
        (hasDerivAt_const θ r₀).prodMk (hasDerivAt_id θ)
      exact hf'.comp_hasDerivAt θ hp2
    have heq1 : f' (1, 0) = pr_fn r₀ θ := h1.unique hpr'
    have heq2 : f' (0, 1) = pθ_fn r₀ θ := h2.unique hpθ'
    have hlin : f' = pr_fn r₀ θ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        pθ_fn r₀ θ • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      refine ContinuousLinearMap.ext fun p ↦ ?_
      obtain ⟨u, v⟩ := p
      have huv : (u, v) = u • (1, 0) + v • (0, 1) := by ext <;> simp
      rw [huv, map_add, map_smul, map_smul, heq1, heq2]
      simp [smul_eq_mul, mul_comm]
    rwa [hlin] at hf'
  have hpr_at : pr_fn ((1 + hcal θ) * R) θ =
      -g * ρ ((1 + hcal θ) * R) θ +
        (1 / ((1 + hcal θ) * R)) *
          (ρ ((1 + hcal θ) * R) θ *
            (explicitAzimuthalVel Ω g ρ ρθ Hr F ((1 + hcal θ) * R) θ +
              Ω * (1 + hcal θ) * R * Real.sin θ) ^ 2) := by
    dsimp only [pr_fn, r₀]
    ring
  have hpθ_at : pθ_fn ((1 + hcal θ) * R) θ =
      H ((1 + hcal θ) * R) θ +
        Real.cot θ *
          (ρ ((1 + hcal θ) * R) θ *
            (explicitAzimuthalVel Ω g ρ ρθ Hr F ((1 + hcal θ) * R) θ +
              Ω * (1 + hcal θ) * R * Real.sin θ) ^ 2) := by
    dsimp only [pθ_fn, r₀]
    ring
  exact pressure_elevation_deriv_relation (pr := pr_fn) (pθ := pθ_fn)
    hP_eq hh_diff hFDeriv hPa (ne_of_gt hρ) (ne_of_gt hh1) (ne_of_gt hR) (hH_def r₀ θ) hpr_at hpθ_at

end ExplicitSolutions

end Papers.arxiv_2010_09396
