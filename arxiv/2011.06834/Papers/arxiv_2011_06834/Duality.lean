module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Miyakawa, Shingo Takeuchi,
   "Applications of a duality between generalized trigonometric and hyperbolic functions",
   arXiv:2011.06834 (arXiv:2011.06834v1), https://arxiv.org/abs/2011.06834v1, DOI:
   https://doi.org/10.1016/j.jmaa.2021.125241. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.GeneralizedTrig.Basic
public import PaperLib.Analysis.SpecialFunctions.GeneralizedTrig.Reflection
public import PaperLib.Analysis.SpecialFunctions.GeneralizedTrig.Hyperbolic

import Mathlib.Analysis.InnerProductSpace.NormPow

/-!
# Duality Between Generalized Trigonometric and Hyperbolic Functions

Formalization of Sections 1 and 2A of Hiroki Miyakawa and Shingo Takeuchi,
*"Applications of a duality between generalized trigonometric and hyperbolic functions"*,
`arXiv:2011.06834` (`arXiv:2011.06834v1`), *J. Math. Anal. Appl.* (2021), verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `arcsinPQ_eq_integral_nonneg`, `piPQ_beta_and_integral_of_one_lt`,
  `piPQ_eq_top_and_tendsto_of_le_one`, `sinPQ_bijOn_halfPeriod`, `eq_p_add_q`,
  `trig_two_two_reduction`, `sinPQ_satisfies_halfLinearIVP`, `sinPQ_ivp_unique`:
  generalized trigonometric periods, Pythagorean identity, and half-linear IVP theory.
* `arsinhPQ_eq_integral_nonneg`, `dualParam_properties`, `arsinhPQ_improper_integral_eq`,
  `sinhPQ_bijOn_halfPeriod`, `tendsto_sinhPQ_atTop_of_lt`, `tendsto_sinhPQ_atTop_of_le`,
  `eq_p_sub_q`, `sinhPQ_satisfies_halfLinearIVP`, `sinhPQ_ivp_unique`,
  `hyperbolic_two_two_reduction`: generalized hyperbolic periods, duality parameter properties,
  and hyperbolic IVP theory.
* `observation_one_two`, `lem_sinhtosin`, `lem_sintosinh`, `pythagorean_duality_conversions`:
  the $(1, 2)$ hyperbolic–trigonometric observation and mutual duality conversion lemmas.
* `maiAux`, `maiAuxDeriv`, `maiAuxSecondDeriv`, `hasDerivAt_maiAux`, `hasDerivAt_maiAuxDeriv`,
  `maiAuxSecondDeriv_neg`, `maiAuxDeriv_neg`, `maiAux_neg`, `thm_mai_trig`, `thm_mai_hyp`:
  generalized Mitrinović–Adamović inequalities proved via the paper's double-derivative method.

## Source correspondence

* `main.tex` (`arXiv:2011.06834v1`): ,
  , , , , ,
  , , , ,
  , ,  (lines 107–279, 402–461).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2011_06834

open GeneralizedTrig Real Filter Set TauCeti.Manifold
open scoped Topology

private lemma pos_of_gt_div_add_one {p q : ℝ} (hq : 0 < q) (hp : q / (q + 1) < p) : 0 < p :=
  lt_trans (div_pos hq (by linarith)) hp

private lemma hasDerivAt_signedPower_rpow {p x dΦ : ℝ} {u' : ℝ → ℝ} (hp : 1 < p)
    (hdo : HasDerivAt (fun t ↦ signedPower p (u' t)) dΦ x) :
    HasDerivAt (fun s ↦ |u' s| ^ p) (p / (p - 1) * dΦ * u' x) x := by
  have hp' : 1 < conjExponent p := (Real.HolderConjugate.conjExponent hp).symm.lt
  have hexp : (p - 1) * (conjExponent p - 1) = 1 := by
    rw [conjExponent]; field_simp [sub_ne_zero.mpr hp.ne']; ring
  have hsp : signedPower (conjExponent p) (signedPower p (u' x)) = u' x := by
    rcases lt_trichotomy (u' x) 0 with hs | h0 | hs
    · have hneg : signedPower p (u' x) < 0 := by
        rw [signedPower_of_neg p hs]; exact neg_lt_zero.mpr (rpow_pos_of_pos (neg_pos.mpr hs) _)
      rw [signedPower_of_neg _ hneg, signedPower_of_neg p hs, neg_neg,
        ← rpow_mul (neg_pos.mpr hs).le, hexp, rpow_one, neg_neg]
    · simp [h0]
    · rw [signedPower_of_nonneg hp' ((signedPower_nonneg_iff p (u' x)).mpr hs.le),
        signedPower_of_nonneg hp hs.le, ← rpow_mul hs.le, hexp, rpow_one]
  have habs : ∀ s, |u' s| ^ p = |signedPower p (u' s)| ^ conjExponent p := fun s ↦ by
    rw [abs_signedPower hp, conjExponent, ← rpow_mul (abs_nonneg _),
      show (p - 1) * (p / (p - 1)) = p by field_simp [sub_ne_zero.mpr hp.ne']]
  rw [show (fun s ↦ |u' s| ^ p) = fun s ↦ |signedPower p (u' s)| ^ conjExponent p from funext habs]
  refine (((hasDerivAt_abs_rpow (signedPower p (u' x)) hp').congr_deriv
    (by rw [mul_assoc, ← signedPower_def])).comp x hdo).congr_deriv ?_
  rw [hsp, conjExponent]; ring

private lemma neg_and_tendsto_zero_of_deriv_neg {f f' : ℝ → ℝ} {x : ℝ} (hx0 : 0 < x)
    (hf0 : f 0 = 0) (hcont : ContinuousOn f (Icc 0 x))
    (hd : ∀ t ∈ Ioo 0 x, HasDerivAt f (f' t) t ∧ f' t < 0) :
    Tendsto f (𝓝[>] 0) (𝓝 0) ∧ f x < 0 := by
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    conv_rhs => rw [← hf0]
    exact ((hcont.continuousWithinAt ⟨le_rfl, hx0.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ioo_mem_nhdsGT hx0) Ioo_subset_Icc_self)).tendsto
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope f f' hx0 hcont fun t ht ↦ (hd t ht).1
  have hneg := (hd c hc).2
  rw [hslope, hf0, sub_zero, sub_zero, div_neg_iff] at hneg
  exact ⟨hlim, hneg.elim (fun h ↦ by linarith [h.2]) fun h ↦ h.1⟩

/-! ### Generalized trigonometric functions, periods, and half-linear IVP -/

/-- Integral representation of `arcsinPQ p q y` for `0 ≤ y`. -/
theorem arcsinPQ_eq_integral_nonneg (p q : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    arcsinPQ p q y = ∫ t in (0 : ℝ)..y, (1 - t ^ q) ^ (-(1 / p)) := by
  rw [arcsinPQ_def]
  exact intervalIntegral.integral_congr fun t ht ↦ by
    rw [uIcc_of_le hy] at ht; rw [abs_of_nonneg ht.1]

/-- Finite half-period characterization: integral, Beta formula, and `piPQ` coercion for
`1 < p`, `1 < q`. -/
theorem piPQ_beta_and_integral_of_one_lt {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    piPQFinite p q = 2 * ∫ t in (0 : ℝ)..1, (1 - t ^ q) ^ (-(1 / p)) ∧
      piPQFinite p q = 2 / q * ProbabilityTheory.beta (1 / conjExponent p) (1 / q) ∧
      piPQ p q = ((2 / q * ProbabilityTheory.beta (1 / conjExponent p) (1 / q) : ℝ) : EReal) := by
  have h1p : 1 / conjExponent p = 1 - 1 / p := by
    simpa [one_div] using (Real.HolderConjugate.conjExponent hp).one_sub_inv.symm
  have hbeta : piPQFinite p q = 2 / q * ProbabilityTheory.beta (1 / conjExponent p) (1 / q) := by
    rw [piPQFinite_def, h1p]
  exact ⟨by linarith [piPQFinite_div_two_eq_integral hp (zero_lt_one.trans hq)], hbeta,
    by rw [piPQ_of_one_lt q hp, hbeta]⟩

/-- Infinite period characterization for `q / (q + 1) < p ≤ 1`. -/
theorem piPQ_eq_top_and_tendsto_of_le_one {p q : ℝ} (hq : 1 < q) (hp : q / (q + 1) < p)
    (hp1 : p ≤ 1) :
    piPQ p q = ⊤ ∧ Tendsto (fun y : ℝ ↦ 2 * arcsinPQ p q y) (𝓝[<] 1) atTop :=
  ⟨piPQ_of_le_one q hp1, Tendsto.const_mul_atTop zero_lt_two
    (tendsto_arcsinPQ_one_of_le_one (pos_of_gt_div_add_one (zero_lt_one.trans hq) hp) hp1
      (zero_lt_one.trans hq))⟩

/-- `sinPQ p q` maps `[0, piPQ p q / 2)` strictly monotonically and bijectively onto `[0, 1)`. -/
theorem sinPQ_bijOn_halfPeriod {p q : ℝ} (hq : 1 < q) (hp : q / (q + 1) < p) :
    BijOn (sinPQ p q) {x : ℝ | 0 ≤ x ∧ (x : EReal) < piPQ p q / 2} (Ico 0 1) ∧
      StrictMonoOn (sinPQ p q) {x : ℝ | 0 ≤ x ∧ (x : EReal) < piPQ p q / 2} := by
  have hq0 : 0 < q := zero_lt_one.trans hq; have hp0 : 0 < p := pos_of_gt_div_add_one hq0 hp
  refine ⟨⟨fun _ hx ↦ sinPQ_mem_Ico_of_mem_halfPeriod hp0 hq0 hx.1 hx.2, ?_, ?_⟩, ?_⟩
  · intro x₁ hx₁ x₂ hx₂ h
    have h1 := arcsinPQ_sinPQ_of_abs_lt hp0 hq0 (by rw [abs_of_nonneg hx₁.1]; exact hx₁.2)
    have h2 := arcsinPQ_sinPQ_of_abs_lt hp0 hq0 (by rw [abs_of_nonneg hx₂.1]; exact hx₂.2)
    rw [← h1, ← h2, h]
  · exact fun y hy ↦ ⟨arcsinPQ p q y, (bijOn_arcsinPQ_Ico hp0 hq0).mapsTo hy,
      sinPQ_arcsinPQ_of_abs_lt hp0 hq0 ⟨by linarith [hy.1], hy.2⟩⟩
  · exact (strictMonoOn_sinPQ_halfPeriod hp0 hq0).mono fun x hx ↦ by
      rw [mem_ofPred_eq, abs_of_nonneg hx.1]; exact hx.2

/-- Generalized trigonometric Pythagorean identity on `[0, piPQ p q / 2)`. -/
theorem eq_p_add_q {p q x : ℝ} (hq : 1 < q) (hp : q / (q + 1) < p) (hx0 : 0 ≤ x)
    (hx : (x : EReal) < piPQ p q / 2) : cosPQ p q x ^ p + sinPQ p q x ^ q = 1 :=
  cosPQ_rpow_add_sinPQ_rpow (pos_of_gt_div_add_one (zero_lt_one.trans hq) hp)
    (zero_lt_one.trans hq) hx0 hx

/-- Classical Euclidean specialization at `(p, q) = (2, 2)`. -/
theorem trig_two_two_reduction (x : ℝ) :
    sinPQ 2 2 x = sin x ∧ cosPQ 2 2 x = cos x ∧ piPQFinite 2 2 = π :=
  ⟨sinPQ_two_two x, cosPQ_two_two x, piPQFinite_two_two⟩

/-- Explicit chain-rule energy derivative for the half-linear ODE. -/
theorem hasDerivAt_halfLinear_energy_formula {p q x dΦ : ℝ} {u u' : ℝ → ℝ}
    (hp : 1 < p) (hq : 1 < q) (hdu : HasDerivAt u (u' x) x)
    (hdo : HasDerivAt (fun t ↦ signedPower p (u' t)) dΦ x) :
    HasDerivAt (fun t ↦ |u' t| ^ p + |u t| ^ q)
      ((p / (p - 1) * dΦ + q * signedPower q (u x)) * u' x) x :=
  ((hasDerivAt_signedPower_rpow hp hdo).add
    (((hasDerivAt_abs_rpow (u x) hq).congr_deriv
      (by rw [mul_assoc, ← signedPower_def])).comp x hdu)).congr_deriv (by ring)

/-- Energy-conservation derivative along the trigonometric half-linear ODE. -/
theorem hasDerivAt_halfLinear_energy_zero {p q x : ℝ} {u u' : ℝ → ℝ}
    (hp : 1 < p) (hq : 1 < q) (hdu : HasDerivAt u (u' x) x)
    (hdo : HasDerivAt (fun t ↦ signedPower p (u' t))
      (-((p - 1) * q / p) * signedPower q (u x)) x) :
    HasDerivAt (fun t ↦ |u' t| ^ p + |u t| ^ q) 0 x := by
  refine (hasDerivAt_halfLinear_energy_formula hp hq hdu hdo).congr_deriv ?_
  rw [show p / (p - 1) * (-((p - 1) * q / p) * signedPower q (u x)) +
    q * signedPower q (u x) = 0 by
      field_simp [(zero_lt_one.trans hp).ne', sub_ne_zero.mpr hp.ne']; ring, zero_mul]

/-- `sinPQ p q` satisfies the half-linear IVP locally and (when `1 < p`) globally. -/
theorem sinPQ_satisfies_halfLinearIVP {p q : ℝ} (hq : 1 < q) (hp : q / (q + 1) < p) :
    sinPQ p q 0 = 0 ∧ cosPQ p q 0 = 1 ∧
      (∀ x : ℝ, ((|x| : ℝ) : EReal) < piPQ p q / 2 →
        HasDerivAt (sinPQ p q) (cosPQ p q x) x ∧
          HasDerivAt (fun t ↦ signedPower p (cosPQ p q t))
            (-((p - 1) * q / p) * signedPower q (sinPQ p q x)) x) ∧
      (1 < p → ∀ x : ℝ, HasDerivAt (sinPQ p q) (cosPQ p q x) x ∧
        HasDerivAt (fun t ↦ signedPower p (cosPQ p q t))
          (-((p - 1) * q / p) * signedPower q (sinPQ p q x)) x) :=
  have hq0 := zero_lt_one.trans hq; have hp0 := pos_of_gt_div_add_one hq0 hp
  ⟨sinPQ_zero hp0 hq0, cosPQ_zero hp0 hq0,
    fun _ hx ↦ ⟨hasDerivAt_sinPQ_of_abs_lt hp0 hq0 hx,
      hasDerivAt_signedPower_cosPQ_of_abs_lt hp0 hq hx⟩,
    fun hp1 x ↦ ⟨hasDerivAt_sinPQ hp1 hq0 x, hasDerivAt_signedPower_cosPQ hp1 hq x⟩⟩

/-- Uniqueness for the trigonometric half-linear IVP on `[0, b)`. -/
theorem sinPQ_ivp_unique {p q b : ℝ} {u u' : ℝ → ℝ} (hp : 1 < p) (hq : 1 < q)
    (hb : b ≤ piPQFinite p q / 2) (hu0 : u 0 = 0) (hu'0 : u' 0 = 1)
    (hdu : ∀ x ∈ Ico 0 b, HasDerivAt u (u' x) x)
    (hdo : ∀ x ∈ Ico 0 b, HasDerivAt (fun t ↦ signedPower p (u' t))
      (-((p - 1) * q / p) * signedPower q (u x)) x) :
    ∀ x ∈ Ico 0 b, u x = sinPQ p q x :=
  eq_sinPQ_of_halfLinearODE hp hq hb hu0 hu'0 hdu hdo

/-- Harmonic oscillator IVP reduction at `(p, q) = (2, 2)`. -/
theorem sinPQ_two_two_harmonic_ivp (x : ℝ) :
    sinPQ 2 2 0 = 0 ∧ cosPQ 2 2 0 = 1 ∧ HasDerivAt (cosPQ 2 2) (-sinPQ 2 2 x) x := by
  refine ⟨by simp [sinPQ_two_two], by simp [cosPQ_two_two], ?_⟩
  rw [show cosPQ 2 2 = cos from funext cosPQ_two_two,
    show sinPQ 2 2 = sin from funext sinPQ_two_two]
  exact hasDerivAt_cos x

/-! ### Generalized hyperbolic functions and `dualParam` -/

/-- Integral representation of `arsinhPQ p q y` for `0 ≤ y`. -/
theorem arsinhPQ_eq_integral_nonneg (p q : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    arsinhPQ p q y = ∫ t in (0 : ℝ)..y, (1 + t ^ q) ^ (-(1 / p)) := by
  rw [arsinhPQ_def]
  exact intervalIntegral.integral_congr fun t ht ↦ by
    rw [uIcc_of_le hy] at ht; rw [abs_of_nonneg ht.1]

/-- Algebraic, involution, domain-preservation, and `1 < r ↔ p < q` identities for
`dualParam p q`. -/
theorem dualParam_properties {p q : ℝ} (hq : 1 < q) (hp : q / (q + 1) < p) :
    dualParam p q = p * q / (p * q + p - q) ∧ 1 / p + 1 / dualParam p q = 1 + 1 / q ∧
      (q / (q + 1) < dualParam p q ↔ q / (q + 1) < p) ∧
      dualParam (dualParam p q) q = p ∧ (1 < dualParam p q ↔ p < q) :=
  have hq0 := zero_lt_one.trans hq
  ⟨dualParam_def p q, one_div_add_one_div_dualParam_of_gt hq0 hp, dualParam_gt_div_add_one_iff hq0,
    dualParam_dualParam hq0 hp, one_lt_dualParam_iff hq0 hp⟩

/-- Improper integral identity and limit at `+∞` when `q / (q + 1) < p < q`. -/
theorem arsinhPQ_improper_integral_eq {p q : ℝ} (hq : 1 < q) (hp : q / (q + 1) < p)
    (hpq : p < q) :
    Tendsto (arsinhPQ p q) atTop (𝓝 (piPQFinite (dualParam p q) q / 2)) ∧
      ∫ t in Ioi (0 : ℝ), (1 + t ^ q) ^ (-(1 / p)) =
        ∫ s in (0 : ℝ)..1, (1 - s ^ q) ^ (-(1 / dualParam p q)) ∧
      ∫ s in (0 : ℝ)..1, (1 - s ^ q) ^ (-(1 / dualParam p q)) =
        piPQFinite (dualParam p q) q / 2 := by
  have hq0 := zero_lt_one.trans hq
  have hpi := (piPQFinite_div_two_eq_integral ((one_lt_dualParam_iff hq0 hp).mpr hpq) hq0).symm
  exact ⟨tendsto_arsinhPQ_atTop_of_lt hq0 hp hpq,
    by rw [integral_one_add_rpow_Ioi hq0 hp hpq, hpi], hpi⟩

/-- `sinhPQ p q` maps `[0, piPQ (dualParam p q) q / 2)` strictly monotonically and bijectively
onto `[0, ∞)`. -/
theorem sinhPQ_bijOn_halfPeriod {p q : ℝ} (hq : 1 < q) (hp : q / (q + 1) < p) :
    BijOn (sinhPQ p q) {x : ℝ | 0 ≤ x ∧ (x : EReal) < piPQ (dualParam p q) q / 2} (Ici 0) ∧
      StrictMonoOn (sinhPQ p q) {x : ℝ | 0 ≤ x ∧ (x : EReal) < piPQ (dualParam p q) q / 2} := by
  have hq0 := zero_lt_one.trans hq
  refine ⟨⟨fun _ hx ↦ sinhPQ_nonneg_of_mem_halfPeriod hq0 hp hx.1 hx.2, ?_, ?_⟩, ?_⟩
  · intro x₁ hx₁ x₂ hx₂ h
    have h1 := arsinhPQ_sinhPQ_of_abs_lt hq0 hp (by rw [abs_of_nonneg hx₁.1]; exact hx₁.2)
    have h2 := arsinhPQ_sinhPQ_of_abs_lt hq0 hp (by rw [abs_of_nonneg hx₂.1]; exact hx₂.2)
    rw [← h1, ← h2, h]
  · exact fun y hy ↦ ⟨arsinhPQ p q y, (bijOn_arsinhPQ_Ici hq0 hp).mapsTo hy,
      sinhPQ_arsinhPQ hq0 hp y⟩
  · exact (strictMonoOn_sinhPQ_halfPeriod hq0 hp).mono fun x hx ↦ by
      rw [mem_ofPred_eq, abs_of_nonneg hx.1]; exact hx.2

/-- Blow-up limit of `sinhPQ p q` at the finite right endpoint when `p < q`. -/
theorem tendsto_sinhPQ_atTop_of_lt {p q : ℝ} (hq : 1 < q) (hp : q / (q + 1) < p)
    (hpq : p < q) :
    Tendsto (sinhPQ p q) (𝓝[<] (piPQFinite (dualParam p q) q / 2)) atTop := by
  have hq0 := zero_lt_one.trans hq
  have hr1 : 1 < dualParam p q := (one_lt_dualParam_iff hq0 hp).mpr hpq
  rw [tendsto_atTop]; intro M
  set M' : ℝ := max M 0; set a : ℝ := arsinhPQ p q M'
  have ha0 : 0 ≤ a := by
    rw [← arsinhPQ_zero p q]; exact (strictMono_arsinhPQ p hq0).monotone (le_max_right M 0)
  have ha_abs : ((|a| : ℝ) : EReal) < piPQ (dualParam p q) q / 2 :=
    (bijOn_arsinhPQ hq0 hp).mapsTo (mem_univ M')
  have ha_lt : a < piPQFinite (dualParam p q) q / 2 :=
    (abs_lt.mp (coe_lt_piPQ_div_two_iff.mp ha_abs hr1)).2
  filter_upwards [Ioo_mem_nhdsLT ha_lt] with x hx
  have hx_half : ((|x| : ℝ) : EReal) < piPQ (dualParam p q) q / 2 := by
    rw [abs_of_nonneg (le_trans ha0 hx.1.le), coe_lt_piPQ_div_two_iff]; exact fun _ ↦ hx.2
  have hmono := strictMonoOn_sinhPQ_halfPeriod hq0 hp ha_abs hx_half hx.1
  rw [sinhPQ_arsinhPQ hq0 hp M'] at hmono
  exact le_trans (le_max_left M 0) hmono.le

/-- Global divergence of `sinhPQ p q` at `+∞` when `q ≤ p`. -/
theorem tendsto_sinhPQ_atTop_of_le {p q : ℝ} (hq : 1 < q) (hqp : q ≤ p) :
    Tendsto (sinhPQ p q) atTop atTop := by
  have hq0 := zero_lt_one.trans hq
  have hp : q / (q + 1) < p := lt_of_lt_of_le (div_lt_self hq0 (by linarith)) hqp
  have hpi : ∀ z : ℝ, ((|z| : ℝ) : EReal) < piPQ (dualParam p q) q / 2 := fun _ ↦
    coe_lt_piPQ_div_two_iff.mpr fun hr1 ↦ absurd ((one_lt_dualParam_iff hq0 hp).mp hr1) hqp.not_gt
  rw [tendsto_atTop]; intro M; rw [eventually_atTop]
  refine ⟨arsinhPQ p q M, fun x hx ↦ ?_⟩
  have hmono := (strictMonoOn_sinhPQ_halfPeriod hq0 hp).monotoneOn (hpi _) (hpi _) hx
  rwa [sinhPQ_arsinhPQ hq0 hp M] at hmono

/-- Generalized hyperbolic Pythagorean identity on `[0, piPQ (dualParam p q) q / 2)`. -/
theorem eq_p_sub_q {p q x : ℝ} (hq : 1 < q) (hp : q / (q + 1) < p) (hx0 : 0 ≤ x)
    (hx : (x : EReal) < piPQ (dualParam p q) q / 2) :
    coshPQ p q x ^ p - sinhPQ p q x ^ q = 1 :=
  coshPQ_rpow_sub_sinhPQ_rpow (zero_lt_one.trans hq) hp hx0 hx

/-- Energy-conservation derivative along the hyperbolic half-linear ODE. -/
theorem hasDerivAt_hyperbolic_energy_zero {p q x : ℝ} {u u' : ℝ → ℝ}
    (hp : 1 < p) (hq : 1 < q) (hdu : HasDerivAt u (u' x) x)
    (hdo : HasDerivAt (fun t ↦ signedPower p (u' t))
      (((p - 1) * q / p) * signedPower q (u x)) x) :
    HasDerivAt (fun t ↦ |u' t| ^ p - |u t| ^ q) 0 x := by
  refine ((hasDerivAt_signedPower_rpow hp hdo).sub (((hasDerivAt_abs_rpow (u x) hq).congr_deriv
    (by rw [mul_assoc, ← signedPower_def])).comp x hdu)).congr_deriv ?_
  field_simp [(zero_lt_one.trans hp).ne', sub_ne_zero.mpr hp.ne']; ring

/-- `sinhPQ p q` satisfies the hyperbolic half-linear IVP on
`{|x| < piPQ (dualParam p q) q / 2}`. -/
theorem sinhPQ_satisfies_halfLinearIVP {p q : ℝ} (hq : 1 < q) (hp : q / (q + 1) < p) :
    sinhPQ p q 0 = 0 ∧ coshPQ p q 0 = 1 ∧
      ∀ x : ℝ, ((|x| : ℝ) : EReal) < piPQ (dualParam p q) q / 2 →
        HasDerivAt (sinhPQ p q) (coshPQ p q x) x ∧
          HasDerivAt (fun t ↦ signedPower p (coshPQ p q t))
            (((p - 1) * q / p) * signedPower q (sinhPQ p q x)) x :=
  have hq0 := zero_lt_one.trans hq
  ⟨sinhPQ_zero hq0 hp, coshPQ_zero hq0 hp, fun _ hx ↦
    ⟨hasDerivAt_sinhPQ_of_abs_lt hq0 hp hx, hasDerivAt_signedPower_coshPQ_of_abs_lt hq hp hx⟩⟩

/-- Uniqueness for the hyperbolic half-linear IVP on `[0, b)`. -/
theorem sinhPQ_ivp_unique {p q b : ℝ} {u u' : ℝ → ℝ} (hp : 1 < p) (hq : 1 < q)
    (hb : (b : EReal) ≤ piPQ (dualParam p q) q / 2) (hu0 : u 0 = 0) (hu'0 : u' 0 = 1)
    (hdu : ∀ x ∈ Ico 0 b, HasDerivAt u (u' x) x)
    (hdo : ∀ x ∈ Ico 0 b, HasDerivAt (fun t ↦ signedPower p (u' t))
      (((p - 1) * q / p) * signedPower q (u x)) x) :
    ∀ x ∈ Ico 0 b, u x = sinhPQ p q x :=
  eq_sinhPQ_of_halfLinearODE hp hq hb hu0 hu'0 hdu hdo

/-- Classical hyperbolic specialization at `(p, q) = (2, 2)`. -/
theorem hyperbolic_two_two_reduction (x : ℝ) :
    sinhPQ 2 2 x = sinh x ∧ coshPQ 2 2 x = cosh x ∧ piPQ (dualParam 2 2) 2 = ⊤ :=
  ⟨sinhPQ_two_two x, coshPQ_two_two x, by rw [dualParam_two_two, piPQ_of_le_one 2 le_rfl]⟩

/-! ### `(1, 2)` observation, duality lemmas, and Pythagorean conversions -/

/-- `(1, 2)` observation relating `sinh`, `cosh`, and `(1, 2)` generalized trig functions. -/
theorem observation_one_two (x : ℝ) {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    arcsinPQ 1 2 y = Real.artanh y ∧ sinPQ 1 2 x = tanh x ∧
      cosPQ 1 2 x = 1 / cosh x ^ 2 ∧
      sinh x = sinPQ 1 2 x / √(cosPQ 1 2 x) ∧ cosh x = 1 / √(cosPQ 1 2 x) := by
  have hc : 0 < cosh x := cosh_pos x
  refine ⟨arcsinPQ_one_two hy, sinPQ_one_two x, cosPQ_one_two x, ?_, ?_⟩
  · rw [sinPQ_one_two, cosPQ_one_two, one_div, sqrt_inv, sqrt_sq hc.le, div_inv_eq_mul,
      tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ hc.ne']
  · rw [cosPQ_one_two, show (1 : ℝ) / cosh x ^ 2 = (cosh x ^ 2)⁻¹ from one_div _, sqrt_inv,
      sqrt_sq hc.le, one_div, inv_inv]

/-- Expressing generalized hyperbolic functions via dual generalized trigonometric functions. -/
theorem lem_sinhtosin {p q x : ℝ} (hq : 1 < q) (hp : q / (q + 1) < p) (hx0 : 0 ≤ x)
    (hx : (x : EReal) < piPQ (dualParam p q) q / 2) :
    sinhPQ p q x = sinPQ (dualParam p q) q x / cosPQ (dualParam p q) q x ^ (dualParam p q / q) ∧
      coshPQ p q x = 1 / cosPQ (dualParam p q) q x ^ (dualParam p q / p) := by
  set r : ℝ := dualParam p q
  have hq0 := zero_lt_one.trans hq; have hp0 := pos_of_gt_div_add_one hq0 hp
  have hr0 := dualParam_pos hq0 hp
  have hc_pos := cosPQ_pos_of_abs_lt hr0 hq0 (by rwa [abs_of_nonneg hx0])
  have hs0 := (sinPQ_mem_Ico_of_mem_halfPeriod hr0 hq0 hx0 hx).1
  have hpt := eq_p_add_q hq ((dualParam_gt_div_add_one_iff hq0).mpr hp) hx0 hx
  have hsinh : sinhPQ p q x = sinPQ r q x / cosPQ r q x ^ (r / q) := by
    have harc := arsinhPQ_eq_arcsinPQ_dualParam hq0 hp (sinPQ r q x / cosPQ r q x ^ (r / q))
    have hdp : 0 < cosPQ r q x ^ (r / q) := rpow_pos_of_pos hc_pos _
    have hcrp : 0 < cosPQ r q x ^ r := rpow_pos_of_pos hc_pos _
    have hsub : sinPQ r q x / cosPQ r q x ^ (r / q) *
        (1 + |sinPQ r q x / cosPQ r q x ^ (r / q)| ^ q) ^ (-(1 / q)) = sinPQ r q x := by
      rw [abs_div, abs_of_nonneg hs0, abs_of_pos hdp, div_rpow hs0 hdp.le, ← rpow_mul hc_pos.le,
        show (r / q) * q = r by field_simp [hq0.ne'], one_add_div hcrp.ne', hpt, one_div,
        inv_rpow hcrp.le, rpow_neg hcrp.le, inv_inv, ← rpow_mul hc_pos.le,
        show r * (1 / q) = r / q by ring, div_mul_cancel₀ _ hdp.ne']
    rw [hsub, arcsinPQ_sinPQ_of_abs_lt hr0 hq0 (by rwa [abs_of_nonneg hx0])] at harc
    exact (strictMono_arsinhPQ p hq0).injective
      ((arsinhPQ_sinhPQ_of_abs_lt hq0 hp (by rwa [abs_of_nonneg hx0])).trans harc.symm)
  refine ⟨hsinh, ?_⟩
  have hch_pos := coshPQ_pos_of_abs_lt hq0 hp (by rwa [abs_of_nonneg hx0])
  have hch_p : coshPQ p q x ^ p = (cosPQ r q x ^ r)⁻¹ := by
    have hsq : sinhPQ p q x ^ q = sinPQ r q x ^ q / cosPQ r q x ^ r := by
      rw [hsinh, div_rpow hs0 (rpow_pos_of_pos hc_pos _).le, ← rpow_mul hc_pos.le,
        show (r / q) * q = r by field_simp [hq0.ne']]
    rw [← one_div, ← hpt, add_div, div_self (rpow_pos_of_pos hc_pos r).ne', ← hsq]
    linarith [eq_p_sub_q hq hp hx0 hx]
  have h1p := congrArg (· ^ (1 / p)) hch_p
  rwa [← rpow_mul hch_pos.le, mul_one_div_cancel hp0.ne', rpow_one,
    inv_rpow (rpow_pos_of_pos hc_pos r).le, ← rpow_mul hc_pos.le,
    show r * (1 / p) = r / p by ring, ← one_div] at h1p

/-- Expressing generalized trigonometric functions via dual generalized hyperbolic functions,
deduced directly from `lem_sinhtosin` at `r` and `dualParam_dualParam`. -/
theorem lem_sintosinh {p q x : ℝ} (hq : 1 < q) (hp : q / (q + 1) < p) (hx0 : 0 ≤ x)
    (hx : (x : EReal) < piPQ p q / 2) :
    sinPQ p q x = sinhPQ (dualParam p q) q x / coshPQ (dualParam p q) q x ^ (dualParam p q / q) ∧
      cosPQ p q x = 1 / coshPQ (dualParam p q) q x ^ (dualParam p q / p) := by
  set r : ℝ := dualParam p q
  have hq0 := zero_lt_one.trans hq; have hp0 := pos_of_gt_div_add_one hq0 hp
  have hr0 := dualParam_pos hq0 hp; have hr := (dualParam_gt_div_add_one_iff hq0).mpr hp
  have hrr : dualParam r q = p := dualParam_dualParam hq0 hp
  obtain ⟨hsinh_r, hcosh_r⟩ := lem_sinhtosin hq hr hx0 (by rw [hrr]; exact hx)
  rw [hrr] at hsinh_r hcosh_r
  have hcos_pos := cosPQ_pos_of_abs_lt hp0 hq0 (by rwa [abs_of_nonneg hx0])
  have hcosh_pos := coshPQ_pos_of_abs_lt hq0 hr (by rw [abs_of_nonneg hx0, hrr]; exact hx)
  have hcos : cosPQ p q x = 1 / coshPQ r q x ^ (r / p) := by
    have hpow := congrArg (· ^ (r / p)) hcosh_r
    rw [one_div, inv_rpow (rpow_pos_of_pos hcos_pos _).le, ← rpow_mul hcos_pos.le] at hpow
    dsimp only [r] at hpow hr0
    rw [show (p / dualParam p q) * (dualParam p q / p) = 1 by field_simp [hp0.ne', hr0.ne'],
      rpow_one] at hpow
    rw [← inv_inv (cosPQ p q x), ← hpow, one_div]
  have hsin : sinPQ p q x = sinhPQ r q x / coshPQ r q x ^ (r / q) := by
    have hmul : sinPQ p q x = sinhPQ r q x * cosPQ p q x ^ (p / q) := by
      rw [hsinh_r, div_mul_cancel₀ _ (rpow_pos_of_pos hcos_pos _).ne']
    rw [hmul, hcos, one_div, inv_rpow (rpow_pos_of_pos hcosh_pos _).le, ← rpow_mul hcosh_pos.le,
      show (r / p) * (p / q) = r / q by field_simp [hp0.ne'], ← div_eq_mul_inv]
  exact ⟨hsin, hcos⟩

/-- Direct conversion between the trigonometric and hyperbolic Pythagorean identities. -/
theorem pythagorean_duality_conversions {p q x : ℝ} (hq : 1 < q) (hp : q / (q + 1) < p)
    (hx0 : 0 ≤ x) :
    ((x : EReal) < piPQ p q / 2 → cosPQ p q x ^ p + sinPQ p q x ^ q = 1 →
      coshPQ (dualParam p q) q x ^ dualParam p q - sinhPQ (dualParam p q) q x ^ q = 1) ∧
    ((x : EReal) < piPQ (dualParam p q) q / 2 →
      coshPQ p q x ^ p - sinhPQ p q x ^ q = 1 →
      cosPQ (dualParam p q) q x ^ dualParam p q + sinPQ (dualParam p q) q x ^ q = 1) := by
  set r : ℝ := dualParam p q
  have hq0 := zero_lt_one.trans hq; have hp0 := pos_of_gt_div_add_one hq0 hp
  have hr0 := dualParam_pos hq0 hp; have hr := (dualParam_gt_div_add_one_iff hq0).mpr hp
  refine ⟨fun hx htrig ↦ ?_, fun hx hhyp ↦ ?_⟩
  · have hxr : (x : EReal) < piPQ (dualParam r q) q / 2 := by
      rw [dualParam_dualParam hq0 hp]; exact hx
    have hc := coshPQ_pos_of_abs_lt hq0 hr (by rwa [abs_of_nonneg hx0])
    have hs := sinhPQ_nonneg_of_mem_halfPeriod hq0 hr hx0 hxr
    obtain ⟨hsin, hcos⟩ := lem_sintosinh hq hp hx0 hx
    rw [show cosPQ p q x ^ p = 1 / coshPQ r q x ^ r by
          rw [hcos, one_div, inv_rpow (rpow_pos_of_pos hc _).le, ← rpow_mul hc.le,
            div_mul_cancel₀ _ hp0.ne', one_div],
        show sinPQ p q x ^ q = sinhPQ r q x ^ q / coshPQ r q x ^ r by
          rw [hsin, div_rpow hs (rpow_pos_of_pos hc _).le, ← rpow_mul hc.le,
            div_mul_cancel₀ _ hq0.ne'],
        ← add_div, div_eq_one_iff_eq (rpow_pos_of_pos hc r).ne'] at htrig
    linarith
  · have hc := cosPQ_pos_of_abs_lt hr0 hq0 (by rwa [abs_of_nonneg hx0])
    have hs := (sinPQ_mem_Ico_of_mem_halfPeriod hr0 hq0 hx0 hx).1
    obtain ⟨hsinh, hcosh⟩ := lem_sinhtosin hq hp hx0 hx
    rw [show coshPQ p q x ^ p = 1 / cosPQ r q x ^ r by
          rw [hcosh, one_div, inv_rpow (rpow_pos_of_pos hc _).le, ← rpow_mul hc.le,
            div_mul_cancel₀ _ hp0.ne', one_div],
        show sinhPQ p q x ^ q = sinPQ r q x ^ q / cosPQ r q x ^ r by
          rw [hsinh, div_rpow hs (rpow_pos_of_pos hc _).le, ← rpow_mul hc.le,
            div_mul_cancel₀ _ hq0.ne'],
        ← sub_div, div_eq_one_iff_eq (rpow_pos_of_pos hc r).ne'] at hhyp
    linarith

/-! ### Mitrinović–Adamović inequality via double-derivative proof -/

/-- Auxiliary function `x - sinPQ p q x * cosPQ p q x ^ (-(1 / (q + 1)))`. -/
def maiAux (p q x : ℝ) : ℝ := x - sinPQ p q x * cosPQ p q x ^ (-(1 / (q + 1)))

/-- Explicit first derivative formula for `maiAux`. -/
def maiAuxDeriv (p q x : ℝ) : ℝ :=
  1 - cosPQ p q x ^ (q / (q + 1)) -
    q / (p * (q + 1)) * sinPQ p q x ^ q * cosPQ p q x ^ (q / (q + 1) - p)

/-- Explicit second derivative formula for `maiAux`. -/
def maiAuxSecondDeriv (p q x : ℝ) : ℝ :=
  -(q ^ 2 * (p * q + p - q) / (p ^ 2 * (q + 1) ^ 2)) *
    sinPQ p q x ^ (2 * q - 1) * cosPQ p q x ^ ((2 * q + 1) / (q + 1) - 2 * p)

/-- Definitional unfolding of `maiAux`. -/
theorem maiAux_def (p q x : ℝ) :
    maiAux p q x = x - sinPQ p q x * cosPQ p q x ^ (-(1 / (q + 1))) := by rw [maiAux]

/-- Definitional unfolding of `maiAuxDeriv`. -/
theorem maiAuxDeriv_def (p q x : ℝ) :
    maiAuxDeriv p q x = 1 - cosPQ p q x ^ (q / (q + 1)) -
      q / (p * (q + 1)) * sinPQ p q x ^ q * cosPQ p q x ^ (q / (q + 1) - p) := by rw [maiAuxDeriv]

/-- Definitional unfolding of `maiAuxSecondDeriv`. -/
theorem maiAuxSecondDeriv_def (p q x : ℝ) :
    maiAuxSecondDeriv p q x = -(q ^ 2 * (p * q + p - q) / (p ^ 2 * (q + 1) ^ 2)) *
      sinPQ p q x ^ (2 * q - 1) * cosPQ p q x ^ ((2 * q + 1) / (q + 1) - 2 * p) := by
  rw [maiAuxSecondDeriv]

/-- First derivative formula `HasDerivAt (maiAux p q) (maiAuxDeriv p q x) x`. -/
theorem hasDerivAt_maiAux {p q x : ℝ} (hq : 1 < q) (hp : q / (q + 1) < p) (hx0 : 0 < x)
    (hx : (x : EReal) < piPQ p q / 2) : HasDerivAt (maiAux p q) (maiAuxDeriv p q x) x := by
  have hq0 := zero_lt_one.trans hq; have hp0 := pos_of_gt_div_add_one hq0 hp
  have hx_a : ((|x| : ℝ) : EReal) < piPQ p q / 2 := by rwa [abs_of_pos hx0]
  have hc := cosPQ_pos_of_abs_lt hp0 hq0 hx_a; have hs := sinPQ_pos_of_mem_halfPeriod hp0 hq0 hx0 hx
  have hcd : HasDerivAt (cosPQ p q)
      (-(q / p) * cosPQ p q x ^ (2 - p) * sinPQ p q x ^ (q - 1)) x := by
    simpa [signedPower_of_nonneg hq hs.le] using hasDerivAt_cosPQ_of_abs_lt hp0 hq hx_a
  have hpd := (hasDerivAt_rpow_const (p := -(1 / (q + 1))) (Or.inl hc.ne')).comp x hcd
  refine ((hasDerivAt_id x).sub ((hasDerivAt_sinPQ_of_abs_lt hp0 hq0 hx_a).mul hpd)).congr_deriv ?_
  dsimp only [Function.comp_def]; rw [maiAuxDeriv_def]; have hq1 : q + 1 ≠ 0 := by linarith
  have hc1 : cosPQ p q x * cosPQ p q x ^ (-(1 / (q + 1))) = cosPQ p q x ^ (q / (q + 1)) := by
    conv_lhs => lhs; rw [← rpow_one (cosPQ p q x)]
    rw [← rpow_add hc]; congr 1; field_simp [hq1]; ring
  have hc2 : cosPQ p q x ^ (-(1 / (q + 1)) - 1) * cosPQ p q x ^ (2 - p) =
      cosPQ p q x ^ (q / (q + 1) - p) := by
    rw [← rpow_add hc]; congr 1; field_simp [hq1]; ring
  have hs1 : sinPQ p q x * sinPQ p q x ^ (q - 1) = sinPQ p q x ^ q := by
    conv_lhs => lhs; rw [← rpow_one (sinPQ p q x)]
    rw [← rpow_add hs, add_sub_cancel]
  have halg : cosPQ p q x * cosPQ p q x ^ (-(1 / (q + 1))) + sinPQ p q x *
      (-(1 / (q + 1)) * cosPQ p q x ^ (-(1 / (q + 1)) - 1) *
        (-(q / p) * cosPQ p q x ^ (2 - p) * sinPQ p q x ^ (q - 1))) =
      cosPQ p q x ^ (q / (q + 1)) +
        q / (p * (q + 1)) * sinPQ p q x ^ q * cosPQ p q x ^ (q / (q + 1) - p) := by
    calc _ = cosPQ p q x ^ (q / (q + 1)) + (1 / (q + 1) * (q / p)) *
          (sinPQ p q x * sinPQ p q x ^ (q - 1)) *
          (cosPQ p q x ^ (-(1 / (q + 1)) - 1) * cosPQ p q x ^ (2 - p)) := by rw [hc1]; ring
      _ = _ := by rw [hs1, hc2]; field_simp [hp0.ne', hq1]
  linarith

/-- Second derivative formula `HasDerivAt (maiAuxDeriv p q) (maiAuxSecondDeriv p q x) x`. -/
theorem hasDerivAt_maiAuxDeriv {p q x : ℝ} (hq : 1 < q) (hp : q / (q + 1) < p) (hx0 : 0 < x)
    (hx : (x : EReal) < piPQ p q / 2) :
    HasDerivAt (maiAuxDeriv p q) (maiAuxSecondDeriv p q x) x := by
  have hq0 := zero_lt_one.trans hq; have hp0 := pos_of_gt_div_add_one hq0 hp
  have hx_a : ((|x| : ℝ) : EReal) < piPQ p q / 2 := by rwa [abs_of_pos hx0]
  have hc := cosPQ_pos_of_abs_lt hp0 hq0 hx_a; have hs := sinPQ_pos_of_mem_halfPeriod hp0 hq0 hx0 hx
  have hcd : HasDerivAt (cosPQ p q)
      (-(q / p) * cosPQ p q x ^ (2 - p) * sinPQ p q x ^ (q - 1)) x := by
    simpa [signedPower_of_nonneg hq hs.le] using hasDerivAt_cosPQ_of_abs_lt hp0 hq hx_a
  have hc1_d := (hasDerivAt_rpow_const (p := q / (q + 1)) (Or.inl hc.ne')).comp x hcd
  have hsq_d := (hasDerivAt_rpow_const (p := q) (Or.inl hs.ne')).comp x
    (hasDerivAt_sinPQ_of_abs_lt hp0 hq0 hx_a)
  have hc2_d := (hasDerivAt_rpow_const (p := q / (q + 1) - p) (Or.inl hc.ne')).comp x hcd
  refine (((hasDerivAt_const x (1 : ℝ)).sub hc1_d).sub
    ((hsq_d.const_mul (q / (p * (q + 1)))).mul hc2_d)).congr_deriv ?_
  dsimp only [Function.comp_def]; rw [maiAuxSecondDeriv_def]; have hq1 : q + 1 ≠ 0 := by linarith
  have hce1 : cosPQ p q x ^ (q / (q + 1) - 1) * cosPQ p q x ^ (2 - p) =
      cosPQ p q x ^ (q / (q + 1) + 1 - p) := by rw [← rpow_add hc]; congr 1; ring
  have hce2 : cosPQ p q x ^ (q / (q + 1) - p - 1) * cosPQ p q x ^ (2 - p) =
      cosPQ p q x ^ ((2 * q + 1) / (q + 1) - 2 * p) := by
    rw [← rpow_add hc]; congr 1; field_simp [hq1]; ring
  have hce3 : cosPQ p q x * cosPQ p q x ^ (q / (q + 1) - p) =
      cosPQ p q x ^ (q / (q + 1) + 1 - p) := by
    conv_lhs => lhs; rw [← rpow_one (cosPQ p q x)]
    rw [← rpow_add hc]; congr 1; ring
  have hse : sinPQ p q x ^ q * sinPQ p q x ^ (q - 1) = sinPQ p q x ^ (2 * q - 1) := by
    rw [← rpow_add hs]; congr 1; ring
  have hsplit : 0 - q / (q + 1) * cosPQ p q x ^ (q / (q + 1) - 1) *
      (-(q / p) * cosPQ p q x ^ (2 - p) * sinPQ p q x ^ (q - 1)) -
      (q / (p * (q + 1)) * (q * sinPQ p q x ^ (q - 1) * cosPQ p q x) *
        cosPQ p q x ^ (q / (q + 1) - p) + q / (p * (q + 1)) * sinPQ p q x ^ q *
        ((q / (q + 1) - p) * cosPQ p q x ^ (q / (q + 1) - p - 1) *
          (-(q / p) * cosPQ p q x ^ (2 - p) * sinPQ p q x ^ (q - 1)))) =
      q ^ 2 / (p * (q + 1)) * sinPQ p q x ^ (q - 1) *
        (cosPQ p q x ^ (q / (q + 1) - 1) * cosPQ p q x ^ (2 - p)) -
      q ^ 2 / (p * (q + 1)) * sinPQ p q x ^ (q - 1) *
        (cosPQ p q x * cosPQ p q x ^ (q / (q + 1) - p)) +
      (q / (p * (q + 1)) * (q / (q + 1) - p) * (q / p)) *
        (sinPQ p q x ^ q * sinPQ p q x ^ (q - 1)) *
        (cosPQ p q x ^ (q / (q + 1) - p - 1) * cosPQ p q x ^ (2 - p)) := by
    field_simp [hp0.ne', hq1]; ring
  rw [hsplit, hce1, hce3, hse, hce2, sub_self, zero_add]
  congr 2; field_simp [hp0.ne', hq1]; ring

/-- Negativity of `maiAuxSecondDeriv p q x` on `(0, piPQ p q / 2)`. -/
theorem maiAuxSecondDeriv_neg {p q x : ℝ} (hq : 1 < q) (hp : q / (q + 1) < p) (hx0 : 0 < x)
    (hx : (x : EReal) < piPQ p q / 2) : maiAuxSecondDeriv p q x < 0 := by
  have hq0 := zero_lt_one.trans hq; have hp0 := pos_of_gt_div_add_one hq0 hp
  have hden : 0 < p * q + p - q := by
    have := (div_lt_iff₀ (by linarith : 0 < q + 1)).mp hp; linarith
  have hcoeff : 0 < q ^ 2 * (p * q + p - q) / (p ^ 2 * (q + 1) ^ 2) := by positivity
  rw [maiAuxSecondDeriv_def]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hcoeff)
    (rpow_pos_of_pos (sinPQ_pos_of_mem_halfPeriod hp0 hq0 hx0 hx) _))
    (rpow_pos_of_pos (cosPQ_pos_of_abs_lt hp0 hq0 (by rwa [abs_of_pos hx0])) _)

private lemma continuousOn_maiAux_and_deriv {p q x : ℝ} (hq : 1 < q) (hp : q / (q + 1) < p)
    (hx : (x : EReal) < piPQ p q / 2) :
    ContinuousOn (maiAux p q) (Icc 0 x) ∧ ContinuousOn (maiAuxDeriv p q) (Icc 0 x) := by
  have hq0 := zero_lt_one.trans hq; have hp0 := pos_of_gt_div_add_one hq0 hp
  have hsub : Icc 0 x ⊆ {t : ℝ | ((|t| : ℝ) : EReal) < piPQ p q / 2} := fun t ht ↦ by
    rw [mem_ofPred_eq, abs_of_nonneg ht.1]; exact lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2) hx
  have hsin := (continuousOn_sinPQ_abs_lt hp0 hq0).mono hsub
  have hcos := (continuousOn_cosPQ_abs_lt hp0 hq0).mono hsub
  have hc_ne : ∀ t ∈ Icc 0 x, cosPQ p q t ≠ 0 := fun t ht ↦
    (cosPQ_pos_of_abs_lt hp0 hq0 (hsub ht)).ne'
  refine ⟨continuousOn_id.sub (hsin.mul (hcos.rpow_const fun t ht ↦ Or.inl (hc_ne t ht))), ?_⟩
  exact (continuousOn_const.sub (hcos.rpow_const fun t ht ↦ Or.inl (hc_ne t ht))).sub
    ((continuousOn_const.mul (hsin.rpow_const fun _ _ ↦ Or.inr hq0.le)).mul
      (hcos.rpow_const fun t ht ↦ Or.inl (hc_ne t ht)))

/-- Negativity `maiAuxDeriv p q x < 0` and right-hand limit `0` at `0`. -/
theorem maiAuxDeriv_neg {p q x : ℝ} (hq : 1 < q) (hp : q / (q + 1) < p) (hx0 : 0 < x)
    (hx : (x : EReal) < piPQ p q / 2) :
    Tendsto (maiAuxDeriv p q) (𝓝[>] 0) (𝓝 0) ∧ maiAuxDeriv p q x < 0 := by
  have hq0 := zero_lt_one.trans hq; have hp0 := pos_of_gt_div_add_one hq0 hp
  refine neg_and_tendsto_zero_of_deriv_neg (f' := maiAuxSecondDeriv p q) hx0
    (by simp [maiAuxDeriv_def, sinPQ_zero hp0 hq0, cosPQ_zero hp0 hq0, Real.zero_rpow hq0.ne'])
    (continuousOn_maiAux_and_deriv hq hp hx).2 fun t ht ↦ ?_
  have ht' : (t : EReal) < piPQ p q / 2 := lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ht.2) hx.le
  exact ⟨hasDerivAt_maiAuxDeriv hq hp ht.1 ht', maiAuxSecondDeriv_neg hq hp ht.1 ht'⟩

/-- Negativity `maiAux p q x < 0` and right-hand limit `0` at `0`. -/
theorem maiAux_neg {p q x : ℝ} (hq : 1 < q) (hp : q / (q + 1) < p) (hx0 : 0 < x)
    (hx : (x : EReal) < piPQ p q / 2) :
    Tendsto (maiAux p q) (𝓝[>] 0) (𝓝 0) ∧ maiAux p q x < 0 := by
  have hq0 := zero_lt_one.trans hq; have hp0 := pos_of_gt_div_add_one hq0 hp
  refine neg_and_tendsto_zero_of_deriv_neg (f' := maiAuxDeriv p q) hx0
    (by simp [maiAux_def, sinPQ_zero hp0 hq0])
    (continuousOn_maiAux_and_deriv hq hp hx).1 fun t ht ↦ ?_
  have ht' : (t : EReal) < piPQ p q / 2 := lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ht.2) hx.le
  exact ⟨hasDerivAt_maiAux hq hp ht.1 ht', (maiAuxDeriv_neg hq hp ht.1 ht').2⟩

/-- Generalized trigonometric Mitrinović–Adamović inequality, proved via `maiAux_neg`. -/
theorem thm_mai_trig {p q x : ℝ} (hq : 1 < q) (hp : q / (q + 1) < p) (hx0 : 0 < x)
    (hx : (x : EReal) < piPQ p q / 2) :
    cosPQ p q x ^ (1 / (q + 1)) < sinPQ p q x / x ∧ sinPQ p q x / x < 1 := by
  have hq0 := zero_lt_one.trans hq; have hp0 := pos_of_gt_div_add_one hq0 hp
  have hfx := (maiAux_neg hq hp hx0 hx).2; rw [maiAux_def, sub_neg] at hfx
  have hc := cosPQ_pos_of_abs_lt hp0 hq0 (by rwa [abs_of_pos hx0])
  have hmul : cosPQ p q x ^ (1 / (q + 1)) * x < sinPQ p q x := by
    calc cosPQ p q x ^ (1 / (q + 1)) * x
        < cosPQ p q x ^ (1 / (q + 1)) * (sinPQ p q x * cosPQ p q x ^ (-(1 / (q + 1)))) :=
          mul_lt_mul_of_pos_left hfx (rpow_pos_of_pos hc _)
      _ = sinPQ p q x := by
          rw [mul_left_comm, ← rpow_add hc, add_neg_cancel, rpow_zero, mul_one]
  exact ⟨(lt_div_iff₀ hx0).mpr hmul, sinPQ_div_lt_one hp0 hq0 hx0 hx⟩

/-- Generalized hyperbolic Mitrinović–Adamović inequality, deduced from `thm_mai_trig` at `r` and
`lem_sintosinh`. -/
theorem thm_mai_hyp {p q x : ℝ} (hq : 1 < q) (hp : q / (q + 1) < p) (hx0 : 0 < x)
    (hx : (x : EReal) < piPQ (dualParam p q) q / 2) :
    coshPQ p q x ^ (1 / (q + 1)) < sinhPQ p q x / x ∧
      sinhPQ p q x / x < coshPQ p q x ^ (p / q) := by
  set r : ℝ := dualParam p q
  have hq0 := zero_lt_one.trans hq; have hp0 := pos_of_gt_div_add_one hq0 hp
  have hr := (dualParam_gt_div_add_one_iff hq0).mpr hp
  obtain ⟨hlow, hup⟩ := thm_mai_trig hq hr hx0 hx
  obtain ⟨hsin, hcos⟩ := lem_sintosinh hq hr hx0.le hx
  rw [dualParam_dualParam hq0 hp] at hsin hcos
  have hc := coshPQ_pos_of_abs_lt hq0 hp (by rwa [abs_of_nonneg hx0.le])
  have hp_pos : 0 < coshPQ p q x ^ (p / q) := rpow_pos_of_pos hc _
  rw [hsin, hcos] at hlow; rw [hsin] at hup
  have hlow' := mul_lt_mul_of_pos_right hlow hp_pos
  have hup' := mul_lt_mul_of_pos_right hup hp_pos
  have hrhs : (sinhPQ p q x / coshPQ p q x ^ (p / q)) / x * coshPQ p q x ^ (p / q) =
      sinhPQ p q x / x := by rw [div_right_comm, div_mul_cancel₀ _ hp_pos.ne']
  have hlhs : (1 / coshPQ p q x ^ (p / r)) ^ (1 / (q + 1)) * coshPQ p q x ^ (p / q) =
      coshPQ p q x ^ (1 / (q + 1)) := by
    rw [one_div, ← rpow_neg hc.le, ← rpow_mul hc.le, ← rpow_add hc]; congr 1
    have hrec : 1 / r = 1 + 1 / q - 1 / p := by
      linarith [one_div_add_one_div_dualParam_of_gt hq0 hp]
    rw [show -(p / r) * (1 / (q + 1)) + p / q = -(p * (1 / r)) / (q + 1) + p / q by ring, hrec]
    field_simp [hp0.ne', hq0.ne', (by linarith : q + 1 ≠ 0)]; ring
  rw [hlhs, hrhs] at hlow'; rw [hrhs, one_mul] at hup'
  exact ⟨hlow', hup'⟩

end Papers.arxiv_2011_06834

end
