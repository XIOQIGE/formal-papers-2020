module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Avitabile, J. L. Davis, K. C. A.
   Wedgwood, "Bump attractors and waves in networks of leaky integrate-and-fire neurons",
   arXiv:2009.07960 (v2), https://arxiv.org/abs/2009.07960. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_07960.Defs
public import Papers.arxiv_2009_07960.VoltageMapping
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Travelling Waves, Wave Profile Reduction, Coarse Problem, and Grazing Points

This module formalizes the travelling-wave theory of the continuous integrate-and-fire model
(CIFM) in Avitabile, Davis, and Wedgwood (`arXiv:2009.07960v2`): spatial reflection symmetry
`x ↦ -x`, the travelling-wave voltage profile formula `ν_m(ξ; c, T)`, the unfiltered and
time-filtered synaptic input identities, phase translation invariance and left-continuity of
`ν_m`, the equivalence between the coarse travelling-wave problem and phase-fixed `TW_m`
solutions, the repaired single-spike (`m = 1`) speed compatibility condition, and branch
termination at grazing points.

## Main declarations

- `synapticOp_comp_neg`, `resetOp_comp_neg`, `voltageMapping_comp_neg`,
  `mem_firingSet_comp_neg_iff`, `isMSpikeSolutionWithFiring_reflect`, `isMSpikeSolution_reflect`,
  `twFiringFun_neg_speed`, `isTravellingWave_reflect`: spatial reflection symmetry `x ↦ -x` of
  `S`, `R`, `V_m`, `m`-spike CIFM solutions, and travelling waves.
- `synapticOp_twFiringFun`, `resetOp_twFiringFun`, `voltageMapping_twFiringFun`: evaluation of
  `S`, `R`, and `V_m` on parallel linear firing functions `τ_j(x) = x / c + T_j`, yielding
  `(V_m τ)(x, t) = ν_m(c t - x; c, T)`.
- `unfilteredSynapticInput_twFiringFun`, `filteredSynapticSum_twFiringFun`: unfiltered and
  time-filtered synaptic input identities for travelling waves.
- `nuProfile_add`, `nuProfile_tendsto_left`, `mem_firingSet_twFiringFun_iff`,
  `nuProfile_tendsto_left_one_iff`, `isCoarseTWSolution_iff_isTravellingWave_phaseZero`,
  `isCoarseTWSolution_shift_of_isTravellingWave`,
  `exists_isCoarseTWSolution_of_isTravellingWave`: phase translation invariance, left-continuity,
  and equivalence between the coarse travelling-wave problem and `TW_m` solutions.
- `nuProfile_one_zero`, `coarseTW_one_compat_iff`: evaluation of `ν_1(0)` and the repaired
  single-spike compatibility condition (`= 1 - I`).
- `IsGrazingPoint.not_isCoarseTWSolution`, `IsGrazingPoint.not_isTravellingWave`: a grazing
  point violates the strict sub-threshold inequality and therefore terminates the `TW_m` branch.

## Source correspondence

All references below are to `da-jd-kw-SIREV.tex` (`arXiv:2009.07960v2`):
- Reflection symmetry (`da-jd-kw-SIREV.tex:1098-1100`): `synapticOp_comp_neg`, `resetOp_comp_neg`,
  `voltageMapping_comp_neg`, `isMSpikeSolutionWithFiring_reflect`, `isTravellingWave_reflect`
- Proposition 3.6, eq. (3.10), and Proposition C.1, eq. (C.1)
  (`da-jd-kw-SIREV.tex:1123-1142, 2124-2159`): `synapticOp_twFiringFun`, `resetOp_twFiringFun`,
  `voltageMapping_twFiringFun`
- Eq. (3.11) (`da-jd-kw-SIREV.tex:1150-1155`, repaired): `unfilteredSynapticInput_twFiringFun`,
  `filteredSynapticSum_twFiringFun`
- Problem 3.7, eqs. (3.12)–(3.14) (`da-jd-kw-SIREV.tex:1174-1193`): `nuProfile_add`,
  `nuProfile_tendsto_left`, `isCoarseTWSolution_iff_isTravellingWave_phaseZero`,
  `exists_isCoarseTWSolution_of_isTravellingWave`
- Single-spike (`m = 1`) compatibility condition (`da-jd-kw-SIREV.tex:1195-1200`, repaired):
  `nuProfile_one_zero`, `coarseTW_one_compat_iff`
- Section 5.1 and Problem E.1 (`da-jd-kw-SIREV.tex:1400-1435, 2601-2610`):
  `IsGrazingPoint.not_isCoarseTWSolution`, `IsGrazingPoint.not_isTravellingWave`
-/

public section

namespace Papers.arxiv_2009_07960

open Filter MeasureTheory Set Topology

/-! ### Spatial reflection symmetry `x ↦ -x` -/

/-- Under an even connectivity kernel (`CouplingHyp`), spatial reflection of the firing function
reflects the spatial argument of the synaptic operator `S`. -/
theorem synapticOp_comp_neg {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η)
    (u : ℝ → ℝ) (x t : ℝ) :
    synapticOp w p (fun y ↦ u (-y)) (x, t) = synapticOp w p u (-x, t) := by
  rw [synapticOp_def, synapticOp_def]
  dsimp only
  refine setIntegral_congr_fun measurableSet_Iic fun z _ ↦ ?_
  rw [← MeasureTheory.integral_neg_eq_self
    (fun y : ℝ ↦ Real.exp (z - t) * w (-x - y) * alpha p (z - u y)) volume]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hw : w (x - y) = w (-x - -y) := by
    rw [show x - y = -(-x - -y) by ring]
    exact h.w_even _
  rw [hw]

/-- Spatial reflection of the firing function reflects the spatial argument of the reset
operator `R`. -/
theorem resetOp_comp_neg (u : ℝ → ℝ) (x t : ℝ) :
    resetOp (fun y ↦ u (-y)) (x, t) = resetOp u (-x, t) := by
  rw [resetOp_def, resetOp_def]

/-- Under `CouplingHyp`, spatial reflection of the firing functions reflects the spatial argument
of the `m`-spike voltage mapping `V_m`. -/
theorem voltageMapping_comp_neg {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η)
    (I : ℝ) {m : ℕ} (τ : ℝ → Fin m → ℝ) (x t : ℝ) :
    voltageMapping w p I (fun y ↦ τ (-y)) (x, t) = voltageMapping w p I τ (-x, t) := by
  rw [voltageMapping_def, voltageMapping_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [synapticOp_comp_neg h (fun y ↦ τ y j) x t, resetOp_comp_neg (fun y ↦ τ y j) x t]

/-- Membership characterization for the firing set of spatially reflected firing functions. -/
lemma mem_firingSet_comp_neg_iff {m : ℕ} (τ : ℝ → Fin m → ℝ) (q : ℝ × ℝ) :
    q ∈ firingSet (fun y ↦ τ (-y)) ↔ (-q.1, q.2) ∈ firingSet τ := by
  simp [mem_firingSet_iff]

/-- Under `CouplingHyp`, spatially reflecting an `m`-spike CIFM solution yields another `m`-spike
CIFM solution with reflected firing functions. -/
theorem isMSpikeSolutionWithFiring_reflect {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η)
    {I : ℝ} {m : ℕ} {τ : ℝ → Fin m → ℝ} {v : ℝ × ℝ → ℝ}
    (hv : IsMSpikeSolutionWithFiring w p I τ v) :
    IsMSpikeSolutionWithFiring w p I (fun y ↦ τ (-y)) (fun q ↦ v (-q.1, q.2)) := by
  rw [isMSpikeSolutionWithFiring_iff] at hv ⊢
  rcases hv with ⟨hcont, hmono, hveq, h1, hlt⟩
  refine ⟨hcont.comp continuous_neg, fun x ↦ hmono (-x), fun q ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rw [hveq (-q.1, q.2), ← voltageMapping_comp_neg h I τ q.1 q.2]
  · exact h1 (-q.1, q.2) ((mem_firingSet_comp_neg_iff τ q).mp hq)
  · exact hlt (-q.1, q.2) (mt (mem_firingSet_comp_neg_iff τ q).mpr hq)

/-- Spatial reflection preserves the class of `m`-spike CIFM solutions. -/
theorem isMSpikeSolution_reflect {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η)
    {I : ℝ} {m : ℕ} {v : ℝ × ℝ → ℝ} (hv : IsMSpikeSolution w p I m v) :
    IsMSpikeSolution w p I m (fun q ↦ v (-q.1, q.2)) := by
  rw [isMSpikeSolution_iff] at hv ⊢
  rcases hv with ⟨τ, hτ⟩
  exact ⟨fun y ↦ τ (-y), isMSpikeSolutionWithFiring_reflect h hτ⟩

/-- Negating the wave speed in `twFiringFun` agrees with spatially reflecting the firing
functions. -/
lemma twFiringFun_neg_speed {m : ℕ} (c : ℝ) (T : Fin m → ℝ) (x : ℝ) :
    twFiringFun (-c) T x = twFiringFun c T (-x) := by
  ext j
  rw [twFiringFun_def, twFiringFun_def, div_neg, neg_div]

/-- Under `CouplingHyp`, every travelling wave with speed `c > 0` reflects under `x ↦ -x` to an
`m`-spike CIFM solution with speed `-c` and parallel firing functions `x ↦ -x / c + T_j`. -/
theorem isTravellingWave_reflect {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η)
    {I : ℝ} {m : ℕ} {c : ℝ} {T : Fin m → ℝ} {v : ℝ × ℝ → ℝ}
    (hv : IsTravellingWave w p I c T v) :
    IsMSpikeSolutionWithFiring w p I (twFiringFun (-c) T) (fun q ↦ v (-q.1, q.2)) := by
  rcases (isTravellingWave_iff w p I c T v).mp hv with ⟨_, _, hsol⟩
  have hfun : twFiringFun (-c) T = fun y ↦ twFiringFun c T (-y) :=
    funext (twFiringFun_neg_speed c T)
  rw [hfun]
  exact isMSpikeSolutionWithFiring_reflect h hsol

/-! ### Change-of-variables helpers and travelling-wave profile reduction -/

private lemma integral_Iic_comp_mul_sub {c : ℝ} (hc : 0 < c) (t x : ℝ) (g : ℝ → ℝ) :
    ∫ s in Set.Iic t, g (c * s - x) = (1 / c) * ∫ z in Set.Iic (c * t - x), g z := by
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic]
  let h : ℝ → ℝ := (Set.Iic (c * t - x)).indicator g
  have hcongr : (Set.Iic t).indicator (fun s ↦ g (c * s - x)) = fun s ↦ h (c * s - x) := by
    ext s
    have hmem : s ∈ Set.Iic t ↔ c * s - x ∈ Set.Iic (c * t - x) := by
      simp only [Set.mem_Iic, sub_le_sub_iff_right]
      exact (mul_le_mul_iff_right₀ hc).symm
    by_cases hs : s ∈ Set.Iic t
    · simp [h, hs, hmem.mp hs]
    · simp [h, hs, mt hmem.mpr hs]
  rw [hcongr]
  have hmul := MeasureTheory.Measure.integral_comp_mul_left (fun u : ℝ ↦ h (u - x)) c
  rw [hmul, smul_eq_mul, abs_of_pos (inv_pos.mpr hc), one_div]
  congr 1
  have hsub : (fun u : ℝ ↦ h (u - x)) = fun u : ℝ ↦ h (u + -x) := by
    ext u
    rw [sub_eq_add_neg]
  rw [hsub, MeasureTheory.integral_add_right_eq_self h (-x)]

private lemma integral_Ioi_zero_comp_mul_left {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ) :
    ∫ y in Set.Ioi (0 : ℝ), f y = c * ∫ u in Set.Ioi (0 : ℝ), f (c * u) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  let h : ℝ → ℝ := (Set.Ioi (0 : ℝ)).indicator f
  have hcongr : (Set.Ioi (0 : ℝ)).indicator (fun u ↦ f (c * u)) = fun u ↦ h (c * u) := by
    ext u
    have hmem : u ∈ Set.Ioi (0 : ℝ) ↔ c * u ∈ Set.Ioi (0 : ℝ) := by
      simp only [Set.mem_Ioi]
      exact (mul_pos_iff_of_pos_left hc).symm
    by_cases hu : u ∈ Set.Ioi (0 : ℝ)
    · simp [h, hu, hmem.mp hu]
    · simp [h, hu, mt hmem.mpr hu]
  rw [hcongr, MeasureTheory.Measure.integral_comp_mul_left h c, smul_eq_mul,
    abs_of_pos (inv_pos.mpr hc), ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

private lemma integral_Iic_zero_comp_mul_left {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ) :
    ∫ z in Set.Iic (0 : ℝ), f z = c * ∫ s in Set.Iic (0 : ℝ), f (c * s) := by
  have h := integral_Iic_comp_mul_sub hc 0 0 f
  simp only [sub_zero, mul_zero] at h
  rw [h, one_div, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

private lemma integral_w_mul_alpha_twFiringFun (w p : ℝ → ℝ) {c : ℝ} (hc : 0 < c)
    (x s T_j : ℝ) :
    ∫ y : ℝ, w (x - y) * alpha p (s - (y / c + T_j)) =
      ∫ y in Set.Ioi (0 : ℝ), w (y - (c * s - x) + c * T_j) * p (y / c) := by
  rw [← MeasureTheory.integral_sub_left_eq_self
      (fun y : ℝ ↦ w (x - y) * alpha p (s - (y / c + T_j))) volume (c * (s - T_j)),
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  have harg_w : x - (c * (s - T_j) - u) = u - (c * s - x) + c * T_j := by ring
  have harg_a : s - ((c * (s - T_j) - u) / c + T_j) = u / c := by
    field_simp [hc.ne']
    ring
  rw [harg_w, harg_a]
  by_cases hu : u ∈ Set.Ioi (0 : ℝ)
  · rw [Set.indicator_of_mem hu, alpha_of_pos p (div_pos hu hc)]
  · rw [Set.indicator_of_notMem hu,
      alpha_of_nonpos p (div_nonpos_of_nonpos_of_nonneg (not_lt.mp hu) hc.le), mul_zero]

/-- Travelling-wave reduction of the synaptic operator `S` on a linear firing function
`y ↦ y / c + T_j` with positive speed `c > 0`. -/
theorem synapticOp_twFiringFun (w p : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (x t T_j : ℝ) :
    synapticOp w p (fun y ↦ y / c + T_j) (x, t) =
      (1 / c) * ∫ z in Set.Iic (c * t - x), Real.exp ((z - (c * t - x)) / c) *
        ∫ y in Set.Ioi (0 : ℝ), w (y - z + c * T_j) * p (y / c) := by
  rw [synapticOp_def]
  dsimp only
  have hinner : ∀ s : ℝ,
      (∫ y : ℝ, Real.exp (s - t) * w (x - y) * alpha p (s - (y / c + T_j))) =
        Real.exp (((c * s - x) - (c * t - x)) / c) *
          ∫ y in Set.Ioi (0 : ℝ), w (y - (c * s - x) + c * T_j) * p (y / c) := by
    intro s
    have hassoc : (fun y : ℝ ↦ Real.exp (s - t) * w (x - y) * alpha p (s - (y / c + T_j))) =
        fun y : ℝ ↦ Real.exp (s - t) * (w (x - y) * alpha p (s - (y / c + T_j))) := by
      ext y
      ring
    rw [hassoc, integral_const_mul, integral_w_mul_alpha_twFiringFun w p hc x s T_j]
    have hexp : s - t = ((c * s - x) - (c * t - x)) / c := by
      field_simp [hc.ne']
      ring
    rw [hexp]
  calc
    ∫ s in Set.Iic t, ∫ y : ℝ, Real.exp (s - t) * w (x - y) * alpha p (s - (y / c + T_j))
        = ∫ s in Set.Iic t, Real.exp (((c * s - x) - (c * t - x)) / c) *
            ∫ y in Set.Ioi (0 : ℝ), w (y - (c * s - x) + c * T_j) * p (y / c) :=
          setIntegral_congr_fun measurableSet_Iic fun s _ ↦ hinner s
    _ = (1 / c) * ∫ z in Set.Iic (c * t - x), Real.exp ((z - (c * t - x)) / c) *
          ∫ y in Set.Ioi (0 : ℝ), w (y - z + c * T_j) * p (y / c) :=
        integral_Iic_comp_mul_sub hc t x fun z ↦
          Real.exp ((z - (c * t - x)) / c) *
            ∫ y in Set.Ioi (0 : ℝ), w (y - z + c * T_j) * p (y / c)

/-- Travelling-wave reduction of the reset operator `R` on a linear firing function
`y ↦ y / c + T_j` with positive speed `c > 0`. -/
theorem resetOp_twFiringFun {c : ℝ} (hc : 0 < c) (x t T_j : ℝ) :
    resetOp (fun y ↦ y / c + T_j) (x, t) =
      -Real.exp (-(((c * t - x) - c * T_j) / c)) *
        heaviside (((c * t - x) - c * T_j) / c) := by
  rw [resetOp_def]
  dsimp only
  have h1 : x / c + T_j - t = -(((c * t - x) - c * T_j) / c) := by
    field_simp [hc.ne']
    ring
  have h2 : t - (x / c + T_j) = ((c * t - x) - c * T_j) / c := by
    field_simp [hc.ne']
    ring
  rw [h1, h2]

/-- Travelling-wave profile formula: evaluating the `m`-spike voltage mapping on the parallel
linear firing functions `τ_j(x) = x / c + T_j` yields `ν_m(c t - x; c, T)`. -/
theorem voltageMapping_twFiringFun (w p : ℝ → ℝ) (I : ℝ) {m : ℕ}
    {c : ℝ} (hc : 0 < c) (T : Fin m → ℝ) (x t : ℝ) :
    voltageMapping w p I (twFiringFun c T) (x, t) =
      nuProfile w p I c T (c * t - x) := by
  rw [voltageMapping_def, nuProfile_def]
  have hfun : ∀ j : Fin m, (fun y : ℝ ↦ twFiringFun c T y j) = fun y ↦ y / c + T j :=
    fun j ↦ funext fun y ↦ twFiringFun_def c T y j
  simp_rw [hfun, synapticOp_twFiringFun w p hc x t, resetOp_twFiringFun hc x t,
    Finset.sum_add_distrib, ← Finset.mul_sum, neg_mul, Finset.sum_neg_distrib]
  ring

/-! ### Unfiltered and time-filtered synaptic input identities -/

/-- Unfiltered synaptic input identity for a travelling wave with speed `c > 0`: summing the
spatial convolutions `∫ w(x - y) α(t - τ_j(y)) dy` yields `unfilteredSynapticProfile` at
`c t - x`, without a `1 / c` prefactor. -/
theorem unfilteredSynapticInput_twFiringFun (w p : ℝ → ℝ) {m : ℕ}
    {c : ℝ} (hc : 0 < c) (T : Fin m → ℝ) (x t : ℝ) :
    ∑ j : Fin m, ∫ y : ℝ, w (x - y) * alpha p (t - twFiringFun c T y j) =
      unfilteredSynapticProfile w p c T (c * t - x) := by
  rw [unfilteredSynapticProfile_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcongr : (fun y : ℝ ↦ w (x - y) * alpha p (t - twFiringFun c T y j)) =
      fun y : ℝ ↦ w (x - y) * alpha p (t - (y / c + T j)) := by
    ext y
    rw [twFiringFun_def]
  rw [hcongr, integral_w_mul_alpha_twFiringFun w p hc x t (T j)]

private lemma integrableOn_twSynapticOuter {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η)
    {c : ℝ} (hc : 0 < c) (ξ T_j : ℝ) :
    IntegrableOn (fun z : ℝ ↦ Real.exp ((z - ξ) / c) *
      ∫ y in Set.Ioi (0 : ℝ), w (y - z + c * T_j) * p (y / c)) (Set.Iic ξ) volume := by
  rcases h.exists_nonneg_p_bound with ⟨Kp, hKp0, hKp⟩
  have heq_inner : (fun z : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ), w (y - z + c * T_j) * p (y / c)) =
      fun z : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ), w (y - z + c * T_j) * alpha p (y / c) := by
    ext z
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [alpha_of_pos p (div_pos hy hc)]
  have hsm_inner : StronglyMeasurable
      (fun z : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ), w (y - z + c * T_j) * p (y / c)) := by
    rw [heq_inner]
    have hmeas_prod : Measurable (Function.uncurry
        fun z y : ℝ ↦ w (y - z + c * T_j) * alpha p (y / c)) :=
      (h.w_cont.comp ((continuous_snd.sub continuous_fst).add continuous_const)).measurable.mul
        (h.measurable_alpha.comp (continuous_snd.div_const c).measurable)
    exact hmeas_prod.stronglyMeasurable.integral_prod_right
      (ν := volume.restrict (Set.Ioi (0 : ℝ)))
  have hsm : AEStronglyMeasurable
      (fun z : ℝ ↦ Real.exp ((z - ξ) / c) *
        ∫ y in Set.Ioi (0 : ℝ), w (y - z + c * T_j) * p (y / c))
      (volume.restrict (Set.Iic ξ)) :=
    ((continuous_id.sub continuous_const).div_const c).rexp.aestronglyMeasurable.mul
      hsm_inner.aestronglyMeasurable
  have hexp_int : IntegrableOn (fun z : ℝ ↦ Real.exp ((z - ξ) / c)) (Set.Iic ξ) volume := by
    have h1 : IntegrableOn (fun z : ℝ ↦ Real.exp ((1 / c) * z)) (Set.Iic ξ) volume :=
      integrableOn_exp_mul_Iic (one_div_pos.mpr hc) ξ
    refine (h1.const_mul (Real.exp (-(ξ / c)))).congr (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [← Real.exp_add]
    congr 1
    ring
  have hbound : ∀ z : ℝ,
      |∫ y in Set.Ioi (0 : ℝ), w (y - z + c * T_j) * p (y / c)| ≤ Kp * ∫ y : ℝ, |w y| := by
    intro z
    have hshift : Integrable (fun y : ℝ ↦ |w (y - z + c * T_j)|) volume := by
      have h1 : Integrable (fun y : ℝ ↦ |w (y + (c * T_j - z))|) volume :=
        h.w_abs_integrable.comp_add_right (c * T_j - z)
      refine h1.congr (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      ring_nf
    have hle1 : ‖∫ y in Set.Ioi (0 : ℝ), w (y - z + c * T_j) * p (y / c)‖ ≤
        ∫ y in Set.Ioi (0 : ℝ), Kp * |w (y - z + c * T_j)| := by
      refine norm_integral_le_of_norm_le (hshift.integrableOn.const_mul Kp) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [Real.norm_eq_abs, abs_mul]
      have hp_le : |p (y / c)| ≤ Kp := hKp (y / c) (div_nonneg hy.le hc.le)
      nlinarith [abs_nonneg (w (y - z + c * T_j))]
    have hle2 : ∫ y in Set.Ioi (0 : ℝ), Kp * |w (y - z + c * T_j)| ≤
        ∫ y : ℝ, Kp * |w (y - z + c * T_j)| :=
      setIntegral_le_integral (hshift.const_mul Kp)
        (Filter.Eventually.of_forall fun y ↦ mul_nonneg hKp0 (abs_nonneg _))
    have hval : ∫ y : ℝ, Kp * |w (y - z + c * T_j)| = Kp * ∫ y : ℝ, |w y| := by
      rw [integral_const_mul]
      congr 1
      have hchg : (fun y : ℝ ↦ |w (y - z + c * T_j)|) =
          fun y : ℝ ↦ |w (y + (c * T_j - z))| := by
        ext y
        ring_nf
      rw [hchg, MeasureTheory.integral_add_right_eq_self (fun y : ℝ ↦ |w y|) (c * T_j - z)]
    rw [Real.norm_eq_abs] at hle1
    linarith
  refine (hexp_int.const_mul (Kp * ∫ y : ℝ, |w y|)).mono' hsm
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  nlinarith [hbound z, (Real.exp_pos ((z - ξ) / c)).le]

/-- Filtered synaptic sum identity for a travelling wave with speed `c > 0`: summing the synaptic
operators `S τ_j` equals the exponential temporal filtering of `unfilteredSynapticProfile`
multiplied by `1 / c`. -/
theorem filteredSynapticSum_twFiringFun {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η)
    {m : ℕ} {c : ℝ} (hc : 0 < c) (T : Fin m → ℝ) (x t : ℝ) :
    ∑ j : Fin m, synapticOp w p (fun y ↦ twFiringFun c T y j) (x, t) =
      (1 / c) * ∫ z in Set.Iic (c * t - x), Real.exp ((z - (c * t - x)) / c) *
        unfilteredSynapticProfile w p c T z := by
  have hfun : ∀ j : Fin m, (fun y : ℝ ↦ twFiringFun c T y j) = fun y ↦ y / c + T j :=
    fun j ↦ funext fun y ↦ twFiringFun_def c T y j
  simp_rw [hfun, synapticOp_twFiringFun w p hc x t, ← Finset.mul_sum]
  congr 1
  rw [← integral_finsetSum Finset.univ fun j _ ↦
    integrableOn_twSynapticOuter h hc (c * t - x) (T j)]
  refine setIntegral_congr_fun measurableSet_Iic fun z _ ↦ ?_
  rw [← Finset.mul_sum, ← unfilteredSynapticProfile_def]

/-! ### Phase invariance, left-continuity, and coarse problem equivalence -/

/-- Phase translation invariance of the travelling-wave profile `ν_m`: shifting all spike times
by `-ξ₀ / c` translates the wave profile by `ξ₀`. -/
theorem nuProfile_add (w p : ℝ → ℝ) (I : ℝ) {m : ℕ} {c : ℝ} (hc : 0 < c)
    (T : Fin m → ℝ) (ξ ξ₀ : ℝ) :
    nuProfile w p I c (fun j ↦ T j - ξ₀ / c) ξ = nuProfile w p I c T (ξ + ξ₀) := by
  rw [nuProfile_def, nuProfile_def]
  have hreset : ∀ j : Fin m,
      (ξ - c * (T j - ξ₀ / c)) / c = ((ξ + ξ₀) - c * T j) / c := by
    intro j
    field_simp [hc.ne']
    ring
  have hsyn : ∀ j : Fin m,
      (∫ z in Set.Iic ξ, Real.exp ((z - ξ) / c) *
          ∫ y in Set.Ioi (0 : ℝ), w (y - z + c * (T j - ξ₀ / c)) * p (y / c)) =
        ∫ z in Set.Iic (ξ + ξ₀), Real.exp ((z - (ξ + ξ₀)) / c) *
          ∫ y in Set.Ioi (0 : ℝ), w (y - z + c * T j) * p (y / c) := by
    intro j
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
      ← MeasureTheory.integral_add_right_eq_self
        ((Set.Iic (ξ + ξ₀)).indicator fun z : ℝ ↦ Real.exp ((z - (ξ + ξ₀)) / c) *
          ∫ y in Set.Ioi (0 : ℝ), w (y - z + c * T j) * p (y / c)) ξ₀]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    have hmem : z ∈ Set.Iic ξ ↔ z + ξ₀ ∈ Set.Iic (ξ + ξ₀) := by
      simp only [Set.mem_Iic, add_le_add_iff_right]
    by_cases hz : z ∈ Set.Iic ξ
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hmem.mp hz)]
      have hexp : z + ξ₀ - (ξ + ξ₀) = z - ξ := by ring
      rw [hexp]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      have harg : y - z + c * (T j - ξ₀ / c) = y - (z + ξ₀) + c * T j := by
        rw [mul_sub, mul_div_cancel₀ ξ₀ hc.ne']
        ring
      rw [harg]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt hmem.mpr hz)]
  simp_rw [hreset, hsyn]

/-- Under `CouplingHyp`, the travelling-wave profile `ν_m(·; c, T)` is left-continuous at every
`ξ ∈ ℝ`. -/
theorem nuProfile_tendsto_left {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η)
    (I : ℝ) {m : ℕ} {c : ℝ} (hc : 0 < c) (T : Fin m → ℝ) (ξ : ℝ) :
    Tendsto (fun μ : ℝ ↦ nuProfile w p I c T (ξ - μ))
      (𝓝[>] (0 : ℝ)) (𝓝 (nuProfile w p I c T ξ)) := by
  have hvm := voltageMapping_tendsto_left h I (continuous_twFiringFun c T) (-ξ) 0
  have hdiv : Tendsto (fun μ : ℝ ↦ μ / c) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun μ : ℝ ↦ μ / c) := continuous_id.div_const c
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
      exact div_pos hμ hc
  have hcomp := hvm.comp hdiv
  have hlim_val : voltageMapping w p I (twFiringFun c T) (-ξ, 0) = nuProfile w p I c T ξ := by
    rw [voltageMapping_twFiringFun w p I hc T (-ξ) 0]
    simp
  rw [hlim_val] at hcomp
  refine hcomp.congr fun μ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [voltageMapping_twFiringFun w p I hc T (-ξ) (0 - μ / c)]
  congr 1
  field_simp [hc.ne']
  ring

/-- Characterization of the firing set for parallel linear firing functions `τ_j(x) = x / c + T_j`
with `c > 0`. -/
lemma mem_firingSet_twFiringFun_iff {m : ℕ} {c : ℝ} (hc : 0 < c)
    (T : Fin m → ℝ) (q : ℝ × ℝ) :
    q ∈ firingSet (twFiringFun c T) ↔ ∃ j : Fin m, c * q.2 - q.1 = c * T j := by
  rw [mem_firingSet_iff]
  refine exists_congr fun j ↦ ?_
  rw [twFiringFun_def]
  constructor
  · intro hq
    rw [hq, mul_add, mul_div_cancel₀ q.1 hc.ne']
    ring
  · intro hq
    have hmul : c * q.2 = q.1 + c * T j := by linarith
    have hdiv := congrArg (fun a : ℝ ↦ a / c) hmul
    rw [mul_div_cancel_left₀ q.2 hc.ne', add_div, mul_div_cancel_left₀ (T j) hc.ne'] at hdiv
    exact hdiv

/-- Under `CouplingHyp`, the left limit of `ν_m` at `ξ` equals `1` if and only if `ν_m(ξ) = 1`. -/
theorem nuProfile_tendsto_left_one_iff {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η)
    (I : ℝ) {m : ℕ} {c : ℝ} (hc : 0 < c) (T : Fin m → ℝ) (ξ : ℝ) :
    Tendsto (fun μ : ℝ ↦ nuProfile w p I c T (ξ - μ)) (𝓝[>] (0 : ℝ)) (𝓝 1) ↔
      nuProfile w p I c T ξ = 1 := by
  constructor
  · intro hlim
    exact tendsto_nhds_unique (nuProfile_tendsto_left h I hc T ξ) hlim
  · intro hval
    simpa [hval] using nuProfile_tendsto_left h I hc T ξ

/-- Equivalence between the coarse travelling-wave problem and phase-fixed `m`-spike travelling
wave solutions (`T_0 = 0`). -/
theorem isCoarseTWSolution_iff_isTravellingWave_phaseZero
    {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η) (I : ℝ) {m : ℕ} (hm : 0 < m)
    (c : ℝ) (T : Fin m → ℝ) :
    IsCoarseTWSolution w p I hm c T ↔
      T ⟨0, hm⟩ = 0 ∧ IsTravellingWave w p I c T (voltageMapping w p I (twFiringFun c T)) := by
  rw [isCoarseTWSolution_iff, isTravellingWave_iff, isMSpikeSolutionWithFiring_iff]
  constructor
  · rintro ⟨hc, hT, hT0, hlim, hlt⟩
    refine ⟨hT0, hc, hT, continuous_twFiringFun c T, strictMono_twFiringFun c hT,
      fun _ ↦ rfl, ?_, ?_⟩
    · intro q hq
      rcases (mem_firingSet_twFiringFun_iff hc T q).mp hq with ⟨j, hj⟩
      rw [voltageMapping_twFiringFun w p I hc T q.1 q.2, hj]
      exact (nuProfile_tendsto_left_one_iff h I hc T (c * T j)).mp (hlim j)
    · intro q hq
      rw [voltageMapping_twFiringFun w p I hc T q.1 q.2]
      refine hlt (c * q.2 - q.1) fun j hj ↦ hq ?_
      exact (mem_firingSet_twFiringFun_iff hc T q).mpr ⟨j, hj⟩
  · rintro ⟨hT0, hc, hT, _, _, _, h1, hlt⟩
    refine ⟨hc, hT, hT0, ?_, ?_⟩
    · intro i
      rw [nuProfile_tendsto_left_one_iff h I hc T (c * T i)]
      have hq : (0, T i) ∈ firingSet (twFiringFun c T) :=
        (mem_firingSet_twFiringFun_iff hc T (0, T i)).mpr ⟨i, by ring⟩
      have hval := h1 (0, T i) hq
      rw [voltageMapping_twFiringFun w p I hc T 0 (T i), sub_zero] at hval
      exact hval
    · intro ξ hne
      have hq : (-ξ, 0) ∉ firingSet (twFiringFun c T) := by
        intro hmem
        rcases (mem_firingSet_twFiringFun_iff hc T (-ξ, 0)).mp hmem with ⟨j, hj⟩
        dsimp only at hj
        exact hne j (by linarith)
      have hlt' := hlt (-ξ, 0) hq
      rw [voltageMapping_twFiringFun w p I hc T (-ξ) 0] at hlt'
      simpa using hlt'

/-- Shifting the spike-time offsets of any `m`-spike travelling wave by `T_0` yields a solution
to the phase-fixed coarse travelling-wave problem. -/
theorem isCoarseTWSolution_shift_of_isTravellingWave
    {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η) {I : ℝ} {m : ℕ} (hm : 0 < m)
    {c : ℝ} {T : Fin m → ℝ} {v : ℝ × ℝ → ℝ}
    (hv : IsTravellingWave w p I c T v) :
    IsCoarseTWSolution w p I hm c (fun j ↦ T j - T ⟨0, hm⟩) := by
  rcases (isTravellingWave_iff w p I c T v).mp hv with ⟨hc, hT, hsol⟩
  rcases (isMSpikeSolutionWithFiring_iff w p I (twFiringFun c T) v).mp hsol with
    ⟨_, _, hveq, h1, hlt⟩
  let T' : Fin m → ℝ := fun j ↦ T j - T ⟨0, hm⟩
  have hshift : ∀ ξ : ℝ, nuProfile w p I c T' ξ = nuProfile w p I c T (ξ + c * T ⟨0, hm⟩) := by
    intro ξ
    have hTeq : T' = fun j ↦ T j - (c * T ⟨0, hm⟩) / c := by
      ext j
      rw [mul_div_cancel_left₀ (T ⟨0, hm⟩) hc.ne']
    rw [hTeq]
    exact nuProfile_add w p I hc T ξ (c * T ⟨0, hm⟩)
  rw [isCoarseTWSolution_iff]
  refine ⟨hc, ?_, sub_self _, ?_, ?_⟩
  · intro i j hij
    dsimp only [T']
    linarith [hT hij]
  · intro i
    rw [nuProfile_tendsto_left_one_iff h I hc T' (c * T' i), hshift]
    have hxi : c * T' i + c * T ⟨0, hm⟩ = c * T i := by
      dsimp only [T']
      ring
    rw [hxi]
    have hq : (0, T i) ∈ firingSet (twFiringFun c T) :=
      (mem_firingSet_twFiringFun_iff hc T (0, T i)).mpr ⟨i, by ring⟩
    have hval := (hveq (0, T i)).symm.trans (h1 (0, T i) hq)
    rw [voltageMapping_twFiringFun w p I hc T 0 (T i), sub_zero] at hval
    exact hval
  · intro ξ hne
    rw [hshift]
    have hq : (-(ξ + c * T ⟨0, hm⟩), 0) ∉ firingSet (twFiringFun c T) := by
      intro hmem
      rcases (mem_firingSet_twFiringFun_iff hc T (-(ξ + c * T ⟨0, hm⟩), 0)).mp hmem with ⟨j, hj⟩
      dsimp only at hj
      refine hne j ?_
      linarith
    have hlt' := hlt (-(ξ + c * T ⟨0, hm⟩), 0) hq
    rw [hveq, voltageMapping_twFiringFun w p I hc T (-(ξ + c * T ⟨0, hm⟩)) 0] at hlt'
    simpa using hlt'

/-- Every `m`-spike travelling wave (`0 < m`) admits a phase-shifted offset vector solving the
coarse travelling-wave problem. -/
theorem exists_isCoarseTWSolution_of_isTravellingWave
    {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η) {I : ℝ} {m : ℕ} (hm : 0 < m)
    {c : ℝ} {T : Fin m → ℝ} {v : ℝ × ℝ → ℝ}
    (hv : IsTravellingWave w p I c T v) :
    ∃ T' : Fin m → ℝ,
      (∀ j : Fin m, T' j = T j - T ⟨0, hm⟩) ∧ IsCoarseTWSolution w p I hm c T' :=
  ⟨fun j ↦ T j - T ⟨0, hm⟩, fun _ ↦ rfl, isCoarseTWSolution_shift_of_isTravellingWave h hm hv⟩

/-! ### Repaired single-spike (`m = 1`) compatibility condition -/

/-- Exact evaluation of the single-spike travelling-wave profile `ν_1(0; c, T)` under the phase
condition `T 0 = 0` and positive speed `c > 0`. -/
theorem nuProfile_one_zero (w p : ℝ → ℝ) (I : ℝ) {c : ℝ} (hc : 0 < c)
    {T : Fin 1 → ℝ} (hT0 : T 0 = 0) :
    nuProfile w p I c T 0 =
      I + c * ∫ s in Set.Iic (0 : ℝ), ∫ y in Set.Ioi (0 : ℝ),
        Real.exp s * w (c * (y - s)) * p y := by
  rw [nuProfile_def, Fin.sum_univ_one, Fin.sum_univ_one, hT0]
  simp only [mul_zero, sub_zero, zero_div, neg_zero, heaviside_zero, add_zero]
  congr 1
  rw [integral_Iic_zero_comp_mul_left hc]
  have hinner : ∀ s : ℝ,
      Real.exp (c * s / c) * (∫ y in Set.Ioi (0 : ℝ), w (y - c * s) * p (y / c)) =
        c * ∫ y in Set.Ioi (0 : ℝ), Real.exp s * w (c * (y - s)) * p y := by
    intro s
    rw [mul_div_cancel_left₀ s hc.ne', integral_Ioi_zero_comp_mul_left hc]
    have hcongr : (fun y : ℝ ↦ w (c * y - c * s) * p (c * y / c)) =
        fun y : ℝ ↦ w (c * (y - s)) * p y := by
      ext y
      rw [mul_div_cancel_left₀ y hc.ne', ← mul_sub]
    rw [hcongr, mul_left_comm, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    ring
  calc
    (1 / c) * (c * ∫ s in Set.Iic (0 : ℝ),
        Real.exp (c * s / c) * ∫ y in Set.Ioi (0 : ℝ), w (y - c * s) * p (y / c))
        = (1 / c) * (c * ∫ s in Set.Iic (0 : ℝ),
            c * ∫ y in Set.Ioi (0 : ℝ), Real.exp s * w (c * (y - s)) * p y) := by
          congr 2
          exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ hinner s
    _ = (1 / c) * (c * (c * ∫ s in Set.Iic (0 : ℝ),
          ∫ y in Set.Ioi (0 : ℝ), Real.exp s * w (c * (y - s)) * p y)) := by
          rw [integral_const_mul]
    _ = c * ∫ s in Set.Iic (0 : ℝ),
          ∫ y in Set.Ioi (0 : ℝ), Real.exp s * w (c * (y - s)) * p y := by
          field_simp [hc.ne']

/-- Repaired single-spike speed compatibility condition: under `CouplingHyp`, `0 < c`, and
`T 0 = 0`, the left-limit threshold condition `ν_1(0^-) = 1` holds if and only if
`c ∫_{-∞}^0 ∫_0^∞ exp(s) w(c (y - s)) p(y) dy ds = 1 - I`. -/
theorem coarseTW_one_compat_iff {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η)
    (I : ℝ) {c : ℝ} (hc : 0 < c) {T : Fin 1 → ℝ} (hT0 : T 0 = 0) :
    Tendsto (fun μ : ℝ ↦ nuProfile w p I c T (0 - μ)) (𝓝[>] (0 : ℝ)) (𝓝 1) ↔
      c * ∫ s in Set.Iic (0 : ℝ), ∫ y in Set.Ioi (0 : ℝ),
        Real.exp s * w (c * (y - s)) * p y = 1 - I := by
  rw [nuProfile_tendsto_left_one_iff h I hc T 0, nuProfile_one_zero w p I hc hT0]
  constructor <;> intro hEq <;> linarith

/-! ### Grazing point branch-termination properties -/

namespace IsGrazingPoint

/-- A grazing point cannot be a solution of the coarse travelling-wave problem because the
tangential threshold contact `ν_m(c T_G) = 1` at `T_G > T_j` violates the strict sub-threshold
inequality `ν_m(ξ) < 1` off `{c T_j}`. -/
theorem not_isCoarseTWSolution {w : ℝ → ℝ} {pFamily : ℝ → ℝ → ℝ} {I : ℝ} {m : ℕ}
    {hm : 0 < m} {c : ℝ} {T : Fin m → ℝ} {TG βG : ℝ}
    (hg : IsGrazingPoint w pFamily I hm c T TG βG) :
    ¬ IsCoarseTWSolution w (pFamily βG) I hm c T := by
  intro htw
  rcases (isGrazingPoint_iff w pFamily I hm c T TG βG).mp hg with
    ⟨hc, _, _, hTG, _, hval, _⟩
  rcases (isCoarseTWSolution_iff w (pFamily βG) I hm c T).mp htw with
    ⟨_, _, _, _, hlt⟩
  have hne : ∀ j : Fin m, c * TG ≠ c * T j := fun j ↦
    ne_of_gt (mul_lt_mul_of_pos_left (hTG j) hc)
  exact (ne_of_lt (hlt (c * TG) hne)) hval

/-- A grazing point does not correspond to an `m`-spike travelling wave `TW_m`, formalizing
termination of the `TW_m` solution branch at `β_G`. -/
theorem not_isTravellingWave {w : ℝ → ℝ} {pFamily : ℝ → ℝ → ℝ} {I : ℝ} {m : ℕ}
    {hm : 0 < m} {c : ℝ} {T : Fin m → ℝ} {TG βG : ℝ}
    (hg : IsGrazingPoint w pFamily I hm c T TG βG) (v : ℝ × ℝ → ℝ) :
    ¬ IsTravellingWave w (pFamily βG) I c T v := by
  intro htw
  rcases (isGrazingPoint_iff w pFamily I hm c T TG βG).mp hg with
    ⟨hc, _, _, hTG, _, hval, _⟩
  rcases (isTravellingWave_iff w (pFamily βG) I c T v).mp htw with ⟨_, _, hsol⟩
  rcases (isMSpikeSolutionWithFiring_iff w (pFamily βG) I (twFiringFun c T) v).mp hsol with
    ⟨_, _, hveq, _, hlt⟩
  have hq : (-(c * TG), 0) ∉ firingSet (twFiringFun c T) := by
    intro hmem
    rcases (mem_firingSet_twFiringFun_iff hc T (-(c * TG), 0)).mp hmem with ⟨j, hj⟩
    dsimp only at hj
    have hlt_j : c * T j < c * TG := mul_lt_mul_of_pos_left (hTG j) hc
    linarith
  have hlt' := hlt (-(c * TG), 0) hq
  rw [hveq, voltageMapping_twFiringFun w (pFamily βG) I hc T (-(c * TG)) 0] at hlt'
  simp only [mul_zero, zero_sub, neg_neg, hval] at hlt'
  exact lt_irrefl 1 hlt'

end IsGrazingPoint

end Papers.arxiv_2009_07960
