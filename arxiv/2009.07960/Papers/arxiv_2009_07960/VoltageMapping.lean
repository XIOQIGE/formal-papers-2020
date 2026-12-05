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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# DIFM Linear Stability, Mapping Properties of `S` and `R`, and Voltage Mapping

This module formalizes the homogeneous equilibrium stability of the discrete integrate-and-fire
model (DIFM), the boundedness and continuity properties of the synaptic and reset operators `S`
and `R`, the voltage-mapping characterization of `m`-spike CIFM solutions, and the equivalence
between firing-set threshold evaluation and left-limit threshold evaluation in
Avitabile, Davis, and Wedgwood (`arXiv:2009.07960v2`).

## Main declarations

- `difmRhs`, `difmRhs_eq_zero_iff`, `difmSolution`, `difmSolution_zero`,
  `difmSolution_hasDerivAt`, `difmSolution_tendsto_eq`: closed-form solution, unique homogeneous
  equilibrium `(I, 0)`, and asymptotic linear stability for all `β > 0`.
- `psiTime`, `abs_psiTime_le`, `synapticOp_eq_integral_psiTime`, `psiTime_sub_le`: auxiliary
  temporal synaptic kernel `ψ(y, t)`, Fubini representation of `S`, and uniform temporal modulus.
- `resetOp_isBounded`, `abs_synapticOp_le`, `synapticOp_isBounded`, `synapticOp_continuous`,
  `synapticOpBCF`: boundedness of `R` and boundedness and continuity of `S` on `ℝ × ℝ`.
- `exists_mSpikeSolution_iff`: voltage-mapping characterization of `m`-spike CIFM solutions.
- `resetOp_tendsto_left`, `voltageMapping_tendsto_left`,
  `voltageMapping_eq_one_on_firingSet_iff_leftLimit`, `isMSpikeSolution_eq_one_iff_leftLimit`:
  left-continuity of `R` and `V_m` in time and left-limit characterization of threshold crossings.

## Source correspondence

All references below are to `da-jd-kw-SIREV.tex` (`arXiv:2009.07960v2`):
- Section 2, eq. (2.8) (`da-jd-kw-SIREV.tex:698-703, 835-838`): `difmRhs`, `difmRhs_eq_zero_iff`,
  `difmSolution`, `difmSolution_hasDerivAt`, `difmSolution_tendsto_eq`
- Lemma A.1, Appendix A (`da-jd-kw-SIREV.tex:1971-2075`): `psiTime`, `abs_psiTime_le`,
  `synapticOp_eq_integral_psiTime`, `psiTime_sub_le`, `resetOp_isBounded`, `abs_synapticOp_le`,
  `synapticOp_isBounded`, `synapticOp_continuous`, `synapticOpBCF`
- Proposition 3.4 (`da-jd-kw-SIREV.tex:1050-1062`): `exists_mSpikeSolution_iff`
- Corollary B.1, Appendix B (`da-jd-kw-SIREV.tex:2082-2121`): `resetOp_tendsto_left`,
  `voltageMapping_tendsto_left`, `voltageMapping_eq_one_on_firingSet_iff_leftLimit`,
  `isMSpikeSolution_eq_one_iff_leftLimit`
-/

public section

namespace Papers.arxiv_2009_07960

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction

/-! ### Homogeneous DIFM equilibrium and linear stability -/

/-- Right-hand side `(I - v + s, -β s)` of the between-events DIFM ordinary differential equation
for voltage `v` and synaptic current `s`. -/
def difmRhs (I β : ℝ) (v s : ℝ) : ℝ × ℝ :=
  (I - v + s, -β * s)

lemma difmRhs_def (I β v s : ℝ) : difmRhs I β v s = (I - v + s, -β * s) := by
  unfold difmRhs
  rfl

/-- For `β ≠ 0`, the unique equilibrium of the homogeneous DIFM ODE is `(v, s) = (I, 0)`. -/
theorem difmRhs_eq_zero_iff {I β v s : ℝ} (hβ : β ≠ 0) :
    difmRhs I β v s = (0, 0) ↔ v = I ∧ s = 0 := by
  rw [difmRhs_def, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    have hs : s = 0 := (mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr hβ)
    exact ⟨by linarith, hs⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Closed-form solution `(v(t), s(t))` of the linear between-events DIFM system
`v' = I - v + s`, `s' = -β s` with initial data `(v(0), s(0)) = (v₀, s₀)`. -/
noncomputable def difmSolution (I β v₀ s₀ t : ℝ) : ℝ × ℝ :=
  (I + (v₀ - I) * Real.exp (-t) +
      s₀ * (if β = 1 then t * Real.exp (-t)
            else (Real.exp (-t) - Real.exp (-β * t)) / (β - 1)),
    s₀ * Real.exp (-β * t))

lemma difmSolution_def (I β v₀ s₀ t : ℝ) :
    difmSolution I β v₀ s₀ t =
      (I + (v₀ - I) * Real.exp (-t) +
          s₀ * (if β = 1 then t * Real.exp (-t)
                else (Real.exp (-t) - Real.exp (-β * t)) / (β - 1)),
        s₀ * Real.exp (-β * t)) := by
  unfold difmSolution
  rfl

/-- The closed-form DIFM trajectory attains the initial condition `(v₀, s₀)` at `t = 0`. -/
theorem difmSolution_zero (I β v₀ s₀ : ℝ) :
    difmSolution I β v₀ s₀ 0 = (v₀, s₀) := by
  rw [difmSolution_def]
  split_ifs <;> simp

/-- The closed-form DIFM trajectory satisfies the between-events ODE everywhere on `ℝ`. -/
theorem difmSolution_hasDerivAt (I β v₀ s₀ t : ℝ) :
    HasDerivAt (difmSolution I β v₀ s₀)
      (difmRhs I β (difmSolution I β v₀ s₀ t).1 (difmSolution I β v₀ s₀ t).2) t := by
  have he1 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have heβ : HasDerivAt (fun τ : ℝ ↦ Real.exp (-β * τ)) (-β * Real.exp (-β * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-β)).exp
  have hs : HasDerivAt (fun τ : ℝ ↦ s₀ * Real.exp (-β * τ))
      (-β * (s₀ * Real.exp (-β * t))) t := by
    convert heβ.const_mul s₀ using 1; ring
  have hv_base : HasDerivAt (fun τ : ℝ ↦ I + (v₀ - I) * Real.exp (-τ))
      (-(v₀ - I) * Real.exp (-t)) t := by
    convert (he1.const_mul (v₀ - I)).const_add I using 1; ring
  rw [show difmSolution I β v₀ s₀ = fun τ ↦ _ from funext (difmSolution_def I β v₀ s₀),
    difmRhs_def]
  by_cases hβ : β = 1
  · subst hβ
    simp only [↓reduceIte, neg_one_mul]
    have hprod : HasDerivAt (fun τ : ℝ ↦ τ * Real.exp (-τ))
        (1 * Real.exp (-t) + t * (-Real.exp (-t))) t := (hasDerivAt_id t).mul he1
    have hterm : HasDerivAt (fun τ : ℝ ↦ s₀ * (τ * Real.exp (-τ)))
        (s₀ * (Real.exp (-t) - t * Real.exp (-t))) t := by
      convert hprod.const_mul s₀ using 1; ring
    have hv : HasDerivAt
        (fun τ : ℝ ↦ I + (v₀ - I) * Real.exp (-τ) + s₀ * (τ * Real.exp (-τ)))
        (I - (I + (v₀ - I) * Real.exp (-t) + s₀ * (t * Real.exp (-t))) +
          s₀ * Real.exp (-t)) t := by
      convert hv_base.add hterm using 1; ring
    have hs1 : HasDerivAt (fun τ : ℝ ↦ s₀ * Real.exp (-τ)) (-(s₀ * Real.exp (-t))) t := by
      simpa [neg_one_mul] using hs
    exact hv.prodMk hs1
  · have hβsub : β - 1 ≠ 0 := sub_ne_zero.mpr hβ
    simp only [hβ, ↓reduceIte]
    have hterm : HasDerivAt
        (fun τ : ℝ ↦ s₀ * ((Real.exp (-τ) - Real.exp (-β * τ)) / (β - 1)))
        (s₀ * ((-Real.exp (-t) + β * Real.exp (-β * t)) / (β - 1))) t := by
      convert ((he1.sub heβ).div_const (β - 1)).const_mul s₀ using 1; ring
    have hv : HasDerivAt
        (fun τ : ℝ ↦ I + (v₀ - I) * Real.exp (-τ) +
          s₀ * ((Real.exp (-τ) - Real.exp (-β * τ)) / (β - 1)))
        (I - (I + (v₀ - I) * Real.exp (-t) +
            s₀ * ((Real.exp (-t) - Real.exp (-β * t)) / (β - 1))) +
          s₀ * Real.exp (-β * t)) t := by
      convert hv_base.add hterm using 1
      field_simp [hβsub]
      ring
    exact hv.prodMk hs

/-- For every `β > 0`, every trajectory of the homogeneous between-events DIFM converges to the
unique equilibrium `(I, 0)` as `t → ∞`, establishing global linear stability. -/
theorem difmSolution_tendsto_eq {I β : ℝ} (hβ : 0 < β) (v₀ s₀ : ℝ) :
    Tendsto (difmSolution I β v₀ s₀) atTop (𝓝 (I, 0)) := by
  have he1 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have heβ : Tendsto (fun t : ℝ ↦ Real.exp (-β * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hβ) tendsto_id)
  have hs : Tendsto (fun t : ℝ ↦ s₀ * Real.exp (-β * t)) atTop (𝓝 0) := by
    simpa using heβ.const_mul s₀
  have hbase : Tendsto (fun t : ℝ ↦ I + (v₀ - I) * Real.exp (-t)) atTop (𝓝 I) := by
    simpa using tendsto_const_nhds.add (he1.const_mul (v₀ - I))
  have hforcing : Tendsto
      (fun t : ℝ ↦ s₀ * (if β = 1 then t * Real.exp (-t)
        else (Real.exp (-t) - Real.exp (-β * t)) / (β - 1))) atTop (𝓝 0) := by
    by_cases h1 : β = 1
    · simp only [h1, ↓reduceIte]
      have hte : Tendsto (fun t : ℝ ↦ t * Real.exp (-t)) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      simpa using hte.const_mul s₀
    · simp only [h1, ↓reduceIte]
      simpa using ((he1.sub heβ).div_const (β - 1)).const_mul s₀
  rw [show difmSolution I β v₀ s₀ = fun t ↦ _ from funext (difmSolution_def I β v₀ s₀)]
  exact (by simpa using hbase.add hforcing : Tendsto _ atTop (𝓝 I)).prodMk_nhds hs

/-! ### Auxiliary temporal synaptic kernel and Fubini representation -/

private lemma integrableOn_exp_sub_Iic (t τ : ℝ) :
    IntegrableOn (fun z : ℝ ↦ Real.exp (z - τ)) (Set.Iic t) volume := by
  have h1 : IntegrableOn (fun z : ℝ ↦ Real.exp (1 * z)) (Set.Iic t) volume :=
    integrableOn_exp_mul_Iic zero_lt_one t
  refine (h1.const_mul (Real.exp (-τ))).congr (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [← Real.exp_add]
  ring_nf

private lemma integral_exp_sub_Iic (t τ : ℝ) :
    ∫ z in Set.Iic t, Real.exp (z - τ) = Real.exp (t - τ) := by
  have heq : ∀ z : ℝ, Real.exp (z - τ) = Real.exp (-τ) * Real.exp (1 * z) := fun z ↦ by
    rw [← Real.exp_add]; ring_nf
  calc
    ∫ z in Set.Iic t, Real.exp (z - τ)
        = ∫ z in Set.Iic t, Real.exp (-τ) * Real.exp (1 * z) :=
          setIntegral_congr_fun measurableSet_Iic fun z _ ↦ heq z
    _ = Real.exp (-τ) * ∫ z in Set.Iic t, Real.exp (1 * z) := integral_const_mul _ _
    _ = Real.exp (-τ) * (Real.exp (1 * t) / 1) := by rw [integral_exp_mul_Iic zero_lt_one t]
    _ = Real.exp (t - τ) := by rw [div_one, one_mul, ← Real.exp_add]; ring_nf

/-- Auxiliary temporal synaptic kernel `ψ(y, t) = ∫_{-∞}^t exp(z - t) α(z - u(y)) dz`. -/
noncomputable def psiTime (p u : ℝ → ℝ) (y t : ℝ) : ℝ :=
  ∫ z in Set.Iic t, Real.exp (z - t) * alpha p (z - u y)

lemma psiTime_def (p u : ℝ → ℝ) (y t : ℝ) :
    psiTime p u y t = ∫ z in Set.Iic t, Real.exp (z - t) * alpha p (z - u y) := by
  unfold psiTime
  rfl

private lemma integrableOn_psiTime_integrand {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η)
    (u : ℝ → ℝ) (y t τ : ℝ) :
    IntegrableOn (fun z : ℝ ↦ Real.exp (z - τ) * alpha p (z - u y)) (Set.Iic t) volume := by
  rcases h.exists_nonneg_p_bound with ⟨Kp, hKp0, hKp⟩
  have hmeas : Measurable (fun z : ℝ ↦ Real.exp (z - τ) * alpha p (z - u y)) :=
    (continuous_id.sub continuous_const).rexp.measurable.mul
      (h.measurable_alpha.comp (measurable_id.sub_const (u y)))
  refine ((integrableOn_exp_sub_Iic t τ).const_mul Kp).mono' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  nlinarith [abs_alpha_le hKp0 hKp (z - u y), (Real.exp_pos (z - τ)).le]

/-- Uniform pointwise bound `|ψ(y, t)| ≤ Kp` when `|p(s)| ≤ Kp` on `[0, ∞)`. -/
theorem abs_psiTime_le {p : ℝ → ℝ} {Kp : ℝ}
    (hKp0 : 0 ≤ Kp) (hKp : ∀ s ≥ 0, |p s| ≤ Kp) (u : ℝ → ℝ) (y t : ℝ) :
    |psiTime p u y t| ≤ Kp := by
  rw [psiTime_def]
  have hle : ‖∫ z in Set.Iic t, Real.exp (z - t) * alpha p (z - u y)‖ ≤
      ∫ z in Set.Iic t, Kp * Real.exp (z - t) := by
    refine norm_integral_le_of_norm_le ((integrableOn_exp_sub_Iic t t).const_mul Kp)
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    nlinarith [abs_alpha_le hKp0 hKp (z - u y), (Real.exp_pos (z - t)).le]
  have hval : ∫ z in Set.Iic t, Kp * Real.exp (z - t) = Kp := by
    rw [integral_const_mul, integral_exp_sub_Iic, sub_self, Real.exp_zero, mul_one]
  simpa [Real.norm_eq_abs, hval] using hle

private lemma stronglyMeasurable_psiTime {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η)
    {u : ℝ → ℝ} (hu : Continuous u) (t : ℝ) :
    StronglyMeasurable (fun y : ℝ ↦ psiTime p u y t) := by
  have hmeas : Measurable (Function.uncurry
      fun z y : ℝ ↦ Real.exp (z - t) * alpha p (z - u y)) :=
    (continuous_fst.sub continuous_const).rexp.measurable.mul
      (h.measurable_alpha.comp (continuous_fst.sub (hu.comp continuous_snd)).measurable)
  convert hmeas.stronglyMeasurable.integral_prod_left (μ := volume.restrict (Set.Iic t)) using 1
  ext y
  rw [psiTime_def]

private lemma integrable_w_mul_psiTime {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η)
    {u : ℝ → ℝ} (hu : Continuous u) (x t : ℝ) :
    Integrable (fun y : ℝ ↦ w (x - y) * psiTime p u y t) volume := by
  rcases h.exists_nonneg_p_bound with ⟨Kp, hKp0, hKp⟩
  have hsm : AEStronglyMeasurable (fun y : ℝ ↦ w (x - y) * psiTime p u y t) volume :=
    (h.w_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      (stronglyMeasurable_psiTime h hu t).aestronglyMeasurable
  refine ((h.w_abs_integrable.comp_sub_left x).const_mul Kp).mono' hsm
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [abs_psiTime_le hKp0 hKp u y t, abs_nonneg (w (x - y))]

/-- Fubini representation of the synaptic operator in terms of the temporal kernel `ψ(y, t)`:
`(S u)(x, t) = ∫ y, w(x - y) ψ(y, t) dy`. -/
theorem synapticOp_eq_integral_psiTime {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η)
    {u : ℝ → ℝ} (hu : Continuous u) (x t : ℝ) :
    synapticOp w p u (x, t) = ∫ y : ℝ, w (x - y) * psiTime p u y t := by
  rw [synapticOp_def]
  dsimp only
  rcases h.exists_nonneg_p_bound with ⟨Kp, hKp0, hKp⟩
  let f : ℝ → ℝ → ℝ := fun z y ↦ Real.exp (z - t) * w (x - y) * alpha p (z - u y)
  have hf_meas : Measurable (Function.uncurry f) :=
    ((continuous_fst.sub continuous_const).rexp.measurable.mul
      (h.w_cont.comp (continuous_const.sub continuous_snd)).measurable).mul
      (h.measurable_alpha.comp (continuous_fst.sub (hu.comp continuous_snd)).measurable)
  have hf_int : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Iic t)).prod volume) := by
    refine (((integrableOn_exp_sub_Iic t t).mul_prod
        (h.w_abs_integrable.comp_sub_left x)).const_mul Kp).mono'
      hf_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only [Function.uncurry, f]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    nlinarith [abs_alpha_le hKp0 hKp (q.1 - u q.2),
      mul_nonneg (Real.exp_pos (q.1 - t)).le (abs_nonneg (w (x - q.2)))]
  rw [MeasureTheory.integral_integral_swap hf_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hrw : (fun z : ℝ ↦ f z y) =
      fun z : ℝ ↦ w (x - y) * (Real.exp (z - t) * alpha p (z - u y)) := by
    ext z; dsimp only [f]; ring
  rw [hrw, integral_const_mul, ← psiTime_def]

private lemma psiTime_sub_le_of_le {w p : ℝ → ℝ} {η Kp : ℝ} (h : CouplingHyp w p η)
    (hKp0 : 0 ≤ Kp) (hKp : ∀ s ≥ 0, |p s| ≤ Kp) (u : ℝ → ℝ) (y : ℝ) {t τ : ℝ} (htτ : t ≤ τ) :
    |psiTime p u y τ - psiTime p u y t| ≤ Kp * (1 - Real.exp (-(τ - t)) + (τ - t)) := by
  rw [psiTime_def, psiTime_def]
  let g : ℝ → ℝ → ℝ := fun s z ↦ Real.exp (z - s) * alpha p (z - u y)
  have hint_t_τ : IntegrableOn (g τ) (Set.Iic t) volume := integrableOn_psiTime_integrand h u y t τ
  have hint_t_t : IntegrableOn (g t) (Set.Iic t) volume := integrableOn_psiTime_integrand h u y t t
  have hint_oc : IntegrableOn (g τ) (Set.Ioc t τ) volume :=
    (integrableOn_psiTime_integrand h u y τ τ).mono_set Set.Ioc_subset_Iic_self
  have hsub : (∫ z in Set.Iic τ, g τ z) - (∫ z in Set.Iic t, g t z) =
      (∫ z in Set.Iic t, (Real.exp (z - τ) - Real.exp (z - t)) * alpha p (z - u y)) +
      (∫ z in Set.Ioc t τ, g τ z) := by
    rw [← Set.Iic_union_Ioc_eq_Iic htτ,
      setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hint_t_τ hint_oc,
      add_sub_right_comm, ← integral_sub hint_t_τ hint_t_t]
    congr 1
    refine setIntegral_congr_fun measurableSet_Iic fun z _ ↦ ?_
    dsimp only [g]; ring
  change |(∫ z in Set.Iic τ, g τ z) - (∫ z in Set.Iic t, g t z)| ≤ _
  rw [hsub]
  have hterm1 : |∫ z in Set.Iic t, (Real.exp (z - τ) - Real.exp (z - t)) * alpha p (z - u y)| ≤
      Kp * (1 - Real.exp (-(τ - t))) := by
    have hdom1 := ((integrableOn_exp_sub_Iic t t).sub (integrableOn_exp_sub_Iic t τ)).const_mul Kp
    have hle1 : ‖∫ z in Set.Iic t, (Real.exp (z - τ) - Real.exp (z - t)) * alpha p (z - u y)‖ ≤
        ∫ z in Set.Iic t, Kp * (Real.exp (z - t) - Real.exp (z - τ)) := by
      refine norm_integral_le_of_norm_le hdom1 (Filter.Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hexp_le : Real.exp (z - τ) ≤ Real.exp (z - t) := Real.exp_le_exp.mpr (by linarith)
      rw [abs_of_nonpos (sub_nonpos.mpr hexp_le), neg_sub]
      nlinarith [abs_alpha_le hKp0 hKp (z - u y), sub_nonneg.mpr hexp_le]
    have hval1 : ∫ z in Set.Iic t, Kp * (Real.exp (z - t) - Real.exp (z - τ)) =
        Kp * (1 - Real.exp (-(τ - t))) := by
      rw [integral_const_mul, integral_sub (integrableOn_exp_sub_Iic t t)
        (integrableOn_exp_sub_Iic t τ), integral_exp_sub_Iic, integral_exp_sub_Iic,
        sub_self, Real.exp_zero, show t - τ = -(τ - t) by ring]
    simpa [Real.norm_eq_abs, hval1] using hle1
  have hterm2 : |∫ z in Set.Ioc t τ, g τ z| ≤ Kp * (τ - t) := by
    have hle2 : ‖∫ z in Set.Ioc t τ, g τ z‖ ≤ ∫ _ in Set.Ioc t τ, Kp := by
      refine norm_integral_le_of_norm_le (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      dsimp only [g]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp_le : Real.exp (z - τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hz.2])
      nlinarith [abs_alpha_le hKp0 hKp (z - u y), Real.exp_pos (z - τ),
        abs_nonneg (alpha p (z - u y))]
    have hval2 : ∫ _ in Set.Ioc t τ, Kp = Kp * (τ - t) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr htτ), mul_comm]
    simpa [Real.norm_eq_abs, hval2] using hle2
  calc
    |(∫ z in Set.Iic t, (Real.exp (z - τ) - Real.exp (z - t)) * alpha p (z - u y)) +
        (∫ z in Set.Ioc t τ, g τ z)|
        ≤ |∫ z in Set.Iic t, (Real.exp (z - τ) - Real.exp (z - t)) * alpha p (z - u y)| +
          |∫ z in Set.Ioc t τ, g τ z| := abs_add_le _ _
    _ ≤ Kp * (1 - Real.exp (-(τ - t))) + Kp * (τ - t) := add_le_add hterm1 hterm2
    _ = Kp * (1 - Real.exp (-(τ - t)) + (τ - t)) := by ring

/-- Uniform temporal continuity modulus for `ψ(y, ·)`:
`|ψ(y, τ) - ψ(y, t)| ≤ Kp (1 - exp(-|τ - t|) + |τ - t|)`. -/
theorem psiTime_sub_le {w p : ℝ → ℝ} {η Kp : ℝ} (h : CouplingHyp w p η)
    (hKp0 : 0 ≤ Kp) (hKp : ∀ s ≥ 0, |p s| ≤ Kp) (u : ℝ → ℝ) (y t τ : ℝ) :
    |psiTime p u y τ - psiTime p u y t| ≤ Kp * (1 - Real.exp (-|τ - t|) + |τ - t|) := by
  rcases le_total t τ with htτ | hτt
  · rw [abs_of_nonneg (sub_nonneg.mpr htτ)]
    exact psiTime_sub_le_of_le h hKp0 hKp u y htτ
  · rw [abs_sub_comm (psiTime p u y τ), abs_sub_comm τ t, abs_of_nonneg (sub_nonneg.mpr hτt)]
    exact psiTime_sub_le_of_le h hKp0 hKp u y hτt

/-! ### Boundedness and continuity of `R` and `S` -/

/-- The reset operator `R u` is bounded on `ℝ × ℝ` for every function `u : ℝ → ℝ`. -/
theorem resetOp_isBounded (u : ℝ → ℝ) :
    Bornology.IsBounded (Set.range (resetOp u)) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨1, ?_⟩
  rintro _ ⟨q, rfl⟩
  rw [Real.norm_eq_abs]
  exact abs_resetOp_le_one u q

/-- Uniform bound `|(S u)(q)| ≤ Kp ∫ |w|` for the synaptic operator. -/
theorem abs_synapticOp_le {w p : ℝ → ℝ} {η Kp : ℝ} (h : CouplingHyp w p η)
    (hKp0 : 0 ≤ Kp) (hKp : ∀ s ≥ 0, |p s| ≤ Kp) {u : ℝ → ℝ} (hu : Continuous u) (q : ℝ × ℝ) :
    |synapticOp w p u q| ≤ Kp * ∫ y : ℝ, |w y| := by
  rcases q with ⟨x, t⟩
  rw [synapticOp_eq_integral_psiTime h hu x t]
  have hle : ‖∫ y : ℝ, w (x - y) * psiTime p u y t‖ ≤ ∫ y : ℝ, Kp * |w (x - y)| := by
    refine norm_integral_le_of_norm_le ((h.w_abs_integrable.comp_sub_left x).const_mul Kp)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [abs_psiTime_le hKp0 hKp u y t, abs_nonneg (w (x - y))]
  rw [Real.norm_eq_abs, integral_const_mul,
    MeasureTheory.integral_sub_left_eq_self (fun y : ℝ ↦ |w y|) volume x] at hle
  exact hle

/-- Under `CouplingHyp`, the synaptic operator `S u` is bounded on `ℝ × ℝ` for every continuous
firing function `u`. -/
theorem synapticOp_isBounded {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η)
    {u : ℝ → ℝ} (hu : Continuous u) :
    Bornology.IsBounded (Set.range (synapticOp w p u)) := by
  rcases h.exists_nonneg_p_bound with ⟨Kp, hKp0, hKp⟩
  rw [isBounded_iff_forall_norm_le]
  refine ⟨Kp * ∫ y : ℝ, |w y|, ?_⟩
  rintro _ ⟨q, rfl⟩
  rw [Real.norm_eq_abs]
  exact abs_synapticOp_le h hKp0 hKp hu q

private lemma tendsto_integral_abs_w_tail {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η) :
    Tendsto (fun n : ℕ ↦ ∫ y in (Set.Icc (-(n : ℝ)) (n : ℝ))ᶜ, |w y|) atTop (𝓝 0) := by
  have heq : (fun n : ℕ ↦ ∫ y in (Set.Icc (-(n : ℝ)) (n : ℝ))ᶜ, |w y|) =
      fun n : ℕ ↦ ∫ y : ℝ, ((Set.Icc (-(n : ℝ)) (n : ℝ))ᶜ).indicator (fun z ↦ |w z|) y :=
    funext fun n ↦ (integral_indicator measurableSet_Icc.compl).symm
  rw [heq]
  have hlim : Tendsto
      (fun n : ℕ ↦ ∫ y : ℝ, ((Set.Icc (-(n : ℝ)) (n : ℝ))ᶜ).indicator (fun z ↦ |w z|) y)
      atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun y : ℝ ↦ |w y|)
      (fun n ↦ h.w_cont.abs.aestronglyMeasurable.indicator measurableSet_Icc.compl)
      h.w_abs_integrable (fun n ↦ Filter.Eventually.of_forall fun y ↦ ?_)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    · rw [Real.norm_eq_abs, Set.indicator]
      split_ifs <;> simp
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil |y|)] with n hn
      have hmem : y ∈ Set.Icc (-(n : ℝ)) (n : ℝ) :=
        abs_le.mp ((Nat.le_ceil |y|).trans (Nat.cast_le.mpr hn))
      simp [Set.indicator_of_notMem, hmem]
  simpa [integral_zero] using hlim

private lemma tendsto_integral_abs_w_shift {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η) :
    Tendsto (fun δ : ℝ ↦ ∫ y : ℝ, |w (y + δ) - w y|) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases (Metric.tendsto_atTop.mp (tendsto_integral_abs_w_tail h)) (ε / 4) (by linarith)
    with ⟨R, hR⟩
  have hR_lt : ∫ y in (Set.Icc (-(R : ℝ)) (R : ℝ))ᶜ, |w y| < ε / 4 := by
    have h1 := hR R le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_Icc.compl
      fun _ _ ↦ abs_nonneg _)] at h1
    exact h1
  let X : ℝ := (R : ℝ) + 1
  have hcompact_lim :
      Tendsto (fun δ : ℝ ↦ ∫ y in Set.Icc (-X) X, |w (y + δ) - w y|) (𝓝 0) (𝓝 0) := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(X + 1)) (b := X + 1)).exists_bound_of_continuousOn
      h.w_cont.continuousOn
    have hlim : Tendsto (fun δ : ℝ ↦ ∫ y in Set.Icc (-X) X, |w (y + δ) - w y|)
        (𝓝 0) (𝓝 (∫ _ in Set.Icc (-X) X, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ 2 * M)
        (Filter.Eventually.of_forall fun δ ↦
          ((h.w_cont.comp (continuous_id.add continuous_const)).sub
            h.w_cont).abs.aestronglyMeasurable)
        ?_ (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_
      · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with δ hδ
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hδ
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        have hb1 := hM y ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hb2 := hM (y + δ) ⟨by linarith [hy.1, (abs_lt.mp hδ).1],
          by linarith [hy.2, (abs_lt.mp hδ).2]⟩
        rw [Real.norm_eq_abs] at hb1 hb2 ⊢
        rw [abs_abs]
        linarith [abs_sub (w (y + δ)) (w y)]
      · refine Filter.Eventually.of_forall fun y ↦ ?_
        have hcont : Continuous (fun δ : ℝ ↦ |w (y + δ) - w y|) :=
          ((h.w_cont.comp (continuous_const.add continuous_id)).sub continuous_const).abs
        simpa using hcont.tendsto 0
    simpa [integral_zero] using hlim
  have hcomp_ev : ∀ᶠ δ in 𝓝 (0 : ℝ), ∫ y in Set.Icc (-X) X, |w (y + δ) - w y| < ε / 2 := by
    filter_upwards [(Metric.tendsto_nhds.mp hcompact_lim) (ε / 2) (by linarith)] with δ hδ
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_Icc
      fun _ _ ↦ abs_nonneg _)] at hδ
  filter_upwards [hcomp_ev, Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with δ hδ_mid hδ_ball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hδ_ball
  have hint_diff : Integrable (fun y : ℝ ↦ |w (y + δ) - w y|) volume :=
    ((h.w_integrable.comp_add_right δ).sub h.w_integrable).norm
  have hsplit := (integral_add_compl (measurableSet_Icc (a := -X) (b := X)) hint_diff).symm
  have htail_bound : ∫ y in (Set.Icc (-X) X)ᶜ, |w (y + δ) - w y| ≤
      2 * ∫ y in (Set.Icc (-(R : ℝ)) (R : ℝ))ᶜ, |w y| := by
    have hint1 : IntegrableOn (fun y : ℝ ↦ |w (y + δ)|) (Set.Icc (-X) X)ᶜ volume :=
      (h.w_abs_integrable.comp_add_right δ).integrableOn
    have hint2 : IntegrableOn (fun y : ℝ ↦ |w y|) (Set.Icc (-X) X)ᶜ volume :=
      h.w_abs_integrable.integrableOn
    have htri : ∫ y in (Set.Icc (-X) X)ᶜ, |w (y + δ) - w y| ≤
        (∫ y in (Set.Icc (-X) X)ᶜ, |w (y + δ)|) + (∫ y in (Set.Icc (-X) X)ᶜ, |w y|) := by
      rw [← integral_add hint1 hint2]
      exact integral_mono hint_diff.integrableOn (hint1.add hint2) fun y ↦ abs_sub _ _
    have h2 : ∫ y in (Set.Icc (-X) X)ᶜ, |w y| ≤
        ∫ y in (Set.Icc (-(R : ℝ)) (R : ℝ))ᶜ, |w y| :=
      setIntegral_mono_set h.w_abs_integrable.integrableOn
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Filter.Eventually.of_forall fun y hy hmem ↦
          hy ⟨by linarith [hmem.1], by linarith [hmem.2]⟩)
    have h1 : ∫ y in (Set.Icc (-X) X)ᶜ, |w (y + δ)| ≤
        ∫ y in (Set.Icc (-(R : ℝ)) (R : ℝ))ᶜ, |w y| := by
      rw [← integral_indicator measurableSet_Icc.compl,
        ← integral_indicator measurableSet_Icc.compl,
        ← MeasureTheory.integral_add_right_eq_self
          (((Set.Icc (-(R : ℝ)) (R : ℝ))ᶜ).indicator (fun z ↦ |w z|)) δ]
      refine integral_mono
        ((h.w_abs_integrable.comp_add_right δ).indicator measurableSet_Icc.compl)
        ((h.w_abs_integrable.indicator measurableSet_Icc.compl).comp_add_right δ) fun y ↦ ?_
      by_cases hy : y ∈ (Set.Icc (-X) X)ᶜ
      · have hyδ : y + δ ∈ (Set.Icc (-(R : ℝ)) (R : ℝ))ᶜ := fun hmem ↦
          hy ⟨by linarith [hmem.1, (abs_lt.mp hδ_ball).2],
            by linarith [hmem.2, (abs_lt.mp hδ_ball).1]⟩
        simp [Set.indicator_of_mem, hy, hyδ]
      · simp only [Set.indicator_of_notMem hy]
        exact Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _), hsplit]
  linarith

/-- Under `CouplingHyp`, the synaptic operator `S u` is continuous on `ℝ × ℝ` for every continuous
firing function `u`. -/
theorem synapticOp_continuous {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η)
    {u : ℝ → ℝ} (hu : Continuous u) :
    Continuous (synapticOp w p u) := by
  rcases h.exists_nonneg_p_bound with ⟨Kp, hKp0, hKp⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨x, t⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let g : ℝ × ℝ → ℝ := fun q ↦
    Kp * (∫ y : ℝ, |w (y + (q.1 - x)) - w y|) +
      Kp * (1 - Real.exp (-|q.2 - t|) + |q.2 - t|) * (∫ y : ℝ, |w y|)
  have hg_lim : Tendsto g (𝓝 (x, t)) (𝓝 0) := by
    have h1c : Continuous (fun q : ℝ × ℝ ↦ q.1 - x) := by fun_prop
    have h1 : Tendsto (fun q : ℝ × ℝ ↦ q.1 - x) (𝓝 (x, t)) (𝓝 0) := by
      simpa using h1c.tendsto (x, t)
    have hsp : Tendsto (fun q : ℝ × ℝ ↦ Kp * ∫ y : ℝ, |w (y + (q.1 - x)) - w y|)
        (𝓝 (x, t)) (𝓝 0) := by
      simpa using ((tendsto_integral_abs_w_shift h).comp h1).const_mul Kp
    have htm_cont : Continuous (fun q : ℝ × ℝ ↦
        Kp * (1 - Real.exp (-|q.2 - t|) + |q.2 - t|) * ∫ y : ℝ, |w y|) := by fun_prop
    have htm : Tendsto (fun q : ℝ × ℝ ↦
        Kp * (1 - Real.exp (-|q.2 - t|) + |q.2 - t|) * ∫ y : ℝ, |w y|) (𝓝 (x, t)) (𝓝 0) := by
      simpa using htm_cont.tendsto (x, t)
    simpa [g] using hsp.add htm
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun ⟨ξ, τ⟩ ↦ ?_) hg_lim
  rw [Real.norm_eq_abs]
  have hsp_bound : |synapticOp w p u (ξ, τ) - synapticOp w p u (x, τ)| ≤
      Kp * ∫ y : ℝ, |w (y + (ξ - x)) - w y| := by
    rw [synapticOp_eq_integral_psiTime h hu ξ τ, synapticOp_eq_integral_psiTime h hu x τ,
      ← integral_sub (integrable_w_mul_psiTime h hu ξ τ) (integrable_w_mul_psiTime h hu x τ)]
    have hdom := (((h.w_integrable.comp_sub_left ξ).sub
      (h.w_integrable.comp_sub_left x)).norm).const_mul Kp
    have hle : ‖∫ y : ℝ, (w (ξ - y) * psiTime p u y τ - w (x - y) * psiTime p u y τ)‖ ≤
        ∫ y : ℝ, Kp * |w (ξ - y) - w (x - y)| := by
      refine norm_integral_le_of_norm_le hdom (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [← sub_mul, Real.norm_eq_abs, abs_mul]
      nlinarith [abs_psiTime_le hKp0 hKp u y τ, abs_nonneg (w (ξ - y) - w (x - y))]
    rw [Real.norm_eq_abs, integral_const_mul] at hle
    have hchg : ∫ y : ℝ, |w (ξ - y) - w (x - y)| = ∫ y : ℝ, |w (y + (ξ - x)) - w y| := by
      rw [← MeasureTheory.integral_sub_left_eq_self
        (fun z : ℝ ↦ |w (z + (ξ - x)) - w z|) volume x]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [show x - y + (ξ - x) = ξ - y by ring]
    rwa [hchg] at hle
  have htm_bound : |synapticOp w p u (x, τ) - synapticOp w p u (x, t)| ≤
      Kp * (1 - Real.exp (-|τ - t|) + |τ - t|) * ∫ y : ℝ, |w y| := by
    rw [synapticOp_eq_integral_psiTime h hu x τ, synapticOp_eq_integral_psiTime h hu x t,
      ← integral_sub (integrable_w_mul_psiTime h hu x τ) (integrable_w_mul_psiTime h hu x t)]
    let C : ℝ := Kp * (1 - Real.exp (-|τ - t|) + |τ - t|)
    have hle : ‖∫ y : ℝ, (w (x - y) * psiTime p u y τ - w (x - y) * psiTime p u y t)‖ ≤
        ∫ y : ℝ, C * |w (x - y)| := by
      refine norm_integral_le_of_norm_le ((h.w_abs_integrable.comp_sub_left x).const_mul C)
        (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [← mul_sub, Real.norm_eq_abs, abs_mul]
      nlinarith [psiTime_sub_le h hKp0 hKp u y t τ, abs_nonneg (w (x - y))]
    rw [Real.norm_eq_abs, integral_const_mul,
      MeasureTheory.integral_sub_left_eq_self (fun y : ℝ ↦ |w y|) volume x] at hle
    exact hle
  calc
    |synapticOp w p u (ξ, τ) - synapticOp w p u (x, t)|
        = |(synapticOp w p u (ξ, τ) - synapticOp w p u (x, τ)) +
            (synapticOp w p u (x, τ) - synapticOp w p u (x, t))| := by ring_nf
    _ ≤ |synapticOp w p u (ξ, τ) - synapticOp w p u (x, τ)| +
          |synapticOp w p u (x, τ) - synapticOp w p u (x, t)| := abs_add_le _ _
    _ ≤ g (ξ, τ) := add_le_add hsp_bound htm_bound

/-- The synaptic operator `S` packaged as a bounded continuous function `ℝ × ℝ →ᵇ ℝ`. -/
noncomputable def synapticOpBCF {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η)
    (u : C(ℝ, ℝ)) : (ℝ × ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (synapticOp w p u)
    (synapticOp_continuous h u.continuous)
    (h.exists_nonneg_p_bound.choose * ∫ y : ℝ, |w y|)
    (fun q ↦ by
      rw [Real.norm_eq_abs]
      exact abs_synapticOp_le h h.exists_nonneg_p_bound.choose_spec.1
        h.exists_nonneg_p_bound.choose_spec.2 u.continuous q)

@[simp]
lemma synapticOpBCF_apply {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η)
    (u : C(ℝ, ℝ)) (q : ℝ × ℝ) :
    synapticOpBCF h u q = synapticOp w p u q := by
  unfold synapticOpBCF
  exact congrFun (BoundedContinuousFunction.coe_ofNormedAddCommGroup _ _ _ _) q

/-! ### Voltage-mapping characterization of `m`-spike CIFM solutions -/

/-- An `m`-spike CIFM solution exists if and only if there exist continuous strictly ordered
firing functions `τ` whose voltage mapping equals `1` on the firing set and is strictly below `1`
outside the firing set. -/
theorem exists_mSpikeSolution_iff (w p : ℝ → ℝ) (I : ℝ) (m : ℕ) :
    (∃ v : ℝ × ℝ → ℝ, IsMSpikeSolution w p I m v) ↔
      ∃ τ : C(ℝ, Fin m → ℝ),
        (∀ x : ℝ, StrictMono (τ x)) ∧
        (∀ q ∈ firingSet τ, voltageMapping w p I τ q = 1) ∧
        (∀ q ∉ firingSet τ, voltageMapping w p I τ q < 1) := by
  constructor
  · rintro ⟨v, hv⟩
    rw [isMSpikeSolution_iff] at hv
    rcases hv with ⟨τ, hτ⟩
    rw [isMSpikeSolutionWithFiring_iff] at hτ
    rcases hτ with ⟨hcont, hmono, hveq, h1, hlt⟩
    refine ⟨⟨τ, hcont⟩, hmono, ?_, ?_⟩
    · intro q hq
      dsimp only [ContinuousMap.coe_mk] at hq ⊢
      rw [← hveq q]
      exact h1 q hq
    · intro q hq
      dsimp only [ContinuousMap.coe_mk] at hq ⊢
      rw [← hveq q]
      exact hlt q hq
  · rintro ⟨τ, hmono, h1, hlt⟩
    refine ⟨voltageMapping w p I τ, ?_⟩
    rw [isMSpikeSolution_iff]
    refine ⟨τ, (isMSpikeSolutionWithFiring_iff w p I τ _).mpr ⟨τ.continuous, hmono, fun _ ↦ rfl,
      h1, hlt⟩⟩

/-! ### Left-continuity in time and left-limit threshold conditions -/

/-- The reset operator `t ↦ (R u)(x, t)` is left-continuous at every `(x, t) ∈ ℝ × ℝ` for every
function `u : ℝ → ℝ`. -/
theorem resetOp_tendsto_left (u : ℝ → ℝ) (x t : ℝ) :
    Tendsto (fun μ : ℝ ↦ resetOp u (x, t - μ)) (𝓝[>] (0 : ℝ)) (𝓝 (resetOp u (x, t))) := by
  by_cases htu : t ≤ u x
  · rw [show resetOp u (x, t) = 0 by
      rw [resetOp_def, heaviside_of_nonpos (sub_nonpos.mpr htu), mul_zero]]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
    rw [resetOp_def, heaviside_of_nonpos (by linarith), mul_zero]
  · push Not at htu
    rw [show resetOp u (x, t) = -Real.exp (u x - t) by
      rw [resetOp_def, heaviside_of_pos (sub_pos.mpr htu), mul_one]]
    have hcont : Continuous (fun μ : ℝ ↦ -Real.exp (u x - (t - μ))) := by fun_prop
    have hlim : Tendsto (fun μ : ℝ ↦ -Real.exp (u x - (t - μ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (-Real.exp (u x - t))) :=
      (by simpa using hcont.tendsto 0 : Tendsto _ (𝓝 (0 : ℝ)) _).mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr htu))] with μ (hμ : μ < t - u x)
    rw [resetOp_def, heaviside_of_pos (by linarith), mul_one]

/-- Under `CouplingHyp` and continuity of `τ`, the voltage mapping `t ↦ (V_m τ)(x, t)` is
left-continuous at every `(x, t) ∈ ℝ × ℝ`. -/
theorem voltageMapping_tendsto_left {w p : ℝ → ℝ} {η : ℝ} (h : CouplingHyp w p η)
    (I : ℝ) {m : ℕ} {τ : ℝ → Fin m → ℝ} (hτ : Continuous τ) (x t : ℝ) :
    Tendsto (fun μ : ℝ ↦ voltageMapping w p I τ (x, t - μ))
      (𝓝[>] (0 : ℝ)) (𝓝 (voltageMapping w p I τ (x, t))) := by
  rw [show (fun μ : ℝ ↦ voltageMapping w p I τ (x, t - μ)) = fun μ ↦ _ from
    funext fun μ ↦ voltageMapping_def w p I τ (x, t - μ), voltageMapping_def]
  refine tendsto_const_nhds.add (tendsto_finsetSum Finset.univ fun j _ ↦ ?_)
  have hsyn_cont : Continuous (fun μ : ℝ ↦ synapticOp w p (fun y ↦ τ y j) (x, t - μ)) :=
    (synapticOp_continuous h ((continuous_apply j).comp hτ)).comp
      (continuous_const.prodMk (continuous_const.sub continuous_id))
  have hsyn : Tendsto (fun μ : ℝ ↦ synapticOp w p (fun y ↦ τ y j) (x, t - μ))
      (𝓝[>] (0 : ℝ)) (𝓝 (synapticOp w p (fun y ↦ τ y j) (x, t))) :=
    (by simpa using hsyn_cont.tendsto 0 : Tendsto _ (𝓝 (0 : ℝ)) _).mono_left nhdsWithin_le_nhds
  exact hsyn.add (resetOp_tendsto_left (fun y ↦ τ y j) x t)

/-- The voltage mapping equals `1` on the firing set if and only if its left temporal limit at
every firing event `(x, τ_i(x))` equals `1`. -/
theorem voltageMapping_eq_one_on_firingSet_iff_leftLimit {w p : ℝ → ℝ} {η : ℝ}
    (h : CouplingHyp w p η) (I : ℝ) {m : ℕ} {τ : ℝ → Fin m → ℝ} (hτ : Continuous τ) :
    (∀ q ∈ firingSet τ, voltageMapping w p I τ q = 1) ↔
      ∀ (i : Fin m) (x : ℝ),
        Tendsto (fun μ : ℝ ↦ voltageMapping w p I τ (x, τ x i - μ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  constructor
  · intro h1 i x
    have hlim := voltageMapping_tendsto_left h I hτ x (τ x i)
    rwa [h1 (x, τ x i) ((mem_firingSet_iff τ (x, τ x i)).mpr ⟨i, rfl⟩)] at hlim
  · intro hlim ⟨x, t⟩ hq
    rcases (mem_firingSet_iff τ (x, t)).mp hq with ⟨i, hi⟩
    dsimp only at hi
    subst hi
    exact tendsto_nhds_unique (voltageMapping_tendsto_left h I hτ x (τ x i)) (hlim i x)

/-- Equivalent characterization of `IsMSpikeSolutionWithFiring` replacing pointwise firing-set
evaluation `v = 1` on `𝔽_τ` by the left-limit threshold condition `v(x, τ_i(x)^-) = 1`. -/
theorem isMSpikeSolution_eq_one_iff_leftLimit {w p : ℝ → ℝ} {η : ℝ}
    (h : CouplingHyp w p η) (I : ℝ) {m : ℕ} (τ : ℝ → Fin m → ℝ) (v : ℝ × ℝ → ℝ) :
    IsMSpikeSolutionWithFiring w p I τ v ↔
      Continuous τ ∧
      (∀ x : ℝ, StrictMono (τ x)) ∧
      (∀ q : ℝ × ℝ, v q = voltageMapping w p I τ q) ∧
      (∀ (i : Fin m) (x : ℝ),
        Tendsto (fun μ : ℝ ↦ v (x, τ x i - μ)) (𝓝[>] (0 : ℝ)) (𝓝 1)) ∧
      (∀ q ∉ firingSet τ, v q < 1) := by
  rw [isMSpikeSolutionWithFiring_iff]
  constructor
  · rintro ⟨hτ, hmono, hveq, h1, hlt⟩
    refine ⟨hτ, hmono, hveq, fun i x ↦ ?_, hlt⟩
    have h1' : ∀ q ∈ firingSet τ, voltageMapping w p I τ q = 1 :=
      fun q hq ↦ (hveq q).symm.trans (h1 q hq)
    exact ((voltageMapping_eq_one_on_firingSet_iff_leftLimit h I hτ).mp h1' i x).congr
      fun μ ↦ (hveq (x, τ x i - μ)).symm
  · rintro ⟨hτ, hmono, hveq, hlim, hlt⟩
    refine ⟨hτ, hmono, hveq, fun q hq ↦ ?_, hlt⟩
    have hlim' : ∀ (i : Fin m) (x : ℝ),
        Tendsto (fun μ : ℝ ↦ voltageMapping w p I τ (x, τ x i - μ)) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
      fun i x ↦ (hlim i x).congr fun μ ↦ hveq (x, τ x i - μ)
    exact (hveq q).trans ((voltageMapping_eq_one_on_firingSet_iff_leftLimit h I hτ).mpr hlim' q hq)

end Papers.arxiv_2009_07960
