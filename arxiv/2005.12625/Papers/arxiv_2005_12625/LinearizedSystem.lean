module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Kolar, Markus Schöberl, "Linearized
   Controllability Analysis of Semilinear Partial Differential Equations", arXiv:2005.12625
   (v1), https://arxiv.org/abs/2005.12625, DOI: https://doi.org/10.1016/j.ifacol.2021.06.093.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_12625.Defs

import PaperLib.Probability.SPDE.StochasticWave.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Time-Variant Linearized Control System and Linearized Controllability Map

Formalization of the time-variant linearized control system along a reference trajectory
$S_t(\bar{u})$ and its bounded linear solution/controllability operator $L_t(\bar{u})$ from
Section 4 of Bernd Kolar and Markus Schöberl, *Linearized Controllability Analysis of Semilinear
Partial Differential Equations* (`arXiv:2005.12625v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2005_12625.IsTimeVariantLinearMildSolution`: mild solutions on `[0, τ]` with
  zero initial state for `Δx'(t) = (A + A₁(t)) Δx(t) + B Δu(t)`, plus
  `eqOn_of_isTimeVariantLinearMildSolution`, `add`, `smul`, `norm_le`, and
  `exists_unique_isTimeVariantLinearMildSolution` via a Bielecki contraction.
* `Papers.arxiv_2005_12625.linearizedControllabilityMap`: bounded linear solution operator
  `L_t(\bar{u}) : L²(0, τ; U) →L[ℝ] X` along `t ↦ S_t(\bar{u})`, with
  `isTimeVariantLinearMildSolution_linearizedControllabilityMap`,
  `linearizedControllabilityMap_eq_integral`,
  `linearizedControllabilityMap_eq_of_isTimeVariantLinearMildSolution`,
  `norm_linearizedControllabilityMap_le`, and
  `linearizedControllabilityMap_zero_control_eq_linearReachMap`.

## Source correspondence

* `MTNS2020_sub.tex` (`arXiv:2005.12625v1`; compiled under `ifacconf.cls` shared `thm` counter):
  - Section 4 (`eq:Linearized-time-variant-system`, `eq:IntegralEq_LinearizedSys`) —
    `IsTimeVariantLinearMildSolution`, `exists_unique_isTimeVariantLinearMildSolution`,
    `linearizedControllabilityMap`, `linearizedControllabilityMap_eq_integral`,
    `norm_linearizedControllabilityMap_le`,
    `linearizedControllabilityMap_zero_control_eq_linearReachMap`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open PaperLib
open scoped NNReal Topology

namespace Papers.arxiv_2005_12625

/-! ### Time-variant linear mild solutions -/

section TimeVariantLinearDefs

variable {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U]
variable [NormedSpace ℝ U]

/-- A trajectory `z : ℝ → X` is a mild solution on `[0, τ]` with zero initial state for the
time-variant linear control system `Δx'(t) = (A + A₁(t)) Δx(t) + B Δu(t)` if `z` is continuous
on `[0, τ]` and satisfies `z(t) = ∫_0^t S(t - s)(A₁(s) z(s) + B Δu(s)) ds` for all `t ∈ [0, τ]`. -/
@[expose] def IsTimeVariantLinearMildSolution (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (A₁ : ℝ → (X →L[ℝ] X)) (τ : ℝ) (Δu : ℝ → U) (z : ℝ → X) : Prop :=
  ContinuousOn z (Icc 0 τ) ∧ ∀ t ∈ Icc 0 τ,
    z t = ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (A₁ s (z s) + B (Δu s))

/-- Equational unfolding of `IsTimeVariantLinearMildSolution`. -/
theorem isTimeVariantLinearMildSolution_def (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (A₁ : ℝ → (X →L[ℝ] X)) (τ : ℝ) (Δu : ℝ → U) (z : ℝ → X) :
    IsTimeVariantLinearMildSolution S B A₁ τ Δu z = (ContinuousOn z (Icc 0 τ) ∧ ∀ t ∈ Icc 0 τ,
      z t = ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (A₁ s (z s) + B (Δu s))) := rfl

variable {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X} {A₁ : ℝ → (X →L[ℝ] X)} {τ : ℝ}

/-- Logical characterization of `IsTimeVariantLinearMildSolution`. -/
@[simp, grind =]
theorem isTimeVariantLinearMildSolution_iff {Δu : ℝ → U} {z : ℝ → X} :
    IsTimeVariantLinearMildSolution S B A₁ τ Δu z ↔ ContinuousOn z (Icc 0 τ) ∧ ∀ t ∈ Icc 0 τ,
      z t = ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (A₁ s (z s) + B (Δu s)) := Iff.rfl

/-- Every time-variant linear mild solution is continuous on `[0, τ]`. -/
theorem IsTimeVariantLinearMildSolution.continuousOn {Δu : ℝ → U} {z : ℝ → X}
    (hz : IsTimeVariantLinearMildSolution S B A₁ τ Δu z) : ContinuousOn z (Icc 0 τ) := hz.1

/-- Duhamel integral equation satisfied by a time-variant linear mild solution on `[0, τ]`. -/
theorem IsTimeVariantLinearMildSolution.eq_integral {Δu : ℝ → U} {z : ℝ → X}
    (hz : IsTimeVariantLinearMildSolution S B A₁ τ Δu z) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    z t = ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (A₁ s (z s) + B (Δu s)) := hz.2 t ht

/-- Any time-variant linear mild solution on `[0, τ]` (`0 ≤ τ`) satisfies `z 0 = 0`. -/
theorem IsTimeVariantLinearMildSolution.apply_zero {Δu : ℝ → U} {z : ℝ → X}
    (hz : IsTimeVariantLinearMildSolution S B A₁ τ Δu z) (hτ : 0 ≤ τ) : z 0 = 0 := by
  simpa only [intervalIntegral.integral_same] using hz.eq_integral ⟨le_rfl, hτ⟩

/-- Congruence of `IsTimeVariantLinearMildSolution` on `(0, τ]` and `[0, τ]`. -/
theorem IsTimeVariantLinearMildSolution.congr {Δu₁ Δu₂ : ℝ → U} {z₁ z₂ : ℝ → X}
    (hz : IsTimeVariantLinearMildSolution S B A₁ τ Δu₁ z₁) (hu : EqOn Δu₁ Δu₂ (Ioc 0 τ))
    (hzeq : EqOn z₁ z₂ (Icc 0 τ)) : IsTimeVariantLinearMildSolution S B A₁ τ Δu₂ z₂ := by
  refine ⟨hz.continuousOn.congr fun _ ht ↦ (hzeq ht).symm, fun t ht ↦ ?_⟩
  rw [← hzeq ht, hz.eq_integral ht, intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_of_le ht.1]
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
    have hsτ : s ∈ Ioc 0 τ := ⟨hs.1, hs.2.trans ht.2⟩; rw [hu hsτ, hzeq (Ioc_subset_Icc_self hsτ)]

/-- Congruence of `IsTimeVariantLinearMildSolution` under a.e. agreement of controls on `(0, τ]`. -/
theorem IsTimeVariantLinearMildSolution.congr_ae {Δu₁ Δu₂ : ℝ → U} {z : ℝ → X}
    (hz : IsTimeVariantLinearMildSolution S B A₁ τ Δu₁ z)
    (hu : Δu₁ =ᵐ[volume.restrict (Ioc 0 τ)] Δu₂) :
    IsTimeVariantLinearMildSolution S B A₁ τ Δu₂ z := by
  refine ⟨hz.continuousOn, fun t ht ↦ ?_⟩
  rw [hz.eq_integral ht, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
  refine integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2)
    hu).mono fun s hs ↦ ?_)
  dsimp only; rw [hs]

end TimeVariantLinearDefs

/-! ### Bielecki contraction, existence, uniqueness, linearity, and Grönwall bound -/

section WellPosedness

variable {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup U] [NormedSpace ℝ U]

omit [CompleteSpace X] in
private lemma integrableOn_linearForcing (B : U →L[ℝ] X) {A₁ : ℝ → (X →L[ℝ] X)} {τ : ℝ}
    (hA : ContinuousOn A₁ (Icc 0 τ)) {z : ℝ → X} (hz : ContinuousOn z (Icc 0 τ))
    {Δu : ℝ → U} (hu : MemLp Δu 2 (volume.restrict (Ioc 0 τ))) :
    IntegrableOn (fun s ↦ A₁ s (z s) + B (Δu s)) (Ioc 0 τ) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioc 0 τ)) := ⟨by simp⟩
  exact ((hA.clm_apply hz).integrableOn_Icc.mono_set Ioc_subset_Icc_self).add
    (B.integrable_comp (hu.integrable one_le_two))

private lemma integral_exp_mul_le {β t : ℝ} (hβ : 0 < β) (ht : 0 ≤ t) :
    ∫ s in Ioc 0 t, Real.exp (β * s) ≤ Real.exp (β * t) / β := by
  rw [← intervalIntegral.integral_of_le ht, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ β * r) β s := by simpa using (hasDerivAt_id s).const_mul β
      convert h1.exp.div_const β using 1; field_simp)
    ((by fun_prop : Continuous fun s ↦ Real.exp (β * s)).intervalIntegrable 0 t)]
  have h0 : 0 ≤ Real.exp (β * 0) / β := div_nonneg (Real.exp_nonneg _) hβ.le
  linarith

private def clampIcc {τ : ℝ} (hτ : 0 ≤ τ) (s : ℝ) : Icc (0 : ℝ) τ :=
  ⟨max 0 (min s τ), le_max_left _ _, max_le hτ (min_le_right _ _)⟩

private lemma continuous_clampIcc {τ : ℝ} (hτ : 0 ≤ τ) : Continuous (clampIcc hτ) :=
  Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _

private lemma clampIcc_of_mem {τ : ℝ} (hτ : 0 ≤ τ) {s : ℝ} (hs : s ∈ Icc 0 τ) :
    clampIcc hτ s = ⟨s, hs⟩ := by ext; simp [clampIcc, min_eq_left hs.2, max_eq_right hs.1]

private def bieleckiLinearOp (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    {A₁ : ℝ → (X →L[ℝ] X)} {τ : ℝ} (hA : ContinuousOn A₁ (Icc 0 τ)) (hτ : 0 ≤ τ)
    (Δu : Lp U 2 (volume.restrict (Ioc 0 τ))) (β : ℝ) (y : C(Icc (0 : ℝ) τ, X)) :
    C(Icc (0 : ℝ) τ, X) :=
  ⟨fun t ↦ Real.exp (-β * t.1) • ∫ s in (0 : ℝ)..t.1,
      S.realOperator (t.1 - s) (A₁ s (Real.exp (β * s) • y (clampIcc hτ s)) + B (Δu s)),
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
      (SemilinearControl.continuousOn_duhamelIntegral S (integrableOn_linearForcing B hA
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
          (y.continuous.comp (continuous_clampIcc hτ))).continuousOn
        (Lp.memLp Δu)))).comp_continuous continuous_subtype_val fun t ↦ t.2⟩

private lemma bieleckiLinearOp_apply (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    {A₁ : ℝ → (X →L[ℝ] X)} {τ : ℝ} (hA : ContinuousOn A₁ (Icc 0 τ)) (hτ : 0 ≤ τ)
    (Δu : Lp U 2 (volume.restrict (Ioc 0 τ))) (β : ℝ) (y : C(Icc (0 : ℝ) τ, X))
    (t : Icc (0 : ℝ) τ) : bieleckiLinearOp S B hA hτ Δu β y t =
      Real.exp (-β * t.1) • ∫ s in (0 : ℝ)..t.1,
        S.realOperator (t.1 - s) (A₁ s (Real.exp (β * s) • y (clampIcc hτ s)) + B (Δu s)) := rfl

private lemma contractingWith_bieleckiLinearOp (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    {A₁ : ℝ → (X →L[ℝ] X)} {τ M C_A : ℝ} (hA : ContinuousOn A₁ (Icc 0 τ)) (hτ : 0 ≤ τ)
    (Δu : Lp U 2 (volume.restrict (Ioc 0 τ))) (hM1 : 1 ≤ M)
    (hM : ∀ s ∈ Icc 0 τ, ‖S.realOperator s‖ ≤ M) (hCA0 : 0 ≤ C_A)
    (hCA : ∀ s ∈ Icc 0 τ, ‖A₁ s‖ ≤ C_A) :
    ContractingWith (1 / 2 : ℝ≥0) (bieleckiLinearOp S B hA hτ Δu (2 * M * C_A + 1)) := by
  have hMpos : 0 < M := zero_lt_one.trans_le hM1; set β : ℝ := 2 * M * C_A + 1
  have hβpos : 0 < β := by positivity
  have hstate : ∀ y : C(Icc (0 : ℝ) τ, X),
      Continuous (fun s ↦ Real.exp (β * s) • y (clampIcc hτ s)) := fun y ↦
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (y.continuous.comp (continuous_clampIcc hτ))
  have hforcing : ∀ y : C(Icc (0 : ℝ) τ, X), IntegrableOn
      (fun s ↦ A₁ s (Real.exp (β * s) • y (clampIcc hτ s)) + B (Δu s)) (Ioc 0 τ) volume :=
    fun y ↦ integrableOn_linearForcing B hA (hstate y).continuousOn (Lp.memLp Δu)
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun ⟨t, ht⟩ ↦ ?_
  change ‖bieleckiLinearOp S B hA hτ Δu β y₁ ⟨t, ht⟩ -
      bieleckiLinearOp S B hA hτ Δu β y₂ ⟨t, ht⟩‖ ≤ (1 / 2 : ℝ) * ‖y₁ - y₂‖
  have hdiff_int : IntegrableOn
      (fun s ↦ A₁ s (Real.exp (β * s) • (y₁ (clampIcc hτ s) - y₂ (clampIcc hτ s))))
      (Ioc 0 τ) volume :=
    (hA.clm_apply ((hstate y₁).sub (hstate y₂)).continuousOn).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self |>.congr_fun (fun s _ ↦ by simp [smul_sub]) measurableSet_Ioc
  have hsub : bieleckiLinearOp S B hA hτ Δu β y₁ ⟨t, ht⟩ -
        bieleckiLinearOp S B hA hτ Δu β y₂ ⟨t, ht⟩ =
      Real.exp (-β * t) • ∫ s in Ioc 0 t, S.realOperator (t - s)
        (A₁ s (Real.exp (β * s) • (y₁ (clampIcc hτ s) - y₂ (clampIcc hτ s)))) := by
    rw [bieleckiLinearOp_apply, bieleckiLinearOp_apply, ← smul_sub,
      intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      ← integral_sub (SemilinearControl.integrableOn_semigroup_apply S (hforcing y₁) ht)
        (SemilinearControl.integrableOn_semigroup_apply S (hforcing y₂) ht)]
    exact congrArg _ (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
      rw [← map_sub, add_sub_add_right_eq_sub, ← map_sub, ← smul_sub])
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hexp_int : IntegrableOn (fun s ↦ Real.exp (β * s)) (Ioc 0 t) volume :=
    (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hnorm_int : ‖∫ s in Ioc 0 t, S.realOperator (t - s)
        (A₁ s (Real.exp (β * s) • (y₁ (clampIcc hτ s) - y₂ (clampIcc hτ s))))‖ ≤
      M * C_A * ‖y₁ - y₂‖ * ∫ s in Ioc 0 t, Real.exp (β * s) :=
    (norm_integral_le_integral_norm _).trans <|
      (setIntegral_mono_on (SemilinearControl.integrableOn_semigroup_apply S hdiff_int ht).norm
        (hexp_int.const_mul (M * C_A * ‖y₁ - y₂‖)) measurableSet_Ioc fun s hs ↦ by
          have hy_le : ‖Real.exp (β * s) • (y₁ (clampIcc hτ s) - y₂ (clampIcc hτ s))‖ ≤
              Real.exp (β * s) * ‖y₁ - y₂‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_left
              (ContinuousMap.norm_coe_le_norm (y₁ - y₂) (clampIcc hτ s)) (Real.exp_nonneg _)
          calc _ ≤ ‖S.realOperator (t - s)‖ * _ := (S.realOperator (t - s)).le_opNorm _
            _ ≤ M * (‖A₁ s‖ * _) := mul_le_mul
                (hM (t - s) ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, ht.2]⟩)
                ((A₁ s).le_opNorm _) (norm_nonneg _) hMpos.le
            _ ≤ M * (C_A * (Real.exp (β * s) * ‖y₁ - y₂‖)) := mul_le_mul_of_nonneg_left
                (mul_le_mul (hCA s ⟨hs.1.le, hs.2.trans ht.2⟩) hy_le (norm_nonneg _) hCA0) hMpos.le
            _ = (M * C_A * ‖y₁ - y₂‖) * Real.exp (β * s) := by ring).trans_eq
        (integral_const_mul _ _)
  have hfactor : M * C_A / β ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hβpos zero_lt_two]; dsimp [β]; linarith [mul_nonneg hMpos.le hCA0]
  calc _ ≤ Real.exp (-β * t) * (M * C_A * ‖y₁ - y₂‖ * ∫ s in Ioc 0 t, Real.exp (β * s)) :=
        mul_le_mul_of_nonneg_left hnorm_int (Real.exp_nonneg _)
    _ ≤ Real.exp (-β * t) * (M * C_A * ‖y₁ - y₂‖ * (Real.exp (β * t) / β)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (integral_exp_mul_le hβpos ht.1)
          (by positivity)) (Real.exp_nonneg _)
    _ = (Real.exp (-β * t) * Real.exp (β * t)) * (M * C_A / β) * ‖y₁ - y₂‖ := by ring
    _ ≤ (1 / 2 : ℝ) * ‖y₁ - y₂‖ := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
        exact mul_le_mul_of_nonneg_right hfactor (norm_nonneg _)

/-- Existence and uniqueness of mild solutions on `[0, τ]` for the time-variant linear control
system `Δx'(t) = (A + A₁(t)) Δx(t) + B Δu(t)` with continuous `A₁ : [0, τ] → (X →L[ℝ] X)` and
`Δu ∈ L²(0, τ; U)`, proved via an exponentially weighted Bielecki contraction on
`C(Icc 0 τ, X)`. -/
theorem exists_unique_isTimeVariantLinearMildSolution (S : StronglyContinuousSemigroup X)
    (B : U →L[ℝ] X) {A₁ : ℝ → (X →L[ℝ] X)} {τ : ℝ} (hA : ContinuousOn A₁ (Icc 0 τ))
    (hτ : 0 ≤ τ) (Δu : Lp U 2 (volume.restrict (Ioc 0 τ))) :
    ∃ z : ℝ → X, IsTimeVariantLinearMildSolution S B A₁ τ Δu z ∧
      ∀ w : ℝ → X, IsTimeVariantLinearMildSolution S B A₁ τ Δu w → EqOn w z (Icc 0 τ) := by
  obtain ⟨M, hM1, hM⟩ := SemilinearControl.exists_norm_realOperator_le_on_Icc S τ
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hA.norm
  set C_A : ℝ := max C₀ 0; set β : ℝ := 2 * M * C_A + 1
  have hcontr := contractingWith_bieleckiLinearOp S B hA hτ Δu hM1 hM (le_max_right _ _)
    fun s hs ↦ (by simpa using hC₀ s hs : ‖A₁ s‖ ≤ C₀).trans (le_max_left _ _)
  obtain ⟨yStar, hyStar_fp, _, _⟩ := hcontr.exists_fixedPoint 0 (edist_ne_top 0 _)
  let toState : C(Icc (0 : ℝ) τ, X) → ℝ → X := fun y s ↦ Real.exp (β * s) • y (clampIcc hτ s)
  refine ⟨toState yStar, ⟨((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (yStar.continuous.comp (continuous_clampIcc hτ))).continuousOn, fun t ht ↦ ?_⟩, fun w hw ↦ ?_⟩
  · have hfp_t := congrArg (fun z : C(Icc (0 : ℝ) τ, X) ↦ z ⟨t, ht⟩) hyStar_fp.symm
    dsimp only [toState]
    rw [clampIcc_of_mem hτ ht, hfp_t, bieleckiLinearOp_apply, smul_smul, ← Real.exp_add, neg_mul,
      add_neg_cancel, Real.exp_zero, one_smul]
  · let yw : C(Icc (0 : ℝ) τ, X) := ⟨fun t ↦ Real.exp (-β * t.1) • w t.1,
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
        hw.continuousOn).comp_continuous continuous_subtype_val fun t ↦ t.2⟩
    have hyw_eval : ∀ s (hs : s ∈ Icc 0 τ), Real.exp (β * s) • yw (clampIcc hτ s) = w s :=
      fun s hs ↦ by
        rw [clampIcc_of_mem hτ hs]; change Real.exp (β * s) • (Real.exp (-β * s) • w s) = w s
        rw [smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_smul]
    have hyw_fp : Function.IsFixedPt (bieleckiLinearOp S B hA hτ Δu β) yw := by
      ext ⟨t, ht⟩; rw [bieleckiLinearOp_apply]
      change Real.exp (-β * t) • _ = Real.exp (-β * t) • w t
      rw [hw.eq_integral ht, intervalIntegral.integral_of_le ht.1,
        intervalIntegral.integral_of_le ht.1]
      exact congrArg _ (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        rw [hyw_eval s ⟨hs.1.le, hs.2.trans ht.2⟩])
    have hyweq := (hcontr.eq_or_edist_eq_top_of_fixedPoints hyw_fp hyStar_fp).resolve_right
      (edist_ne_top _ _)
    intro t ht; dsimp only [toState]
    rw [← hyw_eval t ht, clampIcc_of_mem hτ ht,
      congrArg (fun z : C(Icc (0 : ℝ) τ, X) ↦ z ⟨t, ht⟩) hyweq]

/-- Uniqueness on `[0, τ]` of mild solutions of the time-variant linear control system. -/
theorem IsTimeVariantLinearMildSolution.eqOn_of_isTimeVariantLinearMildSolution
    {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X} {A₁ : ℝ → (X →L[ℝ] X)} {τ : ℝ}
    (hA : ContinuousOn A₁ (Icc 0 τ)) (hτ : 0 ≤ τ)
    {Δu : Lp U 2 (volume.restrict (Ioc 0 τ))} {z₁ z₂ : ℝ → X}
    (hz₁ : IsTimeVariantLinearMildSolution S B A₁ τ Δu z₁)
    (hz₂ : IsTimeVariantLinearMildSolution S B A₁ τ Δu z₂) : EqOn z₁ z₂ (Icc 0 τ) :=
  let ⟨_, _, huniq⟩ := exists_unique_isTimeVariantLinearMildSolution S B hA hτ Δu
  (huniq z₁ hz₁).trans (huniq z₂ hz₂).symm

/-- Additivity of time-variant linear mild solutions with respect to the control input. -/
theorem IsTimeVariantLinearMildSolution.add {S : StronglyContinuousSemigroup X}
    {B : U →L[ℝ] X} {A₁ : ℝ → (X →L[ℝ] X)} {τ : ℝ} (hA : ContinuousOn A₁ (Icc 0 τ))
    {Δu₁ Δu₂ : Lp U 2 (volume.restrict (Ioc 0 τ))} {z₁ z₂ : ℝ → X}
    (hz₁ : IsTimeVariantLinearMildSolution S B A₁ τ Δu₁ z₁)
    (hz₂ : IsTimeVariantLinearMildSolution S B A₁ τ Δu₂ z₂) :
    IsTimeVariantLinearMildSolution S B A₁ τ
      ((Δu₁ + Δu₂ : Lp U 2 (volume.restrict (Ioc 0 τ))) : ℝ → U) (z₁ + z₂) := by
  refine IsTimeVariantLinearMildSolution.congr_ae ⟨hz₁.continuousOn.add hz₂.continuousOn,
    fun t ht ↦ ?_⟩ (Lp.coeFn_add Δu₁ Δu₂).symm
  rw [Pi.add_apply, hz₁.eq_integral ht, hz₂.eq_integral ht, intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
    ← integral_add (SemilinearControl.integrableOn_semigroup_apply S
      (integrableOn_linearForcing B hA hz₁.continuousOn (Lp.memLp Δu₁)) ht)
      (SemilinearControl.integrableOn_semigroup_apply S
        (integrableOn_linearForcing B hA hz₂.continuousOn (Lp.memLp Δu₂)) ht)]
  exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
    simp only [Pi.add_apply, map_add]; abel

omit [CompleteSpace X] in
/-- Scalar homogeneity of time-variant linear mild solutions with respect to the control input. -/
theorem IsTimeVariantLinearMildSolution.smul {S : StronglyContinuousSemigroup X}
    {B : U →L[ℝ] X} {A₁ : ℝ → (X →L[ℝ] X)} {τ : ℝ} (r : ℝ)
    {Δu : Lp U 2 (volume.restrict (Ioc 0 τ))} {z : ℝ → X}
    (hz : IsTimeVariantLinearMildSolution S B A₁ τ Δu z) :
    IsTimeVariantLinearMildSolution S B A₁ τ
      ((r • Δu : Lp U 2 (volume.restrict (Ioc 0 τ))) : ℝ → U) (r • z) := by
  refine IsTimeVariantLinearMildSolution.congr_ae ⟨continuousOn_const.smul hz.continuousOn,
    fun t ht ↦ ?_⟩ (Lp.coeFn_smul r Δu).symm
  rw [Pi.smul_apply, hz.eq_integral ht, intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_of_le ht.1, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
    simp only [Pi.smul_apply]; rw [← map_smul, smul_add, map_smul, map_smul]

omit [CompleteSpace X] [NormedSpace ℝ U] in
private lemma setIntegral_norm_le_sqrt_mul_norm {τ : ℝ} (hτ : 0 ≤ τ)
    (u : Lp U 2 (volume.restrict (Ioc 0 τ))) : ∫ s in Ioc 0 τ, ‖u s‖ ≤ Real.sqrt τ * ‖u‖ := by
  have : IsFiniteMeasure (volume.restrict (Ioc 0 τ)) := ⟨by simp⟩
  have hu1 := (Lp.memLp u).integrable one_le_two
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg τ) (norm_nonneg u))).mp ?_
  rw [ofReal_integral_norm_eq_lintegral_eNorm hu1,
    ← eLpNorm_one_eq_lintegral_eNorm hu1.aestronglyMeasurable]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos one_le_two zero_lt_one).trans ?_
  rw [Lp.norm_def, ENNReal.ofReal_mul (Real.sqrt_nonneg τ),
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u), Measure.restrict_apply_univ,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_one, ENNReal.toReal_ofNat, one_div_one]
  norm_num; rw [Real.sqrt_eq_rpow τ, ENNReal.ofReal_rpow_of_nonneg hτ (by norm_num), mul_comm]

/-- Grönwall operator-norm bound for time-variant linear mild solutions on `[0, τ]`. -/
theorem IsTimeVariantLinearMildSolution.norm_le {S : StronglyContinuousSemigroup X}
    {B : U →L[ℝ] X} {A₁ : ℝ → (X →L[ℝ] X)} {τ M c₁ : ℝ}
    (hA : ContinuousOn A₁ (Icc 0 τ)) (hτ : 0 ≤ τ)
    (hM : ∀ s ∈ Icc 0 τ, ‖S.realOperator s‖ ≤ M) (hc₁ : 0 ≤ c₁)
    (hAc₁ : ∀ s ∈ Icc 0 τ, ‖A₁ s‖ ≤ c₁)
    {Δu : Lp U 2 (volume.restrict (Ioc 0 τ))} {z : ℝ → X}
    (hz : IsTimeVariantLinearMildSolution S B A₁ τ Δu z) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    ‖z t‖ ≤ (M * ‖B‖ * Real.sqrt τ * Real.exp (M * c₁ * t)) * ‖Δu‖ := by
  have : IsFiniteMeasure (volume.restrict (Ioc 0 τ)) := ⟨by simp⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hτ⟩)
  have hu1 := (Lp.memLp Δu).integrable one_le_two
  have hforcing := integrableOn_linearForcing B hA hz.continuousOn (Lp.memLp Δu)
  have hgron : ∀ r ∈ Icc 0 τ,
      ‖z r‖ ≤ (M * ‖B‖ * Real.sqrt τ * ‖Δu‖) + (M * c₁) * ∫ s in (0 : ℝ)..r, ‖z s‖ := by
    intro r hr
    rw [hz.eq_integral hr, intervalIntegral.integral_of_le hr.1,
      intervalIntegral.integral_of_le hr.1]
    have hzr_int : IntegrableOn (fun s ↦ ‖z s‖) (Ioc 0 r) volume :=
      (hz.continuousOn.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono_set
        (Ioc_subset_Ioc_right hr.2)
    have hur_int : IntegrableOn (fun s ↦ ‖Δu s‖) (Ioc 0 r) volume :=
      hu1.norm.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right hr.2) le_rfl)
    calc ‖∫ s in Ioc 0 r, S.realOperator (r - s) (A₁ s (z s) + B (Δu s))‖
        ≤ ∫ s in Ioc 0 r, ‖S.realOperator (r - s) (A₁ s (z s) + B (Δu s))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioc 0 r, (M * ‖B‖ * ‖Δu s‖ + (M * c₁) * ‖z s‖) :=
          setIntegral_mono_on (SemilinearControl.integrableOn_semigroup_apply S hforcing hr).norm
            ((hur_int.const_mul (M * ‖B‖)).add (hzr_int.const_mul (M * c₁)))
            measurableSet_Ioc fun s hs ↦ by
              calc _ ≤ ‖S.realOperator (r - s)‖ * ‖A₁ s (z s) + B (Δu s)‖ :=
                    (S.realOperator (r - s)).le_opNorm _
                _ ≤ M * (‖A₁ s (z s)‖ + ‖B (Δu s)‖) := mul_le_mul
                    (hM (r - s) ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, hr.2]⟩)
                    (norm_add_le _ _) (norm_nonneg _) hM0
                _ ≤ M * (c₁ * ‖z s‖ + ‖B‖ * ‖Δu s‖) := mul_le_mul_of_nonneg_left
                    (add_le_add (((A₁ s).le_opNorm _).trans
                      (mul_le_mul_of_nonneg_right (hAc₁ s ⟨hs.1.le, hs.2.trans hr.2⟩)
                        (norm_nonneg _))) (B.le_opNorm _)) hM0
                _ = M * ‖B‖ * ‖Δu s‖ + (M * c₁) * ‖z s‖ := by ring
      _ = (M * ‖B‖) * (∫ s in Ioc 0 r, ‖Δu s‖) + (M * c₁) * ∫ s in Ioc 0 r, ‖z s‖ := by
          rw [integral_add (hur_int.const_mul _) (hzr_int.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ (M * ‖B‖) * (∫ s in Ioc 0 τ, ‖Δu s‖) + (M * c₁) * ∫ s in Ioc 0 r, ‖z s‖ := by
          have := setIntegral_mono_set hu1.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
            (Ioc_subset_Ioc_right hr.2).eventuallySubset; gcongr
      _ ≤ (M * ‖B‖) * (Real.sqrt τ * ‖Δu‖) + (M * c₁) * ∫ s in Ioc 0 r, ‖z s‖ := by
          have := setIntegral_norm_le_sqrt_mul_norm hτ Δu; gcongr
      _ = (M * ‖B‖ * Real.sqrt τ * ‖Δu‖) + (M * c₁) * ∫ s in Ioc 0 r, ‖z s‖ := by ring
  exact (ProbabilityTheory.le_mul_exp_of_continuousOn_integral_gronwall
    hz.continuousOn.norm (mul_nonneg hM0 hc₁) hgron t ht).trans_eq (by ring)

end WellPosedness

/-! ### Bounded linear controllability map of the time-variant linearized system -/

section LinearizedControllabilityMap

variable {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup U] [NormedSpace ℝ U]

private def timeVariantLinearSolutionOp (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (A₁ : ℝ → (X →L[ℝ] X)) (τ t : ℝ) : Lp U 2 (volume.restrict (Ioc 0 τ)) →L[ℝ] X := by
  classical
  exact if h : 0 ≤ τ ∧ ContinuousOn A₁ (Icc 0 τ) ∧ t ∈ Icc 0 τ then
    let M : ℝ := (SemilinearControl.exists_norm_realOperator_le_on_Icc S τ).choose
    let c₁ : ℝ := max (isCompact_Icc.exists_bound_of_continuousOn h.2.1.norm).choose 0
    let sol (Δu : Lp U 2 (volume.restrict (Ioc 0 τ))) :=
      exists_unique_isTimeVariantLinearMildSolution S B h.2.1 h.1 Δu
    LinearMap.mkContinuous
      { toFun := fun Δu ↦ (sol Δu).choose t
        map_add' := fun Δu₁ Δu₂ ↦
          ((sol (Δu₁ + Δu₂)).choose_spec.1.eqOn_of_isTimeVariantLinearMildSolution h.2.1 h.1
            ((sol Δu₁).choose_spec.1.add h.2.1 (sol Δu₂).choose_spec.1)) h.2.2
        map_smul' := fun r Δu ↦
          ((sol (r • Δu)).choose_spec.1.eqOn_of_isTimeVariantLinearMildSolution h.2.1 h.1
            ((sol Δu).choose_spec.1.smul r)) h.2.2 }
      (M * ‖B‖ * Real.sqrt τ * Real.exp (M * c₁ * t))
      (fun Δu ↦ (sol Δu).choose_spec.1.norm_le h.2.1 h.1
        (SemilinearControl.exists_norm_realOperator_le_on_Icc S τ).choose_spec.2
        (le_max_right _ _)
        (fun s hs ↦ (by simpa using (isCompact_Icc.exists_bound_of_continuousOn
          h.2.1.norm).choose_spec s hs : ‖A₁ s‖ ≤ _).trans (le_max_left _ _)) h.2.2)
  else 0

private lemma isTimeVariantLinearMildSolution_timeVariantLinearSolutionOp
    (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X) {A₁ : ℝ → (X →L[ℝ] X)} {τ : ℝ}
    (hA : ContinuousOn A₁ (Icc 0 τ)) (hτ : 0 ≤ τ) (Δu : Lp U 2 (volume.restrict (Ioc 0 τ))) :
    IsTimeVariantLinearMildSolution S B A₁ τ Δu
      (fun t ↦ timeVariantLinearSolutionOp S B A₁ τ t Δu) := by
  refine (exists_unique_isTimeVariantLinearMildSolution S B hA hτ
    Δu).choose_spec.1.congr (eqOn_refl _ _) fun t ht ↦ ?_
  classical
  simp [timeVariantLinearSolutionOp, hτ, hA, ht]

/-- The bounded linear controllability/solution operator `L_t(\bar{u}) : L²(0, τ; U) →L[ℝ] X`
of the time-variant linearized system `Δx'(t) = (A + Df(S_t(\bar{u}))) Δx(t) + B Δu(t)`,
`Δx(0) = 0`, along the reference trajectory `t ↦ controllabilityMap S B f τ t u_bar`. -/
def linearizedControllabilityMap (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)
    (f : X → X) (τ : ℝ) (u_bar : Lp U 2 (volume.restrict (Ioc 0 τ))) (t : ℝ) :
    Lp U 2 (volume.restrict (Ioc 0 τ)) →L[ℝ] X :=
  timeVariantLinearSolutionOp S B (fun s ↦ fderiv ℝ f (controllabilityMap S B f τ s u_bar)) τ t

/-- For any `Δu ∈ L²(0, τ; U)`, `t ↦ linearizedControllabilityMap S B f τ u_bar t Δu` is a mild
solution on `[0, τ]` of the time-variant linearized system along `S_t(\bar{u})`. -/
theorem isTimeVariantLinearMildSolution_linearizedControllabilityMap
    {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X} {f : X → X} {τ : ℝ}
    {U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))} (hτ : 0 ≤ τ)
    (hf : IsContFrechetDifferentiable f) (hU : HasUniqueCtrlMildSolutionsOn S B f τ U_set)
    {u_bar : Lp U 2 (volume.restrict (Ioc 0 τ))} (hu_bar : u_bar ∈ U_set)
    (Δu : Lp U 2 (volume.restrict (Ioc 0 τ))) :
    IsTimeVariantLinearMildSolution S B
      (fun s ↦ fderiv ℝ f (controllabilityMap S B f τ s u_bar)) τ Δu
      (fun t ↦ linearizedControllabilityMap S B f τ u_bar t Δu) :=
  isTimeVariantLinearMildSolution_timeVariantLinearSolutionOp S B
    (hf.2.comp_continuousOn (continuousOn_controllabilityMap_time hU hu_bar)) hτ Δu

/-- Duhamel integral equation satisfied by `linearizedControllabilityMap S B f τ u_bar t Δu`
for `t ∈ [0, τ]`. -/
theorem linearizedControllabilityMap_eq_integral
    {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X} {f : X → X} {τ : ℝ}
    {U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))} (hτ : 0 ≤ τ)
    (hf : IsContFrechetDifferentiable f) (hU : HasUniqueCtrlMildSolutionsOn S B f τ U_set)
    {u_bar : Lp U 2 (volume.restrict (Ioc 0 τ))} (hu_bar : u_bar ∈ U_set)
    (Δu : Lp U 2 (volume.restrict (Ioc 0 τ))) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    linearizedControllabilityMap S B f τ u_bar t Δu =
      ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (fderiv ℝ f (controllabilityMap S B f τ s u_bar)
        (linearizedControllabilityMap S B f τ u_bar s Δu) + B (Δu s)) :=
  (isTimeVariantLinearMildSolution_linearizedControllabilityMap hτ hf hU hu_bar Δu).eq_integral ht

/-- Uniqueness characterization: any mild solution `z` on `[0, τ]` of the time-variant linearized
system along `S_t(\bar{u})` agrees with `linearizedControllabilityMap S B f τ u_bar t Δu` for
all `t ∈ [0, τ]`. -/
theorem linearizedControllabilityMap_eq_of_isTimeVariantLinearMildSolution
    {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X} {f : X → X} {τ : ℝ}
    {U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))} (hτ : 0 ≤ τ)
    (hf : IsContFrechetDifferentiable f) (hU : HasUniqueCtrlMildSolutionsOn S B f τ U_set)
    {u_bar : Lp U 2 (volume.restrict (Ioc 0 τ))} (hu_bar : u_bar ∈ U_set)
    {Δu : Lp U 2 (volume.restrict (Ioc 0 τ))} {z : ℝ → X}
    (hz : IsTimeVariantLinearMildSolution S B
      (fun s ↦ fderiv ℝ f (controllabilityMap S B f τ s u_bar)) τ Δu z)
    {t : ℝ} (ht : t ∈ Icc 0 τ) : linearizedControllabilityMap S B f τ u_bar t Δu = z t :=
  (isTimeVariantLinearMildSolution_linearizedControllabilityMap hτ hf hU hu_bar
    Δu).eqOn_of_isTimeVariantLinearMildSolution
      (hf.2.comp_continuousOn (continuousOn_controllabilityMap_time hU hu_bar)) hτ hz ht

/-- Operator-norm bound `‖L_t(\bar{u})‖ ≤ M * ‖B‖ * √τ * exp(M * c₁ * t)` for `t ∈ [0, τ]`. -/
theorem norm_linearizedControllabilityMap_le
    {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X} {f : X → X} {τ M c₁ : ℝ}
    {U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))} (hτ : 0 ≤ τ)
    (hf : IsContFrechetDifferentiable f) (hU : HasUniqueCtrlMildSolutionsOn S B f τ U_set)
    {u_bar : Lp U 2 (volume.restrict (Ioc 0 τ))} (hu_bar : u_bar ∈ U_set)
    (hM : ∀ s ∈ Icc 0 τ, ‖S.realOperator s‖ ≤ M) (hc₁ : 0 ≤ c₁)
    (hAc₁ : ∀ s ∈ Icc 0 τ, ‖fderiv ℝ f (controllabilityMap S B f τ s u_bar)‖ ≤ c₁)
    {t : ℝ} (ht : t ∈ Icc 0 τ) :
    ‖linearizedControllabilityMap S B f τ u_bar t‖ ≤
      M * ‖B‖ * Real.sqrt τ * Real.exp (M * c₁ * t) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hτ⟩)
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Δu ↦
    (isTimeVariantLinearMildSolution_linearizedControllabilityMap hτ hf hU hu_bar Δu).norm_le
      (hf.2.comp_continuousOn (continuousOn_controllabilityMap_time hU hu_bar))
      hτ hM hc₁ hAc₁ ht

end LinearizedControllabilityMap

/-- When `f 0 = 0` and `fderiv ℝ f 0 = 0`, the time-variant linearized controllability map at
`\bar{u} = 0` and `t = τ` coincides with the time-invariant linear reachability map
`SemilinearControl.linearReachMap S B (ContinuousLinearMap.id ℝ X) τ`. -/
theorem linearizedControllabilityMap_zero_control_eq_linearReachMap
    {X U : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {S : StronglyContinuousSemigroup X} {B : U →L[ℝ] X} {f : X → X} {τ : ℝ}
    {U_set : Set (Lp U 2 (volume.restrict (Ioc 0 τ)))} (hτ : 0 ≤ τ)
    (hU : HasUniqueCtrlMildSolutionsOn S B f τ U_set) (hf0 : f 0 = 0) (hdf0 : fderiv ℝ f 0 = 0) :
    linearizedControllabilityMap S B f τ 0 τ =
      SemilinearControl.linearReachMap S B (ContinuousLinearMap.id ℝ X) τ := by
  let A₁ : ℝ → (X →L[ℝ] X) := fun s ↦
    fderiv ℝ f (controllabilityMap S B f τ s (0 : Lp U 2 (volume.restrict (Ioc 0 τ))))
  have hA0 : ∀ s ∈ Icc 0 τ, A₁ s = 0 := fun s hs ↦ by
    dsimp only [A₁]; rw [controllabilityMap_zero_input hU hf0 hs, hdf0]
  have hA_cont : ContinuousOn A₁ (Icc 0 τ) := continuousOn_const.congr fun s hs ↦ hA0 s hs
  ext Δu; have heq := (isTimeVariantLinearMildSolution_timeVariantLinearSolutionOp S B hA_cont hτ
    Δu).eqOn_of_isTimeVariantLinearMildSolution hA_cont hτ
      ⟨SemilinearControl.continuousOn_linearMildSolution S B 0 (Lp.memLp Δu), fun t ht ↦ by
        rw [SemilinearControl.linearMildSolution_apply, map_zero, zero_add,
          intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
        exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
          rw [hA0 s ⟨hs.1.le, hs.2.trans ht.2⟩, zero_apply, zero_add]⟩ ⟨hτ, le_rfl⟩
  dsimp only at heq; change timeVariantLinearSolutionOp S B A₁ τ τ Δu = _
  rw [heq, SemilinearControl.linearMildSolution_apply, map_zero, zero_add,
    linearReachMap_id_apply S B hτ Δu]

end Papers.arxiv_2005_12625
