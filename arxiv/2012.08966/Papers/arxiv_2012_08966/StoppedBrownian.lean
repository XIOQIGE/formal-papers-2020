module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Tania Roa, Soledad Torres, and Ciprian Tudor, "Limit
distribution of the least square estimator with observations sampled at random
times driven by standard Brownian motion", arXiv:2012.08966v1 (2020-12-16),
https://arxiv.org/abs/2012.08966v1. Original paper copyright (c) 2020 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Probability.Distributions.GaussianMixture.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.BrownianMotion.Basic

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import TauCeti.Probability.BrownianMotion.Filtered
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Stopped Brownian Increment Conditioning and Limit Distribution Transfer

This module develops general conditioning, moment, and convergence-in-distribution infrastructure
for linear combinations of Brownian increments evaluated at independent random times
$\tau = (\tau_0, \dots, \tau_m)$:

1. **Clean continuous-path `C(ℝ≥0, ℝ)` bridge**: `exists_clean_brownian_continuousMap` and
   `indepFun_continuousMap_of_ae_eq` turn any `IsBrownianReal W P` into a Borel-measurable
   continuous-path representative `γW : Ω → C(ℝ≥0, ℝ)` starting identically at `0`, agreeing with
   `W` simultaneously at all times almost surely, and preserving independence from any `τ`.
2. **Stopped increment sums and brackets**: `stoppedIncSum` and `stoppedIncBracket` with
   definitional/evaluation API, nonnegativity on monotone grids, measurability, and the
   deterministic-grid Gaussian law `hasLaw_det_stoppedIncSum`.
3. **Exact Fubini conditioning**: conditional characteristic function (`charFun_stoppedIncSum`),
   Gaussian scale-mixture law (`map_stoppedIncSum_eq_gaussianScaleMixture`), $L^2$ and even
   higher moments (`memLp_two_stoppedIncSum`, `integral_stoppedIncSum_eq_zero`,
   `integral_sq_stoppedIncSum_eq`, `memLp_pow_two_mul_stoppedIncSum`,
   `integral_pow_two_mul_stoppedIncSum_eq`), and conditional independence/Brownian preservation on
   `τ`-measurable events (`indepFun_cond_of_comap_le`, `isBrownianReal_cond_of_indepFun`).
4. **Asymptotic CLT and Slutsky transfer**: Lévy characteristic-function CLT from convergence in
   measure (`tendstoInDistribution_stoppedIncSum_of_tendstoInMeasure`) or $L^2$ convergence
   (`tendstoInDistribution_stoppedIncSum_of_tendsto_L2`) of the bracket, plus almost-sure
   denominator Slutsky transfer (`tendstoInDistribution_div_of_ae_tendsto`).

## Main declarations

* `Papers.«arxiv-2012.08966».exists_clean_brownian_continuousMap`,
  `Papers.«arxiv-2012.08966».indepFun_continuousMap_of_ae_eq`.
* `Papers.«arxiv-2012.08966».stoppedIncSum`, `stoppedIncSum_def`, `stoppedIncSum_apply`,
  `stoppedIncBracket`, `stoppedIncBracket_def`, `stoppedIncBracket_apply`,
  `stoppedIncBracket_nonneg`, `measurable_stoppedIncBracket`, `aemeasurable_stoppedIncBracket`,
  `aemeasurable_stoppedIncSum`, `hasLaw_det_stoppedIncSum`.
* `Papers.«arxiv-2012.08966».charFun_stoppedIncSum`,
  `map_stoppedIncSum_eq_gaussianScaleMixture`, `memLp_two_stoppedIncSum`,
  `integral_stoppedIncSum_eq_zero`, `integral_sq_stoppedIncSum_eq`,
  `memLp_pow_two_mul_stoppedIncSum`, `integral_pow_two_mul_stoppedIncSum_eq`,
  `indepFun_cond_of_comap_le`, `isBrownianReal_cond_of_indepFun`.
* `Papers.«arxiv-2012.08966».tendstoInDistribution_stoppedIncSum_of_tendsto_abs_sub_ge`,
  `tendstoInDistribution_stoppedIncSum_of_tendstoInMeasure`,
  `tendstoInDistribution_stoppedIncSum_of_tendsto_L2`,
  `tendstoInDistribution_div_of_ae_tendsto`.

## Source correspondence

Corresponds to the Brownian conditioning, moment, restriction, and CLT steps of
`RandomTimes-ARXIV.tex` (`arXiv:2012.08966`, 2020-12-16):
* `\label{sec22}`: conditional restriction to `τ`-measurable high-probability events
  (`indepFun_cond_of_comap_le`, `isBrownianReal_cond_of_indepFun`).
* `\label{ll1}`: conditional mean zero and second-moment bracket identity
  (`integral_stoppedIncSum_eq_zero`, `integral_sq_stoppedIncSum_eq`).
* Section 4 (`L^p` moment reduction): `map_stoppedIncSum_eq_gaussianScaleMixture`,
  `memLp_pow_two_mul_stoppedIncSum`, `integral_pow_two_mul_stoppedIncSum_eq`.
* `\label{normalidad}`, `\label{lim-js-bm}`, `\label{an_dn}`:
  `charFun_stoppedIncSum`, `tendstoInDistribution_stoppedIncSum_of_tendstoInMeasure`,
  `tendstoInDistribution_stoppedIncSum_of_tendsto_L2`, `tendstoInDistribution_div_of_ae_tendsto`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Nat NNReal Topology

namespace Papers.arxiv_2012_08966

/-! ### 1. Clean Continuous-Path `C(ℝ≥0, ℝ)` Bridge -/

section CleanBrownianPath

/-- If a `C(ℝ≥0, ℝ)`-valued map `γW` agrees with a process `W` at all times `t` almost surely,
then any random variable independent of `fun ω t ↦ W t ω` is also independent of `γW`. -/
theorem indepFun_continuousMap_of_ae_eq {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} {τ : Ω → β} {W : ℝ≥0 → Ω → ℝ} {γW : Ω → C(ℝ≥0, ℝ)}
    (hae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, W t ω = γW ω t)
    (hind : IndepFun τ (fun ω t ↦ W t ω) P) :
    IndepFun τ γW P := by
  have hfun_ae : (fun ω t ↦ W t ω) =ᵐ[P] (fun ω t ↦ γW ω t) :=
    hae.mono fun _ hω ↦ funext hω
  have hind' : IndepFun τ (fun ω t ↦ γW ω t) P :=
    hind.congr EventuallyEq.rfl hfun_ae
  have hcomap : MeasurableSpace.comap γW ContinuousMap.measurableSpace ≤
      MeasurableSpace.comap (fun ω t ↦ γW ω t) MeasurableSpace.pi := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
    refine iSup_le fun t ↦ ?_
    have hfun : ((fun b : C(ℝ≥0, ℝ) ↦ b t) ∘ γW) =
        (fun g : ℝ≥0 → ℝ ↦ g t) ∘ (fun ω s ↦ γW ω s) := rfl
    rw [MeasurableSpace.comap_comp, hfun, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (measurable_pi_apply (X := fun _ : ℝ≥0 ↦ ℝ) t).comap_le
  exact (IndepFun_iff_Indep _ _ _).mpr
    (indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ _).mp hind') hcomap)

/-- Every `IsBrownianReal W P` admits a Borel-measurable continuous-path representative
`γW : Ω → C(ℝ≥0, ℝ)` vanishing identically at `0`, agreeing with `W` at all times `t` almost
surely, and preserving independence from any random variable `τ`. -/
theorem exists_clean_brownian_continuousMap {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsBrownianReal W P) :
    ∃ γW : Ω → C(ℝ≥0, ℝ), Measurable γW ∧ (∀ ω, γW ω 0 = 0) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, W t ω = γW ω t) ∧
      ∀ {β : Type*} [MeasurableSpace β] {τ : Ω → β},
        IndepFun τ (fun ω t ↦ W t ω) P → IndepFun τ γW P := by
  classical
  let N₀ : Set Ω := toMeasurable P {ω | ¬ Continuous (W · ω)}
  let N₁ : Set Ω := toMeasurable P {ω | W 0 ω ≠ 0}
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have : Countable D := hD_count.to_subtype
  let g (q : D) : Ω → ℝ := (hW.aemeasurable q.1).mk (W q.1)
  let M (q : D) : Set Ω := toMeasurable P {ω | W q.1 ω ≠ g q ω}
  let N : Set Ω := N₀ ∪ N₁ ∪ ⋃ q : D, M q
  have hN_meas : MeasurableSet N :=
    ((measurableSet_toMeasurable P _).union (measurableSet_toMeasurable P _)).union
      (MeasurableSet.iUnion fun _ ↦ measurableSet_toMeasurable P _)
  have hN_null : P N = 0 :=
    measure_union_null
      (measure_union_null ((measure_toMeasurable _).trans (ae_iff.mp hW.cont))
        ((measure_toMeasurable _).trans (ae_iff.mp hW.eval_zero_ae_eq_zero)))
      (measure_iUnion_null fun q ↦
        (measure_toMeasurable _).trans (ae_iff.mp (hW.aemeasurable q.1).ae_eq_mk))
  have hW_cont_not_mem (ω : Ω) (hω : ω ∉ N) : Continuous (W · ω) := by
    by_contra hnc; exact hω (Or.inl (Or.inl (subset_toMeasurable P _ hnc)))
  let γW : Ω → C(ℝ≥0, ℝ) := fun ω ↦
    if hω : ω ∈ N then 0 else ⟨fun t ↦ W t ω, hW_cont_not_mem ω hω⟩
  have hγW_meas : Measurable γW := by
    rw [measurable_iff_comap_le]
    change MeasurableSpace.comap γW (borel C(ℝ≥0, ℝ)) ≤ _
    rw [ContinuousMap.borel_eq_iSup_comap_eval_of_dense hD_dense, MeasurableSpace.comap_iSup]
    refine iSup_le fun t ↦ ?_
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun ht ↦ ?_
    rw [MeasurableSpace.comap_comp, ← BorelSpace.measurable_eq (α := ℝ), ← measurable_iff_comap_le]
    let q : D := ⟨t, ht⟩
    have heq : (fun ω ↦ γW ω t) = fun ω ↦ if ω ∈ N then 0 else g q ω := by
      ext ω; by_cases hω : ω ∈ N
      · simp [γW, hω]
      · have hWg : W t ω = g q ω := by
          by_contra hne
          exact hω (Or.inr (mem_iUnion.mpr ⟨q, subset_toMeasurable P _ hne⟩))
        simp [γW, hω, hWg]
    rw [Function.comp_def, heq]
    exact Measurable.ite hN_meas measurable_const (hW.aemeasurable q.1).measurable_mk
  have hγW_zero (ω : Ω) : γW ω 0 = 0 := by
    by_cases hω : ω ∈ N
    · simp [γW, hω]
    · have hW0 : W 0 ω = 0 := by
        by_contra hne; exact hω (Or.inl (Or.inr (subset_toMeasurable P _ hne)))
      simp [γW, hω, hW0]
  have hγW_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, W t ω = γW ω t := by
    filter_upwards [compl_mem_ae_iff.mpr hN_null] with ω (hω : ω ∉ N) t
    simp [γW, hω]
  exact ⟨γW, hγW_meas, hγW_zero, hγW_ae, fun hind ↦ indepFun_continuousMap_of_ae_eq hγW_ae hind⟩

end CleanBrownianPath

/-! ### 2. Stopped Increment Linear Combinations and Brackets -/

section DefinitionsAndDetLaw

variable {Ω : Type*}

/-- Linear combination of Brownian increments evaluated along a random time grid `τ`:
`stoppedIncSum m c W τ ω = ∑ i : Fin m, c (τ ω) i * (W (τ ω i.succ) ω - W (τ ω i.castSucc) ω)`. -/
def stoppedIncSum (m : ℕ) (c : (Fin (m + 1) → ℝ≥0) → Fin m → ℝ)
    (W : ℝ≥0 → Ω → ℝ) (τ : Ω → Fin (m + 1) → ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i : Fin m, c (τ ω) i * (W (τ ω i.succ) ω - W (τ ω i.castSucc) ω)

/-- Definitional expansion of `stoppedIncSum`. -/
theorem stoppedIncSum_def (m : ℕ) (c : (Fin (m + 1) → ℝ≥0) → Fin m → ℝ)
    (W : ℝ≥0 → Ω → ℝ) (τ : Ω → Fin (m + 1) → ℝ≥0) :
    stoppedIncSum m c W τ = fun ω ↦
      ∑ i : Fin m, c (τ ω) i * (W (τ ω i.succ) ω - W (τ ω i.castSucc) ω) := rfl

/-- Pointwise evaluation of `stoppedIncSum`. -/
@[simp, grind =]
theorem stoppedIncSum_apply (m : ℕ) (c : (Fin (m + 1) → ℝ≥0) → Fin m → ℝ)
    (W : ℝ≥0 → Ω → ℝ) (τ : Ω → Fin (m + 1) → ℝ≥0) (ω : Ω) :
    stoppedIncSum m c W τ ω =
      ∑ i : Fin m, c (τ ω) i * (W (τ ω i.succ) ω - W (τ ω i.castSucc) ω) := rfl

/-- Conditional quadratic variation ("bracket") of `stoppedIncSum` at grid `x : Fin (m + 1) → ℝ≥0`:
`stoppedIncBracket m c x = ∑ i : Fin m, c x i ^ 2 * ((x i.succ : ℝ) - (x i.castSucc : ℝ))`. -/
def stoppedIncBracket (m : ℕ) (c : (Fin (m + 1) → ℝ≥0) → Fin m → ℝ)
    (x : Fin (m + 1) → ℝ≥0) : ℝ :=
  ∑ i : Fin m, c x i ^ 2 * ((x i.succ : ℝ) - (x i.castSucc : ℝ))

/-- Definitional expansion of `stoppedIncBracket`. -/
theorem stoppedIncBracket_def (m : ℕ) (c : (Fin (m + 1) → ℝ≥0) → Fin m → ℝ) :
    stoppedIncBracket m c = fun x ↦
      ∑ i : Fin m, c x i ^ 2 * ((x i.succ : ℝ) - (x i.castSucc : ℝ)) := rfl

/-- Pointwise evaluation of `stoppedIncBracket`. -/
@[simp, grind =]
theorem stoppedIncBracket_apply (m : ℕ) (c : (Fin (m + 1) → ℝ≥0) → Fin m → ℝ)
    (x : Fin (m + 1) → ℝ≥0) :
    stoppedIncBracket m c x =
      ∑ i : Fin m, c x i ^ 2 * ((x i.succ : ℝ) - (x i.castSucc : ℝ)) := rfl

/-- On any monotone time grid `x : Fin (m + 1) → ℝ≥0`, `stoppedIncBracket m c x` is
nonnegative. -/
theorem stoppedIncBracket_nonneg {m : ℕ} {c : (Fin (m + 1) → ℝ≥0) → Fin m → ℝ}
    {x : Fin (m + 1) → ℝ≥0} (hx : Monotone x) :
    0 ≤ stoppedIncBracket m c x := by
  rw [stoppedIncBracket_apply]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (sq_nonneg _)
      (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hx (Fin.castSucc_le_succ i))))

/-- If `c` is Borel measurable, then `stoppedIncBracket m c` is measurable. -/
theorem measurable_stoppedIncBracket {m : ℕ} {c : (Fin (m + 1) → ℝ≥0) → Fin m → ℝ}
    (hc : Measurable c) :
    Measurable (stoppedIncBracket m c) := by
  rw [stoppedIncBracket_def]
  refine Finset.measurable_sum _ fun i _ ↦
    (((measurable_pi_apply i).comp hc).pow_const 2).mul
      ((NNReal.continuous_coe.measurable.comp (measurable_pi_apply i.succ)).sub
        (NNReal.continuous_coe.measurable.comp (measurable_pi_apply i.castSucc)))

/-- If `c` is measurable and `τ` is `P`-a.e. measurable, then `ω ↦ stoppedIncBracket m c (τ ω)`
is `P`-a.e. measurable. -/
theorem aemeasurable_stoppedIncBracket [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {c : (Fin (m + 1) → ℝ≥0) → Fin m → ℝ} {τ : Ω → Fin (m + 1) → ℝ≥0}
    (hτ : AEMeasurable τ P) (hc : Measurable c) :
    AEMeasurable (fun ω ↦ stoppedIncBracket m c (τ ω)) P :=
  (measurable_stoppedIncBracket hc).comp_aemeasurable hτ

private def stoppedIncEvalMap (m : ℕ) (c : (Fin (m + 1) → ℝ≥0) → Fin m → ℝ)
    (p : (Fin (m + 1) → ℝ≥0) × C(ℝ≥0, ℝ)) : ℝ :=
  ∑ i : Fin m, c p.1 i * (p.2 (p.1 i.succ) - p.2 (p.1 i.castSucc))

private lemma measurable_stoppedIncEvalMap (m : ℕ)
    {c : (Fin (m + 1) → ℝ≥0) → Fin m → ℝ} (hc : Measurable c) :
    Measurable (stoppedIncEvalMap m c) := by
  refine Finset.measurable_sum _ fun i _ ↦
    (((measurable_pi_apply i).comp hc).comp measurable_fst).mul ?_
  exact (continuous_eval.measurable.comp
      (measurable_snd.prodMk ((measurable_pi_apply i.succ).comp measurable_fst))).sub
    (continuous_eval.measurable.comp
      (measurable_snd.prodMk ((measurable_pi_apply i.castSucc).comp measurable_fst)))

/-- For any `IsBrownianReal W P`, `AEMeasurable τ P`, and `Measurable c`, the stopped increment
sum `stoppedIncSum m c W τ` is `P`-a.e. measurable. -/
theorem aemeasurable_stoppedIncSum [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {c : (Fin (m + 1) → ℝ≥0) → Fin m → ℝ} {W : ℝ≥0 → Ω → ℝ} {τ : Ω → Fin (m + 1) → ℝ≥0}
    (hW : IsBrownianReal W P) (hτ : AEMeasurable τ P) (hc : Measurable c) :
    AEMeasurable (stoppedIncSum m c W τ) P := by
  obtain ⟨γW, hγ_meas, -, hγ_ae, -⟩ := exists_clean_brownian_continuousMap.{_, 0} hW
  refine ((measurable_stoppedIncEvalMap m hc).comp_aemeasurable
    (hτ.prodMk hγ_meas.aemeasurable)).congr ?_
  filter_upwards [hγ_ae] with ω hω
  simp only [Function.comp_apply, stoppedIncEvalMap, stoppedIncSum_apply, hω]

/-- On a deterministic monotone grid `x : Fin (m + 1) → ℝ≥0`, a linear combination of increments
of a pre-Brownian motion `W` has centered Gaussian law with variance
`∑ i : Fin m, d i ^ 2 * ((x i.succ : ℝ) - (x i.castSucc : ℝ))`. -/
theorem hasLaw_det_stoppedIncSum [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianReal W P) {m : ℕ} {x : Fin (m + 1) → ℝ≥0} (hx : Monotone x)
    (d : Fin m → ℝ) :
    HasLaw (fun ω ↦ ∑ i : Fin m, d i * (W (x i.succ) ω - W (x i.castSucc) ω))
      (gaussianReal 0 ⟨∑ i : Fin m, d i ^ 2 * ((x i.succ : ℝ) - (x i.castSucc : ℝ)),
        Finset.sum_nonneg fun i _ ↦
          mul_nonneg (sq_nonneg _)
            (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hx (Fin.castSucc_le_succ i))))⟩) P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Δ : Fin m → Ω → ℝ := fun i ↦ W (x i.succ) - W (x i.castSucc)
  let Z : Fin m → Ω → ℝ := fun i ω ↦ d i * Δ i ω
  have hZ_aem (i : Fin m) : AEMeasurable (Z i) P :=
    ((hW.aemeasurable _).sub (hW.aemeasurable _)).const_mul (d i)
  have hZ_ind : iIndepFun Z P :=
    (hW.hasIndepIncrements m x hx).comp (fun i y ↦ d i * y)
      (fun i ↦ measurable_const.mul measurable_id)
  have hZ_law (i : Fin m) :
      HasLaw (Z i) (gaussianReal 0 (NNReal.mk (d i ^ 2) (sq_nonneg _) *
        (x i.succ - x i.castSucc))) P := by
    simpa only [mul_zero] using
      gaussianReal_const_mul (hW.hasLaw_sub_of_le (hx (Fin.castSucc_le_succ i))) (d i)
  let S : Ω → ℝ := fun ω ↦ ∑ i : Fin m, Z i ω
  have hS_aem : AEMeasurable S P := Finset.aemeasurable_fun_sum _ fun i _ ↦ hZ_aem i
  let v : ℝ≥0 := ⟨∑ i : Fin m, d i ^ 2 * ((x i.succ : ℝ) - (x i.castSucc : ℝ)),
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (sq_nonneg _)
        (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hx (Fin.castSucc_le_succ i))))⟩
  have hS_eq : P.map S = gaussianReal 0 v := by
    refine Measure.ext_of_charFun (funext fun u ↦ ?_)
    rw [hZ_ind.charFun_map_fun_sum_eq_prod hZ_aem, Finset.prod_apply]
    have hterm (i : Fin m) : charFun (P.map (Z i)) u =
        Complex.exp (-(((d i ^ 2 * ((x i.succ : ℝ) - (x i.castSucc : ℝ))) * u ^ 2 / 2 : ℝ) :
          ℂ)) := by
      rw [(hZ_law i).map_eq, charFun_gaussianReal]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_mul, NNReal.coe_mk,
        NNReal.coe_sub (hx (Fin.castSucc_le_succ i))]
      congr 1; push_cast; ring
    simp_rw [hterm, ← Complex.exp_sum, charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    congr 1
    rw [show (v : ℝ) = ∑ i : Fin m, d i ^ 2 * ((x i.succ : ℝ) - (x i.castSucc : ℝ)) from rfl]
    push_cast; simp only [Finset.sum_neg_distrib, Finset.sum_div, Finset.sum_mul]
  exact ⟨hS_aem, hS_eq⟩

end DefinitionsAndDetLaw

/-! ### 3. Exact Fubini Conditioning and Conditional Preservation -/

section FubiniConditioning

private lemma ae_monotone_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {τ : Ω → Fin (m + 1) → ℝ≥0} (hτ : AEMeasurable τ P)
    (hτ_mono : ∀ᵐ ω ∂P, Monotone (τ ω)) :
    ∀ᵐ x ∂(P.map τ), Monotone x := by
  have hmeas_mono : MeasurableSet {x : Fin (m + 1) → ℝ≥0 | Monotone x} := by
    have hset : {x : Fin (m + 1) → ℝ≥0 | Monotone x} =
        ⋂ (i : Fin (m + 1)) (j : Fin (m + 1)) (_ : i ≤ j), {x | x i ≤ x j} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Monotone]
    rw [hset]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
  exact (ae_map_iff hτ hmeas_mono).mpr hτ_mono

private lemma charFun_stoppedIncEvalMap_det {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (c : (Fin (m + 1) → ℝ≥0) → Fin m → ℝ) {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) {γW : Ω → C(ℝ≥0, ℝ)} (hγ_meas : Measurable γW)
    (hγ_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, W t ω = γW ω t) {x : Fin (m + 1) → ℝ≥0}
    (hx : Monotone x) (u : ℝ) :
    ∫ γ, Complex.exp (u * stoppedIncEvalMap m c (x, γ) * Complex.I) ∂(P.map γW) =
      Complex.exp (-(((u ^ 2 / 2 : ℝ) * stoppedIncBracket m c x : ℝ) : ℂ)) := by
  have heval_meas : Measurable fun γ : C(ℝ≥0, ℝ) ↦ stoppedIncEvalMap m c (x, γ) := by
    dsimp only [stoppedIncEvalMap]
    exact Finset.measurable_sum _ fun i _ ↦ measurable_const.mul
      ((ContinuousMap.measurable_eval (Y := ℝ) (x i.succ)).sub
        (ContinuousMap.measurable_eval (Y := ℝ) (x i.castSucc)))
  rw [integral_map hγ_meas.aemeasurable
    (((heval_meas.complex_ofReal.const_mul (u : ℂ)).mul_const Complex.I).cexp).aestronglyMeasurable]
  have hae_eq : (fun ω ↦ stoppedIncEvalMap m c (x, γW ω)) =ᵐ[P]
      (fun ω ↦ ∑ i : Fin m, c x i * (W (x i.succ) ω - W (x i.castSucc) ω)) := by
    filter_upwards [hγ_ae] with ω hω; simp only [stoppedIncEvalMap, hω]
  let v : ℝ≥0 := NNReal.mk (stoppedIncBracket m c x) (stoppedIncBracket_nonneg hx)
  have hlaw_γ : HasLaw (fun ω ↦ stoppedIncEvalMap m c (x, γW ω)) (gaussianReal 0 v) P :=
    (hasLaw_det_stoppedIncSum hW.toIsPreBrownianReal hx (c x)).congr hae_eq
  have hcf := congrArg (fun μ : Measure ℝ ↦ charFun μ u) hlaw_γ.map_eq
  rw [charFun_apply_real, integral_map hlaw_γ.aemeasurable (by fun_prop),
    charFun_gaussianReal] at hcf
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, v, NNReal.coe_mk] at hcf
  refine hcf.trans ?_; congr 1; push_cast; ring

/-- **Exact Fubini characteristic-function identity**: for a Brownian motion `W` independent of
`τ`, the characteristic function of `stoppedIncSum m c W τ` is the expectation of the conditional
Gaussian characteristic function `exp (-(u^2 / 2) * stoppedIncBracket m c (τ ω))`. -/
theorem charFun_stoppedIncSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {c : (Fin (m + 1) → ℝ≥0) → Fin m → ℝ} {W : ℝ≥0 → Ω → ℝ} {τ : Ω → Fin (m + 1) → ℝ≥0}
    (hW : IsBrownianReal W P) (hτ : AEMeasurable τ P) (hτ_mono : ∀ᵐ ω ∂P, Monotone (τ ω))
    (hc : Measurable c) (hind : IndepFun τ (fun ω t ↦ W t ω) P) (u : ℝ) :
    charFun (P.map (stoppedIncSum m c W τ)) u =
      ∫ ω, Complex.exp (-(((u ^ 2 / 2 : ℝ) * stoppedIncBracket m c (τ ω) : ℝ) : ℂ)) ∂P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨γW, hγ_meas, -, hγ_ae, hγ_ind⟩ := exists_clean_brownian_continuousMap hW
  have hae_sum : stoppedIncSum m c W τ =ᵐ[P] fun ω ↦ stoppedIncEvalMap m c (τ ω, γW ω) := by
    filter_upwards [hγ_ae] with ω hω; simp only [stoppedIncSum_apply, stoppedIncEvalMap, hω]
  have hmap_sum : P.map (stoppedIncSum m c W τ) =
      ((P.map τ).prod (P.map γW)).map (stoppedIncEvalMap m c) := by
    have hcomp : (fun ω ↦ stoppedIncEvalMap m c (τ ω, γW ω)) =
        stoppedIncEvalMap m c ∘ (fun ω ↦ (τ ω, γW ω)) := rfl
    rw [Measure.map_congr hae_sum, hcomp, ← AEMeasurable.map_map_of_aemeasurable
      (measurable_stoppedIncEvalMap m hc).aemeasurable (hτ.prodMk hγ_meas.aemeasurable),
      (hγ_ind hind).map_prod_eq_prod_map_map hτ hγ_meas.aemeasurable]
  have hmeas_cexp : Measurable fun p : (Fin (m + 1) → ℝ≥0) × C(ℝ≥0, ℝ) ↦
      Complex.exp (u * stoppedIncEvalMap m c p * Complex.I) :=
    (((measurable_stoppedIncEvalMap m hc).complex_ofReal.const_mul (u : ℂ)).mul_const
      Complex.I).cexp
  have hint_prod : Integrable
      (fun p : (Fin (m + 1) → ℝ≥0) × C(ℝ≥0, ℝ) ↦
        Complex.exp (u * stoppedIncEvalMap m c p * Complex.I))
      ((P.map τ).prod (P.map γW)) := by
    refine Integrable.of_bound hmeas_cexp.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
    rw [← Complex.ofReal_mul]
    exact (Complex.norm_exp_ofReal_mul_I (u * stoppedIncEvalMap m c p)).le
  rw [hmap_sum, charFun_apply_real,
    integral_map (measurable_stoppedIncEvalMap m hc).aemeasurable (by fun_prop),
    integral_prod _ hint_prod, integral_congr_ae ((ae_monotone_map hτ hτ_mono).mono fun x hx ↦
      charFun_stoppedIncEvalMap_det c hW hγ_meas hγ_ae hx u)]
  exact integral_map hτ (((measurable_const.mul
    (measurable_stoppedIncBracket hc)).complex_ofReal.neg).cexp).aestronglyMeasurable

/-- Exact Gaussian scale-mixture representation: the law of `stoppedIncSum m c W τ` is
`gaussianScaleMixture` with scale distribution equal to the law of `√(stoppedIncBracket m c (τ ω))`.
-/
theorem map_stoppedIncSum_eq_gaussianScaleMixture {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {c : (Fin (m + 1) → ℝ≥0) → Fin m → ℝ} {W : ℝ≥0 → Ω → ℝ}
    {τ : Ω → Fin (m + 1) → ℝ≥0} (hW : IsBrownianReal W P) (hτ : AEMeasurable τ P)
    (hτ_mono : ∀ᵐ ω ∂P, Monotone (τ ω)) (hc : Measurable c)
    (hind : IndepFun τ (fun ω t ↦ W t ω) P) :
    P.map (stoppedIncSum m c W τ) =
      gaussianScaleMixture (P.map (fun ω ↦ √(stoppedIncBracket m c (τ ω)))) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hS_aem := aemeasurable_stoppedIncSum hW hτ hc
  have hsqrt_aem : AEMeasurable (fun ω ↦ √(stoppedIncBracket m c (τ ω))) P :=
    Real.continuous_sqrt.measurable.comp_aemeasurable (aemeasurable_stoppedIncBracket hτ hc)
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [charFun_stoppedIncSum hW hτ hτ_mono hc hind u, charFun_gaussianScaleMixture,
    integral_map hsqrt_aem (by fun_prop)]
  refine integral_congr_ae (hτ_mono.mono fun ω hω ↦ ?_)
  dsimp only
  rw [Real.sq_sqrt (stoppedIncBracket_nonneg hω)]
  congr 2; push_cast; ring

private lemma integrable_abs_pow_two_mul_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {c : (Fin (m + 1) → ℝ≥0) → Fin m → ℝ} {W : ℝ≥0 → Ω → ℝ}
    {τ : Ω → Fin (m + 1) → ℝ≥0} (hW : IsBrownianReal W P) (hτ : AEMeasurable τ P)
    (hτ_mono : ∀ᵐ ω ∂P, Monotone (τ ω)) (hc : Measurable c)
    (hind : IndepFun τ (fun ω t ↦ W t ω) P) {k : ℕ}
    (hint : Integrable (fun ω ↦ stoppedIncBracket m c (τ ω) ^ k) P) :
    Integrable (fun x : ℝ ↦ |x| ^ ((2 * k : ℕ) : ℝ)) (P.map (stoppedIncSum m c W τ)) := by
  have hsqrt_aem : AEMeasurable (fun ω ↦ √(stoppedIncBracket m c (τ ω))) P :=
    Real.continuous_sqrt.measurable.comp_aemeasurable (aemeasurable_stoppedIncBracket hτ hc)
  have hint_ν : Integrable (fun t : ℝ ↦ |t| ^ ((2 * k : ℕ) : ℝ))
      (P.map (fun ω ↦ √(stoppedIncBracket m c (τ ω)))) := by
    rw [integrable_map_measure (by fun_prop) hsqrt_aem]
    refine hint.congr (hτ_mono.mono fun ω hω ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.rpow_natCast, pow_mul,
      Real.sq_sqrt (stoppedIncBracket_nonneg hω)]
  rw [map_stoppedIncSum_eq_gaussianScaleMixture hW hτ hτ_mono hc hind]
  exact (integrable_rpow_abs_gaussianScaleMixture_iff (Nat.cast_nonneg (2 * k))).mpr hint_ν

/-- If the bracket `stoppedIncBracket m c (τ ω)` is integrable to the `k`-th power, then
`stoppedIncSum m c W τ` belongs to `L^(2 * k)(P)`. -/
theorem memLp_pow_two_mul_stoppedIncSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {c : (Fin (m + 1) → ℝ≥0) → Fin m → ℝ} {W : ℝ≥0 → Ω → ℝ} {τ : Ω → Fin (m + 1) → ℝ≥0}
    (hW : IsBrownianReal W P) (hτ : AEMeasurable τ P) (hτ_mono : ∀ᵐ ω ∂P, Monotone (τ ω))
    (hc : Measurable c) (hind : IndepFun τ (fun ω t ↦ W t ω) P) {k : ℕ}
    (hint : Integrable (fun ω ↦ stoppedIncBracket m c (τ ω) ^ k) P) :
    MemLp (stoppedIncSum m c W τ) ((2 * k : ℕ) : ℝ≥0∞) P := by
  have hS_aem := aemeasurable_stoppedIncSum hW hτ hc
  rcases eq_or_ne k 0 with rfl | hk
  · simpa using memLp_zero_iff_aestronglyMeasurable.mpr hS_aem.aestronglyMeasurable
  · have hint_mix := integrable_abs_pow_two_mul_map hW hτ hτ_mono hc hind hint
    have hp0 : ((2 * k : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
    have hptop : ((2 * k : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top (2 * k)
    have hmem_id : MemLp (id : ℝ → ℝ) ((2 * k : ℕ) : ℝ≥0∞) (P.map (stoppedIncSum m c W τ)) := by
      rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hptop
        aestronglyMeasurable_id]
      have hfin := hint_mix.hasFiniteIntegral
      rw [hasFiniteIntegral_iff_eNorm] at hfin
      have htoReal : ((2 * k : ℕ) : ℝ≥0∞).toReal = (2 * k : ℕ) := by simp
      rw [htoReal]
      convert hfin using 2
      funext x
      rw [id_eq, Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg x) _),
        ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg x) (Nat.cast_nonneg _),
        ← Real.norm_eq_abs, ← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg x)]
    exact (memLp_map_measure_iff aestronglyMeasurable_id hS_aem).mp hmem_id

/-- If `stoppedIncBracket m c (τ ω)` is `P`-integrable, then `stoppedIncSum m c W τ` belongs
to `L^2(P)`. -/
theorem memLp_two_stoppedIncSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {c : (Fin (m + 1) → ℝ≥0) → Fin m → ℝ} {W : ℝ≥0 → Ω → ℝ} {τ : Ω → Fin (m + 1) → ℝ≥0}
    (hW : IsBrownianReal W P) (hτ : AEMeasurable τ P) (hτ_mono : ∀ᵐ ω ∂P, Monotone (τ ω))
    (hc : Measurable c) (hind : IndepFun τ (fun ω t ↦ W t ω) P)
    (hint : Integrable (fun ω ↦ stoppedIncBracket m c (τ ω)) P) :
    MemLp (stoppedIncSum m c W τ) 2 P := by
  simpa using memLp_pow_two_mul_stoppedIncSum hW hτ hτ_mono hc hind (k := 1) (by simpa using hint)

/-- Exact `(2 * k)`-th moment identity:
`∫ ω, stoppedIncSum m c W τ ω ^ (2 * k) ∂P =`
`(2 * k - 1)‼ * ∫ ω, stoppedIncBracket m c (τ ω) ^ k ∂P`. -/
theorem integral_pow_two_mul_stoppedIncSum_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {c : (Fin (m + 1) → ℝ≥0) → Fin m → ℝ} {W : ℝ≥0 → Ω → ℝ}
    {τ : Ω → Fin (m + 1) → ℝ≥0} (hW : IsBrownianReal W P) (hτ : AEMeasurable τ P)
    (hτ_mono : ∀ᵐ ω ∂P, Monotone (τ ω)) (hc : Measurable c)
    (hind : IndepFun τ (fun ω t ↦ W t ω) P) {k : ℕ}
    (hint : Integrable (fun ω ↦ stoppedIncBracket m c (τ ω) ^ k) P) :
    ∫ ω, stoppedIncSum m c W τ ω ^ (2 * k) ∂P =
      ((2 * k - 1 : ℕ)‼ : ℝ) * ∫ ω, stoppedIncBracket m c (τ ω) ^ k ∂P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hS_aem := aemeasurable_stoppedIncSum hW hτ hc
  have hsqrt_aem : AEMeasurable (fun ω ↦ √(stoppedIncBracket m c (τ ω))) P :=
    Real.continuous_sqrt.measurable.comp_aemeasurable (aemeasurable_stoppedIncBracket hτ hc)
  have hint_abs := integrable_abs_pow_two_mul_map hW hτ hτ_mono hc hind hint
  have hint_mix : Integrable (fun x : ℝ ↦ x ^ (2 * k))
      (gaussianScaleMixture (P.map (fun ω ↦ √(stoppedIncBracket m c (τ ω))))) := by
    rw [← map_stoppedIncSum_eq_gaussianScaleMixture hW hτ hτ_mono hc hind,
      ← integrable_norm_iff (by fun_prop)]
    refine hint_abs.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [Real.rpow_natCast, Real.norm_eq_abs, abs_pow]
  have hid_pow : ∫ ω, stoppedIncSum m c W τ ω ^ (2 * k) ∂P =
      ∫ x, x ^ (2 * k) ∂(P.map (stoppedIncSum m c W τ)) :=
    (integral_map hS_aem (continuous_pow (2 * k)).aestronglyMeasurable).symm
  rw [hid_pow, map_stoppedIncSum_eq_gaussianScaleMixture hW hτ hτ_mono hc hind,
    integral_gaussianScaleMixture hint_mix]
  have hinner (t : ℝ) :
      ∫ x, x ^ (2 * k) ∂gaussianReal 0 (Real.toNNReal (t ^ 2)) =
        ((2 * k - 1 : ℕ)‼ : ℝ) * (Real.toNNReal (t ^ 2) : ℝ) ^ k := by
    simpa only [sub_zero, mul_comm] using
      TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 (Real.toNNReal (t ^ 2)) k
  have hmeas_toNNReal :
      AEStronglyMeasurable (fun t : ℝ ↦ ((2 * k - 1 : ℕ)‼ : ℝ) * (Real.toNNReal (t ^ 2) : ℝ) ^ k)
        (P.map (fun ω ↦ √(stoppedIncBracket m c (τ ω)))) :=
    (continuous_const.mul
      ((NNReal.continuous_coe.comp (continuous_real_toNNReal.comp (continuous_pow 2))).pow
        k)).aestronglyMeasurable
  simp_rw [hinner]
  rw [integral_map hsqrt_aem hmeas_toNNReal, integral_const_mul]
  congr 1
  refine integral_congr_ae (hτ_mono.mono fun ω hω ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Real.sq_sqrt (stoppedIncBracket_nonneg hω), Real.coe_toNNReal _ (stoppedIncBracket_nonneg hω)]

/-- Exact zero-mean identity for `stoppedIncSum` whenever the bracket is integrable. -/
theorem integral_stoppedIncSum_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {c : (Fin (m + 1) → ℝ≥0) → Fin m → ℝ} {W : ℝ≥0 → Ω → ℝ} {τ : Ω → Fin (m + 1) → ℝ≥0}
    (hW : IsBrownianReal W P) (hτ : AEMeasurable τ P) (hτ_mono : ∀ᵐ ω ∂P, Monotone (τ ω))
    (hc : Measurable c) (hind : IndepFun τ (fun ω t ↦ W t ω) P)
    (hint : Integrable (fun ω ↦ stoppedIncBracket m c (τ ω)) P) :
    ∫ ω, stoppedIncSum m c W τ ω ∂P = 0 := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hS_aem := aemeasurable_stoppedIncSum hW hτ hc
  have hLp2 := memLp_two_stoppedIncSum hW hτ hτ_mono hc hind hint
  have hint_mix : Integrable (fun x : ℝ ↦ x)
      (gaussianScaleMixture (P.map (fun ω ↦ √(stoppedIncBracket m c (τ ω))))) := by
    rw [← map_stoppedIncSum_eq_gaussianScaleMixture hW hτ hτ_mono hc hind]
    exact (integrable_map_measure aestronglyMeasurable_id hS_aem).mpr (hLp2.integrable one_le_two)
  have hid : ∫ ω, stoppedIncSum m c W τ ω ∂P = ∫ x, x ∂(P.map (stoppedIncSum m c W τ)) :=
    (integral_map hS_aem aestronglyMeasurable_id).symm
  rw [hid, map_stoppedIncSum_eq_gaussianScaleMixture hW hτ hτ_mono hc hind,
    integral_gaussianScaleMixture hint_mix]
  simp only [integral_id_gaussianReal, integral_zero]

/-- Exact second-moment identity:
`∫ ω, stoppedIncSum m c W τ ω ^ 2 ∂P = ∫ ω, stoppedIncBracket m c (τ ω) ∂P`. -/
theorem integral_sq_stoppedIncSum_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {c : (Fin (m + 1) → ℝ≥0) → Fin m → ℝ} {W : ℝ≥0 → Ω → ℝ} {τ : Ω → Fin (m + 1) → ℝ≥0}
    (hW : IsBrownianReal W P) (hτ : AEMeasurable τ P) (hτ_mono : ∀ᵐ ω ∂P, Monotone (τ ω))
    (hc : Measurable c) (hind : IndepFun τ (fun ω t ↦ W t ω) P)
    (hint : Integrable (fun ω ↦ stoppedIncBracket m c (τ ω)) P) :
    ∫ ω, stoppedIncSum m c W τ ω ^ 2 ∂P = ∫ ω, stoppedIncBracket m c (τ ω) ∂P := by
  have h := integral_pow_two_mul_stoppedIncSum_eq hW hτ hτ_mono hc hind (k := 1)
    (by simpa using hint)
  have hdf : ((2 * 1 - 1 : ℕ)‼ : ℝ) = 1 := by norm_num [Nat.doubleFactorial]
  simpa [hdf] using h

/-- Conditioning a finite measure `P` on a positive-measure `τ`-measurable event `A` preserves
independence between `τ` and any random variable `X` originally independent of `τ`. -/
theorem indepFun_cond_of_comap_le {Ω β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [MeasurableSpace γ] {P : Measure Ω} [IsFiniteMeasure P] {τ : Ω → β} {X : Ω → γ}
    (hτ : AEMeasurable τ P) (hind : IndepFun τ X P) {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.comap τ inferInstance] A) (hPA : P A ≠ 0) :
    IndepFun τ X (P[| A]) := by
  obtain ⟨S, hS, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  let τ' : Ω → β := hτ.mk τ
  have hτ_ae : τ =ᵐ[P] τ' := hτ.ae_eq_mk
  let A' : Set Ω := τ' ⁻¹' S
  have hA' : MeasurableSet A' := hτ.measurable_mk hS
  have hA_ae : τ ⁻¹' S =ᵐ[P] A' :=
    hτ_ae.mono fun ω hω ↦ by simp only [A', Set.mem_preimage, hω]
  have hPA' : P A' ≠ 0 := by rwa [← measure_congr hA_ae]
  have hind' : IndepFun τ' X P := hind.congr hτ_ae EventuallyEq.rfl
  have hind_cond' : IndepFun τ' X (P[| A']) := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro T₁ T₂ hT₁ hT₂
    have hset : τ' ⁻¹' T₁ ∩ A' ∩ X ⁻¹' T₂ = τ' ⁻¹' (S ∩ T₁) ∩ X ⁻¹' T₂ := by
      ext ω; simp [A', and_comm]
    have h3 : (P[| A']) (X ⁻¹' T₂) = P (X ⁻¹' T₂) := by
      rw [cond_apply hA', show A' ∩ X ⁻¹' T₂ = τ' ⁻¹' S ∩ X ⁻¹' T₂ from rfl,
        hind'.measure_inter_preimage_eq_mul S T₂ hS hT₂, ← mul_assoc,
        ENNReal.inv_mul_cancel hPA' (measure_ne_top P A'), one_mul]
    rw [cond_apply hA', Set.inter_left_comm, ← Set.inter_assoc, hset, cond_apply hA',
      show A' ∩ τ' ⁻¹' T₁ = τ' ⁻¹' (S ∩ T₁) from rfl, h3,
      hind'.measure_inter_preimage_eq_mul (S ∩ T₁) T₂ (hS.inter hT₁) hT₂, mul_assoc]
  rw [cond_congr_ae hA_ae]
  exact hind_cond'.congr (cond_absolutelyContinuous.ae_le hτ_ae.symm) EventuallyEq.rfl

/-- Conditioning on a positive-measure `τ`-measurable event `A` preserves the standard Brownian
motion property `IsBrownianReal W` when `τ` is independent of `fun ω t ↦ W t ω`. -/
theorem isBrownianReal_cond_of_indepFun {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {τ : Ω → β} (hW : IsBrownianReal W P)
    (hτ : AEMeasurable τ P) (hind : IndepFun τ (fun ω t ↦ W t ω) P) {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.comap τ inferInstance] A) (hPA : P A ≠ 0) :
    IsBrownianReal W (P[| A]) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨S, hS, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  let τ' : Ω → β := hτ.mk τ; have hτ_ae : τ =ᵐ[P] τ' := hτ.ae_eq_mk
  let A' : Set Ω := τ' ⁻¹' S; have hA' : MeasurableSet A' := hτ.measurable_mk hS
  have hA_ae : τ ⁻¹' S =ᵐ[P] A' :=
    hτ_ae.mono fun ω hω ↦ by simp only [A', Set.mem_preimage, hω]
  have hPA' : P A' ≠ 0 := by rwa [← measure_congr hA_ae]
  rw [cond_congr_ae hA_ae]
  have hind' : IndepFun τ' (fun ω t ↦ W t ω) P := hind.congr hτ_ae EventuallyEq.rfl
  refine ⟨⟨fun I ↦ ?_⟩, cond_absolutelyContinuous.ae_le hW.cont⟩
  let Φ : Ω → (I → ℝ) := fun ω ↦ I.restrict (W · ω)
  have hΦ_aem : AEMeasurable Φ P := AEMeasurable.of_eval fun i ↦ hW.aemeasurable i.1
  let Φ' : Ω → (I → ℝ) := hΦ_aem.mk Φ
  have hΦ' : Measurable Φ' := hΦ_aem.measurable_mk; have hΦ_ae : Φ =ᵐ[P] Φ' := hΦ_aem.ae_eq_mk
  have hind_Φ : IndepFun τ' Φ P := by
    have hcomp : Φ = (fun g : ℝ≥0 → ℝ ↦ I.restrict g) ∘ (fun ω t ↦ W t ω) := rfl
    rw [hcomp]
    exact hind'.comp measurable_id (Measurable.of_eval fun i ↦ measurable_pi_apply i.1)
  have hind_Φ' : IndepFun τ' Φ' P := hind_Φ.congr EventuallyEq.rfl hΦ_ae
  refine ⟨hΦ_aem.mono_ac cond_absolutelyContinuous, ?_⟩
  rw [Measure.map_congr (cond_absolutelyContinuous.ae_le hΦ_ae)]
  have hmap_eq : (P[| A']).map Φ' = P.map Φ' := by
    ext T hT
    rw [Measure.map_apply hΦ' hT, Measure.map_apply hΦ' hT, cond_apply hA',
      show A' ∩ Φ' ⁻¹' T = τ' ⁻¹' S ∩ Φ' ⁻¹' T from rfl,
      hind_Φ'.measure_inter_preimage_eq_mul S T hS hT, ← mul_assoc,
      ENNReal.inv_mul_cancel hPA' (measure_ne_top P A'), one_mul]
  rw [hmap_eq, ← Measure.map_congr hΦ_ae]; exact (hW.hasLaw I).map_eq

end FubiniConditioning

/-! ### 4. Asymptotic CLT and Slutsky Transfer Theorems -/

section AsymptoticCLT

/-- **Varying-space stopped Brownian CLT**: if the conditional quadratic brackets
`stoppedIncBracket (m n) (c n) (τ n ω)` converge in probability (in `Measure.real` tail form)
to a deterministic nonnegative limit `v : ℝ≥0`, then `stoppedIncSum (m n) (c n) (W n) (τ n)`
converges in distribution to any `Z` with law `gaussianReal 0 v`. -/
theorem tendstoInDistribution_stoppedIncSum_of_tendsto_abs_sub_ge
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {m : ℕ → ℕ} {c : (n : ℕ) → (Fin (m n + 1) → ℝ≥0) → Fin (m n) → ℝ}
    {W : (n : ℕ) → ℝ≥0 → Ω n → ℝ} {τ : (n : ℕ) → Ω n → Fin (m n + 1) → ℝ≥0}
    {Z : Ω' → ℝ} {v : ℝ≥0} (hW : ∀ n, IsBrownianReal (W n) (P n))
    (hτ : ∀ n, AEMeasurable (τ n) (P n)) (hτ_mono : ∀ n, ∀ᵐ ω ∂(P n), Monotone (τ n ω))
    (hc : ∀ n, Measurable (c n)) (hind : ∀ n, IndepFun (τ n) (fun ω t ↦ W n t ω) (P n))
    (hZ : HasLaw Z (gaussianReal 0 v) P')
    (hconv : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |stoppedIncBracket (m n) (c n) (τ n ω) - (v : ℝ)|})
        atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ stoppedIncSum (m n) (c n) (W n) (τ n) ω) atTop Z P P' := by
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ aemeasurable_stoppedIncSum (hW n) (hτ n) (hc n)) hZ.aemeasurable fun u ↦ ?_
  have hchar_Z : charFun (P'.map Z) u =
      Complex.exp (-(((u ^ 2 / 2 : ℝ) * (v : ℝ) : ℝ) : ℂ)) := by
    rw [hZ.map_eq, charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    congr 1; push_cast; ring
  rw [hchar_Z]
  simp_rw [fun n ↦ charFun_stoppedIncSum (hW n) (hτ n) (hτ_mono n) (hc n) (hind n) u]
  let f : ℝ → ℂ := fun q ↦ Complex.exp (-(((u ^ 2 / 2 : ℝ) * q : ℝ) : ℂ))
  have hf_cont : Continuous f :=
    (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).neg.cexp
  have hf_le_one {q : ℝ} (hq : 0 ≤ q) : ‖f q‖ ≤ 1 := by
    dsimp only [f]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg (by positivity) hq)
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := (v : ℝ)))
    (ε / 2) (half_pos hε)
  filter_upwards [(hconv δ hδ_pos).eventually (gt_mem_nhds (by positivity : 0 < ε / 4))] with n hn
  let Q := fun ω ↦ stoppedIncBracket (m n) (c n) (τ n ω)
  have hQ_aem : AEMeasurable Q (P n) := aemeasurable_stoppedIncBracket (hτ n) (hc n)
  have hQ_nn : ∀ᵐ ω ∂(P n), 0 ≤ Q ω := (hτ_mono n).mono fun _ hω ↦ stoppedIncBracket_nonneg hω
  have hfQ_int : Integrable (fun ω ↦ f (Q ω)) (P n) := Integrable.of_bound
    (hf_cont.measurable.comp_aemeasurable hQ_aem).aestronglyMeasurable 1
    (hQ_nn.mono fun ω hω ↦ hf_le_one hω)
  have hdiff_int : Integrable (fun ω ↦ ‖f (Q ω) - f (v : ℝ)‖) (P n) :=
    (hfQ_int.sub (integrable_const _)).norm
  have hS_meas : NullMeasurableSet {ω | |Q ω - (v : ℝ)| < δ} (P n) :=
    nullMeasurableSet_lt (continuous_abs.measurable.comp_aemeasurable (hQ_aem.sub_const _))
      aemeasurable_const
  have hconst : ∫ (_ : Ω n), f (v : ℝ) ∂(P n) = f (v : ℝ) := by simp
  have h_est : dist (∫ ω, f (Q ω) ∂(P n)) (f (v : ℝ)) ≤
      ε / 2 + 2 * (P n).real {ω | δ ≤ |Q ω - (v : ℝ)|} := by
    rw [dist_eq_norm, ← hconst, ← integral_sub hfQ_int (integrable_const _)]
    calc ‖∫ ω, f (Q ω) - f (v : ℝ) ∂(P n)‖
        ≤ ∫ ω, ‖f (Q ω) - f (v : ℝ)‖ ∂(P n) := norm_integral_le_integral_norm _
      _ = (∫ ω in {ω | |Q ω - (v : ℝ)| < δ}, ‖f (Q ω) - f (v : ℝ)‖ ∂(P n)) +
            ∫ ω in {ω | δ ≤ |Q ω - (v : ℝ)|}, ‖f (Q ω) - f (v : ℝ)‖ ∂(P n) := by
          rw [show {ω | δ ≤ |Q ω - (v : ℝ)|} = {ω | |Q ω - (v : ℝ)| < δ}ᶜ by ext ω; simp [not_lt]]
          exact (integral_add_compl₀ hS_meas hdiff_int).symm
      _ ≤ (∫ _ in {ω | |Q ω - (v : ℝ)| < δ}, (ε / 2) ∂(P n)) +
            ∫ _ in {ω | δ ≤ |Q ω - (v : ℝ)|}, (2 : ℝ) ∂(P n) := by
          refine add_le_add
            (setIntegral_mono_on₀ hdiff_int.integrableOn integrableOn_const hS_meas fun ω hω ↦ by
              rw [← dist_eq_norm]
              exact (hδ (by simpa only [Set.mem_ofPred_eq, Real.dist_eq] using hω)).le)
            (setIntegral_mono_ae_restrict hdiff_int.integrableOn integrableOn_const ?_)
          filter_upwards [ae_restrict_of_ae hQ_nn] with ω hω
          exact (norm_sub_le _ _).trans
            (by simpa only [one_add_one_eq_two] using
              add_le_add (hf_le_one hω) (hf_le_one (NNReal.coe_nonneg v)))
      _ = (ε / 2) * (P n).real {ω | |Q ω - (v : ℝ)| < δ} +
            2 * (P n).real {ω | δ ≤ |Q ω - (v : ℝ)|} := by
          simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
            Set.univ_inter, smul_eq_mul]; ring
      _ ≤ ε / 2 + 2 * (P n).real {ω | δ ≤ |Q ω - (v : ℝ)|} := by
          nlinarith [measureReal_le_one (μ := P n) (s := {ω | |Q ω - (v : ℝ)| < δ})]
  exact h_est.trans_lt (by linarith)

/-- **Stopped Brownian CLT from convergence in measure of the bracket**: if
`stoppedIncBracket (m n) (c n) (τ n ω)` converges in `P`-measure to `v : ℝ≥0`, then
`stoppedIncSum (m n) (c n) W (τ n)` converges in distribution to `gaussianReal 0 v`. -/
theorem tendstoInDistribution_stoppedIncSum_of_tendstoInMeasure
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {m : ℕ → ℕ} {c : (n : ℕ) → (Fin (m n + 1) → ℝ≥0) → Fin (m n) → ℝ}
    {W : ℝ≥0 → Ω → ℝ} {τ : (n : ℕ) → Ω → Fin (m n + 1) → ℝ≥0}
    {Z : Ω' → ℝ} {v : ℝ≥0} (hW : IsBrownianReal W P)
    (hτ : ∀ n, AEMeasurable (τ n) P) (hτ_mono : ∀ n, ∀ᵐ ω ∂P, Monotone (τ n ω))
    (hc : ∀ n, Measurable (c n)) (hind : ∀ n, IndepFun (τ n) (fun ω t ↦ W t ω) P)
    (hZ : HasLaw Z (gaussianReal 0 v) P')
    (hQ : TendstoInMeasure P (fun n ω ↦ stoppedIncBracket (m n) (c n) (τ n ω)) atTop
      (fun _ ↦ (v : ℝ))) :
    TendstoInDistribution (fun n ω ↦ stoppedIncSum (m n) (c n) W (τ n) ω) atTop Z
      (fun _ ↦ P) P' := by
  refine tendstoInDistribution_stoppedIncSum_of_tendsto_abs_sub_ge (fun _ ↦ hW) hτ hτ_mono
    hc hind hZ fun ε hε ↦ ?_
  simpa only [Real.dist_eq] using (tendstoInMeasure_iff_measureReal_dist.mp hQ) ε hε

/-- **Stopped Brownian CLT from $L^2(P)$ convergence of the bracket**: if
`∫ ω, (stoppedIncBracket (m n) (c n) (τ n ω) - v) ^ 2 ∂P → 0`, then
`stoppedIncSum (m n) (c n) W (τ n)` converges in distribution to `gaussianReal 0 v`. -/
theorem tendstoInDistribution_stoppedIncSum_of_tendsto_L2
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {m : ℕ → ℕ} {c : (n : ℕ) → (Fin (m n + 1) → ℝ≥0) → Fin (m n) → ℝ}
    {W : ℝ≥0 → Ω → ℝ} {τ : (n : ℕ) → Ω → Fin (m n + 1) → ℝ≥0}
    {Z : Ω' → ℝ} {v : ℝ≥0} (hW : IsBrownianReal W P)
    (hτ : ∀ n, AEMeasurable (τ n) P) (hτ_mono : ∀ n, ∀ᵐ ω ∂P, Monotone (τ n ω))
    (hc : ∀ n, Measurable (c n)) (hind : ∀ n, IndepFun (τ n) (fun ω t ↦ W t ω) P)
    (hZ : HasLaw Z (gaussianReal 0 v) P')
    (hQ_int : ∀ n, Integrable (fun ω ↦ (stoppedIncBracket (m n) (c n) (τ n ω) - (v : ℝ)) ^ 2) P)
    (hQ_L2 : Tendsto
      (fun n ↦ ∫ ω, (stoppedIncBracket (m n) (c n) (τ n ω) - (v : ℝ)) ^ 2 ∂P) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ stoppedIncSum (m n) (c n) W (τ n) ω) atTop Z
      (fun _ ↦ P) P' := by
  refine tendstoInDistribution_stoppedIncSum_of_tendstoInMeasure hW hτ hτ_mono hc hind hZ ?_
  rw [tendstoInMeasure_iff_measureReal_dist]; intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa using hQ_L2.const_mul (ε ^ 2)⁻¹)
  have hsub : {ω | ε ≤ dist (stoppedIncBracket (m n) (c n) (τ n ω)) (v : ℝ)} ⊆
      {ω | ε ^ 2 ≤ (stoppedIncBracket (m n) (c n) (τ n ω) - (v : ℝ)) ^ 2} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
    nlinarith [abs_nonneg (stoppedIncBracket (m n) (c n) (τ n ω) - (v : ℝ)),
      sq_abs (stoppedIncBracket (m n) (c n) (τ n ω) - (v : ℝ))]
  have hle : P.real {ω | ε ^ 2 ≤ (stoppedIncBracket (m n) (c n) (τ n ω) - (v : ℝ)) ^ 2} ≤
      (ε ^ 2)⁻¹ * ∫ ω, (stoppedIncBracket (m n) (c n) (τ n ω) - (v : ℝ)) ^ 2 ∂P := by
    rw [← div_eq_inv_mul, le_div_iff₀' (sq_pos_of_pos hε)]
    exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg _) (hQ_int n) (ε ^ 2)
  exact (measureReal_mono hsub).trans hle

/-- **Ratio Slutsky transfer from almost-sure denominator convergence**: if `X n → Z` in
distribution and `D n ω → c` almost surely with `c ≠ 0`, then `X n ω / D n ω → Z ω' / c` in
distribution. -/
theorem tendstoInDistribution_div_of_ae_tendsto
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X D : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hXZ : TendstoInDistribution X atTop Z (fun _ ↦ P) P')
    (hD : ∀ n, AEMeasurable (D n) P)
    (hD_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ D n ω) atTop (𝓝 c)) :
    TendstoInDistribution (fun n ω ↦ X n ω / D n ω) atTop (fun ω' ↦ Z ω' / c)
      (fun _ ↦ P) P' := by
  have hD_meas : TendstoInMeasure P D atTop (fun _ ↦ c) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hD n).aestronglyMeasurable) hD_ae
  refine hXZ.div_of_tendsto_measure_abs_sub_ge hc hD fun ε hε ↦ ?_
  simpa only [Real.dist_eq] using (tendstoInMeasure_iff_measureReal_dist.mp hD_meas) ε hε

end AsymptoticCLT

end Papers.arxiv_2012_08966

end
