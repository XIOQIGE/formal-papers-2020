module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohit Pandey, "The mean and variance in
   coupons required to complete a collection", arXiv:2003.04720 (v1),
   https://arxiv.org/abs/2003.04720v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_04720.PoissonEmbedding
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Notation

import Papers.arxiv_2003_04720.GeometricSum
import Papers.arxiv_2003_04720.MaxMins
import Papers.arxiv_2003_04720.Recurrence
import TauCeti.Probability.Moments.Mixture
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional Variance, General Variance Formula, and Uniform Moments via Poisson Embedding

This module formalizes the second half of Section 4 of
`coupon_collectors.tex` (lines 290–419), together with the general
unequal-probability variance formula (Theorem `\ref{thm:p4}`, lines 105–113), the
binomial-harmonic summation proposition, the source discrepancy counterexamples in these
sections, and
concrete `n = 2` symmetric and asymmetric non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_2003_04720.integral_poissonTotalTime_eq_integral_collectionTime`,
  `Papers.arxiv_2003_04720.condExp_poissonTotalTime`:
  conditional expectation $\mathbb{E}[X \mid N] = N$ and equality of expectations
  $\mathbb{E}[X] = \mathbb{E}[N]$ for $X = \mathrm{poissonTotalTime}$ and
  $N = \mathrm{collectionTime}$.
* `Papers.arxiv_2003_04720.variance_poissonTotalTime_eq`,
  `Papers.arxiv_2003_04720.integral_condVar_poissonTotalTime`,
  `Papers.arxiv_2003_04720.variance_collectionTime_eq_integral_sq_poissonTotalTime`:
  law of total variance decomposition $\mathrm{Var}(X) = \mathbb{E}[N] + \mathrm{Var}(N)$,
  expected conditional variance $\mathbb{E}[\mathrm{Var}(X \mid N)] = \mathbb{E}[N]$, and
  second-moment identity $\mathrm{Var}(N) = \mathbb{E}[X^2] - \mathbb{E}[N] - \mathbb{E}[N]^2$.
* `Papers.arxiv_2003_04720.variance_collectionTime_eq_alternating_sum`,
  `Papers.arxiv_2003_04720.variance_collectionTime_eq_alternating_sum_card`:
  repaired general unequal-probability variance formula (including the factor of `2` on the
  squared-reciprocal alternating sum and strict positivity `p.weights j > 0`), both over nonempty
  subsets and grouped by subset cardinality.
* `Papers.arxiv_2003_04720.integral_poissonTotalTime_uniform`,
  `Papers.arxiv_2003_04720.alternating_binomial_reciprocal_eq`,
  `Papers.arxiv_2003_04720.integral_sq_poissonTotalTime_uniform`,
  `Papers.arxiv_2003_04720.variance_collectionTime_uniform_via_poisson`,
  `Papers.arxiv_2003_04720.uniform_mean_and_variance_consistent`:
  binomial-harmonic proposition for arbitrary order $r \ge 0$, uniform first and second moments
  of `poissonTotalTime`, closed-form uniform variance $n^2 H_{n,2} - n H_n$, and cross-check
  with the geometric-sum and state-recurrence derivations.
* `Papers.arxiv_2003_04720.thm_p4_unmultiplied_ne`,
  `Papers.arxiv_2003_04720.eq_gen_expectn_counterexample`,
  `Papers.arxiv_2003_04720.alternating_binomial_reciprocal_strict_ne`:
  counterexamples witnessing the source discrepancies in Theorem `\ref{thm:p4}`, Eq.
  `\ref{gen_expectn}`,
  Proposition / Eq. `\ref{binom_sum}`, and Eq. `\ref{final_var}`.
* `Papers.arxiv_2003_04720.asymmetricTwoSimplex`,
  `Papers.arxiv_2003_04720.asymmetricTwoSimplex_pos`,
  `Papers.arxiv_2003_04720.integral_collectionTime_asymmetricTwo`,
  `Papers.arxiv_2003_04720.variance_collectionTime_asymmetricTwo`,
  `Papers.arxiv_2003_04720.variance_collectionTime_uniform_two`:
  joint intended-domain non-vacuity witnesses at `n = 2` for both symmetric `(1/2, 1/2)` and
  asymmetric `(1/3, 2/3)` coupon distributions.

## Source correspondence

* `coupon_collectors.tex`:
  * Repaired Theorem `\ref{thm:p4}` (lines 105–113) and Eq. `\ref{final_var}` (lines 390–394):
    `variance_collectionTime_eq_alternating_sum`,
    `variance_collectionTime_eq_alternating_sum_card`.
  * Uniform expectation via Poisson embedding (lines 290–298 and 336–337):
    `integral_poissonTotalTime_uniform`.
  * Binomial-harmonic Proposition and Eq. `\ref{binom_sum}` (lines 303–334):
    `alternating_binomial_reciprocal_eq`.
  * Conditional expectation $\mathbb{E}[X \mid N] = N$ and $\mathbb{E}[X] = \mathbb{E}[N]$
    (lines 339–352): `condExp_poissonTotalTime`,
    `integral_poissonTotalTime_eq_integral_collectionTime`.
  * Law of total variance and Eq. `\ref{gen_var}` (lines 366–387):
    `variance_poissonTotalTime_eq`, `integral_condVar_poissonTotalTime`,
    `variance_collectionTime_eq_integral_sq_poissonTotalTime`.
  * Uniform second moment and variance via Poisson embedding (lines 396–418, Eq. `\ref{e_xsq}`
    and Eq. `\ref{e_xsq_soln}`): `integral_sq_poissonTotalTime_uniform`,
    `variance_collectionTime_uniform_via_poisson`, `uniform_mean_and_variance_consistent`.

## Formalization Notes

* In `coupon_collectors.tex` (Theorem `\ref{thm:p4}`, lines
  107–111, and Eq. `\ref{final_var}`, lines 390–394), substituting Eq. `\ref{e_xsq_gen}` (which
  gives $E(X^2)/2$) into Eq. `\ref{gen_var}` omits the factor of `2` in front of the
  squared-reciprocal alternating sum; at `n = 2` with `uniformSimplex 2`, the unmultiplied
  expression evaluates to `-5` instead of `2 = Var(N)` (`thm_p4_unmultiplied_ne`).
* Eq. `\ref{gen_expectn}` (line 297) writes `(-1)^k` instead of `(-1)^{k-1}` and omits the
  leading factor `n`; at `n = 2`, the stated sum evaluates to `-3 / 2` instead of `3`
  (`eq_gen_expectn_counterexample`).
* The binomial-harmonic Proposition (line 305) and Eq. `\ref{binom_sum}` (line 332) write strict
  index inequalities $1 \le i_1 < i_2 < \dots < i_r \le n$ instead of nondecreasing inequalities
  $1 \le i_1 \le i_2 \le \dots \le i_r \le n$; at `n = 2, r = 2`, the strict sum evaluates to
  `1 / 2` instead of `7 / 4` (`alternating_binomial_reciprocal_strict_ne`).
-/

@[expose] public section

open Convexity Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2003_04720

/-! ### Inter-Arrival Coordinate Moments and Slice Integrals -/

private lemma hasLaw_eval_expInterArrivalMeasure (i : ℕ) :
    HasLaw (fun e : ℕ → ℝ => e i) (expMeasure 1) expInterArrivalMeasure := by
  have _ : ∀ _ : ℕ, IsProbabilityMeasure (expMeasure 1) :=
    fun _ => isProbabilityMeasure_expMeasure one_pos
  refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
  rw [expInterArrivalMeasure_def]
  exact @Measure.infinitePi_map_eval ℕ (fun _ => ℝ) _ (fun _ => expMeasure 1)
    (fun _ => isProbabilityMeasure_expMeasure one_pos) i

private lemma memLp_eval_expInterArrivalMeasure (i : ℕ) :
    MemLp (fun e : ℕ → ℝ => e i) 2 expInterArrivalMeasure := by
  have hid : MemLp id 2 (expMeasure 1) := TauCeti.Probability.memLp_id_expMeasure one_pos
  rw [← (hasLaw_eval_expInterArrivalMeasure i).map_eq] at hid
  exact (memLp_map_measure_iff aestronglyMeasurable_id
    (hasLaw_eval_expInterArrivalMeasure i).aemeasurable).mp hid

private lemma integrable_eval_expInterArrivalMeasure (i : ℕ) :
    Integrable (fun e : ℕ → ℝ => e i) expInterArrivalMeasure :=
  (memLp_eval_expInterArrivalMeasure i).integrable one_le_two

private lemma integral_eval_expInterArrivalMeasure (i : ℕ) :
    ∫ e : ℕ → ℝ, e i ∂expInterArrivalMeasure = 1 := by
  have hmap : ∫ x : ℝ, id x ∂expMeasure 1 = ∫ e : ℕ → ℝ, e i ∂expInterArrivalMeasure := by
    rw [← (hasLaw_eval_expInterArrivalMeasure i).map_eq,
      integral_map (hasLaw_eval_expInterArrivalMeasure i).aemeasurable
        aestronglyMeasurable_id]
    rfl
  rw [← hmap]
  simp

private lemma variance_eval_expInterArrivalMeasure (i : ℕ) :
    variance (fun e : ℕ → ℝ => e i) expInterArrivalMeasure = 1 := by
  rw [← variance_id_map (measurable_pi_apply i).aemeasurable,
    (hasLaw_eval_expInterArrivalMeasure i).map_eq,
    TauCeti.Probability.variance_id_expMeasure one_pos, one_pow, inv_one]

private lemma memLp_poissonTotalTime_snd {n : ℕ} (ω : ℕ → Fin n) :
    MemLp (fun e : ℕ → ℝ => poissonTotalTime (ω, e)) 2 expInterArrivalMeasure := by
  have hsum_eq : (∑ i ∈ Finset.range (collectionTime ω), fun e : ℕ → ℝ => e i) =
      fun e : ℕ → ℝ => poissonTotalTime (ω, e) := by
    ext e
    simp [poissonTotalTime_def]
  rw [← hsum_eq]
  exact memLp_finsetSum' (Finset.range (collectionTime ω)) fun i _ =>
    memLp_eval_expInterArrivalMeasure i

private lemma integral_poissonTotalTime_snd {n : ℕ} (ω : ℕ → Fin n) :
    ∫ e : ℕ → ℝ, poissonTotalTime (ω, e) ∂expInterArrivalMeasure = (collectionTime ω : ℝ) := by
  simp only [poissonTotalTime_def]
  rw [integral_finsetSum (Finset.range (collectionTime ω)) fun i _ =>
    integrable_eval_expInterArrivalMeasure i]
  simp [integral_eval_expInterArrivalMeasure]

private lemma variance_poissonTotalTime_snd {n : ℕ} (ω : ℕ → Fin n) :
    variance (fun e : ℕ → ℝ => poissonTotalTime (ω, e)) expInterArrivalMeasure =
      (collectionTime ω : ℝ) := by
  have hindep : iIndepFun (fun (i : ℕ) (e : ℕ → ℝ) => e i) expInterArrivalMeasure := by
    rw [expInterArrivalMeasure_def]
    exact @TauCeti.Probability.iIndepFun_eval_infinitePi ℕ (fun _ => ℝ) _
      (fun _ => expMeasure 1) (fun _ => isProbabilityMeasure_expMeasure one_pos)
  have hsum_eq : (fun e : ℕ → ℝ => poissonTotalTime (ω, e)) =
      ∑ i ∈ Finset.range (collectionTime ω), fun e : ℕ → ℝ => e i := by
    ext e
    simp [poissonTotalTime_def]
  rw [hsum_eq, IndepFun.variance_sum
    (fun i _ => memLp_eval_expInterArrivalMeasure i)
    (fun i _ j _ hij => hindep.indepFun hij)]
  simp [variance_eval_expInterArrivalMeasure]

/-! ### Conditional Expectation, Conditional Variance, and Law of Total Variance -/

/-- **Conditional expectation of the continuous-time total collection time given the discrete
coupon count.** Conditioning `poissonTotalTime` on the sigma-algebra generated by
`collectionTime z.1` yields `(collectionTime z.1 : ℝ)` almost surely under `poissonCouponLaw p`. -/
theorem condExp_poissonTotalTime {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    (hp : ∀ j : Fin n, 0 < p.weights j) :
    let mN : MeasurableSpace ((ℕ → Fin n) × (ℕ → ℝ)) :=
      MeasurableSpace.comap (fun z : (ℕ → Fin n) × (ℕ → ℝ) => collectionTime z.1) inferInstance
    (poissonCouponLaw p)[poissonTotalTime | mN] =ᵐ[poissonCouponLaw p]
      fun z => (collectionTime z.1 : ℝ) := by
  have hfN : Measurable (fun z : (ℕ → Fin n) × (ℕ → ℝ) => collectionTime z.1) :=
    (measurable_collectionTime n).comp measurable_fst
  have hmN : MeasurableSpace.comap
      (fun z : (ℕ → Fin n) × (ℕ → ℝ) => collectionTime z.1) inferInstance ≤
      Prod.instMeasurableSpace :=
    hfN.comap_le
  let g : (ℕ → Fin n) × (ℕ → ℝ) → ℝ := fun z => (collectionTime z.1 : ℝ)
  have hfst : (poissonCouponLaw p).map Prod.fst = couponLaw p := by
    rw [poissonCouponLaw_def, Measure.map_fst_prod, measure_univ, one_smul]
  have hint_map : Integrable (fun ω : ℕ → Fin n => (collectionTime ω : ℝ))
      ((poissonCouponLaw p).map Prod.fst) := by
    simpa [hfst] using integrable_collectionTime p hp
  have hg_int : Integrable g (poissonCouponLaw p) :=
    (integrable_map_measure hint_map.aestronglyMeasurable measurable_fst.aemeasurable).mp hint_map
  have hset_eq : ∀ t : Set ℕ, MeasurableSet t →
      ∫ z in (fun z : (ℕ → Fin n) × (ℕ → ℝ) => collectionTime z.1) ⁻¹' t,
        g z ∂poissonCouponLaw p =
      ∫ z in (fun z : (ℕ → Fin n) × (ℕ → ℝ) => collectionTime z.1) ⁻¹' t,
        poissonTotalTime z ∂poissonCouponLaw p := by
    intro t ht
    have hpre : (fun z : (ℕ → Fin n) × (ℕ → ℝ) => collectionTime z.1) ⁻¹' t =
        (collectionTime ⁻¹' t) ×ˢ (Set.univ : Set (ℕ → ℝ)) := by
      ext ⟨ω, e⟩
      simp
    rw [hpre, poissonCouponLaw_def,
      setIntegral_prod g hg_int.integrableOn,
      setIntegral_prod poissonTotalTime (integrable_poissonTotalTime p hp).integrableOn]
    refine setIntegral_congr_fun (measurable_collectionTime n ht) fun ω _ => ?_
    simp only [Measure.restrict_univ]
    have hg_const : ∫ _e : ℕ → ℝ, g (ω, _e) ∂expInterArrivalMeasure = (collectionTime ω : ℝ) := by
      simp [g]
    rw [hg_const, integral_poissonTotalTime_snd ω]
  intro mN
  have hg_meas : @Measurable _ _ mN inferInstance g :=
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp (Measurable.of_comap_le le_rfl)
  have hgm : AEStronglyMeasurable[mN] g (poissonCouponLaw p) :=
    hg_meas.stronglyMeasurable.aestronglyMeasurable
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmN (integrable_poissonTotalTime p hp)
    (fun s _ _ => hg_int.integrableOn) ?_ hgm).symm
  intro s hs _
  obtain ⟨t, ht, rfl⟩ := hs
  exact hset_eq t ht

/-- **Equality of expectations for continuous-time and discrete collection times.** When all
coupon weights are strictly positive, `(poissonCouponLaw p)[poissonTotalTime]` equals
`(couponLaw p)[fun ω => (collectionTime ω : ℝ)]`. -/
theorem integral_poissonTotalTime_eq_integral_collectionTime {n : ℕ}
    (p : StdSimplex ℝ≥0 (Fin n)) (hp : ∀ j : Fin n, 0 < p.weights j) :
    (poissonCouponLaw p)[poissonTotalTime] =
      (couponLaw p)[fun ω => (collectionTime ω : ℝ)] := by
  have hmN : MeasurableSpace.comap
      (fun z : (ℕ → Fin n) × (ℕ → ℝ) => collectionTime z.1) inferInstance ≤
      Prod.instMeasurableSpace :=
    ((measurable_collectionTime n).comp measurable_fst).comap_le
  have hcond := integral_congr_ae (condExp_poissonTotalTime p hp)
  rw [integral_condExp hmN] at hcond
  have hfst : (poissonCouponLaw p).map Prod.fst = couponLaw p := by
    rw [poissonCouponLaw_def, Measure.map_fst_prod, measure_univ, one_smul]
  have hint : Integrable (fun ω : ℕ → Fin n => (collectionTime ω : ℝ))
      ((poissonCouponLaw p).map Prod.fst) := by
    simpa [hfst] using integrable_collectionTime p hp
  have hmap : (poissonCouponLaw p)[fun z => (collectionTime z.1 : ℝ)] =
      (couponLaw p)[fun ω => (collectionTime ω : ℝ)] := by
    rw [← integral_map measurable_fst.aemeasurable hint.aestronglyMeasurable, hfst]
  exact hcond.trans hmap

/-- **Variance decomposition of the continuous-time collection time.** Under `poissonCouponLaw p`
with strictly positive coupon weights,
$$\mathrm{Var}(X) = \mathbb{E}[N] + \mathrm{Var}(N).$$ -/
theorem variance_poissonTotalTime_eq {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    (hp : ∀ j : Fin n, 0 < p.weights j) :
    variance poissonTotalTime (poissonCouponLaw p) =
      (couponLaw p)[fun ω => (collectionTime ω : ℝ)] +
        variance (fun ω => (collectionTime ω : ℝ)) (couponLaw p) := by
  have hev := TauCeti.Probability.evariance_prod_eq
    (μ := couponLaw p) (π := expInterArrivalMeasure) (F := poissonTotalTime)
    (memLp_poissonTotalTime_two p hp)
  have hfst :
      (∫⁻ ω : ℕ → Fin n, evariance (fun e => poissonTotalTime (ω, e)) expInterArrivalMeasure
        ∂(couponLaw p)) =
      ENNReal.ofReal ((couponLaw p)[fun ω => (collectionTime ω : ℝ)]) := by
    have hcongr :
        (fun ω : ℕ → Fin n =>
          evariance (fun e => poissonTotalTime (ω, e)) expInterArrivalMeasure) =
        fun ω : ℕ → Fin n => ENNReal.ofReal (collectionTime ω : ℝ) := by
      ext ω
      rw [← ofReal_variance (memLp_poissonTotalTime_snd ω), variance_poissonTotalTime_snd ω]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (integrable_collectionTime p hp)
      (ae_of_all _ fun ω => Nat.cast_nonneg _)]
  have hsnd :
      evariance (fun ω => ∫ e, poissonTotalTime (ω, e) ∂expInterArrivalMeasure) (couponLaw p) =
      ENNReal.ofReal (variance (fun ω => (collectionTime ω : ℝ)) (couponLaw p)) := by
    have hfun : (fun ω : ℕ → Fin n => ∫ e, poissonTotalTime (ω, e) ∂expInterArrivalMeasure) =
        fun ω : ℕ → Fin n => (collectionTime ω : ℝ) :=
      funext integral_poissonTotalTime_snd
    rw [hfun, ← ofReal_variance (memLp_collectionTime_two p hp)]
  change evariance poissonTotalTime (poissonCouponLaw p) = _ at hev
  rw [← ofReal_variance (memLp_poissonTotalTime_two p hp), hfst, hsnd,
    ← ENNReal.ofReal_add (integral_nonneg fun ω => Nat.cast_nonneg _) (variance_nonneg _ _)]
    at hev
  have htoReal := congrArg ENNReal.toReal hev
  rwa [ENNReal.toReal_ofReal (variance_nonneg _ _),
    ENNReal.toReal_ofReal (add_nonneg (integral_nonneg fun ω => Nat.cast_nonneg _)
      (variance_nonneg _ _))] at htoReal

/-- **Expected conditional variance of the continuous-time collection time.** The expectation of
the conditional variance of `poissonTotalTime` given `collectionTime z.1` equals
`(couponLaw p)[fun ω => (collectionTime ω : ℝ)]`. -/
theorem integral_condVar_poissonTotalTime {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    (hp : ∀ j : Fin n, 0 < p.weights j) :
    let mN : MeasurableSpace ((ℕ → Fin n) × (ℕ → ℝ)) :=
      MeasurableSpace.comap (fun z : (ℕ → Fin n) × (ℕ → ℝ) => collectionTime z.1) inferInstance
    (∫ z, Var[poissonTotalTime; poissonCouponLaw p | mN] z ∂poissonCouponLaw p) =
      (couponLaw p)[fun ω => (collectionTime ω : ℝ)] := by
  have hmN : MeasurableSpace.comap
      (fun z : (ℕ → Fin n) × (ℕ → ℝ) => collectionTime z.1) inferInstance ≤
      Prod.instMeasurableSpace :=
    ((measurable_collectionTime n).comp measurable_fst).comap_le
  have hfst : (poissonCouponLaw p).map Prod.fst = couponLaw p := by
    rw [poissonCouponLaw_def, Measure.map_fst_prod, measure_univ, one_smul]
  have hae_meas : AEMeasurable (fun ω : ℕ → Fin n => (collectionTime ω : ℝ))
      ((poissonCouponLaw p).map Prod.fst) := by
    rw [hfst]
    exact (memLp_collectionTime_two p hp).aemeasurable
  have hvar_fst :
      Var[(fun z : (ℕ → Fin n) × (ℕ → ℝ) => (collectionTime z.1 : ℝ)); poissonCouponLaw p] =
        Var[fun ω => (collectionTime ω : ℝ); couponLaw p] := by
    change Var[(fun ω : ℕ → Fin n => (collectionTime ω : ℝ)) ∘ Prod.fst; poissonCouponLaw p] = _
    rw [← variance_map hae_meas measurable_fst.aemeasurable, hfst]
  intro mN
  have htot := ProbabilityTheory.integral_condVar_add_variance_condExp hmN
    (memLp_poissonTotalTime_two p hp)
  have hvar_cond :
      Var[(poissonCouponLaw p)[poissonTotalTime | mN]; poissonCouponLaw p] =
        Var[(fun z : (ℕ → Fin n) × (ℕ → ℝ) => (collectionTime z.1 : ℝ)); poissonCouponLaw p] :=
    variance_congr (condExp_poissonTotalTime p hp)
  rw [hvar_cond, hvar_fst, variance_poissonTotalTime_eq p hp] at htot
  change (∫ z, Var[poissonTotalTime; poissonCouponLaw p | mN] z ∂poissonCouponLaw p) +
      Var[fun ω => (collectionTime ω : ℝ); couponLaw p] =
    (couponLaw p)[fun ω => (collectionTime ω : ℝ)] +
      Var[fun ω => (collectionTime ω : ℝ); couponLaw p] at htot
  linarith

/-- **Discrete collection-time variance from the continuous-time second moment.** When all coupon
weights are strictly positive,
$$\mathrm{Var}(N) = \mathbb{E}[X^2] - \mathbb{E}[N] - \mathbb{E}[N]^2.$$ -/
theorem variance_collectionTime_eq_integral_sq_poissonTotalTime {n : ℕ}
    (p : StdSimplex ℝ≥0 (Fin n)) (hp : ∀ j : Fin n, 0 < p.weights j) :
    variance (fun ω => (collectionTime ω : ℝ)) (couponLaw p) =
      (poissonCouponLaw p)[fun z => poissonTotalTime z ^ 2] -
        (couponLaw p)[fun ω => (collectionTime ω : ℝ)] -
        (couponLaw p)[fun ω => (collectionTime ω : ℝ)] ^ 2 := by
  have h1 := variance_poissonTotalTime_eq p hp
  have h2 := variance_eq_sub (memLp_poissonTotalTime_two p hp)
  have h3 := integral_poissonTotalTime_eq_integral_collectionTime p hp
  change variance poissonTotalTime (poissonCouponLaw p) =
    (poissonCouponLaw p)[fun z => poissonTotalTime z ^ 2] -
      ((poissonCouponLaw p)[poissonTotalTime]) ^ 2 at h2
  rw [h3] at h2
  linarith

/-! ### General Unequal-Probability Variance Formula -/

private lemma sum_powerset_nonempty_eq_sum_powersetCard (n : ℕ) (f : Finset (Fin n) → ℝ) :
    (∑ S ∈ (Finset.univ.powerset.filter Finset.Nonempty).attach, f S.1) =
      ∑ k ∈ Finset.Icc 1 n, ∑ S ∈ Finset.univ.powersetCard k, f S := by
  classical
  rw [Finset.sum_attach (Finset.univ.powerset.filter Finset.Nonempty) f]
  have hpart : (Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty =
      (Finset.Icc 1 n).biUnion Finset.univ.powersetCard := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard]
    constructor
    · intro hS
      exact ⟨S.card, ⟨hS.card_pos, (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)⟩, rfl⟩
    · rintro ⟨k, ⟨hk1, _⟩, rfl⟩
      exact Finset.card_pos.mp (by omega)
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 n : Set ℕ)
      (Finset.univ : Finset (Fin n)).powersetCard := by
    intro j _ k _ hjk
    exact Finset.disjoint_left.mpr fun S hS1 hS2 => by
      rw [Finset.mem_powersetCard] at hS1 hS2
      exact hjk (hS1.2.symm.trans hS2.2)
  rw [hpart, Finset.sum_biUnion hdisj]

/-- **General variance formula for unequal coupon probabilities.** When every coupon type
`j : Fin n` has strictly positive probability `p.weights j > 0`,
$$\mathrm{Var}(N)
  = 2 \sum_{\emptyset \neq S \subseteq \mathrm{Fin}\,n}
      \frac{(-1)^{|S|-1}}{\left(\sum_{j \in S} p_j\right)^2}
    - \left(\sum_{\emptyset \neq S \subseteq \mathrm{Fin}\,n}
      \frac{(-1)^{|S|-1}}{\sum_{j \in S} p_j}\right)^2
    - \sum_{\emptyset \neq S \subseteq \mathrm{Fin}\,n}
      \frac{(-1)^{|S|-1}}{\sum_{j \in S} p_j}.$$ -/
theorem variance_collectionTime_eq_alternating_sum {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    (hp : ∀ j : Fin n, 0 < p.weights j) :
    variance (fun ω => (collectionTime ω : ℝ)) (couponLaw p) =
      2 * (∑ S ∈ (Finset.univ.powerset.filter Finset.Nonempty).attach,
        (-1 : ℝ) ^ (S.1.card - 1) / (∑ j ∈ S.1, (p.weights j : ℝ)) ^ 2) -
      (∑ S ∈ (Finset.univ.powerset.filter Finset.Nonempty).attach,
        (-1 : ℝ) ^ (S.1.card - 1) / ∑ j ∈ S.1, (p.weights j : ℝ)) ^ 2 -
      (∑ S ∈ (Finset.univ.powerset.filter Finset.Nonempty).attach,
        (-1 : ℝ) ^ (S.1.card - 1) / ∑ j ∈ S.1, (p.weights j : ℝ)) := by
  have _ := neZero_of_stdSimplex p
  rw [variance_collectionTime_eq_integral_sq_poissonTotalTime p hp,
    integral_sq_poissonTotalTime_eq p hp,
    integral_collectionTime_eq_alternating_sum p hp]
  ring

/-- **Cardinality-grouped general variance formula for unequal coupon probabilities.** When every
coupon type `j : Fin n` has strictly positive probability `p.weights j > 0`,
$$\mathrm{Var}(N)
  = 2 \sum_{k=1}^n (-1)^{k-1} \sum_{|S|=k} \left(\sum_{j \in S} p_j\right)^{-2}
    - \left(\sum_{k=1}^n (-1)^{k-1} \sum_{|S|=k} \left(\sum_{j \in S} p_j\right)^{-1}\right)^2
    - \sum_{k=1}^n (-1)^{k-1} \sum_{|S|=k} \left(\sum_{j \in S} p_j\right)^{-1}.$$ -/
theorem variance_collectionTime_eq_alternating_sum_card {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    (hp : ∀ j : Fin n, 0 < p.weights j) :
    variance (fun ω => (collectionTime ω : ℝ)) (couponLaw p) =
      2 * (∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) *
        ∑ S ∈ Finset.univ.powersetCard k, ((∑ j ∈ S, (p.weights j : ℝ)) ^ 2)⁻¹) -
      (∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) *
        ∑ S ∈ Finset.univ.powersetCard k, (∑ j ∈ S, (p.weights j : ℝ))⁻¹) ^ 2 -
      (∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) *
        ∑ S ∈ Finset.univ.powersetCard k, (∑ j ∈ S, (p.weights j : ℝ))⁻¹) := by
  rw [variance_collectionTime_eq_alternating_sum p hp]
  have hs2 :
      (∑ S ∈ (Finset.univ.powerset.filter Finset.Nonempty).attach,
        (-1 : ℝ) ^ (S.1.card - 1) / (∑ j ∈ S.1, (p.weights j : ℝ)) ^ 2) =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) *
        ∑ S ∈ Finset.univ.powersetCard k, ((∑ j ∈ S, (p.weights j : ℝ)) ^ 2)⁻¹ := by
    rw [sum_powerset_nonempty_eq_sum_powersetCard n
      (fun S => (-1 : ℝ) ^ (S.card - 1) / (∑ j ∈ S, (p.weights j : ℝ)) ^ 2)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [(Finset.mem_powersetCard.mp hS).2, div_eq_mul_inv]
  have hs1 :
      (∑ S ∈ (Finset.univ.powerset.filter Finset.Nonempty).attach,
        (-1 : ℝ) ^ (S.1.card - 1) / ∑ j ∈ S.1, (p.weights j : ℝ)) =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) *
        ∑ S ∈ Finset.univ.powersetCard k, (∑ j ∈ S, (p.weights j : ℝ))⁻¹ := by
    rw [sum_powerset_nonempty_eq_sum_powersetCard n
      (fun S => (-1 : ℝ) ^ (S.card - 1) / ∑ j ∈ S, (p.weights j : ℝ))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [(Finset.mem_powersetCard.mp hS).2, div_eq_mul_inv]
  rw [hs2, hs1]

/-! ### Uniform Specializations and Binomial-Harmonic Proposition -/

private lemma sum_powersetCard_uniform_inv (n k : ℕ) [NeZero n] :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (∑ j ∈ S, ((uniformSimplex n).weights j : ℝ))⁻¹) =
    (Nat.choose n k : ℝ) * ((n : ℝ) / (k : ℝ)) := by
  have hconst : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (∑ j ∈ S, ((uniformSimplex n).weights j : ℝ))⁻¹ = (n : ℝ) / (k : ℝ) := by
    intro S hS
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hsum : (∑ j ∈ S, ((uniformSimplex n).weights j : ℝ)) = (k : ℝ) / (n : ℝ) := by
      simp [uniformSimplex_weights, Finset.sum_const, nsmul_eq_mul, hScard, div_eq_mul_inv]
    rw [hsum, inv_div]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma sum_powersetCard_uniform_inv_sq (n k : ℕ) [NeZero n] :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ((∑ j ∈ S, ((uniformSimplex n).weights j : ℝ)) ^ 2)⁻¹) =
    (Nat.choose n k : ℝ) * ((n : ℝ) ^ 2 / (k : ℝ) ^ 2) := by
  have hconst : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ((∑ j ∈ S, ((uniformSimplex n).weights j : ℝ)) ^ 2)⁻¹ = (n : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
    intro S hS
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hsum : (∑ j ∈ S, ((uniformSimplex n).weights j : ℝ)) = (k : ℝ) / (n : ℝ) := by
      simp [uniformSimplex_weights, Finset.sum_const, nsmul_eq_mul, hScard, div_eq_mul_inv]
    rw [hsum, div_pow, inv_div]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Expected continuous-time collection time under uniform coupon probabilities.** For every
`n ≥ 1`, `(poissonCouponLaw (uniformSimplex n))[poissonTotalTime] = n * H_n`. -/
theorem integral_poissonTotalTime_uniform (n : ℕ) [NeZero n] :
    (poissonCouponLaw (uniformSimplex n))[poissonTotalTime] = (n : ℝ) * harmonic n := by
  have hp : ∀ j : Fin n, 0 < (uniformSimplex n).weights j := fun _ => by
    simp [NeZero.pos n]
  rw [integral_poissonTotalTime_eq (uniformSimplex n) hp,
    sum_powerset_nonempty_eq_sum_powersetCard n
      (fun S => (-1 : ℝ) ^ (S.card - 1) / ∑ j ∈ S, ((uniformSimplex n).weights j : ℝ))]
  have hterm :
      (∑ k ∈ Finset.Icc 1 n, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (-1 : ℝ) ^ (S.card - 1) / ∑ j ∈ S, ((uniformSimplex n).weights j : ℝ)) =
      (n : ℝ) * ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ (k - 1) * (Nat.choose n k : ℝ) / (k : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hinner :
        (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (-1 : ℝ) ^ (S.card - 1) / ∑ j ∈ S, ((uniformSimplex n).weights j : ℝ)) =
        (-1 : ℝ) ^ (k - 1) * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (∑ j ∈ S, ((uniformSimplex n).weights j : ℝ))⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [(Finset.mem_powersetCard.mp hS).2, div_eq_mul_inv]
    rw [hinner, sum_powersetCard_uniform_inv n k]
    ring
  rw [hterm, Harmonic.sum_neg_one_pow_mul_choose_div_eq_harmonic]

/-- **Alternating binomial-harmonic summation identity of arbitrary order.** For all integers
`n ≥ 1` and `r ≥ 0`,
$$\sum_{k=1}^n (-1)^{k-1} \frac{\binom{n}{k}}{k^r}
  = \sum_{1 \le i_1 \le i_2 \le \dots \le i_r \le n} \frac{1}{i_1 i_2 \cdots i_r}.$$ -/
theorem alternating_binomial_reciprocal_eq {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (Nat.choose n k : ℝ) / (k : ℝ) ^ r) =
      ∑ f ∈ Harmonic.nondecreasingIccTuples n r, ∏ j : Fin r, (f j : ℝ)⁻¹ :=
  Harmonic.sum_neg_one_pow_mul_choose_div_pow_real hn r

/-- **Second moment of the continuous-time collection time under uniform coupon probabilities.**
For every `n ≥ 1`,
$$\mathbb{E}[X^2] = 2 n^2 \sum_{j=1}^n \sum_{k=1}^j \frac{1}{jk}.$$ -/
theorem integral_sq_poissonTotalTime_uniform (n : ℕ) [NeZero n] :
    (poissonCouponLaw (uniformSimplex n))[fun z => poissonTotalTime z ^ 2] =
      2 * (n : ℝ) ^ 2 * ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 j, ((j * k : ℕ) : ℝ)⁻¹ := by
  have hp : ∀ j : Fin n, 0 < (uniformSimplex n).weights j := fun _ => by
    simp [NeZero.pos n]
  rw [integral_sq_poissonTotalTime_eq (uniformSimplex n) hp,
    sum_powerset_nonempty_eq_sum_powersetCard n
      (fun S => (-1 : ℝ) ^ (S.card - 1) / (∑ j ∈ S, ((uniformSimplex n).weights j : ℝ)) ^ 2)]
  have hterm :
      (∑ k ∈ Finset.Icc 1 n, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (-1 : ℝ) ^ (S.card - 1) / (∑ j ∈ S, ((uniformSimplex n).weights j : ℝ)) ^ 2) =
      (n : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ (k - 1) * (Nat.choose n k : ℝ) / (k : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hinner :
        (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (-1 : ℝ) ^ (S.card - 1) / (∑ j ∈ S, ((uniformSimplex n).weights j : ℝ)) ^ 2) =
        (-1 : ℝ) ^ (k - 1) * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ((∑ j ∈ S, ((uniformSimplex n).weights j : ℝ)) ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [(Finset.mem_powersetCard.mp hS).2, div_eq_mul_inv]
    rw [hinner, sum_powersetCard_uniform_inv_sq n k]
    ring
  rw [hterm, Harmonic.sum_neg_one_pow_mul_choose_div_sq_eq, ← mul_assoc]

/-- **Variance of the uniform coupon collection time via the Poisson embedding.** For every
`n ≥ 1`,
$$\mathrm{Var}(N) = n^2 H_{n,2} - n H_n.$$ -/
theorem variance_collectionTime_uniform_via_poisson (n : ℕ) [NeZero n] :
    variance (fun ω => (collectionTime ω : ℝ)) (couponLaw (uniformSimplex n)) =
      (n : ℝ) ^ 2 * Harmonic.genHarmonic n 2 - (n : ℝ) * harmonic n := by
  have hp : ∀ j : Fin n, 0 < (uniformSimplex n).weights j := fun _ => by
    simp [NeZero.pos n]
  have hmean : (couponLaw (uniformSimplex n))[fun ω => (collectionTime ω : ℝ)] =
      (n : ℝ) * harmonic n := by
    rw [← integral_poissonTotalTime_eq_integral_collectionTime (uniformSimplex n) hp,
      integral_poissonTotalTime_uniform n]
  rw [variance_collectionTime_eq_integral_sq_poissonTotalTime (uniformSimplex n) hp,
    integral_sq_poissonTotalTime_uniform n, hmean]
  have hid := Harmonic.two_mul_sum_Icc_inv_mul_eq n
  have hmul :
      2 * (n : ℝ) ^ 2 *
        (∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 j, ((j * k : ℕ) : ℝ)⁻¹) =
      (n : ℝ) ^ 2 * (Harmonic.genHarmonic n 2 + (harmonic n : ℝ) ^ 2) := by
    rw [← hid]
    ring
  rw [hmul]
  ring

/-- Consistency of the Poisson-embedding uniform expectation and variance formulas with the
geometric-sum and state-recurrence derivations. -/
theorem uniform_mean_and_variance_consistent (n : ℕ) [NeZero n] :
    (poissonCouponLaw (uniformSimplex n))[poissonTotalTime] =
      (couponLaw (uniformSimplex n))[fun ω => (collectionTime ω : ℝ)] ∧
    variance (fun ω => (collectionTime ω : ℝ)) (couponLaw (uniformSimplex n)) =
      (n : ℝ) ^ 2 * Harmonic.genHarmonic n 2 - (n : ℝ) * harmonic n := by
  refine ⟨?_, ?_⟩
  · rw [integral_poissonTotalTime_uniform n]
    simpa using (integral_remainingTime_zero (n := n)).symm
  · rw [variance_collectionTime_uniform_eq n]

/-! ### Joint Intended-Domain Non-Vacuity Witnesses (`n = 2`) -/

private lemma sum_powerset_nonempty_fin2 (f : Finset (Fin 2) → ℝ) :
    (∑ S ∈ (Finset.univ.powerset.filter Finset.Nonempty).attach, f S.1) =
      f {0} + f {1} + f {0, 1} := by
  rw [Finset.sum_attach (Finset.univ.powerset.filter Finset.Nonempty) f]
  have hpow : (Finset.univ.powerset.filter Finset.Nonempty : Finset (Finset (Fin 2))) =
      {{0}, {1}, {0, 1}} := by
    decide
  rw [hpow, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- Asymmetric probability simplex `(1 / 3, 2 / 3)` on `Fin 2`. -/
noncomputable def asymmetricTwoSimplex : StdSimplex ℝ≥0 (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm ![1 / 3, 2 / 3]
  nonneg := fun _ => bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    norm_num

@[simp]
lemma asymmetricTwoSimplex_weights_zero :
    asymmetricTwoSimplex.weights 0 = (1 / 3 : ℝ≥0) := by
  simp [asymmetricTwoSimplex]

@[simp]
lemma asymmetricTwoSimplex_weights_one :
    asymmetricTwoSimplex.weights 1 = (2 / 3 : ℝ≥0) := by
  simp [asymmetricTwoSimplex]

/-- Strict positivity of every weight in `asymmetricTwoSimplex`. -/
lemma asymmetricTwoSimplex_pos : ∀ j : Fin 2, 0 < asymmetricTwoSimplex.weights j := by
  intro j
  fin_cases j <;> norm_num

/-- **Asymmetric `n = 2` expectation witness.** Under `couponLaw asymmetricTwoSimplex` with
weights `(1 / 3, 2 / 3)`, the expected collection time equals `7 / 2`. -/
theorem integral_collectionTime_asymmetricTwo :
    (couponLaw asymmetricTwoSimplex)[fun ω => (collectionTime ω : ℝ)] = 7 / 2 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [integral_collectionTime_eq_alternating_sum asymmetricTwoSimplex asymmetricTwoSimplex_pos,
    sum_powerset_nonempty_fin2 (fun S =>
      (-1 : ℝ) ^ (S.card - 1) / ∑ j ∈ S, (asymmetricTwoSimplex.weights j : ℝ))]
  simp [Finset.sum_pair h01]
  norm_num

/-- **Asymmetric `n = 2` variance witness.** Under `couponLaw asymmetricTwoSimplex` with
weights `(1 / 3, 2 / 3)`, the variance of `collectionTime` equals `19 / 4`. -/
theorem variance_collectionTime_asymmetricTwo :
    variance (fun ω => (collectionTime ω : ℝ)) (couponLaw asymmetricTwoSimplex) = 19 / 4 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [variance_collectionTime_eq_alternating_sum asymmetricTwoSimplex asymmetricTwoSimplex_pos,
    sum_powerset_nonempty_fin2 (fun S =>
      (-1 : ℝ) ^ (S.card - 1) / (∑ j ∈ S, (asymmetricTwoSimplex.weights j : ℝ)) ^ 2),
    sum_powerset_nonempty_fin2 (fun S =>
      (-1 : ℝ) ^ (S.card - 1) / ∑ j ∈ S, (asymmetricTwoSimplex.weights j : ℝ))]
  simp [Finset.sum_pair h01]
  norm_num

/-- **Symmetric `n = 2` variance witness.** Under `couponLaw (uniformSimplex 2)`, the variance
of `collectionTime` equals `2`. -/
theorem variance_collectionTime_uniform_two :
    variance (fun ω => (collectionTime ω : ℝ)) (couponLaw (uniformSimplex 2)) = 2 := by
  rw [variance_collectionTime_uniform_via_poisson 2]
  have hgen2 : Harmonic.genHarmonic 2 2 = 5 / 4 := by
    have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [h2, Harmonic.genHarmonic_natCast 2 2, Finset.sum_Icc_succ_top (by decide),
      Finset.sum_Icc_succ_top (by decide)]
    norm_num
  have hh2 : (harmonic 2 : ℝ) = 3 / 2 := by
    norm_num [harmonic_succ]
  rw [hgen2, hh2]
  norm_num

/-! ### Source Discrepancy Counterexamples -/

/-- **Missing factor of `2` counterexample for the general variance formula.** At `n = 2` and
`p = uniformSimplex 2`, omitting the factor of `2` on the squared-reciprocal alternating sum
yields `-5 ≠ 2 = Var(collectionTime)`. -/
theorem thm_p4_unmultiplied_ne :
    let p := uniformSimplex 2
    variance (fun ω => (collectionTime ω : ℝ)) (couponLaw p) = 2 ∧
    ((∑ S ∈ (Finset.univ.powerset.filter Finset.Nonempty).attach,
        (-1 : ℝ) ^ (S.1.card - 1) / (∑ j ∈ S.1, (p.weights j : ℝ)) ^ 2) -
      (∑ S ∈ (Finset.univ.powerset.filter Finset.Nonempty).attach,
        (-1 : ℝ) ^ (S.1.card - 1) / ∑ j ∈ S.1, (p.weights j : ℝ)) ^ 2 -
      (∑ S ∈ (Finset.univ.powerset.filter Finset.Nonempty).attach,
        (-1 : ℝ) ^ (S.1.card - 1) / ∑ j ∈ S.1, (p.weights j : ℝ))) = -5 ∧
    ((∑ S ∈ (Finset.univ.powerset.filter Finset.Nonempty).attach,
        (-1 : ℝ) ^ (S.1.card - 1) / (∑ j ∈ S.1, (p.weights j : ℝ)) ^ 2) -
      (∑ S ∈ (Finset.univ.powerset.filter Finset.Nonempty).attach,
        (-1 : ℝ) ^ (S.1.card - 1) / ∑ j ∈ S.1, (p.weights j : ℝ)) ^ 2 -
      (∑ S ∈ (Finset.univ.powerset.filter Finset.Nonempty).attach,
        (-1 : ℝ) ^ (S.1.card - 1) / ∑ j ∈ S.1, (p.weights j : ℝ))) ≠
      variance (fun ω => (collectionTime ω : ℝ)) (couponLaw p) := by
  intro p
  have hvar : variance (fun ω => (collectionTime ω : ℝ)) (couponLaw p) = 2 :=
    variance_collectionTime_uniform_two
  have hunmult :
      ((∑ S ∈ (Finset.univ.powerset.filter Finset.Nonempty).attach,
          (-1 : ℝ) ^ (S.1.card - 1) / (∑ j ∈ S.1, (p.weights j : ℝ)) ^ 2) -
        (∑ S ∈ (Finset.univ.powerset.filter Finset.Nonempty).attach,
          (-1 : ℝ) ^ (S.1.card - 1) / ∑ j ∈ S.1, (p.weights j : ℝ)) ^ 2 -
        (∑ S ∈ (Finset.univ.powerset.filter Finset.Nonempty).attach,
          (-1 : ℝ) ^ (S.1.card - 1) / ∑ j ∈ S.1, (p.weights j : ℝ))) = -5 := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    rw [sum_powerset_nonempty_fin2 (fun S =>
        (-1 : ℝ) ^ (S.card - 1) / (∑ j ∈ S, (p.weights j : ℝ)) ^ 2),
      sum_powerset_nonempty_fin2 (fun S =>
        (-1 : ℝ) ^ (S.card - 1) / ∑ j ∈ S, (p.weights j : ℝ))]
    simp [p, Finset.sum_pair h01, uniformSimplex_weights]
    norm_num
  refine ⟨hvar, hunmult, ?_⟩
  rw [hvar, hunmult]
  norm_num

/-- **Sign and missing-factor counterexample for the uniform continuous-time expectation.** At
`n = 2`, the alternating sum with `(-1)^k` and no leading factor `n` equals `-3 / 2`, whereas
`(poissonCouponLaw (uniformSimplex 2))[poissonTotalTime] = 3`. -/
theorem eq_gen_expectn_counterexample :
    (∑ k ∈ Finset.Icc (1 : ℕ) 2, (-1 : ℝ) ^ k * (Nat.choose 2 k : ℝ) / (k : ℝ)) = -3 / 2 ∧
    (poissonCouponLaw (uniformSimplex 2))[poissonTotalTime] = 3 ∧
    (∑ k ∈ Finset.Icc (1 : ℕ) 2, (-1 : ℝ) ^ k * (Nat.choose 2 k : ℝ) / (k : ℝ)) ≠
      (poissonCouponLaw (uniformSimplex 2))[poissonTotalTime] := by
  have hlhs :
      (∑ k ∈ Finset.Icc (1 : ℕ) 2, (-1 : ℝ) ^ k * (Nat.choose 2 k : ℝ) / (k : ℝ)) = -3 / 2 := by
    rw [Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide)]
    norm_num
  have hrhs : (poissonCouponLaw (uniformSimplex 2))[poissonTotalTime] = 3 := by
    rw [integral_poissonTotalTime_uniform 2]
    have hh2 : (harmonic 2 : ℝ) = 3 / 2 := by
      norm_num [harmonic_succ]
    rw [hh2]
    norm_num
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

/-- **Strict-inequality sharpness counterexample for the binomial-harmonic identity.** At `n = 2`
and `r = 2`, the alternating binomial sum equals `7 / 4`, whereas restricting the right-hand side to
strictly increasing pairs `1 ≤ i₁ < i₂ ≤ 2` yields `1 / 2`. -/
theorem alternating_binomial_reciprocal_strict_ne :
    (∑ k ∈ Finset.Icc (1 : ℕ) 2, (-1 : ℝ) ^ (k - 1) * (Nat.choose 2 k : ℝ) / (k : ℝ) ^ 2) ≠
      ∑ f ∈ (Fintype.piFinset fun _ : Fin 2 => Finset.Icc (1 : ℕ) 2).filter StrictMono,
        ∏ j : Fin 2, (f j : ℝ)⁻¹ := by
  let lhsQ : ℚ :=
    ∑ k ∈ Finset.Icc (1 : ℕ) 2, (-1 : ℚ) ^ (k - 1) * (Nat.choose 2 k : ℚ) / (k : ℚ) ^ 2
  let rhsQ : ℚ :=
    ∑ f ∈ (Fintype.piFinset fun _ : Fin 2 => Finset.Icc (1 : ℕ) 2).filter StrictMono,
      ∏ j : Fin 2, (f j : ℚ)⁻¹
  have hlhs : (lhsQ : ℝ) =
      ∑ k ∈ Finset.Icc (1 : ℕ) 2, (-1 : ℝ) ^ (k - 1) * (Nat.choose 2 k : ℝ) / (k : ℝ) ^ 2 := by
    simp [lhsQ]
  have hrhs : (rhsQ : ℝ) =
      ∑ f ∈ (Fintype.piFinset fun _ : Fin 2 => Finset.Icc (1 : ℕ) 2).filter StrictMono,
        ∏ j : Fin 2, (f j : ℝ)⁻¹ := by
    simp [rhsQ]
  rw [← hlhs, ← hrhs]
  exact Rat.cast_injective.ne Harmonic.sum_neg_one_pow_mul_choose_div_sq_two_ne_strict

end Papers.arxiv_2003_04720
