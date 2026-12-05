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

public import Papers.arxiv_2003_04720.Model
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Independence.InfinitePi
public import TauCeti.Probability.Moments.LaplaceDeterminacy.Multivariate

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Relations

/-!
# Poisson Embedding and Exponential Hitting Times

This module formalizes the Poisson-process embedding of the coupon collector's problem from
`coupon_collectors.tex` (Section 4, lines 258–290 and 353–365).
Coupling the discrete coupon sequence `couponLaw p` with an independent i.i.d. sequence of
unit-rate exponential inter-arrival times `expInterArrivalMeasure` yields continuous-time coupon
first-arrival times `poissonFirstHit z j` and total collection time `poissonTotalTime z`.

## Main declarations

* `Papers.arxiv_2003_04720.expInterArrivalMeasure`,
  `Papers.arxiv_2003_04720.poissonCouponLaw`:
  the i.i.d. unit-rate exponential inter-arrival measure and the coupled product space
  `(couponLaw p).prod expInterArrivalMeasure`.
* `Papers.arxiv_2003_04720.poissonFirstHit`,
  `Papers.arxiv_2003_04720.poissonTotalTime`:
  continuous-time first-arrival time of coupon `j` and total collection time.
* `Papers.arxiv_2003_04720.neZero_of_stdSimplex`,
  `Papers.arxiv_2003_04720.univ_nonempty_of_stdSimplex`:
  any standard simplex on `Fin n` forces `NeZero n` and nonemptiness of `Finset.univ`.
* `Papers.arxiv_2003_04720.poissonTotalTime_eq_sup'_poissonFirstHit`:
  almost-sure pathwise representation of `poissonTotalTime` as the maximum of `poissonFirstHit`.
* `Papers.arxiv_2003_04720.poissonCouponLaw_map_head_tail`,
  `Papers.arxiv_2003_04720.integral_exp_neg_sum_poissonFirstHit`:
  shift-invariance decomposition and exact multivariate Laplace transform of `poissonFirstHit`.
* `Papers.arxiv_2003_04720.identDistrib_poissonFirstHit_pi`,
  `Papers.arxiv_2003_04720.iIndepFun_poissonFirstHit`,
  `Papers.arxiv_2003_04720.hasLaw_poissonFirstHit`,
  `Papers.arxiv_2003_04720.hasLaw_inf'_poissonFirstHit`:
  mutual independence and exponential laws `expMeasure (p.weights j)` of the hitting times
  and `expMeasure (∑ j ∈ S, p.weights j)` of nonempty subset minima.
* `Papers.arxiv_2003_04720.cdf_poissonTotalTime_eq`,
  `Papers.arxiv_2003_04720.measureReal_Ioi_poissonTotalTime_eq`,
  `Papers.arxiv_2003_04720.integral_poissonTotalTime_eq`,
  `Papers.arxiv_2003_04720.integral_sq_poissonTotalTime_eq`:
  cumulative distribution function, survival function, and alternating-sum formulas for the
  first and second moments of `poissonTotalTime`.

## Source correspondence

* `coupon_collectors.tex` (Section 4, lines 258–290 and 353–365).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level errata.
-/

@[expose] public section

open Convexity Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2003_04720

/-! ### Coupled Sample Space and Continuous-Time Hitting Times -/

/-- The canonical i.i.d. unit-rate exponential inter-arrival measure on `ℕ → ℝ`. -/
noncomputable def expInterArrivalMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => expMeasure 1)

/-- Defining equation for `expInterArrivalMeasure`. -/
lemma expInterArrivalMeasure_def :
    expInterArrivalMeasure = Measure.infinitePi (fun _ : ℕ => expMeasure 1) :=
  rfl

instance isProbabilityMeasure_expInterArrivalMeasure :
    IsProbabilityMeasure expInterArrivalMeasure := by
  have _ : ∀ _ : ℕ, IsProbabilityMeasure (expMeasure 1) :=
    fun _ => isProbabilityMeasure_expMeasure one_pos
  rw [expInterArrivalMeasure]
  infer_instance

/-- The coupled product probability measure `(couponLaw p).prod expInterArrivalMeasure` on
`(ℕ → Fin n) × (ℕ → ℝ)`. -/
noncomputable def poissonCouponLaw {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n)) :
    Measure ((ℕ → Fin n) × (ℕ → ℝ)) :=
  (couponLaw p).prod expInterArrivalMeasure

/-- Defining equation for `poissonCouponLaw`. -/
lemma poissonCouponLaw_def {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n)) :
    poissonCouponLaw p = (couponLaw p).prod expInterArrivalMeasure :=
  rfl

instance isProbabilityMeasure_poissonCouponLaw {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n)) :
    IsProbabilityMeasure (poissonCouponLaw p) := by
  rw [poissonCouponLaw]
  infer_instance

/-- Any standard simplex on `Fin n` forces `n ≠ 0`. -/
lemma neZero_of_stdSimplex {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n)) : NeZero n := by
  refine ⟨fun hn => ?_⟩
  subst hn
  have h := p.total_of_fintype
  simp at h

/-- Nonemptiness of `Finset.univ : Finset (Fin n)` deduced from `p : StdSimplex ℝ≥0 (Fin n)`. -/
lemma univ_nonempty_of_stdSimplex {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n)) :
    (Finset.univ : Finset (Fin n)).Nonempty :=
  Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero (neZero_of_stdSimplex p).ne⟩⟩

/-- Continuous-time arrival time of the first coupon of type `j` in the Poisson-embedded
coupon process. -/
noncomputable def poissonFirstHit {n : ℕ} (z : (ℕ → Fin n) × (ℕ → ℝ)) (j : Fin n) : ℝ :=
  ∑ i ∈ Finset.range (firstHit z.1 j), z.2 i

/-- Defining equation for `poissonFirstHit`. -/
lemma poissonFirstHit_def {n : ℕ} (z : (ℕ → Fin n) × (ℕ → ℝ)) (j : Fin n) :
    poissonFirstHit z j = ∑ i ∈ Finset.range (firstHit z.1 j), z.2 i :=
  rfl

/-- Continuous-time total arrival time required to collect all `n` coupon types in the
Poisson-embedded coupon process. -/
noncomputable def poissonTotalTime {n : ℕ} (z : (ℕ → Fin n) × (ℕ → ℝ)) : ℝ :=
  ∑ i ∈ Finset.range (collectionTime z.1), z.2 i

/-- Defining equation for `poissonTotalTime`. -/
lemma poissonTotalTime_def {n : ℕ} (z : (ℕ → Fin n) × (ℕ → ℝ)) :
    poissonTotalTime z = ∑ i ∈ Finset.range (collectionTime z.1), z.2 i :=
  rfl

private lemma measurable_sum_range_eval :
    Measurable (fun p : ℕ × (ℕ → ℝ) => ∑ i ∈ Finset.range p.1, p.2 i) := by
  intro s hs
  have hpre : (fun p : ℕ × (ℕ → ℝ) => ∑ i ∈ Finset.range p.1, p.2 i) ⁻¹' s =
      ⋃ k : ℕ, ({k} : Set ℕ) ×ˢ ((fun x : ℕ → ℝ => ∑ i ∈ Finset.range k, x i) ⁻¹' s) := by
    ext ⟨m, x⟩
    simp
  rw [hpre]
  refine MeasurableSet.iUnion fun k => (measurableSet_singleton k).prod ?_
  exact (Finset.measurable_sum (Finset.range k) fun i _ => measurable_pi_apply i) hs

private lemma measurableSet_firstHit_eq_succ {n : ℕ} (j : Fin n) (k : ℕ) :
    MeasurableSet {ω : ℕ → Fin n | firstHit ω j = k + 1} := by
  have heq : {ω : ℕ → Fin n | firstHit ω j = k + 1} =
      (⋂ r ∈ Finset.range k, ((fun ω : ℕ → Fin n => ω r) ⁻¹' ({j} : Set (Fin n))ᶜ)) ∩
        ((fun ω : ℕ → Fin n => ω k) ⁻¹' ({j} : Set (Fin n))) := by
    ext ω
    simp [firstHit_eq_subsetFirstHit, subsetFirstHit_eq_succ_iff]
  rw [heq]
  refine (Finset.measurableSet_biInter (Finset.range k) fun r _ => ?_).inter ?_
  · exact measurable_pi_apply r (measurableSet_singleton j).compl
  · exact measurable_pi_apply k (measurableSet_singleton j)

/-- Measurability of `firstHit · j` on `ℕ → Fin n`. -/
lemma measurable_firstHit {n : ℕ} (j : Fin n) :
    Measurable (fun ω : ℕ → Fin n => firstHit ω j) := by
  refine measurable_to_countable' fun m => ?_
  rcases m with _ | k
  · have hcompl : (fun ω : ℕ → Fin n => firstHit ω j) ⁻¹' {0} =
        (⋃ k : ℕ, {ω : ℕ → Fin n | firstHit ω j = k + 1})ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        not_exists]
      cases h : firstHit ω j <;> simp [h]
    rw [hcompl]
    exact MeasurableSet.compl (MeasurableSet.iUnion (measurableSet_firstHit_eq_succ j))
  · exact measurableSet_firstHit_eq_succ j k

private lemma measurableSet_allCollected_aux {n : ℕ} (m : ℕ) :
    MeasurableSet {ω : ℕ → Fin n | allCollected ω m} := by
  have heq : {ω : ℕ → Fin n | allCollected ω m} =
      ⋂ j : Fin n, ⋃ r ∈ Finset.range m, ((fun ω : ℕ → Fin n => ω r) ⁻¹' {j}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, allCollected_iff, mem_seenUpTo_iff, Set.mem_iInter,
      Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_preimage, Set.mem_singleton_iff]
  rw [heq]
  exact MeasurableSet.iInter fun j => (Finset.range m).measurableSet_biUnion
    fun r _ => measurable_pi_apply r (measurableSet_singleton j)

private lemma measurableSet_collectionTime_eq_succ_aux {n : ℕ} (k : ℕ) :
    MeasurableSet {ω : ℕ → Fin n | collectionTime ω = k + 1} := by
  classical
  have hset : {ω : ℕ → Fin n | collectionTime ω = k + 1} =
      {ω | allCollected ω (k + 1) ∧ ¬ allCollected ω k} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hcol
      have hex : ∃ m, allCollected ω m := by
        by_contra hno
        have h0 : collectionTime ω = 0 := dite_eq_right hno
        omega
      exact ⟨(collectionTime_le_iff hex (k + 1)).mp (by omega),
        mt (collectionTime_le_iff hex k).mpr (by omega)⟩
    · rintro ⟨hk1, hk0⟩
      have hex : ∃ m, allCollected ω m := ⟨k + 1, hk1⟩
      have hle : collectionTime ω ≤ k + 1 := (collectionTime_le_iff hex (k + 1)).mpr hk1
      have hnle : ¬ (collectionTime ω ≤ k) := mt (collectionTime_le_iff hex k).mp hk0
      omega
  rw [hset]
  exact (measurableSet_allCollected_aux (k + 1)).inter (measurableSet_allCollected_aux k).compl

/-- Measurability of `collectionTime` on `ℕ → Fin n`. -/
lemma measurable_collectionTime (n : ℕ) :
    Measurable (fun ω : ℕ → Fin n => collectionTime ω) := by
  refine measurable_to_countable' fun m => ?_
  rcases m with _ | k
  · have hcompl : (fun ω : ℕ → Fin n => collectionTime ω) ⁻¹' {0} =
        (⋃ k : ℕ, {ω : ℕ → Fin n | collectionTime ω = k + 1})ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        not_exists]
      cases h : collectionTime ω <;> simp [h]
    rw [hcompl]
    exact MeasurableSet.compl (MeasurableSet.iUnion measurableSet_collectionTime_eq_succ_aux)
  · exact measurableSet_collectionTime_eq_succ_aux k

/-- Measurability of `poissonFirstHit · j` on the coupled space. -/
@[fun_prop]
lemma measurable_poissonFirstHit {n : ℕ} (j : Fin n) :
    Measurable (fun z : (ℕ → Fin n) × (ℕ → ℝ) => poissonFirstHit z j) :=
  measurable_sum_range_eval.comp
    ((measurable_firstHit j).comp measurable_fst |>.prodMk measurable_snd)

/-- Measurability of `poissonTotalTime` on the coupled space. -/
@[fun_prop]
lemma measurable_poissonTotalTime (n : ℕ) :
    Measurable (fun z : (ℕ → Fin n) × (ℕ → ℝ) => poissonTotalTime z) :=
  measurable_sum_range_eval.comp
    ((measurable_collectionTime n).comp measurable_fst |>.prodMk measurable_snd)

/-- Under `expInterArrivalMeasure`, all inter-arrival times are almost surely strictly positive. -/
lemma ae_pos_expInterArrivalMeasure :
    ∀ᵐ e ∂expInterArrivalMeasure, ∀ i : ℕ, 0 < e i := by
  rw [ae_all_iff]
  intro i
  have hmap : expInterArrivalMeasure.map (fun e : ℕ → ℝ => e i) = expMeasure 1 := by
    rw [expInterArrivalMeasure]
    exact @Measure.infinitePi_map_eval ℕ (fun _ => ℝ) _ (fun _ => expMeasure 1)
      (fun _ => isProbabilityMeasure_expMeasure one_pos) i
  have hlaw : HasLaw (fun e : ℕ → ℝ => e i) (expMeasure 1) expInterArrivalMeasure :=
    ⟨(measurable_pi_apply i).aemeasurable, hmap⟩
  exact TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hlaw

/-- Under `poissonCouponLaw p`, every inter-arrival coordinate is almost surely strictly
positive. -/
lemma ae_pos_interArrivals {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n)) :
    ∀ᵐ z ∂poissonCouponLaw p, ∀ i : ℕ, 0 < z.2 i :=
  Measure.quasiMeasurePreserving_snd.ae ae_pos_expInterArrivalMeasure

/-- Under `poissonCouponLaw p`, all continuous-time hitting times `poissonFirstHit z j` are
almost surely nonnegative. -/
lemma ae_nonneg_poissonFirstHit {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n)) :
    ∀ᵐ z ∂poissonCouponLaw p, ∀ j : Fin n, 0 ≤ poissonFirstHit z j := by
  filter_upwards [ae_pos_interArrivals p] with z hz j
  exact Finset.sum_nonneg fun i _ => (hz i).le

/-- When coupon `j` has positive weight, `poissonFirstHit z j` is almost surely strictly
positive under `poissonCouponLaw p`. -/
lemma ae_pos_poissonFirstHit {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n)) {j : Fin n}
    (hj : 0 < p.weights j) :
    ∀ᵐ z ∂poissonCouponLaw p, 0 < poissonFirstHit z j := by
  have hjS : 0 < ∑ i ∈ ({j} : Finset (Fin n)), (p.weights i : ℝ) := by
    simpa using hj
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_one_le_subsetFirstHit p hjS),
    ae_pos_interArrivals p] with z h1 hz
  rw [← firstHit_eq_subsetFirstHit] at h1
  refine Finset.sum_pos' (fun i _ => (hz i).le) ⟨0, Finset.mem_range.mpr h1, hz 0⟩

/-- Under `poissonCouponLaw p`, `poissonTotalTime z` is almost surely nonnegative. -/
lemma ae_nonneg_poissonTotalTime {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n)) :
    ∀ᵐ z ∂poissonCouponLaw p, 0 ≤ poissonTotalTime z := by
  filter_upwards [ae_pos_interArrivals p] with z hz
  exact Finset.sum_nonneg fun i _ => (hz i).le

/-- When all coupon weights are strictly positive, `poissonTotalTime z` is almost surely
strictly positive under `poissonCouponLaw p`. -/
lemma ae_pos_poissonTotalTime {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    (hp : ∀ j : Fin n, 0 < p.weights j) :
    ∀ᵐ z ∂poissonCouponLaw p, 0 < poissonTotalTime z := by
  have _ := neZero_of_stdSimplex p
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_exists_hit p hp),
    ae_pos_interArrivals p] with z hω hz
  have h0_pos : 0 < firstHit z.1 (0 : Fin n) := by
    rw [firstHit_eq_subsetFirstHit, subsetFirstHit_pos_iff]
    simpa using hω (0 : Fin n)
  have hpos : 0 < collectionTime z.1 := by
    rw [collectionTime_eq_sup'_firstHit hω]
    exact lt_of_lt_of_le h0_pos
      (Finset.le_sup' (firstHit z.1) (Finset.mem_univ (0 : Fin n)))
  exact Finset.sum_pos' (fun i _ => (hz i).le) ⟨0, Finset.mem_range.mpr hpos, hz 0⟩

private lemma monotone_map_finset_sup' {ι α β : Type*} [LinearOrder α] [SemilatticeSup β]
    {f : α → β} (hf : Monotone f) (s : Finset ι) (hs : s.Nonempty) (g : ι → α) :
    f (s.sup' hs g) = s.sup' hs (fun i => f (g i)) := by
  apply le_antisymm
  · obtain ⟨i, hi, hsup⟩ := Finset.exists_mem_eq_sup' hs g
    rw [hsup]
    exact Finset.le_sup' (fun j => f (g j)) hi
  · exact Finset.sup'_le hs (fun j => f (g j)) fun i hi => hf (Finset.le_sup' g hi)

/-- Pathwise almost-sure identity expressing `poissonTotalTime z` as the maximum of the
per-coupon arrival times `poissonFirstHit z j`. -/
theorem poissonTotalTime_eq_sup'_poissonFirstHit {n : ℕ}
    (p : StdSimplex ℝ≥0 (Fin n)) (hp : ∀ j : Fin n, 0 < p.weights j) :
    ∀ᵐ z ∂poissonCouponLaw p,
      poissonTotalTime z =
        Finset.univ.sup' (univ_nonempty_of_stdSimplex p) (poissonFirstHit z) := by
  have _ := neZero_of_stdSimplex p
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_exists_hit p hp),
    ae_pos_interArrivals p] with z hω hz
  let F : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, z.2 i
  have hmono : Monotone F := fun a b hab =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun i _ _ => (hz i).le
  have hcol : collectionTime z.1 =
      Finset.univ.sup' (univ_nonempty_of_stdSimplex p) (firstHit z.1) :=
    collectionTime_eq_sup'_firstHit hω
  change F (collectionTime z.1) =
    Finset.univ.sup' (univ_nonempty_of_stdSimplex p) (fun j => F (firstHit z.1 j))
  rw [hcol]
  exact monotone_map_finset_sup' hmono Finset.univ (univ_nonempty_of_stdSimplex p) (firstHit z.1)

/-! ### One-Step Shift Recursion and Head-Tail Decomposition -/

/-- When the initial coupon draw equals `j`, the discrete first hit occurs at step `1`. -/
lemma firstHit_eq_one_of_head_eq {n : ℕ} {ω : ℕ → Fin n} {j : Fin n} (h : ω 0 = j) :
    firstHit ω j = 1 := by
  rw [firstHit_eq_subsetFirstHit, subsetFirstHit_eq_succ_iff]
  refine ⟨fun r hr => False.elim (Nat.not_lt_zero r hr), ?_⟩
  simpa using h

/-- When the initial coupon draw equals `j`, the continuous-time first arrival of `j` equals the
first inter-arrival time `e 0`. -/
lemma poissonFirstHit_eq_of_head_eq {n : ℕ} {ω : ℕ → Fin n} (e : ℕ → ℝ) {j : Fin n}
    (h : ω 0 = j) :
    poissonFirstHit (ω, e) j = e 0 := by
  simp [poissonFirstHit, firstHit_eq_one_of_head_eq h]

/-- When the initial coupon draw differs from `j` and `j` eventually appears, `firstHit` shifts
by `+ 1` along the tail sequence. -/
lemma firstHit_eq_succ_of_head_ne {n : ℕ} {ω : ℕ → Fin n} {j : Fin n}
    (h0 : ω 0 ≠ j) (hex : ∃ r, ω r = j) :
    firstHit ω j = firstHit (fun r => ω (r + 1)) j + 1 := by
  let ω' : ℕ → Fin n := fun r => ω (r + 1)
  have hex' : ∃ s, ω' s = j := by
    obtain ⟨r, hr⟩ := hex
    rcases r with _ | s
    · exact False.elim (h0 hr)
    · exact ⟨s, hr⟩
  have hpos : 1 ≤ firstHit ω' j := by
    rw [firstHit_eq_subsetFirstHit]
    refine Nat.succ_le_of_lt (subsetFirstHit_pos_iff.mpr ?_)
    obtain ⟨s, hs⟩ := hex'
    exact ⟨s, Finset.mem_singleton.mpr hs⟩
  obtain ⟨k, hk⟩ : ∃ k, firstHit ω' j = k + 1 :=
    ⟨firstHit ω' j - 1, (Nat.sub_add_cancel hpos).symm⟩
  have hk_spec : (∀ s < k, ω' s ≠ j) ∧ ω' k = j := by
    have h := hk
    rw [firstHit_eq_subsetFirstHit, subsetFirstHit_eq_succ_iff] at h
    simpa using h
  rw [hk, firstHit_eq_subsetFirstHit, subsetFirstHit_eq_succ_iff]
  refine ⟨fun r hr => ?_, ?_⟩
  · simp only [Finset.mem_singleton]
    rcases r with _ | s
    · exact h0
    · exact hk_spec.1 s (Nat.succ_lt_succ_iff.mp hr)
  · simpa using hk_spec.2

/-- When the initial coupon draw differs from `j` and `j` eventually appears, `poissonFirstHit`
decomposes as `e 0` plus the shifted arrival time. -/
lemma poissonFirstHit_eq_add_of_head_ne {n : ℕ} {ω : ℕ → Fin n} (e : ℕ → ℝ) {j : Fin n}
    (h0 : ω 0 ≠ j) (hex : ∃ r, ω r = j) :
    poissonFirstHit (ω, e) j =
      e 0 + poissonFirstHit (fun r => ω (r + 1), fun r => e (r + 1)) j := by
  rw [poissonFirstHit, firstHit_eq_succ_of_head_ne h0 hex, Finset.sum_range_succ', add_comm]
  rfl

private lemma infinitePi_const_map_head_tail {β : Type*} [MeasurableSpace β]
    (μ : Measure β) [IsProbabilityMeasure μ] :
    (Measure.infinitePi (fun _ : ℕ => μ)).map
        (fun x : ℕ → β => (x 0, fun r => x (r + 1))) =
      μ.prod (Measure.infinitePi fun _ : ℕ => μ) := by
  have hdisj : Disjoint (Set.range fun _ : Unit => (0 : ℕ)) (Set.range Nat.succ) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, rfl⟩ ⟨b, hb⟩
    exact Nat.succ_ne_zero b hb
  have hpair : (Measure.infinitePi (fun _ : ℕ => μ)).map
      (fun x : ℕ → β => (fun _ : Unit => x 0, fun r => x (r + 1))) =
      ((Measure.infinitePi (fun _ : ℕ => μ)).map fun x (_ : Unit) => x 0).prod
        (Measure.infinitePi fun _ : ℕ => μ) :=
    TauCeti.Probability.infinitePi_map_pair_comp
      (fun _ : ℕ => μ) Nat.succ_injective hdisj
  let φ₁ : (ℕ → β) → (Unit → β) × (ℕ → β) :=
    fun x => (fun _ : Unit => x 0, fun r => x (r + 1))
  let φ₂ : (Unit → β) × (ℕ → β) → β × (ℕ → β) :=
    Prod.map (fun f : Unit → β => f ()) id
  have hφ₁ : Measurable φ₁ :=
    (Measurable.of_eval fun _ => measurable_pi_apply 0).prodMk
      (Measurable.of_eval fun r => measurable_pi_apply (r + 1))
  have hφ₂ : Measurable φ₂ := (measurable_pi_apply ()).prodMap measurable_id
  have hmap := congrArg (Measure.map φ₂) hpair
  have hlhs : (Measure.infinitePi (fun _ : ℕ => μ)).map (φ₂ ∘ φ₁) =
      (Measure.infinitePi (fun _ : ℕ => μ)).map
        (fun x : ℕ → β => (x 0, fun r => x (r + 1))) := rfl
  rw [Measure.map_map hφ₂ hφ₁, hlhs] at hmap
  have hrhs : (((Measure.infinitePi (fun _ : ℕ => μ)).map fun x (_ : Unit) => x 0).prod
      (Measure.infinitePi fun _ : ℕ => μ)).map φ₂ =
      μ.prod (Measure.infinitePi fun _ : ℕ => μ) := by
    have hae1 : AEMeasurable (fun f : Unit → β => f ())
        ((Measure.infinitePi (fun _ : ℕ => μ)).map fun x (_ : Unit) => x 0) :=
      (measurable_pi_apply ()).aemeasurable
    have hae2 : AEMeasurable (id : (ℕ → β) → (ℕ → β))
        (Measure.infinitePi fun _ : ℕ => μ) :=
      measurable_id.aemeasurable
    have hm_eval : Measurable (fun f : Unit → β => f ()) := measurable_pi_apply ()
    have hm_const : Measurable (fun (x : ℕ → β) (_ : Unit) => x 0) :=
      Measurable.of_eval fun _ => measurable_pi_apply 0
    have h0 : ((Measure.infinitePi (fun _ : ℕ => μ)).map fun x (_ : Unit) => x 0).map
        (fun f : Unit → β => f ()) = μ := by
      rw [Measure.map_map hm_eval hm_const]
      exact Measure.infinitePi_map_eval (μ := fun _ : ℕ => μ) (0 : ℕ)
    rw [← Measure.map_prod_map_of_aemeasurable _ _ hae1 hae2, Measure.map_id, h0]
  exact hmap.trans hrhs

/-- Head-tail decomposition of `expInterArrivalMeasure`. -/
lemma expInterArrivalMeasure_map_head_tail :
    expInterArrivalMeasure.map (fun e : ℕ → ℝ => (e 0, fun r => e (r + 1))) =
      (expMeasure 1).prod expInterArrivalMeasure := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact infinitePi_const_map_head_tail (expMeasure 1)

private lemma prod_prod_prod_map_reassoc {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μa : Measure α) (μb : Measure β) (μc : Measure γ) (μd : Measure δ)
    [SFinite μa] [SFinite μb] [SFinite μc] [SFinite μd] :
    ((μa.prod μb).prod (μc.prod μd)).map
        (fun u : (α × β) × (γ × δ) => (u.1.1, (u.2.1, (u.1.2, u.2.2)))) =
      μa.prod (μc.prod (μb.prod μd)) := by
  let e₁ : (α × β) × (γ × δ) → α × (β × (γ × δ)) := MeasurableEquiv.prodAssoc
  have he₁ : ((μa.prod μb).prod (μc.prod μd)).map e₁ = μa.prod (μb.prod (μc.prod μd)) :=
    Measure.prodAssoc_prod
  let g₁ : β × (γ × δ) → (β × γ) × δ := MeasurableEquiv.prodAssoc.symm
  let g₂ : (β × γ) × δ → (γ × β) × δ := Prod.map Prod.swap id
  let g₃ : (γ × β) × δ → γ × (β × δ) := MeasurableEquiv.prodAssoc
  have hg₁ : (μb.prod (μc.prod μd)).map g₁ = (μb.prod μc).prod μd :=
    (measurePreserving_prodAssoc μb μc μd).symm.map_eq
  have hg₂ : ((μb.prod μc).prod μd).map g₂ = (μc.prod μb).prod μd := by
    rw [← Measure.map_prod_map_of_aemeasurable _ _
      measurable_swap.aemeasurable measurable_id.aemeasurable,
      Measure.prod_swap, Measure.map_id]
  have hg₃ : ((μc.prod μb).prod μd).map g₃ = μc.prod (μb.prod μd) :=
    Measure.prodAssoc_prod
  let g : β × (γ × δ) → γ × (β × δ) := g₃ ∘ g₂ ∘ g₁
  have hg_meas : Measurable g :=
    MeasurableEquiv.prodAssoc.measurable.comp
      ((measurable_swap.prodMap measurable_id).comp MeasurableEquiv.prodAssoc.symm.measurable)
  have hg_map : (μb.prod (μc.prod μd)).map g = μc.prod (μb.prod μd) := by
    rw [← Measure.map_map MeasurableEquiv.prodAssoc.measurable
        (measurable_swap.prodMap measurable_id |>.comp MeasurableEquiv.prodAssoc.symm.measurable),
      ← Measure.map_map (measurable_swap.prodMap measurable_id)
        MeasurableEquiv.prodAssoc.symm.measurable,
      hg₁, hg₂, hg₃]
  have hid_g : (μa.prod (μb.prod (μc.prod μd))).map (Prod.map id g) =
      μa.prod (μc.prod (μb.prod μd)) := by
    rw [← Measure.map_prod_map_of_aemeasurable _ _
      measurable_id.aemeasurable hg_meas.aemeasurable,
      Measure.map_id, hg_map]
  have hcomp : (fun u : (α × β) × (γ × δ) => (u.1.1, (u.2.1, (u.1.2, u.2.2)))) =
      Prod.map id g ∘ e₁ := by
    ext u <;> rfl
  rw [hcomp, ← Measure.map_map (measurable_id.prodMap hg_meas)
    MeasurableEquiv.prodAssoc.measurable, he₁, hid_g]

/-- Head-tail decomposition of `poissonCouponLaw p` separating the first draw and first
inter-arrival time from the shifted tail process. -/
lemma poissonCouponLaw_map_head_tail {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n)) :
    (poissonCouponLaw p).map
        (fun z : (ℕ → Fin n) × (ℕ → ℝ) =>
          (z.1 0, (z.2 0, (fun r => z.1 (r + 1), fun r => z.2 (r + 1))))) =
      (TauCeti.Probability.categoricalMeasure p).prod
        ((expMeasure 1).prod (poissonCouponLaw p)) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let φ₁ : (ℕ → Fin n) → Fin n × (ℕ → Fin n) := fun ω => (ω 0, fun r => ω (r + 1))
  let φ₂ : (ℕ → ℝ) → ℝ × (ℕ → ℝ) := fun e => (e 0, fun r => e (r + 1))
  have hφ₁ : Measurable φ₁ :=
    (measurable_pi_apply 0).prodMk (Measurable.of_eval fun r => measurable_pi_apply (r + 1))
  have hφ₂ : Measurable φ₂ :=
    (measurable_pi_apply 0).prodMk (Measurable.of_eval fun r => measurable_pi_apply (r + 1))
  have h1 : (couponLaw p).map φ₁ =
      (TauCeti.Probability.categoricalMeasure p).prod (couponLaw p) :=
    infinitePi_const_map_head_tail (TauCeti.Probability.categoricalMeasure p)
  have h2 : expInterArrivalMeasure.map φ₂ = (expMeasure 1).prod expInterArrivalMeasure :=
    expInterArrivalMeasure_map_head_tail
  have hprod : (poissonCouponLaw p).map (Prod.map φ₁ φ₂) =
      ((TauCeti.Probability.categoricalMeasure p).prod (couponLaw p)).prod
        ((expMeasure 1).prod expInterArrivalMeasure) := by
    rw [poissonCouponLaw, ← Measure.map_prod_map_of_aemeasurable _ _
      hφ₁.aemeasurable hφ₂.aemeasurable, h1, h2]
  let ψ : (Fin n × (ℕ → Fin n)) × (ℝ × (ℕ → ℝ)) →
      Fin n × (ℝ × ((ℕ → Fin n) × (ℕ → ℝ))) :=
    fun u => (u.1.1, (u.2.1, (u.1.2, u.2.2)))
  have hψ_meas : Measurable ψ := by
    dsimp [ψ]
    fun_prop
  have hψ_map : (((TauCeti.Probability.categoricalMeasure p).prod (couponLaw p)).prod
      ((expMeasure 1).prod expInterArrivalMeasure)).map ψ =
      (TauCeti.Probability.categoricalMeasure p).prod
        ((expMeasure 1).prod (poissonCouponLaw p)) :=
    prod_prod_prod_map_reassoc (TauCeti.Probability.categoricalMeasure p) (couponLaw p)
      (expMeasure 1) expInterArrivalMeasure
  have hcomp : (fun z : (ℕ → Fin n) × (ℕ → ℝ) =>
      (z.1 0, (z.2 0, (fun r => z.1 (r + 1), fun r => z.2 (r + 1))))) =
      ψ ∘ Prod.map φ₁ φ₂ := by
    ext z <;> rfl
  rw [hcomp, ← Measure.map_map hψ_meas (hφ₁.prodMap hφ₂), hprod, hψ_map]

/-! ### Multivariate Laplace Transform and Joint Exponential Law -/

private lemma integrable_exp_neg_sum_poissonFirstHit {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    (t : Fin n → ℕ) :
    Integrable (fun z => Real.exp (- ∑ j : Fin n, (t j : ℝ) * poissonFirstHit z j))
      (poissonCouponLaw p) := by
  refine Integrable.of_bound ?_ 1 ?_
  · fun_prop
  · filter_upwards [ae_nonneg_poissonFirstHit p] with z hz
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hz j)

private lemma sum_mul_poissonFirstHit_eq_shift {n : ℕ} {ω : ℕ → Fin n} (e : ℕ → ℝ)
    (hω : ∀ j : Fin n, ∃ r, ω r = j) (t : Fin n → ℕ) :
    (∑ j : Fin n, (t j : ℝ) * poissonFirstHit (ω, e) j) =
      (∑ j : Fin n, (t j : ℝ)) * e 0 +
        ∑ j : Fin n, (Function.update t (ω 0) 0 j : ℝ) *
          poissonFirstHit (fun r => ω (r + 1), fun r => e (r + 1)) j := by
  classical
  set j₀ := ω 0
  set z' : (ℕ → Fin n) × (ℕ → ℝ) := (fun r => ω (r + 1), fun r => e (r + 1))
  rw [← Finset.add_sum_erase Finset.univ
      (fun j => (t j : ℝ) * poissonFirstHit (ω, e) j) (Finset.mem_univ j₀),
    poissonFirstHit_eq_of_head_eq e rfl]
  have herase :
      (∑ j ∈ Finset.univ.erase j₀, (t j : ℝ) * poissonFirstHit (ω, e) j) =
        (∑ j ∈ Finset.univ.erase j₀, (t j : ℝ) * e 0) +
          ∑ j ∈ Finset.univ.erase j₀, (t j : ℝ) * poissonFirstHit z' j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjne : j₀ ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [poissonFirstHit_eq_add_of_head_ne e hjne (hω j), mul_add]
  have hT : (t j₀ : ℝ) * e 0 + ∑ j ∈ Finset.univ.erase j₀, (t j : ℝ) * e 0 =
      (∑ j : Fin n, (t j : ℝ)) * e 0 := by
    rw [← Finset.sum_mul, ← add_mul,
      Finset.add_sum_erase Finset.univ (fun j => (t j : ℝ)) (Finset.mem_univ j₀)]
  have hupd : (∑ j ∈ Finset.univ.erase j₀, (t j : ℝ) * poissonFirstHit z' j) =
      ∑ j : Fin n, (Function.update t j₀ 0 j : ℝ) * poissonFirstHit z' j := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun j => (Function.update t j₀ 0 j : ℝ) * poissonFirstHit z' j) (Finset.mem_univ j₀)]
    simp only [Function.update_self, Nat.cast_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    simp [Function.update_of_ne hjne]
  rw [herase, ← add_assoc, hT, hupd]

private lemma measurable_prod_of_countable_left {α β γ : Type*}
    [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSpace γ] {f : α × β → γ}
    (hf : ∀ a : α, Measurable (fun b : β => f (a, b))) :
    Measurable f := by
  intro s hs
  have hpre : f ⁻¹' s = ⋃ a : α, ({a} : Set α) ×ˢ ((fun b : β => f (a, b)) ⁻¹' s) := by
    ext ⟨a, b⟩
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun a => (measurableSet_singleton a).prod (hf a hs)

private lemma laplace_poissonFirstHit_step {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    (hp : ∀ j : Fin n, 0 < p.weights j) (t : Fin n → ℕ) :
    (∫ z, Real.exp (- ∑ j : Fin n, (t j : ℝ) * poissonFirstHit z j) ∂poissonCouponLaw p) =
      (1 + ∑ j : Fin n, (t j : ℝ))⁻¹ *
        ∑ j₀ : Fin n, (p.weights j₀ : ℝ) *
          ∫ z', Real.exp (- ∑ j : Fin n, (Function.update t j₀ 0 j : ℝ) *
            poissonFirstHit z' j) ∂poissonCouponLaw p := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  set T : ℝ := ∑ j : Fin n, (t j : ℝ)
  let step : (ℕ → Fin n) × (ℕ → ℝ) → Fin n × (ℝ × ((ℕ → Fin n) × (ℕ → ℝ))) :=
    fun z => (z.1 0, (z.2 0, (fun r => z.1 (r + 1), fun r => z.2 (r + 1))))
  have hstep_meas : Measurable step :=
    (measurable_pi_apply 0).comp measurable_fst |>.prodMk
      (((measurable_pi_apply 0).comp measurable_snd).prodMk
        (((Measurable.of_eval fun r => measurable_pi_apply (r + 1)).comp measurable_fst).prodMk
          ((Measurable.of_eval fun r => measurable_pi_apply (r + 1)).comp measurable_snd)))
  let F : Fin n × (ℝ × ((ℕ → Fin n) × (ℕ → ℝ))) → ℝ := fun u =>
    Real.exp (-T * u.2.1) *
      Real.exp (- ∑ j : Fin n, (Function.update t u.1 0 j : ℝ) * poissonFirstHit u.2.2 j)
  have hF_meas : Measurable F := by
    refine measurable_prod_of_countable_left fun j₀ => ?_
    dsimp [F]
    fun_prop
  have hae : (fun z => Real.exp (- ∑ j : Fin n, (t j : ℝ) * poissonFirstHit z j))
      =ᵐ[poissonCouponLaw p] fun z => F (step z) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_exists_hit p hp)] with z hω
    rcases z with ⟨ω, e⟩
    dsimp [F, step]
    rw [sum_mul_poissonFirstHit_eq_shift e hω t, ← Real.exp_add]
    congr 1
    ring
  rw [integral_congr_ae hae,
    ← integral_map hstep_meas.aemeasurable hF_meas.aestronglyMeasurable,
    poissonCouponLaw_map_head_tail p]
  have hF_int : Integrable F
      ((TauCeti.Probability.categoricalMeasure p).prod
        ((expMeasure 1).prod (poissonCouponLaw p))) := by
    rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun j₀ => ?_, Integrable.of_finite⟩
    have hx_int : Integrable (fun x : ℝ => Real.exp (-T * x)) (expMeasure 1) := by
      rw [TauCeti.Probability.integrable_exp_mul_expMeasure_iff one_pos]
      have hT0 : 0 ≤ T := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
      linarith
    exact hx_int.mul_prod (integrable_exp_neg_sum_poissonFirstHit p (Function.update t j₀ 0))
  rw [integral_prod F hF_int, TauCeti.Probability.integral_categoricalMeasure]
  have hT_lt : -T < 1 := by
    have hT0 : 0 ≤ T := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
    linarith
  have hmgf : ∫ x : ℝ, Real.exp (-T * x) ∂expMeasure 1 = (1 + T)⁻¹ := by
    simpa [mgf, sub_neg_eq_add] using TauCeti.Probability.mgf_id_expMeasure one_pos hT_lt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₀ _ => ?_
  have hprod_mul := integral_prod_mul (μ := expMeasure 1) (ν := poissonCouponLaw p)
    (fun x : ℝ => Real.exp (-T * x))
    (fun z' : (ℕ → Fin n) × (ℕ → ℝ) =>
      Real.exp (- ∑ j : Fin n, (Function.update t j₀ 0 j : ℝ) * poissonFirstHit z' j))
  dsimp [F]
  rw [hprod_mul, hmgf]
  ring

/-- **Multivariate Laplace transform of `poissonFirstHit`.** For strictly positive coupon weights
and any nonnegative integer vector `t : Fin n → ℕ`, the Laplace transform factors into the
product of the marginal exponential Laplace transforms `(p.weights j) / (p.weights j + t j)`. -/
theorem integral_exp_neg_sum_poissonFirstHit {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    (hp : ∀ j : Fin n, 0 < p.weights j) (t : Fin n → ℕ) :
    ∫ z, Real.exp (- ∑ j : Fin n, (t j : ℝ) * poissonFirstHit z j) ∂poissonCouponLaw p =
      ∏ j : Fin n, (p.weights j : ℝ) / ((p.weights j : ℝ) + (t j : ℝ)) := by
  classical
  let L : (Fin n → ℕ) → ℝ := fun s =>
    ∫ z, Real.exp (- ∑ j : Fin n, (s j : ℝ) * poissonFirstHit z j) ∂poissonCouponLaw p
  let P : (Fin n → ℕ) → ℝ := fun s =>
    ∏ j : Fin n, (p.weights j : ℝ) / ((p.weights j : ℝ) + (s j : ℝ))
  change L t = P t
  suffices hmain : ∀ m : ℕ, ∀ s : Fin n → ℕ, ∑ j : Fin n, s j = m → L s = P s from
    hmain (∑ j : Fin n, t j) t rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro s hs
    rcases eq_or_ne m 0 with rfl | hm0
    · have hs0 : ∀ j : Fin n, s j = 0 := by
        intro j
        have hle : s j ≤ ∑ i : Fin n, s i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega
      have hL0 : L s = 1 := by
        simp [L, hs0]
      have hP0 : P s = 1 := by
        refine Finset.prod_eq_one fun j _ => ?_
        have hpos : (p.weights j : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (hp j)).ne'
        simp [hs0 j, div_self hpos]
      rw [hL0, hP0]
    · set T : ℝ := ∑ j : Fin n, (s j : ℝ)
      have hT_pos : 0 < T := by
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
        simpa [T, ← hs] using hm_pos
      have h1T_ne : 1 + T ≠ 0 := by linarith
      have hstep : (1 + T) * L s =
          ∑ j₀ : Fin n, (p.weights j₀ : ℝ) * L (Function.update s j₀ 0) := by
        have h := laplace_poissonFirstHit_step p hp s
        change L s = (1 + T)⁻¹ *
          ∑ j₀ : Fin n, (p.weights j₀ : ℝ) * L (Function.update s j₀ 0) at h
        rw [h, ← mul_assoc, mul_inv_cancel₀ h1T_ne, one_mul]
      let A : Finset (Fin n) := Finset.univ.filter (fun j₀ => s j₀ = 0)
      let B : Finset (Fin n) := Finset.univ.filter (fun j₀ => s j₀ ≠ 0)
      have hAB : (∑ j₀ : Fin n, (p.weights j₀ : ℝ) * L (Function.update s j₀ 0)) =
          (∑ j₀ ∈ A, (p.weights j₀ : ℝ) * L (Function.update s j₀ 0)) +
            ∑ j₀ ∈ B, (p.weights j₀ : ℝ) * L (Function.update s j₀ 0) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j₀ => s j₀ = 0)
          (fun j₀ => (p.weights j₀ : ℝ) * L (Function.update s j₀ 0))).symm
      have hsumA : (∑ j₀ ∈ A, (p.weights j₀ : ℝ) * L (Function.update s j₀ 0)) =
          (∑ j₀ ∈ A, (p.weights j₀ : ℝ)) * L s := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₀ hj₀ => ?_
        have hsj : s j₀ = 0 := (Finset.mem_filter.mp hj₀).2
        rw [Function.update_eq_self_iff.mpr hsj.symm]
      have hsumB : (∑ j₀ ∈ B, (p.weights j₀ : ℝ) * L (Function.update s j₀ 0)) =
          (∑ j₀ ∈ B, ((p.weights j₀ : ℝ) + (s j₀ : ℝ))) * P s := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₀ hj₀ => ?_
        have hsj : s j₀ ≠ 0 := (Finset.mem_filter.mp hj₀).2
        have hlt_m : ∑ j : Fin n, Function.update s j₀ 0 j < m := by
          have hsum_upd : s j₀ + ∑ j : Fin n, Function.update s j₀ 0 j = m := by
            rw [← Finset.add_sum_erase Finset.univ (Function.update s j₀ 0)
              (Finset.mem_univ j₀), Function.update_self, zero_add, ← hs,
              ← Finset.add_sum_erase Finset.univ s (Finset.mem_univ j₀)]
            congr 1
            refine Finset.sum_congr rfl fun j hj => ?_
            exact Function.update_of_ne (Finset.mem_erase.mp hj).1 0 s
          omega
        rw [ih _ hlt_m (Function.update s j₀ 0) rfl]
        have hP_upd : P (Function.update s j₀ 0) =
            ∏ j ∈ Finset.univ.erase j₀,
              (p.weights j : ℝ) / ((p.weights j : ℝ) + (s j : ℝ)) := by
          dsimp [P]
          rw [← Finset.mul_prod_erase Finset.univ
            (fun j => (p.weights j : ℝ) / ((p.weights j : ℝ) + (Function.update s j₀ 0 j : ℝ)))
            (Finset.mem_univ j₀)]
          have hpos : (p.weights j₀ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (hp j₀)).ne'
          simp only [Function.update_self, Nat.cast_zero, add_zero, div_self hpos, one_mul]
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
        have hP_s : P s = ((p.weights j₀ : ℝ) / ((p.weights j₀ : ℝ) + (s j₀ : ℝ))) *
            ∏ j ∈ Finset.univ.erase j₀,
              (p.weights j : ℝ) / ((p.weights j : ℝ) + (s j : ℝ)) := by
          dsimp [P]
          exact (Finset.mul_prod_erase Finset.univ
            (fun j => (p.weights j : ℝ) / ((p.weights j : ℝ) + (s j : ℝ)))
            (Finset.mem_univ j₀)).symm
        have hdenom_ne : (p.weights j₀ : ℝ) + (s j₀ : ℝ) ≠ 0 := by
          have hpj : (0 : ℝ) < p.weights j₀ := NNReal.coe_pos.mpr (hp j₀)
          have hsj0 : (0 : ℝ) ≤ s j₀ := Nat.cast_nonneg _
          positivity
        rw [hP_upd, hP_s]
        field_simp
      have hweights_split : (1 : ℝ) =
          (∑ j₀ ∈ A, (p.weights j₀ : ℝ)) + ∑ j₀ ∈ B, (p.weights j₀ : ℝ) := by
        have htot : ∑ j₀ : Fin n, (p.weights j₀ : ℝ) = 1 := by
          exact_mod_cast p.total_of_fintype
        rw [← htot]
        exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j₀ => s j₀ = 0)
          (fun j₀ => (p.weights j₀ : ℝ))).symm
      have hT_split : T = ∑ j₀ ∈ B, (s j₀ : ℝ) := by
        have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j₀ => s j₀ = 0)
          (fun j₀ => (s j₀ : ℝ))).symm
        have hA0 : ∑ j₀ ∈ A, (s j₀ : ℝ) = 0 := by
          refine Finset.sum_eq_zero fun j₀ hj₀ => ?_
          simp [(Finset.mem_filter.mp hj₀).2]
        change T = _
        dsimp [T]
        rw [hsplit, hA0, zero_add]
      have h1T_eq : 1 + T =
          (∑ j₀ ∈ A, (p.weights j₀ : ℝ)) + ∑ j₀ ∈ B, ((p.weights j₀ : ℝ) + (s j₀ : ℝ)) := by
        rw [hweights_split, hT_split, add_assoc, ← Finset.sum_add_distrib]
      have hcancel : (∑ j₀ ∈ B, ((p.weights j₀ : ℝ) + (s j₀ : ℝ))) * L s =
          (∑ j₀ ∈ B, ((p.weights j₀ : ℝ) + (s j₀ : ℝ))) * P s := by
        have h1 : ((∑ j₀ ∈ A, (p.weights j₀ : ℝ)) +
              ∑ j₀ ∈ B, ((p.weights j₀ : ℝ) + (s j₀ : ℝ))) * L s =
            (∑ j₀ ∈ A, (p.weights j₀ : ℝ)) * L s +
              (∑ j₀ ∈ B, ((p.weights j₀ : ℝ) + (s j₀ : ℝ))) * P s := by
          rw [← h1T_eq, hstep, hAB, hsumA, hsumB]
        linarith
      have hB_ne : B.Nonempty := by
        by_contra hB_empty
        rw [Finset.not_nonempty_iff_eq_empty] at hB_empty
        have hT0 : T = 0 := by simp [hT_split, hB_empty]
        linarith
      have hcoeff_pos : 0 < ∑ j₀ ∈ B, ((p.weights j₀ : ℝ) + (s j₀ : ℝ)) := by
        refine Finset.sum_pos (fun j₀ _ => ?_) hB_ne
        have hpj : (0 : ℝ) < p.weights j₀ := NNReal.coe_pos.mpr (hp j₀)
        have hsj0 : (0 : ℝ) ≤ s j₀ := Nat.cast_nonneg _
        positivity
      exact mul_left_cancel₀ hcoeff_pos.ne' hcancel

private lemma ereal_exp_sum_ofReal_eq {n : ℕ} (t : Fin n → ℕ) {x : Fin n → ℝ}
    (hx : ∀ j : Fin n, 0 ≤ x j) :
    EReal.exp (∑ j : Fin n, (t j : EReal) * -(ENNReal.ofReal (x j) : EReal)) =
      ENNReal.ofReal (Real.exp (- ∑ j : Fin n, (t j : ℝ) * x j)) := by
  rw [TauCeti.EReal.exp_sum]
  have hprod : (∏ j : Fin n, EReal.exp ((t j : EReal) * -(ENNReal.ofReal (x j) : EReal))) =
      ∏ j : Fin n, ENNReal.ofReal (Real.exp (-(t j : ℝ) * x j)) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [EReal.coe_ennreal_ofReal, max_eq_left (hx j), ← EReal.coe_natCast, ← EReal.coe_neg,
      ← EReal.coe_mul, EReal.exp_coe]
    ring_nf
  rw [hprod, ← ENNReal.ofReal_prod_of_nonneg fun j _ => (Real.exp_pos _).le, ← Real.exp_sum]
  congr 2
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Joint distributional identity: under `poissonCouponLaw p` with strictly positive weights,
`(poissonFirstHit z j)ⱼ` has the finite product law `Measure.pi fun j => expMeasure (p.weights j)`.
-/
theorem identDistrib_poissonFirstHit_pi {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    (hp : ∀ j : Fin n, 0 < p.weights j) :
    IdentDistrib (fun z (j : Fin n) => poissonFirstHit z j) id (poissonCouponLaw p)
      (Measure.pi fun j => expMeasure (p.weights j : ℝ)) := by
  let Q : Measure (Fin n → ℝ) := Measure.pi fun j => expMeasure (p.weights j : ℝ)
  have _ : ∀ j : Fin n, IsProbabilityMeasure (expMeasure (p.weights j : ℝ)) :=
    fun j => isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr (hp j))
  have _ : IsProbabilityMeasure Q := by
    dsimp [Q]
    infer_instance
  have hae_Q : ∀ᵐ x ∂Q, ∀ j : Fin n, 0 ≤ x j := by
    rw [ae_all_iff]
    intro j
    have hlaw : HasLaw (fun x : Fin n → ℝ => x j) (expMeasure (p.weights j : ℝ)) Q := by
      refine ⟨(measurable_pi_apply j).aemeasurable, ?_⟩
      dsimp [Q]
      simpa [measure_univ] using
        Measure.pi_map_eval (μ := fun i : Fin n => expMeasure (p.weights i : ℝ)) j
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hlaw] with x hx
    exact hx.le
  let X_enn : (ℕ → Fin n) × (ℕ → ℝ) → Fin n → ℝ≥0∞ :=
    fun z j => ENNReal.ofReal (poissonFirstHit z j)
  let Y_enn : (Fin n → ℝ) → Fin n → ℝ≥0∞ := fun x j => ENNReal.ofReal (x j)
  have hX_meas : Measurable X_enn :=
    Measurable.of_eval fun j => ENNReal.measurable_ofReal.comp (measurable_poissonFirstHit j)
  have hY_meas : Measurable Y_enn :=
    Measurable.of_eval fun j => ENNReal.measurable_ofReal.comp (measurable_pi_apply j)
  have hident_enn : IdentDistrib X_enn Y_enn (poissonCouponLaw p) Q := by
    rw [TauCeti.Probability.identDistrib_iff_forall_lintegral_exp_sum_eq
      hX_meas.aemeasurable hY_meas.aemeasurable]
    intro t
    have hlhs_ae :
        (fun z => EReal.exp (∑ j : Fin n, (t j : EReal) * -(X_enn z j : EReal)))
          =ᵐ[poissonCouponLaw p]
        fun z => ENNReal.ofReal (Real.exp (- ∑ j : Fin n, (t j : ℝ) * poissonFirstHit z j)) := by
      filter_upwards [ae_nonneg_poissonFirstHit p] with z hz
      exact ereal_exp_sum_ofReal_eq t hz
    have hrhs_ae :
        (fun x => EReal.exp (∑ j : Fin n, (t j : EReal) * -(Y_enn x j : EReal)))
          =ᵐ[Q]
        fun x => ENNReal.ofReal (Real.exp (- ∑ j : Fin n, (t j : ℝ) * x j)) := by
      filter_upwards [hae_Q] with x hx
      exact ereal_exp_sum_ofReal_eq t hx
    have hQ_int :
        Integrable (fun x : Fin n → ℝ => Real.exp (- ∑ j : Fin n, (t j : ℝ) * x j)) Q := by
      have hcont : Continuous fun x : Fin n → ℝ =>
          Real.exp (- ∑ j : Fin n, (t j : ℝ) * x j) := by
        fun_prop
      refine Integrable.of_bound hcont.aestronglyMeasurable 1 ?_
      filter_upwards [hae_Q] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hx j)
    have hQ_eval :
        (∫ x : Fin n → ℝ, Real.exp (- ∑ j : Fin n, (t j : ℝ) * x j) ∂Q) =
          ∏ j : Fin n, (p.weights j : ℝ) / ((p.weights j : ℝ) + (t j : ℝ)) := by
      have hfactor : (fun x : Fin n → ℝ => Real.exp (- ∑ j : Fin n, (t j : ℝ) * x j)) =
          fun x => ∏ j : Fin n, Real.exp ((-(t j : ℝ)) * x j) := by
        ext x
        rw [← Real.exp_sum]
        congr 1
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfactor,
        integral_fintype_prod_eq_prod (μ := fun j : Fin n => expMeasure (p.weights j : ℝ))
          (fun j u => Real.exp ((-(t j : ℝ)) * u))]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hpj : (0 : ℝ) < p.weights j := NNReal.coe_pos.mpr (hp j)
      have htj0 : (0 : ℝ) ≤ (t j : ℝ) := Nat.cast_nonneg (t j)
      have htj : -(t j : ℝ) < (p.weights j : ℝ) := by linarith
      simpa [mgf, sub_neg_eq_add] using TauCeti.Probability.mgf_id_expMeasure hpj htj
    rw [lintegral_congr_ae hlhs_ae, lintegral_congr_ae hrhs_ae,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_sum_poissonFirstHit p t)
        (ae_of_all _ fun _ => (Real.exp_pos _).le),
      ← ofReal_integral_eq_lintegral_ofReal hQ_int (ae_of_all _ fun _ => (Real.exp_pos _).le),
      integral_exp_neg_sum_poissonFirstHit p hp t, hQ_eval]
  let toRealVec : (Fin n → ℝ≥0∞) → (Fin n → ℝ) := fun v j => (v j).toReal
  have htoReal_meas : Measurable toRealVec :=
    Measurable.of_eval fun j => ENNReal.measurable_toReal.comp (measurable_pi_apply j)
  have hcomp : IdentDistrib (toRealVec ∘ X_enn) (toRealVec ∘ Y_enn) (poissonCouponLaw p) Q :=
    hident_enn.comp htoReal_meas
  have hae_X : (toRealVec ∘ X_enn) =ᵐ[poissonCouponLaw p]
      (fun z (j : Fin n) => poissonFirstHit z j) := by
    filter_upwards [ae_nonneg_poissonFirstHit p] with z hz
    ext j
    exact ENNReal.toReal_ofReal (hz j)
  have hae_Y : (toRealVec ∘ Y_enn) =ᵐ[Q] id := by
    filter_upwards [hae_Q] with x hx
    ext j
    exact ENNReal.toReal_ofReal (hx j)
  refine ⟨(Measurable.of_eval fun j => measurable_poissonFirstHit j).aemeasurable,
    measurable_id.aemeasurable, ?_⟩
  rw [← Measure.map_congr hae_X, ← Measure.map_congr hae_Y]
  exact hcomp.map_eq

/-- Marginal exponential law `expMeasure (p.weights j)` of `poissonFirstHit · j` under
`poissonCouponLaw p`. -/
theorem hasLaw_poissonFirstHit {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    (hp : ∀ j : Fin n, 0 < p.weights j) (j : Fin n) :
    HasLaw (fun z => poissonFirstHit z j) (expMeasure (p.weights j : ℝ))
      (poissonCouponLaw p) := by
  have _ : ∀ i : Fin n, IsProbabilityMeasure (expMeasure (p.weights i : ℝ)) :=
    fun i => isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr (hp i))
  refine ⟨(measurable_poissonFirstHit j).aemeasurable, ?_⟩
  have hcomp : (fun z => poissonFirstHit z j) =
      (Function.eval j) ∘ (fun z (i : Fin n) => poissonFirstHit z i) := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply j)
    (Measurable.of_eval fun i => measurable_poissonFirstHit i),
    (identDistrib_poissonFirstHit_pi p hp).map_eq, Measure.map_id]
  simpa [measure_univ] using
    Measure.pi_map_eval (μ := fun i : Fin n => expMeasure (p.weights i : ℝ)) j

/-- Mutual independence of the continuous-time coupon arrival times `(poissonFirstHit · j)`
under `poissonCouponLaw p`. -/
theorem iIndepFun_poissonFirstHit {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    (hp : ∀ j : Fin n, 0 < p.weights j) :
    iIndepFun (fun (j : Fin n) z => poissonFirstHit z j) (poissonCouponLaw p) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map
    (fun j => (measurable_poissonFirstHit j).aemeasurable)]
  rw [(identDistrib_poissonFirstHit_pi p hp).map_eq, Measure.map_id]
  congr 1
  funext j
  exact (hasLaw_poissonFirstHit p hp j).map_eq.symm

/-- For any nonempty subset `S` of coupons, the minimum continuous-time arrival time
`S.inf' hS (poissonFirstHit z)` has the exponential law with rate `∑ j ∈ S, p.weights j`. -/
theorem hasLaw_inf'_poissonFirstHit {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    (hp : ∀ j : Fin n, 0 < p.weights j) {S : Finset (Fin n)} (hS : S.Nonempty) :
    HasLaw (fun z => S.inf' hS (poissonFirstHit z))
      (expMeasure (∑ j ∈ S, (p.weights j : ℝ))) (poissonCouponLaw p) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hasLaw_poissonFirstHit p hp a
  | cons a s ha hs ih =>
    have ha_pos : (0 : ℝ) < p.weights a := NNReal.coe_pos.mpr (hp a)
    have hs_pos : 0 < ∑ j ∈ s, (p.weights j : ℝ) :=
      Finset.sum_pos (fun j _ => NNReal.coe_pos.mpr (hp j)) hs
    have hindep : IndepFun (fun z => poissonFirstHit z a)
        (fun z => s.inf' hs (poissonFirstHit z)) (poissonCouponLaw p) := by
      have hset := (iIndepFun_poissonFirstHit p hp).indepFun_finset {a} s
        (Finset.disjoint_singleton_left.mpr ha) measurable_poissonFirstHit
      let φ : (↥({a} : Finset (Fin n)) → ℝ) → ℝ :=
        fun u => u ⟨a, Finset.mem_singleton_self a⟩
      have hφ : Measurable φ := measurable_pi_apply _
      have hψ : Measurable
          (fun u : ↥s → ℝ => Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hs.coe_sort) u) := by
        have hgen : ∀ (t : Finset ↥s) (ht : t.Nonempty),
            Measurable (fun u : ↥s → ℝ => t.inf' ht u) := by
          intro t ht
          induction ht using Finset.Nonempty.cons_induction with
          | singleton i =>
            simpa using measurable_pi_apply i
          | cons i t' hi ht' ih =>
            have heq : (fun u : ↥s → ℝ => (Finset.cons i t' hi).inf'
                ⟨i, Finset.mem_cons_self i t'⟩ u) =
                fun u => min (u i) (t'.inf' ht' u) := by
              ext u
              exact Finset.inf'_cons ht' u
            rw [heq]
            exact (measurable_pi_apply i).min ih
        exact hgen Finset.univ (Finset.univ_nonempty_iff.mpr hs.coe_sort)
      have hcomp := hset.comp hφ hψ
      have hφ_eq : (φ ∘ fun z (i : ({a} : Finset (Fin n))) => poissonFirstHit z i) =
          fun z => poissonFirstHit z a := rfl
      have hψ_eq :
          ((fun u : ↥s → ℝ => Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hs.coe_sort) u) ∘
            fun z (i : s) => poissonFirstHit z i) =
          fun z => s.inf' hs (poissonFirstHit z) := by
        ext z
        simp only [Function.comp_apply]
        apply le_antisymm
        · obtain ⟨j, hj, hinf⟩ := Finset.exists_mem_eq_inf' hs (poissonFirstHit z)
          rw [hinf]
          exact Finset.inf'_le (fun i : s => poissonFirstHit z i) (Finset.mem_univ ⟨j, hj⟩)
        · exact Finset.le_inf' _ _ fun i _ => Finset.inf'_le (poissonFirstHit z) i.2
      rwa [hφ_eq, hψ_eq] at hcomp
    have hmin := TauCeti.Probability.hasLaw_min_expMeasure_of_indepFun ha_pos hs_pos hindep
      (hasLaw_poissonFirstHit p hp a) ih
    have hinf_eq : (fun z => ((Finset.cons a s ha).inf' ⟨a, Finset.mem_cons_self a s⟩
        (poissonFirstHit z))) =
        fun z => min (poissonFirstHit z a) (s.inf' hs (poissonFirstHit z)) := by
      ext z
      exact Finset.inf'_cons hs (poissonFirstHit z)
    rw [hinf_eq, Finset.sum_cons]
    exact hmin

/-! ### Square-Integrability, CDF/Survival Formulas, and Moments -/

/-- When all coupon weights are strictly positive, `poissonTotalTime` is square-integrable
(`L²`) under `poissonCouponLaw p`. -/
lemma memLp_poissonTotalTime_two {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    (hp : ∀ j : Fin n, 0 < p.weights j) :
    MemLp poissonTotalTime 2 (poissonCouponLaw p) := by
  have hj_mem : ∀ j : Fin n, MemLp (fun z => |poissonFirstHit z j|) 2 (poissonCouponLaw p) := by
    intro j
    have hid : MemLp id 2 (expMeasure (p.weights j : ℝ)) :=
      TauCeti.Probability.memLp_id_expMeasure (NNReal.coe_pos.mpr (hp j))
    rw [← (hasLaw_poissonFirstHit p hp j).map_eq] at hid
    exact ((memLp_map_measure_iff aestronglyMeasurable_id
      (hasLaw_poissonFirstHit p hp j).aemeasurable).mp hid).abs
  have hsum_eq : (∑ j : Fin n, fun z => |poissonFirstHit z j|) =
      fun z => ∑ j : Fin n, |poissonFirstHit z j| := by
    ext z
    simp
  have hsum : MemLp (fun z => ∑ j : Fin n, |poissonFirstHit z j|) 2 (poissonCouponLaw p) := by
    rw [← hsum_eq]
    exact memLp_finsetSum' Finset.univ fun j _ => hj_mem j
  refine hsum.mono' (measurable_poissonTotalTime n).aestronglyMeasurable ?_
  filter_upwards [poissonTotalTime_eq_sup'_poissonFirstHit p hp, ae_nonneg_poissonTotalTime p]
    with z hsup hnn
  rw [Real.norm_of_nonneg hnn, hsup]
  refine Finset.sup'_le (univ_nonempty_of_stdSimplex p) (poissonFirstHit z) fun j _ => ?_
  have hle : |poissonFirstHit z j| ≤ ∑ i : Fin n, |poissonFirstHit z i| :=
    Finset.single_le_sum (f := fun i => |poissonFirstHit z i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  exact (le_abs_self _).trans hle

/-- When all coupon weights are strictly positive, `poissonTotalTime` is integrable under
`poissonCouponLaw p`. -/
lemma integrable_poissonTotalTime {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    (hp : ∀ j : Fin n, 0 < p.weights j) :
    Integrable poissonTotalTime (poissonCouponLaw p) :=
  (memLp_poissonTotalTime_two p hp).integrable one_le_two

/-- Cumulative distribution function of `poissonTotalTime` under `poissonCouponLaw p`. -/
theorem cdf_poissonTotalTime_eq {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    (hp : ∀ j : Fin n, 0 < p.weights j) (t : ℝ) :
    cdf ((poissonCouponLaw p).map poissonTotalTime) t =
      if 0 ≤ t then ∏ j : Fin n, (1 - Real.exp (-((p.weights j : ℝ) * t))) else 0 := by
  have _ := neZero_of_stdSimplex p
  have _ : ∀ j : Fin n, IsProbabilityMeasure (expMeasure (p.weights j : ℝ)) :=
    fun j => isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr (hp j))
  have hmap_eq : (poissonCouponLaw p).map poissonTotalTime =
      (poissonCouponLaw p).map
        (fun z => Finset.univ.sup' Finset.univ_nonempty (poissonFirstHit z)) :=
    Measure.map_congr (poissonTotalTime_eq_sup'_poissonFirstHit p hp)
  rw [hmap_eq, TauCeti.Probability.cdf_max_indep (iIndepFun_poissonFirstHit p hp)
    (hasLaw_poissonFirstHit p hp) t]
  by_cases ht : 0 ≤ t
  · rw [ite_eq_left ht]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [cdf_expMeasure_eq (NNReal.coe_pos.mpr (hp j)) t, ite_eq_left ht]
  · rw [ite_eq_right ht]
    refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin n)) ?_
    rw [cdf_expMeasure_eq (NNReal.coe_pos.mpr (hp 0)) t, ite_eq_right ht]

/-- Survival function `(poissonCouponLaw p).real {z | t < poissonTotalTime z}` of
`poissonTotalTime`. -/
theorem measureReal_Ioi_poissonTotalTime_eq {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    (hp : ∀ j : Fin n, 0 < p.weights j) (t : ℝ) :
    (poissonCouponLaw p).real {z | t < poissonTotalTime z} =
      if 0 ≤ t then 1 - ∏ j : Fin n, (1 - Real.exp (-((p.weights j : ℝ) * t))) else 1 := by
  let μ : Measure ℝ := (poissonCouponLaw p).map poissonTotalTime
  have _ : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply (measurable_poissonTotalTime n) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hreal : (poissonCouponLaw p).real {z | t < poissonTotalTime z} = 1 - cdf μ t := by
    have hpre : {z : (ℕ → Fin n) × (ℕ → ℝ) | t < poissonTotalTime z} =
        poissonTotalTime ⁻¹' Ioi t := rfl
    rw [hpre, ← map_measureReal_apply (measurable_poissonTotalTime n) measurableSet_Ioi,
      ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real]
  rw [hreal, cdf_poissonTotalTime_eq p hp t]
  by_cases ht : 0 ≤ t
  · rw [ite_eq_left ht, ite_eq_left ht]
  · rw [ite_eq_right ht, ite_eq_right ht, sub_zero]

private lemma one_sub_prod_one_sub_eq_sum {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    1 - ∏ j : ι, (1 - a j) =
      ∑ S ∈ (Finset.univ.powerset.filter Finset.Nonempty).attach,
        (-1 : ℝ) ^ (S.1.card - 1) * ∏ j ∈ S.1, a j := by
  classical
  have hprod : (∏ j : ι, (1 - a j)) =
      ∑ S ∈ Finset.univ.powerset, (-1 : ℝ) ^ S.card * ∏ j ∈ S, a j := by
    have h1 : (fun j : ι => 1 - a j) = fun j => 1 + (-a j) := funext fun j => sub_eq_add_neg 1 (a j)
    rw [h1, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_neg]
  rw [hprod, ← Finset.add_sum_erase Finset.univ.powerset
    (fun S : Finset ι => (-1 : ℝ) ^ S.card * ∏ j ∈ S, a j)
    (Finset.empty_mem_powerset Finset.univ)]
  simp only [Finset.card_empty, pow_zero, Finset.prod_empty, mul_one, sub_add_cancel_left]
  rw [← Finset.sum_neg_distrib]
  have herase : (Finset.univ.powerset.erase ∅ : Finset (Finset ι)) =
      Finset.univ.powerset.filter Finset.Nonempty := by
    ext S
    simp only [Finset.mem_erase, Finset.mem_powerset, Finset.mem_filter,
      Finset.nonempty_iff_ne_empty, and_comm]
  rw [herase, ← Finset.sum_attach (Finset.univ.powerset.filter Finset.Nonempty)
    (fun S : Finset ι => -((-1 : ℝ) ^ S.card * ∏ j ∈ S, a j))]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hcard : 1 ≤ S.1.card := (Finset.mem_filter.mp S.2).2.card_pos
  have hpow : -((-1 : ℝ) ^ S.1.card) = (-1 : ℝ) ^ (S.1.card - 1) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : S.1.card ≠ 0)
    rw [hk, Nat.succ_sub_one, pow_succ]
    ring
  rw [← neg_mul, hpow]

private lemma measureReal_Ioi_poissonTotalTime_eq_sum {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    (hp : ∀ j : Fin n, 0 < p.weights j) {t : ℝ} (ht : 0 ≤ t) :
    (poissonCouponLaw p).real {z | t < poissonTotalTime z} =
      ∑ S ∈ (Finset.univ.powerset.filter Finset.Nonempty).attach,
        (-1 : ℝ) ^ (S.1.card - 1) * Real.exp (-((∑ j ∈ S.1, (p.weights j : ℝ)) * t)) := by
  classical
  rw [measureReal_Ioi_poissonTotalTime_eq p hp t, ite_eq_left ht, one_sub_prod_one_sub_eq_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  congr 1
  rw [← Real.exp_sum]
  congr 1
  simp_rw [← neg_mul]
  rw [← Finset.sum_mul, ← Finset.sum_neg_distrib]

/-- Layer-cake identity for the first moment of `poissonTotalTime`. -/
theorem integral_poissonTotalTime_eq_integral_Ioi {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    (hp : ∀ j : Fin n, 0 < p.weights j) :
    (poissonCouponLaw p)[poissonTotalTime] =
      ∫ t in Set.Ioi 0, (poissonCouponLaw p).real {z | t < poissonTotalTime z} :=
  (integrable_poissonTotalTime p hp).integral_eq_integral_meas_lt (ae_nonneg_poissonTotalTime p)

/-- Layer-cake identity for the second moment of `poissonTotalTime`. -/
theorem integral_sq_poissonTotalTime_eq_integral_Ioi {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    (hp : ∀ j : Fin n, 0 < p.weights j) :
    (poissonCouponLaw p)[fun z => poissonTotalTime z ^ 2] =
      ∫ t in Set.Ioi 0, 2 * t * (poissonCouponLaw p).real {z | t < poissonTotalTime z} := by
  have hsq_int : Integrable (fun z => poissonTotalTime z ^ 2) (poissonCouponLaw p) :=
    (memLp_poissonTotalTime_two p hp).integrable_sq
  have hkey := lintegral_rpow_eq_lintegral_meas_lt_mul (poissonCouponLaw p)
    (ae_nonneg_poissonTotalTime p) (measurable_poissonTotalTime n).aemeasurable two_pos
  have hrhs_eq :
      ENNReal.ofReal 2 *
          (∫⁻ t in Set.Ioi 0, (poissonCouponLaw p) {z | t < poissonTotalTime z} *
            ENNReal.ofReal (t ^ ((2 : ℝ) - 1))) =
        ∫⁻ t in Set.Ioi 0,
          ENNReal.ofReal (2 * t * (poissonCouponLaw p).real {z | t < poissonTotalTime z}) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    have hexp1 : (2 : ℝ) - 1 = 1 := by norm_num
    have hm : (poissonCouponLaw p) {z | t < poissonTotalTime z} =
        ENNReal.ofReal ((poissonCouponLaw p).real {z | t < poissonTotalTime z}) := by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (poissonCouponLaw p) _)]
    rw [hexp1, Real.rpow_one, hm,
      ← ENNReal.ofReal_mul measureReal_nonneg,
      ← ENNReal.ofReal_mul zero_le_two]
    congr 1
    ring
  simp only [Real.rpow_two] at hkey
  rw [hrhs_eq] at hkey
  have htop :
      (∫⁻ t in Set.Ioi 0,
        ENNReal.ofReal (2 * t * (poissonCouponLaw p).real {z | t < poissonTotalTime z})) < ∞ := by
    rw [← hkey]
    exact hsq_int.lintegral_lt_top
  have hmeas_tail : Measurable fun t : ℝ =>
      2 * t * (poissonCouponLaw p).real {z | t < poissonTotalTime z} := by
    have hm : Measurable fun t : ℝ => (poissonCouponLaw p) {z | t < poissonTotalTime z} :=
      Antitone.measurable fun _ _ hst => measure_mono fun _ hz => hst.trans_lt hz
    exact (continuous_const.mul continuous_id).measurable.mul hm.ennreal_toReal
  have hae_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)]
      fun t : ℝ => 2 * t * (poissonCouponLaw p).real {z | t < poissonTotalTime z} := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (mul_nonneg zero_le_two ht.le) measureReal_nonneg
  have hint_tail : IntegrableOn
      (fun t : ℝ => 2 * t * (poissonCouponLaw p).real {z | t < poissonTotalTime z}) (Set.Ioi 0) :=
    ⟨hmeas_tail.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hae_nn).mpr htop⟩
  have hconv := (ENNReal.toReal_eq_toReal_iff' hsq_int.lintegral_lt_top.ne htop.ne).mpr hkey
  rw [← ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hint_tail hae_nn,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hae_nn)] at hconv
  exact hconv

private lemma integrableOn_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => Real.exp (-(r * t))) (Set.Ioi 0) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have h := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr
    (fun _ : ℝ => (1 : ℝ))).mp (integrable_const (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at h
  have h' : IntegrableOn (fun t : ℝ => r⁻¹ * (r * Real.exp (-(r * t)))) (Set.Ioi 0) :=
    h.const_mul r⁻¹
  refine h'.congr_fun (fun t _ => ?_) measurableSet_Ioi
  field_simp

private lemma integral_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    (∫ t in Set.Ioi 0, Real.exp (-(r * t))) = 1 / r := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have h := TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr (fun _ : ℝ => (1 : ℝ))
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  rw [integral_const_mul] at h
  have h' : r * (∫ t in Set.Ioi 0, Real.exp (-(r * t))) = 1 := h.symm
  field_simp
  linarith

private lemma integrableOn_mul_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t * Real.exp (-(r * t))) (Set.Ioi 0) := by
  have hpow : Integrable (fun t : ℝ => t) (expMeasure r) := by
    simpa using TauCeti.Probability.integrable_pow_expMeasure hr 1
  have h := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr id).mp hpow
  simp only [id_eq, smul_eq_mul] at h
  have h' : IntegrableOn (fun t : ℝ => r⁻¹ * (r * Real.exp (-(r * t)) * t)) (Set.Ioi 0) :=
    h.const_mul r⁻¹
  refine h'.congr_fun (fun t _ => ?_) measurableSet_Ioi
  field_simp

private lemma integral_mul_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    (∫ t in Set.Ioi 0, t * Real.exp (-(r * t))) = 1 / r ^ 2 := by
  have h := TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr id
  simp only [id_eq, smul_eq_mul] at h
  rw [TauCeti.Probability.integral_id_expMeasure hr] at h
  have h' : r * (∫ t in Set.Ioi 0, t * Real.exp (-(r * t))) = r⁻¹ := by
    rw [← integral_const_mul]
    trans (∫ t in Set.Ioi 0, r * Real.exp (-(r * t)) * t)
    · refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      ring
    · exact h.symm
  calc
    (∫ t in Set.Ioi 0, t * Real.exp (-(r * t)))
        = r⁻¹ * (r * ∫ t in Set.Ioi 0, t * Real.exp (-(r * t))) := by
          rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    _ = r⁻¹ * r⁻¹ := by rw [h']
    _ = 1 / r ^ 2 := by ring

/-- **Expected continuous-time collection time** as an alternating sum over nonempty coupon
subsets when all coupon weights are strictly positive. -/
theorem integral_poissonTotalTime_eq {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    (hp : ∀ j : Fin n, 0 < p.weights j) :
    (poissonCouponLaw p)[poissonTotalTime] =
      ∑ S ∈ (Finset.univ.powerset.filter Finset.Nonempty).attach,
        (-1 : ℝ) ^ (S.1.card - 1) / ∑ j ∈ S.1, (p.weights j : ℝ) := by
  classical
  rw [integral_poissonTotalTime_eq_integral_Ioi p hp]
  have hcongr :
      (∫ t in Set.Ioi 0, (poissonCouponLaw p).real {z | t < poissonTotalTime z}) =
        ∫ t in Set.Ioi 0, ∑ S ∈ (Finset.univ.powerset.filter Finset.Nonempty).attach,
          (-1 : ℝ) ^ (S.1.card - 1) * Real.exp (-((∑ j ∈ S.1, (p.weights j : ℝ)) * t)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht =>
      measureReal_Ioi_poissonTotalTime_eq_sum p hp ht.le
  rw [hcongr, integral_finsetSum]
  · refine Finset.sum_congr rfl fun S _ => ?_
    have hr : 0 < ∑ j ∈ S.1, (p.weights j : ℝ) :=
      Finset.sum_pos (fun j _ => NNReal.coe_pos.mpr (hp j)) (Finset.mem_filter.mp S.2).2
    rw [integral_const_mul, integral_exp_neg_mul_Ioi hr, mul_one_div]
  · intro S _
    have hr : 0 < ∑ j ∈ S.1, (p.weights j : ℝ) :=
      Finset.sum_pos (fun j _ => NNReal.coe_pos.mpr (hp j)) (Finset.mem_filter.mp S.2).2
    exact (integrableOn_exp_neg_mul_Ioi hr).const_mul _

/-- **Second moment of the continuous-time collection time** as an alternating sum over nonempty
coupon subsets when all coupon weights are strictly positive. -/
theorem integral_sq_poissonTotalTime_eq {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    (hp : ∀ j : Fin n, 0 < p.weights j) :
    (poissonCouponLaw p)[fun z => poissonTotalTime z ^ 2] =
      2 * ∑ S ∈ (Finset.univ.powerset.filter Finset.Nonempty).attach,
        (-1 : ℝ) ^ (S.1.card - 1) / (∑ j ∈ S.1, (p.weights j : ℝ)) ^ 2 := by
  classical
  rw [integral_sq_poissonTotalTime_eq_integral_Ioi p hp]
  have hcongr :
      (∫ t in Set.Ioi 0, 2 * t * (poissonCouponLaw p).real {z | t < poissonTotalTime z}) =
        ∫ t in Set.Ioi 0, ∑ S ∈ (Finset.univ.powerset.filter Finset.Nonempty).attach,
          (2 * (-1 : ℝ) ^ (S.1.card - 1)) *
            (t * Real.exp (-((∑ j ∈ S.1, (p.weights j : ℝ)) * t))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [measureReal_Ioi_poissonTotalTime_eq_sum p hp ht.le, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    ring
  rw [hcongr, integral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun S _ => ?_
    have hr : 0 < ∑ j ∈ S.1, (p.weights j : ℝ) :=
      Finset.sum_pos (fun j _ => NNReal.coe_pos.mpr (hp j)) (Finset.mem_filter.mp S.2).2
    rw [integral_const_mul, integral_mul_exp_neg_mul_Ioi hr]
    ring
  · intro S _
    have hr : 0 < ∑ j ∈ S.1, (p.weights j : ℝ) :=
      Finset.sum_pos (fun j _ => NNReal.coe_pos.mpr (hp j)) (Finset.mem_filter.mp S.2).2
    exact (integrableOn_mul_exp_neg_mul_Ioi hr).const_mul _

end Papers.arxiv_2003_04720
