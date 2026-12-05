module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robi Bhattacharjee, Michal Moshkovitz,
   "No-substitution k-means Clustering with Adversarial Order", arXiv:2012.14512,
   https://arxiv.org/abs/2012.14512. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_14512.AlphaKSeq
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.Probability.Distributions.Mixture.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Mixture Distribution Bounds on Online Center Complexity (Section 6)

This module formalizes Section 6 (`main.tex:647-713`) of Robi Bhattacharjee and Michal Moshkovitz,
*No-substitution k-means Clustering with Adversarial Order* (`arXiv:2012.14512`):

- `jointMixtureMeasure` and `jointSampleMeasure`: joint component-label / point sampling model
  whose point marginal equals `TauCeti.Probability.finiteMixtureMeasure w D_comp`.
- **Lemma `lem:min_dist`** (`main.tex:690-696`):
  - `counterexample_lem_min_dist`: explicit counterexample in `d = 1` on `Uniform[0, 1]` showing
    that `min_{i ≠ j} dist (x i) (x j) ≥ c / n` with probability `≥ 1 - 1 / n` fails for every
    `c > 0` by a birthday-paradox bin collision argument.
  - `min_dist_prob_ge`: repaired minimum-distance lower bound `Ω_{d,ρ}(n^{-3/d})` holding with
    probability at least `1 - 1 / n` in every dimension `d ≥ 1` (via direct pairwise union bound
    and `EuclideanSpace.volume_ball`).
  - `min_dist_prob_ge_dim_ge_three`: literal `Ω_{d,ρ}(1 / n)` corollary for `d ≥ 3`.
- **Lemma `lem:max_dist`** (`max_dist_prob_ge`, `main.tex:698-704`): with probability at least
  `1 - 1 / n`, every within-component pairwise distance is at most `2 * √D * n`.
- **Theorem `thm:asp_ratio_bound`** (`mixture_oc_bound`, `main.tex:673-680, 708-710`): with
  probability at least `1 - 2 / n`, `OC_k(X) ≤ mixOCConst d D ρ * k ^ 2 * Real.log n` in every
  dimension `d ≥ 1`.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2012_14512

/-! ### Mixture Sampling Model and Unit-Ball Volume -/

/-- Volume constant $C_d = \pi^{d/2} / \Gamma(d/2 + 1)$ of the unit Euclidean ball in
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def unitBallVol (d : ℕ) : ℝ :=
  Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)

/-- `0 < unitBallVol d` for every dimension `d`. -/
theorem unitBallVol_pos (d : ℕ) : 0 < unitBallVol d := by
  unfold unitBallVol
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hgam : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Helper: evaluating a finite sum of measures on a set `A`. -/
private theorem measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Lebesgue volume of an open Euclidean ball expressed via `unitBallVol`. -/
theorem volume_ball_eq_unitBallVol {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (r ^ d * unitBallVol d) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rw [EuclideanSpace.volume_ball, Fintype.card_fin, unitBallVol,
    ENNReal.ofReal_mul (pow_nonneg hr d), ENNReal.ofReal_pow hr]

/-- Joint single-draw measure on `Fin k × EuclideanSpace ℝ (Fin d)` that samples component
`i : Fin k` with weight `w.weights i` and then draws `x ~ D_comp i`. -/
noncomputable def jointMixtureMeasure {k d : ℕ}
    (w : Convexity.StdSimplex ℝ≥0 (Fin k))
    (D_comp : Fin k → Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (Fin k × EuclideanSpace ℝ (Fin d)) :=
  ∑ i : Fin k, (w.weights i : ℝ≥0∞) • (Measure.dirac i).prod (D_comp i)

/-- `jointMixtureMeasure w D_comp` is a probability measure whenever every component `D_comp i`
is a probability measure. -/
instance isProbabilityMeasure_jointMixtureMeasure {k d : ℕ}
    (w : Convexity.StdSimplex ℝ≥0 (Fin k))
    (D_comp : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (D_comp i)] :
    IsProbabilityMeasure (jointMixtureMeasure w D_comp) := by
  constructor
  unfold jointMixtureMeasure
  rw [measure_finset_sum_apply]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact_mod_cast w.total_of_fintype

/-- The second marginal of `jointMixtureMeasure w D_comp` is exactly
`TauCeti.Probability.finiteMixtureMeasure w D_comp`. -/
theorem jointMixtureMeasure_map_snd {k d : ℕ}
    (w : Convexity.StdSimplex ℝ≥0 (Fin k))
    (D_comp : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (D_comp i)] :
    (jointMixtureMeasure w D_comp).map Prod.snd =
      TauCeti.Probability.finiteMixtureMeasure w D_comp := by
  rw [TauCeti.Probability.finiteMixtureMeasure_def]
  ext s hs
  rw [Measure.map_apply measurable_snd hs]
  unfold jointMixtureMeasure
  rw [measure_finset_sum_apply, measure_finset_sum_apply]
  simp only [smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have hpre : Prod.snd ⁻¹' s = (Set.univ : Set (Fin k)) ×ˢ s := by
    ext ⟨a, x⟩; simp
  rw [hpre, Measure.prod_prod, measure_univ, one_mul]

/-- The i.i.d. `n`-sample joint distribution `jointSampleMeasure n w D_comp`. -/
noncomputable def jointSampleMeasure (n : ℕ) {k d : ℕ}
    (w : Convexity.StdSimplex ℝ≥0 (Fin k))
    (D_comp : Fin k → Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (Fin n → Fin k × EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ : Fin n ↦ jointMixtureMeasure w D_comp

/-- `jointSampleMeasure n w D_comp` is a probability measure. -/
instance isProbabilityMeasure_jointSampleMeasure (n : ℕ) {k d : ℕ}
    (w : Convexity.StdSimplex ℝ≥0 (Fin k))
    (D_comp : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (D_comp i)] :
    IsProbabilityMeasure (jointSampleMeasure n w D_comp) := by
  unfold jointSampleMeasure
  infer_instance

/-- The dataset `X = {(ω a).2 | a : Fin n}` extracted from a labeled sample `ω`. -/
noncomputable def sampleSet {k d n : ℕ}
    (ω : Fin n → Fin k × EuclideanSpace ℝ (Fin d)) : Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact Finset.univ.image fun a : Fin n ↦ (ω a).2

/-- The component subsample `X^i = {(ω a).2 | (ω a).1 = i}` (`main.tex:662, 699`). -/
noncomputable def componentSubsample {k d n : ℕ}
    (ω : Fin n → Fin k × EuclideanSpace ℝ (Fin d)) (i : Fin k) :
    Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact (Finset.univ.filter fun a : Fin n ↦ (ω a).1 = i).image fun a ↦ (ω a).2

/-- `sampleSet ω` is the union of the `k` component subsamples `componentSubsample ω i`. -/
theorem sampleSet_eq_biUnion_componentSubsample {k d n : ℕ}
    (ω : Fin n → Fin k × EuclideanSpace ℝ (Fin d)) :
    sampleSet ω = Finset.univ.biUnion (componentSubsample ω) := by
  classical
  ext x
  simp only [sampleSet, componentSubsample, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨(ω a).1, a, rfl, rfl⟩
  · rintro ⟨_, a, _, rfl⟩
    exact ⟨a, rfl⟩

/-- Projecting an i.i.d. joint sample to its points preserves the product mixture measure. -/
theorem measurePreserving_samplePoints (n : ℕ) {k d : ℕ}
    (w : Convexity.StdSimplex ℝ≥0 (Fin k))
    (D_comp : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (D_comp i)] :
    MeasurePreserving (fun (ω : Fin n → Fin k × EuclideanSpace ℝ (Fin d)) (a : Fin n) ↦ (ω a).2)
      (jointSampleMeasure n w D_comp)
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.finiteMixtureMeasure w D_comp) := by
  have hmeas : Measurable (fun (ω : Fin n → Fin k × EuclideanSpace ℝ (Fin d)) (a : Fin n) ↦
      (ω a).2) :=
    measurable_pi_iff.2 fun a ↦ measurable_snd.comp (measurable_pi_apply a)
  refine ⟨hmeas, ?_⟩
  unfold jointSampleMeasure
  have hpi :
      (Measure.pi fun _ : Fin n ↦ jointMixtureMeasure w D_comp).map
        (fun ω a ↦ (ω a).2) =
      Measure.pi fun _ : Fin n ↦ (jointMixtureMeasure w D_comp).map Prod.snd := by
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
    have hpre : (fun (ω : Fin n → Fin k × EuclideanSpace ℝ (Fin d)) (a : Fin n) ↦ (ω a).2) ⁻¹'
        Set.univ.pi s = Set.univ.pi (fun a ↦ Prod.snd ⁻¹' s a) := by
      ext ω; simp
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [Measure.map_apply measurable_snd (hs a)]
  rw [hpi]
  simp_rw [jointMixtureMeasure_map_snd]

/-! ### Lemma `lem:min_dist`: Repaired General Bound, `d ≥ 3` Corollary, and 1D Counterexample -/

/-- **Repaired Lemma `lem:min_dist` (all dimensions `d ≥ 1`)** (`main.tex:690-696`):
if a probability distribution `D` on `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) has density bounded above
by `ρ > 0` with respect to Lebesgue volume (`D ≤ ENNReal.ofReal ρ • volume`), then for `n ≥ 2`,
with probability at least `1 - 1 / n` over an i.i.d. sample `x ~ D^n`, all distinct pairs satisfy
`dist (x i) (x j) ≥ (2 / (ρ * unitBallVol d * n ^ 3)) ^ (1 / d)`. -/
theorem min_dist_prob_ge {d n : ℕ} {ρ : ℝ} (hd : 1 ≤ d) (hn : 2 ≤ n) (hρ : 0 < ρ)
    (D : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure D]
    (hD : D ≤ ENNReal.ofReal ρ • volume) :
    let r : ℝ := (2 / (ρ * unitBallVol d * (n : ℝ) ^ 3)) ^ ((1 : ℝ) / (d : ℝ))
    ENNReal.ofReal (1 - 1 / (n : ℝ)) ≤
      Measure.pi (fun _ : Fin n ↦ D)
        {x | ∀ i j : Fin n, i ≠ j → r ≤ dist (x i) (x j)} := by
  classical
  intro r
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have hCd_pos : 0 < unitBallVol d := unitBallVol_pos d
  have harg_pos : 0 < 2 / (ρ * unitBallVol d * (n : ℝ) ^ 3) := by positivity
  have hr_pos : 0 < r := Real.rpow_pos_of_pos harg_pos _
  have hr_pow : r ^ d = 2 / (ρ * unitBallVol d * (n : ℝ) ^ 3) := by
    simp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul harg_pos.le, one_div_mul_cancel hd_pos.ne',
      Real.rpow_one]
  let Dn : Measure (Fin n → EuclideanSpace ℝ (Fin d)) := Measure.pi (fun _ : Fin n ↦ D)
  let good : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    {x | ∀ i j : Fin n, i ≠ j → r ≤ dist (x i) (x j)}
  let pairs : Finset (Fin n × Fin n) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n ↦ p.1.val < p.2.val
  let badPair (p : Fin n × Fin n) : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    {x | dist (x p.1) (x p.2) < r}
  have hmeas_pair : ∀ p : Fin n × Fin n, MeasurableSet (badPair p) := fun p ↦
    measurableSet_lt (Continuous.dist (continuous_apply p.1) (continuous_apply p.2)).measurable
      measurable_const
  have hcompl_eq : goodᶜ = ⋃ p ∈ pairs, badPair p := by
    ext x
    simp only [good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le, Set.mem_iUnion,
      pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, badPair]
    constructor
    · rintro ⟨i, j, hij, hlt⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt' | hgt'
      · exact ⟨(i, j), hlt', hlt⟩
      · exact ⟨(j, i), hgt', by rwa [dist_comm]⟩
    · rintro ⟨⟨i, j⟩, hlt', hlt⟩
      exact ⟨i, j, Fin.ne_of_lt hlt', hlt⟩
  have hmeas_good : MeasurableSet good := by
    have : good = (⋃ p ∈ pairs, badPair p)ᶜ := by rw [← hcompl_eq, compl_compl]
    rw [this]
    exact (Finset.measurableSet_biUnion pairs fun p _ ↦ hmeas_pair p).compl
  -- Bound each pair `p ∈ pairs`: `Dn (badPair p) ≤ ENNReal.ofReal (2 / n ^ 3)`.
  have hpair_le : ∀ p ∈ pairs, Dn (badPair p) ≤ ENNReal.ofReal (2 / (n : ℝ) ^ 3) := by
    intro p hp
    have hp_lt : p.1.val < p.2.val := (Finset.mem_filter.1 hp).2
    have hp_ne : p.1 ≠ p.2 := Fin.ne_of_lt hp_lt
    let S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      {q | dist q.1 q.2 < r}
    have hS_meas : MeasurableSet S :=
      measurableSet_lt continuous_dist.measurable measurable_const
    have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin n ↦ D) hp_ne
    have hpre : badPair p = (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ (x p.1, x p.2)) ⁻¹' S :=
      rfl
    rw [hpre, hmp.measure_preimage hS_meas.nullMeasurableSet, Measure.prod_apply hS_meas]
    have hsec : ∀ u : EuclideanSpace ℝ (Fin d),
        D (Prod.mk u ⁻¹' S) ≤ ENNReal.ofReal (2 / (n : ℝ) ^ 3) := by
      intro u
      have hball : Prod.mk u ⁻¹' S = Metric.ball u r := by
        ext v; simp [S, Metric.mem_ball, dist_comm]
      rw [hball]
      calc D (Metric.ball u r)
          ≤ (ENNReal.ofReal ρ • volume) (Metric.ball u r) := hD (Metric.ball u r)
        _ = ENNReal.ofReal ρ * ENNReal.ofReal (r ^ d * unitBallVol d) := by
            rw [smul_apply, smul_eq_mul, volume_ball_eq_unitBallVol hd u hr_pos.le]
        _ = ENNReal.ofReal (ρ * (r ^ d * unitBallVol d)) :=
            (ENNReal.ofReal_mul hρ.le).symm
        _ = ENNReal.ofReal (2 / (n : ℝ) ^ 3) := by
            congr 1
            rw [hr_pow]
            field_simp [hρ.ne', hCd_pos.ne', hn_pos.ne']
    calc ∫⁻ u, D (Prod.mk u ⁻¹' S) ∂D
        ≤ ∫⁻ _u, ENNReal.ofReal (2 / (n : ℝ) ^ 3) ∂D := lintegral_mono hsec
      _ = ENNReal.ofReal (2 / (n : ℝ) ^ 3) := by simp
  -- Count `pairs.card ≤ n ^ 2 / 2` (in fact `2 * pairs.card ≤ n * n`).
  have hpairs_card : (pairs.card : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    let revPairs : Finset (Fin n × Fin n) :=
      (Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n ↦ p.2.val < p.1.val
    have hdisj : Disjoint pairs revPairs := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.1 hp1).2
      have h2 := (Finset.mem_filter.1 hp2).2
      omega
    have hrev_eq : revPairs.card = pairs.card := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [pairs, revPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        refine ⟨(p.2, p.1), ?_, by simp⟩
        simp only [pairs, revPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at hp ⊢
        exact hp
    have h2le : 2 * pairs.card ≤ n * n := by
      calc 2 * pairs.card = pairs.card + revPairs.card := by omega
        _ = (pairs ∪ revPairs).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).card :=
            Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
              (Finset.filter_subset _ _))
        _ = n * n := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have h2leR : 2 * (pairs.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast h2le
    linarith
  have hbad_le : Dn goodᶜ ≤ ENNReal.ofReal (1 / (n : ℝ)) := by
    rw [hcompl_eq]
    calc Dn (⋃ p ∈ pairs, badPair p)
        ≤ ∑ p ∈ pairs, Dn (badPair p) := measure_biUnion_finset_le pairs badPair
      _ ≤ ∑ _p ∈ pairs, ENNReal.ofReal (2 / (n : ℝ) ^ 3) := Finset.sum_le_sum hpair_le
      _ = (pairs.card : ℝ≥0∞) * ENNReal.ofReal (2 / (n : ℝ) ^ 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((pairs.card : ℝ) * (2 / (n : ℝ) ^ 3)) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (1 / (n : ℝ)) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : (pairs.card : ℝ) * (2 / (n : ℝ) ^ 3) ≤
              ((n : ℝ) ^ 2 / 2) * (2 / (n : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_right hpairs_card (by positivity)
          have h2 : ((n : ℝ) ^ 2 / 2) * (2 / (n : ℝ) ^ 3) = 1 / (n : ℝ) := by
            field_simp [hn_pos.ne']
          linarith
  have hcompl : Dn goodᶜ = 1 - Dn good := prob_compl_eq_one_sub hmeas_good
  rw [hcompl] at hbad_le
  have h1n_le1 : 1 / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]; exact_mod_cast (show 1 ≤ n by omega)
  have hsum1 : ENNReal.ofReal (1 - 1 / (n : ℝ)) + ENNReal.ofReal (1 / (n : ℝ)) = 1 := by
    rw [← ENNReal.ofReal_add (by linarith) (by positivity)]
    simp
  have h1 : (1 : ℝ≥0∞) ≤ Dn good + ENNReal.ofReal (1 / (n : ℝ)) := tsub_le_iff_left.1 hbad_le
  have h2 : ENNReal.ofReal (1 - 1 / (n : ℝ)) + ENNReal.ofReal (1 / (n : ℝ)) ≤
      Dn good + ENNReal.ofReal (1 / (n : ℝ)) := hsum1.symm ▸ h1
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h2

/-- **Literal `Ω(1/n)` corollary of Lemma `lem:min_dist` for dimensions `d ≥ 3`**
(`main.tex:690-692`): in dimensions `d ≥ 3`, `n^{-3/d} ≥ 1/n`, so
`min_{i ≠ j} dist (x i) (x j) ≥ c / n` holds with probability at least `1 - 1 / n`. -/
theorem min_dist_prob_ge_dim_ge_three {d n : ℕ} {ρ : ℝ} (hd : 3 ≤ d) (hn : 2 ≤ n) (hρ : 0 < ρ)
    (D : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure D]
    (hD : D ≤ ENNReal.ofReal ρ • volume) :
    let c : ℝ := (2 / (ρ * unitBallVol d)) ^ ((1 : ℝ) / (d : ℝ))
    0 < c ∧
    ENNReal.ofReal (1 - 1 / (n : ℝ)) ≤
      Measure.pi (fun _ : Fin n ↦ D)
        {x | ∀ i j : Fin n, i ≠ j → c / (n : ℝ) ≤ dist (x i) (x j)} := by
  intro c
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hCd_pos : 0 < unitBallVol d := unitBallVol_pos d
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨hc_pos, ?_⟩
  have hbase := min_dist_prob_ge (by omega : 1 ≤ d) hn hρ D hD
  refine hbase.trans (measure_mono ?_)
  intro x hx i j hij
  refine le_trans ?_ (hx i j hij)
  -- Show `c / n ≤ (2 / (ρ * unitBallVol d * n ^ 3)) ^ (1 / d)`.
  have hr_eq : (2 / (ρ * unitBallVol d * (n : ℝ) ^ 3)) ^ ((1 : ℝ) / (d : ℝ)) =
      c / ((n : ℝ) ^ ((3 : ℝ) / (d : ℝ))) := by
    have hsplit : 2 / (ρ * unitBallVol d * (n : ℝ) ^ 3) =
        (2 / (ρ * unitBallVol d)) / ((n : ℝ) ^ 3) := by ring
    rw [hsplit, Real.div_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul (by positivity)]
    norm_num [div_eq_mul_inv]
  rw [hr_eq]
  apply div_le_div_of_nonneg_left hc_pos.le (Real.rpow_pos_of_pos (by positivity) _)
  have hexp : (3 : ℝ) / (d : ℝ) ≤ 1 := by
    rw [div_le_one hd_pos]
    exact_mod_cast hd
  calc (n : ℝ) ^ ((3 : ℝ) / (d : ℝ))
      ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp
    _ = (n : ℝ) := Real.rpow_one _

/-- **Counterexample to the literal `Ω(1/n)` statement of Lemma `lem:min_dist` in `d = 1`**
(`main.tex:690-696`):
for the uniform probability distribution `μ` on `[0, 1) ⊂ EuclideanSpace ℝ (Fin 1)` (which has
density `≤ 1` and squared distance to mean `≤ 1`), for EVERY constant `c > 0` there exists `n ≥ 2`
such that `Pr_{x ~ μ^n}[∀ i ≠ j, c / n ≤ dist (x i) (x j)] < 1 - 1 / n`. -/
theorem counterexample_lem_min_dist :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin 1)),
      IsProbabilityMeasure μ ∧
      μ ≤ ENNReal.ofReal (1 : ℝ) • volume ∧
      (∀ c : ℝ, 0 < c → ∃ n : ℕ, 2 ≤ n ∧
        Measure.pi (fun _ : Fin n ↦ μ)
          {x | ∀ i j : Fin n, i ≠ j → c / (n : ℝ) ≤ dist (x i) (x j)} <
          ENNReal.ofReal (1 - 1 / (n : ℝ))) := by
  classical
  -- Push `volume.restrict (Ico 0 1)` along the canonical isometry `ℝ → EuclideanSpace ℝ (Fin 1)`.
  let toE1 : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  have htoE1_meas : Measurable toE1 := by
    have hcont : Continuous toE1 :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)
    exact hcont.measurable
  -- Measure-preserving equivalence `ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1)`.
  have hmp_toE1 : MeasurePreserving toE1 volume volume := by
    have h1 : MeasurePreserving (fun t : ℝ ↦ (fun _ : Fin 1 ↦ t)) volume volume := by
      have heq : (fun t : ℝ ↦ (fun _ : Fin 1 ↦ t)) = (MeasurableEquiv.funUnique (Fin 1) ℝ).symm :=
        rfl
      rw [heq]
      exact (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
    exact (PiLp.volume_preserving_toLp (ι := Fin 1)).comp h1
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := (volume.restrict (Set.Ico (0 : ℝ) 1)).map toE1
  have hμ_prob : IsProbabilityMeasure μ := by
    constructor
    rw [Measure.map_apply htoE1_meas MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ, Real.volume_Ico]
    norm_num
  have hμ_le_vol : μ ≤ ENNReal.ofReal (1 : ℝ) • volume := by
    rw [ENNReal.ofReal_one, one_smul]
    intro s
    calc μ s ≤ (volume.map toE1) s := (Measure.map_mono Measure.restrict_le_self htoE1_meas) s
      _ = volume s := by rw [hmp_toE1.map_eq]
  refine ⟨μ, hμ_prob, hμ_le_vol, ?_⟩
  intro c hc
  -- Helper: given any `n ≥ 2` and `M ≥ 1` with `1 / M < c / n`, the separation event has
  -- measure at most `(M.descFactorial n : ℝ) / M ^ n`.
  have hbin_bound : ∀ (n M : ℕ), 2 ≤ n → 1 ≤ M → (1 : ℝ) / (M : ℝ) < c / (n : ℝ) →
      Measure.pi (fun _ : Fin n ↦ μ)
        {x | ∀ i j : Fin n, i ≠ j → c / (n : ℝ) ≤ dist (x i) (x j)} ≤
        ENNReal.ofReal ((M.descFactorial n : ℝ) / (M : ℝ) ^ n) := by
    intro n M hn hM hstep
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
    let bin (b : Fin M) : Set (EuclideanSpace ℝ (Fin 1)) :=
      {u | ((b.val : ℝ) / (M : ℝ)) ≤ u 0 ∧ u 0 < (((b.val : ℝ) + 1) / (M : ℝ))}
    have hbin_meas : ∀ b : Fin M, MeasurableSet (bin b) := fun b ↦ by
      have hev : Measurable fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0 :=
        (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
      exact (measurableSet_le measurable_const hev).inter (measurableSet_lt hev measurable_const)
    have hbin_vol : ∀ b : Fin M, μ (bin b) = ENNReal.ofReal (1 / (M : ℝ)) := by
      intro b
      rw [Measure.map_apply htoE1_meas (hbin_meas b),
        Measure.restrict_apply (htoE1_meas (hbin_meas b))]
      have hpre : toE1 ⁻¹' bin b ∩ Set.Ico (0 : ℝ) 1 =
          Set.Ico ((b.val : ℝ) / (M : ℝ)) (((b.val : ℝ) + 1) / (M : ℝ)) := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_preimage, bin, toE1, Set.mem_ofPred_eq, Set.mem_Ico]
        have hb0 : 0 ≤ (b.val : ℝ) / (M : ℝ) := by positivity
        have hb1 : ((b.val : ℝ) + 1) / (M : ℝ) ≤ 1 := by
          rw [div_le_one hM_pos]
          have : b.val + 1 ≤ M := b.isLt
          exact_mod_cast this
        constructor
        · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, by linarith, by linarith⟩
      rw [hpre, Real.volume_Ico]
      congr 1
      ring
    -- Complement of `[0, 1)` in coordinate 0 has `μ`-measure `0`.
    let outSet : Set (EuclideanSpace ℝ (Fin 1)) := {u | u 0 ∉ Set.Ico (0 : ℝ) 1}
    have hout_meas : MeasurableSet outSet := by
      have hev : Measurable fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0 :=
        (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
      exact (hev measurableSet_Ico).compl
    have hout_zero : μ outSet = 0 := by
      rw [Measure.map_apply htoE1_meas hout_meas, Measure.restrict_apply (htoE1_meas hout_meas)]
      have hemp : toE1 ⁻¹' outSet ∩ Set.Ico (0 : ℝ) 1 = ∅ := by
        ext t; simp [outSet, toE1]
      rw [hemp, measure_empty]
    -- Cover the separation event by injective bin assignments `Fin n ↪ Fin M` + null set.
    have hcov : {x : Fin n → EuclideanSpace ℝ (Fin 1) |
        ∀ i j : Fin n, i ≠ j → c / (n : ℝ) ≤ dist (x i) (x j)} ⊆
        (⋃ f : Fin n ↪ Fin M, Set.univ.pi fun i ↦ bin (f i)) ∪
          (⋃ i : Fin n, {x | x i ∈ outSet}) := by
      intro x hx
      by_cases hout : ∃ i : Fin n, x i ∈ outSet
      · exact Or.inr (Set.mem_iUnion.2 hout)
      · push Not at hout
        left
        have hin : ∀ i : Fin n, 0 ≤ x i 0 ∧ x i 0 < 1 := fun i ↦ by
          have hi := hout i
          simp only [outSet, Set.mem_ofPred_eq, Set.mem_Ico, not_not] at hi
          exact hi
        let bfun : Fin n → Fin M := fun i ↦
          ⟨Nat.floor (x i 0 * (M : ℝ)), by
            have hlt : x i 0 * (M : ℝ) < (M : ℝ) := by nlinarith [(hin i).2]
            exact (Nat.floor_lt (mul_nonneg (hin i).1 hM_pos.le)).2 hlt⟩
        have hbfun_mem : ∀ i : Fin n, x i ∈ bin (bfun i) := by
          intro i
          simp only [bin, bfun, Set.mem_ofPred_eq]
          constructor
          · rw [div_le_iff₀ hM_pos]
            exact Nat.floor_le (mul_nonneg (hin i).1 hM_pos.le)
          · rw [lt_div_iff₀ hM_pos]
            exact Nat.lt_floor_add_one _
        have hbfun_inj : Function.Injective bfun := by
          intro i j hij
          by_contra hne
          have hdist_ge := hx i j hne
          have hi := hbfun_mem i
          have hj := hbfun_mem j
          rw [hij] at hi
          simp only [bin, Set.mem_ofPred_eq] at hi hj
          have hdist_eq : dist (x i) (x j) = |x i 0 - x j 0| := by
            rw [EuclideanSpace.dist_eq, Fin.sum_univ_one]
            simp [Real.dist_eq, Real.sqrt_sq_eq_abs]
          have habs_lt : |x i 0 - x j 0| < 1 / (M : ℝ) := by
            rw [abs_lt]
            constructor <;> linarith [show (((bfun j).val : ℝ) + 1) / (M : ℝ) -
              ((bfun j).val : ℝ) / (M : ℝ) = 1 / (M : ℝ) by ring]
          linarith
        exact Set.mem_iUnion.2 ⟨⟨bfun, hbfun_inj⟩, fun i _ ↦ hbfun_mem i⟩
    have hnull_zero : Measure.pi (fun _ : Fin n ↦ μ) (⋃ i : Fin n, {x | x i ∈ outSet}) = 0 := by
      apply le_antisymm _ zero_le
      calc Measure.pi (fun _ : Fin n ↦ μ) (⋃ i : Fin n, {x | x i ∈ outSet})
          ≤ ∑ i : Fin n, Measure.pi (fun _ : Fin n ↦ μ) {x | x i ∈ outSet} :=
            measure_iUnion_fintype_le _ _
        _ = ∑ _i : Fin n, μ outSet := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact (measurePreserving_eval (fun _ : Fin n ↦ μ) i).measure_preimage
              hout_meas.nullMeasurableSet
        _ = 0 := by simp [hout_zero]
    calc Measure.pi (fun _ : Fin n ↦ μ)
            {x | ∀ i j : Fin n, i ≠ j → c / (n : ℝ) ≤ dist (x i) (x j)}
        ≤ Measure.pi (fun _ : Fin n ↦ μ) (⋃ f : Fin n ↪ Fin M, Set.univ.pi fun i ↦ bin (f i)) +
            Measure.pi (fun _ : Fin n ↦ μ) (⋃ i : Fin n, {x | x i ∈ outSet}) :=
          (measure_mono hcov).trans (measure_union_le _ _)
      _ = Measure.pi (fun _ : Fin n ↦ μ) (⋃ f : Fin n ↪ Fin M, Set.univ.pi fun i ↦ bin (f i)) := by
          rw [hnull_zero, add_zero]
      _ ≤ ∑ f : Fin n ↪ Fin M, Measure.pi (fun _ : Fin n ↦ μ) (Set.univ.pi fun i ↦ bin (f i)) :=
          measure_iUnion_fintype_le _ _
      _ = ∑ _f : Fin n ↪ Fin M, ENNReal.ofReal (1 / (M : ℝ)) ^ n := by
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [Measure.pi_pi]
          simp_rw [hbin_vol]
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = (Fintype.card (Fin n ↪ Fin M) : ℝ≥0∞) * ENNReal.ofReal (1 / (M : ℝ)) ^ n := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ENNReal.ofReal ((M.descFactorial n : ℝ) / (M : ℝ) ^ n) := by
          rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
            ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), one_div, inv_pow, ← div_eq_mul_inv]
  by_cases hc2 : 2 < c
  · -- When `c > 2`, take `n = 2`, `M = 1`: `1.descFactorial 2 = 0 < 1 / 2 = 1 - 1 / 2`.
    refine ⟨2, le_rfl, ?_⟩
    have hb := hbin_bound 2 1 le_rfl le_rfl (by norm_num; linarith)
    have h0 : (Nat.descFactorial 1 2 : ℝ) / ((1 : ℕ) : ℝ) ^ 2 = 0 := by norm_num
    rw [h0, ENNReal.ofReal_zero] at hb
    exact lt_of_le_of_lt hb (ENNReal.ofReal_pos.2 (by norm_num))
  · -- When `0 < c ≤ 2`, take `n = ⌈16 / c⌉ + 2` and `M = ⌊n / c⌋ + 1`.
    push Not at hc2
    let n : ℕ := Nat.ceil (16 / c) + 2
    let M : ℕ := Nat.floor ((n : ℝ) / c) + 1
    have hn2 : 2 ≤ n := by omega
    have hM1 : 1 ≤ M := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hM_gt : (n : ℝ) / c < (M : ℝ) := by
      have := Nat.lt_floor_add_one ((n : ℝ) / c)
      simpa [M, Nat.cast_add, Nat.cast_one] using this
    have hstep : (1 : ℝ) / (M : ℝ) < c / (n : ℝ) := by
      rw [div_lt_div_iff₀ hM_pos hn_pos, one_mul]
      linarith [(div_lt_iff₀ hc).1 hM_gt]
    have hb := hbin_bound n M hn2 hM1 hstep
    refine ⟨n, hn2, lt_of_le_of_lt hb ?_⟩
    apply ENNReal.ofReal_lt_ofReal_iff (by
      have : (1 : ℝ) / (n : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num)]
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      linarith) |>.2
    -- Show `(M.descFactorial n : ℝ) / M ^ n ≤ exp (-2) < 1 / 2 ≤ 1 - 1 / n`.
    by_cases hMn : M < n
    · have h0 : M.descFactorial n = 0 := Nat.descFactorial_eq_zero_iff_lt.2 hMn
      rw [h0, Nat.cast_zero, zero_div]
      have : (1 : ℝ) / (n : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num)]
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      linarith
    · push Not at hMn
      have hdesc : (M.descFactorial n : ℝ) / (M : ℝ) ^ n =
          ∏ j ∈ Finset.range n, (1 - (j : ℝ) / (M : ℝ)) := by
        have hMpow : (M : ℝ) ^ n = ∏ _j ∈ Finset.range n, (M : ℝ) := by
          rw [Finset.prod_const, Finset.card_range]
        rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, hMpow, ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ M := le_trans (le_of_lt (Finset.mem_range.1 hj)) hMn
        rw [Nat.cast_sub hj_le, sub_div, div_self hM_pos.ne']
      have hprod_le : (M.descFactorial n : ℝ) / (M : ℝ) ^ n ≤
          Real.exp (-((n : ℝ) * ((n : ℝ) - 1) / (2 * (M : ℝ)))) := by
        rw [hdesc]
        have hprod_step : ∀ s : Finset ℕ, (∀ j ∈ s, j ≤ M) →
            ∏ j ∈ s, (1 - (j : ℝ) / (M : ℝ)) ≤
              ∏ j ∈ s, Real.exp (-((j : ℝ) / (M : ℝ))) := by
          intro s hs
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            have ha_le : (a : ℝ) ≤ (M : ℝ) := by
              exact_mod_cast hs a (Finset.mem_insert_self _ _)
            have ha0 : 0 ≤ 1 - (a : ℝ) / (M : ℝ) := by
              rw [sub_nonneg, div_le_one hM_pos]; exact ha_le
            have ha_exp : 1 - (a : ℝ) / (M : ℝ) ≤ Real.exp (-((a : ℝ) / (M : ℝ))) := by
              linarith [Real.add_one_le_exp (-((a : ℝ) / (M : ℝ)))]
            have hs0 : 0 ≤ ∏ j ∈ s, (1 - (j : ℝ) / (M : ℝ)) := by
              refine Finset.prod_nonneg fun j hj ↦ ?_
              rw [sub_nonneg, div_le_one hM_pos]
              exact_mod_cast hs j (Finset.mem_insert_of_mem hj)
            exact mul_le_mul ha_exp (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
              hs0 (Real.exp_pos _).le
        calc ∏ j ∈ Finset.range n, (1 - (j : ℝ) / (M : ℝ))
            ≤ ∏ j ∈ Finset.range n, Real.exp (-((j : ℝ) / (M : ℝ))) :=
              hprod_step (Finset.range n) fun j hj ↦ le_trans (le_of_lt (Finset.mem_range.1 hj)) hMn
          _ = Real.exp (∑ j ∈ Finset.range n, -((j : ℝ) / (M : ℝ))) := (Real.exp_sum _ _).symm
          _ = Real.exp (-((n : ℝ) * ((n : ℝ) - 1) / (2 * (M : ℝ)))) := by
              congr 1
              rw [Finset.sum_neg_distrib, ← Finset.sum_div]
              have hsum_nat : 2 * ∑ j ∈ Finset.range n, j = n * (n - 1) := by
                have h1 := Finset.sum_range_id_mul_two n
                linarith
              have hsum_R : ∑ j ∈ Finset.range n, (j : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
                have h2 : (2 : ℝ) * ∑ j ∈ Finset.range n, (j : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
                  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
                    rw [Nat.cast_sub (by omega), Nat.cast_one]
                  rw [← hsub, ← Nat.cast_sum]
                  exact_mod_cast hsum_nat
                linarith
              rw [hsum_R]
              ring
      have hM_le : (M : ℝ) ≤ 2 * ((n : ℝ) / c) := by
        have hfl : (Nat.floor ((n : ℝ) / c) : ℝ) ≤ (n : ℝ) / c := Nat.floor_le (by positivity)
        have hnc_ge1 : (1 : ℝ) ≤ (n : ℝ) / c := by
          rw [one_le_div hc]
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          linarith
        have hM_cast : (M : ℝ) = (Nat.floor ((n : ℝ) / c) : ℝ) + 1 := by
          simp [M, Nat.cast_add, Nat.cast_one]
        linarith
      have hnc_ge16 : 16 ≤ c * (n : ℝ) := by
        have hceil : 16 / c ≤ (Nat.ceil (16 / c) : ℝ) := Nat.le_ceil _
        have hn_cast : (n : ℝ) = (Nat.ceil (16 / c) : ℝ) + 2 := by simp [n]
        have h16 : 16 / c ≤ (n : ℝ) := by linarith
        have := (div_le_iff₀ hc).1 h16
        linarith
      have hexp_ge2 : (2 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) / (2 * (M : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hn_sub : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          linarith
        have h1 : 4 * (M : ℝ) ≤ 8 * ((n : ℝ) / c) := by linarith
        have h2 : 8 * ((n : ℝ) / c) * c = 8 * (n : ℝ) := by field_simp [hc.ne']
        have h3 : 8 * (n : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) * c := by
          nlinarith [mul_le_mul_of_nonneg_left hn_sub hn_pos.le]
        have h4 : 4 * (M : ℝ) * c ≤ (n : ℝ) * ((n : ℝ) - 1) * c := by nlinarith
        have := le_of_mul_le_mul_right h4 hc
        linarith
      have hexp_lt : Real.exp (-((n : ℝ) * ((n : ℝ) - 1) / (2 * (M : ℝ)))) < 1 / 2 := by
        calc Real.exp (-((n : ℝ) * ((n : ℝ) - 1) / (2 * (M : ℝ))))
            ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
          _ < 1 / 2 := by
              rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
              have : (2 : ℝ) < Real.exp 2 := by
                have := Real.add_one_le_exp (2 : ℝ)
                linarith
              norm_num at this ⊢
              linarith
      have hhalf_le : (1 / 2 : ℝ) ≤ 1 - 1 / (n : ℝ) := by
        have : (1 : ℝ) / (n : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hn_pos (by norm_num)]
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          linarith
        linarith
      linarith

/-! ### Lemma `lem:max_dist` (`main.tex:698-704`) -/

/-- **Lemma `lem:max_dist`** (`main.tex:698-704`):
if each component `D_comp i` has expected squared distance to a center `μ_comp i` (in particular
its mean `∫ y, y ∂(D_comp i)`) bounded by `D > 0`, then for `n ≥ 1`, with probability at least
`1 - 1 / n` over `ω ~ jointSampleMeasure n w D_comp`, EVERY component subsample
`componentSubsample ω i` has pairwise distance at most `2 * √D * n` (and hence diameter
`≤ 2 * √D * n`). -/
theorem max_dist_prob_ge {k d n : ℕ} {D : ℝ} (hn : 1 ≤ n) (hD : 0 < D)
    (w : Convexity.StdSimplex ℝ≥0 (Fin k))
    (D_comp : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (D_comp i)]
    (μ_comp : Fin k → EuclideanSpace ℝ (Fin d))
    (hint : ∀ i : Fin k, Integrable (fun x ↦ dist x (μ_comp i) ^ 2) (D_comp i))
    (hvar : ∀ i : Fin k, ∫ x, dist x (μ_comp i) ^ 2 ∂(D_comp i) ≤ D) :
    ENNReal.ofReal (1 - 1 / (n : ℝ)) ≤
      jointSampleMeasure n w D_comp
        {ω | ∀ (i : Fin k), ∀ u ∈ componentSubsample ω i, ∀ v ∈ componentSubsample ω i,
          dist u v ≤ 2 * Real.sqrt D * (n : ℝ)} := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  let J := jointMixtureMeasure w D_comp
  let Jn := jointSampleMeasure n w D_comp
  -- Single-draw Markov bound: `J {(i, x) | D * n ^ 2 < dist x (μ_comp i) ^ 2} ≤ 1 / n ^ 2`.
  let bad1 : Set (Fin k × EuclideanSpace ℝ (Fin d)) :=
    {z | D * (n : ℝ) ^ 2 < dist z.2 (μ_comp z.1) ^ 2}
  have hbad1_meas : MeasurableSet bad1 := by
    have hcont : Measurable fun z : Fin k × EuclideanSpace ℝ (Fin d) ↦
        dist z.2 (μ_comp z.1) ^ 2 := by
      have h1 : Measurable fun z : Fin k × EuclideanSpace ℝ (Fin d) ↦ (z.2, μ_comp z.1) :=
        measurable_snd.prodMk ((measurable_of_finite μ_comp).comp measurable_fst)
      exact (continuous_dist.measurable.comp h1).pow_const 2
    exact measurableSet_lt measurable_const hcont
  have hbad1_le : J bad1 ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
    have hper_comp : ∀ i : Fin k,
        D_comp i {x | D * (n : ℝ) ^ 2 < dist x (μ_comp i) ^ 2} ≤
          ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
      intro i
      let si : Set (EuclideanSpace ℝ (Fin d)) := {x | D * (n : ℝ) ^ 2 < dist x (μ_comp i) ^ 2}
      have hsi_meas : MeasurableSet si :=
        measurableSet_lt measurable_const ((continuous_dist.comp
          (continuous_id.prodMk continuous_const)).measurable.pow_const 2)
      have hmarkov : (D * (n : ℝ) ^ 2) * (D_comp i).real si ≤
          ∫ x, dist x (μ_comp i) ^ 2 ∂(D_comp i) := by
        calc (D * (n : ℝ) ^ 2) * (D_comp i).real si
            = ∫ _x in si, (D * (n : ℝ) ^ 2) ∂(D_comp i) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ x in si, dist x (μ_comp i) ^ 2 ∂(D_comp i) :=
              setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
                (hint i).integrableOn hsi_meas (fun x hx ↦ le_of_lt hx)
          _ ≤ ∫ x, dist x (μ_comp i) ^ 2 ∂(D_comp i) :=
              setIntegral_le_integral (hint i) (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      have hreal_le : (D_comp i).real si ≤ 1 / (n : ℝ) ^ 2 := by
        have hDn2 : 0 < D * (n : ℝ) ^ 2 := by positivity
        rw [le_div_iff₀ (sq_pos_of_pos hn_pos)]
        have : (D * (n : ℝ) ^ 2) * (D_comp i).real si ≤ D := hmarkov.trans (hvar i)
        have hD_mul : D * ((D_comp i).real si * (n : ℝ) ^ 2) ≤ D * 1 := by linarith
        exact le_of_mul_le_mul_left hD_mul hD
      calc D_comp i si = ENNReal.ofReal ((D_comp i).real si) :=
            (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 2) := ENNReal.ofReal_le_ofReal hreal_le
    unfold J jointMixtureMeasure
    rw [measure_finset_sum_apply]
    simp only [smul_apply, smul_eq_mul]
    have hprod_eq : ∀ i : Fin k,
        ((Measure.dirac i).prod (D_comp i)) bad1 =
          D_comp i {x | D * (n : ℝ) ^ 2 < dist x (μ_comp i) ^ 2} := by
      intro i
      rw [Measure.prod_apply hbad1_meas,
        lintegral_dirac' _ (measurable_measure_prodMk_left hbad1_meas)]
      rfl
    simp_rw [hprod_eq]
    calc ∑ i : Fin k, (w.weights i : ℝ≥0∞) *
            D_comp i {x | D * (n : ℝ) ^ 2 < dist x (μ_comp i) ^ 2}
        ≤ ∑ i : Fin k, (w.weights i : ℝ≥0∞) * ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
          gcongr with i
          exact hper_comp i
      _ = (∑ i : Fin k, (w.weights i : ℝ≥0∞)) * ENNReal.ofReal (1 / (n : ℝ) ^ 2) :=
          (Finset.sum_mul _ _ _).symm
      _ = ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
          have hsum : ∑ i : Fin k, (w.weights i : ℝ≥0∞) = 1 := by
            exact_mod_cast w.total_of_fintype
          rw [hsum, one_mul]
  -- Event `goodRad`: every sample point `ω a` lies within `√D * n` of its component center.
  let goodRad : Set (Fin n → Fin k × EuclideanSpace ℝ (Fin d)) :=
    {ω | ∀ a : Fin n, dist (ω a).2 (μ_comp (ω a).1) ^ 2 ≤ D * (n : ℝ) ^ 2}
  have hcompl_eq : goodRadᶜ = ⋃ a : Fin n, {ω | ω a ∈ bad1} := by
    ext ω
    simp [goodRad, bad1]
  have hmeas_goodRad : MeasurableSet goodRad := by
    have : goodRad = (⋃ a : Fin n, {ω | ω a ∈ bad1})ᶜ := by rw [← hcompl_eq, compl_compl]
    rw [this]
    exact (MeasurableSet.iUnion fun a ↦ (measurable_pi_apply a) hbad1_meas).compl
  have hbad_le : Jn goodRadᶜ ≤ ENNReal.ofReal (1 / (n : ℝ)) := by
    rw [hcompl_eq]
    calc Jn (⋃ a : Fin n, {ω | ω a ∈ bad1})
        ≤ ∑ a : Fin n, Jn {ω | ω a ∈ bad1} := measure_iUnion_fintype_le _ _
      _ = ∑ _a : Fin n, J bad1 := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          exact (measurePreserving_eval (fun _ : Fin n ↦ J) a).measure_preimage
            hbad1_meas.nullMeasurableSet
      _ ≤ ∑ _a : Fin n, ENNReal.ofReal (1 / (n : ℝ) ^ 2) :=
          Finset.sum_le_sum fun _ _ ↦ hbad1_le
      _ = (n : ℝ≥0∞) * ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ENNReal.ofReal ((n : ℝ) * (1 / (n : ℝ) ^ 2)) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal (1 / (n : ℝ)) := by
          congr 1
          field_simp [hn_pos.ne']
  have hgoodRad_ge : ENNReal.ofReal (1 - 1 / (n : ℝ)) ≤ Jn goodRad := by
    have hcompl : Jn goodRadᶜ = 1 - Jn goodRad := prob_compl_eq_one_sub hmeas_goodRad
    rw [hcompl] at hbad_le
    have h1n_le1 : 1 / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]; exact_mod_cast hn
    have hsum1 : ENNReal.ofReal (1 - 1 / (n : ℝ)) + ENNReal.ofReal (1 / (n : ℝ)) = 1 := by
      rw [← ENNReal.ofReal_add (by linarith) (by positivity)]
      simp
    have h1 : (1 : ℝ≥0∞) ≤ Jn goodRad + ENNReal.ofReal (1 / (n : ℝ)) :=
      tsub_le_iff_left.1 hbad_le
    have h2 : ENNReal.ofReal (1 - 1 / (n : ℝ)) + ENNReal.ofReal (1 / (n : ℝ)) ≤
        Jn goodRad + ENNReal.ofReal (1 / (n : ℝ)) := hsum1.symm ▸ h1
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h2
  refine hgoodRad_ge.trans (measure_mono ?_)
  intro ω hω i u hu v hv
  simp only [componentSubsample, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and] at hu hv
  rcases hu with ⟨a, ha_eq, rfl⟩
  rcases hv with ⟨b, hb_eq, rfl⟩
  have hrad_nonneg : 0 ≤ Real.sqrt D * (n : ℝ) := mul_nonneg (Real.sqrt_nonneg D) hn_pos.le
  have ha_sq : dist (ω a).2 (μ_comp i) ^ 2 ≤ (Real.sqrt D * (n : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hD.le, ← ha_eq]
    exact hω a
  have hb_sq : dist (ω b).2 (μ_comp i) ^ 2 ≤ (Real.sqrt D * (n : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hD.le, ← hb_eq]
    exact hω b
  have ha_le : dist (ω a).2 (μ_comp i) ≤ Real.sqrt D * (n : ℝ) := by
    nlinarith [dist_nonneg (x := (ω a).2) (y := μ_comp i)]
  have hb_le : dist (ω b).2 (μ_comp i) ≤ Real.sqrt D * (n : ℝ) := by
    nlinarith [dist_nonneg (x := (ω b).2) (y := μ_comp i)]
  have htri : dist (ω a).2 (ω b).2 ≤ dist (ω a).2 (μ_comp i) + dist (ω b).2 (μ_comp i) := by
    rw [dist_comm (ω b).2 (μ_comp i)]
    exact dist_triangle _ _ _
  linarith

/-! ### Theorem `thm:asp_ratio_bound` (`main.tex:673-680, 708-710`) -/

/-- Explicit constant `C(d, D, ρ)` in Theorem `thm:asp_ratio_bound`:
`OC_k(X) ≤ mixOCConst d D ρ * k ^ 2 * Real.log n`. -/
noncomputable def mixOCConst (d : ℕ) (D ρ : ℝ) : ℝ :=
  2 + 2 * Real.logb 2
      (max 2 (2 * Real.sqrt D * (max 1 (ρ * unitBallVol d / 2)) ^ ((1 : ℝ) / (d : ℝ)))) +
    (1 + 3 / (d : ℝ)) / Real.log 2

/-- `0 < mixOCConst d D ρ` for `1 ≤ d`. -/
theorem mixOCConst_pos {d : ℕ} (hd : 1 ≤ d) (D ρ : ℝ) : 0 < mixOCConst d D ρ := by
  unfold mixOCConst
  have hlogA : 0 ≤ Real.logb 2
      (max 2 (2 * Real.sqrt D * (max 1 (ρ * unitBallVol d / 2)) ^ ((1 : ℝ) / (d : ℝ)))) :=
    Real.logb_nonneg (by norm_num) (le_trans (by norm_num) (le_max_left _ _))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  positivity

/-- **Theorem `thm:asp_ratio_bound`** (`main.tex:673-680, 708-710`):
let $\mathcal{D}$ be a $k$-component mixture (`k ≥ 2`) in $\mathbb{R}^d$ (`d ≥ 1`) whose components
satisfy $\mathbb{E}_{x \sim \mathcal{D}^i}[d(x, \mu^i)^2] \le D$ and whose mixture density is
bounded by $\rho > 0$ (`finiteMixtureMeasure w D_comp ≤ ENNReal.ofReal ρ • volume`).
Then for any sample size $n \ge 2$, with probability at least $1 - 2 / n$ over
$\omega \sim \mathcal{D}^n$, the online center complexity satisfies
`onlineCenterMeasure k (sampleSet ω) ≤ mixOCConst d D ρ * k ^ 2 * Real.log n`. -/
theorem mixture_oc_bound {k d n : ℕ} {D ρ : ℝ}
    (hk : 2 ≤ k) (hd : 1 ≤ d) (hn : 2 ≤ n) (hD : 0 < D) (hρ : 0 < ρ)
    (w : Convexity.StdSimplex ℝ≥0 (Fin k))
    (D_comp : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (D_comp i)]
    (μ_comp : Fin k → EuclideanSpace ℝ (Fin d))
    (hint : ∀ i : Fin k, Integrable (fun x ↦ dist x (μ_comp i) ^ 2) (D_comp i))
    (hvar : ∀ i : Fin k, ∫ x, dist x (μ_comp i) ^ 2 ∂(D_comp i) ≤ D)
    (hdens : TauCeti.Probability.finiteMixtureMeasure w D_comp ≤ ENNReal.ofReal ρ • volume) :
    ENNReal.ofReal (1 - 2 / (n : ℝ)) ≤
      jointSampleMeasure n w D_comp
        {ω | (onlineCenterMeasure k (sampleSet ω) : ℝ) ≤
          mixOCConst d D ρ * (k : ℝ) ^ 2 * Real.log (n : ℝ)} := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have hCd_pos : 0 < unitBallVol d := unitBallVol_pos d
  let r : ℝ := (2 / (ρ * unitBallVol d * (n : ℝ) ^ 3)) ^ ((1 : ℝ) / (d : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  let Jn := jointSampleMeasure n w D_comp
  let E_min : Set (Fin n → Fin k × EuclideanSpace ℝ (Fin d)) :=
    {ω | ∀ a b : Fin n, a ≠ b → r ≤ dist (ω a).2 (ω b).2}
  let E_max : Set (Fin n → Fin k × EuclideanSpace ℝ (Fin d)) :=
    {ω | ∀ i : Fin k, ∀ u ∈ componentSubsample ω i, ∀ v ∈ componentSubsample ω i,
      dist u v ≤ 2 * Real.sqrt D * (n : ℝ)}
  -- Pull `min_dist_prob_ge` back from `Measure.pi (finiteMixtureMeasure w D_comp)` to `Jn`.
  have hE_min_ge : ENNReal.ofReal (1 - 1 / (n : ℝ)) ≤ Jn E_min := by
    let S_min : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
      {x | ∀ a b : Fin n, a ≠ b → r ≤ dist (x a) (x b)}
    have hS_meas : MeasurableSet S_min := by
      have h1 : S_min = ⋂ (a : Fin n) (b : Fin n),
          if a ≠ b then {x | r ≤ dist (x a) (x b)} else Set.univ := by
        ext x; simp [S_min]
      rw [h1]
      refine MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ ?_
      split_ifs
      · exact measurableSet_le measurable_const
          (Continuous.dist (continuous_apply a) (continuous_apply b)).measurable
      · exact MeasurableSet.univ
    have hmp := measurePreserving_samplePoints n w D_comp
    have hpre : E_min = (fun (ω : Fin n → Fin k × EuclideanSpace ℝ (Fin d)) (a : Fin n) ↦
        (ω a).2) ⁻¹' S_min := rfl
    rw [hpre, hmp.measure_preimage hS_meas.nullMeasurableSet]
    exact min_dist_prob_ge hd hn hρ (TauCeti.Probability.finiteMixtureMeasure w D_comp) hdens
  have hE_max_ge : ENNReal.ofReal (1 - 1 / (n : ℝ)) ≤ Jn E_max :=
    max_dist_prob_ge (by omega) hD w D_comp μ_comp hint hvar
  -- Measurability of `E_min` and `E_max` (for the 2-event union bound).
  have hE_min_meas : MeasurableSet E_min := by
    have h1 : E_min = ⋂ (a : Fin n) (b : Fin n),
        if a ≠ b then {ω | r ≤ dist (ω a).2 (ω b).2} else Set.univ := by
      ext ω; simp [E_min]
    rw [h1]
    refine MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ ?_
    split_ifs
    · exact measurableSet_le measurable_const
        (continuous_dist.measurable.comp
          ((measurable_snd.comp (measurable_pi_apply a)).prodMk
            (measurable_snd.comp (measurable_pi_apply b))))
    · exact MeasurableSet.univ
  have hE_max_meas : MeasurableSet E_max := by
    have h1 : E_max = ⋂ (a : Fin n) (b : Fin n),
        {ω | (ω a).1 = (ω b).1 → dist (ω a).2 (ω b).2 ≤ 2 * Real.sqrt D * (n : ℝ)} := by
      ext ω
      simp only [E_max, Set.mem_ofPred_eq, Set.mem_iInter, componentSubsample, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h a b hab
        exact h (ω a).1 (ω a).2 ⟨a, rfl, rfl⟩ (ω b).2 ⟨b, hab.symm, rfl⟩
      · rintro h i _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        exact h a b (ha.trans hb.symm)
    rw [h1]
    refine MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ ?_
    have heq_set : {ω : Fin n → Fin k × EuclideanSpace ℝ (Fin d) |
        (ω a).1 = (ω b).1 → dist (ω a).2 (ω b).2 ≤ 2 * Real.sqrt D * (n : ℝ)} =
        {ω | (ω a).1 ≠ (ω b).1} ∪
          {ω | dist (ω a).2 (ω b).2 ≤ 2 * Real.sqrt D * (n : ℝ)} := by
      ext ω; simp [imp_iff_not_or]
    rw [heq_set]
    refine MeasurableSet.union ?_ ?_
    · have hmeas_eq : Measurable fun ω : Fin n → Fin k × EuclideanSpace ℝ (Fin d) ↦
          ((ω a).1, (ω b).1) :=
        (measurable_fst.comp (measurable_pi_apply a)).prodMk
          (measurable_fst.comp (measurable_pi_apply b))
      exact (hmeas_eq (MeasurableSet.of_discrete (s := {p : Fin k × Fin k | p.1 ≠ p.2})))
    · exact measurableSet_le
        (continuous_dist.measurable.comp
          ((measurable_snd.comp (measurable_pi_apply a)).prodMk
            (measurable_snd.comp (measurable_pi_apply b))))
        measurable_const
  -- Combine `E_min` and `E_max` via union bound: `Jn (E_min ∩ E_max) ≥ 1 - 2 / n`.
  have h1n_le1 : 1 / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]; exact_mod_cast (show 1 ≤ n by omega)
  have hcompl_le : ∀ {S : Set (Fin n → Fin k × EuclideanSpace ℝ (Fin d))},
      MeasurableSet S → ENNReal.ofReal (1 - 1 / (n : ℝ)) ≤ Jn S →
      Jn Sᶜ ≤ ENNReal.ofReal (1 / (n : ℝ)) := by
    intro S hS hge
    rw [prob_compl_eq_one_sub hS]
    have hsum1 : ENNReal.ofReal (1 - 1 / (n : ℝ)) + ENNReal.ofReal (1 / (n : ℝ)) = 1 := by
      rw [← ENNReal.ofReal_add (by linarith) (by positivity)]
      simp
    exact tsub_le_iff_left.2 (hsum1.symm.le.trans (add_le_add hge le_rfl))
  have hinter_ge : ENNReal.ofReal (1 - 2 / (n : ℝ)) ≤ Jn (E_min ∩ E_max) := by
    have hbad : Jn (E_min ∩ E_max)ᶜ ≤ ENNReal.ofReal (2 / (n : ℝ)) := by
      rw [Set.compl_inter]
      calc Jn (E_minᶜ ∪ E_maxᶜ)
          ≤ Jn E_minᶜ + Jn E_maxᶜ := measure_union_le _ _
        _ ≤ ENNReal.ofReal (1 / (n : ℝ)) + ENNReal.ofReal (1 / (n : ℝ)) :=
            add_le_add (hcompl_le hE_min_meas hE_min_ge) (hcompl_le hE_max_meas hE_max_ge)
        _ = ENNReal.ofReal (2 / (n : ℝ)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    have h2n_le1 : 2 / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]; exact_mod_cast hn
    rw [prob_compl_eq_one_sub (hE_min_meas.inter hE_max_meas)] at hbad
    have hsum1 : ENNReal.ofReal (1 - 2 / (n : ℝ)) + ENNReal.ofReal (2 / (n : ℝ)) = 1 := by
      rw [← ENNReal.ofReal_add (by linarith) (by positivity)]
      simp
    have h1 : (1 : ℝ≥0∞) ≤ Jn (E_min ∩ E_max) + ENNReal.ofReal (2 / (n : ℝ)) :=
      tsub_le_iff_left.1 hbad
    have h2 : ENNReal.ofReal (1 - 2 / (n : ℝ)) + ENNReal.ofReal (2 / (n : ℝ)) ≤
        Jn (E_min ∩ E_max) + ENNReal.ofReal (2 / (n : ℝ)) := hsum1.symm ▸ h1
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h2
  -- Deterministic bound on `E_min ∩ E_max`.
  refine hinter_ge.trans (measure_mono ?_)
  intro ω ⟨hmin, hmax⟩
  let A : ℝ :=
    max 2 (2 * Real.sqrt D * (max 1 (ρ * unitBallVol d / 2)) ^ ((1 : ℝ) / (d : ℝ)))
  have hA_ge2 : 2 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := by linarith
  let M : ℝ := A * (n : ℝ) ^ ((1 : ℝ) + 3 / (d : ℝ))
  have hM_ge1 : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) + 3 / (d : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by positivity)
    nlinarith
  have hasp_le : ∀ i : Fin k, 2 ≤ (componentSubsample ω i).card →
      aspectRatio (componentSubsample ω i) ≤ M := by
    intro i hcard2
    rw [aspectRatio_eq_div]
    have hdiam_le : Metric.diam (componentSubsample ω i : Set (EuclideanSpace ℝ (Fin d))) ≤
        2 * Real.sqrt D * (n : ℝ) := by
      apply Metric.diam_le_of_forall_dist_le (by positivity)
      intro u hu v hv
      exact hmax i u (Finset.mem_coe.1 hu) v (Finset.mem_coe.1 hv)
    have hmin_ge : r ≤ minPairDist (componentSubsample ω i) := by
      obtain ⟨u, hu, v, hv, huv, heq, _⟩ := exists_minPairDist hcard2
      rw [← heq]
      simp only [componentSubsample, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at hu hv
      rcases hu with ⟨a, _, rfl⟩
      rcases hv with ⟨b, _, rfl⟩
      have hab : a ≠ b := fun h ↦ huv (by rw [h])
      exact hmin a b hab
    have hquot : Metric.diam (componentSubsample ω i : Set (EuclideanSpace ℝ (Fin d))) /
        minPairDist (componentSubsample ω i) ≤ 2 * Real.sqrt D * (n : ℝ) / r :=
      div_le_div₀ (by positivity) hdiam_le hr_pos hmin_ge
    -- Simplify `2 * √D * n / r ≤ A * n ^ (1 + 3 / d)`.
    have hr_inv : (1 : ℝ) / r =
        (ρ * unitBallVol d / 2) ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (3 / (d : ℝ)) := by
      have hsplit : 2 / (ρ * unitBallVol d * (n : ℝ) ^ 3) =
          ((ρ * unitBallVol d / 2) * (n : ℝ) ^ 3)⁻¹ := by
        field_simp [hρ.ne', hCd_pos.ne', hn_pos.ne']
      simp only [r, hsplit, one_div]
      rw [Real.inv_rpow (by positivity), inv_inv, Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      rw [← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul hn_pos.le]
      congr 1
    have h2rn : 2 * Real.sqrt D * (n : ℝ) / r ≤ M := by
      have heq : 2 * Real.sqrt D * (n : ℝ) / r =
          (2 * Real.sqrt D * (ρ * unitBallVol d / 2) ^ ((1 : ℝ) / (d : ℝ))) *
            ((n : ℝ) * (n : ℝ) ^ (3 / (d : ℝ))) := by
        rw [div_eq_mul_one_div, hr_inv]; ring
      have hnpow : (n : ℝ) * (n : ℝ) ^ (3 / (d : ℝ)) = (n : ℝ) ^ ((1 : ℝ) + 3 / (d : ℝ)) := by
        rw [Real.rpow_add hn_pos, Real.rpow_one]
      have hcoeff : 2 * Real.sqrt D * (ρ * unitBallVol d / 2) ^ ((1 : ℝ) / (d : ℝ)) ≤ A := by
        have h1 : (ρ * unitBallVol d / 2) ^ ((1 : ℝ) / (d : ℝ)) ≤
            (max 1 (ρ * unitBallVol d / 2)) ^ ((1 : ℝ) / (d : ℝ)) :=
          Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by positivity)
        exact le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) (le_max_right _ _)
      rw [heq, hnpow]
      exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
    exact hquot.trans h2rn
  have hcov_comp : ∀ x ∈ sampleSet ω, ∃ i : Fin k, x ∈ componentSubsample ω i := by
    intro x hx
    rw [sampleSet_eq_biUnion_componentSubsample] at hx
    simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and] using hx
  have hoc_le := onlineCenterMeasure_le_of_aspectRatio_le hk (componentSubsample ω)
    hcov_comp hM_ge1 hasp_le
  -- Bound `k^2 + k*(k-1) * logb 2 M ≤ mixOCConst d D ρ * k^2 * Real.log n`.
  have hlogn_ge_half : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have hsq : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
        exact lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos (1 / 2)]
    exact hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hlogM : Real.logb 2 M =
      Real.logb 2 A + ((1 : ℝ) + 3 / (d : ℝ)) * (Real.log (n : ℝ) / Real.log 2) := by
    simp only [M]
    rw [Real.logb_mul hA_pos.ne' (Real.rpow_pos_of_pos hn_pos _).ne',
      Real.logb_rpow_eq_mul_logb_of_pos hn_pos]
    rfl
  have hlogA_nonneg : 0 ≤ Real.logb 2 A := Real.logb_nonneg (by norm_num) (by linarith)
  have hlogM_le : Real.logb 2 M ≤
      (2 * Real.logb 2 A + ((1 : ℝ) + 3 / (d : ℝ)) / Real.log 2) * Real.log (n : ℝ) := by
    rw [hlogM]
    have h1 : Real.logb 2 A ≤ 2 * Real.logb 2 A * Real.log (n : ℝ) := by nlinarith
    have h2 : ((1 : ℝ) + 3 / (d : ℝ)) * (Real.log (n : ℝ) / Real.log 2) =
        (((1 : ℝ) + 3 / (d : ℝ)) / Real.log 2) * Real.log (n : ℝ) := by ring
    linarith
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hprod_k : (k : ℝ) * ((k : ℝ) - 1) ≤ (k : ℝ) ^ 2 := by rw [sq]; nlinarith
  have hlogM_nonneg : 0 ≤ Real.logb 2 M := Real.logb_nonneg (by norm_num) hM_ge1
  have hk2_le : (k : ℝ) ^ 2 ≤ 2 * (k : ℝ) ^ 2 * Real.log (n : ℝ) := by
    nlinarith [sq_nonneg (k : ℝ)]
  calc (onlineCenterMeasure k (sampleSet ω) : ℝ)
      ≤ (k : ℝ) ^ 2 + (k : ℝ) * ((k : ℝ) - 1) * Real.logb 2 M := hoc_le
    _ ≤ 2 * (k : ℝ) ^ 2 * Real.log (n : ℝ) + (k : ℝ) ^ 2 * Real.logb 2 M := by
        nlinarith [mul_le_mul_of_nonneg_right hprod_k hlogM_nonneg]
    _ ≤ 2 * (k : ℝ) ^ 2 * Real.log (n : ℝ) +
          (k : ℝ) ^ 2 * ((2 * Real.logb 2 A + ((1 : ℝ) + 3 / (d : ℝ)) / Real.log 2) *
            Real.log (n : ℝ)) := by
        gcongr
    _ = mixOCConst d D ρ * (k : ℝ) ^ 2 * Real.log (n : ℝ) := by
        unfold mixOCConst; ring

/-- The unlabeled finite dataset `{x a | a : Fin n}` extracted from an i.i.d. sample `x`. -/
noncomputable def pointSampleSet {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact Finset.univ.image x

/-- **Theorem `thm:asp_ratio_bound` (marginal i.i.d. form, `main.tex:673-680`)**:
pushed forward to the i.i.d. sample space `(Fin n → EuclideanSpace ℝ (Fin d))` with law
`Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.finiteMixtureMeasure w D_comp)`, with probability
at least `1 - 2 / n` the sampled dataset `pointSampleSet x` satisfies
`onlineCenterMeasure k (pointSampleSet x) ≤ mixOCConst d D ρ * k ^ 2 * Real.log n`. -/
theorem mixture_oc_bound_iid {k d n : ℕ} {D ρ : ℝ}
    (hk : 2 ≤ k) (hd : 1 ≤ d) (hn : 2 ≤ n) (hD : 0 < D) (hρ : 0 < ρ)
    (w : Convexity.StdSimplex ℝ≥0 (Fin k))
    (D_comp : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (D_comp i)]
    (μ_comp : Fin k → EuclideanSpace ℝ (Fin d))
    (hint : ∀ i : Fin k, Integrable (fun x ↦ dist x (μ_comp i) ^ 2) (D_comp i))
    (hvar : ∀ i : Fin k, ∫ x, dist x (μ_comp i) ^ 2 ∂(D_comp i) ≤ D)
    (hdens : TauCeti.Probability.finiteMixtureMeasure w D_comp ≤ ENNReal.ofReal ρ • volume) :
    ENNReal.ofReal (1 - 2 / (n : ℝ)) ≤
      Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.finiteMixtureMeasure w D_comp)
        {x | (onlineCenterMeasure k (pointSampleSet x) : ℝ) ≤
          mixOCConst d D ρ * (k : ℝ) ^ 2 * Real.log (n : ℝ)} := by
  classical
  have hmp := measurePreserving_samplePoints n w D_comp
  have hjoint := mixture_oc_bound hk hd hn hD hρ w D_comp μ_comp hint hvar hdens
  have hpre :
      {ω : Fin n → Fin k × EuclideanSpace ℝ (Fin d) |
        (onlineCenterMeasure k (sampleSet ω) : ℝ) ≤
          mixOCConst d D ρ * (k : ℝ) ^ 2 * Real.log (n : ℝ)} =
      (fun ω a ↦ (ω a).2) ⁻¹'
        {x : Fin n → EuclideanSpace ℝ (Fin d) |
          (onlineCenterMeasure k (pointSampleSet x) : ℝ) ≤
            mixOCConst d D ρ * (k : ℝ) ^ 2 * Real.log (n : ℝ)} := by
    ext ω
    simp [sampleSet, pointSampleSet]
  rw [hpre] at hjoint
  rw [← hmp.map_eq]
  exact hjoint.trans (Measure.le_map_apply hmp.measurable.aemeasurable _)

end Papers.arxiv_2012_14512
