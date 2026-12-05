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

public import PaperLib.Combinatorics.Enumerative.BinomialHarmonic
public import TauCeti.Probability.Distributions.Categorical.Basic
public import TauCeti.Probability.Distributions.Geometric.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Sample Space and Hitting Times for the Coupon Collector's Problem

This module defines the canonical i.i.d. sequence space `ℕ → Fin n` equipped with the infinite
product measure `couponLaw p` of `TauCeti.Probability.categoricalMeasure p`, together with the
1-indexed coupon collection time `collectionTime`, single-coupon hitting times `firstHit`,
subset hitting times `subsetFirstHit`, and shifted-geometric moment and `L²` integrability
theorems used across all four proof approaches in `arXiv:2003.04720v1`.

## Main declarations

* `Papers.arxiv_2003_04720.uniformSimplex`, `Papers.arxiv_2003_04720.couponLaw`:
  the uniform simplex on `Fin n` and the canonical i.i.d. coupon measure on `ℕ → Fin n`.
* `Papers.arxiv_2003_04720.seenUpTo`, `Papers.arxiv_2003_04720.allCollected`,
  `Papers.arxiv_2003_04720.collectionTime`, `Papers.arxiv_2003_04720.firstHit`,
  `Papers.arxiv_2003_04720.subsetFirstHit`:
  1-indexed stopping times for collecting all coupons, a fixed coupon `j`, or a subset `S`.
* `Papers.arxiv_2003_04720.collectionTime_eq_sup'_firstHit`,
  `Papers.arxiv_2003_04720.subsetFirstHit_eq_inf'_firstHit`:
  lattice identities linking total collection time, subset hitting times, and per-coupon hits.
* `Papers.arxiv_2003_04720.hasLaw_subsetFirstHit_sub_one`,
  `Papers.arxiv_2003_04720.integral_subsetFirstHit`,
  `Papers.arxiv_2003_04720.memLp_collectionTime_two`:
  shifted-geometric distribution of `subsetFirstHit` and square-integrability of `collectionTime`.

## Source correspondence

* `coupon_collectors.tex` (Problems setup, lines 70–83, and
  common hitting-time primitives for Sections 1–4).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level errata.
-/

@[expose] public section

open Convexity Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2003_04720

/-! ### Deterministic Hitting-Time Combinatorics -/

/-- The finite set of coupon types collected during the first `k` draws `0, ..., k - 1`. -/
def seenUpTo {n : ℕ} (ω : ℕ → Fin n) (k : ℕ) : Finset (Fin n) :=
  (Finset.range k).image ω

/-- Predicate stating that all `n` coupon types have been collected within the first `k` draws. -/
def allCollected {n : ℕ} (ω : ℕ → Fin n) (k : ℕ) : Prop :=
  seenUpTo ω k = Finset.univ

@[simp]
lemma seenUpTo_zero {n : ℕ} (ω : ℕ → Fin n) : seenUpTo ω 0 = ∅ := by
  simp [seenUpTo]

lemma seenUpTo_succ {n : ℕ} (ω : ℕ → Fin n) (k : ℕ) :
    seenUpTo ω (k + 1) = insert (ω k) (seenUpTo ω k) := by
  simp [seenUpTo, Finset.range_add_one]

lemma mem_seenUpTo_iff {n : ℕ} {ω : ℕ → Fin n} {k : ℕ} {j : Fin n} :
    j ∈ seenUpTo ω k ↔ ∃ r < k, ω r = j := by
  simp [seenUpTo]

lemma seenUpTo_mono {n : ℕ} {ω : ℕ → Fin n} {a b : ℕ} (hab : a ≤ b) :
    seenUpTo ω a ⊆ seenUpTo ω b :=
  Finset.image_subset_image (Finset.range_mono hab)

lemma allCollected_iff {n : ℕ} {ω : ℕ → Fin n} {k : ℕ} :
    allCollected ω k ↔ ∀ j : Fin n, j ∈ seenUpTo ω k := by
  simp [allCollected, Finset.eq_univ_iff_forall]

/-- The 1-indexed number of coupon draws required to complete the collection of all `n` types
(totalized to `0` on sequences that never collect all types). -/
noncomputable def collectionTime {n : ℕ} (ω : ℕ → Fin n) : ℕ :=
  by classical exact if h : ∃ k, allCollected ω k then Nat.find h else 0

/-- The 1-indexed number of coupon draws required to see coupon `j` for the first time
(totalized to `0` on sequences where `j` never appears). -/
noncomputable def firstHit {n : ℕ} (ω : ℕ → Fin n) (j : Fin n) : ℕ :=
  by classical exact if h : ∃ k, j ∈ seenUpTo ω k then Nat.find h else 0

/-- The 1-indexed number of coupon draws required to see at least one coupon from `S`
(totalized to `0` on sequences that never hit `S`). -/
noncomputable def subsetFirstHit {n : ℕ} (ω : ℕ → Fin n) (S : Finset (Fin n)) : ℕ :=
  by classical exact if h : ∃ k, (seenUpTo ω k ∩ S).Nonempty then Nat.find h else 0

lemma firstHit_eq_subsetFirstHit {n : ℕ} (ω : ℕ → Fin n) (j : Fin n) :
    firstHit ω j = subsetFirstHit ω {j} := by
  classical
  have hiff : ∀ k, j ∈ seenUpTo ω k ↔ (seenUpTo ω k ∩ {j}).Nonempty := fun k => by
    simp [Finset.Nonempty]
  simp only [firstHit, subsetFirstHit, hiff]

lemma subsetFirstHit_eq_succ_iff {n : ℕ} {ω : ℕ → Fin n} {S : Finset (Fin n)} {k : ℕ} :
    subsetFirstHit ω S = k + 1 ↔ (∀ r < k, ω r ∉ S) ∧ ω k ∈ S := by
  classical
  simp only [subsetFirstHit]
  constructor
  · intro h
    split_ifs at h with hex
    · have hspec := Nat.find_spec hex
      rw [h] at hspec
      have hmin : ¬ (seenUpTo ω k ∩ S).Nonempty := Nat.find_min hex (by omega)
      have hlt : ∀ r < k, ω r ∉ S := by
        intro r hr hrs
        exact hmin ⟨ω r, Finset.mem_inter.mpr ⟨mem_seenUpTo_iff.mpr ⟨r, hr, rfl⟩, hrs⟩⟩
      obtain ⟨x, hx⟩ := hspec
      rw [Finset.mem_inter, mem_seenUpTo_iff] at hx
      rcases hx with ⟨⟨r, hr, rfl⟩, hrs⟩
      have hrk : r = k := by
        by_contra hne
        exact hlt r (by omega) hrs
      exact ⟨hlt, hrk ▸ hrs⟩
  · rintro ⟨hlt, hk⟩
    have hex : ∃ m, (seenUpTo ω m ∩ S).Nonempty :=
      ⟨k + 1, ⟨ω k, Finset.mem_inter.mpr
        ⟨mem_seenUpTo_iff.mpr ⟨k, Nat.lt_succ_self k, rfl⟩, hk⟩⟩⟩
    rw [dite_eq_left hex]
    refine le_antisymm (Nat.find_min' hex ⟨ω k, Finset.mem_inter.mpr
      ⟨mem_seenUpTo_iff.mpr ⟨k, Nat.lt_succ_self k, rfl⟩, hk⟩⟩) ?_
    by_contra! hlt_find
    obtain ⟨x, hx⟩ := Nat.find_spec hex
    rw [Finset.mem_inter, mem_seenUpTo_iff] at hx
    rcases hx with ⟨⟨r, hr, rfl⟩, hrs⟩
    exact hlt r (by omega) hrs

lemma subsetFirstHit_pos_iff {n : ℕ} {ω : ℕ → Fin n} {S : Finset (Fin n)} :
    0 < subsetFirstHit ω S ↔ ∃ r, ω r ∈ S := by
  constructor
  · intro hpos
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    exact ⟨k, (subsetFirstHit_eq_succ_iff.mp hk).2⟩
  · rintro ⟨r, hr⟩
    classical
    have hex : ∃ m, (seenUpTo ω m ∩ S).Nonempty :=
      ⟨r + 1, ⟨ω r, Finset.mem_inter.mpr
        ⟨mem_seenUpTo_iff.mpr ⟨r, Nat.lt_succ_self r, rfl⟩, hr⟩⟩⟩
    rw [subsetFirstHit, dite_eq_left hex]
    by_contra! hle
    have h0 : Nat.find hex = 0 := Nat.eq_zero_of_le_zero hle
    have hspec := Nat.find_spec hex
    rw [h0, seenUpTo_zero, Finset.empty_inter] at hspec
    exact Finset.not_nonempty_empty hspec

lemma subsetFirstHit_le_iff {n : ℕ} {ω : ℕ → Fin n} {S : Finset (Fin n)}
    (h : ∃ r, ω r ∈ S) (m : ℕ) :
    subsetFirstHit ω S ≤ m ↔ ∃ r < m, ω r ∈ S := by
  classical
  have hex : ∃ k, (seenUpTo ω k ∩ S).Nonempty := by
    obtain ⟨r, hr⟩ := h
    exact ⟨r + 1, ⟨ω r, Finset.mem_inter.mpr
      ⟨mem_seenUpTo_iff.mpr ⟨r, Nat.lt_succ_self r, rfl⟩, hr⟩⟩⟩
  rw [subsetFirstHit, dite_eq_left hex]
  constructor
  · intro hle
    obtain ⟨x, hx⟩ := Nat.find_spec hex
    rw [Finset.mem_inter, mem_seenUpTo_iff] at hx
    rcases hx with ⟨⟨r, hr, rfl⟩, hrs⟩
    exact ⟨r, lt_of_lt_of_le hr hle, hrs⟩
  · rintro ⟨r, hr, hrs⟩
    exact Nat.find_min' hex ⟨ω r, Finset.mem_inter.mpr ⟨mem_seenUpTo_iff.mpr ⟨r, hr, rfl⟩, hrs⟩⟩

lemma firstHit_le_iff {n : ℕ} {ω : ℕ → Fin n} {j : Fin n}
    (h : ∃ r, ω r = j) (m : ℕ) :
    firstHit ω j ≤ m ↔ j ∈ seenUpTo ω m := by
  rw [firstHit_eq_subsetFirstHit, subsetFirstHit_le_iff (by simpa using h) m, mem_seenUpTo_iff]
  simp

lemma collectionTime_le_iff {n : ℕ} {ω : ℕ → Fin n}
    (h : ∃ k, allCollected ω k) (m : ℕ) :
    collectionTime ω ≤ m ↔ allCollected ω m := by
  classical
  rw [collectionTime, dite_eq_left h]
  constructor
  · intro hle
    exact Finset.eq_univ_iff_forall.mpr fun j =>
      seenUpTo_mono hle (allCollected_iff.mp (Nat.find_spec h) j)
  · intro hm
    exact Nat.find_min' h hm

lemma exists_allCollected_of_forall_exists {n : ℕ} {ω : ℕ → Fin n}
    (h : ∀ j : Fin n, ∃ r, ω r = j) :
    ∃ k, allCollected ω k := by
  classical
  choose r hr using h
  refine ⟨Finset.univ.sup r + 1, allCollected_iff.mpr fun j => mem_seenUpTo_iff.mpr ?_⟩
  exact ⟨r j, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ j)), hr j⟩

lemma collectionTime_eq_sup'_firstHit {n : ℕ} [NeZero n] {ω : ℕ → Fin n}
    (h : ∀ j : Fin n, ∃ r, ω r = j) :
    collectionTime ω = Finset.univ.sup' Finset.univ_nonempty (firstHit ω) := by
  have hex := exists_allCollected_of_forall_exists h
  apply le_antisymm
  · rw [collectionTime_le_iff hex, allCollected_iff]
    intro j
    rw [← firstHit_le_iff (h j)]
    exact Finset.le_sup' (firstHit ω) (Finset.mem_univ j)
  · refine Finset.sup'_le Finset.univ_nonempty (firstHit ω) fun j _ => ?_
    rw [firstHit_le_iff (h j)]
    exact allCollected_iff.mp ((collectionTime_le_iff hex (collectionTime ω)).mp le_rfl) j

lemma subsetFirstHit_eq_inf'_firstHit {n : ℕ} {ω : ℕ → Fin n} {S : Finset (Fin n)}
    (hS : S.Nonempty) (h : ∀ j ∈ S, ∃ r, ω r = j) :
    subsetFirstHit ω S = S.inf' hS (firstHit ω) := by
  have ⟨j₀, hj₀⟩ := hS
  obtain ⟨r₀, hr₀⟩ := h j₀ hj₀
  have hhex : ∃ r, ω r ∈ S := ⟨r₀, hr₀ ▸ hj₀⟩
  apply le_antisymm
  · obtain ⟨j, hjS, hinf⟩ := Finset.exists_mem_eq_inf' hS (firstHit ω)
    rw [hinf, subsetFirstHit_le_iff hhex]
    have hj_mem : j ∈ seenUpTo ω (firstHit ω j) :=
      (firstHit_le_iff (h j hjS) (firstHit ω j)).mp le_rfl
    obtain ⟨r, hr, hrj⟩ := mem_seenUpTo_iff.mp hj_mem
    exact ⟨r, hr, hrj ▸ hjS⟩
  · have hpos : 1 ≤ subsetFirstHit ω S := subsetFirstHit_pos_iff.mpr hhex
    have hk : subsetFirstHit ω S = (subsetFirstHit ω S - 1) + 1 :=
      (Nat.sub_add_cancel hpos).symm
    have hmemS : ω (subsetFirstHit ω S - 1) ∈ S := (subsetFirstHit_eq_succ_iff.mp hk).2
    refine (Finset.inf'_le (firstHit ω) hmemS).trans ?_
    rw [firstHit_le_iff (h _ hmemS), hk]
    exact mem_seenUpTo_iff.mpr ⟨subsetFirstHit ω S - 1, Nat.lt_succ_self _, rfl⟩

lemma collectionTime_le_sum_firstHit {n : ℕ} {ω : ℕ → Fin n}
    (h : ∀ j : Fin n, ∃ r, ω r = j) :
    collectionTime ω ≤ ∑ j : Fin n, firstHit ω j := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hex : ∃ k, allCollected ω k := ⟨0, by simp [allCollected]⟩
    have h0 : collectionTime ω = 0 :=
      Nat.eq_zero_of_le_zero ((collectionTime_le_iff hex 0).mpr (by simp [allCollected]))
    simp [h0]
  · have _ : NeZero n := ⟨hn⟩
    rw [collectionTime_eq_sup'_firstHit h]
    refine Finset.sup'_le Finset.univ_nonempty (firstHit ω) fun j _ => ?_
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

/-! ### Canonical Probability Space and Geometric Hitting Laws -/

/-- The uniform probability simplex on `Fin n` for `n ≥ 1`. -/
noncomputable def uniformSimplex (n : ℕ) [NeZero n] : StdSimplex ℝ≥0 (Fin n) where
  weights := Finsupp.equivFunOnFinite.symm fun _ => (n : ℝ≥0)⁻¹
  nonneg := fun _ => bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [NeZero.ne n]

@[simp]
lemma uniformSimplex_weights (n : ℕ) [NeZero n] (i : Fin n) :
    (uniformSimplex n).weights i = (n : ℝ≥0)⁻¹ := by
  simp [uniformSimplex]

/-- The canonical i.i.d. coupon sequence probability measure on `ℕ → Fin n` with coupon
distribution `p`. -/
noncomputable def couponLaw {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n)) : Measure (ℕ → Fin n) :=
  Measure.infinitePi (fun _ : ℕ => TauCeti.Probability.categoricalMeasure p)

instance isProbabilityMeasure_couponLaw {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n)) :
    IsProbabilityMeasure (couponLaw p) := by
  rw [couponLaw]
  infer_instance

private lemma categoricalMeasure_finset {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    (S : Finset (Fin n)) :
    TauCeti.Probability.categoricalMeasure p (S : Set (Fin n)) =
      ∑ j ∈ S, (p.weights j : ℝ≥0∞) := by
  rw [TauCeti.Probability.categoricalMeasure_def]
  simp [Measure.dirac_apply' _ S.measurableSet, Set.indicator, smul_ite]

private lemma categoricalMeasure_compl_finset {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    (S : Finset (Fin n)) :
    TauCeti.Probability.categoricalMeasure p (S : Set (Fin n))ᶜ =
      1 - ∑ j ∈ S, (p.weights j : ℝ≥0∞) := by
  rw [measure_compl S.measurableSet (measure_ne_top _ _), measure_univ,
    categoricalMeasure_finset]

private lemma subsetFirstHit_eq_succ_set {n : ℕ} (S : Finset (Fin n)) (k : ℕ) :
    {ω : ℕ → Fin n | subsetFirstHit ω S = k + 1} =
      ((insert k (Finset.range k) : Finset ℕ) : Set ℕ).pi
        (fun r => if r = k then (S : Set (Fin n)) else (S : Set (Fin n))ᶜ) := by
  ext ω
  simp only [Set.mem_ofPred_eq, subsetFirstHit_eq_succ_iff, Set.mem_pi, Finset.mem_coe,
    Finset.mem_insert, Finset.mem_range]
  constructor
  · rintro ⟨hlt, hk⟩ r (rfl | hr)
    · simp [hk]
    · simp [Nat.ne_of_lt hr, hlt r hr]
  · intro hpi
    refine ⟨fun r hr => ?_, ?_⟩
    · simpa [Nat.ne_of_lt hr] using hpi r (Or.inr hr)
    · simpa using hpi k (Or.inl rfl)

private lemma measurableSet_subsetFirstHit_eq_succ {n : ℕ} (S : Finset (Fin n)) (k : ℕ) :
    MeasurableSet {ω : ℕ → Fin n | subsetFirstHit ω S = k + 1} := by
  rw [subsetFirstHit_eq_succ_set]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun r _ => by
    by_cases hr : r = k <;> simp [hr]

lemma couponLaw_subsetFirstHit_eq_succ {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    (S : Finset (Fin n)) (k : ℕ) :
    couponLaw p {ω | subsetFirstHit ω S = k + 1} =
      (1 - ∑ j ∈ S, (p.weights j : ℝ≥0∞)) ^ k * ∑ j ∈ S, (p.weights j : ℝ≥0∞) := by
  let t : ℕ → Set (Fin n) := fun r => if r = k then (S : Set (Fin n)) else (S : Set (Fin n))ᶜ
  have hm : ∀ r ∈ insert k (Finset.range k), MeasurableSet (t r) := by
    intro r _
    by_cases hr : r = k <;> simp [t, hr]
  rw [subsetFirstHit_eq_succ_set, couponLaw, Measure.infinitePi_pi _ hm,
    Finset.prod_insert Finset.notMem_range_self]
  simp only [t, ↓reduceIte, categoricalMeasure_finset, mul_comm]
  congr 1
  have hprod : (∏ r ∈ Finset.range k, TauCeti.Probability.categoricalMeasure p (t r)) =
      ∏ _r ∈ Finset.range k, (1 - ∑ j ∈ S, (p.weights j : ℝ≥0∞)) := by
    refine Finset.prod_congr rfl fun r hr => ?_
    have hrk : r ≠ k := Nat.ne_of_lt (Finset.mem_range.mp hr)
    simp only [t, ite_eq_right hrk]
    exact categoricalMeasure_compl_finset p S
  rw [hprod, Finset.prod_const, Finset.card_range]

/-- The total weight of a subset `S` of coupons as an element of `unitInterval`. -/
noncomputable def subsetWeightUnit {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    (S : Finset (Fin n)) : unitInterval :=
  ⟨min (∑ j ∈ S, (p.weights j : ℝ)) 1,
    le_min (Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _) zero_le_one,
    min_le_right _ _⟩

lemma subsetWeightUnit_coe {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n)) (S : Finset (Fin n)) :
    (subsetWeightUnit p S : ℝ) = ∑ j ∈ S, (p.weights j : ℝ) := by
  have hle : ∑ j ∈ S, (p.weights j : ℝ) ≤ 1 := by
    have hsum : ∑ j : Fin n, (p.weights j : ℝ) = 1 := by
      exact_mod_cast p.total_of_fintype
    calc
      ∑ j ∈ S, (p.weights j : ℝ) ≤ ∑ j : Fin n, (p.weights j : ℝ) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => NNReal.coe_nonneg _
      _ = 1 := hsum
  simp [subsetWeightUnit, hle]

lemma subsetWeightUnit_ne_zero {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n)) {S : Finset (Fin n)}
    (hS : 0 < ∑ j ∈ S, (p.weights j : ℝ)) :
    subsetWeightUnit p S ≠ 0 := by
  intro h0
  have hcoe : (subsetWeightUnit p S : ℝ) = 0 := congrArg Subtype.val h0
  rw [subsetWeightUnit_coe] at hcoe
  linarith

private lemma measurable_subsetFirstHit {n : ℕ} (S : Finset (Fin n)) :
    Measurable (fun ω : ℕ → Fin n => subsetFirstHit ω S) := by
  refine measurable_to_countable' fun m => ?_
  rcases m with _ | k
  · have hcompl : (fun ω : ℕ → Fin n => subsetFirstHit ω S) ⁻¹' {0} =
        (⋃ k : ℕ, {ω : ℕ → Fin n | subsetFirstHit ω S = k + 1})ᶜ := by
      ext ω
      rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      cases h : subsetFirstHit ω S <;> simp [h]
    rw [hcompl]
    exact MeasurableSet.compl (MeasurableSet.iUnion (measurableSet_subsetFirstHit_eq_succ S))
  · exact measurableSet_subsetFirstHit_eq_succ S k

private lemma couponLaw_subsetFirstHit_eq_geometric {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    {S : Finset (Fin n)} (hunit : subsetWeightUnit p S ≠ 0) (k : ℕ) :
    couponLaw p {ω | subsetFirstHit ω S = k + 1} =
      geometricMeasure (subsetWeightUnit p S) {k} := by
  rw [couponLaw_subsetFirstHit_eq_succ, geometricMeasure_singleton hunit]
  have hsum_eq : (∑ j ∈ S, (p.weights j : ℝ≥0∞)) =
      ENNReal.ofReal (subsetWeightUnit p S : ℝ) := by
    rw [subsetWeightUnit_coe, ENNReal.ofReal_sum_of_nonneg (fun _ _ => NNReal.coe_nonneg _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_coe_nnreal]
  have h1_sub : (1 : ℝ≥0∞) - ENNReal.ofReal (subsetWeightUnit p S : ℝ) =
      ENNReal.ofReal (1 - (subsetWeightUnit p S : ℝ)) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub _ (subsetWeightUnit p S).2.1]
  rw [hsum_eq, h1_sub, ← ENNReal.ofReal_pow (sub_nonneg.mpr (subsetWeightUnit p S).2.2),
    ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr (subsetWeightUnit p S).2.2) k)]

lemma ae_one_le_subsetFirstHit {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n)) {S : Finset (Fin n)}
    (hS : 0 < ∑ j ∈ S, (p.weights j : ℝ)) :
    ∀ᵐ ω ∂couponLaw p, 1 ≤ subsetFirstHit ω S := by
  have hunit : subsetWeightUnit p S ≠ 0 := subsetWeightUnit_ne_zero p hS
  have hsum : (∑' k : ℕ, couponLaw p {ω | subsetFirstHit ω S = k + 1}) = 1 := by
    simp_rw [couponLaw_subsetFirstHit_eq_geometric p hunit]
    have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ => ({k} : Set ℕ)) := by
      intro a b hab
      simp [hab]
    rw [← measure_iUnion hdisj (fun k => measurableSet_singleton k), Set.iUnion_singleton_eq_range,
      Set.range_id']
    exact measure_univ
  have hdisj : Pairwise (Function.onFun Disjoint
      fun k : ℕ => {ω : ℕ → Fin n | subsetFirstHit ω S = k + 1}) :=
    fun a b hab => Set.disjoint_left.mpr fun ω ha hb => by
      rw [Set.mem_ofPred_eq] at ha hb
      omega
  have hunion : couponLaw p (⋃ k : ℕ, {ω | subsetFirstHit ω S = k + 1}) = 1 := by
    rw [measure_iUnion hdisj (measurableSet_subsetFirstHit_eq_succ S), hsum]
  have hcompl : couponLaw p (⋃ k : ℕ, {ω | subsetFirstHit ω S = k + 1})ᶜ = 0 := by
    rw [measure_compl (MeasurableSet.iUnion (measurableSet_subsetFirstHit_eq_succ S))
      (measure_ne_top _ _), hunion, measure_univ]
    simp
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) hcompl
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hω ⊢
  omega

lemma hasLaw_subsetFirstHit_sub_one {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n)) {S : Finset (Fin n)}
    (hS : 0 < ∑ j ∈ S, (p.weights j : ℝ)) :
    HasLaw (fun ω => subsetFirstHit ω S - 1)
      (geometricMeasure (subsetWeightUnit p S)) (couponLaw p) := by
  have hunit : subsetWeightUnit p S ≠ 0 := subsetWeightUnit_ne_zero p hS
  have hmeas : Measurable (fun ω : ℕ → Fin n => subsetFirstHit ω S - 1) :=
    (measurable_subsetFirstHit S).sub measurable_const
  refine ⟨hmeas.aemeasurable, ?_⟩
  refine Measure.ext_of_singleton fun k => ?_
  rw [Measure.map_apply hmeas (measurableSet_singleton k)]
  have hnull : couponLaw p {ω | ¬ 1 ≤ subsetFirstHit ω S} = 0 :=
    ae_iff.mp (ae_one_le_subsetFirstHit p hS)
  have hmeas_eq : couponLaw p ((fun ω : ℕ → Fin n => subsetFirstHit ω S - 1) ⁻¹' {k}) =
      couponLaw p {ω | subsetFirstHit ω S = k + 1} := by
    apply le_antisymm
    · calc
        couponLaw p ((fun ω : ℕ → Fin n => subsetFirstHit ω S - 1) ⁻¹' {k}) ≤
            couponLaw p ({ω | subsetFirstHit ω S = k + 1} ∪
              {ω | ¬ 1 ≤ subsetFirstHit ω S}) := by
          refine measure_mono fun ω hω => ?_
          rw [Set.mem_preimage, Set.mem_singleton_iff] at hω
          by_cases h1 : 1 ≤ subsetFirstHit ω S
          · exact Or.inl (show subsetFirstHit ω S = k + 1 by omega)
          · exact Or.inr h1
        _ ≤ couponLaw p {ω | subsetFirstHit ω S = k + 1} +
              couponLaw p {ω | ¬ 1 ≤ subsetFirstHit ω S} :=
            measure_union_le _ _
        _ = couponLaw p {ω | subsetFirstHit ω S = k + 1} := by rw [hnull, add_zero]
    · refine measure_mono fun ω hω => ?_
      rw [Set.mem_ofPred_eq] at hω
      rw [Set.mem_preimage, Set.mem_singleton_iff, hω, Nat.add_sub_cancel]
  rw [hmeas_eq, couponLaw_subsetFirstHit_eq_geometric p hunit k]

lemma ae_exists_hit {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    (hp : ∀ j : Fin n, 0 < p.weights j) :
    ∀ᵐ ω ∂couponLaw p, ∀ j : Fin n, ∃ r, ω r = j := by
  rw [ae_all_iff]
  intro j
  have hj : 0 < ∑ i ∈ ({j} : Finset (Fin n)), (p.weights i : ℝ) := by
    simpa using hp j
  filter_upwards [ae_one_le_subsetFirstHit p hj] with ω hω
  obtain ⟨r, hr⟩ := subsetFirstHit_pos_iff.mp (lt_of_lt_of_le Nat.zero_lt_one hω)
  exact ⟨r, Finset.mem_singleton.mp hr⟩

lemma ae_allCollected {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    (hp : ∀ j : Fin n, 0 < p.weights j) :
    ∀ᵐ ω ∂couponLaw p, ∃ k, allCollected ω k := by
  filter_upwards [ae_exists_hit p hp] with ω hω
  exact exists_allCollected_of_forall_exists hω

/-! ### Shifted-Geometric Moment and `L²` Integrability Helpers -/

lemma memLp_natCast_of_hasLaw_geometricMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : Ω → ℕ} {q : unitInterval}
    (hq : q ≠ 0) (hG : HasLaw G (geometricMeasure q) P) (r : ℝ≥0) :
    MemLp (fun ω => (G ω : ℝ)) r P := by
  have hcast : HasLaw (fun ω => (G ω : ℝ))
      ((geometricMeasure q).map (Nat.cast : ℕ → ℝ)) P :=
    (hasLaw_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable).comp hG
  have hid : MemLp id r ((geometricMeasure q).map (Nat.cast : ℕ → ℝ)) := by
    refine (memLp_of_mem_interior_integrableExpSet ?_) r
    rw [TauCeti.Probability.integrableExpSet_id_map_cast_geometricMeasure hq]
    have hopen : IsOpen {t : ℝ | (1 - (q : ℝ)) * Real.exp t < 1} :=
      isOpen_lt (continuous_const.mul Real.continuous_exp) continuous_const
    rw [hopen.interior_eq]
    simp [unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hq)]
  rw [← hcast.map_eq] at hid
  exact (memLp_map_measure_iff aestronglyMeasurable_id hcast.aemeasurable).mp hid

lemma memLp_shiftedGeometric {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ} {q : unitInterval}
    (hq : q ≠ 0) (hX : HasLaw (fun ω => X ω - 1) (geometricMeasure q) P)
    (h1 : ∀ᵐ ω ∂P, 1 ≤ X ω) (r : ℝ≥0) :
    MemLp (fun ω => (X ω : ℝ)) r P := by
  have hG := memLp_natCast_of_hasLaw_geometricMeasure hq hX r
  have hsum : MemLp (fun ω => ((X ω - 1 : ℕ) : ℝ) + (1 : ℝ)) r P :=
    hG.add (memLp_const (1 : ℝ))
  refine hsum.ae_eq ?_
  filter_upwards [h1] with ω hω
  rw [Nat.cast_sub hω, Nat.cast_one]
  ring

lemma integral_shiftedGeometric {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ} {q : unitInterval}
    (hq : q ≠ 0) (hX : HasLaw (fun ω => X ω - 1) (geometricMeasure q) P)
    (h1 : ∀ᵐ ω ∂P, 1 ≤ X ω) :
    P[fun ω => (X ω : ℝ)] = (q : ℝ)⁻¹ := by
  have hcast : HasLaw (fun ω => ((X ω - 1 : ℕ) : ℝ))
      ((geometricMeasure q).map (Nat.cast : ℕ → ℝ)) P :=
    (hasLaw_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable).comp hX
  have hintG : Integrable (fun ω => ((X ω - 1 : ℕ) : ℝ)) P :=
    (memLp_natCast_of_hasLaw_geometricMeasure hq hX 1).integrable le_rfl
  have hae : (fun ω => (X ω : ℝ)) =ᵐ[P] fun ω => ((X ω - 1 : ℕ) : ℝ) + 1 := by
    filter_upwards [h1] with ω hω
    rw [Nat.cast_sub hω, Nat.cast_one]
    ring
  rw [integral_congr_ae hae, integral_add hintG (integrable_const (1 : ℝ)),
    TauCeti.Probability.integral_of_hasLaw_map_cast_geometricMeasure hcast,
    integral_const, probReal_univ, one_smul]
  have hqpos : (q : ℝ) ≠ 0 :=
    (unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hq)).ne'
  field_simp
  ring

lemma variance_shiftedGeometric {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ} {q : unitInterval}
    (hq : q ≠ 0) (hX : HasLaw (fun ω => X ω - 1) (geometricMeasure q) P)
    (h1 : ∀ᵐ ω ∂P, 1 ≤ X ω) :
    variance (fun ω => (X ω : ℝ)) P = (1 - (q : ℝ)) / (q : ℝ) ^ 2 := by
  have hcast : HasLaw (fun ω => ((X ω - 1 : ℕ) : ℝ))
      ((geometricMeasure q).map (Nat.cast : ℕ → ℝ)) P :=
    (hasLaw_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable).comp hX
  have hG2 : MemLp (fun ω => ((X ω - 1 : ℕ) : ℝ)) 2 P :=
    memLp_natCast_of_hasLaw_geometricMeasure hq hX 2
  have hae : (fun ω => (X ω : ℝ)) =ᵐ[P] fun ω => ((X ω - 1 : ℕ) : ℝ) + 1 := by
    filter_upwards [h1] with ω hω
    rw [Nat.cast_sub hω, Nat.cast_one]
    ring
  rw [variance_congr hae, variance_add_const hG2.aestronglyMeasurable 1,
    TauCeti.Probability.variance_of_hasLaw_map_cast_geometricMeasure hcast]

lemma integral_subsetFirstHit {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n)) {S : Finset (Fin n)}
    (hS : 0 < ∑ j ∈ S, (p.weights j : ℝ)) :
    (couponLaw p)[fun ω => (subsetFirstHit ω S : ℝ)] = (∑ j ∈ S, (p.weights j : ℝ))⁻¹ := by
  have hunit := subsetWeightUnit_ne_zero p hS
  have hlaw := hasLaw_subsetFirstHit_sub_one p hS
  have h1 := ae_one_le_subsetFirstHit p hS
  rw [integral_shiftedGeometric hunit hlaw h1, subsetWeightUnit_coe]

lemma memLp_firstHit_two {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n)) {j : Fin n}
    (hj : 0 < p.weights j) :
    MemLp (fun ω => (firstHit ω j : ℝ)) 2 (couponLaw p) := by
  have hjS : 0 < ∑ i ∈ ({j} : Finset (Fin n)), (p.weights i : ℝ) := by
    simpa using hj
  have hunit := subsetWeightUnit_ne_zero p hjS
  have hlaw := hasLaw_subsetFirstHit_sub_one p hjS
  have h1 := ae_one_le_subsetFirstHit p hjS
  simpa only [firstHit_eq_subsetFirstHit] using
    (by exact_mod_cast memLp_shiftedGeometric hunit hlaw h1 2 :
      MemLp (fun ω => (subsetFirstHit ω {j} : ℝ)) (2 : ℝ≥0∞) (couponLaw p))

private lemma measurableSet_allCollected {n : ℕ} (m : ℕ) :
    MeasurableSet {ω : ℕ → Fin n | allCollected ω m} := by
  have heq : {ω : ℕ → Fin n | allCollected ω m} =
      ⋂ j : Fin n, ⋃ r ∈ Finset.range m, ((fun ω : ℕ → Fin n => ω r) ⁻¹' {j}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, allCollected_iff, mem_seenUpTo_iff, Set.mem_iInter,
      Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_preimage, Set.mem_singleton_iff]
  rw [heq]
  exact MeasurableSet.iInter fun j => (Finset.range m).measurableSet_biUnion
    fun r _ => measurable_pi_apply r (measurableSet_singleton j)

private lemma measurableSet_collectionTime_eq_succ {n : ℕ} (k : ℕ) :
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
        simp [collectionTime, hno] at hcol
      rw [collectionTime, dite_eq_left hex] at hcol
      refine ⟨hcol ▸ Nat.find_spec hex, Nat.find_min hex (by omega)⟩
    · rintro ⟨hk1, hk0⟩
      have hex : ∃ m, allCollected ω m := ⟨k + 1, hk1⟩
      rw [collectionTime, dite_eq_left hex]
      refine le_antisymm (Nat.find_min' hex hk1) ?_
      by_contra! hlt
      exact hk0 (Finset.univ_subset_iff.mp
        ((Nat.find_spec hex).symm.trans_subset (seenUpTo_mono (Nat.le_of_lt_succ hlt))))
  rw [hset]
  exact (measurableSet_allCollected (k + 1)).inter (measurableSet_allCollected k).compl

private lemma memLp_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} {r : ℝ≥0∞} (hf : ∀ i ∈ s, MemLp (f i) r μ) :
    MemLp (fun ω => ∑ i ∈ s, f i ω) r μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_mem : MemLp (f a) r μ := hf a (Finset.mem_insert_self a s)
    have hs_mem : MemLp (fun ω => ∑ i ∈ s, f i ω) r μ :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    convert ha_mem.add hs_mem using 1
    ext ω
    simp [Finset.sum_insert ha]

lemma memLp_collectionTime_two {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    (hp : ∀ j : Fin n, 0 < p.weights j) :
    MemLp (fun ω => (collectionTime ω : ℝ)) 2 (couponLaw p) := by
  have hmeas : AEStronglyMeasurable (fun ω => (collectionTime ω : ℝ)) (couponLaw p) := by
    refine Measurable.aestronglyMeasurable ?_
    refine Measurable.comp Measurable.of_discrete ?_
    refine measurable_to_countable' fun m => ?_
    rcases m with _ | k
    · have hcompl : (fun ω : ℕ → Fin n => collectionTime ω) ⁻¹' {0} =
          (⋃ k : ℕ, {ω : ℕ → Fin n | collectionTime ω = k + 1})ᶜ := by
        ext ω
        rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
        cases h : collectionTime ω <;> simp [h]
      rw [hcompl]
      exact MeasurableSet.compl (MeasurableSet.iUnion measurableSet_collectionTime_eq_succ)
    · exact measurableSet_collectionTime_eq_succ k
  have hsum : MemLp (fun ω => ∑ j : Fin n, (firstHit ω j : ℝ)) 2 (couponLaw p) :=
    memLp_finset_sum_aux Finset.univ fun j _ => memLp_firstHit_two p (hp j)
  refine hsum.mono' hmeas ?_
  filter_upwards [ae_exists_hit p hp] with ω hω
  rw [Real.norm_natCast]
  exact_mod_cast collectionTime_le_sum_firstHit hω

lemma integrable_collectionTime {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    (hp : ∀ j : Fin n, 0 < p.weights j) :
    Integrable (fun ω => (collectionTime ω : ℝ)) (couponLaw p) :=
  (memLp_collectionTime_two p hp).integrable one_le_two

end Papers.arxiv_2003_04720
