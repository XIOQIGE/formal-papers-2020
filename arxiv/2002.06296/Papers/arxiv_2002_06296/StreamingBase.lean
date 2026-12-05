module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Dan Feldman, Harry
   Lang, Daniela Rus, Adiel Statman, "Sparse Coresets for SVD on Infinite Streams",
   arXiv:2002.06296, https://arxiv.org/abs/2002.06296. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2002_06296.Defs
public import Papers.arxiv_2002_06296.Sensitivity

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Infinite-Stream Measure, Streaming Algorithm Invariants, and Lemmas 4–6 (arXiv:2002.06296)

Deterministic invariants of Algorithm 2 (`alg:main`, `main.tex:402-465`) and its realization as a
`Cslib.Streaming.Algorithm`, the infinite-stream product probability measure `streamMeasure` via
`MeasureTheory.Measure.infinitePi`, its exact pushforward to the finite Bernoulli survival grid
`bernoulliGridPMF`, and single-sampler Lemmas 4, 5, and 6 (`main.tex:520-560`), including the
Case-1 counterexample refuting Lemma 5's literal equality `𝔼[|M_y^{(n)}|] = 1` (`main.tex:533`).

## Main definitions

- `streamPrefixList`: Finite list prefix `[a 0, ..., a (n - 1)]` of an infinite stream.
- `uniformUnitMeasure`, `streamMeasure`, `tapeOf`: Genuine infinite product probability measure
  `Measure.infinitePi` on coin tapes `(Fin k × ℕ) → ℝ` with uniform `[0, 1)` marginals.
- `bernoulliEntryPMF`, `singleSamplerPMF`, `bernoulliGridPMF`, `survivalGrid`: Finite-prefix
  discrete Bernoulli law and its exact measure pushforward from `streamMeasure`.
- `keptSet`, `emptyProb`, `gridRow`, `gridSingletons`, `gridTotalRows`: Grid projections.

## Main results

- `samplerState_eq_threshold_filter`: Deterministic monotonicity invariant of Algorithm 2.
- `svdStreamingAlgorithm_gram`, `svdStreamingAlgorithm_samplers`,
  `svdStreamingAlgorithm_storedRows`, `svdStreamingAlgorithm_totalRowSpace`: Exact correspondence
  with `Cslib.Streaming.Algorithm`.
- `streamMeasure_preimage_survivalGrid`: Pushforward of `streamMeasure` to `bernoulliGridPMF`.
- `prob_singleton_eq_given_card_eq_one` (Lemma 4), `expected_sampler_card_le_one`,
  `expected_sampler_card_lt_one`, `expected_sampler_card_eq_one_counterexample` (Lemma 5),
  `prob_singleton_ge_quarter` and `prob_singleton_ge_one_third` (Lemma 6).
-/

public section

namespace Papers.arxiv_2002_06296

open scoped ENNReal Matrix RealInnerProductSpace

noncomputable section

/-! ### Deterministic streaming invariants and `Cslib.Streaming.Algorithm` correspondence -/

/-- Monotonicity invariant of Algorithm 2: because `keepThreshold a n i` is antitone in `n`, a
row `i < n` survives in `samplerState a u n` if and only if its single coin `u i` satisfies
`u i ≤ keepThreshold a n i`. -/
theorem samplerState_eq_threshold_filter {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d))
    (u : ℕ → ℝ) (n : ℕ) :
    samplerState a u n =
      Finset.univ.filter (fun i : Fin n ↦ u i.val ≤ keepThreshold a n i) := by
  induction n with
  | zero =>
    ext i
    exact Fin.elim0 i
  | succ n ih =>
    ext i
    rw [samplerState_succ, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map, Finset.mem_singleton,
      Fin.castSuccEmb_apply]
    refine ⟨fun h ↦ h.2, ?_⟩
    refine Fin.lastCases (fun hle ↦ ⟨Or.inr rfl, hle⟩) (fun j hle ↦ ⟨Or.inl ⟨j, ?_, rfl⟩, hle⟩) i
    rw [ih, Finset.mem_filter]
    exact ⟨Finset.mem_univ j, hle.trans (keepThreshold_step_antitone a n j)⟩

/-- Finite prefix list `[a 0, ..., a (n - 1)]` of an infinite stream `a : ℕ → ℝ^d`. -/
def streamPrefixList {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → List (EuclideanSpace ℝ (Fin d))
  | 0 => []
  | n + 1 => streamPrefixList a n ++ [a n]

/-- Base equation `streamPrefixList a 0 = []`. -/
@[simp]
theorem streamPrefixList_zero {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) :
    streamPrefixList a 0 = [] := by
  rfl

/-- Step equation `streamPrefixList a (n + 1) = streamPrefixList a n ++ [a n]`. -/
@[simp]
theorem streamPrefixList_succ {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    streamPrefixList a (n + 1) = streamPrefixList a n ++ [a n] := by
  rfl

/-- Length of `streamPrefixList a n` is `n`. -/
@[simp]
theorem length_streamPrefixList {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    (streamPrefixList a n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

private theorem state_append_singleton {Q S O : Type*}
    (alg : Cslib.Streaming.Algorithm Q S O) (xs : List S) (x : S) :
    alg.state (xs ++ [x]) = alg.update (alg.state xs) x := by
  have haux : ∀ (q : Q) (s : List S),
      alg.stateFrom q (s ++ [x]) = alg.update (alg.stateFrom q s) x := by
    intro q s
    induction s generalizing q with
    | nil => simp [Cslib.Streaming.Algorithm.stateFrom]
    | cons y ys ih =>
      simp only [List.cons_append, Cslib.Streaming.Algorithm.stateFrom_cons]
      exact ih (alg.update q y)
  simpa [Cslib.Streaming.Algorithm.state] using haux alg.init xs

/-- After reading `streamPrefixList a n`, `svdStreamingAlgorithm` holds the exact Gram matrix
`Ψ_n = A_nᵀ A_n`. -/
theorem svdStreamingAlgorithm_gram {d k : ℕ}
    (sens : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Fin k → ℕ → ℝ) (a : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ((svdStreamingAlgorithm sens u).state (streamPrefixList a n)).gram = gramPrefix a n := by
  induction n with
  | zero =>
    simp [Cslib.Streaming.Algorithm.state, Cslib.Streaming.Algorithm.stateFrom,
      svdStreamingAlgorithm_init]
  | succ n ih =>
    rw [streamPrefixList_succ, state_append_singleton, svdStreamingAlgorithm_update, ih,
      gramPrefix_succ]

private theorem list_filter_filterMap {α β : Type*} (l : List α) (f : α → Option β)
    (p : β → Bool) :
    (l.filterMap f).filter p =
      l.filterMap (fun a ↦
        match f a with | some b => if p b then some b else none | none => none) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hfx : f x with
    | none => simp [hfx, ih]
    | some b =>
      cases hpb : p b <;> simp [hfx, hpb, ih]

/-- Exact sampler-list invariant for `svdStreamingAlgorithm gramSensitivity`: after processing the
first `n` rows, sampler `y` stores the ordered list of `(i, a i)` pairs with `i ∈ samplerState`. -/
theorem svdStreamingAlgorithm_samplers {d k : ℕ}
    (a : ℕ → EuclideanSpace ℝ (Fin d)) (u : Fin k → ℕ → ℝ) (n : ℕ) (y : Fin k) :
    ((svdStreamingAlgorithm gramSensitivity u).state (streamPrefixList a n)).samplers y =
      (List.finRange n).filterMap (fun i : Fin n ↦
        if u y i.val ≤ keepThreshold a n i then some (i.val, a i.val) else none) := by
  induction n with
  | zero =>
    simp [Cslib.Streaming.Algorithm.state, Cslib.Streaming.Algorithm.stateFrom,
      svdStreamingAlgorithm_init]
  | succ n ih =>
    have hstep :
        ((svdStreamingAlgorithm gramSensitivity u).state (streamPrefixList a n)).step = n := by
      rw [svdStreamingAlgorithm_step, length_streamPrefixList]
    have hgram :
        ((svdStreamingAlgorithm gramSensitivity u).state (streamPrefixList a n)).gram =
          gramPrefix a n :=
      svdStreamingAlgorithm_gram gramSensitivity u a n
    rw [streamPrefixList_succ, state_append_singleton, svdStreamingAlgorithm_update]
    dsimp +zetaHave only
    rw [ih, hstep, hgram]
    set Ψ' := gramPrefix a n + Matrix.vecMulVec (a n).ofLp (a n).ofLp
    have hΨ' : Ψ' = (prefixMatrix a (n + 1))ᵀ * prefixMatrix a (n + 1) := by
      change gramPrefix a n + Matrix.vecMulVec (a n).ofLp (a n).ofLp = _
      rw [← gramPrefix_succ, gramPrefix_eq_transpose_mul]
    have hthresh_eq : ∀ i : Fin (n + 1),
        (if (Ψ'.rank : ℝ) = 0 then 0
          else gramSensitivity Ψ' (a i.val) /
            (gramSensitivity Ψ' (a i.val) + (Ψ'.rank : ℝ))) =
          keepThreshold a (n + 1) i := by
      intro i
      rw [hΨ', rank_transpose_mul_self, ← rowVec_prefixMatrix a (n + 1) i,
        gramSensitivity_eq_sensitivity (prefixMatrix a (n + 1)) i]
      by_cases hr0 : (prefixMatrix a (n + 1)).rank = 0
      · have hrR : ((prefixMatrix a (n + 1)).rank : ℝ) = 0 := by exact_mod_cast hr0
        simp only [hrR, ↓reduceIte, keepThreshold_eq_zero_of_rank_eq_zero a (n + 1) i hr0]
      · have hr_pos : 0 < (prefixMatrix a (n + 1)).rank := Nat.pos_of_ne_zero hr0
        have hrR : ((prefixMatrix a (n + 1)).rank : ℝ) ≠ 0 := by exact_mod_cast hr0
        simp only [hrR, ↓reduceIte, keepThreshold_of_rank_pos a (n + 1) i hr_pos]
    rw [List.filter_append, list_filter_filterMap]
    have hfin_succ : List.finRange (n + 1) =
        (List.finRange n).map Fin.castSucc ++ [Fin.last n] := by
      apply List.ext_getElem
      · simp
      · intro m hm1 hm2
        simp only [List.getElem_finRange]
        by_cases hmn : m < n
        · rw [List.getElem_append_left (by simpa using hmn), List.getElem_map]
          simp
        · have hmeq : m = n := by
            simp only [List.length_finRange] at hm1
            omega
          subst hmeq
          rw [List.getElem_append_right (by simp)]
          simp [Fin.ext_iff]
    rw [hfin_succ, List.filterMap_append, List.filterMap_map]
    congr 1
    · refine List.filterMap_congr fun i _ ↦ ?_
      dsimp only [Function.comp_apply, Fin.val_castSucc]
      have hki := hthresh_eq i.castSucc
      dsimp only [Fin.val_castSucc] at hki
      by_cases hold : u y i.val ≤ keepThreshold a n i
      · simp only [hold, ↓reduceIte, hki, decide_eq_true_eq]
      · have hnew : ¬ (u y i.val ≤ keepThreshold a (n + 1) i.castSucc) := fun h ↦
          hold (h.trans (keepThreshold_step_antitone a n i))
        simp [hold, hnew]
    · have hkl := hthresh_eq (Fin.last n)
      dsimp only [Fin.val_last] at hkl
      simp only [List.filter_cons, List.filter_nil, List.filterMap_cons, List.filterMap_nil,
        Fin.val_last, hkl]
      by_cases hlast : u y n ≤ keepThreshold a (n + 1) (Fin.last n) <;> simp [hlast]

/-- Stored row count of `svdStreamingAlgorithm gramSensitivity` matches `totalStoredRows`. -/
theorem svdStreamingAlgorithm_storedRows {d k : ℕ}
    (a : ℕ → EuclideanSpace ℝ (Fin d)) (u : Fin k → ℕ → ℝ) (n : ℕ) :
    ((svdStreamingAlgorithm gramSensitivity u).state (streamPrefixList a n)).storedRows =
      totalStoredRows a u n := by
  rw [StreamState.storedRows_eq, totalStoredRows_eq_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [svdStreamingAlgorithm_samplers, samplerState_eq_threshold_filter]
  have hlen : ∀ (l : List (Fin n)) (p : Fin n → Prop) [DecidablePred p],
      (l.filterMap (fun i ↦ if p i then some (i.val, a i.val) else none)).length =
        (l.filter (fun i ↦ decide (p i))).length := by
    intro l p _
    induction l with
    | nil => rfl
    | cons x xs ih =>
      by_cases hx : p x <;> simp [hx, ih]
  rw [hlen]
  have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
  have hcard := List.toFinset_card_of_nodup (hnodup.filter (fun i : Fin n ↦
    decide (u y i.val ≤ keepThreshold a n i)))
  rw [← hcard]
  congr 1
  ext i
  simp

/-- Total row space of `svdStreamingAlgorithm gramSensitivity` equals `2 d + totalStoredRows`. -/
theorem svdStreamingAlgorithm_totalRowSpace {d k : ℕ}
    (a : ℕ → EuclideanSpace ℝ (Fin d)) (u : Fin k → ℕ → ℝ) (n : ℕ) :
    ((svdStreamingAlgorithm gramSensitivity u).state (streamPrefixList a n)).totalRowSpace =
      2 * d + totalStoredRows a u n := by
  rw [StreamState.totalRowSpace_eq, svdStreamingAlgorithm_storedRows]

/-! ### Infinite-stream product probability space and finite survival-grid pushforward -/

/-- Uniform probability measure on `[0, 1) ⊆ ℝ`. -/
def uniformUnitMeasure : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)

/-- `uniformUnitMeasure` is a genuine probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUniformUnitMeasure :
    MeasureTheory.IsProbabilityMeasure uniformUnitMeasure := by
  constructor
  simp [uniformUnitMeasure, Real.volume_Ico]

/-- CDF of `uniformUnitMeasure` on `[0, 1]`: `Pr(U ≤ q) = q`. -/
theorem uniformUnitMeasure_Iic {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    uniformUnitMeasure (Set.Iic q) = ENNReal.ofReal q := by
  rw [uniformUnitMeasure, MeasureTheory.Measure.restrict_apply measurableSet_Iic]
  rcases eq_or_lt_of_le hq1 with rfl | hq_lt
  · have hinter : Set.Iic (1 : ℝ) ∩ Set.Ico 0 1 = Set.Ico 0 1 :=
      Set.inter_eq_right.mpr fun x hx ↦ hx.2.le
    rw [hinter, Real.volume_Ico]
    norm_num
  · have hinter : Set.Iic q ∩ Set.Ico (0 : ℝ) 1 = Set.Icc 0 q := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ico, Set.mem_Icc]
      constructor
      · intro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · intro ⟨h1, h2⟩; exact ⟨h2, h1, lt_of_le_of_lt h2 hq_lt⟩
    rw [hinter, Real.volume_Icc, sub_zero]

/-- Complementary CDF of `uniformUnitMeasure` on `[0, 1]`: `Pr(U > q) = 1 - q`. -/
theorem uniformUnitMeasure_Iic_compl {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    uniformUnitMeasure (Set.Iic q)ᶜ = 1 - ENNReal.ofReal q := by
  rw [MeasureTheory.prob_compl_eq_one_sub measurableSet_Iic, uniformUnitMeasure_Iic hq0 hq1]

/-- Infinite product probability measure on coin tapes `(Fin k × ℕ) → ℝ` with independent
`Uniform[0, 1)` entries, supporting arbitrary finite prefix lengths `n : ℕ` simultaneously. -/
def streamMeasure (k : ℕ) : MeasureTheory.Measure ((Fin k × ℕ) → ℝ) :=
  MeasureTheory.Measure.infinitePi (fun _ : Fin k × ℕ ↦ uniformUnitMeasure)

/-- `streamMeasure k` is a probability measure on `(Fin k × ℕ) → ℝ`. -/
instance instIsProbabilityMeasureStreamMeasure (k : ℕ) :
    MeasureTheory.IsProbabilityMeasure (streamMeasure k) := by
  unfold streamMeasure
  infer_instance

/-- Curried coin tape `Fin k → ℕ → ℝ` extracted from an outcome `ω : (Fin k × ℕ) → ℝ`. -/
def tapeOf {k : ℕ} (ω : (Fin k × ℕ) → ℝ) : Fin k → ℕ → ℝ :=
  fun y t ↦ ω (y, t)

/-- Evaluation of `tapeOf`. -/
@[simp]
theorem tapeOf_apply {k : ℕ} (ω : (Fin k × ℕ) → ℝ) (y : Fin k) (t : ℕ) :
    tapeOf ω y t = ω (y, t) := by
  rfl

/-- Survival indicator grid `g(y, i) = decide(ω(y, i) ≤ keepThreshold a n i)` at step `n`. -/
def survivalGrid {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) (k n : ℕ)
    (ω : (Fin k × ℕ) → ℝ) : (Fin k × Fin n) → Bool :=
  fun p ↦ decide (ω (p.1, p.2.val) ≤ keepThreshold a n p.2)

/-- Evaluation of `survivalGrid`. -/
@[simp]
theorem survivalGrid_apply {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) (k n : ℕ)
    (ω : (Fin k × ℕ) → ℝ) (y : Fin k) (i : Fin n) :
    survivalGrid a k n ω (y, i) = decide (ω (y, i.val) ≤ keepThreshold a n i) := by
  rfl

/-- Bernoulli marginal law of indicator `a_i ∈ M_y^{(n)}` with success probability
`γ_i = keepThreshold a n i`. -/
def bernoulliEntryPMF {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) (i : Fin n) :
    PMF Bool :=
  ⟨fun b ↦ if b then ENNReal.ofReal (keepThreshold a n i)
      else 1 - ENNReal.ofReal (keepThreshold a n i), by
    convert hasSum_fintype (fun b : Bool ↦
      if b then ENNReal.ofReal (keepThreshold a n i)
      else 1 - ENNReal.ofReal (keepThreshold a n i))
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    have hle : ENNReal.ofReal (keepThreshold a n i) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (keepThreshold_le_one a n i)
    exact (add_tsub_cancel_of_le hle).symm⟩

/-- Single-sampler product Bernoulli law on `Fin n → Bool`. -/
def singleSamplerPMF {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    PMF (Fin n → Bool) :=
  Cslib.Probability.PMF.pi (bernoulliEntryPMF a n)

/-- Joint `k × n` product Bernoulli law on `(Fin k × Fin n) → Bool`. -/
def bernoulliGridPMF {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) (k n : ℕ) :
    PMF ((Fin k × Fin n) → Bool) :=
  Cslib.Probability.PMF.pi (fun p : Fin k × Fin n ↦ bernoulliEntryPMF a n p.2)

/-- Characterization of `bernoulliGridPMF` as a product PMF over `Fin k × Fin n`. -/
theorem bernoulliGridPMF_eq_pi {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) (k n : ℕ) :
    bernoulliGridPMF a k n =
      Cslib.Probability.PMF.pi (fun p : Fin k × Fin n ↦ bernoulliEntryPMF a n p.2) := by
  rfl

/-- Evaluation of `bernoulliEntryPMF` at `true` in `ℝ`. -/
theorem bernoulliEntryPMF_true_toReal {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d))
    (n : ℕ) (i : Fin n) :
    (bernoulliEntryPMF a n i true).toReal = keepThreshold a n i := by
  change (ENNReal.ofReal (keepThreshold a n i)).toReal = keepThreshold a n i
  exact ENNReal.toReal_ofReal (keepThreshold_nonneg a n i)

/-- Evaluation of `bernoulliEntryPMF` at `false` in `ℝ`. -/
theorem bernoulliEntryPMF_false_toReal {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d))
    (n : ℕ) (i : Fin n) :
    (bernoulliEntryPMF a n i false).toReal = 1 - keepThreshold a n i := by
  have hleE : ENNReal.ofReal (keepThreshold a n i) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (keepThreshold_le_one a n i)
  change (1 - ENNReal.ofReal (keepThreshold a n i)).toReal = 1 - keepThreshold a n i
  rw [ENNReal.toReal_sub_of_le hleE ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_ofReal (keepThreshold_nonneg a n i)]

private theorem streamMeasure_preimage_survivalGrid_singleton {d k n : ℕ}
    (a : ℕ → EuclideanSpace ℝ (Fin d)) (g : (Fin k × Fin n) → Bool) :
    MeasurableSet (survivalGrid a k n ⁻¹' {g}) ∧
      streamMeasure k (survivalGrid a k n ⁻¹' {g}) = bernoulliGridPMF a k n g := by
  let emb : Fin k × Fin n → Fin k × ℕ := fun p ↦ (p.1, p.2.val)
  have hemb_inj : Function.Injective emb := by
    intro ⟨y1, i1⟩ ⟨y2, i2⟩ h
    simp only [emb, Prod.mk.injEq] at h
    exact Prod.ext h.1 (Fin.ext h.2)
  let I : Finset (Fin k × ℕ) := Finset.univ.image emb
  let t : (Fin k × ℕ) → Set ℝ := fun q ↦
    if h : q.2 < n then
      if g (q.1, ⟨q.2, h⟩) then Set.Iic (keepThreshold a n ⟨q.2, h⟩)
      else (Set.Iic (keepThreshold a n ⟨q.2, h⟩))ᶜ
    else Set.univ
  have hpre : survivalGrid a k n ⁻¹' {g} = Set.pi (I : Set (Fin k × ℕ)) t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe, I,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hEq q ⟨⟨y, i⟩, hq⟩
      subst hq
      have hp : survivalGrid a k n ω (y, i) = g (y, i) := congrFun hEq (y, i)
      simp only [emb, t, i.isLt, ↓reduceDIte, Fin.eta]
      cases hg : g (y, i) with
      | true =>
        simp only [hg] at hp ⊢
        simpa [survivalGrid] using hp
      | false =>
        simp only [hg, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff, Set.mem_Iic] at hp ⊢
        simpa [survivalGrid] using hp
    · intro hpi
      ext ⟨y, i⟩
      have hmem := hpi (y, i.val) ⟨(y, i), rfl⟩
      simp only [t, i.isLt, ↓reduceDIte, Fin.eta] at hmem
      cases hg : g (y, i) with
      | true =>
        simp only [hg, ↓reduceIte, Set.mem_Iic] at hmem
        simp [survivalGrid, hmem]
      | false =>
        simp only [hg, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff, Set.mem_Iic] at hmem
        simp [survivalGrid, hmem]
  have hmt : ∀ q ∈ I, MeasurableSet (t q) := by
    intro q _
    dsimp only [t]
    split_ifs
    · exact measurableSet_Iic
    · exact measurableSet_Iic.compl
    · exact MeasurableSet.univ
  refine ⟨by rw [hpre]; exact MeasurableSet.pi I.countable_toSet hmt, ?_⟩
  rw [hpre, streamMeasure,
    MeasureTheory.Measure.infinitePi_pi (fun _ : Fin k × ℕ ↦ uniformUnitMeasure) hmt,
    Finset.prod_image (fun p1 _ p2 _ h ↦ hemb_inj h), bernoulliGridPMF,
    Cslib.Probability.PMF.pi_apply]
  refine Finset.prod_congr rfl fun ⟨y, i⟩ _ ↦ ?_
  simp only [emb, t, i.isLt, ↓reduceDIte, Fin.eta]
  cases hg : g (y, i) with
  | true =>
    simp only [↓reduceIte]
    exact uniformUnitMeasure_Iic (keepThreshold_nonneg a n i) (keepThreshold_le_one a n i)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact uniformUnitMeasure_Iic_compl (keepThreshold_nonneg a n i) (keepThreshold_le_one a n i)

/-- **Exact pushforward identity**: for every finite-grid event `E`, the probability under the
infinite-stream measure `streamMeasure k` equals `(bernoulliGridPMF a k n).toOuterMeasure E`. -/
theorem streamMeasure_preimage_survivalGrid {d k n : ℕ}
    (a : ℕ → EuclideanSpace ℝ (Fin d)) (E : Set ((Fin k × Fin n) → Bool)) :
    streamMeasure k (survivalGrid a k n ⁻¹' E) = (bernoulliGridPMF a k n).toOuterMeasure E := by
  classical
  let sE : Finset ((Fin k × Fin n) → Bool) := Finset.univ.filter (fun g ↦ g ∈ E)
  have hunion : survivalGrid a k n ⁻¹' E = ⋃ g ∈ sE, survivalGrid a k n ⁻¹' {g} := by
    ext ω
    simp [sE]
  have hdisj : (sE : Set ((Fin k × Fin n) → Bool)).PairwiseDisjoint
      (fun g ↦ survivalGrid a k n ⁻¹' {g}) := by
    intro g1 _ g2 _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.symm.trans h2)
  rw [hunion, MeasureTheory.measure_biUnion_finset hdisj
    (fun g _ ↦ (streamMeasure_preimage_survivalGrid_singleton a g).1)]
  simp_rw [(streamMeasure_preimage_survivalGrid_singleton a _).2]
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toMeasure_apply_eq_tsum, tsum_fintype]
  dsimp only [sE]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  by_cases hg : g ∈ E <;> simp [hg]

/-! ### Single-sampler analysis: Lemmas 4, 5, and 6 (`main.tex:520-560`) -/

/-- Set of kept indices `{i : Fin n | b i = true}` of a Boolean sampler vector `b`. -/
def keptSet {n : ℕ} (b : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ b i = true

/-- Membership characterization for `keptSet`. -/
@[simp]
theorem mem_keptSet_iff {n : ℕ} (b : Fin n → Bool) (i : Fin n) :
    i ∈ keptSet b ↔ b i = true := by
  simp [keptSet]

/-- Cardinality of `keptSet b` expressed as a sum of `0`/`1` indicators. -/
theorem card_keptSet_eq_sum {n : ℕ} (b : Fin n → Bool) :
    ((keptSet b).card : ℝ) = ∑ i : Fin n, (if b i then (1 : ℝ) else 0) := by
  simp [keptSet, Finset.sum_boole]

/-- Empty-sampler probability `ξ = ∏_{ℓ=1}^n (1 - γ_ℓ)` (`main.tex:524`). -/
def emptyProb {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) : ℝ :=
  ∏ i : Fin n, (1 - keepThreshold a n i)

/-- `emptyProb a n` is strictly positive for all `a` and `n`. -/
theorem emptyProb_pos {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    0 < emptyProb a n :=
  Finset.prod_pos fun i _ ↦ sub_pos.mpr (keepThreshold_lt_one a n i)

/-- `emptyProb a n ≤ 1`. -/
theorem emptyProb_le_one {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    emptyProb a n ≤ 1 := by
  have h : ∏ i : Fin n, (1 - keepThreshold a n i) ≤ ∏ _i : Fin n, (1 : ℝ) :=
    Finset.prod_le_prod₀ (fun i _ ↦ sub_nonneg.mpr (keepThreshold_le_one a n i))
      (fun i _ ↦ by linarith [keepThreshold_nonneg a n i])
  simpa [emptyProb] using h

/-- Exact probability of a single-element outcome `{i}`: `Pr(M_y^{(n)} = {i}) = ξ · s_n(a_i) / r_n`
(`main.tex:525`). -/
theorem singleSamplerPMF_singleton_toReal {d n : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d))
    (hA : prefixMatrix a n ≠ 0) (i : Fin n) :
    (singleSamplerPMF a n (fun j ↦ decide (j = i))).toReal =
      emptyProb a n * (sensitivity (prefixMatrix a n) i / ((prefixMatrix a n).rank : ℝ)) := by
  have hr_pos : 0 < (prefixMatrix a n).rank := rank_pos_of_ne_zero hA
  have hr_posR : (0 : ℝ) < ((prefixMatrix a n).rank : ℝ) := Nat.cast_pos.mpr hr_pos
  rw [singleSamplerPMF, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
  have hterm : ∀ j : Fin n,
      (bernoulliEntryPMF a n j (decide (j = i))).toReal =
        if j = i then keepThreshold a n j else 1 - keepThreshold a n j := by
    intro j
    by_cases hji : j = i
    · simp [hji, bernoulliEntryPMF_true_toReal]
    · simp [hji, bernoulliEntryPMF_false_toReal]
  simp_rw [hterm]
  have hsplit : ∏ j : Fin n, (if j = i then keepThreshold a n j else 1 - keepThreshold a n j) =
      keepThreshold a n i * ∏ j ∈ Finset.univ.erase i, (1 - keepThreshold a n j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    simp [Finset.ne_of_mem_erase hj]
  have hξ_split : emptyProb a n =
      (1 - keepThreshold a n i) * ∏ j ∈ Finset.univ.erase i, (1 - keepThreshold a n j) := by
    rw [emptyProb, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have h1m_pos : 0 < 1 - keepThreshold a n i := sub_pos.mpr (keepThreshold_lt_one a n i)
  have hratio : keepThreshold a n i / (1 - keepThreshold a n i) =
      sensitivity (prefixMatrix a n) i / ((prefixMatrix a n).rank : ℝ) := by
    rw [keepThreshold_of_rank_pos a n i hr_pos]
    have hden_pos : 0 < sensitivity (prefixMatrix a n) i + ((prefixMatrix a n).rank : ℝ) := by
      linarith [sensitivity_nonneg (prefixMatrix a n) i]
    field_simp [hden_pos.ne', hr_posR.ne']
    ring
  rw [hsplit, hξ_split]
  have h1m_ne : 1 - keepThreshold a n i ≠ 0 := h1m_pos.ne'
  rw [← hratio]
  field_simp [h1m_ne]

/-- Exact probability of the empty outcome: `Pr(|M_y^{(n)}| = 0) = ξ`. -/
theorem prob_empty_eq_emptyProb {d n : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) :
    ((singleSamplerPMF a n).toOuterMeasure { b | (keptSet b).card = 0 }).toReal =
      emptyProb a n := by
  classical
  have hset : { b : Fin n → Bool | (keptSet b).card = 0 } = {fun _ ↦ false} := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Finset.card_eq_zero, keptSet,
      Finset.filter_eq_empty_iff, Finset.mem_univ, forall_true_left, Bool.not_eq_true,
      funext_iff]
  rw [hset, Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  have hsingle : ∑ b : Fin n → Bool,
      (singleSamplerPMF a n b).toReal * (if b ∈ ({fun _ ↦ false} : Set _) then (1 : ℝ) else 0) =
      (singleSamplerPMF a n (fun _ ↦ false)).toReal := by
    rw [Finset.sum_eq_single (fun _ ↦ false)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsingle, singleSamplerPMF, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, emptyProb]
  refine Finset.prod_congr rfl fun i _ ↦ bernoulliEntryPMF_false_toReal a n i

/-- Exact singleton probability identity (`main.tex:551-556`):
`Pr(|M_y^{(n)}| = 1) = ξ = Pr(|M_y^{(n)}| = 0)`. -/
theorem prob_singleton_eq_emptyProb {d n : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d))
    (hA : prefixMatrix a n ≠ 0) :
    ((singleSamplerPMF a n).toOuterMeasure { b | (keptSet b).card = 1 }).toReal =
      emptyProb a n := by
  classical
  have hr_pos : (0 : ℝ) < ((prefixMatrix a n).rank : ℝ) := Nat.cast_pos.mpr (rank_pos_of_ne_zero hA)
  let ind : Fin n → (Fin n → Bool) := fun i j ↦ decide (j = i)
  have hind_inj : Function.Injective ind := by
    intro i1 i2 h
    have h1 := congrFun h i1
    simpa [ind] using h1.symm
  have hmem_iff : ∀ b : Fin n → Bool,
      (keptSet b).card = 1 ↔ ∃ i : Fin n, b = ind i := by
    intro b
    constructor
    · intro hc
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
      refine ⟨i, funext fun j ↦ ?_⟩
      have hj : j ∈ keptSet b ↔ j = i := by rw [hi, Finset.mem_singleton]
      simp only [keptSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      by_cases hji : j = i
      · rw [hj.mpr hji]
        simp [ind, hji]
      · have hbf : b j = false := Bool.eq_false_iff.mpr fun ht ↦ hji (hj.mp ht)
        simp [ind, hji, hbf]
    · rintro ⟨i, rfl⟩
      have hk : keptSet (ind i) = {i} := by
        ext j; simp [keptSet, ind]
      rw [hk, Finset.card_singleton]
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  have hsum_eq : ∑ b : Fin n → Bool,
      (singleSamplerPMF a n b).toReal *
        (if b ∈ { b | (keptSet b).card = 1 } then (1 : ℝ) else 0) =
      ∑ i : Fin n, (singleSamplerPMF a n (ind i)).toReal := by
    rw [← Finset.sum_image (f := fun b ↦ (singleSamplerPMF a n b).toReal)
      (g := ind) (s := Finset.univ) (fun a _ b _ h ↦ hind_inj h)]
    have hsub : Finset.univ.image ind = Finset.univ.filter (fun b ↦ (keptSet b).card = 1) := by
      ext b
      simp [hmem_iff, eq_comm]
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : (keptSet b).card = 1 <;> simp [hb]
  rw [hsum_eq]
  simp only [ind, singleSamplerPMF_singleton_toReal a hA]
  rw [← Finset.mul_sum, ← Finset.sum_div, sum_sensitivity_eq_rank (prefixMatrix a n),
    div_self hr_pos.ne', mul_one]

/-- Exact probability of singleton `{i}` as a set event. -/
theorem prob_keptSet_eq_singleton {d n : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d))
    (hA : prefixMatrix a n ≠ 0) (i : Fin n) :
    ((singleSamplerPMF a n).toOuterMeasure { b | keptSet b = {i} }).toReal =
      emptyProb a n * (sensitivity (prefixMatrix a n) i / ((prefixMatrix a n).rank : ℝ)) := by
  classical
  have hset : { b : Fin n → Bool | keptSet b = {i} } = {fun j ↦ decide (j = i)} := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Finset.ext_iff, keptSet,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, funext_iff]
    constructor
    · intro h j
      by_cases hji : j = i
      · rw [(h j).mpr hji]
        simp [hji]
      · have hbf : b j = false := Bool.eq_false_iff.mpr fun ht ↦ hji ((h j).mp ht)
        simp [hji, hbf]
    · intro h j; simp [h j]
  rw [hset, Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  rw [Finset.sum_eq_single (fun j ↦ decide (j = i))]
  · simp [singleSamplerPMF_singleton_toReal a hA i]
  · intro b _ hb; simp [hb]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Lemma 4 (`main.tex:520-528`)**: conditioned on `|M_y^{(n)}| = 1`, each row `a_i` is the
unique retained row with exact probability `s_n(a_i) / r_n`. -/
theorem prob_singleton_eq_given_card_eq_one {d n : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d))
    (hA : prefixMatrix a n ≠ 0) (i : Fin n) :
    ((singleSamplerPMF a n).toOuterMeasure { b | keptSet b = {i} }).toReal /
        ((singleSamplerPMF a n).toOuterMeasure { b | (keptSet b).card = 1 }).toReal =
      sensitivity (prefixMatrix a n) i / ((prefixMatrix a n).rank : ℝ) := by
  rw [prob_keptSet_eq_singleton a hA i, prob_singleton_eq_emptyProb a hA]
  exact mul_div_cancel_left₀ _ (emptyProb_pos a n).ne'

/-- Exact expectation of `|M_y^{(n)}|` equals `∑_{i=1}^n γ_i`. -/
theorem expected_sampler_card_eq_sum_thresholds {d n : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) :
    ∑ b : Fin n → Bool, (singleSamplerPMF a n b).toReal * ((keptSet b).card : ℝ) =
      ∑ i : Fin n, keepThreshold a n i := by
  have hcard : ∀ b : Fin n → Bool,
      ((keptSet b).card : ℝ) = ∑ i : Fin n, (if b i then (1 : ℝ) else 0) := by
    intro b
    simp [keptSet, Finset.sum_boole]
  simp_rw [hcard, singleSamplerPMF]
  rw [Cslib.Probability.PMF.sum_pi_mul_sum (bernoulliEntryPMF a n)
    (fun (_ : Fin n) (b : Bool) ↦ if b then (1 : ℝ) else 0)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [bernoulliEntryPMF_true_toReal]

/-- **Lemma 5 (repaired, `lem:expected`, `main.tex:532-540`)**: `𝔼[|M_y^{(n)}|] ≤ 1`. -/
theorem expected_sampler_card_le_one {d n : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) :
    ∑ b : Fin n → Bool, (singleSamplerPMF a n b).toReal * ((keptSet b).card : ℝ) ≤ 1 := by
  rw [expected_sampler_card_eq_sum_thresholds]
  by_cases hA : prefixMatrix a n = 0
  · have hr0 : (prefixMatrix a n).rank = 0 := by rw [hA]; simp
    have hzero : ∀ i : Fin n, keepThreshold a n i = 0 := fun i ↦
      keepThreshold_eq_zero_of_rank_eq_zero a n i hr0
    simp [hzero]
  · have hr_pos : 0 < (prefixMatrix a n).rank := rank_pos_of_ne_zero hA
    have hr_posR : (0 : ℝ) < ((prefixMatrix a n).rank : ℝ) := Nat.cast_pos.mpr hr_pos
    calc
      ∑ i : Fin n, keepThreshold a n i
        ≤ ∑ i : Fin n, sensitivity (prefixMatrix a n) i / ((prefixMatrix a n).rank : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [keepThreshold_of_rank_pos a n i hr_pos]
          exact div_le_div_of_nonneg_left (sensitivity_nonneg _ _) hr_posR
            (by linarith [sensitivity_nonneg (prefixMatrix a n) i])
      _ = 1 := by
          rw [← Finset.sum_div, sum_sensitivity_eq_rank (prefixMatrix a n), div_self hr_posR.ne']

/-- Whenever `A_n ≠ 0`, `𝔼[|M_y^{(n)}|]` is strictly less than `1`. -/
theorem expected_sampler_card_lt_one {d n : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d))
    (hA : prefixMatrix a n ≠ 0) :
    ∑ b : Fin n → Bool, (singleSamplerPMF a n b).toReal * ((keptSet b).card : ℝ) < 1 := by
  rw [expected_sampler_card_eq_sum_thresholds]
  have hr_pos : 0 < (prefixMatrix a n).rank := rank_pos_of_ne_zero hA
  have hr_posR : (0 : ℝ) < ((prefixMatrix a n).rank : ℝ) := Nat.cast_pos.mpr hr_pos
  have hex : ∃ i : Fin n, 0 < sensitivity (prefixMatrix a n) i := by
    by_contra hall
    push Not at hall
    have hsum0 : ∑ i : Fin n, sensitivity (prefixMatrix a n) i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (sensitivity_nonneg _ _)
    rw [sum_sensitivity_eq_rank] at hsum0
    linarith
  obtain ⟨i0, hi0⟩ := hex
  calc
    ∑ i : Fin n, keepThreshold a n i
      < ∑ i : Fin n, sensitivity (prefixMatrix a n) i / ((prefixMatrix a n).rank : ℝ) := by
        refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i0, Finset.mem_univ i0, ?_⟩
        · rw [keepThreshold_of_rank_pos a n i hr_pos]
          exact div_le_div_of_nonneg_left (sensitivity_nonneg _ _) hr_posR
            (by linarith [sensitivity_nonneg (prefixMatrix a n) i])
        · rw [keepThreshold_of_rank_pos a n i0 hr_pos]
          exact div_lt_div_of_pos_left hi0 hr_posR (by linarith)
    _ = 1 := by
        rw [← Finset.sum_div, sum_sensitivity_eq_rank (prefixMatrix a n), div_self hr_posR.ne']

/-- Case-1 counterexample refuting the literal equality `𝔼[|M_y^{(n)}|] = 1` stated in Lemma 5
(`lem:expected`, `main.tex:533`): for `d = 1`, `n = 1`, and `a 0 = [1]`, we have `s_1(a_0) = 1`,
`r_1 = 1`, and `𝔼[|M_y^{(1)}|] = 1 / 2 ≠ 1`. -/
theorem expected_sampler_card_eq_one_counterexample :
    let a : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
    prefixMatrix a 1 ≠ 0 ∧
      ∑ b : Fin 1 → Bool, (singleSamplerPMF a 1 b).toReal * ((keptSet b).card : ℝ) = 1 / 2 := by
  intro a
  have hne : prefixMatrix a 1 ≠ 0 := by
    intro h0
    have h := congrFun (congrFun h0 0) 0
    simp [a, prefixMatrix_apply] at h
  have hr1 : (prefixMatrix a 1).rank = 1 := by
    have hpos : 0 < (prefixMatrix a 1).rank := rank_pos_of_ne_zero hne
    have hle : (prefixMatrix a 1).rank ≤ 1 := by
      have := Matrix.rank_le_width (prefixMatrix a 1)
      simpa [Fintype.card_fin] using this
    omega
  have hs1 : sensitivity (prefixMatrix a 1) 0 = 1 := by
    have hsum := sum_sensitivity_eq_rank (prefixMatrix a 1)
    simpa [Fin.sum_univ_one, hr1] using hsum
  refine ⟨hne, ?_⟩
  rw [expected_sampler_card_eq_sum_thresholds, Fin.sum_univ_one,
    keepThreshold_of_rank_pos a 1 0 (by omega), hs1, hr1]
  norm_num

/-- **Lemma 6 (`lem:singleton`, `main.tex:544-560`, paper's Markov proof)**:
for every nonzero prefix `A_n`, `Pr(|M_y^{(n)}| = 1) ≥ 1 / 4`. -/
theorem prob_singleton_ge_quarter {d n : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d))
    (hA : prefixMatrix a n ≠ 0) :
    (1 / 4 : ℝ) ≤ ((singleSamplerPMF a n).toOuterMeasure { b | (keptSet b).card = 1 }).toReal := by
  classical
  let P := singleSamplerPMF a n
  have hmarkov : (P.toOuterMeasure { b | 2 ≤ (keptSet b).card }).toReal ≤ 1 / 2 := by
    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
    have h2 : 2 * ∑ b : Fin n → Bool,
        (P b).toReal * (if b ∈ { b | 2 ≤ (keptSet b).card } then (1 : ℝ) else 0) ≤
        ∑ b : Fin n → Bool, (P b).toReal * ((keptSet b).card : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      by_cases hb : 2 ≤ (keptSet b).card
      · have hbR : (2 : ℝ) ≤ ((keptSet b).card : ℝ) := by exact_mod_cast hb
        simp only [Set.mem_ofPred_eq, hb, ↓reduceIte, mul_one]
        nlinarith [ENNReal.toReal_nonneg (a := P b)]
      · simp only [Set.mem_ofPred_eq, hb, ↓reduceIte, mul_zero]
        exact mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
    linarith [expected_sampler_card_le_one (n := n) a]
  have hpart :
      (P.toOuterMeasure { b | (keptSet b).card = 0 }).toReal +
        (P.toOuterMeasure { b | (keptSet b).card = 1 }).toReal +
        (P.toOuterMeasure { b | 2 ≤ (keptSet b).card }).toReal = 1 := by
    simp only [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, ← Finset.sum_add_distrib]
    have hsum1 : ∑ b : Fin n → Bool, (P b).toReal = 1 := by
      have h1 : ∑ b : Fin n → Bool, P b = 1 := by simpa [tsum_fintype] using P.tsum_coe
      rw [← ENNReal.toReal_sum (fun b _ ↦ P.apply_ne_top b), h1, ENNReal.toReal_one]
    calc
      ∑ b : Fin n → Bool,
          ((P b).toReal * (if b ∈ { b | (keptSet b).card = 0 } then (1 : ℝ) else 0) +
            (P b).toReal * (if b ∈ { b | (keptSet b).card = 1 } then (1 : ℝ) else 0) +
            (P b).toReal * (if b ∈ { b | 2 ≤ (keptSet b).card } then (1 : ℝ) else 0))
        = ∑ b : Fin n → Bool, (P b).toReal := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hc : (keptSet b).card = 0 ∨ (keptSet b).card = 1 ∨ 2 ≤ (keptSet b).card := by omega
          rcases hc with h0 | h1 | h2
          · have h0e : keptSet b = ∅ := Finset.card_eq_zero.mp h0
            simp [h0e]
          · have h1ne : keptSet b ≠ ∅ := Finset.card_eq_zero.not.mp (by omega)
            simp [h1, h1ne]
          · have h2ne : keptSet b ≠ ∅ := Finset.card_eq_zero.not.mp (by omega)
            have h21 : (keptSet b).card ≠ 1 := by omega
            simp [h2, h2ne, h21]
      _ = 1 := hsum1
  have heq01 : (P.toOuterMeasure { b | (keptSet b).card = 0 }).toReal =
      (P.toOuterMeasure { b | (keptSet b).card = 1 }).toReal := by
    rw [prob_empty_eq_emptyProb a, prob_singleton_eq_emptyProb a hA]
  linarith

/-- Sharp exponential lower bound on the singleton probability: `e⁻¹ ≤ Pr(|M_y^{(n)}| = 1)`. -/
theorem emptyProb_ge_exp_neg_one {d n : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d))
    (hA : prefixMatrix a n ≠ 0) :
    Real.exp (-1) ≤ emptyProb a n := by
  have hr_pos : 0 < (prefixMatrix a n).rank := rank_pos_of_ne_zero hA
  have hr_posR : (0 : ℝ) < ((prefixMatrix a n).rank : ℝ) := Nat.cast_pos.mpr hr_pos
  have hterm : ∀ i : Fin n,
      Real.exp (-(sensitivity (prefixMatrix a n) i / ((prefixMatrix a n).rank : ℝ))) ≤
        1 - keepThreshold a n i := by
    intro i
    rw [keepThreshold_of_rank_pos a n i hr_pos]
    have hsi := sensitivity_nonneg (prefixMatrix a n) i
    have h1m : 1 - sensitivity (prefixMatrix a n) i /
        (sensitivity (prefixMatrix a n) i + ((prefixMatrix a n).rank : ℝ)) =
        (1 + sensitivity (prefixMatrix a n) i / ((prefixMatrix a n).rank : ℝ))⁻¹ := by
      field_simp [hr_posR.ne', (show sensitivity (prefixMatrix a n) i +
        ((prefixMatrix a n).rank : ℝ) ≠ 0 by linarith)]
      ring
    rw [h1m, Real.exp_neg]
    have hexp_le :=
      Real.add_one_le_exp (sensitivity (prefixMatrix a n) i / ((prefixMatrix a n).rank : ℝ))
    exact inv_anti₀ (by positivity) (by linarith)
  calc
    Real.exp (-1)
      = Real.exp (∑ i : Fin n,
          -(sensitivity (prefixMatrix a n) i / ((prefixMatrix a n).rank : ℝ))) := by
        congr 1
        rw [Finset.sum_neg_distrib, ← Finset.sum_div, sum_sensitivity_eq_rank,
          div_self hr_posR.ne']
    _ = ∏ i : Fin n,
          Real.exp (-(sensitivity (prefixMatrix a n) i / ((prefixMatrix a n).rank : ℝ))) :=
        Real.exp_sum Finset.univ _
    _ ≤ ∏ i : Fin n, (1 - keepThreshold a n i) :=
        Finset.prod_le_prod₀ (fun i _ ↦ (Real.exp_pos _).le) fun i _ ↦ hterm i
    _ = emptyProb a n := rfl

/-- Sharper consequence of Lemma 6: `1 / 3 ≤ Pr(|M_y^{(n)}| = 1)` for every nonzero prefix `A_n`,
which makes Lemma 7 hold uniformly for all `d ≥ 1` (including `d = 1`). -/
theorem prob_singleton_ge_one_third {d n : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d))
    (hA : prefixMatrix a n ≠ 0) :
    (1 / 3 : ℝ) ≤ emptyProb a n := by
  have h1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))
  exact h1.trans (emptyProb_ge_exp_neg_one a hA)

/-! ### Grid projections and product-PMF bridge -/

/-- Row projection `y ↦ (i ↦ g (y, i))` of a `k × n` survival grid `g`. -/
def gridRow {k n : ℕ} (g : (Fin k × Fin n) → Bool) (y : Fin k) : Fin n → Bool :=
  fun i ↦ g (y, i)

/-- Entrywise evaluation of `gridRow`. -/
@[simp]
theorem gridRow_apply {k n : ℕ} (g : (Fin k × Fin n) → Bool) (y : Fin k) (i : Fin n) :
    gridRow g y i = g (y, i) := by
  rfl

/-- Singleton sampler indices of a `k × n` survival grid `g`. -/
def gridSingletons {k n : ℕ} (g : (Fin k × Fin n) → Bool) : Finset (Fin k) :=
  Finset.univ.filter fun y ↦ (keptSet (gridRow g y)).card = 1

/-- Membership characterization for `gridSingletons`. -/
@[simp]
theorem mem_gridSingletons_iff {k n : ℕ} (g : (Fin k × Fin n) → Bool) (y : Fin k) :
    y ∈ gridSingletons g ↔ (keptSet (gridRow g y)).card = 1 := by
  simp [gridSingletons]

/-- Cardinality of `gridSingletons g` expressed as a sum of `0`/`1` indicators. -/
theorem card_gridSingletons_eq_sum {k n : ℕ} (g : (Fin k × Fin n) → Bool) :
    ((gridSingletons g).card : ℝ) =
      ∑ y : Fin k, (if (keptSet (gridRow g y)).card = 1 then (1 : ℝ) else 0) := by
  simp [gridSingletons, Finset.sum_boole]

/-- Total stored rows of a `k × n` survival grid `g`. -/
def gridTotalRows {k n : ℕ} (g : (Fin k × Fin n) → Bool) : ℕ :=
  ∑ y : Fin k, (keptSet (gridRow g y)).card

/-- Expansion of `gridTotalRows` as a sum over samplers. -/
theorem gridTotalRows_eq_sum {k n : ℕ} (g : (Fin k × Fin n) → Bool) :
    gridTotalRows g = ∑ y : Fin k, (keptSet (gridRow g y)).card := by
  rfl

/-- Sampler state on coin tape `tapeOf ω` equals `keptSet` of the corresponding `survivalGrid`
row. -/
theorem samplerState_eq_keptSet_survivalGrid {d k n : ℕ}
    (a : ℕ → EuclideanSpace ℝ (Fin d)) (ω : (Fin k × ℕ) → ℝ) (y : Fin k) :
    samplerState a (tapeOf ω y) n = keptSet (gridRow (survivalGrid a k n ω) y) := by
  rw [samplerState_eq_threshold_filter]
  ext i
  rw [Finset.mem_filter, mem_keptSet_iff]
  simp [gridRow, survivalGrid, tapeOf]

/-- Singleton sampler set on coin tape `tapeOf ω` equals `gridSingletons (survivalGrid ...)`. -/
theorem singletonSamplers_eq_gridSingletons {d k n : ℕ}
    (a : ℕ → EuclideanSpace ℝ (Fin d)) (ω : (Fin k × ℕ) → ℝ) :
    singletonSamplers a (tapeOf ω) n = gridSingletons (survivalGrid a k n ω) := by
  ext y
  rw [mem_singletonSamplers_iff, samplerState_eq_keptSet_survivalGrid]
  simp [gridSingletons]

/-- Total stored rows on coin tape `tapeOf ω` equals `gridTotalRows (survivalGrid ...)`. -/
theorem totalStoredRows_eq_gridTotalRows {d k n : ℕ}
    (a : ℕ → EuclideanSpace ℝ (Fin d)) (ω : (Fin k × ℕ) → ℝ) :
    totalStoredRows a (tapeOf ω) n = gridTotalRows (survivalGrid a k n ω) := by
  rw [totalStoredRows_eq_sum, gridTotalRows]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [samplerState_eq_keptSet_survivalGrid]

/-- Product factorization of `bernoulliGridPMF` across the `k` independent samplers. -/
theorem bernoulliGridPMF_eq_prod_rows {d k n : ℕ}
    (a : ℕ → EuclideanSpace ℝ (Fin d)) (g : (Fin k × Fin n) → Bool) :
    bernoulliGridPMF a k n g = ∏ y : Fin k, singleSamplerPMF a n (gridRow g y) := by
  simp only [bernoulliGridPMF, singleSamplerPMF, Cslib.Probability.PMF.pi_apply, gridRow]
  exact Fintype.prod_prod_type _

/-- Currying equivalence relating `bernoulliGridPMF` events to `PMF.pi` of `k` independent copies
of `singleSamplerPMF`. -/
theorem bernoulliGridPMF_toOuterMeasure_eq_pi_rows {d k n : ℕ}
    (a : ℕ → EuclideanSpace ℝ (Fin d)) (E : Set (Fin k → Fin n → Bool)) :
    (bernoulliGridPMF a k n).toOuterMeasure { g | gridRow g ∈ E } =
      (Cslib.Probability.PMF.pi (fun _ : Fin k ↦ singleSamplerPMF a n)).toOuterMeasure E := by
  classical
  let e : ((Fin k × Fin n) → Bool) ≃ (Fin k → Fin n → Bool) := Equiv.curry (Fin k) (Fin n) Bool
  have hrow : ∀ g, gridRow g = e g := fun _ ↦ rfl
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure, ← PMF.toMeasure_apply_eq_toOuterMeasure,
    PMF.toMeasure_apply_eq_tsum, PMF.toMeasure_apply_eq_tsum, tsum_fintype, tsum_fintype]
  refine Fintype.sum_equiv e _ _ fun g ↦ ?_
  by_cases hg : gridRow g ∈ E
  · have hg' : e g ∈ E := hg
    simp only [Set.indicator_of_mem (show g ∈ { g | gridRow g ∈ E } from hg),
      Set.indicator_of_mem hg', bernoulliGridPMF_eq_prod_rows, Cslib.Probability.PMF.pi_apply]
    rfl
  · have hg' : e g ∉ E := hg
    simp [Set.indicator_of_notMem (show g ∉ { g | gridRow g ∈ E } from hg),
      Set.indicator_of_notMem hg']


end

end Papers.arxiv_2002_06296
