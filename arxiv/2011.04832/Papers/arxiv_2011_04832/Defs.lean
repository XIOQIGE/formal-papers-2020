module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Govinda M. Kamath, Tavor Z. Baharav, Ilan
   Shomorony, "Adaptive Learning of Rank-One Models for Efficient Pairwise Sequence Alignment",
   arXiv:2011.04832 (v1), https://arxiv.org/abs/2011.04832. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Definitions for Adaptive Learning of Rank-One Models (`arXiv:2011.04832v1`)

Shared definitions, canonical rank-one Bernoulli probability predicates, sequence-alignment
min-hash / Jaccard constructions, matched-filter and row-split spectral estimators (Algorithm 1),
algorithmic constants `C₁`–`C₅`, and adaptive top-`k` / thresholding quantities for Kamath,
Baharav, and Shomorony (*Adaptive Learning of Rank-One Models for Efficient Pairwise Sequence
Alignment*, `arXiv:2011.04832v1`).

## Main declarations

* `Papers.arxiv_2011_04832.kmerSet`, `minHashValue`, `mhapEstimate`:
  contiguous `k`-mer sets, min-hash sketches, and MHAP empirical collision estimator
  (`intro.tex`; paired with canonical `Finset.jaccardSimilarity`).
* `Papers.arxiv_2011_04832.IsRankOneBernoulliModel`,
  `Papers.arxiv_2011_04832.IsBoundedRankOneModel`: canonical Bernoulli rank-one matrix model
  with independent entries `X_{i,j} ~ Ber(u_i v_j)` (`model.tex`, `analysis.tex`).
* `Papers.arxiv_2011_04832.matchedFilter`, `rowSplitA`, `rowSplitB`, `leadingRightSV`,
  `spectralEstimate`: matched filter and row-split spectral estimator of Algorithm 1
  (`analysis.tex`).
* `Papers.arxiv_2011_04832.constC2`, `constC3`, `constC4`, `constC1`, `constC5`:
  concentration constants (Appendix G, `app_spectral.tex`).
* `Papers.arxiv_2011_04832.sortedOrder`, `armGap`, `difficultyH2`, `threshDifficulty`,
  `threshOrder`, `threshDifficultySorted`: sorted arm gaps, Karnin et al. complexity `H₂`, and
  thresholding difficulties `Γ_i` (`adaptivity.tex`).

## References

* Section 1 (`intro.tex`, Eqs. (2)–(4))
* Section 2 (`model.tex`, Eq. (8))
* Section 3 (`analysis.tex`, Algorithm 1, Eq. (9))
* Section 4 (`adaptivity.tex`, Eq. (19))
* Appendix G (`app_spectral.tex`, constants `C₁`–`C₅`)
* See `README.md` (`## Formalization Notes`) for compiled-source statement discrepancies.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2011_04832

/-! ### 1. K-Mers, Jaccard Similarity, and Min-Hash Estimators -/

section SequenceAlignment

section Decidable

variable {α : Type*} [DecidableEq α]

/-- Set `Γ(S)` of contiguous `k`-mers (length-`k` sublists) of a sequence `S : List α`.
For `k > S.length`, returns `∅`. -/
def kmerSet (k : ℕ) (s : List α) : Finset (List α) :=
  if k ≤ s.length then
    (Finset.range (s.length + 1 - k)).image fun i ↦ (s.drop i).take k
  else ∅

lemma kmerSet_def (k : ℕ) (s : List α) :
    kmerSet k s = if k ≤ s.length then
      (Finset.range (s.length + 1 - k)).image fun i ↦ (s.drop i).take k
    else ∅ := by
  unfold kmerSet; rfl

@[simp]
lemma kmerSet_of_gt {k : ℕ} {s : List α} (h : s.length < k) : kmerSet k s = ∅ := by
  simp [kmerSet_def, not_le.mpr h]

end Decidable

variable {α : Type*}

/-- Min-hash value `min {h(x) : x ∈ A}` of a nonempty finite set `A` under a hash function
`h : α → ℕ`. -/
def minHashValue (A : Finset α) (hA : A.Nonempty) (h : α → ℕ) : ℕ :=
  (A.image h).min' (Finset.image_nonempty.mpr hA)

lemma minHashValue_def (A : Finset α) (hA : A.Nonempty) (h : α → ℕ) :
    minHashValue A hA h = (A.image h).min' (Finset.image_nonempty.mpr hA) := by
  unfold minHashValue; rfl

/-- MHAP empirical overlap estimator `(1 / m) * ∑ j, 1{h_j(S₀) = h_j(S_i)}` over `m` hash
evaluations. -/
def mhapEstimate {m : ℕ} (A B : Finset α) (hA : A.Nonempty) (hB : B.Nonempty)
    (h : Fin m → α → ℕ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ j : Fin m, if minHashValue A hA (h j) = minHashValue B hB (h j) then 1 else 0

lemma mhapEstimate_def {m : ℕ} (A B : Finset α) (hA : A.Nonempty) (hB : B.Nonempty)
    (h : Fin m → α → ℕ) :
    mhapEstimate A B hA hB h =
      (m : ℝ)⁻¹ * ∑ j : Fin m,
        if minHashValue A hA (h j) = minHashValue B hB (h j) then 1 else 0 := by
  unfold mhapEstimate; rfl

end SequenceAlignment

/-! ### 2. Canonical Rank-One Bernoulli Matrix Model -/

section RankOneModel

/-- Canonical rank-one Bernoulli model: on a probability space `(Ω, μ)`, the entries
`X ω i j` (`i : Fin n`, `j : Fin m`) are measurable, mutually independent across `Fin n × Fin m`,
and distributed as `Ber(u i * v j)` (`bernoulliMeasure 1 0`). -/
def IsRankOneBernoulliModel (n m : ℕ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u : Fin n → ℝ) (v : Fin m → ℝ) (X : Ω → Matrix (Fin n) (Fin m) ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
  (∀ i j, Measurable (fun ω ↦ X ω i j)) ∧
  iIndepFun (fun p : Fin n × Fin m ↦ fun ω ↦ X ω p.1 p.2) μ ∧
  (∀ i j, ∃ huv : u i * v j ∈ Set.Icc (0 : ℝ) 1,
    HasLaw (fun ω ↦ X ω i j) (bernoulliMeasure (1 : ℝ) 0 ⟨u i * v j, huv⟩) μ)

lemma isRankOneBernoulliModel_def (n m : ℕ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u : Fin n → ℝ) (v : Fin m → ℝ) (X : Ω → Matrix (Fin n) (Fin m) ℝ) :
    IsRankOneBernoulliModel n m μ u v X ↔
      IsProbabilityMeasure μ ∧
      (∀ i j, Measurable (fun ω ↦ X ω i j)) ∧
      iIndepFun (fun p : Fin n × Fin m ↦ fun ω ↦ X ω p.1 p.2) μ ∧
      (∀ i j, ∃ huv : u i * v j ∈ Set.Icc (0 : ℝ) 1,
        HasLaw (fun ω ↦ X ω i j) (bernoulliMeasure (1 : ℝ) 0 ⟨u i * v j, huv⟩) μ) := by
  unfold IsRankOneBernoulliModel; rfl

/-- Bounded rank-one Bernoulli model (`analysis.tex`): `0 < c < C < 1`, all entries
`u i, v j ∈ [c, C]`, and `X` follows `IsRankOneBernoulliModel n m μ u v X`. -/
def IsBoundedRankOneModel (n m : ℕ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (c C : ℝ) (u : Fin n → ℝ) (v : Fin m → ℝ) (X : Ω → Matrix (Fin n) (Fin m) ℝ) : Prop :=
  0 < c ∧ c < C ∧ C < 1 ∧
  (∀ i, u i ∈ Set.Icc c C) ∧
  (∀ j, v j ∈ Set.Icc c C) ∧
  IsRankOneBernoulliModel n m μ u v X

lemma isBoundedRankOneModel_def (n m : ℕ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (c C : ℝ) (u : Fin n → ℝ) (v : Fin m → ℝ) (X : Ω → Matrix (Fin n) (Fin m) ℝ) :
    IsBoundedRankOneModel n m μ c C u v X ↔
      0 < c ∧ c < C ∧ C < 1 ∧
      (∀ i, u i ∈ Set.Icc c C) ∧
      (∀ j, v j ∈ Set.Icc c C) ∧
      IsRankOneBernoulliModel n m μ u v X := by
  unfold IsBoundedRankOneModel; rfl

lemma IsBoundedRankOneModel.c_pos {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c C : ℝ} {u : Fin n → ℝ} {v : Fin m → ℝ}
    {X : Ω → Matrix (Fin n) (Fin m) ℝ} (h : IsBoundedRankOneModel n m μ c C u v X) :
    0 < c := h.1

lemma IsBoundedRankOneModel.c_lt_C {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c C : ℝ} {u : Fin n → ℝ} {v : Fin m → ℝ}
    {X : Ω → Matrix (Fin n) (Fin m) ℝ} (h : IsBoundedRankOneModel n m μ c C u v X) :
    c < C := h.2.1

lemma IsBoundedRankOneModel.C_lt_one {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c C : ℝ} {u : Fin n → ℝ} {v : Fin m → ℝ}
    {X : Ω → Matrix (Fin n) (Fin m) ℝ} (h : IsBoundedRankOneModel n m μ c C u v X) :
    C < 1 := h.2.2.1

lemma IsBoundedRankOneModel.c_lt_one {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c C : ℝ} {u : Fin n → ℝ} {v : Fin m → ℝ}
    {X : Ω → Matrix (Fin n) (Fin m) ℝ} (h : IsBoundedRankOneModel n m μ c C u v X) :
    c < 1 := h.c_lt_C.trans h.C_lt_one

lemma IsBoundedRankOneModel.u_mem {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c C : ℝ} {u : Fin n → ℝ} {v : Fin m → ℝ}
    {X : Ω → Matrix (Fin n) (Fin m) ℝ} (h : IsBoundedRankOneModel n m μ c C u v X)
    (i : Fin n) : u i ∈ Set.Icc c C := h.2.2.2.1 i

lemma IsBoundedRankOneModel.v_mem {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c C : ℝ} {u : Fin n → ℝ} {v : Fin m → ℝ}
    {X : Ω → Matrix (Fin n) (Fin m) ℝ} (h : IsBoundedRankOneModel n m μ c C u v X)
    (j : Fin m) : v j ∈ Set.Icc c C := h.2.2.2.2.1 j

lemma IsBoundedRankOneModel.isRankOne {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c C : ℝ} {u : Fin n → ℝ} {v : Fin m → ℝ}
    {X : Ω → Matrix (Fin n) (Fin m) ℝ} (h : IsBoundedRankOneModel n m μ c C u v X) :
    IsRankOneBernoulliModel n m μ u v X := h.2.2.2.2.2

lemma IsRankOneBernoulliModel.isProbabilityMeasure {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u : Fin n → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (h : IsRankOneBernoulliModel n m μ u v X) : IsProbabilityMeasure μ := h.1

lemma IsRankOneBernoulliModel.measurable_entry {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u : Fin n → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (h : IsRankOneBernoulliModel n m μ u v X) (i : Fin n) (j : Fin m) :
    Measurable (fun ω ↦ X ω i j) := h.2.1 i j

lemma IsRankOneBernoulliModel.iIndepFun {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u : Fin n → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (h : IsRankOneBernoulliModel n m μ u v X) :
    iIndepFun (fun p : Fin n × Fin m ↦ fun ω ↦ X ω p.1 p.2) μ := h.2.2.1

lemma IsRankOneBernoulliModel.hasLaw_entry {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u : Fin n → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (h : IsRankOneBernoulliModel n m μ u v X) (i : Fin n) (j : Fin m) :
    ∃ huv : u i * v j ∈ Set.Icc (0 : ℝ) 1,
      HasLaw (fun ω ↦ X ω i j) (bernoulliMeasure (1 : ℝ) 0 ⟨u i * v j, huv⟩) μ :=
  h.2.2.2 i j

end RankOneModel

/-! ### 3. Matched Filter and Algorithm 1 (Row-Split Spectral Estimator) -/

section SpectralEstimator

/-- Matched filter estimator `uhat_i = (X_{i, ·} ⋅ v) / ‖v‖²` when `v` is known
(Eq. (9), `analysis.tex:38-40`). -/
def matchedFilter {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (v : Fin m → ℝ) (i : Fin n) : ℝ :=
  (∑ j : Fin m, X i j * v j) / (∑ j : Fin m, v j ^ 2)

lemma matchedFilter_def {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (v : Fin m → ℝ) (i : Fin n) :
    matchedFilter X v i = (∑ j : Fin m, X i j * v j) / (∑ j : Fin m, v j ^ 2) := by
  unfold matchedFilter; rfl

/-- First row-split half `X_A` (`⌊n / 2⌋ × m`) of `X : Matrix (Fin n) (Fin m) ℝ`. -/
def rowSplitA (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin (n / 2)) (Fin m) ℝ :=
  Matrix.of fun i j ↦ X (Fin.castLE (Nat.div_le_self n 2) i) j

@[simp]
lemma rowSplitA_apply (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (i : Fin (n / 2)) (j : Fin m) :
    rowSplitA n m X i j = X (Fin.castLE (Nat.div_le_self n 2) i) j := by
  unfold rowSplitA; rfl

/-- Second row-split half `X_B` (`(n - ⌊n / 2⌋) × m`) of `X : Matrix (Fin n) (Fin m) ℝ`. -/
def rowSplitB (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin (n - n / 2)) (Fin m) ℝ :=
  Matrix.of fun i j ↦ X ⟨n / 2 + i.1, by omega⟩ j

@[simp]
lemma rowSplitB_apply (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin (n - n / 2)) (j : Fin m) :
    rowSplitB n m X i j = X ⟨n / 2 + i.1, by omega⟩ j := by
  unfold rowSplitB; rfl

private lemma exists_nonneg_unit_leadingRightSV (r m : ℕ) (hm : 0 < m)
    (A : Matrix (Fin r) (Fin m) ℝ) :
    ∃ w : EuclideanSpace ℝ (Fin m), ‖w‖ = 1 ∧ (∀ j, 0 ≤ w.ofLp j) ∧
      ((∀ i j, 0 ≤ A i j) → ‖A.toEuclideanLin w‖ = Matrix.spectralNorm A) := by
  classical
  let S : Set (EuclideanSpace ℝ (Fin m)) := Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1
  have hS_compact : IsCompact S := isCompact_sphere (0 : EuclideanSpace ℝ (Fin m)) 1
  have hS_ne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, hm⟩ 1, by simp [S]⟩
  let φ : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦ ‖A.toEuclideanLin x‖
  have hφ_cont : Continuous φ :=
    (LinearMap.toContinuousLinearMap A.toEuclideanLin).continuous.norm
  obtain ⟨w₀, hw₀S, hw₀_max⟩ := hS_compact.exists_isMaxOn hS_ne hφ_cont.continuousOn
  have hw₀_norm : ‖w₀‖ = 1 := by simpa [S] using hw₀S
  let w : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun j ↦ |w₀.ofLp j|)
  have hw_norm : ‖w‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg w) zero_le_one).mp ?_
    calc ‖w‖ ^ 2
        = ∑ j : Fin m, (w.ofLp j) ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
      _ = ∑ j : Fin m, (w₀.ofLp j) ^ 2 := Finset.sum_congr rfl fun j _ ↦ sq_abs _
      _ = ‖w₀‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
      _ = 1 ^ 2 := by rw [hw₀_norm]
  have hw_nn (j : Fin m) : 0 ≤ w.ofLp j := abs_nonneg _
  refine ⟨w, hw_norm, hw_nn, fun hAnn ↦ ?_⟩
  have hle_spec : ‖A.toEuclideanLin w‖ ≤ Matrix.spectralNorm A :=
    (Matrix.norm_toEuclideanLin_le_spectralNorm A w).trans_eq (by rw [hw_norm, mul_one])
  have hw₀_eq_spec : Matrix.spectralNorm A ≤ ‖A.toEuclideanLin w₀‖ := by
    rw [Matrix.spectralNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let u : EuclideanSpace ℝ (Fin m) := (‖x‖)⁻¹ • x
      have huS : u ∈ S := by simp [S, u, norm_smul, inv_mul_cancel₀ hx_pos.ne']
      have hu_max : ‖A.toEuclideanLin u‖ ≤ ‖A.toEuclideanLin w₀‖ := hw₀_max huS
      have hscale : ‖A.toEuclideanLin x‖ = ‖x‖ * ‖A.toEuclideanLin u‖ := by
        conv_lhs => rw [show x = ‖x‖ • u by simp [u, smul_smul, mul_inv_cancel₀ hx_pos.ne']]
        rw [map_smul, norm_smul, Real.norm_of_nonneg hx_pos.le]
      change ‖A.toEuclideanLin x‖ ≤ ‖A.toEuclideanLin w₀‖ * ‖x‖
      rw [hscale, mul_comm]
      exact mul_le_mul_of_nonneg_right hu_max hx_pos.le
  have hmono : ‖A.toEuclideanLin w₀‖ ≤ ‖A.toEuclideanLin w‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcoord : ‖(A.toEuclideanLin w₀).ofLp i‖ ≤ (A.toEuclideanLin w).ofLp i := by
      rw [Real.norm_eq_abs]
      change |∑ j : Fin m, A i j * w₀.ofLp j| ≤ ∑ j : Fin m, A i j * |w₀.ofLp j|
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (hAnn i j)]
    have hpos : 0 ≤ (A.toEuclideanLin w).ofLp i := by
      change 0 ≤ ∑ j : Fin m, A i j * w.ofLp j
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hAnn i j) (hw_nn j)
    rw [Real.norm_of_nonneg hpos]
    exact pow_le_pow_left₀ (norm_nonneg _) hcoord 2
  exact le_antisymm hle_spec (hw₀_eq_spec.trans hmono)

/-- Canonical entrywise nonnegative unit leading right singular vector of `A` (zero when
`m = 0`). When `m ≥ 1` and `A` has nonnegative entries, attains `‖A.toEuclideanLin w‖ = ‖A‖`. -/
def leadingRightSV {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℝ) : EuclideanSpace ℝ (Fin m) :=
  if hm : 0 < m then Classical.choose (exists_nonneg_unit_leadingRightSV r m hm A) else 0

lemma leadingRightSV_norm {r m : ℕ} (hm : 0 < m) (A : Matrix (Fin r) (Fin m) ℝ) :
    ‖leadingRightSV A‖ = 1 := by
  rw [leadingRightSV]
  split_ifs
  exact (Classical.choose_spec (exists_nonneg_unit_leadingRightSV r m hm A)).1

lemma leadingRightSV_nonneg {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℝ) (j : Fin m) :
    0 ≤ (leadingRightSV A).ofLp j := by
  rw [leadingRightSV]
  split_ifs with h
  · exact (Classical.choose_spec (exists_nonneg_unit_leadingRightSV r m h A)).2.1 j
  · exact absurd j.isLt (by omega)

lemma leadingRightSV_spectralNorm {r m : ℕ} (hm : 0 < m) {A : Matrix (Fin r) (Fin m) ℝ}
    (hAnn : ∀ i j, 0 ≤ A i j) :
    ‖A.toEuclideanLin (leadingRightSV A)‖ = Matrix.spectralNorm A := by
  rw [leadingRightSV]
  split_ifs
  exact (Classical.choose_spec (exists_nonneg_unit_leadingRightSV r m hm A)).2.2 hAnn

/-- Algorithm 1 (`alg:spectral`, `analysis.tex`): splits the rows of `X` into `X_A` and `X_B`,
computes the leading right singular vectors `v̂_A` and `v̂_B`, and returns the cross-split
matched filter estimate `û_i = X_{i,·} ⋅ v̂_opp / (‖v̂_opp‖ * ‖v‖)`. -/
def spectralEstimate {n m : ℕ} (vNorm : ℝ) (X : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) : ℝ :=
  let vhatA := leadingRightSV (rowSplitA n m X)
  let vhatB := leadingRightSV (rowSplitB n m X)
  if i.1 < n / 2 then
    (∑ j : Fin m, X i j * vhatB.ofLp j) / (‖vhatB‖ * vNorm)
  else
    (∑ j : Fin m, X i j * vhatA.ofLp j) / (‖vhatA‖ * vNorm)

lemma spectralEstimate_def {n m : ℕ} (vNorm : ℝ) (X : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) :
    spectralEstimate vNorm X i =
      let vhatA := leadingRightSV (rowSplitA n m X)
      let vhatB := leadingRightSV (rowSplitB n m X)
      if i.1 < n / 2 then
        (∑ j : Fin m, X i j * vhatB.ofLp j) / (‖vhatB‖ * vNorm)
      else
        (∑ j : Fin m, X i j * vhatA.ofLp j) / (‖vhatA‖ * vNorm) := by
  unfold spectralEstimate; rfl

@[simp]
lemma spectralEstimate_apply_lt {n m : ℕ} (vNorm : ℝ) (X : Matrix (Fin n) (Fin m) ℝ)
    {i : Fin n} (hi : i.1 < n / 2) :
    spectralEstimate vNorm X i =
      (∑ j : Fin m, X i j * (leadingRightSV (rowSplitB n m X)).ofLp j) /
        (‖leadingRightSV (rowSplitB n m X)‖ * vNorm) := by
  rw [spectralEstimate_def]; simp [hi]

@[simp]
lemma spectralEstimate_apply_ge {n m : ℕ} (vNorm : ℝ) (X : Matrix (Fin n) (Fin m) ℝ)
    {i : Fin n} (hi : n / 2 ≤ i.1) :
    spectralEstimate vNorm X i =
      (∑ j : Fin m, X i j * (leadingRightSV (rowSplitA n m X)).ofLp j) /
        (‖leadingRightSV (rowSplitA n m X)‖ * vNorm) := by
  rw [spectralEstimate_def]; simp [not_lt.mpr hi]

end SpectralEstimator

/-! ### 4. Concentration Constants (`app:constants`) -/

section Constants

/-- Constant `C₂ = c^4 / 48` (`app_spectral.tex`). -/
def constC2 (c : ℝ) : ℝ := c ^ 4 / 48

lemma constC2_def (c : ℝ) : constC2 c = c ^ 4 / 48 := by
  unfold constC2; rfl

lemma constC2_pos {c : ℝ} (hc : 0 < c) : 0 < constC2 c := by
  rw [constC2_def]; positivity

/-- Constant `C₃ = 4 / c^4 + 30 * √2` (`app_spectral.tex`). -/
def constC3 (c : ℝ) : ℝ := 4 / c ^ 4 + 30 * Real.sqrt 2

lemma constC3_def (c : ℝ) : constC3 c = 4 / c ^ 4 + 30 * Real.sqrt 2 := by
  unfold constC3; rfl

lemma constC3_pos {c : ℝ} (hc : 0 < c) : 0 < constC3 c := by
  rw [constC3_def]; positivity

/-- Constant `C₄ = c^2 * min (1 / 18) (C₂ / 9)` (`app_spectral.tex`). -/
def constC4 (c : ℝ) : ℝ := c ^ 2 * min (1 / 18 : ℝ) (constC2 c / 9)

lemma constC4_def (c : ℝ) : constC4 c = c ^ 2 * min (1 / 18 : ℝ) (constC2 c / 9) := by
  unfold constC4; rfl

lemma constC4_pos {c : ℝ} (hc : 0 < c) : 0 < constC4 c := by
  rw [constC4_def]
  exact mul_pos (sq_pos_of_pos hc)
    (lt_min (by norm_num) (div_pos (constC2_pos hc) (by norm_num)))

lemma constC4_eq_of_le_one {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    constC4 c = c ^ 6 / 432 := by
  rw [constC4_def, constC2_def]
  have hle : c ^ 4 / 48 / 9 ≤ (1 / 18 : ℝ) := by
    have hc4 : c ^ 4 ≤ 1 := pow_le_one₀ hc0 hc1
    linarith
  rw [min_eq_right hle]
  ring

/-- Constant `C₁ = min C₄ ((6 * C₃ / c)⁻¹ ^ 2)` (`app_spectral.tex`). -/
def constC1 (c : ℝ) : ℝ := min (constC4 c) ((6 * constC3 c / c)⁻¹ ^ 2)

lemma constC1_def (c : ℝ) : constC1 c = min (constC4 c) ((6 * constC3 c / c)⁻¹ ^ 2) := by
  unfold constC1; rfl

lemma constC1_pos {c : ℝ} (hc : 0 < c) : 0 < constC1 c := by
  rw [constC1_def]
  exact lt_min (constC4_pos hc)
    (sq_pos_of_pos (inv_pos.mpr (div_pos (mul_pos (by norm_num) (constC3_pos hc)) hc)))

lemma constC1_le_constC4 (c : ℝ) : constC1 c ≤ constC4 c := min_le_left _ _

/-- Constant `C₅ = C₁ / 64` (`app_spectral.tex`). -/
def constC5 (c : ℝ) : ℝ := constC1 c / 64

lemma constC5_def (c : ℝ) : constC5 c = constC1 c / 64 := by
  unfold constC5; rfl

lemma constC5_pos {c : ℝ} (hc : 0 < c) : 0 < constC5 c := by
  rw [constC5_def]; exact div_pos (constC1_pos hc) (by norm_num)

end Constants

/-! ### 5. Top-k Gaps, Difficulty `H₂`, and Thresholding Difficulty `Γ_i` -/

section BanditQuantities

/-- A sorting permutation `σ : Equiv.Perm (Fin n)` putting `u` in nonincreasing order
`u (σ 0) ≥ u (σ 1) ≥ ... ≥ u (σ (n - 1))`. -/
def sortedOrder {n : ℕ} (u : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  Tuple.sortDesc u

lemma sortedOrder_antitone {n : ℕ} (u : Fin n → ℝ) :
    Antitone (fun i : Fin n ↦ u (sortedOrder u i)) := by
  unfold sortedOrder
  exact Tuple.antitone_sortDesc u

/-- Repaired arm gap `Δ_i = u_{(k)} - u_{(i)}` (1-indexed ranks `1 ≤ k, i ≤ n`; zero outside
bounds). Note: `adaptivity.tex:27` writes the negated sign `u_{(i)} - u_{(k)}`; see
`README.md ## Formalization Notes`. -/
def armGap {n : ℕ} (u : Fin n → ℝ) (k i : ℕ) : ℝ :=
  if hk : 0 < k ∧ k ≤ n then
    if hi : 0 < i ∧ i ≤ n then
      u (sortedOrder u ⟨k - 1, by omega⟩) - u (sortedOrder u ⟨i - 1, by omega⟩)
    else 0
  else 0

lemma armGap_def {n : ℕ} (u : Fin n → ℝ) (k i : ℕ) :
    armGap u k i =
      if hk : 0 < k ∧ k ≤ n then
        if hi : 0 < i ∧ i ≤ n then
          u (sortedOrder u ⟨k - 1, by omega⟩) - u (sortedOrder u ⟨i - 1, by omega⟩)
        else 0
      else 0 := by
  unfold armGap; rfl

lemma armGap_apply {n : ℕ} (u : Fin n → ℝ) {k i : ℕ} (hk0 : 0 < k) (hkn : k ≤ n)
    (hi0 : 0 < i) (hin : i ≤ n) :
    armGap u k i = u (sortedOrder u ⟨k - 1, by omega⟩) - u (sortedOrder u ⟨i - 1, by omega⟩) := by
  rw [armGap_def]
  split_ifs <;> first | rfl | omega

lemma armGap_nonneg_of_gt {n : ℕ} (u : Fin n → ℝ) {k i : ℕ}
    (hk0 : 0 < k) (hki : k ≤ i) (hin : i ≤ n) : 0 ≤ armGap u k i := by
  rw [armGap_apply u hk0 (hki.trans hin) (hk0.trans_le hki) hin, sub_nonneg]
  exact sortedOrder_antitone u (Fin.mk_le_mk.mpr (by omega))

lemma armGap_mono_right {n : ℕ} (u : Fin n → ℝ) {k i j : ℕ}
    (hk0 : 0 < k) (hkn : k ≤ n) (hi0 : 0 < i) (hij : i ≤ j) (hjn : j ≤ n) :
    armGap u k i ≤ armGap u k j := by
  rw [armGap_apply u hk0 hkn hi0 (hij.trans hjn), armGap_apply u hk0 hkn (hi0.trans_le hij) hjn]
  have hle : u (sortedOrder u ⟨j - 1, by omega⟩) ≤ u (sortedOrder u ⟨i - 1, by omega⟩) :=
    sortedOrder_antitone u (Fin.mk_le_mk.mpr (by omega))
  linarith

/-- Karnin et al. top-`k` complexity parameter `H₂ = max_{k < i ≤ n} i / Δ_i^2`
(`adaptivity.tex` line 92; returns `0` when `n ≤ k`). -/
def difficultyH2 {n : ℕ} (u : Fin n → ℝ) (k : ℕ) : ℝ :=
  if hk : k < n then
    (Finset.Icc (k + 1) n).sup' ⟨k + 1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
      fun i : ℕ ↦ (i : ℝ) / armGap u k i ^ 2
  else 0

lemma difficultyH2_def {n : ℕ} (u : Fin n → ℝ) (k : ℕ) :
    difficultyH2 u k =
      if hk : k < n then
        (Finset.Icc (k + 1) n).sup' ⟨k + 1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
          fun i : ℕ ↦ (i : ℝ) / armGap u k i ^ 2
      else 0 := by
  unfold difficultyH2; rfl

lemma difficultyH2_nonneg {n : ℕ} (u : Fin n → ℝ) (k : ℕ) : 0 ≤ difficultyH2 u k := by
  rw [difficultyH2_def]
  split_ifs with hk
  · exact le_trans (div_nonneg (Nat.cast_nonneg (k + 1)) (sq_nonneg (armGap u k (k + 1))))
      (Finset.le_sup' (fun i : ℕ ↦ (i : ℝ) / armGap u k i ^ 2)
        (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩))
  · exact le_rfl

lemma le_difficultyH2 {n : ℕ} (u : Fin n → ℝ) {k i : ℕ} (hki : k < i) (hin : i ≤ n) :
    (i : ℝ) / armGap u k i ^ 2 ≤ difficultyH2 u k := by
  rw [difficultyH2_def]
  split_ifs
  · exact Finset.le_sup' (fun j : ℕ ↦ (j : ℝ) / armGap u k j ^ 2)
      (Finset.mem_Icc.mpr ⟨hki, hin⟩)
  · omega

/-- Thresholding difficulty `Γ_i` of value `x` with respect to tolerance interval `[α, β]`
(`adaptivity.tex` Eq. (`eq:Gamma`)). -/
def threshDifficulty (α β x : ℝ) : ℝ :=
  if β < x then x - α else if x < α then β - x else β - α

lemma threshDifficulty_def (α β x : ℝ) :
    threshDifficulty α β x =
      if β < x then x - α else if x < α then β - x else β - α := by
  unfold threshDifficulty; rfl

@[simp]
lemma threshDifficulty_of_gt {α β x : ℝ} (hx : β < x) :
    threshDifficulty α β x = x - α := by
  rw [threshDifficulty_def]
  split_ifs
  rfl

lemma threshDifficulty_of_lt {α β x : ℝ} (hαβ : α ≤ β) (hx : x < α) :
    threshDifficulty α β x = β - x := by
  have hnb : ¬ β < x := not_lt.mpr (hx.le.trans hαβ)
  rw [threshDifficulty_def]
  split_ifs
  rfl

lemma threshDifficulty_of_mem_Icc {α β x : ℝ} (hxα : α ≤ x) (hxβ : x ≤ β) :
    threshDifficulty α β x = β - α := by
  have hnb : ¬ β < x := not_lt.mpr hxβ
  have hna : ¬ x < α := not_lt.mpr hxα
  rw [threshDifficulty_def]
  split_ifs
  rfl

lemma threshDifficulty_ge_sub (α β x : ℝ) :
    β - α ≤ threshDifficulty α β x := by
  rw [threshDifficulty_def]
  split_ifs <;> linarith

lemma threshDifficulty_nonneg {α β x : ℝ} (hαβ : α ≤ β) :
    0 ≤ threshDifficulty α β x :=
  (sub_nonneg.mpr hαβ).trans (threshDifficulty_ge_sub α β x)

/-- Permutation `σ` sorting the thresholding difficulties `i ↦ threshDifficulty α β (u i)`
in nondecreasing order `Γ^{(1)} ≤ Γ^{(2)} ≤ ... ≤ Γ^{(n)}` (`adaptivity.tex`). -/
def threshOrder (α β : ℝ) {n : ℕ} (u : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  Tuple.sort (fun i : Fin n ↦ threshDifficulty α β (u i))

/-- Sorted thresholding difficulty `Γ^{(i+1)}` (`0 ≤ i < n`). -/
def threshDifficultySorted (α β : ℝ) {n : ℕ} (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  threshDifficulty α β (u (threshOrder α β u i))

lemma threshDifficultySorted_def (α β : ℝ) {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    threshDifficultySorted α β u i = threshDifficulty α β (u (threshOrder α β u i)) := by
  unfold threshDifficultySorted; rfl

lemma threshDifficultySorted_monotone (α β : ℝ) {n : ℕ} (u : Fin n → ℝ) :
    Monotone (threshDifficultySorted α β u) := by
  intro i j hij
  rw [threshDifficultySorted_def, threshDifficultySorted_def, threshOrder]
  exact Tuple.monotone_sort (f := fun k : Fin n ↦ threshDifficulty α β (u k)) hij

end BanditQuantities

end Papers.arxiv_2011_04832
