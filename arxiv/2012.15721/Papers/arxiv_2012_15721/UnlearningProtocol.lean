module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasser Aldaghri, Hessam Mahdavifar, Ahmad
   Beirami, "Coded Machine Unlearning", arXiv:2012.15721 (v1), https://arxiv.org/abs/2012.15721,
   DOI: https://doi.org/10.1109/ACCESS.2021.3090019. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2012_15721.ShardRemoval

/-!
# Perfect Machine Unlearning Definition, Selective Retraining, and Lemma 1

This module formalizes Definition 1 (`def:perfect-machine-unlearning`, Section II-A), the
selective weak-learner retraining and master-node re-aggregation steps of Algorithm 3 (`Unlearn`,
Section II-B.2, lines 19–25), Lemma 1 (perfect machine unlearning guarantee for both unnormalized
and sample-normalized ridge/OLS objectives), and the data-independent random encoder invariance
remark (Section II-B.2, line 611) of `arXiv:2012.15721v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_15721.IsPerfectUnlearningProtocol`,
  `Papers.arxiv_2012_15721.isPerfectUnlearningProtocol_of_forall_eq`,
  `Papers.arxiv_2012_15721.isPerfectUnlearningProtocol_of_const_eq`,
  `Papers.arxiv_2012_15721.isPerfectUnlearningProtocol_retrainFromScratch`:
  distributional definition of perfect machine unlearning (Definition 1) and retraining baseline.
* `Papers.arxiv_2012_15721.unlearnWeakWeights`,
  `Papers.arxiv_2012_15721.unlearnAggWeights`,
  `Papers.arxiv_2012_15721.codedMasterLearn`,
  `Papers.arxiv_2012_15721.codedMasterUnlearn`:
  selective weak-learner retraining, master-node re-aggregation, and initialization-indexed master
  learning and unlearning protocols.
* `Papers.arxiv_2012_15721.unlearnBatchCodedX_eq_linearEncodeX_removeBatch`,
  `Papers.arxiv_2012_15721.unlearnBatchCodedY_eq_linearEncodeY_removeBatch`,
  `Papers.arxiv_2012_15721.weakLearner_unlearn_eq_retrain_of_isStrictlyConvexRidge`,
  `Papers.arxiv_2012_15721.unlearnWeakWeights_eq_codedWeakWeights_removeBatch`,
  `Papers.arxiv_2012_15721.unlearnAggWeights_eq_codedLearnAggWeights_removeBatch`,
  `Papers.arxiv_2012_15721.lemma1_perfect_machine_unlearning`,
  `Papers.arxiv_2012_15721.lemma1_perfect_machine_unlearning_of_pos`,
  `Papers.arxiv_2012_15721.lemma1_single_sample_perfect_machine_unlearning`,
  `Papers.arxiv_2012_15721.lemma1_perfect_machine_unlearning_ridgeLoss`,
  `Papers.arxiv_2012_15721.lemma1_perfect_machine_unlearning_randomEncoder`:
  step-by-step proof of Lemma 1 and Eq. (13) for unnormalized ridge/OLS, Eq. (6) normalized
  ridge/OLS, and data-independent random generator matrices.

## Source correspondence

* `Unlearning.tex`, Section II-A (`\label{problem_protocol}`,
  lines 466–474): Definition 1 and naive retraining.
* `Unlearning.tex`, Section II-B.2 (`\label{protocolUnlearning}`,
  lines 560–611): Algorithm 3 (`Unlearn`, lines 19–25), Lemma 1
  (lines 596–605), Eq. (13) (lines 601–603), and data-independent encoder remark (line 611).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_15721

open Matrix BigOperators ProbabilityTheory

/-! ### 1. Perfect Machine Unlearning (Definition 1) -/

/-- Distributional definition of perfect machine unlearning (Definition 1): an unlearning protocol
`U` applied to a model trained with initial random seed `h₀` on dataset `D` and unlearning request
`u` is perfect if, for every initial seed `h₀ : H`, the pushforward distribution of the unlearned
model `h' ↦ U h₀ h' D u` under the random seed measure `μ` coincides with the pushforward
distribution of a model `h'' ↦ M h'' (removeData D u)` trained from scratch on the sample-removed
dataset. -/
def IsPerfectUnlearningProtocol {H Dataset SampleReq Model : Type*}
    [MeasurableSpace H] [MeasurableSpace Model]
    (μ : MeasureTheory.Measure H) (M : H → Dataset → Model)
    (removeData : Dataset → SampleReq → Dataset)
    (U : H → H → Dataset → SampleReq → Model) (D : Dataset) (u : SampleReq) : Prop :=
  ∀ h₀ : H,
    MeasureTheory.Measure.map (fun h' ↦ U h₀ h' D u) μ =
      MeasureTheory.Measure.map (fun h'' ↦ M h'' (removeData D u)) μ

theorem isPerfectUnlearningProtocol_def {H Dataset SampleReq Model : Type*}
    [MeasurableSpace H] [MeasurableSpace Model]
    (μ : MeasureTheory.Measure H) (M : H → Dataset → Model)
    (removeData : Dataset → SampleReq → Dataset)
    (U : H → H → Dataset → SampleReq → Model) (D : Dataset) (u : SampleReq) :
    IsPerfectUnlearningProtocol μ M removeData U D u ↔
      ∀ h₀ : H,
        MeasureTheory.Measure.map (fun h' ↦ U h₀ h' D u) μ =
          MeasureTheory.Measure.map (fun h'' ↦ M h'' (removeData D u)) μ := Iff.rfl

@[simp, grind =]
theorem isPerfectUnlearningProtocol_iff {H Dataset SampleReq Model : Type*}
    [MeasurableSpace H] [MeasurableSpace Model]
    (μ : MeasureTheory.Measure H) (M : H → Dataset → Model)
    (removeData : Dataset → SampleReq → Dataset)
    (U : H → H → Dataset → SampleReq → Model) (D : Dataset) (u : SampleReq) :
    IsPerfectUnlearningProtocol μ M removeData U D u ↔
      ∀ h₀ : H,
        MeasureTheory.Measure.map (fun h' ↦ U h₀ h' D u) μ =
          MeasureTheory.Measure.map (fun h'' ↦ M h'' (removeData D u)) μ := Iff.rfl

/-- If `U h₀ h' D u = M h' (removeData D u)` for all seeds `h₀, h'`, then `U` is a perfect
unlearning protocol for any seed measure `μ`. -/
theorem isPerfectUnlearningProtocol_of_forall_eq {H Dataset SampleReq Model : Type*}
    [MeasurableSpace H] [MeasurableSpace Model]
    (μ : MeasureTheory.Measure H) (M : H → Dataset → Model)
    (removeData : Dataset → SampleReq → Dataset)
    (U : H → H → Dataset → SampleReq → Model) (D : Dataset) (u : SampleReq)
    (heq : ∀ h₀ h' : H, U h₀ h' D u = M h' (removeData D u)) :
    IsPerfectUnlearningProtocol μ M removeData U D u := by
  intro h₀
  have hfun : (fun h' ↦ U h₀ h' D u) = (fun h'' ↦ M h'' (removeData D u)) := by
    ext h'
    exact heq h₀ h'
  rw [hfun]

/-- If both `U h₀ h' D u` and `M h'' (removeData D u)` equal the same unique optimal model `mStar`
for all initialization seeds, then `U` is a perfect unlearning protocol for any seed measure `μ`. -/
theorem isPerfectUnlearningProtocol_of_const_eq {H Dataset SampleReq Model : Type*}
    [MeasurableSpace H] [MeasurableSpace Model]
    (μ : MeasureTheory.Measure H) (M : H → Dataset → Model)
    (removeData : Dataset → SampleReq → Dataset)
    (U : H → H → Dataset → SampleReq → Model) (D : Dataset) (u : SampleReq) (mStar : Model)
    (hU : ∀ h₀ h' : H, U h₀ h' D u = mStar)
    (hM : ∀ h'' : H, M h'' (removeData D u) = mStar) :
    IsPerfectUnlearningProtocol μ M removeData U D u :=
  isPerfectUnlearningProtocol_of_forall_eq μ M removeData U D u fun h₀ h' ↦
    (hU h₀ h').trans (hM h').symm

/-- Naive retraining from scratch on `removeData D u` always achieves perfect machine unlearning.
-/
theorem isPerfectUnlearningProtocol_retrainFromScratch {H Dataset SampleReq Model : Type*}
    [MeasurableSpace H] [MeasurableSpace Model]
    (μ : MeasureTheory.Measure H) (M : H → Dataset → Model)
    (removeData : Dataset → SampleReq → Dataset) (D : Dataset) (u : SampleReq) :
    IsPerfectUnlearningProtocol μ M removeData
      (fun _ h' D' u' ↦ M h' (removeData D' u')) D u :=
  isPerfectUnlearningProtocol_of_forall_eq μ M removeData _ D u fun _ _ ↦ rfl

/-! ### 2. Selective Weak-Learner Retraining and Master-Node Re-Aggregation (Algorithm 3) -/

/-- Updated weak-learner weight matrix $\widetilde{W}^*$ (Algorithm 3 lines 20–24): retrain only
affected coded shards $j \in j_u$ using `ProbabilityTheory.ridgeEstimate`, retaining $w_j^*$ for
unaffected shards. -/
noncomputable def unlearnWeakWeights {s r : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (G : Matrix (Fin s) (Fin r) ℝ) (Wstar : Fin r → κ → ℝ)
    (Xtilde : Fin r → Matrix ι κ ℝ) (ytilde : Fin r → ι → ℝ)
    (α : ℝ) (U : Finset (Fin s × ι)) (j : Fin r) : κ → ℝ :=
  if j ∈ affectedCodedShards G U then ridgeEstimate (Xtilde j) (ytilde j) α else Wstar j

theorem unlearnWeakWeights_def {s r : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (G : Matrix (Fin s) (Fin r) ℝ) (Wstar : Fin r → κ → ℝ)
    (Xtilde : Fin r → Matrix ι κ ℝ) (ytilde : Fin r → ι → ℝ)
    (α : ℝ) (U : Finset (Fin s × ι)) (j : Fin r) :
    unlearnWeakWeights G Wstar Xtilde ytilde α U j =
      if j ∈ affectedCodedShards G U then ridgeEstimate (Xtilde j) (ytilde j) α
      else Wstar j := by rfl

@[simp, grind =]
theorem unlearnWeakWeights_apply {s r : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (G : Matrix (Fin s) (Fin r) ℝ) (Wstar : Fin r → κ → ℝ)
    (Xtilde : Fin r → Matrix ι κ ℝ) (ytilde : Fin r → ι → ℝ)
    (α : ℝ) (U : Finset (Fin s × ι)) (j : Fin r) (k : κ) :
    unlearnWeakWeights G Wstar Xtilde ytilde α U j k =
      if j ∈ affectedCodedShards G U then ridgeEstimate (Xtilde j) (ytilde j) α k
      else Wstar j k := by
  simp only [unlearnWeakWeights]; split_ifs <;> rfl

/-- Updated master-node aggregate weight vector
$\tilde{w}_{\mathrm{agg}}^* = \frac{1}{r} \sum_{j=1}^r \tilde{w}_j^*$ (Algorithm 3 line 25). -/
noncomputable def unlearnAggWeights {s r : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (G : Matrix (Fin s) (Fin r) ℝ) (Wstar : Fin r → κ → ℝ)
    (Xtilde : Fin r → Matrix ι κ ℝ) (ytilde : Fin r → ι → ℝ)
    (α : ℝ) (U : Finset (Fin s × ι)) : κ → ℝ :=
  aggregateWeights (unlearnWeakWeights G Wstar Xtilde ytilde α U)

theorem unlearnAggWeights_def {s r : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (G : Matrix (Fin s) (Fin r) ℝ) (Wstar : Fin r → κ → ℝ)
    (Xtilde : Fin r → Matrix ι κ ℝ) (ytilde : Fin r → ι → ℝ)
    (α : ℝ) (U : Finset (Fin s × ι)) :
    unlearnAggWeights G Wstar Xtilde ytilde α U =
      aggregateWeights (unlearnWeakWeights G Wstar Xtilde ytilde α U) := by rfl

/-! ### 3. Proof That the Coded Unlearning Protocol Achieves Perfect Machine Unlearning (Lemma 1) -/

/-- Step 1 (batch feature encoding commutation): subtracting `U` from `linearEncodeX G X` yields
the exact linear encoding of `removeUncodedBatchX X U`. -/
theorem unlearnBatchCodedX_eq_linearEncodeX_removeBatch {s r : ℕ} {ι κ : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (X : Fin s → Matrix ι κ ℝ) (U : Finset (Fin s × ι)) :
    unlearnBatchCodedX G (linearEncodeX G X) X U =
      linearEncodeX G (removeUncodedBatchX X U) := by
  ext j m k
  rw [unlearnBatchCodedX_apply_eq_sub_filter_mem, linearEncodeX_apply, linearEncodeX_apply]
  simp only [removeUncodedBatchX_apply]
  have hsum :
      (∑ i : Fin s, G i j * X i m k) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ (i, m) ∈ U), G i j * X i m k) +
          ∑ i : Fin s, G i j * (if (i, m) ∈ U then 0 else X i m k) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin s ↦ (i, m) ∈ U)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin s ↦ (i, m) ∈ U)
      (fun i ↦ G i j * (if (i, m) ∈ U then 0 else X i m k))]
    have hzero :
        (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ (i, m) ∈ U),
          G i j * (if (i, m) ∈ U then 0 else X i m k)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi; simp [hi.2]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi; simp [hi.2]
  linarith

/-- Step 1 (batch response encoding commutation): subtracting `U` from `linearEncodeY G y` yields
the exact linear encoding of `removeUncodedBatchY y U`. -/
theorem unlearnBatchCodedY_eq_linearEncodeY_removeBatch {s r : ℕ} {ι : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (y : Fin s → ι → ℝ) (U : Finset (Fin s × ι)) :
    unlearnBatchCodedY G (linearEncodeY G y) y U =
      linearEncodeY G (removeUncodedBatchY y U) := by
  ext j m
  rw [unlearnBatchCodedY_apply_eq_sub_filter_mem, linearEncodeY_apply, linearEncodeY_apply]
  simp only [removeUncodedBatchY_apply]
  have hsum :
      (∑ i : Fin s, G i j * y i m) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ (i, m) ∈ U), G i j * y i m) +
          ∑ i : Fin s, G i j * (if (i, m) ∈ U then 0 else y i m) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin s ↦ (i, m) ∈ U)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin s ↦ (i, m) ∈ U)
      (fun i ↦ G i j * (if (i, m) ∈ U then 0 else y i m))]
    have hzero :
        (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ (i, m) ∈ U),
          G i j * (if (i, m) ∈ U then 0 else y i m)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi; simp [hi.2]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi; simp [hi.2]
  linarith

theorem unlearnCodedShardX_eq_linearEncodeX_remove {s r : ℕ} {ι κ : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (X : Fin s → Matrix ι κ ℝ) (u : Fin s × ι) :
    unlearnCodedShardX G (linearEncodeX G X) u (X u.1 u.2) =
      linearEncodeX G (removeUncodedSampleX X u) := by
  rw [← unlearnBatchCodedX_singleton, ← removeUncodedBatchX_singleton,
    unlearnBatchCodedX_eq_linearEncodeX_removeBatch]

theorem unlearnCodedShardY_eq_linearEncodeY_remove {s r : ℕ} {ι : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (y : Fin s → ι → ℝ) (u : Fin s × ι) :
    unlearnCodedShardY G (linearEncodeY G y) u (y u.1 u.2) =
      linearEncodeY G (removeUncodedSampleY y u) := by
  rw [← unlearnBatchCodedY_singleton, ← removeUncodedBatchY_singleton,
    unlearnBatchCodedY_eq_linearEncodeY_removeBatch]

/-- Step 2 (unaffected feature shard invariance): coded shards outside `affectedCodedShards G U`
are unchanged by removing `U`. -/
theorem linearEncodeX_removeUncodedBatchX_eq_of_not_mem_affected
    {s r : ℕ} {ι κ : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (X : Fin s → Matrix ι κ ℝ)
    (U : Finset (Fin s × ι)) {j : Fin r} (hj : j ∉ affectedCodedShards G U) :
    linearEncodeX G (removeUncodedBatchX X U) j = linearEncodeX G X j := by
  ext m k
  simp only [linearEncodeX_apply, removeUncodedBatchX_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases him : (i, m) ∈ U
  · have hG : G i j = 0 := by
      by_contra hne
      exact hj ((mem_affectedCodedShards_iff G U j).mpr ⟨(i, m), him, hne⟩)
    simp [hG]
  · simp [him]

/-- Step 2 (unaffected response shard invariance): coded shards outside `affectedCodedShards G U`
are unchanged by removing `U`. -/
theorem linearEncodeY_removeUncodedBatchY_eq_of_not_mem_affected
    {s r : ℕ} {ι : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (y : Fin s → ι → ℝ)
    (U : Finset (Fin s × ι)) {j : Fin r} (hj : j ∉ affectedCodedShards G U) :
    linearEncodeY G (removeUncodedBatchY y U) j = linearEncodeY G y j := by
  ext m
  simp only [linearEncodeY_apply, removeUncodedBatchY_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases him : (i, m) ∈ U
  · have hG : G i j = 0 := by
      by_contra hne
      exact hj ((mem_affectedCodedShards_iff G U j).mpr ⟨(i, m), him, hne⟩)
    simp [hG]
  · simp [him]

theorem codedWeakWeights_removeUncodedBatch_eq_of_not_mem_affected
    {s r : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (G : Matrix (Fin s) (Fin r) ℝ) (X : Fin s → Matrix ι κ ℝ)
    (y : Fin s → ι → ℝ) (α : ℝ) (U : Finset (Fin s × ι)) {j : Fin r}
    (hj : j ∉ affectedCodedShards G U) :
    codedWeakWeights G (removeUncodedBatchX X U) (removeUncodedBatchY y U) α j =
      codedWeakWeights G X y α j := by
  simp only [codedWeakWeights_def,
    linearEncodeX_removeUncodedBatchX_eq_of_not_mem_affected G X U hj,
    linearEncodeY_removeUncodedBatchY_eq_of_not_mem_affected G y U hj]

/-- Step 3 (weak-learner retraining identity, Eq. (13)): for any weak learner `M_j` outputting a
global minimizer of `ProbabilityTheory.ridgeObjective · · α`, if the $j$-th updated coded shard
satisfies `IsStrictlyConvexRidge`, then retraining `M_j` with seed `h'` on the subtracted coded
shard yields the exact same model as training `M_j` from scratch with any seed `h''` on the
encoded sample-removed dataset. -/
theorem weakLearner_unlearn_eq_retrain_of_isStrictlyConvexRidge
    {H : Type*} {s r : ℕ} {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {α : ℝ}
    (M_j : H → Matrix ι κ ℝ → (ι → ℝ) → (κ → ℝ))
    (hMin : ∀ (h : H) (X_j : Matrix ι κ ℝ) (y_j : ι → ℝ),
      IsStrictlyConvexRidge X_j α → IsMinOn (ridgeObjective X_j y_j α) Set.univ (M_j h X_j y_j))
    (G : Matrix (Fin s) (Fin r) ℝ) (X : Fin s → Matrix ι κ ℝ)
    (y : Fin s → ι → ℝ) (U : Finset (Fin s × ι)) (j : Fin r)
    (hConv : IsStrictlyConvexRidge (linearEncodeX G (removeUncodedBatchX X U) j) α)
    (h' h'' : H) :
    M_j h' (unlearnBatchCodedX G (linearEncodeX G X) X U j)
        (unlearnBatchCodedY G (linearEncodeY G y) y U j) =
      codedWeakWeights G (removeUncodedBatchX X U) (removeUncodedBatchY y U) α j ∧
    M_j h' (unlearnBatchCodedX G (linearEncodeX G X) X U j)
        (unlearnBatchCodedY G (linearEncodeY G y) y U j) =
      M_j h'' (linearEncodeX G (removeUncodedBatchX X U) j)
        (linearEncodeY G (removeUncodedBatchY y U) j) := by
  rw [unlearnBatchCodedX_eq_linearEncodeX_removeBatch,
    unlearnBatchCodedY_eq_linearEncodeY_removeBatch]
  have h1 :
      M_j h' (linearEncodeX G (removeUncodedBatchX X U) j)
          (linearEncodeY G (removeUncodedBatchY y U) j) =
        ridgeEstimate (linearEncodeX G (removeUncodedBatchX X U) j)
          (linearEncodeY G (removeUncodedBatchY y U) j) α :=
    (isMinOn_ridgeObjective_iff_eq_ridgeEstimate_of_strictlyConvex hConv _ _).mp
      (hMin h' _ _ hConv)
  have h2 :
      M_j h'' (linearEncodeX G (removeUncodedBatchX X U) j)
          (linearEncodeY G (removeUncodedBatchY y U) j) =
        ridgeEstimate (linearEncodeX G (removeUncodedBatchX X U) j)
          (linearEncodeY G (removeUncodedBatchY y U) j) α :=
    (isMinOn_ridgeObjective_iff_eq_ridgeEstimate_of_strictlyConvex hConv _ _).mp
      (hMin h'' _ _ hConv)
  refine ⟨h1.trans ?_, h1.trans h2.symm⟩
  exact (codedWeakWeights_def G (removeUncodedBatchX X U) (removeUncodedBatchY y U) α j).symm

/-- Step 4 (exact weak-learner weight matrix agreement): selective retraining of only the affected
coded shards yields the exact same weak-learner weight matrix as training from scratch on the
batch-removed dataset. -/
theorem unlearnWeakWeights_eq_codedWeakWeights_removeBatch
    {s r : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (G : Matrix (Fin s) (Fin r) ℝ) (X : Fin s → Matrix ι κ ℝ)
    (y : Fin s → ι → ℝ) (α : ℝ) (U : Finset (Fin s × ι)) :
    unlearnWeakWeights G (codedWeakWeights G X y α)
        (unlearnBatchCodedX G (linearEncodeX G X) X U)
        (unlearnBatchCodedY G (linearEncodeY G y) y U) α U =
      codedWeakWeights G (removeUncodedBatchX X U) (removeUncodedBatchY y U) α := by
  ext j k
  rw [unlearnWeakWeights_apply]
  split_ifs with hj
  · rw [unlearnBatchCodedX_eq_linearEncodeX_removeBatch,
      unlearnBatchCodedY_eq_linearEncodeY_removeBatch, codedWeakWeights_def]
  · rw [codedWeakWeights_removeUncodedBatch_eq_of_not_mem_affected G X y α U hj]

/-- Step 4 (exact master-node aggregate weight agreement). -/
theorem unlearnAggWeights_eq_codedLearnAggWeights_removeBatch
    {s r : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (G : Matrix (Fin s) (Fin r) ℝ) (X : Fin s → Matrix ι κ ℝ)
    (y : Fin s → ι → ℝ) (α : ℝ) (U : Finset (Fin s × ι)) :
    unlearnAggWeights G (codedWeakWeights G X y α)
        (unlearnBatchCodedX G (linearEncodeX G X) X U)
        (unlearnBatchCodedY G (linearEncodeY G y) y U) α U =
      codedLearnAggWeights G (removeUncodedBatchX X U) (removeUncodedBatchY y U) α := by
  rw [unlearnAggWeights_def, codedLearnAggWeights_def,
    unlearnWeakWeights_eq_codedWeakWeights_removeBatch]

/-- Master-node initialization-indexed coded learning algorithm (Algorithm 1). -/
noncomputable def codedMasterLearn {H : Type*} {s r : ℕ} {ι κ : Type*}
    (M : Fin r → H → Matrix ι κ ℝ → (ι → ℝ) → (κ → ℝ))
    (G : Matrix (Fin s) (Fin r) ℝ) (h : Fin r → H)
    (D : (Fin s → Matrix ι κ ℝ) × (Fin s → ι → ℝ)) : κ → ℝ :=
  aggregateWeights fun j ↦ M j (h j) (linearEncodeX G D.1 j) (linearEncodeY G D.2 j)

theorem codedMasterLearn_def {H : Type*} {s r : ℕ} {ι κ : Type*}
    (M : Fin r → H → Matrix ι κ ℝ → (ι → ℝ) → (κ → ℝ))
    (G : Matrix (Fin s) (Fin r) ℝ) (h : Fin r → H)
    (D : (Fin s → Matrix ι κ ℝ) × (Fin s → ι → ℝ)) :
    codedMasterLearn M G h D =
      aggregateWeights fun j ↦ M j (h j) (linearEncodeX G D.1 j) (linearEncodeY G D.2 j) := by rfl

/-- Master-node initialization-indexed coded unlearning protocol (Algorithm 3). -/
noncomputable def codedMasterUnlearn {H : Type*} {s r : ℕ} {ι κ : Type*} [DecidableEq ι]
    (M : Fin r → H → Matrix ι κ ℝ → (ι → ℝ) → (κ → ℝ))
    (G : Matrix (Fin s) (Fin r) ℝ) (h₀ h' : Fin r → H)
    (D : (Fin s → Matrix ι κ ℝ) × (Fin s → ι → ℝ)) (U : Finset (Fin s × ι)) : κ → ℝ :=
  aggregateWeights fun j ↦
    if j ∈ affectedCodedShards G U then
      M j (h' j) (unlearnBatchCodedX G (linearEncodeX G D.1) D.1 U j)
        (unlearnBatchCodedY G (linearEncodeY G D.2) D.2 U j)
    else
      M j (h₀ j) (linearEncodeX G D.1 j) (linearEncodeY G D.2 j)

theorem codedMasterUnlearn_def {H : Type*} {s r : ℕ} {ι κ : Type*} [DecidableEq ι]
    (M : Fin r → H → Matrix ι κ ℝ → (ι → ℝ) → (κ → ℝ))
    (G : Matrix (Fin s) (Fin r) ℝ) (h₀ h' : Fin r → H)
    (D : (Fin s → Matrix ι κ ℝ) × (Fin s → ι → ℝ)) (U : Finset (Fin s × ι)) :
    codedMasterUnlearn M G h₀ h' D U =
      aggregateWeights fun j ↦
        if j ∈ affectedCodedShards G U then
          M j (h' j) (unlearnBatchCodedX G (linearEncodeX G D.1) D.1 U j)
            (unlearnBatchCodedY G (linearEncodeY G D.2) D.2 U j)
        else
          M j (h₀ j) (linearEncodeX G D.1 j) (linearEncodeY G D.2 j) := by rfl

/-- Under strict convexity of the post-unlearning coded shard objectives (`hConvRem`), both
`codedMasterUnlearn` and `codedMasterLearn` on the batch-removed dataset evaluate for all random
initialization seeds to `codedLearnAggWeights G (removeUncodedBatchX D.1 U)
(removeUncodedBatchY D.2 U) α`. (Notice that for unaffected shards `j ∉ affectedCodedShards G U`,
the original and updated coded shards coincide, so `hConvRem` alone suffices.) -/
theorem codedMasterUnlearn_eq_codedMasterLearn_removeBatch
    {H : Type*} {s r : ℕ} {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : Fin r → H → Matrix ι κ ℝ → (ι → ℝ) → (κ → ℝ))
    (G : Matrix (Fin s) (Fin r) ℝ) {α : ℝ}
    (hMin : ∀ (j : Fin r) (h : H) (X_j : Matrix ι κ ℝ) (y_j : ι → ℝ),
      IsStrictlyConvexRidge X_j α → IsMinOn (ridgeObjective X_j y_j α) Set.univ (M j h X_j y_j))
    (D : (Fin s → Matrix ι κ ℝ) × (Fin s → ι → ℝ)) (U : Finset (Fin s × ι))
    (hConvRem : ∀ j : Fin r,
      IsStrictlyConvexRidge (linearEncodeX G (removeUncodedBatchX D.1 U) j) α)
    (h₀ h' h'' : Fin r → H) :
    codedMasterUnlearn M G h₀ h' D U =
        codedLearnAggWeights G (removeUncodedBatchX D.1 U) (removeUncodedBatchY D.2 U) α ∧
      codedMasterLearn M G h'' (removeUncodedBatchX D.1 U, removeUncodedBatchY D.2 U) =
        codedLearnAggWeights G (removeUncodedBatchX D.1 U) (removeUncodedBatchY D.2 U) α := by
  have hUnlearn :
      codedMasterUnlearn M G h₀ h' D U =
        codedLearnAggWeights G (removeUncodedBatchX D.1 U) (removeUncodedBatchY D.2 U) α := by
    rw [codedMasterUnlearn_def,
      ← unlearnAggWeights_eq_codedLearnAggWeights_removeBatch G D.1 D.2 α U,
      unlearnAggWeights_def]
    congr 1; ext j k; rw [unlearnWeakWeights_apply]
    split_ifs with hj
    · have hEq := (weakLearner_unlearn_eq_retrain_of_isStrictlyConvexRidge (M j) (hMin j)
        G D.1 D.2 U j (hConvRem j) (h' j) (h' j)).1
      rw [hEq, codedWeakWeights_def,
        unlearnBatchCodedX_eq_linearEncodeX_removeBatch,
        unlearnBatchCodedY_eq_linearEncodeY_removeBatch]
    · have hXeq : linearEncodeX G (removeUncodedBatchX D.1 U) j = linearEncodeX G D.1 j :=
        linearEncodeX_removeUncodedBatchX_eq_of_not_mem_affected G D.1 U hj
      have hConvOrig_j : IsStrictlyConvexRidge (linearEncodeX G D.1 j) α :=
        hXeq ▸ hConvRem j
      have hOrig :
          M j (h₀ j) (linearEncodeX G D.1 j) (linearEncodeY G D.2 j) =
            codedWeakWeights G D.1 D.2 α j := by
        rw [codedWeakWeights_def]
        exact (isMinOn_ridgeObjective_iff_eq_ridgeEstimate_of_strictlyConvex hConvOrig_j _ _).mp
          (hMin j (h₀ j) _ _ hConvOrig_j)
      rw [hOrig]
  have hLearn :
      codedMasterLearn M G h'' (removeUncodedBatchX D.1 U, removeUncodedBatchY D.2 U) =
        codedLearnAggWeights G (removeUncodedBatchX D.1 U) (removeUncodedBatchY D.2 U) α := by
    rw [codedMasterLearn_def, codedLearnAggWeights_def]
    congr 1; ext j k
    have hRem :
        M j (h'' j) (linearEncodeX G (removeUncodedBatchX D.1 U) j)
            (linearEncodeY G (removeUncodedBatchY D.2 U) j) =
          codedWeakWeights G (removeUncodedBatchX D.1 U) (removeUncodedBatchY D.2 U) α j := by
      rw [codedWeakWeights_def]
      exact (isMinOn_ridgeObjective_iff_eq_ridgeEstimate_of_strictlyConvex (hConvRem j) _ _).mp
        (hMin j (h'' j) _ _ (hConvRem j))
    rw [hRem]
  exact ⟨hUnlearn, hLearn⟩

/-- **Lemma 1** (Perfect Machine Unlearning Guarantee, batch form on
`ProbabilityTheory.ridgeObjective`):
for any initialization seed distribution `μ` over `Fin r → H` and any family of weak learners `M`
minimizing `ridgeObjective · · α` on strictly convex coded shards, if the post-unlearning coded
shards satisfy `IsStrictlyConvexRidge`, then `codedMasterUnlearn M G` is a perfect machine
unlearning protocol in the sense of Definition 1. -/
theorem lemma1_perfect_machine_unlearning
    {H : Type*} [MeasurableSpace H] {s r : ℕ} {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [MeasurableSpace (κ → ℝ)]
    (μ : MeasureTheory.Measure (Fin r → H))
    (M : Fin r → H → Matrix ι κ ℝ → (ι → ℝ) → (κ → ℝ))
    (G : Matrix (Fin s) (Fin r) ℝ) {α : ℝ}
    (hMin : ∀ (j : Fin r) (h : H) (X_j : Matrix ι κ ℝ) (y_j : ι → ℝ),
      IsStrictlyConvexRidge X_j α → IsMinOn (ridgeObjective X_j y_j α) Set.univ (M j h X_j y_j))
    (D : (Fin s → Matrix ι κ ℝ) × (Fin s → ι → ℝ)) (U : Finset (Fin s × ι))
    (hConvRem : ∀ j : Fin r,
      IsStrictlyConvexRidge (linearEncodeX G (removeUncodedBatchX D.1 U) j) α) :
    IsPerfectUnlearningProtocol μ (codedMasterLearn M G)
      (fun D' U' ↦ (removeUncodedBatchX D'.1 U', removeUncodedBatchY D'.2 U'))
      (codedMasterUnlearn M G) D U := by
  classical
  refine isPerfectUnlearningProtocol_of_const_eq μ (codedMasterLearn M G)
    (fun D' U' ↦ (removeUncodedBatchX D'.1 U', removeUncodedBatchY D'.2 U'))
    (codedMasterUnlearn M G) D U
    (codedLearnAggWeights G (removeUncodedBatchX D.1 U) (removeUncodedBatchY D.2 U) α)
    (fun h₀ h' ↦ (codedMasterUnlearn_eq_codedMasterLearn_removeBatch M G hMin D U
      hConvRem h₀ h' h').1)
    (fun h'' ↦ (codedMasterUnlearn_eq_codedMasterLearn_removeBatch M G hMin D U
      hConvRem h'' h'' h'').2)

/-- **Lemma 1** (Ridge Regression $\alpha > 0$ specialization): when $\alpha > 0$,
`codedMasterUnlearn M G` achieves perfect machine unlearning unconditionally for every sharded
dataset `D`, generator matrix `G`, and batch request `U`. -/
theorem lemma1_perfect_machine_unlearning_of_pos
    {H : Type*} [MeasurableSpace H] {s r : ℕ} {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [MeasurableSpace (κ → ℝ)]
    (μ : MeasureTheory.Measure (Fin r → H))
    (M : Fin r → H → Matrix ι κ ℝ → (ι → ℝ) → (κ → ℝ))
    (G : Matrix (Fin s) (Fin r) ℝ) {α : ℝ} (hα : 0 < α)
    (hMin : ∀ (j : Fin r) (h : H) (X_j : Matrix ι κ ℝ) (y_j : ι → ℝ),
      IsMinOn (ridgeObjective X_j y_j α) Set.univ (M j h X_j y_j))
    (D : (Fin s → Matrix ι κ ℝ) × (Fin s → ι → ℝ)) (U : Finset (Fin s × ι)) :
    IsPerfectUnlearningProtocol μ (codedMasterLearn M G)
      (fun D' U' ↦ (removeUncodedBatchX D'.1 U', removeUncodedBatchY D'.2 U'))
      (codedMasterUnlearn M G) D U :=
  lemma1_perfect_machine_unlearning μ M G (fun j h X_j y_j _ ↦ hMin j h X_j y_j) D U
    (fun j ↦ isStrictlyConvexRidge_of_pos (linearEncodeX G (removeUncodedBatchX D.1 U) j) hα)

/-- **Lemma 1** (Single-sample specialization): unlearning a single sample `u : Fin s × ι` via
`codedMasterUnlearn` achieves perfect machine unlearning with respect to `removeUncodedSampleX`
and `removeUncodedSampleY`. -/
theorem lemma1_single_sample_perfect_machine_unlearning
    {H : Type*} [MeasurableSpace H] {s r : ℕ} {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [MeasurableSpace (κ → ℝ)]
    (μ : MeasureTheory.Measure (Fin r → H))
    (M : Fin r → H → Matrix ι κ ℝ → (ι → ℝ) → (κ → ℝ))
    (G : Matrix (Fin s) (Fin r) ℝ) {α : ℝ}
    (hMin : ∀ (j : Fin r) (h : H) (X_j : Matrix ι κ ℝ) (y_j : ι → ℝ),
      IsStrictlyConvexRidge X_j α → IsMinOn (ridgeObjective X_j y_j α) Set.univ (M j h X_j y_j))
    (D : (Fin s → Matrix ι κ ℝ) × (Fin s → ι → ℝ)) (u : Fin s × ι)
    (hConvRem : ∀ j : Fin r,
      IsStrictlyConvexRidge (linearEncodeX G (removeUncodedSampleX D.1 u) j) α) :
    IsPerfectUnlearningProtocol μ (codedMasterLearn M G)
      (fun D' u' ↦ (removeUncodedSampleX D'.1 u', removeUncodedSampleY D'.2 u'))
      (fun h₀ h' D' u' ↦ codedMasterUnlearn M G h₀ h' D' {u'}) D u := by
  intro h₀
  have hBatch := lemma1_perfect_machine_unlearning μ M G hMin D {u}
    (by simpa only [removeUncodedBatchX_singleton] using hConvRem) h₀
  simpa only [removeUncodedBatchX_singleton, removeUncodedBatchY_singleton] using hBatch

/-- **Lemma 1** (Sample-normalized Eq. (6) `ridgeLoss` form): over any nonempty shard index type
`ι`, weak learners minimizing the sample-normalized loss `ridgeLoss · · lam` achieve perfect
machine unlearning under `IsStrictlyConvexRidge · lam`. -/
theorem lemma1_perfect_machine_unlearning_ridgeLoss
    {H : Type*} [MeasurableSpace H] {s r : ℕ} {ι κ : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype κ] [MeasurableSpace (κ → ℝ)]
    (μ : MeasureTheory.Measure (Fin r → H))
    (M : Fin r → H → Matrix ι κ ℝ → (ι → ℝ) → (κ → ℝ))
    (G : Matrix (Fin s) (Fin r) ℝ) {lam : ℝ}
    (hMin : ∀ (j : Fin r) (h : H) (X_j : Matrix ι κ ℝ) (y_j : ι → ℝ),
      IsStrictlyConvexRidge X_j lam → IsMinOn (ridgeLoss X_j y_j lam) Set.univ (M j h X_j y_j))
    (D : (Fin s → Matrix ι κ ℝ) × (Fin s → ι → ℝ)) (U : Finset (Fin s × ι))
    (hConvRem : ∀ j : Fin r,
      IsStrictlyConvexRidge (linearEncodeX G (removeUncodedBatchX D.1 U) j) lam) :
    IsPerfectUnlearningProtocol μ (codedMasterLearn M G)
      (fun D' U' ↦ (removeUncodedBatchX D'.1 U', removeUncodedBatchY D'.2 U'))
      (codedMasterUnlearn M G) D U := by
  have hcard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hMinObj : ∀ (j : Fin r) (h : H) (X_j : Matrix ι κ ℝ) (y_j : ι → ℝ),
      IsStrictlyConvexRidge X_j ((Fintype.card ι : ℝ) * lam) →
        IsMinOn (ridgeObjective X_j y_j ((Fintype.card ι : ℝ) * lam)) Set.univ (M j h X_j y_j) := by
    intro j h X_j y_j hConv
    have hConvLam : IsStrictlyConvexRidge X_j lam := by
      rw [isStrictlyConvexRidge_iff] at hConv ⊢
      rcases hConv with hpos | ⟨h0, hinj⟩
      · exact Or.inl (pos_of_mul_pos_right hpos (le_of_lt hcard))
      · exact Or.inr ⟨(mul_eq_zero.mp h0).resolve_left (ne_of_gt hcard), hinj⟩
    exact (isMinOn_ridgeLoss_iff_isMinOn_ridgeObjective X_j y_j lam _).mp
      (hMin j h X_j y_j hConvLam)
  exact lemma1_perfect_machine_unlearning μ M G hMinObj D U
    (fun j ↦ isStrictlyConvexRidge_card_mul (hConvRem j))

/-- **Data-independent random encoder invariance** (Algorithms 1–3 & Remark, Section II-B.2,
line 611): when the generator matrix $G(\omega)$ is sampled from a probability space $(\Omega, \nu)$
independently of the training dataset and reused by Algorithm 3 during unlearning while affected
weak learners are retrained with fresh seeds $h' \sim \mu$, the joint output distribution over
$(\omega, h_0, h') \sim (\nu \otimes \mu) \otimes \mu$ coincides identically with the distribution
of training from scratch with fresh $(\omega'', h'') \sim \nu \otimes \mu$ on the sample-removed
dataset. -/
theorem lemma1_perfect_machine_unlearning_randomEncoder
    {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H] {s r : ℕ} {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [MeasurableSpace (κ → ℝ)]
    (ν : MeasureTheory.Measure Ω)
    (μ : MeasureTheory.Measure (Fin r → H)) [MeasureTheory.IsProbabilityMeasure μ]
    (G : Ω → Matrix (Fin s) (Fin r) ℝ)
    (M : Fin r → H → Matrix ι κ ℝ → (ι → ℝ) → (κ → ℝ)) {α : ℝ}
    (hMin : ∀ (j : Fin r) (h : H) (X_j : Matrix ι κ ℝ) (y_j : ι → ℝ),
      IsStrictlyConvexRidge X_j α → IsMinOn (ridgeObjective X_j y_j α) Set.univ (M j h X_j y_j))
    (D : (Fin s → Matrix ι κ ℝ) × (Fin s → ι → ℝ)) (U : Finset (Fin s × ι))
    (hConvRem : ∀ (ω : Ω) (j : Fin r),
      IsStrictlyConvexRidge (linearEncodeX (G ω) (removeUncodedBatchX D.1 U) j) α)
    (hMeas : Measurable fun ω : Ω ↦
      codedLearnAggWeights (G ω) (removeUncodedBatchX D.1 U) (removeUncodedBatchY D.2 U) α) :
    MeasureTheory.Measure.map
        (fun p : (Ω × (Fin r → H)) × (Fin r → H) ↦
          codedMasterUnlearn M (G p.1.1) p.1.2 p.2 D U)
        ((ν.prod μ).prod μ) =
      MeasureTheory.Measure.map
        (fun p : Ω × (Fin r → H) ↦
          codedMasterLearn M (G p.1) p.2 (removeUncodedBatchX D.1 U, removeUncodedBatchY D.2 U))
        (ν.prod μ) := by
  let g : Ω → κ → ℝ :=
    fun ω ↦ codedLearnAggWeights (G ω) (removeUncodedBatchX D.1 U) (removeUncodedBatchY D.2 U) α
  have hfun1 :
      (fun p : (Ω × (Fin r → H)) × (Fin r → H) ↦
        codedMasterUnlearn M (G p.1.1) p.1.2 p.2 D U) = fun p ↦ g p.1.1 := by
    ext ⟨⟨ω, h₀⟩, h'⟩ k
    exact congr_fun
      (codedMasterUnlearn_eq_codedMasterLearn_removeBatch M (G ω) hMin D U (hConvRem ω)
        h₀ h' h').1 k
  have hfun2 :
      (fun p : Ω × (Fin r → H) ↦
        codedMasterLearn M (G p.1) p.2 (removeUncodedBatchX D.1 U, removeUncodedBatchY D.2 U)) =
        fun p ↦ g p.1 := by
    ext ⟨ω, h''⟩ k
    exact congr_fun
      (codedMasterUnlearn_eq_codedMasterLearn_removeBatch M (G ω) hMin D U (hConvRem ω)
        h'' h'' h'').2 k
  rw [hfun1, hfun2]
  change MeasureTheory.Measure.map ((g ∘ Prod.fst) ∘ Prod.fst) ((ν.prod μ).prod μ) =
    MeasureTheory.Measure.map (g ∘ Prod.fst) (ν.prod μ)
  rw [← MeasureTheory.Measure.map_map (hMeas.comp measurable_fst) measurable_fst,
    MeasureTheory.Measure.map_fst_prod]
  simp [g]

end Papers.arxiv_2012_15721
