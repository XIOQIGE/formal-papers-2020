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

public import Papers.arxiv_2012_15721.RegressionModels

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Coded Ensemble Learning, Linear Shard Encoding, and Minimum-Density Generator Matrices

This module formalizes Section 2.2.1 (Eqs. (9)–(12), Definition 2, Algorithms 1 and 2) and the
generator matrix minimum-density characterization $\rho = 1/r$ (Section 2.2.2, line 609) of
`arXiv:2012.15721v1` on canonical `PaperLib.Statistics.RidgeRegression.Basic` estimators under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_15721.ensemblePredict`,
  `Papers.arxiv_2012_15721.aggregateWeights`,
  `Papers.arxiv_2012_15721.linearPredict`,
  `Papers.arxiv_2012_15721.linearPredict_aggregateWeights_eq_avg`:
  ensemble prediction (Eq. (9)), master-node weight averaging (Eq. (10)), and inference-time
  linearity bypass (Eq. (11)).
* `Papers.arxiv_2012_15721.encoderRate`,
  `Papers.arxiv_2012_15721.encoderRate_mul_shardSize`:
  dataset encoder rate $\tau = n / m$ (Definition 2, Eq. (12)) and equal-shard-size reduction
  $\tau = s / r$.
* `Papers.arxiv_2012_15721.linearEncodeX`, `Papers.arxiv_2012_15721.linearEncodeY`,
  `Papers.arxiv_2012_15721.linearEncodeX_one`, `Papers.arxiv_2012_15721.linearEncodeY_one`,
  `Papers.arxiv_2012_15721.codedWeakWeights`,
  `Papers.arxiv_2012_15721.codedLearnAggWeights`,
  `Papers.arxiv_2012_15721.codedLearnAggWeights_one_eq_ridgeEstimate`:
  linear shard encoding (Algorithm 2 `LinearEnc`) and coded ensemble learning (Algorithm 1
  `Learn`, including the $s = 1, G = [1]$ branch).
* `Papers.arxiv_2012_15721.HasNoZeroRows`, `Papers.arxiv_2012_15721.HasFullColumnRank`,
  `Papers.arxiv_2012_15721.IsValidGeneratorMatrix`,
  `Papers.arxiv_2012_15721.le_of_hasFullColumnRank`,
  `Papers.arxiv_2012_15721.col_injective_of_hasFullColumnRank`,
  `Papers.arxiv_2012_15721.rowSupport`, `Papers.arxiv_2012_15721.matrixNnz`,
  `Papers.arxiv_2012_15721.matrixDensity`,
  `Papers.arxiv_2012_15721.one_div_le_matrixDensity_of_hasNoZeroRows`,
  `Papers.arxiv_2012_15721.matrixDensity_eq_one_div_iff_rowSupport_card_eq_one`,
  `Papers.arxiv_2012_15721.assignmentGeneratorMatrix`,
  `Papers.arxiv_2012_15721.exists_validGeneratorMatrix_min_density`:
  generator matrix validity conditions, tallness $r \le s$ and column distinctness from full
  column rank, minimum density bound $\rho \ge 1/r$, exact equality characterization, and explicit
  binary construction achieving $\rho = 1/r$ for all $0 < r \le s$.

## Source correspondence

* `Unlearning.tex`, Section 2.2.1 (lines 479–559): ensemble aggregation Eq. (9), weak-learner
  weight matrix Eq. (10), linear prediction bypass Eq. (11), Definition 2 (`encoder`, Eq. (12)),
  Algorithm 1 (`Learn`), Algorithm 2 (`LinearEnc`), and generator matrix conditions (line 558).
* `Unlearning.tex`, Section 2.2.2 (line 609): minimum generator matrix density $\rho = 1/r$
  characterization.
-/

public section

namespace Papers.arxiv_2012_15721

open Matrix BigOperators ProbabilityTheory

/-! ### 1. Ensemble Aggregation and Inference-Time Linearity Bypass (Eqs. (9)–(11)) -/

/-- General ensemble prediction $f^*(x) = a(f_1^*(x), \dots, f_r^*(x))$ obtained by applying an
aggregation function $a : \mathbb{R}^r \to \mathbb{R}$ to the weak-learner predictions (Eq. (9)).
-/
def ensemblePredict {X : Type*} {r : ℕ}
    (a : (Fin r → ℝ) → ℝ) (fWeak : Fin r → X → ℝ) (x : X) : ℝ :=
  a (fun j ↦ fWeak j x)

theorem ensemblePredict_def {X : Type*} {r : ℕ}
    (a : (Fin r → ℝ) → ℝ) (fWeak : Fin r → X → ℝ) :
    ensemblePredict a fWeak = fun x ↦ a (fun j ↦ fWeak j x) := by
  rfl

@[simp, grind =]
theorem ensemblePredict_apply {X : Type*} {r : ℕ}
    (a : (Fin r → ℝ) → ℝ) (fWeak : Fin r → X → ℝ) (x : X) :
    ensemblePredict a fWeak x = a (fun j ↦ fWeak j x) := by
  rfl

/-- Master-node aggregate weight vector $w_{\mathrm{agg}}^* = \frac{1}{r} \sum_{j=1}^r w_j^*$
(Algorithm 1 line 16). -/
noncomputable def aggregateWeights {κ : Type*} {r : ℕ} (W : Fin r → κ → ℝ) : κ → ℝ :=
  fun k ↦ (1 / (r : ℝ)) * ∑ j : Fin r, W j k

theorem aggregateWeights_def {κ : Type*} {r : ℕ} (W : Fin r → κ → ℝ) :
    aggregateWeights W = fun k ↦ (1 / (r : ℝ)) * ∑ j : Fin r, W j k := by
  rfl

@[simp, grind =]
theorem aggregateWeights_apply {κ : Type*} {r : ℕ} (W : Fin r → κ → ℝ) (k : κ) :
    aggregateWeights W k = (1 / (r : ℝ)) * ∑ j : Fin r, W j k := by
  rfl

/-- Linear predictor $x \mapsto x^\top w$ (Eq. (11)). -/
def linearPredict {κ : Type*} [Fintype κ] (w : κ → ℝ) (x : κ → ℝ) : ℝ :=
  x ⬝ᵥ w

theorem linearPredict_def {κ : Type*} [Fintype κ] (w : κ → ℝ) :
    linearPredict w = fun x ↦ x ⬝ᵥ w := by
  rfl

@[simp, grind =]
theorem linearPredict_apply {κ : Type*} [Fintype κ] (w : κ → ℝ) (x : κ → ℝ) :
    linearPredict w x = x ⬝ᵥ w := by
  rfl

/-- Inference-time linearity bypass (Eq. (11)): evaluating `linearPredict` at the pre-averaged
weights `aggregateWeights W` equals the average of the individual weak-learner linear predictions.
-/
theorem linearPredict_aggregateWeights_eq_avg {κ : Type*} [Fintype κ] {r : ℕ}
    (W : Fin r → κ → ℝ) (x : κ → ℝ) :
    linearPredict (aggregateWeights W) x =
      (1 / (r : ℝ)) * ∑ j : Fin r, linearPredict (W j) x := by
  simp only [linearPredict_apply, dotProduct, aggregateWeights_apply]
  calc
    (∑ k : κ, x k * ((1 / (r : ℝ)) * ∑ j : Fin r, W j k))
      = (1 / (r : ℝ)) * ∑ k : κ, ∑ j : Fin r, x k * W j k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_assoc, mul_comm (x k) (1 / (r : ℝ)), mul_assoc, Finset.mul_sum]
    _ = (1 / (r : ℝ)) * ∑ j : Fin r, ∑ k : κ, x k * W j k := by
        rw [Finset.sum_comm]

/-! ### 2. Encoder Rate (Definition 2) and Linear Shard Encoding (Algorithms 1 & 2) -/

/-- Dataset encoder rate $\tau = n / m$ transforming an $n$-sample dataset into an $m$-sample
coded dataset with the same feature dimension (Definition 2, Eq. (12)). -/
noncomputable def encoderRate (n m : ℕ) : ℝ :=
  (n : ℝ) / (m : ℝ)

theorem encoderRate_def (n m : ℕ) :
    encoderRate n m = (n : ℝ) / (m : ℝ) := by
  rfl

@[simp, grind =]
theorem encoderRate_apply (n m : ℕ) :
    encoderRate n m = (n : ℝ) / (m : ℝ) := by
  rfl

/-- When $s$ uncoded shards and $r > 0$ coded shards all have equal shard size $\overline{n} > 0$,
the encoder rate $\tau = (s \overline{n}) / (r \overline{n})$ reduces to $s / r$. -/
theorem encoderRate_mul_shardSize {s r nBar : ℕ} (hr : 0 < r) (hnBar : 0 < nBar) :
    encoderRate (s * nBar) (r * nBar) = (s : ℝ) / (r : ℝ) := by
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hr)
  have hn' : (nBar : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hnBar)
  rw [encoderRate_apply, Nat.cast_mul, Nat.cast_mul, div_eq_div_iff (mul_ne_zero hr' hn') hr']
  ring

/-- Linear shard encoding of feature submatrices: $\overline{X}_j = \sum_{i=1}^s G_{i,j} X_i$
(Algorithm 2 line 12). -/
def linearEncodeX {s r : ℕ} {ι κ : Type*}
    (G : Matrix (Fin s) (Fin r) ℝ) (X : Fin s → Matrix ι κ ℝ) (j : Fin r) : Matrix ι κ ℝ :=
  ∑ i : Fin s, G i j • X i

theorem linearEncodeX_def {s r : ℕ} {ι κ : Type*}
    (G : Matrix (Fin s) (Fin r) ℝ) (X : Fin s → Matrix ι κ ℝ) (j : Fin r) :
    linearEncodeX G X j = ∑ i : Fin s, G i j • X i := by
  rfl

@[simp, grind =]
theorem linearEncodeX_apply {s r : ℕ} {ι κ : Type*}
    (G : Matrix (Fin s) (Fin r) ℝ) (X : Fin s → Matrix ι κ ℝ)
    (j : Fin r) (m : ι) (k : κ) :
    linearEncodeX G X j m k = ∑ i : Fin s, G i j * X i m k := by
  simp [linearEncodeX, Matrix.sum_apply]

/-- Linear shard encoding of response subvectors: $\overline{y}_j = \sum_{i=1}^s G_{i,j} y_i$
(Algorithm 2 line 12). -/
def linearEncodeY {s r : ℕ} {ι : Type*}
    (G : Matrix (Fin s) (Fin r) ℝ) (y : Fin s → ι → ℝ) (j : Fin r) : ι → ℝ :=
  ∑ i : Fin s, G i j • y i

theorem linearEncodeY_def {s r : ℕ} {ι : Type*}
    (G : Matrix (Fin s) (Fin r) ℝ) (y : Fin s → ι → ℝ) (j : Fin r) :
    linearEncodeY G y j = ∑ i : Fin s, G i j • y i := by
  rfl

@[simp, grind =]
theorem linearEncodeY_apply {s r : ℕ} {ι : Type*}
    (G : Matrix (Fin s) (Fin r) ℝ) (y : Fin s → ι → ℝ)
    (j : Fin r) (m : ι) :
    linearEncodeY G y j m = ∑ i : Fin s, G i j * y i m := by
  simp [linearEncodeY]

/-- Encoding feature shards with the identity generator matrix $G = I_s$ recovers the uncoded
feature shards (matching both the $s = 1, G = [1]$ branch of Algorithm 1 and the uncoded
$s = r, G = I_s$ baseline). -/
@[simp]
theorem linearEncodeX_one {s : ℕ} {ι κ : Type*}
    (X : Fin s → Matrix ι κ ℝ) (j : Fin s) :
    linearEncodeX (1 : Matrix (Fin s) (Fin s) ℝ) X j = X j := by
  ext m k
  simp [Matrix.one_apply]

/-- Encoding response shards with the identity generator matrix $G = I_s$ recovers the uncoded
response shards. -/
@[simp]
theorem linearEncodeY_one {s : ℕ} {ι : Type*}
    (y : Fin s → ι → ℝ) (j : Fin s) :
    linearEncodeY (1 : Matrix (Fin s) (Fin s) ℝ) y j = y j := by
  ext m
  simp [Matrix.one_apply]

/-- Weak-learner optimal regression weight vector $w_j^*$ trained on the $j$-th coded shard
$[\overline{X}_j, \overline{y}_j]$ using `ProbabilityTheory.ridgeEstimate` (Algorithm 1 line 12).
-/
noncomputable def codedWeakWeights {s r : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (G : Matrix (Fin s) (Fin r) ℝ) (X : Fin s → Matrix ι κ ℝ)
    (y : Fin s → ι → ℝ) (α : ℝ) (j : Fin r) : κ → ℝ :=
  ridgeEstimate (linearEncodeX G X j) (linearEncodeY G y j) α

theorem codedWeakWeights_def {s r : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (G : Matrix (Fin s) (Fin r) ℝ) (X : Fin s → Matrix ι κ ℝ)
    (y : Fin s → ι → ℝ) (α : ℝ) (j : Fin r) :
    codedWeakWeights G X y α j =
      ridgeEstimate (linearEncodeX G X j) (linearEncodeY G y j) α := by
  rfl

/-- Master-node aggregate weight vector $w_{\mathrm{agg}}^*$ produced by Algorithm 1 across all
$r$ coded weak learners. -/
noncomputable def codedLearnAggWeights {s r : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (G : Matrix (Fin s) (Fin r) ℝ) (X : Fin s → Matrix ι κ ℝ)
    (y : Fin s → ι → ℝ) (α : ℝ) : κ → ℝ :=
  aggregateWeights (codedWeakWeights G X y α)

theorem codedLearnAggWeights_def {s r : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (G : Matrix (Fin s) (Fin r) ℝ) (X : Fin s → Matrix ι κ ℝ)
    (y : Fin s → ι → ℝ) (α : ℝ) :
    codedLearnAggWeights G X y α = aggregateWeights (codedWeakWeights G X y α) := by
  rfl

/-- In the $s = 1, G = [1]$ branch of Algorithm 1 (`Learn`, lines 6–9), coded learning reduces
identically to training a single ridge/OLS learner on the entire uncoded dataset. -/
theorem codedLearnAggWeights_one_eq_ridgeEstimate {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (α : ℝ) :
    codedLearnAggWeights (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ X) (fun _ ↦ y) α =
      ridgeEstimate X y α := by
  ext k
  simp [codedLearnAggWeights_def, aggregateWeights_apply, codedWeakWeights_def]

/-! ### 3. Generator Matrix Validity and Minimum Density $\rho = 1/r$ Theory -/

/-- Condition that every row of the generator matrix $G \in \mathbb{R}^{s \times r}$ has at least
one nonzero entry, ensuring that every uncoded shard is used in training (Algorithm 2). -/
def HasNoZeroRows {s r : ℕ} (G : Matrix (Fin s) (Fin r) ℝ) : Prop :=
  ∀ i : Fin s, ∃ j : Fin r, G i j ≠ 0

/-- Condition that the generator matrix $G \in \mathbb{R}^{s \times r}$ has full column rank
(injective `G.mulVec`), ensuring that all $r$ coded shards are linearly independent (Algorithm 2).
-/
def HasFullColumnRank {s r : ℕ} (G : Matrix (Fin s) (Fin r) ℝ) : Prop :=
  Function.Injective G.mulVec

/-- A generator matrix $G \in \mathbb{R}^{s \times r}$ is valid for `LinearEnc` if it has no
all-zero rows and full column rank. -/
def IsValidGeneratorMatrix {s r : ℕ} (G : Matrix (Fin s) (Fin r) ℝ) : Prop :=
  HasNoZeroRows G ∧ HasFullColumnRank G

/-- Any full-column-rank generator matrix $G \in \mathbb{R}^{s \times r}$ is necessarily tall
($r \le s$). -/
theorem le_of_hasFullColumnRank {s r : ℕ} {G : Matrix (Fin s) (Fin r) ℝ}
    (hG : HasFullColumnRank G) : r ≤ s := by
  have hfin : Module.finrank ℝ (Fin r → ℝ) ≤ Module.finrank ℝ (Fin s → ℝ) :=
    LinearMap.finrank_le_finrank_of_injective (f := Matrix.mulVecLin G) hG
  simpa using hfin

/-- Distinct columns of a full-column-rank generator matrix $G \in \mathbb{R}^{s \times r}$ are
distinct (in fact nonzero and linearly independent), so no two weak learners share the same
encoding weights. -/
theorem col_injective_of_hasFullColumnRank {s r : ℕ} {G : Matrix (Fin s) (Fin r) ℝ}
    (hG : HasFullColumnRank G) :
    Function.Injective (fun j : Fin r ↦ fun i : Fin s ↦ G i j) := by
  intro j₁ j₂ hcol
  have hvec : G *ᵥ Pi.single j₁ (1 : ℝ) = G *ᵥ Pi.single j₂ (1 : ℝ) := by
    ext i
    simp [mulVec, dotProduct, Pi.single_apply, congr_fun hcol i]
  have hsingle : (Pi.single j₁ (1 : ℝ) : Fin r → ℝ) = Pi.single j₂ (1 : ℝ) := hG hvec
  by_contra hne
  have h1 := congr_fun hsingle j₁
  simp [hne] at h1

/-- The set of column indices $j \in \mathrm{Fin}(r)$ where row $i$ of $G$ is nonzero. -/
noncomputable def rowSupport {s r : ℕ} (G : Matrix (Fin s) (Fin r) ℝ) (i : Fin s) :
    Finset (Fin r) := by
  classical
  exact Finset.univ.filter fun j ↦ G i j ≠ 0

@[simp, grind =]
theorem mem_rowSupport_iff {s r : ℕ} (G : Matrix (Fin s) (Fin r) ℝ) (i : Fin s) (j : Fin r) :
    j ∈ rowSupport G i ↔ G i j ≠ 0 := by
  classical
  simp [rowSupport]

/-- `G` has no all-zero rows if and only if every row support `rowSupport G i` is nonempty. -/
theorem hasNoZeroRows_iff_rowSupport_nonempty {s r : ℕ} (G : Matrix (Fin s) (Fin r) ℝ) :
    HasNoZeroRows G ↔ ∀ i : Fin s, (rowSupport G i).Nonempty := by
  unfold HasNoZeroRows
  refine forall_congr' fun i ↦ ?_
  simp [Finset.Nonempty]

/-- Total number of nonzero entries of $G \in \mathbb{R}^{s \times r}$. -/
noncomputable def matrixNnz {s r : ℕ} (G : Matrix (Fin s) (Fin r) ℝ) : ℕ :=
  ∑ i : Fin s, (rowSupport G i).card

theorem matrixNnz_def {s r : ℕ} (G : Matrix (Fin s) (Fin r) ℝ) :
    matrixNnz G = ∑ i : Fin s, (rowSupport G i).card := by
  rfl

/-- Matrix density $\rho = \mathrm{nnz}(G) / (s r)$ of a generator matrix
$G \in \mathbb{R}^{s \times r}$. -/
noncomputable def matrixDensity {s r : ℕ} (G : Matrix (Fin s) (Fin r) ℝ) : ℝ :=
  (matrixNnz G : ℝ) / ((s : ℝ) * (r : ℝ))

theorem matrixDensity_def {s r : ℕ} (G : Matrix (Fin s) (Fin r) ℝ) :
    matrixDensity G = (matrixNnz G : ℝ) / ((s : ℝ) * (r : ℝ)) := by
  rfl

/-- Any generator matrix $G \in \mathbb{R}^{s \times r}$ with no all-zero rows has at least $s$
nonzero entries. -/
theorem card_le_matrixNnz_of_hasNoZeroRows {s r : ℕ} {G : Matrix (Fin s) (Fin r) ℝ}
    (hG : HasNoZeroRows G) :
    s ≤ matrixNnz G := by
  rw [matrixNnz_def]
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin s)), 1 ≤ (rowSupport G i).card := by
    intro i _
    exact Finset.card_pos.mpr ((hasNoZeroRows_iff_rowSupport_nonempty G).mp hG i)
  calc
    s = ∑ _i : Fin s, 1 := by simp
    _ ≤ ∑ i : Fin s, (rowSupport G i).card := Finset.sum_le_sum h1

/-- Minimum density bound (Section 2.2.2, line 609): any generator matrix
$G \in \mathbb{R}^{s \times r}$ ($s, r > 0$) with no all-zero rows has density $\rho \ge 1 / r$. -/
theorem one_div_le_matrixDensity_of_hasNoZeroRows {s r : ℕ} {G : Matrix (Fin s) (Fin r) ℝ}
    (hs : 0 < s) (hr : 0 < r) (hG : HasNoZeroRows G) :
    1 / (r : ℝ) ≤ matrixDensity G := by
  have hs_pos : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hr_pos : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hle : (s : ℝ) ≤ (matrixNnz G : ℝ) :=
    Nat.cast_le.mpr (card_le_matrixNnz_of_hasNoZeroRows hG)
  rw [matrixDensity_def]
  calc
    1 / (r : ℝ) = (s : ℝ) / ((s : ℝ) * (r : ℝ)) := by
      rw [div_mul_eq_div_div, div_self (ne_of_gt hs_pos)]
    _ ≤ (matrixNnz G : ℝ) / ((s : ℝ) * (r : ℝ)) :=
      div_le_div_of_nonneg_right hle (le_of_lt (mul_pos hs_pos hr_pos))

/-- A generator matrix $G \in \mathbb{R}^{s \times r}$ ($s, r > 0$) with no all-zero rows achieves
the minimum density $\rho = 1 / r$ if and only if every row of $G$ has exactly one nonzero entry
(so each uncoded shard appears in exactly one coded shard). -/
theorem matrixDensity_eq_one_div_iff_rowSupport_card_eq_one {s r : ℕ}
    {G : Matrix (Fin s) (Fin r) ℝ} (hs : 0 < s) (hr : 0 < r) (hG : HasNoZeroRows G) :
    matrixDensity G = 1 / (r : ℝ) ↔ ∀ i : Fin s, (rowSupport G i).card = 1 := by
  have hs_pos : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hr_pos : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin s)), 1 ≤ (rowSupport G i).card := by
    intro i _
    exact Finset.card_pos.mpr ((hasNoZeroRows_iff_rowSupport_nonempty G).mp hG i)
  have h_one_div : 1 / (r : ℝ) = (s : ℝ) / ((s : ℝ) * (r : ℝ)) := by
    rw [div_mul_eq_div_div, div_self (ne_of_gt hs_pos)]
  rw [matrixDensity_def, h_one_div,
    div_left_inj₀ (ne_of_gt (mul_pos hs_pos hr_pos)), Nat.cast_inj, matrixNnz_def]
  calc
    (∑ i : Fin s, (rowSupport G i).card) = s
      ↔ (∑ i : Fin s, (rowSupport G i).card) = ∑ _i : Fin s, 1 := by simp
    _ ↔ ∀ i ∈ (Finset.univ : Finset (Fin s)), (rowSupport G i).card = 1 := by
      rw [eq_comm, Finset.sum_eq_sum_iff_of_le h1]
      exact forall_congr' fun i ↦ imp_congr_right fun _ ↦ eq_comm
    _ ↔ ∀ i : Fin s, (rowSupport G i).card = 1 := by simp

/-- Binary generator matrix associated with a shard assignment map
$\pi : \mathrm{Fin}(s) \to \mathrm{Fin}(r)$, with entries $G_{i,j} = 1$ if $\pi(i) = j$ and $0$
otherwise. -/
def assignmentGeneratorMatrix {s r : ℕ} (π : Fin s → Fin r) : Matrix (Fin s) (Fin r) ℝ :=
  Matrix.of fun i j ↦ if π i = j then 1 else 0

@[simp, grind =]
theorem assignmentGeneratorMatrix_apply {s r : ℕ} (π : Fin s → Fin r)
    (i : Fin s) (j : Fin r) :
    assignmentGeneratorMatrix π i j = if π i = j then 1 else 0 := by
  rfl

/-- Row $i$ of `assignmentGeneratorMatrix π` has support `{π i}`. -/
@[simp]
theorem rowSupport_assignmentGeneratorMatrix {s r : ℕ} (π : Fin s → Fin r) (i : Fin s) :
    rowSupport (assignmentGeneratorMatrix π) i = {π i} := by
  ext j
  simp [eq_comm]

/-- For every shard assignment $\pi : \mathrm{Fin}(s) \to \mathrm{Fin}(r)$,
`assignmentGeneratorMatrix π` has no all-zero rows. -/
theorem hasNoZeroRows_assignmentGeneratorMatrix {s r : ℕ} (π : Fin s → Fin r) :
    HasNoZeroRows (assignmentGeneratorMatrix π) := by
  intro i
  exact ⟨π i, by simp⟩

/-- When the shard assignment $\pi : \mathrm{Fin}(s) \to \mathrm{Fin}(r)$ is surjective,
`assignmentGeneratorMatrix π` has full column rank. -/
theorem hasFullColumnRank_assignmentGeneratorMatrix_of_surjective {s r : ℕ}
    {π : Fin s → Fin r} (hπ : Function.Surjective π) :
    HasFullColumnRank (assignmentGeneratorMatrix π) := by
  intro u v huv
  ext j
  rcases hπ j with ⟨i, rfl⟩
  have hi := congr_fun huv i
  simpa [mulVec, dotProduct] using hi

/-- When the shard assignment $\pi : \mathrm{Fin}(s) \to \mathrm{Fin}(r)$ is surjective,
`assignmentGeneratorMatrix π` is a valid generator matrix. -/
theorem isValidGeneratorMatrix_assignmentGeneratorMatrix_of_surjective {s r : ℕ}
    {π : Fin s → Fin r} (hπ : Function.Surjective π) :
    IsValidGeneratorMatrix (assignmentGeneratorMatrix π) :=
  ⟨hasNoZeroRows_assignmentGeneratorMatrix π,
    hasFullColumnRank_assignmentGeneratorMatrix_of_surjective hπ⟩

/-- For any $s, r > 0$ and $\pi : \mathrm{Fin}(s) \to \mathrm{Fin}(r)$,
`assignmentGeneratorMatrix π` has density $\rho = 1 / r$. -/
theorem matrixDensity_assignmentGeneratorMatrix {s r : ℕ}
    (hs : 0 < s) (hr : 0 < r) (π : Fin s → Fin r) :
    matrixDensity (assignmentGeneratorMatrix π) = 1 / (r : ℝ) := by
  rw [matrixDensity_eq_one_div_iff_rowSupport_card_eq_one hs hr
    (hasNoZeroRows_assignmentGeneratorMatrix π)]
  intro i
  simp

/-- For every tall dimension pair $0 < r \le s$, there exists a binary valid generator matrix
$G \in \{0, 1\}^{s \times r}$ achieving the minimum possible density $\rho = 1 / r$ with exactly
one nonzero entry per row. -/
theorem exists_validGeneratorMatrix_min_density {s r : ℕ} (hr : 0 < r) (hrs : r ≤ s) :
    ∃ G : Matrix (Fin s) (Fin r) ℝ,
      IsValidGeneratorMatrix G ∧
      (∀ i j, G i j = 0 ∨ G i j = 1) ∧
      (∀ i, (rowSupport G i).card = 1) ∧
      matrixDensity G = 1 / (r : ℝ) := by
  have hs : 0 < s := Nat.lt_of_lt_of_le hr hrs
  let π : Fin s → Fin r := fun i ↦
    if h : i.val < r then ⟨i.val, h⟩ else ⟨0, hr⟩
  have hπ : Function.Surjective π := by
    intro j
    refine ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hrs⟩, ?_⟩
    simp [π, j.isLt]
  refine ⟨assignmentGeneratorMatrix π,
    isValidGeneratorMatrix_assignmentGeneratorMatrix_of_surjective hπ, ?_, ?_,
    matrixDensity_assignmentGeneratorMatrix hs hr π⟩
  · intro i j
    by_cases h : π i = j <;> simp [h]
  · intro i
    simp

end Papers.arxiv_2012_15721
