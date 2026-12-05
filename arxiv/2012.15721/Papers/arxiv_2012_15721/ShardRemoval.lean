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

public import Papers.arxiv_2012_15721.CodedLearning

/-!
# Sharded Sample Removal and Coded Shard Subtraction (Algorithm 3)

This module formalizes single-sample and batch sample removal on $s$-sharded uncoded datasets
together with the coded shard subtraction loop, sequential list-fold equivalence, and affected
coded-shard deduplication of Algorithm 3 (`Unlearn`, Section II-B.2, lines 1–18) of
`arXiv:2012.15721v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_15721.removeUncodedSampleX`,
  `Papers.arxiv_2012_15721.removeUncodedSampleY`,
  `Papers.arxiv_2012_15721.removeUncodedBatchX`,
  `Papers.arxiv_2012_15721.removeUncodedBatchY`:
  single-sample and batch removal on $s$-sharded uncoded datasets by row zeroing.
* `Papers.arxiv_2012_15721.unlearnCodedShardX`,
  `Papers.arxiv_2012_15721.unlearnCodedShardY`,
  `Papers.arxiv_2012_15721.affectedCodedShards`,
  `Papers.arxiv_2012_15721.unlearnBatchCodedX`,
  `Papers.arxiv_2012_15721.unlearnBatchCodedY`:
  Algorithm 3 single-sample and batch coded shard subtraction and deduplicated affected-shard set.
* `Papers.arxiv_2012_15721.unlearnListCodedX`,
  `Papers.arxiv_2012_15721.unlearnListCodedY`,
  `Papers.arxiv_2012_15721.unlearnListAffectedShards`,
  `Papers.arxiv_2012_15721.unlearnListAffectedShards_eq_affectedCodedShards`,
  `Papers.arxiv_2012_15721.unlearnListCodedX_eq_unlearnBatchCodedX`,
  `Papers.arxiv_2012_15721.unlearnListCodedY_eq_unlearnBatchCodedY`:
  equivalence between the sequential list loop of Algorithm 3 and batch set-based subtraction for
  duplicate-free request lists.

## Source correspondence

* `Unlearning.tex`, Section II-B.2 (`\label{protocolUnlearning}`,
  lines 560–595): Algorithm 3 (`Unlearn`), lines 1–18.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_15721

open Matrix BigOperators

/-! ### 1. Sharded Uncoded Dataset Sample and Batch Removal -/

/-- Uncoded feature-shard dataset after removing a single sample at shard index `u.1 : Fin s` and
within-shard row index `u.2 : ι` by zeroing out its row. -/
def removeUncodedSampleX {s : ℕ} {ι κ : Type*} [DecidableEq ι]
    (X : Fin s → Matrix ι κ ℝ) (u : Fin s × ι) : Fin s → Matrix ι κ ℝ :=
  fun i ↦ Matrix.of fun m k ↦ if i = u.1 ∧ m = u.2 then 0 else X i m k

theorem removeUncodedSampleX_def {s : ℕ} {ι κ : Type*} [DecidableEq ι]
    (X : Fin s → Matrix ι κ ℝ) (u : Fin s × ι) :
    removeUncodedSampleX X u =
      fun i ↦ Matrix.of fun m k ↦ if i = u.1 ∧ m = u.2 then 0 else X i m k := by rfl

@[simp, grind =]
theorem removeUncodedSampleX_apply {s : ℕ} {ι κ : Type*} [DecidableEq ι]
    (X : Fin s → Matrix ι κ ℝ) (u : Fin s × ι) (i : Fin s) (m : ι) (k : κ) :
    removeUncodedSampleX X u i m k = if i = u.1 ∧ m = u.2 then 0 else X i m k := by rfl

/-- Uncoded response-shard dataset after removing a single sample at `(u.1, u.2)`. -/
def removeUncodedSampleY {s : ℕ} {ι : Type*} [DecidableEq ι]
    (y : Fin s → ι → ℝ) (u : Fin s × ι) : Fin s → ι → ℝ :=
  fun i m ↦ if i = u.1 ∧ m = u.2 then 0 else y i m

theorem removeUncodedSampleY_def {s : ℕ} {ι : Type*} [DecidableEq ι]
    (y : Fin s → ι → ℝ) (u : Fin s × ι) :
    removeUncodedSampleY y u = fun i m ↦ if i = u.1 ∧ m = u.2 then 0 else y i m := by rfl

@[simp, grind =]
theorem removeUncodedSampleY_apply {s : ℕ} {ι : Type*} [DecidableEq ι]
    (y : Fin s → ι → ℝ) (u : Fin s × ι) (i : Fin s) (m : ι) :
    removeUncodedSampleY y u i m = if i = u.1 ∧ m = u.2 then 0 else y i m := by rfl

/-- Uncoded feature-shard dataset after removing a finite batch `U : Finset (Fin s × ι)`. -/
def removeUncodedBatchX {s : ℕ} {ι κ : Type*} [DecidableEq ι]
    (X : Fin s → Matrix ι κ ℝ) (U : Finset (Fin s × ι)) : Fin s → Matrix ι κ ℝ :=
  fun i ↦ Matrix.of fun m k ↦ if (i, m) ∈ U then 0 else X i m k

theorem removeUncodedBatchX_def {s : ℕ} {ι κ : Type*} [DecidableEq ι]
    (X : Fin s → Matrix ι κ ℝ) (U : Finset (Fin s × ι)) :
    removeUncodedBatchX X U =
      fun i ↦ Matrix.of fun m k ↦ if (i, m) ∈ U then 0 else X i m k := by rfl

@[simp, grind =]
theorem removeUncodedBatchX_apply {s : ℕ} {ι κ : Type*} [DecidableEq ι]
    (X : Fin s → Matrix ι κ ℝ) (U : Finset (Fin s × ι)) (i : Fin s) (m : ι) (k : κ) :
    removeUncodedBatchX X U i m k = if (i, m) ∈ U then 0 else X i m k := by rfl

/-- Uncoded response-shard dataset after removing a finite batch `U : Finset (Fin s × ι)`. -/
def removeUncodedBatchY {s : ℕ} {ι : Type*} [DecidableEq ι]
    (y : Fin s → ι → ℝ) (U : Finset (Fin s × ι)) : Fin s → ι → ℝ :=
  fun i m ↦ if (i, m) ∈ U then 0 else y i m

theorem removeUncodedBatchY_def {s : ℕ} {ι : Type*} [DecidableEq ι]
    (y : Fin s → ι → ℝ) (U : Finset (Fin s × ι)) :
    removeUncodedBatchY y U = fun i m ↦ if (i, m) ∈ U then 0 else y i m := by rfl

@[simp, grind =]
theorem removeUncodedBatchY_apply {s : ℕ} {ι : Type*} [DecidableEq ι]
    (y : Fin s → ι → ℝ) (U : Finset (Fin s × ι)) (i : Fin s) (m : ι) :
    removeUncodedBatchY y U i m = if (i, m) ∈ U then 0 else y i m := by rfl

@[simp]
theorem removeUncodedBatchX_empty {s : ℕ} {ι κ : Type*} [DecidableEq ι]
    (X : Fin s → Matrix ι κ ℝ) : removeUncodedBatchX X ∅ = X := by
  ext i m k; simp

@[simp]
theorem removeUncodedBatchY_empty {s : ℕ} {ι : Type*} [DecidableEq ι]
    (y : Fin s → ι → ℝ) : removeUncodedBatchY y ∅ = y := by
  ext i m; simp

@[simp]
theorem removeUncodedBatchX_singleton {s : ℕ} {ι κ : Type*} [DecidableEq ι]
    (X : Fin s → Matrix ι κ ℝ) (u : Fin s × ι) :
    removeUncodedBatchX X {u} = removeUncodedSampleX X u := by
  ext i m k; simp [Prod.ext_iff]

@[simp]
theorem removeUncodedBatchY_singleton {s : ℕ} {ι : Type*} [DecidableEq ι]
    (y : Fin s → ι → ℝ) (u : Fin s × ι) :
    removeUncodedBatchY y {u} = removeUncodedSampleY y u := by
  ext i m; simp [Prod.ext_iff]

@[simp]
theorem removeUncodedBatchX_insert {s : ℕ} {ι κ : Type*} [DecidableEq ι]
    (X : Fin s → Matrix ι κ ℝ) (u : Fin s × ι) (U : Finset (Fin s × ι)) :
    removeUncodedBatchX X (insert u U) =
      removeUncodedSampleX (removeUncodedBatchX X U) u := by
  ext i m k
  simp only [removeUncodedBatchX_apply, Finset.mem_insert, Prod.ext_iff,
    removeUncodedSampleX_apply]
  by_cases h1 : i = u.1 ∧ m = u.2 <;> simp [h1]

@[simp]
theorem removeUncodedBatchY_insert {s : ℕ} {ι : Type*} [DecidableEq ι]
    (y : Fin s → ι → ℝ) (u : Fin s × ι) (U : Finset (Fin s × ι)) :
    removeUncodedBatchY y (insert u U) =
      removeUncodedSampleY (removeUncodedBatchY y U) u := by
  ext i m
  simp only [removeUncodedBatchY_apply, Finset.mem_insert, Prod.ext_iff,
    removeUncodedSampleY_apply]
  by_cases h1 : i = u.1 ∧ m = u.2 <;> simp [h1]

/-! ### 2. Coded Shard Subtraction and Affected Shard Identification (Algorithm 3) -/

/-- Single-sample coded feature-shard update (Algorithm 3 lines 11–14, line 12): for each coded
shard $j' \in \mathrm{rowSupport}(G, u_1)$, subtract $G_{u_1, j'} x_u$ from row $u_2$ of
$\overline{X}_{j'}$. -/
noncomputable def unlearnCodedShardX {s r : ℕ} {ι κ : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (Xbar : Fin r → Matrix ι κ ℝ)
    (u : Fin s × ι) (x_u : κ → ℝ) (j : Fin r) : Matrix ι κ ℝ :=
  Matrix.of fun m k ↦
    if j ∈ rowSupport G u.1 ∧ m = u.2 then Xbar j m k - G u.1 j * x_u k else Xbar j m k

theorem unlearnCodedShardX_def {s r : ℕ} {ι κ : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (Xbar : Fin r → Matrix ι κ ℝ)
    (u : Fin s × ι) (x_u : κ → ℝ) (j : Fin r) :
    unlearnCodedShardX G Xbar u x_u j =
      Matrix.of fun m k ↦
        if j ∈ rowSupport G u.1 ∧ m = u.2 then
          Xbar j m k - G u.1 j * x_u k
        else Xbar j m k := by rfl

@[simp, grind =]
theorem unlearnCodedShardX_apply {s r : ℕ} {ι κ : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (Xbar : Fin r → Matrix ι κ ℝ)
    (u : Fin s × ι) (x_u : κ → ℝ) (j : Fin r) (m : ι) (k : κ) :
    unlearnCodedShardX G Xbar u x_u j m k =
      if j ∈ rowSupport G u.1 ∧ m = u.2 then Xbar j m k - G u.1 j * x_u k else Xbar j m k := by rfl

/-- Single-sample coded response-shard update (Algorithm 3 lines 11–14, line 13): for each coded
shard $j' \in \mathrm{rowSupport}(G, u_1)$, subtract $G_{u_1, j'} y_u$ from entry $u_2$ of
$\overline{y}_{j'}$. -/
noncomputable def unlearnCodedShardY {s r : ℕ} {ι : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (ybar : Fin r → ι → ℝ)
    (u : Fin s × ι) (y_u : ℝ) (j : Fin r) : ι → ℝ :=
  fun m ↦
    if j ∈ rowSupport G u.1 ∧ m = u.2 then ybar j m - G u.1 j * y_u else ybar j m

theorem unlearnCodedShardY_def {s r : ℕ} {ι : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (ybar : Fin r → ι → ℝ)
    (u : Fin s × ι) (y_u : ℝ) (j : Fin r) :
    unlearnCodedShardY G ybar u y_u j =
      fun m ↦
        if j ∈ rowSupport G u.1 ∧ m = u.2 then ybar j m - G u.1 j * y_u else ybar j m := by rfl

@[simp, grind =]
theorem unlearnCodedShardY_apply {s r : ℕ} {ι : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (ybar : Fin r → ι → ℝ)
    (u : Fin s × ι) (y_u : ℝ) (j : Fin r) (m : ι) :
    unlearnCodedShardY G ybar u y_u j m =
      if j ∈ rowSupport G u.1 ∧ m = u.2 then ybar j m - G u.1 j * y_u else ybar j m := by rfl

theorem unlearnCodedShardX_apply_eq_ite {s r : ℕ} {ι κ : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (Xbar : Fin r → Matrix ι κ ℝ)
    (u : Fin s × ι) (x_u : κ → ℝ) (j : Fin r) (m : ι) (k : κ) :
    unlearnCodedShardX G Xbar u x_u j m k =
      if m = u.2 then Xbar j m k - G u.1 j * x_u k else Xbar j m k := by
  simp only [unlearnCodedShardX_apply, mem_rowSupport_iff]
  by_cases hm : m = u.2
  · by_cases hG : G u.1 j = 0 <;> simp [hm, hG]
  · simp [hm]

theorem unlearnCodedShardY_apply_eq_ite {s r : ℕ} {ι : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (ybar : Fin r → ι → ℝ)
    (u : Fin s × ι) (y_u : ℝ) (j : Fin r) (m : ι) :
    unlearnCodedShardY G ybar u y_u j m =
      if m = u.2 then ybar j m - G u.1 j * y_u else ybar j m := by
  simp only [unlearnCodedShardY_apply, mem_rowSupport_iff]
  by_cases hm : m = u.2
  · by_cases hG : G u.1 j = 0 <;> simp [hm, hG]
  · simp [hm]

theorem unlearnCodedShardX_eq_of_not_mem_rowSupport {s r : ℕ} {ι κ : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (Xbar : Fin r → Matrix ι κ ℝ)
    (u : Fin s × ι) (x_u : κ → ℝ) {j : Fin r} (hj : j ∉ rowSupport G u.1) :
    unlearnCodedShardX G Xbar u x_u j = Xbar j := by
  ext m k; simp [hj]

theorem unlearnCodedShardY_eq_of_not_mem_rowSupport {s r : ℕ} {ι : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (ybar : Fin r → ι → ℝ)
    (u : Fin s × ι) (y_u : ℝ) {j : Fin r} (hj : j ∉ rowSupport G u.1) :
    unlearnCodedShardY G ybar u y_u j = ybar j := by
  ext m; simp [hj]

theorem unlearnCodedShardX_comm {s r : ℕ} {ι κ : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (Xbar : Fin r → Matrix ι κ ℝ)
    (u₁ u₂ : Fin s × ι) (x₁ x₂ : κ → ℝ) :
    unlearnCodedShardX G (unlearnCodedShardX G Xbar u₁ x₁) u₂ x₂ =
      unlearnCodedShardX G (unlearnCodedShardX G Xbar u₂ x₂) u₁ x₁ := by
  ext j m k
  simp only [unlearnCodedShardX_apply_eq_ite]
  split_ifs <;> ring

theorem unlearnCodedShardY_comm {s r : ℕ} {ι : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (ybar : Fin r → ι → ℝ)
    (u₁ u₂ : Fin s × ι) (y₁ y₂ : ℝ) :
    unlearnCodedShardY G (unlearnCodedShardY G ybar u₁ y₁) u₂ y₂ =
      unlearnCodedShardY G (unlearnCodedShardY G ybar u₂ y₂) u₁ y₁ := by
  ext j m
  simp only [unlearnCodedShardY_apply_eq_ite]
  split_ifs <;> ring

/-- The set $j_u = \mathrm{unique}(j)$ of deduplicated coded shard indices affected by an
unlearning batch `U : Finset (Fin s × ι)` (Algorithm 3 line 17). -/
noncomputable def affectedCodedShards {s r : ℕ} {ι : Type*}
    (G : Matrix (Fin s) (Fin r) ℝ) (U : Finset (Fin s × ι)) : Finset (Fin r) :=
  U.biUnion fun u ↦ rowSupport G u.1

theorem affectedCodedShards_def {s r : ℕ} {ι : Type*}
    (G : Matrix (Fin s) (Fin r) ℝ) (U : Finset (Fin s × ι)) :
    affectedCodedShards G U = U.biUnion fun u ↦ rowSupport G u.1 := by rfl

@[simp, grind =]
theorem mem_affectedCodedShards_iff {s r : ℕ} {ι : Type*}
    (G : Matrix (Fin s) (Fin r) ℝ) (U : Finset (Fin s × ι)) (j : Fin r) :
    j ∈ affectedCodedShards G U ↔ ∃ u ∈ U, G u.1 j ≠ 0 := by
  simp [affectedCodedShards]

@[simp]
theorem affectedCodedShards_empty {s r : ℕ} {ι : Type*}
    (G : Matrix (Fin s) (Fin r) ℝ) :
    affectedCodedShards G (∅ : Finset (Fin s × ι)) = ∅ := by
  simp [affectedCodedShards]

@[simp]
theorem affectedCodedShards_singleton {s r : ℕ} {ι : Type*}
    (G : Matrix (Fin s) (Fin r) ℝ) (u : Fin s × ι) :
    affectedCodedShards G {u} = rowSupport G u.1 := by
  simp [affectedCodedShards]

@[simp]
theorem affectedCodedShards_insert {s r : ℕ} {ι : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (u : Fin s × ι) (U : Finset (Fin s × ι)) :
    affectedCodedShards G (insert u U) = rowSupport G u.1 ∪ affectedCodedShards G U := by
  simp [affectedCodedShards]

/-- Batch coded feature-shard update: subtracts the contributions of all samples in `U` from
`Xbar`. -/
noncomputable def unlearnBatchCodedX {s r : ℕ} {ι κ : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (Xbar : Fin r → Matrix ι κ ℝ)
    (X : Fin s → Matrix ι κ ℝ) (U : Finset (Fin s × ι)) (j : Fin r) : Matrix ι κ ℝ :=
  Matrix.of fun m k ↦
    Xbar j m k -
      ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ (i, m) ∈ U ∧ j ∈ rowSupport G i),
        G i j * X i m k

theorem unlearnBatchCodedX_def {s r : ℕ} {ι κ : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (Xbar : Fin r → Matrix ι κ ℝ)
    (X : Fin s → Matrix ι κ ℝ) (U : Finset (Fin s × ι)) (j : Fin r) :
    unlearnBatchCodedX G Xbar X U j =
      Matrix.of fun m k ↦
        Xbar j m k -
          ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ (i, m) ∈ U ∧ j ∈ rowSupport G i),
            G i j * X i m k := by rfl

@[simp, grind =]
theorem unlearnBatchCodedX_apply {s r : ℕ} {ι κ : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (Xbar : Fin r → Matrix ι κ ℝ)
    (X : Fin s → Matrix ι κ ℝ) (U : Finset (Fin s × ι)) (j : Fin r) (m : ι) (k : κ) :
    unlearnBatchCodedX G Xbar X U j m k =
      Xbar j m k -
        ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ (i, m) ∈ U ∧ j ∈ rowSupport G i),
          G i j * X i m k := by rfl

/-- Batch coded response-shard update: subtracts the contributions of all samples in `U` from
`ybar`. -/
noncomputable def unlearnBatchCodedY {s r : ℕ} {ι : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (ybar : Fin r → ι → ℝ)
    (y : Fin s → ι → ℝ) (U : Finset (Fin s × ι)) (j : Fin r) : ι → ℝ :=
  fun m ↦
    ybar j m -
      ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ (i, m) ∈ U ∧ j ∈ rowSupport G i),
        G i j * y i m

theorem unlearnBatchCodedY_def {s r : ℕ} {ι : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (ybar : Fin r → ι → ℝ)
    (y : Fin s → ι → ℝ) (U : Finset (Fin s × ι)) (j : Fin r) :
    unlearnBatchCodedY G ybar y U j =
      fun m ↦
        ybar j m -
          ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ (i, m) ∈ U ∧ j ∈ rowSupport G i),
            G i j * y i m := by rfl

@[simp, grind =]
theorem unlearnBatchCodedY_apply {s r : ℕ} {ι : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (ybar : Fin r → ι → ℝ)
    (y : Fin s → ι → ℝ) (U : Finset (Fin s × ι)) (j : Fin r) (m : ι) :
    unlearnBatchCodedY G ybar y U j m =
      ybar j m -
        ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ (i, m) ∈ U ∧ j ∈ rowSupport G i),
          G i j * y i m := by rfl

theorem unlearnBatchCodedX_apply_eq_sub_filter_mem {s r : ℕ} {ι κ : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (Xbar : Fin r → Matrix ι κ ℝ)
    (X : Fin s → Matrix ι κ ℝ) (U : Finset (Fin s × ι)) (j : Fin r) (m : ι) (k : κ) :
    unlearnBatchCodedX G Xbar X U j m k =
      Xbar j m k -
        ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ (i, m) ∈ U), G i j * X i m k := by
  simp only [unlearnBatchCodedX_apply]
  congr 1
  rw [← Finset.filter_filter]
  refine Finset.sum_filter_of_ne fun i _ hne ↦ ?_
  rw [mem_rowSupport_iff]
  exact left_ne_zero_of_mul hne

theorem unlearnBatchCodedY_apply_eq_sub_filter_mem {s r : ℕ} {ι : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (ybar : Fin r → ι → ℝ)
    (y : Fin s → ι → ℝ) (U : Finset (Fin s × ι)) (j : Fin r) (m : ι) :
    unlearnBatchCodedY G ybar y U j m =
      ybar j m -
        ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ (i, m) ∈ U), G i j * y i m := by
  simp only [unlearnBatchCodedY_apply]
  congr 1
  rw [← Finset.filter_filter]
  refine Finset.sum_filter_of_ne fun i _ hne ↦ ?_
  rw [mem_rowSupport_iff]
  exact left_ne_zero_of_mul hne

@[simp]
theorem unlearnBatchCodedX_empty {s r : ℕ} {ι κ : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (Xbar : Fin r → Matrix ι κ ℝ)
    (X : Fin s → Matrix ι κ ℝ) : unlearnBatchCodedX G Xbar X ∅ = Xbar := by
  ext j m k; simp

@[simp]
theorem unlearnBatchCodedY_empty {s r : ℕ} {ι : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (ybar : Fin r → ι → ℝ)
    (y : Fin s → ι → ℝ) : unlearnBatchCodedY G ybar y ∅ = ybar := by
  ext j m; simp

@[simp]
theorem unlearnBatchCodedX_singleton {s r : ℕ} {ι κ : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (Xbar : Fin r → Matrix ι κ ℝ)
    (X : Fin s → Matrix ι κ ℝ) (u : Fin s × ι) :
    unlearnBatchCodedX G Xbar X {u} = unlearnCodedShardX G Xbar u (X u.1 u.2) := by
  ext j m k
  rw [unlearnBatchCodedX_apply_eq_sub_filter_mem, unlearnCodedShardX_apply_eq_ite]
  by_cases hm : m = u.2
  · subst hm
    have hfilter :
        Finset.univ.filter (fun i : Fin s ↦ (i, u.2) ∈ ({u} : Finset (Fin s × ι))) = {u.1} := by
      ext i; simp [Prod.ext_iff]
    rw [hfilter, Finset.sum_singleton]; simp
  · have hfilter :
        Finset.univ.filter (fun i : Fin s ↦ (i, m) ∈ ({u} : Finset (Fin s × ι))) = ∅ := by
      ext i; simp [Prod.ext_iff, hm]
    rw [hfilter, Finset.sum_empty, sub_zero]; simp [hm]

@[simp]
theorem unlearnBatchCodedY_singleton {s r : ℕ} {ι : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (ybar : Fin r → ι → ℝ)
    (y : Fin s → ι → ℝ) (u : Fin s × ι) :
    unlearnBatchCodedY G ybar y {u} = unlearnCodedShardY G ybar u (y u.1 u.2) := by
  ext j m
  rw [unlearnBatchCodedY_apply_eq_sub_filter_mem, unlearnCodedShardY_apply_eq_ite]
  by_cases hm : m = u.2
  · subst hm
    have hfilter :
        Finset.univ.filter (fun i : Fin s ↦ (i, u.2) ∈ ({u} : Finset (Fin s × ι))) = {u.1} := by
      ext i; simp [Prod.ext_iff]
    rw [hfilter, Finset.sum_singleton]; simp
  · have hfilter :
        Finset.univ.filter (fun i : Fin s ↦ (i, m) ∈ ({u} : Finset (Fin s × ι))) = ∅ := by
      ext i; simp [Prod.ext_iff, hm]
    rw [hfilter, Finset.sum_empty, sub_zero]; simp [hm]

theorem unlearnBatchCodedX_insert {s r : ℕ} {ι κ : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (Xbar : Fin r → Matrix ι κ ℝ)
    (X : Fin s → Matrix ι κ ℝ) {u : Fin s × ι} {U : Finset (Fin s × ι)} (hu : u ∉ U) :
    unlearnBatchCodedX G Xbar X (insert u U) =
      unlearnCodedShardX G (unlearnBatchCodedX G Xbar X U) u (X u.1 u.2) := by
  ext j m k
  rw [unlearnBatchCodedX_apply_eq_sub_filter_mem, unlearnCodedShardX_apply_eq_ite,
    unlearnBatchCodedX_apply_eq_sub_filter_mem]
  by_cases hm : m = u.2
  · subst hm
    have hnotmem : u.1 ∉ Finset.univ.filter (fun i : Fin s ↦ (i, u.2) ∈ U) := by simp [hu]
    have hfilter :
        Finset.univ.filter (fun i : Fin s ↦ (i, u.2) ∈ insert u U) =
          insert u.1 (Finset.univ.filter (fun i : Fin s ↦ (i, u.2) ∈ U)) := by
      ext i; simp [Prod.ext_iff]
    rw [hfilter, Finset.sum_insert hnotmem]; simp; ring
  · have hfilter :
        Finset.univ.filter (fun i : Fin s ↦ (i, m) ∈ insert u U) =
          Finset.univ.filter (fun i : Fin s ↦ (i, m) ∈ U) := by
      ext i; simp [Prod.ext_iff, hm]
    rw [hfilter]; simp [hm]

theorem unlearnBatchCodedY_insert {s r : ℕ} {ι : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (ybar : Fin r → ι → ℝ)
    (y : Fin s → ι → ℝ) {u : Fin s × ι} {U : Finset (Fin s × ι)} (hu : u ∉ U) :
    unlearnBatchCodedY G ybar y (insert u U) =
      unlearnCodedShardY G (unlearnBatchCodedY G ybar y U) u (y u.1 u.2) := by
  ext j m
  rw [unlearnBatchCodedY_apply_eq_sub_filter_mem, unlearnCodedShardY_apply_eq_ite,
    unlearnBatchCodedY_apply_eq_sub_filter_mem]
  by_cases hm : m = u.2
  · subst hm
    have hnotmem : u.1 ∉ Finset.univ.filter (fun i : Fin s ↦ (i, u.2) ∈ U) := by simp [hu]
    have hfilter :
        Finset.univ.filter (fun i : Fin s ↦ (i, u.2) ∈ insert u U) =
          insert u.1 (Finset.univ.filter (fun i : Fin s ↦ (i, u.2) ∈ U)) := by
      ext i; simp [Prod.ext_iff]
    rw [hfilter, Finset.sum_insert hnotmem]; simp; ring
  · have hfilter :
        Finset.univ.filter (fun i : Fin s ↦ (i, m) ∈ insert u U) =
          Finset.univ.filter (fun i : Fin s ↦ (i, m) ∈ U) := by
      ext i; simp [Prod.ext_iff, hm]
    rw [hfilter]; simp [hm]

/-! ### 3. Sequential Loop Equivalence for Algorithm 3 -/

/-- Sequential loop implementation of Algorithm 3 coded feature-shard subtraction. -/
noncomputable def unlearnListCodedX {s r : ℕ} {ι κ : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (Xbar : Fin r → Matrix ι κ ℝ)
    (X : Fin s → Matrix ι κ ℝ) (uList : List (Fin s × ι)) : Fin r → Matrix ι κ ℝ :=
  uList.foldl (fun Xtilde u ↦ unlearnCodedShardX G Xtilde u (X u.1 u.2)) Xbar

theorem unlearnListCodedX_def {s r : ℕ} {ι κ : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (Xbar : Fin r → Matrix ι κ ℝ)
    (X : Fin s → Matrix ι κ ℝ) (uList : List (Fin s × ι)) :
    unlearnListCodedX G Xbar X uList =
      uList.foldl (fun Xtilde u ↦ unlearnCodedShardX G Xtilde u (X u.1 u.2)) Xbar := by rfl

/-- Sequential loop implementation of Algorithm 3 coded response-shard subtraction. -/
noncomputable def unlearnListCodedY {s r : ℕ} {ι : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (ybar : Fin r → ι → ℝ)
    (y : Fin s → ι → ℝ) (uList : List (Fin s × ι)) : Fin r → ι → ℝ :=
  uList.foldl (fun ytilde u ↦ unlearnCodedShardY G ytilde u (y u.1 u.2)) ybar

theorem unlearnListCodedY_def {s r : ℕ} {ι : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (ybar : Fin r → ι → ℝ)
    (y : Fin s → ι → ℝ) (uList : List (Fin s × ι)) :
    unlearnListCodedY G ybar y uList =
      uList.foldl (fun ytilde u ↦ unlearnCodedShardY G ytilde u (y u.1 u.2)) ybar := by rfl

/-- Sequential list-accumulation and deduplication of affected coded shards matching Algorithm 3
lines 15–17 (`j.append(j')`, `j_u ← unique(j)`). -/
noncomputable def unlearnListAffectedShards {s r : ℕ} {ι : Type*}
    (G : Matrix (Fin s) (Fin r) ℝ) (uList : List (Fin s × ι)) : Finset (Fin r) :=
  (uList.flatMap fun u ↦ (rowSupport G u.1).toList).toFinset

theorem unlearnListAffectedShards_eq_affectedCodedShards {s r : ℕ} {ι : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (uList : List (Fin s × ι)) :
    unlearnListAffectedShards G uList = affectedCodedShards G uList.toFinset := by
  ext j
  simp [unlearnListAffectedShards, affectedCodedShards]

private theorem foldl_unlearnCodedShardX_comm {s r : ℕ} {ι κ : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (X : Fin s → Matrix ι κ ℝ)
    (uList : List (Fin s × ι)) (Xbar : Fin r → Matrix ι κ ℝ) (u₀ : Fin s × ι) :
    uList.foldl (fun Xtilde u ↦ unlearnCodedShardX G Xtilde u (X u.1 u.2))
        (unlearnCodedShardX G Xbar u₀ (X u₀.1 u₀.2)) =
      unlearnCodedShardX G
        (uList.foldl (fun Xtilde u ↦ unlearnCodedShardX G Xtilde u (X u.1 u.2)) Xbar)
        u₀ (X u₀.1 u₀.2) := by
  induction uList generalizing Xbar with
  | nil => rfl
  | cons u us ih =>
    simp only [List.foldl_cons]
    rw [unlearnCodedShardX_comm G Xbar u₀ u, ih]

private theorem foldl_unlearnCodedShardY_comm {s r : ℕ} {ι : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (y : Fin s → ι → ℝ)
    (uList : List (Fin s × ι)) (ybar : Fin r → ι → ℝ) (u₀ : Fin s × ι) :
    uList.foldl (fun ytilde u ↦ unlearnCodedShardY G ytilde u (y u.1 u.2))
        (unlearnCodedShardY G ybar u₀ (y u₀.1 u₀.2)) =
      unlearnCodedShardY G
        (uList.foldl (fun ytilde u ↦ unlearnCodedShardY G ytilde u (y u.1 u.2)) ybar)
        u₀ (y u₀.1 u₀.2) := by
  induction uList generalizing ybar with
  | nil => rfl
  | cons u us ih =>
    simp only [List.foldl_cons]
    rw [unlearnCodedShardY_comm G ybar u₀ u, ih]

theorem unlearnListCodedX_eq_unlearnBatchCodedX {s r : ℕ} {ι κ : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (Xbar : Fin r → Matrix ι κ ℝ)
    (X : Fin s → Matrix ι κ ℝ) {uList : List (Fin s × ι)} (hu : uList.Nodup) :
    unlearnListCodedX G Xbar X uList =
      unlearnBatchCodedX G Xbar X uList.toFinset := by
  induction uList with
  | nil => simp [unlearnListCodedX]
  | cons u us ih =>
    rw [List.nodup_cons] at hu
    have hnotmem : u ∉ us.toFinset := by simpa using hu.1
    rw [unlearnListCodedX_def, List.foldl_cons, foldl_unlearnCodedShardX_comm,
      ← unlearnListCodedX_def, ih hu.2, List.toFinset_cons,
      unlearnBatchCodedX_insert G Xbar X hnotmem]

theorem unlearnListCodedY_eq_unlearnBatchCodedY {s r : ℕ} {ι : Type*} [DecidableEq ι]
    (G : Matrix (Fin s) (Fin r) ℝ) (ybar : Fin r → ι → ℝ)
    (y : Fin s → ι → ℝ) {uList : List (Fin s × ι)} (hu : uList.Nodup) :
    unlearnListCodedY G ybar y uList =
      unlearnBatchCodedY G ybar y uList.toFinset := by
  induction uList with
  | nil => simp [unlearnListCodedY]
  | cons u us ih =>
    rw [List.nodup_cons] at hu
    have hnotmem : u ∉ us.toFinset := by simpa using hu.1
    rw [unlearnListCodedY_def, List.foldl_cons, foldl_unlearnCodedShardY_comm,
      ← unlearnListCodedY_def, ih hu.2, List.toFinset_cons,
      unlearnBatchCodedY_insert G ybar y hnotmem]

end Papers.arxiv_2012_15721
