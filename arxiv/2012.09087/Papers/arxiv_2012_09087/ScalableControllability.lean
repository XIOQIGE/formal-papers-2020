module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Jia, B. M. Shali, H. J. van Waarde, M.
   K. Camlibel, H. L. Trentelman, "Scalable controllability analysis of structured networks",
   arXiv:2012.09087 (v1), https://arxiv.org/abs/2012.09087v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_09087.EquivalenceReduction
public import Papers.arxiv_2012_09087.StructuredNetwork

/-!
# Scalable Network Controllability Reduction and Homogeneous Specialization

This module formalizes simultaneous multi-node replacement equivalence, scalable standard-node
network controllability reduction, universal dimension bounds, homogeneous-network specialization,
the computable single-graph scalable controllability test, and a $1$-node counterexample for
missing full row rank of $[\bar{\mathcal{A}}_k\;\mathcal{B}_k]$ in "Scalable controllability
analysis of structured networks" (J. Jia, B. M. Shali, H. J. van Waarde, M. K. Camlibel, and H. L.
Trentelman, `arXiv:2012.09087v1`), proved under standard Lean axioms.

## Main declarations

* `hasFullRowRank_sisoAugmentedMatrix_iff_of_simulatesLeftKernel_family`,
  `hasFullRowRank_sisoAugmentedMatrix_iff_of_same_condition_family`,
  `hasFullRowRank_sisoAugmentedMatrix_iff_standardNode_family`: simultaneous multi-node replacement.
* `reducedStandardNodes`, `reducedDiagStandardNodes`, `card_sigma_stdDim_le_two_mul`,
  `le_card_sigma_stdDim`: reduced standard-node families and bounds $N \le \sum_k \hat{n}_k \le 2N$.
* `isSisoNetworkControllable_iff_standardNode_family`,
  `isSisoNetworkControllable_iff_reducedStandardNodes`,
  `isSisoNetworkControllable_iff_exists_reducedStandardNodes`: scalable controllability criteria.
* `isSisoNetworkControllable_homogeneous_iff`,
  `isSisoNetworkControllable_homogeneous_iff_conditionOf`: homogeneous SISO network reduction.
* `fastConditionA`, `fastConditionDiagA`,
  `isSisoNetworkControllable_iff_fastClassify_standardNodes`,
  `isSisoNetworkControllable_iff_fastClassify_rowDerivedSet_all`: computable single-graph test.
* `exists_not_controllable_of_rankA_only_reduced_fullRowRank`: $1$-node counterexample for missing
  full row rank of $[\bar{\mathcal{A}}_k\;\mathcal{B}_k]$.

## Source correspondence

* Section V (`\eqref{eq:pattern2}`, `\eqref{eq:blkdiagpatterns_scalable_2}`, ,
  lines 902–912, 999–1016): `hasFullRowRank_sisoAugmentedMatrix_iff_of_simulatesLeftKernel_family`,
  `hasFullRowRank_sisoAugmentedMatrix_iff_of_same_condition_family`,
  `hasFullRowRank_sisoAugmentedMatrix_iff_standardNode_family`, `reducedStandardNodes`,
  `reducedDiagStandardNodes`, `isSisoNetworkControllable_iff_standardNode_family`,
  `isSisoNetworkControllable_iff_reducedStandardNodes`,
  `isSisoNetworkControllable_iff_reducedStandardNodes_of_controllable`,
  `isSisoNetworkControllable_iff_exists_reducedStandardNodes`, and
  `exists_not_controllable_of_rankA_only_reduced_fullRowRank`.
* Section V, Remark 19 (, lines 1018–1023): `card_sigma_stdDim_le_two_mul`,
  `le_card_sigma_stdDim`, `isSisoNetworkControllable_homogeneous_iff`,
  `isSisoNetworkControllable_homogeneous_iff_conditionOf`.
* Section VI (, , lines 1065–1120): `fastConditionA`,
  `fastConditionDiagA`, `fastConditionA_eq_conditionOf`, `fastConditionDiagA_eq_conditionOf`,
  `isSisoNetworkControllable_iff_hasFullRowRank_fastClassify`,
  `isSisoNetworkControllable_iff_fastClassify_standardNodes`,
  `isSisoNetworkControllable_iff_fastClassify_rowDerivedSet_all`,
  `exists_heterogeneous_six_state_scalable_reduction`.

## Formalization Notes

In `arXiv:2012.09087v1`, Section V (`line 912`) assumes only full row rank of
$[\mathcal{A}_k\;\mathcal{B}_k]$ ($k = 1, \ldots, N$), while Theorem 18 (, `lines
1000–1016`) reduces both
$[\mathcal{A} + \mathcal{B}\mathcal{W}\mathcal{C}\;\;\mathcal{B}\mathcal{H}]$ and
$[\bar{\mathcal{A}} + \mathcal{B}\mathcal{W}\mathcal{C}\;\;\mathcal{B}\mathcal{H}]$ to standard
nodes. Reducing $[\bar{\mathcal{A}} + \mathcal{B}\mathcal{W}\mathcal{C}\;\;\mathcal{B}\mathcal{H}]$
requires $[\bar{\mathcal{A}}_k\;\mathcal{B}_k]$ — not only $[\mathcal{A}_k\;\mathcal{B}_k]$ — to
have full row rank for every $k$ (i.e., individual node controllability from Corollary
`\ref{c:NesCon}`): `exists_not_controllable_of_rankA_only_reduced_fullRowRank` exhibits a $2$-state
single-$\ast$ SISO node satisfying full row rank of $[\mathcal{A}_1\;\mathcal{B}_1]$ and unique
conditions `.C2` and `.C3` on $(\mathcal{A}_1, \mathcal{B}_1, \mathcal{C}_1)$ and
$(\bar{\mathcal{A}}_1, \mathcal{B}_1, \mathcal{C}_1)$ whose reduced augmented matrices both have
full row rank in an uncontrollable $1$-node network because $[\bar{\mathcal{A}}_1\;\mathcal{B}_1]$
lacks full row rank. Requiring full row rank of both $[\mathcal{A}_k\;\mathcal{B}_k]$ and
$[\bar{\mathcal{A}}_k\;\mathcal{B}_k]$ (`isSisoNetworkControllable_iff_reducedStandardNodes`), or
packaging their existence on the right-hand side
(`isSisoNetworkControllable_iff_exists_reducedStandardNodes`), restores exact equivalence.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2012_09087

/-! ### 1. Simultaneous multi-node replacement equivalence -/

private def hybridDim {N : ℕ} (n₁ n₂ : Fin N → ℕ) (j : ℕ) (k : Fin N) : ℕ :=
  if k.1 < j then n₂ k else n₁ k

private lemma hybridDim_of_lt {N : ℕ} (n₁ n₂ : Fin N → ℕ) {j : ℕ} {k : Fin N} (hk : k.1 < j) :
    hybridDim n₁ n₂ j k = n₂ k := ite_eq_left hk

private lemma hybridDim_of_not_lt {N : ℕ} (n₁ n₂ : Fin N → ℕ) {j : ℕ} {k : Fin N}
    (hk : ¬ k.1 < j) : hybridDim n₁ n₂ j k = n₁ k := ite_eq_right hk

private def hybridNodes {N : ℕ} {n₁ n₂ : Fin N → ℕ} (nodes₁ : ∀ k : Fin N, SisoNode (n₁ k))
    (nodes₂ : ∀ k : Fin N, SisoNode (n₂ k)) (j : ℕ) (k : Fin N) : SisoNode (hybridDim n₁ n₂ j k) :=
  if hk : k.1 < j then (nodes₂ k).cast (hybridDim_of_lt n₁ n₂ hk).symm
  else (nodes₁ k).cast (hybridDim_of_not_lt n₁ n₂ hk).symm

private lemma hybridNodes_of_lt {N : ℕ} {n₁ n₂ : Fin N → ℕ}
    (nodes₁ : ∀ k : Fin N, SisoNode (n₁ k)) (nodes₂ : ∀ k : Fin N, SisoNode (n₂ k))
    {j : ℕ} {k : Fin N} (hk : k.1 < j) :
    hybridNodes nodes₁ nodes₂ j k = (nodes₂ k).cast (hybridDim_of_lt n₁ n₂ hk).symm :=
  dite_eq_left hk

private lemma hybridNodes_of_not_lt {N : ℕ} {n₁ n₂ : Fin N → ℕ}
    (nodes₁ : ∀ k : Fin N, SisoNode (n₁ k)) (nodes₂ : ∀ k : Fin N, SisoNode (n₂ k))
    {j : ℕ} {k : Fin N} (hk : ¬ k.1 < j) :
    hybridNodes nodes₁ nodes₂ j k = (nodes₁ k).cast (hybridDim_of_not_lt n₁ n₂ hk).symm :=
  dite_eq_right hk

private lemma isUnitStar_hybridNodes {N : ℕ} {n₁ n₂ : Fin N → ℕ}
    {nodes₁ : ∀ k : Fin N, SisoNode (n₁ k)} {nodes₂ : ∀ k : Fin N, SisoNode (n₂ k)}
    (hU₁ : ∀ k, (nodes₁ k).IsUnitStar) (hU₂ : ∀ k, (nodes₂ k).IsUnitStar) (j : ℕ) (k : Fin N) :
    (hybridNodes nodes₁ nodes₂ j k).IsUnitStar := by
  by_cases hk : k.1 < j
  · rw [hybridNodes_of_lt nodes₁ nodes₂ hk]; exact (isUnitStar_cast_iff _ _).mpr (hU₂ k)
  · rw [hybridNodes_of_not_lt nodes₁ nodes₂ hk]; exact (isUnitStar_cast_iff _ _).mpr (hU₁ k)

private lemma hasFullRowRank_hybridNodes_succ {N m : ℕ} {n₁ n₂ : Fin N → ℕ}
    {nodes₁ : ∀ k : Fin N, SisoNode (n₁ k)} {nodes₂ : ∀ k : Fin N, SisoNode (n₂ k)}
    (hU₁ : ∀ k, (nodes₁ k).IsUnitStar) (hU₂ : ∀ k, (nodes₂ k).IsUnitStar)
    (h12 : ∀ k, SimulatesLeftKernel (nodes₁ k) (nodes₂ k))
    (h21 : ∀ k, SimulatesLeftKernel (nodes₂ k) (nodes₁ k)) {j : ℕ} (hj : j < N)
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) :
    HasFullRowRank (sisoAugmentedMatrix (hybridNodes nodes₁ nodes₂ j) 𝓦 𝓗) ↔
      HasFullRowRank (sisoAugmentedMatrix (hybridNodes nodes₁ nodes₂ (j + 1)) 𝓦 𝓗) := by
  let k₀ : Fin N := ⟨j, hj⟩
  have hnot_succ : ∀ {k : Fin N}, k ≠ k₀ → ¬ k.1 < j → ¬ k.1 < j + 1 := fun hk hlt h ↦
    Fin.val_ne_of_ne hk (Nat.le_antisymm (Nat.lt_succ_iff.mp h) (Nat.not_lt.mp hlt))
  have hdim : ∀ k : Fin N,
      hybridDim n₁ n₂ (j + 1) k = replaceNodeDim (hybridDim n₁ n₂ j) k₀ (n₂ k₀) k := fun k ↦ by
    obtain rfl | hk := eq_or_ne k k₀
    · rw [replaceNodeDim_self]; exact hybridDim_of_lt n₁ n₂ (Nat.lt_succ_self j)
    · rw [replaceNodeDim_of_ne _ hk]; by_cases hlt : k.1 < j
      · rw [hybridDim_of_lt n₁ n₂ (Nat.lt_succ_of_lt hlt), hybridDim_of_lt n₁ n₂ hlt]
      · rw [hybridDim_of_not_lt n₁ n₂ (hnot_succ hk hlt), hybridDim_of_not_lt n₁ n₂ hlt]
  have hcongr := hasFullRowRank_sisoAugmentedMatrix_congr hdim
    (nodes₁ := hybridNodes nodes₁ nodes₂ (j + 1))
    (nodes₂ := replaceNode (hybridNodes nodes₁ nodes₂ j) k₀ (nodes₂ k₀)) (fun k ↦ by
      obtain rfl | hk := eq_or_ne k k₀
      · rw [replaceNode_self, hybridNodes_of_lt nodes₁ nodes₂ (Nat.lt_succ_self j)]; ext <;> simp
      · rw [replaceNode_of_ne _ k₀ _ hk]; by_cases hlt : k.1 < j
        · rw [hybridNodes_of_lt nodes₁ nodes₂ (Nat.lt_succ_of_lt hlt),
            hybridNodes_of_lt nodes₁ nodes₂ hlt]; ext <;> simp
        · rw [hybridNodes_of_not_lt nodes₁ nodes₂ (hnot_succ hk hlt),
            hybridNodes_of_not_lt nodes₁ nodes₂ hlt]; ext <;> simp) 𝓦 𝓗
  have hk₀_eq := hybridNodes_of_not_lt nodes₁ nodes₂ (k := k₀) (Nat.lt_irrefl j)
  have heqv := areNodeEquivalentIn_of_simulatesLeftKernel (isUnitStar_hybridNodes hU₁ hU₂ j) k₀
    (isUnitStar_hybridNodes hU₁ hU₂ j k₀) (hU₂ k₀)
    (by rw [hk₀_eq, simulatesLeftKernel_cast_left]; exact h12 k₀)
    (by rw [hk₀_eq, simulatesLeftKernel_cast_right]; exact h21 k₀) 𝓦 𝓗
  exact ((areNodeEquivalentIn_self_left_iff _ _ _ _ _).mp heqv).trans hcongr.symm

/-- Simultaneous multi-node replacement equivalence under mutual left-kernel simulation: if two
single-$\ast$ SISO node families `nodes₁` and `nodes₂` mutually simulate each other's left kernels
at every node index `k`, then their augmented network pattern matrices simultaneously have or lack
full row rank for every interconnection pair $(\mathcal{W}, \mathcal{H})$. -/
theorem hasFullRowRank_sisoAugmentedMatrix_iff_of_simulatesLeftKernel_family
    {N m : ℕ} {n₁ n₂ : Fin N → ℕ}
    {nodes₁ : ∀ k : Fin N, SisoNode (n₁ k)} {nodes₂ : ∀ k : Fin N, SisoNode (n₂ k)}
    (hU₁ : ∀ k, (nodes₁ k).IsUnitStar) (hU₂ : ∀ k, (nodes₂ k).IsUnitStar)
    (h12 : ∀ k, SimulatesLeftKernel (nodes₁ k) (nodes₂ k))
    (h21 : ∀ k, SimulatesLeftKernel (nodes₂ k) (nodes₁ k))
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) :
    HasFullRowRank (sisoAugmentedMatrix nodes₁ 𝓦 𝓗) ↔
      HasFullRowRank (sisoAugmentedMatrix nodes₂ 𝓦 𝓗) := by
  have hstep : ∀ j, j ≤ N → (HasFullRowRank (sisoAugmentedMatrix nodes₁ 𝓦 𝓗) ↔
      HasFullRowRank (sisoAugmentedMatrix (hybridNodes nodes₁ nodes₂ j) 𝓦 𝓗)) := by
    intro j; induction j with
    | zero =>
      exact fun _ ↦ (hasFullRowRank_sisoAugmentedMatrix_congr
        (fun k ↦ hybridDim_of_not_lt n₁ n₂ (Nat.not_lt_zero k.1))
        (fun k ↦ hybridNodes_of_not_lt nodes₁ nodes₂ (Nat.not_lt_zero k.1)) 𝓦 𝓗).symm
    | succ j ih =>
      exact fun hj ↦ (ih (Nat.le_of_succ_le hj)).trans
        (hasFullRowRank_hybridNodes_succ hU₁ hU₂ h12 h21 hj 𝓦 𝓗)
  exact (hstep N le_rfl).trans (hasFullRowRank_sisoAugmentedMatrix_congr
    (fun k ↦ hybridDim_of_lt n₁ n₂ k.2) (fun k ↦ hybridNodes_of_lt nodes₁ nodes₂ k.2) 𝓦 𝓗)

/-- Simultaneous multi-node replacement equivalence under matching node conditions: if two
single-$\ast$ SISO node families `nodes₁` and `nodes₂` have full row rank for
$[\mathcal{A}_k\;\mathcal{B}_k]$ and satisfy the same `NodeCondition` `c k` at every node `k`,
then their augmented network pattern matrices simultaneously have or lack full row rank. -/
theorem hasFullRowRank_sisoAugmentedMatrix_iff_of_same_condition_family
    {N m : ℕ} {n₁ n₂ : Fin N → ℕ}
    {nodes₁ : ∀ k : Fin N, SisoNode (n₁ k)} {nodes₂ : ∀ k : Fin N, SisoNode (n₂ k)}
    (hU₁ : ∀ k, (nodes₁ k).IsUnitStar) (hU₂ : ∀ k, (nodes₂ k).IsUnitStar)
    (hRank₁ : ∀ k, HasFullRowRank (Matrix.fromCols (nodes₁ k).A (nodes₁ k).B))
    (hRank₂ : ∀ k, HasFullRowRank (Matrix.fromCols (nodes₂ k).A (nodes₂ k).B))
    {c : Fin N → NodeCondition} (hc₁ : ∀ k, (nodes₁ k).SatisfiesCondition (hU₁ k) (c k))
    (hc₂ : ∀ k, (nodes₂ k).SatisfiesCondition (hU₂ k) (c k))
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) :
    HasFullRowRank (sisoAugmentedMatrix nodes₁ 𝓦 𝓗) ↔
      HasFullRowRank (sisoAugmentedMatrix nodes₂ 𝓦 𝓗) :=
  hasFullRowRank_sisoAugmentedMatrix_iff_of_simulatesLeftKernel_family hU₁ hU₂
    (fun k ↦ simulatesLeftKernel_of_same_condition (hU₁ k) (hU₂ k) (hRank₁ k) (hRank₂ k)
      (hc₁ k) (hc₂ k))
    (fun k ↦ simulatesLeftKernel_of_same_condition (hU₂ k) (hU₁ k) (hRank₂ k) (hRank₁ k)
      (hc₂ k) (hc₁ k)) 𝓦 𝓗

/-- Simultaneous reduction of $[\mathcal{A} + \mathcal{B}\mathcal{W}\mathcal{C}\;\;
\mathcal{B}\mathcal{H}]$ to `fun k ↦ standardNode (c k)` whenever every node satisfies
`IsUnitStar`, full row rank of $[\mathcal{A}_k\;\mathcal{B}_k]$, and condition `c k`. -/
theorem hasFullRowRank_sisoAugmentedMatrix_iff_standardNode_family
    {N m : ℕ} {n : Fin N → ℕ} {nodes : ∀ k : Fin N, SisoNode (n k)}
    (hUnit : ∀ k, (nodes k).IsUnitStar)
    (hRank : ∀ k, HasFullRowRank (Matrix.fromCols (nodes k).A (nodes k).B))
    {c : Fin N → NodeCondition} (hc : ∀ k, (nodes k).SatisfiesCondition (hUnit k) (c k))
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) :
    HasFullRowRank (sisoAugmentedMatrix nodes 𝓦 𝓗) ↔
      HasFullRowRank (sisoAugmentedMatrix (fun k ↦ standardNode (c k)) 𝓦 𝓗) :=
  hasFullRowRank_sisoAugmentedMatrix_iff_of_same_condition_family
    hUnit (fun k ↦ isUnitStar_standardNode (c k)) hRank (fun k ↦ hasFullRowRank_standardNode (c k))
    hc (fun k ↦ satisfiesCondition_standardNode (c k)) 𝓦 𝓗

/-! ### 2. Standard-node network reductions and universal dimension bounds -/

/-- The reduced standard SISO node family associated with `nodes`. -/
noncomputable def reducedStandardNodes {N : ℕ} {n : Fin N → ℕ}
    (nodes : ∀ k : Fin N, SisoNode (n k)) (hUnit : ∀ k, (nodes k).IsUnitStar)
    (hRank : ∀ k, HasFullRowRank (Matrix.fromCols (nodes k).A (nodes k).B)) (k : Fin N) :
    SisoNode ((nodes k).conditionOf (hUnit k) (hRank k)).stdDim :=
  standardNode ((nodes k).conditionOf (hUnit k) (hRank k))

/-- Definitional unfolding of `reducedStandardNodes`. -/
theorem reducedStandardNodes_def {N : ℕ} {n : Fin N → ℕ} (nodes : ∀ k : Fin N, SisoNode (n k))
    (hUnit : ∀ k, (nodes k).IsUnitStar)
    (hRank : ∀ k, HasFullRowRank (Matrix.fromCols (nodes k).A (nodes k).B)) :
    reducedStandardNodes nodes hUnit hRank =
      fun k ↦ standardNode ((nodes k).conditionOf (hUnit k) (hRank k)) := rfl

@[simp, grind =] lemma reducedStandardNodes_apply {N : ℕ} {n : Fin N → ℕ}
    (nodes : ∀ k : Fin N, SisoNode (n k)) (hUnit : ∀ k, (nodes k).IsUnitStar)
    (hRank : ∀ k, HasFullRowRank (Matrix.fromCols (nodes k).A (nodes k).B)) (k : Fin N) :
    reducedStandardNodes nodes hUnit hRank k =
      standardNode ((nodes k).conditionOf (hUnit k) (hRank k)) := rfl

/-- The reduced standard SISO node family associated with `(nodes k).diagModify`. -/
noncomputable def reducedDiagStandardNodes {N : ℕ} {n : Fin N → ℕ}
    (nodes : ∀ k : Fin N, SisoNode (n k)) (hUnit : ∀ k, (nodes k).IsUnitStar)
    (hRankDiag : ∀ k, HasFullRowRank (Matrix.fromCols (diagModify (nodes k).A) (nodes k).B))
    (k : Fin N) : SisoNode (((nodes k).diagModify).conditionOf
      (((nodes k).isUnitStar_diagModify_iff).mpr (hUnit k)) (hRankDiag k)).stdDim :=
  reducedStandardNodes (fun j ↦ (nodes j).diagModify)
    (fun j ↦ ((nodes j).isUnitStar_diagModify_iff).mpr (hUnit j)) hRankDiag k

/-- Definitional unfolding of `reducedDiagStandardNodes`. -/
theorem reducedDiagStandardNodes_def {N : ℕ} {n : Fin N → ℕ} (nodes : ∀ k : Fin N, SisoNode (n k))
    (hUnit : ∀ k, (nodes k).IsUnitStar)
    (hRankDiag : ∀ k, HasFullRowRank (Matrix.fromCols (diagModify (nodes k).A) (nodes k).B)) :
    reducedDiagStandardNodes nodes hUnit hRankDiag = reducedStandardNodes
      (fun j ↦ (nodes j).diagModify)
      (fun j ↦ ((nodes j).isUnitStar_diagModify_iff).mpr (hUnit j)) hRankDiag := rfl

@[simp, grind =] lemma reducedDiagStandardNodes_apply {N : ℕ} {n : Fin N → ℕ}
    (nodes : ∀ k : Fin N, SisoNode (n k)) (hUnit : ∀ k, (nodes k).IsUnitStar)
    (hRankDiag : ∀ k, HasFullRowRank (Matrix.fromCols (diagModify (nodes k).A) (nodes k).B))
    (k : Fin N) : reducedDiagStandardNodes nodes hUnit hRankDiag k =
      standardNode (((nodes k).diagModify).conditionOf
        (((nodes k).isUnitStar_diagModify_iff).mpr (hUnit k)) (hRankDiag k)) := rfl

private lemma cast_standardNode_congr {c₁ c₂ : NodeCondition} (h : c₁ = c₂) :
    standardNode c₁ = (standardNode c₂).cast (congrArg NodeCondition.stdDim h).symm := by
  cases h; simp

/-- Full row rank of `sisoAugmentedMatrix` on `reducedStandardNodes` agrees with any explicit
`NodeCondition` witness family `c` satisfied by `nodes`. -/
theorem hasFullRowRank_sisoAugmentedMatrix_reducedStandardNodes_iff
    {N m : ℕ} {n : Fin N → ℕ} {nodes : ∀ k : Fin N, SisoNode (n k)}
    (hUnit : ∀ k, (nodes k).IsUnitStar)
    (hRank : ∀ k, HasFullRowRank (Matrix.fromCols (nodes k).A (nodes k).B))
    {c : Fin N → NodeCondition} (hc : ∀ k, (nodes k).SatisfiesCondition (hUnit k) (c k))
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) :
    HasFullRowRank (sisoAugmentedMatrix (reducedStandardNodes nodes hUnit hRank) 𝓦 𝓗) ↔
      HasFullRowRank (sisoAugmentedMatrix (fun k ↦ standardNode (c k)) 𝓦 𝓗) := by
  have heq := fun k ↦ ((nodes k).conditionOf_eq_iff (hUnit k) (hRank k)).mpr (hc k)
  exact hasFullRowRank_sisoAugmentedMatrix_congr
    (fun k ↦ congrArg NodeCondition.stdDim (heq k)) (fun k ↦ cast_standardNode_congr (heq k)) 𝓦 𝓗

/-- Simultaneous reduction of `sisoAugmentedMatrix nodes 𝓦 𝓗` to `reducedStandardNodes`. -/
theorem hasFullRowRank_sisoAugmentedMatrix_iff_reducedStandardNodes
    {N m : ℕ} {n : Fin N → ℕ} {nodes : ∀ k : Fin N, SisoNode (n k)}
    (hUnit : ∀ k, (nodes k).IsUnitStar)
    (hRank : ∀ k, HasFullRowRank (Matrix.fromCols (nodes k).A (nodes k).B))
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) :
    HasFullRowRank (sisoAugmentedMatrix nodes 𝓦 𝓗) ↔
      HasFullRowRank (sisoAugmentedMatrix (reducedStandardNodes nodes hUnit hRank) 𝓦 𝓗) :=
  hasFullRowRank_sisoAugmentedMatrix_iff_standardNode_family hUnit hRank
    (fun k ↦ (nodes k).conditionOf_spec (hUnit k) (hRank k)) 𝓦 𝓗

/-- Scalable row-dimension upper bound: for any `c : Fin N → NodeCondition`, the total state-space
dimension $\sum_{k=1}^N \hat{n}_k$ of the standard-node network is at most $2N$. -/
theorem card_sigma_stdDim_le_two_mul {N : ℕ} (c : Fin N → NodeCondition) :
    Fintype.card (Σ k : Fin N, Fin (c k).stdDim) ≤ 2 * N := by
  rw [Fintype.card_sigma]
  calc ∑ k : Fin N, Fintype.card (Fin (c k).stdDim) = ∑ k : Fin N, (c k).stdDim := by simp
    _ ≤ ∑ _k : Fin N, 2 := Finset.sum_le_sum fun k _ ↦ (c k).stdDim_le_two
    _ = 2 * N := by simp [Nat.mul_comm]

/-- Lower bound on the standard-node network dimension: the total reduced state-space dimension is
at least `N`. -/
theorem le_card_sigma_stdDim {N : ℕ} (c : Fin N → NodeCondition) :
    N ≤ Fintype.card (Σ k : Fin N, Fin (c k).stdDim) := by
  rw [Fintype.card_sigma]
  calc N = ∑ _k : Fin N, 1 := by simp
    _ ≤ ∑ k : Fin N, (c k).stdDim := Finset.sum_le_sum fun k _ ↦ (c k).stdDim_pos
    _ = ∑ k : Fin N, Fintype.card (Fin (c k).stdDim) := by simp

/-! ### 3. Main scalable controllability theorems -/

/-- Scalable controllability criterion with explicit `NodeCondition` witnesses: for any
single-$\ast$ SISO structured network whose individual node systems $(\mathcal{A}_k, \mathcal{B}_k)$
are strongly structurally controllable, network controllability is equivalent to full row rank of
the two reduced standard-node augmented pattern matrices of row dimension at most $2N$. -/
theorem isSisoNetworkControllable_iff_standardNode_family {N m : ℕ} {n : Fin N → ℕ}
    {nodes : ∀ k : Fin N, SisoNode (n k)} (hUnit : ∀ k, (nodes k).IsUnitStar)
    (hCtrl : ∀ k, IsStronglyStructurallyControllable (nodes k).A (nodes k).B)
    {cA cBarA : Fin N → NodeCondition} (hcA : ∀ k, (nodes k).SatisfiesCondition (hUnit k) (cA k))
    (hcBarA : ∀ k, ((nodes k).diagModify).SatisfiesCondition
      (((nodes k).isUnitStar_diagModify_iff).mpr (hUnit k)) (cBarA k))
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) :
    IsSisoNetworkControllable nodes 𝓦 𝓗 ↔
      HasFullRowRank (sisoAugmentedMatrix (fun k ↦ standardNode (cA k)) 𝓦 𝓗) ∧
        HasFullRowRank (sisoAugmentedMatrix (fun k ↦ standardNode (cBarA k)) 𝓦 𝓗) := by
  rw [isSisoNetworkControllable_iff_hasFullRowRank hUnit,
    hasFullRowRank_sisoAugmentedMatrix_iff_standardNode_family hUnit
      (fun k ↦ ((isStronglyStructurallyControllable_iff_hasFullRowRank _ _).mp (hCtrl k)).1) hcA,
    hasFullRowRank_sisoAugmentedMatrix_iff_standardNode_family
      (fun k ↦ ((nodes k).isUnitStar_diagModify_iff).mpr (hUnit k))
      (fun k ↦ ((isStronglyStructurallyControllable_iff_hasFullRowRank _ _).mp (hCtrl k)).2)
      hcBarA]

/-- Scalable controllability criterion stated directly in terms of `reducedStandardNodes` and
`reducedDiagStandardNodes` under full row rank of $[\mathcal{A}_k\;\mathcal{B}_k]$ and
$[\bar{\mathcal{A}}_k\;\mathcal{B}_k]$. -/
theorem isSisoNetworkControllable_iff_reducedStandardNodes {N m : ℕ} {n : Fin N → ℕ}
    {nodes : ∀ k : Fin N, SisoNode (n k)} (hUnit : ∀ k, (nodes k).IsUnitStar)
    (hRankA : ∀ k, HasFullRowRank (Matrix.fromCols (nodes k).A (nodes k).B))
    (hRankDiagA : ∀ k, HasFullRowRank (Matrix.fromCols (diagModify (nodes k).A) (nodes k).B))
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) :
    IsSisoNetworkControllable nodes 𝓦 𝓗 ↔
      HasFullRowRank (sisoAugmentedMatrix (reducedStandardNodes nodes hUnit hRankA) 𝓦 𝓗) ∧
        HasFullRowRank
          (sisoAugmentedMatrix (reducedDiagStandardNodes nodes hUnit hRankDiagA) 𝓦 𝓗) := by
  rw [isSisoNetworkControllable_iff_hasFullRowRank hUnit,
    hasFullRowRank_sisoAugmentedMatrix_iff_reducedStandardNodes hUnit hRankA,
    hasFullRowRank_sisoAugmentedMatrix_iff_reducedStandardNodes
      (fun k ↦ ((nodes k).isUnitStar_diagModify_iff).mpr (hUnit k)) hRankDiagA,
    ← reducedDiagStandardNodes_def]

/-- Scalable controllability criterion in terms of `reducedStandardNodes` and
`reducedDiagStandardNodes` under nodewise strong structural controllability. -/
theorem isSisoNetworkControllable_iff_reducedStandardNodes_of_controllable
    {N m : ℕ} {n : Fin N → ℕ} {nodes : ∀ k : Fin N, SisoNode (n k)}
    (hUnit : ∀ k, (nodes k).IsUnitStar)
    (hCtrl : ∀ k, IsStronglyStructurallyControllable (nodes k).A (nodes k).B)
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) :
    IsSisoNetworkControllable nodes 𝓦 𝓗 ↔
      HasFullRowRank
        (sisoAugmentedMatrix (reducedStandardNodes nodes hUnit fun k ↦
          ((isStronglyStructurallyControllable_iff_hasFullRowRank _ _).mp (hCtrl k)).1) 𝓦 𝓗) ∧
      HasFullRowRank
        (sisoAugmentedMatrix (reducedDiagStandardNodes nodes hUnit fun k ↦
          ((isStronglyStructurallyControllable_iff_hasFullRowRank _ _).mp (hCtrl k)).2) 𝓦 𝓗) :=
  isSisoNetworkControllable_iff_reducedStandardNodes hUnit _ _ 𝓦 𝓗

/-- Unconditional scalable controllability theorem for arbitrary single-$\ast$ SISO structured
networks (requiring zero prior node rank hypotheses): $(\mathcal{A}, \mathcal{B}, \mathcal{C},
\mathcal{W}, \mathcal{H})$ is controllable if and only if $[\mathcal{A}_k\;\mathcal{B}_k]$ and
$[\bar{\mathcal{A}}_k\;\mathcal{B}_k]$ have full row rank for all `k` and both reduced standard-node
augmented matrices have full row rank. -/
theorem isSisoNetworkControllable_iff_exists_reducedStandardNodes {N m : ℕ} {n : Fin N → ℕ}
    {nodes : ∀ k : Fin N, SisoNode (n k)} (hUnit : ∀ k, (nodes k).IsUnitStar)
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) :
    IsSisoNetworkControllable nodes 𝓦 𝓗 ↔
      ∃ (hRankA : ∀ k, HasFullRowRank (Matrix.fromCols (nodes k).A (nodes k).B))
        (hRankDiagA : ∀ k,
          HasFullRowRank (Matrix.fromCols (diagModify (nodes k).A) (nodes k).B)),
        HasFullRowRank (sisoAugmentedMatrix (reducedStandardNodes nodes hUnit hRankA) 𝓦 𝓗) ∧
          HasFullRowRank
            (sisoAugmentedMatrix (reducedDiagStandardNodes nodes hUnit hRankDiagA) 𝓦 𝓗) := by
  constructor
  · intro hNet
    have hNode := isStronglyStructurallyControllable_node_of_isSisoNetworkControllable hUnit hNet
    exact ⟨fun k ↦ ((isStronglyStructurallyControllable_iff_hasFullRowRank _ _).mp (hNode k)).1,
      fun k ↦ ((isStronglyStructurallyControllable_iff_hasFullRowRank _ _).mp (hNode k)).2,
      (isSisoNetworkControllable_iff_reducedStandardNodes hUnit _ _ 𝓦 𝓗).mp hNet⟩
  · rintro ⟨hRankA, hRankDiagA, hRed⟩
    exact (isSisoNetworkControllable_iff_reducedStandardNodes hUnit hRankA hRankDiagA 𝓦 𝓗).mpr hRed

/-! ### 4. Homogeneous network reduction -/

/-- Homogeneous SISO network controllability reduction: when all $N$ node systems equal a single
strongly structurally controllable single-$\ast$ prototype `node₀` satisfying `c₀` on `node₀` and
`cBar₀` on `node₀.diagModify`, network controllability reduces to full row rank of the two
homogeneous standard-node networks built from `standardNode c₀` and `standardNode cBar₀`. -/
theorem isSisoNetworkControllable_homogeneous_iff {N m n₀ : ℕ}
    {node₀ : SisoNode n₀} (hUnit₀ : node₀.IsUnitStar)
    (hCtrl₀ : IsStronglyStructurallyControllable node₀.A node₀.B)
    {c₀ cBar₀ : NodeCondition} (hc₀ : node₀.SatisfiesCondition hUnit₀ c₀)
    (hcBar₀ : node₀.diagModify.SatisfiesCondition
      (node₀.isUnitStar_diagModify_iff.mpr hUnit₀) cBar₀)
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) :
    IsSisoNetworkControllable (fun _ : Fin N ↦ node₀) 𝓦 𝓗 ↔
      HasFullRowRank (sisoAugmentedMatrix (fun _ : Fin N ↦ standardNode c₀) 𝓦 𝓗) ∧
        HasFullRowRank (sisoAugmentedMatrix (fun _ : Fin N ↦ standardNode cBar₀) 𝓦 𝓗) :=
  isSisoNetworkControllable_iff_standardNode_family
    (fun _ ↦ hUnit₀) (fun _ ↦ hCtrl₀) (fun _ ↦ hc₀) (fun _ ↦ hcBar₀) 𝓦 𝓗

/-- Homogeneous SISO network reduction expressed directly via `node₀.conditionOf` and
`node₀.diagModify.conditionOf`. -/
theorem isSisoNetworkControllable_homogeneous_iff_conditionOf {N m n₀ : ℕ}
    {node₀ : SisoNode n₀} (hUnit₀ : node₀.IsUnitStar)
    (hRankA₀ : HasFullRowRank (Matrix.fromCols node₀.A node₀.B))
    (hRankDiagA₀ : HasFullRowRank (Matrix.fromCols (diagModify node₀.A) node₀.B))
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) :
    IsSisoNetworkControllable (fun _ : Fin N ↦ node₀) 𝓦 𝓗 ↔
      HasFullRowRank (sisoAugmentedMatrix
        (fun _ : Fin N ↦ standardNode (node₀.conditionOf hUnit₀ hRankA₀)) 𝓦 𝓗) ∧
      HasFullRowRank (sisoAugmentedMatrix (fun _ : Fin N ↦ standardNode
        (node₀.diagModify.conditionOf (node₀.isUnitStar_diagModify_iff.mpr hUnit₀)
          hRankDiagA₀)) 𝓦 𝓗) :=
  isSisoNetworkControllable_homogeneous_iff hUnit₀
    ((isStronglyStructurallyControllable_iff_hasFullRowRank _ _).mpr ⟨hRankA₀, hRankDiagA₀⟩)
    (node₀.conditionOf_spec hUnit₀ hRankA₀)
    (node₀.diagModify.conditionOf_spec (node₀.isUnitStar_diagModify_iff.mpr hUnit₀) hRankDiagA₀)
    𝓦 𝓗

/-! ### 5. Computable single-graph scalable controllability test -/

/-- Computable single-graph `NodeCondition` family for $(\mathcal{A}_k, \mathcal{B}_k,
\mathcal{C}_k)$ given explicit input $\ast$-indices `idx k`. -/
def fastConditionA {N : ℕ} {n : Fin N → ℕ}
    (nodes : ∀ k : Fin N, SisoNode (n k)) (idx : ∀ k : Fin N, Fin (n k)) (k : Fin N) :
    NodeCondition := (nodes k).fastClassify (idx k)

/-- Definitional unfolding of `fastConditionA`. -/
theorem fastConditionA_def {N : ℕ} {n : Fin N → ℕ}
    (nodes : ∀ k : Fin N, SisoNode (n k)) (idx : ∀ k : Fin N, Fin (n k)) :
    fastConditionA nodes idx = fun k ↦ (nodes k).fastClassify (idx k) := rfl

@[simp, grind =] lemma fastConditionA_apply {N : ℕ} {n : Fin N → ℕ}
    (nodes : ∀ k : Fin N, SisoNode (n k)) (idx : ∀ k : Fin N, Fin (n k)) (k : Fin N) :
    fastConditionA nodes idx k = (nodes k).fastClassify (idx k) := rfl

/-- Computable single-graph `NodeCondition` family for $(\bar{\mathcal{A}}_k, \mathcal{B}_k,
\mathcal{C}_k)$ given explicit input $\ast$-indices `idx k`. -/
def fastConditionDiagA {N : ℕ} {n : Fin N → ℕ}
    (nodes : ∀ k : Fin N, SisoNode (n k)) (idx : ∀ k : Fin N, Fin (n k)) (k : Fin N) :
    NodeCondition := ((nodes k).diagModify).fastClassify (idx k)

/-- Definitional unfolding of `fastConditionDiagA`. -/
theorem fastConditionDiagA_def {N : ℕ} {n : Fin N → ℕ}
    (nodes : ∀ k : Fin N, SisoNode (n k)) (idx : ∀ k : Fin N, Fin (n k)) :
    fastConditionDiagA nodes idx = fun k ↦ ((nodes k).diagModify).fastClassify (idx k) := rfl

@[simp, grind =] lemma fastConditionDiagA_apply {N : ℕ} {n : Fin N → ℕ}
    (nodes : ∀ k : Fin N, SisoNode (n k)) (idx : ∀ k : Fin N, Fin (n k)) (k : Fin N) :
    fastConditionDiagA nodes idx k = ((nodes k).diagModify).fastClassify (idx k) := rfl

/-- Agreement of `fastConditionA` with `SisoNode.conditionOf` whenever `idx k` marks the $\ast$
entry of `(nodes k).B`. -/
theorem fastConditionA_eq_conditionOf {N : ℕ} {n : Fin N → ℕ}
    {nodes : ∀ k : Fin N, SisoNode (n k)} (hUnit : ∀ k, (nodes k).IsUnitStar)
    (hRankA : ∀ k, HasFullRowRank (Matrix.fromCols (nodes k).A (nodes k).B))
    {idx : ∀ k : Fin N, Fin (n k)} (hIdx : ∀ k, (nodes k).B (idx k) 0 = .star) (k : Fin N) :
    fastConditionA nodes idx k = (nodes k).conditionOf (hUnit k) (hRankA k) := by
  rw [fastConditionA_apply, (nodes k).eq_inputIdx_of_star (hUnit k) (hIdx k),
    (nodes k).fastClassify_eq_conditionOf (hUnit k) (hRankA k)]

/-- Agreement of `fastConditionDiagA` with `SisoNode.conditionOf` on `(nodes k).diagModify`
whenever `idx k` marks the $\ast$ entry of `(nodes k).B`. -/
theorem fastConditionDiagA_eq_conditionOf {N : ℕ} {n : Fin N → ℕ}
    {nodes : ∀ k : Fin N, SisoNode (n k)} (hUnit : ∀ k, (nodes k).IsUnitStar)
    (hRankDiagA : ∀ k, HasFullRowRank (Matrix.fromCols (diagModify (nodes k).A) (nodes k).B))
    {idx : ∀ k : Fin N, Fin (n k)} (hIdx : ∀ k, (nodes k).B (idx k) 0 = .star) (k : Fin N) :
    fastConditionDiagA nodes idx k =
      ((nodes k).diagModify).conditionOf
        (((nodes k).isUnitStar_diagModify_iff).mpr (hUnit k)) (hRankDiagA k) := by
  have hU' := ((nodes k).isUnitStar_diagModify_iff).mpr (hUnit k)
  have hIdx' : ((nodes k).diagModify).B (idx k) 0 = .star := by simpa using hIdx k
  rw [fastConditionDiagA_apply, ((nodes k).diagModify).eq_inputIdx_of_star hU' hIdx',
    ((nodes k).diagModify).fastClassify_eq_conditionOf hU' (hRankDiagA k)]

/-- Scalable controllability reduction to the computable fast-classified standard-node families. -/
theorem isSisoNetworkControllable_iff_hasFullRowRank_fastClassify
    {N m : ℕ} {n : Fin N → ℕ} {nodes : ∀ k : Fin N, SisoNode (n k)}
    (hUnit : ∀ k, (nodes k).IsUnitStar)
    (hCtrl : ∀ k, IsStronglyStructurallyControllable (nodes k).A (nodes k).B)
    {idx : ∀ k : Fin N, Fin (n k)} (hIdx : ∀ k, (nodes k).B (idx k) 0 = .star)
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) :
    IsSisoNetworkControllable nodes 𝓦 𝓗 ↔
      HasFullRowRank (sisoAugmentedMatrix
        (fun k ↦ standardNode (fastConditionA nodes idx k)) 𝓦 𝓗) ∧
      HasFullRowRank (sisoAugmentedMatrix
        (fun k ↦ standardNode (fastConditionDiagA nodes idx k)) 𝓦 𝓗) := by
  have hRankA := fun k ↦ ((isStronglyStructurallyControllable_iff_hasFullRowRank _ _).mp
    (hCtrl k)).1
  have hRankDiagA := fun k ↦ ((isStronglyStructurallyControllable_iff_hasFullRowRank _ _).mp
    (hCtrl k)).2
  exact isSisoNetworkControllable_iff_standardNode_family hUnit hCtrl
    (fun k ↦ fastConditionA_eq_conditionOf hUnit hRankA hIdx k ▸
      (nodes k).conditionOf_spec (hUnit k) (hRankA k))
    (fun k ↦ fastConditionDiagA_eq_conditionOf hUnit hRankDiagA hIdx k ▸
      ((nodes k).diagModify).conditionOf_spec
        (((nodes k).isUnitStar_diagModify_iff).mpr (hUnit k)) (hRankDiagA k)) 𝓦 𝓗

/-- Computable scalable controllability test combining single-graph node classification
(`fastConditionA`, `fastConditionDiagA`) with `rowDerivedSet` on the reduced standard-node
augmented matrices of dimension at most $2N$. -/
theorem isSisoNetworkControllable_iff_fastClassify_standardNodes
    {N m : ℕ} {n : Fin N → ℕ} {nodes : ∀ k : Fin N, SisoNode (n k)}
    (hUnit : ∀ k, (nodes k).IsUnitStar)
    (hCtrl : ∀ k, IsStronglyStructurallyControllable (nodes k).A (nodes k).B)
    {idx : ∀ k : Fin N, Fin (n k)} (hIdx : ∀ k, (nodes k).B (idx k) 0 = .star)
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) :
    IsSisoNetworkControllable nodes 𝓦 𝓗 ↔
      rowDerivedSet (sisoAugmentedMatrix
        (fun k ↦ standardNode (fastConditionA nodes idx k)) 𝓦 𝓗) = Finset.univ ∧
      rowDerivedSet (sisoAugmentedMatrix
        (fun k ↦ standardNode (fastConditionDiagA nodes idx k)) 𝓦 𝓗) = Finset.univ := by
  rw [isSisoNetworkControllable_iff_hasFullRowRank_fastClassify hUnit hCtrl hIdx,
    hasFullRowRank_iff_rowDerivedSet_eq_univ, hasFullRowRank_iff_rowDerivedSet_eq_univ]

/-- Fully decidable scalable controllability criterion assuming only `IsUnitStar` and input
$\ast$-indices `idx`: verifies both nodewise controllability and reduced-network full row rank via
small finite `rowDerivedSet` checks. -/
theorem isSisoNetworkControllable_iff_fastClassify_rowDerivedSet_all
    {N m : ℕ} {n : Fin N → ℕ} {nodes : ∀ k : Fin N, SisoNode (n k)}
    (hUnit : ∀ k, (nodes k).IsUnitStar)
    {idx : ∀ k : Fin N, Fin (n k)} (hIdx : ∀ k, (nodes k).B (idx k) 0 = .star)
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) :
    IsSisoNetworkControllable nodes 𝓦 𝓗 ↔
      (∀ k, rowDerivedSet (Matrix.fromCols (nodes k).A (nodes k).B) = Finset.univ) ∧
      (∀ k, rowDerivedSet (Matrix.fromCols (diagModify (nodes k).A) (nodes k).B) = Finset.univ) ∧
      rowDerivedSet (sisoAugmentedMatrix
        (fun k ↦ standardNode (fastConditionA nodes idx k)) 𝓦 𝓗) = Finset.univ ∧
      rowDerivedSet (sisoAugmentedMatrix
        (fun k ↦ standardNode (fastConditionDiagA nodes idx k)) 𝓦 𝓗) = Finset.univ := by
  simp_rw [← hasFullRowRank_iff_rowDerivedSet_eq_univ]
  constructor
  · intro hNet
    have hCtrl := isStronglyStructurallyControllable_node_of_isSisoNetworkControllable hUnit hNet
    exact ⟨fun k ↦ ((isStronglyStructurallyControllable_iff_hasFullRowRank _ _).mp (hCtrl k)).1,
      fun k ↦ ((isStronglyStructurallyControllable_iff_hasFullRowRank _ _).mp (hCtrl k)).2,
      (isSisoNetworkControllable_iff_hasFullRowRank_fastClassify hUnit hCtrl hIdx 𝓦 𝓗).mp hNet⟩
  · rintro ⟨hRankA, hRankDiagA, hRed⟩
    exact (isSisoNetworkControllable_iff_hasFullRowRank_fastClassify hUnit
      (fun k ↦ (isStronglyStructurallyControllable_iff_hasFullRowRank _ _).mpr
        ⟨hRankA k, hRankDiagA k⟩) hIdx 𝓦 𝓗).mpr hRed

/-! ### 6. Counterexample for missing $[\bar{\mathcal{A}}_k\;\mathcal{B}_k]$ rank & witness -/

private lemma isUnitStar_of_witness {n : ℕ} {sys : SisoNode n} (ib ic : Fin n)
    (hB : sys.B ib 0 = .star) (hB0 : ∀ i, i ≠ ib → sys.B i 0 = 0)
    (hC : sys.C 0 ic = .star) (hC0 : ∀ j, j ≠ ic → sys.C 0 j = 0) : sys.IsUnitStar := by
  rw [SisoNode.isUnitStar_def, hasUnitStarCols_def, hasUnitStarRows_def]
  exact ⟨fun j ↦ Fin.eq_zero j ▸ ⟨ib, hB, hB0⟩, fun i ↦ Fin.eq_zero i ▸ ⟨ic, hC, hC0⟩⟩

private def rankAOnlyCounterexampleNode : SisoNode 2 :=
  { A := Matrix.of ![![0, 0], ![0, .star]]
    B := Matrix.of ![![.star], ![0]]
    C := Matrix.of ![![.star, 0]] }

private lemma isUnitStar_rankAOnlyCounterexampleNode : rankAOnlyCounterexampleNode.IsUnitStar :=
  isUnitStar_of_witness 0 0 rfl (fun i _ ↦ by fin_cases i <;> first | contradiction | rfl)
    rfl (fun j _ ↦ by fin_cases j <;> first | contradiction | rfl)

/-- Counterexample showing that full row rank of $[\mathcal{A}_k\;\mathcal{B}_k]$ alone does not
suffice to reduce
$[\bar{\mathcal{A}} + \mathcal{B}\mathcal{W}\mathcal{C}\;\;\mathcal{B}\mathcal{H}]$ via
standard-node replacement: there exists a $2$-dimensional single-$\ast$ SISO node `sys₁` and a
$1$-node interconnection $(\mathcal{W}, \mathcal{H})$ such that $[\mathcal{A}_1\;\mathcal{B}_1]$
has full row rank, both `sys₁` and `sys₁.diagModify` satisfy unique conditions (`.C2` and `.C3`),
and both reduced augmented matrices have full row rank, yet
$[\bar{\mathcal{A}}_1\;\mathcal{B}_1]$ lacks full row rank and the network is not controllable. -/
theorem exists_not_controllable_of_rankA_only_reduced_fullRowRank :
    ∃ (sys₁ : SisoNode 2) (hU : sys₁.IsUnitStar)
      (𝓦 : PatternMatrix (Fin 1) (Fin 1)) (𝓗 : PatternMatrix (Fin 1) (Fin 1)),
      HasFullRowRank (Matrix.fromCols sys₁.A sys₁.B) ∧
      (∃! c, sys₁.SatisfiesCondition hU c) ∧ sys₁.SatisfiesCondition hU .C2 ∧
      (∃! c, sys₁.diagModify.SatisfiesCondition (sys₁.isUnitStar_diagModify_iff.mpr hU) c) ∧
      sys₁.diagModify.SatisfiesCondition (sys₁.isUnitStar_diagModify_iff.mpr hU) .C3 ∧
      HasFullRowRank (sisoAugmentedMatrix (fun _ : Fin 1 ↦ standardNode .C2) 𝓦 𝓗) ∧
      HasFullRowRank (sisoAugmentedMatrix (fun _ : Fin 1 ↦ standardNode .C3) 𝓦 𝓗) ∧
      ¬ HasFullRowRank (Matrix.fromCols (diagModify sys₁.A) sys₁.B) ∧
      ¬ IsSisoNetworkControllable (fun _ : Fin 1 ↦ sys₁) 𝓦 𝓗 := by
  let sys₁ := rankAOnlyCounterexampleNode
  let hU := isUnitStar_rankAOnlyCounterexampleNode
  let hU' := sys₁.isUnitStar_diagModify_iff.mpr hU
  let 𝓦 : PatternMatrix (Fin 1) (Fin 1) := Matrix.of ![![0]]
  let 𝓗 : PatternMatrix (Fin 1) (Fin 1) := Matrix.of ![![.star]]
  have hRankA : HasFullRowRank (Matrix.fromCols sys₁.A sys₁.B) :=
    (hasFullRowRank_iff_rowDerivedSet_eq_univ _).mpr (by decide)
  have hNotRankDiagA : ¬ HasFullRowRank (Matrix.fromCols (diagModify sys₁.A) sys₁.B) := by
    rw [hasFullRowRank_iff_rowDerivedSet_eq_univ]; decide
  have hcA : sys₁.SatisfiesCondition hU .C2 := by
    have hIdx : (0 : Fin 2) = sys₁.inputIdx hU := sys₁.eq_inputIdx_of_star hU rfl
    rw [← sys₁.conditionOf_eq_iff hU hRankA, ← sys₁.fastClassify_eq_conditionOf hU hRankA, ← hIdx]
    decide
  have hIdx' : (0 : Fin 2) = sys₁.diagModify.inputIdx hU' :=
    sys₁.diagModify.eq_inputIdx_of_star hU' rfl
  have hNotS1 : ¬ sys₁.diagModify.SatisfiesS1 hU' := by
    rw [SisoNode.satisfiesS1_iff_mem_derivedSet, ← hIdx']; decide
  have hS2 : sys₁.diagModify.SatisfiesS2 hU' :=
    (sys₁.diagModify.satisfiesS2_iff_mem_derivedSetFrom hU').mpr (by rw [← hIdx']; decide)
  have hNotS3 : ¬ sys₁.diagModify.SatisfiesS3 hU' := by
    rw [SisoNode.satisfiesS3_iff_mem_derivedSet]; decide
  have hS4 : sys₁.diagModify.SatisfiesS4 hU' :=
    (sys₁.diagModify.satisfiesS4_iff_mem_derivedSetFrom hU').mpr (by rw [← hIdx']; decide)
  have hcBar : sys₁.diagModify.SatisfiesCondition hU' .C3 :=
    (sys₁.diagModify.satisfiesCondition_C3 hU').mpr ⟨hS2, hS4⟩
  refine ⟨sys₁, hU, 𝓦, 𝓗, hRankA, sys₁.existsUnique_satisfiesCondition hU hRankA, hcA,
    ⟨.C3, hcBar, fun c hc ↦ by
      cases c <;> simp only [SisoNode.satisfiesCondition_C1, SisoNode.satisfiesCondition_C2,
        SisoNode.satisfiesCondition_C3, SisoNode.satisfiesCondition_C4,
        SisoNode.satisfiesCondition_C5, SisoNode.satisfiesCondition_C6] at hc <;> tauto⟩,
    hcBar, (hasFullRowRank_iff_rowDerivedSet_eq_univ _).mpr (by decide),
    (hasFullRowRank_iff_rowDerivedSet_eq_univ _).mpr (by decide), hNotRankDiagA, fun hNet ↦
      hNotRankDiagA ((isStronglyStructurallyControllable_iff_hasFullRowRank _ _).mp
        (isStronglyStructurallyControllable_node_of_isSisoNetworkControllable
          (fun _ : Fin 1 ↦ hU) hNet 0)).2⟩

private def sixStateNodes : Fin 2 → SisoNode 3 :=
  ![{ A := Matrix.of ![![0, .star, 0], ![0, 0, .star], ![.star, 0, 0]]
      B := Matrix.of ![![0], ![0], ![.star]], C := Matrix.of ![![.star, 0, 0]] },
    { A := Matrix.of ![![0, .star, 0], ![0, 0, .star], ![0, 0, 0]]
      B := Matrix.of ![![0], ![0], ![.star]], C := Matrix.of ![![.star, 0, 0]] }]

/-- Intended-domain non-vacuity witness: a heterogeneous $2$-node, $6$-state single-$\ast$ SISO
network (`n 0 = 3`, `n 1 = 3`) is verified controllable via `fastConditionA`, `fastConditionDiagA`,
and `isSisoNetworkControllable_iff_fastClassify_rowDerivedSet_all` by reducing the $6$-dimensional
network to lower-dimensional standard-node pattern matrices. -/
theorem exists_heterogeneous_six_state_scalable_reduction :
    ∃ (nodes : Fin 2 → SisoNode 3) (idx : Fin 2 → Fin 3)
      (𝓦 : PatternMatrix (Fin 2) (Fin 2)) (𝓗 : PatternMatrix (Fin 2) (Fin 1)),
      (∀ k, (nodes k).IsUnitStar) ∧ (∀ k, (nodes k).B (idx k) 0 = .star) ∧
      Fintype.card (Σ k : Fin 2, Fin (fastConditionA nodes idx k).stdDim) <
        Fintype.card (Σ _ : Fin 2, Fin 3) ∧
      Fintype.card (Σ k : Fin 2, Fin (fastConditionDiagA nodes idx k).stdDim) <
        Fintype.card (Σ _ : Fin 2, Fin 3) ∧
      IsSisoNetworkControllable nodes 𝓦 𝓗 := by
  let idx : Fin 2 → Fin 3 := ![2, 2]
  have hUnit : ∀ k, (sixStateNodes k).IsUnitStar := fun k ↦ by
    fin_cases k <;>
      exact isUnitStar_of_witness 2 0 rfl (fun i _ ↦ by fin_cases i <;> first | contradiction | rfl)
        rfl (fun j _ ↦ by fin_cases j <;> first | contradiction | rfl)
  have hIdx : ∀ k, (sixStateNodes k).B (idx k) 0 = .star := fun k ↦ by fin_cases k <;> rfl
  refine ⟨sixStateNodes, idx, Matrix.of ![![0, 0], ![.star, 0]], Matrix.of ![![.star], ![0]],
    hUnit, hIdx, by decide, by decide, ?_⟩
  rw [isSisoNetworkControllable_iff_fastClassify_rowDerivedSet_all hUnit hIdx]
  exact ⟨fun k ↦ by fin_cases k <;> decide, fun k ↦ by fin_cases k <;> decide,
    by decide, by decide⟩

end Papers.arxiv_2012_09087
