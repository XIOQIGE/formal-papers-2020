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

public import Papers.arxiv_2012_09087.ColorChange
public import Papers.arxiv_2012_09087.NodeClassification

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# SISO Node Equivalence, Reduction to Standard Nodes, and Fast Graph Classification

This module formalizes single-node replacement equivalence, six-case left-kernel simulation,
reduction of arbitrary single-$\ast$ SISO node systems to $1$- and $2$-dimensional standard node
systems, the sharp universal node-equivalence theorem, a $2$-dimensional counterexample for
fixed-network equivalence, and single-graph color-change classification for "Scalable
controllability analysis of structured networks" (J. Jia, B. M. Shali, H. J. van Waarde, M. K.
Camlibel, and H. L. Trentelman, `arXiv:2012.09087v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_09087.AreNodeEquivalentIn`,
  `Papers.arxiv_2012_09087.AreUniversallyNodeEquivalent`: fixed-network single-node replacement
  equivalence and universal equivalence across all ambient single-$\ast$ full-row-rank SISO
  networks.
* `Papers.arxiv_2012_09087.simulatesLeftKernel_of_same_condition`: two single-$\ast$ SISO node
  systems with full row rank of $[\mathcal{A}_k\;\mathcal{B}_k]$ satisfying the same condition
  `(C1)`–`(C6)` simulate each other's left kernels across arbitrary state-space dimensions.
* `Papers.arxiv_2012_09087.areNodeEquivalentIn_of_same_condition`,
  `Papers.arxiv_2012_09087.areNodeEquivalentIn_standardNode`,
  `Papers.arxiv_2012_09087.areUniversallyNodeEquivalent_standardNode`: fixed-network sufficiency
  and reduction of any SISO node to its standard node system `standardNode c`.
* `Papers.arxiv_2012_09087.areUniversallyNodeEquivalent_iff_same_condition`: two single-$\ast$
  full-row-rank SISO node systems are universally node-equivalent iff they satisfy the same `(Ci)`.
* `Papers.arxiv_2012_09087.exists_dimTwo_not_same_condition_areNodeEquivalentIn_one_node`:
  $2$-dimensional strongly structurally controllable SISO nodes in classes `(C3)` and `(C4)` that
  are equivalent in every $1$-node network $(\mathcal{W}, \mathcal{H})$.
* `Papers.arxiv_2012_09087.SisoNode.stackedGraphMatrix`,
  `Papers.arxiv_2012_09087.SisoNode.fastClassify`,
  `Papers.arxiv_2012_09087.SisoNode.fastClassify_eq_conditionOf`: single-graph color-change
  criteria for `(S1)`–`(S4)` on $G(\mathrm{col}(\mathcal{A}_k, \mathcal{C}_k))$ and agreement of
  the computable four-step classifier with `SisoNode.conditionOf`.

## Source correspondence

* Section V (, lines 913–915): `AreNodeEquivalentIn`,
  `hasFullRowRank_sisoAugmentedMatrix_replaceNode_self`, `AreUniversallyNodeEquivalent`.
* Section V (, lines 951–953) and Appendix A (`proofs.tex` lines 89–166):
  `simulatesLeftKernel_of_same_condition`, `areNodeEquivalentIn_of_same_condition`,
  `areUniversallyNodeEquivalent_iff_same_condition` (proved uniformly for all dimensions $n \ge 1$
  under `IsUnitStar`, strictly generalizing $n_k, \hat{n}_k \ge 2$), and
  `exists_dimTwo_not_same_condition_areNodeEquivalentIn_one_node`.
* Section V, Lemma 17 (, lines 992–995) and Appendix B (`proofs.tex`
  lines 168–189): `eq_standardNode_of_dim_one`,
  `simulatesLeftKernel_standardNode_of_satisfiesCondition`,
  `simulatesLeftKernel_of_satisfiesCondition_standardNode`, `areNodeEquivalentIn_standardNode`,
  `areUniversallyNodeEquivalent_standardNode`.
* Section VI, Remark 23 (, lines 1100–1119): `SisoNode.stackedGraphMatrix`,
  `SisoNode.satisfiesS1_iff_mem_derivedSet`, `SisoNode.satisfiesS3_iff_mem_derivedSet`,
  `SisoNode.satisfiesS2_iff_mem_derivedSetFrom`, `SisoNode.satisfiesS4_iff_mem_derivedSetFrom`,
  `SisoNode.fastClassify`, `SisoNode.fastClassify_eq_conditionOf`.

## Formalization Notes

In `arXiv:2012.09087v1`, Definition 14 (, lines 913–915) defines equivalence
of two SISO node systems relative to a fixed ambient network $(\mathcal{A}, \mathcal{B},
\mathcal{C}, \mathcal{W}, \mathcal{H})$, and Theorem 16 (, lines 951–953)
states under this definition that two node systems of dimension at least two are equivalent if and
only if they satisfy the same condition `(Ci)` (whose Appendix A proof, `proofs.tex` lines 89–166,
establishes sufficiency). For a fixed ambient network — and even across all $(\mathcal{W},
\mathcal{H})$ when $N = 1$ — necessity does not hold:
`exists_dimTwo_not_same_condition_areNodeEquivalentIn_one_node` shows that the $2$-dimensional
strongly structurally controllable node systems `auxDimTwoNode .C3` and `standardNode .C4` satisfy
`(C3)` and `(C4)` yet are equivalent in every $1$-node network. Sufficiency holds in every fixed
single-$\ast$ network (`areNodeEquivalentIn_of_same_condition`), and the sharp equivalence holds
universally across ambient single-$\ast$ full-row-rank SISO networks
(`areUniversallyNodeEquivalent_iff_same_condition`).
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2012_09087

/-! ### 1. Fixed-network and universal SISO node equivalence -/

private lemma inputRow_apply {n : ℕ} (sys : SisoNode n) (h : sys.IsUnitStar)
    (i : Fin 1) (j : Fin n) : sys.inputRow h i j = sys.A (sys.inputIdx h) j := rfl

private lemma otherRows_apply {n : ℕ} (sys : SisoNode n) (h : sys.IsUnitStar)
    (i : {x : Fin n // x ≠ sys.inputIdx h}) (j : Fin n) : sys.otherRows h i j = sys.A i.1 j := rfl

private lemma sisoBlockA_eq {N : ℕ} {n : Fin N → ℕ} (nodes : ∀ k : Fin N, SisoNode (n k)) :
    sisoBlockA nodes = Matrix.blockDiagonal' fun k ↦ (nodes k).A := rfl

private lemma sisoBlockB_eq {N : ℕ} {n : Fin N → ℕ} (nodes : ∀ k : Fin N, SisoNode (n k)) :
    sisoBlockB nodes = (Matrix.blockDiagonal' fun k ↦ (nodes k).B).submatrix id fun k ↦ ⟨k, 0⟩ :=
  rfl

private lemma sisoBlockC_eq {N : ℕ} {n : Fin N → ℕ} (nodes : ∀ k : Fin N, SisoNode (n k)) :
    sisoBlockC nodes = (Matrix.blockDiagonal' fun k ↦ (nodes k).C).submatrix (fun k ↦ ⟨k, 0⟩) id :=
  rfl

private lemma sisoAugmentedMatrix_eq {N m : ℕ} {n : Fin N → ℕ}
    (nodes : ∀ k : Fin N, SisoNode (n k))
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) :
    sisoAugmentedMatrix nodes 𝓦 𝓗 =
      Matrix.fromCols (sisoBlockA nodes + sisoBlockB nodes * 𝓦 * sisoBlockC nodes)
        (sisoBlockB nodes * 𝓗) := rfl

private def sigmaFinCastEquiv {N : ℕ} {n₁ n₂ : Fin N → ℕ} (h : ∀ i, n₁ i = n₂ i) :
    (Σ i, Fin (n₁ i)) ≃ Σ i, Fin (n₂ i) where
  toFun x := ⟨x.1, Fin.cast (h x.1) x.2⟩
  invFun x := ⟨x.1, Fin.cast (h x.1).symm x.2⟩
  left_inv x := by rcases x with ⟨i, r⟩; simp
  right_inv x := by rcases x with ⟨i, r⟩; simp

private lemma cast_cast_sisoNode {a b c : ℕ} (h₁ : a = b) (h₂ : b = c) (sys : SisoNode a) :
    (sys.cast h₁).cast h₂ = sys.cast (h₁.trans h₂) := by subst h₁ h₂; simp

/-- Congruence of full row rank of `sisoAugmentedMatrix` under nodewise dimension casts. -/
theorem hasFullRowRank_sisoAugmentedMatrix_congr {N m : ℕ} {n₁ n₂ : Fin N → ℕ}
    {nodes₁ : ∀ i : Fin N, SisoNode (n₁ i)} {nodes₂ : ∀ i : Fin N, SisoNode (n₂ i)}
    (hdim : ∀ i, n₁ i = n₂ i) (hnodes : ∀ i, nodes₁ i = (nodes₂ i).cast (hdim i).symm)
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) :
    HasFullRowRank (sisoAugmentedMatrix nodes₁ 𝓦 𝓗) ↔
      HasFullRowRank (sisoAugmentedMatrix nodes₂ 𝓦 𝓗) := by
  let e := sigmaFinCastEquiv hdim
  rw [← hasFullRowRank_submatrix_iff e.symm (Equiv.sumCongr e.symm (Equiv.refl (Fin m)))
    (sisoAugmentedMatrix nodes₁ 𝓦 𝓗)]
  suffices hEq : (sisoAugmentedMatrix nodes₁ 𝓦 𝓗).submatrix e.symm
      (Equiv.sumCongr e.symm (Equiv.refl (Fin m))) = sisoAugmentedMatrix nodes₂ 𝓦 𝓗 by rw [hEq]
  have hB : ∀ (i l : Fin N) (r : Fin (n₂ i)),
      sisoBlockB nodes₁ (e.symm ⟨i, r⟩) l = sisoBlockB nodes₂ ⟨i, r⟩ l := fun i l r ↦ by
    rw [sisoBlockB_eq, sisoBlockB_eq]
    obtain rfl | hil := eq_or_ne i l
    · simp [e, sigmaFinCastEquiv, hnodes i]
    · simp [e, sigmaFinCastEquiv, Matrix.blockDiagonal'_apply_ne _ _ _ hil]
  have hC : ∀ (l j : Fin N) (s : Fin (n₂ j)),
      sisoBlockC nodes₁ l (e.symm ⟨j, s⟩) = sisoBlockC nodes₂ l ⟨j, s⟩ := fun l j s ↦ by
    rw [sisoBlockC_eq, sisoBlockC_eq]
    obtain rfl | hlj := eq_or_ne l j
    · simp [e, sigmaFinCastEquiv, hnodes l]
    · simp [e, sigmaFinCastEquiv, Matrix.blockDiagonal'_apply_ne _ _ _ hlj]
  ext ⟨i, r⟩ (⟨j, s⟩ | l)
  · simp only [sisoAugmentedMatrix_eq, Matrix.submatrix_apply, Equiv.sumCongr_apply, Sum.map_inl,
      Matrix.fromCols_apply_inl, Matrix.add_apply, Matrix.mul_apply]
    congr 1
    · rw [sisoBlockA_eq, sisoBlockA_eq]
      obtain rfl | hij := eq_or_ne i j
      · simp [e, sigmaFinCastEquiv, hnodes i]
      · simp [e, sigmaFinCastEquiv, Matrix.blockDiagonal'_apply_ne _ _ _ hij]
    · refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
      rw [hC l₂ j s]; congr 1
      exact Finset.sum_congr rfl fun l₁ _ ↦ by rw [hB i l₁ r]
  · simp only [sisoAugmentedMatrix_eq, Matrix.submatrix_apply, Equiv.sumCongr_apply, Sum.map_inr,
      Equiv.refl_apply, Matrix.fromCols_apply_inr, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l₁ _ ↦ by rw [hB i l₁ r]

/-- Replacing node `k` with `nodes k` itself preserves full row rank of `sisoAugmentedMatrix`. -/
@[simp] theorem hasFullRowRank_sisoAugmentedMatrix_replaceNode_self {N m : ℕ} {n : Fin N → ℕ}
    (nodes : ∀ i : Fin N, SisoNode (n i)) (k : Fin N)
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) :
    HasFullRowRank (sisoAugmentedMatrix (replaceNode nodes k (nodes k)) 𝓦 𝓗) ↔
      HasFullRowRank (sisoAugmentedMatrix nodes 𝓦 𝓗) :=
  hasFullRowRank_sisoAugmentedMatrix_congr
    (fun i ↦ by obtain rfl | hik := eq_or_ne i k <;> [simp; simp [hik]])
    (fun i ↦ by obtain rfl | hik := eq_or_ne i k <;> [simp; simp [hik]]) 𝓦 𝓗

/-- Replacing node `k` twice in succession has the same full-row-rank property as a single
replacement at `k`. -/
theorem hasFullRowRank_sisoAugmentedMatrix_replaceNode_idem {N m : ℕ} {n : Fin N → ℕ}
    (nodes : ∀ i : Fin N, SisoNode (n i)) (k : Fin N) {n₁ n₂ : ℕ}
    (sys₁ : SisoNode n₁) (sys₂ : SisoNode n₂)
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) :
    HasFullRowRank (sisoAugmentedMatrix (replaceNode (replaceNode nodes k sys₁) k sys₂) 𝓦 𝓗) ↔
      HasFullRowRank (sisoAugmentedMatrix (replaceNode nodes k sys₂) 𝓦 𝓗) :=
  hasFullRowRank_sisoAugmentedMatrix_congr
    (fun i ↦ by obtain rfl | hik := eq_or_ne i k <;> [simp; simp [hik]])
    (fun i ↦ by obtain rfl | hik := eq_or_ne i k <;>
      [simp [cast_cast_sisoNode]; simp [hik, cast_cast_sisoNode]]) 𝓦 𝓗

/-- Fixed-network equivalence of two SISO node systems `sys₁` and `sys₂` at slot `k` of an
ambient network `(nodes, 𝓦, 𝓗)`: replacing slot `k` with `sys₁` yields an augmented network
pattern matrix of full row rank if and only if replacing slot `k` with `sys₂` does. -/
def AreNodeEquivalentIn {N m : ℕ} {n : Fin N → ℕ} (nodes : ∀ i, SisoNode (n i))
    (k : Fin N) {n₁ n₂ : ℕ} (sys₁ : SisoNode n₁) (sys₂ : SisoNode n₂)
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) : Prop :=
  HasFullRowRank (sisoAugmentedMatrix (replaceNode nodes k sys₁) 𝓦 𝓗) ↔
    HasFullRowRank (sisoAugmentedMatrix (replaceNode nodes k sys₂) 𝓦 𝓗)

lemma areNodeEquivalentIn_def {N m : ℕ} {n : Fin N → ℕ} (nodes : ∀ i, SisoNode (n i))
    (k : Fin N) {n₁ n₂ : ℕ} (sys₁ : SisoNode n₁) (sys₂ : SisoNode n₂)
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) :
    AreNodeEquivalentIn nodes k sys₁ sys₂ 𝓦 𝓗 =
      (HasFullRowRank (sisoAugmentedMatrix (replaceNode nodes k sys₁) 𝓦 𝓗) ↔
        HasFullRowRank (sisoAugmentedMatrix (replaceNode nodes k sys₂) 𝓦 𝓗)) := rfl

lemma areNodeEquivalentIn_refl {N m : ℕ} {n : Fin N → ℕ} (nodes : ∀ i, SisoNode (n i))
    (k : Fin N) {n₁ : ℕ} (sys : SisoNode n₁)
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) :
    AreNodeEquivalentIn nodes k sys sys 𝓦 𝓗 := Iff.rfl

lemma areNodeEquivalentIn_symm {N m : ℕ} {n : Fin N → ℕ} {nodes : ∀ i, SisoNode (n i)}
    {k : Fin N} {n₁ n₂ : ℕ} {sys₁ : SisoNode n₁} {sys₂ : SisoNode n₂}
    {𝓦 : PatternMatrix (Fin N) (Fin N)} {𝓗 : PatternMatrix (Fin N) (Fin m)}
    (h : AreNodeEquivalentIn nodes k sys₁ sys₂ 𝓦 𝓗) :
    AreNodeEquivalentIn nodes k sys₂ sys₁ 𝓦 𝓗 := h.symm

lemma areNodeEquivalentIn_trans {N m : ℕ} {n : Fin N → ℕ} {nodes : ∀ i, SisoNode (n i)}
    {k : Fin N} {n₁ n₂ n₃ : ℕ} {sys₁ : SisoNode n₁} {sys₂ : SisoNode n₂} {sys₃ : SisoNode n₃}
    {𝓦 : PatternMatrix (Fin N) (Fin N)} {𝓗 : PatternMatrix (Fin N) (Fin m)}
    (h12 : AreNodeEquivalentIn nodes k sys₁ sys₂ 𝓦 𝓗)
    (h23 : AreNodeEquivalentIn nodes k sys₂ sys₃ 𝓦 𝓗) :
    AreNodeEquivalentIn nodes k sys₁ sys₃ 𝓦 𝓗 := h12.trans h23

/-- Equivalence of `nodes k` and `sys'` at slot `k` characterizes full row rank of the original
network in terms of the network with slot `k` replaced by `sys'`. -/
theorem areNodeEquivalentIn_self_left_iff {N m : ℕ} {n : Fin N → ℕ}
    (nodes : ∀ i, SisoNode (n i)) (k : Fin N) {n' : ℕ} (sys' : SisoNode n')
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) :
    AreNodeEquivalentIn nodes k (nodes k) sys' 𝓦 𝓗 ↔
      (HasFullRowRank (sisoAugmentedMatrix nodes 𝓦 𝓗) ↔
        HasFullRowRank (sisoAugmentedMatrix (replaceNode nodes k sys') 𝓦 𝓗)) := by
  rw [areNodeEquivalentIn_def, hasFullRowRank_sisoAugmentedMatrix_replaceNode_self]

/-- Universal SISO node equivalence: `sys₁` and `sys₂` are node-equivalent at every slot `k` of
every ambient single-$\ast$ SISO network whose node systems have full row rank for
$[\mathcal{A}_i\;\mathcal{B}_i]$. -/
def AreUniversallyNodeEquivalent {n₁ n₂ : ℕ} (sys₁ : SisoNode n₁) (sys₂ : SisoNode n₂) : Prop :=
  ∀ (N m : ℕ) (n : Fin N → ℕ) (nodes : ∀ i : Fin N, SisoNode (n i)),
    (∀ i, (nodes i).IsUnitStar) →
    (∀ i, HasFullRowRank (Matrix.fromCols (nodes i).A (nodes i).B)) →
    ∀ (k : Fin N) (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)),
      AreNodeEquivalentIn nodes k sys₁ sys₂ 𝓦 𝓗

lemma areUniversallyNodeEquivalent_def {n₁ n₂ : ℕ} (sys₁ : SisoNode n₁) (sys₂ : SisoNode n₂) :
    AreUniversallyNodeEquivalent sys₁ sys₂ =
      (∀ (N m : ℕ) (n : Fin N → ℕ) (nodes : ∀ i : Fin N, SisoNode (n i)),
        (∀ i, (nodes i).IsUnitStar) →
        (∀ i, HasFullRowRank (Matrix.fromCols (nodes i).A (nodes i).B)) →
        ∀ (k : Fin N) (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)),
          AreNodeEquivalentIn nodes k sys₁ sys₂ 𝓦 𝓗) := rfl

lemma areUniversallyNodeEquivalent_refl {n₁ : ℕ} (sys : SisoNode n₁) :
    AreUniversallyNodeEquivalent sys sys :=
  fun _ _ _ nodes _ _ k 𝓦 𝓗 ↦ areNodeEquivalentIn_refl nodes k sys 𝓦 𝓗

lemma areUniversallyNodeEquivalent_symm {n₁ n₂ : ℕ} {sys₁ : SisoNode n₁} {sys₂ : SisoNode n₂}
    (h : AreUniversallyNodeEquivalent sys₁ sys₂) : AreUniversallyNodeEquivalent sys₂ sys₁ :=
  fun N m n nodes hU hR k 𝓦 𝓗 ↦ (h N m n nodes hU hR k 𝓦 𝓗).symm

lemma areUniversallyNodeEquivalent_trans {n₁ n₂ n₃ : ℕ} {sys₁ : SisoNode n₁}
    {sys₂ : SisoNode n₂} {sys₃ : SisoNode n₃}
    (h12 : AreUniversallyNodeEquivalent sys₁ sys₂)
    (h23 : AreUniversallyNodeEquivalent sys₂ sys₃) : AreUniversallyNodeEquivalent sys₁ sys₃ :=
  fun N m n nodes hU hR k 𝓦 𝓗 ↦
    (h12 N m n nodes hU hR k 𝓦 𝓗).trans (h23 N m n nodes hU hR k 𝓦 𝓗)

@[simp] lemma simulatesLeftKernel_cast_left {a b c : ℕ} (h : a = b)
    (sys₁ : SisoNode a) (sys₂ : SisoNode c) :
    SimulatesLeftKernel (sys₁.cast h) sys₂ ↔ SimulatesLeftKernel sys₁ sys₂ := by
  subst h; rw [SisoNode.cast_rfl]

@[simp] lemma simulatesLeftKernel_cast_right {a b c : ℕ} (h : b = c)
    (sys₁ : SisoNode a) (sys₂ : SisoNode b) :
    SimulatesLeftKernel sys₁ (sys₂.cast h) ↔ SimulatesLeftKernel sys₁ sys₂ := by
  subst h; rw [SisoNode.cast_rfl]

/-- Mutual left-kernel simulation between two single-$\ast$ SISO node systems implies
`AreNodeEquivalentIn` in every single-$\ast$ ambient SISO network. -/
theorem areNodeEquivalentIn_of_simulatesLeftKernel {N m : ℕ} {n : Fin N → ℕ}
    {nodes : ∀ i : Fin N, SisoNode (n i)} (hnodes : ∀ i, (nodes i).IsUnitStar)
    (k : Fin N) {n₁ n₂ : ℕ} {sys₁ : SisoNode n₁} {sys₂ : SisoNode n₂}
    (h₁ : sys₁.IsUnitStar) (h₂ : sys₂.IsUnitStar)
    (h12 : SimulatesLeftKernel sys₁ sys₂) (h21 : SimulatesLeftKernel sys₂ sys₁)
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) :
    AreNodeEquivalentIn nodes k sys₁ sys₂ 𝓦 𝓗 := by
  have oneWay : ∀ {a b : ℕ} {s₁ : SisoNode a} {s₂ : SisoNode b},
      s₁.IsUnitStar → SimulatesLeftKernel s₁ s₂ →
      HasFullRowRank (sisoAugmentedMatrix (replaceNode nodes k s₂) 𝓦 𝓗) →
        HasFullRowRank (sisoAugmentedMatrix (replaceNode nodes k s₁) 𝓦 𝓗) := by
    intro a b s₁ s₂ hs₁ hsim hrank₂
    have hsim' : SimulatesLeftKernel (replaceNode nodes k s₁ k) s₂ := by
      rw [replaceNode_self, simulatesLeftKernel_cast_left]; exact hsim
    refine hasFullRowRank_of_simulatesLeftKernel (isUnitStar_replaceNode hnodes k hs₁) k hsim'
      𝓦 𝓗 ?_
    rwa [hasFullRowRank_sisoAugmentedMatrix_replaceNode_idem]
  exact ⟨oneWay h₂ h21, oneWay h₁ h12⟩

/-! ### 2. Six-case left-kernel simulation across matching classification conditions -/

private lemma smul_mem_patternClass {p q : Type*} {𝓜 : PatternMatrix p q}
    {M : Matrix p q ℝ} (hM : M ∈ patternClass 𝓜) {c : ℝ} (hc : c ≠ 0) :
    c • M ∈ patternClass 𝓜 := fun i j ↦ by
  rw [Matrix.smul_apply, smul_eq_mul, PatternEntry.matches_mul_left_iff hc]; exact hM i j

private lemma not_isPatternIndependent_iff {q r : Type*} [Fintype r]
    {𝓜 : PatternMatrix (Fin 1) q} {𝓝 : PatternMatrix r q} :
    ¬ IsPatternIndependent 𝓜 𝓝 ↔
      ∃ M ∈ patternClass 𝓜, ∃ N ∈ patternClass 𝓝, ∃ (z₁ : ℝ) (z₂ : r → ℝ),
        z₁ • M 0 + z₂ ᵥ* N = 0 ∧ z₁ ≠ 0 := by
  rw [isPatternIndependent_def]; push Not; rfl

private def assembleVec {n : ℕ} (idx : Fin n) (y₁ : ℝ)
    (y₂ : {i : Fin n // i ≠ idx} → ℝ) : Fin n → ℝ :=
  fun i ↦ if hi : i = idx then y₁ else y₂ ⟨i, hi⟩

private def stackTop {n : ℕ} {R : Type*} (idx : Fin n) (w : Fin n → R)
    (M₂ : Matrix {i : Fin n // i ≠ idx} (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if hi : i = idx then w j else M₂ ⟨i, hi⟩ j

private lemma stackTop_mem_patternClass {n : ℕ} {sys : SisoNode n} (h : sys.IsUnitStar)
    {A₁ : Matrix (Fin 1) (Fin n) ℝ} {A₂ : Matrix {i : Fin n // i ≠ sys.inputIdx h} (Fin n) ℝ}
    (hA₁ : A₁ ∈ patternClass (sys.inputRow h)) (hA₂ : A₂ ∈ patternClass (sys.otherRows h)) :
    stackTop (sys.inputIdx h) (A₁ 0) A₂ ∈ patternClass sys.A := fun i j ↦ by
  dsimp only [stackTop, Matrix.of_apply]
  split_ifs with hi
  · subst hi; simpa [inputRow_apply] using hA₁ 0 j
  · simpa [otherRows_apply] using hA₂ ⟨i, hi⟩ j

private lemma vecMul_decompose_idx {n : ℕ} (idx : Fin n) (x : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    x ᵥ* M = x idx • M idx + (fun u : {i : Fin n // i ≠ idx} ↦ x u.1) ᵥ*
      Matrix.of (fun (u : {i : Fin n // i ≠ idx}) j ↦ M u.1 j) := by
  ext j
  simp only [Matrix.vecMul, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply]
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ x i * M i j) (Finset.mem_univ idx),
    Finset.sum_subtype (p := fun i ↦ i ≠ idx) (Finset.univ.erase idx)
      (fun i ↦ by simp [Finset.mem_erase])]

private lemma assembleVec_vecMul_stackTop {n : ℕ} (idx : Fin n) (y₁ : ℝ)
    (y₂ : {i : Fin n // i ≠ idx} → ℝ) (w : Fin n → ℝ)
    (M₂ : Matrix {i : Fin n // i ≠ idx} (Fin n) ℝ) :
    assembleVec idx y₁ y₂ ᵥ* stackTop idx w M₂ = y₁ • w + y₂ ᵥ* M₂ := by
  rw [vecMul_decompose_idx idx]
  have h1 : assembleVec idx y₁ y₂ idx = y₁ := dite_eq_left rfl
  have h2 : stackTop idx w M₂ idx = w := funext fun _ ↦ dite_eq_left rfl
  have h3 : (fun u : {i : Fin n // i ≠ idx} ↦ assembleVec idx y₁ y₂ u.1) = y₂ :=
    funext fun u ↦ dite_eq_right u.2
  have h4 : Matrix.of (fun (u : {i : Fin n // i ≠ idx}) j ↦ stackTop idx w M₂ u.1 j) = M₂ := by
    ext u j; exact dite_eq_right u.2
  rw [h1, h2, h3, h4]

private lemma assembleVec_ne_zero_of_left {n : ℕ} (idx : Fin n) {y₁ : ℝ}
    (hy₁ : y₁ ≠ 0) (y₂ : {i : Fin n // i ≠ idx} → ℝ) :
    assembleVec idx y₁ y₂ ≠ 0 :=
  fun h0 ↦ hy₁ (by simpa [assembleVec] using congr_fun h0 idx)

private lemma assembleVec_ne_zero_of_right {n : ℕ} (idx : Fin n) (y₁ : ℝ)
    {y₂ : {i : Fin n // i ≠ idx} → ℝ} (hy₂ : y₂ ≠ 0) :
    assembleVec idx y₁ y₂ ≠ 0 :=
  fun h0 ↦ hy₂ (funext fun u ↦ by simpa [assembleVec, u.2] using congr_fun h0 u.1)

private lemma vecMul_B_eq {n : ℕ} {sys : SisoNode n} (h : sys.IsUnitStar)
    {B : Matrix (Fin n) (Fin 1) ℝ} (hB : B ∈ patternClass sys.B) (x : Fin n → ℝ) :
    (x ᵥ* B) 0 = x (sys.inputIdx h) * B (sys.inputIdx h) 0 := by
  simp only [Matrix.vecMul, dotProduct]
  refine Finset.sum_eq_single (sys.inputIdx h) (fun i _ hi ↦ ?_)
    (fun hm ↦ absurd (Finset.mem_univ _) hm)
  have hm := (mem_patternClass_iff.mp hB) i 0
  rw [sys.B_eq_zero_of_ne_inputIdx h hi, PatternEntry.matches_zero] at hm
  rw [hm, mul_zero]

private def SimulatesSplit {n : ℕ} (sys : SisoNode n) (h : sys.IsUnitStar)
    (x₁ lam : ℝ) : Prop :=
  ∃ A₁ ∈ patternClass (sys.inputRow h), ∃ A₂ ∈ patternClass (sys.otherRows h),
    ∃ C ∈ patternClass sys.C, ∃ y₂ : {i : Fin n // i ≠ sys.inputIdx h} → ℝ,
      assembleVec (sys.inputIdx h) x₁ y₂ ≠ 0 ∧ x₁ • A₁ 0 + y₂ ᵥ* A₂ = lam • C 0

private lemma sim_subcase_x1_zero {n : ℕ} {sys : SisoNode n} (h : sys.IsUnitStar)
    (hnotS4 : ¬ sys.SatisfiesS4 h) {lam : ℝ} (hlam : lam ≠ 0) :
    SimulatesSplit sys h 0 lam := by
  rw [SisoNode.satisfiesS4_def, not_isPatternIndependent_iff] at hnotS4
  rcases hnotS4 with ⟨C, hC, A₂, hA₂, z₁, z₂, hz, hz₁⟩
  let y₂ := (-(lam / z₁)) • z₂
  have hyA : y₂ ᵥ* A₂ = lam • C 0 := by
    rw [Matrix.smul_vecMul, eq_neg_of_add_eq_zero_right hz, smul_neg, neg_smul, neg_neg,
      smul_smul, div_mul_cancel₀ lam hz₁]
  have hy₂ : y₂ ≠ 0 := fun hy0 ↦ by
    rw [hy0, Matrix.zero_vecMul] at hyA
    have hout := congr_fun hyA.symm (sys.outputIdx h)
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hout
    have hCout : C 0 (sys.outputIdx h) ≠ 0 := by
      have hm := (mem_patternClass_iff.mp hC) 0 (sys.outputIdx h)
      rwa [sys.outputIdx_spec h, PatternEntry.matches_star] at hm
    exact hlam ((mul_eq_zero.mp hout).resolve_right hCout)
  exact ⟨canonicalMatrix ℝ (sys.inputRow h), canonicalMatrix_mem_patternClass _,
    A₂, hA₂, C, hC, y₂, assembleVec_ne_zero_of_right _ 0 hy₂, by rw [zero_smul, zero_add, hyA]⟩

private lemma sim_subcase_lam_zero {n : ℕ} {sys : SisoNode n} (h : sys.IsUnitStar)
    (hnotS2 : ¬ sys.SatisfiesS2 h) {x₁ : ℝ} (hx₁ : x₁ ≠ 0) :
    SimulatesSplit sys h x₁ 0 := by
  rw [SisoNode.satisfiesS2_def, not_isPatternIndependent_iff] at hnotS2
  rcases hnotS2 with ⟨A₁, hA₁, A₂, hA₂, z₁, z₂, hz, hz₁⟩
  let y₂ := (x₁ / z₁) • z₂
  have hyA : x₁ • A₁ 0 + y₂ ᵥ* A₂ = 0 := by
    simpa [y₂, smul_add, smul_smul, div_mul_cancel₀ x₁ hz₁, Matrix.smul_vecMul] using
      congrArg ((x₁ / z₁) • ·) hz
  exact ⟨A₁, hA₁, A₂, hA₂, canonicalMatrix ℝ sys.C, canonicalMatrix_mem_patternClass _,
    y₂, assembleVec_ne_zero_of_left _ hx₁ y₂, by rw [zero_smul, hyA]⟩

private lemma sim_subcase_S2_not_S1 {n : ℕ} {sys : SisoNode n} (h : sys.IsUnitStar)
    (hS2 : sys.SatisfiesS2 h) (hnotS1 : ¬ sys.SatisfiesS1 h)
    {x₁ lam : ℝ} (hx₁ : x₁ ≠ 0) (hlam : lam ≠ 0) :
    SimulatesSplit sys h x₁ lam := by
  rw [SisoNode.satisfiesS1_def, not_isPatternIndependent_iff] at hnotS1
  rcases hnotS1 with ⟨A₁, hA₁, T, hT, z₁, w, hz, hz₁⟩
  have hTb := mem_patternClass_fromRows_iff.mp hT
  rw [← Matrix.fromRows_toRows T, Matrix.vecMul_fromRows] at hz
  have hwC : (w ∘ Sum.inr) ᵥ* T.toRows₂ = w (Sum.inr 0) • T.toRows₂ 0 := by
    ext j; simp [Matrix.vecMul, dotProduct]
  rw [hwC] at hz
  let y₂ := (x₁ / z₁) • (w ∘ Sum.inl)
  let μ' := -((x₁ / z₁) * w (Sum.inr 0))
  have hrel : x₁ • A₁ 0 + y₂ ᵥ* T.toRows₁ = μ' • T.toRows₂ 0 := by
    have hscale := congrArg ((x₁ / z₁) • ·) hz
    simp only [smul_add, smul_smul, div_mul_cancel₀ x₁ hz₁, ← Matrix.smul_vecMul, smul_zero]
      at hscale
    ext j; have hj := congr_fun hscale j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, y₂, μ'] at hj ⊢
    linarith
  have hμ' : μ' ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul] at hrel
    rw [SisoNode.satisfiesS2_def, isPatternIndependent_def] at hS2
    exact hx₁ (hS2 A₁ hA₁ T.toRows₁ hTb.1 x₁ y₂ hrel)
  refine ⟨A₁, hA₁, T.toRows₁, hTb.1, (μ' / lam) • T.toRows₂,
    smul_mem_patternClass hTb.2 (div_ne_zero hμ' hlam), y₂,
    assembleVec_ne_zero_of_left _ hx₁ y₂, ?_⟩
  change x₁ • A₁ 0 + y₂ ᵥ* T.toRows₁ = lam • ((μ' / lam) • T.toRows₂ 0)
  rw [smul_smul, mul_div_cancel₀ μ' hlam, hrel]

private lemma sim_subcase_S4_not_S3 {n : ℕ} {sys : SisoNode n} (h : sys.IsUnitStar)
    (hS4 : sys.SatisfiesS4 h) (hnotS3 : ¬ sys.SatisfiesS3 h)
    {x₁ lam : ℝ} (hx₁ : x₁ ≠ 0) (hlam : lam ≠ 0) :
    SimulatesSplit sys h x₁ lam := by
  rw [SisoNode.satisfiesS3_def, not_isPatternIndependent_iff] at hnotS3
  rcases hnotS3 with ⟨C, hC, T, hT, z₁, w, hz, hz₁⟩
  have hTb := mem_patternClass_fromRows_iff.mp hT
  rw [← Matrix.fromRows_toRows T, Matrix.vecMul_fromRows] at hz
  have hwA1 : (w ∘ Sum.inl) ᵥ* T.toRows₁ = w (Sum.inl 0) • T.toRows₁ 0 := by
    ext j; simp [Matrix.vecMul, dotProduct]
  rw [hwA1] at hz
  let y₁' := (-(lam / z₁)) * w (Sum.inl 0)
  let y₂ := (-(lam / z₁)) • (w ∘ Sum.inr)
  have hrel : y₁' • T.toRows₁ 0 + y₂ ᵥ* T.toRows₂ = lam • C 0 := by
    have hscale := congrArg ((-(lam / z₁)) • ·) hz
    simp only [smul_add, smul_smul, neg_mul, div_mul_cancel₀ lam hz₁, ← Matrix.smul_vecMul,
      smul_zero] at hscale
    ext j; have hj := congr_fun hscale j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, y₁', y₂, neg_mul] at hj ⊢
    linarith
  have hy₁' : y₁' ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul, zero_add] at hrel
    have hS4sum : (-lam) • C 0 + y₂ ᵥ* T.toRows₂ = 0 := by rw [hrel, neg_smul, neg_add_cancel]
    rw [SisoNode.satisfiesS4_def, isPatternIndependent_def] at hS4
    exact neg_ne_zero.mpr hlam (hS4 C hC T.toRows₂ hTb.2 (-lam) y₂ hS4sum)
  refine ⟨(y₁' / x₁) • T.toRows₁, smul_mem_patternClass hTb.1 (div_ne_zero hy₁' hx₁),
    T.toRows₂, hTb.2, C, hC, y₂, assembleVec_ne_zero_of_left _ hx₁ y₂, ?_⟩
  change x₁ • ((y₁' / x₁) • T.toRows₁ 0) + y₂ ᵥ* T.toRows₂ = lam • C 0
  rw [smul_smul, mul_div_cancel₀ y₁' hx₁, hrel]

private lemma det_stackTop_ne_zero_iff {n : ℕ} (idx : Fin n) (w : Fin n → ℝ)
    {M₂ : Matrix {i : Fin n // i ≠ idx} (Fin n) ℝ} (hinj : Function.Injective M₂.vecMul) :
    (stackTop idx w M₂).det ≠ 0 ↔ ¬ ∃ u : {i : Fin n // i ≠ idx} → ℝ, u ᵥ* M₂ = w := by
  rw [not_iff_not, ← Matrix.exists_vecMul_eq_zero_iff]
  constructor
  · rintro ⟨z, hz0, hz⟩
    rw [vecMul_decompose_idx idx] at hz
    have hM : Matrix.of (fun (u : {i : Fin n // i ≠ idx}) j ↦ stackTop idx w M₂ u.1 j) = M₂ := by
      ext u j; exact dite_eq_right u.2
    have hw : stackTop idx w M₂ idx = w := funext fun _ ↦ dite_eq_left rfl
    rw [hM, hw] at hz
    let z₁ := z idx
    let z₂ : {i : Fin n // i ≠ idx} → ℝ := fun u ↦ z u.1
    have hz1 : z₁ ≠ 0 := fun h0 ↦ by
      have hz20 : z₂ ᵥ* M₂ = 0 := by simpa [z₁, z₂, h0] using hz
      have hz2 : z₂ = 0 := hinj (hz20.trans (Matrix.zero_vecMul M₂).symm)
      apply hz0; ext i
      by_cases hi : i = idx <;> [exact hi ▸ h0; exact congr_fun hz2 ⟨i, hi⟩]
    refine ⟨(-z₁⁻¹) • z₂, ?_⟩
    rw [Matrix.smul_vecMul, eq_neg_of_add_eq_zero_right hz, smul_neg, neg_smul, neg_neg,
      smul_smul, inv_mul_cancel₀ hz1, one_smul]
  · rintro ⟨u, rfl⟩
    refine ⟨assembleVec idx (-1) u, assembleVec_ne_zero_of_left idx (by norm_num) u, ?_⟩
    rw [assembleVec_vecMul_stackTop, neg_one_smul, neg_add_cancel]

private lemma exists_in_range_of_not_isPatternIndependent {q r : Type*} [Fintype r]
    {𝓜 : PatternMatrix (Fin 1) q} {𝓝 : PatternMatrix r q} (h : ¬ IsPatternIndependent 𝓜 𝓝) :
    ∃ M ∈ patternClass 𝓜, ∃ N ∈ patternClass 𝓝, ∃ u : r → ℝ, u ᵥ* N = M 0 := by
  rw [not_isPatternIndependent_iff] at h
  rcases h with ⟨M, hM, N, hN, z₁, z₂, hz, hz₁⟩
  refine ⟨M, hM, N, hN, (-z₁⁻¹) • z₂, ?_⟩
  rw [Matrix.smul_vecMul, eq_neg_of_add_eq_zero_right hz, smul_neg, neg_smul, neg_neg,
    smul_smul, inv_mul_cancel₀ hz₁, one_smul]

private lemma sim_subcase_C6_both_nonzero {n : ℕ} {sys : SisoNode n} (h : sys.IsUnitStar)
    (hrank : HasFullRowRank (sys.otherRows h))
    (hnotS2 : ¬ sys.SatisfiesS2 h) (hnotS4 : ¬ sys.SatisfiesS4 h)
    {x₁ lam : ℝ} (hx₁ : x₁ ≠ 0) (hlam : lam ≠ 0) :
    SimulatesSplit sys h x₁ lam := by
  let idx := sys.inputIdx h
  let R := {i : Fin n // i ≠ idx}
  by_cases hboth : ∃ (A₁ : Matrix (Fin 1) (Fin n) ℝ) (A₂ : Matrix R (Fin n) ℝ)
      (C : Matrix (Fin 1) (Fin n) ℝ),
      A₁ ∈ patternClass (sys.inputRow h) ∧ A₂ ∈ patternClass (sys.otherRows h) ∧
        C ∈ patternClass sys.C ∧ (∃ u : R → ℝ, u ᵥ* A₂ = A₁ 0) ∧ (∃ v : R → ℝ, v ᵥ* A₂ = C 0)
  · rcases hboth with ⟨A₁, A₂, C, hA₁, hA₂, hC, ⟨u, hu⟩, ⟨v, hv⟩⟩
    refine ⟨A₁, hA₁, A₂, hA₂, C, hC, (-x₁) • u + lam • v,
      assembleVec_ne_zero_of_left idx hx₁ _, ?_⟩
    rw [Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul, hu, hv, neg_smul,
      ← add_assoc, add_neg_cancel, zero_add]
  · obtain ⟨A₁', hA₁', A₂', hA₂', u', hu'⟩ :=
      exists_in_range_of_not_isPatternIndependent (by rwa [SisoNode.satisfiesS2_def] at hnotS2)
    obtain ⟨C'', hC'', A₂'', hA₂'', v'', hv''⟩ :=
      exists_in_range_of_not_isPatternIndependent (by rwa [SisoNode.satisfiesS4_def] at hnotS4)
    have hnotC' : ¬ ∃ v : R → ℝ, v ᵥ* A₂' = C'' 0 := fun hv ↦
      hboth ⟨A₁', A₂', C'', hA₁', hA₂', hC'', ⟨u', hu'⟩, hv⟩
    have hnotA'' : ¬ ∃ u : R → ℝ, u ᵥ* A₂'' = A₁' 0 := fun hu ↦
      hboth ⟨A₁', A₂'', C'', hA₁', hA₂'', hC'', hu, ⟨v'', hv''⟩⟩
    let linPoly (r : R) (c : Fin n) : ℝ[X] :=
      (1 - Polynomial.X) * Polynomial.C (A₂' r c) + Polynomial.C (A₂'' r c) * Polynomial.X
    let polyMat : Matrix R (Fin n) ℝ[X] := Matrix.of linPoly
    let realMat (α : ℝ) : Matrix R (Fin n) ℝ :=
      Matrix.of fun r c ↦ (1 - α) * A₂' r c + A₂'' r c * α
    have hreal0 : realMat 0 = A₂' := by ext r c; simp [realMat]
    have hreal1 : realMat 1 = A₂'' := by ext r c; simp [realMat]
    have heval_det : ∀ (w : Fin n → ℝ) (α : ℝ),
        Polynomial.eval α (stackTop idx (fun j ↦ Polynomial.C (w j)) polyMat).det =
          (stackTop idx w (realMat α)).det := by
      intro w α
      change Polynomial.evalRingHom α (stackTop idx (fun j ↦ Polynomial.C (w j)) polyMat).det = _
      rw [RingHom.map_det]
      congr 1; ext i j
      by_cases hi : i = idx
      · simp [stackTop, hi, Polynomial.evalRingHom]
      · simp [stackTop, hi, polyMat, linPoly, realMat, Polynomial.evalRingHom]
    let p : ℝ[X] := (stackTop idx (fun j ↦ Polynomial.C (A₁' 0 j)) polyMat).det
    let q : ℝ[X] := (stackTop idx (fun j ↦ Polynomial.C (C'' 0 j)) polyMat).det
    have hp1 : p.eval 1 ≠ 0 := by
      rw [heval_det, hreal1]
      exact (det_stackTop_ne_zero_iff idx (A₁' 0) (hrank A₂'' hA₂'')).mpr hnotA''
    have hq0 : q.eval 0 ≠ 0 := by
      rw [heval_det, hreal0]
      exact (det_stackTop_ne_zero_iff idx (C'' 0) (hrank A₂' hA₂')).mpr hnotC'
    have hp0 : p ≠ 0 := fun h0 ↦ hp1 (by simp [h0])
    have hq_ne : q ≠ 0 := fun h0 ↦ hq0 (by simp [h0])
    let F : Finset ℝ := p.roots.toFinset ∪ q.roots.toFinset ∪
      Finset.univ.biUnion fun rc : R × Fin n ↦
        if (sys.otherRows h) rc.1 rc.2 = .star then (linPoly rc.1 rc.2).roots.toFinset else ∅
    have : Infinite ℝ := Infinite.of_injective (Nat.cast : ℕ → ℝ) Nat.cast_injective
    obtain ⟨α, hαF⟩ := Infinite.exists_notMem_finset F
    let A₂ := realMat α
    have hA₂ : A₂ ∈ patternClass (sys.otherRows h) := fun r c ↦ by
      cases hrc : (sys.otherRows h) r c
      · have h1 : A₂' r c = 0 := by simpa [hrc] using (mem_patternClass_iff.mp hA₂') r c
        have h2 : A₂'' r c = 0 := by simpa [hrc] using (mem_patternClass_iff.mp hA₂'') r c
        simp [A₂, realMat, h1, h2]
      · rw [PatternEntry.matches_star]
        have hA2'rc : A₂' r c ≠ 0 := by simpa [hrc] using (mem_patternClass_iff.mp hA₂') r c
        have hlin_ne : linPoly r c ≠ 0 := fun h0 ↦ hA2'rc (by
          have hev := congrArg (Polynomial.eval 0) h0; simpa [linPoly] using hev)
        intro heval0
        have hroot : α ∈ (linPoly r c).roots.toFinset := by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hlin_ne]
          simpa [Polynomial.IsRoot, linPoly, A₂, realMat] using heval0
        exact hαF (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨(r, c), Finset.mem_univ _, by simpa [hrc] using hroot⟩))
      · exact PatternEntry.matches_qmark _
    have hpα : (stackTop idx (A₁' 0) A₂).det ≠ 0 := by
      rw [← heval_det]; intro hpα0; apply hαF
      refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      rwa [Multiset.mem_toFinset, Polynomial.mem_roots hp0]
    have hqα : (stackTop idx (C'' 0) A₂).det ≠ 0 := by
      rw [← heval_det]; intro hqα0; apply hαF
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      rwa [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne]
    let S := stackTop idx (A₁' 0) A₂
    let w := (lam • C'' 0) ᵥ* S⁻¹
    have hwS : w ᵥ* S = lam • C'' 0 := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hpα),
        Matrix.vecMul_one]
    let y₁' := w idx
    let y₂ : R → ℝ := fun u ↦ w u.1
    have hrel : y₁' • A₁' 0 + y₂ ᵥ* A₂ = lam • C'' 0 := by
      have hw_eq : assembleVec idx y₁' y₂ = w := funext fun i ↦ by
        dsimp [assembleVec, y₁', y₂]; split_ifs with hi <;> [exact hi ▸ rfl; rfl]
      rw [← assembleVec_vecMul_stackTop idx y₁' y₂ (A₁' 0) A₂, hw_eq, hwS]
    have hy₁' : y₁' ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul, zero_add] at hrel
      exact ((det_stackTop_ne_zero_iff idx (C'' 0) (hrank A₂ hA₂)).mp hqα)
        ⟨lam⁻¹ • y₂, by rw [Matrix.smul_vecMul, hrel, smul_smul, inv_mul_cancel₀ hlam, one_smul]⟩
    refine ⟨(y₁' / x₁) • A₁', smul_mem_patternClass hA₁' (div_ne_zero hy₁' hx₁),
      A₂, hA₂, C'', hC'', y₂, assembleVec_ne_zero_of_left idx hx₁ y₂, ?_⟩
    change x₁ • ((y₁' / x₁) • A₁' 0) + y₂ ᵥ* A₂ = lam • C'' 0
    rw [smul_smul, mul_div_cancel₀ y₁' hx₁, hrel]

/-- Six-case left-kernel simulation theorem: if two single-$\ast$ SISO node systems `sys₁` and
`sys₂` with full row rank of $[\mathcal{A}_k\;\mathcal{B}_k]$ satisfy the same classification
condition `c : NodeCondition`, then `sys₂` simulates the left kernel of `sys₁`. -/
theorem simulatesLeftKernel_of_same_condition {n₁ n₂ : ℕ}
    {sys₁ : SisoNode n₁} {sys₂ : SisoNode n₂}
    (h₁ : sys₁.IsUnitStar) (h₂ : sys₂.IsUnitStar)
    (hrank₁ : HasFullRowRank (Matrix.fromCols sys₁.A sys₁.B))
    (hrank₂ : HasFullRowRank (Matrix.fromCols sys₂.A sys₂.B))
    {c : NodeCondition}
    (hc₁ : sys₁.SatisfiesCondition h₁ c) (hc₂ : sys₂.SatisfiesCondition h₂ c) :
    SimulatesLeftKernel sys₁ sys₂ := by
  rw [simulatesLeftKernel_def]
  intro A₁ hA₁ B₁ hB₁ C₁ hC₁ x lam hx hxA
  let idx₁ := sys₁.inputIdx h₁
  let idx₂ := sys₂.inputIdx h₂
  let x₁ := x idx₁
  let x₂ : {i : Fin n₁ // i ≠ idx₁} → ℝ := fun u ↦ x u.1
  let A₁₁ : Matrix (Fin 1) (Fin n₁) ℝ := Matrix.of fun _ j ↦ A₁ idx₁ j
  let A₁₂ : Matrix {i : Fin n₁ // i ≠ idx₁} (Fin n₁) ℝ := Matrix.of fun u j ↦ A₁ u.1 j
  have hA₁₁ : A₁₁ ∈ patternClass (sys₁.inputRow h₁) := fun i j ↦ by
    rw [Fin.eq_zero i]; exact (mem_patternClass_iff.mp hA₁) idx₁ j
  have hA₁₂ : A₁₂ ∈ patternClass (sys₁.otherRows h₁) := fun u j ↦
    (mem_patternClass_iff.mp hA₁) u.1 j
  have hxA_split : x₁ • A₁₁ 0 + x₂ ᵥ* A₁₂ = lam • C₁ 0 := by
    rwa [vecMul_decompose_idx idx₁] at hxA
  have hrank₁' : HasFullRowRank (sys₁.otherRows h₁) :=
    (sys₁.hasFullRowRank_fromCols_iff_otherRows h₁).mp hrank₁
  have hrank₂' : HasFullRowRank (sys₂.otherRows h₂) :=
    (sys₂.hasFullRowRank_fromCols_iff_otherRows h₂).mp hrank₂
  have hnot_both_zero : ¬ (x₁ = 0 ∧ lam = 0) := fun ⟨hx10, hlam0⟩ ↦ by
    rw [hx10, hlam0, zero_smul, zero_add, zero_smul] at hxA_split
    have hx20 := (hasFullRowRank_iff_forall_vecMul_eq_zero _).mp hrank₁' A₁₂ hA₁₂ x₂ hxA_split
    apply hx; ext i
    by_cases hi : i = idx₁ <;> [exact hi ▸ hx10; exact congr_fun hx20 ⟨i, hi⟩]
  have hS2_imp_lam : sys₁.SatisfiesS2 h₁ → lam ≠ 0 := fun hS2 hlam0 ↦ by
    rw [hlam0, zero_smul] at hxA_split
    rw [SisoNode.satisfiesS2_def, isPatternIndependent_def] at hS2
    exact hnot_both_zero ⟨hS2 A₁₁ hA₁₁ A₁₂ hA₁₂ x₁ x₂ hxA_split, hlam0⟩
  have hS4_imp_x1 : sys₁.SatisfiesS4 h₁ → x₁ ≠ 0 := fun hS4 hx10 ↦ by
    rw [hx10, zero_smul, zero_add] at hxA_split
    have hsum : (-lam) • C₁ 0 + x₂ ᵥ* A₁₂ = 0 := by rw [hxA_split, neg_smul, neg_add_cancel]
    rw [SisoNode.satisfiesS4_def, isPatternIndependent_def] at hS4
    exact hnot_both_zero ⟨hx10, neg_eq_zero.mp (hS4 C₁ hC₁ A₁₂ hA₁₂ (-lam) x₂ hsum)⟩
  have htarget : SimulatesSplit sys₂ h₂ x₁ lam := by
    cases c
    · rw [SisoNode.satisfiesCondition_C1] at hc₁ hc₂
      have hx10 : x₁ = 0 := by
        have hsum : x₁ • A₁₁ 0 + (Sum.elim x₂ fun _ ↦ -lam) ᵥ* Matrix.fromRows A₁₂ C₁ = 0 := by
          rw [Matrix.vecMul_fromRows, Sum.elim_comp_inl, Sum.elim_comp_inr]
          have hC : (fun _ : Fin 1 ↦ -lam) ᵥ* C₁ = (-lam) • C₁ 0 := by
            ext j; simp [Matrix.vecMul, dotProduct]
          rw [hC, ← add_assoc, hxA_split, neg_smul, add_neg_cancel]
        rw [SisoNode.satisfiesS1_def, isPatternIndependent_def] at hc₁
        exact hc₁ A₁₁ hA₁₁ (Matrix.fromRows A₁₂ C₁)
          (fromRows_mem_patternClass_iff.mpr ⟨hA₁₂, hC₁⟩) x₁ _ hsum
      rw [hx10]
      exact sim_subcase_x1_zero h₂
        (fun h4 ↦ sys₂.not_satisfiesS1_and_satisfiesS4 h₂ hrank₂ ⟨hc₂, h4⟩)
        (fun h0 ↦ hnot_both_zero ⟨hx10, h0⟩)
    · rw [SisoNode.satisfiesCondition_C2] at hc₁ hc₂
      have hlam0 : lam = 0 := by
        have hsum : (-lam) • C₁ 0 + (Sum.elim (fun _ ↦ x₁) x₂) ᵥ* Matrix.fromRows A₁₁ A₁₂ = 0 := by
          rw [Matrix.vecMul_fromRows, Sum.elim_comp_inl, Sum.elim_comp_inr]
          have hA1 : (fun _ : Fin 1 ↦ x₁) ᵥ* A₁₁ = x₁ • A₁₁ 0 := by
            ext j; simp [Matrix.vecMul, dotProduct]
          rw [hA1, hxA_split, neg_smul, neg_add_cancel]
        rw [SisoNode.satisfiesS3_def, isPatternIndependent_def] at hc₁
        exact neg_eq_zero.mp (hc₁ C₁ hC₁ (Matrix.fromRows A₁₁ A₁₂)
          (fromRows_mem_patternClass_iff.mpr ⟨hA₁₁, hA₁₂⟩) (-lam) _ hsum)
      rw [hlam0]
      exact sim_subcase_lam_zero h₂
        (fun h2 ↦ sys₂.not_satisfiesS2_and_satisfiesS3 h₂ hrank₂ ⟨h2, hc₂⟩)
        (fun h0 ↦ hnot_both_zero ⟨h0, hlam0⟩)
    · rw [SisoNode.satisfiesCondition_C3] at hc₁ hc₂
      exact sim_subcase_S2_not_S1 h₂ hc₂.1
        (fun h1 ↦ sys₂.not_satisfiesS1_and_satisfiesS4 h₂ hrank₂ ⟨h1, hc₂.2⟩)
        (hS4_imp_x1 hc₁.2) (hS2_imp_lam hc₁.1)
    · rw [SisoNode.satisfiesCondition_C4] at hc₁ hc₂
      by_cases hx1 : x₁ = 0
      · rw [hx1]; exact sim_subcase_x1_zero h₂ hc₂.2.2 (hS2_imp_lam hc₁.1)
      · exact sim_subcase_S2_not_S1 h₂ hc₂.1 hc₂.2.1 hx1 (hS2_imp_lam hc₁.1)
    · rw [SisoNode.satisfiesCondition_C5] at hc₁ hc₂
      by_cases hlam : lam = 0
      · rw [hlam]; exact sim_subcase_lam_zero h₂ hc₂.2.1 (hS4_imp_x1 hc₁.1)
      · exact sim_subcase_S4_not_S3 h₂ hc₂.1 hc₂.2.2 (hS4_imp_x1 hc₁.1) hlam
    · rw [SisoNode.satisfiesCondition_C6] at hc₁ hc₂
      by_cases hx1 : x₁ = 0
      · rw [hx1]; exact sim_subcase_x1_zero h₂ hc₂.2 (fun h0 ↦ hnot_both_zero ⟨hx1, h0⟩)
      · by_cases hlam : lam = 0
        · rw [hlam]; exact sim_subcase_lam_zero h₂ hc₂.1 hx1
        · exact sim_subcase_C6_both_nonzero h₂ hrank₂' hc₂.1 hc₂.2 hx1 hlam
  rcases htarget with ⟨A₂₁, hA₂₁, A₂₂, hA₂₂, C₂, hC₂, y₂, hy, hyA⟩
  let B₂ : Matrix (Fin n₂) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = idx₂ then B₁ idx₁ 0 else 0
  have hB₂ : B₂ ∈ patternClass sys₂.B := fun i j ↦ by
    rw [Fin.eq_zero j]; dsimp only [B₂, Matrix.of_apply]
    split_ifs with hi
    · subst hi; rw [sys₂.inputIdx_spec h₂, PatternEntry.matches_star]
      have hm := (mem_patternClass_iff.mp hB₁) idx₁ 0
      rwa [sys₁.inputIdx_spec h₁, PatternEntry.matches_star] at hm
    · rw [sys₂.B_eq_zero_of_ne_inputIdx h₂ hi, PatternEntry.matches_zero]
  refine ⟨stackTop idx₂ (A₂₁ 0) A₂₂, stackTop_mem_patternClass h₂ hA₂₁ hA₂₂,
    B₂, hB₂, C₂, hC₂, assembleVec idx₂ x₁ y₂, hy, ?_, ?_⟩
  · rwa [assembleVec_vecMul_stackTop]
  · rw [vecMul_B_eq h₂ hB₂, vecMul_B_eq h₁ hB₁]
    simp [assembleVec, B₂, idx₂, x₁, idx₁]

/-! ### 3. Reduction to standard node systems (`standardNode`) and fixed-network sufficiency -/

/-- Every $1$-dimensional single-$\ast$ SISO node system is literally equal to `standardNode .C2`,
`standardNode .C3`, or `standardNode .C5`. -/
theorem eq_standardNode_of_dim_one {sys : SisoNode 1} (h : sys.IsUnitStar) :
    sys = standardNode .C2 ∨ sys = standardNode .C3 ∨ sys = standardNode .C5 := by
  have hB0 : sys.B 0 0 = .star := Fin.eq_zero (sys.inputIdx h) ▸ sys.inputIdx_spec h
  have hC0 : sys.C 0 0 = .star := Fin.eq_zero (sys.outputIdx h) ▸ sys.outputIdx_spec h
  cases hA0 : sys.A 0 0
  · exact Or.inl (by ext i j <;> rw [Fin.eq_zero i, Fin.eq_zero j] <;> assumption)
  · exact Or.inr (Or.inl (by ext i j <;> rw [Fin.eq_zero i, Fin.eq_zero j] <;> assumption))
  · exact Or.inr (Or.inr (by ext i j <;> rw [Fin.eq_zero i, Fin.eq_zero j] <;> assumption))

/-- If `sys` satisfies condition `c`, then `standardNode c` simulates the left kernel of `sys`. -/
theorem simulatesLeftKernel_standardNode_of_satisfiesCondition {n : ℕ} {sys : SisoNode n}
    (h : sys.IsUnitStar) (hrank : HasFullRowRank (Matrix.fromCols sys.A sys.B))
    {c : NodeCondition} (hc : sys.SatisfiesCondition h c) :
    SimulatesLeftKernel sys (standardNode c) :=
  simulatesLeftKernel_of_same_condition h (isUnitStar_standardNode c)
    hrank (hasFullRowRank_standardNode c) hc (satisfiesCondition_standardNode c)

/-- If `sys` satisfies condition `c`, then `sys` simulates the left kernel of `standardNode c`. -/
theorem simulatesLeftKernel_of_satisfiesCondition_standardNode {n : ℕ} {sys : SisoNode n}
    (h : sys.IsUnitStar) (hrank : HasFullRowRank (Matrix.fromCols sys.A sys.B))
    {c : NodeCondition} (hc : sys.SatisfiesCondition h c) :
    SimulatesLeftKernel (standardNode c) sys :=
  simulatesLeftKernel_of_same_condition (isUnitStar_standardNode c) h
    (hasFullRowRank_standardNode c) hrank (satisfiesCondition_standardNode c) hc

/-- Fixed-network sufficiency: any two single-$\ast$ SISO node systems with full row rank of
$[\mathcal{A}_k\;\mathcal{B}_k]$ satisfying the same classification condition `c` are equivalent at
every slot `k` of every single-$\ast$ ambient SISO network. -/
theorem areNodeEquivalentIn_of_same_condition {N m : ℕ} {n : Fin N → ℕ}
    {nodes : ∀ i : Fin N, SisoNode (n i)} (hnodes : ∀ i, (nodes i).IsUnitStar)
    (k : Fin N) {n₁ n₂ : ℕ} {sys₁ : SisoNode n₁} {sys₂ : SisoNode n₂}
    (h₁ : sys₁.IsUnitStar) (h₂ : sys₂.IsUnitStar)
    (hrank₁ : HasFullRowRank (Matrix.fromCols sys₁.A sys₁.B))
    (hrank₂ : HasFullRowRank (Matrix.fromCols sys₂.A sys₂.B))
    {c : NodeCondition}
    (hc₁ : sys₁.SatisfiesCondition h₁ c) (hc₂ : sys₂.SatisfiesCondition h₂ c)
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) :
    AreNodeEquivalentIn nodes k sys₁ sys₂ 𝓦 𝓗 :=
  areNodeEquivalentIn_of_simulatesLeftKernel hnodes k h₁ h₂
    (simulatesLeftKernel_of_same_condition h₁ h₂ hrank₁ hrank₂ hc₁ hc₂)
    (simulatesLeftKernel_of_same_condition h₂ h₁ hrank₂ hrank₁ hc₂ hc₁) 𝓦 𝓗

/-- Standard-node reduction in a fixed single-$\ast$ SISO network: any single-$\ast$ full-row-rank
node `sys` satisfying condition `c` is node-equivalent to `standardNode c`. -/
theorem areNodeEquivalentIn_standardNode {N m : ℕ} {n : Fin N → ℕ}
    {nodes : ∀ i : Fin N, SisoNode (n i)} (hnodes : ∀ i, (nodes i).IsUnitStar)
    (k : Fin N) {n₁ : ℕ} {sys : SisoNode n₁}
    (h : sys.IsUnitStar) (hrank : HasFullRowRank (Matrix.fromCols sys.A sys.B))
    {c : NodeCondition} (hc : sys.SatisfiesCondition h c)
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) :
    AreNodeEquivalentIn nodes k sys (standardNode c) 𝓦 𝓗 :=
  areNodeEquivalentIn_of_same_condition hnodes k h (isUnitStar_standardNode c)
    hrank (hasFullRowRank_standardNode c) hc (satisfiesCondition_standardNode c) 𝓦 𝓗

/-- Universal standard-node reduction: any single-$\ast$ full-row-rank SISO node system satisfying
condition `c` is universally node-equivalent to `standardNode c`. -/
theorem areUniversallyNodeEquivalent_standardNode {n₁ : ℕ} {sys : SisoNode n₁}
    (h : sys.IsUnitStar) (hrank : HasFullRowRank (Matrix.fromCols sys.A sys.B))
    {c : NodeCondition} (hc : sys.SatisfiesCondition h c) :
    AreUniversallyNodeEquivalent sys (standardNode c) :=
  fun _ _ _ _ hU _ k 𝓦 𝓗 ↦ areNodeEquivalentIn_standardNode hU k h hrank hc 𝓦 𝓗

/-! ### 4. Sharp universal node-equivalence theorem and fixed-network counterexample -/

private def stdTestRank {N m : ℕ} (c : NodeCondition)
    (𝓦 : PatternMatrix (Fin (N + 1)) (Fin (N + 1)))
    (𝓗 : PatternMatrix (Fin (N + 1)) (Fin m)) : Prop :=
  HasFullRowRank (sisoAugmentedMatrix
    (replaceNode (fun _ : Fin (N + 1) ↦ standardNode .C2) 0 (standardNode c)) 𝓦 𝓗)

private lemma stdTestRank_zero (c : NodeCondition) :
    stdTestRank c (Matrix.of ![![0]]) (0 : PatternMatrix (Fin 1) (Fin 0)) ↔
      (c = .C1 ∨ c = .C3 ∨ c = .C4) := by
  cases c <;> simp only [stdTestRank, hasFullRowRank_iff_rowDerivedSet_eq_univ] <;> decide

private lemma stdTestRank_qmark (c : NodeCondition) :
    stdTestRank c (Matrix.of ![![.qmark]]) (0 : PatternMatrix (Fin 1) (Fin 0)) ↔ c = .C1 := by
  cases c <;> simp only [stdTestRank, hasFullRowRank_iff_rowDerivedSet_eq_univ] <;> decide

private lemma stdTestRank_star (c : NodeCondition) :
    stdTestRank c (Matrix.of ![![.star]]) (0 : PatternMatrix (Fin 1) (Fin 0)) ↔
      (c = .C1 ∨ c = .C2) := by
  cases c <;> simp only [stdTestRank, hasFullRowRank_iff_rowDerivedSet_eq_univ] <;> decide

private lemma stdTestRank_two (c : NodeCondition) :
    stdTestRank c (Matrix.of ![![0, 0], ![.star, 0]]) (Matrix.of ![![.star], ![0]]) ↔
      (c = .C2 ∨ c = .C3 ∨ c = .C5) := by
  cases c <;> simp only [stdTestRank, hasFullRowRank_iff_rowDerivedSet_eq_univ] <;> decide

/-- Distinct standard node systems are never universally node-equivalent. -/
theorem eq_of_areUniversallyNodeEquivalent_standardNode {c₁ c₂ : NodeCondition}
    (h : AreUniversallyNodeEquivalent (standardNode c₁) (standardNode c₂)) :
    c₁ = c₂ := by
  have htest {N m : ℕ} (𝓦 : PatternMatrix (Fin (N + 1)) (Fin (N + 1)))
      (𝓗 : PatternMatrix (Fin (N + 1)) (Fin m)) :
      stdTestRank c₁ 𝓦 𝓗 ↔ stdTestRank c₂ 𝓦 𝓗 :=
    h (N + 1) m _ (fun _ ↦ standardNode .C2) (fun _ ↦ isUnitStar_standardNode .C2)
      (fun _ ↦ hasFullRowRank_standardNode .C2) 0 𝓦 𝓗
  have ht1 := (stdTestRank_zero c₁).symm.trans
    ((htest (Matrix.of ![![0]]) (0 : PatternMatrix (Fin 1) (Fin 0))).trans (stdTestRank_zero c₂))
  have ht2 := (stdTestRank_qmark c₁).symm.trans
    ((htest (Matrix.of ![![.qmark]]) (0 : PatternMatrix (Fin 1) (Fin 0))).trans
      (stdTestRank_qmark c₂))
  have ht3 := (stdTestRank_star c₁).symm.trans
    ((htest (Matrix.of ![![.star]]) (0 : PatternMatrix (Fin 1) (Fin 0))).trans
      (stdTestRank_star c₂))
  have ht4 := (stdTestRank_two c₁).symm.trans
    ((htest (Matrix.of ![![0, 0], ![.star, 0]]) (Matrix.of ![![.star], ![0]])).trans
      (stdTestRank_two c₂))
  cases c₁ <;> cases c₂ <;> simp_all

/-- Sharp universal node-equivalence theorem: two single-$\ast$ SISO node systems with full row
rank of $[\mathcal{A}_k\;\mathcal{B}_k]$ are universally node-equivalent if and only if they
satisfy the same classification condition `(C1)`–`(C6)`. -/
theorem areUniversallyNodeEquivalent_iff_same_condition {n₁ n₂ : ℕ}
    {sys₁ : SisoNode n₁} {sys₂ : SisoNode n₂}
    (h₁ : sys₁.IsUnitStar) (h₂ : sys₂.IsUnitStar)
    (hrank₁ : HasFullRowRank (Matrix.fromCols sys₁.A sys₁.B))
    (hrank₂ : HasFullRowRank (Matrix.fromCols sys₂.A sys₂.B)) :
    AreUniversallyNodeEquivalent sys₁ sys₂ ↔
      sys₁.conditionOf h₁ hrank₁ = sys₂.conditionOf h₂ hrank₂ := by
  have hc₁ := sys₁.conditionOf_spec h₁ hrank₁
  have hc₂ := sys₂.conditionOf_spec h₂ hrank₂
  constructor
  · intro heqv
    have hstd₁ := areUniversallyNodeEquivalent_standardNode h₁ hrank₁ hc₁
    have hstd₂ := areUniversallyNodeEquivalent_standardNode h₂ hrank₂ hc₂
    exact eq_of_areUniversallyNodeEquivalent_standardNode
      (areUniversallyNodeEquivalent_trans (areUniversallyNodeEquivalent_symm hstd₁)
        (areUniversallyNodeEquivalent_trans heqv hstd₂))
  · intro hEq _ _ _ _ hU _ k 𝓦 𝓗
    exact areNodeEquivalentIn_of_same_condition hU k h₁ h₂ hrank₁ hrank₂ hc₁ (hEq ▸ hc₂) 𝓦 𝓗

private lemma hasFullRowRank_fromCols_iff_left_of_zero_mem {p q₁ q₂ : Type*} [Fintype p]
    {𝓜 : PatternMatrix p q₁} {𝓝 : PatternMatrix p q₂} (h0 : (0 : Matrix p q₂ ℝ) ∈ patternClass 𝓝) :
    HasFullRowRank (Matrix.fromCols 𝓜 𝓝) ↔ HasFullRowRank 𝓜 := by
  refine ⟨fun h ↦ ?_, fun h ↦ hasFullRowRank_fromCols_of_left h 𝓝⟩
  rw [hasFullRowRank_iff_forall_vecMul_eq_zero] at h ⊢
  intro M hM z hz
  refine h (Matrix.fromCols M 0) (fromCols_mem_patternClass_iff.mpr ⟨hM, h0⟩) z ?_
  rw [Matrix.vecMul_fromCols, hz, Matrix.vecMul_zero]; ext (j | j) <;> rfl

/-- Explicit $2$-dimensional counterexample for fixed-network (and $N = 1$ universal-$(\mathcal{W},
\mathcal{H})$) node equivalence: `auxDimTwoNode .C3` and `standardNode .C4` both have state-space
dimension `2`, satisfy `IsUnitStar` and full row rank for both $[\mathcal{A}\;\mathcal{B}]$ and
$[\bar{\mathcal{A}}\;\mathcal{B}]$, yet belong to distinct classes `(C3)` and `(C4)` while being
node-equivalent in every $1$-node network. -/
theorem exists_dimTwo_not_same_condition_areNodeEquivalentIn_one_node :
    ∃ (sys₁ sys₂ : SisoNode 2) (h₁ : sys₁.IsUnitStar) (h₂ : sys₂.IsUnitStar)
      (hrank₁ : HasFullRowRank (Matrix.fromCols sys₁.A sys₁.B))
      (hrank₂ : HasFullRowRank (Matrix.fromCols sys₂.A sys₂.B)),
      HasFullRowRank (Matrix.fromCols (diagModify sys₁.A) sys₁.B) ∧
      HasFullRowRank (Matrix.fromCols (diagModify sys₂.A) sys₂.B) ∧
      sys₁.SatisfiesCondition h₁ .C3 ∧
      sys₂.SatisfiesCondition h₂ .C4 ∧
      sys₁.conditionOf h₁ hrank₁ ≠ sys₂.conditionOf h₂ hrank₂ ∧
      ∀ (n₀ m : ℕ) (nodes : Fin 1 → SisoNode n₀)
        (𝓦 : PatternMatrix (Fin 1) (Fin 1)) (𝓗 : PatternMatrix (Fin 1) (Fin m)),
        AreNodeEquivalentIn nodes 0 sys₁ sys₂ 𝓦 𝓗 := by
  refine ⟨auxDimTwoNode .C3, standardNode .C4,
    isUnitStar_auxDimTwoNode .C3, isUnitStar_standardNode .C4,
    hasFullRowRank_auxDimTwoNode .C3, hasFullRowRank_standardNode .C4,
    hasFullRowRank_diagModify_auxDimTwoNode .C3, hasFullRowRank_diagModify_standardNode .C4,
    satisfiesCondition_auxDimTwoNode .C3, satisfiesCondition_standardNode .C4,
    by rw [conditionOf_auxDimTwoNode, conditionOf_standardNode]; decide, ?_⟩
  intro n₀ m nodes 𝓦 𝓗
  have hcongr : ∀ {d₀ d : ℕ} (ns : Fin 1 → SisoNode d₀) (s : SisoNode d),
      HasFullRowRank (sisoAugmentedMatrix (replaceNode ns 0 s) 𝓦 𝓗) ↔
        HasFullRowRank (sisoAugmentedMatrix (fun _ : Fin 1 ↦ s) 𝓦 𝓗) := fun ns s ↦
    hasFullRowRank_sisoAugmentedMatrix_congr
      (fun i ↦ by rw [Fin.eq_zero i, replaceNodeDim_self])
      (fun i ↦ by have hi : i = 0 := Fin.eq_zero i; subst hi; simp) 𝓦 𝓗
  rw [areNodeEquivalentIn_def, hcongr, hcongr]
  have h3std : HasFullRowRank (sisoAugmentedMatrix (fun _ : Fin 1 ↦ auxDimTwoNode .C3) 𝓦 𝓗) ↔
      HasFullRowRank (sisoAugmentedMatrix (fun _ : Fin 1 ↦ standardNode .C3) 𝓦 𝓗) := by
    have heqv := areNodeEquivalentIn_standardNode (fun _ : Fin 1 ↦ isUnitStar_auxDimTwoNode .C3) 0
      (isUnitStar_auxDimTwoNode .C3) (hasFullRowRank_auxDimTwoNode .C3)
      (satisfiesCondition_auxDimTwoNode .C3) 𝓦 𝓗
    exact (areNodeEquivalentIn_self_left_iff _ _ _ _ _).mp heqv |>.trans (hcongr _ _)
  rw [h3std]
  by_cases hstar : ∃ j : Fin m, 𝓗 0 j = .star
  · rcases hstar with ⟨j₀, hj₀⟩
    have hb_entry : ∀ {d : ℕ} (s : SisoNode d) (r : Fin d),
        sisoAugmentedMatrix (fun _ : Fin 1 ↦ s) 𝓦 𝓗 ⟨0, r⟩ (Sum.inr j₀) = s.B r 0 * 𝓗 0 j₀ := by
      intro d s r
      rw [sisoAugmentedMatrix_eq, Matrix.fromCols_apply_inr, Matrix.mul_apply, Fin.sum_univ_one,
        sisoBlockB_eq]; rfl
    have hc3 : HasFullRowRank (sisoAugmentedMatrix (fun _ : Fin 1 ↦ standardNode .C3) 𝓦 𝓗) := by
      rw [hasFullRowRank_iff_forall_vecMul_eq_zero]; intro T hT z hz
      have hm := (mem_patternClass_iff.mp hT) ⟨0, 0⟩ (Sum.inr j₀)
      have hB0 : (standardNode .C3).B 0 0 = .star := rfl
      rw [hb_entry, hB0, hj₀, PatternEntry.star_mul, PatternEntry.matches_star] at hm
      have hcol := congr_fun hz (Sum.inr j₀)
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sigma, Fin.sum_univ_one, Pi.zero_apply]
        at hcol
      ext ⟨k, r⟩; rw [Fin.eq_zero k, Fin.eq_zero r]
      exact (mul_eq_zero.mp hcol).resolve_right hm
    have hc4 : HasFullRowRank (sisoAugmentedMatrix (fun _ : Fin 1 ↦ standardNode .C4) 𝓦 𝓗) := by
      rw [hasFullRowRank_iff_forall_vecMul_eq_zero]; intro T hT z hz
      have hm0 := (mem_patternClass_iff.mp hT) ⟨0, 0⟩ (Sum.inr j₀)
      have hm1 := (mem_patternClass_iff.mp hT) ⟨0, 1⟩ (Sum.inr j₀)
      have hB0 : (standardNode .C4).B 0 0 = .star := rfl
      have hB1 : (standardNode .C4).B 1 0 = 0 := rfl
      rw [hb_entry, hB0, hj₀, PatternEntry.star_mul, PatternEntry.matches_star] at hm0
      rw [hb_entry, hB1, zero_mul, PatternEntry.matches_zero] at hm1
      have hcolB := congr_fun hz (Sum.inr j₀)
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sigma, Fin.sum_univ_one, Fin.sum_univ_two,
        hm1, mul_zero, add_zero, Pi.zero_apply] at hcolB
      have hz0 : z ⟨0, 0⟩ = 0 := (mul_eq_zero.mp hcolB).resolve_right hm0
      have hmA := (mem_patternClass_iff.mp hT) ⟨0, 1⟩ (Sum.inl ⟨0, 0⟩)
      have ha10 : sisoAugmentedMatrix (fun _ : Fin 1 ↦ standardNode .C4) 𝓦 𝓗
          ⟨0, 1⟩ (Sum.inl ⟨0, 0⟩) = .star := by
        rw [sisoAugmentedMatrix_eq, Matrix.fromCols_apply_inl, Matrix.add_apply, Matrix.mul_apply,
          Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one, sisoBlockA_eq, sisoBlockB_eq]
        change (standardNode .C4).A 1 0 + (standardNode .C4).B 1 0 * 𝓦 0 0 * _ = .star
        have hA10 : (standardNode .C4).A 1 0 = .star := rfl
        have hB10 : (standardNode .C4).B 1 0 = 0 := rfl
        rw [hA10, hB10, zero_mul, zero_mul, add_zero]
      rw [ha10, PatternEntry.matches_star] at hmA
      have hcolA := congr_fun hz (Sum.inl ⟨0, 0⟩)
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sigma, Fin.sum_univ_one, Fin.sum_univ_two,
        hz0, zero_mul, zero_add, Pi.zero_apply] at hcolA
      have hz1 : z ⟨0, 1⟩ = 0 := (mul_eq_zero.mp hcolA).resolve_right hmA
      ext ⟨k, r⟩; rw [Fin.eq_zero k]; fin_cases r <;> assumption
    exact iff_of_true hc3 hc4
  · have h0mem : ∀ {d : ℕ} (s : SisoNode d),
        (0 : Matrix (Σ _ : Fin 1, Fin d) (Fin m) ℝ) ∈
          patternClass (sisoBlockB (fun _ : Fin 1 ↦ s) * 𝓗) := fun s ⟨k, r⟩ j ↦ by
      rw [Matrix.zero_apply, PatternEntry.matches_zero_right, Matrix.mul_apply, Fin.sum_univ_one]
      intro hmul
      exact hstar ⟨j, (PatternEntry.mul_eq_star_iff.mp hmul).2⟩
    rw [sisoAugmentedMatrix_eq, sisoAugmentedMatrix_eq,
      hasFullRowRank_fromCols_iff_left_of_zero_mem (h0mem (standardNode .C3)),
      hasFullRowRank_fromCols_iff_left_of_zero_mem (h0mem (standardNode .C4))]
    have hW : 𝓦 = Matrix.of ![![𝓦 0 0]] := by ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; rfl
    rw [hW]
    cases 𝓦 0 0 <;> simp only [hasFullRowRank_iff_rowDerivedSet_eq_univ] <;> decide

/-! ### 5. Fast single-graph classification via $G(\mathrm{col}(\mathcal{A}_k, \mathcal{C}_k))$ -/

/-- The stacked $(n + 1) \times n$ pattern matrix $\mathcal{T} = \mathrm{col}(\mathcal{A}_k,
\mathcal{C}_k)$ associated with a SISO node system. -/
def SisoNode.stackedGraphMatrix {n : ℕ} (sys : SisoNode n) :
    PatternMatrix (Fin (n + 1)) (Fin n) :=
  stackFinRows sys.A sys.C

lemma SisoNode.stackedGraphMatrix_def {n : ℕ} (sys : SisoNode n) :
    sys.stackedGraphMatrix = stackFinRows sys.A sys.C := rfl

lemma SisoNode.stackedGraphMatrix_apply_castSucc {n : ℕ} (sys : SisoNode n) (i j : Fin n) :
    sys.stackedGraphMatrix (Fin.castSucc i) j = sys.A i j :=
  stackFinRows_apply_castAdd sys.A sys.C i j

lemma SisoNode.stackedGraphMatrix_apply_last {n : ℕ} (sys : SisoNode n) (j : Fin n) :
    sys.stackedGraphMatrix (Fin.last n) j = sys.C 0 j :=
  stackFinRows_apply_natAdd sys.A sys.C 0 j

/-- Vertex index in `Fin (max (n + 1) n)` corresponding to state coordinate `j : Fin n` in
$G(\mathrm{col}(\mathcal{A}_k, \mathcal{C}_k))$. -/
def SisoNode.stateVertex {n : ℕ} (j : Fin n) : Fin (max (n + 1) n) :=
  ⟨j.1, lt_of_lt_of_le (Nat.lt_succ_of_lt j.2) (Nat.le_max_left (n + 1) n)⟩

/-- Vertex index in `Fin (max (n + 1) n)` corresponding to the output row $n + 1$ in
$G(\mathrm{col}(\mathcal{A}_k, \mathcal{C}_k))$. -/
def SisoNode.outputVertex (n : ℕ) : Fin (max (n + 1) n) :=
  ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_max_left (n + 1) n)⟩

@[simp] lemma SisoNode.stateVertex_val {n : ℕ} (j : Fin n) :
    (SisoNode.stateVertex j).1 = j.1 := rfl

@[simp] lemma SisoNode.outputVertex_val (n : ℕ) :
    (SisoNode.outputVertex n).1 = n := rfl

private def rowToGraphVtx {n : ℕ} (r : Fin (n + 1)) : Fin (max (n + 1) n) :=
  ⟨r.1, lt_of_lt_of_le r.2 (Nat.le_max_left (n + 1) n)⟩

private lemma mem_derivedSet_stacked_iff {n : ℕ} (sys : SisoNode n) (r : Fin (n + 1)) :
    rowToGraphVtx r ∈ derivedSet sys.stackedGraphMatrix ↔
      r ∈ rowDerivedSet sys.stackedGraphMatrix := by
  rw [mem_derivedSet_iff]; exact ⟨fun ⟨_, hr⟩ ↦ hr, fun hr ↦ ⟨r.2, hr⟩⟩

private lemma mem_derivedSetFrom_stacked_singleton_iff {n : ℕ} (sys : SisoNode n)
    {r r₀ : Fin (n + 1)} (hne : r ≠ r₀) :
    rowToGraphVtx r ∈ derivedSetFrom sys.stackedGraphMatrix
        (derivedSet sys.stackedGraphMatrix ∪ {rowToGraphVtx r₀}) ↔
      ⟨r, hne⟩ ∈ rowDerivedSet
        (Matrix.of fun (u : {x : Fin (n + 1) // x ≠ r₀}) c ↦ sys.stackedGraphMatrix u.1 c) := by
  rw [derivedSetFrom_union_derivedSet, mem_derivedSetFrom_iff]
  have hvne : rowToGraphVtx r ≠ rowToGraphVtx r₀ := fun hEq ↦
    hne (Fin.ext (congrArg (@Fin.val (max (n + 1) n)) hEq))
  have hfilt : (Finset.univ.filter fun x : Fin (n + 1) ↦
      ⟨x.1, lt_of_lt_of_le x.2 (Nat.le_max_left (n + 1) n)⟩ ∈ ({rowToGraphVtx r₀} : Finset _)) =
      {r₀} := by ext x; simp [rowToGraphVtx, Fin.ext_iff]
  rw [or_iff_right (Finset.notMem_singleton.mpr hvne), hfilt,
    ← mem_rowDerivedSetFrom_singleton_iff sys.stackedGraphMatrix hne]
  exact ⟨fun ⟨_, hr⟩ ↦ hr, fun hr ↦ ⟨r.2, hr⟩⟩

private def s1RowEquiv {n : ℕ} (idx : Fin n) :
    (Fin 1 ⊕ ({i : Fin n // i ≠ idx} ⊕ Fin 1)) ≃ Fin (n + 1) where
  toFun
    | Sum.inl _ => Fin.castSucc idx
    | Sum.inr (Sum.inl u) => Fin.castSucc u.1
    | Sum.inr (Sum.inr _) => Fin.last n
  invFun := Fin.lastCases (Sum.inr (Sum.inr 0))
    fun i ↦ if hi : i = idx then Sum.inl 0 else Sum.inr (Sum.inl ⟨i, hi⟩)
  left_inv := fun
    | Sum.inl a => by rw [Fin.eq_zero a]; simp
    | Sum.inr (Sum.inl ⟨i, hi⟩) => by simp [hi]
    | Sum.inr (Sum.inr b) => by rw [Fin.eq_zero b]; simp
  right_inv := Fin.lastCases (by simp) fun i ↦ by by_cases hi : i = idx <;> simp [hi]

private def s3RowEquiv (n : ℕ) : (Fin 1 ⊕ Fin n) ≃ Fin (n + 1) where
  toFun | Sum.inl _ => Fin.last n | Sum.inr i => Fin.castSucc i
  invFun := Fin.lastCases (Sum.inl 0) Sum.inr
  left_inv := fun | Sum.inl a => by rw [Fin.eq_zero a]; simp | Sum.inr i => by simp
  right_inv := Fin.lastCases (by simp) fun i ↦ by simp

private def s2RowEquiv {n : ℕ} (idx : Fin n) :
    (Fin 1 ⊕ {i : Fin n // i ≠ idx}) ≃ {x : Fin (n + 1) // x ≠ Fin.last n} where
  toFun
    | Sum.inl _ => ⟨Fin.castSucc idx, Fin.castSucc_ne_last idx⟩
    | Sum.inr u => ⟨Fin.castSucc u.1, Fin.castSucc_ne_last u.1⟩
  invFun x :=
    let i : Fin n := ⟨x.1.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ x.1.2)
      (fun hEq ↦ x.2 (Fin.ext hEq))⟩
    if hi : i = idx then Sum.inl 0 else Sum.inr ⟨i, hi⟩
  left_inv := fun | Sum.inl a => by rw [Fin.eq_zero a]; simp | Sum.inr ⟨i, hi⟩ => by simp [hi]
  right_inv := fun ⟨x, _⟩ ↦ by
    dsimp only; split_ifs with hi
    · exact Subtype.ext (Fin.ext (congrArg Fin.val hi).symm)
    · rfl

private def s4RowEquiv {n : ℕ} (idx : Fin n) :
    (Fin 1 ⊕ {i : Fin n // i ≠ idx}) ≃ {x : Fin (n + 1) // x ≠ Fin.castSucc idx} where
  toFun
    | Sum.inl _ => ⟨Fin.last n, (Fin.castSucc_ne_last idx).symm⟩
    | Sum.inr u => ⟨Fin.castSucc u.1, fun hEq ↦ u.2 (Fin.castSucc_inj.mp hEq)⟩
  invFun x :=
    if hlast : x.1 = Fin.last n then Sum.inl 0
    else Sum.inr ⟨⟨x.1.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ x.1.2)
      (fun hEq ↦ hlast (Fin.ext hEq))⟩,
      fun hEq ↦ x.2 (Fin.ext (by simpa using congrArg Fin.val hEq))⟩
  left_inv := fun
    | Sum.inl a => by rw [Fin.eq_zero a]; simp
    | Sum.inr ⟨i, _⟩ => by simp [Fin.castSucc_ne_last i]
  right_inv := fun ⟨x, _⟩ ↦ by
    dsimp only; split_ifs with hlast
    · subst hlast; rfl
    · rfl

/-- Graph-theoretic characterization of `(S1)` on $G(\mathrm{col}(\mathcal{A}_k, \mathcal{C}_k))$:
property `(S1)` holds if and only if the input state vertex lies in the derived set
`derivedSet sys.stackedGraphMatrix`. -/
theorem SisoNode.satisfiesS1_iff_mem_derivedSet {n : ℕ} (sys : SisoNode n) (h : sys.IsUnitStar) :
    sys.SatisfiesS1 h ↔
      SisoNode.stateVertex (sys.inputIdx h) ∈ derivedSet sys.stackedGraphMatrix := by
  change sys.SatisfiesS1 h ↔
    rowToGraphVtx (Fin.castSucc (sys.inputIdx h)) ∈ derivedSet sys.stackedGraphMatrix
  rw [mem_derivedSet_stacked_iff, sys.satisfiesS1_def, isPatternIndependent_iff_mem_rowDerivedSet]
  have hsub : sys.stackedGraphMatrix.submatrix (s1RowEquiv (sys.inputIdx h)) id =
      Matrix.fromRows (sys.inputRow h) (Matrix.fromRows (sys.otherRows h) sys.C) := by
    ext (a | (u | b)) j
    · rw [Fin.eq_zero a]; exact sys.stackedGraphMatrix_apply_castSucc (sys.inputIdx h) j
    · exact sys.stackedGraphMatrix_apply_castSucc u.1 j
    · rw [Fin.eq_zero b]; exact sys.stackedGraphMatrix_apply_last j
  rw [← hsub]
  exact mem_rowDerivedSet_submatrix_iff (s1RowEquiv (sys.inputIdx h)) (Equiv.refl (Fin n))
    sys.stackedGraphMatrix (Sum.inl 0)

/-- Graph-theoretic characterization of `(S3)` on $G(\mathrm{col}(\mathcal{A}_k, \mathcal{C}_k))$:
property `(S3)` holds if and only if the output vertex $n + 1$ lies in the derived set
`derivedSet sys.stackedGraphMatrix`. -/
theorem SisoNode.satisfiesS3_iff_mem_derivedSet {n : ℕ} (sys : SisoNode n) (h : sys.IsUnitStar) :
    sys.SatisfiesS3 h ↔
      SisoNode.outputVertex n ∈ derivedSet sys.stackedGraphMatrix := by
  change sys.SatisfiesS3 h ↔ rowToGraphVtx (Fin.last n) ∈ derivedSet sys.stackedGraphMatrix
  rw [mem_derivedSet_stacked_iff, sys.satisfiesS3_iff, isPatternIndependent_iff_mem_rowDerivedSet]
  have hsub : sys.stackedGraphMatrix.submatrix (s3RowEquiv n) id =
      Matrix.fromRows sys.C sys.A := by
    ext (a | i) j
    · rw [Fin.eq_zero a]; exact sys.stackedGraphMatrix_apply_last j
    · exact sys.stackedGraphMatrix_apply_castSucc i j
  rw [← hsub]
  exact mem_rowDerivedSet_submatrix_iff (s3RowEquiv n) (Equiv.refl (Fin n))
    sys.stackedGraphMatrix (Sum.inl 0)

/-- Graph-theoretic characterization of `(S2)` on $G(\mathrm{col}(\mathcal{A}_k, \mathcal{C}_k))$:
property `(S2)` holds if and only if the input state vertex lies in the color-change closure
starting from `derivedSet sys.stackedGraphMatrix ∪ {outputVertex n}`. -/
theorem SisoNode.satisfiesS2_iff_mem_derivedSetFrom {n : ℕ} (sys : SisoNode n)
    (h : sys.IsUnitStar) :
    sys.SatisfiesS2 h ↔
      SisoNode.stateVertex (sys.inputIdx h) ∈
        derivedSetFrom sys.stackedGraphMatrix
          (derivedSet sys.stackedGraphMatrix ∪ {SisoNode.outputVertex n}) := by
  change sys.SatisfiesS2 h ↔
    rowToGraphVtx (Fin.castSucc (sys.inputIdx h)) ∈
      derivedSetFrom sys.stackedGraphMatrix
        (derivedSet sys.stackedGraphMatrix ∪ {rowToGraphVtx (Fin.last n)})
  rw [mem_derivedSetFrom_stacked_singleton_iff sys (Fin.castSucc_ne_last (sys.inputIdx h)),
    sys.satisfiesS2_def, isPatternIndependent_iff_mem_rowDerivedSet]
  let 𝓣_del : PatternMatrix {x : Fin (n + 1) // x ≠ Fin.last n} (Fin n) :=
    Matrix.of fun u c ↦ sys.stackedGraphMatrix u.1 c
  have hsub : 𝓣_del.submatrix (s2RowEquiv (sys.inputIdx h)) id =
      Matrix.fromRows (sys.inputRow h) (sys.otherRows h) := by
    ext (a | u) j
    · rw [Fin.eq_zero a]; exact sys.stackedGraphMatrix_apply_castSucc (sys.inputIdx h) j
    · exact sys.stackedGraphMatrix_apply_castSucc u.1 j
  rw [← hsub]
  exact mem_rowDerivedSet_submatrix_iff (s2RowEquiv (sys.inputIdx h)) (Equiv.refl (Fin n))
    𝓣_del (Sum.inl 0)

/-- Graph-theoretic characterization of `(S4)` on $G(\mathrm{col}(\mathcal{A}_k, \mathcal{C}_k))$:
property `(S4)` holds if and only if the output vertex $n + 1$ lies in the color-change closure
starting from `derivedSet sys.stackedGraphMatrix ∪ {stateVertex (sys.inputIdx h)}`. -/
theorem SisoNode.satisfiesS4_iff_mem_derivedSetFrom {n : ℕ} (sys : SisoNode n)
    (h : sys.IsUnitStar) :
    sys.SatisfiesS4 h ↔
      SisoNode.outputVertex n ∈
        derivedSetFrom sys.stackedGraphMatrix
          (derivedSet sys.stackedGraphMatrix ∪ {SisoNode.stateVertex (sys.inputIdx h)}) := by
  change sys.SatisfiesS4 h ↔
    rowToGraphVtx (Fin.last n) ∈
      derivedSetFrom sys.stackedGraphMatrix
        (derivedSet sys.stackedGraphMatrix ∪ {rowToGraphVtx (Fin.castSucc (sys.inputIdx h))})
  rw [mem_derivedSetFrom_stacked_singleton_iff sys (Fin.castSucc_ne_last (sys.inputIdx h)).symm,
    sys.satisfiesS4_def, isPatternIndependent_iff_mem_rowDerivedSet]
  let 𝓣_del : PatternMatrix {x : Fin (n + 1) // x ≠ Fin.castSucc (sys.inputIdx h)} (Fin n) :=
    Matrix.of fun u c ↦ sys.stackedGraphMatrix u.1 c
  have hsub : 𝓣_del.submatrix (s4RowEquiv (sys.inputIdx h)) id =
      Matrix.fromRows sys.C (sys.otherRows h) := by
    ext (a | u) j
    · rw [Fin.eq_zero a]; exact sys.stackedGraphMatrix_apply_last j
    · exact sys.stackedGraphMatrix_apply_castSucc u.1 j
  rw [← hsub]
  exact mem_rowDerivedSet_submatrix_iff (s4RowEquiv (sys.inputIdx h)) (Equiv.refl (Fin n))
    𝓣_del (Sum.inl 0)

/-- Computable single-graph classifier determining which condition `(C1)`–`(C6)` holds for a SISO
node system `sys` with input $\ast$-index `j_k` by reusing the derived set of
$G(\mathrm{col}(\mathcal{A}_k, \mathcal{C}_k))$. -/
def SisoNode.fastClassify {n : ℕ} (sys : SisoNode n) (j_k : Fin n) : NodeCondition :=
  let S := derivedSet sys.stackedGraphMatrix
  let v_in := SisoNode.stateVertex j_k
  let v_out := SisoNode.outputVertex n
  if v_in ∈ S then .C1
  else if v_out ∈ S then .C2
  else
    let S' := derivedSetFrom sys.stackedGraphMatrix (S ∪ {v_out})
    let S'' := derivedSetFrom sys.stackedGraphMatrix (S ∪ {v_in})
    if v_in ∈ S' then
      if v_out ∈ S'' then .C3 else .C4
    else
      if v_out ∈ S'' then .C5 else .C6

/-- The computable single-graph classifier `SisoNode.fastClassify` agrees with
`SisoNode.conditionOf` on every single-$\ast$ SISO node system with full row rank of
$[\mathcal{A}_k\;\mathcal{B}_k]$. -/
theorem SisoNode.fastClassify_eq_conditionOf {n : ℕ} (sys : SisoNode n)
    (h : sys.IsUnitStar) (hrank : HasFullRowRank (Matrix.fromCols sys.A sys.B)) :
    sys.fastClassify (sys.inputIdx h) = sys.conditionOf h hrank := by
  symm; rw [sys.conditionOf_eq_iff h hrank]
  dsimp only [SisoNode.fastClassify]
  split_ifs with h1 h3 h2 h4 h4'
  · exact (sys.satisfiesS1_iff_mem_derivedSet h).mpr h1
  · exact (sys.satisfiesS3_iff_mem_derivedSet h).mpr h3
  · exact ⟨(sys.satisfiesS2_iff_mem_derivedSetFrom h).mpr h2,
      (sys.satisfiesS4_iff_mem_derivedSetFrom h).mpr h4⟩
  · exact ⟨(sys.satisfiesS2_iff_mem_derivedSetFrom h).mpr h2,
      (sys.satisfiesS1_iff_mem_derivedSet h).not.mpr h1,
      (sys.satisfiesS4_iff_mem_derivedSetFrom h).not.mpr h4⟩
  · exact ⟨(sys.satisfiesS4_iff_mem_derivedSetFrom h).mpr h4',
      (sys.satisfiesS2_iff_mem_derivedSetFrom h).not.mpr h2,
      (sys.satisfiesS3_iff_mem_derivedSet h).not.mpr h3⟩
  · exact ⟨(sys.satisfiesS2_iff_mem_derivedSetFrom h).not.mpr h2,
      (sys.satisfiesS4_iff_mem_derivedSetFrom h).not.mpr h4'⟩

end Papers.arxiv_2012_09087
