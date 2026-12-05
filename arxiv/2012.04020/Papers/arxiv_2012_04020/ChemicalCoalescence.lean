/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xandru Mifsud, "λ–Core distance
   partitions", arXiv:2012.04020, https://arxiv.org/abs/2012.04020, DOI:
   https://doi.org/10.1016/j.laa.2020.12.012. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Gluing
public import Papers.arxiv_2012_04020.SingularGraphs

/-!
# Applications: Hückel Hamiltonians and Vertex Coalescence

Formalization of Section 4.2 (`Chemical Considerations`) of `arXiv:2012.04020`: Hückel
Hamiltonians $\mathbf{H}(\alpha, \beta) = \alpha \mathbf{I} + \beta \mathbf{A}$, core-vertex
deletion nullity drop, single-vertex coalescence $H_1 \circ H_2$, the mediant inequality,
counterexample (`slimFiveGraph` with `pathGraph 3`), and sharp repaired entropy bounds.

## Main declarations

- **Hückel Hamiltonian**: `huckelMatrix` (`univEigenspace_huckelMatrix_eq`,
  `isRoot_huckelMatrix_iff`, `coreVertices_huckelMatrix_eq`, `cdpFinpartition_huckelMatrix_eq`,
  `cdpEntropy_huckelMatrix_eq`).
- **Vertex coalescence**: `vertexCoalesce`, `extendZero`, `nullity_induce_ne_of_isCoreVertex`,
  `nullity_vertexCoalesce`, `coreVertices_vertexCoalesce`, `ncard_coreVertices_vertexCoalesce`,
  `isSlimGraph_vertexCoalesce`, `cdpEntropy_vertexCoalesce_eq_lowerBound`.
- **Example & sharp repairs**: `mediant_lt_coalesce`, `slimFiveGraph`,
  `coalesce_slimFive_pathThree_counterexample`, `min_cdpEntropy_lt_vertexCoalesce`,
  `cdpEntropy_vertexCoalesce_between_of_le_half`, `cdpEntropy_vertexCoalesce_between_of_half_le`.

## Source correspondence

`main.tex` §4.2 (ll. 352–367): `huckelMatrix`, `vertexCoalesce`,
`nullity_vertexCoalesce`, `isSlimGraph_vertexCoalesce`, `mediant_lt_coalesce`.

## Formalization Notes

In §4.2 (`Example`, ll. 362–364), `k₁/n₁ < (k₁+k₂-1)/(n₁+n₂-1) < k₂/n₂` does not place
`I_0(H₁ ∘ H₂)` between `I_0(H₁)` and `I_0(H₂)` (`coalesce_slimFive_pathThree_counterexample`:
`I_0(P₃) < I_0(H₁) < I_0(H₁ ∘ H₂)`); repaired by `min_cdpEntropy_lt_vertexCoalesce`,
`cdpEntropy_vertexCoalesce_between_of_le_half`, and `cdpEntropy_vertexCoalesce_between_of_half_le`.
-/

@[expose] public section

namespace Papers.arxiv_2012_04020

open SimpleGraph Matrix Finpartition InformationTheory

open scoped BigOperators Matrix Polynomial

/-! ### 2. Hückel Hamiltonian and Vertex Coalescence (Section 4.2) -/

section HuckelHamiltonian

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **Hückel Hamiltonian** `H(α, β) = α I + β A` of `G`, i.e. `G.univAdjMatrix β 0 α 0`. -/
def huckelMatrix (G : SimpleGraph V) (α β : ℝ) [DecidableRel G.Adj] : Matrix V V ℝ :=
  (univAdjMatrix G) β 0 α 0

/-- Definitional expansion of `huckelMatrix`. -/
theorem huckelMatrix_def (G : SimpleGraph V) (α β : ℝ) [DecidableRel G.Adj] :
    (huckelMatrix G) α β = (univAdjMatrix G) β 0 α 0 := rfl

/-- Explicit expansion `G.huckelMatrix α β = α • 1 + β • G.adjMatrix ℝ`. -/
theorem huckelMatrix_eq (G : SimpleGraph V) (α β : ℝ) [DecidableRel G.Adj] :
    (huckelMatrix G) α β = α • (1 : Matrix V V ℝ) + β • G.adjMatrix ℝ := by
  rw [huckelMatrix_def, (univAdjMatrix_def G)]; simp [add_comm]

/-- The Hückel Hamiltonian `G.huckelMatrix α β` commutes with `G.adjMatrix ℝ`. -/
theorem commute_huckelMatrix_adjMatrix (G : SimpleGraph V) (α β : ℝ) [DecidableRel G.Adj] :
    Commute ((huckelMatrix G) α β) (G.adjMatrix ℝ) := by
  rw [Commute, SemiconjBy, huckelMatrix_eq, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]

/-- For `β ≠ 0`, the `(α + β * lam)`-eigenspace of `H(α, β)` equals the `lam`-eigenspace of
`A(G)`. -/
theorem univEigenspace_huckelMatrix_eq (G : SimpleGraph V) (α : ℝ) {β : ℝ} (hβ : β ≠ 0)
    (lam : ℝ) [DecidableRel G.Adj] :
    (univEigenspace G) β 0 α 0 (α + β * lam) = (univEigenspace G) 1 0 0 0 lam := by
  ext x; rw [mem_univEigenspace_iff, mem_univEigenspace_iff, univAdjMatrix_adj, ← huckelMatrix_def,
    huckelMatrix_eq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    add_smul, mul_smul, add_right_inj, smul_right_inj hβ]

/-- For `β ≠ 0`, `α + β * lam` is a root of `(G.huckelMatrix α β).charpoly` iff `lam` is a root
of `(G.adjMatrix ℝ).charpoly`. -/
theorem isRoot_huckelMatrix_iff (G : SimpleGraph V) (α : ℝ) {β : ℝ} (hβ : β ≠ 0) (lam : ℝ)
    [DecidableRel G.Adj] :
    ((huckelMatrix G) α β).charpoly.IsRoot (α + β * lam) ↔ (G.adjMatrix ℝ).charpoly.IsRoot lam := by
  rw [huckelMatrix_def, ← (univAdjMatrix_adj G), charpoly_univAdjMatrix_isRoot_iff_exists_mulVec_eq,
    charpoly_univAdjMatrix_isRoot_iff_exists_mulVec_eq]
  simp only [← mem_univEigenspace_iff, (univEigenspace_huckelMatrix_eq G) α hβ lam]

/-- For `β ≠ 0`, the `(α + β * lam)`-core vertices for `H(α, β)` equal `G.coreVertices 1 0 0 0 lam`.
-/
theorem coreVertices_huckelMatrix_eq (G : SimpleGraph V) (α : ℝ) {β : ℝ} (hβ : β ≠ 0) (lam : ℝ)
    [DecidableRel G.Adj] :
    (coreVertices G) β 0 α 0 (α + β * lam) = (coreVertices G) 1 0 0 0 lam := by
  ext v; simp only [mem_coreVertices_iff, isCoreVertex_iff_mem_univEigenspace,
    (univEigenspace_huckelMatrix_eq G) α hβ lam]

private lemma coreDist_huckelMatrix_eq (G : SimpleGraph V) (α : ℝ) {β : ℝ} (hβ : β ≠ 0) (lam : ℝ)
    [DecidableRel G.Adj] (v : V) :
    (coreDist G) β 0 α 0 (α + β * lam) v = (coreDist G) 1 0 0 0 lam v := by
  simp only [coreDist_def, (coreVertices_huckelMatrix_eq G) α hβ lam]

/-- For `β ≠ 0`, the `(α + β * lam)`-CDP of `H(α, β)` coincides with the `lam`-CDP of `A(G)`. -/
theorem cdpFinpartition_huckelMatrix_eq (G : SimpleGraph V) (α : ℝ) {β : ℝ} (hβ : β ≠ 0)
    (lam : ℝ) [DecidableRel G.Adj] :
    (cdpFinpartition G) β 0 α 0 (α + β * lam) = (cdpFinpartition G) 1 0 0 0 lam := by
  rw [cdpFinpartition_def, cdpFinpartition_def, show (coreDistSetoid G) β 0 α 0 (α + β * lam) =
      (coreDistSetoid G) 1 0 0 0 lam by
    ext u v; simp [coreDistSetoid_iff, (coreDist_huckelMatrix_eq G) α hβ lam]]

/-- For `β ≠ 0`, the `(α + β * lam)`-CDP entropy of `H(α, β)` equals `G.cdpEntropy 1 0 0 0 lam`.
-/
theorem cdpEntropy_huckelMatrix_eq (G : SimpleGraph V) (α : ℝ) {β : ℝ} (hβ : β ≠ 0) (lam : ℝ)
    [DecidableRel G.Adj] :
    (cdpEntropy G) β 0 α 0 (α + β * lam) = (cdpEntropy G) 1 0 0 0 lam := by
  let e : Fin ((maxCoreDist G) β 0 α 0 (α + β * lam) + 1) ≃
      Fin ((maxCoreDist G) 1 0 0 0 lam + 1) := finCongr (by
    rw [maxCoreDist_def, maxCoreDist_def]; congr 2; funext v
    exact (coreDist_huckelMatrix_eq G) α hβ lam v)
  rw [cdpEntropy_def, cdpEntropy_def, ← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (cdpLayerFinset G) β 0 α 0 (α + β * lam) (e.symm i) = (cdpLayerFinset G) 1 0 0 0 lam i by
    ext v; simp [mem_cdpLayerFinset_iff, (coreDist_huckelMatrix_eq G) α hβ lam, e]]

/-- Base-`b` version of `cdpEntropy_huckelMatrix_eq`. -/
theorem cdpEntropyBase_huckelMatrix_eq (G : SimpleGraph V) (α : ℝ) {β : ℝ} (hβ : β ≠ 0)
    (lam b : ℝ) [DecidableRel G.Adj] : (cdpEntropyBase G) β 0 α 0 (α + β * lam) b =
      (cdpEntropyBase G) 1 0 0 0 lam b := by
  rw [cdpEntropyBase_def, cdpEntropyBase_def, (cdpEntropy_huckelMatrix_eq G) α hβ lam]

end HuckelHamiltonian

section VertexCoalesce

variable {V₁ V₂ : Type*}

/-- Canonical isomorphism between single-vertex induced subgraphs `{v₁}` of `G₁` and `{v₂}` of
`G₂`. -/
def singleVertexGlueIso (G₁ : SimpleGraph V₁) (v₁ : V₁) (G₂ : SimpleGraph V₂) (v₂ : V₂) :
    G₁.induce ({v₁} : Set V₁) ≃g G₂.induce ({v₂} : Set V₂) where
  toFun _ := ⟨v₂, Set.mem_singleton v₂⟩; invFun _ := ⟨v₁, Set.mem_singleton v₁⟩
  left_inv x := Subtype.ext x.2.symm; right_inv y := Subtype.ext y.2.symm
  map_rel_iff' {x y} := by rw [Subtype.ext ((x.2 : x.1 = v₁).trans (y.2 : y.1 = v₁).symm)]; simp

@[simp, grind =] theorem singleVertexGlueIso_apply (G₁ : SimpleGraph V₁) (v₁ : V₁)
    (G₂ : SimpleGraph V₂) (v₂ : V₂) (x : ({v₁} : Set V₁)) :
    (singleVertexGlueIso G₁ v₁ G₂ v₂ x : V₂) = v₂ := rfl

@[simp, grind =] theorem singleVertexGlueIso_symm_apply (G₁ : SimpleGraph V₁) (v₁ : V₁)
    (G₂ : SimpleGraph V₂) (v₂ : V₂) (y : ({v₂} : Set V₂)) :
    ((singleVertexGlueIso G₁ v₁ G₂ v₂).symm y : V₁) = v₁ := rfl

/-- The **vertex coalescence** `H₁ ∘ H₂` obtained by gluing `G₁` at `v₁` and `G₂` at `v₂` via
`SimpleGraph.glue`. -/
def vertexCoalesce (G₁ : SimpleGraph V₁) (v₁ : V₁) (G₂ : SimpleGraph V₂) (v₂ : V₂) :
    SimpleGraph (GluingVertex (singleVertexGlueIso G₁ v₁ G₂ v₂)) :=
  glue (singleVertexGlueIso G₁ v₁ G₂ v₂)

/-- Definitional expansion of `vertexCoalesce`. -/
theorem vertexCoalesce_def (G₁ : SimpleGraph V₁) (v₁ : V₁) (G₂ : SimpleGraph V₂) (v₂ : V₂) :
    (vertexCoalesce G₁) v₁ G₂ v₂ = glue (singleVertexGlueIso G₁ v₁ G₂ v₂) := rfl

/-- Decidability of the single-vertex gluing equivalence relation. -/
instance instDecidableRelSingleVertexGluingSetoid (G₁ : SimpleGraph V₁) (v₁ : V₁)
    (G₂ : SimpleGraph V₂) (v₂ : V₂) [DecidableEq V₁] [DecidableEq V₂] :
    DecidableRel (gluingSetoid (singleVertexGlueIso G₁ v₁ G₂ v₂)).r
  | .inl a₁, .inl a₂ => decidable_of_iff (a₁ = a₂) (gluingSetoid_inl_inl _ a₁ a₂).symm
  | .inr b₁, .inr b₂ => decidable_of_iff (b₁ = b₂) (gluingSetoid_inr_inr _ b₁ b₂).symm
  | .inl _, .inr b => decidable_of_iff (_ = v₁ ∧ b = v₂)
      ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2, Subtype.ext (by simp [h2])⟩, fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩
  | .inr b, .inl _ => decidable_of_iff (_ = v₁ ∧ b = v₂)
      ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2, Subtype.ext (by simp [h2])⟩, fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩

/-- Computable vertex equivalence
`GluingVertex (singleVertexGlueIso G₁ v₁ G₂ v₂) ≃ V₁ ⊕ {b : V₂ // b ≠ v₂}`. -/
def vertexCoalesceEquivSum (G₁ : SimpleGraph V₁) (v₁ : V₁) (G₂ : SimpleGraph V₂) (v₂ : V₂)
    [DecidableEq V₂] :
    GluingVertex (singleVertexGlueIso G₁ v₁ G₂ v₂) ≃ V₁ ⊕ {b : V₂ // b ≠ v₂} where
  toFun := Quotient.lift
    (fun | .inl a => .inl a | .inr b => if hb : b = v₂ then .inl v₁ else .inr ⟨b, hb⟩)
    (by rintro (a₁ | b₁) (a₂ | b₂) h
        · simp only [gluingSetoid_inl_inl] at h; rw [h]
        · obtain ⟨ha, hb, _⟩ := h; simp [show a₁ = v₁ from ha, show b₂ = v₂ from hb]
        · obtain ⟨ha, hb, _⟩ := h; simp [show a₂ = v₁ from ha, show b₁ = v₂ from hb]
        · simp only [gluingSetoid_inr_inr] at h; rw [h])
  invFun | .inl a => gluingInl _ a | .inr b => gluingInr _ b.1
  left_inv u := Quotient.inductionOn u fun x ↦ by
    rcases x with a | b
    · rfl
    · have hgl := gluingInl_apply_eq_gluingInr (singleVertexGlueIso G₁ v₁ G₂ v₂) ⟨v₁, rfl⟩
      simp only [singleVertexGlueIso_apply] at hgl
      by_cases hb : b = v₂
      · subst hb; rw [Quotient.lift_mk]; simp only [↓reduceDIte]; exact hgl
      · rw [Quotient.lift_mk]; simp only [hb, ↓reduceDIte]; rw [gluingInr_def]
  right_inv x := by
    rcases x with a | ⟨b, hb⟩
    · rfl
    · dsimp only; rw [gluingInr_def, Quotient.lift_mk]; simp [hb]

@[simp, grind =] theorem vertexCoalesceEquivSum_inl (G₁ : SimpleGraph V₁) (v₁ : V₁)
    (G₂ : SimpleGraph V₂) (v₂ : V₂) [DecidableEq V₂] (a : V₁) :
    vertexCoalesceEquivSum G₁ v₁ G₂ v₂ (gluingInl _ a) = .inl a := rfl
@[simp, grind =] theorem vertexCoalesceEquivSum_inr_eq (G₁ : SimpleGraph V₁) (v₁ : V₁)
    (G₂ : SimpleGraph V₂) (v₂ : V₂) [DecidableEq V₂] :
    vertexCoalesceEquivSum G₁ v₁ G₂ v₂ (gluingInr _ v₂) = .inl v₁ := by
  dsimp [vertexCoalesceEquivSum]; rw [gluingInr_def, Quotient.lift_mk]; simp
@[simp, grind =] theorem vertexCoalesceEquivSum_inr_ne (G₁ : SimpleGraph V₁) (v₁ : V₁)
    (G₂ : SimpleGraph V₂) (v₂ : V₂) [DecidableEq V₂] {b : V₂} (hb : b ≠ v₂) :
    vertexCoalesceEquivSum G₁ v₁ G₂ v₂ (gluingInr _ b) = .inr ⟨b, hb⟩ := by
  dsimp [vertexCoalesceEquivSum]; rw [gluingInr_def, Quotient.lift_mk]; simp [hb]
@[simp, grind =] theorem vertexCoalesceEquivSum_symm_inl (G₁ : SimpleGraph V₁) (v₁ : V₁)
    (G₂ : SimpleGraph V₂) (v₂ : V₂) [DecidableEq V₂] (a : V₁) :
    (vertexCoalesceEquivSum G₁ v₁ G₂ v₂).symm (.inl a) = gluingInl _ a := rfl
@[simp, grind =] theorem vertexCoalesceEquivSum_symm_inr (G₁ : SimpleGraph V₁) (v₁ : V₁)
    (G₂ : SimpleGraph V₂) (v₂ : V₂) [DecidableEq V₂] (b : {b : V₂ // b ≠ v₂}) :
    (vertexCoalesceEquivSum G₁ v₁ G₂ v₂).symm (.inr b) = gluingInr _ b.1 := rfl

/-- Fintype instance on `GluingVertex (singleVertexGlueIso G₁ v₁ G₂ v₂)`. -/
instance instFintypeGluingVertexSingleVertex (G₁ : SimpleGraph V₁) (v₁ : V₁)
    (G₂ : SimpleGraph V₂) (v₂ : V₂) [Fintype V₁] [Fintype V₂] [DecidableEq V₂] :
    Fintype (GluingVertex (singleVertexGlueIso G₁ v₁ G₂ v₂)) :=
  Fintype.ofEquiv _ (vertexCoalesceEquivSum G₁ v₁ G₂ v₂).symm

/-- Adjacency predicate on `V₁ ⊕ {b : V₂ // b ≠ v₂}` induced by `vertexCoalesce`. -/
def coalesceSumAdj (G₁ : SimpleGraph V₁) (v₁ : V₁) (G₂ : SimpleGraph V₂) (v₂ : V₂) :
    V₁ ⊕ {b : V₂ // b ≠ v₂} → V₁ ⊕ {b : V₂ // b ≠ v₂} → Prop
  | .inl a₁, .inl a₂ => G₁.Adj a₁ a₂ | .inr b₁, .inr b₂ => G₂.Adj b₁.1 b₂.1
  | .inl a, .inr b => a = v₁ ∧ G₂.Adj v₂ b.1 | .inr b, .inl a => a = v₁ ∧ G₂.Adj b.1 v₂

@[simp] theorem coalesceSumAdj_inl_inl (G₁ : SimpleGraph V₁) (v₁ : V₁) (G₂ : SimpleGraph V₂)
    (v₂ : V₂) (a₁ a₂ : V₁) :
    coalesceSumAdj G₁ v₁ G₂ v₂ (.inl a₁) (.inl a₂) ↔ G₁.Adj a₁ a₂ := Iff.rfl
@[simp] theorem coalesceSumAdj_inr_inr (G₁ : SimpleGraph V₁) (v₁ : V₁) (G₂ : SimpleGraph V₂)
    (v₂ : V₂) (b₁ b₂ : {b : V₂ // b ≠ v₂}) :
    coalesceSumAdj G₁ v₁ G₂ v₂ (.inr b₁) (.inr b₂) ↔ G₂.Adj b₁.1 b₂.1 := Iff.rfl
@[simp] theorem coalesceSumAdj_inl_inr (G₁ : SimpleGraph V₁) (v₁ : V₁) (G₂ : SimpleGraph V₂)
    (v₂ : V₂) (a : V₁) (b : {b : V₂ // b ≠ v₂}) :
    coalesceSumAdj G₁ v₁ G₂ v₂ (.inl a) (.inr b) ↔ a = v₁ ∧ G₂.Adj v₂ b.1 := Iff.rfl
@[simp] theorem coalesceSumAdj_inr_inl (G₁ : SimpleGraph V₁) (v₁ : V₁) (G₂ : SimpleGraph V₂)
    (v₂ : V₂) (b : {b : V₂ // b ≠ v₂}) (a : V₁) :
    coalesceSumAdj G₁ v₁ G₂ v₂ (.inr b) (.inl a) ↔ a = v₁ ∧ G₂.Adj b.1 v₂ := Iff.rfl

private lemma glue_adj_inl_inr_iff (G₁ : SimpleGraph V₁) (v₁ : V₁) (G₂ : SimpleGraph V₂)
    (v₂ : V₂) {a₁ : V₁} {b₂ : {b : V₂ // b ≠ v₂}} :
    (glue (singleVertexGlueIso G₁ v₁ G₂ v₂)).Adj (gluingInl _ a₁) (gluingInr _ b₂.1) ↔
      a₁ = v₁ ∧ G₂.Adj v₂ b₂.1 := by
  let φ := singleVertexGlueIso G₁ v₁ G₂ v₂
  have hv := gluingInl_apply_eq_gluingInr φ ⟨v₁, rfl⟩
  simp only [φ, singleVertexGlueIso_apply] at hv
  by_cases ha : a₁ = v₁
  · subst ha; rw [hv, glue_adj_inr_inr]; simp
  · exact ⟨fun h ↦ absurd h (not_glue_adj_inl_inr φ (by simpa using ha) (by simpa using b₂.2)),
      fun ⟨h, _⟩ ↦ absurd h ha⟩

/-- Adjacency in `G₁.vertexCoalesce v₁ G₂ v₂` transferred via `vertexCoalesceEquivSum`. -/
theorem coalesceSumAdj_iff (G₁ : SimpleGraph V₁) (v₁ : V₁) (G₂ : SimpleGraph V₂) (v₂ : V₂)
    [DecidableEq V₂] (u w : GluingVertex (singleVertexGlueIso G₁ v₁ G₂ v₂)) :
    ((vertexCoalesce G₁) v₁ G₂ v₂).Adj u w ↔ coalesceSumAdj G₁ v₁ G₂ v₂
        (vertexCoalesceEquivSum G₁ v₁ G₂ v₂ u) (vertexCoalesceEquivSum G₁ v₁ G₂ v₂ w) := by
  let φ := singleVertexGlueIso G₁ v₁ G₂ v₂; let e := vertexCoalesceEquivSum G₁ v₁ G₂ v₂
  obtain ⟨x, rfl⟩ := e.symm.surjective u; obtain ⟨y, rfl⟩ := e.symm.surjective w
  dsimp only [e]; simp only [Equiv.apply_symm_apply]
  rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂
  · exact glue_adj_inl_inl φ a₁ a₂
  · exact glue_adj_inl_inr_iff G₁ v₁ G₂ v₂
  · rw [adj_comm, coalesceSumAdj_inr_inl, adj_comm (G := G₂),
      ← coalesceSumAdj_inl_inr G₁ v₁ G₂ v₂ a₂ b₁]
    exact glue_adj_inl_inr_iff G₁ v₁ G₂ v₂
  · exact glue_adj_inr_inr φ b₁.1 b₂.1

/-- Decidability of `coalesceSumAdj`. -/
instance instDecidableRelCoalesceSumAdj (G₁ : SimpleGraph V₁) (v₁ : V₁) (G₂ : SimpleGraph V₂)
    (v₂ : V₂) [DecidableEq V₁] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    DecidableRel (coalesceSumAdj G₁ v₁ G₂ v₂)
  | .inl a₁, .inl a₂ => inferInstanceAs (Decidable (G₁.Adj a₁ a₂))
  | .inr b₁, .inr b₂ => inferInstanceAs (Decidable (G₂.Adj b₁.1 b₂.1))
  | .inl a, .inr b => inferInstanceAs (Decidable (a = v₁ ∧ G₂.Adj v₂ b.1))
  | .inr b, .inl a => inferInstanceAs (Decidable (a = v₁ ∧ G₂.Adj b.1 v₂))

/-- Decidability of adjacency in `G₁.vertexCoalesce v₁ G₂ v₂`. -/
instance instDecidableRelVertexCoalesceAdj (G₁ : SimpleGraph V₁) (v₁ : V₁)
    (G₂ : SimpleGraph V₂) (v₂ : V₂) [DecidableEq V₁] [DecidableEq V₂] [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] : DecidableRel ((vertexCoalesce G₁) v₁ G₂ v₂).Adj :=
  fun u w ↦ decidable_of_iff _ (coalesceSumAdj_iff G₁ v₁ G₂ v₂ u w).symm

/-- Coalescing two connected graphs at a single vertex yields a connected graph. -/
theorem vertexCoalesce_connected {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (v₁ : V₁) (v₂ : V₂) (h₁ : G₁.Connected) (h₂ : G₂.Connected) :
    ((vertexCoalesce G₁) v₁ G₂ v₂).Connected := by
  let φ := singleVertexGlueIso G₁ v₁ G₂ v₂; let v₀ : GluingVertex φ := gluingInl φ v₁
  have : Nonempty (GluingVertex φ) := ⟨v₀⟩
  have hv₀ : v₀ = gluingInr φ v₂ := gluingInl_apply_eq_gluingInr φ ⟨v₁, rfl⟩
  have hreach : ∀ u : GluingVertex φ, ((vertexCoalesce G₁) v₁ G₂ v₂).Reachable v₀ u := fun u ↦ by
    rcases gluingVertex_eq_inl_or_inr φ u with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact (h₁.preconnected v₁ a).map (gluingInlEmb φ).toHom
    · rw [hv₀]; exact (h₂.preconnected v₂ b).map (gluingInrEmb φ).toHom
  exact ⟨fun u w ↦ (hreach u).symm.trans (hreach w)⟩

/-- Vertex cardinality formula for single-vertex coalescence:
`|V(G₁ ∘ G₂)| = |V₁| + |V₂| - 1`. -/
theorem card_vertexCoalesce (G₁ : SimpleGraph V₁) (v₁ : V₁) (G₂ : SimpleGraph V₂) (v₂ : V₂)
    [Fintype V₁] [Fintype V₂] [Fintype (GluingVertex (singleVertexGlueIso G₁ v₁ G₂ v₂))] :
    Fintype.card (GluingVertex (singleVertexGlueIso G₁ v₁ G₂ v₂)) =
      Fintype.card V₁ + Fintype.card V₂ - 1 := by
  classical
  have := card_gluingVertex_add (singleVertexGlueIso G₁ v₁ G₂ v₂)
  rw [show Fintype.card ({v₁} : Set V₁) = 1 by simp] at this; omega

end VertexCoalesce

section CoreVertexDeletion

variable {V : Type*}

/-- Neighbor indicator vector `a_v : {x | x ≠ v} → ℝ` of vertex `v` in `G - v`. -/
private def neighborIndicator (G : SimpleGraph V) (v : V) [DecidableRel G.Adj] :
    {x : V | x ≠ v} → ℝ := fun x ↦ if G.Adj v x.1 then 1 else 0

/-- Extension by `0` at `v` of a vector `y : {x | x ≠ v} → ℝ`. -/
def extendZero (v : V) [DecidableEq V] (y : {x : V | x ≠ v} → ℝ) : V → ℝ :=
  fun w ↦ if hw : w = v then 0 else y ⟨w, hw⟩

@[simp, grind =] theorem extendZero_self (v : V) [DecidableEq V] (y : {x : V | x ≠ v} → ℝ) :
    extendZero v y v = 0 := by simp [extendZero]
@[simp, grind =] theorem extendZero_of_ne (v : V) [DecidableEq V] (y : {x : V | x ≠ v} → ℝ)
    {w : V} (hw : w ≠ v) : extendZero v y w = y ⟨w, hw⟩ := by simp [extendZero, hw]

private lemma sum_neighborFinset_induce_ne (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v : V) (w : {x : V | x ≠ v}) (f : V → ℝ) :
    ∑ u ∈ (G.induce {x : V | x ≠ v}).neighborFinset w, f u.1 =
      ∑ z ∈ (G.neighborFinset w.1).erase v, f z :=
  Finset.sum_bij (fun u _ ↦ u.1) (fun u hu ↦ Finset.mem_erase.mpr ⟨u.2,
      (mem_neighborFinset G w.1 u.1).mpr ((mem_neighborFinset _ w u).mp hu)⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun z hz ↦ ⟨⟨z, (Finset.mem_erase.mp hz).1⟩,
      (mem_neighborFinset _ w _).mpr ((mem_neighborFinset G w.1 z).mp
        (Finset.mem_erase.mp hz).2), rfl⟩) (fun _ _ ↦ rfl)

private lemma adjMatrix_mulVec_extendZero (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v : V) (y : {x : V | x ≠ v} → ℝ) :
    (G.adjMatrix ℝ *ᵥ extendZero v y) v = (neighborIndicator G) v ⬝ᵥ y ∧ ∀ (w : {x : V | x ≠ v}),
      (G.adjMatrix ℝ *ᵥ extendZero v y) w.1 = ((G.induce {x : V | x ≠ v}).adjMatrix ℝ *ᵥ y) w := by
  constructor
  · rw [adjMatrix_mulVec_apply, dotProduct, show ∑ x : {x : V | x ≠ v},
        (neighborIndicator G) v x * y x =
        ∑ x ∈ Finset.univ.filter (fun x : {x : V | x ≠ v} ↦ G.Adj v x.1), y x from by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : G.Adj v x.1 <;> simp [neighborIndicator, hx]]
    exact Finset.sum_bij (fun z hz ↦ ⟨z, (G.ne_of_adj ((mem_neighborFinset G v z).mp hz)).symm⟩)
      (fun _ hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_neighborFinset G v _).mp hz⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun x hx ↦ ⟨x.1,
        (mem_neighborFinset G v x.1).mpr (Finset.mem_filter.mp hx).2, Subtype.ext rfl⟩)
      (fun z hz ↦ extendZero_of_ne v y (G.ne_of_adj ((mem_neighborFinset G v z).mp hz)).symm)
  · intro w; rw [adjMatrix_mulVec_apply, adjMatrix_mulVec_apply, show
        ∑ z ∈ G.neighborFinset w.1, extendZero v y z =
        ∑ z ∈ (G.neighborFinset w.1).erase v, extendZero v y z from by
      by_cases hv : v ∈ G.neighborFinset w.1
      · rw [← Finset.add_sum_erase _ _ hv, extendZero_self, zero_add]
      · rw [Finset.erase_eq_of_notMem hv], ← sum_neighborFinset_induce_ne G v w (extendZero v y)]
    exact Finset.sum_congr rfl fun u _ ↦ extendZero_of_ne v y u.2

private lemma adjMatrix_mulVec_restrictNe (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v : V) (x : V → ℝ) (hx : G.adjMatrix ℝ *ᵥ x = 0) :
    (G.induce {x : V | x ≠ v}).adjMatrix ℝ *ᵥ (fun w ↦ x w.1) =
      (-x v) • (neighborIndicator G) v := by
  ext w; have hw0 : (G.adjMatrix ℝ *ᵥ x) w.1 = 0 := congrFun hx w.1
  rw [adjMatrix_mulVec_apply] at hw0
  rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, neighborIndicator,
    sum_neighborFinset_induce_ne G v w x]
  by_cases hv : G.Adj v w.1
  · have hsplit := Finset.add_sum_erase (G.neighborFinset w.1) x
      ((mem_neighborFinset G w.1 v).mpr hv.symm)
    rw [hw0] at hsplit; simp only [hv, ↓reduceIte, mul_one]; linarith
  · rw [Finset.erase_eq_of_notMem fun hm ↦ hv ((mem_neighborFinset G w.1 v).mp hm).symm, hw0]
    simp [hv]

/-- **Core-vertex deletion nullity drop**: if `v ∈ G.coreVertices 1 0 0 0 0`, then deleting `v`
decreases the nullity by `1` (`(G.induce {x | x ≠ v}).nullity + 1 = G.nullity`), and every
`0`-eigenvector of `G - v` extends by `0` at `v` to a `0`-eigenvector of `G`. -/
theorem nullity_induce_ne_of_isCoreVertex (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {v : V} (hv : v ∈ (coreVertices G) 1 0 0 0 0) :
    (nullity (G.induce {x : V | x ≠ v})) + 1 = (nullity G) ∧
      ∀ y ∈ (G.induce {x : V | x ≠ v}).eigenspace 0, extendZero v y ∈ G.eigenspace 0 := by
  rw [mem_coreVertices_iff, isCoreVertex_iff_mem_univEigenspace, univEigenspace_adj_eq] at hv
  obtain ⟨x₀, hx₀, hx₀v⟩ := hv; rw [mem_eigenspace_iff, zero_smul] at hx₀
  have hu₀ : (G.induce {x : V | x ≠ v}).adjMatrix ℝ *ᵥ ((-(x₀ v)⁻¹) • (fun w ↦ x₀ w.1)) =
      (neighborIndicator G) v := by
    simp only [Matrix.mulVec_smul, adjMatrix_mulVec_restrictNe G v x₀ hx₀, smul_smul]
    rw [show -(x₀ v)⁻¹ * (-x₀ v) = 1 by field_simp [hx₀v], one_smul]
  have hext : ∀ y ∈ (G.induce {x : V | x ≠ v}).eigenspace 0, extendZero v y ∈ G.eigenspace 0 := by
    intro y hy; rw [mem_eigenspace_iff, zero_smul] at hy ⊢
    obtain ⟨hdot, hrest⟩ := adjMatrix_mulVec_extendZero G v y
    have horth : (neighborIndicator G) v ⬝ᵥ y = 0 := by
      rw [← hu₀, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        transpose_adjMatrix, hy, zero_dotProduct]
    ext w; by_cases hw : w = v
    · subst hw; simpa [horth] using hdot
    · have h1 := hrest ⟨w, hw⟩; rw [hy] at h1; exact h1
  refine ⟨?_, hext⟩
  let evalV : G.eigenspace 0 →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x.1 v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let extEquiv : (G.induce {x : V | x ≠ v}).eigenspace 0 ≃ₗ[ℝ] LinearMap.ker evalV :=
    { toFun := fun y ↦ ⟨⟨extendZero v y.1, hext y.1 y.2⟩, by simp [evalV]⟩
      invFun := fun x ↦ ⟨fun w ↦ x.1.1 w.1, by
        have hxE := (G.mem_eigenspace_iff 0 x.1.1).mp x.1.2; rw [zero_smul] at hxE
        have hxv : x.1.1 v = 0 := LinearMap.mem_ker.mp x.2
        rw [mem_eigenspace_iff, zero_smul, adjMatrix_mulVec_restrictNe G v x.1.1 hxE, hxv,
          neg_zero, zero_smul]⟩
      map_add' := fun _ _ ↦ by ext w; by_cases hw : w = v <;> simp [hw]
      map_smul' := fun _ _ ↦ by ext w; by_cases hw : w = v <;> simp [hw]
      left_inv := fun y ↦ by ext w; simp [extendZero_of_ne v y.1 w.2]
      right_inv := fun x ↦ by
        ext w; by_cases hw : w = v
        · subst hw; change extendZero w _ w = x.1.1 w
          rw [extendZero_self]; exact (LinearMap.mem_ker.mp x.2).symm
        · simp [extendZero_of_ne v _ hw] }
  have hrn := evalV.finrank_range_add_finrank_ker
  rw [show LinearMap.range evalV = ⊤ from eq_top_iff.mpr fun r _ ↦
      ⟨(r / x₀ v) • ⟨x₀, (G.mem_eigenspace_iff 0 x₀).mpr (by simpa using hx₀)⟩,
        by simp [evalV, smul_eq_mul, div_mul_cancel₀ _ hx₀v]⟩,
    finrank_top, Module.finrank_self, ← extEquiv.finrank_eq, ← nullity_def, ← nullity_def] at hrn
  omega

end CoreVertexDeletion

section CoalescenceProperties

variable {V₁ V₂ : Type*}

private def vertexCoalesceInduceNeIso (H₁ : SimpleGraph V₁) (v₁ : V₁) (H₂ : SimpleGraph V₂)
    (v₂ : V₂) [DecidableEq V₂] :
    ((vertexCoalesce H₁) v₁ H₂ v₂).induce
        {u | u ≠ gluingInl (singleVertexGlueIso H₁ v₁ H₂ v₂) v₁} ≃g
      (H₁.induce {a : V₁ | a ≠ v₁}) ⊕g (H₂.induce {b : V₂ | b ≠ v₂}) := by
  let φ := singleVertexGlueIso H₁ v₁ H₂ v₂; let e := vertexCoalesceEquivSum H₁ v₁ H₂ v₂
  let toF : {u : GluingVertex φ | u ≠ gluingInl φ v₁} →
      {a : V₁ | a ≠ v₁} ⊕ {b : V₂ | b ≠ v₂} := fun u ↦
    match h : e u.1 with
    | .inl a => .inl ⟨a, fun ha ↦ u.2 (by rw [← e.symm_apply_eq.mpr h.symm, ha]; rfl)⟩
    | .inr b => .inr b
  let invF : {a : V₁ | a ≠ v₁} ⊕ {b : V₂ | b ≠ v₂} →
      {u : GluingVertex φ | u ≠ gluingInl φ v₁}
    | .inl a => ⟨gluingInl φ a.1, fun h ↦ a.2 ((gluingInl_inj φ).mp h)⟩
    | .inr b => ⟨gluingInr φ b.1, fun h ↦ b.2 ((gluingInr_inj φ).mp
        (h.trans (gluingInl_apply_eq_gluingInr φ ⟨v₁, rfl⟩)))⟩
  refine ⟨⟨toF, invF, fun u ↦ Subtype.ext ?_, fun x ↦ ?_⟩, ?_⟩
  · dsimp only [toF]; split <;> rename_i h <;> exact e.symm_apply_eq.mpr h.symm
  · rcases x with a | b <;> dsimp only [toF, invF]
    · split <;> rename_i h <;> rw [vertexCoalesceEquivSum_inl H₁ v₁ H₂ v₂ a.1] at h <;>
        first | (rcases Sum.inl.inj h with rfl; rfl) | cases h
    · split <;> rename_i h <;> rw [vertexCoalesceEquivSum_inr_ne H₁ v₁ H₂ v₂ b.2] at h <;>
        first | (rcases Sum.inr.inj h with rfl; rfl) | cases h
  · intro u w; change (H₁.induce _ ⊕g H₂.induce _).Adj (toF u) (toF w) ↔
      ((vertexCoalesce H₁) v₁ H₂ v₂).Adj u.1 w.1
    rw [coalesceSumAdj_iff H₁ v₁ H₂ v₂]; symm; dsimp only [toF]
    split <;> rename_i x₁ h1 <;> split <;> rename_i x₂ h2
    · simp only [sum_adj_inl, induce_adj]; dsimp only [e] at h1 h2; rw [h1, h2]; rfl
    · have ha₁ : x₁ ≠ v₁ := fun ha ↦ u.2 (by rw [← e.symm_apply_eq.mpr h1.symm, ha]; rfl)
      simp only [not_adj_sum_inl_inr, iff_false]; dsimp only [e] at h1 h2; rw [h1, h2]; simp [ha₁]
    · have ha₂ : x₂ ≠ v₁ := fun ha ↦ w.2 (by rw [← e.symm_apply_eq.mpr h2.symm, ha]; rfl)
      rw [adj_comm (G := H₁.induce _ ⊕g H₂.induce _)]
      simp only [not_adj_sum_inl_inr, iff_false]; dsimp only [e] at h1 h2; rw [h1, h2]; simp [ha₂]
    · simp only [sum_adj_inr, induce_adj]; dsimp only [e] at h1 h2; rw [h1, h2]; rfl

private lemma sum_ite_eigenspace_zero {W : Type*} (G : SimpleGraph W) [Fintype W] [DecidableEq W]
    [DecidableRel G.Adj] {f : W → ℝ} (hf : f ∈ G.eigenspace 0) (w : W) :
    ∑ w' : W, (if G.Adj w w' then f w' else 0) = 0 := by
  simpa [zero_mul, neighborFinset_eq_filter, Finset.sum_filter] using
    (G.mem_eigenspace_iff_sum_neighborFinset 0 f).mp hf w

private lemma glueZeroEigenspace_mem (H₁ : SimpleGraph V₁) (v₁ : V₁) (H₂ : SimpleGraph V₂)
    (v₂ : V₂) [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    {x : V₁ → ℝ} {y : V₂ → ℝ} (hx : x ∈ H₁.eigenspace 0) (hy : y ∈ H₂.eigenspace 0)
    (hxy : x v₁ = y v₂) :
    (fun u ↦ match vertexCoalesceEquivSum H₁ v₁ H₂ v₂ u with
      | .inl a => x a | .inr b => y b.1) ∈ ((vertexCoalesce H₁) v₁ H₂ v₂).eigenspace 0 := by
  let e := vertexCoalesceEquivSum H₁ v₁ H₂ v₂; let H := (vertexCoalesce H₁) v₁ H₂ v₂
  let z : GluingVertex (singleVertexGlueIso H₁ v₁ H₂ v₂) → ℝ :=
    fun u ↦ match e u with | .inl a => x a | .inr b => y b.1
  rw [mem_eigenspace_iff_sum_neighborFinset]; intro u; rw [zero_mul, neighborFinset_eq_filter,
    Finset.sum_filter, show ∑ w, (if H.Adj u w then z w else 0) =
      (∑ a : V₁, if coalesceSumAdj H₁ v₁ H₂ v₂ (e u) (.inl a) then x a else 0) +
        (∑ b : {b : V₂ // b ≠ v₂},
          if coalesceSumAdj H₁ v₁ H₂ v₂ (e u) (.inr b) then y b.1 else 0) by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type]; congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      change (if H.Adj u (e.symm (.inl a)) then z (e.symm (.inl a)) else 0) = _
      simp only [H, coalesceSumAdj_iff H₁ v₁ H₂ v₂, z, e, Equiv.apply_symm_apply]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      change (if H.Adj u (e.symm (.inr b)) then z (e.symm (.inr b)) else 0) = _
      simp only [H, coalesceSumAdj_iff H₁ v₁ H₂ v₂, z, e, Equiv.apply_symm_apply]]
  have hsub₂ : ∀ b : V₂, (∑ b' : {b' : V₂ // b' ≠ v₂}, if H₂.Adj b b'.1 then y b'.1 else 0) +
      (if H₂.Adj b v₂ then y v₂ else 0) = ∑ b', (if H₂.Adj b b' then y b' else 0) := fun b ↦ by
    simpa [Fintype.sum_sum_type, add_comm] using Fintype.sum_equiv (Equiv.sumCompl (· = v₂))
      (fun s ↦ match s with
        | .inl (_ : {b' : V₂ // b' = v₂}) => if H₂.Adj b v₂ then y v₂ else 0
        | .inr (b' : {b' : V₂ // b' ≠ v₂}) => if H₂.Adj b b'.1 then y b'.1 else 0)
      (fun b' ↦ if H₂.Adj b b' then y b' else 0) (by rintro (⟨_, rfl⟩ | ⟨_, _⟩) <;> rfl)
  rcases e u with a | b
  · by_cases ha : a = v₁
    · subst ha; have hsub := hsub₂ v₂
      simp only [H₂.loopless.irrefl v₂, ↓reduceIte, add_zero] at hsub
      simp only [coalesceSumAdj_inl_inl, coalesceSumAdj_inl_inr, true_and, hsub,
        sum_ite_eigenspace_zero H₂ hy v₂, add_zero]; exact sum_ite_eigenspace_zero H₁ hx a
    · simp [coalesceSumAdj_inl_inl, coalesceSumAdj_inl_inr, ha, sum_ite_eigenspace_zero H₁ hx a]
  · rw [show (∑ a : V₁, if coalesceSumAdj H₁ v₁ H₂ v₂ (.inr b) (.inl a) then x a else 0) =
        if H₂.Adj b.1 v₂ then y v₂ else 0 by
      simp only [coalesceSumAdj_inr_inl]; by_cases hadj : H₂.Adj b.1 v₂ <;> simp [hadj, hxy],
      add_comm]; simp only [coalesceSumAdj_inr_inr, hsub₂ b.1, sum_ite_eigenspace_zero H₂ hy b.1]

/-- Under coalescence of `H₁` and `H₂` at `0`-core vertices `v₁` and `v₂`, the coalesced vertex
is a `0`-core vertex of `H₁ ∘ H₂`. -/
theorem gluingInl_mem_coreVertices_vertexCoalesce {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] {v₁ : V₁} {v₂ : V₂}
    (hv₁ : v₁ ∈ (coreVertices H₁) 1 0 0 0 0) (hv₂ : v₂ ∈ (coreVertices H₂) 1 0 0 0 0) :
    gluingInl (singleVertexGlueIso H₁ v₁ H₂ v₂) v₁ ∈
      (coreVertices ((vertexCoalesce H₁) v₁ H₂ v₂)) 1 0 0 0 0 := by
  rw [mem_coreVertices_iff, isCoreVertex_iff_mem_univEigenspace, univEigenspace_adj_eq] at hv₁ hv₂ ⊢
  obtain ⟨x, hxE, hxv⟩ := hv₁; obtain ⟨y, hyE, hyv⟩ := hv₂
  refine ⟨_, glueZeroEigenspace_mem H₁ v₁ H₂ v₂ hxE (Submodule.smul_mem _ (x v₁ / y v₂) hyE)
    (by simp [div_mul_cancel₀ _ hyv]), by simpa using hxv⟩

/-- **Ali–Gauci–Sciriha nullity formula**: when coalescing `H₁` and `H₂` at
`0`-core vertices `v₁` and `v₂`,
`(H₁.vertexCoalesce v₁ H₂ v₂).nullity + 1 = H₁.nullity + H₂.nullity`. -/
theorem nullity_vertexCoalesce {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] {v₁ : V₁} {v₂ : V₂}
    (hv₁ : v₁ ∈ (coreVertices H₁) 1 0 0 0 0) (hv₂ : v₂ ∈ (coreVertices H₂) 1 0 0 0 0) :
    (nullity ((vertexCoalesce H₁) v₁ H₂ v₂)) + 1 = (nullity H₁) + (nullity H₂) := by
  have hv₀ := gluingInl_mem_coreVertices_vertexCoalesce hv₁ hv₂
  have := ((nullity_induce_ne_of_isCoreVertex ((vertexCoalesce H₁) v₁ H₂ v₂)) hv₀).1
  have := ((nullity_induce_ne_of_isCoreVertex H₁) hv₁).1
  have := ((nullity_induce_ne_of_isCoreVertex H₂) hv₂).1
  have hiso := Iso.nullity_eq (vertexCoalesceInduceNeIso H₁ v₁ H₂ v₂)
  rw [nullity_sum] at hiso; omega

private lemma eigenspace_sum_inl_inr {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂] [DecidableEq W₁]
    [DecidableEq W₂] (G₁ : SimpleGraph W₁) (G₂ : SimpleGraph W₂) [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] {f : W₁ ⊕ W₂ → ℝ} (hf : f ∈ (G₁ ⊕g G₂).eigenspace 0) :
    (fun a ↦ f (Sum.inl a)) ∈ G₁.eigenspace 0 ∧ (fun b ↦ f (Sum.inr b)) ∈ G₂.eigenspace 0 := by
  rw [mem_eigenspace_iff_sum_neighborFinset] at hf
  rw [mem_eigenspace_iff_sum_neighborFinset, mem_eigenspace_iff_sum_neighborFinset]; constructor
  · intro a; simpa [zero_mul, neighborFinset_eq_filter, Finset.sum_filter, Fintype.sum_sum_type,
      sum_adj_inl, not_adj_sum_inl_inr] using hf (Sum.inl a)
  · intro b; simpa [zero_mul, neighborFinset_eq_filter, Finset.sum_filter, Fintype.sum_sum_type,
      sum_adj_inr] using hf (Sum.inr b)

private lemma exists_unit_eigenvector_zero {W : Type*} (G : SimpleGraph W) [Fintype W]
    [DecidableEq W] [DecidableRel G.Adj] {v : W} (hv : v ∈ (coreVertices G) 1 0 0 0 0) :
    ∃ x₀ ∈ G.eigenspace 0, x₀ v = 1 := by
  rw [mem_coreVertices_iff, isCoreVertex_iff_mem_univEigenspace, univEigenspace_adj_eq] at hv
  obtain ⟨x, hxE, hxv⟩ := hv
  exact ⟨(x v)⁻¹ • x, Submodule.smul_mem _ _ hxE, by simp [inv_mul_cancel₀ hxv]⟩

private lemma mem_coreVertices_of_extendZero_add {W : Type*} (G : SimpleGraph W) [Fintype W]
    [DecidableEq W] [DecidableRel G.Adj] {v a : W} (ha : a ≠ v) {f : {u : W | u ≠ v} → ℝ}
    {x₀ : W → ℝ} (hf : f ∈ (G.induce {u : W | u ≠ v}).eigenspace 0) (hx₀ : x₀ ∈ G.eigenspace 0)
    (hv : v ∈ (coreVertices G) 1 0 0 0 0) (r : ℝ) (hne : f ⟨a, ha⟩ + r * x₀ a ≠ 0) :
    a ∈ (coreVertices G) 1 0 0 0 0 := by
  rw [mem_coreVertices_iff, isCoreVertex_iff_mem_univEigenspace, univEigenspace_adj_eq]
  refine ⟨extendZero v f + r • x₀,
    Submodule.add_mem _ (((nullity_induce_ne_of_isCoreVertex G) hv).2 _ hf)
      (Submodule.smul_mem _ _ hx₀), ?_⟩
  simpa [extendZero_of_ne v f ha] using hne

/-- Exact characterization of the `0`-core vertices of `H₁.vertexCoalesce v₁ H₂ v₂` when `v₁` and
`v₂` are `0`-core vertices. -/
theorem coreVertices_vertexCoalesce {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] {v₁ : V₁} {v₂ : V₂}
    (hv₁ : v₁ ∈ (coreVertices H₁) 1 0 0 0 0) (hv₂ : v₂ ∈ (coreVertices H₂) 1 0 0 0 0) :
    (coreVertices ((vertexCoalesce H₁) v₁ H₂ v₂)) 1 0 0 0 0 =
      gluingInl (singleVertexGlueIso H₁ v₁ H₂ v₂) '' (coreVertices H₁) 1 0 0 0 0 ∪
        gluingInr (singleVertexGlueIso H₁ v₁ H₂ v₂) '' (coreVertices H₂) 1 0 0 0 0 := by
  let φ := singleVertexGlueIso H₁ v₁ H₂ v₂
  let H := (vertexCoalesce H₁) v₁ H₂ v₂; let v₀ := gluingInl φ v₁
  obtain ⟨x₀, hx₀E, hx₀v⟩ := exists_unit_eigenvector_zero H₁ hv₁
  obtain ⟨y₀, hy₀E, hy₀v⟩ := exists_unit_eigenvector_zero H₂ hv₂
  ext u; constructor
  · intro hu; rw [mem_coreVertices_iff, isCoreVertex_iff_mem_univEigenspace,
      univEigenspace_adj_eq] at hu
    obtain ⟨z, hzE, hzu⟩ := hu
    let z₀ : GluingVertex φ → ℝ := fun w ↦ match vertexCoalesceEquivSum H₁ v₁ H₂ v₂ w with
      | .inl a => (z v₀) * x₀ a | .inr b => (z v₀) * y₀ b.1
    let z' := z - z₀
    have hz'_ind : (fun w : {u : GluingVertex φ | u ≠ v₀} ↦ z' w.1) ∈
        (H.induce {u : GluingVertex φ | u ≠ v₀}).eigenspace 0 := by
      have hz'E : z' ∈ H.eigenspace 0 := Submodule.sub_mem _ hzE (glueZeroEigenspace_mem H₁ v₁ H₂ v₂
        (Submodule.smul_mem _ (z v₀) hx₀E) (Submodule.smul_mem _ (z v₀) hy₀E)
        (by simp [hx₀v, hy₀v]))
      rw [mem_eigenspace_iff, zero_smul, adjMatrix_mulVec_restrictNe H v₀ z'
          (by simpa [zero_smul] using (H.mem_eigenspace_iff 0 z').mp hz'E),
        show z' v₀ = 0 by simp [z', z₀, v₀, φ, hx₀v], neg_zero, zero_smul]
    let iso := vertexCoalesceInduceNeIso H₁ v₁ H₂ v₂
    obtain ⟨hz₁_ind, hz₂_ind⟩ := eigenspace_sum_inl_inr _ _
      ((iso.symm.mem_eigenspace_comp_iff 0 _).mpr hz'_ind)
    rcases gluingVertex_eq_inl_or_inr φ u with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · left; refine ⟨a, ?_, rfl⟩
      by_cases ha : a = v₁
      · subst ha; exact hv₁
      · exact mem_coreVertices_of_extendZero_add H₁ ha hz₁_ind hx₀E hv₁ (z v₀) (by
          change z' (gluingInl φ a) + z v₀ * x₀ a ≠ 0; simpa [z', z₀, φ] using hzu)
    · right; refine ⟨b, ?_, rfl⟩
      by_cases hb : b = v₂
      · subst hb; exact hv₂
      · exact mem_coreVertices_of_extendZero_add H₂ hb hz₂_ind hy₀E hv₂ (z v₀) (by
          change z' (gluingInr φ b) + z v₀ * y₀ b ≠ 0; simpa [z', z₀, φ, hb] using hzu)
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · rw [mem_coreVertices_iff, isCoreVertex_iff_mem_univEigenspace, univEigenspace_adj_eq] at ha ⊢
      obtain ⟨x, hxE, hxa⟩ := ha
      exact ⟨_, glueZeroEigenspace_mem H₁ v₁ H₂ v₂ hxE (Submodule.smul_mem _ (x v₁) hy₀E)
        (by simp [hy₀v]), by simpa using hxa⟩
    · rw [mem_coreVertices_iff, isCoreVertex_iff_mem_univEigenspace, univEigenspace_adj_eq] at hb ⊢
      obtain ⟨y, hyE, hyb⟩ := hb
      refine ⟨_, glueZeroEigenspace_mem H₁ v₁ H₂ v₂ (Submodule.smul_mem _ (y v₂) hx₀E) hyE
        (by simp [hx₀v]), ?_⟩
      by_cases hbv : b = v₂
      · subst hbv; simpa [hx₀v] using hyb
      · simpa [hbv] using hyb

/-- Cardinality of the `0`-core vertex set under coalescence at `0`-core vertices:
`|CV_0(H₁ ∘ H₂)| + 1 = |CV_0(H₁)| + |CV_0(H₂)|`. -/
theorem ncard_coreVertices_vertexCoalesce {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] {v₁ : V₁} {v₂ : V₂}
    (hv₁ : v₁ ∈ (coreVertices H₁) 1 0 0 0 0) (hv₂ : v₂ ∈ (coreVertices H₂) 1 0 0 0 0) :
    ((coreVertices ((vertexCoalesce H₁) v₁ H₂ v₂)) 1 0 0 0 0).ncard + 1 =
      ((coreVertices H₁) 1 0 0 0 0).ncard + ((coreVertices H₂) 1 0 0 0 0).ncard := by
  let φ := singleVertexGlueIso H₁ v₁ H₂ v₂
  let S₁ := gluingInl φ '' (coreVertices H₁) 1 0 0 0 0
  let S₂ := gluingInr φ '' (coreVertices H₂) 1 0 0 0 0
  have hinter : S₁ ∩ S₂ = {gluingInl φ v₁} := by
    ext u; rw [Set.mem_inter_iff, Set.mem_singleton_iff]; constructor
    · rintro ⟨⟨a, _, rfl⟩, ⟨b, _, h⟩⟩
      obtain ⟨ha, _, _⟩ := (gluingInr_eq_gluingInl_iff φ).mp h; have ha1 : a = v₁ := ha; rw [ha1]
    · intro h; subst h
      exact ⟨⟨v₁, hv₁, rfl⟩, ⟨v₂, hv₂, (gluingInl_apply_eq_gluingInr φ ⟨v₁, rfl⟩).symm⟩⟩
  have hadd := Set.ncard_union_add_ncard_inter S₁ S₂
  rw [← coreVertices_vertexCoalesce hv₁ hv₂, hinter, Set.ncard_singleton,
    Set.ncard_image_of_injective _ (gluingInl_injective φ),
    Set.ncard_image_of_injective _ (gluingInr_injective φ)] at hadd
  exact hadd

private lemma exists_adj_coreVertex_of_isSlimGraph {W : Type*} (G : SimpleGraph W) [Fintype W]
    [DecidableEq W] [DecidableRel G.Adj] (hslim : (IsSlimGraph G)) (a : W) :
    a ∈ (coreVertices G) 1 0 0 0 0 ∨ ∃ a' ∈ (coreVertices G) 1 0 0 0 0, G.Adj a a' := by
  by_cases ha : a ∈ (coreVertices G) 1 0 0 0 0
  · exact Or.inl ha
  · right; have hlam := (isSingular_iff_isRoot_univAdjMatrix G).mp hslim.2.1
    have haCFV : a ∈ (coreForbiddenVertices G) 1 0 0 0 0 := ha
    rw [hslim.2.2, mem_coreDistLayer_iff] at haCFV
    obtain ⟨a', hadj, ha'⟩ := (exists_adj_coreDist_pred_of_pos G) 1 0 0 0 0 hslim.1 hlam
      (by rw [haCFV]; exact zero_lt_one)
    exact ⟨a', ((coreDist_eq_zero_iff G) 1 0 0 0 0 hslim.1 hlam a').mp (by omega), hadj⟩

private lemma coreDist_le_one_of_side {W U : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hconn : H.Connected)
    (hlam : ((univAdjMatrix H) 1 0 0 0).charpoly.IsRoot 0) (G : SimpleGraph U) [Fintype U]
    [DecidableEq U] [DecidableRel G.Adj] (hslim : (IsSlimGraph G)) (f : G ↪g H)
    (hf : ∀ a ∈ (coreVertices G) 1 0 0 0 0, f a ∈ (coreVertices H) 1 0 0 0 0) (a : U) :
    (coreDist H) 1 0 0 0 0 (f a) ≤ 1 := by
  rcases exists_adj_coreVertex_of_isSlimGraph G hslim a with ha | ⟨a', ha', hadj⟩
  · rw [((coreDist_eq_zero_iff H) 1 0 0 0 0 hconn hlam _).mpr (hf a ha)]; exact zero_le_one
  · exact ((coreDist_le_dist H) 1 0 0 0 0 (hf a' ha')).trans
      (dist_eq_one_iff_adj.mpr (f.map_adj_iff.mpr hadj)).le

/-- Coalescing two slim graphs at `0`-core vertices produces a slim graph. -/
theorem isSlimGraph_vertexCoalesce {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] {v₁ : V₁} {v₂ : V₂}
    (h₁ : (IsSlimGraph H₁)) (h₂ : (IsSlimGraph H₂))
    (hv₁ : v₁ ∈ (coreVertices H₁) 1 0 0 0 0) (hv₂ : v₂ ∈ (coreVertices H₂) 1 0 0 0 0) :
    (IsSlimGraph ((vertexCoalesce H₁) v₁ H₂ v₂)) := by
  let φ := singleVertexGlueIso H₁ v₁ H₂ v₂; let H := (vertexCoalesce H₁) v₁ H₂ v₂
  have hconn : H.Connected := vertexCoalesce_connected v₁ v₂ h₁.1 h₂.1
  have hsing : (IsSingular H) := by
    rw [isSingular_iff_isRoot_univAdjMatrix, charpoly_univAdjMatrix_isRoot_iff_exists_mulVec_eq]
    have hv₀ := gluingInl_mem_coreVertices_vertexCoalesce hv₁ hv₂
    rw [mem_coreVertices_iff, isCoreVertex_iff] at hv₀
    obtain ⟨x, hx, hxv⟩ := hv₀; exact ⟨x, fun h0 ↦ hxv (congrFun h0 _), hx⟩
  have hlam := (isSingular_iff_isRoot_univAdjMatrix H).mp hsing
  have hcore_eq := coreVertices_vertexCoalesce hv₁ hv₂
  rw [(isSlimGraph_iff_maxCoreDist_le_one H) hconn hsing, maxCoreDist_def]
  refine Finset.sup_le fun u _ ↦ ?_
  rcases gluingVertex_eq_inl_or_inr φ u with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact coreDist_le_one_of_side H hconn hlam H₁ h₁ (gluingInlEmb φ)
      (fun x hx ↦ by rw [hcore_eq]; left; exact ⟨x, hx, rfl⟩) a
  · exact coreDist_le_one_of_side H hconn hlam H₂ h₂ (gluingInrEmb φ)
      (fun y hy ↦ by rw [hcore_eq]; right; exact ⟨y, hy, rfl⟩) b

/-- Coalescing two slim graphs at `0`-core vertices attains the lower entropy bound
`cdpEntropyLowerBound (n₁ + n₂ - 1) (k₁ + k₂ - 1)`. -/
theorem cdpEntropy_vertexCoalesce_eq_lowerBound {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] {v₁ : V₁} {v₂ : V₂}
    (h₁ : (IsSlimGraph H₁)) (h₂ : (IsSlimGraph H₂))
    (hv₁ : v₁ ∈ (coreVertices H₁) 1 0 0 0 0) (hv₂ : v₂ ∈ (coreVertices H₂) 1 0 0 0 0) :
    (cdpEntropy ((vertexCoalesce H₁) v₁ H₂ v₂)) 1 0 0 0 0 =
      cdpEntropyLowerBound (Fintype.card V₁ + Fintype.card V₂ - 1)
        (((coreVertices H₁) 1 0 0 0 0).ncard + ((coreVertices H₂) 1 0 0 0 0).ncard - 1) := by
  have hslim := isSlimGraph_vertexCoalesce h₁ h₂ hv₁ hv₂
  rw [(isSlimGraph_iff_cdpEntropy_eq_lowerBound _ hslim.1 hslim.2.1).mp hslim, card_vertexCoalesce,
    show ((coreVertices ((vertexCoalesce H₁) v₁ H₂ v₂)) 1 0 0 0 0).ncard =
      ((coreVertices H₁) 1 0 0 0 0).ncard + ((coreVertices H₂) 1 0 0 0 0).ncard - 1 by
      have := ncard_coreVertices_vertexCoalesce hv₁ hv₂; omega]

end CoalescenceProperties

/-! ### 3. Mediant Inequality, Counterexample, and Sharp Repair -/

section MediantAndCounterexample

/-- Mediant inequality for single-vertex coalescence: for `1 ≤ n₁`, `k₁ ≤ n₁`, `2 ≤ n₂`, `k₂ ≤ n₂`,
if `k₁ / n₁ < (k₂ - 1) / (n₂ - 1)`, then
`k₁ / n₁ < (k₁ + k₂ - 1) / (n₁ + n₂ - 1) < k₂ / n₂`. -/
theorem mediant_lt_coalesce {n₁ k₁ n₂ k₂ : ℕ} (hn₁ : 1 ≤ n₁) (hk₁ : k₁ ≤ n₁) (hn₂ : 2 ≤ n₂)
    (hk₂ : k₂ ≤ n₂) (hlt : (k₁ : ℝ) / n₁ < ((k₂ : ℝ) - 1) / ((n₂ : ℝ) - 1)) :
    (k₁ : ℝ) / n₁ < ((k₁ : ℝ) + k₂ - 1) / ((n₁ : ℝ) + n₂ - 1) ∧
      ((k₁ : ℝ) + k₂ - 1) / ((n₁ : ℝ) + n₂ - 1) < (k₂ : ℝ) / n₂ := by
  have h1 : (0 : ℝ) < n₁ := Nat.cast_pos.mpr (by omega)
  have h2 : (0 : ℝ) < n₂ := Nat.cast_pos.mpr (by omega)
  have h2s : (0 : ℝ) < (n₂ : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ n₂ by exact_mod_cast hn₂]
  have hd : (0 : ℝ) < (n₁ : ℝ) + n₂ - 1 := by linarith
  have hc := (div_lt_div_iff₀ h1 h2s).mp hlt
  have hk1 : (k₁ : ℝ) ≤ n₁ := by exact_mod_cast hk₁
  have hk2 : (k₂ : ℝ) ≤ n₂ := by exact_mod_cast hk₂
  exact ⟨(div_lt_div_iff₀ h1 hd).mpr (by nlinarith), (div_lt_div_iff₀ hd h2).mpr (by nlinarith)⟩

/-- The `5`-vertex slim graph `K₅ - e` obtained by deleting edge `{0, 1}` from `K₅`. -/
def slimFiveGraph : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ s(u, v) ≠ s(0, 1)
  symm := ⟨fun _ _ ⟨hne, hs⟩ ↦ ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- Adjacency characterization of `slimFiveGraph`. -/
@[simp, grind =] theorem slimFiveGraph_adj (u v : Fin 5) :
    slimFiveGraph.Adj u v ↔ u ≠ v ∧ s(u, v) ≠ s(0, 1) := Iff.rfl

/-- Decidability of adjacency in `slimFiveGraph`. -/
instance instDecidableRelSlimFiveGraphAdj : DecidableRel slimFiveGraph.Adj := fun u v ↦
  decidable_of_iff (u ≠ v ∧ s(u, v) ≠ s(0, 1)) (slimFiveGraph_adj u v).symm

private lemma slimFiveGraph_adj_two {x : Fin 5} (hx : x ≠ 2) : slimFiveGraph.Adj x 2 := by
  refine ⟨hx, fun h ↦ ?_⟩; rw [Sym2.eq_iff] at h
  rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact absurd (congrArg Fin.val h2) (by decide)

/-- `slimFiveGraph` is connected. -/
theorem connected_slimFiveGraph : slimFiveGraph.Connected := ⟨fun u v ↦ by
  have hto2 : ∀ x : Fin 5, slimFiveGraph.Reachable x 2 := fun x ↦ by
    by_cases hx : x = 2
    · subst hx; exact .refl 2
    · exact (slimFiveGraph_adj_two hx).reachable
  exact (hto2 u).trans (hto2 v).symm⟩

/-- Vertex `0` is not a cut vertex of `slimFiveGraph`. -/
theorem not_cutVertex_slimFiveGraph_zero :
    (slimFiveGraph.induce {x : Fin 5 | x ≠ 0}).Connected := by
  have h2m : (2 : Fin 5) ∈ {x : Fin 5 | x ≠ 0} := by decide
  have : Nonempty {x : Fin 5 | x ≠ 0} := ⟨⟨2, h2m⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  have hto2 : ∀ x : {x : Fin 5 | x ≠ 0},
      (slimFiveGraph.induce {x : Fin 5 | x ≠ 0}).Reachable x ⟨2, h2m⟩ := fun x ↦
    if hx : x.1 = 2 then (Subtype.ext hx : x = ⟨2, h2m⟩) ▸ .refl _
    else SimpleGraph.Adj.reachable (slimFiveGraph_adj_two hx)
  exact (hto2 u).trans (hto2 v).symm

private lemma slimFiveGraph_eigenvector_mem (x : Fin 5 → ℝ) :
    x ∈ slimFiveGraph.eigenspace 0 ↔ ∃ c : ℝ, x = c • ![1, -1, 0, 0, 0] := by
  rw [mem_eigenspace_iff_sum_neighborFinset]; constructor
  · intro h; have h0 := h 0; have h2 := h 2; have h3 := h 3; have h4 := h 4
    simp only [neighborFinset_eq_filter, Finset.sum_filter, Fin.sum_univ_five,
      slimFiveGraph_adj, zero_mul] at h0 h2 h3 h4
    have : x 2 + x 3 + x 4 = 0 := by simpa using h0
    have : x 0 + x 1 + x 3 + x 4 = 0 := by simpa using h2
    have : x 0 + x 1 + x 2 + x 4 = 0 := by simpa using h3
    have : x 0 + x 1 + x 2 + x 3 = 0 := by simpa using h4
    refine ⟨x 0, funext fun i ↦ ?_⟩; fin_cases i <;> simp <;> linarith
  · rintro ⟨c, rfl⟩ i; fin_cases i <;>
      simp [neighborFinset_eq_filter, Finset.sum_filter, Fin.sum_univ_five, slimFiveGraph_adj]

/-- `slimFiveGraph` has nullity `1`. -/
theorem nullity_slimFiveGraph : (nullity slimFiveGraph) = 1 := by
  have hsp : slimFiveGraph.eigenspace 0 = Submodule.span ℝ {![1, -1, 0, 0, 0]} := by
    ext x; rw [slimFiveGraph_eigenvector_mem, Submodule.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩
  rw [nullity_def, hsp, finrank_span_singleton]; intro h; have h0 := congrFun h 0; norm_num at h0

/-- The `0`-core vertex set of `slimFiveGraph` is `{0, 1}`. -/
theorem coreVertices_slimFiveGraph :
    (coreVertices slimFiveGraph) 1 0 0 0 0 = ({0, 1} : Set (Fin 5)) := by
  ext v; rw [mem_coreVertices_iff, isCoreVertex_iff_mem_univEigenspace, univEigenspace_adj_eq]
  simp only [slimFiveGraph_eigenvector_mem, Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases v
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨![1, -1, 0, 0, 0], ⟨1, by simp⟩, by norm_num⟩⟩
  · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨![1, -1, 0, 0, 0], ⟨1, by simp⟩, by norm_num⟩⟩
  all_goals exact ⟨fun ⟨_, ⟨c, rfl⟩, hc⟩ ↦ False.elim (hc (by simp)),
    fun h ↦ by rcases h with h | h <;> cases h⟩

/-- `slimFiveGraph` is a slim graph. -/
theorem isSlimGraph_slimFiveGraph : (IsSlimGraph slimFiveGraph) := by
  have hsing := (isSingular_iff_nullity_pos slimFiveGraph).mpr
    (by rw [nullity_slimFiveGraph]; decide)
  have hlam := (isSingular_iff_isRoot_univAdjMatrix slimFiveGraph).mp hsing
  rw [(isSlimGraph_iff_maxCoreDist_le_one slimFiveGraph) connected_slimFiveGraph hsing,
    maxCoreDist_def]; refine Finset.sup_le fun v _ ↦ ?_
  have h0m : (0 : Fin 5) ∈ (coreVertices slimFiveGraph) 1 0 0 0 0 := by
    rw [coreVertices_slimFiveGraph]; simp
  fin_cases v <;> dsimp
  · rw [((coreDist_eq_zero_iff slimFiveGraph) 1 0 0 0 0 connected_slimFiveGraph hlam 0).mpr h0m]
    exact zero_le_one
  · rw [((coreDist_eq_zero_iff slimFiveGraph) 1 0 0 0 0 connected_slimFiveGraph hlam 1).mpr
      (by rw [coreVertices_slimFiveGraph]; simp)]
    exact zero_le_one
  all_goals
    exact ((coreDist_le_dist slimFiveGraph) 1 0 0 0 0 h0m).trans
        (dist_eq_one_iff_adj.mpr (by decide)).le

/-- Vertex `0` is not a cut vertex of `pathGraph 3`. -/
theorem not_cutVertex_pathGraph_three_zero :
    ((pathGraph 3).induce {x : Fin 3 | x ≠ 0}).Connected := by
  have h1m : (1 : Fin 3) ∈ {x : Fin 3 | x ≠ 0} := by decide
  have : Nonempty {x : Fin 3 | x ≠ 0} := ⟨⟨1, h1m⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  have hto1 : ∀ x : {x : Fin 3 | x ≠ 0},
      ((pathGraph 3).induce {x : Fin 3 | x ≠ 0}).Reachable x ⟨1, h1m⟩ := fun x ↦
    if hx : x.1 = 1 then (Subtype.ext hx : x = ⟨1, h1m⟩) ▸ .refl _
    else SimpleGraph.Adj.reachable (by
      change (pathGraph 3).Adj x.1 1
      have hne : x.1 ≠ 0 := x.2
      have : x.1 = 2 := by omega
      rw [this]; simp [pathGraph_adj])
  exact (hto1 u).trans (hto1 v).symm

/-- Counterexample showing that the strict mediant inequality on `0`-core densities under slim
graph coalescence need not place `I_0(H₁ ∘ H₂)` between `I_0(H₁)` and `I_0(H₂)`:
for `H₁ = slimFiveGraph` (`v₁ = 0`, `n₁ = 5`, `k₁ = 2`) and `H₂ = pathGraph 3` (`v₂ = 0`, `n₂ = 3`,
`k₂ = 2`), every hypothesis holds (`2/5 < (2-1)/(3-1)` and `2/5 < 3/7 < 2/3`) yet
`I_0(P_3) < I_0(H₁) < I_0(H₁ ∘ H₂)`. -/
theorem coalesce_slimFive_pathThree_counterexample :
    let H₁ := slimFiveGraph; let H₂ := pathGraph 3; let H := (vertexCoalesce H₁) 0 H₂ 0
    (IsSlimGraph H₁) ∧ (IsSlimGraph H₂) ∧
      (H₁.induce {x : Fin 5 | x ≠ 0}).Connected ∧ (H₂.induce {x : Fin 3 | x ≠ 0}).Connected ∧
      (0 : Fin 5) ∈ (coreVertices H₁) 1 0 0 0 0 ∧ (0 : Fin 3) ∈ (coreVertices H₂) 1 0 0 0 0 ∧
      (2 : ℝ) / 5 < ((2 : ℝ) - 1) / ((3 : ℝ) - 1) ∧
      ((2 : ℝ) / 5 < ((2 : ℝ) + 2 - 1) / ((5 : ℝ) + 3 - 1) ∧
        ((2 : ℝ) + 2 - 1) / ((5 : ℝ) + 3 - 1) < (2 : ℝ) / 3) ∧
      (cdpEntropy H₂) 1 0 0 0 0 < (cdpEntropy H₁) 1 0 0 0 0 ∧
      (cdpEntropy H₁) 1 0 0 0 0 < (cdpEntropy H) 1 0 0 0 0 := by
  intro H₁ H₂ H
  have hv₁ : (0 : Fin 5) ∈ (coreVertices H₁) 1 0 0 0 0 := by rw [coreVertices_slimFiveGraph]; simp
  have hv₂ : (0 : Fin 3) ∈ (coreVertices H₂) 1 0 0 0 0 := by rw [coreVertices_pathGraph_three]; simp
  have hk₁ : ((coreVertices H₁) 1 0 0 0 0).ncard = 2 := by
    rw [coreVertices_slimFiveGraph]; exact Set.ncard_pair (by decide)
  have hk₂ : ((coreVertices H₂) 1 0 0 0 0).ncard = 2 := by
    rw [coreVertices_pathGraph_three]; exact Set.ncard_pair (by decide)
  have hent₁ : (cdpEntropy H₁) 1 0 0 0 0 = Real.binEntropy (2 / 5 : ℝ) := by
    rw [((isSlimGraph_iff_cdpEntropy_eq_lowerBound H₁) connected_slimFiveGraph
        isSlimGraph_slimFiveGraph.2.1).mp isSlimGraph_slimFiveGraph, cdpEntropyLowerBound_def,
      hk₁, Fintype.card_fin]; norm_num
  have hent₂ : (cdpEntropy H₂) 1 0 0 0 0 = Real.binEntropy (1 / 3 : ℝ) := by
    rw [cdpEntropy_pathGraph_three_eq_lowerBound.2.2.2, cdpEntropyLowerBound_def,
      ← Real.binEntropy_one_sub]; norm_num
  have hentH : (cdpEntropy H) 1 0 0 0 0 = Real.binEntropy (3 / 7 : ℝ) := by
    rw [cdpEntropy_vertexCoalesce_eq_lowerBound isSlimGraph_slimFiveGraph
      isSlimGraph_pathGraph_three hv₁ hv₂, cdpEntropyLowerBound_def, Fintype.card_fin,
      Fintype.card_fin, hk₁, hk₂]; norm_num
  refine ⟨isSlimGraph_slimFiveGraph, isSlimGraph_pathGraph_three,
    not_cutVertex_slimFiveGraph_zero, not_cutVertex_pathGraph_three_zero, hv₁, hv₂,
    by norm_num, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩ <;>
  · first | rw [hent₂, hent₁] | rw [hent₁, hentH]
    exact Real.binEntropy_strictMonoOn ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num)

variable {V₁ V₂ : Type*}

private lemma cdpEntropy_vertexCoalesce_binEntropy_eq {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] {v₁ : V₁} {v₂ : V₂}
    (h₁ : (IsSlimGraph H₁)) (h₂ : (IsSlimGraph H₂))
    (hv₁ : v₁ ∈ (coreVertices H₁) 1 0 0 0 0) (hv₂ : v₂ ∈ (coreVertices H₂) 1 0 0 0 0) :
    let n₁ := Fintype.card V₁; let k₁ := ((coreVertices H₁) 1 0 0 0 0).ncard
    let n₂ := Fintype.card V₂; let k₂ := ((coreVertices H₂) 1 0 0 0 0).ncard
    (cdpEntropy H₁) 1 0 0 0 0 = Real.binEntropy ((k₁ : ℝ) / n₁) ∧
      (cdpEntropy H₂) 1 0 0 0 0 = Real.binEntropy ((k₂ : ℝ) / n₂) ∧
      (cdpEntropy ((vertexCoalesce H₁) v₁ H₂ v₂)) 1 0 0 0 0 =
        Real.binEntropy (((k₁ : ℝ) + k₂ - 1) / ((n₁ : ℝ) + n₂ - 1)) ∧
      (k₁ : ℝ) / n₁ ∈ Set.Icc (0 : ℝ) 1 ∧ (k₂ : ℝ) / n₂ ∈ Set.Icc (0 : ℝ) 1 := by
  intro n₁ k₁ n₂ k₂
  have hk₁_pos := ((coreVertices_nonempty H₁) 1 0 0 0 0
    ((isSingular_iff_isRoot_univAdjMatrix H₁).mp h₁.2.1)).ncard_pos
  have hk₂_pos := ((coreVertices_nonempty H₂) 1 0 0 0 0
    ((isSingular_iff_isRoot_univAdjMatrix H₂).mp h₂.2.1)).ncard_pos
  have hk₁_le : k₁ ≤ n₁ := (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq
    (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
  have hk₂_le : k₂ ≤ n₂ := (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq
    (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
  have he₁ := ((isSlimGraph_iff_cdpEntropy_eq_lowerBound H₁) h₁.1 h₁.2.1).mp h₁
  have he₂ := ((isSlimGraph_iff_cdpEntropy_eq_lowerBound H₂) h₂.1 h₂.2.1).mp h₂
  have heH := cdpEntropy_vertexCoalesce_eq_lowerBound h₁ h₂ hv₁ hv₂
  rw [cdpEntropyLowerBound_def] at he₁ he₂ heH
  rw [Nat.cast_sub (by omega : 1 ≤ k₁ + k₂), Nat.cast_sub (by omega : 1 ≤ n₁ + n₂),
    Nat.cast_add, Nat.cast_add, Nat.cast_one] at heH
  exact ⟨he₁, he₂, heH,
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk₁_le) (by positivity)⟩,
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk₂_le) (by positivity)⟩⟩

/-- **Sharp repair 1 (unconditional lower bound via strict concavity)**: under the strict mediant
inequality `k₁ / n₁ < (k₁ + k₂ - 1) / (n₁ + n₂ - 1) < k₂ / n₂`, the coalesced entropy strictly
exceeds `min (I_0(H₁)) (I_0(H₂))`. -/
theorem min_cdpEntropy_lt_vertexCoalesce {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] {v₁ : V₁} {v₂ : V₂}
    (h₁ : (IsSlimGraph H₁)) (h₂ : (IsSlimGraph H₂))
    (hv₁ : v₁ ∈ (coreVertices H₁) 1 0 0 0 0) (hv₂ : v₂ ∈ (coreVertices H₂) 1 0 0 0 0)
    (hmed : let n₁ := Fintype.card V₁; let k₁ := ((coreVertices H₁) 1 0 0 0 0).ncard
      let n₂ := Fintype.card V₂; let k₂ := ((coreVertices H₂) 1 0 0 0 0).ncard
      (k₁ : ℝ) / n₁ < ((k₁ : ℝ) + k₂ - 1) / ((n₁ : ℝ) + n₂ - 1) ∧
        ((k₁ : ℝ) + k₂ - 1) / ((n₁ : ℝ) + n₂ - 1) < (k₂ : ℝ) / n₂) :
    min ((cdpEntropy H₁) 1 0 0 0 0) ((cdpEntropy H₂) 1 0 0 0 0) <
      (cdpEntropy ((vertexCoalesce H₁) v₁ H₂ v₂)) 1 0 0 0 0 := by
  obtain ⟨he₁, he₂, heH, hp₁, hp₂⟩ := cdpEntropy_vertexCoalesce_binEntropy_eq h₁ h₂ hv₁ hv₂
  rw [he₁, he₂, heH]
  set p₁ : ℝ := ((coreVertices H₁) 1 0 0 0 0).ncard / Fintype.card V₁
  set p₂ : ℝ := ((coreVertices H₂) 1 0 0 0 0).ncard / Fintype.card V₂
  set p : ℝ := (((coreVertices H₁) 1 0 0 0 0).ncard + ((coreVertices H₂) 1 0 0 0 0).ncard - 1 : ℝ) /
      (Fintype.card V₁ + Fintype.card V₂ - 1 : ℝ)
  have hden : 0 < p₂ - p₁ := sub_pos.mpr (hmed.1.trans hmed.2)
  let a : ℝ := (p₂ - p) / (p₂ - p₁); let b : ℝ := (p - p₁) / (p₂ - p₁)
  rw [← show a • p₁ + b • p₂ = p by simp only [smul_eq_mul, a, b]; field_simp [hden.ne']; ring]
  exact Real.strictConcave_binEntropy.lt_on_open_segment' hp₁ hp₂ (hmed.1.trans hmed.2).ne
    (div_pos (sub_pos.mpr hmed.2) hden) (div_pos (sub_pos.mpr hmed.1) hden)
    (by simp only [a, b, ← add_div]; field_simp [hden.ne']; ring)

/-- **Sharp repair 2a (betweenness on `[0, 1/2]`)**: if additionally `k₂ / n₂ ≤ 1 / 2`, then
`I_0(H₁) < I_0(H₁ ∘ H₂) < I_0(H₂)`. -/
theorem cdpEntropy_vertexCoalesce_between_of_le_half {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] {v₁ : V₁} {v₂ : V₂}
    (h₁ : (IsSlimGraph H₁)) (h₂ : (IsSlimGraph H₂))
    (hv₁ : v₁ ∈ (coreVertices H₁) 1 0 0 0 0) (hv₂ : v₂ ∈ (coreVertices H₂) 1 0 0 0 0)
    (hmed : let n₁ := Fintype.card V₁; let k₁ := ((coreVertices H₁) 1 0 0 0 0).ncard
      let n₂ := Fintype.card V₂; let k₂ := ((coreVertices H₂) 1 0 0 0 0).ncard
      (k₁ : ℝ) / n₁ < ((k₁ : ℝ) + k₂ - 1) / ((n₁ : ℝ) + n₂ - 1) ∧
        ((k₁ : ℝ) + k₂ - 1) / ((n₁ : ℝ) + n₂ - 1) < (k₂ : ℝ) / n₂)
    (hhalf : (((coreVertices H₂) 1 0 0 0 0).ncard : ℝ) / Fintype.card V₂ ≤ 1 / 2) :
    (cdpEntropy H₁) 1 0 0 0 0 < (cdpEntropy ((vertexCoalesce H₁) v₁ H₂ v₂)) 1 0 0 0 0 ∧
      (cdpEntropy ((vertexCoalesce H₁) v₁ H₂ v₂)) 1 0 0 0 0 < (cdpEntropy H₂) 1 0 0 0 0 := by
  obtain ⟨he₁, he₂, heH, hp₁, _⟩ := cdpEntropy_vertexCoalesce_binEntropy_eq h₁ h₂ hv₁ hv₂
  rw [he₁, he₂, heH]; rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num] at hhalf
  exact ⟨Real.binEntropy_strictMonoOn ⟨hp₁.1, (hmed.1.trans hmed.2).le.trans hhalf⟩
      ⟨hp₁.1.trans hmed.1.le, hmed.2.le.trans hhalf⟩ hmed.1,
    Real.binEntropy_strictMonoOn ⟨hp₁.1.trans hmed.1.le, hmed.2.le.trans hhalf⟩
      ⟨hp₁.1.trans (hmed.1.trans hmed.2).le, hhalf⟩ hmed.2⟩

/-- **Sharp repair 2b (betweenness on `[1/2, 1]`)**: if additionally `1 / 2 ≤ k₁ / n₁`, then
`I_0(H₂) < I_0(H₁ ∘ H₂) < I_0(H₁)`. -/
theorem cdpEntropy_vertexCoalesce_between_of_half_le {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] {v₁ : V₁} {v₂ : V₂}
    (h₁ : (IsSlimGraph H₁)) (h₂ : (IsSlimGraph H₂))
    (hv₁ : v₁ ∈ (coreVertices H₁) 1 0 0 0 0) (hv₂ : v₂ ∈ (coreVertices H₂) 1 0 0 0 0)
    (hmed : let n₁ := Fintype.card V₁; let k₁ := ((coreVertices H₁) 1 0 0 0 0).ncard
      let n₂ := Fintype.card V₂; let k₂ := ((coreVertices H₂) 1 0 0 0 0).ncard
      (k₁ : ℝ) / n₁ < ((k₁ : ℝ) + k₂ - 1) / ((n₁ : ℝ) + n₂ - 1) ∧
        ((k₁ : ℝ) + k₂ - 1) / ((n₁ : ℝ) + n₂ - 1) < (k₂ : ℝ) / n₂)
    (hhalf : 1 / 2 ≤ (((coreVertices H₁) 1 0 0 0 0).ncard : ℝ) / Fintype.card V₁) :
    (cdpEntropy H₂) 1 0 0 0 0 < (cdpEntropy ((vertexCoalesce H₁) v₁ H₂ v₂)) 1 0 0 0 0 ∧
      (cdpEntropy ((vertexCoalesce H₁) v₁ H₂ v₂)) 1 0 0 0 0 < (cdpEntropy H₁) 1 0 0 0 0 := by
  obtain ⟨he₁, he₂, heH, _, hp₂⟩ := cdpEntropy_vertexCoalesce_binEntropy_eq h₁ h₂ hv₁ hv₂
  rw [he₁, he₂, heH]; rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num] at hhalf
  exact ⟨Real.binEntropy_strictAntiOn ⟨hhalf.trans hmed.1.le, hmed.2.le.trans hp₂.2⟩
      ⟨hhalf.trans (hmed.1.trans hmed.2).le, hp₂.2⟩ hmed.2,
    Real.binEntropy_strictAntiOn ⟨hhalf, (hmed.1.trans hmed.2).le.trans hp₂.2⟩
      ⟨hhalf.trans hmed.1.le, hmed.2.le.trans hp₂.2⟩ hmed.1⟩

end MediantAndCounterexample

end Papers.arxiv_2012_04020
