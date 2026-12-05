module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Komatsu, Norio Konno, Iwao Sato, "A
   Characteristic Polynomial for The Transition Probability Matrix of A Correlated Random Walk
   on A Graph", arXiv:2012.09619, https://arxiv.org/abs/2012.09619v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2012_09619.GroverCRW
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Grover-Induced Correlated Random Walk on Semiregular Bipartite Graphs

Formalizes Section 6 of Komatsu, Konno, and Sato (`arXiv:2012.09619`), computing the determinant
expression, characteristic polynomial, and full complex spectrum of the Grover-induced correlated
random walk transition probability matrix `groverCRWMatrix` on an `(r, s)`-semiregular bipartite
graph.

## Main declarations

- `Papers.arxiv_2012_09619.IsSemiregularBipartite`,
  `Papers.arxiv_2012_09619.IsSemiregularBipartite.card_add_card`,
  `Papers.arxiv_2012_09619.IsSemiregularBipartite.card_mul_left_eq_card_edgeFinset`,
  `Papers.arxiv_2012_09619.IsSemiregularBipartite.card_mul_right_eq_card_edgeFinset`,
  `Papers.arxiv_2012_09619.IsSemiregularBipartite.card_reduced_two_step_left`,
  `Papers.arxiv_2012_09619.IsSemiregularBipartite.card_reduced_two_step_right`.
- `Papers.arxiv_2012_09619.bipartiteVertexEquiv`, `Papers.arxiv_2012_09619.biadjMatrix`,
  `Papers.arxiv_2012_09619.adjMatrix_reindex_bipartite`,
  `Papers.arxiv_2012_09619.bipartite_adjMatrix_charpoly_factor`,
  `Papers.arxiv_2012_09619.bipartite_adjMatrix_det_factor`,
  `Papers.arxiv_2012_09619.exists_bipartite_adjMatrix_spectrum`,
  `Papers.arxiv_2012_09619.roots_charpoly_adjMatrix_complex`,
  `Papers.arxiv_2012_09619.prod_sq_sub_eq_of_bipartite_spec`.
- `Papers.arxiv_2012_09619.thm_semiregular_crw_det_cleared`,
  `Papers.arxiv_2012_09619.thm_semiregular_crw_det_zpow`,
  `Papers.arxiv_2012_09619.thm_semiregular_crw_det`.
- `Papers.arxiv_2012_09619.cor_semiregular_crw_charpoly_det`,
  `Papers.arxiv_2012_09619.cor_semiregular_crw_charpoly_det_zpow`,
  `Papers.arxiv_2012_09619.semiregularCRWInnerRoot`,
  `Papers.arxiv_2012_09619.cor_semiregular_crw_charpoly_roots`,
  `Papers.arxiv_2012_09619.cor_semiregular_crw_spec`.
- `Papers.arxiv_2012_09619.semiregular_crw_printed_minus_sign_counterexample`.

## Source correspondence

Corresponds to Section 6 (`main.tex`, lines 585–961,
`arXiv:2012.09619`):
- Semiregular bipartite definition and reduced 2-step regularity (lines 594–601):
  `IsSemiregularBipartite`, `IsSemiregularBipartite.card_reduced_two_step_left`,
  `IsSemiregularBipartite.card_reduced_two_step_right`.
- Bipartite block decomposition and spectral symmetry (lines 609–611, 658–718, 836–852):
  `bipartiteVertexEquiv`, `biadjMatrix`, `adjMatrix_reindex_bipartite`,
  `bipartite_adjMatrix_charpoly_factor`, `exists_bipartite_adjMatrix_spectrum`,
  `prod_sq_sub_eq_of_bipartite_spec`.
- Theorem 6 (lines 604–619, proof lines 622–884): `thm_semiregular_crw_det`,
  `thm_semiregular_crw_det_cleared`, `thm_semiregular_crw_det_zpow`.
- Corollary 4 (lines 892–907): `cor_semiregular_crw_charpoly_det`,
  `cor_semiregular_crw_charpoly_det_zpow`.
- Corollary 5 (lines 915–960): `cor_semiregular_crw_charpoly_roots`,
  `cor_semiregular_crw_spec`.

## Formalization Notes

In `main.tex` (`arXiv:2012.09619`, lines 614–617), the printed
statement of Theorem 6 has minus signs `(1 - u^2(4/r - 1))` and `(1 - u^2(4/s - 1))`, whereas
its own proof (lines 878–881) and Corollaries 4 and 5 (lines 902–938) derive and use plus signs
`(1 + u^2(4/r - 1))` and `(1 + u^2(4/s - 1))`. We prove the repaired `+`-sign Theorem 6
(`thm_semiregular_crw_det`, `thm_semiregular_crw_det_cleared`, `thm_semiregular_crw_det_zpow`)
and exhibit a counterexample to the printed `-`-sign RHS on `K_{2,2}`
(`semiregular_crw_printed_minus_sign_counterexample`). Theorem 6 and Corollaries 4–5 also require
`|V| ≤ |E(G)|` for nonnegative integer exponents `|E(G)| - |V|` (trees satisfy `|E(G)| = |V| - 1`
and are covered by the cleared and `zpow` forms).

All results use only standard Lean axioms.
-/

public section

open Finset Matrix Polynomial SimpleGraph

namespace Papers.arxiv_2012_09619

/-! ### 1. Semiregular Bipartite Graphs and Reduced 2-Step Paths -/

section SemiregularBipartite

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- A finite simple graph `G` is `(r, s)`-semiregular bipartite with bipartition `(A, B)` if
`G.IsBipartiteWith (A : Set V) (B : Set V)`, `A ∪ B = Finset.univ`, every vertex in `A` has
degree `r`, and every vertex in `B` has degree `s`. -/
def IsSemiregularBipartite (A B : Finset V) (r s : ℕ) : Prop :=
  G.IsBipartiteWith (A : Set V) (B : Set V) ∧ A ∪ B = Finset.univ ∧
    (∀ v ∈ A, G.degree v = r) ∧ (∀ w ∈ B, G.degree w = s)

/-- Unfolding characterization of `IsSemiregularBipartite`. -/
@[simp, grind =]
theorem isSemiregularBipartite_iff (A B : Finset V) (r s : ℕ) :
    IsSemiregularBipartite G A B r s ↔
      G.IsBipartiteWith (A : Set V) (B : Set V) ∧ A ∪ B = Finset.univ ∧
        (∀ v ∈ A, G.degree v = r) ∧ (∀ w ∈ B, G.degree w = s) :=
  Iff.rfl

private theorem card_darts_fst_eq_deg_sr (v : V) :
    (Finset.univ.filter fun e : G.Dart ↦ e.fst = v).card = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun a _ ↦ a.snd) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ h ↦ ?_)
    (fun w hw ↦ ⟨⟨(v, w), (G.mem_neighborFinset v w).mp hw⟩, by simp, rfl⟩)
  · rw [Finset.mem_filter] at ha; rw [G.mem_neighborFinset, ← ha.2]; exact a.adj
  · rw [Finset.mem_filter] at ha₁ ha₂
    exact Dart.ext _ _ (Prod.ext (ha₁.2.trans ha₂.2.symm) h)

variable {G} {A B : Finset V} {r s : ℕ}

/-- Swapping the two parts of an `(r, s)`-semiregular bipartite graph yields an
`(s, r)`-semiregular bipartite graph. -/
theorem IsSemiregularBipartite.symm (h : IsSemiregularBipartite G A B r s) :
    IsSemiregularBipartite G B A s r :=
  ⟨h.1.symm, by rw [Finset.union_comm]; exact h.2.1, h.2.2.2, h.2.2.1⟩

/-- The two parts `A` and `B` of a semiregular bipartite graph are disjoint. -/
theorem IsSemiregularBipartite.disjoint (h : IsSemiregularBipartite G A B r s) : Disjoint A B :=
  Finset.disjoint_coe.mp h.1.disjoint

/-- Every vertex belongs to either `A` or `B`. -/
theorem IsSemiregularBipartite.mem_or_mem (h : IsSemiregularBipartite G A B r s) (v : V) :
    v ∈ A ∨ v ∈ B :=
  Finset.mem_union.mp (h.2.1.symm ▸ Finset.mem_univ v)

/-- Any neighbor of a vertex in `A` lies in `B`. -/
theorem IsSemiregularBipartite.mem_right_of_adj (h : IsSemiregularBipartite G A B r s)
    {v w : V} (hv : v ∈ A) (hadj : G.Adj v w) : w ∈ B :=
  h.1.mem_of_mem_adj hv hadj

/-- Any neighbor of a vertex in `B` lies in `A`. -/
theorem IsSemiregularBipartite.mem_left_of_adj (h : IsSemiregularBipartite G A B r s)
    {v w : V} (hw : w ∈ B) (hadj : G.Adj w v) : v ∈ A :=
  h.1.mem_of_mem_adj' hw hadj.symm

/-- The vertex counts of the two parts sum to the total number of vertices: `|A| + |B| = |V|`. -/
theorem IsSemiregularBipartite.card_add_card (h : IsSemiregularBipartite G A B r s) :
    A.card + B.card = Fintype.card V := by
  rw [← Finset.card_union_of_disjoint h.disjoint, h.2.1, Finset.card_univ]

private theorem IsSemiregularBipartite.card_mul_eq_card_mul
    (h : IsSemiregularBipartite G A B r s) : A.card * r = B.card * s := by
  have hcard_filter (S : Finset V) :
      (Finset.univ.filter fun e : G.Dart ↦ e.fst ∈ S).card = ∑ v ∈ S, G.degree v := by
    have hbi : (Finset.univ.filter fun e : G.Dart ↦ e.fst ∈ S) =
        S.biUnion fun v ↦ Finset.univ.filter fun e : G.Dart ↦ e.fst = v := by ext e; simp
    rw [hbi, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun v _ ↦ card_darts_fst_eq_deg_sr G v
    · intro u _ v _ huv; simp only [Function.onFun, Finset.disjoint_left]
      intro e heu hev; rw [Finset.mem_filter] at heu hev; exact huv (heu.2.symm.trans hev.2)
  have hsymm_card : (Finset.univ.filter fun e : G.Dart ↦ e.fst ∈ A).card =
      (Finset.univ.filter fun e : G.Dart ↦ e.fst ∈ B).card := by
    refine Finset.card_bij (fun e _ ↦ e.symm) (fun e he ↦ ?_) (fun e₁ _ e₂ _ h12 ↦ ?_)
      (fun e he ↦ ⟨e.symm, ?_, by simp⟩)
    · rw [Finset.mem_filter] at he ⊢; exact ⟨Finset.mem_univ _, h.mem_right_of_adj he.2 e.adj⟩
    · exact (Dart.symm_symm e₁).symm.trans ((congrArg Dart.symm h12).trans (Dart.symm_symm e₂))
    · rw [Finset.mem_filter] at he ⊢; exact ⟨Finset.mem_univ _, h.mem_left_of_adj he.2 e.adj⟩
  have hA : ∑ v ∈ A, G.degree v = A.card * r := by
    rw [Finset.sum_congr rfl h.2.2.1, Finset.sum_const, smul_eq_mul]
  have hB : ∑ w ∈ B, G.degree w = B.card * s := by
    rw [Finset.sum_congr rfl h.2.2.2, Finset.sum_const, smul_eq_mul]
  rw [← hA, ← hB, ← hcard_filter A, ← hcard_filter B, hsymm_card]

/-- In an `(r, s)`-semiregular bipartite graph, `|A| * r = |E(G)|`. -/
theorem IsSemiregularBipartite.card_mul_left_eq_card_edgeFinset
    (h : IsSemiregularBipartite G A B r s) : A.card * r = G.edgeFinset.card := by
  have hsum : A.card * r + B.card * s = 2 * G.edgeFinset.card := by
    have hA : ∑ v ∈ A, G.degree v = A.card * r := by
      rw [Finset.sum_congr rfl h.2.2.1, Finset.sum_const, smul_eq_mul]
    have hB : ∑ w ∈ B, G.degree w = B.card * s := by
      rw [Finset.sum_congr rfl h.2.2.2, Finset.sum_const, smul_eq_mul]
    rw [← hA, ← hB, ← Finset.sum_union h.disjoint, h.2.1]
    exact G.sum_degrees_eq_twice_card_edges
  have heq := h.card_mul_eq_card_mul; omega

/-- In an `(r, s)`-semiregular bipartite graph, `|B| * s = |E(G)|`. -/
theorem IsSemiregularBipartite.card_mul_right_eq_card_edgeFinset
    (h : IsSemiregularBipartite G A B r s) : B.card * s = G.edgeFinset.card :=
  h.symm.card_mul_left_eq_card_edgeFinset

/-- Regularity of the reduced 2-step graph `G^{[1]}`: in a `(q₁ + 1, q₂ + 1)`-semiregular
bipartite graph, every vertex `v ∈ A` is the origin of `(q₁ + 1) * q₂` backtracking-free 2-dart
walks `(e₁, e₂)`. -/
theorem IsSemiregularBipartite.card_reduced_two_step_left {q₁ q₂ : ℕ}
    (h : IsSemiregularBipartite G A B (q₁ + 1) (q₂ + 1)) {v : V} (hv : v ∈ A) :
    (Finset.univ.filter fun p : G.Dart × G.Dart ↦
      p.1.fst = v ∧ p.1.snd = p.2.fst ∧ p.2 ≠ p.1.symm).card = (q₁ + 1) * q₂ := by
  let S₁ : Finset G.Dart := Finset.univ.filter fun e : G.Dart ↦ e.fst = v
  let S₂ (e₁ : G.Dart) : Finset G.Dart :=
    (Finset.univ.filter fun e₂ : G.Dart ↦ e₂.fst = e₁.snd).erase e₁.symm
  have hbij : (Finset.univ.filter fun p : G.Dart × G.Dart ↦
      p.1.fst = v ∧ p.1.snd = p.2.fst ∧ p.2 ≠ p.1.symm).card = (S₁.sigma S₂).card := by
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) (fun p hp ↦ ?_)
      (fun _ _ _ _ h12 ↦ Prod.ext (congrArg Sigma.fst h12) (congrArg Sigma.snd h12))
      (fun q hq ↦ ⟨(q.1, q.2), ?_, rfl⟩)
    · rw [Finset.mem_filter] at hp; rw [Finset.mem_sigma]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1⟩,
        Finset.mem_erase.mpr ⟨hp.2.2.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.2.1.symm⟩⟩⟩
    · rw [Finset.mem_sigma] at hq
      have h2 := Finset.mem_erase.mp hq.2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq.1).2, (Finset.mem_filter.mp h2.2).2.symm, h2.1⟩
  have hcard₂ : ∀ e₁ ∈ S₁, (S₂ e₁).card = q₂ := by
    intro e₁ he₁
    have hsndB : e₁.snd ∈ B := h.mem_right_of_adj ((Finset.mem_filter.mp he₁).2 ▸ hv) e₁.adj
    have hmem : e₁.symm ∈ Finset.univ.filter (fun e₂ : G.Dart ↦ e₂.fst = e₁.snd) := by simp
    rw [Finset.card_erase_of_mem hmem, card_darts_fst_eq_deg_sr G e₁.snd, h.2.2.2 _ hsndB]; omega
  rw [hbij, Finset.card_sigma, Finset.sum_congr rfl hcard₂, Finset.sum_const, smul_eq_mul,
    card_darts_fst_eq_deg_sr G v, h.2.2.1 v hv]

/-- Regularity of the reduced 2-step graph `G^{[2]}`: in a `(q₁ + 1, q₂ + 1)`-semiregular
bipartite graph, every vertex `w ∈ B` is the origin of `(q₂ + 1) * q₁` backtracking-free 2-dart
walks `(e₁, e₂)`. -/
theorem IsSemiregularBipartite.card_reduced_two_step_right {q₁ q₂ : ℕ}
    (h : IsSemiregularBipartite G A B (q₁ + 1) (q₂ + 1)) {w : V} (hw : w ∈ B) :
    (Finset.univ.filter fun p : G.Dart × G.Dart ↦
      p.1.fst = w ∧ p.1.snd = p.2.fst ∧ p.2 ≠ p.1.symm).card = (q₂ + 1) * q₁ :=
  h.symm.card_reduced_two_step_left hw

end SemiregularBipartite

/-! ### 2. Bipartite Block Adjacency Matrix and Spectral Symmetry -/

section BipartiteSpectrum

variable {V : Type*}

/-- Canonical equivalence `A ⊕ B ≃ V` induced by a partition `Disjoint A B` with
`A ∪ B = Finset.univ`. -/
def bipartiteVertexEquiv [DecidableEq V] [Fintype V] {A B : Finset V}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ) : A ⊕ B ≃ V where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun v :=
    if hv : v ∈ A then Sum.inl ⟨v, hv⟩
    else Sum.inr ⟨v, (Finset.mem_union.mp (huniv.symm ▸ Finset.mem_univ v)).resolve_left hv⟩
  left_inv x := by
    rcases x with ⟨v, hv⟩ | ⟨w, hw⟩
    · simp [hv]
    · simp [Finset.disjoint_right.mp hdisj hw]
  right_inv v := by by_cases hv : v ∈ A <;> simp [hv]

/-- Evaluation of `bipartiteVertexEquiv` on the left summand `A`. -/
@[simp, grind =]
theorem bipartiteVertexEquiv_inl [DecidableEq V] [Fintype V] {A B : Finset V}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ) (v : A) :
    bipartiteVertexEquiv hdisj huniv (Sum.inl v) = v.1 := by rfl

/-- Evaluation of `bipartiteVertexEquiv` on the right summand `B`. -/
@[simp, grind =]
theorem bipartiteVertexEquiv_inr [DecidableEq V] [Fintype V] {A B : Finset V}
    (hdisj : Disjoint A B) (huniv : A ∪ B = Finset.univ) (w : B) :
    bipartiteVertexEquiv hdisj huniv (Sum.inr w) = w.1 := by rfl

/-- The biadjacency matrix `E : Matrix A B R` of `G` between `A` and `B`. -/
def biadjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (R : Type*)
    [Zero R] [One R] : Matrix A B R :=
  Matrix.of fun v w ↦ if G.Adj v.1 w.1 then 1 else 0

/-- Definitional expansion of `biadjMatrix`. -/
theorem biadjMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (R : Type*)
    [Zero R] [One R] :
    biadjMatrix G A B R = Matrix.of fun v w ↦ if G.Adj v.1 w.1 then 1 else 0 := by rfl

/-- Entrywise formula for `biadjMatrix`. -/
@[simp, grind =]
theorem biadjMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (R : Type*)
    [Zero R] [One R] (v : A) (w : B) :
    biadjMatrix G A B R v w = if G.Adj v.1 w.1 then 1 else 0 := by rfl

/-- Entrywise cast of `biadjMatrix G A B ℝ` to `ℂ` yields `biadjMatrix G A B ℂ`. -/
theorem biadjMatrix_map_ofReal (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    (biadjMatrix G A B ℝ).map Complex.ofRealHom = biadjMatrix G A B ℂ := by
  ext v w; simp only [Matrix.map_apply, biadjMatrix_apply]; split_ifs <;> simp

/-- Reindexing `G.adjMatrix R` along `bipartiteVertexEquiv` yields `fromBlocks 0 E Eᵀ 0`. -/
theorem adjMatrix_reindex_bipartite (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {A B : Finset V} (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (huniv : A ∪ B = Finset.univ) (R : Type*) [Semiring R] :
    (G.adjMatrix R).reindex
        (bipartiteVertexEquiv (Finset.disjoint_coe.mp hbip.disjoint) huniv).symm
        (bipartiteVertexEquiv (Finset.disjoint_coe.mp hbip.disjoint) huniv).symm =
      Matrix.fromBlocks 0 (biadjMatrix G A B R) (biadjMatrix G A B R)ᵀ 0 := by
  ext x y
  rcases x with v | w <;> rcases y with v' | w'
  · have hna : ¬ G.Adj v.1 v'.1 := fun hadj ↦
      Finset.disjoint_left.mp (Finset.disjoint_coe.mp hbip.disjoint) v'.2
        (hbip.mem_of_mem_adj v.2 hadj)
    simp [hna]
  · simp
  · simp [G.adj_comm]
  · have hna : ¬ G.Adj w.1 w'.1 := fun hadj ↦
      Finset.disjoint_right.mp (Finset.disjoint_coe.mp hbip.disjoint) w'.2
        (hbip.mem_of_mem_adj' w.2 hadj.symm)
    simp [hna]

private theorem det_fromBlocks_scalar_diag {α β K : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Field K] (hle : Fintype.card α ≤ Fintype.card β)
    (a d : K) (hd : d ≠ 0) (B : Matrix α β K) (C : Matrix β α K) :
    (Matrix.fromBlocks (a • (1 : Matrix α α K)) B C (d • (1 : Matrix β β K))).det =
      d ^ (Fintype.card β - Fintype.card α) * ((a * d) • (1 : Matrix α α K) - B * C).det := by
  let _ : Invertible (d • (1 : Matrix β β K)) :=
    Invertible.mk (d⁻¹ • (1 : Matrix β β K))
      (by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hd,
        one_smul])
      (by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hd,
        one_smul])
  have hinv : ⅟(d • (1 : Matrix β β K)) = d⁻¹ • (1 : Matrix β β K) := rfl
  rw [Matrix.det_fromBlocks₂₂, Matrix.det_smul, Matrix.det_one, mul_one, hinv]
  have hpow : d ^ Fintype.card β = d ^ (Fintype.card β - Fintype.card α) * d ^ Fintype.card α := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow, mul_assoc, ← Matrix.det_smul]
  congr 2
  rw [smul_sub, smul_smul, mul_comm d a, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    smul_smul, mul_inv_cancel₀ hd, one_smul]

private theorem eval_charpoly_eq_det_sr {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]
    (M : Matrix ι ι K) (x : K) : M.charpoly.eval x = (x • (1 : Matrix ι ι K) - M).det := by
  rw [Matrix.eval_charpoly]; congr 1; ext i j; by_cases hij : i = j <;> simp [hij]

private theorem poly_eq_of_eval_nat_add {K : Type*} [Field K] [CharZero K] (p q : Polynomial K)
    (N : ℕ) (h : ∀ k : ℕ, p.eval ((k + N : ℕ) : K) = q.eval ((k + N : ℕ) : K)) : p = q := by
  have hsub : p - q = 0 := by
    by_contra hne
    have hfin : {z : K | (p - q).IsRoot z}.Finite := Polynomial.finite_setOfPred_isRoot hne
    have hinf : (Set.range (fun k : ℕ ↦ ((k + N : ℕ) : K))).Infinite :=
      Set.infinite_range_of_injective fun a b hab ↦ by
        have : a + N = b + N := Nat.cast_injective hab; omega
    refine hinf (hfin.subset ?_)
    rintro _ ⟨k, rfl⟩
    change (p - q).eval ((k + N : ℕ) : K) = 0
    rw [Polynomial.eval_sub, sub_eq_zero]; exact h k
  exact sub_eq_zero.mp hsub

private theorem bipartite_adjMatrix_charpoly_factor_field (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {A B : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V)) (huniv : A ∪ B = Finset.univ)
    (hle : A.card ≤ B.card) (K : Type*) [Field K] [CharZero K] :
    (G.adjMatrix K).charpoly =
      Polynomial.X ^ (B.card - A.card) *
        (biadjMatrix G A B K * (biadjMatrix G A B K)ᵀ).charpoly.comp (Polynomial.X ^ 2) := by
  apply poly_eq_of_eval_nat_add _ _ 1
  intro k
  let lam : K := ((k + 1 : ℕ) : K)
  have hlam : lam ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let e := bipartiteVertexEquiv (Finset.disjoint_coe.mp hbip.disjoint) huniv
  have hdisj : Disjoint A B := Finset.disjoint_coe.mp hbip.disjoint
  have hreindex : (lam • (1 : Matrix V V K) - G.adjMatrix K).reindex e.symm e.symm =
      Matrix.fromBlocks (lam • (1 : Matrix A A K)) (-biadjMatrix G A B K)
        (-(biadjMatrix G A B K)ᵀ) (lam • (1 : Matrix B B K)) := by
    ext x y
    rcases x with v | w <;> rcases y with v' | w'
    · have hna : ¬ G.Adj v.1 v'.1 := fun ha ↦
        Finset.disjoint_left.mp hdisj v'.2 (hbip.mem_of_mem_adj v.2 ha)
      by_cases hv : v = v'
      · subst hv; simp [e]
      · simp [e, hna, hv, show v.1 ≠ v'.1 from fun h ↦ hv (Subtype.ext h)]
    · have hne : v.1 ≠ w'.1 := fun h ↦ Finset.disjoint_left.mp hdisj v.2 (h ▸ w'.2)
      simp [e, hne]
    · have hne : w.1 ≠ v'.1 := fun h ↦ Finset.disjoint_right.mp hdisj w.2 (h ▸ v'.2)
      simp [e, hne, G.adj_comm]
    · have hna : ¬ G.Adj w.1 w'.1 := fun ha ↦
        Finset.disjoint_right.mp hdisj w'.2 (hbip.mem_of_mem_adj' w.2 ha.symm)
      by_cases hw : w = w'
      · subst hw; simp [e]
      · simp [e, hna, hw, show w.1 ≠ w'.1 from fun h ↦ hw (Subtype.ext h)]
  have hdet : (lam • (1 : Matrix V V K) - G.adjMatrix K).det =
      lam ^ (B.card - A.card) *
        (lam ^ 2 • (1 : Matrix A A K) - biadjMatrix G A B K * (biadjMatrix G A B K)ᵀ).det := by
    rw [← Matrix.det_reindex_self e.symm, hreindex,
      det_fromBlocks_scalar_diag (by simpa using hle) lam lam hlam]
    simp [pow_two, Fintype.card_coe]
  rw [eval_charpoly_eq_det_sr, hdet, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, eval_charpoly_eq_det_sr]

/-- Characteristic polynomial factorization of the adjacency matrix of a bipartite graph with
`|A| ≤ |B|`: `charpoly (A(G)) = X^{|B| - |A|} * (charpoly (E Eᵀ)).comp (X²)`. -/
theorem bipartite_adjMatrix_charpoly_factor (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {A B : Finset V} (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (huniv : A ∪ B = Finset.univ) (hle : A.card ≤ B.card) :
    (G.adjMatrix ℝ).charpoly =
      Polynomial.X ^ (B.card - A.card) *
        (biadjMatrix G A B ℝ * (biadjMatrix G A B ℝ)ᵀ).charpoly.comp (Polynomial.X ^ 2) :=
  bipartite_adjMatrix_charpoly_factor_field G hbip huniv hle ℝ

/-- Determinant factorization `det (λ I - A(G)) = λ^{|B| - |A|} det (λ² I - E Eᵀ)` for any
bipartite graph with `|A| ≤ |B|` and any `lam : ℝ`. -/
theorem bipartite_adjMatrix_det_factor (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {A B : Finset V} (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (huniv : A ∪ B = Finset.univ) (hle : A.card ≤ B.card) (lam : ℝ) :
    (lam • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).det =
      lam ^ (B.card - A.card) *
        (lam ^ 2 • (1 : Matrix A A ℝ) - biadjMatrix G A B ℝ * (biadjMatrix G A B ℝ)ᵀ).det := by
  have h := congrArg (Polynomial.eval lam) (bipartite_adjMatrix_charpoly_factor G hbip huniv hle)
  simpa [eval_charpoly_eq_det_sr] using h

/-- Spectral symmetry of a bipartite graph: when `|A| ≤ |B|`, there exist nonnegative real numbers
`λ : Fin |A| → ℝ` such that the real eigenvalues of `A(G)` are `±λ_j` together with
`|B| - |A|` zeros. -/
theorem exists_bipartite_adjMatrix_spectrum (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {A B : Finset V} (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (huniv : A ∪ B = Finset.univ) (hle : A.card ≤ B.card) :
    ∃ lam : Fin A.card → ℝ, (∀ j, 0 ≤ lam j) ∧
      (G.adjMatrix ℝ).charpoly.roots =
        Multiset.replicate (B.card - A.card) 0 +
          (Finset.univ.val.bind fun j : Fin A.card ↦ ({lam j, -lam j} : Multiset ℝ)) := by
  let E : Matrix A B ℝ := biadjMatrix G A B ℝ
  have hpsd : (E * Eᵀ).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    · have hdot : star x ⬝ᵥ (E * Eᵀ) *ᵥ x = (Eᵀ *ᵥ x) ⬝ᵥ (Eᵀ *ᵥ x) := by
        rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose]
      rw [hdot]
      exact Finset.sum_nonneg fun w _ ↦ mul_self_nonneg _
  let e : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let lam : Fin A.card → ℝ := fun j ↦ Real.sqrt (hpsd.1.eigenvalues (e j))
  refine ⟨lam, fun j ↦ Real.sqrt_nonneg _, ?_⟩
  have hcp_M : (E * Eᵀ).charpoly =
      ∏ j : Fin A.card, (Polynomial.X - Polynomial.C ((lam j) ^ 2)) := by
    rw [hpsd.1.charpoly_eq]
    refine (Equiv.prod_comp e fun i : A ↦
      Polynomial.X - Polynomial.C (hpsd.1.eigenvalues i)).symm.trans ?_
    exact Finset.prod_congr rfl fun j _ ↦ by rw [Real.sq_sqrt (hpsd.eigenvalues_nonneg (e j))]
  have hcomp : (E * Eᵀ).charpoly.comp (Polynomial.X ^ 2) =
      ∏ j : Fin A.card,
        ((Polynomial.X - Polynomial.C (lam j)) * (Polynomial.X - Polynomial.C (-lam j))) := by
    rw [hcp_M, Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    simp only [map_pow, map_neg]; ring
  have hcp_G : (G.adjMatrix ℝ).charpoly = Polynomial.X ^ (B.card - A.card) *
      ∏ j : Fin A.card,
        ((Polynomial.X - Polynomial.C (lam j)) * (Polynomial.X - Polynomial.C (-lam j))) := by
    rw [bipartite_adjMatrix_charpoly_factor G hbip huniv hle, hcomp]
  have hprod_ne : (∏ j : Fin A.card,
      ((Polynomial.X - Polynomial.C (lam j)) * (Polynomial.X - Polynomial.C (-lam j)))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  rw [hcp_G, Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hprod_ne),
    Polynomial.roots_X_pow, Polynomial.roots_prod _ _ hprod_ne]
  congr 1
  · simp [Multiset.nsmul_singleton]
  · refine Multiset.bind_congr fun j _ ↦ ?_
    rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    ext x; simp [Multiset.insert_eq_cons]

private theorem ringHom_map_charpoly_sr {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [CommRing S] (φ : R →+* S) (M : Matrix ι ι R) : (M.map φ).charpoly = M.charpoly.map φ := by
  rw [Matrix.charpoly, Matrix.charpoly, ← Polynomial.coe_mapRingHom, RingHom.map_det]
  congr 1; ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply,
    Polynomial.coe_mapRingHom, Polynomial.map_sub, Polynomial.map_C]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- The complex eigenvalues of `G.adjMatrix ℂ` are the real eigenvalues of `G.adjMatrix ℝ` cast
to `ℂ`. -/
theorem roots_charpoly_adjMatrix_complex (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    (G.adjMatrix ℂ).charpoly.roots = (G.adjMatrix ℝ).charpoly.roots.map Complex.ofReal := by
  have hmap : (G.adjMatrix ℝ).map Complex.ofRealHom = G.adjMatrix ℂ := by
    ext u v; simp only [Matrix.map_apply, SimpleGraph.adjMatrix_apply]; split_ifs <;> simp
  have hsymm : (G.adjMatrix ℝ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact G.isSymm_adjMatrix
  have hcp_real : (G.adjMatrix ℝ).charpoly =
      ((G.adjMatrix ℝ).charpoly.roots.map fun t : ℝ ↦ Polynomial.X - Polynomial.C t).prod := by
    have hcp := hsymm.charpoly_eq
    have hroots : (G.adjMatrix ℝ).charpoly.roots = Finset.univ.val.map hsymm.eigenvalues := by
      rw [hcp, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
        Polynomial.X_sub_C_ne_zero _)]
      simp [Polynomial.roots_X_sub_C]
    rw [hroots, Multiset.map_map, Function.comp_def, hcp]; rfl
  have hcp_C : (G.adjMatrix ℂ).charpoly =
      ((G.adjMatrix ℝ).charpoly.roots.map fun t : ℝ ↦ Polynomial.X -
        Polynomial.C (t : ℂ)).prod := by
    conv_lhs =>
      rw [← hmap, ringHom_map_charpoly_sr, hcp_real, Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1; exact Multiset.map_congr rfl fun t _ ↦ by simp
  have hne : (0 : Polynomial ℂ) ∉ ((G.adjMatrix ℝ).charpoly.roots.map fun t : ℝ ↦
      Polynomial.X - Polynomial.C (t : ℂ)) := by
    intro hp; rcases Multiset.mem_map.mp hp with ⟨t, _, ht⟩
    exact Polynomial.X_sub_C_ne_zero (t : ℂ) ht
  rw [hcp_C, Polynomial.roots_multiset_prod _ hne, Multiset.bind_map]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]

private theorem map_biadj_mul_transpose (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    (biadjMatrix G A B ℝ * (biadjMatrix G A B ℝ)ᵀ).map Complex.ofRealHom =
      biadjMatrix G A B ℂ * (biadjMatrix G A B ℂ)ᵀ := by
  rw [Matrix.map_mul, biadjMatrix_map_ofReal]
  congr 1
  ext w v
  simp only [Matrix.map_apply, Matrix.transpose_apply, biadjMatrix_apply]
  split_ifs <;> simp

/-- For any `lam : Fin A.card → ℝ` matching the complex adjacency spectrum of a bipartite graph
with `|A| ≤ |B|`, `det (z I - (E Eᵀ)) = ∏ j, (z - (lam j : ℂ)²)`. -/
theorem prod_sq_sub_eq_of_bipartite_spec (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {A B : Finset V} (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (huniv : A ∪ B = Finset.univ) (hle : A.card ≤ B.card) (lam : Fin A.card → ℝ)
    (hspec : (G.adjMatrix ℂ).charpoly.roots =
      Multiset.replicate (B.card - A.card) (0 : ℂ) +
        (Finset.univ.val.bind fun j : Fin A.card ↦ ({(lam j : ℂ), -(lam j : ℂ)} : Multiset ℂ)))
    (z : ℂ) :
    (z • (1 : Matrix A A ℂ) -
        (biadjMatrix G A B ℝ * (biadjMatrix G A B ℝ)ᵀ).map Complex.ofRealHom).det =
      ∏ j : Fin A.card, (z - (lam j : ℂ) ^ 2) := by
  rw [map_biadj_mul_transpose]
  let P : Polynomial ℂ := (biadjMatrix G A B ℂ * (biadjMatrix G A B ℂ)ᵀ).charpoly
  let Q : Polynomial ℂ := ∏ j : Fin A.card, (Polynomial.X - Polynomial.C ((lam j : ℂ) ^ 2))
  have hG_splits : (G.adjMatrix ℂ).charpoly =
      ((G.adjMatrix ℂ).charpoly.roots.map fun a : ℂ ↦ Polynomial.X - Polynomial.C a).prod :=
    (IsAlgClosed.splits _).eq_prod_roots_of_monic (Matrix.charpoly_monic _)
  have hG_Q : (G.adjMatrix ℂ).charpoly =
      Polynomial.X ^ (B.card - A.card) * Q.comp (Polynomial.X ^ 2) := by
    rw [hG_splits, hspec, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
      Multiset.prod_replicate, map_zero, sub_zero, Multiset.map_bind, Multiset.prod_bind]
    congr 1
    rw [Polynomial.prod_comp, Finset.prod_eq_multiset_prod]
    congr 1; refine Multiset.map_congr rfl fun j _ ↦ ?_
    rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, map_pow, map_neg]; ring
  have hcomp_eq : P.comp (Polynomial.X ^ 2) = Q.comp (Polynomial.X ^ 2) :=
    mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero)
      ((bipartite_adjMatrix_charpoly_factor_field G hbip huniv hle ℂ).symm.trans hG_Q)
  have hPQ : P = Q := by
    have hsub : P - Q = 0 := by
      by_contra hne
      have hfin : {w : ℂ | (P - Q).IsRoot w}.Finite := Polynomial.finite_setOfPred_isRoot hne
      have hinf : (Set.range (fun k : ℕ ↦ ((k ^ 2 : ℕ) : ℂ))).Infinite :=
        Set.infinite_range_of_injective fun a b hab ↦ by
          have : a ^ 2 = b ^ 2 := Nat.cast_injective hab; nlinarith
      refine hinf (hfin.subset ?_)
      rintro _ ⟨k, rfl⟩
      change (P - Q).eval ((k ^ 2 : ℕ) : ℂ) = 0
      have hev := congrArg (Polynomial.eval (k : ℂ)) hcomp_eq
      simp only [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X] at hev
      rw [Polynomial.eval_sub, sub_eq_zero, Nat.cast_pow]; exact hev
    exact sub_eq_zero.mp hsub
  simpa [P, Q, eval_charpoly_eq_det_sr, Polynomial.eval_prod] using congrArg (Polynomial.eval z) hPQ

private theorem spec_real_to_complex (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {A B : Finset V} (lam : Fin A.card → ℝ)
    (hspec : (G.adjMatrix ℝ).charpoly.roots =
      Multiset.replicate (B.card - A.card) (0 : ℝ) +
        (Finset.univ.val.bind fun j : Fin A.card ↦ ({lam j, -lam j} : Multiset ℝ))) :
    (G.adjMatrix ℂ).charpoly.roots =
      Multiset.replicate (B.card - A.card) (0 : ℂ) +
        (Finset.univ.val.bind fun j : Fin A.card ↦ ({(lam j : ℂ), -(lam j : ℂ)} : Multiset ℂ)) := by
  rw [roots_charpoly_adjMatrix_complex, hspec, Multiset.map_add, Multiset.map_replicate,
    Complex.ofReal_zero, Multiset.map_bind]
  congr 1; exact Multiset.bind_congr fun j _ ↦ by simp [Multiset.insert_eq_cons]

private theorem prod_linear_comb_of_bipartite_spec (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {A B : Finset V} (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (huniv : A ∪ B = Finset.univ) (hle : A.card ≤ B.card) (lam : Fin A.card → ℝ)
    (hspec : (G.adjMatrix ℝ).charpoly.roots =
      Multiset.replicate (B.card - A.card) (0 : ℝ) +
        (Finset.univ.val.bind fun j : Fin A.card ↦ ({lam j, -lam j} : Multiset ℝ)))
    (a b : ℂ) :
    (a • (1 : Matrix A A ℂ) - b • (biadjMatrix G A B ℂ * (biadjMatrix G A B ℂ)ᵀ)).det =
      ∏ j : Fin A.card, (a - b * (lam j : ℂ) ^ 2) := by
  by_cases hb : b = 0
  · subst hb; simp [Fintype.card_coe]
  · have hmat : a • (1 : Matrix A A ℂ) - b • (biadjMatrix G A B ℂ * (biadjMatrix G A B ℂ)ᵀ) =
        b • ((a / b) • (1 : Matrix A A ℂ) - biadjMatrix G A B ℂ * (biadjMatrix G A B ℂ)ᵀ) := by
      rw [smul_sub, smul_smul, mul_div_cancel₀ _ hb]
    rw [hmat, Matrix.det_smul, Fintype.card_coe, ← map_biadj_mul_transpose,
      prod_sq_sub_eq_of_bipartite_spec G hbip huniv hle lam (spec_real_to_complex G lam hspec)
        (a / b)]
    have hpow : b ^ A.card = ∏ _j : Fin A.card, b := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by field_simp [hb]

end BipartiteSpectrum

/-! ### 3. Theorem 6: Grover-Induced CRW Determinant on Semiregular Bipartite Graphs -/

section Theorem6

variable {V : Type*}

private theorem semiregular_crw_edgeSymmProd (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {A B : Finset V} {r s : ℕ} (hsr : IsSemiregularBipartite G A B r s)
    (u : ℂ) :
    edgeSymmProd G (fun e ↦
      1 - u ^ 2 * (4 / (G.degree e.fst : ℂ) - 1) * (4 / (G.degree e.snd : ℂ) - 1)) =
    (1 - u ^ 2 * (4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1)) ^ G.edgeFinset.card := by
  have hfun : (fun e : G.Dart ↦
      1 - u ^ 2 * (4 / (G.degree e.fst : ℂ) - 1) * (4 / (G.degree e.snd : ℂ) - 1)) =
      fun _ : G.Dart ↦ 1 - u ^ 2 * (4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1) := by
    funext e
    rcases hsr.mem_or_mem e.fst with hA | hB
    · rw [hsr.2.2.1 _ hA, hsr.2.2.2 _ (hsr.mem_right_of_adj hA e.adj)]
    · rw [hsr.2.2.2 _ hB, hsr.2.2.1 _ (hsr.mem_left_of_adj hB e.adj)]; ring
  rw [hfun, edgeSymmProd_const]

private theorem crw_deg_diag_semiregular (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {A B : Finset V} {r s : ℕ} (hsr : IsSemiregularBipartite G A B r s)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (u : ℂ)
    (hδ : 1 - u ^ 2 * (4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1) ≠ 0) {v : V} (hv : v ∈ A) :
    1 + u ^ 2 * crwDegMatrix G ℂ u v v =
      (1 + u ^ 2 * (4 / (s : ℂ) - 1)) /
        (1 - u ^ 2 * (4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1)) := by
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsC : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [crwDegMatrix_apply, ↓reduceIte]
  have hcongr :
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v),
        4 / (G.degree v : ℂ) ^ 2 * (4 / (G.degree d.snd : ℂ) - 1) /
          (1 - u ^ 2 * (4 / (G.degree v : ℂ) - 1) * (4 / (G.degree d.snd : ℂ) - 1))) =
      ∑ _d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v),
        4 / (r : ℂ) ^ 2 * (4 / (s : ℂ) - 1) /
          (1 - u ^ 2 * (4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1)) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hsndB : d.snd ∈ B := hsr.mem_right_of_adj ((Finset.mem_filter.mp hd).2 ▸ hv) d.adj
    rw [hsr.2.2.1 v hv, hsr.2.2.2 d.snd hsndB]
  rw [hcongr, Finset.sum_const, card_darts_fst_eq_deg_sr G v, hsr.2.2.1 v hv, nsmul_eq_mul]
  set δ : ℂ := 1 - u ^ 2 * (4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1)
  rw [eq_div_iff hδ, add_mul, one_mul, mul_assoc, mul_assoc, div_mul_cancel₀ _ hδ]
  dsimp only [δ]; field_simp [hrC, hsC]; ring

private theorem crw_pencil_reindex_semiregular (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {A B : Finset V} {r s : ℕ} (hsr : IsSemiregularBipartite G A B r s)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (u : ℂ)
    (hδ : 1 - u ^ 2 * (4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1) ≠ 0) :
    let e := bipartiteVertexEquiv hsr.disjoint hsr.2.1
    let δ : ℂ := 1 - u ^ 2 * (4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1)
    let α : ℂ := 4 / ((r : ℂ) * (s : ℂ) * δ)
    (1 - u • crwAdjMatrix G ℂ u + u ^ 2 • crwDegMatrix G ℂ u).reindex e.symm e.symm =
      Matrix.fromBlocks
        (((1 + u ^ 2 * (4 / (s : ℂ) - 1)) / δ) • (1 : Matrix A A ℂ))
        ((-u * α * ((s : ℂ) / (r : ℂ))) • biadjMatrix G A B ℂ)
        ((-u * α * ((r : ℂ) / (s : ℂ))) • (biadjMatrix G A B ℂ)ᵀ)
        (((1 + u ^ 2 * (4 / (r : ℂ) - 1)) / δ) • (1 : Matrix B B ℂ)) := by
  intro e δ α
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsC : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcomm : 1 - u ^ 2 * (4 / (s : ℂ) - 1) * (4 / (r : ℂ) - 1) = δ := by
    change _ = 1 - u ^ 2 * (4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1); ring
  ext x y
  rcases x with v | w <;> rcases y with v' | w'
  · have hna : ¬ G.Adj v.1 v'.1 := fun ha ↦
      Finset.disjoint_left.mp hsr.disjoint v'.2 (hsr.mem_right_of_adj v.2 ha)
    by_cases hv : v = v'
    · subst hv
      simpa [e, hna, δ] using crw_deg_diag_semiregular G hsr hr hs u hδ v.2
    · have hne : v.1 ≠ v'.1 := fun h ↦ hv (Subtype.ext h)
      simp [e, hna, hv, hne]
  · have hne : v.1 ≠ w'.1 := fun h ↦ Finset.disjoint_left.mp hsr.disjoint v.2 (h ▸ w'.2)
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, e,
      bipartiteVertexEquiv_inl, bipartiteVertexEquiv_inr, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, crwAdjMatrix_apply, crwDegMatrix_apply,
      Matrix.fromBlocks_apply₁₂, biadjMatrix_apply, hne, ↓reduceIte, mul_zero, add_zero, zero_sub]
    split_ifs with hadj
    · rw [hsr.2.2.1 v.1 v.2, hsr.2.2.2 w'.1 w'.2]
      change -(u * (4 / (r : ℂ) ^ 2 / δ)) = -u * (4 / ((r : ℂ) * (s : ℂ) * δ)) * ((s : ℂ) / r) * 1
      field_simp [hrC, hsC, hδ]
    · simp
  · have hne : w.1 ≠ v'.1 := fun h ↦ Finset.disjoint_right.mp hsr.disjoint w.2 (h ▸ v'.2)
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, e,
      bipartiteVertexEquiv_inr, bipartiteVertexEquiv_inl, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, crwAdjMatrix_apply, crwDegMatrix_apply,
      Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, biadjMatrix_apply, G.adj_comm, hne,
      ↓reduceIte, mul_zero, add_zero, zero_sub]
    split_ifs with hadj
    · rw [hsr.2.2.2 w.1 w.2, hsr.2.2.1 v'.1 v'.2, hcomm]
      change -(u * (4 / (s : ℂ) ^ 2 / δ)) = -u * (4 / ((r : ℂ) * (s : ℂ) * δ)) * ((r : ℂ) / s) * 1
      field_simp [hrC, hsC, hδ]
    · simp
  · have hna : ¬ G.Adj w.1 w'.1 := fun ha ↦
      Finset.disjoint_right.mp hsr.disjoint w'.2 (hsr.mem_left_of_adj w.2 ha)
    by_cases hw : w = w'
    · subst hw
      have hδ' : 1 - u ^ 2 * (4 / (s : ℂ) - 1) * (4 / (r : ℂ) - 1) ≠ 0 := hcomm ▸ hδ
      have hd := crw_deg_diag_semiregular G hsr.symm hs hr u hδ' w.2
      rw [hcomm] at hd
      simpa [e, hna, δ] using hd
    · have hne : w.1 ≠ w'.1 := fun h ↦ hw (Subtype.ext h)
      simp [e, hna, hw, hne]

private theorem thm_semiregular_crw_det_cleared_of_ne (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {A B : Finset V} {r s : ℕ}
    (hsr : IsSemiregularBipartite G A B r s) (hr : 1 ≤ r) (hs : 1 ≤ s) (hle : A.card ≤ B.card)
    (lam : Fin A.card → ℝ)
    (hspec : (G.adjMatrix ℝ).charpoly.roots =
      Multiset.replicate (B.card - A.card) (0 : ℝ) +
        (Finset.univ.val.bind fun j : Fin A.card ↦ ({lam j, -lam j} : Multiset ℝ)))
    (u : ℂ) (hδ : 1 - u ^ 2 * (4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1) ≠ 0)
    (hpB : 1 + u ^ 2 * (4 / (r : ℂ) - 1) ≠ 0) :
    (1 - u ^ 2 * (4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1)) ^ Fintype.card V *
        (1 - u • groverCRWMatrix G ℂ).det =
      (1 - u ^ 2 * (4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1)) ^ G.edgeFinset.card *
        (1 + u ^ 2 * (4 / (r : ℂ) - 1)) ^ (B.card - A.card) *
        ∏ j : Fin A.card,
          ((1 + u ^ 2 * (4 / (s : ℂ) - 1)) * (1 + u ^ 2 * (4 / (r : ℂ) - 1)) -
            16 * ((lam j : ℂ) ^ 2 / ((r : ℂ) ^ 2 * (s : ℂ) ^ 2)) * u ^ 2) := by
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsC : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu : ∀ d : G.Dart,
      1 - u ^ 2 * (4 / (G.degree d.fst : ℂ) - 1) * (4 / (G.degree d.snd : ℂ) - 1) ≠ 0 := by
    intro d
    rcases hsr.mem_or_mem d.fst with hA | hB
    · rw [hsr.2.2.1 _ hA, hsr.2.2.2 _ (hsr.mem_right_of_adj hA d.adj)]; exact hδ
    · rw [hsr.2.2.2 _ hB, hsr.2.2.1 _ (hsr.mem_left_of_adj hB d.adj)]
      simpa [mul_assoc, mul_comm (4 / (s : ℂ) - 1)] using hδ
  rw [thm_groverCRW_det G ℂ u hu, semiregular_crw_edgeSymmProd G hsr u]
  set δ : ℂ := 1 - u ^ 2 * (4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1)
  set pA : ℂ := 1 + u ^ 2 * (4 / (s : ℂ) - 1)
  set pB : ℂ := 1 + u ^ 2 * (4 / (r : ℂ) - 1)
  set α : ℂ := 4 / ((r : ℂ) * (s : ℂ) * δ)
  let e := bipartiteVertexEquiv hsr.disjoint hsr.2.1
  rw [← Matrix.det_reindex_self e.symm, crw_pencil_reindex_semiregular G hsr hr hs u hδ,
    det_fromBlocks_scalar_diag (by simpa using hle) (pA / δ) (pB / δ) (div_ne_zero hpB hδ)]
  have hBC : ((-u * α * ((s : ℂ) / (r : ℂ))) • biadjMatrix G A B ℂ) *
        ((-u * α * ((r : ℂ) / (s : ℂ))) • (biadjMatrix G A B ℂ)ᵀ) =
      (u ^ 2 * α ^ 2) • (biadjMatrix G A B ℂ * (biadjMatrix G A B ℂ)ᵀ) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; field_simp [hrC, hsC]
  rw [hBC, Fintype.card_coe, Fintype.card_coe,
    prod_linear_comb_of_bipartite_spec G hsr.1 hsr.2.1 hle lam hspec
      ((pA / δ) * (pB / δ)) (u ^ 2 * α ^ 2)]
  set Q : ℂ := ∏ j : Fin A.card,
    (pA * pB - 16 * ((lam j : ℂ) ^ 2 / ((r : ℂ) ^ 2 * (s : ℂ) ^ 2)) * u ^ 2)
  have hprod_factor :
      (∏ j : Fin A.card, ((pA / δ) * (pB / δ) - u ^ 2 * α ^ 2 * (lam j : ℂ) ^ 2)) =
        Q / (δ ^ 2) ^ A.card := by
    have hpow : (δ ^ 2) ^ A.card = ∏ _j : Fin A.card, δ ^ 2 := by simp
    rw [hpow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    change (pA / δ) * (pB / δ) - u ^ 2 * (4 / ((r : ℂ) * (s : ℂ) * δ)) ^ 2 * (lam j : ℂ) ^ 2 = _
    field_simp [hrC, hsC, hδ]; ring
  rw [hprod_factor, div_pow, ← pow_mul]
  have hν : Fintype.card V = (B.card - A.card) + 2 * A.card := by
    have := hsr.card_add_card; omega
  rw [hν, pow_add]
  have hpow1 : δ ^ (B.card - A.card) ≠ 0 := pow_ne_zero _ hδ
  have hpow2 : δ ^ (2 * A.card) ≠ 0 := pow_ne_zero _ hδ
  field_simp [hpow1, hpow2]

private theorem eval_det_one_sub_X_smul (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (u : ℂ) :
    (((1 : Matrix G.Dart G.Dart (Polynomial ℂ)) -
        (Polynomial.X : Polynomial ℂ) •
          (groverCRWMatrix G ℂ).map (Polynomial.C : ℂ →+* Polynomial ℂ)).det).eval u =
      (1 - u • groverCRWMatrix G ℂ).det := by
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1; ext e f
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Polynomial.coe_evalRingHom, Polynomial.eval_sub, smul_eq_mul]
  by_cases hef : e = f
  · simp only [hef, ↓reduceIte, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C]
  · simp only [hef, ↓reduceIte, Polynomial.eval_zero, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C]

private theorem poly_semiregular_crw_det_cleared (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {A B : Finset V} {r s : ℕ} (hsr : IsSemiregularBipartite G A B r s)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hle : A.card ≤ B.card) (lam : Fin A.card → ℝ)
    (hspec : (G.adjMatrix ℝ).charpoly.roots =
      Multiset.replicate (B.card - A.card) (0 : ℝ) +
        (Finset.univ.val.bind fun j : Fin A.card ↦ ({lam j, -lam j} : Multiset ℝ))) :
    let δP : Polynomial ℂ :=
      1 - Polynomial.X ^ 2 * Polynomial.C ((4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1))
    let pAP : Polynomial ℂ := 1 + Polynomial.X ^ 2 * Polynomial.C (4 / (s : ℂ) - 1)
    let pBP : Polynomial ℂ := 1 + Polynomial.X ^ 2 * Polynomial.C (4 / (r : ℂ) - 1)
    δP ^ Fintype.card V *
        ((1 : Matrix G.Dart G.Dart (Polynomial ℂ)) -
          (Polynomial.X : Polynomial ℂ) •
            (groverCRWMatrix G ℂ).map (Polynomial.C : ℂ →+* Polynomial ℂ)).det =
      δP ^ G.edgeFinset.card * pBP ^ (B.card - A.card) *
        ∏ j : Fin A.card,
          (pAP * pBP -
            Polynomial.C (16 * ((lam j : ℂ) ^ 2 / ((r : ℂ) ^ 2 * (s : ℂ) ^ 2))) *
              Polynomial.X ^ 2) := by
  intro δP pAP pBP
  let LHS : Polynomial ℂ := δP ^ Fintype.card V *
    ((1 : Matrix G.Dart G.Dart (Polynomial ℂ)) -
      (Polynomial.X : Polynomial ℂ) •
        (groverCRWMatrix G ℂ).map (Polynomial.C : ℂ →+* Polynomial ℂ)).det
  let RHS : Polynomial ℂ := δP ^ G.edgeFinset.card * pBP ^ (B.card - A.card) *
    ∏ j : Fin A.card,
      (pAP * pBP -
        Polynomial.C (16 * ((lam j : ℂ) ^ 2 / ((r : ℂ) ^ 2 * (s : ℂ) ^ 2))) * Polynomial.X ^ 2)
  change LHS = RHS
  have hbad_ne : δP * pBP ≠ 0 := fun h0 ↦ by
    have hev := congrArg (Polynomial.eval 0) h0; simp [δP, pBP] at hev
  have hsub : LHS - RHS = 0 := by
    by_contra hne
    have hfinU : ({u : ℂ | (LHS - RHS).IsRoot u} ∪ {u : ℂ | (δP * pBP).IsRoot u}).Finite :=
      (Polynomial.finite_setOfPred_isRoot hne).union (Polynomial.finite_setOfPred_isRoot hbad_ne)
    obtain ⟨u, _, hu⟩ := ((Set.infinite_univ : (Set.univ : Set ℂ).Infinite).sdiff hfinU).nonempty
    have hnot1 : ¬ (LHS - RHS).IsRoot u := fun h ↦ hu (Or.inl h)
    have hnot2 : ¬ (δP * pBP).IsRoot u := fun h ↦ hu (Or.inr h)
    have hδ_ne : 1 - u ^ 2 * (4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1) ≠ 0 := by
      have : δP.eval u ≠ 0 := fun h ↦ hnot2 (by simp [Polynomial.IsRoot, h])
      simpa [δP, mul_assoc] using this
    have hpB_ne : 1 + u ^ 2 * (4 / (r : ℂ) - 1) ≠ 0 := by
      have : pBP.eval u ≠ 0 := fun h ↦ hnot2 (by simp [Polynomial.IsRoot, h])
      simpa [pBP] using this
    have heq := thm_semiregular_crw_det_cleared_of_ne G hsr hr hs hle lam hspec u hδ_ne hpB_ne
    apply hnot1; change (LHS - RHS).eval u = 0; rw [Polynomial.eval_sub, sub_eq_zero]
    simp only [LHS, RHS, δP, pAP, pBP, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_prod, eval_det_one_sub_X_smul, mul_assoc] at heq ⊢
    exact heq
  exact sub_eq_zero.mp hsub

/-- **Denominator-Cleared Theorem 6 (repaired `+`-sign form)**: holds for every
`(r, s)`-semiregular bipartite graph (`1 ≤ r`, `1 ≤ s`, `|A| ≤ |B|`, including trees) and all
`u : ℂ`. -/
theorem thm_semiregular_crw_det_cleared (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {A B : Finset V} {r s : ℕ} (hsr : IsSemiregularBipartite G A B r s)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hle : A.card ≤ B.card) (lam : Fin A.card → ℝ)
    (hspec : (G.adjMatrix ℝ).charpoly.roots =
      Multiset.replicate (B.card - A.card) (0 : ℝ) +
        (Finset.univ.val.bind fun j : Fin A.card ↦ ({lam j, -lam j} : Multiset ℝ)))
    (u : ℂ) :
    (1 - u ^ 2 * (4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1)) ^ Fintype.card V *
        (1 - u • groverCRWMatrix G ℂ).det =
      (1 - u ^ 2 * (4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1)) ^ G.edgeFinset.card *
        (1 + u ^ 2 * (4 / (r : ℂ) - 1)) ^ (B.card - A.card) *
        ∏ j : Fin A.card,
          ((1 + u ^ 2 * (4 / (s : ℂ) - 1)) * (1 + u ^ 2 * (4 / (r : ℂ) - 1)) -
            16 * ((lam j : ℂ) ^ 2 / ((r : ℂ) ^ 2 * (s : ℂ) ^ 2)) * u ^ 2) := by
  have hev := congrArg (Polynomial.eval u)
    (poly_semiregular_crw_det_cleared G hsr hr hs hle lam hspec)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod,
    eval_det_one_sub_X_smul, mul_assoc] at hev ⊢
  exact hev

/-- **Tree-Inclusive Integer-Exponent Theorem 6 (repaired `+`-sign `zpow` form)**: holds for
every `(r, s)`-semiregular bipartite graph (`1 ≤ r`, `1 ≤ s`, `|A| ≤ |B|`, including trees)
whenever `1 - u² (4/r - 1)(4/s - 1) ≠ 0`. -/
theorem thm_semiregular_crw_det_zpow (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {A B : Finset V} {r s : ℕ} (hsr : IsSemiregularBipartite G A B r s)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hle : A.card ≤ B.card) (lam : Fin A.card → ℝ)
    (hspec : (G.adjMatrix ℝ).charpoly.roots =
      Multiset.replicate (B.card - A.card) (0 : ℝ) +
        (Finset.univ.val.bind fun j : Fin A.card ↦ ({lam j, -lam j} : Multiset ℝ)))
    {u : ℂ} (hδ : 1 - u ^ 2 * (4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1) ≠ 0) :
    (1 - u • groverCRWMatrix G ℂ).det =
      (1 - u ^ 2 * (4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1)) ^
          ((G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ)) *
        (1 + u ^ 2 * (4 / (r : ℂ) - 1)) ^ (B.card - A.card) *
        ∏ j : Fin A.card,
          ((1 + u ^ 2 * (4 / (s : ℂ) - 1)) * (1 + u ^ 2 * (4 / (r : ℂ) - 1)) -
            16 * ((lam j : ℂ) ^ 2 / ((r : ℂ) ^ 2 * (s : ℂ) ^ 2)) * u ^ 2) := by
  have hcl := thm_semiregular_crw_det_cleared G hsr hr hs hle lam hspec u
  rw [zpow_sub₀ hδ, zpow_natCast, zpow_natCast, div_mul_eq_mul_div, div_mul_eq_mul_div,
    eq_div_iff (pow_ne_zero _ hδ), mul_comm]
  exact hcl

/-- **Theorem 6 (repaired `+`-sign form)**: for any `(r, s)`-semiregular bipartite graph
(`1 ≤ r`, `1 ≤ s`, `|A| ≤ |B|`, `|V| ≤ |E(G)|`) with adjacency spectrum
`{±λ₁, ..., ±λ_m, 0, ..., 0}` and every `u : ℂ`,
`det (I - u P) = (1 - u² (4/r - 1)(4/s - 1))^{|E| - |V|} (1 + u² (4/r - 1))^{|B| - |A|}`
`* ∏_j ((1 + u² (4/s - 1))(1 + u² (4/r - 1)) - 16 (λ_j² / (r² s²)) u²)`. -/
theorem thm_semiregular_crw_det (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {A B : Finset V} {r s : ℕ} (hsr : IsSemiregularBipartite G A B r s)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hle : A.card ≤ B.card) (hcard : Fintype.card V ≤ G.edgeFinset.card)
    (lam : Fin A.card → ℝ)
    (hspec : (G.adjMatrix ℝ).charpoly.roots =
      Multiset.replicate (B.card - A.card) (0 : ℝ) +
        (Finset.univ.val.bind fun j : Fin A.card ↦ ({lam j, -lam j} : Multiset ℝ)))
    (u : ℂ) :
    (1 - u • groverCRWMatrix G ℂ).det =
      (1 - u ^ 2 * (4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1)) ^
          (G.edgeFinset.card - Fintype.card V) *
        (1 + u ^ 2 * (4 / (r : ℂ) - 1)) ^ (B.card - A.card) *
        ∏ j : Fin A.card,
          ((1 + u ^ 2 * (4 / (s : ℂ) - 1)) * (1 + u ^ 2 * (4 / (r : ℂ) - 1)) -
            16 * ((lam j : ℂ) ^ 2 / ((r : ℂ) ^ 2 * (s : ℂ) ^ 2)) * u ^ 2) := by
  let δP : Polynomial ℂ :=
    1 - Polynomial.X ^ 2 * Polynomial.C ((4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1))
  let pAP : Polynomial ℂ := 1 + Polynomial.X ^ 2 * Polynomial.C (4 / (s : ℂ) - 1)
  let pBP : Polynomial ℂ := 1 + Polynomial.X ^ 2 * Polynomial.C (4 / (r : ℂ) - 1)
  have hcl := poly_semiregular_crw_det_cleared G hsr hr hs hle lam hspec
  have hpow : δP ^ G.edgeFinset.card =
      δP ^ Fintype.card V * δP ^ (G.edgeFinset.card - Fintype.card V) := by
    rw [← pow_add, Nat.add_sub_of_le hcard]
  have hδ_ne : δP ^ Fintype.card V ≠ 0 := pow_ne_zero _ fun h0 ↦ by
    have hev := congrArg (Polynomial.eval 0) h0; simp [δP] at hev
  have hpoly :
      ((1 : Matrix G.Dart G.Dart (Polynomial ℂ)) -
          (Polynomial.X : Polynomial ℂ) •
            (groverCRWMatrix G ℂ).map (Polynomial.C : ℂ →+* Polynomial ℂ)).det =
        δP ^ (G.edgeFinset.card - Fintype.card V) * pBP ^ (B.card - A.card) *
          ∏ j : Fin A.card,
            (pAP * pBP -
              Polynomial.C (16 * ((lam j : ℂ) ^ 2 / ((r : ℂ) ^ 2 * (s : ℂ) ^ 2))) *
                Polynomial.X ^ 2) := by
    apply mul_left_cancel₀ hδ_ne
    rw [hcl, hpow]; ring
  have hev := congrArg (Polynomial.eval u) hpoly
  simp only [δP, pAP, pBP, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_prod, eval_det_one_sub_X_smul, mul_assoc] at hev ⊢
  exact hev

end Theorem6

/-! ### 4. Corollaries 4 and 5: Characteristic Polynomial and Exact Complex Spectrum -/

section Corollaries45

variable {V : Type*}

private theorem poly_semiregular_crw_charpoly_cleared (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {A B : Finset V} {r s : ℕ}
    (hsr : IsSemiregularBipartite G A B r s) (hr : 1 ≤ r) (hs : 1 ≤ s) (hle : A.card ≤ B.card)
    (lam : Fin A.card → ℝ)
    (hspec : (G.adjMatrix ℝ).charpoly.roots =
      Multiset.replicate (B.card - A.card) (0 : ℝ) +
        (Finset.univ.val.bind fun j : Fin A.card ↦ ({lam j, -lam j} : Multiset ℝ))) :
    let δC : Polynomial ℂ :=
      Polynomial.X ^ 2 - Polynomial.C ((4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1))
    let pAC : Polynomial ℂ := Polynomial.X ^ 2 + Polynomial.C (4 / (s : ℂ) - 1)
    let pBC : Polynomial ℂ := Polynomial.X ^ 2 + Polynomial.C (4 / (r : ℂ) - 1)
    δC ^ Fintype.card V * (groverCRWMatrix G ℂ).charpoly =
      δC ^ G.edgeFinset.card * pBC ^ (B.card - A.card) *
        ∏ j : Fin A.card,
          (pAC * pBC -
            Polynomial.C (16 * ((lam j : ℂ) ^ 2 / ((r : ℂ) ^ 2 * (s : ℂ) ^ 2))) *
              Polynomial.X ^ 2) := by
  intro δC pAC pBC
  apply poly_eq_of_eval_nat_add _ _ 1
  intro k
  let z : ℂ := ((k + 1 : ℕ) : ℂ)
  have hz : z ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcl := thm_semiregular_crw_det_cleared G hsr hr hs hle lam hspec z⁻¹
  have hdet_scale : (z • (1 : Matrix G.Dart G.Dart ℂ) - groverCRWMatrix G ℂ).det =
      z ^ (2 * G.edgeFinset.card) * (1 - z⁻¹ • groverCRWMatrix G ℂ).det := by
    have hmat : z • (1 : Matrix G.Dart G.Dart ℂ) - groverCRWMatrix G ℂ =
        z • (1 - z⁻¹ • groverCRWMatrix G ℂ) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hz, one_smul]
    rw [hmat, Matrix.det_smul, G.dart_card_eq_twice_card_edges]
  have hδ_scale : z ^ 2 - (4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1) =
      z ^ 2 * (1 - z⁻¹ ^ 2 * (4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1)) := by field_simp [hz]
  have hpB_scale : z ^ 2 + (4 / (r : ℂ) - 1) = z ^ 2 * (1 + z⁻¹ ^ 2 * (4 / (r : ℂ) - 1)) := by
    field_simp [hz]
  have hfac_scale (j : Fin A.card) :
      (z ^ 2 + (4 / (s : ℂ) - 1)) * (z ^ 2 + (4 / (r : ℂ) - 1)) -
          16 * ((lam j : ℂ) ^ 2 / ((r : ℂ) ^ 2 * (s : ℂ) ^ 2)) * z ^ 2 =
        z ^ 4 * ((1 + z⁻¹ ^ 2 * (4 / (s : ℂ) - 1)) * (1 + z⁻¹ ^ 2 * (4 / (r : ℂ) - 1)) -
          16 * ((lam j : ℂ) ^ 2 / ((r : ℂ) ^ 2 * (s : ℂ) ^ 2)) * z⁻¹ ^ 2) := by
    field_simp [hz]
  simp only [δC, pAC, pBC, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod,
    eval_charpoly_eq_det_sr]
  change (z ^ 2 - (4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1)) ^ Fintype.card V *
      (z • (1 : Matrix G.Dart G.Dart ℂ) - groverCRWMatrix G ℂ).det =
    (z ^ 2 - (4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1)) ^ G.edgeFinset.card *
      (z ^ 2 + (4 / (r : ℂ) - 1)) ^ (B.card - A.card) *
      ∏ j : Fin A.card, ((z ^ 2 + (4 / (s : ℂ) - 1)) * (z ^ 2 + (4 / (r : ℂ) - 1)) -
        16 * ((lam j : ℂ) ^ 2 / ((r : ℂ) ^ 2 * (s : ℂ) ^ 2)) * z ^ 2)
  rw [Finset.prod_congr rfl fun j _ ↦ hfac_scale j, hdet_scale, hδ_scale, hpB_scale,
    mul_pow, mul_pow, mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have hexp : (z ^ 2) ^ Fintype.card V * z ^ (2 * G.edgeFinset.card) =
      (z ^ 2) ^ G.edgeFinset.card * (z ^ 2) ^ (B.card - A.card) * (z ^ 4) ^ A.card := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    congr 1; have := hsr.card_add_card; omega
  calc (z ^ 2) ^ Fintype.card V *
          (1 - z⁻¹ ^ 2 * (4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1)) ^ Fintype.card V *
          (z ^ (2 * G.edgeFinset.card) * (1 - z⁻¹ • groverCRWMatrix G ℂ).det)
      = ((z ^ 2) ^ Fintype.card V * z ^ (2 * G.edgeFinset.card)) *
          ((1 - z⁻¹ ^ 2 * (4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1)) ^ Fintype.card V *
            (1 - z⁻¹ • groverCRWMatrix G ℂ).det) := by ring
    _ = ((z ^ 2) ^ G.edgeFinset.card * (z ^ 2) ^ (B.card - A.card) * (z ^ 4) ^ A.card) * _ := by
          rw [hexp, hcl]
    _ = _ := by ring

private theorem poly_semiregular_crw_charpoly (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {A B : Finset V} {r s : ℕ} (hsr : IsSemiregularBipartite G A B r s)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hle : A.card ≤ B.card) (hcard : Fintype.card V ≤ G.edgeFinset.card)
    (lam : Fin A.card → ℝ)
    (hspec : (G.adjMatrix ℝ).charpoly.roots =
      Multiset.replicate (B.card - A.card) (0 : ℝ) +
        (Finset.univ.val.bind fun j : Fin A.card ↦ ({lam j, -lam j} : Multiset ℝ))) :
    (groverCRWMatrix G ℂ).charpoly =
      (Polynomial.X ^ 2 - Polynomial.C ((4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1))) ^
          (G.edgeFinset.card - Fintype.card V) *
        (Polynomial.X ^ 2 + Polynomial.C (4 / (r : ℂ) - 1)) ^ (B.card - A.card) *
        ∏ j : Fin A.card,
          ((Polynomial.X ^ 2 + Polynomial.C (4 / (s : ℂ) - 1)) *
            (Polynomial.X ^ 2 + Polynomial.C (4 / (r : ℂ) - 1)) -
            Polynomial.C (16 * ((lam j : ℂ) ^ 2 / ((r : ℂ) ^ 2 * (s : ℂ) ^ 2))) *
              Polynomial.X ^ 2) := by
  let δC : Polynomial ℂ :=
    Polynomial.X ^ 2 - Polynomial.C ((4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1))
  have hcl := poly_semiregular_crw_charpoly_cleared G hsr hr hs hle lam hspec
  have hpow : δC ^ G.edgeFinset.card =
      δC ^ Fintype.card V * δC ^ (G.edgeFinset.card - Fintype.card V) := by
    rw [← pow_add, Nat.add_sub_of_le hcard]
  have hδ_ne : δC ^ Fintype.card V ≠ 0 := pow_ne_zero _ <|
    ((Polynomial.monic_X_pow 2).sub_of_left <| by
      rw [Polynomial.degree_X_pow]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)).ne_zero
  apply mul_left_cancel₀ hδ_ne
  rw [hcl, hpow]; ring

/-- **Corollary 4 (characteristic determinant formula)**: for any `(r, s)`-semiregular bipartite
graph (`1 ≤ r`, `1 ≤ s`, `|A| ≤ |B|`, `|V| ≤ |E(G)|`) with adjacency spectrum
`{±λ₁, ..., ±λ_m, 0, ..., 0}` and any `lamC : ℂ`. -/
theorem cor_semiregular_crw_charpoly_det (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {A B : Finset V} {r s : ℕ} (hsr : IsSemiregularBipartite G A B r s)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hle : A.card ≤ B.card) (hcard : Fintype.card V ≤ G.edgeFinset.card)
    (lam : Fin A.card → ℝ)
    (hspec : (G.adjMatrix ℝ).charpoly.roots =
      Multiset.replicate (B.card - A.card) (0 : ℝ) +
        (Finset.univ.val.bind fun j : Fin A.card ↦ ({lam j, -lam j} : Multiset ℝ)))
    (lamC : ℂ) :
    (lamC • (1 : Matrix G.Dart G.Dart ℂ) - groverCRWMatrix G ℂ).det =
      (lamC ^ 2 - (4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1)) ^
          (G.edgeFinset.card - Fintype.card V) *
        (lamC ^ 2 + (4 / (r : ℂ) - 1)) ^ (B.card - A.card) *
        ∏ j : Fin A.card,
          ((lamC ^ 2 + (4 / (s : ℂ) - 1)) * (lamC ^ 2 + (4 / (r : ℂ) - 1)) -
            16 * ((lam j : ℂ) ^ 2 / ((r : ℂ) ^ 2 * (s : ℂ) ^ 2)) * lamC ^ 2) := by
  have hev := congrArg (Polynomial.eval lamC)
    (poly_semiregular_crw_charpoly G hsr hr hs hle hcard lam hspec)
  simpa [eval_charpoly_eq_det_sr, Polynomial.eval_prod] using hev

/-- **Tree-Inclusive Integer-Exponent Corollary 4 (`zpow` form)**: holds for every
`(r, s)`-semiregular bipartite graph (`1 ≤ r`, `1 ≤ s`, `|A| ≤ |B|`, including trees) whenever
`lamC² ≠ (4/r - 1)(4/s - 1)`. -/
theorem cor_semiregular_crw_charpoly_det_zpow (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {A B : Finset V} {r s : ℕ} (hsr : IsSemiregularBipartite G A B r s)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hle : A.card ≤ B.card) (lam : Fin A.card → ℝ)
    (hspec : (G.adjMatrix ℝ).charpoly.roots =
      Multiset.replicate (B.card - A.card) (0 : ℝ) +
        (Finset.univ.val.bind fun j : Fin A.card ↦ ({lam j, -lam j} : Multiset ℝ)))
    {lamC : ℂ} (hsq : lamC ^ 2 ≠ (4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1)) :
    (lamC • (1 : Matrix G.Dart G.Dart ℂ) - groverCRWMatrix G ℂ).det =
      (lamC ^ 2 - (4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1)) ^
          ((G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ)) *
        (lamC ^ 2 + (4 / (r : ℂ) - 1)) ^ (B.card - A.card) *
        ∏ j : Fin A.card,
          ((lamC ^ 2 + (4 / (s : ℂ) - 1)) * (lamC ^ 2 + (4 / (r : ℂ) - 1)) -
            16 * ((lam j : ℂ) ^ 2 / ((r : ℂ) ^ 2 * (s : ℂ) ^ 2)) * lamC ^ 2) := by
  have hne : lamC ^ 2 - (4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1) ≠ 0 := sub_ne_zero.mpr hsq
  have hcl := congrArg (Polynomial.eval lamC)
    (poly_semiregular_crw_charpoly_cleared G hsr hr hs hle lam hspec)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod, eval_charpoly_eq_det_sr] at hcl
  rw [zpow_sub₀ hne, zpow_natCast, zpow_natCast, div_mul_eq_mul_div, div_mul_eq_mul_div,
    eq_div_iff (pow_ne_zero _ hne), mul_comm]
  exact hcl

private lemma complex_sqrt_sq_sr (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [sqrt_eq_exp hz, ← Complex.exp_nat_mul]
    have h2 : ((2 : ℕ) : ℂ) * (Complex.log z / 2) = Complex.log z := by push_cast; ring
    rw [h2, Complex.exp_log hz]

/-- One of the two inner quadratic-formula roots `t_±(r, s, λ)` occurring inside the outer square
root in Corollary 5. -/
noncomputable def semiregularCRWInnerRoot (r s : ℕ) (lam : ℝ) (sign : ℂ) : ℂ :=
  (2 * (r : ℂ) ^ 2 * (s : ℂ) ^ 2 - 4 * (r : ℂ) * (s : ℂ) ^ 2 - 4 * (r : ℂ) ^ 2 * (s : ℂ) +
      16 * (lam : ℂ) ^ 2 +
    sign * Complex.sqrt
      ((2 * (r : ℂ) ^ 2 * (s : ℂ) ^ 2 - 4 * (r : ℂ) * (s : ℂ) ^ 2 - 4 * (r : ℂ) ^ 2 * (s : ℂ) +
          16 * (lam : ℂ) ^ 2) ^ 2 -
        4 * (r : ℂ) ^ 3 * (s : ℂ) ^ 3 * (4 - (r : ℂ)) * (4 - (s : ℂ)))) /
    (2 * (r : ℂ) ^ 2 * (s : ℂ) ^ 2)

/-- Definitional expansion of `semiregularCRWInnerRoot`. -/
theorem semiregularCRWInnerRoot_def (r s : ℕ) (lam : ℝ) (sign : ℂ) :
    semiregularCRWInnerRoot r s lam sign =
      (2 * (r : ℂ) ^ 2 * (s : ℂ) ^ 2 - 4 * (r : ℂ) * (s : ℂ) ^ 2 - 4 * (r : ℂ) ^ 2 * (s : ℂ) +
          16 * (lam : ℂ) ^ 2 +
        sign * Complex.sqrt
          ((2 * (r : ℂ) ^ 2 * (s : ℂ) ^ 2 - 4 * (r : ℂ) * (s : ℂ) ^ 2 -
              4 * (r : ℂ) ^ 2 * (s : ℂ) + 16 * (lam : ℂ) ^ 2) ^ 2 -
            4 * (r : ℂ) ^ 3 * (s : ℂ) ^ 3 * (4 - (r : ℂ)) * (4 - (s : ℂ)))) /
        (2 * (r : ℂ) ^ 2 * (s : ℂ) ^ 2) := by rfl

private theorem quartic_factor_eq_prod (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (lam : ℝ) :
    (Polynomial.X ^ 2 + Polynomial.C (4 / (s : ℂ) - 1)) *
        (Polynomial.X ^ 2 + Polynomial.C (4 / (r : ℂ) - 1)) -
        Polynomial.C (16 * ((lam : ℂ) ^ 2 / ((r : ℂ) ^ 2 * (s : ℂ) ^ 2))) * Polynomial.X ^ 2 =
      ((Polynomial.X - Polynomial.C (Complex.sqrt (semiregularCRWInnerRoot r s lam 1))) *
       (Polynomial.X - Polynomial.C (-Complex.sqrt (semiregularCRWInnerRoot r s lam 1)))) *
      ((Polynomial.X - Polynomial.C (Complex.sqrt (semiregularCRWInnerRoot r s lam (-1)))) *
       (Polynomial.X - Polynomial.C (-Complex.sqrt (semiregularCRWInnerRoot r s lam (-1))))) := by
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsC : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let t₁ : ℂ := semiregularCRWInnerRoot r s lam 1
  let t₂ : ℂ := semiregularCRWInnerRoot r s lam (-1)
  have hsum : t₁ + t₂ =
      2 - 4 / (r : ℂ) - 4 / (s : ℂ) + 16 * ((lam : ℂ) ^ 2 / ((r : ℂ) ^ 2 * (s : ℂ) ^ 2)) := by
    simp only [t₁, t₂, semiregularCRWInnerRoot_def]; field_simp [hrC, hsC]; ring
  have hprod : t₁ * t₂ = (4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1) := by
    let N : ℂ := 2 * (r : ℂ) ^ 2 * (s : ℂ) ^ 2 - 4 * (r : ℂ) * (s : ℂ) ^ 2 -
      4 * (r : ℂ) ^ 2 * (s : ℂ) + 16 * (lam : ℂ) ^ 2
    let D : ℂ := N ^ 2 - 4 * (r : ℂ) ^ 3 * (s : ℂ) ^ 3 * (4 - (r : ℂ)) * (4 - (s : ℂ))
    have ht : t₁ * t₂ = (N ^ 2 - Complex.sqrt D ^ 2) / (4 * (r : ℂ) ^ 4 * (s : ℂ) ^ 4) := by
      change ((N + 1 * Complex.sqrt D) / (2 * (r : ℂ) ^ 2 * (s : ℂ) ^ 2)) *
        ((N + (-1) * Complex.sqrt D) / (2 * (r : ℂ) ^ 2 * (s : ℂ) ^ 2)) = _; ring
    rw [ht, complex_sqrt_sq_sr]; dsimp only [D]; field_simp [hrC, hsC]; ring
  have hpair (t : ℂ) : (Polynomial.X - Polynomial.C (Complex.sqrt t)) *
      (Polynomial.X - Polynomial.C (-Complex.sqrt t)) = Polynomial.X ^ 2 - Polynomial.C t := by
    have h1 : Polynomial.C (Complex.sqrt t) ^ 2 = Polynomial.C t := by
      rw [← map_pow, complex_sqrt_sq_sr]
    calc (Polynomial.X - Polynomial.C (Complex.sqrt t)) *
            (Polynomial.X - Polynomial.C (-Complex.sqrt t))
        = Polynomial.X ^ 2 - Polynomial.C (Complex.sqrt t) ^ 2 := by simp only [map_neg]; ring
      _ = Polynomial.X ^ 2 - Polynomial.C t := by rw [h1]
  rw [hpair t₁, hpair t₂]
  calc (Polynomial.X ^ 2 + Polynomial.C (4 / (s : ℂ) - 1)) *
          (Polynomial.X ^ 2 + Polynomial.C (4 / (r : ℂ) - 1)) -
        Polynomial.C (16 * ((lam : ℂ) ^ 2 / ((r : ℂ) ^ 2 * (s : ℂ) ^ 2))) * Polynomial.X ^ 2
      = Polynomial.X ^ 4 -
          Polynomial.C (2 - 4 / (r : ℂ) - 4 / (s : ℂ) +
            16 * ((lam : ℂ) ^ 2 / ((r : ℂ) ^ 2 * (s : ℂ) ^ 2))) * Polynomial.X ^ 2 +
          Polynomial.C ((4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1)) := by
          simp only [map_add, map_sub, map_mul, map_ofNat, map_one]; ring
    _ = Polynomial.X ^ 4 - Polynomial.C (t₁ + t₂) * Polynomial.X ^ 2 + Polynomial.C (t₁ * t₂) := by
          rw [hsum, hprod]
    _ = (Polynomial.X ^ 2 - Polynomial.C t₁) * (Polynomial.X ^ 2 - Polynomial.C t₂) := by
          simp only [map_add, map_mul]; ring

private theorem roots_four_linear (a b c d : ℂ) :
    (((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)) *
      ((Polynomial.X - Polynomial.C c) * (Polynomial.X - Polynomial.C d))).roots =
    ({a, b, c, d} : Multiset ℂ) := by
  have h1 := mul_ne_zero (Polynomial.X_sub_C_ne_zero a) (Polynomial.X_sub_C_ne_zero b)
  have h2 := mul_ne_zero (Polynomial.X_sub_C_ne_zero c) (Polynomial.X_sub_C_ne_zero d)
  rw [Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_mul h1, Polynomial.roots_mul h2,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C]
  ext z; simp only [Multiset.insert_eq_cons, Multiset.count_add, Multiset.count_cons,
    Multiset.count_singleton]; ring

/-- **Corollary 5 (exact eigenvalue multiset)**: for any `(r, s)`-semiregular bipartite graph
(`1 ≤ r`, `1 ≤ s`, `|A| ≤ |B|`, `|V| ≤ |E(G)|`) with adjacency spectrum
`{±λ₁, ..., ±λ_m, 0, ..., 0}`, gives the exact `2|E(G)|` complex roots of
`(groverCRWMatrix G ℂ).charpoly`. -/
theorem cor_semiregular_crw_charpoly_roots (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {A B : Finset V} {r s : ℕ} (hsr : IsSemiregularBipartite G A B r s)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hle : A.card ≤ B.card) (hcard : Fintype.card V ≤ G.edgeFinset.card)
    (lam : Fin A.card → ℝ)
    (hspec : (G.adjMatrix ℝ).charpoly.roots =
      Multiset.replicate (B.card - A.card) (0 : ℝ) +
        (Finset.univ.val.bind fun j : Fin A.card ↦ ({lam j, -lam j} : Multiset ℝ))) :
    (groverCRWMatrix G ℂ).charpoly.roots =
      ((Finset.univ : Finset (Fin A.card)).val.bind fun j ↦
        ({Complex.sqrt (semiregularCRWInnerRoot r s (lam j) 1),
          -Complex.sqrt (semiregularCRWInnerRoot r s (lam j) 1),
          Complex.sqrt (semiregularCRWInnerRoot r s (lam j) (-1)),
          -Complex.sqrt (semiregularCRWInnerRoot r s (lam j) (-1))} : Multiset ℂ)) +
      Multiset.replicate (B.card - A.card) (Complex.I * Complex.sqrt (4 / (r : ℂ) - 1)) +
      Multiset.replicate (B.card - A.card) (-(Complex.I * Complex.sqrt (4 / (r : ℂ) - 1))) +
      Multiset.replicate (G.edgeFinset.card - Fintype.card V)
        (Complex.sqrt ((4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1))) +
      Multiset.replicate (G.edgeFinset.card - Fintype.card V)
        (-Complex.sqrt ((4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1))) := by
  let β : ℂ := Complex.I * Complex.sqrt (4 / (r : ℂ) - 1)
  let γ : ℂ := Complex.sqrt ((4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1))
  have hδ_fac : Polynomial.X ^ 2 - Polynomial.C ((4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1)) =
      (Polynomial.X - Polynomial.C γ) * (Polynomial.X - Polynomial.C (-γ)) := by
    have h1 : Polynomial.C γ ^ 2 = Polynomial.C ((4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1)) := by
      rw [← map_pow, complex_sqrt_sq_sr]
    rw [← h1]; simp only [map_neg]; ring
  have hpB_fac : Polynomial.X ^ 2 + Polynomial.C (4 / (r : ℂ) - 1) =
      (Polynomial.X - Polynomial.C β) * (Polynomial.X - Polynomial.C (-β)) := by
    have h1 : Polynomial.C β ^ 2 = -Polynomial.C (4 / (r : ℂ) - 1) := by
      rw [← map_pow]; simp only [β, mul_pow, Complex.I_sq, complex_sqrt_sq_sr, neg_one_mul, map_neg]
    calc Polynomial.X ^ 2 + Polynomial.C (4 / (r : ℂ) - 1)
        = Polynomial.X ^ 2 - Polynomial.C β ^ 2 := by rw [h1]; ring
      _ = (Polynomial.X - Polynomial.C β) * (Polynomial.X - Polynomial.C (-β)) := by
          simp only [map_neg]; ring
  have hcp := poly_semiregular_crw_charpoly G hsr hr hs hle hcard lam hspec
  rw [Finset.prod_congr rfl fun j _ ↦ quartic_factor_eq_prod r s hr hs (lam j),
    hδ_fac, hpB_fac, mul_pow, mul_pow] at hcp
  have hneγ1 : (Polynomial.X - Polynomial.C γ) ^ (G.edgeFinset.card - Fintype.card V) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hneγ2 : (Polynomial.X - Polynomial.C (-γ)) ^ (G.edgeFinset.card - Fintype.card V) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hneβ1 : (Polynomial.X - Polynomial.C β) ^ (B.card - A.card) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hneβ2 : (Polynomial.X - Polynomial.C (-β)) ^ (B.card - A.card) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hneQ : (∏ j : Fin A.card,
      ((Polynomial.X - Polynomial.C (Complex.sqrt (semiregularCRWInnerRoot r s (lam j) 1))) *
       (Polynomial.X - Polynomial.C (-Complex.sqrt (semiregularCRWInnerRoot r s (lam j) 1)))) *
      ((Polynomial.X - Polynomial.C (Complex.sqrt (semiregularCRWInnerRoot r s (lam j) (-1)))) *
       (Polynomial.X -
         Polynomial.C (-Complex.sqrt (semiregularCRWInnerRoot r s (lam j) (-1)))))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))
  rw [hcp,
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hneγ1 hneγ2)
      (mul_ne_zero hneβ1 hneβ2)) hneQ),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hneγ1 hneγ2) (mul_ne_zero hneβ1 hneβ2)),
    Polynomial.roots_mul (mul_ne_zero hneγ1 hneγ2),
    Polynomial.roots_mul (mul_ne_zero hneβ1 hneβ2),
    Polynomial.roots_pow, Polynomial.roots_pow, Polynomial.roots_pow, Polynomial.roots_pow,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    Polynomial.roots_prod _ _ hneQ]
  rw [Multiset.bind_congr fun j _ ↦ roots_four_linear _ _ _ _]
  simp only [Multiset.nsmul_singleton]; abel

/-- **Corollary 5 (spectrum membership form)**: characterization of membership in
`(groverCRWMatrix G ℂ).charpoly.roots` for an `(r, s)`-semiregular bipartite graph with
`1 ≤ r`, `1 ≤ s`, `|A| ≤ |B|`, and `|V| ≤ |E(G)|`. -/
theorem cor_semiregular_crw_spec (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {A B : Finset V} {r s : ℕ} (hsr : IsSemiregularBipartite G A B r s)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hle : A.card ≤ B.card) (hcard : Fintype.card V ≤ G.edgeFinset.card)
    (lam : Fin A.card → ℝ)
    (hspec : (G.adjMatrix ℝ).charpoly.roots =
      Multiset.replicate (B.card - A.card) (0 : ℝ) +
        (Finset.univ.val.bind fun j : Fin A.card ↦ ({lam j, -lam j} : Multiset ℝ)))
    (z : ℂ) :
    z ∈ (groverCRWMatrix G ℂ).charpoly.roots ↔
      (∃ j : Fin A.card,
        z = Complex.sqrt (semiregularCRWInnerRoot r s (lam j) 1) ∨
        z = -Complex.sqrt (semiregularCRWInnerRoot r s (lam j) 1) ∨
        z = Complex.sqrt (semiregularCRWInnerRoot r s (lam j) (-1)) ∨
        z = -Complex.sqrt (semiregularCRWInnerRoot r s (lam j) (-1))) ∨
      (A.card < B.card ∧
        (z = Complex.I * Complex.sqrt (4 / (r : ℂ) - 1) ∨
         z = -(Complex.I * Complex.sqrt (4 / (r : ℂ) - 1)))) ∨
      (Fintype.card V < G.edgeFinset.card ∧
        (z = Complex.sqrt ((4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1)) ∨
         z = -Complex.sqrt ((4 / (r : ℂ) - 1) * (4 / (s : ℂ) - 1)))) := by
  rw [cor_semiregular_crw_charpoly_roots G hsr hr hs hle hcard lam hspec]
  simp only [Multiset.mem_add, Multiset.mem_bind, Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton, Multiset.mem_replicate, Finset.mem_val, Finset.mem_univ, true_and]
  have hlt_BA : B.card - A.card ≠ 0 ↔ A.card < B.card := by omega
  have hlt_EV : G.edgeFinset.card - Fintype.card V ≠ 0 ↔ Fintype.card V < G.edgeFinset.card := by
    omega
  rw [hlt_BA, hlt_EV]
  constructor
  · rintro ((((h | ⟨h1, rfl⟩) | ⟨h1, rfl⟩) | ⟨h2, rfl⟩) | ⟨h2, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, Or.inl rfl⟩)
    · exact Or.inr (Or.inl ⟨h1, Or.inr rfl⟩)
    · exact Or.inr (Or.inr ⟨h2, Or.inl rfl⟩)
    · exact Or.inr (Or.inr ⟨h2, Or.inr rfl⟩)
  · rintro (h | ⟨h1, rfl | rfl⟩ | ⟨h2, rfl | rfl⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h1, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨h1, rfl⟩))
    · exact Or.inl (Or.inr ⟨h2, rfl⟩)
    · exact Or.inr ⟨h2, rfl⟩

end Corollaries45

/-! ### 5. Non-Vacuity Witness and Counterexample to the Printed `-`-Sign Statement -/

section WitnessAndErratum

private def k22Graph : SimpleGraph (Fin 2 ⊕ Fin 2) where
  Adj x y := (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun x h ↦ by rcases x with a | b <;> simp at h⟩

private instance : DecidableRel k22Graph.Adj := fun x y ↦ by
  change Decidable ((x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft))
  infer_instance

/-- **Non-vacuity and sign-erratum counterexample**: on the connected `(2, 2)`-semiregular
bipartite graph `K_{2,2}`, all hypotheses of the semiregular bipartite CRW determinant and spectral
formulas are jointly satisfied, while the printed `-`-sign RHS of Theorem 6 disagrees with
`det (1 - 2 • groverCRWMatrix G ℂ)` (`225 ≠ -63`). -/
theorem semiregular_crw_printed_minus_sign_counterexample :
    ∃ (G : SimpleGraph (Fin 2 ⊕ Fin 2)) (_ : DecidableRel G.Adj)
      (A B : Finset (Fin 2 ⊕ Fin 2)) (lam : Fin A.card → ℝ),
      G.Connected ∧ IsSemiregularBipartite G A B 2 2 ∧ A.card ≤ B.card ∧
      Fintype.card (Fin 2 ⊕ Fin 2) ≤ G.edgeFinset.card ∧
      (G.adjMatrix ℝ).charpoly.roots =
        Multiset.replicate (B.card - A.card) (0 : ℝ) +
          (Finset.univ.val.bind fun j : Fin A.card ↦ ({lam j, -lam j} : Multiset ℝ)) ∧
      (1 - (2 : ℂ) • groverCRWMatrix G ℂ).det ≠
        (1 - (2 : ℂ) ^ 2 * (4 / (2 : ℂ) - 1) * (4 / (2 : ℂ) - 1)) ^
            (G.edgeFinset.card - Fintype.card (Fin 2 ⊕ Fin 2)) *
          (1 - (2 : ℂ) ^ 2 * (4 / (2 : ℂ) - 1)) ^ (B.card - A.card) *
          ∏ j : Fin A.card,
            ((1 - (2 : ℂ) ^ 2 * (4 / (2 : ℂ) - 1)) * (1 - (2 : ℂ) ^ 2 * (4 / (2 : ℂ) - 1)) -
              16 * ((lam j : ℂ) ^ 2 / ((2 : ℂ) ^ 2 * (2 : ℂ) ^ 2)) * (2 : ℂ) ^ 2) := by
  let A : Finset (Fin 2 ⊕ Fin 2) := Finset.univ.image Sum.inl
  let B : Finset (Fin 2 ⊕ Fin 2) := Finset.univ.image Sum.inr
  have hAcard : A.card = 2 := by decide
  have hBcard : B.card = 2 := by decide
  have hsr : IsSemiregularBipartite k22Graph A B 2 2 := by
    refine ⟨⟨?_, ?_⟩, by decide, ?_, ?_⟩
    · rw [Finset.disjoint_coe]; decide
    · intro u v hadj; rcases u with a | b <;> rcases v with a' | b' <;> simp [k22Graph, A,
      B] at hadj ⊢
    · intro v hv; fin_cases v <;> simp [A] at hv <;> decide
    · intro w hw; fin_cases w <;> simp [B] at hw <;> decide
  have hconn : k22Graph.Connected := ⟨fun u v ↦ by
    have hlr (a b : Fin 2) : k22Graph.Adj (Sum.inl a) (Sum.inr b) := by simp [k22Graph]
    have hrl (b a : Fin 2) : k22Graph.Adj (Sum.inr b) (Sum.inl a) := by simp [k22Graph]
    rcases u with a | b <;> rcases v with a' | b'
    · exact (hlr a 0).reachable.trans (hrl 0 a').reachable
    · exact (hlr a b').reachable
    · exact (hrl b a').reachable
    · exact (hrl b 0).reachable.trans (hlr 0 b').reachable⟩
  have hE : k22Graph.edgeFinset.card = 4 := by
    have := hsr.card_mul_left_eq_card_edgeFinset; omega
  have hV : Fintype.card (Fin 2 ⊕ Fin 2) = 4 := by decide
  have hle : A.card ≤ B.card := by omega
  have hcard : Fintype.card (Fin 2 ⊕ Fin 2) ≤ k22Graph.edgeFinset.card := by omega
  obtain ⟨lam, _, hspec⟩ := exists_bipartite_adjMatrix_spectrum k22Graph hsr.1 hsr.2.1 hle
  refine ⟨k22Graph, inferInstance, A, B, lam, hconn, hsr, hle, hcard, hspec, ?_⟩
  rw [thm_semiregular_crw_det k22Graph hsr (by decide) (by decide) hle hcard lam hspec 2]
  have hE_mat :
      ((biadjMatrix k22Graph A B ℝ * (biadjMatrix k22Graph A B ℝ)ᵀ).map Complex.ofRealHom) =
        Matrix.of fun (_ _ : A) ↦ (2 : ℂ) := by
    rw [map_biadj_mul_transpose]; ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, biadjMatrix_apply, Matrix.of_apply]
    have h1 : ∀ w : B, (if k22Graph.Adj u w.1 then (1 : ℂ) else 0) *
        (if k22Graph.Adj v w.1 then (1 : ℂ) else 0) = 1 := fun ⟨w, hw⟩ ↦ by
      rcases Finset.mem_image.mp hu with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨a', _, rfl⟩
      rcases Finset.mem_image.mp hw with ⟨b, _, rfl⟩
      simp [k22Graph]
    rw [Finset.sum_congr rfl fun w _ ↦ h1 w]
    simp [hBcard]
  have hspecC := spec_real_to_complex k22Graph lam hspec
  have hdet0 := prod_sq_sub_eq_of_bipartite_spec k22Graph hsr.1 hsr.2.1 hle lam hspecC 0
  have hdet1 := prod_sq_sub_eq_of_bipartite_spec k22Graph hsr.1 hsr.2.1 hle lam hspecC 1
  rw [hE_mat] at hdet0 hdet1
  let eA : A ≃ Fin 2 := Fintype.equivFinOfCardEq (by simp [hAcard])
  have h0 : ((0 : ℂ) • (1 : Matrix A A ℂ) - Matrix.of fun _ _ ↦ (2 : ℂ)).det = 0 := by
    rw [← Matrix.det_reindex_self eA]
    have hM : ((0 : ℂ) • (1 : Matrix A A ℂ) - Matrix.of fun _ _ ↦ (2 : ℂ)).reindex eA eA =
        Matrix.of ![![(-2 : ℂ), -2], ![-2, -2]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hM, Matrix.det_fin_two_of]; norm_num
  have h1 : ((1 : ℂ) • (1 : Matrix A A ℂ) - Matrix.of fun _ _ ↦ (2 : ℂ)).det = -3 := by
    rw [← Matrix.det_reindex_self eA]
    have hM : ((1 : ℂ) • (1 : Matrix A A ℂ) - Matrix.of fun _ _ ↦ (2 : ℂ)).reindex eA eA =
        Matrix.of ![![(-1 : ℂ), -2], ![-2, -1]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    rw [hM, Matrix.det_fin_two_of]; norm_num
  let fA : Fin 2 ≃ Fin A.card := finCongr hAcard.symm
  rw [h0, ← Equiv.prod_comp fA, Fin.prod_univ_two] at hdet0
  rw [h1, ← Equiv.prod_comp fA, Fin.prod_univ_two] at hdet1
  have hp' : (lam (fA 0) : ℂ) ^ 2 * (lam (fA 1) : ℂ) ^ 2 = 0 := by linear_combination -hdet0
  have hs' : (lam (fA 0) : ℂ) ^ 2 + (lam (fA 1) : ℂ) ^ 2 = 4 := by linear_combination hdet1 - hdet0
  have hsub1 : k22Graph.edgeFinset.card - Fintype.card (Fin 2 ⊕ Fin 2) = 0 := by omega
  have hsub2 : B.card - A.card = 0 := by omega
  rw [hsub1, hsub2, ← Equiv.prod_comp fA, ← Equiv.prod_comp fA, Fin.prod_univ_two,
    Fin.prod_univ_two]
  simp only [pow_zero, one_mul, Nat.cast_ofNat]
  have hLHS :
      ((1 + (2 : ℂ) ^ 2 * (4 / 2 - 1)) * (1 + (2 : ℂ) ^ 2 * (4 / 2 - 1)) -
          16 * ((lam (fA 0) : ℂ) ^ 2 / (2 ^ 2 * 2 ^ 2)) * 2 ^ 2) *
        ((1 + (2 : ℂ) ^ 2 * (4 / 2 - 1)) * (1 + (2 : ℂ) ^ 2 * (4 / 2 - 1)) -
          16 * ((lam (fA 1) : ℂ) ^ 2 / (2 ^ 2 * 2 ^ 2)) * 2 ^ 2) = 225 := by
    linear_combination -100 * hs' + 16 * hp'
  have hRHS :
      ((1 - (2 : ℂ) ^ 2 * (4 / 2 - 1)) * (1 - (2 : ℂ) ^ 2 * (4 / 2 - 1)) -
          16 * ((lam (fA 0) : ℂ) ^ 2 / (2 ^ 2 * 2 ^ 2)) * 2 ^ 2) *
        ((1 - (2 : ℂ) ^ 2 * (4 / 2 - 1)) * (1 - (2 : ℂ) ^ 2 * (4 / 2 - 1)) -
          16 * ((lam (fA 1) : ℂ) ^ 2 / (2 ^ 2 * 2 ^ 2)) * 2 ^ 2) = -63 := by
    linear_combination -36 * hs' + 16 * hp'
  rw [hLHS, hRHS]; norm_num

end WitnessAndErratum

end Papers.arxiv_2012_09619
