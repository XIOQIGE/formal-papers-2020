module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory Glover and Mark Kempton,
   "Spectral properties of the non-backtracking matrix of a graph", arXiv:2011.09385 (v1),
   https://arxiv.org/abs/2011.09385. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2011_09385.Constructions
public import Papers.arxiv_2011_09385.Defs

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Section 3 Spectra of Trees, Leaf-Peeling, and Pendant-Tree Amalgamations

Formalization of the tree, leaf-peeling, and pendant-reduction results of Section 3 of Cory
Glover and Mark Kempton, *Spectral properties of the non-backtracking matrix of a graph*
(`arXiv:2011.09385v1`), together with the exponent counterexample and sharp repair for Theorem 3.2,
proved under standard Lean axioms strictly inside `namespace Papers.arxiv_2011_09385`.

## Main declarations
- **Lemma 3.1**: `Papers.arxiv_2011_09385.directedTreeAdjMatrix`,
  `Papers.arxiv_2011_09385.treeParent`,
  `Papers.arxiv_2011_09385.directedTreeAdjMatrixOfTree`,
  `Papers.arxiv_2011_09385.directedTreeAdjMatrix_pow_card_eq_zero`,
  `Papers.arxiv_2011_09385.charpoly_directedTreeAdjMatrix`,
  `Papers.arxiv_2011_09385.det_smul_one_sub_directedTreeAdjMatrix`,
  `Papers.arxiv_2011_09385.charpoly_directedTreeAdjMatrixOfTree`,
  `Papers.arxiv_2011_09385.det_smul_one_sub_directedTreeAdjMatrixOfTree`.
- **Theorem 3.2, leaf-peeling, Corollary 3.2.1, and `deletePendants`**:
  `Papers.arxiv_2011_09385.charpoly_nonBacktrackingMatrix_eq_X_sq_mul_induce_ne`,
  `Papers.arxiv_2011_09385.erratum_charpoly_nonBacktrackingMatrix_completeGraph_two`,
  `Papers.arxiv_2011_09385.erratum_det_nonBacktrackingMatrix_completeGraph_two`,
  `Papers.arxiv_2011_09385.charpoly_nonBacktrackingMatrix_of_isTree`,
  `Papers.arxiv_2011_09385.det_smul_one_sub_nonBacktrackingMatrix_of_isTree`,
  `Papers.arxiv_2011_09385.spectrum_nonBacktrackingMatrix_of_isTree`,
  `Papers.arxiv_2011_09385.charpoly_nonBacktrackingMatrix_wedgeSum_isTree`,
  `Papers.arxiv_2011_09385.spectrum_nonBacktrackingMatrix_wedgeSum_isTree`,
  `Papers.arxiv_2011_09385.charpoly_nonBacktrackingMatrix_deletePendants`.

## Source correspondence
`arXiv:2011.09385v1` — Section 3.1 (Lemma 3.1, Theorem 3.2, and Corollary 3.2.1).

## Formalization notes
- **Theorem 3.2 (`draft.tex:250`)**: The literal formula `det (λ I - B) = λ ^ (2 * n - 1)` is
  refuted on `completeGraph (Fin 2)` (actual `λ ^ 2` vs literal `λ ^ 3`); the sharp repair is
  `λ ^ (2 * (n - 1))`.
-/

public section

namespace Papers.arxiv_2011_09385

open Finset Matrix SimpleGraph
open scoped Polynomial

/-! ### 1. Directed Rooted In-Tree Edge Adjacency Matrix (Lemma 3.1) -/

section DirectedTree

/-- Edge adjacency matrix `C` of a directed rooted in-tree on vertex type `V` with root `root`
and parent map `p`, indexed by non-root vertices `{v : V // v ≠ root}` (representing directed
edges `u ↦ p u`). Entry `(u, v)` is `1` when `p u.val = v.val` and `0` otherwise. -/
def directedTreeAdjMatrix {V : Type*} [DecidableEq V] (root : V) (p : V → V) (R : Type*)
    [Zero R] [One R] : Matrix {v : V // v ≠ root} {v : V // v ≠ root} R :=
  Matrix.of fun u v ↦ if p u.val = v.val then 1 else 0

theorem directedTreeAdjMatrix_def {V : Type*} [DecidableEq V] (root : V) (p : V → V)
    (R : Type*) [Zero R] [One R] :
    directedTreeAdjMatrix root p R =
      Matrix.of fun u v ↦ if p u.val = v.val then 1 else 0 := by rfl

@[simp, grind =] theorem directedTreeAdjMatrix_apply {V : Type*} [DecidableEq V] (root : V)
    (p : V → V) (R : Type*) [Zero R] [One R] (u v : {v : V // v ≠ root}) :
    directedTreeAdjMatrix root p R u v = if p u.val = v.val then 1 else 0 := by rfl

@[simp, grind =] theorem map_directedTreeAdjMatrix {V R S F : Type*} [DecidableEq V]
    (root : V) (p : V → V) [Zero R] [One R] [Zero S] [One S]
    [FunLike F R S] [ZeroHomClass F R S] [OneHomClass F R S] (f : F) :
    (directedTreeAdjMatrix root p R).map f = directedTreeAdjMatrix root p S := by
  ext u v; simp only [Matrix.map_apply, directedTreeAdjMatrix_apply]; split_ifs <;> simp

/-- Canonical parent map toward `root` on a tree `G` (`hT : G.IsTree`), taking `v` to the next
vertex along the unique path from `v` to `root`. -/
noncomputable def treeParent {V : Type*} (G : SimpleGraph V) (hT : G.IsTree) (root v : V) : V :=
  ((hT.existsUnique_path v root).choose).snd

theorem treeParent_def {V : Type*} (G : SimpleGraph V) (hT : G.IsTree) (root v : V) :
    treeParent G hT root v = ((hT.existsUnique_path v root).choose).snd := by rfl

@[simp] theorem treeParent_self {V : Type*} (G : SimpleGraph V) (hT : G.IsTree) (root : V) :
    treeParent G hT root root = root := by
  have hnil : (hT.existsUnique_path root root).choose = SimpleGraph.Walk.nil :=
    (hT.existsUnique_path root root).unique
      (hT.existsUnique_path root root).choose_spec.1 SimpleGraph.Walk.IsPath.nil
  rw [treeParent_def, hnil]; rfl

/-- Edge adjacency matrix of the canonical rooted in-tree orientation of `G : SimpleGraph V`
toward `root : V`, using `treeParent G hT root`. -/
noncomputable def directedTreeAdjMatrixOfTree {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (hT : G.IsTree) (root : V) (R : Type*) [Zero R] [One R] :
    Matrix {v : V // v ≠ root} {v : V // v ≠ root} R :=
  directedTreeAdjMatrix root (treeParent G hT root) R

theorem directedTreeAdjMatrixOfTree_def {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (hT : G.IsTree) (root : V) (R : Type*) [Zero R] [One R] :
    directedTreeAdjMatrixOfTree G hT root R =
      directedTreeAdjMatrix root (treeParent G hT root) R := by rfl

@[simp, grind =] theorem directedTreeAdjMatrixOfTree_apply {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hT : G.IsTree) (root : V) (R : Type*) [Zero R] [One R]
    (u v : {v : V // v ≠ root}) :
    directedTreeAdjMatrixOfTree G hT root R u v =
      if treeParent G hT root u.val = v.val then 1 else 0 := by rfl

private noncomputable def treeDepth {V : Type*} {root : V} {p : V → V}
    (hterm : ∀ v : V, ∃ k, p^[k] v = root) (v : V) : ℕ := by
  classical exact Nat.find (hterm v)

private lemma iterate_treeDepth {V : Type*} {root : V} {p : V → V}
    (hterm : ∀ v : V, ∃ k, p^[k] v = root) (v : V) : p^[treeDepth hterm v] v = root := by
  classical exact Nat.find_spec (hterm v)

private lemma treeDepth_le {V : Type*} {root : V} {p : V → V}
    (hterm : ∀ v : V, ∃ k, p^[k] v = root) {v : V} {k : ℕ} (hk : p^[k] v = root) :
    treeDepth hterm v ≤ k := by
  classical exact Nat.find_le hk

private lemma treeDepth_min {V : Type*} {root : V} {p : V → V}
    (hterm : ∀ v : V, ∃ k, p^[k] v = root) {v : V} {k : ℕ} (hk : k < treeDepth hterm v) :
    p^[k] v ≠ root := by
  classical exact Nat.find_min (hterm v) hk

private lemma iterate_parent_eq_root_of_le {V : Type*} {root : V} {p : V → V}
    (hp_root : p root = root) :
    ∀ {m k : ℕ} {v : V}, m ≤ k → p^[m] v = root → p^[k] v = root := by
  intro m k v hmk hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  rw [add_comm, Function.iterate_add_apply, hm]
  clear hm hmk
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply', ih, hp_root]

private lemma treeDepth_le_card_sub_one {V : Type*} [Fintype V] {root : V} {p : V → V}
    (hterm : ∀ v : V, ∃ k, p^[k] v = root) (v : V) :
    treeDepth hterm v ≤ Fintype.card V - 1 := by
  set m := treeDepth hterm v
  have hm : p^[m] v = root := iterate_treeDepth hterm v
  have hlt_false : ∀ (a b : Fin (m + 1)), a.val < b.val → p^[a.val] v = p^[b.val] v → False := by
    intro a b hab hij
    have hroot : p^[m - b.val + a.val] v = root := by
      rw [Function.iterate_add_apply, hij, ← Function.iterate_add_apply,
        Nat.sub_add_cancel (Nat.le_of_lt_succ b.isLt)]
      exact hm
    exact treeDepth_min hterm (by omega) hroot
  have hinj : Function.Injective (fun i : Fin (m + 1) ↦ p^[i.val] v) := by
    intro a b hab
    rcases lt_trichotomy a.val b.val with h | h | h
    · exact False.elim (hlt_false a b h hab)
    · exact Fin.ext h
    · exact False.elim (hlt_false b a h hab.symm)
  have hcard : m + 1 ≤ Fintype.card V := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  omega

private lemma pow_directedTreeAdjMatrix_apply_eq_zero_of_iterate {V : Type*} [Fintype V]
    [DecidableEq V] (root : V) (p : V → V) (R : Type*) [Semiring R] :
    ∀ (k : ℕ) (u v : {x : V // x ≠ root}), p^[k] u.val = root →
      ((directedTreeAdjMatrix root p R) ^ k) u v = 0 := by
  intro k
  induction k with
  | zero =>
    intro u _ hu
    exact False.elim (u.prop hu)
  | succ k ih =>
    intro u v hk
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [directedTreeAdjMatrix_apply]
    split_ifs with hpu
    · have hk' : p^[k] w.val = root := by
        rw [← hpu, ← Function.iterate_succ_apply]; exact hk
      rw [ih w v hk', mul_zero]
    · simp

/-- Power nilpotency of `directedTreeAdjMatrix`: `C ^ (Fintype.card V - 1) = 0`. -/
theorem directedTreeAdjMatrix_pow_card_sub_one_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (root : V) (p : V → V) (hp_root : p root = root) (hterm : ∀ v : V, ∃ k, p^[k] v = root)
    (R : Type*) [Semiring R] :
    (directedTreeAdjMatrix root p R) ^ (Fintype.card V - 1) = 0 := by
  ext u v
  apply pow_directedTreeAdjMatrix_apply_eq_zero_of_iterate
  exact iterate_parent_eq_root_of_le hp_root (treeDepth_le_card_sub_one hterm u.val)
    (iterate_treeDepth hterm u.val)

/-- Power nilpotency of `directedTreeAdjMatrix`: `C ^ Fintype.card V = 0`. -/
theorem directedTreeAdjMatrix_pow_card_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (root : V) (p : V → V) (hp_root : p root = root) (hterm : ∀ v : V, ∃ k, p^[k] v = root)
    (R : Type*) [Semiring R] :
    (directedTreeAdjMatrix root p R) ^ Fintype.card V = 0 := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨root⟩
  have hpow : Fintype.card V = (Fintype.card V - 1) + 1 := by omega
  rw [hpow, pow_succ, directedTreeAdjMatrix_pow_card_sub_one_eq_zero root p hp_root hterm R,
    zero_mul]

private lemma treeDepth_eq_succ {V : Type*} {root : V} {p : V → V}
    (hterm : ∀ v : V, ∃ k, p^[k] v = root) {u v : V} (hu : u ≠ root) (hpu : p u = v) :
    treeDepth hterm u = treeDepth hterm v + 1 := by
  have hdu_pos : 0 < treeDepth hterm u := by
    by_contra h0
    have hdu0 : treeDepth hterm u = 0 := Nat.eq_zero_of_not_pos h0
    have hspec : p^[0] u = root := hdu0 ▸ iterate_treeDepth hterm u
    exact hu hspec
  have h1 : treeDepth hterm v + 1 ≤ treeDepth hterm u := by
    have hspec : p^[treeDepth hterm u - 1] v = root := by
      rw [← hpu, ← Function.iterate_succ_apply, show (treeDepth hterm u - 1).succ =
        treeDepth hterm u by omega]
      exact iterate_treeDepth hterm u
    have hle := treeDepth_le hterm hspec
    omega
  have h2 : treeDepth hterm u ≤ treeDepth hterm v + 1 := by
    apply treeDepth_le hterm
    rw [Function.iterate_succ_apply, hpu]
    exact iterate_treeDepth hterm v
  omega

private lemma card_ne_eq_card_sub_one {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {x : V // x ≠ v} = Fintype.card V - 1 := by
  rw [Fintype.card_subtype_compl]
  have h1 : Fintype.card {x : V // x = v} = 1 := Fintype.card_unique
  rw [h1]

private lemma card_set_ne_eq_card_sub_one {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card ({x : V | x ≠ v} : Set V) = Fintype.card V - 1 := by
  have e : ({x : V | x ≠ v} : Set V) ≃ {x : V // x ≠ v} :=
    Equiv.subtypeEquivRight fun _ ↦ Iff.of_eq Set.mem_ofPred_eq
  rw [Fintype.card_congr e, card_ne_eq_card_sub_one v]

/-- **Lemma 3.1** (`\label{thm:b-tree-lemma}`): over any commutative ring `R`, the edge
adjacency matrix `directedTreeAdjMatrix root p R` of a rooted in-tree on `V` has characteristic
polynomial `Polynomial.X ^ (Fintype.card V - 1)`. -/
theorem charpoly_directedTreeAdjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (root : V) (p : V → V) (hterm : ∀ v : V, ∃ k, p^[k] v = root)
    (R : Type*) [CommRing R] :
    (directedTreeAdjMatrix root p R).charpoly = Polynomial.X ^ (Fintype.card V - 1) := by
  let b : {v : V // v ≠ root} → ℕᵒᵈ := fun u ↦ OrderDual.toDual (treeDepth hterm u.val)
  have htri : (directedTreeAdjMatrix root p R).BlockTriangular b := by
    intro u v huv
    change treeDepth hterm u.val < treeDepth hterm v.val at huv
    rw [directedTreeAdjMatrix_apply]
    split_ifs with hpu
    · exfalso
      have heq := treeDepth_eq_succ hterm u.prop hpu
      omega
    · rfl
  rw [htri.charpoly]
  have hblk : ∀ a ∈ Finset.univ.image b,
      ((directedTreeAdjMatrix root p R).toSquareBlock b a).charpoly =
        Polynomial.X ^ Fintype.card {u : {v : V // v ≠ root} // b u = a} := by
    intro a _
    have hzero : (directedTreeAdjMatrix root p R).toSquareBlock b a = 0 := by
      ext u v
      change directedTreeAdjMatrix root p R u.1 v.1 = 0
      rw [directedTreeAdjMatrix_apply]
      split_ifs with hpu
      · exfalso
        have heq := treeDepth_eq_succ hterm u.1.prop hpu
        have hba : treeDepth hterm u.1.val = treeDepth hterm v.1.val :=
          congrArg OrderDual.ofDual (u.2.trans v.2.symm)
        omega
      · rfl
    rw [hzero, Matrix.charpoly_zero]
  rw [Finset.prod_congr rfl hblk, Finset.prod_pow_eq_pow_sum]
  congr 1
  have hsum : ∑ a ∈ Finset.univ.image b, Fintype.card {u : {v : V // v ≠ root} // b u = a} =
      Fintype.card {v : V // v ≠ root} := by
    trans ∑ a ∈ Finset.univ.image b,
        (Finset.univ.filter fun u : {v : V // v ≠ root} ↦ b u = a).card
    · exact Finset.sum_congr rfl fun a _ ↦ Fintype.card_subtype _
    · rw [← Finset.card_biUnion]
      · have hU : (Finset.univ.image b).biUnion
            (fun a ↦ Finset.univ.filter fun u : {v : V // v ≠ root} ↦ b u = a) =
            Finset.univ := by
          ext u
          simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]
          exact ⟨b u, ⟨u, rfl⟩, rfl⟩
        rw [hU, Finset.card_univ]
      · intro a₁ _ a₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro u hu₁ hu₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
        exact hne (hu₁.symm.trans hu₂)
  rw [hsum, card_ne_eq_card_sub_one root]

/-- **Lemma 3.1 (determinant form)**: `det (λ • 1 - C) = λ ^ (Fintype.card V - 1)`. -/
theorem det_smul_one_sub_directedTreeAdjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (root : V) (p : V → V) (hterm : ∀ v : V, ∃ k, p^[k] v = root)
    (R : Type*) [CommRing R] (lam : R) :
    (lam • (1 : Matrix {v : V // v ≠ root} {v : V // v ≠ root} R) -
      directedTreeAdjMatrix root p R).det = lam ^ (Fintype.card V - 1) := by
  have hsc : lam • (1 : Matrix {v : V // v ≠ root} {v : V // v ≠ root} R) =
      Matrix.scalar {v : V // v ≠ root} lam := by
    ext u v; by_cases huv : u = v <;> simp [huv]
  rw [hsc, ← Matrix.eval_charpoly, charpoly_directedTreeAdjMatrix root p hterm R,
    Polynomial.eval_pow, Polynomial.eval_X]

/-- For every non-root vertex `v`, `v` is adjacent in `G` to `treeParent G hT root v`. -/
theorem adj_treeParent_of_ne {V : Type*} (G : SimpleGraph V) (hT : G.IsTree) {root v : V}
    (hv : v ≠ root) : G.Adj v (treeParent G hT root v) := by
  rw [treeParent_def]
  exact SimpleGraph.Walk.adj_snd ((hT.existsUnique_path v root).choose.not_nil_of_ne hv)

private lemma treeParent_exists_iterate_aux {V : Type*} (G : SimpleGraph V) (hT : G.IsTree)
    (root : V) : ∀ (k : ℕ) (v : V),
      (hT.existsUnique_path v root).choose.length = k →
      ∃ m, (treeParent G hT root)^[m] v = root := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro v hk
    have hp := (hT.existsUnique_path v root).choose_spec.1
    generalize hpath : (hT.existsUnique_path v root).choose = p at hk hp
    cases p with
    | nil => exact ⟨0, rfl⟩
    | @cons _ w _ hadj q =>
      have hq_path : q.IsPath := hp.of_cons
      have hq_eq : (hT.existsUnique_path w root).choose = q :=
        (hT.existsUnique_path w root).unique (hT.existsUnique_path w root).choose_spec.1 hq_path
      have hlen : (hT.existsUnique_path w root).choose.length < k := by
        rw [hq_eq, ← hk, SimpleGraph.Walk.length_cons]; omega
      obtain ⟨m, hm⟩ := ih _ hlen w rfl
      refine ⟨m + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      have hsnd : treeParent G hT root v = w := by
        rw [treeParent_def, hpath, SimpleGraph.Walk.snd_cons]
      rw [hsnd]
      exact hm

/-- Termination of `treeParent`: iterating `treeParent G hT root` reaches `root`. -/
theorem exists_iterate_treeParent_eq_root {V : Type*} (G : SimpleGraph V) (hT : G.IsTree)
    (root v : V) : ∃ k, (treeParent G hT root)^[k] v = root :=
  treeParent_exists_iterate_aux G hT root _ v rfl

/-- Nilpotency of `directedTreeAdjMatrixOfTree`: `C ^ Fintype.card V = 0`. -/
theorem directedTreeAdjMatrixOfTree_pow_card_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hT : G.IsTree) (root : V) (R : Type*) [Semiring R] :
    (directedTreeAdjMatrixOfTree G hT root R) ^ Fintype.card V = 0 :=
  directedTreeAdjMatrix_pow_card_eq_zero root (treeParent G hT root) (treeParent_self G hT root)
    (exists_iterate_treeParent_eq_root G hT root) R

/-- Characteristic polynomial of `directedTreeAdjMatrixOfTree`: `X ^ (Fintype.card V - 1)`. -/
theorem charpoly_directedTreeAdjMatrixOfTree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hT : G.IsTree) (root : V) (R : Type*) [CommRing R] :
    (directedTreeAdjMatrixOfTree G hT root R).charpoly =
      Polynomial.X ^ (Fintype.card V - 1) :=
  charpoly_directedTreeAdjMatrix root (treeParent G hT root)
    (exists_iterate_treeParent_eq_root G hT root) R

/-- Determinant form of Lemma 3.1 for `directedTreeAdjMatrixOfTree`. -/
theorem det_smul_one_sub_directedTreeAdjMatrixOfTree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hT : G.IsTree) (root : V) (R : Type*) [CommRing R] (lam : R) :
    (lam • (1 : Matrix {v : V // v ≠ root} {v : V // v ≠ root} R) -
      directedTreeAdjMatrixOfTree G hT root R).det = lam ^ (Fintype.card V - 1) :=
  det_smul_one_sub_directedTreeAdjMatrix root (treeParent G hT root)
    (exists_iterate_treeParent_eq_root G hT root) R lam

end DirectedTree

/-! ### 2. Leaf-Peeling, Trees (Theorem 3.2 + Erratum 1), Corollary 3.2.1, and `deletePendants` -/

section TreeAndLeafPeeling

section LeafPeeling
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- If `v` has degree `1` with neighbor `p`, row `(p, v)` of `nonBacktrackingMatrix G R`
equals `0`. -/
theorem nonBacktrackingMatrix_row_eq_zero_of_degree_eq_one (R : Type*) [Zero R] [One R]
    {v p : V} (hdeg : G.degree v = 1) (hvp : G.Adj v p) (d₂ : G.Dart) :
    nonBacktrackingMatrix G R ⟨(p, v), hvp.symm⟩ d₂ = 0 := by
  rw [nonBacktrackingMatrix_apply]
  split_ifs with h
  · exfalso
    have hp : G.IsPendant v := hdeg
    have h1 : v = d₂.fst := h.1
    have hadj : G.Adj v d₂.snd := by rw [h1]; exact d₂.adj
    have hmem : d₂.snd ∈ G.neighborFinset v := (G.mem_neighborFinset v d₂.snd).mpr hadj
    rw [hp.neighborFinset_eq_singleton hvp, Finset.mem_singleton] at hmem
    exact h.2 hmem.symm
  · rfl

/-- If `v` has degree `1` with neighbor `p`, column `(v, p)` of `nonBacktrackingMatrix G R`
equals `0`. -/
theorem nonBacktrackingMatrix_col_eq_zero_of_degree_eq_one (R : Type*) [Zero R] [One R]
    {v p : V} (hdeg : G.degree v = 1) (hvp : G.Adj v p) (d₁ : G.Dart) :
    nonBacktrackingMatrix G R d₁ ⟨(v, p), hvp⟩ = 0 := by
  rw [nonBacktrackingMatrix_apply]
  split_ifs with h
  · exfalso
    have hp : G.IsPendant v := hdeg
    have h1 : d₁.snd = v := h.1
    have hadj : G.Adj v d₁.fst := by rw [← h1]; exact d₁.adj.symm
    have hmem : d₁.fst ∈ G.neighborFinset v := (G.mem_neighborFinset v d₁.fst).mpr hadj
    rw [hp.neighborFinset_eq_singleton hvp, Finset.mem_singleton] at hmem
    exact h.2 hmem
  · rfl

private def leafDartEquiv {v p : V} (hdeg : G.degree v = 1) (hvp : G.Adj v p) :
    Unit ⊕ (Unit ⊕ (G.induce {x : V | x ≠ v}).Dart) ≃ G.Dart :=
  let dIn : G.Dart := ⟨(p, v), hvp.symm⟩
  let dOut : G.Dart := ⟨(v, p), hvp⟩
  { toFun := fun
      | .inl () => dIn
      | .inr (.inl ()) => dOut
      | .inr (.inr d) => ⟨(d.fst.1, d.snd.1), d.adj⟩
    invFun := fun d ↦
      if h1 : d.fst = v then .inr (.inl ())
      else if h2 : d.snd = v then .inl ()
      else .inr (.inr ⟨(⟨d.fst, h1⟩, ⟨d.snd, h2⟩), d.adj⟩)
    left_inv := by
      rintro (⟨⟩ | ⟨⟨⟩ | d⟩)
      · have hne : p ≠ v := hvp.ne'
        simp [dIn, hne]
      · simp [dOut]
      · have h1 : (d.fst : V) ≠ v := d.fst.prop
        have h2 : (d.snd : V) ≠ v := d.snd.prop
        dsimp only
        split_ifs with h1'
        · exact absurd h1' h1
        · congr 2
    right_inv := fun d ↦ by
      have hp : G.IsPendant v := hdeg
      by_cases h1 : d.fst = v
      · have hmem : d.snd ∈ G.neighborFinset v := (G.mem_neighborFinset v d.snd).mpr (h1 ▸ d.adj)
        rw [hp.neighborFinset_eq_singleton hvp, Finset.mem_singleton] at hmem
        simp only [h1, ↓reduceDIte]
        ext <;> simp [dOut, h1, hmem]
      · by_cases h2 : d.snd = v
        · have hmem : d.fst ∈ G.neighborFinset v :=
            (G.mem_neighborFinset v d.fst).mpr (h2 ▸ d.adj.symm)
          rw [hp.neighborFinset_eq_singleton hvp, Finset.mem_singleton] at hmem
          simp only [h1, ↓reduceDIte, h2]
          ext <;> simp [dIn, h2, hmem]
        · simp [h1, h2] }

/-- **Leaf-peeling lemma**: deleting a vertex `v` of degree `1` divides the characteristic
polynomial of `nonBacktrackingMatrix G R` by `Polynomial.X ^ 2`. -/
theorem charpoly_nonBacktrackingMatrix_eq_X_sq_mul_induce_ne {v : V} (hdeg : G.degree v = 1)
    (R : Type*) [CommRing R] :
    (nonBacktrackingMatrix G R).charpoly =
      Polynomial.X ^ 2 * (nonBacktrackingMatrix (G.induce {x : V | x ≠ v}) R).charpoly := by
  have hpend : G.IsPendant v := hdeg
  obtain ⟨p, hvp, _⟩ := hpend.existsUnique_adj
  let e := leafDartEquiv G hdeg hvp
  let B' := (nonBacktrackingMatrix G R).reindex e.symm e.symm
  let D' := (G.induce {x : V | x ≠ v}).Dart
  have hB' : B'.charpoly = (nonBacktrackingMatrix G R).charpoly :=
    Matrix.charpoly_reindex e.symm _
  have hrow0 : ∀ j : Unit ⊕ (Unit ⊕ D'), B' (Sum.inl ()) j = 0 := fun j ↦ by
    change nonBacktrackingMatrix G R (e (Sum.inl ())) (e j) = 0
    exact nonBacktrackingMatrix_row_eq_zero_of_degree_eq_one G R hdeg hvp (e j)
  have hblk1 : B' = Matrix.fromBlocks (0 : Matrix Unit Unit R)
      (0 : Matrix Unit (Unit ⊕ D') R)
      (Matrix.of fun i j ↦ B' (Sum.inr i) (Sum.inl j))
      (Matrix.of fun i j ↦ B' (Sum.inr i) (Sum.inr j)) := by
    ext (i | i) (j | j)
    · exact hrow0 (Sum.inl j)
    · exact hrow0 (Sum.inr j)
    · rfl
    · rfl
  let B'' : Matrix (Unit ⊕ D') (Unit ⊕ D') R :=
    Matrix.of fun i j ↦ B' (Sum.inr i) (Sum.inr j)
  have hcol0 : ∀ i : Unit ⊕ D', B'' i (Sum.inl ()) = 0 := fun i ↦ by
    change nonBacktrackingMatrix G R (e (Sum.inr i)) (e (Sum.inr (Sum.inl ()))) = 0
    exact nonBacktrackingMatrix_col_eq_zero_of_degree_eq_one G R hdeg hvp (e (Sum.inr i))
  have hblk2 : B'' = Matrix.fromBlocks (0 : Matrix Unit Unit R)
      (Matrix.of fun i j ↦ B'' (Sum.inl i) (Sum.inr j))
      (0 : Matrix D' Unit R)
      (nonBacktrackingMatrix (G.induce {x : V | x ≠ v}) R) := by
    ext (i | i) (j | j)
    · exact hcol0 (Sum.inl i)
    · rfl
    · exact hcol0 (Sum.inr i)
    · dsimp only [B'', B', Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.of_apply, Matrix.fromBlocks_apply₂₂]
      simp [e, leafDartEquiv, nonBacktrackingMatrix_apply, Subtype.ext_iff]
  rw [← hB', hblk1, Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_zero, Fintype.card_unit,
    pow_one]
  change Polynomial.X * B''.charpoly = _
  rw [hblk2, Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_zero, Fintype.card_unit,
    pow_one, ← mul_assoc, ← sq]

end LeafPeeling

/-- `completeGraph (Fin 2)` is a tree. -/
theorem isTree_completeGraph_two : (completeGraph (Fin 2)).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨SimpleGraph.connected_top_iff.mpr ⟨0⟩, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    Fintype.card_fin]
  have he : (completeGraph (Fin 2)).edgeFinset.card = 1 := by decide
  rw [he]

private lemma nonBacktrackingMatrix_completeGraph_two_eq_zero :
    nonBacktrackingMatrix (completeGraph (Fin 2)) ℝ = 0 := by
  ext d₁ d₂
  rw [nonBacktrackingMatrix_apply]
  split_ifs with h
  · exfalso
    rcases d₁ with ⟨⟨a, b⟩, hab⟩
    rcases d₂ with ⟨⟨c, d⟩, hcd⟩
    dsimp only at h hab hcd
    have hab' : a ≠ b := hab
    have hcd' : c ≠ d := hcd
    omega
  · rfl

private lemma card_dart_completeGraph_two :
    Fintype.card (completeGraph (Fin 2)).Dart = 2 := by
  rw [SimpleGraph.dart_card_eq_twice_card_edges]
  have he : (completeGraph (Fin 2)).edgeFinset.card = 1 := by decide
  rw [he]

/-- **Erratum 1 disproof** (`\label{thm:b-tree}`, `draft.tex:250`): the literal formula
`det (λ I - B) = λ ^ (2 * n - 1)` fails for `completeGraph (Fin 2)` (actual characteristic
polynomial is `X ^ 2`, literal is `X ^ 3`). -/
theorem erratum_charpoly_nonBacktrackingMatrix_completeGraph_two :
    (nonBacktrackingMatrix (completeGraph (Fin 2)) ℝ).charpoly ≠
      Polynomial.X ^ (2 * Fintype.card (Fin 2) - 1) := by
  rw [nonBacktrackingMatrix_completeGraph_two_eq_zero, Matrix.charpoly_zero,
    card_dart_completeGraph_two, Fintype.card_fin]
  intro heq
  have heval := congrArg (Polynomial.eval (2 : ℝ)) heq
  norm_num at heval

/-- **Erratum 1 disproof (determinant evaluation at `λ = 2`)**: on `completeGraph (Fin 2)`,
`det (2 • 1 - B) = 4 ≠ 8 = 2 ^ (2 * 2 - 1)`. -/
theorem erratum_det_nonBacktrackingMatrix_completeGraph_two :
    ((2 : ℝ) • (1 : Matrix (completeGraph (Fin 2)).Dart (completeGraph (Fin 2)).Dart ℝ) -
      nonBacktrackingMatrix (completeGraph (Fin 2)) ℝ).det ≠
      (2 : ℝ) ^ (2 * Fintype.card (Fin 2) - 1) := by
  have hsc : (2 : ℝ) • (1 : Matrix (completeGraph (Fin 2)).Dart
      (completeGraph (Fin 2)).Dart ℝ) = Matrix.scalar (completeGraph (Fin 2)).Dart 2 := by
    ext d₁ d₂; by_cases hd : d₁ = d₂ <;> simp [hd]
  rw [hsc, ← Matrix.eval_charpoly, nonBacktrackingMatrix_completeGraph_two_eq_zero,
    Matrix.charpoly_zero, card_dart_completeGraph_two, Fintype.card_fin]
  norm_num

private lemma charpoly_nonBacktrackingMatrix_of_isTree_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTree → Fintype.card V = n → ∀ (R : Type*) [CommRing R],
        (nonBacktrackingMatrix G R).charpoly = Polynomial.X ^ (2 * (n - 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ G _ hT hn R _
    rcases le_or_gt n 1 with hn1 | hn2
    · have hsub : Subsingleton V := by
        rw [← Fintype.card_le_one_iff_subsingleton]; omega
      have hempty : IsEmpty G.Dart := ⟨fun d ↦ G.ne_of_adj d.adj (Subsingleton.elim _ _)⟩
      have h1 : (nonBacktrackingMatrix G R).charpoly = 1 := Matrix.charpoly_isEmpty
      have hpos : 1 ≤ n := hn ▸ Fintype.card_pos_iff.mpr hT.connected.nonempty
      have hn_eq : n - 1 = 0 := by omega
      rw [h1, hn_eq, mul_zero, pow_zero]
    · have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨v, hdeg⟩ := hT.exists_vert_degree_one_of_nontrivial
      rw [charpoly_nonBacktrackingMatrix_eq_X_sq_mul_induce_ne G hdeg R]
      let s : Set V := {x : V | x ≠ v}
      have hs_eq : s = ({v}ᶜ : Set V) := rfl
      have hT' : (G.induce s).IsTree :=
        ⟨hs_eq ▸ hT.connected.induce_compl_singleton_of_degree_eq_one hdeg, hT.isAcyclic.induce s⟩
      have hcard' : Fintype.card s = n - 1 := by rw [card_set_ne_eq_card_sub_one v, hn]
      rw [ih (n - 1) (by omega) (G.induce s) hT' hcard' R, ← pow_add]
      congr 1
      omega

/-- **Theorem 3.2 (sharp repair)** (`\label{thm:b-tree}`): for any finite tree `G` on `V` and any
commutative ring `R`, `(nonBacktrackingMatrix G R).charpoly = X ^ (2 * (Fintype.card V - 1))`. -/
theorem charpoly_nonBacktrackingMatrix_of_isTree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) (R : Type*) [CommRing R] :
    (nonBacktrackingMatrix G R).charpoly = Polynomial.X ^ (2 * (Fintype.card V - 1)) :=
  charpoly_nonBacktrackingMatrix_of_isTree_aux (Fintype.card V) G hT rfl R

/-- **Theorem 3.2 (determinant form, sharp repair)**: for any finite tree `G` on `V`,
`(lam • 1 - nonBacktrackingMatrix G R).det = lam ^ (2 * (Fintype.card V - 1))`. -/
theorem det_smul_one_sub_nonBacktrackingMatrix_of_isTree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) (R : Type*) [CommRing R] (lam : R) :
    (lam • (1 : Matrix G.Dart G.Dart R) - nonBacktrackingMatrix G R).det =
      lam ^ (2 * (Fintype.card V - 1)) := by
  have hsc : lam • (1 : Matrix G.Dart G.Dart R) = Matrix.scalar G.Dart lam := by
    ext d₁ d₂; by_cases hd : d₁ = d₂ <;> simp [hd]
  rw [hsc, ← Matrix.eval_charpoly, charpoly_nonBacktrackingMatrix_of_isTree G hT R,
    Polynomial.eval_pow, Polynomial.eval_X]

/-- **Theorem 3.2 (spectrum)**: over any field `𝔽`, the spectrum of `nonBacktrackingMatrix G 𝔽`
for a finite tree `G` on `V` is `{0}` when `2 ≤ Fintype.card V` and `∅` when
`Fintype.card V = 1`. -/
theorem spectrum_nonBacktrackingMatrix_of_isTree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) (𝔽 : Type*) [Field 𝔽] :
    spectrum 𝔽 (nonBacktrackingMatrix G 𝔽) = if 2 ≤ Fintype.card V then {0} else ∅ := by
  ext μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    charpoly_nonBacktrackingMatrix_of_isTree G hT 𝔽, Polynomial.eval_pow, Polynomial.eval_X]
  split_ifs with h2
  · have hne : 2 * (Fintype.card V - 1) ≠ 0 := by omega
    simp [pow_eq_zero_iff hne]
  · have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
    have h0 : 2 * (Fintype.card V - 1) = 0 := by omega
    simp [h0]

private lemma degree_wedgeSum_inr_of_ne {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] (G : SimpleGraph V₁) (T : SimpleGraph V₂) [DecidableRel G.Adj]
    [DecidableRel T.Adj] (u₀ : V₁) {v₀ w : V₂} (hw : w ≠ v₀) :
    (wedgeSum G T u₀ v₀).degree (Sum.inr ⟨w, hw⟩) = T.degree w := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun z _ ↦ match z with | .inl _ => v₀ | .inr y => y.1) ?_ ?_ ?_
  · rintro (x | y) hz
    · rw [SimpleGraph.mem_neighborFinset, wedgeSum_adj_inr_inl] at hz
      exact (T.mem_neighborFinset w v₀).mpr hz.2
    · rw [SimpleGraph.mem_neighborFinset, wedgeSum_adj_inr_inr] at hz
      exact (T.mem_neighborFinset w y.1).mpr hz
  · rintro (x₁ | y₁) hz₁ (x₂ | y₂) hz₂ h
    · rw [SimpleGraph.mem_neighborFinset, wedgeSum_adj_inr_inl] at hz₁ hz₂
      rw [hz₁.1, hz₂.1]
    · dsimp only at h; exact False.elim (y₂.prop h.symm)
    · dsimp only at h; exact False.elim (y₁.prop h)
    · dsimp only at h; exact congrArg Sum.inr (Subtype.ext h)
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    by_cases hyv : y = v₀
    · refine ⟨Sum.inl u₀, (SimpleGraph.mem_neighborFinset _ _ _).mpr ?_, hyv.symm⟩
      exact (wedgeSum_adj_inr_inl G T u₀ v₀ ⟨w, hw⟩ u₀).mpr ⟨rfl, hyv ▸ hy⟩
    · refine ⟨Sum.inr ⟨y, hyv⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr ?_, rfl⟩
      exact (wedgeSum_adj_inr_inr G T u₀ v₀ ⟨w, hw⟩ ⟨y, hyv⟩).mpr hy

private def wedgeSumInduceNeInrIso {V₁ V₂ : Type*} (G : SimpleGraph V₁) (T : SimpleGraph V₂)
    (u₀ : V₁) {v₀ w : V₂} (hw : w ≠ v₀) :
    (wedgeSum G T u₀ v₀).induce {z : V₁ ⊕ {y : V₂ // y ≠ v₀} | z ≠ Sum.inr ⟨w, hw⟩} ≃g
      wedgeSum G (T.induce {y : V₂ | y ≠ w}) u₀ ⟨v₀, hw.symm⟩ where
  toFun := fun
    | ⟨.inl x, _⟩ => .inl x
    | ⟨.inr ⟨y, hyv⟩, hyw⟩ => .inr ⟨⟨y, fun h ↦ hyw (by subst h; rfl)⟩,
        fun h ↦ hyv (congrArg Subtype.val h)⟩
  invFun := fun
    | .inl x => ⟨.inl x, by simp⟩
    | .inr ⟨⟨y, hyw⟩, hyv⟩ => ⟨.inr ⟨y, fun h ↦ hyv (Subtype.ext h)⟩,
        fun h ↦ hyw (by injection h with h; exact congrArg Subtype.val h)⟩
  left_inv := by rintro ⟨x | ⟨y, hyv⟩, hyw⟩ <;> rfl
  right_inv := by rintro (x | ⟨⟨y, hyw⟩, hyv⟩) <;> rfl
  map_rel_iff' := by
    rintro ⟨x₁ | ⟨y₁, _⟩, _⟩ ⟨x₂ | ⟨y₂, _⟩, _⟩ <;> simp [wedgeSum_def]

private lemma charpoly_nonBacktrackingMatrix_wedgeSum_isTree_aux :
    ∀ (n : ℕ) {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
      (G : SimpleGraph V₁) (T : SimpleGraph V₂) [DecidableRel G.Adj] [DecidableRel T.Adj]
      (u₀ : V₁) (v₀ : V₂), T.IsTree → Fintype.card V₂ = n → ∀ (R : Type*) [CommRing R],
        (nonBacktrackingMatrix (wedgeSum G T u₀ v₀) R).charpoly =
          Polynomial.X ^ (2 * (n - 1)) * (nonBacktrackingMatrix G R).charpoly := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V₁ V₂ _ _ _ _ G T _ _ u₀ v₀ hT hn R _
    rcases le_or_gt n 1 with hn1 | hn2
    · have hsub : Subsingleton V₂ := by
        rw [← Fintype.card_le_one_iff_subsingleton]; omega
      have hempty : IsEmpty {y : V₂ // y ≠ v₀} := ⟨fun y ↦ y.prop (Subsingleton.elim _ _)⟩
      let e : wedgeSum G T u₀ v₀ ≃g G :=
        { toFun := fun | .inl x => x | .inr y => False.elim (hempty.false y)
          invFun := .inl
          left_inv := fun | .inl _ => rfl | .inr y => False.elim (hempty.false y)
          right_inv := fun _ ↦ rfl
          map_rel_iff' := by
            rintro (a | a) (b | b)
            · simp
            · exact False.elim (hempty.false b)
            · exact False.elim (hempty.false a)
            · exact False.elim (hempty.false a) }
      have hpos : 1 ≤ n := hn ▸ Fintype.card_pos_iff.mpr hT.connected.nonempty
      have hn_eq : n - 1 = 0 := by omega
      rw [← Matrix.charpoly_reindex (isoDartEquiv e), reindex_nonBacktrackingMatrix R e,
        hn_eq, mul_zero, pow_zero, one_mul]
    · have hnt : Nontrivial V₂ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨w₁, w₂, hne12, hdeg1, hdeg2⟩ := hT.exists_ne_and_degree_eq_one
      obtain ⟨w, hwn, hdeg⟩ : ∃ w : V₂, w ≠ v₀ ∧ T.degree w = 1 := by
        by_cases hw1 : w₁ = v₀
        · exact ⟨w₂, fun h ↦ hne12 (hw1.trans h.symm), hdeg2⟩
        · exact ⟨w₁, hw1, hdeg1⟩
      have hdeg' : (wedgeSum G T u₀ v₀).degree (Sum.inr ⟨w, hwn⟩) = 1 :=
        (degree_wedgeSum_inr_of_ne G T u₀ hwn).trans hdeg
      rw [charpoly_nonBacktrackingMatrix_eq_X_sq_mul_induce_ne (wedgeSum G T u₀ v₀) hdeg' R]
      let eiso := wedgeSumInduceNeInrIso G T u₀ hwn
      rw [← Matrix.charpoly_reindex (isoDartEquiv eiso), reindex_nonBacktrackingMatrix R eiso]
      let s : Set V₂ := {y : V₂ | y ≠ w}
      have hs_eq : s = ({w}ᶜ : Set V₂) := rfl
      have hT' : (T.induce s).IsTree :=
        ⟨hs_eq ▸ hT.connected.induce_compl_singleton_of_degree_eq_one hdeg, hT.isAcyclic.induce s⟩
      have hcard' : Fintype.card s = n - 1 := by rw [card_set_ne_eq_card_sub_one w, hn]
      rw [ih (n - 1) (by omega) G (T.induce s) u₀ ⟨v₀, hwn.symm⟩ hT' hcard' R, ← mul_assoc,
        ← pow_add]
      congr 2
      omega

/-- **Corollary 3.2.1** (`\label{thm:adding-trees}`): joining a tree `T` on `V₂` to an arbitrary
finite graph `G` at a single vertex multiplies `(nonBacktrackingMatrix G R).charpoly` by
`Polynomial.X ^ (2 * (Fintype.card V₂ - 1))`. -/
theorem charpoly_nonBacktrackingMatrix_wedgeSum_isTree {V₁ V₂ : Type*} [Fintype V₁]
    [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] (G : SimpleGraph V₁) (T : SimpleGraph V₂)
    [DecidableRel G.Adj] [DecidableRel T.Adj] (u₀ : V₁) (v₀ : V₂) (hT : T.IsTree)
    (R : Type*) [CommRing R] :
    (nonBacktrackingMatrix (wedgeSum G T u₀ v₀) R).charpoly =
      Polynomial.X ^ (2 * (Fintype.card V₂ - 1)) * (nonBacktrackingMatrix G R).charpoly :=
  charpoly_nonBacktrackingMatrix_wedgeSum_isTree_aux (Fintype.card V₂) G T u₀ v₀ hT rfl R

/-- **Corollary 3.2.1 (multiplicity of `0`)**: attaching a tree `T` on `V₂` increases the
algebraic multiplicity of eigenvalue `0` by `2 * (Fintype.card V₂ - 1)`. -/
theorem rootMultiplicity_zero_charpoly_nonBacktrackingMatrix_wedgeSum_isTree {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] (G : SimpleGraph V₁)
    (T : SimpleGraph V₂) [DecidableRel G.Adj] [DecidableRel T.Adj] (u₀ : V₁) (v₀ : V₂)
    (hT : T.IsTree) (𝔽 : Type*) [Field 𝔽] :
    (nonBacktrackingMatrix (wedgeSum G T u₀ v₀) 𝔽).charpoly.rootMultiplicity 0 =
      (nonBacktrackingMatrix G 𝔽).charpoly.rootMultiplicity 0 + 2 * (Fintype.card V₂ - 1) := by
  have h1 : (Polynomial.X : 𝔽[X]) ^ (2 * (Fintype.card V₂ - 1)) ≠ 0 :=
    pow_ne_zero _ Polynomial.X_ne_zero
  have h2 : (nonBacktrackingMatrix G 𝔽).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  rw [charpoly_nonBacktrackingMatrix_wedgeSum_isTree G T u₀ v₀ hT 𝔽,
    Polynomial.rootMultiplicity_mul (mul_ne_zero h1 h2),
    show (Polynomial.X : 𝔽[X]) ^ (2 * (Fintype.card V₂ - 1)) =
      (Polynomial.X - Polynomial.C (0 : 𝔽)) ^ (2 * (Fintype.card V₂ - 1)) by simp,
    Polynomial.rootMultiplicity_X_sub_C_pow, add_comm]

/-- **Corollary 3.2.1 (nonzero eigenvalue multiplicities)**: attaching a tree `T` preserves the
algebraic multiplicity of every nonzero scalar `μ ≠ 0`. -/
theorem rootMultiplicity_charpoly_nonBacktrackingMatrix_wedgeSum_isTree_of_ne_zero {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] (G : SimpleGraph V₁)
    (T : SimpleGraph V₂) [DecidableRel G.Adj] [DecidableRel T.Adj] (u₀ : V₁) (v₀ : V₂)
    (hT : T.IsTree) (𝔽 : Type*) [Field 𝔽] {μ : 𝔽} (hμ : μ ≠ 0) :
    (nonBacktrackingMatrix (wedgeSum G T u₀ v₀) 𝔽).charpoly.rootMultiplicity μ =
      (nonBacktrackingMatrix G 𝔽).charpoly.rootMultiplicity μ := by
  have h1 : (Polynomial.X : 𝔽[X]) ^ (2 * (Fintype.card V₂ - 1)) ≠ 0 :=
    pow_ne_zero _ Polynomial.X_ne_zero
  have h2 : (nonBacktrackingMatrix G 𝔽).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  rw [charpoly_nonBacktrackingMatrix_wedgeSum_isTree G T u₀ v₀ hT 𝔽,
    Polynomial.rootMultiplicity_mul (mul_ne_zero h1 h2)]
  have hzero : ((Polynomial.X : 𝔽[X]) ^ (2 * (Fintype.card V₂ - 1))).rootMultiplicity μ = 0 := by
    rw [Polynomial.rootMultiplicity_eq_zero]
    simp [Polynomial.IsRoot.def, hμ]
  rw [hzero, zero_add]

/-- **Corollary 3.2.1 (spectrum)**: attaching a tree `T` on `V₂` adjoins `{0}` to the spectrum
of `nonBacktrackingMatrix G 𝔽` whenever `2 ≤ Fintype.card V₂`. -/
theorem spectrum_nonBacktrackingMatrix_wedgeSum_isTree {V₁ V₂ : Type*} [Fintype V₁]
    [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] (G : SimpleGraph V₁) (T : SimpleGraph V₂)
    [DecidableRel G.Adj] [DecidableRel T.Adj] (u₀ : V₁) (v₀ : V₂) (hT : T.IsTree)
    (𝔽 : Type*) [Field 𝔽] :
    spectrum 𝔽 (nonBacktrackingMatrix (wedgeSum G T u₀ v₀) 𝔽) =
      if 2 ≤ Fintype.card V₂ then insert 0 (spectrum 𝔽 (nonBacktrackingMatrix G 𝔽))
      else spectrum 𝔽 (nonBacktrackingMatrix G 𝔽) := by
  ext μ
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    charpoly_nonBacktrackingMatrix_wedgeSum_isTree G T u₀ v₀ hT 𝔽, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, mul_eq_zero]
  split_ifs with h2
  · have hne : 2 * (Fintype.card V₂ - 1) ≠ 0 := by omega
    simp [pow_eq_zero_iff hne, Set.mem_insert_iff, Matrix.mem_spectrum_iff_isRoot_charpoly,
      Polynomial.IsRoot.def]
  · have hpos : 1 ≤ Fintype.card V₂ := Fintype.card_pos_iff.mpr hT.connected.nonempty
    have h0 : 2 * (Fintype.card V₂ - 1) = 0 := by omega
    simp [h0, Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def]

private def induceNotMemFinsetIsoEmpty {V : Type*} (G : SimpleGraph V) :
    G.induce {z : V | z ∉ (∅ : Finset V)} ≃g G where
  toFun z := z.1
  invFun z := ⟨z, by simp⟩
  left_inv z := rfl
  right_inv _ := rfl
  map_rel_iff' := by rfl

private def induceNotMemInsertIso {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (T : Finset V) {x : V} (hx : x ∉ T) :
    (G.induce {z : V | z ∉ T}).induce {w : {z : V | z ∉ T} | w ≠ ⟨x, hx⟩} ≃g
      G.induce {z : V | z ∉ insert x T} where
  toFun w := ⟨w.1.1, fun h ↦ by
    rcases Finset.mem_insert.mp h with heq | hT
    · exact w.2 (Subtype.ext heq)
    · exact w.1.2 hT⟩
  invFun w := ⟨⟨w.1, fun hT ↦ w.2 (Finset.mem_insert_of_mem hT)⟩,
    fun h ↦ w.2 (by rw [congrArg Subtype.val h]; exact Finset.mem_insert_self x T)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by rfl

private lemma degree_induce_notMem_pendant {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected) (hCyc : ¬G.IsAcyclic)
    (T : Finset V) (hT : ∀ y ∈ T, G.IsPendant y) {x : V} (hxT : x ∉ T) (hxP : G.IsPendant x) :
    (G.induce {z : V | z ∉ T}).degree ⟨x, hxT⟩ = 1 := by
  obtain ⟨u, hxu, _⟩ := hxP.existsUnique_adj
  have hu_np : u ∈ G.nonPendantSet :=
    SimpleGraph.not_adj_of_isPendant_of_not_isAcyclic hConn hCyc hxP hxu
  have huT : u ∉ T := fun h ↦ hu_np (hT u h)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (G.induce {z : V | z ∉ T}).neighborFinset ⟨x, hxT⟩ = {⟨u, huT⟩} := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    change G.Adj x w.1 ↔ w = ⟨u, huT⟩
    have hmem : G.Adj x w.1 ↔ w.1 ∈ G.neighborFinset x := (G.mem_neighborFinset x w.1).symm
    rw [hmem, hxP.neighborFinset_eq_singleton hxu, Finset.mem_singleton, Subtype.ext_iff]
  rw [hset, Finset.card_singleton]

private lemma charpoly_nonBacktrackingMatrix_peel_finset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected) (hCyc : ¬G.IsAcyclic)
    (R : Type*) [CommRing R] :
    ∀ T : Finset V, (∀ y ∈ T, G.IsPendant y) →
      (nonBacktrackingMatrix G R).charpoly =
        Polynomial.X ^ (2 * T.card) *
          (nonBacktrackingMatrix (G.induce {z : V | z ∉ T}) R).charpoly := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    let e := induceNotMemFinsetIsoEmpty G
    rw [Finset.card_empty, mul_zero, pow_zero, one_mul,
      ← Matrix.charpoly_reindex (isoDartEquiv e), reindex_nonBacktrackingMatrix R e]
  | insert x T hxT ih =>
    intro hT
    have hxP : G.IsPendant x := hT x (Finset.mem_insert_self x T)
    have hT' : ∀ y ∈ T, G.IsPendant y := fun y hy ↦ hT y (Finset.mem_insert_of_mem hy)
    have hdeg : (G.induce {z : V | z ∉ T}).degree ⟨x, hxT⟩ = 1 :=
      degree_induce_notMem_pendant G hConn hCyc T hT' hxT hxP
    rw [ih hT', charpoly_nonBacktrackingMatrix_eq_X_sq_mul_induce_ne _ hdeg R]
    let e := induceNotMemInsertIso G T hxT
    rw [← Matrix.charpoly_reindex (isoDartEquiv e), reindex_nonBacktrackingMatrix R e,
      Finset.card_insert_of_notMem hxT, ← mul_assoc, ← pow_add, mul_add, mul_one]

/-- **Pendant-reduction formula (`G.deletePendants`)**: for every connected non-acyclic finite
simple graph `G`, peeling all pendant vertices multiplies
`(nonBacktrackingMatrix G.deletePendants R).charpoly` by
`Polynomial.X ^ (2 * (#G.edgeFinset - #(G.deletePendants).edgeFinset))`. -/
theorem charpoly_nonBacktrackingMatrix_deletePendants {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected) (hCyc : ¬G.IsAcyclic)
    (R : Type*) [CommRing R] :
    (nonBacktrackingMatrix G R).charpoly =
      Polynomial.X ^ (2 * (#G.edgeFinset - #(G.deletePendants).edgeFinset)) *
        (nonBacktrackingMatrix G.deletePendants R).charpoly := by
  let P : Finset V := Finset.univ.filter G.IsPendant
  have hP : ∀ y ∈ P, G.IsPendant y := fun y hy ↦ (Finset.mem_filter.mp hy).2
  have hchar := charpoly_nonBacktrackingMatrix_peel_finset G hConn hCyc R P hP
  have hset : {z : V | z ∉ P} = G.nonPendantSet := by
    ext z; simp [P, SimpleGraph.mem_nonPendantSet_iff]
  have hiso : G.induce {z : V | z ∉ P} ≃g G.deletePendants :=
    { toFun := fun ⟨z, hz⟩ ↦ ⟨z, hset ▸ hz⟩
      invFun := fun ⟨z, hz⟩ ↦ ⟨z, hset.symm ▸ hz⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by rfl }
  have hcard : #G.edgeFinset - #(G.deletePendants).edgeFinset = P.card := by
    have h1 := SimpleGraph.card_edgeFinset_deletePendants_add_card hConn hCyc
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (p := G.IsPendant)
    have h3 : (Finset.univ.filter fun x : V ↦ ¬G.IsPendant x).card =
        Fintype.card G.nonPendantSet := by rw [Fintype.card_subtype]; rfl
    rw [Finset.card_univ] at h2
    have hPeq : (Finset.univ.filter G.IsPendant).card = P.card := rfl
    omega
  rw [hcard, hchar, ← Matrix.charpoly_reindex (isoDartEquiv hiso),
    reindex_nonBacktrackingMatrix R hiso]

end TreeAndLeafPeeling

end Papers.arxiv_2011_09385
