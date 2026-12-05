module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Quijada-Fuentes, Miguel R. Penabad,
   Susana Ladra, Gilberto Gutiérrez, "Compressed Data Structures for Binary Relations in
   Practice", arXiv:2002.09041, https://arxiv.org/abs/2002.09041, DOI:
   https://doi.org/10.1109/ACCESS.2020.2970983. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_2002_09041.BRWTDepthFirst

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Section 2.1: $k^2$-trees, $k^2$-tree1s, Space Comparison, and Figure 1 Witnesses

This module formalizes the $k^2$-tree and $k^2$-tree1 compact binary-relation representations from
Section 2.1 (`main.tex:136-164`) and provides a concrete joint non-vacuity suite built around the
Figure 1 BRWT root bitmaps (`main.tex:169-190, 234-235`):

## Main definitions

- `BinMatrix.submatrix`, `BinMatrix.allOnes`: $k^h \times k^h$ submatrix extraction and the
  all-ones binary matrix.
- `K2Tree`, `K2Tree.IsValid`, `buildK2Tree`, `decodeK2Tree`, `k2IsRelated`, `k2Successors`,
  `k2Predecessors`, `k2RangeNeighborhood`, `k2Union`, `k2Inter`, `k2Diff`, `k2SymmDiff`,
  `K2Tree.nodeCount`: canonical $k^2$-tree structure, direct compressed neighborhood queries, and
  direct compressed set operations (`main.tex:136-153, 160-163`).
- `K2Tree1`, `K2Tree1.IsValid`, `buildK2Tree1`, `decodeK2Tree1`, `k2Tree1Complement`,
  `k2Tree1IsRelated`, `k2Tree1Successors`, `k2Tree1Predecessors`, `k2Tree1RangeNeighborhood`,
  `k2Tree1Union`, `k2Tree1Inter`, `k2Tree1Diff`, `k2Tree1SymmDiff`, `K2Tree1.nodeCount`:
  canonical $k^2$-tree1 structure collapsing both all-`0` and all-`1` submatrices
  (`main.tex:154-163`).
- `fig1MatrixA`, `fig1MatrixB`: concrete non-degenerate $8 \times 8$ binary relation matrices
  matching the Figure 1 root bitmaps (`b_l = 01110111`, `b_r = 11011010`, `main.tex:234-235`).

## Main results

- `decodeK2Tree_buildK2Tree`, `buildK2Tree_decodeK2Tree`: canonical bijection between binary
  matrices of size $k^h \times k^h$ and valid `K2Tree k h` instances.
- `k2IsRelated_eq`, `mem_k2Successors_iff`, `mem_k2Predecessors_iff`,
  `mem_k2RangeNeighborhood_iff`, `decodeK2Tree_k2Union`, `decodeK2Tree_k2Inter`,
  `decodeK2Tree_k2Diff`, `decodeK2Tree_k2SymmDiff`: exactness of all direct $k^2$-tree queries
  and set operations.
- `decodeK2Tree1_buildK2Tree1`, `buildK2Tree1_decodeK2Tree1`, `k2Tree1IsRelated_eq`,
  `mem_k2Tree1Successors_iff`, `mem_k2Tree1Predecessors_iff`, `mem_k2Tree1RangeNeighborhood_iff`,
  `decodeK2Tree1_k2Tree1Union`, `decodeK2Tree1_k2Tree1Inter`, `decodeK2Tree1_k2Tree1Diff`,
  `decodeK2Tree1_k2Tree1SymmDiff`: canonical bijection and exactness for $k^2$-tree1.
- `nodeCount_buildK2Tree_allOnes`, `nodeCount_buildK2Tree1_allOnes`,
  `nodeCount_buildK2Tree1_lt_buildK2Tree_allOnes`: exact quantitative space advantage of
  $k^2$-tree1 (`1` node) over $k^2$-tree ($\sum_{i=0}^{h} k^{2i}$ nodes) on dense all-ones matrices
  (`main.tex:151-158`).
- `fig1_joint_nonvacuity`: simultaneous non-degenerate witness inhabiting BRWT construction,
  Figure 1 root bitmaps (`levelWidth = 11 > 8`), all 4 BRWT queries, all 4 BRWT set operations,
  $k^2$-tree, and $k^2$-tree1.
-/

public section

namespace Papers.arxiv_2002_09041

/-! ### Submatrix Indexing Helpers and the All-Ones Matrix -/

/-- If an index `r < k ^ (h + 1)`, then `k ^ h` is strictly positive. -/
theorem pow_pos_of_lt_pow_succ {k h r : ℕ} (hr : r < k ^ (h + 1)) : 0 < k ^ h := by
  by_contra h0
  have heq : k ^ h = 0 := by omega
  rw [Nat.pow_succ, heq, zero_mul] at hr
  exact Nat.not_lt_zero r hr

/-- If `r < k ^ (h + 1)`, its block coordinate `r / k ^ h` is strictly less than `k`. -/
theorem div_pow_lt_of_lt_pow_succ {k h r : ℕ} (hr : r < k ^ (h + 1)) :
    r / k ^ h < k := by
  rw [Nat.pow_succ] at hr
  exact Nat.div_lt_of_lt_mul hr

/-- Block coordinate `p : Fin k` and offset `r : Fin (k ^ h)` combine to an index
`< k ^ (h + 1)`. -/
theorem block_idx_lt_pow_succ {k h : ℕ} (p : Fin k) (r : Fin (k ^ h)) :
    p.1 * k ^ h + r.1 < k ^ (h + 1) := by
  rw [Nat.pow_succ, mul_comm (k ^ h) k]
  calc p.1 * k ^ h + r.1 < p.1 * k ^ h + k ^ h := Nat.add_lt_add_left r.2 _
    _ = (p.1 + 1) * k ^ h := by rw [Nat.succ_mul]
    _ ≤ k * k ^ h := Nat.mul_le_mul_right _ p.2

/-- Extract the `(p, q)`-th $k^h \times k^h$ submatrix of a $k^{h+1} \times k^{h+1}$ matrix
(`main.tex:142-143`). -/
@[expose] def BinMatrix.submatrix {k h : ℕ} (M : BinMatrix (k ^ (h + 1)) (k ^ (h + 1)))
    (p q : Fin k) : BinMatrix (k ^ h) (k ^ h) :=
  fun r c ↦ M ⟨p.1 * k ^ h + r.1, block_idx_lt_pow_succ p r⟩
              ⟨q.1 * k ^ h + c.1, block_idx_lt_pow_succ q c⟩

/-- The all-ones $r \times c$ binary matrix (`main.tex:153-158`). -/
@[expose] def BinMatrix.allOnes (r c : ℕ) : BinMatrix r c :=
  fun _ _ ↦ true

/-- Every $k^h \times k^h$ submatrix of `BinMatrix.allOnes` is again `BinMatrix.allOnes`. -/
@[simp] theorem BinMatrix.submatrix_allOnes (k h : ℕ) (p q : Fin k) :
    BinMatrix.submatrix (BinMatrix.allOnes (k ^ (h + 1)) (k ^ (h + 1))) p q =
      BinMatrix.allOnes (k ^ h) (k ^ h) := by
  rfl

/-! ### Section 2.1: $k^2$-tree (`main.tex:136-153, 160-163`) -/

/-- Conceptual $k^2$-tree of arity $k$ and height $h$ representing a $k^h \times k^h$ binary
matrix (`main.tex:140-149`). Empty submatrices of `0`s are pruned at any height via `.zero h`. -/
inductive K2Tree (k : ℕ) : ℕ → Type where
  /-- Pruned all-`0` submatrix at height `h`. -/
  | zero (h : ℕ) : K2Tree k h
  /-- Single `1` cell at leaf height `0`. -/
  | one : K2Tree k 0
  /-- Non-empty internal node at height `h + 1` with `k × k` child subtrees. -/
  | node {h : ℕ} (children : Fin k → Fin k → K2Tree k h) : K2Tree k (h + 1)

/-- Test whether a `K2Tree` node is the pruned all-`0` leaf. -/
@[expose] def K2Tree.isZero {k : ℕ} : ∀ {h : ℕ}, K2Tree k h → Bool
  | _, .zero _ => true
  | _, .one => false
  | _, .node _ => false

/-- Characterization of `K2Tree.isZero t = true`. -/
theorem K2Tree.isZero_eq_true_iff {k h : ℕ} (t : K2Tree k h) :
    t.isZero = true ↔ t = .zero h := by
  cases t <;> simp [K2Tree.isZero]

/-- Structural minimality invariant of a canonical $k^2$-tree (`main.tex:143-149`): every internal
node has at least one non-zero child and all children are recursively valid. -/
def K2Tree.IsValid {k : ℕ} : ∀ {h : ℕ}, K2Tree k h → Prop
  | _, .zero _ => True
  | _, .one => True
  | _, .node children =>
      (∀ p q, (children p q).IsValid) ∧ ∃ p q, (children p q).isZero = false

/-- Validity of `K2Tree.zero` is always satisfied. -/
@[simp] theorem K2Tree.isValid_zero (k h : ℕ) : (K2Tree.zero (k := k) h).IsValid := by
  trivial

/-- Validity of `K2Tree.one` is always satisfied. -/
@[simp] theorem K2Tree.isValid_one (k : ℕ) : (K2Tree.one (k := k)).IsValid := by
  trivial

/-- Validity characterization for `K2Tree.node`. -/
theorem K2Tree.isValid_node_iff {k h : ℕ} (children : Fin k → Fin k → K2Tree k h) :
    (K2Tree.node children).IsValid ↔
      (∀ p q, (children p q).IsValid) ∧ ∃ p q, (children p q).isZero = false := by
  rfl

/-- Smart node constructor pruning an all-zero grid of children into `.zero (h + 1)`. -/
def mkK2Node {k h : ℕ} (children : Fin k → Fin k → K2Tree k h) : K2Tree k (h + 1) :=
  if ∃ p q : Fin k, (children p q).isZero = false then .node children else .zero (h + 1)

/-- `mkK2Node` preserves `K2Tree.IsValid`. -/
theorem mkK2Node_isValid {k h : ℕ} (children : Fin k → Fin k → K2Tree k h)
    (hvalid : ∀ p q, (children p q).IsValid) : (mkK2Node children).IsValid := by
  unfold mkK2Node
  split_ifs with hex
  · exact ⟨hvalid, hex⟩
  · trivial

/-- Canonical construction of a `K2Tree k h` from a $k^h \times k^h$ binary matrix
(`main.tex:140-149`). -/
def buildK2Tree {k : ℕ} : ∀ {h : ℕ}, BinMatrix (k ^ h) (k ^ h) → K2Tree k h
  | 0, M => if M ⟨0, by simp⟩ ⟨0, by simp⟩ then .one else .zero 0
  | _ + 1, M => mkK2Node (fun p q ↦ buildK2Tree (BinMatrix.submatrix M p q))

/-- Decode a `K2Tree k h` back to its $k^h \times k^h$ binary matrix. -/
def decodeK2Tree {k : ℕ} : ∀ {h : ℕ}, K2Tree k h → BinMatrix (k ^ h) (k ^ h)
  | _, .zero _ => fun _ _ ↦ false
  | _, .one => fun _ _ ↦ true
  | h + 1, .node children => fun r c ↦
      decodeK2Tree (children ⟨r.1 / k ^ h, div_pow_lt_of_lt_pow_succ r.2⟩
                             ⟨c.1 / k ^ h, div_pow_lt_of_lt_pow_succ c.2⟩)
        ⟨r.1 % k ^ h, Nat.mod_lt _ (pow_pos_of_lt_pow_succ r.2)⟩
        ⟨c.1 % k ^ h, Nat.mod_lt _ (pow_pos_of_lt_pow_succ c.2)⟩

/-- Decoding equation for `K2Tree.zero`. -/
@[simp] theorem decodeK2Tree_zero (k h : ℕ) (r c : Fin (k ^ h)) :
    decodeK2Tree (K2Tree.zero (k := k) h) r c = false := by rfl

/-- Decoding equation for `K2Tree.one`. -/
@[simp] theorem decodeK2Tree_one (k : ℕ) (r c : Fin (k ^ 0)) :
    decodeK2Tree (K2Tree.one (k := k)) r c = true := by rfl

/-- Decoding equation for `mkK2Node`. -/
theorem decodeK2Tree_mkK2Node {k h : ℕ} (children : Fin k → Fin k → K2Tree k h)
    (r c : Fin (k ^ (h + 1))) :
    decodeK2Tree (mkK2Node children) r c =
      decodeK2Tree (children ⟨r.1 / k ^ h, div_pow_lt_of_lt_pow_succ r.2⟩
                             ⟨c.1 / k ^ h, div_pow_lt_of_lt_pow_succ c.2⟩)
        ⟨r.1 % k ^ h, Nat.mod_lt _ (pow_pos_of_lt_pow_succ r.2)⟩
        ⟨c.1 % k ^ h, Nat.mod_lt _ (pow_pos_of_lt_pow_succ c.2)⟩ := by
  unfold mkK2Node
  split_ifs with hex
  · rfl
  · push Not at hex
    have hch := hex ⟨r.1 / k ^ h, div_pow_lt_of_lt_pow_succ r.2⟩
      ⟨c.1 / k ^ h, div_pow_lt_of_lt_pow_succ c.2⟩
    have hz : children ⟨r.1 / k ^ h, div_pow_lt_of_lt_pow_succ r.2⟩
        ⟨c.1 / k ^ h, div_pow_lt_of_lt_pow_succ c.2⟩ = .zero h := by
      rw [← K2Tree.isZero_eq_true_iff]
      cases hval : (children _ _).isZero <;> simp [hval] at hch ⊢
    rw [hz]
    rfl

/-- `buildK2Tree M` always satisfies `K2Tree.IsValid`. -/
theorem buildK2Tree_isValid {k : ℕ} :
    ∀ {h : ℕ} (M : BinMatrix (k ^ h) (k ^ h)), (buildK2Tree M).IsValid
  | 0, M => by
      unfold buildK2Tree
      split_ifs <;> trivial
  | _ + 1, M => mkK2Node_isValid _ (fun p q ↦ buildK2Tree_isValid (BinMatrix.submatrix M p q))

/-- Round-trip decoding theorem: `decodeK2Tree (buildK2Tree M) = M`. -/
theorem decodeK2Tree_buildK2Tree {k : ℕ} :
    ∀ {h : ℕ} (M : BinMatrix (k ^ h) (k ^ h)), decodeK2Tree (buildK2Tree M) = M
  | 0, M => by
      funext r c
      have hr : r = ⟨0, by simp⟩ := by ext; exact Nat.lt_one_iff.mp r.2
      have hc : c = ⟨0, by simp⟩ := by ext; exact Nat.lt_one_iff.mp c.2
      subst hr hc
      unfold buildK2Tree
      cases hval : M ⟨0, by simp⟩ ⟨0, by simp⟩ <;> simp only [↓reduceIte,
        Bool.false_eq_true] <;> rfl
  | h + 1, M => by
      funext r c
      unfold buildK2Tree
      rw [decodeK2Tree_mkK2Node, decodeK2Tree_buildK2Tree]
      simp only [BinMatrix.submatrix]
      congr 1 <;> ext <;> simp only [Nat.div_add_mod']

private theorem block_div_fin {k h : ℕ} (p : Fin k) (r : Fin (k ^ h)) :
    (⟨(p.1 * k ^ h + r.1) / k ^ h,
      div_pow_lt_of_lt_pow_succ (block_idx_lt_pow_succ p r)⟩ : Fin k) = p := by
  have hpos : 0 < k ^ h := pow_pos_of_lt_pow_succ (block_idx_lt_pow_succ p r)
  ext
  dsimp only
  rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt r.2, add_zero]

private theorem block_mod_fin {k h : ℕ} (p : Fin k) (r : Fin (k ^ h)) :
    (⟨(p.1 * k ^ h + r.1) % k ^ h,
      Nat.mod_lt _ (pow_pos_of_lt_pow_succ (block_idx_lt_pow_succ p r))⟩ : Fin (k ^ h)) = r := by
  ext
  dsimp only
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.2]

/-- Every valid non-zero `K2Tree` decodes to a matrix containing at least one `true` cell. -/
theorem exists_true_decodeK2Tree_of_isZero_false {k : ℕ} :
    ∀ {h : ℕ} {t : K2Tree k h}, t.IsValid → t.isZero = false →
      ∃ r c, decodeK2Tree t r c = true
  | _, .zero _, _, hz => by simp [K2Tree.isZero] at hz
  | _, .one, _, _ => ⟨⟨0, by simp⟩, ⟨0, by simp⟩, rfl⟩
  | h + 1, .node children, ⟨hvalid, p, q, hne⟩, _ => by
      obtain ⟨r, c, hrc⟩ := exists_true_decodeK2Tree_of_isZero_false (hvalid p q) hne
      refine ⟨⟨p.1 * k ^ h + r.1, block_idx_lt_pow_succ p r⟩,
              ⟨q.1 * k ^ h + c.1, block_idx_lt_pow_succ q c⟩, ?_⟩
      change decodeK2Tree (children ⟨(p.1 * k ^ h + r.1) / k ^ h, _⟩
                                    ⟨(q.1 * k ^ h + c.1) / k ^ h, _⟩)
                          ⟨(p.1 * k ^ h + r.1) % k ^ h, _⟩
                          ⟨(q.1 * k ^ h + c.1) % k ^ h, _⟩ = true
      rw [block_div_fin p r, block_div_fin q c, block_mod_fin p r, block_mod_fin q c, hrc]

/-- Canonical uniqueness theorem: `buildK2Tree (decodeK2Tree t) = t` for every valid `K2Tree`. -/
theorem buildK2Tree_decodeK2Tree {k : ℕ} :
    ∀ {h : ℕ} {t : K2Tree k h}, t.IsValid → buildK2Tree (decodeK2Tree t) = t
  | 0, .zero 0, _ => by rfl
  | 0, .one, _ => by rfl
  | h + 1, .zero _, _ => by
      have hsub : ∀ p q : Fin k,
          BinMatrix.submatrix (decodeK2Tree (K2Tree.zero (k := k) (h + 1))) p q =
            decodeK2Tree (K2Tree.zero (k := k) h) := fun _ _ ↦ rfl
      unfold buildK2Tree mkK2Node
      have hrec : ∀ p q : Fin k,
          buildK2Tree (BinMatrix.submatrix (decodeK2Tree (K2Tree.zero (k := k) (h + 1))) p q) =
            .zero h := fun p q ↦ by
        rw [hsub p q]
        exact buildK2Tree_decodeK2Tree (K2Tree.isValid_zero k h)
      simp [hrec, K2Tree.isZero]
  | h + 1, .node children, ⟨hvalid, p₀, q₀, hne⟩ => by
      have hsub : ∀ p q : Fin k,
          BinMatrix.submatrix (decodeK2Tree (K2Tree.node children)) p q =
            decodeK2Tree (children p q) := by
        intro p q
        funext r c
        change decodeK2Tree (children ⟨(p.1 * k ^ h + r.1) / k ^ h, _⟩
                                      ⟨(q.1 * k ^ h + c.1) / k ^ h, _⟩)
                            ⟨(p.1 * k ^ h + r.1) % k ^ h, _⟩
                            ⟨(q.1 * k ^ h + c.1) % k ^ h, _⟩ =
          decodeK2Tree (children p q) r c
        rw [block_div_fin p r, block_div_fin q c, block_mod_fin p r, block_mod_fin q c]
      have hrec : (fun p q ↦
          buildK2Tree (BinMatrix.submatrix (decodeK2Tree (K2Tree.node children)) p q)) =
          children := by
        funext p q
        rw [hsub p q]
        exact buildK2Tree_decodeK2Tree (hvalid p q)
      unfold buildK2Tree mkK2Node
      rw [hrec]
      simp [show ∃ p q, (children p q).isZero = false from ⟨p₀, q₀, hne⟩]

/-! #### Direct Compressed Neighborhood Queries on `K2Tree` (`main.tex:123-124, 161`) -/

/-- Direct cell query `isRelated(r, c)` on a `K2Tree k h` without decompressing. -/
def k2IsRelated {k : ℕ} : ∀ {h : ℕ}, K2Tree k h → Fin (k ^ h) → Fin (k ^ h) → Bool :=
  decodeK2Tree

/-- `k2IsRelated` agrees identically with `M r c` on `buildK2Tree M`. -/
theorem k2IsRelated_buildK2Tree {k h : ℕ} (M : BinMatrix (k ^ h) (k ^ h))
    (r c : Fin (k ^ h)) : k2IsRelated (buildK2Tree M) r c = M r c := by
  rw [k2IsRelated, decodeK2Tree_buildK2Tree]

/-- Direct successors query on a `K2Tree k h`: returns all columns `c` related to row `r`,
pruning `.zero` subtrees immediately. -/
def k2Successors {k : ℕ} : ∀ {h : ℕ}, K2Tree k h → Fin (k ^ h) → List (Fin (k ^ h))
  | _, .zero _, _ => []
  | _, .one, _ => [⟨0, by simp⟩]
  | h + 1, .node children, r =>
      let p : Fin k := ⟨r.1 / k ^ h, div_pow_lt_of_lt_pow_succ r.2⟩
      let r' : Fin (k ^ h) := ⟨r.1 % k ^ h, Nat.mod_lt _ (pow_pos_of_lt_pow_succ r.2)⟩
      (List.finRange k).flatMap fun q ↦
        (k2Successors (children p q) r').map fun c' ↦
          ⟨q.1 * k ^ h + c'.1, block_idx_lt_pow_succ q c'⟩

/-- Soundness and completeness of `k2Successors`. -/
theorem mem_k2Successors_iff {k : ℕ} :
    ∀ {h : ℕ} (t : K2Tree k h) (r c : Fin (k ^ h)),
      c ∈ k2Successors t r ↔ decodeK2Tree t r c = true
  | _, .zero _, _, _ => by simp [k2Successors]
  | _, .one, _, c => by
      simp only [k2Successors, List.mem_singleton, decodeK2Tree_one, iff_true]
      ext
      exact Nat.lt_one_iff.mp c.2
  | h + 1, .node children, r, c => by
      simp only [k2Successors, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
      constructor
      · rintro ⟨q, c', hc', heq⟩
        have hpos : 0 < k ^ h := pow_pos_of_lt_pow_succ c.2
        have hcq : ⟨c.1 / k ^ h, div_pow_lt_of_lt_pow_succ c.2⟩ = q := by
          ext; dsimp only
          have hv : c.1 = q.1 * k ^ h + c'.1 := congrArg Fin.val heq.symm
          rw [hv, mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt c'.2, add_zero]
        have hcr : ⟨c.1 % k ^ h, Nat.mod_lt _ hpos⟩ = c' := by
          ext; dsimp only
          have hv : c.1 = q.1 * k ^ h + c'.1 := congrArg Fin.val heq.symm
          rw [hv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c'.2]
        have hmem := (mem_k2Successors_iff (children _ q) _ c').mp hc'
        change decodeK2Tree (children _ ⟨c.1 / k ^ h, _⟩) _ ⟨c.1 % k ^ h, _⟩ = true
        rw [hcq, hcr]
        exact hmem
      · intro hdec
        refine ⟨⟨c.1 / k ^ h, div_pow_lt_of_lt_pow_succ c.2⟩,
                ⟨c.1 % k ^ h, Nat.mod_lt _ (pow_pos_of_lt_pow_succ c.2)⟩,
                (mem_k2Successors_iff _ _ _).mpr hdec, ?_⟩
        ext
        exact Nat.div_add_mod' c.1 (k ^ h)

/-- Direct predecessors query on a `K2Tree k h`: returns all rows `r` related to column `c`,
pruning `.zero` subtrees immediately. -/
def k2Predecessors {k : ℕ} : ∀ {h : ℕ}, K2Tree k h → Fin (k ^ h) → List (Fin (k ^ h))
  | _, .zero _, _ => []
  | _, .one, _ => [⟨0, by simp⟩]
  | h + 1, .node children, c =>
      let q : Fin k := ⟨c.1 / k ^ h, div_pow_lt_of_lt_pow_succ c.2⟩
      let c' : Fin (k ^ h) := ⟨c.1 % k ^ h, Nat.mod_lt _ (pow_pos_of_lt_pow_succ c.2)⟩
      (List.finRange k).flatMap fun p ↦
        (k2Predecessors (children p q) c').map fun r' ↦
          ⟨p.1 * k ^ h + r'.1, block_idx_lt_pow_succ p r'⟩

/-- Soundness and completeness of `k2Predecessors`. -/
theorem mem_k2Predecessors_iff {k : ℕ} :
    ∀ {h : ℕ} (t : K2Tree k h) (r c : Fin (k ^ h)),
      r ∈ k2Predecessors t c ↔ decodeK2Tree t r c = true
  | _, .zero _, _, _ => by simp [k2Predecessors]
  | _, .one, r, _ => by
      simp only [k2Predecessors, List.mem_singleton, decodeK2Tree_one, iff_true]
      ext
      exact Nat.lt_one_iff.mp r.2
  | h + 1, .node children, r, c => by
      simp only [k2Predecessors, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
      constructor
      · rintro ⟨p, r', hr', heq⟩
        have hpos : 0 < k ^ h := pow_pos_of_lt_pow_succ r.2
        have hrp : ⟨r.1 / k ^ h, div_pow_lt_of_lt_pow_succ r.2⟩ = p := by
          ext; dsimp only
          have hv : r.1 = p.1 * k ^ h + r'.1 := congrArg Fin.val heq.symm
          rw [hv, mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt r'.2, add_zero]
        have hrr : ⟨r.1 % k ^ h, Nat.mod_lt _ hpos⟩ = r' := by
          ext; dsimp only
          have hv : r.1 = p.1 * k ^ h + r'.1 := congrArg Fin.val heq.symm
          rw [hv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r'.2]
        have hmem := (mem_k2Predecessors_iff (children p _) r' _).mp hr'
        change decodeK2Tree (children ⟨r.1 / k ^ h, _⟩ _) ⟨r.1 % k ^ h, _⟩ _ = true
        rw [hrp, hrr]
        exact hmem
      · intro hdec
        refine ⟨⟨r.1 / k ^ h, div_pow_lt_of_lt_pow_succ r.2⟩,
                ⟨r.1 % k ^ h, Nat.mod_lt _ (pow_pos_of_lt_pow_succ r.2)⟩,
                (mem_k2Predecessors_iff _ _ _).mpr hdec, ?_⟩
        ext
        exact Nat.div_add_mod' r.1 (k ^ h)

/-- Direct rectangular range-neighborhood query on a `K2Tree k h`: prunes `.zero` subtrees and
disjoint submatrix blocks immediately. -/
def k2RangeNeighborhood {k : ℕ} :
    ∀ {h : ℕ}, K2Tree k h → ℕ → ℕ → ℕ → ℕ → List (Fin (k ^ h) × Fin (k ^ h))
  | _, .zero _, _, _, _, _ => []
  | _, .one, r1, r2, c1, c2 =>
      if r1 ≤ 0 ∧ 0 ≤ r2 ∧ c1 ≤ 0 ∧ 0 ≤ c2 then [(⟨0, by simp⟩, ⟨0, by simp⟩)] else []
  | h + 1, .node children, r1, r2, c1, c2 =>
      let s := k ^ h
      (List.finRange k).flatMap fun p ↦
        let rLo := p.1 * s
        let rHi := (p.1 + 1) * s
        if rHi ≤ r1 ∨ r2 < rLo then []
        else
          (List.finRange k).flatMap fun q ↦
            let cLo := q.1 * s
            let cHi := (q.1 + 1) * s
            if cHi ≤ c1 ∨ c2 < cLo then []
            else
              (k2RangeNeighborhood (children p q) (r1 - rLo) (r2 - rLo) (c1 - cLo) (c2 - cLo)).map
                fun pair ↦ (⟨rLo + pair.1.1, block_idx_lt_pow_succ p pair.1⟩,
                            ⟨cLo + pair.2.1, block_idx_lt_pow_succ q pair.2⟩)

/-- Soundness and completeness of `k2RangeNeighborhood`. -/
theorem mem_k2RangeNeighborhood_iff {k : ℕ} :
    ∀ {h : ℕ} (t : K2Tree k h) (r1 r2 c1 c2 : ℕ) (r c : Fin (k ^ h)),
      (r, c) ∈ k2RangeNeighborhood t r1 r2 c1 c2 ↔
        r1 ≤ r.1 ∧ r.1 ≤ r2 ∧ c1 ≤ c.1 ∧ c.1 ≤ c2 ∧ decodeK2Tree t r c = true
  | _, .zero _, _, _, _, _, _, _ => by simp [k2RangeNeighborhood]
  | _, .one, r1, r2, c1, c2, r, c => by
      have hr : r = ⟨0, by simp⟩ := by ext; exact Nat.lt_one_iff.mp r.2
      have hc : c = ⟨0, by simp⟩ := by ext; exact Nat.lt_one_iff.mp c.2
      subst hr hc
      unfold k2RangeNeighborhood
      split_ifs with hcond
      · simp only [hcond, decodeK2Tree, true_and, iff_true]
        exact List.mem_singleton.mpr rfl
      · simp only [List.not_mem_nil, false_iff]
        rintro ⟨hr1, hr2, hc1, hc2, _⟩
        exact hcond ⟨hr1, hr2, hc1, hc2⟩
  | h + 1, .node children, r1, r2, c1, c2, r, c => by
      simp only [k2RangeNeighborhood, List.mem_flatMap, List.mem_finRange, true_and]
      constructor
      · rintro ⟨p, hp⟩
        split_ifs at hp with hrout
        · simp at hp
        · simp only [List.mem_flatMap, List.mem_finRange, true_and] at hp
          rcases hp with ⟨q, hq⟩
          split_ifs at hq with hcout
          · simp at hq
          · simp only [List.mem_map, Prod.mk.injEq] at hq
            rcases hq with ⟨⟨r', c'⟩, hmem, hr_eq, hc_eq⟩
            have hsub := (mem_k2RangeNeighborhood_iff (children p q) _ _ _ _ r' c').mp hmem
            have hpos : 0 < k ^ h := pow_pos_of_lt_pow_succ r.2
            have hrval : r.1 = p.1 * k ^ h + r'.1 := congrArg Fin.val hr_eq.symm
            have hcval : c.1 = q.1 * k ^ h + c'.1 := congrArg Fin.val hc_eq.symm
            have hrp : ⟨r.1 / k ^ h, div_pow_lt_of_lt_pow_succ r.2⟩ = p := by
              ext; dsimp only
              rw [hrval, mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt r'.2, add_zero]
            have hrr : ⟨r.1 % k ^ h, Nat.mod_lt _ hpos⟩ = r' := by
              ext; dsimp only
              rw [hrval, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r'.2]
            have hcq : ⟨c.1 / k ^ h, div_pow_lt_of_lt_pow_succ c.2⟩ = q := by
              ext; dsimp only
              rw [hcval, mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt c'.2, add_zero]
            have hcr : ⟨c.1 % k ^ h, Nat.mod_lt _ hpos⟩ = c' := by
              ext; dsimp only
              rw [hcval, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c'.2]
            refine ⟨by omega, by omega, by omega, by omega, ?_⟩
            change decodeK2Tree (children ⟨r.1 / k ^ h, _⟩ ⟨c.1 / k ^ h, _⟩)
              ⟨r.1 % k ^ h, _⟩ ⟨c.1 % k ^ h, _⟩ = true
            rw [hrp, hcq, hrr, hcr]
            exact hsub.2.2.2.2
      · rintro ⟨hr1, hr2, hc1, hc2, hdec⟩
        set p : Fin k := ⟨r.1 / k ^ h, div_pow_lt_of_lt_pow_succ r.2⟩
        set q : Fin k := ⟨c.1 / k ^ h, div_pow_lt_of_lt_pow_succ c.2⟩
        set r' : Fin (k ^ h) := ⟨r.1 % k ^ h, Nat.mod_lt _ (pow_pos_of_lt_pow_succ r.2)⟩
        set c' : Fin (k ^ h) := ⟨c.1 % k ^ h, Nat.mod_lt _ (pow_pos_of_lt_pow_succ c.2)⟩
        have hr_eq : p.1 * k ^ h + r'.1 = r.1 := Nat.div_add_mod' r.1 (k ^ h)
        have hc_eq : q.1 * k ^ h + c'.1 = c.1 := Nat.div_add_mod' c.1 (k ^ h)
        have hrout : ¬ ((p.1 + 1) * k ^ h ≤ r1 ∨ r2 < p.1 * k ^ h) := by
          have hlt : r.1 < (p.1 + 1) * k ^ h := by
            rw [Nat.succ_mul]; have := r'.2; omega
          omega
        have hcout : ¬ ((q.1 + 1) * k ^ h ≤ c1 ∨ c2 < q.1 * k ^ h) := by
          have hlt : c.1 < (q.1 + 1) * k ^ h := by
            rw [Nat.succ_mul]; have := c'.2; omega
          omega
        refine ⟨p, ?_⟩
        simp only [hrout, ↓reduceIte, List.mem_flatMap, List.mem_finRange, true_and]
        refine ⟨q, ?_⟩
        simp only [hcout, ↓reduceIte, List.mem_map, Prod.mk.injEq]
        refine ⟨(r', c'), (mem_k2RangeNeighborhood_iff (children p q) _ _ _ _ r' c').mpr
          ⟨by omega, by omega, by omega, by omega, hdec⟩, ?_, ?_⟩
        · ext; exact hr_eq
        · ext; exact hc_eq

/-! #### Direct Compressed Set Operations on `K2Tree` (`main.tex:123-124, 162-163`) -/

/-- Direct union of two `K2Tree k h` instances. -/
def k2Union {k : ℕ} : ∀ {h : ℕ}, K2Tree k h → K2Tree k h → K2Tree k h
  | _, .zero _, t₂ => t₂
  | _, t₁, .zero _ => t₁
  | _, .one, .one => .one
  | _, .node c₁, .node c₂ => mkK2Node (fun p q ↦ k2Union (c₁ p q) (c₂ p q))

/-- Direct intersection of two `K2Tree k h` instances. -/
def k2Inter {k : ℕ} : ∀ {h : ℕ}, K2Tree k h → K2Tree k h → K2Tree k h
  | h, .zero _, _ => .zero h
  | h, _, .zero _ => .zero h
  | _, .one, .one => .one
  | _, .node c₁, .node c₂ => mkK2Node (fun p q ↦ k2Inter (c₁ p q) (c₂ p q))

/-- Direct set difference `t₁ \ t₂` of two `K2Tree k h` instances. -/
def k2Diff {k : ℕ} : ∀ {h : ℕ}, K2Tree k h → K2Tree k h → K2Tree k h
  | h, .zero _, _ => .zero h
  | _, t₁, .zero _ => t₁
  | _, .one, .one => .zero 0
  | _, .node c₁, .node c₂ => mkK2Node (fun p q ↦ k2Diff (c₁ p q) (c₂ p q))

/-- Direct symmetric difference of two `K2Tree k h` instances. -/
def k2SymmDiff {k : ℕ} : ∀ {h : ℕ}, K2Tree k h → K2Tree k h → K2Tree k h
  | _, .zero _, t₂ => t₂
  | _, t₁, .zero _ => t₁
  | _, .one, .one => .zero 0
  | _, .node c₁, .node c₂ => mkK2Node (fun p q ↦ k2SymmDiff (c₁ p q) (c₂ p q))

/-- `k2Union` preserves `K2Tree.IsValid`. -/
theorem k2Union_isValid {k : ℕ} :
    ∀ {h : ℕ} {t₁ t₂ : K2Tree k h}, t₁.IsValid → t₂.IsValid → (k2Union t₁ t₂).IsValid
  | _, .zero _, _, _, h₂ => h₂
  | _, .one, .zero _, h₁, _ => h₁
  | _, .node _, .zero _, h₁, _ => h₁
  | _, .one, .one, _, _ => trivial
  | _, .node _, .node _, h₁,
    h₂ => mkK2Node_isValid _ (fun p q ↦ k2Union_isValid (h₁.1 p q) (h₂.1 p q))

/-- `k2Inter` preserves `K2Tree.IsValid`. -/
theorem k2Inter_isValid {k : ℕ} :
    ∀ {h : ℕ} {t₁ t₂ : K2Tree k h}, t₁.IsValid → t₂.IsValid → (k2Inter t₁ t₂).IsValid
  | _, .zero _, _, _, _ => trivial
  | _, .one, .zero _, _, _ => trivial
  | _, .node _, .zero _, _, _ => trivial
  | _, .one, .one, _, _ => trivial
  | _, .node _, .node _, h₁,
    h₂ => mkK2Node_isValid _ (fun p q ↦ k2Inter_isValid (h₁.1 p q) (h₂.1 p q))

/-- `k2Diff` preserves `K2Tree.IsValid`. -/
theorem k2Diff_isValid {k : ℕ} :
    ∀ {h : ℕ} {t₁ t₂ : K2Tree k h}, t₁.IsValid → t₂.IsValid → (k2Diff t₁ t₂).IsValid
  | _, .zero _, _, _, _ => trivial
  | _, .one, .zero _, h₁, _ => h₁
  | _, .node _, .zero _, h₁, _ => h₁
  | _, .one, .one, _, _ => trivial
  | _, .node _, .node _, h₁,
    h₂ => mkK2Node_isValid _ (fun p q ↦ k2Diff_isValid (h₁.1 p q) (h₂.1 p q))

/-- `k2SymmDiff` preserves `K2Tree.IsValid`. -/
theorem k2SymmDiff_isValid {k : ℕ} :
    ∀ {h : ℕ} {t₁ t₂ : K2Tree k h}, t₁.IsValid → t₂.IsValid → (k2SymmDiff t₁ t₂).IsValid
  | _, .zero _, _, _, h₂ => h₂
  | _, .one, .zero _, h₁, _ => h₁
  | _, .node _, .zero _, h₁, _ => h₁
  | _, .one, .one, _, _ => trivial
  | _, .node _, .node _, h₁, h₂ =>
      mkK2Node_isValid _ (fun p q ↦ k2SymmDiff_isValid (h₁.1 p q) (h₂.1 p q))

/-- Correctness of direct `k2Union`. -/
theorem decodeK2Tree_k2Union {k : ℕ} :
    ∀ {h : ℕ} (t₁ t₂ : K2Tree k h),
      decodeK2Tree (k2Union t₁ t₂) = BinMatrix.matUnion (decodeK2Tree t₁) (decodeK2Tree t₂)
  | _, .zero _, t₂ => by funext r c; simp [k2Union, BinMatrix.matUnion]
  | _, .one, .zero _ => by funext r c; rfl
  | _, .node _, .zero _ => by funext r c; simp [k2Union, BinMatrix.matUnion]
  | _, .one, .one => by funext r c; rfl
  | _, .node c₁, .node c₂ => by
      funext r c
      simp only [k2Union, decodeK2Tree_mkK2Node, decodeK2Tree_k2Union]
      rfl

/-- Correctness of direct `k2Inter`. -/
theorem decodeK2Tree_k2Inter {k : ℕ} :
    ∀ {h : ℕ} (t₁ t₂ : K2Tree k h),
      decodeK2Tree (k2Inter t₁ t₂) = BinMatrix.matInter (decodeK2Tree t₁) (decodeK2Tree t₂)
  | _, .zero _, _ => by funext r c; simp [k2Inter, BinMatrix.matInter]
  | _, .one, .zero _ => by funext r c; rfl
  | _, .node _, .zero _ => by funext r c; simp [k2Inter, BinMatrix.matInter]
  | _, .one, .one => by funext r c; rfl
  | _, .node c₁, .node c₂ => by
      funext r c
      simp only [k2Inter, decodeK2Tree_mkK2Node, decodeK2Tree_k2Inter]
      rfl

/-- Correctness of direct `k2Diff`. -/
theorem decodeK2Tree_k2Diff {k : ℕ} :
    ∀ {h : ℕ} (t₁ t₂ : K2Tree k h),
      decodeK2Tree (k2Diff t₁ t₂) = BinMatrix.matDiff (decodeK2Tree t₁) (decodeK2Tree t₂)
  | _, .zero _, _ => by funext r c; simp [k2Diff, BinMatrix.matDiff]
  | _, .one, .zero _ => by funext r c; rfl
  | _, .node _, .zero _ => by funext r c; simp [k2Diff, BinMatrix.matDiff]
  | _, .one, .one => by funext r c; rfl
  | _, .node c₁, .node c₂ => by
      funext r c
      simp only [k2Diff, decodeK2Tree_mkK2Node, decodeK2Tree_k2Diff]
      rfl

/-- Correctness of direct `k2SymmDiff`. -/
theorem decodeK2Tree_k2SymmDiff {k : ℕ} :
    ∀ {h : ℕ} (t₁ t₂ : K2Tree k h),
      decodeK2Tree (k2SymmDiff t₁ t₂) = BinMatrix.matSymmDiff (decodeK2Tree t₁) (decodeK2Tree t₂)
  | _, .zero _, _ => by funext r c; simp [k2SymmDiff, BinMatrix.matSymmDiff]
  | _, .one, .zero _ => by funext r c; rfl
  | _, .node _, .zero _ => by funext r c; simp [k2SymmDiff, BinMatrix.matSymmDiff]
  | _, .one, .one => by funext r c; rfl
  | _, .node c₁, .node c₂ => by
      funext r c
      simp only [k2SymmDiff, decodeK2Tree_mkK2Node, decodeK2Tree_k2SymmDiff]
      rfl

/-- Total number of nodes in a `K2Tree k h`. -/
def K2Tree.nodeCount {k : ℕ} : ∀ {h : ℕ}, K2Tree k h → ℕ
  | _, .zero _ => 1
  | _, .one => 1
  | _, .node children => 1 + ∑ p : Fin k, ∑ q : Fin k, (children p q).nodeCount

/-! ### Section 2.1: $k^2$-tree1 (`main.tex:154-163`) -/

/-- Conceptual $k^2$-tree1 of arity $k$ and height $h$ (`main.tex:154-158`): collapses both
uniform-`0` and uniform-`1` submatrices into a single leaf `.uniform h b`, recursing only on
mixed submatrices. -/
inductive K2Tree1 (k : ℕ) : ℕ → Type where
  /-- Uniform submatrix at height `h` filled entirely with `b`. -/
  | uniform (h : ℕ) (b : Bool) : K2Tree1 k h
  /-- Mixed internal node at height `h + 1` with `k × k` child subtrees. -/
  | mixed {h : ℕ} (children : Fin k → Fin k → K2Tree1 k h) : K2Tree1 k (h + 1)

/-- Test whether a `K2Tree1` node is the uniform leaf with value `b`. -/
@[expose] def K2Tree1.isUniform {k : ℕ} (b : Bool) : ∀ {h : ℕ}, K2Tree1 k h → Bool
  | _, .uniform _ b' => b == b'
  | _, .mixed _ => false

/-- Characterization of `K2Tree1.isUniform b t = true`. -/
theorem K2Tree1.isUniform_eq_true_iff {k h : ℕ} (b : Bool) (t : K2Tree1 k h) :
    t.isUniform b = true ↔ t = .uniform h b := by
  cases t with
  | uniform _ b' => cases b <;> cases b' <;> simp [K2Tree1.isUniform]
  | mixed _ => simp [K2Tree1.isUniform]

/-- Structural minimality invariant of a canonical $k^2$-tree1 (`main.tex:155-158`): every mixed
node has valid children and is neither uniformly `false` nor uniformly `true`. -/
def K2Tree1.IsValid {k : ℕ} : ∀ {h : ℕ}, K2Tree1 k h → Prop
  | _, .uniform _ _ => True
  | _, .mixed children =>
      (∀ p q, (children p q).IsValid) ∧
      (∃ p q, (children p q).isUniform false = false) ∧
      (∃ p q, (children p q).isUniform true = false)

/-- Validity of `K2Tree1.uniform` is always satisfied. -/
@[simp] theorem K2Tree1.isValid_uniform (k h : ℕ) (b : Bool) :
    (K2Tree1.uniform (k := k) h b).IsValid := by
  trivial

/-- Smart node constructor collapsing uniformly `false` or uniformly `true` child grids into
`.uniform (h + 1) b`. -/
def mkK2Tree1Node {k h : ℕ} (children : Fin k → Fin k → K2Tree1 k h) : K2Tree1 k (h + 1) :=
  if ∀ p q : Fin k, (children p q).isUniform false = true then .uniform (h + 1) false
  else if ∀ p q : Fin k, (children p q).isUniform true = true then .uniform (h + 1) true
  else .mixed children

/-- `mkK2Tree1Node` preserves `K2Tree1.IsValid`. -/
theorem mkK2Tree1Node_isValid {k h : ℕ} (children : Fin k → Fin k → K2Tree1 k h)
    (hvalid : ∀ p q, (children p q).IsValid) : (mkK2Tree1Node children).IsValid := by
  unfold mkK2Tree1Node
  split_ifs with h0 h1
  · trivial
  · trivial
  · refine ⟨hvalid, ?_, ?_⟩
    · push Not at h0
      rcases h0 with ⟨p, q, hne⟩
      exact ⟨p, q, Bool.eq_false_iff.mpr hne⟩
    · push Not at h1
      rcases h1 with ⟨p, q, hne⟩
      exact ⟨p, q, Bool.eq_false_iff.mpr hne⟩

/-- Canonical construction of a `K2Tree1 k h` from a $k^h \times k^h$ binary matrix
(`main.tex:154-158`). -/
def buildK2Tree1 {k : ℕ} : ∀ {h : ℕ}, BinMatrix (k ^ h) (k ^ h) → K2Tree1 k h
  | 0, M => .uniform 0 (M ⟨0, by simp⟩ ⟨0, by simp⟩)
  | _ + 1, M => mkK2Tree1Node (fun p q ↦ buildK2Tree1 (BinMatrix.submatrix M p q))

/-- Decode a `K2Tree1 k h` back to its $k^h \times k^h$ binary matrix. -/
def decodeK2Tree1 {k : ℕ} : ∀ {h : ℕ}, K2Tree1 k h → BinMatrix (k ^ h) (k ^ h)
  | _, .uniform _ b => fun _ _ ↦ b
  | h + 1, .mixed children => fun r c ↦
      decodeK2Tree1 (children ⟨r.1 / k ^ h, div_pow_lt_of_lt_pow_succ r.2⟩
                              ⟨c.1 / k ^ h, div_pow_lt_of_lt_pow_succ c.2⟩)
        ⟨r.1 % k ^ h, Nat.mod_lt _ (pow_pos_of_lt_pow_succ r.2)⟩
        ⟨c.1 % k ^ h, Nat.mod_lt _ (pow_pos_of_lt_pow_succ c.2)⟩

/-- Decoding equation for `K2Tree1.uniform`. -/
@[simp] theorem decodeK2Tree1_uniform (k h : ℕ) (b : Bool) (r c : Fin (k ^ h)) :
    decodeK2Tree1 (K2Tree1.uniform (k := k) h b) r c = b := by rfl

/-- Decoding equation for `mkK2Tree1Node`. -/
theorem decodeK2Tree1_mkK2Tree1Node {k h : ℕ} (children : Fin k → Fin k → K2Tree1 k h)
    (r c : Fin (k ^ (h + 1))) :
    decodeK2Tree1 (mkK2Tree1Node children) r c =
      decodeK2Tree1 (children ⟨r.1 / k ^ h, div_pow_lt_of_lt_pow_succ r.2⟩
                              ⟨c.1 / k ^ h, div_pow_lt_of_lt_pow_succ c.2⟩)
        ⟨r.1 % k ^ h, Nat.mod_lt _ (pow_pos_of_lt_pow_succ r.2)⟩
        ⟨c.1 % k ^ h, Nat.mod_lt _ (pow_pos_of_lt_pow_succ c.2)⟩ := by
  unfold mkK2Tree1Node
  split_ifs with h0 h1
  · have hz := (K2Tree1.isUniform_eq_true_iff false _).mp
      (h0 ⟨r.1 / k ^ h, div_pow_lt_of_lt_pow_succ r.2⟩
          ⟨c.1 / k ^ h, div_pow_lt_of_lt_pow_succ c.2⟩)
    rw [hz]; rfl
  · have ho := (K2Tree1.isUniform_eq_true_iff true _).mp
      (h1 ⟨r.1 / k ^ h, div_pow_lt_of_lt_pow_succ r.2⟩
          ⟨c.1 / k ^ h, div_pow_lt_of_lt_pow_succ c.2⟩)
    rw [ho]; rfl
  · rfl

/-- `buildK2Tree1 M` always satisfies `K2Tree1.IsValid`. -/
theorem buildK2Tree1_isValid {k : ℕ} :
    ∀ {h : ℕ} (M : BinMatrix (k ^ h) (k ^ h)), (buildK2Tree1 M).IsValid
  | 0, _ => trivial
  | _ + 1, M => mkK2Tree1Node_isValid _ (fun p q ↦ buildK2Tree1_isValid (BinMatrix.submatrix M p q))

/-- Round-trip decoding theorem: `decodeK2Tree1 (buildK2Tree1 M) = M`. -/
theorem decodeK2Tree1_buildK2Tree1 {k : ℕ} :
    ∀ {h : ℕ} (M : BinMatrix (k ^ h) (k ^ h)), decodeK2Tree1 (buildK2Tree1 M) = M
  | 0, M => by
      funext r c
      have hr : r = ⟨0, by simp⟩ := by ext; exact Nat.lt_one_iff.mp r.2
      have hc : c = ⟨0, by simp⟩ := by ext; exact Nat.lt_one_iff.mp c.2
      subst hr hc
      rfl
  | h + 1, M => by
      funext r c
      unfold buildK2Tree1
      rw [decodeK2Tree1_mkK2Tree1Node, decodeK2Tree1_buildK2Tree1]
      simp only [BinMatrix.submatrix]
      congr 1 <;> ext <;> simp only [Nat.div_add_mod']

/-- Canonical uniqueness theorem: `buildK2Tree1 (decodeK2Tree1 t) = t` for every valid `K2Tree1`
(for `k > 0`, since an empty $0 \times 0$ matrix has identical all-`0` and all-`1` encodings). -/
theorem buildK2Tree1_decodeK2Tree1 {k : ℕ} (hk : 0 < k) :
    ∀ {h : ℕ} {t : K2Tree1 k h}, t.IsValid → buildK2Tree1 (decodeK2Tree1 t) = t
  | 0, .uniform 0 _, _ => by rfl
  | h + 1, .uniform _ b, _ => by
      have hsub : ∀ p q : Fin k,
          BinMatrix.submatrix (decodeK2Tree1 (K2Tree1.uniform (k := k) (h + 1) b)) p q =
            decodeK2Tree1 (K2Tree1.uniform (k := k) h b) := fun _ _ ↦ rfl
      have hrec : ∀ p q : Fin k,
          buildK2Tree1
            (BinMatrix.submatrix (decodeK2Tree1 (K2Tree1.uniform (k := k) (h + 1) b)) p q) =
            .uniform h b := fun p q ↦ by
        rw [hsub p q]
        exact buildK2Tree1_decodeK2Tree1 hk (K2Tree1.isValid_uniform k h b)
      unfold buildK2Tree1 mkK2Tree1Node
      cases b with
      | false =>
        simp [hrec, K2Tree1.isUniform]
      | true =>
        have hne : ¬ ∀ p q : Fin k,
            (buildK2Tree1 (BinMatrix.submatrix
              (decodeK2Tree1 (K2Tree1.uniform (k := k) (h + 1) true)) p q)).isUniform false =
              true := by
          intro hall
          have h0 := hall ⟨0, hk⟩ ⟨0, hk⟩
          rw [hrec] at h0
          simp [K2Tree1.isUniform] at h0
        simp only [hne, ↓reduceIte]
        simp [hrec, K2Tree1.isUniform]
  | h + 1, .mixed children, ⟨hvalid, ⟨p₀, q₀, hne0⟩, ⟨p₁, q₁, hne1⟩⟩ => by
      have hsub : ∀ p q : Fin k,
          BinMatrix.submatrix (decodeK2Tree1 (K2Tree1.mixed children)) p q =
            decodeK2Tree1 (children p q) := by
        intro p q
        funext r c
        change decodeK2Tree1 (children ⟨(p.1 * k ^ h + r.1) / k ^ h, _⟩
                                       ⟨(q.1 * k ^ h + c.1) / k ^ h, _⟩)
                             ⟨(p.1 * k ^ h + r.1) % k ^ h, _⟩
                             ⟨(q.1 * k ^ h + c.1) % k ^ h, _⟩ =
          decodeK2Tree1 (children p q) r c
        rw [block_div_fin p r, block_div_fin q c, block_mod_fin p r, block_mod_fin q c]
      have hrec : (fun p q ↦
          buildK2Tree1 (BinMatrix.submatrix (decodeK2Tree1 (K2Tree1.mixed children)) p q)) =
          children := by
        funext p q
        rw [hsub p q]
        exact buildK2Tree1_decodeK2Tree1 hk (hvalid p q)
      unfold buildK2Tree1 mkK2Tree1Node
      rw [hrec]
      have h0 : ¬ ∀ p q : Fin k, (children p q).isUniform false = true := by
        intro hall; have := hall p₀ q₀; rw [hne0] at this; exact Bool.noConfusion this
      have h1 : ¬ ∀ p q : Fin k, (children p q).isUniform true = true := by
        intro hall; have := hall p₁ q₁; rw [hne1] at this; exact Bool.noConfusion this
      simp only [h0, h1, ↓reduceIte]

/-! #### Direct Compressed Queries and Set Operations on `K2Tree1` -/

/-- Direct cell query `isRelated(r, c)` on a `K2Tree1 k h`. -/
def k2Tree1IsRelated {k : ℕ} : ∀ {h : ℕ}, K2Tree1 k h → Fin (k ^ h) → Fin (k ^ h) → Bool :=
  decodeK2Tree1

/-- `k2Tree1IsRelated` agrees identically with `M r c` on `buildK2Tree1 M`. -/
theorem k2Tree1IsRelated_buildK2Tree1 {k h : ℕ} (M : BinMatrix (k ^ h) (k ^ h))
    (r c : Fin (k ^ h)) : k2Tree1IsRelated (buildK2Tree1 M) r c = M r c := by
  rw [k2Tree1IsRelated, decodeK2Tree1_buildK2Tree1]

/-- Direct successors query on a `K2Tree1 k h`: returns `[]` on uniform-`0` and all columns on
uniform-`1` without decompressing subtrees. -/
def k2Tree1Successors {k : ℕ} : ∀ {h : ℕ}, K2Tree1 k h → Fin (k ^ h) → List (Fin (k ^ h))
  | _, .uniform _ false, _ => []
  | h, .uniform _ true, _ => List.finRange (k ^ h)
  | h + 1, .mixed children, r =>
      let p : Fin k := ⟨r.1 / k ^ h, div_pow_lt_of_lt_pow_succ r.2⟩
      let r' : Fin (k ^ h) := ⟨r.1 % k ^ h, Nat.mod_lt _ (pow_pos_of_lt_pow_succ r.2)⟩
      (List.finRange k).flatMap fun q ↦
        (k2Tree1Successors (children p q) r').map fun c' ↦
          ⟨q.1 * k ^ h + c'.1, block_idx_lt_pow_succ q c'⟩

/-- Soundness and completeness of `k2Tree1Successors`. -/
theorem mem_k2Tree1Successors_iff {k : ℕ} :
    ∀ {h : ℕ} (t : K2Tree1 k h) (r c : Fin (k ^ h)),
      c ∈ k2Tree1Successors t r ↔ decodeK2Tree1 t r c = true
  | _, .uniform _ false, _, _ => by simp [k2Tree1Successors]
  | _, .uniform _ true, _, _ => by simp [k2Tree1Successors]
  | h + 1, .mixed children, r, c => by
      simp only [k2Tree1Successors, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
      constructor
      · rintro ⟨q, c', hc', heq⟩
        have hpos : 0 < k ^ h := pow_pos_of_lt_pow_succ c.2
        have hcq : ⟨c.1 / k ^ h, div_pow_lt_of_lt_pow_succ c.2⟩ = q := by
          ext; dsimp only
          have hv : c.1 = q.1 * k ^ h + c'.1 := congrArg Fin.val heq.symm
          rw [hv, mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt c'.2, add_zero]
        have hcr : ⟨c.1 % k ^ h, Nat.mod_lt _ hpos⟩ = c' := by
          ext; dsimp only
          have hv : c.1 = q.1 * k ^ h + c'.1 := congrArg Fin.val heq.symm
          rw [hv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c'.2]
        have hmem := (mem_k2Tree1Successors_iff (children _ q) _ c').mp hc'
        change decodeK2Tree1 (children _ ⟨c.1 / k ^ h, _⟩) _ ⟨c.1 % k ^ h, _⟩ = true
        rw [hcq, hcr]
        exact hmem
      · intro hdec
        refine ⟨⟨c.1 / k ^ h, div_pow_lt_of_lt_pow_succ c.2⟩,
                ⟨c.1 % k ^ h, Nat.mod_lt _ (pow_pos_of_lt_pow_succ c.2)⟩,
                (mem_k2Tree1Successors_iff _ _ _).mpr hdec, ?_⟩
        ext
        exact Nat.div_add_mod' c.1 (k ^ h)

/-- Direct predecessors query on a `K2Tree1 k h`. -/
def k2Tree1Predecessors {k : ℕ} : ∀ {h : ℕ}, K2Tree1 k h → Fin (k ^ h) → List (Fin (k ^ h))
  | _, .uniform _ false, _ => []
  | h, .uniform _ true, _ => List.finRange (k ^ h)
  | h + 1, .mixed children, c =>
      let q : Fin k := ⟨c.1 / k ^ h, div_pow_lt_of_lt_pow_succ c.2⟩
      let c' : Fin (k ^ h) := ⟨c.1 % k ^ h, Nat.mod_lt _ (pow_pos_of_lt_pow_succ c.2)⟩
      (List.finRange k).flatMap fun p ↦
        (k2Tree1Predecessors (children p q) c').map fun r' ↦
          ⟨p.1 * k ^ h + r'.1, block_idx_lt_pow_succ p r'⟩

/-- Soundness and completeness of `k2Tree1Predecessors`. -/
theorem mem_k2Tree1Predecessors_iff {k : ℕ} :
    ∀ {h : ℕ} (t : K2Tree1 k h) (r c : Fin (k ^ h)),
      r ∈ k2Tree1Predecessors t c ↔ decodeK2Tree1 t r c = true
  | _, .uniform _ false, _, _ => by simp [k2Tree1Predecessors]
  | _, .uniform _ true, _, _ => by simp [k2Tree1Predecessors]
  | h + 1, .mixed children, r, c => by
      simp only [k2Tree1Predecessors, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
      constructor
      · rintro ⟨p, r', hr', heq⟩
        have hpos : 0 < k ^ h := pow_pos_of_lt_pow_succ r.2
        have hrp : ⟨r.1 / k ^ h, div_pow_lt_of_lt_pow_succ r.2⟩ = p := by
          ext; dsimp only
          have hv : r.1 = p.1 * k ^ h + r'.1 := congrArg Fin.val heq.symm
          rw [hv, mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt r'.2, add_zero]
        have hrr : ⟨r.1 % k ^ h, Nat.mod_lt _ hpos⟩ = r' := by
          ext; dsimp only
          have hv : r.1 = p.1 * k ^ h + r'.1 := congrArg Fin.val heq.symm
          rw [hv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r'.2]
        have hmem := (mem_k2Tree1Predecessors_iff (children p _) r' _).mp hr'
        change decodeK2Tree1 (children ⟨r.1 / k ^ h, _⟩ _) ⟨r.1 % k ^ h, _⟩ _ = true
        rw [hrp, hrr]
        exact hmem
      · intro hdec
        refine ⟨⟨r.1 / k ^ h, div_pow_lt_of_lt_pow_succ r.2⟩,
                ⟨r.1 % k ^ h, Nat.mod_lt _ (pow_pos_of_lt_pow_succ r.2)⟩,
                (mem_k2Tree1Predecessors_iff _ _ _).mpr hdec, ?_⟩
        ext
        exact Nat.div_add_mod' r.1 (k ^ h)

/-- Direct rectangular range-neighborhood query on a `K2Tree1 k h`. -/
def k2Tree1RangeNeighborhood {k : ℕ} :
    ∀ {h : ℕ}, K2Tree1 k h → ℕ → ℕ → ℕ → ℕ → List (Fin (k ^ h) × Fin (k ^ h))
  | _, .uniform _ false, _, _, _, _ => []
  | h, .uniform _ true, r1, r2, c1, c2 =>
      ((List.finRange (k ^ h)).filter fun r ↦ decide (r1 ≤ r.1 ∧ r.1 ≤ r2)).flatMap fun r ↦
        ((List.finRange (k ^ h)).filter fun c ↦ decide (c1 ≤ c.1 ∧ c.1 ≤ c2)).map fun c ↦ (r, c)
  | h + 1, .mixed children, r1, r2, c1, c2 =>
      let s := k ^ h
      (List.finRange k).flatMap fun p ↦
        let rLo := p.1 * s
        let rHi := (p.1 + 1) * s
        if rHi ≤ r1 ∨ r2 < rLo then []
        else
          (List.finRange k).flatMap fun q ↦
            let cLo := q.1 * s
            let cHi := (q.1 + 1) * s
            if cHi ≤ c1 ∨ c2 < cLo then []
            else
              (k2Tree1RangeNeighborhood (children p q)
                (r1 - rLo) (r2 - rLo) (c1 - cLo) (c2 - cLo)).map
                fun pair ↦ (⟨rLo + pair.1.1, block_idx_lt_pow_succ p pair.1⟩,
                            ⟨cLo + pair.2.1, block_idx_lt_pow_succ q pair.2⟩)

/-- Soundness and completeness of `k2Tree1RangeNeighborhood`. -/
theorem mem_k2Tree1RangeNeighborhood_iff {k : ℕ} :
    ∀ {h : ℕ} (t : K2Tree1 k h) (r1 r2 c1 c2 : ℕ) (r c : Fin (k ^ h)),
      (r, c) ∈ k2Tree1RangeNeighborhood t r1 r2 c1 c2 ↔
        r1 ≤ r.1 ∧ r.1 ≤ r2 ∧ c1 ≤ c.1 ∧ c.1 ≤ c2 ∧ decodeK2Tree1 t r c = true
  | _, .uniform _ false, _, _, _, _, _, _ => by simp [k2Tree1RangeNeighborhood]
  | _, .uniform _ true, r1, r2, c1, c2, r, c => by
      simp only [k2Tree1RangeNeighborhood, List.mem_flatMap, List.mem_filter, List.mem_finRange,
        true_and, decide_eq_true_eq, List.mem_map, Prod.mk.injEq, decodeK2Tree1_uniform, and_true]
      constructor
      · rintro ⟨r', hr', c', hc', rfl, rfl⟩
        exact ⟨hr'.1, hr'.2, hc'.1, hc'.2⟩
      · rintro ⟨hr1, hr2, hc1, hc2⟩
        exact ⟨r, ⟨hr1, hr2⟩, c, ⟨hc1, hc2⟩, rfl, rfl⟩
  | h + 1, .mixed children, r1, r2, c1, c2, r, c => by
      simp only [k2Tree1RangeNeighborhood, List.mem_flatMap, List.mem_finRange, true_and]
      constructor
      · rintro ⟨p, hp⟩
        split_ifs at hp with hrout
        · simp at hp
        · simp only [List.mem_flatMap, List.mem_finRange, true_and] at hp
          rcases hp with ⟨q, hq⟩
          split_ifs at hq with hcout
          · simp at hq
          · simp only [List.mem_map, Prod.mk.injEq] at hq
            rcases hq with ⟨⟨r', c'⟩, hmem, hr_eq, hc_eq⟩
            have hsub := (mem_k2Tree1RangeNeighborhood_iff (children p q) _ _ _ _ r' c').mp hmem
            have hpos : 0 < k ^ h := pow_pos_of_lt_pow_succ r.2
            have hrval : r.1 = p.1 * k ^ h + r'.1 := congrArg Fin.val hr_eq.symm
            have hcval : c.1 = q.1 * k ^ h + c'.1 := congrArg Fin.val hc_eq.symm
            have hrp : ⟨r.1 / k ^ h, div_pow_lt_of_lt_pow_succ r.2⟩ = p := by
              ext; dsimp only
              rw [hrval, mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt r'.2, add_zero]
            have hrr : ⟨r.1 % k ^ h, Nat.mod_lt _ hpos⟩ = r' := by
              ext; dsimp only
              rw [hrval, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r'.2]
            have hcq : ⟨c.1 / k ^ h, div_pow_lt_of_lt_pow_succ c.2⟩ = q := by
              ext; dsimp only
              rw [hcval, mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt c'.2, add_zero]
            have hcr : ⟨c.1 % k ^ h, Nat.mod_lt _ hpos⟩ = c' := by
              ext; dsimp only
              rw [hcval, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c'.2]
            refine ⟨by omega, by omega, by omega, by omega, ?_⟩
            change decodeK2Tree1 (children ⟨r.1 / k ^ h, _⟩ ⟨c.1 / k ^ h, _⟩)
              ⟨r.1 % k ^ h, _⟩ ⟨c.1 % k ^ h, _⟩ = true
            rw [hrp, hcq, hrr, hcr]
            exact hsub.2.2.2.2
      · rintro ⟨hr1, hr2, hc1, hc2, hdec⟩
        set p : Fin k := ⟨r.1 / k ^ h, div_pow_lt_of_lt_pow_succ r.2⟩
        set q : Fin k := ⟨c.1 / k ^ h, div_pow_lt_of_lt_pow_succ c.2⟩
        set r' : Fin (k ^ h) := ⟨r.1 % k ^ h, Nat.mod_lt _ (pow_pos_of_lt_pow_succ r.2)⟩
        set c' : Fin (k ^ h) := ⟨c.1 % k ^ h, Nat.mod_lt _ (pow_pos_of_lt_pow_succ c.2)⟩
        have hr_eq : p.1 * k ^ h + r'.1 = r.1 := Nat.div_add_mod' r.1 (k ^ h)
        have hc_eq : q.1 * k ^ h + c'.1 = c.1 := Nat.div_add_mod' c.1 (k ^ h)
        have hrout : ¬ ((p.1 + 1) * k ^ h ≤ r1 ∨ r2 < p.1 * k ^ h) := by
          have hlt : r.1 < (p.1 + 1) * k ^ h := by
            rw [Nat.succ_mul]; have := r'.2; omega
          omega
        have hcout : ¬ ((q.1 + 1) * k ^ h ≤ c1 ∨ c2 < q.1 * k ^ h) := by
          have hlt : c.1 < (q.1 + 1) * k ^ h := by
            rw [Nat.succ_mul]; have := c'.2; omega
          omega
        refine ⟨p, ?_⟩
        simp only [hrout, ↓reduceIte, List.mem_flatMap, List.mem_finRange, true_and]
        refine ⟨q, ?_⟩
        simp only [hcout, ↓reduceIte, List.mem_map, Prod.mk.injEq]
        refine ⟨(r', c'), (mem_k2Tree1RangeNeighborhood_iff (children p q) _ _ _ _ r' c').mpr
          ⟨by omega, by omega, by omega, by omega, hdec⟩, ?_, ?_⟩
        · ext; exact hr_eq
        · ext; exact hc_eq

/-- Direct bitwise complement of a `K2Tree1 k h`. -/
def k2Tree1Complement {k : ℕ} : ∀ {h : ℕ}, K2Tree1 k h → K2Tree1 k h
  | h, .uniform _ b => .uniform h (!b)
  | _, .mixed children => mkK2Tree1Node (fun p q ↦ k2Tree1Complement (children p q))

/-- `k2Tree1Complement` preserves `K2Tree1.IsValid`. -/
theorem k2Tree1Complement_isValid {k : ℕ} :
    ∀ {h : ℕ} {t : K2Tree1 k h}, t.IsValid → (k2Tree1Complement t).IsValid
  | _, .uniform _ _, _ => trivial
  | _, .mixed _, h => mkK2Tree1Node_isValid _ (fun p q ↦ k2Tree1Complement_isValid (h.1 p q))

/-- Decoding equation for `k2Tree1Complement`. -/
theorem decodeK2Tree1_k2Tree1Complement {k : ℕ} :
    ∀ {h : ℕ} (t : K2Tree1 k h) (r c : Fin (k ^ h)),
      decodeK2Tree1 (k2Tree1Complement t) r c = !(decodeK2Tree1 t r c)
  | _, .uniform _ _, _, _ => rfl
  | _, .mixed _, r, c => by
      simp only [k2Tree1Complement, decodeK2Tree1_mkK2Tree1Node, decodeK2Tree1_k2Tree1Complement]
      rfl

/-- Direct union of two `K2Tree1 k h` instances (short-circuiting on both `0`- and `1`-leaves). -/
def k2Tree1Union {k : ℕ} : ∀ {h : ℕ}, K2Tree1 k h → K2Tree1 k h → K2Tree1 k h
  | _, .uniform _ false, t₂ => t₂
  | h, .uniform _ true, _ => .uniform h true
  | _, .mixed c₁, .uniform _ false => .mixed c₁
  | h + 1, .mixed _, .uniform _ true => .uniform (h + 1) true
  | _, .mixed c₁, .mixed c₂ => mkK2Tree1Node (fun p q ↦ k2Tree1Union (c₁ p q) (c₂ p q))

/-- Direct intersection of two `K2Tree1 k h` instances. -/
def k2Tree1Inter {k : ℕ} : ∀ {h : ℕ}, K2Tree1 k h → K2Tree1 k h → K2Tree1 k h
  | h, .uniform _ false, _ => .uniform h false
  | _, .uniform _ true, t₂ => t₂
  | h + 1, .mixed _, .uniform _ false => .uniform (h + 1) false
  | _, .mixed c₁, .uniform _ true => .mixed c₁
  | _, .mixed c₁, .mixed c₂ => mkK2Tree1Node (fun p q ↦ k2Tree1Inter (c₁ p q) (c₂ p q))

/-- Direct set difference `t₁ \ t₂` of two `K2Tree1 k h` instances. -/
def k2Tree1Diff {k : ℕ} : ∀ {h : ℕ}, K2Tree1 k h → K2Tree1 k h → K2Tree1 k h
  | h, .uniform _ false, _ => .uniform h false
  | _, .uniform _ true, t₂ => k2Tree1Complement t₂
  | _, .mixed c₁, .uniform _ false => .mixed c₁
  | h + 1, .mixed _, .uniform _ true => .uniform (h + 1) false
  | _, .mixed c₁, .mixed c₂ => mkK2Tree1Node (fun p q ↦ k2Tree1Diff (c₁ p q) (c₂ p q))

/-- Direct symmetric difference of two `K2Tree1 k h` instances. -/
def k2Tree1SymmDiff {k : ℕ} : ∀ {h : ℕ}, K2Tree1 k h → K2Tree1 k h → K2Tree1 k h
  | _, .uniform _ false, t₂ => t₂
  | _, .uniform _ true, t₂ => k2Tree1Complement t₂
  | _, .mixed c₁, .uniform _ false => .mixed c₁
  | _, .mixed c₁, .uniform _ true => k2Tree1Complement (.mixed c₁)
  | _, .mixed c₁, .mixed c₂ => mkK2Tree1Node (fun p q ↦ k2Tree1SymmDiff (c₁ p q) (c₂ p q))

/-- `k2Tree1Union` preserves `K2Tree1.IsValid`. -/
theorem k2Tree1Union_isValid {k : ℕ} :
    ∀ {h : ℕ} {t₁ t₂ : K2Tree1 k h}, t₁.IsValid → t₂.IsValid → (k2Tree1Union t₁ t₂).IsValid
  | _, .uniform _ false, _, _, h₂ => h₂
  | _, .uniform _ true, _, _, _ => trivial
  | _, .mixed _, .uniform _ false, h₁, _ => h₁
  | _, .mixed _, .uniform _ true, _, _ => trivial
  | _, .mixed _, .mixed _, h₁, h₂ =>
      mkK2Tree1Node_isValid _ (fun p q ↦ k2Tree1Union_isValid (h₁.1 p q) (h₂.1 p q))

/-- `k2Tree1Inter` preserves `K2Tree1.IsValid`. -/
theorem k2Tree1Inter_isValid {k : ℕ} :
    ∀ {h : ℕ} {t₁ t₂ : K2Tree1 k h}, t₁.IsValid → t₂.IsValid → (k2Tree1Inter t₁ t₂).IsValid
  | _, .uniform _ false, _, _, _ => trivial
  | _, .uniform _ true, _, _, h₂ => h₂
  | _, .mixed _, .uniform _ false, _, _ => trivial
  | _, .mixed _, .uniform _ true, h₁, _ => h₁
  | _, .mixed _, .mixed _, h₁, h₂ =>
      mkK2Tree1Node_isValid _ (fun p q ↦ k2Tree1Inter_isValid (h₁.1 p q) (h₂.1 p q))

/-- `k2Tree1Diff` preserves `K2Tree1.IsValid`. -/
theorem k2Tree1Diff_isValid {k : ℕ} :
    ∀ {h : ℕ} {t₁ t₂ : K2Tree1 k h}, t₁.IsValid → t₂.IsValid → (k2Tree1Diff t₁ t₂).IsValid
  | _, .uniform _ false, _, _, _ => trivial
  | _, .uniform _ true, _, _, h₂ => k2Tree1Complement_isValid h₂
  | _, .mixed _, .uniform _ false, h₁, _ => h₁
  | _, .mixed _, .uniform _ true, _, _ => trivial
  | _, .mixed _, .mixed _, h₁, h₂ =>
      mkK2Tree1Node_isValid _ (fun p q ↦ k2Tree1Diff_isValid (h₁.1 p q) (h₂.1 p q))

/-- `k2Tree1SymmDiff` preserves `K2Tree1.IsValid`. -/
theorem k2Tree1SymmDiff_isValid {k : ℕ} :
    ∀ {h : ℕ} {t₁ t₂ : K2Tree1 k h}, t₁.IsValid → t₂.IsValid → (k2Tree1SymmDiff t₁ t₂).IsValid
  | _, .uniform _ false, _, _, h₂ => h₂
  | _, .uniform _ true, _, _, h₂ => k2Tree1Complement_isValid h₂
  | _, .mixed _, .uniform _ false, h₁, _ => h₁
  | _, .mixed _, .uniform _ true, h₁, _ => k2Tree1Complement_isValid h₁
  | _, .mixed _, .mixed _, h₁, h₂ =>
      mkK2Tree1Node_isValid _ (fun p q ↦ k2Tree1SymmDiff_isValid (h₁.1 p q) (h₂.1 p q))

/-- Correctness of direct `k2Tree1Union`. -/
theorem decodeK2Tree1_k2Tree1Union {k : ℕ} :
    ∀ {h : ℕ} (t₁ t₂ : K2Tree1 k h),
      decodeK2Tree1 (k2Tree1Union t₁ t₂) = BinMatrix.matUnion (decodeK2Tree1 t₁) (decodeK2Tree1 t₂)
  | _, .uniform _ false, _ => by funext r c; simp [k2Tree1Union, BinMatrix.matUnion]
  | _, .uniform _ true, _ => by funext r c; simp [k2Tree1Union, BinMatrix.matUnion]
  | _, .mixed _, .uniform _ false => by funext r c; simp [k2Tree1Union, BinMatrix.matUnion]
  | _, .mixed _, .uniform _ true => by funext r c; simp [k2Tree1Union, BinMatrix.matUnion]
  | _, .mixed _, .mixed _ => by
      funext r c
      simp only [k2Tree1Union, decodeK2Tree1_mkK2Tree1Node, decodeK2Tree1_k2Tree1Union]
      rfl

/-- Correctness of direct `k2Tree1Inter`. -/
theorem decodeK2Tree1_k2Tree1Inter {k : ℕ} :
    ∀ {h : ℕ} (t₁ t₂ : K2Tree1 k h),
      decodeK2Tree1 (k2Tree1Inter t₁ t₂) = BinMatrix.matInter (decodeK2Tree1 t₁) (decodeK2Tree1 t₂)
  | _, .uniform _ false, _ => by funext r c; simp [k2Tree1Inter, BinMatrix.matInter]
  | _, .uniform _ true, _ => by funext r c; simp [k2Tree1Inter, BinMatrix.matInter]
  | _, .mixed _, .uniform _ false => by funext r c; simp [k2Tree1Inter, BinMatrix.matInter]
  | _, .mixed _, .uniform _ true => by funext r c; simp [k2Tree1Inter, BinMatrix.matInter]
  | _, .mixed _, .mixed _ => by
      funext r c
      simp only [k2Tree1Inter, decodeK2Tree1_mkK2Tree1Node, decodeK2Tree1_k2Tree1Inter]
      rfl

/-- Correctness of direct `k2Tree1Diff`. -/
theorem decodeK2Tree1_k2Tree1Diff {k : ℕ} :
    ∀ {h : ℕ} (t₁ t₂ : K2Tree1 k h),
      decodeK2Tree1 (k2Tree1Diff t₁ t₂) = BinMatrix.matDiff (decodeK2Tree1 t₁) (decodeK2Tree1 t₂)
  | _, .uniform _ false, _ => by funext r c; simp [k2Tree1Diff, BinMatrix.matDiff]
  | _, .uniform _ true, _ => by
      funext r c
      simp [k2Tree1Diff, BinMatrix.matDiff, decodeK2Tree1_k2Tree1Complement]
  | _, .mixed _, .uniform _ false => by funext r c; simp [k2Tree1Diff, BinMatrix.matDiff]
  | _, .mixed _, .uniform _ true => by funext r c; simp [k2Tree1Diff, BinMatrix.matDiff]
  | _, .mixed _, .mixed _ => by
      funext r c
      simp only [k2Tree1Diff, decodeK2Tree1_mkK2Tree1Node, decodeK2Tree1_k2Tree1Diff]
      rfl

/-- Correctness of direct `k2Tree1SymmDiff`. -/
theorem decodeK2Tree1_k2Tree1SymmDiff {k : ℕ} :
    ∀ {h : ℕ} (t₁ t₂ : K2Tree1 k h),
      decodeK2Tree1 (k2Tree1SymmDiff t₁ t₂) =
        BinMatrix.matSymmDiff (decodeK2Tree1 t₁) (decodeK2Tree1 t₂)
  | _, .uniform _ false, _ => by funext r c; simp [k2Tree1SymmDiff, BinMatrix.matSymmDiff]
  | _, .uniform _ true, _ => by
      funext r c
      simp [k2Tree1SymmDiff, BinMatrix.matSymmDiff, decodeK2Tree1_k2Tree1Complement]
  | _, .mixed _, .uniform _ false => by funext r c; simp [k2Tree1SymmDiff, BinMatrix.matSymmDiff]
  | _, .mixed _, .uniform _ true => by
      funext r c
      simp [k2Tree1SymmDiff, BinMatrix.matSymmDiff, decodeK2Tree1_k2Tree1Complement]
  | _, .mixed _, .mixed _ => by
      funext r c
      simp only [k2Tree1SymmDiff, decodeK2Tree1_mkK2Tree1Node, decodeK2Tree1_k2Tree1SymmDiff]
      rfl

/-- Total number of nodes in a `K2Tree1 k h`. -/
def K2Tree1.nodeCount {k : ℕ} : ∀ {h : ℕ}, K2Tree1 k h → ℕ
  | _, .uniform _ _ => 1
  | _, .mixed children => 1 + ∑ p : Fin k, ∑ q : Fin k, (children p q).nodeCount

/-! ### Quantitative Space Separation on Dense All-Ones Matrices (`main.tex:151-158`) -/

private theorem buildK2Tree_allOnes_isZero_false {k : ℕ} (hk : 0 < k) :
    ∀ (h : ℕ), (buildK2Tree (BinMatrix.allOnes (k ^ h) (k ^ h))).isZero = false
  | 0 => by rfl
  | h + 1 => by
      unfold buildK2Tree mkK2Node
      have hex : ∃ p q : Fin k,
          (buildK2Tree (BinMatrix.submatrix
            (BinMatrix.allOnes (k ^ (h + 1)) (k ^ (h + 1))) p q)).isZero = false :=
        ⟨⟨0, hk⟩, ⟨0, hk⟩, by
          rw [BinMatrix.submatrix_allOnes]
          exact buildK2Tree_allOnes_isZero_false hk h⟩
      simp only [hex, ↓reduceIte]
      rfl

/-- On an all-ones $k^h \times k^h$ matrix (`k > 0`), a standard `K2Tree` expands every level and
requires $\sum_{i=0}^{h} k^{2i}$ nodes (`main.tex:153-154`). -/
theorem nodeCount_buildK2Tree_allOnes {k : ℕ} (hk : 0 < k) :
    ∀ (h : ℕ),
      (buildK2Tree (BinMatrix.allOnes (k ^ h) (k ^ h))).nodeCount =
        ∑ i ∈ Finset.range (h + 1), k ^ (2 * i)
  | 0 => by simp [buildK2Tree, BinMatrix.allOnes, K2Tree.nodeCount]
  | h + 1 => by
      have hex : ∃ p q : Fin k,
          (buildK2Tree (BinMatrix.submatrix
            (BinMatrix.allOnes (k ^ (h + 1)) (k ^ (h + 1))) p q)).isZero = false :=
        ⟨⟨0, hk⟩, ⟨0, hk⟩, by
          rw [BinMatrix.submatrix_allOnes]
          exact buildK2Tree_allOnes_isZero_false hk h⟩
      have htree : buildK2Tree (BinMatrix.allOnes (k ^ (h + 1)) (k ^ (h + 1))) =
          .node (fun _ _ ↦ buildK2Tree (BinMatrix.allOnes (k ^ h) (k ^ h))) := by
        conv_lhs => unfold buildK2Tree mkK2Node
        simp only [hex, ↓reduceIte]
        rfl
      rw [htree, K2Tree.nodeCount, nodeCount_buildK2Tree_allOnes hk h]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [← mul_assoc, Finset.mul_sum]
      have hshift :
          ∑ i ∈ Finset.range (h + 2), k ^ (2 * i) =
            1 + ∑ i ∈ Finset.range (h + 1), k * k * k ^ (2 * i) := by
        rw [Finset.sum_range_succ']
        simp only [mul_zero, pow_zero, add_comm 1]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show 2 * (i + 1) = 2 * i + 2 by omega, pow_add, pow_two]
        ring
      rw [hshift]

/-- On an all-ones $k^h \times k^h$ matrix (`k > 0`), `buildK2Tree1` collapses the entire matrix
into a single uniform-`1` leaf (`main.tex:154-158`). -/
theorem buildK2Tree1_allOnes {k : ℕ} (hk : 0 < k) :
    ∀ (h : ℕ), buildK2Tree1 (BinMatrix.allOnes (k ^ h) (k ^ h)) = .uniform h true
  | 0 => by rfl
  | h + 1 => by
      have hrec : ∀ p q : Fin k,
          buildK2Tree1 (BinMatrix.submatrix (BinMatrix.allOnes (k ^ (h + 1)) (k ^ (h + 1))) p q) =
            .uniform h true := fun p q ↦ by
        rw [BinMatrix.submatrix_allOnes]
        exact buildK2Tree1_allOnes hk h
      conv_lhs => unfold buildK2Tree1 mkK2Tree1Node
      split_ifs with h0 h1
      · exfalso
        have hbad := h0 ⟨0, hk⟩ ⟨0, hk⟩
        dsimp only at hbad
        rw [hrec] at hbad
        simp [K2Tree1.isUniform] at hbad
      · rfl
      · exfalso
        apply h1
        intro p q
        dsimp only
        rw [hrec]
        rfl

/-- `K2Tree1` uses exactly `1` node on any all-ones $k^h \times k^h$ matrix (`k > 0`). -/
theorem nodeCount_buildK2Tree1_allOnes {k : ℕ} (hk : 0 < k) (h : ℕ) :
    (buildK2Tree1 (BinMatrix.allOnes (k ^ h) (k ^ h))).nodeCount = 1 := by
  rw [buildK2Tree1_allOnes hk h]
  rfl

/-- Strict space separation (`main.tex:151-158`): for every arity `k ≥ 2` and height `h ≥ 1`,
`K2Tree1` uses strictly fewer nodes (`1`) than `K2Tree` (at least `1 + k^2`) on the all-ones
matrix. -/
theorem nodeCount_buildK2Tree1_lt_buildK2Tree_allOnes {k h : ℕ} (hk : 2 ≤ k) (hh : 1 ≤ h) :
    (buildK2Tree1 (BinMatrix.allOnes (k ^ h) (k ^ h))).nodeCount <
      (buildK2Tree (BinMatrix.allOnes (k ^ h) (k ^ h))).nodeCount := by
  have hkpos : 0 < k := by omega
  rw [nodeCount_buildK2Tree1_allOnes hkpos h, nodeCount_buildK2Tree_allOnes hkpos h]
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp only [mul_zero, pow_zero]
  have hmem : 0 ∈ Finset.range (h' + 1) := Finset.mem_range.mpr (by omega)
  have hge : k ^ (2 * (0 + 1)) ≤ ∑ x ∈ Finset.range (h' + 1), k ^ (2 * (x + 1)) :=
    Finset.single_le_sum (f := fun x ↦ k ^ (2 * (x + 1))) (fun _ _ ↦ Nat.zero_le _) hmem
  have hk2 : 4 ≤ k ^ (2 * (0 + 1)) := by
    have : 2 ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hk 2
    simpa using this
  omega

/-! ### Concrete Non-Degenerate Figure 1 Witness Suite (`main.tex:169-190, 234-235`) -/

/-- Concrete $8 \times 8$ binary relation matrix realizing the Figure 1 BRWT root bitmaps
(`b_l = 01110111`, `b_r = 11011010`, `main.tex:169-190, 234-235`): column `0` is active only in the
bottom half, column `1` propagates to both subtrees, and depth-1 width is `11 > 8`. -/
@[expose] def fig1MatrixA : BinMatrix (2 ^ (2 + 1)) 8 := fun r c ↦
  match r.1, c.1 with
  | 0, 1 => true
  | 0, 5 => true
  | 1, 2 => true
  | 2, 3 => true
  | 3, 6 => true
  | 3, 7 => true
  | 4, 0 => true
  | 4, 1 => true
  | 5, 3 => true
  | 6, 4 => true
  | 7, 6 => true
  | _, _ => false

/-- Second non-degenerate $8 \times 8$ binary relation matrix overlapping with `fig1MatrixA` so
that union, intersection, difference, and symmetric difference are all non-empty and distinct. -/
@[expose] def fig1MatrixB : BinMatrix (2 ^ (2 + 1)) 8 := fun r c ↦
  match r.1, c.1 with
  | 0, 1 => true
  | 0, 2 => true
  | 2, 3 => true
  | 4, 0 => true
  | 5, 5 => true
  | 6, 4 => true
  | 7, 7 => true
  | _, _ => false

/-- Exact Figure 1 root bitmaps (`b_l = 01110111`, `b_r = 11011010`, `main.tex:234-235`) and
level-1 width `11 > 8` (`main.tex:188-190`) realized directly by `buildBRWT fig1MatrixA`. -/
theorem fig1MatrixA_root_bitmaps_and_levelWidth :
    (buildBRWT fig1MatrixA).bl = [false, true, true, true, false, true, true, true] ∧
    (buildBRWT fig1MatrixA).br = [true, true, false, true, true, false, true, false] ∧
    levelWidth (buildBRWT fig1MatrixA) 1 = 11 := by
  have hroot := levelNodes_buildBRWT_getElem fig1MatrixA (ℓ := 0) (j := 0) (by decide) (by decide)
  simp only [levelNodes_zero, List.getElem_singleton] at hroot
  have hbl : (buildBRWT fig1MatrixA).bl =
      ((List.finRange 8).filter (nodeActive fig1MatrixA 0 0)).map (nodeLeftBit fig1MatrixA 0 0) :=
    congrArg Prod.fst hroot
  have hbr : (buildBRWT fig1MatrixA).br =
      ((List.finRange 8).filter (nodeActive fig1MatrixA 0 0)).map (nodeRightBit fig1MatrixA 0 0) :=
    congrArg Prod.snd hroot
  have hfilt : (List.finRange 8).filter (nodeActive fig1MatrixA 0 0) = List.finRange 8 :=
    List.filter_eq_self.mpr fun c _ ↦ nodeActive_zero fig1MatrixA 0 c
  have hbl_val : (buildBRWT fig1MatrixA).bl =
      [false, true, true, true, false, true, true, true] := by
    rw [hbl, hfilt]
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    have hi8 : i < 8 := by simpa using hi2
    simp only [List.getElem_map, List.getElem_finRange]
    have hbit : ∀ (c : Fin 8),
        nodeLeftBit fig1MatrixA 0 0 c =
          ([false, true, true, true, false, true, true, true][c.1]'(by simp)) := by
      intro c
      apply Bool.eq_iff_iff.mpr
      rw [nodeLeftBit_eq_true_iff]
      fin_cases c <;> decide
    exact hbit ⟨i, hi8⟩
  have hbr_val : (buildBRWT fig1MatrixA).br =
      [true, true, false, true, true, false, true, false] := by
    rw [hbr, hfilt]
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    have hi8 : i < 8 := by simpa using hi2
    simp only [List.getElem_map, List.getElem_finRange]
    have hbit : ∀ (c : Fin 8),
        nodeRightBit fig1MatrixA 0 0 c =
          ([true, true, false, true, true, false, true, false][c.1]'(by simp)) := by
      intro c
      apply Bool.eq_iff_iff.mpr
      rw [nodeRightBit_eq_true_iff]
      fin_cases c <;> decide
    exact hbit ⟨i, hi8⟩
  refine ⟨hbl_val, hbr_val, ?_⟩
  rw [levelWidth_one_of_isValid (buildBRWT_isValid fig1MatrixA), hbl_val, hbr_val]
  decide

/-- Joint non-degenerate witness inhabiting all formalized structures and headline theorems
simultaneously on the Figure 1 $8 \times 8$ binary relations (`fig1MatrixA`, `fig1MatrixB`):
BRWT validity, Figure 1 root bitmaps (`levelWidth = 11 > 8`), BRWT queries and set operations,
$k^2$-tree, and $k^2$-tree1. -/
theorem fig1_joint_nonvacuity :
    let tA := buildBRWT fig1MatrixA
    let tB := buildBRWT fig1MatrixB
    let kA := buildK2Tree (k := 2) (h := 3) fig1MatrixA
    let kB := buildK2Tree (k := 2) (h := 3) fig1MatrixB
    let k1A := buildK2Tree1 (k := 2) (h := 3) fig1MatrixA
    let k1B := buildK2Tree1 (k := 2) (h := 3) fig1MatrixB
    tA.IsValid ∧ tB.IsValid ∧
    tA.bl = [false, true, true, true, false, true, true, true] ∧
    tA.br = [true, true, false, true, true, false, true, false] ∧
    levelWidth tA 1 = 11 ∧
    brwtIsRelated tA ⟨0, by decide⟩ 1 = true ∧
    brwtIsRelated tA ⟨0, by decide⟩ 0 = false ∧
    unionBRWT 8 (flattenBFS tA) (internalBitCount tA) (flattenBFS tB) (internalBitCount tB) =
      some (flattenBFS (buildBRWT (BinMatrix.matUnion fig1MatrixA fig1MatrixB))) ∧
    intersectBRWT 2 8 (toHeapBitmaps tA) (toHeapBitmaps tB) =
      toHeapBitmaps (buildBRWT (BinMatrix.matInter fig1MatrixA fig1MatrixB)) ∧
    differenceBRWT 2 8 (toHeapBitmaps tA) (toHeapBitmaps tB) =
      toHeapBitmaps (buildBRWT (BinMatrix.matDiff fig1MatrixA fig1MatrixB)) ∧
    symmDiffBRWT 2 8 (toHeapBitmaps tA) (toHeapBitmaps tB) =
      toHeapBitmaps (buildBRWT (BinMatrix.matSymmDiff fig1MatrixA fig1MatrixB)) ∧
    kA.IsValid ∧ kB.IsValid ∧ k1A.IsValid ∧ k1B.IsValid ∧
    decodeK2Tree (k2Inter kA kB) = BinMatrix.matInter fig1MatrixA fig1MatrixB ∧
    decodeK2Tree1 (k2Tree1SymmDiff k1A k1B) = BinMatrix.matSymmDiff fig1MatrixA fig1MatrixB := by
  have hfig := fig1MatrixA_root_bitmaps_and_levelWidth
  refine ⟨buildBRWT_isValid fig1MatrixA, buildBRWT_isValid fig1MatrixB,
    hfig.1, hfig.2.1, hfig.2.2, ?_, ?_,
    unionBRWT_correct fig1MatrixA fig1MatrixB,
    intersectBRWT_correct fig1MatrixA fig1MatrixB,
    differenceBRWT_correct fig1MatrixA fig1MatrixB,
    symmDiffBRWT_correct fig1MatrixA fig1MatrixB,
    buildK2Tree_isValid fig1MatrixA, buildK2Tree_isValid fig1MatrixB,
    buildK2Tree1_isValid fig1MatrixA, buildK2Tree1_isValid fig1MatrixB, ?_, ?_⟩
  · exact (brwtIsRelated_buildBRWT fig1MatrixA ⟨0, by decide⟩ ⟨1, by decide⟩).trans rfl
  · exact (brwtIsRelated_buildBRWT fig1MatrixA ⟨0, by decide⟩ ⟨0, by decide⟩).trans rfl
  · rw [decodeK2Tree_k2Inter, decodeK2Tree_buildK2Tree, decodeK2Tree_buildK2Tree]
  · rw [decodeK2Tree1_k2Tree1SymmDiff, decodeK2Tree1_buildK2Tree1, decodeK2Tree1_buildK2Tree1]

end Papers.arxiv_2002_09041
