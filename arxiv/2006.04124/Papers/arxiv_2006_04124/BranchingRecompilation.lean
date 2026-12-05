module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Dadush, Samarth Tiwari, "On the
   Complexity of Branching Proofs", arXiv:2006.04124 (v1), https://arxiv.org/abs/2006.04124.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_04124.Defs
public import Papers.arxiv_2006_04124.DiophantineApprox
public import Papers.arxiv_2006_04124.LeafTrimming

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Coefficient Recompilation of Branching Proofs

This module formalizes Section 3.3 (and the corresponding statement and two-dimensional sketch
example in Section 1.4) of Dadush and Tiwari, *"On the Complexity of Branching Proofs"*
(`arXiv:2006.04124v1`) under standard Lean axioms:

- Recursive recompilation (`recompileTreeAux`, `recompileTree`) of an arbitrary branching proof
  `T : BranchingTree n` for a compact convex set $K \subseteq R \mathbb{B}_1^n$ using
  `longToShort` / `flipSubSeq` substitution sequences along internal nodes and
  `trimLeafBranchingTree` at leaves.
- Proof validity (`isProofFor_recompileTree`), linear-in-$n$ tree-size bound
  (`size_recompileTree_le`), exact edge-coefficient bound
  $\max\{\|a'_e\|_\infty, |b'_e|\} \le (10 n R)^{(n+2)^2}$ (`edgeLabels_recompileTree_bounds`),
  per-edge bit-size bound (`intIneqBitSize_edgeLabels_recompileTree_le`), and total proof bit-size
  bound $\langle \mathcal{T}' \rangle = O(n^3 \log_2(2 n R) |\mathcal{T}|)$
  (`bitSize_recompileTree_le`).
- Theorem 1.1 (`branchingProof_coef_bound`): every branching proof $\mathcal{T}$
  for a compact convex set $K \subseteq R \mathbb{B}_1^n$ ($n \ge 1, R \ge 1$) can be recompiled
  into a valid small-coefficient branching proof $\mathcal{T}'$ with
  $|\mathcal{T}'| \le 9 n |\mathcal{T}|$, all edge labels bounded by $(10 n R)^{(n+2)^2}$, and
  $\langle \mathcal{T}' \rangle \le 1512 n^3 \log_2(2 n R) |\mathcal{T}|$.
- Two-dimensional sketch example (`thinSegmentFinTwo M`, `M ≥ 1`): the line segment
  $\{(x_1, x_2) : M x_1 + x_2 = 1/2,\; 0 \le x_2 \le 2\}$ has constant $\ell_1$-radius $4$,
  admits a 1-step branching proof using normal $(M, 1)$, and every 1-step branching proof of
  `thinSegmentFinTwo M` requires $\|a\|_\infty > M / 2$ (`thinSegmentFinTwo_oneStep_lower_bound`).
- Concrete non-vacuity witness on `Fin 2 → ℝ` instantiating `branchingProof_coef_bound` on
  `unitHalfBoxFinTwo` (`unitHalfBox_coef_bound_nonvacuity`).

## Main declarations

- `recompileTreeAux`, `recompileTree`, `isProofFor_recompileTree`, `size_recompileTree_le`,
  `edgeLabels_recompileTree_bounds`, `intIneqBitSize_edgeLabels_recompileTree_le`,
  `bitSize_recompileTree_le`.
- `branchingProof_coef_bound`.
- `thinSegmentFinTwo`, `thinSegmentFinTwo_subset_l1Ball`, `isProofFor_thinSegmentFinTwo_oneStep`,
  `thinSegmentFinTwo_oneStep_lower_bound`.
- `unitHalfBox_coef_bound_nonvacuity`.

## Source correspondence

- `branching-arxiv.tex` (`arXiv:2006.04124v1`):
  - Section 1.4, Theorem 1.1 (L560–569) and Section 3.3 (L2207–2288):
    `recompileTree`, `branchingProof_coef_bound`.
  - Section 1.4, 2D constant-radius large-coefficient example (L630–647):
    `thinSegmentFinTwo`, `isProofFor_thinSegmentFinTwo_oneStep`,
    `thinSegmentFinTwo_oneStep_lower_bound`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2006_04124

/-! ### Bit-size helpers for powers of `10 * n * R` and branching trees -/

section BitSizeHelpers

private lemma bt_size_leaf {n : ℕ} : (BranchingTree.leaf : BranchingTree n).size = 1 := rfl

private lemma bt_size_branch {n : ℕ} (a : Fin n → ℤ) (b : ℤ) (l r : BranchingTree n) :
    (BranchingTree.branch a b l r).size = 1 + l.size + r.size := rfl

private lemma bt_bitSize_leaf {n : ℕ} : (BranchingTree.leaf : BranchingTree n).bitSize = 1 := rfl

private lemma bt_bitSize_branch {n : ℕ} (a : Fin n → ℤ) (b : ℤ) (l r : BranchingTree n) :
    (BranchingTree.branch a b l r).bitSize =
      1 + 2 + intIneqBitSize a b + intIneqBitSize a b + intIneqBitSize (-a) (-b - 1) +
        l.bitSize + r.bitSize := rfl

private lemma bt_edgeLabels_branch {n : ℕ} (a : Fin n → ℤ) (b : ℤ) (l r : BranchingTree n) :
    (BranchingTree.branch a b l r).edgeLabels =
      (a, b) :: (-a, -b - 1) :: (l.edgeLabels ++ r.edgeLabels) := rfl

private lemma bt_isProofFor_leaf {n : ℕ} (K : Set (Fin n → ℝ)) :
    (BranchingTree.leaf : BranchingTree n).IsProofFor K ↔ K = ∅ := Iff.rfl

private lemma bitSize_le_of_edgeLabels_bound {n : ℕ} {T : BranchingTree n} {B : ℝ} (hB : 0 ≤ B)
    (hEdges : ∀ e ∈ T.edgeLabels, (intIneqBitSize e.1 e.2 : ℝ) ≤ B) :
    (T.bitSize : ℝ) ≤ (T.size : ℝ) * (3 + 3 * B) := by
  induction T with
  | leaf =>
      simp only [bt_bitSize_leaf, bt_size_leaf, Nat.cast_one, one_mul]
      linarith
  | branch a b l r ihl ihr =>
      have hl_edges : ∀ e ∈ l.edgeLabels, (intIneqBitSize e.1 e.2 : ℝ) ≤ B :=
        fun e he ↦ hEdges e (by rw [bt_edgeLabels_branch]; simp [he])
      have hr_edges : ∀ e ∈ r.edgeLabels, (intIneqBitSize e.1 e.2 : ℝ) ≤ B :=
        fun e he ↦ hEdges e (by rw [bt_edgeLabels_branch]; simp [he])
      have h_ab : (intIneqBitSize a b : ℝ) ≤ B :=
        hEdges (a, b) (by rw [bt_edgeLabels_branch]; simp)
      have h_neg : (intIneqBitSize (-a) (-b - 1) : ℝ) ≤ B :=
        hEdges (-a, -b - 1) (by rw [bt_edgeLabels_branch]; simp)
      have hbl := ihl hl_edges
      have hbr := ihr hr_edges
      simp only [bt_bitSize_branch, bt_size_branch, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      linarith

private lemma one_le_logb_two_mul_n_mul_R {n R : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R) :
    (1 : ℝ) ≤ Real.logb 2 (2 * (n : ℝ) * (R : ℝ)) := by
  have hge2 : (2 : ℝ) ≤ 2 * (n : ℝ) * (R : ℝ) := by
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hR' : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    nlinarith
  calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    _ ≤ Real.logb 2 (2 * (n : ℝ) * (R : ℝ)) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) hge2

private lemma ten_mul_le_two_mul_pow_four {n R : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R) :
    10 * n * R ≤ (2 * n * R) ^ 4 := by
  have h1 : 1 ≤ n * R := Nat.mul_pos hn hR
  have h2 : n * R ≤ (n * R) ^ 4 := Nat.le_self_pow (by decide) (n * R)
  have hpow : (2 * n * R) ^ 4 = 16 * (n * R) ^ 4 := by ring
  rw [hpow]
  nlinarith

private lemma nat_size_le_of_le_ten_pow {n R k x : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R) (hk : 1 ≤ k)
    (hx : x ≤ (10 * n * R) ^ k) :
    (x.size : ℝ) ≤ 5 * (k : ℝ) * Real.logb 2 (2 * (n : ℝ) * (R : ℝ)) := by
  set L₀ : ℝ := Real.logb 2 (2 * (n : ℝ) * (R : ℝ))
  have hL₀ : (1 : ℝ) ≤ L₀ := one_le_logb_two_mul_n_mul_R hn hR
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hbase_pos : (0 : ℝ) < 2 * (n : ℝ) * (R : ℝ) := by
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hR' : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
    positivity
  have hpow2 : (2 : ℝ) ^ L₀ = 2 * (n : ℝ) * (R : ℝ) :=
    Real.rpow_logb (by norm_num) (by norm_num) hbase_pos
  have hx_pow : x ≤ (2 * n * R) ^ (4 * k) := by
    calc x ≤ (10 * n * R) ^ k := hx
      _ ≤ ((2 * n * R) ^ 4) ^ k := Nat.pow_le_pow_left (ten_mul_le_two_mul_pow_four hn hR) k
      _ = (2 * n * R) ^ (4 * k) := (Nat.pow_mul (2 * n * R) 4 k).symm
  let s : ℕ := ⌊4 * (k : ℝ) * L₀⌋₊ + 1
  have hx_lt_real : (x : ℝ) < (2 : ℝ) ^ s := by
    have hcast : ((2 * n * R : ℕ) : ℝ) = 2 * (n : ℝ) * (R : ℝ) := by push_cast; ring
    have h1 : (x : ℝ) ≤ (2 * (n : ℝ) * (R : ℝ)) ^ (4 * k) := by
      have hle : (x : ℝ) ≤ ((2 * n * R : ℕ) : ℝ) ^ (4 * k) := by exact_mod_cast hx_pow
      rwa [hcast] at hle
    have h2 : (2 * (n : ℝ) * (R : ℝ)) ^ (4 * k) = (2 : ℝ) ^ (4 * (k : ℝ) * L₀) := by
      rw [← hpow2, ← Real.rpow_natCast ((2 : ℝ) ^ L₀) (4 * k), ← Real.rpow_mul (by norm_num)]
      congr 1
      push_cast
      ring
    have hlt_exp : 4 * (k : ℝ) * L₀ < (s : ℝ) := by
      dsimp only [s]
      push_cast
      exact Nat.lt_floor_add_one (4 * (k : ℝ) * L₀)
    have h3 : (2 : ℝ) ^ (4 * (k : ℝ) * L₀) < (2 : ℝ) ^ (s : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt_exp
    rw [Real.rpow_natCast] at h3
    linarith
  have hx_lt : x < 2 ^ s := by exact_mod_cast hx_lt_real
  have hsize : x.size ≤ s := Nat.size_le.mpr hx_lt
  have hfloor : (⌊4 * (k : ℝ) * L₀⌋₊ : ℝ) ≤ 4 * (k : ℝ) * L₀ :=
    Nat.floor_le (by positivity)
  have hs_real : (s : ℝ) ≤ 4 * (k : ℝ) * L₀ + 1 := by
    dsimp only [s]
    push_cast
    linarith
  have hsize_real : (x.size : ℝ) ≤ (s : ℝ) := by exact_mod_cast hsize
  nlinarith

private lemma intIneqBitSize_le_of_ten_pow {n R k : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R) (hk : 1 ≤ k)
    {a : Fin n → ℤ} {b : ℤ} (ha : intLinfNorm a ≤ (10 * n * R) ^ k)
    (hb : b.natAbs ≤ (10 * n * R) ^ k) :
    (intIneqBitSize a b : ℝ) ≤
      (5 * (n : ℝ) * (k : ℝ) + 5 * (k : ℝ) + 3 * (n : ℝ) + 2) *
        Real.logb 2 (2 * (n : ℝ) * (R : ℝ)) := by
  set L₀ : ℝ := Real.logb 2 (2 * (n : ℝ) * (R : ℝ))
  have hL₀ : (1 : ℝ) ≤ L₀ := one_le_logb_two_mul_n_mul_R hn hR
  have hbit : (intIneqBitSize a b : ℝ) ≤
      (n : ℝ) + (n : ℝ) * (2 + ((intLinfNorm a).size : ℝ)) + (2 + (b.natAbs.size : ℝ)) := by
    exact_mod_cast intIneqBitSize_le a b
  have ha_sz : ((intLinfNorm a).size : ℝ) ≤ 5 * (k : ℝ) * L₀ :=
    nat_size_le_of_le_ten_pow hn hR hk ha
  have hb_sz : (b.natAbs.size : ℝ) ≤ 5 * (k : ℝ) * L₀ :=
    nat_size_le_of_le_ten_pow hn hR hk hb
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

end BitSizeHelpers

/-! ### Recursive branching-tree recompilation (Section 3.3, Theorem 1.1) -/

section Recompilation

private def snocRow {depth n : ℕ} (A : Matrix (Fin depth) (Fin n) ℤ) (a : Fin n → ℤ) :
    Matrix (Fin (depth + 1)) (Fin n) ℤ :=
  Matrix.of (Fin.snoc (α := fun _ ↦ Fin n → ℤ) (fun i ↦ A i) a)

private lemma snocRow_castSucc {depth n : ℕ} (A : Matrix (Fin depth) (Fin n) ℤ) (a : Fin n → ℤ)
    (j : Fin depth) :
    snocRow A a j.castSucc = A j := by
  ext k
  simp [snocRow, Fin.snoc_castSucc]

private lemma snocRow_last {depth n : ℕ} (A : Matrix (Fin depth) (Fin n) ℤ) (a : Fin n → ℤ) :
    snocRow A a (Fin.last depth) = a := by
  ext k
  simp [snocRow, Fin.snoc_last]

private lemma polyhedronSet_snocRow {depth n : ℕ} (A : Matrix (Fin depth) (Fin n) ℤ)
    (b : Fin depth → ℤ) (a : Fin n → ℤ) (b_new : ℤ) :
    polyhedronSet ((snocRow A a).map (Int.cast : ℤ → ℝ))
      (fun i ↦ ((Fin.snoc (α := fun _ ↦ ℤ) b b_new i : ℤ) : ℝ)) =
      polyhedronSet (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ)) ∩
        halfspace (intToReal a) (b_new : ℝ) := by
  ext x
  simp only [mem_polyhedronSet_iff, Set.mem_inter_iff, mem_halfspace_iff]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hi := h i.castSucc
      simpa [Matrix.mulVec, dotProduct, snocRow_castSucc, Fin.snoc_castSucc] using hi
    · have hl := h (Fin.last depth)
      simpa [Matrix.mulVec, dotProduct, intToReal_apply, snocRow_last, Fin.snoc_last] using hl
  · rintro ⟨hA, ha⟩ i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [Matrix.mulVec, dotProduct, intToReal_apply, snocRow_last, Fin.snoc_last] using ha
    · simpa [Matrix.mulVec, dotProduct, snocRow_castSucc, Fin.snoc_castSucc] using hA j

private lemma branch_isProofFor_snocRow {depth n : ℕ} {K : Set (Fin n → ℝ)}
    {A : Matrix (Fin depth) (Fin n) ℤ} {b : Fin depth → ℤ}
    {a : Fin n → ℤ} {b_node : ℤ} {l r : BranchingTree n}
    (hT : (BranchingTree.branch a b_node l r).IsProofFor
      (K ∩ polyhedronSet (A.map Int.cast) (fun i ↦ (b i : ℝ)))) :
    l.IsProofFor
      (K ∩ polyhedronSet ((snocRow A a).map (Int.cast : ℤ → ℝ))
        (fun i ↦ ((Fin.snoc (α := fun _ ↦ ℤ) b b_node i : ℤ) : ℝ))) ∧
    r.IsProofFor
      (K ∩ polyhedronSet ((snocRow A (-a)).map (Int.cast : ℤ → ℝ))
        (fun i ↦ ((Fin.snoc (α := fun _ ↦ ℤ) b (-b_node - 1) i : ℤ) : ℝ))) := by
  rcases hT with ⟨hl, hr⟩
  rw [polyhedronSet_snocRow, ← Set.inter_assoc, polyhedronSet_snocRow, ← Set.inter_assoc]
  exact ⟨hl, hr⟩

private lemma subPolyhedron_finSnoc {depth n : ℕ} (S : Fin depth → SubSeq n) (s : SubSeq n) :
    subPolyhedron (Fin.snoc (α := fun _ ↦ SubSeq n) S s) =
      subPolyhedron S ∩ halfspace (intToReal s.a') (s.b' : ℝ) := by
  ext x
  simp only [mem_subPolyhedron_iff, Set.mem_inter_iff, mem_halfspace_iff]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, ?_⟩
    · simpa [Fin.snoc_castSucc] using h i.castSucc
    · simpa [Fin.snoc_last] using h (Fin.last depth)
  · rintro ⟨hS, hs⟩ i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [Fin.snoc_last] using hs
    · simpa [Fin.snoc_castSucc] using hS j

private lemma validSubSeq_snocRow {depth n R N M : ℕ} {A : Matrix (Fin depth) (Fin n) ℤ}
    {b : Fin depth → ℤ} {S : Fin depth → SubSeq n}
    (hS : ∀ i, IsValidSubSeq R N M (A i) (b i) (S i))
    {a : Fin n → ℤ} {b_new : ℤ} {s : SubSeq n} (hs : IsValidSubSeq R N M a b_new s) :
    ∀ i : Fin (depth + 1),
      IsValidSubSeq R N M (snocRow A a i)
        (Fin.snoc (α := fun _ ↦ ℤ) b b_new i)
        (Fin.snoc (α := fun _ ↦ SubSeq n) S s i) := fun i ↦
  Fin.lastCases
    (by
      rw [snocRow_last, Fin.snoc_last, Fin.snoc_last]
      exact hs)
    (fun j ↦ by
      rw [snocRow_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hS j) i

/-- Recursive worker for Section 3.3 recompilation: replaces every internal disjunction `(a, b)` of
`T` by `(s.a', s.b')` where `s = longToShort R N M a b` (and `flipSubSeq s` on the right branch),
and replaces each leaf with `trimLeafBranchingTree K A b S`. -/
noncomputable def recompileTreeAux {n : ℕ} (R N M : ℕ) (K : Set (Fin n → ℝ)) :
    ∀ {depth : ℕ}, Matrix (Fin depth) (Fin n) ℤ → (Fin depth → ℤ) → (Fin depth → SubSeq n) →
      BranchingTree n → BranchingTree n
  | _, A, b, S, .leaf => trimLeafBranchingTree K A b S
  | _, A, b, S, .branch a b_node l r =>
      let s := longToShort R N M a b_node
      .branch s.a' s.b'
        (recompileTreeAux R N M K
          (snocRow A a)
          (Fin.snoc (α := fun _ ↦ ℤ) b b_node)
          (Fin.snoc (α := fun _ ↦ SubSeq n) S s) l)
        (recompileTreeAux R N M K
          (snocRow A (-a))
          (Fin.snoc (α := fun _ ↦ ℤ) b (-b_node - 1))
          (Fin.snoc (α := fun _ ↦ SubSeq n) S (flipSubSeq s)) r)

/-- Recompiled small-coefficient branching tree $\mathcal{T}'$ constructed from $\mathcal{T}$ for
$K \subseteq R \mathbb{B}_1^n$ using precision parameters $N = 10 n R$ and
$M = (10 n R)^{n + 2}$. -/
noncomputable def recompileTree {n : ℕ} (R : ℕ) (K : Set (Fin n → ℝ))
    (T : BranchingTree n) : BranchingTree n :=
  recompileTreeAux R (10 * n * R) ((10 * n * R) ^ (n + 2)) K (Matrix.of ![]) ![] ![] T

/-- Definitional unfolding of `recompileTree`. -/
lemma recompileTree_def {n : ℕ} (R : ℕ) (K : Set (Fin n → ℝ)) (T : BranchingTree n) :
    recompileTree R K T =
      recompileTreeAux R (10 * n * R) ((10 * n * R) ^ (n + 2)) K (Matrix.of ![]) ![] ![] T := by
  rfl

private lemma isProofFor_recompileTreeAux {n R N M : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R)
    (hN : N = 10 * n * R) (hM : M = (10 * n * R) ^ (n + 2))
    {K : Set (Fin n → ℝ)} (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_ball : K ⊆ l1Ball n (R : ℝ))
    {depth : ℕ} (A : Matrix (Fin depth) (Fin n) ℤ) (b : Fin depth → ℤ) (S : Fin depth → SubSeq n)
    (hS : ∀ i, IsValidSubSeq R N M (A i) (b i) (S i))
    {T : BranchingTree n}
    (hT : T.IsProofFor (K ∩ polyhedronSet (A.map Int.cast) (fun i ↦ (b i : ℝ)))) :
    (recompileTreeAux R N M K A b S T).IsProofFor (K ∩ subPolyhedron S) := by
  induction T generalizing depth A b S with
  | leaf =>
      rw [bt_isProofFor_leaf] at hT
      exact isProofFor_trimLeafBranchingTree hK_cpt hK_conv hK_ball hT hS
  | branch a b_node l r ihl ihr =>
      set s := longToShort R N M a b_node
      have hS_l := validSubSeq_snocRow hS (isValidSubSeq_longToShort hn hR hN hM a b_node)
      have hS_r := validSubSeq_snocRow hS
        (isValidSubSeq_flipSubSeq_longToShort hn hR hN hM a b_node)
      obtain ⟨hl', hr'⟩ := branch_isProofFor_snocRow hT
      have hres_l := ihl (snocRow A a)
        (Fin.snoc (α := fun _ ↦ ℤ) b b_node) (Fin.snoc (α := fun _ ↦ SubSeq n) S s) hS_l hl'
      have hres_r := ihr (snocRow A (-a))
        (Fin.snoc (α := fun _ ↦ ℤ) b (-b_node - 1))
        (Fin.snoc (α := fun _ ↦ SubSeq n) S (flipSubSeq s)) hS_r hr'
      rw [subPolyhedron_finSnoc, ← Set.inter_assoc] at hres_l hres_r
      exact ⟨hres_l, hres_r⟩

/-- `recompileTree R K T` is a valid branching proof of integer infeasibility for `K`. -/
theorem isProofFor_recompileTree {n R : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R)
    {K : Set (Fin n → ℝ)} (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_ball : K ⊆ l1Ball n (R : ℝ))
    {T : BranchingTree n} (hT : T.IsProofFor K) :
    (recompileTree R K T).IsProofFor K := by
  have hpoly0 : polyhedronSet ((Matrix.of ![] : Matrix (Fin 0) (Fin n) ℤ).map Int.cast)
      (fun i : Fin 0 ↦ ((![] : Fin 0 → ℤ) i : ℝ)) = Set.univ := by
    ext x
    simp [mem_polyhedronSet_iff]
  have hsub0 : subPolyhedron (![] : Fin 0 → SubSeq n) = Set.univ := by
    ext x
    simp [mem_subPolyhedron_iff]
  have hres := isProofFor_recompileTreeAux hn hR rfl rfl hK_cpt hK_conv hK_ball
    (Matrix.of ![]) ![] ![] (fun i ↦ Fin.elim0 i) (by rwa [hpoly0, Set.inter_univ])
  rwa [hsub0, Set.inter_univ] at hres

private lemma size_recompileTreeAux_le {n R N M : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R)
    (hN : N = 10 * n * R) (hM : M = (10 * n * R) ^ (n + 2))
    {K : Set (Fin n → ℝ)} (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_ball : K ⊆ l1Ball n (R : ℝ))
    {depth : ℕ} (A : Matrix (Fin depth) (Fin n) ℤ) (b : Fin depth → ℤ) (S : Fin depth → SubSeq n)
    (hS : ∀ i, IsValidSubSeq R N M (A i) (b i) (S i))
    {T : BranchingTree n}
    (hT : T.IsProofFor (K ∩ polyhedronSet (A.map Int.cast) (fun i ↦ (b i : ℝ)))) :
    (recompileTreeAux R N M K A b S T).size ≤ (4 * n + 5) * T.size := by
  induction T generalizing depth A b S with
  | leaf =>
      have hleaf := size_trimLeafBranchingTree_le hK_cpt hK_conv hK_ball hT hS
      simp only [recompileTreeAux, bt_size_leaf, mul_one]
      omega
  | branch a b_node l r ihl ihr =>
      set s := longToShort R N M a b_node
      have hS_l := validSubSeq_snocRow hS (isValidSubSeq_longToShort hn hR hN hM a b_node)
      have hS_r := validSubSeq_snocRow hS
        (isValidSubSeq_flipSubSeq_longToShort hn hR hN hM a b_node)
      obtain ⟨hl', hr'⟩ := branch_isProofFor_snocRow hT
      have hsz_l := ihl (snocRow A a)
        (Fin.snoc (α := fun _ ↦ ℤ) b b_node) (Fin.snoc (α := fun _ ↦ SubSeq n) S s) hS_l hl'
      have hsz_r := ihr (snocRow A (-a))
        (Fin.snoc (α := fun _ ↦ ℤ) b (-b_node - 1))
        (Fin.snoc (α := fun _ ↦ SubSeq n) S (flipSubSeq s)) hS_r hr'
      simp only [recompileTreeAux, bt_size_branch]
      nlinarith

/-- Node-count bound `(recompileTree R K T).size ≤ (4 * n + 5) * T.size` (hence `≤ 9 * n * T.size`
for `1 ≤ n`). -/
theorem size_recompileTree_le {n R : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R)
    {K : Set (Fin n → ℝ)} (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_ball : K ⊆ l1Ball n (R : ℝ))
    {T : BranchingTree n} (hT : T.IsProofFor K) :
    (recompileTree R K T).size ≤ (4 * n + 5) * T.size := by
  have hpoly0 : polyhedronSet ((Matrix.of ![] : Matrix (Fin 0) (Fin n) ℤ).map Int.cast)
      (fun i : Fin 0 ↦ ((![] : Fin 0 → ℤ) i : ℝ)) = Set.univ := by
    ext x
    simp [mem_polyhedronSet_iff]
  exact size_recompileTreeAux_le hn hR rfl rfl hK_cpt hK_conv hK_ball
    (Matrix.of ![]) ![] ![] (fun i ↦ Fin.elim0 i) (by rwa [hpoly0, Set.inter_univ])

private lemma leaf_coeff_bounds_le_pow {n R : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R) :
    11 * n * (10 * n * R) ^ n ≤ (10 * n * R) ^ (n + 2) ∧
    R * (11 * n * (10 * n * R) ^ n) + 2 ≤ (10 * n * R) ^ (n + 4) := by
  set N : ℕ := 10 * n * R
  have hN10 : 10 ≤ N := by
    calc 10 = 10 * 1 * 1 := by norm_num
      _ ≤ 10 * n * R := by gcongr
  have h11n : 11 * n ≤ N ^ 2 := by
    have : N ^ 2 = 100 * n ^ 2 * R ^ 2 := by dsimp only [N]; ring
    rw [this]
    have hn2 : n ≤ n ^ 2 := Nat.le_self_pow (by decide) n
    have hR2 : 1 ≤ R ^ 2 := Nat.one_le_pow 2 R hR
    nlinarith
  have h1 : 11 * n * N ^ n ≤ N ^ (n + 2) := by
    calc 11 * n * N ^ n ≤ N ^ 2 * N ^ n := Nat.mul_le_mul_right _ h11n
      _ = N ^ (n + 2) := by rw [← Nat.pow_add]; ring_nf
  have hR_le_N : R ≤ N := by dsimp only [N]; nlinarith
  have hN_pow_pos : 1 ≤ N ^ (n + 3) := Nat.one_le_pow (n + 3) N (by omega)
  have h2 : R * (11 * n * N ^ n) + 2 ≤ N ^ (n + 4) := by
    calc R * (11 * n * N ^ n) + 2
        ≤ N * N ^ (n + 2) + 2 := Nat.add_le_add_right (Nat.mul_le_mul hR_le_N h1) 2
      _ = N ^ (n + 3) + 2 := by rw [show N * N ^ (n + 2) = N ^ (n + 3) by ring]
      _ ≤ 3 * N ^ (n + 3) := by omega
      _ ≤ N * N ^ (n + 3) := Nat.mul_le_mul_right _ (by omega)
      _ = N ^ (n + 4) := by ring
  exact ⟨h1, h2⟩

private lemma internal_coeff_bounds_le_pow {n R : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R)
    {a' : Fin n → ℤ} {b' : ℤ}
    (ha' : intLinfNorm a' ≤ (10 * n * R) ^ n * ((10 * n * R) ^ (n + 2)) ^ (n + 1))
    (hb' : b'.natAbs ≤ R * (10 * n * R) ^ n * ((10 * n * R) ^ (n + 2)) ^ (n + 1)) :
    intLinfNorm a' ≤ (10 * n * R) ^ ((n + 2) ^ 2) ∧
    b'.natAbs ≤ (10 * n * R) ^ ((n + 2) ^ 2) ∧
    intLinfNorm (-a') ≤ (10 * n * R) ^ ((n + 2) ^ 2) ∧
    (-b' - 1 : ℤ).natAbs ≤ (10 * n * R) ^ ((n + 2) ^ 2) := by
  set N : ℕ := 10 * n * R
  have hN10 : 10 ≤ N := by
    calc 10 = 10 * 1 * 1 := by norm_num
      _ ≤ 10 * n * R := by gcongr
  have hexp_eq : N ^ n * (N ^ (n + 2)) ^ (n + 1) = N ^ (n ^ 2 + 4 * n + 2) := by
    rw [← Nat.pow_mul, ← Nat.pow_add]
    congr 1
    ring
  have hsq_eq : (n + 2) ^ 2 = n ^ 2 + 4 * n + 4 := by ring
  rw [hexp_eq] at ha'
  rw [mul_assoc, hexp_eq] at hb'
  have hpow_le : N ^ (n ^ 2 + 4 * n + 2) ≤ N ^ ((n + 2) ^ 2) :=
    Nat.pow_le_pow_right (by omega) (by rw [hsq_eq]; omega)
  have ha_bd : intLinfNorm a' ≤ N ^ ((n + 2) ^ 2) := ha'.trans hpow_le
  have h2R_le_N : 2 * R ≤ N := by dsimp only [N]; nlinarith
  have h1_le : 1 ≤ R * N ^ (n ^ 2 + 4 * n + 2) :=
    Nat.mul_pos hR (Nat.pos_of_ne_zero (by positivity))
  have hb_add1 : b'.natAbs + 1 ≤ N ^ ((n + 2) ^ 2) := by
    calc b'.natAbs + 1
        ≤ R * N ^ (n ^ 2 + 4 * n + 2) + 1 := Nat.add_le_add_right hb' 1
      _ ≤ 2 * R * N ^ (n ^ 2 + 4 * n + 2) := by nlinarith
      _ ≤ N * N ^ (n ^ 2 + 4 * n + 2) := Nat.mul_le_mul_right _ h2R_le_N
      _ = N ^ (n ^ 2 + 4 * n + 3) := by ring
      _ ≤ N ^ ((n + 2) ^ 2) := Nat.pow_le_pow_right (by omega) (by rw [hsq_eq]; omega)
  have hneg_a : intLinfNorm (-a') = intLinfNorm a' := by
    simp [intLinfNorm_def]
  have hneg_b : (-b' - 1 : ℤ).natAbs ≤ b'.natAbs + 1 := by omega
  exact ⟨ha_bd, (Nat.le_succ _).trans hb_add1, hneg_a.symm ▸ ha_bd, hneg_b.trans hb_add1⟩

private lemma edgeLabels_recompileTreeAux_bounds {n R N M : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R)
    (hN : N = 10 * n * R) (hM : M = (10 * n * R) ^ (n + 2)) (K : Set (Fin n → ℝ))
    {depth : ℕ} (A : Matrix (Fin depth) (Fin n) ℤ) (b : Fin depth → ℤ) (S : Fin depth → SubSeq n)
    (hS : ∀ i, IsValidSubSeq R N M (A i) (b i) (S i)) (T : BranchingTree n) :
    ∀ e ∈ (recompileTreeAux R N M K A b S T).edgeLabels,
      max (intLinfNorm e.1) e.2.natAbs ≤ (10 * n * R) ^ ((n + 2) ^ 2) := by
  subst hN; subst hM
  induction T generalizing depth A b S with
  | leaf =>
      intro e he
      have hbd := edgeLabels_trimLeafBranchingTree_bounds K hS e he
      obtain ⟨h1, h2⟩ := leaf_coeff_bounds_le_pow hn hR
      have hexp1 : n + 2 ≤ (n + 2) ^ 2 := by nlinarith
      have hexp2 : n + 4 ≤ (n + 2) ^ 2 := by nlinarith
      have hN1 : 1 ≤ 10 * n * R := by nlinarith
      exact max_le
        (hbd.1.trans (h1.trans (Nat.pow_le_pow_right hN1 hexp1)))
        (hbd.2.trans (h2.trans (Nat.pow_le_pow_right hN1 hexp2)))
  | branch a b_node l r ihl ihr =>
      set s := longToShort R (10 * n * R) ((10 * n * R) ^ (n + 2)) a b_node
      have hs := isValidSubSeq_longToShort hn hR rfl rfl a b_node
      have hS_l := validSubSeq_snocRow hS hs
      have hS_r := validSubSeq_snocRow hS
        (isValidSubSeq_flipSubSeq_longToShort hn hR rfl rfl a b_node)
      obtain ⟨ha1, hb1, ha2, hb2⟩ :=
        internal_coeff_bounds_le_pow hn hR hs.2.2.2.2.1 hs.2.2.2.2.2.1
      intro e he
      simp only [recompileTreeAux, bt_edgeLabels_branch, List.mem_cons, List.mem_append] at he
      rcases he with rfl | rfl | hl | hr
      · exact max_le ha1 hb1
      · exact max_le ha2 hb2
      · exact ihl (snocRow A a)
          (Fin.snoc (α := fun _ ↦ ℤ) b b_node) (Fin.snoc (α := fun _ ↦ SubSeq n) S s) hS_l e hl
      · exact ihr (snocRow A (-a))
          (Fin.snoc (α := fun _ ↦ ℤ) b (-b_node - 1))
          (Fin.snoc (α := fun _ ↦ SubSeq n) S (flipSubSeq s)) hS_r e hr

/-- Every edge label `(a_e, b_e)` of `recompileTree R K T` satisfies
`max (intLinfNorm a_e) b_e.natAbs ≤ (10 * n * R) ^ ((n + 2) ^ 2)`. -/
theorem edgeLabels_recompileTree_bounds {n R : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R)
    (K : Set (Fin n → ℝ)) (T : BranchingTree n) :
    ∀ e ∈ (recompileTree R K T).edgeLabels,
      max (intLinfNorm e.1) e.2.natAbs ≤ (10 * n * R) ^ ((n + 2) ^ 2) :=
  edgeLabels_recompileTreeAux_bounds hn hR rfl rfl K (Matrix.of ![]) ![] ![]
    (fun i ↦ Fin.elim0 i) T

private lemma internal_poly_coeff_le (n : ℕ) (hn : 1 ≤ n) :
    5 * (n : ℝ) * (((n + 2) ^ 2 : ℕ) : ℝ) +
      5 * (((n + 2) ^ 2 : ℕ) : ℝ) + 3 * (n : ℝ) + 2 ≤ 95 * (n : ℝ) ^ 3 := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn'
  have hn_le_n3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
    have : (n : ℝ) ^ 2 ≥ 1 := one_le_pow₀ hn'
    nlinarith
  have hn2_le_n3 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
  push_cast
  nlinarith

/-- Per-edge bit-size bound for every edge label of `recompileTree R K T`:
`intIneqBitSize e.1 e.2 ≤ 95 * n ^ 3 * Real.logb 2 (2 * n * R)`. -/
theorem intIneqBitSize_edgeLabels_recompileTree_le {n R : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R)
    (K : Set (Fin n → ℝ)) (T : BranchingTree n) :
    ∀ e ∈ (recompileTree R K T).edgeLabels,
      (intIneqBitSize e.1 e.2 : ℝ) ≤
        95 * (n : ℝ) ^ 3 * Real.logb 2 (2 * (n : ℝ) * (R : ℝ)) := by
  intro e he
  have hmax := edgeLabels_recompileTree_bounds hn hR K T e he
  have hk_pos : 1 ≤ (n + 2) ^ 2 := by nlinarith
  have hbit := intIneqBitSize_le_of_ten_pow hn hR hk_pos (le_of_max_le_left hmax)
    (le_of_max_le_right hmax)
  have hL₀ : (0 : ℝ) ≤ Real.logb 2 (2 * (n : ℝ) * (R : ℝ)) :=
    le_trans zero_le_one (one_le_logb_two_mul_n_mul_R hn hR)
  exact hbit.trans (mul_le_mul_of_nonneg_right (internal_poly_coeff_le n hn) hL₀)

private lemma bitSize_recompileTreeAux_le {n R N M : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R)
    (hN : N = 10 * n * R) (hM : M = (10 * n * R) ^ (n + 2))
    {K : Set (Fin n → ℝ)} (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_ball : K ⊆ l1Ball n (R : ℝ))
    {depth : ℕ} (A : Matrix (Fin depth) (Fin n) ℤ) (b : Fin depth → ℤ) (S : Fin depth → SubSeq n)
    (hS : ∀ i, IsValidSubSeq R N M (A i) (b i) (S i))
    {T : BranchingTree n}
    (hT : T.IsProofFor (K ∩ polyhedronSet (A.map Int.cast) (fun i ↦ (b i : ℝ)))) :
    ((recompileTreeAux R N M K A b S T).bitSize : ℝ) ≤
      1512 * (n : ℝ) ^ 3 * Real.logb 2 (2 * (n : ℝ) * (R : ℝ)) * (T.size : ℝ) := by
  subst hN; subst hM
  set L₀ : ℝ := Real.logb 2 (2 * (n : ℝ) * (R : ℝ))
  have hL₀ : (1 : ℝ) ≤ L₀ := one_le_logb_two_mul_n_mul_R hn hR
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1_n3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn'
  have hn_le_n3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn'
    nlinarith
  induction T generalizing depth A b S with
  | leaf =>
      have hsz := size_trimLeafBranchingTree_le hK_cpt hK_conv hK_ball hT hS
      have hsz_real : ((trimLeafBranchingTree K A b S).size : ℝ) ≤ 9 * (n : ℝ) := by
        exact_mod_cast (by omega : (trimLeafBranchingTree K A b S).size ≤ 9 * n)
      have hedges : ∀ e ∈ (trimLeafBranchingTree K A b S).edgeLabels,
          (intIneqBitSize e.1 e.2 : ℝ) ≤ 55 * (n : ℝ) ^ 2 * L₀ := by
        intro e he
        have hbd := edgeLabels_trimLeafBranchingTree_bounds K hS e he
        obtain ⟨h1, h2⟩ := leaf_coeff_bounds_le_pow hn hR
        have hN1 : 1 ≤ 10 * n * R := by nlinarith
        have ha_le : intLinfNorm e.1 ≤ (10 * n * R) ^ (5 * n) :=
          hbd.1.trans (h1.trans (Nat.pow_le_pow_right hN1 (by omega)))
        have hb_le : e.2.natAbs ≤ (10 * n * R) ^ (5 * n) :=
          hbd.2.trans (h2.trans (Nat.pow_le_pow_right hN1 (by omega)))
        have hbit := intIneqBitSize_le_of_ten_pow hn hR (by omega : 1 ≤ 5 * n) ha_le hb_le
        have hcoeff : 5 * (n : ℝ) * ((5 * n : ℕ) : ℝ) + 5 * ((5 * n : ℕ) : ℝ) +
            3 * (n : ℝ) + 2 ≤ 55 * (n : ℝ) ^ 2 := by
          push_cast
          nlinarith
        exact hbit.trans (mul_le_mul_of_nonneg_right hcoeff (by linarith))
      have hleaf_bit := bitSize_le_of_edgeLabels_bound (by positivity) hedges
      simp only [recompileTreeAux, bt_size_leaf, Nat.cast_one, mul_one]
      have hmul : ((trimLeafBranchingTree K A b S).size : ℝ) *
          (3 + 3 * (55 * (n : ℝ) ^ 2 * L₀)) ≤
          9 * (n : ℝ) * (3 + 3 * (55 * (n : ℝ) ^ 2 * L₀)) :=
        mul_le_mul_of_nonneg_right hsz_real (by positivity)
      have hfin : 9 * (n : ℝ) * (3 + 3 * (55 * (n : ℝ) ^ 2 * L₀)) ≤
          1512 * (n : ℝ) ^ 3 * L₀ := by
        have h27 : 27 * (n : ℝ) ≤ 27 * (n : ℝ) ^ 3 * L₀ := by nlinarith
        linarith [show 9 * (n : ℝ) * (3 + 3 * (55 * (n : ℝ) ^ 2 * L₀)) =
          27 * (n : ℝ) + 1485 * (n : ℝ) ^ 3 * L₀ by ring]
      exact hleaf_bit.trans (hmul.trans hfin)
  | branch a b_node l r ihl ihr =>
      set s := longToShort R (10 * n * R) ((10 * n * R) ^ (n + 2)) a b_node
      have hs := isValidSubSeq_longToShort hn hR rfl rfl a b_node
      have hS_l := validSubSeq_snocRow hS hs
      have hS_r := validSubSeq_snocRow hS
        (isValidSubSeq_flipSubSeq_longToShort hn hR rfl rfl a b_node)
      obtain ⟨hl', hr'⟩ := branch_isProofFor_snocRow hT
      have hbl := ihl (snocRow A a)
        (Fin.snoc (α := fun _ ↦ ℤ) b b_node) (Fin.snoc (α := fun _ ↦ SubSeq n) S s) hl' hS_l
      have hbr := ihr (snocRow A (-a))
        (Fin.snoc (α := fun _ ↦ ℤ) b (-b_node - 1))
        (Fin.snoc (α := fun _ ↦ SubSeq n) S (flipSubSeq s)) hr' hS_r
      obtain ⟨ha1, hb1, ha2, hb2⟩ :=
        internal_coeff_bounds_le_pow hn hR hs.2.2.2.2.1 hs.2.2.2.2.2.1
      have hk_pos : 1 ≤ (n + 2) ^ 2 := by nlinarith
      have hbit1 : (intIneqBitSize s.a' s.b' : ℝ) ≤ 95 * (n : ℝ) ^ 3 * L₀ :=
        (intIneqBitSize_le_of_ten_pow hn hR hk_pos ha1 hb1).trans
          (mul_le_mul_of_nonneg_right (internal_poly_coeff_le n hn) (by linarith))
      have hbit2 : (intIneqBitSize (-s.a') (-s.b' - 1) : ℝ) ≤ 95 * (n : ℝ) ^ 3 * L₀ :=
        (intIneqBitSize_le_of_ten_pow hn hR hk_pos ha2 hb2).trans
          (mul_le_mul_of_nonneg_right (internal_poly_coeff_le n hn) (by linarith))
      simp only [recompileTreeAux, bt_bitSize_branch, bt_size_branch, Nat.cast_add,
        Nat.cast_one, Nat.cast_ofNat]
      have hnode : (3 : ℝ) + 3 * (95 * (n : ℝ) ^ 3 * L₀) ≤ 1512 * (n : ℝ) ^ 3 * L₀ := by
        nlinarith
      linarith

/-- Total bit-size bound for `recompileTree R K T`:
`((recompileTree R K T).bitSize : ℝ) ≤ 1512 * n ^ 3 * Real.logb 2 (2 * n * R) * T.size`. -/
theorem bitSize_recompileTree_le {n R : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R)
    {K : Set (Fin n → ℝ)} (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_ball : K ⊆ l1Ball n (R : ℝ))
    {T : BranchingTree n} (hT : T.IsProofFor K) :
    ((recompileTree R K T).bitSize : ℝ) ≤
      1512 * (n : ℝ) ^ 3 * Real.logb 2 (2 * (n : ℝ) * (R : ℝ)) * (T.size : ℝ) := by
  have hpoly0 : polyhedronSet ((Matrix.of ![] : Matrix (Fin 0) (Fin n) ℤ).map Int.cast)
      (fun i : Fin 0 ↦ ((![] : Fin 0 → ℤ) i : ℝ)) = Set.univ := by
    ext x
    simp [mem_polyhedronSet_iff]
  exact bitSize_recompileTreeAux_le hn hR rfl rfl hK_cpt hK_conv hK_ball
    (Matrix.of ![]) ![] ![] (fun i ↦ Fin.elim0 i) (by rwa [hpoly0, Set.inter_univ])

/-- Theorem 1.1: Every branching proof `T` of integer infeasibility for a
compact convex set $K \subseteq R \mathbb{B}_1^n$ ($n \ge 1, R \ge 1$) can be recompiled into a
valid branching proof `T'` for `K` satisfying
- `T'.size ≤ 9 * n * T.size`,
- every edge label `(a_e, b_e)` of `T'` satisfies
  `max (intLinfNorm a_e) b_e.natAbs ≤ (10 * n * R) ^ ((n + 2) ^ 2)`,
- `(T'.bitSize : ℝ) ≤ 1512 * n ^ 3 * Real.logb 2 (2 * n * R) * T.size`. -/
theorem branchingProof_coef_bound {n R : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R)
    {K : Set (Fin n → ℝ)} (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_ball : K ⊆ l1Ball n (R : ℝ))
    {T : BranchingTree n} (hT : T.IsProofFor K) :
    ∃ T' : BranchingTree n,
      T'.IsProofFor K ∧
      T'.size ≤ 9 * n * T.size ∧
      (∀ e ∈ T'.edgeLabels,
        max (intLinfNorm e.1) e.2.natAbs ≤ (10 * n * R) ^ ((n + 2) ^ 2)) ∧
      (T'.bitSize : ℝ) ≤
        1512 * (n : ℝ) ^ 3 * Real.logb 2 (2 * (n : ℝ) * (R : ℝ)) * (T.size : ℝ) := by
  refine ⟨recompileTree R K T,
    isProofFor_recompileTree hn hR hK_cpt hK_conv hK_ball hT, ?_,
    edgeLabels_recompileTree_bounds hn hR K T,
    bitSize_recompileTree_le hn hR hK_cpt hK_conv hK_ball hT⟩
  have hsz := size_recompileTree_le hn hR hK_cpt hK_conv hK_ball hT
  have hlin : 4 * n + 5 ≤ 9 * n := by omega
  exact hsz.trans (Nat.mul_le_mul_right T.size hlin)

end Recompilation

/-! ### Two-dimensional constant-radius large-coefficient example (Section 1.4) -/

section SketchExample

/-- The two-dimensional line segment
$K_M = \{(x_0, x_1) \in \mathbb{R}^2 : M x_0 + x_1 = 1/2,\; 0 \le x_1 \le 2\}$ from Section 1.4. -/
def thinSegmentFinTwo (M : ℕ) : Set (Fin 2 → ℝ) :=
  {x | (M : ℝ) * x 0 + x 1 = 1 / 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2}

/-- Definitional unfolding of `thinSegmentFinTwo`. -/
lemma thinSegmentFinTwo_def (M : ℕ) :
    thinSegmentFinTwo M = {x | (M : ℝ) * x 0 + x 1 = 1 / 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2} := by
  rfl

/-- Membership characterization of `thinSegmentFinTwo`. -/
@[simp, grind =]
lemma mem_thinSegmentFinTwo_iff {M : ℕ} {x : Fin 2 → ℝ} :
    x ∈ thinSegmentFinTwo M ↔ (M : ℝ) * x 0 + x 1 = 1 / 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 := by
  rfl

/-- `thinSegmentFinTwo M` is contained in the constant-radius $\ell_1$-ball $4 \mathbb{B}_1^2$ for
every $M \ge 1$. -/
theorem thinSegmentFinTwo_subset_l1Ball {M : ℕ} (hM : 1 ≤ M) :
    thinSegmentFinTwo M ⊆ l1Ball 2 4 := by
  intro x hx
  rw [mem_l1Ball_iff, realL1Norm_def, Fin.sum_univ_two]
  have hM' : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hx0_abs : |x 0| ≤ 3 / 2 := by
    rw [abs_le]
    have hmul : (M : ℝ) * x 0 = 1 / 2 - x 1 := by linarith [hx.1]
    constructor <;> nlinarith [hx.2.1, hx.2.2]
  have hx1_abs : |x 1| ≤ 2 := by
    rw [abs_of_nonneg hx.2.1]
    exact hx.2.2
  linarith

/-- Branching on $M x_0 + x_1 \le 0$ or $\ge 1$ certifies integer infeasibility of
`thinSegmentFinTwo M` in a single branching step (a 3-node tree). -/
theorem isProofFor_thinSegmentFinTwo_oneStep (M : ℕ) :
    (BranchingTree.branch ![(M : ℤ), 1] 0 .leaf .leaf).IsProofFor (thinSegmentFinTwo M) := by
  constructor
  · ext x
    simp only [Set.mem_inter_iff, mem_thinSegmentFinTwo_iff, mem_halfspace_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hx hle
    simp only [intToReal_apply, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Int.cast_natCast, Int.cast_one, one_mul, Int.cast_zero] at hle
    linarith [hx.1]
  · ext x
    simp only [Set.mem_inter_iff, mem_thinSegmentFinTwo_iff, mem_halfspace_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hx hle
    simp only [intToReal_apply, dotProduct, Fin.sum_univ_two, Pi.neg_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Int.cast_neg, Int.cast_natCast, Int.cast_one, neg_mul, one_mul,
      Int.cast_sub, Int.cast_zero] at hle
    linarith [hx.1]

/-- Any 1-step branching proof `BranchingTree.branch a b .leaf .leaf` of `thinSegmentFinTwo M`
($M \ge 1$) must use a branching direction $a \in \mathbb{Z}^2$ with $\|a\|_\infty > M / 2$
(equivalently `M < 2 * intLinfNorm a`). -/
theorem thinSegmentFinTwo_oneStep_lower_bound {M : ℕ} (hM : 1 ≤ M) (a : Fin 2 → ℤ) (b : ℤ)
    (hproof : (BranchingTree.branch a b .leaf .leaf).IsProofFor (thinSegmentFinTwo M)) :
    M < 2 * intLinfNorm a := by
  rcases hproof with ⟨hl, hr⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hopen : ∀ x ∈ thinSegmentFinTwo M, (b : ℝ) < intToReal a ⬝ᵥ x ∧
      intToReal a ⬝ᵥ x < (b : ℝ) + 1 := by
    intro x hx
    have h1 : ¬ intToReal a ⬝ᵥ x ≤ (b : ℝ) := by
      intro hle
      have hmem : x ∈ thinSegmentFinTwo M ∩ halfspace (intToReal a) (b : ℝ) := ⟨hx, hle⟩
      rw [hl] at hmem
      exact hmem
    have h2 : ¬ intToReal (-a) ⬝ᵥ x ≤ ((-b - 1 : ℤ) : ℝ) := by
      intro hle
      have hmem : x ∈ thinSegmentFinTwo M ∩ halfspace (intToReal (-a)) ((-b - 1 : ℤ) : ℝ) :=
        ⟨hx, hle⟩
      rw [hr] at hmem
      exact hmem
    rw [intToReal_neg, neg_dotProduct] at h2
    push_cast at h2
    exact ⟨lt_of_not_ge h1, by linarith⟩
  have hmid : (![0, (1 / 2 : ℝ)] : Fin 2 → ℝ) ∈ thinSegmentFinTwo M := by
    simp [mem_thinSegmentFinTwo_iff]
    norm_num
  have ha1_ne : a 1 ≠ 0 := by
    intro ha1
    have hmid_open := hopen ![0, (1 / 2 : ℝ)] hmid
    have hdot0 : intToReal a ⬝ᵥ (![0, (1 / 2 : ℝ)] : Fin 2 → ℝ) = 0 := by
      simp [intToReal_apply, dotProduct, Fin.sum_univ_two, ha1]
    rw [hdot0] at hmid_open
    have hb_lt : b < 0 := by exact_mod_cast hmid_open.1
    have hb_gt : -1 < b := by
      have : (-1 : ℝ) < (b : ℝ) := by linarith [hmid_open.2]
      exact_mod_cast this
    omega
  have hp0 : (![1 / (2 * (M : ℝ)), 0] : Fin 2 → ℝ) ∈ thinSegmentFinTwo M := by
    refine ⟨?_, by norm_num, by norm_num⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  have hp2 : (![-3 / (2 * (M : ℝ)), 2] : Fin 2 → ℝ) ∈ thinSegmentFinTwo M := by
    refine ⟨?_, by norm_num, by norm_num⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  have ho0 := hopen _ hp0
  have ho2 := hopen _ hp2
  have hdiff : intToReal a ⬝ᵥ (![-3 / (2 * (M : ℝ)), 2] : Fin 2 → ℝ) -
      intToReal a ⬝ᵥ (![1 / (2 * (M : ℝ)), 0] : Fin 2 → ℝ) =
      2 * ((a 1 : ℝ) - (a 0 : ℝ) / (M : ℝ)) := by
    simp only [intToReal_apply, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    field_simp
    ring
  have habs_lt : |2 * ((a 1 : ℝ) - (a 0 : ℝ) / (M : ℝ))| < 1 := by
    rw [← hdiff, abs_lt]
    constructor <;> linarith [ho0.1, ho0.2, ho2.1, ho2.2]
  have ha1_abs : (1 : ℝ) ≤ |(a 1 : ℝ)| := by
    have : (1 : ℕ) ≤ (a 1).natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr ha1_ne)
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast this
  have htri : |(a 1 : ℝ)| - |(a 0 : ℝ) / (M : ℝ)| ≤ |(a 1 : ℝ) - (a 0 : ℝ) / (M : ℝ)| :=
    abs_sub_abs_le_abs_sub (a 1 : ℝ) ((a 0 : ℝ) / (M : ℝ))
  have hhalf : |(a 1 : ℝ) - (a 0 : ℝ) / (M : ℝ)| < 1 / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs_lt
    linarith
  have ha0_div : (1 / 2 : ℝ) < |(a 0 : ℝ)| / (M : ℝ) := by
    have : |(a 0 : ℝ) / (M : ℝ)| = |(a 0 : ℝ)| / (M : ℝ) := by
      rw [abs_div, abs_of_pos hM_pos]
    linarith
  have ha0_gt : (M : ℝ) < 2 * |(a 0 : ℝ)| := by
    have hmul := (lt_div_iff₀ hM_pos).mp ha0_div
    linarith
  have ha0_nat : M < 2 * (a 0).natAbs := by
    have hcast : |(a 0 : ℝ)| = ((a 0).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      simp
    rw [hcast] at ha0_gt
    exact_mod_cast ha0_gt
  have hle_norm : (a 0).natAbs ≤ intLinfNorm a := natAbs_le_intLinfNorm a 0
  omega

end SketchExample

/-! ### Non-vacuity witness on `unitHalfBoxFinTwo` -/

section NonVacuity

/-- Concrete two-dimensional instantiation of `branchingProof_coef_bound` on the nonempty compact
convex integer-free square `unitHalfBoxFinTwo` $= [1/4, 3/4]^2 \subseteq 2 \mathbb{B}_1^2$. -/
theorem unitHalfBox_coef_bound_nonvacuity :
    unitHalfBoxFinTwo.Nonempty ∧
    ∃ T' : BranchingTree 2,
      T'.IsProofFor unitHalfBoxFinTwo ∧
      T'.size ≤ 54 ∧
      (∀ e ∈ T'.edgeLabels, max (intLinfNorm e.1) e.2.natAbs ≤ 40 ^ 16) ∧
      (T'.bitSize : ℝ) ≤ 1512 * 2 ^ 3 * Real.logb 2 8 * 3 := by
  have hpi : unitHalfBoxFinTwo =
      Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (1 / 4 : ℝ) (3 / 4)) := by
    ext x
    exact ⟨fun hx i _ ↦ hx i, fun hx i ↦ hx i trivial⟩
  have hK_cpt : IsCompact unitHalfBoxFinTwo := by
    rw [hpi]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_conv : Convex ℝ unitHalfBoxFinTwo := by
    rw [hpi]
    exact convex_pi fun _ _ ↦ convex_Icc (1 / 4 : ℝ) (3 / 4)
  have hK_ball : unitHalfBoxFinTwo ⊆ l1Ball 2 (2 : ℝ) := by
    intro x hx
    rw [mem_l1Ball_iff, realL1Norm_def, Fin.sum_univ_two]
    have h0 := hx 0
    have h1 := hx 1
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  let T : BranchingTree 2 := .branch ![1, 0] 0 .leaf .leaf
  have hT : T.IsProofFor unitHalfBoxFinTwo := by
    constructor
    · ext x
      simp only [Set.mem_inter_iff, mem_halfspace_iff, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hx hle
      have h0 := (hx 0).1
      simp only [intToReal_apply, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero] at hle
      linarith
    · ext x
      simp only [Set.mem_inter_iff, mem_halfspace_iff, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hx hle
      have h0 := (hx 0).2
      simp only [intToReal_apply, dotProduct, Fin.sum_univ_two, Pi.neg_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_sub, neg_mul,
        one_mul, zero_mul, neg_zero, add_zero] at hle
      linarith
  obtain ⟨T', hT'_proof, hT'_sz, hT'_edge, hT'_bit⟩ :=
    branchingProof_coef_bound (n := 2) (R := 2) (by decide) (by decide) hK_cpt hK_conv hK_ball hT
  have hT_sz : T.size = 3 := by
    simp only [T, bt_size_branch, bt_size_leaf]
  refine ⟨unitHalfBoxFinTwo_nonempty, T', hT'_proof, ?_, ?_, ?_⟩
  · simpa [hT_sz] using hT'_sz
  · simpa using hT'_edge
  · rw [hT_sz] at hT'_bit
    norm_num at hT'_bit ⊢
    exact hT'_bit

end NonVacuity

end Papers.arxiv_2006_04124
