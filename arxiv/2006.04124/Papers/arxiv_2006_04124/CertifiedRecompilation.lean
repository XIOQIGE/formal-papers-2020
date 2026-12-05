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
public import Papers.arxiv_2006_04124.FarkasAndLifting
public import Papers.arxiv_2006_04124.LPBitSize
public import Papers.arxiv_2006_04124.BranchingRecompilation

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certified Branching Proof Recompilation for Rational Polytopes

This module formalizes Section 3.4 (Proof of Corollary 1.2, lines 2317–2353) and the
corresponding statement in Section 1.4 (lines 587–594) of Dadush and Tiwari, *"On the Complexity
of Branching Proofs"* (`arXiv:2006.04124v1`) under standard Lean axioms:

- Soundness of certified branching proofs (`CertifiedBranchingTree.isProofFor_toBranchingTree`):
  every valid `CertifiedBranchingTree` for $C x \le d$ yields a valid underlying `BranchingTree`
  for `polyhedronSet (C.map Rat.cast) (fun i ↦ (d i : ℝ))`.
- Bounded rational polytope $\ell_1$-radius bound (`polytope_subset_l1Ball_of_bounded`): every
  bounded rational polyhedron $K = \{x \in \mathbb{R}^n : C x \le d\}$ ($n \ge 1$) satisfies
  $1 \le r$ (`bounded_rational_polyhedron_r_pos`) and
  $K \subseteq 2^{4 L + 16 n} \mathbb{B}_1^n$ where $L = \langle C, d \rangle$, proved via
  `lp_max_ratBitSize_le` over sign vectors $y \in \{-1, 1\}^n$.
- Sparse rational Farkas leaf certification (`exists_sparse_leaf_farkas`) and recursive tree
  certification (`certifyBranchingTree`): every branching proof `U` for $K$ with edge bit-sizes
  bounded by `B_row` extends to a `CertifiedBranchingTree` of identical topology whose leaf Farkas
  certificates each have active bit-size at most
  $6 (n + 1) (\langle C \rangle + (n + 1) B_{\mathrm{row}})$.
- Corollary 1.2 (`certifiedBranchingProof_polytope_bound`): every
  branching proof $\mathcal{T}$ for a rational polytope $K = \{x \in \mathbb{R}^n : C x \le d\}$
  ($n \ge 1$, bit-size $L = \langle C, d \rangle$) admits a certified branching proof $\mathcal{T}'$
  with $|\mathcal{T}'| \le 9 n |\mathcal{T}|$, sparse certificate bit-size
  `T'.sparseBitSize ≤ 230000 * n ^ 6 * L * T.size`, and dense bit-size
  `T'.denseBitSize ≤ T'.sparseBitSize + 3 * r * T'.size + 3 * T'.leafDepthSum`.
- Encoding analysis on caterpillar trees (`caterpillarTree`,
  `caterpillar_denseBitSize_lower_bound`): any certified branching tree whose underlying binary
  tree is a right-skewed caterpillar of $k$ internal nodes ($|\mathcal{T}| = 2 k + 1$) satisfies
  `2 * T.denseBitSize ≥ 3 * k * (k + 3)` ($\Omega(|\mathcal{T}|^2)$), clarifying that the
  $O(n^6 L |\mathcal{T}|)$ proof in Section 3.4 measures active (nonzero) Farkas entries
  (`sparseBitSize`) rather than zero-padded dense leaf vectors (`denseBitSize`).
- Concrete two-dimensional non-vacuity witness on the rational square
  $[1/4, 3/4]^2$ (`unitHalfBoxPolytope_certified_nonvacuity`).

## Main declarations

- `CertifiedBranchingTree.isProofFor_toBranchingTree`.
- `bounded_rational_polyhedron_r_pos`, `polytope_subset_l1Ball_of_bounded`.
- `exists_sparse_leaf_farkas`, `certifiedBranchingProof_polytope_bound`.
- `caterpillarTree`, `caterpillar_denseBitSize_lower_bound`.
- `unitHalfBoxPolytope_certified_nonvacuity`.

## Source correspondence

- `branching-arxiv.tex` (`arXiv:2006.04124v1`):
  - Section 2.2, Definition 2.5 (L1080–1094): Certified branching proofs and soundness
    (`CertifiedBranchingTree.isProofFor_toBranchingTree`).
  - Section 1.4, Corollary 1.2 (L587–594) and Section 3.4 (L2317–2353):
    `polytope_subset_l1Ball_of_bounded`, `exists_sparse_leaf_farkas`,
    `certifiedBranchingProof_polytope_bound`.

## Formalization Notes

In Section 3.4 (L2321), the proof writes $\langle y \rangle \le 2 n$ for $y \in \{-1, 1\}^n$,
whereas Definition 2.3 gives $\langle \pm 1 \rangle = 1 + 1 + 1 = 3$ and hence
$\langle y \rangle = 4 n$; this changes only the constant in $R = 2^{O(L + n)}$ and does not affect
Corollary 1.2. Additionally, in Section 3.4 (L2344–2352), bounding the leaf certificates by
$O(n^5 L)$ per leaf counts the nonzero entries of $\lambda_{v'}$ (`sparseBitSize`), whereas dense
vector encoding of $\lambda_{v'} \in \mathbb{Q}^{r + m_{v'}}$ under Definition 2.5 (`denseBitSize`)
incurs an extra $\Omega(\sum_{v'} m_{v'})$ term that grows as $\Omega(|\mathcal{T}'|^2)$ on
unbalanced caterpillar trees (`caterpillar_denseBitSize_lower_bound`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2006_04124

/-! ### Private equation lemmas and soundness of certified branching trees -/

section TreeEquationsAndSoundness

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

private lemma cbt_size_leaf {n r depth : ℕ} (lam₁ : Fin r → ℚ) (lam₂ : Fin depth → ℚ) :
    (CertifiedBranchingTree.leaf lam₁ lam₂ : CertifiedBranchingTree n r depth).size = 1 := rfl

private lemma cbt_size_branch {n r depth : ℕ} (a : Fin n → ℤ) (b : ℤ)
    (l rt : CertifiedBranchingTree n r (depth + 1)) :
    (CertifiedBranchingTree.branch a b l rt).size = 1 + l.size + rt.size := rfl

private lemma cbt_sparseBitSize_leaf {n r depth : ℕ} (lam₁ : Fin r → ℚ) (lam₂ : Fin depth → ℚ) :
    (CertifiedBranchingTree.leaf lam₁ lam₂ : CertifiedBranchingTree n r depth).sparseBitSize =
      1 + CertifiedBranchingTree.activeCertBitSize lam₁ lam₂ := rfl

private lemma cbt_sparseBitSize_branch {n r depth : ℕ} (a : Fin n → ℤ) (b : ℤ)
    (l rt : CertifiedBranchingTree n r (depth + 1)) :
    (CertifiedBranchingTree.branch a b l rt).sparseBitSize =
      1 + 2 + intIneqBitSize a b + intIneqBitSize a b + intIneqBitSize (-a) (-b - 1) +
        l.sparseBitSize + rt.sparseBitSize := rfl

private lemma cbt_denseBitSize_leaf {n r depth : ℕ} (lam₁ : Fin r → ℚ) (lam₂ : Fin depth → ℚ) :
    (CertifiedBranchingTree.leaf lam₁ lam₂ : CertifiedBranchingTree n r depth).denseBitSize =
      1 + CertifiedBranchingTree.denseCertBitSize lam₁ lam₂ := rfl

private lemma cbt_denseBitSize_branch {n r depth : ℕ} (a : Fin n → ℤ) (b : ℤ)
    (l rt : CertifiedBranchingTree n r (depth + 1)) :
    (CertifiedBranchingTree.branch a b l rt).denseBitSize =
      1 + 2 + intIneqBitSize a b + intIneqBitSize a b + intIneqBitSize (-a) (-b - 1) +
        l.denseBitSize + rt.denseBitSize := rfl

private lemma cbt_toBranchingTree_leaf {n r depth : ℕ} (lam₁ : Fin r → ℚ) (lam₂ : Fin depth → ℚ) :
    (CertifiedBranchingTree.leaf lam₁ lam₂ : CertifiedBranchingTree n r depth).toBranchingTree =
      .leaf := rfl

private lemma cbt_toBranchingTree_branch {n r depth : ℕ} (a : Fin n → ℤ) (b : ℤ)
    (l rt : CertifiedBranchingTree n r (depth + 1)) :
    (CertifiedBranchingTree.branch a b l rt).toBranchingTree =
      .branch a b l.toBranchingTree rt.toBranchingTree := rfl

private lemma cbt_leafDepthSum_leaf {n r depth : ℕ} (lam₁ : Fin r → ℚ) (lam₂ : Fin depth → ℚ) :
    (CertifiedBranchingTree.leaf lam₁ lam₂ : CertifiedBranchingTree n r depth).leafDepthSum =
      depth := rfl

private lemma cbt_leafDepthSum_branch {n r depth : ℕ} (a : Fin n → ℤ) (b : ℤ)
    (l rt : CertifiedBranchingTree n r (depth + 1)) :
    (CertifiedBranchingTree.branch a b l rt).leafDepthSum =
      l.leafDepthSum + rt.leafDepthSum := rfl

private lemma cbt_isProofFor_def {n r : ℕ} (C : Matrix (Fin r) (Fin n) ℚ) (d : Fin r → ℚ)
    (T : CertifiedBranchingTree n r 0) :
    T.IsProofFor C d ↔ CertifiedBranchingTree.IsProofForAux C d (Matrix.of ![]) ![] T := Iff.rfl

private def snocRowCert {depth n : ℕ} (A : Matrix (Fin depth) (Fin n) ℤ) (a : Fin n → ℤ) :
    Matrix (Fin (depth + 1)) (Fin n) ℤ :=
  Fin.snoc A a

private lemma snocRowCert_castSucc {depth n : ℕ} (A : Matrix (Fin depth) (Fin n) ℤ) (a : Fin n → ℤ)
    (j : Fin depth) :
    snocRowCert A a j.castSucc = A j := by
  ext k
  change Fin.snoc (α := fun _ ↦ Fin n → ℤ) (fun i ↦ A i) a j.castSucc k = A j k
  rw [Fin.snoc_castSucc]

private lemma snocRowCert_last {depth n : ℕ} (A : Matrix (Fin depth) (Fin n) ℤ) (a : Fin n → ℤ) :
    snocRowCert A a (Fin.last depth) = a := by
  ext k
  change Fin.snoc (α := fun _ ↦ Fin n → ℤ) (fun i ↦ A i) a (Fin.last depth) k = a k
  rw [Fin.snoc_last]

private lemma polyhedronSet_snocRowCert {depth n : ℕ} (A : Matrix (Fin depth) (Fin n) ℤ)
    (rhs : Fin depth → ℤ) (a : Fin n → ℤ) (b_new : ℤ) :
    polyhedronSet ((snocRowCert A a).map (Int.cast : ℤ → ℝ))
      (fun i ↦ ((Fin.snoc (α := fun _ ↦ ℤ) rhs b_new i : ℤ) : ℝ)) =
      polyhedronSet (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (rhs i : ℝ)) ∩
        halfspace (intToReal a) (b_new : ℝ) := by
  ext x
  simp only [mem_polyhedronSet_iff, Set.mem_inter_iff, mem_halfspace_iff]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hi := h i.castSucc
      simpa [Matrix.mulVec, dotProduct, snocRowCert_castSucc, Fin.snoc_castSucc] using hi
    · have hl := h (Fin.last depth)
      simpa [Matrix.mulVec, dotProduct, intToReal_apply, snocRowCert_last, Fin.snoc_last] using hl
  · rintro ⟨hA, ha⟩ i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [Matrix.mulVec, dotProduct, intToReal_apply, snocRowCert_last, Fin.snoc_last] using ha
    · simpa [Matrix.mulVec, dotProduct, snocRowCert_castSucc, Fin.snoc_castSucc] using hA j

private lemma empty_of_farkas_cert {n r depth : ℕ} {C : Matrix (Fin r) (Fin n) ℚ} {d : Fin r → ℚ}
    {A : Matrix (Fin depth) (Fin n) ℤ} {rhs : Fin depth → ℤ}
    {lam₁ : Fin r → ℚ} {lam₂ : Fin depth → ℚ}
    (h1 : ∀ i, 0 ≤ lam₁ i) (h2 : ∀ j, 0 ≤ lam₂ j)
    (hcomb : Cᵀ *ᵥ lam₁ + (A.map (Int.cast : ℤ → ℚ))ᵀ *ᵥ lam₂ = 0)
    (hneg : d ⬝ᵥ lam₁ + (fun j ↦ (rhs j : ℚ)) ⬝ᵥ lam₂ < 0) :
    polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ)) ∩
      polyhedronSet (A.map (Int.cast : ℤ → ℝ)) (fun j ↦ (rhs j : ℝ)) = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, mem_polyhedronSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hxC hxA
  let l1 : Fin r → ℝ := fun i ↦ (lam₁ i : ℝ)
  let l2 : Fin depth → ℝ := fun j ↦ (lam₂ j : ℝ)
  have hle1 : l1 ⬝ᵥ (C.map (Rat.cast : ℚ → ℝ) *ᵥ x) ≤ l1 ⬝ᵥ (fun i ↦ (d i : ℝ)) :=
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hxC i) ((Rat.cast_nonneg (K := ℝ)).mpr (h1 i))
  have hle2 : l2 ⬝ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ x) ≤ l2 ⬝ᵥ (fun j ↦ (rhs j : ℝ)) :=
    Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hxA j) ((Rat.cast_nonneg (K := ℝ)).mpr (h2 j))
  have hsum_lhs : l1 ⬝ᵥ (C.map (Rat.cast : ℚ → ℝ) *ᵥ x) +
      l2 ⬝ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ x) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← add_dotProduct]
    have hzero : (C.map (Rat.cast : ℚ → ℝ))ᵀ *ᵥ l1 +
        (A.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ l2 = 0 := by
      ext k
      have hk := congrArg (Rat.cast : ℚ → ℝ) (congrFun hcomb k)
      simpa [l1, l2, Matrix.mulVec, dotProduct] using hk
    rw [hzero, zero_dotProduct]
  have hsum_rhs : l1 ⬝ᵥ (fun i ↦ (d i : ℝ)) + l2 ⬝ᵥ (fun j ↦ (rhs j : ℝ)) < 0 := by
    have hcast : l1 ⬝ᵥ (fun i ↦ (d i : ℝ)) + l2 ⬝ᵥ (fun j ↦ (rhs j : ℝ)) =
        ((d ⬝ᵥ lam₁ + (fun j ↦ (rhs j : ℚ)) ⬝ᵥ lam₂ : ℚ) : ℝ) := by
      simp [l1, l2, dotProduct, mul_comm]
    rw [hcast]
    exact_mod_cast hneg
  linarith

private lemma isProofFor_toBranchingTreeAux {n r : ℕ} {C : Matrix (Fin r) (Fin n) ℚ}
    {d : Fin r → ℚ} {depth : ℕ} {A : Matrix (Fin depth) (Fin n) ℤ} {rhs : Fin depth → ℤ}
    {T : CertifiedBranchingTree n r depth}
    (hT : T.IsProofForAux C d A rhs) :
    T.toBranchingTree.IsProofFor
      (polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ)) ∩
        polyhedronSet (A.map (Int.cast : ℤ → ℝ)) (fun j ↦ (rhs j : ℝ))) := by
  induction T with
  | leaf lam₁ lam₂ =>
      rcases hT with ⟨h1, h2, hcomb, hneg⟩
      rw [cbt_toBranchingTree_leaf, bt_isProofFor_leaf]
      exact empty_of_farkas_cert h1 h2 hcomb hneg
  | branch a b l rt ihl ihr =>
      rcases hT with ⟨hl, hr⟩
      have hl' := ihl (A := snocRowCert A a) hl
      have hr' := ihr (A := snocRowCert A (-a)) hr
      rw [polyhedronSet_snocRowCert, ← Set.inter_assoc] at hl' hr'
      exact ⟨hl', hr'⟩

/-- Soundness of certified branching proofs: every valid `CertifiedBranchingTree` for $C x \le d$
forgets to a valid `BranchingTree` for `polyhedronSet (C.map Rat.cast) (fun i ↦ (d i : ℝ))`. -/
theorem CertifiedBranchingTree.isProofFor_toBranchingTree {n r : ℕ}
    {C : Matrix (Fin r) (Fin n) ℚ} {d : Fin r → ℚ}
    {T : CertifiedBranchingTree n r 0} (hT : T.IsProofFor C d) :
    T.toBranchingTree.IsProofFor
      (polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ))) := by
  have hpoly0 : polyhedronSet ((Matrix.of ![] : Matrix (Fin 0) (Fin n) ℤ).map (Int.cast : ℤ → ℝ))
      (fun i : Fin 0 ↦ ((![] : Fin 0 → ℤ) i : ℝ)) = Set.univ := by
    ext x
    simp [mem_polyhedronSet_iff]
  have hres := isProofFor_toBranchingTreeAux (cbt_isProofFor_def C d T |>.mp hT)
  rwa [hpoly0, Set.inter_univ] at hres

end TreeEquationsAndSoundness

/-! ### Bounded rational polytope $\ell_1$-radius bound -/

section PolytopeRadius

/-- Any bounded rational polyhedron $\{x \in \mathbb{R}^n : C x \le d\}$ in dimension $n \ge 1$
must have at least one defining inequality (`1 ≤ r`). -/
theorem bounded_rational_polyhedron_r_pos {n r : ℕ} (hn : 1 ≤ n)
    (C : Matrix (Fin r) (Fin n) ℚ) (d : Fin r → ℚ)
    (hK_bdd : Bornology.IsBounded
      (polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ)))) :
    1 ≤ r := by
  by_contra hr
  have hr0 : r = 0 := by omega
  subst hr0
  obtain ⟨M, hM⟩ := hK_bdd.subset_closedBall (0 : Fin n → ℝ)
  let x : Fin n → ℝ := fun _ ↦ |M| + 1
  have hx_mem : x ∈ polyhedronSet ((C.map (Rat.cast : ℚ → ℝ))) (fun i : Fin 0 ↦ (d i : ℝ)) := by
    rw [mem_polyhedronSet_iff]
    intro i
    exact Fin.elim0 i
  have hdist : dist x 0 ≤ M := Metric.mem_closedBall.mp (hM hx_mem)
  have hcoord : |x ⟨0, hn⟩| ≤ ‖x‖ := by
    have := norm_le_pi_norm x ⟨0, hn⟩
    simpa only [Real.norm_eq_abs] using this
  rw [dist_zero_right] at hdist
  have habs : |M| + 1 ≤ |x ⟨0, hn⟩| := by
    dsimp only [x]
    exact le_abs_self (|M| + 1)
  have hM_le : M ≤ |M| := le_abs_self M
  linarith

private lemma three_mul_n_le_matBitSize {r n : ℕ} (hr : 1 ≤ r)
    (C : Matrix (Fin r) (Fin n) ℚ) :
    3 * n ≤ matBitSize C := by
  rw [matBitSize_def]
  have hsum : 2 * (r * n) ≤ ∑ i : Fin r, ∑ j : Fin n, ratBitSize (C i j) := by
    calc 2 * (r * n)
        = ∑ _i : Fin r, ∑ _j : Fin n, 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            ring
      _ ≤ ∑ i : Fin r, ∑ j : Fin n, ratBitSize (C i j) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ two_le_ratBitSize _
  nlinarith

/-- Bounded rational polytope $\ell_1$-radius bound: every bounded rational polyhedron
$K = \{x \in \mathbb{R}^n : C x \le d\}$ ($n \ge 1$) with $L = \langle C, d \rangle$ is contained
in $2^{4 L + 16 n} \mathbb{B}_1^n$. -/
theorem polytope_subset_l1Ball_of_bounded {n r : ℕ} (hn : 1 ≤ n)
    (C : Matrix (Fin r) (Fin n) ℚ) (d : Fin r → ℚ)
    (hK_bdd : Bornology.IsBounded
      (polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ)))) :
    polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ)) ⊆
      l1Ball n ((2 ^ (4 * (matBitSize C + vecBitSize d) + 16 * n) : ℕ) : ℝ) := by
  intro x hx
  rw [mem_l1Ball_iff]
  set K : Set (Fin n → ℝ) := polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ))
  let y : Fin n → ℚ := fun j ↦ if 0 ≤ x j then 1 else -1
  have hy_bit : vecBitSize y = 4 * n := by
    rw [vecBitSize_def]
    have h1 : ratBitSize (1 : ℚ) = 3 := by decide
    have hm1 : ratBitSize (-1 : ℚ) = 3 := by decide
    have hsum : ∑ j : Fin n, ratBitSize (y j) = 3 * n := by
      calc ∑ j : Fin n, ratBitSize (y j)
          = ∑ _j : Fin n, 3 := Finset.sum_congr rfl fun j _ ↦ by
              dsimp only [y]
              split_ifs <;> assumption
        _ = 3 * n := by simp [mul_comm]
    omega
  have hy_abs : ∀ j : Fin n, |(y j : ℝ)| = 1 := fun j ↦ by
    dsimp only [y]
    split_ifs <;> norm_num
  have hbdd : BddAbove ((fun z : Fin n → ℝ ↦ (fun j ↦ (y j : ℝ)) ⬝ᵥ z) ''
      {z : Fin n → ℝ | (C.map (Rat.cast : ℚ → ℝ)) *ᵥ z ≤ fun i ↦ (d i : ℝ)}) := by
    obtain ⟨M, hM⟩ := hK_bdd.subset_closedBall (0 : Fin n → ℝ)
    refine ⟨(n : ℝ) * max M 0, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz_norm : ‖z‖ ≤ max M 0 := by
      have hdist := Metric.mem_closedBall.mp (hM hz)
      rw [dist_zero_right] at hdist
      exact hdist.trans (le_max_left M 0)
    calc (fun j ↦ (y j : ℝ)) ⬝ᵥ z
        = ∑ j : Fin n, (y j : ℝ) * z j := rfl
      _ ≤ ∑ j : Fin n, |(y j : ℝ) * z j| := Finset.sum_le_sum fun j _ ↦ le_abs_self _
      _ ≤ ∑ _j : Fin n, max M 0 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, hy_abs j, one_mul]
            have hzj : |z j| ≤ ‖z‖ := by
              have := norm_le_pi_norm z j
              simpa only [Real.norm_eq_abs] using this
            exact hzj.trans hz_norm
      _ = (n : ℝ) * max M 0 := by simp
  have hK_ne : {z : Fin n → ℝ | (C.map (Rat.cast : ℚ → ℝ)) *ᵥ z ≤ fun i ↦ (d i : ℝ)}.Nonempty :=
    ⟨x, hx⟩
  obtain ⟨opt, _, hsup_eq, hopt_bit⟩ := lp_max_ratBitSize_le hn C d y hK_ne hbdd
  have hdot_eq : realL1Norm x = (fun j ↦ (y j : ℝ)) ⬝ᵥ x := by
    rw [realL1Norm_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [y]
    split_ifs with hxj
    · simp [abs_of_nonneg hxj]
    · simp [abs_of_neg (lt_of_not_ge hxj)]
  have hdot_le : (fun j ↦ (y j : ℝ)) ⬝ᵥ x ≤ (opt : ℝ) := by
    rw [← hsup_eq]
    exact le_csSup hbdd ⟨x, hx, rfl⟩
  have hopt_lt : |(opt : ℝ)| < (2 : ℝ) ^ ratBitSize opt := abs_rat_lt_two_pow_ratBitSize opt
  have hexp_le : ratBitSize opt ≤ 4 * (matBitSize C + vecBitSize d) + 16 * n := by
    rw [hy_bit] at hopt_bit
    omega
  have hpow_le : (2 : ℝ) ^ ratBitSize opt ≤
      ((2 ^ (4 * (matBitSize C + vecBitSize d) + 16 * n) : ℕ) : ℝ) := by
    push_cast
    exact pow_le_pow_right₀ (by norm_num) hexp_le
  have hopt_le_abs : (opt : ℝ) ≤ |(opt : ℝ)| := le_abs_self (opt : ℝ)
  linarith

end PolytopeRadius

/-! ### Sparse rational Farkas leaf certification and recursive tree certification -/

section SparseLeafCertification

/-- Sparse rational Farkas certificate at an infeasible leaf: if
`polyhedronSet (C.map Rat.cast) d ∩ polyhedronSet (A.map Int.cast) rhs = ∅` and every row of `A`
has vector bit-size at most `B_row`, then there exist nonnegative rational multipliers
`lam₁ : Fin r → ℚ` and `lam₂ : Fin depth → ℚ` certifying infeasibility with active bit-size at
most `6 * (n + 1) * (matBitSize C + (n + 1) * B_row)`. -/
theorem exists_sparse_leaf_farkas {n r depth : ℕ} (hn : 1 ≤ n)
    (C : Matrix (Fin r) (Fin n) ℚ) (d : Fin r → ℚ)
    (A : Matrix (Fin depth) (Fin n) ℤ) (rhs : Fin depth → ℤ) (B_row : ℕ)
    (hEmpty : polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ)) ∩
      polyhedronSet (A.map (Int.cast : ℤ → ℝ)) (fun j ↦ (rhs j : ℝ)) = ∅)
    (hRow : ∀ j : Fin depth, vecBitSize (fun k ↦ (A j k : ℚ)) ≤ B_row) :
    ∃ (lam₁ : Fin r → ℚ) (lam₂ : Fin depth → ℚ),
      (∀ i, 0 ≤ lam₁ i) ∧
      (∀ j, 0 ≤ lam₂ j) ∧
      Cᵀ *ᵥ lam₁ + (A.map (Int.cast : ℤ → ℚ))ᵀ *ᵥ lam₂ = 0 ∧
      d ⬝ᵥ lam₁ + (fun j ↦ (rhs j : ℚ)) ⬝ᵥ lam₂ < 0 ∧
      CertifiedBranchingTree.activeCertBitSize lam₁ lam₂ ≤
        6 * (n + 1) * (matBitSize C + (n + 1) * B_row) := by
  classical
  let M : Matrix (Fin (r + depth)) (Fin n) ℚ :=
    Matrix.of fun i k ↦ Fin.addCases (fun i₁ ↦ C i₁ k) (fun i₂ ↦ (A i₂ k : ℚ)) i
  let bAll : Fin (r + depth) → ℚ :=
    Fin.addCases d (fun i₂ ↦ (rhs i₂ : ℚ))
  have hno_rat : ¬ ∃ x : Fin n → ℚ, M *ᵥ x ≤ bAll := by
    rintro ⟨x, hx⟩
    let xR : Fin n → ℝ := fun k ↦ (x k : ℝ)
    have hxC : xR ∈ polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ)) := by
      rw [mem_polyhedronSet_iff]
      intro i
      have hi := hx (Fin.castAdd depth i)
      simp only [M, bAll, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.addCases_left] at hi
      simpa [xR, Matrix.mulVec, dotProduct] using (Rat.cast_le (K := ℝ)).mpr hi
    have hxA : xR ∈ polyhedronSet (A.map (Int.cast : ℤ → ℝ)) (fun j ↦ (rhs j : ℝ)) := by
      rw [mem_polyhedronSet_iff]
      intro j
      have hj := hx (Fin.natAdd r j)
      simp only [M, bAll, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.addCases_right] at hj
      simpa [xR, Matrix.mulVec, dotProduct] using (Rat.cast_le (K := ℝ)).mpr hj
    have hmem : xR ∈ polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ)) ∩
        polyhedronSet (A.map (Int.cast : ℤ → ℝ)) (fun j ↦ (rhs j : ℝ)) := ⟨hxC, hxA⟩
    rw [hEmpty] at hmem
    exact hmem
  have hfeas_dual : ∃ lam : Fin (r + depth) → ℚ,
      (∀ i, 0 ≤ lam i) ∧ Mᵀ *ᵥ lam = 0 ∧ bAll ⬝ᵥ lam < 0 := by
    have hdual := (Matrix.exists_mulVec_le_iff_not_exists_dual M bAll).not.mp hno_rat
    push Not at hdual
    obtain ⟨w, hw1, hw2, hw3⟩ := hdual
    exact ⟨w, hw1, hw2, by rwa [dotProduct_comm]⟩
  obtain ⟨lamStar, ⟨hnonneg, htr, hdot_lt⟩, hcard, hactive, _⟩ :=
    exists_small_farkas_ray hn M bAll hfeas_dual
  let lam₁ : Fin r → ℚ := fun i ↦ lamStar (Fin.castAdd depth i)
  let lam₂ : Fin depth → ℚ := fun j ↦ lamStar (Fin.natAdd r j)
  have hcomb : Cᵀ *ᵥ lam₁ + (A.map (Int.cast : ℤ → ℚ))ᵀ *ᵥ lam₂ = 0 := by
    ext k
    have hk := congrFun htr k
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.zero_apply,
      Pi.add_apply] at hk ⊢
    rw [Fin.sum_univ_add] at hk
    simpa [M, lam₁, lam₂, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] using hk
  have hneg : d ⬝ᵥ lam₁ + (fun j ↦ (rhs j : ℚ)) ⬝ᵥ lam₂ < 0 := by
    simp only [dotProduct] at hdot_lt ⊢
    rw [Fin.sum_univ_add] at hdot_lt
    simpa [bAll, lam₁, lam₂, Fin.addCases_left, Fin.addCases_right] using hdot_lt
  have hactive_eq : CertifiedBranchingTree.activeCertBitSize lam₁ lam₂ =
      ∑ i : Fin (r + depth), if lamStar i = 0 then 0 else ratBitSize (lamStar i) := by
    rw [Fin.sum_univ_add]
    rfl
  set supp := Finset.univ.filter (fun i : Fin (r + depth) ↦ lamStar i ≠ 0)
  have hsupp_sum_le :
      (∑ i ∈ supp, (n + ∑ k : Fin n, ratBitSize (M i k))) ≤
        matBitSize C + (n + 1) * B_row := by
    have hsplit : (∑ i ∈ supp, (n + ∑ k : Fin n, ratBitSize (M i k))) =
        (∑ i : Fin r, if lam₁ i ≠ 0 then n + ∑ k : Fin n, ratBitSize (C i k) else 0) +
        (∑ j : Fin depth, if lam₂ j ≠ 0 then
          n + ∑ k : Fin n, ratBitSize ((A j k : ℤ) : ℚ) else 0) := by
      rw [Finset.sum_filter, Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [M, lam₁, Fin.addCases_left]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [M, lam₂, Fin.addCases_right]
    rw [hsplit]
    have hleft : (∑ i : Fin r, if lam₁ i ≠ 0 then n + ∑ k : Fin n, ratBitSize (C i k) else 0) ≤
        matBitSize C := by
      calc (∑ i : Fin r, if lam₁ i ≠ 0 then n + ∑ k : Fin n, ratBitSize (C i k) else 0)
          ≤ ∑ i : Fin r, (n + ∑ k : Fin n, ratBitSize (C i k)) :=
              Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
        _ = matBitSize C := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul, matBitSize_def]
    have hright : (∑ j : Fin depth, if lam₂ j ≠ 0 then
        n + ∑ k : Fin n, ratBitSize ((A j k : ℤ) : ℚ) else 0) ≤ (n + 1) * B_row := by
      let supp₂ := Finset.univ.filter (fun j : Fin depth ↦ lam₂ j ≠ 0)
      have hcard₂ : supp₂.card ≤ n + 1 := by
        have hsub : supp₂.map ⟨Fin.natAdd r, Fin.natAdd_injective depth r⟩ ⊆ supp := by
          intro x hx
          rcases Finset.mem_map.mp hx with ⟨j, hj, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
        calc supp₂.card
            = (supp₂.map ⟨Fin.natAdd r, Fin.natAdd_injective depth r⟩).card :=
                (Finset.card_map _).symm
          _ ≤ supp.card := Finset.card_le_card hsub
          _ ≤ n + 1 := hcard
      calc (∑ j : Fin depth, if lam₂ j ≠ 0 then
            n + ∑ k : Fin n, ratBitSize ((A j k : ℤ) : ℚ) else 0)
          = ∑ j ∈ supp₂, (n + ∑ k : Fin n, ratBitSize ((A j k : ℤ) : ℚ)) :=
              (Finset.sum_filter _ _).symm
        _ ≤ ∑ _j ∈ supp₂, B_row := Finset.sum_le_sum fun j _ ↦ by
              simpa [vecBitSize_def] using hRow j
        _ = supp₂.card * B_row := by simp
        _ ≤ (n + 1) * B_row := Nat.mul_le_mul_right B_row hcard₂
    exact Nat.add_le_add hleft hright
  refine ⟨lam₁, lam₂, fun i ↦ hnonneg (Fin.castAdd depth i), fun j ↦ hnonneg (Fin.natAdd r j),
    hcomb, hneg, ?_⟩
  rw [hactive_eq]
  exact hactive.trans (Nat.mul_le_mul_left (6 * (n + 1)) hsupp_sum_le)

private lemma exists_certified_tree_aux {n r : ℕ} (hn : 1 ≤ n)
    (C : Matrix (Fin r) (Fin n) ℚ) (d : Fin r → ℚ) (B_row : ℕ)
    {depth : ℕ} (A : Matrix (Fin depth) (Fin n) ℤ) (rhs : Fin depth → ℤ)
    (hRowA : ∀ j : Fin depth, vecBitSize (fun k ↦ (A j k : ℚ)) ≤ B_row)
    (U : BranchingTree n)
    (hU : U.IsProofFor
      (polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ)) ∩
        polyhedronSet (A.map (Int.cast : ℤ → ℝ)) (fun j ↦ (rhs j : ℝ))))
    (hEdges : ∀ e ∈ U.edgeLabels, intIneqBitSize e.1 e.2 ≤ B_row) :
    ∃ T_cert : CertifiedBranchingTree n r depth,
      T_cert.IsProofForAux C d A rhs ∧
      T_cert.toBranchingTree = U ∧
      T_cert.size = U.size ∧
      T_cert.sparseBitSize ≤
        U.bitSize + U.size * (6 * (n + 1) * (matBitSize C + (n + 1) * B_row)) := by
  induction U generalizing depth A rhs with
  | leaf =>
      rw [bt_isProofFor_leaf] at hU
      obtain ⟨lam₁, lam₂, h1, h2, hcomb, hneg, hbit⟩ :=
        exists_sparse_leaf_farkas hn C d A rhs B_row hU hRowA
      refine ⟨.leaf lam₁ lam₂, ⟨h1, h2, hcomb, hneg⟩, rfl, rfl, ?_⟩
      rw [cbt_sparseBitSize_leaf, bt_bitSize_leaf, bt_size_leaf, one_mul]
      omega
  | branch a b l rt ihl ihr =>
      rcases hU with ⟨hl, hr⟩
      have hl' : l.IsProofFor
          (polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ)) ∩
            polyhedronSet ((snocRowCert A a).map (Int.cast : ℤ → ℝ))
              (fun j ↦ ((Fin.snoc (α := fun _ ↦ ℤ) rhs b j : ℤ) : ℝ))) := by
        rwa [polyhedronSet_snocRowCert, ← Set.inter_assoc]
      have hr' : rt.IsProofFor
          (polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ)) ∩
            polyhedronSet ((snocRowCert A (-a)).map (Int.cast : ℤ → ℝ))
              (fun j ↦ ((Fin.snoc (α := fun _ ↦ ℤ) rhs (-b - 1) j : ℤ) : ℝ))) := by
        rwa [polyhedronSet_snocRowCert, ← Set.inter_assoc]
      have ha_row : vecBitSize (fun k ↦ (a k : ℚ)) ≤ B_row := by
        have hab := hEdges (a, b) (by rw [bt_edgeLabels_branch]; simp)
        dsimp only at hab
        rw [intIneqBitSize_def] at hab
        omega
      have hnega_row : vecBitSize (fun k ↦ ((-a) k : ℚ)) ≤ B_row := by
        have hab := hEdges (-a, -b - 1) (by rw [bt_edgeLabels_branch]; simp)
        dsimp only at hab
        rw [intIneqBitSize_def] at hab
        omega
      have hRowA_l : ∀ j : Fin (depth + 1),
          vecBitSize (fun k ↦ (snocRowCert A a j k : ℚ)) ≤ B_row :=
        fun j ↦ Fin.lastCases (by simpa [snocRowCert_last] using ha_row)
          (fun i ↦ by simpa [snocRowCert_castSucc] using hRowA i) j
      have hRowA_r : ∀ j : Fin (depth + 1),
          vecBitSize (fun k ↦ (snocRowCert A (-a) j k : ℚ)) ≤ B_row :=
        fun j ↦ Fin.lastCases (by simpa [snocRowCert_last] using hnega_row)
          (fun i ↦ by simpa [snocRowCert_castSucc] using hRowA i) j
      have hl_edges : ∀ e ∈ l.edgeLabels, intIneqBitSize e.1 e.2 ≤ B_row :=
        fun e he ↦ hEdges e (by rw [bt_edgeLabels_branch]; simp [he])
      have hr_edges : ∀ e ∈ rt.edgeLabels, intIneqBitSize e.1 e.2 ≤ B_row :=
        fun e he ↦ hEdges e (by rw [bt_edgeLabels_branch]; simp [he])
      obtain ⟨Tl, hTl_proof, hTl_to, hTl_sz, hTl_bit⟩ :=
        ihl (snocRowCert A a) (Fin.snoc (α := fun _ ↦ ℤ) rhs b) hRowA_l hl' hl_edges
      obtain ⟨Tr, hTr_proof, hTr_to, hTr_sz, hTr_bit⟩ :=
        ihr (snocRowCert A (-a)) (Fin.snoc (α := fun _ ↦ ℤ) rhs (-b - 1)) hRowA_r hr' hr_edges
      refine ⟨.branch a b Tl Tr, ⟨hTl_proof, hTr_proof⟩, ?_, ?_, ?_⟩
      · rw [cbt_toBranchingTree_branch, hTl_to, hTr_to]
      · rw [cbt_size_branch, bt_size_branch, hTl_sz, hTr_sz]
      · rw [cbt_sparseBitSize_branch, bt_bitSize_branch, bt_size_branch]
        set C_leaf : ℕ := 6 * (n + 1) * (matBitSize C + (n + 1) * B_row)
        have hdist : (1 + l.size + rt.size) * C_leaf =
            C_leaf + l.size * C_leaf + rt.size * C_leaf := by ring
        omega

end SparseLeafCertification

/-! ### Corollary 1.2: Certified branching proof recompilation -/

section CertifiedRecompilation

private lemma logb_two_mul_n_mul_R_le {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (C : Matrix (Fin r) (Fin n) ℚ) (d : Fin r → ℚ) :
    Real.logb 2 (2 * (n : ℝ) *
      ((2 ^ (4 * (matBitSize C + vecBitSize d) + 16 * n) : ℕ) : ℝ)) ≤
      10 * ((matBitSize C + vecBitSize d : ℕ) : ℝ) := by
  set L : ℕ := matBitSize C + vecBitSize d
  have h3n_le_L : 3 * n ≤ L := (three_mul_n_le_matBitSize hr C).trans (Nat.le_add_right _ _)
  have h2n_le_pow : 2 * n ≤ 2 ^ (2 * n) := by
    have := Nat.lt_two_pow_self (n := 2 * n)
    omega
  have hprod_le : 2 * n * 2 ^ (4 * L + 16 * n) ≤ 2 ^ (10 * L) := by
    calc 2 * n * 2 ^ (4 * L + 16 * n)
        ≤ 2 ^ (2 * n) * 2 ^ (4 * L + 16 * n) := Nat.mul_le_mul_right _ h2n_le_pow
      _ = 2 ^ (4 * L + 18 * n) := by rw [← Nat.pow_add]; congr 1; ring
      _ ≤ 2 ^ (10 * L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hprod_real : 2 * (n : ℝ) * ((2 ^ (4 * L + 16 * n) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (10 * L) := by
    have hcast : ((2 * n * 2 ^ (4 * L + 16 * n) : ℕ) : ℝ) ≤ ((2 ^ (10 * L) : ℕ) : ℝ) := by
      exact_mod_cast hprod_le
    simpa [Nat.cast_mul, Nat.cast_pow] using hcast
  have hpos : (0 : ℝ) < 2 * (n : ℝ) * ((2 ^ (4 * L + 16 * n) : ℕ) : ℝ) := by
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  calc Real.logb 2 (2 * (n : ℝ) * ((2 ^ (4 * L + 16 * n) : ℕ) : ℝ))
      ≤ Real.logb 2 ((2 : ℝ) ^ (10 * L)) := Real.logb_le_logb_of_le (by norm_num) hpos hprod_real
    _ = ((10 * L : ℕ) : ℝ) := by
          rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
    _ = 10 * (L : ℝ) := by push_cast; ring

/-- Corollary 1.2: Let $K = \{x \in \mathbb{R}^n : C x \le d\}$ be a
rational polytope (bounded rational polyhedron) with $n \ge 1$, $C \in \mathbb{Q}^{r \times n}$,
$d \in \mathbb{Q}^r$, and bit-size $L = \langle C, d \rangle$. Every branching proof `T` for $K$
can be recompiled into a valid certified branching proof `T'` for $C x \le d$ such that:
- `T'.size ≤ 9 * n * T.size`,
- `T'.sparseBitSize ≤ 230000 * n ^ 6 * L * T.size`,
- `T'.denseBitSize ≤ T'.sparseBitSize + 3 * r * T'.size + 3 * T'.leafDepthSum`. -/
theorem certifiedBranchingProof_polytope_bound {n r : ℕ} (hn : 1 ≤ n)
    (C : Matrix (Fin r) (Fin n) ℚ) (d : Fin r → ℚ)
    (hK_bdd : Bornology.IsBounded
      (polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ))))
    {T : BranchingTree n}
    (hT : T.IsProofFor (polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ)))) :
    let L : ℕ := matBitSize C + vecBitSize d
    ∃ T' : CertifiedBranchingTree n r 0,
      T'.IsProofFor C d ∧
      T'.size ≤ 9 * n * T.size ∧
      T'.sparseBitSize ≤ 230000 * n ^ 6 * L * T.size ∧
      T'.denseBitSize ≤ T'.sparseBitSize + 3 * r * T'.size + 3 * T'.leafDepthSum := by
  dsimp only
  set K : Set (Fin n → ℝ) := polyhedronSet (C.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (d i : ℝ))
  set L : ℕ := matBitSize C + vecBitSize d
  have hr : 1 ≤ r := bounded_rational_polyhedron_r_pos hn C d hK_bdd
  have hK_cpt : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_polyhedronSet _ _) hK_bdd
  have hK_conv : Convex ℝ K := convex_polyhedronSet _ _
  set R : ℕ := 2 ^ (4 * L + 16 * n)
  have hR : 1 ≤ R := Nat.one_le_pow _ 2 (by norm_num)
  have hK_ball : K ⊆ l1Ball n (R : ℝ) := polytope_subset_l1Ball_of_bounded hn C d hK_bdd
  set U : BranchingTree n := recompileTree R K T
  have hU_proof : U.IsProofFor K := isProofFor_recompileTree hn hR hK_cpt hK_conv hK_ball hT
  have hU_sz : U.size ≤ 9 * n * T.size := by
    have h := size_recompileTree_le hn hR hK_cpt hK_conv hK_ball hT
    exact h.trans (Nat.mul_le_mul_right T.size (by omega))
  have hlog : Real.logb 2 (2 * (n : ℝ) * (R : ℝ)) ≤ 10 * (L : ℝ) :=
    logb_two_mul_n_mul_R_le hn hr C d
  have hU_edges : ∀ e ∈ U.edgeLabels, intIneqBitSize e.1 e.2 ≤ 950 * n ^ 3 * L := by
    intro e he
    have hreal := intIneqBitSize_edgeLabels_recompileTree_le hn hR K T e he
    have hle : (intIneqBitSize e.1 e.2 : ℝ) ≤ ((950 * n ^ 3 * L : ℕ) : ℝ) := by
      have h1 : 95 * (n : ℝ) ^ 3 * Real.logb 2 (2 * (n : ℝ) * (R : ℝ)) ≤
          95 * (n : ℝ) ^ 3 * (10 * (L : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      have h2 : 95 * (n : ℝ) ^ 3 * (10 * (L : ℝ)) = ((950 * n ^ 3 * L : ℕ) : ℝ) := by
        push_cast
        ring
      linarith
    exact_mod_cast hle
  have hU_bit : U.bitSize ≤ 15120 * n ^ 3 * L * T.size := by
    have hreal := bitSize_recompileTree_le hn hR hK_cpt hK_conv hK_ball hT
    have hle : (U.bitSize : ℝ) ≤ ((15120 * n ^ 3 * L * T.size : ℕ) : ℝ) := by
      have h1 : 1512 * (n : ℝ) ^ 3 * Real.logb 2 (2 * (n : ℝ) * (R : ℝ)) * (T.size : ℝ) ≤
          1512 * (n : ℝ) ^ 3 * (10 * (L : ℝ)) * (T.size : ℝ) := by
        have hnonneg : (0 : ℝ) ≤ (T.size : ℝ) := Nat.cast_nonneg _
        have hm := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 1512 * (n : ℝ) ^ 3)
        exact mul_le_mul_of_nonneg_right hm hnonneg
      have h2 : 1512 * (n : ℝ) ^ 3 * (10 * (L : ℝ)) * (T.size : ℝ) =
          ((15120 * n ^ 3 * L * T.size : ℕ) : ℝ) := by
        push_cast
        ring
      linarith
    exact_mod_cast hle
  have hpoly0 : polyhedronSet ((Matrix.of ![] : Matrix (Fin 0) (Fin n) ℤ).map (Int.cast : ℤ → ℝ))
      (fun i : Fin 0 ↦ ((![] : Fin 0 → ℤ) i : ℝ)) = Set.univ := by
    ext x
    simp [mem_polyhedronSet_iff]
  obtain ⟨T_cert, hT_proof, _, hT_sz, hT_sparse⟩ :=
    exists_certified_tree_aux hn C d (950 * n ^ 3 * L) (Matrix.of ![]) ![]
      (fun i ↦ Fin.elim0 i) U (by rwa [hpoly0, Set.inter_univ]) hU_edges
  have hn1 : n + 1 ≤ 2 * n := by omega
  have h1_le_n4 : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n hn
  have h1_le_n3 : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n hn
  have hleaf_bd : 6 * (n + 1) * (matBitSize C + (n + 1) * (950 * n ^ 3 * L)) ≤
      22812 * n ^ 5 * L := by
    have hC_le : matBitSize C ≤ L := Nat.le_add_right _ _
    have hinner : matBitSize C + (n + 1) * (950 * n ^ 3 * L) ≤ 1901 * n ^ 4 * L := by
      have h2 : (n + 1) * (950 * n ^ 3 * L) ≤ 2 * n * (950 * n ^ 3 * L) :=
        Nat.mul_le_mul_right _ hn1
      have h1 : matBitSize C ≤ n ^ 4 * L := hC_le.trans (Nat.le_mul_of_pos_left L h1_le_n4)
      calc matBitSize C + (n + 1) * (950 * n ^ 3 * L)
          ≤ n ^ 4 * L + 2 * n * (950 * n ^ 3 * L) := Nat.add_le_add h1 h2
        _ = 1901 * n ^ 4 * L := by ring
    calc 6 * (n + 1) * (matBitSize C + (n + 1) * (950 * n ^ 3 * L))
        ≤ 6 * (2 * n) * (1901 * n ^ 4 * L) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 6 hn1) hinner
      _ = 22812 * n ^ 5 * L := by ring
  have hsparse_final : T_cert.sparseBitSize ≤ 230000 * n ^ 6 * L * T.size := by
    have hU_bit_le : U.bitSize ≤ 15120 * n ^ 6 * L * T.size := by
      have hn3_le_n6 : n ^ 3 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by decide)
      calc U.bitSize ≤ 15120 * n ^ 3 * L * T.size := hU_bit
        _ ≤ 15120 * n ^ 6 * L * T.size := by gcongr
    calc T_cert.sparseBitSize
        ≤ U.bitSize + U.size * (6 * (n + 1) * (matBitSize C + (n + 1) * (950 * n ^ 3 * L))) :=
            hT_sparse
      _ ≤ 15120 * n ^ 6 * L * T.size + (9 * n * T.size) * (22812 * n ^ 5 * L) :=
            Nat.add_le_add hU_bit_le (Nat.mul_le_mul hU_sz hleaf_bd)
      _ = 220428 * n ^ 6 * L * T.size := by ring
      _ ≤ 230000 * n ^ 6 * L * T.size := by gcongr; norm_num
  refine ⟨T_cert, hT_proof, hT_sz.symm ▸ hU_sz, hsparse_final,
    CertifiedBranchingTree.denseBitSize_le_sparseBitSize_add T_cert⟩

end CertifiedRecompilation

/-! ### Caterpillar tree dense-encoding discrepancy (Section 3.4) -/

section CaterpillarDiscrepancy

/-- Right-skewed caterpillar branching tree of `k` internal nodes (size `2 * k + 1`) in
$\mathbb{R}^2$: every internal node has a `.leaf` left child and recurses on the right child. -/
def caterpillarTree : ℕ → BranchingTree 2
  | 0 => .leaf
  | k + 1 => .branch ![1, 0] 0 .leaf (caterpillarTree k)

/-- Definitional unfolding of `caterpillarTree 0`. -/
lemma caterpillarTree_zero : caterpillarTree 0 = .leaf := by
  rfl

/-- Definitional unfolding of `caterpillarTree (k + 1)`. -/
lemma caterpillarTree_succ (k : ℕ) :
    caterpillarTree (k + 1) = .branch ![1, 0] 0 .leaf (caterpillarTree k) := by
  rfl

/-- The caterpillar tree `caterpillarTree k` has exactly `2 * k + 1` nodes. -/
theorem size_caterpillarTree (k : ℕ) : (caterpillarTree k).size = 2 * k + 1 := by
  induction k with
  | zero => rw [caterpillarTree_zero, bt_size_leaf]
  | succ k ih =>
      rw [caterpillarTree_succ, bt_size_branch, bt_size_leaf, ih]
      omega

private lemma leafDepthSum_caterpillar_aux {r : ℕ} :
    ∀ (k depth : ℕ) (T : CertifiedBranchingTree 2 r depth),
      T.toBranchingTree = caterpillarTree k →
      T.size = 2 * k + 1 ∧ 2 * T.leafDepthSum = 2 * (k + 1) * depth + k * (k + 3) := by
  intro k
  induction k with
  | zero =>
      intro depth T hT
      cases T with
      | leaf lam₁ lam₂ =>
          rw [cbt_size_leaf, cbt_leafDepthSum_leaf]
          omega
      | branch a b l rt =>
          rw [cbt_toBranchingTree_branch, caterpillarTree_zero] at hT
          cases hT
  | succ k ih =>
      intro depth T hT
      cases T with
      | leaf lam₁ lam₂ =>
          rw [cbt_toBranchingTree_leaf, caterpillarTree_succ] at hT
          cases hT
      | branch a b l rt =>
          rw [cbt_toBranchingTree_branch, caterpillarTree_succ] at hT
          injection hT with _ _ hl_eq hrt_eq
          cases l with
          | branch _ _ _ _ =>
              rw [cbt_toBranchingTree_branch] at hl_eq
              cases hl_eq
          | leaf lam₁ lam₂ =>
              obtain ⟨hsz, hdep⟩ := ih (depth + 1) rt hrt_eq
              rw [cbt_size_branch, cbt_size_leaf, cbt_leafDepthSum_branch, cbt_leafDepthSum_leaf]
              constructor
              · omega
              · nlinarith

private lemma three_mul_leafDepthSum_le_denseBitSize {n r depth : ℕ}
    (T : CertifiedBranchingTree n r depth) :
    3 * T.leafDepthSum ≤ T.denseBitSize := by
  induction T with
  | @leaf d lam₁ lam₂ =>
      rw [cbt_leafDepthSum_leaf, cbt_denseBitSize_leaf]
      change 3 * d ≤ 1 + (vecBitSize lam₁ + vecBitSize lam₂)
      have hvec : 3 * d ≤ vecBitSize lam₂ := by
        rw [vecBitSize_def]
        have hsum : 2 * d ≤ ∑ j : Fin d, ratBitSize (lam₂ j) := by
          calc 2 * d
              = ∑ _j : Fin d, 2 := by simp [mul_comm]
            _ ≤ ∑ j : Fin d, ratBitSize (lam₂ j) :=
                Finset.sum_le_sum fun j _ ↦ two_le_ratBitSize _
        omega
      omega
  | branch a b l rt ihl ihr =>
      rw [cbt_leafDepthSum_branch, cbt_denseBitSize_branch]
      omega

/-- Any certified branching tree `T : CertifiedBranchingTree 2 r 0` whose underlying tree is
`caterpillarTree k` has `T.size = 2 * k + 1` yet satisfies
`2 * T.denseBitSize ≥ 3 * k * (k + 3)` ($\Omega(|\mathcal{T}|^2)$), demonstrating that dense
zero-padded leaf Farkas vectors cannot achieve the $O(n^6 L |\mathcal{T}|)$ bit-size bound of
Section 3.4 on unbalanced trees without sparse active-entry encoding. -/
theorem caterpillar_denseBitSize_lower_bound {r : ℕ} (k : ℕ)
    (T : CertifiedBranchingTree 2 r 0) (hT : T.toBranchingTree = caterpillarTree k) :
    T.size = 2 * k + 1 ∧ 3 * k * (k + 3) ≤ 2 * T.denseBitSize := by
  obtain ⟨hsz, hdep⟩ := leafDepthSum_caterpillar_aux k 0 T hT
  have hdense := three_mul_leafDepthSum_le_denseBitSize T
  refine ⟨hsz, ?_⟩
  nlinarith

end CaterpillarDiscrepancy

/-! ### Two-dimensional non-vacuity witness on `unitHalfBoxFinTwo` -/

section NonVacuity

/-- Constraint matrix $C \in \mathbb{Q}^{4 \times 2}$ defining the rational square
$[1/4, 3/4]^2 \subseteq \mathbb{R}^2$. -/
def unitHalfBoxMat : Matrix (Fin 4) (Fin 2) ℚ :=
  !![1, 0; -1, 0; 0, 1; 0, -1]

/-- Right-hand side vector $d \in \mathbb{Q}^4$ defining the rational square
$[1/4, 3/4]^2 \subseteq \mathbb{R}^2$. -/
def unitHalfBoxRHS : Fin 4 → ℚ :=
  ![3 / 4, -1 / 4, 3 / 4, -1 / 4]

/-- The rational polyhedron defined by `unitHalfBoxMat` and `unitHalfBoxRHS` equals
`unitHalfBoxFinTwo`. -/
theorem polyhedronSet_unitHalfBoxMat_eq :
    polyhedronSet (unitHalfBoxMat.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (unitHalfBoxRHS i : ℝ)) =
      unitHalfBoxFinTwo := by
  ext x
  simp only [mem_polyhedronSet_iff]
  constructor
  · intro h i
    fin_cases i
    · have h0 := h 0
      have h1 := h 1
      simp only [unitHalfBoxMat, unitHalfBoxRHS, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one] at h0 h1
      norm_num at h0 h1
      change (1 / 4 : ℝ) ≤ x 0 ∧ x 0 ≤ 3 / 4
      exact ⟨by linarith, by linarith⟩
    · have h2 := h 2
      have h3 := h 3
      simp only [unitHalfBoxMat, unitHalfBoxRHS, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one] at h2 h3
      norm_num at h2 h3
      change (1 / 4 : ℝ) ≤ x 1 ∧ x 1 ≤ 3 / 4
      exact ⟨by linarith, by linarith⟩
  · intro hx i
    have h0 := hx 0
    have h1 := hx 1
    fin_cases i <;>
    · simp only [unitHalfBoxMat, unitHalfBoxRHS, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num
      linarith

/-- Concrete two-dimensional instantiation of `certifiedBranchingProof_polytope_bound` on the
nonempty rational polytope `unitHalfBoxFinTwo` $= [1/4, 3/4]^2$. -/
theorem unitHalfBoxPolytope_certified_nonvacuity :
    unitHalfBoxFinTwo.Nonempty ∧
    ∃ T' : CertifiedBranchingTree 2 4 0,
      T'.IsProofFor unitHalfBoxMat unitHalfBoxRHS ∧
      T'.toBranchingTree.IsProofFor unitHalfBoxFinTwo ∧
      T'.size ≤ 54 ∧
      T'.sparseBitSize ≤
        230000 * 2 ^ 6 * (matBitSize unitHalfBoxMat + vecBitSize unitHalfBoxRHS) * 3 := by
  have hpi : unitHalfBoxFinTwo =
      Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (1 / 4 : ℝ) (3 / 4)) := by
    ext x
    exact ⟨fun hx i _ ↦ hx i, fun hx i ↦ hx i trivial⟩
  have hK_cpt : IsCompact unitHalfBoxFinTwo := by
    rw [hpi]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_bdd : Bornology.IsBounded
      (polyhedronSet (unitHalfBoxMat.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (unitHalfBoxRHS i : ℝ))) := by
    rw [polyhedronSet_unitHalfBoxMat_eq]
    exact hK_cpt.isBounded
  let T : BranchingTree 2 := .branch ![1, 0] 0 .leaf .leaf
  have hT : T.IsProofFor
      (polyhedronSet (unitHalfBoxMat.map (Rat.cast : ℚ → ℝ)) (fun i ↦ (unitHalfBoxRHS i : ℝ))) := by
    rw [polyhedronSet_unitHalfBoxMat_eq]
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
  obtain ⟨T', hT'_cert, hT'_sz, hT'_sparse, _⟩ :=
    certifiedBranchingProof_polytope_bound (n := 2) (by decide) unitHalfBoxMat unitHalfBoxRHS
      hK_bdd hT
  have hT'_bt : T'.toBranchingTree.IsProofFor unitHalfBoxFinTwo := by
    rw [← polyhedronSet_unitHalfBoxMat_eq]
    exact CertifiedBranchingTree.isProofFor_toBranchingTree hT'_cert
  have hT_sz : T.size = 3 := by
    simp only [T, bt_size_branch, bt_size_leaf]
  rw [hT_sz] at hT'_sz hT'_sparse
  exact ⟨unitHalfBoxFinTwo_nonempty, T', hT'_cert, hT'_bt, by omega, hT'_sparse⟩

end NonVacuity

end Papers.arxiv_2006_04124
