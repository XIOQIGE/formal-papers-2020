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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simulating Enumerative Branching Proofs by Cutting Planes

This module formalizes the conversion of enumerative branching proofs into standard binary
branching proofs and Chvátal–Gomory cutting-plane refutations from Sections 1.4 and 4 of
Dadush and Tiwari, *"On the Complexity of Branching Proofs"* (`arXiv:2006.04124v1`), under
standard Lean axioms:

- Conversion of any enumerative branching proof `T : EnumBranchingTree n` into a binary
  branching proof `T.toBranchingTree : BranchingTree n` with constant-factor node blowup
  `T.toBranchingTree.size ≤ 4 * T.size` and full `IsProofFor` preservation.
- Exact support-value preservation after a Chvátal–Gomory cut (`supportFun_cgCut_eq_floor`) on
  compact convex sets via convex segment interpolation, and strict support drop after face
  removal (`supportFun_lt_of_inter_supportingHyperplane_eq_empty`).
- The right-to-left face-chopping serialization procedure `enumToCP`, its correctness and
  $2|\mathcal{T}| - 1$ cut-count bound (`enumToCP_spec`), and the cutting-plane simulation
  theorem (`exists_cgCutList_of_enumBranchingTree`) together with `iteratedCGClosure`
  corollaries (`exists_iteratedCGClosure_eq_empty_of_enumBranchingTree`,
  `iteratedCGClosure_eq_empty_of_enumBranchingTree`).
- A concrete non-vacuity witness on `Fin 2 → ℝ` (`unitSlabFinTwo`, `unitSlabEnumTree`) with two
  enumerative root children converted into both a binary branching proof and a 5-step
  Chvátal–Gomory refutation.

## Main declarations

- `EnumBranchingTree.toBranchingTree`, `EnumBranchingTree.size_toBranchingTree_le`,
  `EnumBranchingTree.isProofFor_toBranchingTree`.
- `supportFun_cgCut_eq_floor`, `supportFun_lt_of_inter_supportingHyperplane_eq_empty`.
- `enumToCPLoop`, `enumToCP`, `enumToCP_spec`, `exists_cgCutList_of_enumBranchingTree`,
  `exists_iteratedCGClosure_eq_empty_of_enumBranchingTree`,
  `iteratedCGClosure_eq_empty_of_enumBranchingTree`.
- `unitSlabFinTwo`, `unitSlabEnumTree`, `isProofFor_unitSlabEnumTree`,
  `cgCutList_enumToCP_unitSlabFinTwo`.

## Source correspondence

- `branching-arxiv.tex` (`arXiv:2006.04124v1`):
  - Section 1.4, L811–813: conversion of `EnumBranchingTree` to `BranchingTree` with constant
    factor node blowup (`EnumBranchingTree.toBranchingTree`,
    `EnumBranchingTree.size_toBranchingTree_le`,
    `EnumBranchingTree.isProofFor_toBranchingTree`).
  - Section 1.4, Theorem 1.4 (L817–822) and Section 4 (L2435–2586),
    Algorithm 3 (`EnumToCP`) and Claim 4.2 (L2440–2445): `enumToCP`,
    `enumToCP_spec`, `exists_cgCutList_of_enumBranchingTree`.
-/

public section

namespace Papers.arxiv_2006_04124

/-! ### Equation API for branching and enumerative branching trees -/

namespace BranchingTree

/-- Node count of `BranchingTree.leaf`. -/
lemma size_leaf {n : ℕ} : (leaf : BranchingTree n).size = 1 := by
  rfl

/-- Node count of `BranchingTree.branch`. -/
lemma size_branch {n : ℕ} (a : Fin n → ℤ) (b : ℤ) (l r : BranchingTree n) :
    (branch a b l r).size = 1 + l.size + r.size := by
  rfl

/-- Proof validity of `BranchingTree.leaf`. -/
lemma isProofFor_leaf_iff {n : ℕ} {K : Set (Fin n → ℝ)} :
    (leaf : BranchingTree n).IsProofFor K ↔ K = ∅ := by
  rfl

/-- Proof validity of `BranchingTree.branch`. -/
lemma isProofFor_branch_iff {n : ℕ} {K : Set (Fin n → ℝ)}
    (a : Fin n → ℤ) (b : ℤ) (l r : BranchingTree n) :
    (branch a b l r).IsProofFor K ↔
      l.IsProofFor (K ∩ halfspace (intToReal a) (b : ℝ)) ∧
      r.IsProofFor (K ∩ halfspace (intToReal (-a)) ((-b - 1 : ℤ) : ℝ)) := by
  rfl

end BranchingTree

namespace EnumBranchingTree

/-- Node count of `EnumBranchingTree.emptyLeaf`. -/
lemma size_emptyLeaf {n : ℕ} (a : Fin n → ℤ) (l u : ℚ) :
    (emptyLeaf a l u).size = 1 := by
  rfl

/-- Node count of `EnumBranchingTree.node`. -/
lemma size_node {n : ℕ} (a : Fin n → ℤ) (l u : ℚ)
    (children : Fin (⌊u⌋ + 1 - ⌈l⌉).toNat → EnumBranchingTree n) :
    (node a l u children).size = 1 + ∑ i, (children i).size := by
  rfl

/-- Definitional formula for `EnumBranchingTree.childVal`. -/
lemma childVal_def (l : ℚ) (i : ℕ) :
    childVal l i = ⌈l⌉ + (i : ℤ) := by
  rfl

/-- Proof validity of `EnumBranchingTree.emptyLeaf`. -/
lemma isProofFor_emptyLeaf_iff {n : ℕ} {K : Set (Fin n → ℝ)}
    (a : Fin n → ℤ) (l u : ℚ) :
    (emptyLeaf a l u).IsProofFor K ↔
      K = ∅ ∧ ∀ x ∈ K, (l : ℝ) ≤ intToReal a ⬝ᵥ x ∧ intToReal a ⬝ᵥ x ≤ (u : ℝ) := by
  rfl

/-- Proof validity of `EnumBranchingTree.node`. -/
lemma isProofFor_node_iff {n : ℕ} {K : Set (Fin n → ℝ)}
    (a : Fin n → ℤ) (l u : ℚ)
    (children : Fin (⌊u⌋ + 1 - ⌈l⌉).toNat → EnumBranchingTree n) :
    (node a l u children).IsProofFor K ↔
      (∀ x ∈ K, (l : ℝ) ≤ intToReal a ⬝ᵥ x ∧ intToReal a ⬝ᵥ x ≤ (u : ℝ)) ∧
      ∀ i : Fin (⌊u⌋ + 1 - ⌈l⌉).toNat,
        (children i).IsProofFor
          (K ∩ hyperplane (intToReal a) ((childVal l i.1 : ℤ) : ℝ)) := by
  rfl

/-! ### Conversion of enumerative branching proofs to binary branching proofs -/

/-- Right-spined binary branching chain splitting $a \cdot x \in [b_0, b_0 + m)$ into equality
slices $a \cdot x = b_0 + j$ for $j \in \{0, \dots, m - 1\}$. -/
private def chainChildren {n : ℕ} (a : Fin n → ℤ) (b₀ : ℤ) :
    ∀ (m : ℕ), (Fin m → BranchingTree n) → BranchingTree n
  | 0, _ => .leaf
  | m + 1, sub =>
      .branch a b₀ (sub 0) (chainChildren a (b₀ + 1) m (fun j ↦ sub j.succ))

private lemma size_chainChildren {n : ℕ} (a : Fin n → ℤ) (b₀ : ℤ) :
    ∀ (m : ℕ) (sub : Fin m → BranchingTree n),
      (chainChildren a b₀ m sub).size = 1 + m + ∑ j : Fin m, (sub j).size
  | 0, _ => by simp [chainChildren, BranchingTree.size_leaf]
  | m + 1, sub => by
      rw [chainChildren, BranchingTree.size_branch, size_chainChildren a (b₀ + 1) m,
        Fin.sum_univ_succ]
      omega

private lemma isProofFor_chainChildren {n : ℕ} (a : Fin n → ℤ) {K : Set (Fin n → ℝ)} :
    ∀ (m : ℕ) (b₀ : ℤ) (sub : Fin m → BranchingTree n) {S : Set (Fin n → ℝ)},
      S ⊆ K →
      (∀ x ∈ S, (b₀ : ℝ) ≤ intToReal a ⬝ᵥ x) →
      (∀ x ∈ K, intToReal a ⬝ᵥ x < ((b₀ + (m : ℤ) : ℤ) : ℝ)) →
      (∀ j : Fin m,
        (sub j).IsProofFor (K ∩ hyperplane (intToReal a) ((b₀ + (j.1 : ℤ) : ℤ) : ℝ))) →
      (chainChildren a b₀ m sub).IsProofFor S
  | 0, b₀, _, S, hSK, hlo, hhi, _ => by
      rw [chainChildren, BranchingTree.isProofFor_leaf_iff]
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hxS
      have h1 : (b₀ : ℝ) ≤ intToReal a ⬝ᵥ x := hlo x hxS
      have h2 : intToReal a ⬝ᵥ x < ((b₀ + (0 : ℤ) : ℤ) : ℝ) := hhi x (hSK hxS)
      push_cast at h2
      linarith
  | m + 1, b₀, sub, S, hSK, hlo, hhi, hchildren => by
      rw [chainChildren, BranchingTree.isProofFor_branch_iff]
      refine ⟨?_, ?_⟩
      · refine BranchingTree.IsProofFor.mono ?_ (hchildren 0)
        intro x ⟨hxS, hxle⟩
        rw [mem_halfspace_iff] at hxle
        refine ⟨hSK hxS, ?_⟩
        rw [mem_hyperplane_iff]
        have hge : (b₀ : ℝ) ≤ intToReal a ⬝ᵥ x := hlo x hxS
        have heq : intToReal a ⬝ᵥ x = (b₀ : ℝ) := le_antisymm hxle hge
        simpa using heq
      · refine isProofFor_chainChildren a m (b₀ + 1) (fun j ↦ sub j.succ)
          ((Set.inter_subset_left).trans hSK) ?_ ?_ ?_
        · intro x ⟨_, hxge⟩
          rw [mem_halfspace_iff, intToReal_neg, neg_dotProduct] at hxge
          push_cast at hxge ⊢
          linarith
        · intro x hxK
          have hlt := hhi x hxK
          have hcast : ((b₀ + 1 + (m : ℤ) : ℤ) : ℝ) = ((b₀ + ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
            push_cast
            ring
          rwa [hcast]
        · intro j
          have hcast : ((b₀ + 1 + (j.1 : ℤ) : ℤ) : ℝ) =
              ((b₀ + ((j.succ.1 : ℕ) : ℤ) : ℤ) : ℝ) := by
            simp only [Fin.val_succ]
            push_cast
            ring
          rw [hcast]
          exact hchildren j.succ

/-- Convert an enumerative branching proof tree into a binary branching proof tree by first
excluding $a \cdot x \le \lceil l \rceil - 1$ and then chaining binary splits along
$b = \lceil l \rceil, \dots, \lfloor u \rfloor$. -/
def toBranchingTree {n : ℕ} : EnumBranchingTree n → BranchingTree n
  | emptyLeaf _ _ _ => .leaf
  | node a l u children =>
      .branch a (⌈l⌉ - 1) .leaf
        (chainChildren a ⌈l⌉ (⌊u⌋ + 1 - ⌈l⌉).toNat fun i ↦ (children i).toBranchingTree)

/-- Action of `toBranchingTree` on `emptyLeaf`. -/
@[simp]
lemma toBranchingTree_emptyLeaf {n : ℕ} (a : Fin n → ℤ) (l u : ℚ) :
    (emptyLeaf a l u).toBranchingTree = .leaf := by
  rfl

/-- Tight inductive size bound `T.toBranchingTree.size + 1 ≤ 4 * T.size`. -/
lemma size_toBranchingTree_add_one_le {n : ℕ} (T : EnumBranchingTree n) :
    T.toBranchingTree.size + 1 ≤ 4 * T.size := by
  induction T with
  | emptyLeaf a l u =>
      simp [toBranchingTree, BranchingTree.size_leaf, size_emptyLeaf]
  | node a l u children ih =>
      simp only [toBranchingTree, BranchingTree.size_branch, BranchingTree.size_leaf,
        size_chainChildren, size_node]
      have hsum : (⌊u⌋ + 1 - ⌈l⌉).toNat +
          ∑ j : Fin (⌊u⌋ + 1 - ⌈l⌉).toNat, (children j).toBranchingTree.size ≤
            ∑ j : Fin (⌊u⌋ + 1 - ⌈l⌉).toNat, 4 * (children j).size := by
        calc (⌊u⌋ + 1 - ⌈l⌉).toNat +
            ∑ j : Fin (⌊u⌋ + 1 - ⌈l⌉).toNat, (children j).toBranchingTree.size
            = ∑ j : Fin (⌊u⌋ + 1 - ⌈l⌉).toNat, ((children j).toBranchingTree.size + 1) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  smul_eq_mul, mul_one, add_comm]
          _ ≤ ∑ j : Fin (⌊u⌋ + 1 - ⌈l⌉).toNat, 4 * (children j).size :=
                Finset.sum_le_sum fun j _ ↦ ih j
      have hmul : ∑ j : Fin (⌊u⌋ + 1 - ⌈l⌉).toNat, 4 * (children j).size =
          4 * ∑ j : Fin (⌊u⌋ + 1 - ⌈l⌉).toNat, (children j).size := by
        rw [Finset.mul_sum]
      omega

/-- Converting an enumerative branching tree into a standard binary branching tree increases the
number of nodes by at most a factor of $4$. -/
theorem size_toBranchingTree_le {n : ℕ} (T : EnumBranchingTree n) :
    T.toBranchingTree.size ≤ 4 * T.size :=
  Nat.le_of_succ_le (size_toBranchingTree_add_one_le T)

/-- Converting a valid enumerative branching proof for `K` yields a valid binary branching proof
for `K`. -/
theorem isProofFor_toBranchingTree {n : ℕ} {K : Set (Fin n → ℝ)} {T : EnumBranchingTree n}
    (hT : T.IsProofFor K) :
    T.toBranchingTree.IsProofFor K := by
  induction T generalizing K with
  | emptyLeaf a l u =>
      rw [isProofFor_emptyLeaf_iff] at hT
      rw [toBranchingTree_emptyLeaf, BranchingTree.isProofFor_leaf_iff]
      exact hT.1
  | node a l u children ih =>
      rw [isProofFor_node_iff] at hT
      rcases hT with ⟨hlu, hchildren⟩
      rw [toBranchingTree, BranchingTree.isProofFor_branch_iff]
      refine ⟨?_, ?_⟩
      · rw [BranchingTree.isProofFor_leaf_iff]
        ext x
        simp only [Set.mem_inter_iff, mem_halfspace_iff, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro hxK hxle
        have hlo : (l : ℝ) ≤ intToReal a ⬝ᵥ x := (hlu x hxK).1
        have hceil_rat : ((⌈l⌉ - 1 : ℤ) : ℚ) < l := by
          have hc : (⌈l⌉ : ℚ) < l + 1 := Int.ceil_lt_add_one l
          push_cast
          linarith
        have hceil_real : ((⌈l⌉ - 1 : ℤ) : ℝ) < (l : ℝ) := by exact_mod_cast hceil_rat
        linarith
      · refine isProofFor_chainChildren a (⌊u⌋ + 1 - ⌈l⌉).toNat ⌈l⌉
          (fun i ↦ (children i).toBranchingTree) Set.inter_subset_left ?_ ?_ ?_
        · intro x ⟨_, hxge⟩
          rw [mem_halfspace_iff, intToReal_neg, neg_dotProduct] at hxge
          push_cast at hxge
          linarith
        · intro x hxK
          have hhi : intToReal a ⬝ᵥ x ≤ (u : ℝ) := (hlu x hxK).2
          have hu_rat : u < ((⌊u⌋ + 1 : ℤ) : ℚ) := by
            push_cast
            exact Int.lt_floor_add_one u
          have hu_real : (u : ℝ) < ((⌊u⌋ + 1 : ℤ) : ℝ) := by exact_mod_cast hu_rat
          have hk_ge : ⌊u⌋ + 1 ≤ ⌈l⌉ + (((⌊u⌋ + 1 - ⌈l⌉).toNat : ℕ) : ℤ) := by
            omega
          have hk_real : ((⌊u⌋ + 1 : ℤ) : ℝ) ≤
              ((⌈l⌉ + (((⌊u⌋ + 1 - ⌈l⌉).toNat : ℕ) : ℤ) : ℤ) : ℝ) := by
            exact_mod_cast hk_ge
          linarith
        · intro j
          have hj := ih j (hchildren j)
          rwa [childVal_def] at hj

end EnumBranchingTree

/-! ### Support function behavior under Chvátal–Gomory cuts and face removal -/

/-- On a compact convex set $C \subseteq \mathbb{R}^n$, whenever $\mathrm{CG}(C, a)$ is nonempty,
its support value in direction $a$ equals $\lfloor h_C(a) \rfloor$. -/
theorem supportFun_cgCut_eq_floor {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC_cpt : IsCompact C) (hC_conv : Convex ℝ C) (a : Fin n → ℤ)
    (hcg_ne : (cgCut C a).Nonempty) :
    supportFun (cgCut C a) (intToReal a) = (⌊supportFun C (intToReal a)⌋ : ℝ) := by
  have hC_ne : C.Nonempty := hcg_ne.mono (cgCut_subset C a)
  have hcg_cpt : IsCompact (cgCut C a) := isCompact_cgCut hC_cpt a
  apply le_antisymm
  · rw [supportFun_le_iff hcg_ne hcg_cpt (intToReal a)]
    intro x hx
    exact (mem_cgCut_iff.mp hx).2
  · obtain ⟨x₀, hx₀⟩ := hcg_ne
    rcases mem_cgCut_iff.mp hx₀ with ⟨hx₀C, hx₀_le⟩
    obtain ⟨x₁, hx₁⟩ := exists_mem_supportFace hC_ne hC_cpt (intToReal a)
    rcases mem_supportFace_iff.mp hx₁ with ⟨hx₁C, hx₁_eq⟩
    have htarget_le : (⌊supportFun C (intToReal a)⌋ : ℝ) ≤ intToReal a ⬝ᵥ x₁ := by
      rw [hx₁_eq]
      exact Int.floor_le (supportFun C (intToReal a))
    rcases le_or_gt (intToReal a ⬝ᵥ x₁) (intToReal a ⬝ᵥ x₀) with hle | hlt
    · have heq : intToReal a ⬝ᵥ x₀ = (⌊supportFun C (intToReal a)⌋ : ℝ) :=
        le_antisymm hx₀_le (htarget_le.trans hle)
      rw [← heq]
      exact dotProduct_le_supportFun hcg_cpt (intToReal a) hx₀
    · let denom : ℝ := intToReal a ⬝ᵥ x₁ - intToReal a ⬝ᵥ x₀
      have hdenom_pos : 0 < denom := sub_pos.mpr hlt
      let t : ℝ := ((⌊supportFun C (intToReal a)⌋ : ℝ) - intToReal a ⬝ᵥ x₀) / denom
      have ht_nonneg : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx₀_le) hdenom_pos.le
      have h1mt_nonneg : 0 ≤ 1 - t := by
        dsimp only [t, denom]
        rw [sub_nonneg, div_le_one hdenom_pos]
        linarith
      let xStar : Fin n → ℝ := (1 - t) • x₀ + t • x₁
      have hxStar_C : xStar ∈ C := hC_conv hx₀C hx₁C h1mt_nonneg ht_nonneg (sub_add_cancel 1 t)
      have hxStar_dot : intToReal a ⬝ᵥ xStar = (⌊supportFun C (intToReal a)⌋ : ℝ) := by
        dsimp only [xStar]
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        dsimp only [t, denom]
        have hne : intToReal a ⬝ᵥ x₁ - intToReal a ⬝ᵥ x₀ ≠ 0 := hdenom_pos.ne'
        field_simp [hne]
        ring
      have hxStar_cg : xStar ∈ cgCut C a :=
        mem_cgCut_iff.mpr ⟨hxStar_C, hxStar_dot.le⟩
      rw [← hxStar_dot]
      exact dotProduct_le_supportFun hcg_cpt (intToReal a) hxStar_cg

/-- If a nonempty compact subset $K' \subseteq K$ is disjoint from the supporting hyperplane
$H^=_K(a)$ at value $h_K(a) = b$, then $h_{K'}(a) < b$. -/
theorem supportFun_lt_of_inter_supportingHyperplane_eq_empty {n : ℕ}
    {K K' : Set (Fin n → ℝ)} (hK_cpt : IsCompact K) (hK'_ne : K'.Nonempty)
    (hK'_cpt : IsCompact K') (hsub : K' ⊆ K) (a : Fin n → ℤ) {b : ℤ}
    (hb : supportFun K (intToReal a) = (b : ℝ))
    (hdisj : K' ∩ supportingHyperplane K (intToReal a) = ∅) :
    supportFun K' (intToReal a) < (b : ℝ) := by
  obtain ⟨y, hy⟩ := exists_mem_supportFace hK'_ne hK'_cpt (intToReal a)
  rcases mem_supportFace_iff.mp hy with ⟨hyK', hy_eq⟩
  have hle : intToReal a ⬝ᵥ y ≤ (b : ℝ) :=
    hb ▸ dotProduct_le_supportFun hK_cpt (intToReal a) (hsub hyK')
  rcases lt_or_eq_of_le hle with hlt | heq
  · rwa [← hy_eq]
  · exfalso
    have hy_mem : y ∈ K' ∩ supportingHyperplane K (intToReal a) :=
      ⟨hyK', mem_supportingHyperplane_iff.mpr (heq.trans hb.symm)⟩
    rw [hdisj] at hy_mem
    exact hy_mem

/-! ### Serialization of enumerative branching proofs into Chvátal–Gomory cuts -/

/-- Right-to-left face-chopping loop of `enumToCP`: iteratively lifts Chvátal–Gomory cuts from the
current supporting face $F_{K_{\mathrm{cur}}}(a)$ using the corresponding child subtree and pushes
the supporting hyperplane downward via `cgCut _ a`. -/
noncomputable def enumToCPLoop {n : ℕ} (a : Fin n → ℤ) (l u : ℚ)
    (rec : Fin (⌊u⌋ + 1 - ⌈l⌉).toNat → Set (Fin n → ℝ) → List (Fin n → ℤ)) :
    ℕ → Set (Fin n → ℝ) → List (Fin n → ℤ)
  | 0, _ => []
  | fuel + 1, K_cur =>
      @ite _ (K_cur.Nonempty ∧ (l : ℝ) ≤ supportFun K_cur (intToReal a))
        (Classical.propDecidable _)
        (let b : ℤ := ⌊supportFun K_cur (intToReal a)⌋
        @dite _ (∃ i : Fin (⌊u⌋ + 1 - ⌈l⌉).toNat, EnumBranchingTree.childVal l i.1 = b)
          (Classical.propDecidable _)
          (fun hidx ↦
            let i : Fin (⌊u⌋ + 1 - ⌈l⌉).toNat := Classical.choose hidx
            let F : Set (Fin n → ℝ) := supportFace K_cur (intToReal a)
            let N' : List (Fin n → ℤ) := rec i F
            let N : List (Fin n → ℤ) :=
              @dite _
                (∃ shifts : List ℕ, shifts.length = N'.length ∧
                  cgCutList K_cur
                      (List.zipWith (fun c m ↦ c + (m : ℤ) • a) N' shifts) ∩
                    supportingHyperplane K_cur (intToReal a) = cgCutList F N')
                (Classical.propDecidable _)
                (fun hlift ↦
                  List.zipWith (fun c m ↦ c + (m : ℤ) • a) N'
                    ((Classical.choose hlift : List ℕ) : List ℤ))
                (fun _ ↦ N')
            N ++ [a] ++ enumToCPLoop a l u rec fuel (cgCut (cgCutList K_cur N) a))
          (fun _ ↦ []))
        []

private noncomputable def enumToCPAux {n : ℕ} :
    EnumBranchingTree n → Set (Fin n → ℝ) → List (Fin n → ℤ)
  | .emptyLeaf _ _ _, _ => []
  | .node a l u children, K =>
      @ite _ (K = ∅) (Classical.propDecidable _) []
        (a :: enumToCPLoop a l u (fun i F ↦ enumToCPAux (children i) F)
          (⌊u⌋ + 1 - ⌈l⌉).toNat (cgCut K a))

/-- Convert an enumerative branching proof `T` for a compact convex set `K` into a list of
Chvátal–Gomory cut directions refuting `K`. -/
noncomputable def enumToCP {n : ℕ} (K : Set (Fin n → ℝ)) (T : EnumBranchingTree n) :
    List (Fin n → ℤ) :=
  enumToCPAux T K

/-- Definitional unfolding of `enumToCP` on `emptyLeaf`. -/
@[simp]
lemma enumToCP_emptyLeaf {n : ℕ} (K : Set (Fin n → ℝ)) (a : Fin n → ℤ) (l u : ℚ) :
    enumToCP K (.emptyLeaf a l u) = [] := by
  rfl

/-- `enumToCP` returns `[]` whenever `K = ∅`. -/
@[simp]
lemma enumToCP_empty {n : ℕ} (T : EnumBranchingTree n) :
    enumToCP (∅ : Set (Fin n → ℝ)) T = [] := by
  cases T <;> simp [enumToCP, enumToCPAux]

/-- Definitional unfolding of `enumToCP` on `node`. -/
lemma enumToCP_node {n : ℕ} (K : Set (Fin n → ℝ)) (a : Fin n → ℤ) (l u : ℚ)
    (children : Fin (⌊u⌋ + 1 - ⌈l⌉).toNat → EnumBranchingTree n) :
    enumToCP K (.node a l u children) =
      @ite _ (K = ∅) (Classical.propDecidable _) []
        (a :: enumToCPLoop a l u (fun i F ↦ enumToCP F (children i))
          (⌊u⌋ + 1 - ⌈l⌉).toNat (cgCut K a)) := by
  rfl

private lemma enumToCPLoop_spec {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_cpt : IsCompact K) (a : Fin n → ℤ) (l u : ℚ)
    (hlu : ∀ x ∈ K, (l : ℝ) ≤ intToReal a ⬝ᵥ x ∧ intToReal a ⬝ᵥ x ≤ (u : ℝ))
    (children : Fin (⌊u⌋ + 1 - ⌈l⌉).toNat → EnumBranchingTree n)
    (rec : Fin (⌊u⌋ + 1 - ⌈l⌉).toNat → Set (Fin n → ℝ) → List (Fin n → ℤ))
    (hrec : ∀ (i : Fin (⌊u⌋ + 1 - ⌈l⌉).toNat) (F : Set (Fin n → ℝ)),
      IsCompact F → Convex ℝ F →
      F ⊆ K ∩ hyperplane (intToReal a) ((EnumBranchingTree.childVal l i.1 : ℤ) : ℝ) →
      cgCutList F (rec i F) = ∅ ∧ (rec i F).length ≤ 2 * (children i).size - 1) :
    ∀ (fuel bBound : ℕ) (K_cur : Set (Fin n → ℝ)),
      bBound ≤ fuel →
      bBound ≤ (⌊u⌋ + 1 - ⌈l⌉).toNat →
      K_cur ⊆ K →
      IsCompact K_cur →
      Convex ℝ K_cur →
      (K_cur.Nonempty →
        ∃ b : ℤ, supportFun K_cur (intToReal a) = (b : ℝ) ∧ b < ⌈l⌉ + (bBound : ℤ)) →
      cgCutList K_cur (enumToCPLoop a l u rec fuel K_cur) = ∅ ∧
        (enumToCPLoop a l u rec fuel K_cur).length ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin (⌊u⌋ + 1 - ⌈l⌉).toNat ↦ j.1 < bBound),
            2 * (children j).size
  | 0, bBound, K_cur, hb_fuel, _, hsub, hcpt, _, hint => by
      have hb0 : bBound = 0 := Nat.le_zero.mp hb_fuel
      subst hb0
      have hemp : K_cur = ∅ := by
        by_contra hne
        obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
        obtain ⟨b, hb_eq, hb_lt⟩ := hint ⟨x, hx⟩
        have hlo : (l : ℝ) ≤ intToReal a ⬝ᵥ x := (hlu x (hsub hx)).1
        have hle_sup : intToReal a ⬝ᵥ x ≤ (b : ℝ) :=
          hb_eq ▸ dotProduct_le_supportFun hcpt (intToReal a) hx
        have hl_rat : l ≤ (b : ℚ) := by exact_mod_cast hlo.trans hle_sup
        have hceil : ⌈l⌉ ≤ b := Int.ceil_le.mpr hl_rat
        omega
      simp [enumToCPLoop, hemp]
  | fuel + 1, bBound, K_cur, hb_fuel, _, hsub, hcpt, hconv, hint => by
      classical
      rcases K_cur.eq_empty_or_nonempty with hemp | hne
      · subst hemp
        simp [enumToCPLoop]
      · obtain ⟨b₀, hb₀_eq, hb₀_lt⟩ := hint hne
        rcases hne with ⟨x₀, hx₀⟩
        have hne' : K_cur.Nonempty := ⟨x₀, hx₀⟩
        have hlo_x₀ : (l : ℝ) ≤ intToReal a ⬝ᵥ x₀ := (hlu x₀ (hsub hx₀)).1
        have hx₀_le_b₀ : intToReal a ⬝ᵥ x₀ ≤ (b₀ : ℝ) :=
          hb₀_eq ▸ dotProduct_le_supportFun hcpt (intToReal a) hx₀
        have hl_le_sup : (l : ℝ) ≤ supportFun K_cur (intToReal a) := by
          rw [hb₀_eq]
          exact hlo_x₀.trans hx₀_le_b₀
        have hcond : K_cur.Nonempty ∧ (l : ℝ) ≤ supportFun K_cur (intToReal a) :=
          ⟨hne', hl_le_sup⟩
        have hfloor_eq : ⌊supportFun K_cur (intToReal a)⌋ = b₀ := by
          rw [hb₀_eq, Int.floor_intCast]
        have hl_rat : l ≤ (b₀ : ℚ) := by exact_mod_cast hlo_x₀.trans hx₀_le_b₀
        have hsup_le_u : supportFun K_cur (intToReal a) ≤ (u : ℝ) := by
          rw [supportFun_le_iff hne' hcpt (intToReal a)]
          intro x hx
          exact (hlu x (hsub hx)).2
        have hu_rat : (b₀ : ℚ) ≤ u := by
          rw [hb₀_eq] at hsup_le_u
          exact_mod_cast hsup_le_u
        have hidx : ∃ i : Fin (⌊u⌋ + 1 - ⌈l⌉).toNat,
            EnumBranchingTree.childVal l i.1 = b₀ :=
          EnumBranchingTree.exists_childIdx_of_between hl_rat hu_rat
        have hidx' : ∃ i : Fin (⌊u⌋ + 1 - ⌈l⌉).toNat,
            EnumBranchingTree.childVal l i.1 = ⌊supportFun K_cur (intToReal a)⌋ := by
          rwa [hfloor_eq]
        rw [enumToCPLoop]
        simp only [hcond]
        rw [dite_eq_left_of_eq_true (eq_true hidx')]
        let i : Fin (⌊u⌋ + 1 - ⌈l⌉).toNat := Classical.choose hidx'
        have hi_val : EnumBranchingTree.childVal l i.1 = b₀ :=
          (Classical.choose_spec hidx').trans hfloor_eq
        have hi_lt_bBound : i.1 < bBound := by
          rw [EnumBranchingTree.childVal_def] at hi_val
          omega
        have hi_le_fuel : i.1 ≤ fuel := by omega
        let F : Set (Fin n → ℝ) := supportFace K_cur (intToReal a)
        have hF_cpt : IsCompact F := isCompact_supportFace hcpt (intToReal a)
        have hF_conv : Convex ℝ F := convex_supportFace hconv (intToReal a)
        have hF_sub : F ⊆ K ∩ hyperplane (intToReal a)
            ((EnumBranchingTree.childVal l i.1 : ℤ) : ℝ) := by
          intro x hxF
          rcases mem_supportFace_iff.mp hxF with ⟨hxK_cur, hx_eq⟩
          refine ⟨hsub hxK_cur, ?_⟩
          rw [mem_hyperplane_iff, hi_val, ← hb₀_eq]
          exact hx_eq
        obtain ⟨hN'_empty, hN'_len⟩ := hrec i F hF_cpt hF_conv hF_sub
        let N' : List (Fin n → ℤ) := rec i F
        have hlift : ∃ shifts : List ℕ, shifts.length = N'.length ∧
            cgCutList K_cur
                (List.zipWith (fun c m ↦ c + (m : ℤ) • a) N' shifts) ∩
              supportingHyperplane K_cur (intToReal a) = cgCutList F N' :=
          cgCutList_lift hne' hcpt a ⟨b₀, hb₀_eq⟩ N'
        rw [dite_eq_left_of_eq_true (eq_true hlift)]
        let shifts : List ℕ := Classical.choose hlift
        obtain ⟨hshifts_len, hshifts_cut⟩ := Classical.choose_spec hlift
        let N : List (Fin n → ℤ) :=
          List.zipWith (fun c m ↦ c + (m : ℤ) • a) N' shifts
        have hN_len : N.length = N'.length := by
          have hmap_len : ((shifts : List ℕ) : List ℤ).length = shifts.length := by simp
          simp only [N, List.length_zipWith, hmap_len]
          dsimp only [shifts]
          omega
        let K' : Set (Fin n → ℝ) := cgCutList K_cur N
        have hK'_cpt : IsCompact K' := isCompact_cgCutList hcpt N
        have hK'_conv : Convex ℝ K' := convex_cgCutList hconv N
        have hK'_sub : K' ⊆ K_cur := cgCutList_subset K_cur N
        have hK'_disj : K' ∩ supportingHyperplane K_cur (intToReal a) = ∅ := by
          dsimp only [K', N]
          rw [hshifts_cut]
          exact hN'_empty
        let K_next : Set (Fin n → ℝ) := cgCut K' a
        have hK_next_sub : K_next ⊆ K :=
          ((cgCut_subset K' a).trans hK'_sub).trans hsub
        have hK_next_cpt : IsCompact K_next := isCompact_cgCut hK'_cpt a
        have hK_next_conv : Convex ℝ K_next := convex_cgCut hK'_conv a
        have hK_next_int : K_next.Nonempty →
            ∃ b : ℤ, supportFun K_next (intToReal a) = (b : ℝ) ∧ b < ⌈l⌉ + (i.1 : ℤ) := by
          intro hnext_ne
          have hK'_ne : K'.Nonempty := hnext_ne.mono (cgCut_subset K' a)
          have hsup_lt : supportFun K' (intToReal a) < (b₀ : ℝ) :=
            supportFun_lt_of_inter_supportingHyperplane_eq_empty hcpt hK'_ne hK'_cpt
              hK'_sub a hb₀_eq hK'_disj
          have hnext_sup : supportFun K_next (intToReal a) =
              (⌊supportFun K' (intToReal a)⌋ : ℝ) :=
            supportFun_cgCut_eq_floor hK'_cpt hK'_conv a hnext_ne
          refine ⟨⌊supportFun K' (intToReal a)⌋, hnext_sup, ?_⟩
          have hfl_lt : ⌊supportFun K' (intToReal a)⌋ < b₀ := Int.floor_lt.mpr hsup_lt
          rw [← hi_val, EnumBranchingTree.childVal_def] at hfl_lt
          exact hfl_lt
        obtain ⟨hrest_empty, hrest_len⟩ :=
          enumToCPLoop_spec hK_cpt a l u hlu children rec hrec
            fuel i.1 K_next hi_le_fuel i.isLt.le hK_next_sub hK_next_cpt hK_next_conv hK_next_int
        let S_small := Finset.univ.filter
          (fun j : Fin (⌊u⌋ + 1 - ⌈l⌉).toNat ↦ j.1 < i.1)
        let S_big := Finset.univ.filter
          (fun j : Fin (⌊u⌋ + 1 - ⌈l⌉).toNat ↦ j.1 < bBound)
        change cgCutList K_cur (N ++ [a] ++ enumToCPLoop a l u rec fuel K_next) = ∅ ∧
          (N ++ [a] ++ enumToCPLoop a l u rec fuel K_next).length ≤
            ∑ j ∈ S_big, 2 * (children j).size
        refine ⟨?_, ?_⟩
        · rw [List.append_assoc, cgCutList_append, List.singleton_append, cgCutList_cons]
          exact hrest_empty
        · rw [List.length_append, List.length_append, List.length_singleton, hN_len]
          have hchild_pos : 1 ≤ (children i).size := (children i).one_le_size
          have hstep_len : N'.length + 1 ≤ 2 * (children i).size := by
            dsimp only [N']
            omega
          have hi_not_mem : i ∉ S_small := by simp [S_small]
          have hinsert_sub : insert i S_small ⊆ S_big := by
            intro j hj
            simp only [Finset.mem_insert, S_small, S_big, Finset.mem_filter,
              Finset.mem_univ, true_and] at hj ⊢
            rcases hj with rfl | hj_lt
            · exact hi_lt_bBound
            · exact hj_lt.trans hi_lt_bBound
          have hsum_le : 2 * (children i).size +
              (∑ j ∈ S_small, 2 * (children j).size) ≤
                ∑ j ∈ S_big, 2 * (children j).size := by
            calc 2 * (children i).size + ∑ j ∈ S_small, 2 * (children j).size
                = ∑ j ∈ insert i S_small, 2 * (children j).size :=
                    (Finset.sum_insert (f := fun j ↦ 2 * (children j).size) hi_not_mem).symm
              _ ≤ ∑ j ∈ S_big, 2 * (children j).size :=
                    Finset.sum_le_sum_of_subset_of_nonneg hinsert_sub fun _ _ _ ↦ Nat.zero_le _
          calc N'.length + 1 + (enumToCPLoop a l u rec fuel K_next).length
              ≤ 2 * (children i).size + ∑ j ∈ S_small, 2 * (children j).size :=
                  Nat.add_le_add hstep_len hrest_len
            _ ≤ ∑ j ∈ S_big, 2 * (children j).size := hsum_le

/-- Correctness and cut-count bound for `enumToCP`: for any compact convex set $K \subseteq
\mathbb{R}^n$ and valid enumerative branching proof `T` for `K`, `enumToCP K T` refutes `K` in at
most $2|\mathcal{T}| - 1$ Chvátal–Gomory cuts. -/
theorem enumToCP_spec {n : ℕ} {K : Set (Fin n → ℝ)} (hK_cpt : IsCompact K)
    (hK_conv : Convex ℝ K) {T : EnumBranchingTree n} (hT : T.IsProofFor K) :
    cgCutList K (enumToCP K T) = ∅ ∧ (enumToCP K T).length ≤ 2 * T.size - 1 := by
  classical
  induction T generalizing K with
  | emptyLeaf a l u =>
      rw [EnumBranchingTree.isProofFor_emptyLeaf_iff] at hT
      rw [enumToCP_emptyLeaf, hT.1, cgCutList_nil, EnumBranchingTree.size_emptyLeaf]
      simp
  | node a l u children ih =>
      rw [EnumBranchingTree.isProofFor_node_iff] at hT
      rcases hT with ⟨hlu, hchildren⟩
      rw [enumToCP_node]
      split_ifs with hK_empty
      · subst hK_empty
        simp
      · have hrec : ∀ (i : Fin (⌊u⌋ + 1 - ⌈l⌉).toNat) (F : Set (Fin n → ℝ)),
            IsCompact F → Convex ℝ F →
            F ⊆ K ∩ hyperplane (intToReal a) ((EnumBranchingTree.childVal l i.1 : ℤ) : ℝ) →
            cgCutList F (enumToCP F (children i)) = ∅ ∧
              (enumToCP F (children i)).length ≤ 2 * (children i).size - 1 := by
          intro i F hF_cpt hF_conv hF_sub
          exact ih i hF_cpt hF_conv (EnumBranchingTree.IsProofFor.mono hF_sub (hchildren i))
        have hK₁_sub : cgCut K a ⊆ K := cgCut_subset K a
        have hK₁_cpt : IsCompact (cgCut K a) := isCompact_cgCut hK_cpt a
        have hK₁_conv : Convex ℝ (cgCut K a) := convex_cgCut hK_conv a
        have hK₁_int : (cgCut K a).Nonempty →
            ∃ b : ℤ, supportFun (cgCut K a) (intToReal a) = (b : ℝ) ∧
              b < ⌈l⌉ + (((⌊u⌋ + 1 - ⌈l⌉).toNat : ℕ) : ℤ) := by
          intro hK₁_ne
          have hK_ne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hK_empty
          have hsup_K₁ : supportFun (cgCut K a) (intToReal a) =
              (⌊supportFun K (intToReal a)⌋ : ℝ) :=
            supportFun_cgCut_eq_floor hK_cpt hK_conv a hK₁_ne
          refine ⟨⌊supportFun K (intToReal a)⌋, hsup_K₁, ?_⟩
          have hsup_le_u : supportFun K (intToReal a) ≤ (u : ℝ) := by
            rw [supportFun_le_iff hK_ne hK_cpt (intToReal a)]
            intro x hx
            exact (hlu x hx).2
          have hfl_le : ⌊supportFun K (intToReal a)⌋ ≤ ⌊(u : ℝ)⌋ :=
            Int.floor_mono hsup_le_u
          have hfl_rat : ⌊(u : ℝ)⌋ = ⌊u⌋ :=
            le_antisymm
              (Int.le_floor.mpr (by exact_mod_cast Int.floor_le (u : ℝ)))
              (Int.le_floor.mpr (by exact_mod_cast Int.floor_le u))
          omega
        obtain ⟨hloop_empty, hloop_len⟩ :=
          enumToCPLoop_spec hK_cpt a l u hlu children
            (fun i F ↦ enumToCP F (children i)) hrec
            (⌊u⌋ + 1 - ⌈l⌉).toNat (⌊u⌋ + 1 - ⌈l⌉).toNat (cgCut K a)
            le_rfl le_rfl hK₁_sub hK₁_cpt hK₁_conv hK₁_int
        refine ⟨?_, ?_⟩
        · rw [cgCutList_cons]
          exact hloop_empty
        · rw [List.length_cons]
          have hfilter_eq : Finset.univ.filter
              (fun j : Fin (⌊u⌋ + 1 - ⌈l⌉).toNat ↦ j.1 < (⌊u⌋ + 1 - ⌈l⌉).toNat) =
                Finset.univ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact iff_of_true j.isLt trivial
          rw [hfilter_eq, ← Finset.mul_sum] at hloop_len
          rw [EnumBranchingTree.size_node]
          omega

/-- Simulation of enumerative branching proofs by Chvátal–Gomory cutting planes: if
$K \subseteq \mathbb{R}^n$ is compact and convex and admits an enumerative branching proof `T`,
then there exists a list `L` of at most $2|\mathcal{T}| - 1$ integer cut directions such that
$\mathrm{CG}(K, L) = \emptyset$. -/
theorem exists_cgCutList_of_enumBranchingTree {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K)
    {T : EnumBranchingTree n} (hT : T.IsProofFor K) :
    ∃ L : List (Fin n → ℤ), cgCutList K L = ∅ ∧ L.length ≤ 2 * T.size - 1 :=
  ⟨enumToCP K T, enumToCP_spec hK_cpt hK_conv hT⟩

/-- Corollary in terms of `iteratedCGClosure`: any compact convex set $K \subseteq \mathbb{R}^n$
admitting an enumerative branching proof `T` has empty $N$-th Chvátal–Gomory closure for some
$N \le 2|\mathcal{T}| - 1$. -/
theorem exists_iteratedCGClosure_eq_empty_of_enumBranchingTree {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K)
    {T : EnumBranchingTree n} (hT : T.IsProofFor K) :
    ∃ N : ℕ, N ≤ 2 * T.size - 1 ∧ iteratedCGClosure N K = ∅ := by
  obtain ⟨L, hL_empty, hL_len⟩ := exists_cgCutList_of_enumBranchingTree hK_cpt hK_conv hT
  refine ⟨L.length, hL_len, Set.eq_empty_of_subset ?_ hL_empty⟩
  exact iteratedCGClosure_subset_cgCutList hK_cpt L

/-- Direct Chvátal–Gomory rank bound from an enumerative branching proof: the $(2|\mathcal{T}| - 1)$
iterated elementary Chvátal–Gomory closure of `K` is empty. -/
theorem iteratedCGClosure_eq_empty_of_enumBranchingTree {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K)
    {T : EnumBranchingTree n} (hT : T.IsProofFor K) :
    iteratedCGClosure (2 * T.size - 1) K = ∅ := by
  obtain ⟨N, hN_le, hN_empty⟩ :=
    exists_iteratedCGClosure_eq_empty_of_enumBranchingTree hK_cpt hK_conv hT
  exact Set.eq_empty_of_subset (iteratedCGClosure_antitone K hN_le) hN_empty

/-! ### Concrete non-vacuity witness on `Fin 2 → ℝ` -/

section BenchmarkWitnesses

/-- The integer-free rectangle $[0, 1] \times [1/4, 3/4] \subseteq \mathbb{R}^2$, which contains
both $x_0 = 0$ and $x_0 = 1$ slices and requires branching on at least two children along $x_0$. -/
def unitSlabFinTwo : Set (Fin 2 → ℝ) :=
  {x | (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ ((1 / 4 : ℝ) ≤ x 1 ∧ x 1 ≤ 3 / 4)}

/-- Definitional unfolding of `unitSlabFinTwo`. -/
lemma unitSlabFinTwo_def :
    unitSlabFinTwo =
      {x : Fin 2 → ℝ | (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ ((1 / 4 : ℝ) ≤ x 1 ∧ x 1 ≤ 3 / 4)} := by
  rfl

/-- Membership characterization for `unitSlabFinTwo`. -/
@[simp, grind =]
lemma mem_unitSlabFinTwo_iff {x : Fin 2 → ℝ} :
    x ∈ unitSlabFinTwo ↔ (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ ((1 / 4 : ℝ) ≤ x 1 ∧ x 1 ≤ 3 / 4) := by
  rfl

/-- `unitSlabFinTwo` is nonempty (`![1/2, 1/2]` belongs to it). -/
lemma unitSlabFinTwo_nonempty : unitSlabFinTwo.Nonempty :=
  ⟨![1 / 2, 1 / 2], by norm_num [mem_unitSlabFinTwo_iff]⟩

/-- `unitSlabFinTwo` is compact. -/
lemma isCompact_unitSlabFinTwo : IsCompact unitSlabFinTwo := by
  have heq : unitSlabFinTwo = Set.Icc ![0, 1 / 4] ![1, 3 / 4] := by
    ext x
    simp only [mem_unitSlabFinTwo_iff, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    tauto
  rw [heq]
  exact isCompact_Icc

/-- `unitSlabFinTwo` is convex. -/
lemma convex_unitSlabFinTwo : Convex ℝ unitSlabFinTwo := by
  have heq : unitSlabFinTwo = Set.Icc ![0, 1 / 4] ![1, 3 / 4] := by
    ext x
    simp only [mem_unitSlabFinTwo_iff, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    tauto
  rw [heq]
  exact convex_Icc _ _

/-- Root child count `(⌊1⌋ + 1 - ⌈0⌉).toNat = 2` for `unitSlabEnumTree`. -/
lemma unitSlab_rootChildCount_eq_two :
    (⌊(1 : ℚ)⌋ + 1 - ⌈(0 : ℚ)⌉).toNat = 2 := by
  norm_num

/-- A 3-node enumerative branching tree for `unitSlabFinTwo` with 2 root children ($x_0 = 0$ and
$x_0 = 1$), each refuted by an empty-interval leaf along $x_1 \in [1/4, 3/4]$. -/
def unitSlabEnumTree : EnumBranchingTree 2 :=
  .node ![1, 0] 0 1 fun _ ↦
    .node ![0, 1] (1 / 4) (3 / 4) fun j ↦
      Fin.elim0 (j.cast unitHalfBox_childCount_eq_zero)

/-- `unitSlabEnumTree` has exactly $3$ nodes ($1$ root plus $2$ children). -/
lemma size_unitSlabEnumTree : unitSlabEnumTree.size = 3 := by
  simp only [unitSlabEnumTree, EnumBranchingTree.size_node, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  have h0 : ∑ x : Fin (⌊(3 / 4 : ℚ)⌋ + 1 - ⌈(1 / 4 : ℚ)⌉).toNat,
      (Fin.elim0 (x.cast unitHalfBox_childCount_eq_zero) : EnumBranchingTree 2).size = 0 :=
    Finset.sum_eq_zero fun x _ ↦ Fin.elim0 (x.cast unitHalfBox_childCount_eq_zero)
  rw [h0, unitSlab_rootChildCount_eq_two]

/-- `unitSlabEnumTree` is a valid enumerative branching proof for `unitSlabFinTwo`. -/
theorem isProofFor_unitSlabEnumTree :
    unitSlabEnumTree.IsProofFor unitSlabFinTwo := by
  dsimp only [unitSlabEnumTree]
  rw [EnumBranchingTree.isProofFor_node_iff]
  refine ⟨fun x hx ↦ ?_, fun _ ↦ ?_⟩
  · rw [mem_unitSlabFinTwo_iff] at hx
    simpa [dotProduct, Fin.sum_univ_two] using hx.1
  · rw [EnumBranchingTree.isProofFor_node_iff]
    refine ⟨fun x hx ↦ ?_, fun j ↦ Fin.elim0 (j.cast unitHalfBox_childCount_eq_zero)⟩
    have hx1 := (mem_unitSlabFinTwo_iff.mp hx.1).2
    simpa [dotProduct, Fin.sum_univ_two] using hx1

/-- Non-vacuity witness: `enumToCP` converts the 2-child enumerative proof `unitSlabEnumTree` into
an explicit Chvátal–Gomory refutation of `unitSlabFinTwo` of length at most $5$, and its binary
translation `unitSlabEnumTree.toBranchingTree` has at most $12$ nodes. -/
theorem cgCutList_enumToCP_unitSlabFinTwo :
    cgCutList unitSlabFinTwo (enumToCP unitSlabFinTwo unitSlabEnumTree) = ∅ ∧
      (enumToCP unitSlabFinTwo unitSlabEnumTree).length ≤ 5 ∧
      unitSlabEnumTree.toBranchingTree.IsProofFor unitSlabFinTwo ∧
      unitSlabEnumTree.toBranchingTree.size ≤ 12 := by
  obtain ⟨hempty, hlen⟩ :=
    enumToCP_spec isCompact_unitSlabFinTwo convex_unitSlabFinTwo isProofFor_unitSlabEnumTree
  rw [size_unitSlabEnumTree] at hlen
  have hbin_size := unitSlabEnumTree.size_toBranchingTree_le
  rw [size_unitSlabEnumTree] at hbin_size
  exact ⟨hempty, hlen, EnumBranchingTree.isProofFor_toBranchingTree isProofFor_unitSlabEnumTree,
    hbin_size⟩

end BenchmarkWitnesses

end Papers.arxiv_2006_04124
