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

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Papers.arxiv_2006_04124.EnumerativeSimulation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Quasi-Polynomial Cutting-Plane Refutations of Tseitin Formulas

This module formalizes Section 4.1 (and the corresponding statement in Section 1.4) of Dadush and
Tiwari, *"On the Complexity of Branching Proofs"* (`arXiv:2006.04124v1`), under standard Lean
axioms:

- Edge-incidence and vertex-cut sets (`incEdges`, `cutEdges`, `cutVec`, `cutSum`) on an arbitrary
  finite simple graph `G : SimpleGraph V` with edge indexing `eEquiv : Fin m ≃ G.edgeFinset`,
  together with degree bounds and the exact three-part cut identity (`cutVec_add_cutVec`,
  `cutSum_add_cutSum`).
- The linear programming relaxation `tseitinPolytope` of a Tseitin parity formula with vertex
  parities `parity : V → Fin 2`, together with compactness (`isCompact_tseitinPolytope`),
  convexity (`convex_tseitinPolytope`), integer-freeness under odd total parity
  (`disjoint_tseitinPolytope_intPoints`), and direct emptiness when `G.maxDegree = 0`
  (`tseitinPolytope_eq_empty_of_maxDegree_eq_zero`).
- The Beame et al. recursive vertex-bisection enumerative branching proof (`enumCubeTree`,
  `tseitinBisectTree`, `tseitinEnumTree`), its validity (`isProofFor_tseitinEnumTree`), and its
  quasi-polynomial node count bound (`size_tseitinEnumTree_le`).
- The quasi-polynomial Chvátal–Gomory cutting-plane refutation upper bound of length at most
  $2^\Delta (n \Delta)^{6 (\lfloor \log_2 n \rfloor + 1)}$ (`tseitin_cp_refutation_upper_bound`
  and `iteratedCGClosure_tseitinPolytope_eq_empty`).
- A concrete non-vacuity benchmark on the triangle graph
  $K_3 = \mathrm{SimpleGraph.completeGraph}(\mathrm{Fin}\ 3)$ with odd parity assignment
  `![1, 0, 0]`, showing that `tseitinPolytope` is nonempty (`half_mem_k3TseitinPolytope`),
  integer-free, and refuted by a nonempty sequence of Chvátal–Gomory cuts
  (`k3_tseitin_cp_refutation`).

## Main declarations

- `incEdges`, `card_incEdges`, `cutEdges`, `cutVec`, `cutSum`, `cutVec_add_cutVec`,
  `cutSum_add_cutSum`.
- `tseitinPolytope`, `isCompact_tseitinPolytope`, `convex_tseitinPolytope`,
  `disjoint_tseitinPolytope_intPoints`, `tseitinPolytope_eq_empty_of_maxDegree_eq_zero`.
- `enumCubeTree`, `tseitinBisectTree`, `tseitinEnumTree`, `isProofFor_tseitinEnumTree`,
  `size_tseitinEnumTree_le`.
- `tseitin_cp_refutation_upper_bound`, `iteratedCGClosure_tseitinPolytope_eq_empty`.
- `k3EdgeEquiv`, `k3TseitinPolytope`, `half_mem_k3TseitinPolytope`, `k3_tseitin_cp_refutation`.

## Source correspondence

- `branching-arxiv.tex` (`arXiv:2006.04124v1`):
  - Section 1.1, `(SAT-LP)` (L273–277) and Section 1.3 (L517–525): Tseitin CNF-LP relaxation
    (`tseitinPolytope`) and handshaking unsatisfiability (`disjoint_tseitinPolytope_intPoints`).
  - Section 1.4, Theorem 1.3 (L778–784) and Section 4.1 (L2588–2630):
    recursive bisection enumerative branching proof (`tseitinEnumTree`) and cutting-plane upper
    bound (`tseitin_cp_refutation_upper_bound`).
-/

public section

namespace Papers.arxiv_2006_04124

/-! ### Edge incidences, vertex cuts, and the disjoint-union cut identity -/

section GraphCuts

/-- Set of edge indices in `Fin m` incident to vertex `v` in `G`. -/
def incEdges {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (eEquiv : Fin m ≃ G.edgeFinset) (v : V) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ v ∈ (eEquiv i).1

/-- Definitional unfolding of `incEdges`. -/
lemma incEdges_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (eEquiv : Fin m ≃ G.edgeFinset) (v : V) :
    incEdges G eEquiv v = Finset.univ.filter fun i : Fin m ↦ v ∈ (eEquiv i).1 := by
  rfl

/-- Membership characterization for `incEdges`. -/
@[simp, grind =]
lemma mem_incEdges_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {eEquiv : Fin m ≃ G.edgeFinset} {v : V} {i : Fin m} :
    i ∈ incEdges G eEquiv v ↔ v ∈ (eEquiv i).1 := by
  simp [incEdges_def]

/-- The number of incident edge indices at `v` equals `G.degree v`. -/
lemma card_incEdges {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (eEquiv : Fin m ≃ G.edgeFinset) (v : V) :
    (incEdges G eEquiv v).card = G.degree v := by
  rw [← G.card_incidenceFinset_eq_degree, G.incidenceFinset_eq_filter]
  refine Finset.card_bij (fun i _ ↦ (eEquiv i).1) ?_ ?_ ?_
  · intro i hi
    rw [mem_incEdges_iff] at hi
    exact Finset.mem_filter.mpr ⟨(eEquiv i).2, hi⟩
  · intro i₁ _ i₂ _ h
    exact eEquiv.injective (Subtype.ext h)
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨he_edge, hv_mem⟩
    refine ⟨eEquiv.symm ⟨e, he_edge⟩, ?_, by simp⟩
    rw [mem_incEdges_iff]
    simpa using hv_mem

/-- Every vertex has at most `G.maxDegree` incident edge indices. -/
lemma card_incEdges_le_maxDegree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (eEquiv : Fin m ≃ G.edgeFinset) (v : V) :
    (incEdges G eEquiv v).card ≤ G.maxDegree := by
  rw [card_incEdges]
  exact G.degree_le_maxDegree v

/-- Every edge of a simple graph is incident to exactly two vertices. -/
lemma card_verts_incEdges {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (eEquiv : Fin m ≃ G.edgeFinset) (i : Fin m) :
    (Finset.univ.filter fun v : V ↦ i ∈ incEdges G eEquiv v).card = 2 := by
  have hset : (Finset.univ.filter fun v : V ↦ i ∈ incEdges G eEquiv v) =
      ((eEquiv i).1 : Sym2 V).toFinset := by
    ext v
    simp [mem_incEdges_iff]
  rw [hset]
  exact G.card_toFinset_mem_edgeFinset (eEquiv i)

/-- Set of edge indices $E[A, B]$ having one endpoint in `A` and the other endpoint in `B`. -/
def cutEdges {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (eEquiv : Fin m ≃ G.edgeFinset) (A B : Finset V) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ ∃ a ∈ A, ∃ b ∈ B, (eEquiv i).1 = s(a, b)

/-- Definitional unfolding of `cutEdges`. -/
lemma cutEdges_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (eEquiv : Fin m ≃ G.edgeFinset) (A B : Finset V) :
    cutEdges G eEquiv A B =
      Finset.univ.filter fun i : Fin m ↦ ∃ a ∈ A, ∃ b ∈ B, (eEquiv i).1 = s(a, b) := by
  rfl

/-- Membership characterization for `cutEdges`. -/
@[simp, grind =]
lemma mem_cutEdges_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {eEquiv : Fin m ≃ G.edgeFinset} {A B : Finset V} {i : Fin m} :
    i ∈ cutEdges G eEquiv A B ↔ ∃ a ∈ A, ∃ b ∈ B, (eEquiv i).1 = s(a, b) := by
  simp [cutEdges_def]

/-- Cut edges with empty right vertex set are empty. -/
@[simp]
lemma cutEdges_empty_right {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (eEquiv : Fin m ≃ G.edgeFinset) (A : Finset V) :
    cutEdges G eEquiv A ∅ = ∅ := by
  ext i
  simp [mem_cutEdges_iff]

/-- For a single vertex `v`, the cut $E[\{v\}, V \setminus \{v\}]$ equals `incEdges G eEquiv v`. -/
lemma cutEdges_singleton_sdiff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (eEquiv : Fin m ≃ G.edgeFinset) (v : V) :
    cutEdges G eEquiv {v} (Finset.univ \ {v}) = incEdges G eEquiv v := by
  ext i
  rw [mem_cutEdges_iff, mem_incEdges_iff]
  constructor
  · rintro ⟨a, ha, b, _, heq⟩
    rw [Finset.mem_singleton.mp ha] at heq
    rw [heq]
    exact Sym2.mem_mk_left v b
  · intro hv
    have hrep : ∃ u w : V, (eEquiv i).1 = s(u, w) := by
      induction (eEquiv i).1 using Sym2.ind with
      | _ u w => exact ⟨u, w, rfl⟩
    obtain ⟨u, w, heq⟩ := hrep
    have hnot_diag : ¬ ((eEquiv i).1).IsDiag := G.not_isDiag_of_mem_edgeFinset (eEquiv i).2
    rw [heq, Sym2.mk_isDiag_iff] at hnot_diag
    rw [heq, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · refine ⟨v, Finset.mem_singleton_self v, w, ?_, heq⟩
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ w, Finset.notMem_singleton.mpr (Ne.symm hnot_diag)⟩
    · refine ⟨v, Finset.mem_singleton_self v, u, ?_, heq.trans (Sym2.eq_swap)⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.notMem_singleton.mpr hnot_diag⟩

/-- Upper bound $|E[A, B]| \le |A| \cdot \Delta \le |V| \cdot \Delta$. -/
lemma card_cutEdges_le_card_verts_mul_maxDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (eEquiv : Fin m ≃ G.edgeFinset)
    (A B : Finset V) :
    (cutEdges G eEquiv A B).card ≤ Fintype.card V * G.maxDegree := by
  have hsub : cutEdges G eEquiv A B ⊆ A.biUnion (fun a ↦ incEdges G eEquiv a) := by
    intro i hi
    rcases mem_cutEdges_iff.mp hi with ⟨a, ha, b, _, heq⟩
    refine Finset.mem_biUnion.mpr ⟨a, ha, ?_⟩
    rw [mem_incEdges_iff, heq]
    exact Sym2.mem_mk_left a b
  calc (cutEdges G eEquiv A B).card
      ≤ (A.biUnion fun a ↦ incEdges G eEquiv a).card := Finset.card_le_card hsub
    _ ≤ ∑ a ∈ A, (incEdges G eEquiv a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ A, G.maxDegree :=
          Finset.sum_le_sum fun a _ ↦ card_incEdges_le_maxDegree G eEquiv a
    _ = A.card * G.maxDegree := by simp
    _ ≤ Fintype.card V * G.maxDegree :=
          Nat.mul_le_mul_right G.maxDegree (Finset.card_le_univ A)

/-- Integer $0/1$ indicator vector in $\mathbb{Z}^m$ of the cut `cutEdges G eEquiv A B`. -/
def cutVec {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (eEquiv : Fin m ≃ G.edgeFinset) (A B : Finset V) : Fin m → ℤ :=
  fun i ↦ if i ∈ cutEdges G eEquiv A B then 1 else 0

/-- Definitional unfolding of `cutVec`. -/
lemma cutVec_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (eEquiv : Fin m ≃ G.edgeFinset) (A B : Finset V) :
    cutVec G eEquiv A B = fun i ↦ if i ∈ cutEdges G eEquiv A B then 1 else 0 := by
  rfl

/-- Coordinate evaluation of `cutVec`. -/
@[simp, grind =]
lemma cutVec_apply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (eEquiv : Fin m ≃ G.edgeFinset) (A B : Finset V) (i : Fin m) :
    cutVec G eEquiv A B i = if i ∈ cutEdges G eEquiv A B then 1 else 0 := by
  rfl

/-- Sum $x(E[A, B]) = \sum_{e \in E[A, B]} x_e$ of edge variables crossing $(A, B)$. -/
def cutSum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (eEquiv : Fin m ≃ G.edgeFinset) (A B : Finset V) (x : Fin m → ℝ) : ℝ :=
  ∑ i ∈ cutEdges G eEquiv A B, x i

/-- Definitional unfolding of `cutSum`. -/
lemma cutSum_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (eEquiv : Fin m ≃ G.edgeFinset) (A B : Finset V) :
    cutSum G eEquiv A B = fun x ↦ ∑ i ∈ cutEdges G eEquiv A B, x i := by
  rfl

/-- Evaluation of `cutSum`. -/
@[simp, grind =]
lemma cutSum_apply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (eEquiv : Fin m ≃ G.edgeFinset) (A B : Finset V)
    (x : Fin m → ℝ) :
    cutSum G eEquiv A B x = ∑ i ∈ cutEdges G eEquiv A B, x i := by
  rfl

/-- Dot product with `intToReal (cutVec G eEquiv A B)` equals `cutSum G eEquiv A B x`. -/
lemma intToReal_cutVec_dotProduct {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (eEquiv : Fin m ≃ G.edgeFinset) (A B : Finset V)
    (x : Fin m → ℝ) :
    intToReal (cutVec G eEquiv A B) ⬝ᵥ x = cutSum G eEquiv A B x := by
  rw [dotProduct, cutSum_apply]
  simp only [intToReal_apply, cutVec_apply, Int.cast_ite, Int.cast_one, Int.cast_zero]
  calc ∑ i : Fin m, (if i ∈ cutEdges G eEquiv A B then (1 : ℝ) else 0) * x i
      = ∑ i : Fin m, if i ∈ cutEdges G eEquiv A B then x i else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> ring
    _ = ∑ i ∈ Finset.univ.filter (· ∈ cutEdges G eEquiv A B), x i := by
          rw [Finset.sum_filter]
    _ = ∑ i ∈ cutEdges G eEquiv A B, x i := by
          congr 1
          ext i
          simp

/-- Coordinatewise integer cut identity: for disjoint vertex subsets $U_1, U_2 \subseteq V$,
$\mathbf{1}_{E[U_1, V \setminus U_1]} + \mathbf{1}_{E[U_2, V \setminus U_2]} =
\mathbf{1}_{E[U_1 \cup U_2, V \setminus (U_1 \cup U_2)]} + 2 \mathbf{1}_{E[U_1, U_2]}$. -/
theorem cutVec_add_cutVec {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (eEquiv : Fin m ≃ G.edgeFinset) {U₁ U₂ : Finset V}
    (hdisj : Disjoint U₁ U₂) :
    cutVec G eEquiv U₁ (Finset.univ \ U₁) + cutVec G eEquiv U₂ (Finset.univ \ U₂) =
      cutVec G eEquiv (U₁ ∪ U₂) (Finset.univ \ (U₁ ∪ U₂)) +
        (2 : ℤ) • cutVec G eEquiv U₁ U₂ := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cutVec_apply]
  have hrep : ∃ u w : V, (eEquiv i).1 = s(u, w) := by
    induction (eEquiv i).1 using Sym2.ind with
    | _ u w => exact ⟨u, w, rfl⟩
  obtain ⟨u, w, heq⟩ := hrep
  have hmem_iff : ∀ (A B : Finset V),
      i ∈ cutEdges G eEquiv A B ↔ (u ∈ A ∧ w ∈ B) ∨ (w ∈ A ∧ u ∈ B) := by
    intro A B
    rw [mem_cutEdges_iff]
    constructor
    · rintro ⟨a, ha, b, hb, hab⟩
      rw [heq, Sym2.eq_iff] at hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨ha, hb⟩
      · exact Or.inr ⟨ha, hb⟩
    · rintro (⟨huA, hwB⟩ | ⟨hwA, huB⟩)
      · exact ⟨u, huA, w, hwB, heq⟩
      · exact ⟨w, hwA, u, huB, heq.trans Sym2.eq_swap⟩
  have hdisj_u : ¬ (u ∈ U₁ ∧ u ∈ U₂) := fun h ↦ Finset.disjoint_left.mp hdisj h.1 h.2
  have hdisj_w : ¬ (w ∈ U₁ ∧ w ∈ U₂) := fun h ↦ Finset.disjoint_left.mp hdisj h.1 h.2
  simp only [hmem_iff, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
  by_cases hu1 : u ∈ U₁ <;> by_cases hu2 : u ∈ U₂ <;>
    by_cases hw1 : w ∈ U₁ <;> by_cases hw2 : w ∈ U₂ <;> simp_all

/-- Real cut-sum identity: for disjoint vertex subsets $U_1, U_2 \subseteq V$,
$x(E[U_1, V \setminus U_1]) + x(E[U_2, V \setminus U_2]) =
x(E[U_1 \cup U_2, V \setminus (U_1 \cup U_2)]) + 2 x(E[U_1, U_2])$. -/
theorem cutSum_add_cutSum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (eEquiv : Fin m ≃ G.edgeFinset) {U₁ U₂ : Finset V}
    (hdisj : Disjoint U₁ U₂) (x : Fin m → ℝ) :
    cutSum G eEquiv U₁ (Finset.univ \ U₁) x + cutSum G eEquiv U₂ (Finset.univ \ U₂) x =
      cutSum G eEquiv (U₁ ∪ U₂) (Finset.univ \ (U₁ ∪ U₂)) x +
        2 * cutSum G eEquiv U₁ U₂ x := by
  simp only [← intToReal_cutVec_dotProduct]
  rw [← add_dotProduct, ← intToReal_add, cutVec_add_cutVec G eEquiv hdisj,
    intToReal_add, intToReal_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]
  norm_num

end GraphCuts

/-! ### Tseitin SAT-LP relaxation polytope -/

section TseitinPolytope

/-- Linear programming relaxation of the Tseitin formula on graph `G` with edge indexing `eEquiv`
and vertex parities `parity : V → Fin 2`: edge variables satisfy $0 \le x_e \le 1$, and for every
vertex $v \in V$ and forbidden odd/even incident subset $S \subseteq E(v)$ with
$|S| \bmod 2 \ne l_v$, the clause inequality
$\sum_{e \in E(v) \setminus S} x_e + \sum_{e \in S} (1 - x_e) \ge 1$ holds. -/
def tseitinPolytope {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (eEquiv : Fin m ≃ G.edgeFinset) (parity : V → Fin 2) :
    Set (Fin m → ℝ) :=
  {x | (∀ i : Fin m, 0 ≤ x i ∧ x i ≤ 1) ∧
    ∀ (v : V) (S : Finset (Fin m)),
      S ⊆ incEdges G eEquiv v → S.card % 2 ≠ (parity v).1 →
        1 ≤ (∑ i ∈ incEdges G eEquiv v \ S, x i) + ∑ i ∈ S, (1 - x i)}

/-- Definitional unfolding of `tseitinPolytope`. -/
lemma tseitinPolytope_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (eEquiv : Fin m ≃ G.edgeFinset) (parity : V → Fin 2) :
    tseitinPolytope G eEquiv parity =
      {x | (∀ i : Fin m, 0 ≤ x i ∧ x i ≤ 1) ∧
        ∀ (v : V) (S : Finset (Fin m)),
          S ⊆ incEdges G eEquiv v → S.card % 2 ≠ (parity v).1 →
            1 ≤ (∑ i ∈ incEdges G eEquiv v \ S, x i) + ∑ i ∈ S, (1 - x i)} := by
  rfl

/-- Membership characterization for `tseitinPolytope`. -/
@[simp, grind =]
lemma mem_tseitinPolytope_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} {eEquiv : Fin m ≃ G.edgeFinset} {parity : V → Fin 2}
    {x : Fin m → ℝ} :
    x ∈ tseitinPolytope G eEquiv parity ↔
      (∀ i : Fin m, 0 ≤ x i ∧ x i ≤ 1) ∧
      ∀ (v : V) (S : Finset (Fin m)),
        S ⊆ incEdges G eEquiv v → S.card % 2 ≠ (parity v).1 →
          1 ≤ (∑ i ∈ incEdges G eEquiv v \ S, x i) + ∑ i ∈ S, (1 - x i) := by
  rfl

/-- `tseitinPolytope` is a compact subset of $\mathbb{R}^m$. -/
theorem isCompact_tseitinPolytope {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (eEquiv : Fin m ≃ G.edgeFinset) (parity : V → Fin 2) :
    IsCompact (tseitinPolytope G eEquiv parity) := by
  have heq : tseitinPolytope G eEquiv parity =
      Set.Icc 0 1 ∩ ⋂ (v : V) (S : Finset (Fin m)) (_ : S ⊆ incEdges G eEquiv v)
        (_ : S.card % 2 ≠ (parity v).1),
          {x : Fin m → ℝ |
            1 ≤ (∑ i ∈ incEdges G eEquiv v \ S, x i) + ∑ i ∈ S, (1 - x i)} := by
    ext x
    simp [mem_tseitinPolytope_iff, Set.mem_Icc, Pi.le_def, forall_and]
  rw [heq]
  refine isCompact_Icc.inter_right ?_
  refine isClosed_iInter fun v ↦ isClosed_iInter fun S ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ ?_
  have hcont : Continuous (fun x : Fin m → ℝ ↦
      (∑ i ∈ incEdges G eEquiv v \ S, x i) + ∑ i ∈ S, (1 - x i)) :=
    (continuous_finsetSum _ fun i _ ↦ continuous_apply i).add
      (continuous_finsetSum _ fun i _ ↦ continuous_const.sub (continuous_apply i))
  exact isClosed_Ici.preimage hcont

/-- `tseitinPolytope` is a convex subset of $\mathbb{R}^m$. -/
theorem convex_tseitinPolytope {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (eEquiv : Fin m ≃ G.edgeFinset) (parity : V → Fin 2) :
    Convex ℝ (tseitinPolytope G eEquiv parity) := by
  intro x hx y hy a b ha hb hab
  rw [mem_tseitinPolytope_iff] at hx hy ⊢
  refine ⟨fun i ↦ ?_, fun v S hS hpar ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hx0 := (hx.1 i).1
    have hx1 := (hx.1 i).2
    have hy0 := (hy.1 i).1
    have hy1 := (hy.1 i).2
    exact ⟨by nlinarith, by nlinarith⟩
  · have hlin : (∑ i ∈ incEdges G eEquiv v \ S, (a • x + b • y) i) +
        (∑ i ∈ S, (1 - (a • x + b • y) i)) =
          a * ((∑ i ∈ incEdges G eEquiv v \ S, x i) + ∑ i ∈ S, (1 - x i)) +
          b * ((∑ i ∈ incEdges G eEquiv v \ S, y i) + ∑ i ∈ S, (1 - y i)) := by
      have hterm1 : ∑ i ∈ incEdges G eEquiv v \ S, (a • x + b • y) i =
          a * (∑ i ∈ incEdges G eEquiv v \ S, x i) +
            b * (∑ i ∈ incEdges G eEquiv v \ S, y i) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
      have hterm2 : ∑ i ∈ S, (1 - (a • x + b • y) i) =
          a * (∑ i ∈ S, (1 - x i)) + b * (∑ i ∈ S, (1 - y i)) := by
        have hpt : ∀ i : Fin m, 1 - (a • x + b • y) i = a * (1 - x i) + b * (1 - y i) := by
          intro i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linear_combination 1 * (hab.symm)
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hterm1, hterm2]
      ring
    rw [hlin]
    have hcx := hx.2 v S hS hpar
    have hcy := hy.2 v S hS hpar
    nlinarith

/-- Handshaking unsatisfiability: when $\sum_{v \in V} l_v \equiv 1 \pmod 2$, `tseitinPolytope`
contains no integer points. -/
theorem disjoint_tseitinPolytope_intPoints {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (eEquiv : Fin m ≃ G.edgeFinset)
    (parity : V → Fin 2) (hodd : (∑ v : V, (parity v).1) % 2 = 1) :
    Disjoint (tseitinPolytope G eEquiv parity) (intPoints (Fin m)) := by
  rw [Set.disjoint_left]
  rintro x hx ⟨z, rfl⟩
  rw [mem_tseitinPolytope_iff] at hx
  rcases hx with ⟨hbox, hclauses⟩
  have hz01 : ∀ i : Fin m, z i = 0 ∨ z i = 1 := by
    intro i
    have h0 : (0 : ℝ) ≤ (z i : ℝ) := (hbox i).1
    have h1 : (z i : ℝ) ≤ (1 : ℝ) := (hbox i).2
    have hz0 : 0 ≤ z i := by exact_mod_cast h0
    have hz1 : z i ≤ 1 := by exact_mod_cast h1
    omega
  let H : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ z i = 1
  let S : V → Finset (Fin m) := fun v ↦ (incEdges G eEquiv v).filter fun i : Fin m ↦ z i = 1
  have hS_mod : ∀ v : V, (S v).card % 2 = (parity v).1 := by
    intro v
    by_contra hne
    have hcl := hclauses v (S v) (Finset.filter_subset _ _) hne
    have hsum1 : ∑ i ∈ incEdges G eEquiv v \ S v, (z i : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_filter] at hi
      have hnot1 : z i ≠ 1 := fun hz1 ↦ hi.2 ⟨hi.1, hz1⟩
      have hz0 : z i = 0 := (hz01 i).resolve_right hnot1
      simp [hz0]
    have hsum2 : ∑ i ∈ S v, (1 - (z i : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hz1 : z i = 1 := (Finset.mem_filter.mp hi).2
      simp [hz1]
    simp only [Pi.intCastAddMonoidHom_apply, hsum1, hsum2] at hcl
    norm_num at hcl
  have hhandshake : ∑ v : V, (S v).card = 2 * H.card := by
    have hS_eq : ∀ v : V, (S v).card = ∑ i ∈ H, if i ∈ incEdges G eEquiv v then 1 else 0 := by
      intro v
      rw [← Finset.card_filter]
      congr 1
      ext i
      simp [S, H, and_comm]
    simp_rw [hS_eq]
    rw [Finset.sum_comm]
    have hinner : ∀ i ∈ H,
        (∑ v : V, if i ∈ incEdges G eEquiv v then 1 else 0) = 2 := by
      intro i _
      rw [← Finset.card_filter]
      exact card_verts_incEdges G eEquiv i
    rw [Finset.sum_congr rfl hinner]
    simp [Nat.mul_comm]
  have hmod_even : (∑ v : V, (parity v).1) % 2 = 0 := by
    calc (∑ v : V, (parity v).1) % 2
        = (∑ v : V, ((S v).card % 2)) % 2 := by simp_rw [hS_mod]
      _ = (∑ v : V, (S v).card) % 2 := (Finset.sum_nat_mod _ _ _).symm
      _ = (2 * H.card) % 2 := by rw [hhandshake]
      _ = 0 := by omega
  omega

/-- When `G.maxDegree = 0` and $\sum_{v \in V} l_v \equiv 1 \pmod 2$, some isolated vertex has odd
parity $1$, making `tseitinPolytope` directly empty (`1 ≤ 0` at $S = \emptyset$). -/
theorem tseitinPolytope_eq_empty_of_maxDegree_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (eEquiv : Fin m ≃ G.edgeFinset)
    (parity : V → Fin 2) (hodd : (∑ v : V, (parity v).1) % 2 = 1)
    (hdeg0 : G.maxDegree = 0) :
    tseitinPolytope G eEquiv parity = ∅ := by
  have hex_one : ∃ v : V, (parity v).1 = 1 := by
    by_contra! hall
    have hzero : ∀ v : V, (parity v).1 = 0 := by
      intro v
      have hlt := (parity v).isLt
      have hne := hall v
      omega
    simp [hzero] at hodd
  obtain ⟨v₀, hv₀⟩ := hex_one
  have hinc_empty : incEdges G eEquiv v₀ = ∅ := by
    rw [← Finset.card_eq_zero]
    have hle := card_incEdges_le_maxDegree G eEquiv v₀
    omega
  ext x
  simp only [Set.mem_empty_iff_false, iff_false, mem_tseitinPolytope_iff, not_and]
  intro _ hclauses
  have hcl := hclauses v₀ ∅ (Finset.empty_subset _) (by simp [hv₀])
  rw [hinc_empty] at hcl
  simp at hcl
  norm_num at hcl

end TseitinPolytope

/-! ### Beame et al. recursive vertex-bisection enumerative branching proof -/

section BisectionTree

private lemma zero_one_childCount : (⌊(1 : ℚ)⌋ + 1 - ⌈(0 : ℚ)⌉).toNat = 2 := by
  norm_num

/-- Complete binary enumerative branching tree enumerating $x_i \in \{0, 1\}$ for every coordinate
$i$ in `coords`, terminating in `emptyLeaf 0 0 0`. -/
def enumCubeTree {m : ℕ} : List (Fin m) → EnumBranchingTree m
  | [] => .emptyLeaf 0 0 0
  | i :: rest => .node (Pi.single i 1) 0 1 fun _ ↦ enumCubeTree rest

/-- Exact node count `(enumCubeTree coords).size + 1 = 2 ^ (coords.length + 1)`. -/
lemma size_enumCubeTree_add_one {m : ℕ} (coords : List (Fin m)) :
    (enumCubeTree coords).size + 1 = 2 ^ (coords.length + 1) := by
  induction coords with
  | nil =>
      rw [enumCubeTree, EnumBranchingTree.size_emptyLeaf]
      rfl
  | cons i rest ih =>
      rw [enumCubeTree, EnumBranchingTree.size_node]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, zero_one_childCount,
        smul_eq_mul, List.length_cons, Nat.pow_succ]
      omega

/-- Upper bound `(enumCubeTree coords).size ≤ 2 * 2 ^ coords.length`. -/
lemma size_enumCubeTree_le {m : ℕ} (coords : List (Fin m)) :
    (enumCubeTree coords).size ≤ 2 * 2 ^ coords.length := by
  have h := size_enumCubeTree_add_one coords
  rw [Nat.pow_succ'] at h
  omega

/-- Validity of `enumCubeTree coords` on any set `K` where every coordinate in `coords` lies in
$[0, 1]$ and no point in `K` takes $\{0, 1\}$-values on all coordinates in `coords`. -/
lemma isProofFor_enumCubeTree {m : ℕ} (coords : List (Fin m)) {K : Set (Fin m → ℝ)}
    (hbox : ∀ x ∈ K, ∀ i ∈ coords, 0 ≤ x i ∧ x i ≤ 1)
    (hno01 : ∀ x ∈ K, ¬ ∀ i ∈ coords, x i = 0 ∨ x i = 1) :
    (enumCubeTree coords).IsProofFor K := by
  induction coords generalizing K with
  | nil =>
      rw [enumCubeTree, EnumBranchingTree.isProofFor_emptyLeaf_iff]
      have hemp : K = ∅ := by
        ext x
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hxK
        exact hno01 x hxK fun _ hi ↦ False.elim (List.not_mem_nil hi)
      rw [hemp]
      simp
  | cons i₀ rest ih =>
      rw [enumCubeTree, EnumBranchingTree.isProofFor_node_iff]
      have hdot : ∀ x : Fin m → ℝ, intToReal (Pi.single i₀ 1) ⬝ᵥ x = x i₀ := by
        intro x
        rw [dotProduct, Finset.sum_eq_single i₀]
        · simp
        · intro j _ hj
          simp [Pi.single_eq_of_ne hj]
        · intro hi₀
          exact False.elim (hi₀ (Finset.mem_univ i₀))
      refine ⟨fun x hxK ↦ ?_, fun j ↦ ?_⟩
      · rw [hdot x]
        simpa using hbox x hxK i₀ List.mem_cons_self
      · refine ih (fun x hx i hi ↦ hbox x hx.1 i (List.mem_cons_of_mem i₀ hi)) ?_
        intro x ⟨hxK, hx_hyp⟩ hrest
        rw [mem_hyperplane_iff, hdot x, EnumBranchingTree.childVal_def] at hx_hyp
        have hj_lt : j.1 < 2 := j.isLt.trans_eq zero_one_childCount
        have hxi₀ : x i₀ = 0 ∨ x i₀ = 1 := by
          have hceil0 : (⌈(0 : ℚ)⌉ : ℤ) = 0 := by norm_num
          have hj_val : ⌈(0 : ℚ)⌉ + (j.1 : ℤ) = (j.1 : ℤ) := by omega
          rw [hj_val] at hx_hyp
          rcases (by omega : j.1 = 0 ∨ j.1 = 1) with hj0 | hj1
          · left
            rw [hj0] at hx_hyp
            simpa using hx_hyp
          · right
            rw [hj1] at hx_hyp
            simpa using hx_hyp
        apply hno01 x hxK
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hirest
        · exact hxi₀
        · exact hrest i hirest

/-- Recursive vertex-bisection enumerative branching tree parameterized by recursion depth `depth`,
active contradicting vertex subset `U`, and prescribed boundary cut sum `b_out`. -/
noncomputable def tseitinBisectTree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (eEquiv : Fin m ≃ G.edgeFinset) (parity : V → Fin 2) :
    ℕ → Finset V → ℤ → EnumBranchingTree m
  | 0, U, _ =>
      match U.toList with
      | [] => .emptyLeaf 0 0 0
      | v :: _ => enumCubeTree (incEdges G eEquiv v).toList
  | d + 1, U, b_out =>
      if U.card ≤ 1 then
        match U.toList with
        | [] => .emptyLeaf 0 0 0
        | v :: _ => enumCubeTree (incEdges G eEquiv v).toList
      else
        let U₁ : Finset V := (U.toList.take (U.card / 2)).toFinset
        let U₂ : Finset V := U \ U₁
        let a_mid : Fin m → ℤ := cutVec G eEquiv U₁ U₂
        let M_mid : ℕ := (cutEdges G eEquiv U₁ U₂).card
        let a₁ : Fin m → ℤ := cutVec G eEquiv U₁ (Finset.univ \ U₁)
        let M₁ : ℕ := (cutEdges G eEquiv U₁ (Finset.univ \ U₁)).card
        .node a_mid 0 (M_mid : ℚ) fun idx_mid ↦
          let b_mid : ℤ := EnumBranchingTree.childVal 0 idx_mid.1
          .node a₁ 0 (M₁ : ℚ) fun idx₁ ↦
            let b₁ : ℤ := EnumBranchingTree.childVal 0 idx₁.1
            let b₂ : ℤ := b_out + 2 * b_mid - b₁
            if ((∑ u ∈ U₁, (parity u).1 : ℕ) : ℤ) % 2 ≠ b₁ % 2 then
              tseitinBisectTree G eEquiv parity d U₁ b₁
            else
              tseitinBisectTree G eEquiv parity d U₂ b₂

private lemma singleton_base_isProofFor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (eEquiv : Fin m ≃ G.edgeFinset)
    (parity : V → Fin 2) {U : Finset V} (hU1 : U.card = 1) {b_out : ℤ}
    (hpar : ((∑ u ∈ U, (parity u).1 : ℕ) : ℤ) % 2 ≠ b_out % 2)
    {K : Set (Fin m → ℝ)} (hsub : K ⊆ tseitinPolytope G eEquiv parity)
    (hcut : ∀ x ∈ K, cutSum G eEquiv U (Finset.univ \ U) x = (b_out : ℝ)) :
    (match U.toList with
      | [] => EnumBranchingTree.emptyLeaf 0 0 0
      | v :: _ => enumCubeTree (incEdges G eEquiv v).toList).IsProofFor K := by
  have hlen : U.toList.length = 1 := by rw [Finset.length_toList, hU1]
  cases hlist : U.toList with
  | nil =>
      rw [hlist] at hlen
      simp at hlen
  | cons v rest =>
      have hvU : v ∈ U := Finset.mem_toList.mp (by rw [hlist]; exact List.mem_cons_self)
      obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hU1
      have hvw : v = w := Finset.mem_singleton.mp hvU
      subst hvw
      dsimp only
      refine isProofFor_enumCubeTree (incEdges G eEquiv v).toList ?_ ?_
      · intro x hxK i _
        exact (mem_tseitinPolytope_iff.mp (hsub hxK)).1 i
      · intro x hxK hall01
        have hxP := mem_tseitinPolytope_iff.mp (hsub hxK)
        let S : Finset (Fin m) := (incEdges G eEquiv v).filter fun i ↦ x i = 1
        have hsum_inc : ∑ i ∈ incEdges G eEquiv v, x i = (S.card : ℝ) := by
          have hpt : ∀ i ∈ incEdges G eEquiv v,
              x i = if i ∈ S then (1 : ℝ) else 0 := by
            intro i hi
            rcases hall01 i (Finset.mem_toList.mpr hi) with hx0 | hx1
            · have hnotS : i ∉ S := by simp [S, hx0]
              simp [hx0, hnotS]
            · have hmemS : i ∈ S := Finset.mem_filter.mpr ⟨hi, hx1⟩
              simp [hx1, hmemS]
          rw [Finset.sum_congr rfl hpt]
          have hfilter : (incEdges G eEquiv v).filter (· ∈ S) = S := by
            ext i
            simp [S]
          rw [← Finset.sum_filter, hfilter]
          simp
        have hcut_v : cutSum G eEquiv {v} (Finset.univ \ {v}) x =
            ∑ i ∈ incEdges G eEquiv v, x i := by
          rw [cutSum_apply, cutEdges_singleton_sdiff]
        have hb_eq_real : (S.card : ℝ) = (b_out : ℝ) := by
          rw [← hsum_inc, ← hcut_v]
          exact hcut x hxK
        have hb_eq_int : (S.card : ℤ) = b_out := by exact_mod_cast hb_eq_real
        have hS_mod_ne : S.card % 2 ≠ (parity v).1 := by
          rw [Finset.sum_singleton] at hpar
          intro heq
          apply hpar
          rw [← hb_eq_int, ← heq]
          omega
        have hcl := hxP.2 v S (Finset.filter_subset _ _) hS_mod_ne
        have h0_left : ∑ i ∈ incEdges G eEquiv v \ S, x i = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [Finset.mem_sdiff] at hi
          have hnot1 : x i ≠ 1 := fun hx1 ↦ hi.2 (Finset.mem_filter.mpr ⟨hi.1, hx1⟩)
          exact (hall01 i (Finset.mem_toList.mpr hi.1)).resolve_right hnot1
        have h0_right : ∑ i ∈ S, (1 - x i) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hx1 : x i = 1 := (Finset.mem_filter.mp hi).2
          linarith
        linarith

private lemma singleton_base_size_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (eEquiv : Fin m ≃ G.edgeFinset)
    (U : Finset V) :
    (match U.toList with
      | [] => EnumBranchingTree.emptyLeaf 0 0 0
      | v :: _ => enumCubeTree (incEdges G eEquiv v).toList : EnumBranchingTree m).size ≤
        2 * 2 ^ G.maxDegree := by
  cases U.toList with
  | nil =>
      rw [EnumBranchingTree.size_emptyLeaf]
      have hpos : 1 ≤ 2 ^ G.maxDegree := Nat.one_le_two_pow
      omega
  | cons v _ =>
      dsimp only
      calc (enumCubeTree (incEdges G eEquiv v).toList).size
          ≤ 2 * 2 ^ (incEdges G eEquiv v).toList.length := size_enumCubeTree_le _
        _ = 2 * 2 ^ (incEdges G eEquiv v).card := by rw [Finset.length_toList]
        _ ≤ 2 * 2 ^ G.maxDegree :=
              Nat.mul_le_mul_left 2
                (Nat.pow_le_pow_right (by decide) (card_incEdges_le_maxDegree G eEquiv v))

private lemma bisect_split_props {V : Type*} [DecidableEq V] {U : Finset V} {d : ℕ}
    (hU2 : 2 ≤ U.card) (hU_pow : U.card ≤ 2 ^ (d + 1)) :
    let U₁ : Finset V := (U.toList.take (U.card / 2)).toFinset
    let U₂ : Finset V := U \ U₁
    U₁ ⊆ U ∧ Disjoint U₁ U₂ ∧ U₁ ∪ U₂ = U ∧
      1 ≤ U₁.card ∧ U₁.card ≤ 2 ^ d ∧
      1 ≤ U₂.card ∧ U₂.card ≤ 2 ^ d := by
  intro U₁ U₂
  have hsub : U₁ ⊆ U := by
    intro v hv
    rw [List.mem_toFinset] at hv
    exact Finset.mem_toList.mp (List.mem_of_mem_take hv)
  have hdisj : Disjoint U₁ U₂ := Finset.disjoint_sdiff
  have hunion : U₁ ∪ U₂ = U := Finset.union_sdiff_of_subset hsub
  have hnodup : (U.toList.take (U.card / 2)).Nodup := U.nodup_toList.take
  have hcard1 : U₁.card = U.card / 2 := by
    rw [List.toFinset_card_of_nodup hnodup, List.length_take, Finset.length_toList]
    omega
  have hcard2 : U₂.card = U.card - U.card / 2 := by
    rw [Finset.card_sdiff_of_subset hsub, hcard1]
  have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
  refine ⟨hsub, hdisj, hunion, by omega, by omega, by omega, by omega⟩

/-- Validity of `tseitinBisectTree`: whenever $1 \le |U| \le 2^{\mathrm{depth}}$ and $K$ is a
subset of `tseitinPolytope` on which $x(E[U, V \setminus U]) = b_{\mathrm{out}}$ with parity
mismatch $\sum_{u \in U} l_u \not\equiv b_{\mathrm{out}} \pmod 2$, `tseitinBisectTree` is a valid
enumerative branching proof for `K`. -/
theorem isProofFor_tseitinBisectTree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (eEquiv : Fin m ≃ G.edgeFinset)
    (parity : V → Fin 2) :
    ∀ (depth : ℕ) {U : Finset V} {b_out : ℤ} {K : Set (Fin m → ℝ)},
      1 ≤ U.card →
      U.card ≤ 2 ^ depth →
      ((∑ u ∈ U, (parity u).1 : ℕ) : ℤ) % 2 ≠ b_out % 2 →
      K ⊆ tseitinPolytope G eEquiv parity →
      (∀ x ∈ K, cutSum G eEquiv U (Finset.univ \ U) x = (b_out : ℝ)) →
      (tseitinBisectTree G eEquiv parity depth U b_out).IsProofFor K
  | 0, U, b_out, K, hU_pos, hU_pow, hpar, hsub, hcut => by
      have hU1 : U.card = 1 := by omega
      rw [tseitinBisectTree]
      exact singleton_base_isProofFor G eEquiv parity hU1 hpar hsub hcut
  | d + 1, U, b_out, K, hU_pos, hU_pow, hpar, hsub, hcut => by
      rw [tseitinBisectTree]
      split_ifs with hU_le1
      · have hU1 : U.card = 1 := by omega
        exact singleton_base_isProofFor G eEquiv parity hU1 hpar hsub hcut
      · have hU2 : 2 ≤ U.card := by omega
        obtain ⟨_, hdisj, hunion, hU1_pos, hU1_pow, hU2_pos, hU2_pow⟩ :=
          bisect_split_props hU2 hU_pow
        let U₁ : Finset V := (U.toList.take (U.card / 2)).toFinset
        let U₂ : Finset V := U \ U₁
        let a_mid : Fin m → ℤ := cutVec G eEquiv U₁ U₂
        let M_mid : ℕ := (cutEdges G eEquiv U₁ U₂).card
        let a₁ : Fin m → ℤ := cutVec G eEquiv U₁ (Finset.univ \ U₁)
        let M₁ : ℕ := (cutEdges G eEquiv U₁ (Finset.univ \ U₁)).card
        have hcut_bounds : ∀ (A B : Finset V) (x : Fin m → ℝ),
            x ∈ tseitinPolytope G eEquiv parity →
            ((0 : ℚ) : ℝ) ≤ intToReal (cutVec G eEquiv A B) ⬝ᵥ x ∧
              intToReal (cutVec G eEquiv A B) ⬝ᵥ x ≤ (((cutEdges G eEquiv A B).card : ℚ) : ℝ) := by
          intro A B x hxP
          rw [intToReal_cutVec_dotProduct, cutSum_apply]
          have hbox := (mem_tseitinPolytope_iff.mp hxP).1
          refine ⟨?_, ?_⟩
          · push_cast
            exact Finset.sum_nonneg fun i _ ↦ (hbox i).1
          · calc ∑ i ∈ cutEdges G eEquiv A B, x i
                ≤ ∑ _i ∈ cutEdges G eEquiv A B, (1 : ℝ) :=
                    Finset.sum_le_sum fun i _ ↦ (hbox i).2
              _ = (((cutEdges G eEquiv A B).card : ℚ) : ℝ) := by simp
        rw [EnumBranchingTree.isProofFor_node_iff]
        refine ⟨fun x hxK ↦ hcut_bounds U₁ U₂ x (hsub hxK), fun idx_mid ↦ ?_⟩
        rw [EnumBranchingTree.isProofFor_node_iff]
        refine ⟨fun x hx_mid ↦ hcut_bounds U₁ (Finset.univ \ U₁) x (hsub hx_mid.1),
          fun idx₁ ↦ ?_⟩
        let b_mid : ℤ := EnumBranchingTree.childVal 0 idx_mid.1
        let b₁ : ℤ := EnumBranchingTree.childVal 0 idx₁.1
        let b₂ : ℤ := b_out + 2 * b_mid - b₁
        let K_child : Set (Fin m → ℝ) :=
          (K ∩ hyperplane (intToReal a_mid) ((b_mid : ℤ) : ℝ)) ∩
            hyperplane (intToReal a₁) ((b₁ : ℤ) : ℝ)
        have hchild_sub : K_child ⊆ tseitinPolytope G eEquiv parity :=
          (Set.inter_subset_left.trans Set.inter_subset_left).trans hsub
        have hcut1_child : ∀ x ∈ K_child,
            cutSum G eEquiv U₁ (Finset.univ \ U₁) x = (b₁ : ℝ) := by
          intro x hx
          have hhyp1 := mem_hyperplane_iff.mp hx.2
          rwa [intToReal_cutVec_dotProduct] at hhyp1
        have hcut2_child : ∀ x ∈ K_child,
            cutSum G eEquiv U₂ (Finset.univ \ U₂) x = (b₂ : ℝ) := by
          intro x hx
          have hxK : x ∈ K := hx.1.1
          have hhyp_mid : cutSum G eEquiv U₁ U₂ x = (b_mid : ℝ) := by
            have hh := mem_hyperplane_iff.mp hx.1.2
            rwa [intToReal_cutVec_dotProduct] at hh
          have hhyp1 : cutSum G eEquiv U₁ (Finset.univ \ U₁) x = (b₁ : ℝ) :=
            hcut1_child x hx
          have hcutU : cutSum G eEquiv U (Finset.univ \ U) x = (b_out : ℝ) := hcut x hxK
          have hid := cutSum_add_cutSum G eEquiv hdisj x
          rw [hunion, hhyp1, hcutU, hhyp_mid] at hid
          dsimp only [b₂]
          push_cast
          linarith
        dsimp only
        split_ifs with hpar1
        · exact isProofFor_tseitinBisectTree G eEquiv parity d hU1_pos hU1_pow hpar1
            hchild_sub hcut1_child
        · push Not at hpar1
          have hpar2 : ((∑ u ∈ U₂, (parity u).1 : ℕ) : ℤ) % 2 ≠ b₂ % 2 := by
            have hsum_split : (∑ u ∈ U, (parity u).1) =
                (∑ u ∈ U₁, (parity u).1) + ∑ u ∈ U₂, (parity u).1 := by
              rw [← hunion, Finset.sum_union hdisj]
            rw [hsum_split, Nat.cast_add] at hpar
            dsimp only [U₁, b_mid, b₁, b₂] at hpar hpar1 ⊢
            omega
          exact isProofFor_tseitinBisectTree G eEquiv parity d hU2_pos hU2_pow hpar2
            hchild_sub hcut2_child

/-- Node count bound for `tseitinBisectTree` when `1 ≤ G.maxDegree`: at depth `d`, the tree has at
most $2 \cdot 2^\Delta \cdot (|V| \cdot \Delta)^{4 d}$ nodes. -/
theorem size_tseitinBisectTree_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (eEquiv : Fin m ≃ G.edgeFinset)
    (parity : V → Fin 2) (hdeg_pos : 1 ≤ G.maxDegree) :
    ∀ (d : ℕ) (U : Finset V) (b_out : ℤ),
      (tseitinBisectTree G eEquiv parity d U b_out).size ≤
        2 * 2 ^ G.maxDegree * (Fintype.card V * G.maxDegree) ^ (4 * d)
  | 0, U, b_out => by
      rw [tseitinBisectTree]
      simpa using singleton_base_size_le G eEquiv U
  | d + 1, U, b_out => by
      have hn_ge2 : 2 ≤ Fintype.card V := by
        by_contra hlt
        have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        have h0 : G.maxDegree = 0 := G.maxDegree_of_subsingleton
        omega
      let M : ℕ := Fintype.card V * G.maxDegree
      have hM_ge2 : 2 ≤ M := by
        dsimp only [M]
        nlinarith
      let S_d : ℕ := 2 * 2 ^ G.maxDegree * M ^ (4 * d)
      have hSd_pos : 1 ≤ S_d := by
        dsimp only [S_d]
        have h1 : 1 ≤ 2 ^ G.maxDegree := Nat.one_le_two_pow
        have h2 : 1 ≤ M ^ (4 * d) := Nat.one_le_pow (4 * d) M (by omega)
        nlinarith
      rw [tseitinBisectTree]
      split_ifs with hU_le1
      · have hbase := singleton_base_size_le G eEquiv U
        have hpow_pos : 1 ≤ M ^ (4 * (d + 1)) := Nat.one_le_pow _ M (by omega)
        calc (match U.toList with
            | [] => EnumBranchingTree.emptyLeaf 0 0 0
            | v :: _ => enumCubeTree (incEdges G eEquiv v).toList : EnumBranchingTree m).size
            ≤ 2 * 2 ^ G.maxDegree * 1 := by omega
          _ ≤ 2 * 2 ^ G.maxDegree * M ^ (4 * (d + 1)) :=
                Nat.mul_le_mul_left _ hpow_pos
      · let U₁ : Finset V := (U.toList.take (U.card / 2)).toFinset
        let U₂ : Finset V := U \ U₁
        let M_mid : ℕ := (cutEdges G eEquiv U₁ U₂).card
        let M₁ : ℕ := (cutEdges G eEquiv U₁ (Finset.univ \ U₁)).card
        have hM_mid_le : M_mid + 1 ≤ M + 1 :=
          Nat.add_le_add_right (card_cutEdges_le_card_verts_mul_maxDegree G eEquiv U₁ U₂) 1
        have hM₁_le : M₁ + 1 ≤ M + 1 :=
          Nat.add_le_add_right
            (card_cutEdges_le_card_verts_mul_maxDegree G eEquiv U₁ (Finset.univ \ U₁)) 1
        rw [EnumBranchingTree.size_node]
        have hinner : ∀ idx_mid : Fin (⌊(M_mid : ℚ)⌋ + 1 - ⌈(0 : ℚ)⌉).toNat,
            (EnumBranchingTree.node (cutVec G eEquiv U₁ (Finset.univ \ U₁)) 0 (M₁ : ℚ)
              fun idx₁ ↦
                let b_mid : ℤ := EnumBranchingTree.childVal 0 idx_mid.1
                let b₁ : ℤ := EnumBranchingTree.childVal 0 idx₁.1
                let b₂ : ℤ := b_out + 2 * b_mid - b₁
                if ((∑ u ∈ U₁, (parity u).1 : ℕ) : ℤ) % 2 ≠ b₁ % 2 then
                  tseitinBisectTree G eEquiv parity d U₁ b₁
                else
                  tseitinBisectTree G eEquiv parity d U₂ b₂).size ≤
              1 + (M + 1) * S_d := by
          intro idx_mid
          rw [EnumBranchingTree.size_node]
          have hleaf : ∀ idx₁ : Fin (⌊(M₁ : ℚ)⌋ + 1 - ⌈(0 : ℚ)⌉).toNat,
              (let b_mid : ℤ := EnumBranchingTree.childVal 0 idx_mid.1
              let b₁ : ℤ := EnumBranchingTree.childVal 0 idx₁.1
              let b₂ : ℤ := b_out + 2 * b_mid - b₁
              if ((∑ u ∈ U₁, (parity u).1 : ℕ) : ℤ) % 2 ≠ b₁ % 2 then
                tseitinBisectTree G eEquiv parity d U₁ b₁
              else
                tseitinBisectTree G eEquiv parity d U₂ b₂).size ≤ S_d := by
            intro idx₁
            dsimp only
            split_ifs
            · exact size_tseitinBisectTree_le G eEquiv parity hdeg_pos d U₁ _
            · exact size_tseitinBisectTree_le G eEquiv parity hdeg_pos d U₂ _
          calc 1 + ∑ idx₁ : Fin (⌊(M₁ : ℚ)⌋ + 1 - ⌈(0 : ℚ)⌉).toNat, _
              ≤ 1 + ∑ _idx₁ : Fin (⌊(M₁ : ℚ)⌋ + 1 - ⌈(0 : ℚ)⌉).toNat, S_d :=
                  Nat.add_le_add_left (Finset.sum_le_sum fun idx₁ _ ↦ hleaf idx₁) 1
            _ = 1 + (M₁ + 1) * S_d := by simp
            _ ≤ 1 + (M + 1) * S_d :=
                  Nat.add_le_add_left (Nat.mul_le_mul_right S_d hM₁_le) 1
        have houter :
            1 + (M_mid + 1) * (1 + (M + 1) * S_d) ≤ M ^ 4 * S_d := by
          have hstep1 : 1 + (M_mid + 1) * (1 + (M + 1) * S_d) ≤
              (1 + (M + 1) + (M + 1) ^ 2) * S_d := by
            have h1 : 1 + (M_mid + 1) * (1 + (M + 1) * S_d) ≤
                1 + (M + 1) * (1 + (M + 1) * S_d) :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ hM_mid_le) 1
            have h2 : 1 + (M + 1) * (1 + (M + 1) * S_d) ≤
                (1 + (M + 1) + (M + 1) ^ 2) * S_d := by
              nlinarith
            exact h1.trans h2
          have hstep2 : 1 + (M + 1) + (M + 1) ^ 2 ≤ M ^ 4 := by
            have hM2_ge4 : 4 ≤ M ^ 2 := by nlinarith
            have hM4 : M ^ 4 = M ^ 2 * M ^ 2 := by ring
            rw [hM4]
            nlinarith
          exact hstep1.trans (Nat.mul_le_mul_right S_d hstep2)
        have hpow_eq : M ^ 4 * S_d = 2 * 2 ^ G.maxDegree * M ^ (4 * (d + 1)) := by
          dsimp only [S_d]
          ring
        calc 1 + ∑ idx_mid : Fin (⌊(M_mid : ℚ)⌋ + 1 - ⌈(0 : ℚ)⌉).toNat, _
            ≤ 1 + ∑ _idx_mid : Fin (⌊(M_mid : ℚ)⌋ + 1 - ⌈(0 : ℚ)⌉).toNat,
                (1 + (M + 1) * S_d) :=
                Nat.add_le_add_left (Finset.sum_le_sum fun idx_mid _ ↦ hinner idx_mid) 1
          _ = 1 + (M_mid + 1) * (1 + (M + 1) * S_d) := by simp
          _ ≤ M ^ 4 * S_d := houter
          _ = 2 * 2 ^ G.maxDegree * M ^ (4 * (d + 1)) := hpow_eq

/-- Root Beame et al. enumerative branching tree for `tseitinPolytope G eEquiv parity`, initialized
at depth $\lfloor \log_2 |V| \rfloor + 1$ with $U = V$ and $b_{\mathrm{out}} = 0$. -/
noncomputable def tseitinEnumTree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (eEquiv : Fin m ≃ G.edgeFinset) (parity : V → Fin 2) :
    EnumBranchingTree m :=
  tseitinBisectTree G eEquiv parity (Nat.log 2 (Fintype.card V) + 1) Finset.univ 0

/-- `tseitinEnumTree` is a valid enumerative branching proof for `tseitinPolytope` whenever
$\sum_{v \in V} l_v \equiv 1 \pmod 2$. -/
theorem isProofFor_tseitinEnumTree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (eEquiv : Fin m ≃ G.edgeFinset) (parity : V → Fin 2)
    (hodd : (∑ v : V, (parity v).1) % 2 = 1) :
    (tseitinEnumTree G eEquiv parity).IsProofFor (tseitinPolytope G eEquiv parity) := by
  have huniv_pos : 1 ≤ (Finset.univ : Finset V).card := by
    by_contra h0
    have hemp : (Finset.univ : Finset V) = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hemp] at hodd
    simp at hodd
  have huniv_pow : (Finset.univ : Finset V).card ≤
      2 ^ (Nat.log 2 (Fintype.card V) + 1) := by
    rw [Finset.card_univ]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Fintype.card V)).le
  have hpar_root : ((∑ u ∈ (Finset.univ : Finset V), (parity u).1 : ℕ) : ℤ) % 2 ≠
      (0 : ℤ) % 2 := by
    have hmod_int : ((∑ u : V, (parity u).1 : ℕ) : ℤ) % 2 = 1 := by exact_mod_cast hodd
    omega
  have hcut_root : ∀ x ∈ tseitinPolytope G eEquiv parity,
      cutSum G eEquiv Finset.univ (Finset.univ \ Finset.univ) x = ((0 : ℤ) : ℝ) := by
    intro x _
    simp [cutSum_apply]
  exact isProofFor_tseitinBisectTree G eEquiv parity
    (Nat.log 2 (Fintype.card V) + 1) huniv_pos huniv_pow hpar_root Set.Subset.rfl hcut_root

/-- Quasi-polynomial node count bound for `tseitinEnumTree` when `1 ≤ G.maxDegree`. -/
theorem size_tseitinEnumTree_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (eEquiv : Fin m ≃ G.edgeFinset) (parity : V → Fin 2)
    (hdeg_pos : 1 ≤ G.maxDegree) :
    (tseitinEnumTree G eEquiv parity).size ≤
      2 * 2 ^ G.maxDegree *
        (Fintype.card V * G.maxDegree) ^ (4 * (Nat.log 2 (Fintype.card V) + 1)) :=
  size_tseitinBisectTree_le G eEquiv parity hdeg_pos
    (Nat.log 2 (Fintype.card V) + 1) Finset.univ 0

end BisectionTree

/-! ### Quasi-polynomial Chvátal–Gomory refutation upper bound for Tseitin formulas -/

section MainTheorem

/-- Quasi-polynomial cutting-plane refutation upper bound for Tseitin formulas: for any finite
simple graph `G` on $n = |V|$ vertices of maximum degree $\Delta$ and any odd-sum parity assignment
$l : V \to \{0, 1\}$, there exists a sequence `L` of Chvátal–Gomory cuts refuting
`tseitinPolytope G eEquiv parity` of length at most
$2^\Delta (n \Delta)^{6 (\lfloor \log_2 n \rfloor + 1)}$. -/
theorem tseitin_cp_refutation_upper_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (eEquiv : Fin m ≃ G.edgeFinset)
    (parity : V → Fin 2) (hodd : (∑ v : V, (parity v).1) % 2 = 1) :
    ∃ L : List (Fin m → ℤ),
      cgCutList (tseitinPolytope G eEquiv parity) L = ∅ ∧
        L.length ≤ 2 ^ G.maxDegree *
          (Fintype.card V * G.maxDegree) ^ (6 * (Nat.log 2 (Fintype.card V) + 1)) := by
  rcases Nat.eq_zero_or_pos G.maxDegree with hdeg0 | hdeg_pos
  · refine ⟨[], ?_, Nat.zero_le _⟩
    rw [tseitinPolytope_eq_empty_of_maxDegree_eq_zero G eEquiv parity hodd hdeg0, cgCutList_nil]
  · have hn_ge2 : 2 ≤ Fintype.card V := by
      by_contra hlt
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have h0 : G.maxDegree = 0 := G.maxDegree_of_subsingleton
      omega
    let M : ℕ := Fintype.card V * G.maxDegree
    have hM_ge2 : 2 ≤ M := by
      dsimp only [M]
      nlinarith
    let D : ℕ := Nat.log 2 (Fintype.card V) + 1
    have hD_pos : 1 ≤ D := Nat.succ_pos _
    obtain ⟨L, hL_empty, hL_len⟩ :=
      exists_cgCutList_of_enumBranchingTree
        (isCompact_tseitinPolytope G eEquiv parity)
        (convex_tseitinPolytope G eEquiv parity)
        (isProofFor_tseitinEnumTree G eEquiv parity hodd)
    refine ⟨L, hL_empty, ?_⟩
    have hsize := size_tseitinEnumTree_le G eEquiv parity hdeg_pos
    have h4_le_M2 : 4 ≤ M ^ 2 := by nlinarith
    have hexp_le : 4 * D + 2 ≤ 6 * D := by omega
    calc L.length
        ≤ 2 * (tseitinEnumTree G eEquiv parity).size - 1 := hL_len
      _ ≤ 2 * (tseitinEnumTree G eEquiv parity).size := Nat.sub_le _ _
      _ ≤ 2 * (2 * 2 ^ G.maxDegree * M ^ (4 * D)) := Nat.mul_le_mul_left 2 hsize
      _ = 2 ^ G.maxDegree * (4 * M ^ (4 * D)) := by ring
      _ ≤ 2 ^ G.maxDegree * (M ^ 2 * M ^ (4 * D)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h4_le_M2)
      _ = 2 ^ G.maxDegree * M ^ (4 * D + 2) := by ring
      _ ≤ 2 ^ G.maxDegree * M ^ (6 * D) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hexp_le)

/-- Chvátal–Gomory closure corollary for Tseitin formulas: the
$(2^\Delta (n \Delta)^{6 (\lfloor \log_2 n \rfloor + 1)})$-th iterated elementary Chvátal–Gomory
closure of `tseitinPolytope G eEquiv parity` is empty. -/
theorem iteratedCGClosure_tseitinPolytope_eq_empty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (eEquiv : Fin m ≃ G.edgeFinset)
    (parity : V → Fin 2) (hodd : (∑ v : V, (parity v).1) % 2 = 1) :
    iteratedCGClosure
      (2 ^ G.maxDegree *
        (Fintype.card V * G.maxDegree) ^ (6 * (Nat.log 2 (Fintype.card V) + 1)))
      (tseitinPolytope G eEquiv parity) = ∅ := by
  obtain ⟨L, hL_empty, hL_len⟩ :=
    tseitin_cp_refutation_upper_bound G eEquiv parity hodd
  have hsub1 : iteratedCGClosure L.length (tseitinPolytope G eEquiv parity) = ∅ :=
    Set.eq_empty_of_subset
      (iteratedCGClosure_subset_cgCutList (isCompact_tseitinPolytope G eEquiv parity) L)
      hL_empty
  exact Set.eq_empty_of_subset
    (iteratedCGClosure_antitone (tseitinPolytope G eEquiv parity) hL_len) hsub1

end MainTheorem

/-! ### Concrete non-vacuity benchmark on $K_3$ -/

section K3Benchmark

/-- Explicit edge enumeration `Fin 3 ≃ (SimpleGraph.completeGraph (Fin 3)).edgeFinset` for
$K_3$. -/
def k3EdgeEquiv : Fin 3 ≃ (SimpleGraph.completeGraph (Fin 3)).edgeFinset where
  toFun
    | 0 => ⟨s(0, 1), by decide⟩
    | 1 => ⟨s(1, 2), by decide⟩
    | 2 => ⟨s(0, 2), by decide⟩
  invFun e :=
    if e.1 = s(0, 1) then 0
    else if e.1 = s(1, 2) then 1
    else 2
  left_inv i := by fin_cases i <;> decide
  right_inv e := by
    rcases e with ⟨e, he⟩
    revert he
    refine Sym2.ind (fun u w he ↦ ?_) e
    fin_cases u <;> fin_cases w <;> decide +revert

/-- The Tseitin LP relaxation on $K_3$ with odd parity assignment `![1, 0, 0]`. -/
def k3TseitinPolytope : Set (Fin 3 → ℝ) :=
  tseitinPolytope (SimpleGraph.completeGraph (Fin 3)) k3EdgeEquiv ![1, 0, 0]

private lemma maxDegree_k3 : (SimpleGraph.completeGraph (Fin 3)).maxDegree = 2 := by
  change (⊤ : SimpleGraph (Fin 3)).maxDegree = 2
  rw [SimpleGraph.maxDegree_top]
  decide

private lemma odd_parity_k3 : (∑ v : Fin 3, ((![1, 0, 0] : Fin 3 → Fin 2) v).1) % 2 = 1 := by
  decide

/-- Nonemptiness witness: the fractional point $(1/2, 1/2, 1/2)$ belongs to `k3TseitinPolytope`,
showing that the continuous LP relaxation is feasible while its integer hull is empty. -/
theorem half_mem_k3TseitinPolytope :
    (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) ∈ k3TseitinPolytope := by
  rw [k3TseitinPolytope, mem_tseitinPolytope_iff]
  refine ⟨fun _ ↦ by norm_num, fun v S hS _ ↦ ?_⟩
  have hdeg2 : (incEdges (SimpleGraph.completeGraph (Fin 3)) k3EdgeEquiv v).card = 2 := by
    rw [card_incEdges, SimpleGraph.complete_graph_degree]
    decide
  have hcard_add :
      (incEdges (SimpleGraph.completeGraph (Fin 3)) k3EdgeEquiv v \ S).card + S.card = 2 := by
    rw [Finset.card_sdiff_add_card_eq_card hS, hdeg2]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hcast :
      (((incEdges (SimpleGraph.completeGraph (Fin 3)) k3EdgeEquiv v \ S).card : ℝ) +
        (S.card : ℝ)) = 2 := by
    exact_mod_cast hcard_add
  linarith

/-- Concrete non-vacuity benchmark on $K_3$: `k3TseitinPolytope` is nonempty, disjoint from
`intPoints (Fin 3)`, and admits a nonempty Chvátal–Gomory refutation of length at most
$4 \cdot 6^{12}$. -/
theorem k3_tseitin_cp_refutation :
    k3TseitinPolytope.Nonempty ∧
      Disjoint k3TseitinPolytope (intPoints (Fin 3)) ∧
      ∃ L : List (Fin 3 → ℤ),
        L ≠ [] ∧
        cgCutList k3TseitinPolytope L = ∅ ∧
        L.length ≤ 4 * 6 ^ 12 := by
  refine ⟨⟨_, half_mem_k3TseitinPolytope⟩,
    disjoint_tseitinPolytope_intPoints (SimpleGraph.completeGraph (Fin 3)) k3EdgeEquiv ![1, 0, 0]
      odd_parity_k3, ?_⟩
  obtain ⟨L, hL_empty, hL_len⟩ :=
    tseitin_cp_refutation_upper_bound (SimpleGraph.completeGraph (Fin 3)) k3EdgeEquiv ![1, 0, 0]
      odd_parity_k3
  have hL_ne : L ≠ [] := by
    rintro rfl
    rw [cgCutList_nil] at hL_empty
    have hmem := half_mem_k3TseitinPolytope
    rw [k3TseitinPolytope, hL_empty] at hmem
    exact hmem
  have hcard3 : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  have hlog3 : Nat.log 2 3 = 1 := by decide
  rw [maxDegree_k3, hcard3, hlog3] at hL_len
  refine ⟨L, hL_ne, hL_empty, ?_⟩
  exact hL_len.trans (by norm_num)

end K3Benchmark

end Papers.arxiv_2006_04124
