module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon Kublenz, Sebastian Siebertz,
   Alexandre Vigny, "Constant round distributed domination on graph classes with bounded
   expansion", arXiv:2012.02701, https://arxiv.org/abs/2012.02701. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02701.Preliminaries

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 5 Counterexample Graph Family: Bounded-Expansion Structure

Construction and structural properties of the connected bounded-expansion graph family
`cleaningCounterexample M` ($M \in \mathbb{N}$) satisfying **all** standing assumptions of
Kublenz–Siebertz–Vigny Sections 2–5:

- Uniformly bounded expansion: $\nabla_r(G(M)) = 4$ for every depth $r \in \mathbb{N}$
  (hence `HasBoundedExpansion` with constant $f(r) = 4$ and exact integer $k = 2\nabla_1 = 8$),
- Connected (`cleaningCounterexample_connected`),
- Exact biclique threshold $t = 5 < 8 = 2\nabla_1$: $K_{4,4} \sqsubseteq G(M)$ and
  $K_{5,5} \not\sqsubseteq G(M)$,
- Phase-1 standing assumption (`main.tex:405`): `badDomAllSet G(M) (2 * grad G(M) 1) = ∅`,
- Bounded domination number $10 \le \gamma(G(M)) \le 12$, and `lem:neighborhood-dom2` holds on
  every minimum dominating set `D`.

## Main definitions

- `CleaningVert`, `cleaningCounterexample`: vertex type and graph family $G(M)$.

## Main results

- `cleaningCounterexample_connected`, `cleaningCounterexample_grad_eq_four`,
  `cleaningCounterexample_hasBoundedExpansion`: connectivity and exact grad $\nabla_r(G(M)) = 4$.
- `cleaningCounterexample_k44`, `cleaningCounterexample_not_k55`: exact $t = 5$.
- `cleaningCounterexample_badDomAllSet_empty`, `cleaningCounterexample_dominationNumber_bounds`,
  `cleaningCounterexample_lemma2_holds`: verification of all standing assumptions.
-/

public section

namespace Papers.arxiv_2012_02701

open SimpleGraph

section CounterexampleDef

/-- Vertex type of the connected bounded-expansion counterexample graph $G(M)$ (`M : ℕ`):
- `v1`, `v2`, `v3`, `z i` (`i : Fin 8`): 11 core vertices (independent set),
- `b j` (`j : Fin M`): $B_1$, degree-2 vertices adjacent only to `{v1, v2}`,
- `u j` (`j : Fin M`): $U$, degree-4 vertices adjacent only to `{v1, v2, v3, z 0}`,
- `r i j` (`i : Fin 8`, `j : Fin (100 * M + 1)`): $R_i$, adjacent to `{v3, z i}` (plus `p1` for
  `r 1 0`),
- `p1`: bridge vertex adjacent to `c 0` and `r 1 0`,
- `c k` (`k : Fin 9`): a $K_9$ clique fixing $\nabla_r(G(M)) = 4$. -/
inductive CleaningVert (M : ℕ) : Type
  | v1 : CleaningVert M
  | v2 : CleaningVert M
  | v3 : CleaningVert M
  | z (i : Fin 8) : CleaningVert M
  | b (j : Fin M) : CleaningVert M
  | u (j : Fin M) : CleaningVert M
  | r (i : Fin 8) (j : Fin (100 * M + 1)) : CleaningVert M
  | p1 : CleaningVert M
  | c (k : Fin 9) : CleaningVert M
  deriving DecidableEq

/-- `CleaningVert M` is finite for every `M : ℕ`. -/
instance instFiniteCleaningVert (M : ℕ) : Finite (CleaningVert M) := by
  let encode : CleaningVert M →
      Fin 4 ⊕ Fin 8 ⊕ Fin M ⊕ Fin M ⊕ (Fin 8 × Fin (100 * M + 1)) ⊕ Fin 9
    | .v1 => Sum.inl 0
    | .v2 => Sum.inl 1
    | .v3 => Sum.inl 2
    | .p1 => Sum.inl 3
    | .z i => Sum.inr (Sum.inl i)
    | .b j => Sum.inr (Sum.inr (Sum.inl j))
    | .u j => Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))
    | .r i j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))))
    | .c k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr k))))
  let decode :
      Fin 4 ⊕ Fin 8 ⊕ Fin M ⊕ Fin M ⊕ (Fin 8 × Fin (100 * M + 1)) ⊕ Fin 9 → CleaningVert M
    | .inl 0 => .v1
    | .inl 1 => .v2
    | .inl 2 => .v3
    | .inl 3 => .p1
    | .inr (.inl i) => .z i
    | .inr (.inr (.inl j)) => .b j
    | .inr (.inr (.inr (.inl j))) => .u j
    | .inr (.inr (.inr (.inr (.inl (i, j))))) => .r i j
    | .inr (.inr (.inr (.inr (.inr k)))) => .c k
  exact Finite.of_injective encode
    (Function.LeftInverse.injective (g := decode) fun x ↦ by cases x <;> rfl)

/-- Adjacency relation for `cleaningCounterexample M`. -/
private def cleaningAdj (M : ℕ) : CleaningVert M → CleaningVert M → Prop
  | .v1, .b _ | .b _, .v1 => True
  | .v2, .b _ | .b _, .v2 => True
  | .v1, .u _ | .u _, .v1 => True
  | .v2, .u _ | .u _, .v2 => True
  | .v3, .u _ | .u _, .v3 => True
  | .z i, .u _ | .u _, .z i => i = 0
  | .v3, .r _ _ | .r _ _, .v3 => True
  | .z i, .r i' _ | .r i' _, .z i => i = i'
  | .p1, .r i j | .r i j, .p1 => i = 1 ∧ j = 0
  | .p1, .c k | .c k, .p1 => k = 0
  | .c k, .c k' => k ≠ k'
  | _, _ => False

/-- The connected bounded-expansion counterexample graph $G(M)$ refuting the Section 5
cleaning-up lemma (`main.tex:837-840`), `crl:d3` (`main.tex:862-865`), and the Section 6
approximation ratio (`main.tex:894-900`). -/
def cleaningCounterexample (M : ℕ) : SimpleGraph (CleaningVert M) where
  Adj := cleaningAdj M
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> simp only [cleaningAdj] at h ⊢
    all_goals first | exact h | exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    cases x <;> simp only [cleaningAdj] at h
    exact h rfl⟩

/-- Adjacency characterization for `cleaningCounterexample M`. -/
theorem cleaningCounterexample_adj_v1 {M : ℕ} {x : CleaningVert M} :
    (cleaningCounterexample M).Adj .v1 x ↔ (∃ j, x = .b j) ∨ (∃ j, x = .u j) := by
  cases x <;> simp [cleaningCounterexample, cleaningAdj]

/-- Adjacency characterization at `v2`. -/
theorem cleaningCounterexample_adj_v2 {M : ℕ} {x : CleaningVert M} :
    (cleaningCounterexample M).Adj .v2 x ↔ (∃ j, x = .b j) ∨ (∃ j, x = .u j) := by
  cases x <;> simp [cleaningCounterexample, cleaningAdj]

/-- Adjacency characterization at `v3`. -/
theorem cleaningCounterexample_adj_v3 {M : ℕ} {x : CleaningVert M} :
    (cleaningCounterexample M).Adj .v3 x ↔ (∃ j, x = .u j) ∨ (∃ i j, x = .r i j) := by
  cases x <;> simp [cleaningCounterexample, cleaningAdj]

/-- Adjacency characterization at `z i`. -/
theorem cleaningCounterexample_adj_z {M : ℕ} {i : Fin 8} {x : CleaningVert M} :
    (cleaningCounterexample M).Adj (.z i) x ↔ (i = 0 ∧ ∃ j, x = .u j) ∨ (∃ j, x = .r i j) := by
  cases x <;> simp [cleaningCounterexample, cleaningAdj, eq_comm]

/-- Adjacency characterization at `b j`. -/
theorem cleaningCounterexample_adj_b {M : ℕ} {j : Fin M} {x : CleaningVert M} :
    (cleaningCounterexample M).Adj (.b j) x ↔ x = .v1 ∨ x = .v2 := by
  cases x <;> simp [cleaningCounterexample, cleaningAdj]

/-- Adjacency characterization at `u j`. -/
theorem cleaningCounterexample_adj_u {M : ℕ} {j : Fin M} {x : CleaningVert M} :
    (cleaningCounterexample M).Adj (.u j) x ↔ x = .v1 ∨ x = .v2 ∨ x = .v3 ∨ x = .z 0 := by
  cases x <;> simp [cleaningCounterexample, cleaningAdj]

/-- Adjacency characterization at `r i j`. -/
theorem cleaningCounterexample_adj_r {M : ℕ} {i : Fin 8} {j : Fin (100 * M + 1)}
    {x : CleaningVert M} :
    (cleaningCounterexample M).Adj (.r i j) x ↔
      x = .v3 ∨ x = .z i ∨ (i = 1 ∧ j = 0 ∧ x = .p1) := by
  cases x <;> simp [cleaningCounterexample, cleaningAdj, eq_comm]

/-- Adjacency characterization at `p1`. -/
theorem cleaningCounterexample_adj_p1 {M : ℕ} {x : CleaningVert M} :
    (cleaningCounterexample M).Adj .p1 x ↔ x = .r 1 0 ∨ x = .c 0 := by
  cases x <;> simp [cleaningCounterexample, cleaningAdj]

/-- Adjacency characterization at `c k`. -/
theorem cleaningCounterexample_adj_c {M : ℕ} {k : Fin 9} {x : CleaningVert M} :
    (cleaningCounterexample M).Adj (.c k) x ↔ (k = 0 ∧ x = .p1) ∨ (∃ k', k ≠ k' ∧ x = .c k') := by
  cases x <;> simp [cleaningCounterexample, cleaningAdj]

end CounterexampleDef

section BasicProperties

/-- For every $M \ge 1$, `cleaningCounterexample M` is connected. -/
theorem cleaningCounterexample_connected {M : ℕ} (hM : 1 ≤ M) :
    (cleaningCounterexample M).Connected := by
  let G := cleaningCounterexample M
  have h0M : 0 < M := hM
  let j0 : Fin M := ⟨0, h0M⟩
  have hreach_v1 : ∀ x : CleaningVert M, G.Reachable .v1 x := by
    have rv1 : G.Reachable .v1 .v1 := SimpleGraph.Reachable.refl _
    have rb : ∀ j : Fin M, G.Reachable .v1 (.b j) := fun j ↦
      (cleaningCounterexample_adj_v1.mpr (Or.inl ⟨j, rfl⟩)).reachable
    have ru : ∀ j : Fin M, G.Reachable .v1 (.u j) := fun j ↦
      (cleaningCounterexample_adj_v1.mpr (Or.inr ⟨j, rfl⟩)).reachable
    have rv2 : G.Reachable .v1 .v2 :=
      (rb j0).trans (cleaningCounterexample_adj_b.mpr (Or.inr rfl)).reachable
    have rv3 : G.Reachable .v1 .v3 :=
      (ru j0).trans (cleaningCounterexample_adj_u.mpr (Or.inr (Or.inr (Or.inl rfl)))).reachable
    have rr : ∀ i j, G.Reachable .v1 (.r i j) := fun i j ↦
      rv3.trans (cleaningCounterexample_adj_v3.mpr (Or.inr ⟨i, j, rfl⟩)).reachable
    have rz : ∀ i, G.Reachable .v1 (.z i) := fun i ↦
      (rr i 0).trans (cleaningCounterexample_adj_r.mpr (Or.inr (Or.inl rfl))).reachable
    have rp1 : G.Reachable .v1 .p1 :=
      (rr 1 0).trans (cleaningCounterexample_adj_r.mpr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))).reachable
    have rc0 : G.Reachable .v1 (.c 0) :=
      rp1.trans (cleaningCounterexample_adj_p1.mpr (Or.inr rfl)).reachable
    have rc : ∀ k : Fin 9, G.Reachable .v1 (.c k) := fun k ↦ by
      by_cases hk : k = 0
      · subst hk; exact rc0
      · exact rc0.trans
          (cleaningCounterexample_adj_c.mpr (Or.inr ⟨k, Ne.symm hk, rfl⟩)).reachable
    intro x
    cases x with
    | v1 => exact rv1
    | v2 => exact rv2
    | v3 => exact rv3
    | z i => exact rz i
    | b j => exact rb j
    | u j => exact ru j
    | r i j => exact rr i j
    | p1 => exact rp1
    | c k => exact rc k
  have : Nonempty (CleaningVert M) := ⟨.v1⟩
  exact ⟨fun x y ↦ (hreach_v1 x).symm.trans (hreach_v1 y)⟩

/-- Helper: right-side predicate (`K_9` vertices) in `CleaningVert M`. -/
private def isRightVert {M : ℕ} : CleaningVert M → Prop
  | .c _ => True
  | _ => False

/-- Helper: left-side predicate (`V \ K_9`) in `CleaningVert M`. -/
private def isLeftVert {M : ℕ} (x : CleaningVert M) : Prop := ¬ isRightVert x

/-- The only edge between `isLeftVert` and `isRightVert` in `cleaningCounterexample M` is
`p1 — c 0`. -/
private lemma cleaning_cut_edge {M : ℕ} {x y : CleaningVert M}
    (hx : isLeftVert x) (hy : isRightVert y) (hadj : (cleaningCounterexample M).Adj x y) :
    x = .p1 ∧ y = .c 0 := by
  cases y with
  | c k =>
    cases x <;> simp only [isLeftVert, isRightVert, not_true_eq_false] at hx
    all_goals simp only [cleaningCounterexample, cleaningAdj] at hadj
    · exact ⟨rfl, congrArg CleaningVert.c hadj⟩
  | _ => exact hx.elim (by cases hy)

/-- The subgraph of `cleaningCounterexample M` induced by `V \ ({v1, v2, v3} ∪ K_9)` is a forest. -/
private lemma cleaning_forest_isAcyclic (M : ℕ) :
    ((cleaningCounterexample M).induce
      {x : CleaningVert M | isLeftVert x ∧ x ≠ .v1 ∧ x ≠ .v2 ∧ x ≠ .v3}).IsAcyclic := by
  classical
  let G := cleaningCounterexample M
  let Fset : Set (CleaningVert M) := {x | isLeftVert x ∧ x ≠ .v1 ∧ x ≠ .v2 ∧ x ≠ .v3}
  let F := G.induce Fset
  rw [← SimpleGraph.isDegenerate_one_iff_isAcyclic,
    ← SimpleGraph.isSubgraphDegenerate_iff_isDegenerate, SimpleGraph.isSubgraphDegenerate_iff]
  intro S _ hSne
  -- Helper: show a vertex `v ∈ S` with `≤ 1` neighbor in `F` also has `≤ 1` neighbor in `S`.
  have hdeg_le_of_sub : ∀ (v : Fset) (u : CleaningVert M),
      v ∈ S → (∀ w ∈ S, F.Adj v w → w.1 = u) → ({w ∈ S | F.Adj v w} : Set Fset).ncard ≤ 1 := by
    intro v u _ honly
    by_cases hu : ∃ huF : u ∈ Fset, (⟨u, huF⟩ : Fset) ∈ S
    · obtain ⟨huF, _⟩ := hu
      have hsub : ({w ∈ S | F.Adj v w} : Set Fset) ⊆ {⟨u, huF⟩} := by
        intro w ⟨hwS, hadj⟩
        exact Set.mem_singleton_iff.mpr (Subtype.ext (honly w hwS hadj))
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)
    · have hemp : ({w ∈ S | F.Adj v w} : Set Fset) = ∅ := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hwS hadj
        have heq := honly w hwS hadj
        exact hu ⟨heq ▸ w.2, (Subtype.ext heq : w = ⟨u, heq ▸ w.2⟩) ▸ hwS⟩
      rw [hemp, Set.ncard_empty]
      exact Nat.zero_le 1
  -- Case split on highest-tier vertex present in `S`: `p1`, then `b`, `u`, `r`, finally `z`.
  by_cases hp1 : ∃ v ∈ S, v.1 = .p1
  · obtain ⟨v, hvS, hv1⟩ := hp1
    refine ⟨v, hvS, hdeg_le_of_sub v (.r 1 0) hvS fun w _ hadj ↦ ?_⟩
    have hadj' : G.Adj .p1 w.1 := hv1 ▸ hadj
    rcases cleaningCounterexample_adj_p1.mp hadj' with h | h
    · exact h
    · exact (w.2.1 (h ▸ trivial)).elim
  · by_cases hb : ∃ v ∈ S, ∃ j, v.1 = .b j
    · obtain ⟨v, hvS, j, hv1⟩ := hb
      refine ⟨v, hvS, hdeg_le_of_sub v .v1 hvS fun w _ hadj ↦ ?_⟩
      have hadj' : G.Adj (.b j) w.1 := hv1 ▸ hadj
      rcases cleaningCounterexample_adj_b.mp hadj' with h | h
      · exact (w.2.2.1 h).elim
      · exact (w.2.2.2.1 h).elim
    · by_cases hu : ∃ v ∈ S, ∃ j, v.1 = .u j
      · obtain ⟨v, hvS, j, hv1⟩ := hu
        refine ⟨v, hvS, hdeg_le_of_sub v (.z 0) hvS fun w _ hadj ↦ ?_⟩
        have hadj' : G.Adj (.u j) w.1 := hv1 ▸ hadj
        rcases cleaningCounterexample_adj_u.mp hadj' with h | h | h | h
        · exact (w.2.2.1 h).elim
        · exact (w.2.2.2.1 h).elim
        · exact (w.2.2.2.2 h).elim
        · exact h
      · by_cases hr : ∃ v ∈ S, ∃ i j, v.1 = .r i j
        · obtain ⟨v, hvS, i, j, hv1⟩ := hr
          refine ⟨v, hvS, hdeg_le_of_sub v (.z i) hvS fun w hwS hadj ↦ ?_⟩
          have hadj' : G.Adj (.r i j) w.1 := hv1 ▸ hadj
          rcases cleaningCounterexample_adj_r.mp hadj' with h | h | ⟨_, _, h⟩
          · exact (w.2.2.2.2 h).elim
          · exact h
          · exact (hp1 ⟨w, hwS, h⟩).elim
        · -- Every vertex in `S` must be of the form `.z i`, which is an independent set!
          obtain ⟨v, hvS⟩ := hSne
          have hvz : ∃ i, v.1 = .z i := by
            rcases hv : v.1 with _ | _ | _ | i | j | j | ⟨i, j⟩ | _ | k
            · exact (v.2.2.1 hv).elim
            · exact (v.2.2.2.1 hv).elim
            · exact (v.2.2.2.2 hv).elim
            · exact ⟨i, rfl⟩
            · exact (hb ⟨v, hvS, j, hv⟩).elim
            · exact (hu ⟨v, hvS, j, hv⟩).elim
            · exact (hr ⟨v, hvS, i, j, hv⟩).elim
            · exact (hp1 ⟨v, hvS, hv⟩).elim
            · exact (v.2.1 (hv ▸ trivial)).elim
          obtain ⟨i, hvi⟩ := hvz
          refine ⟨v, hvS, hdeg_le_of_sub v .v1 hvS fun w hwS hadj ↦ ?_⟩
          have hadj' : G.Adj (.z i) w.1 := hvi ▸ hadj
          rcases cleaningCounterexample_adj_z.mp hadj' with ⟨_, j, h⟩ | ⟨j, h⟩
          · exact (hu ⟨w, hwS, j, h⟩).elim
          · exact (hr ⟨w, hwS, i, j, h⟩).elim

/-- For any finite minor `HL` of `G.induce {x | isLeftVert x}` on `nL ≥ 1` vertices,
$|E(H_L)| + 4 \le 4 n_L$. -/
private lemma left_minor_edge_bound {M nL : ℕ} (hnL : 1 ≤ nL)
    {HL : SimpleGraph (Fin nL)} {BL : Fin nL → Set (CleaningVert M)}
    (hBL : HL.IsMinorModel (cleaningCounterexample M) BL)
    (hleft : ∀ w : Fin nL, ∀ x ∈ BL w, isLeftVert x) :
    HL.edgeSet.ncard + 4 ≤ 4 * nL := by
  classical
  let G := cleaningCounterexample M
  -- Separate the ≤ 3 branch sets touching `{v1, v2, v3}` from the remaining forest branch sets.
  let SL : Finset (Fin nL) := Finset.univ.filter fun w ↦
    CleaningVert.v1 ∈ BL w ∨ CleaningVert.v2 ∈ BL w ∨ CleaningVert.v3 ∈ BL w
  let Rem : Finset (Fin nL) := Finset.univ \ SL
  have hSL_le3 : SL.card ≤ 3 := by
    let S1 := Finset.univ.filter fun w : Fin nL ↦ CleaningVert.v1 ∈ BL w
    let S2 := Finset.univ.filter fun w : Fin nL ↦ CleaningVert.v2 ∈ BL w
    let S3 := Finset.univ.filter fun w : Fin nL ↦ CleaningVert.v3 ∈ BL w
    have hle1 : ∀ v : CleaningVert M,
        (Finset.univ.filter fun w : Fin nL ↦ v ∈ BL w).card ≤ 1 := by
      intro v
      rw [Finset.card_le_one]
      intro a ha b hb
      by_contra hne
      exact Set.disjoint_left.mp (hBL.disjoint hne)
        (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    have hsub : SL ⊆ S1 ∪ S2 ∪ S3 := by
      intro w hw
      rcases (Finset.mem_filter.mp hw).2 with h | h | h
      · exact Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le S1 S2
    have c1 : S1.card ≤ 1 := hle1 .v1
    have c2 : S2.card ≤ 1 := hle1 .v2
    have c3 : S3.card ≤ 1 := hle1 .v3
    omega
  have hsum_card : Rem.card + SL.card = nL := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ SL)
    simpa [Rem] using h
  -- Bound edges inside `Rem` using acyclicity of `G.induce ForestVerts`.
  let HRem := HL.induce (Rem : Set (Fin nL))
  have hRem_edges : HRem.edgeSet.ncard ≤ Rem.card - 1 := by
    by_cases hRem0 : Rem.card = 0
    · have hemp : Rem = ∅ := Finset.card_eq_zero.mp hRem0
      have hEdge0 : HRem.edgeSet = ∅ := by
        ext e
        induction e using Sym2.ind with
        | _ a _ => exact (Finset.notMem_empty a.1 (hemp ▸ a.2)).elim
      rw [hEdge0, Set.ncard_empty]
      omega
    · have : Nonempty Rem := (Finset.card_pos.mp (by omega)).to_subtype
      let Fset : Set (CleaningVert M) := {x | isLeftVert x ∧ x ≠ .v1 ∧ x ≠ .v2 ∧ x ≠ .v3}
      let BRem : Rem → Set Fset := fun w ↦ {y : Fset | y.1 ∈ BL w.1}
      have hRem_in_F : ∀ w : Rem, ∀ x ∈ BL w.1, x ∈ Fset := by
        intro w x hx
        have hwNotSL : w.1 ∉ SL := (Finset.mem_sdiff.mp w.2).2
        refine ⟨hleft w.1 x hx, ?_, ?_, ?_⟩
        · intro h
          exact hwNotSL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (h ▸ hx)⟩)
        · intro h
          exact hwNotSL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl (h ▸ hx))⟩)
        · intro h
          exact hwNotSL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr (h ▸ hx))⟩)
      have hBRem : HRem.IsMinorModel (G.induce Fset) BRem := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro w
          obtain ⟨x, hx⟩ := hBL.nonempty w.1
          exact ⟨⟨x, hRem_in_F w x hx⟩, hx⟩
        · intro w
          rw [SimpleGraph.connected_iff]
          obtain ⟨x₀, hx₀⟩ := hBL.nonempty w.1
          refine ⟨fun a b ↦ ?_, ⟨⟨⟨x₀, hRem_in_F w x₀ hx₀⟩, hx₀⟩⟩⟩
          obtain ⟨p⟩ := (hBL.connected w.1) ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩
          let lift : ∀ (u v : BL w.1), (G.induce (BL w.1)).Walk u v →
              ((G.induce Fset).induce (BRem w)).Reachable
                ⟨⟨u.1, hRem_in_F w u.1 u.2⟩, u.2⟩ ⟨⟨v.1, hRem_in_F w v.1 v.2⟩, v.2⟩ := by
            intro u v q
            induction q with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons u v d hadj q ihq =>
              exact (SimpleGraph.Adj.reachable
                (show ((G.induce Fset).induce (BRem w)).Adj
                  ⟨⟨u.1, hRem_in_F w u.1 u.2⟩, u.2⟩ ⟨⟨v.1, hRem_in_F w v.1 v.2⟩, v.2⟩
                  from hadj)).trans ihq
          exact lift ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩ p
        · intro u v hne
          rw [Set.disjoint_left]
          intro y hyu hyv
          exact Set.disjoint_left.mp (hBL.disjoint (fun h ↦ hne (Subtype.ext h))) hyu hyv
        · intro u v huv
          obtain ⟨x, hx, y, hy, hxy⟩ := hBL.exists_adj huv
          exact ⟨⟨x, hRem_in_F u x hx⟩, hx, ⟨y, hRem_in_F v y hy⟩, hy, hxy⟩
      have h1 := IsMinor.edgeSet_ncard_le_card_sub_one_of_isAcyclic ⟨BRem, hBRem⟩
        (cleaning_forest_isAcyclic M)
      rw [Nat.card_eq_fintype_card, Fintype.card_coe] at h1
      omega
  -- Partition `HL.edgeFinset` into edges inside `Rem` and edges incident to `SL`.
  let ERem : Finset (Sym2 (Fin nL)) := HRem.edgeFinset.image (Sym2.map Subtype.val)
  let ESL_in : Finset (Sym2 (Fin nL)) := (SL.offDiag).image fun p ↦ s(p.1, p.2)
  let ESL_cross : Finset (Sym2 (Fin nL)) := (SL ×ˢ Rem).image fun p ↦ s(p.1, p.2)
  have hsub_all : HL.edgeFinset ⊆ ERem ∪ (ESL_in ∪ ESL_cross) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset] at he
      by_cases ha : a ∈ SL <;> by_cases hb : b ∈ SL
      · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
        exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, he.ne⟩, rfl⟩
      · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
        exact Finset.mem_image.mpr
          ⟨(a, b), Finset.mem_product.mpr ⟨ha, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩⟩, rfl⟩
      · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
        exact Finset.mem_image.mpr
          ⟨(b, a), Finset.mem_product.mpr ⟨hb, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩⟩,
            Sym2.eq_swap⟩
      · refine Finset.mem_union_left _ ?_
        refine Finset.mem_image.mpr ⟨s(⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩⟩,
          ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩⟩), ?_, rfl⟩
        rw [SimpleGraph.mem_edgeFinset]
        exact he
  have hERem_card : ERem.card = HRem.edgeSet.ncard := by
    rw [Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
      ← Set.ncard_coe_finset HRem.edgeFinset, coe_edgeFinset]
  have hESL_in_card : 2 * ESL_in.card ≤ SL.card * SL.card := by
    -- Count via `SL.offDiag` where each edge `s(a, b)` has two preimages `(a, b)` and `(b, a)`.
    have hle : 2 * ESL_in.card ≤ SL.offDiag.card := by
      let dbl : Finset (Fin nL × Fin nL) :=
        ESL_in.biUnion fun e ↦ SL.offDiag.filter fun p ↦ s(p.1, p.2) = e
      have hdbl_sub : dbl ⊆ SL.offDiag :=
        Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _
      have hdbl_card :
          dbl.card = ∑ e ∈ ESL_in, (SL.offDiag.filter fun p ↦ s(p.1, p.2) = e).card := by
        rw [Finset.card_biUnion]
        intro e₁ _ e₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
      have h2each : ∀ e ∈ ESL_in, 2 ≤ (SL.offDiag.filter fun p ↦ s(p.1, p.2) = e).card := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨⟨a, b⟩, hab, rfl⟩
        have hab' := Finset.mem_offDiag.mp hab
        have hsub2 : ({(a, b), (b, a)} : Finset (Fin nL × Fin nL)) ⊆
            SL.offDiag.filter fun p ↦ s(p.1, p.2) = s(a, b) := by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hab, rfl⟩
          · exact Finset.mem_filter.mpr
              ⟨Finset.mem_offDiag.mpr ⟨hab'.2.1, hab'.1, hab'.2.2.symm⟩, Sym2.eq_swap⟩
        have hcard2 : ({(a, b), (b, a)} : Finset (Fin nL × Fin nL)).card = 2 :=
          Finset.card_pair (fun h ↦ hab'.2.2 (Prod.mk.inj h).1)
        exact hcard2 ▸ Finset.card_le_card hsub2
      calc 2 * ESL_in.card
          = ∑ _e ∈ ESL_in, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ e ∈ ESL_in, (SL.offDiag.filter fun p ↦ s(p.1, p.2) = e).card :=
            Finset.sum_le_sum h2each
        _ = dbl.card := hdbl_card.symm
        _ ≤ SL.offDiag.card := Finset.card_le_card hdbl_sub
    have hoff : SL.offDiag.card = SL.card * SL.card - SL.card := Finset.offDiag_card SL
    omega
  have hESL_cross_card : ESL_cross.card ≤ SL.card * Rem.card :=
    Finset.card_image_le.trans (by rw [Finset.card_product])
  have hHL_le : HL.edgeSet.ncard ≤ ERem.card + ESL_in.card + ESL_cross.card := by
    have h1 := (Finset.card_le_card hsub_all).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le ESL_in ESL_cross
    rw [← Set.ncard_coe_finset HL.edgeFinset, coe_edgeFinset] at h1
    omega
  rw [hERem_card] at hHL_le
  have hSL_cases : SL.card = 0 ∨ SL.card = 1 ∨ SL.card = 2 ∨ SL.card = 3 := by omega
  rcases hSL_cases with h0 | h1 | h2 | h3
  · simp only [h0] at *; omega
  · simp only [h1] at *; omega
  · simp only [h2] at *; omega
  · simp only [h3] at *; omega

/-- Exact grad $\nabla_r(G(M)) = 4$ for **every** depth $r \in \mathbb{N}$ and every
$M \in \mathbb{N}$. -/
theorem cleaningCounterexample_grad_eq_four (M r : ℕ) :
    grad (cleaningCounterexample M) r = 4 := by
  classical
  let G := cleaningCounterexample M
  apply le_antisymm
  · -- Upper bound: `grad G r ≤ 4`.
    rw [grad_le_iff (by norm_num)]
    intro n H hn0 hmin
    obtain ⟨B, hB⟩ := hmin.isMinor
    -- Partition `Fin n` by whether `B w` lies in left, right, or crosses the bridge.
    let WL : Finset (Fin n) := Finset.univ.filter fun w ↦ ∀ x ∈ B w, isLeftVert x
    let WR : Finset (Fin n) := Finset.univ.filter fun w ↦ ∀ x ∈ B w, isRightVert x
    let WLR : Finset (Fin n) := Finset.univ.filter fun w ↦
      (∃ x ∈ B w, isLeftVert x) ∧ (∃ y ∈ B w, isRightVert y)
    -- Any crossing branch set `w ∈ WLR` must contain both `p1` and `c 0`.
    have hWLR_mem : ∀ w ∈ WLR, CleaningVert.p1 ∈ B w ∧ CleaningVert.c 0 ∈ B w := by
      intro w hw
      obtain ⟨⟨x₀, hx₀, hx₀L⟩, ⟨y₀, hy₀, hy₀R⟩⟩ := (Finset.mem_filter.mp hw).2
      obtain ⟨p⟩ := (hB.connected w) ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩
      have hcross : ∀ (a b : B w) (q : (G.induce (B w)).Walk a b),
          isLeftVert a.1 → isRightVert b.1 →
          CleaningVert.p1 ∈ B w ∧ CleaningVert.c 0 ∈ B w := by
        intro a b q
        induction q with
        | nil => intro hL hR; exact (hL hR).elim
        | @cons a b d hadj q ihq =>
          intro haL hdR
          by_cases hbR : isRightVert b.1
          · obtain ⟨hp1, hc0⟩ := cleaning_cut_edge haL hbR hadj
            exact ⟨hp1 ▸ a.2, hc0 ▸ b.2⟩
          · exact ihq hbR hdR
      exact hcross ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩ p hx₀L hy₀R
    have hWLR_le1 : WLR.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro u hu v hv
      by_contra hne
      exact Set.disjoint_left.mp (hB.disjoint hne) (hWLR_mem u hu).1 (hWLR_mem v hv).1
    have hdisj_LR : Disjoint WL WR := by
      rw [Finset.disjoint_left]
      intro w hwL hwR
      obtain ⟨x, hx⟩ := hB.nonempty w
      exact (Finset.mem_filter.mp hwL).2 x hx ((Finset.mem_filter.mp hwR).2 x hx)
    have hdisj_L_LR : Disjoint WL WLR := by
      rw [Finset.disjoint_left]
      intro w hwL hwLR
      obtain ⟨_, y, hy, hyR⟩ := (Finset.mem_filter.mp hwLR).2
      exact (Finset.mem_filter.mp hwL).2 y hy hyR
    have hdisj_R_LR : Disjoint WR WLR := by
      rw [Finset.disjoint_left]
      intro w hwR hwLR
      obtain ⟨⟨x, hx, hxL⟩, _⟩ := (Finset.mem_filter.mp hwLR).2
      exact hxL ((Finset.mem_filter.mp hwR).2 x hx)
    have hcover : WL ∪ WR ∪ WLR = Finset.univ := by
      ext w
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, WL, WR, WLR, Finset.mem_filter,
        true_and]
      by_cases hL : ∃ x ∈ B w, isLeftVert x
      · by_cases hR : ∃ y ∈ B w, isRightVert y
        · exact Or.inr ⟨hL, hR⟩
        · push Not at hR
          exact Or.inl (Or.inl hR)
      · push Not at hL
        exact Or.inl (Or.inr fun x hx ↦ not_not.mp (hL x hx))
    have hsum_n : WL.card + WR.card + WLR.card = n := by
      have h := congrArg Finset.card hcover
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_L_LR, hdisj_R_LR⟩),
        Finset.card_union_of_disjoint hdisj_LR, Finset.card_univ, Fintype.card_fin] at h
      exact h
    -- Right side `Rall = WR ∪ WLR` has size `≤ 9` (each vertex contains a distinct `c k`).
    let Rall : Finset (Fin n) := WR ∪ WLR
    have hRall_card : Rall.card = WR.card + WLR.card := Finset.card_union_of_disjoint hdisj_R_LR
    have hRall_le9 : Rall.card ≤ 9 := by
      have hex_c : ∀ w ∈ Rall, ∃ k : Fin 9, CleaningVert.c k ∈ B w := by
        intro w hw
        have hexR : ∃ y ∈ B w, isRightVert y := by
          rcases Finset.mem_union.mp hw with hwR | hwLR
          · obtain ⟨y, hy⟩ := hB.nonempty w
            exact ⟨y, hy, (Finset.mem_filter.mp hwR).2 y hy⟩
          · exact (Finset.mem_filter.mp hwLR).2.2
        obtain ⟨y, hy, hyR⟩ := hexR
        cases y with
        | c k => exact ⟨k, hy⟩
        | _ => exact hyR.elim
      choose fc hfc using hex_c
      have hinj : Function.Injective fun w : {w // w ∈ Rall} ↦ fc w.1 w.2 := by
        intro w₁ w₂ heq
        by_contra hne
        have hne' : w₁.1 ≠ w₂.1 := fun h ↦ hne (Subtype.ext h)
        have heq' : fc w₁.1 w₁.2 = fc w₂.1 w₂.2 := heq
        exact Set.disjoint_left.mp (hB.disjoint hne') (hfc w₁.1 w₁.2) (heq' ▸ hfc w₂.1 w₂.2)
      have h1 := Fintype.card_le_of_injective _ hinj
      simpa using h1
    let HR := H.induce (Rall : Set (Fin n))
    have hHR_le : HR.edgeSet.ncard ≤ 4 * Rall.card := by
      have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges HR
      have hcard_Rall : Fintype.card (Rall : Set (Fin n)) = Rall.card := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      have hdeg : ∑ v : (Rall : Set (Fin n)), HR.degree v ≤
          ∑ _v : (Rall : Set (Fin n)), (Rall.card - 1) :=
        Finset.sum_le_sum fun v _ ↦ by
          have := HR.degree_lt_card_verts v
          rw [hcard_Rall] at this
          omega
      rw [Finset.sum_const, Finset.card_univ, hcard_Rall, smul_eq_mul] at hdeg
      have hcard_eq : HR.edgeSet.ncard = HR.edgeFinset.card := by
        rw [← Set.ncard_coe_finset HR.edgeFinset, coe_edgeFinset]
      have hprod : Rall.card * (Rall.card - 1) ≤ 8 * Rall.card := by
        rw [mul_comm]
        exact Nat.mul_le_mul_right Rall.card (by omega)
      omega
    -- Left side `Lall = WL ∪ WLR`: restrict branch sets to `isLeftVert`, yielding a minor of `G_L`.
    let Lall : Finset (Fin n) := WL ∪ WLR
    have hLall_card : Lall.card = WL.card + WLR.card := Finset.card_union_of_disjoint hdisj_L_LR
    let HL := H.induce (Lall : Set (Fin n))
    have hHL_le : 1 ≤ Lall.card → HL.edgeSet.ncard + 4 ≤ 4 * Lall.card := by
      intro hLpos
      let eL : Fin Lall.card ≃ Lall := (Fintype.equivFinOfCardEq (Fintype.card_coe Lall)).symm
      let HL' : SimpleGraph (Fin Lall.card) := HL.comap eL
      let BL' : Fin Lall.card → Set (CleaningVert M) := fun i ↦ B (eL i).1 ∩ {x | isLeftVert x}
      have hBL'_model : HL'.IsMinorModel G BL' := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro i
          rcases Finset.mem_union.mp (eL i).2 with hwL | hwLR
          · obtain ⟨x, hx⟩ := hB.nonempty (eL i).1
            exact ⟨x, hx, (Finset.mem_filter.mp hwL).2 x hx⟩
          · obtain ⟨x, hx, hxL⟩ := (Finset.mem_filter.mp hwLR).2.1
            exact ⟨x, hx, hxL⟩
        · intro i
          rcases Finset.mem_union.mp (eL i).2 with hwL | hwLR
          · have heq : BL' i = B (eL i).1 :=
              Set.inter_eq_left.mpr fun x hx ↦ (Finset.mem_filter.mp hwL).2 x hx
            rw [heq]
            exact hB.connected (eL i).1
          · have hp1B : CleaningVert.p1 ∈ BL' i :=
              ⟨(hWLR_mem _ hwLR).1, by simp [isLeftVert, isRightVert]⟩
            rw [SimpleGraph.connected_iff]
            refine ⟨fun a b ↦ ?_, ⟨⟨.p1, hp1B⟩⟩⟩
            have hto_p1 : ∀ z : BL' i, (G.induce (BL' i)).Reachable z ⟨.p1, hp1B⟩ := by
              intro z
              obtain ⟨p⟩ := (hB.connected (eL i).1) ⟨z.1, z.2.1⟩ ⟨.p1, hp1B.1⟩
              let q := p.bypass
              have hstay : ∀ (a b : B (eL i).1) (w : (G.induce (B (eL i).1)).Walk a b),
                  b = ⟨.p1, hp1B.1⟩ → w.IsPath → (haL : isLeftVert a.1) →
                  (G.induce (BL' i)).Reachable ⟨a.1, a.2, haL⟩ ⟨.p1, hp1B⟩ := by
                intro a b w
                induction w with
                | @nil a =>
                  intro hb _ haL
                  have hap1 : a.1 = .p1 := congrArg (Subtype.val : B (eL i).1 → CleaningVert M) hb
                  have heq : (⟨a.1, a.2, haL⟩ : BL' i) = ⟨.p1, hp1B⟩ := Subtype.ext hap1
                  rw [heq]
                | @cons a b d hadj w ihw =>
                  intro hd hpath haL
                  subst hd
                  have hap1_ne : a.1 ≠ .p1 := by
                    intro heq
                    have hnd := hpath.support_nodup
                    rw [Walk.support_cons, List.nodup_cons] at hnd
                    exact hnd.1 ((Subtype.ext heq : a = ⟨.p1, hp1B.1⟩) ▸ w.end_mem_support)
                  have hbL : isLeftVert b.1 := by
                    intro hbR
                    exact hap1_ne (cleaning_cut_edge haL hbR hadj).1
                  exact (SimpleGraph.Adj.reachable
                    (show (G.induce (BL' i)).Adj ⟨a.1, a.2, haL⟩ ⟨b.1, b.2, hbL⟩
                      from hadj)).trans (ihw rfl hpath.of_cons hbL)
              exact hstay ⟨z.1, z.2.1⟩ ⟨.p1, hp1B.1⟩ q rfl p.bypass_isPath z.2.2
            exact (hto_p1 a).trans (hto_p1 b).symm
        · intro i j hne
          exact (hB.disjoint (fun h ↦ hne (eL.injective (Subtype.ext h)))).mono
            Set.inter_subset_left Set.inter_subset_left
        · intro i j hij
          obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hij
          have hne : (eL i).1 ≠ (eL j).1 := fun h ↦ hij.ne (eL.injective (Subtype.ext h))
          -- At least one of `eL i`, `eL j` lies in `WL` (since `WLR.card ≤ 1`), and no `WL`
          -- branch set can contain `p1` when the other is in `WLR`, so both `x, y` are left.
          have hxyL : isLeftVert x ∧ isLeftVert y := by
            rcases Finset.mem_union.mp (eL i).2 with hiL | hiLR
            · have hxL : isLeftVert x := (Finset.mem_filter.mp hiL).2 x hx
              refine ⟨hxL, fun hyR ↦ ?_⟩
              obtain ⟨hxp1, _⟩ := cleaning_cut_edge hxL hyR hxy
              rcases Finset.mem_union.mp (eL j).2 with hjL | hjLR
              · exact (Finset.mem_filter.mp hjL).2 y hy hyR
              · exact Set.disjoint_left.mp (hB.disjoint hne) (hxp1 ▸ hx) (hWLR_mem _ hjLR).1
            · rcases Finset.mem_union.mp (eL j).2 with hjL | hjLR
              · have hyL : isLeftVert y := (Finset.mem_filter.mp hjL).2 y hy
                refine ⟨fun hxR ↦ ?_, hyL⟩
                obtain ⟨hyp1, _⟩ := cleaning_cut_edge hyL hxR hxy.symm
                exact Set.disjoint_left.mp (hB.disjoint hne) (hWLR_mem _ hiLR).1 (hyp1 ▸ hy)
              · exact (hne (Finset.card_le_one.mp hWLR_le1 (eL i).1 hiLR (eL j).1 hjLR)).elim
          exact ⟨x, ⟨hx, hxyL.1⟩, y, ⟨hy, hxyL.2⟩, hxy⟩
      have hbound := left_minor_edge_bound hLpos hBL'_model fun _ _ h ↦ h.2
      have hiso : HL'.edgeSet.ncard = HL.edgeSet.ncard := by
        have himg : HL.edgeSet = (Sym2.map eL) '' HL'.edgeSet := by
          ext e
          induction e using Sym2.ind with
          | _ a b =>
            constructor
            · intro h
              refine ⟨s(eL.symm a, eL.symm b), ?_, ?_⟩
              · simpa [HL'] using h
              · simp
            · rintro ⟨e', he', heq⟩
              induction e' using Sym2.ind with
              | _ a' b' =>
                change s(eL a', eL b') = s(a, b) at heq
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact he'
                · exact he'.symm
        rw [himg, Set.ncard_image_of_injective _ (Sym2.map.injective eL.injective)]
      omega
    -- Combine `HL`, `HR`, and at most 1 cross edge between `WL` and `WR` (0 if `WLR.Nonempty`).
    let EL : Finset (Sym2 (Fin n)) := HL.edgeFinset.image (Sym2.map Subtype.val)
    let ER : Finset (Sym2 (Fin n)) := HR.edgeFinset.image (Sym2.map Subtype.val)
    let Ecross : Finset (Sym2 (Fin n)) := H.edgeFinset \ (EL ∪ ER)
    have hEL_card : EL.card = HL.edgeSet.ncard := by
      rw [Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
        ← Set.ncard_coe_finset HL.edgeFinset, coe_edgeFinset]
    have hER_card : ER.card = HR.edgeSet.ncard := by
      rw [Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
        ← Set.ncard_coe_finset HR.edgeFinset, coe_edgeFinset]
    have hH_le_sum : H.edgeSet.ncard ≤ HL.edgeSet.ncard + HR.edgeSet.ncard + Ecross.card := by
      have hsub : H.edgeFinset ⊆ (EL ∪ ER) ∪ Ecross := fun e he ↦
        if h : e ∈ EL ∪ ER then Finset.mem_union_left _ h
        else Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he, h⟩)
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le EL ER
      rw [← Set.ncard_coe_finset H.edgeFinset, coe_edgeFinset] at h1
      rw [hEL_card, hER_card] at h2
      omega
    -- Every edge in `Ecross` joins a `WL`-vertex containing `p1` to a `WR`-vertex with `c 0`.
    have hEcross_spec : ∀ e ∈ Ecross, ∃ u ∈ WL, ∃ v ∈ WR,
        e = s(u, v) ∧ CleaningVert.p1 ∈ B u ∧ CleaningVert.c 0 ∈ B v := by
      intro e he
      have heH : e ∈ H.edgeFinset := (Finset.mem_sdiff.mp he).1
      have heNot : e ∉ EL ∪ ER := (Finset.mem_sdiff.mp he).2
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset] at heH
        have ha_mem : a ∈ WL ∨ a ∈ WR ∨ a ∈ WLR := by
          have h : a ∈ WL ∪ WR ∪ WLR := by rw [hcover]; exact Finset.mem_univ a
          simp only [Finset.mem_union] at h
          rcases h with (h1 | h2) | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)
        have hb_mem : b ∈ WL ∨ b ∈ WR ∨ b ∈ WLR := by
          have h : b ∈ WL ∪ WR ∪ WLR := by rw [hcover]; exact Finset.mem_univ b
          simp only [Finset.mem_union] at h
          rcases h with (h1 | h2) | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)
        have hnot_both_L : ¬ (a ∈ Lall ∧ b ∈ Lall) := by
          rintro ⟨haL, hbL⟩
          apply heNot
          refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s(⟨a, haL⟩, ⟨b, hbL⟩), ?_, rfl⟩)
          rw [SimpleGraph.mem_edgeFinset]
          exact heH
        have hnot_both_R : ¬ (a ∈ Rall ∧ b ∈ Rall) := by
          rintro ⟨haR, hbR⟩
          apply heNot
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s(⟨a, haR⟩, ⟨b, hbR⟩), ?_, rfl⟩)
          rw [SimpleGraph.mem_edgeFinset]
          exact heH
        -- Since `WLR ⊆ Lall ∩ Rall`, one endpoint must be in `WL` and the other in `WR`!
        have hcases : (a ∈ WL ∧ b ∈ WR) ∨ (b ∈ WL ∧ a ∈ WR) := by
          rcases ha_mem with haL | haR | haLR <;> rcases hb_mem with hbL | hbR | hbLR
          · exact (hnot_both_L ⟨Finset.mem_union_left _ haL, Finset.mem_union_left _ hbL⟩).elim
          · exact Or.inl ⟨haL, hbR⟩
          · exact (hnot_both_L ⟨Finset.mem_union_left _ haL, Finset.mem_union_right _ hbLR⟩).elim
          · exact Or.inr ⟨hbL, haR⟩
          · exact (hnot_both_R ⟨Finset.mem_union_left _ haR, Finset.mem_union_left _ hbR⟩).elim
          · exact (hnot_both_R ⟨Finset.mem_union_left _ haR, Finset.mem_union_right _ hbLR⟩).elim
          · exact (hnot_both_L ⟨Finset.mem_union_right _ haLR, Finset.mem_union_left _ hbL⟩).elim
          · exact (hnot_both_R ⟨Finset.mem_union_right _ haLR, Finset.mem_union_left _ hbR⟩).elim
          · exact (hnot_both_L ⟨Finset.mem_union_right _ haLR, Finset.mem_union_right _ hbLR⟩).elim
        rcases hcases with ⟨haL, hbR⟩ | ⟨hbL, haR⟩
        · obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj heH
          obtain ⟨hp1, hc0⟩ := cleaning_cut_edge
            ((Finset.mem_filter.mp haL).2 x hx) ((Finset.mem_filter.mp hbR).2 y hy) hxy
          exact ⟨a, haL, b, hbR, rfl, hp1 ▸ hx, hc0 ▸ hy⟩
        · obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj heH.symm
          obtain ⟨hp1, hc0⟩ := cleaning_cut_edge
            ((Finset.mem_filter.mp hbL).2 x hx) ((Finset.mem_filter.mp haR).2 y hy) hxy
          exact ⟨b, hbL, a, haR, Sym2.eq_swap, hp1 ▸ hx, hc0 ▸ hy⟩
    have hEcross_le1 : Ecross.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro e₁ he₁ e₂ he₂
      obtain ⟨u₁, _, v₁, _, rfl, hp1₁, hc0₁⟩ := hEcross_spec e₁ he₁
      obtain ⟨u₂, _, v₂, _, rfl, hp1₂, hc0₂⟩ := hEcross_spec e₂ he₂
      have hu : u₁ = u₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (hB.disjoint hne) hp1₁ hp1₂
      have hv : v₁ = v₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (hB.disjoint hne) hc0₁ hc0₂
      rw [hu, hv]
    -- Final case split on `WLR.card = 0` vs `WLR.card = 1`.
    have hH_le_4n : H.edgeSet.ncard ≤ 4 * n := by
      by_cases hWLR0 : WLR.card = 0
      · by_cases hWL0 : WL.card = 0
        · have hLall0 : Lall.card = 0 := by omega
          have hEcross0 : Ecross.card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro e he
            obtain ⟨u, huL, _⟩ := hEcross_spec e he
            exact Finset.notMem_empty u (Finset.card_eq_zero.mp hWL0 ▸ huL)
          have hHL0 : HL.edgeSet.ncard = 0 := by
            have hemp : Lall = ∅ := Finset.card_eq_zero.mp hLall0
            have hE0 : HL.edgeSet = ∅ := by
              ext e
              induction e using Sym2.ind with
              | _ a _ => exact (Finset.notMem_empty a.1 (hemp ▸ a.2)).elim
            rw [hE0, Set.ncard_empty]
          omega
        · have hHL_b := hHL_le (by omega)
          omega
      · -- `WLR.card = 1`: then `Ecross = ∅` (since `p1` is already in `WLR`) and `1 ≤ Lall.card`.
        have hWLR1 : WLR.card = 1 := by omega
        obtain ⟨wstar, hwstar⟩ := Finset.card_pos.mp (by omega : 0 < WLR.card)
        have hEcross0 : Ecross.card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro e he
          obtain ⟨u, huL, _, _, _, hp1u, _⟩ := hEcross_spec e he
          have hne : u ≠ wstar := fun h ↦
            Finset.disjoint_left.mp hdisj_L_LR huL (h ▸ hwstar)
          exact Set.disjoint_left.mp (hB.disjoint hne) hp1u (hWLR_mem wstar hwstar).1
        have hHL_b := hHL_le (by omega)
        omega
    have hcast : (H.edgeSet.ncard : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hH_le_4n
    exact hcast
  · -- Lower bound: `4 ≤ grad G r` via `K_9 ⊑ G`.
    have hinj : Function.Injective (CleaningVert.c (M := M)) := fun _ _ h ↦ CleaningVert.c.inj h
    have hadj : ∀ ⦃a b : Fin 9⦄, (⊤ : SimpleGraph (Fin 9)).Adj a b →
        G.Adj (.c a) (.c b) := fun a b h ↦
      cleaningCounterexample_adj_c.mpr (Or.inr ⟨b, h, rfl⟩)
    have hmin : IsShallowMinor r (⊤ : SimpleGraph (Fin 9)) G :=
      (IsShallowMinor.of_injective_of_adj hinj hadj).mono (Nat.zero_le r)
    have h1 := edgeSet_ncard_div_le_grad hmin
    have hedge : (⊤ : SimpleGraph (Fin 9)).edgeSet.ncard = 36 := by
      rw [← coe_edgeFinset, Set.ncard_coe_finset]
      decide
    rw [hedge, Nat.card_fin] at h1
    norm_num at h1 ⊢
    exact h1

/-- The class of graphs isomorphic to `cleaningCounterexample M` ($M \ge 1$) has uniformly bounded
expansion (`HasBoundedExpansion`) with constant grad function $f(r) = 4$. -/
theorem cleaningCounterexample_hasBoundedExpansion :
    HasBoundedExpansion.{0} (fun ⦃_ : Type⦄ _ G ↦
      ∃ M : ℕ, 1 ≤ M ∧ Nonempty (G ≃g cleaningCounterexample M)) := by
  rw [hasBoundedExpansion_iff]
  refine ⟨fun _ ↦ 4, fun _ _ G r ⟨M, _, ⟨e⟩⟩ ↦ ?_⟩
  -- Transport `grad G r ≤ 4` across `e : G ≃g cleaningCounterexample M`.
  rw [Nat.cast_ofNat, grad_le_iff (by norm_num)]
  intro n H _ hmin
  rw [isShallowMinor_iff] at hmin
  obtain ⟨B, hModel⟩ := hmin
  -- Transport `IsShallowMinorModel r H G B` to `cleaningCounterexample M` via `e`.
  have hModel' : IsShallowMinorModel r H (cleaningCounterexample M) (fun w ↦ e '' B w) := by
    rw [isShallowMinorModel_iff] at hModel ⊢
    obtain ⟨hB, hrad⟩ := hModel
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro w
      obtain ⟨x, hx⟩ := hB.nonempty w
      exact ⟨e x, x, hx, rfl⟩
    · intro w
      have hconn := hB.connected w
      rw [SimpleGraph.connected_iff] at hconn ⊢
      obtain ⟨hreach, ⟨x₀⟩⟩ := hconn
      refine ⟨fun a b ↦ ?_, ⟨⟨e x₀.1, x₀.1, x₀.2, rfl⟩⟩⟩
      rcases a with ⟨va, xa, hxa, rfl⟩
      rcases b with ⟨vb, xb, hxb, rfl⟩
      obtain ⟨p⟩ := hreach ⟨xa, hxa⟩ ⟨xb, hxb⟩
      let lift : ∀ (u v : B w), (G.induce (B w)).Walk u v →
          ((cleaningCounterexample M).induce (e '' B w)).Reachable
            ⟨e u.1, u.1, u.2, rfl⟩ ⟨e v.1, v.1, v.2, rfl⟩ := by
        intro u v q
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons u v d hadj q ihq =>
          exact (SimpleGraph.Adj.reachable
            (show ((cleaningCounterexample M).induce (e '' B w)).Adj
              ⟨e u.1, u.1, u.2, rfl⟩ ⟨e v.1, v.1, v.2, rfl⟩
              from e.map_rel_iff.mpr hadj)).trans ihq
      exact lift ⟨xa, hxa⟩ ⟨xb, hxb⟩ p
    · intro u v hne
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
      exact Set.disjoint_left.mp (hB.disjoint hne) hx (e.injective heq ▸ hy)
    · intro u v huv
      obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj huv
      exact ⟨e x, ⟨x, hx, rfl⟩, e y, ⟨y, hy, rfl⟩, e.map_rel_iff.mpr hxy⟩
    · intro w
      obtain ⟨⟨c, hc⟩, hdist⟩ := hrad w
      refine ⟨⟨e c, c, hc, rfl⟩, ?_⟩
      rintro ⟨_, x, hx, rfl⟩
      have hd := hdist ⟨x, hx⟩
      -- Transfer `edist ≤ r` via walk length in `G.induce (B w)`!
      have hne_top : (G.induce (B w)).edist ⟨c, hc⟩ ⟨x, hx⟩ ≠ ⊤ :=
        ne_top_of_le_ne_top (by simp) hd
      obtain ⟨p, hp_len⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top
      have hlift_len : ∀ (u v : B w) (q : (G.induce (B w)).Walk u v),
          ∃ q' : ((cleaningCounterexample M).induce (e '' B w)).Walk
            ⟨e u.1, u.1, u.2, rfl⟩ ⟨e v.1, v.1, v.2, rfl⟩, q'.length = q.length := by
        intro u v q
        induction q with
        | nil => exact ⟨.nil, rfl⟩
        | @cons u v d hadj q ihq =>
          obtain ⟨q', hlen'⟩ := ihq
          have hadj' : ((cleaningCounterexample M).induce (e '' B w)).Adj
              ⟨e u.1, u.1, u.2, rfl⟩ ⟨e v.1, v.1, v.2, rfl⟩ := e.map_rel_iff.mpr hadj
          exact ⟨.cons hadj' q', by simp [hlen']⟩
      obtain ⟨p', hp'_len⟩ := hlift_len ⟨c, hc⟩ ⟨x, hx⟩ p
      calc ((cleaningCounterexample M).induce (e '' B w)).edist
            ⟨e c, c, hc, rfl⟩ ⟨e x, x, hx, rfl⟩
          ≤ p'.length := SimpleGraph.edist_le p'
        _ = p.length := by rw [hp'_len]
        _ = (G.induce (B w)).edist ⟨c, hc⟩ ⟨x, hx⟩ := hp_len
        _ ≤ r := hd
  have hle := edgeSet_ncard_le_grad_mul (isShallowMinor_iff.mpr ⟨_, hModel'⟩)
  rw [cleaningCounterexample_grad_eq_four M r, Nat.card_fin] at hle
  exact hle

/-- For $M \ge 4$, $K_{4,4} \sqsubseteq G(M)$ (on $\{v_1, v_2, v_3, z_0\} \times U$). -/
theorem cleaningCounterexample_k44 {M : ℕ} (hM : 4 ≤ M) :
    completeBipartiteGraph (Fin 4) (Fin 4) ⊑ cleaningCounterexample M := by
  let leftV : Fin 4 → CleaningVert M := ![.v1, .v2, .v3, .z 0]
  let f : Fin 4 ⊕ Fin 4 → CleaningVert M
    | Sum.inl i => leftV i
    | Sum.inr j => .u ⟨j.1, by omega⟩
  have hfinj : Function.Injective f := by
    rintro (i₁ | j₁) (i₂ | j₂) h
    · fin_cases i₁ <;> fin_cases i₂ <;> simp [f, leftV] at h ⊢
    · fin_cases i₁ <;> simp [f, leftV] at h
    · fin_cases i₂ <;> simp [f, leftV] at h
    · simp only [f, CleaningVert.u.injEq, Fin.mk.injEq] at h
      exact congrArg Sum.inr (Fin.ext h)
  have hfadj : ∀ ⦃a b : Fin 4 ⊕ Fin 4⦄,
      (completeBipartiteGraph (Fin 4) (Fin 4)).Adj a b →
      (cleaningCounterexample M).Adj (f a) (f b) := by
    rintro (i₁ | j₁) (i₂ | j₂) h
    · simp [completeBipartiteGraph] at h
    · fin_cases i₁ <;> simp [f, leftV, cleaningCounterexample, cleaningAdj]
    · fin_cases i₂ <;> simp [f, leftV, cleaningCounterexample, cleaningAdj]
    · simp [completeBipartiteGraph] at h
  exact ⟨⟨⟨f, fun {a b} h ↦ hfadj h⟩, hfinj⟩⟩

/-- For every $M \in \mathbb{N}$, $K_{5,5} \not\sqsubseteq G(M)$. -/
theorem cleaningCounterexample_not_k55 (M : ℕ) :
    ¬ completeBipartiteGraph (Fin 5) (Fin 5) ⊑ cleaningCounterexample M := by
  rintro ⟨φ⟩
  let G := cleaningCounterexample M
  -- Every vertex `φ x` has at least 5 distinct neighbors in `G`.
  have hdeg5 : ∀ x : Fin 5 ⊕ Fin 5, 5 ≤ (G.neighborSet (φ x)).ncard := by
    intro x
    cases x with
    | inl i =>
      have hsub : (fun j : Fin 5 ↦ φ (Sum.inr j)) '' Set.univ ⊆ G.neighborSet (φ (Sum.inl i)) := by
        rintro _ ⟨j, _, rfl⟩
        exact φ.toHom.map_rel (by simp [completeBipartiteGraph])
      have hinj : Function.Injective (fun j : Fin 5 ↦ φ (Sum.inr j)) := fun a b h ↦
        Sum.inr_injective (φ.injective h)
      have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.image_univ, Set.ncard_range_of_injective hinj, Nat.card_fin] at h1
      exact h1
    | inr j =>
      have hsub : (fun i : Fin 5 ↦ φ (Sum.inl i)) '' Set.univ ⊆ G.neighborSet (φ (Sum.inr j)) := by
        rintro _ ⟨i, _, rfl⟩
        exact φ.toHom.map_rel (by simp [completeBipartiteGraph])
      have hinj : Function.Injective (fun i : Fin 5 ↦ φ (Sum.inl i)) := fun a b h ↦
        Sum.inl_injective (φ.injective h)
      have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.image_univ, Set.ncard_range_of_injective hinj, Nat.card_fin] at h1
      exact h1
  -- All vertices outside `{v1, v2, v3} ∪ {z i} ∪ {c k}` have degree ≤ 4.
  have hdeg_small : ∀ v : CleaningVert M,
      (v ≠ .v1 ∧ v ≠ .v2 ∧ v ≠ .v3 ∧ (∀ i, v ≠ .z i) ∧ (∀ k, v ≠ .c k)) →
      (G.neighborSet v).ncard ≤ 4 := by
    intro v hv
    cases v with
    | v1 => exact (hv.1 rfl).elim
    | v2 => exact (hv.2.1 rfl).elim
    | v3 => exact (hv.2.2.1 rfl).elim
    | z i => exact (hv.2.2.2.1 i rfl).elim
    | c k => exact (hv.2.2.2.2 k rfl).elim
    | b j =>
      have hsub : G.neighborSet (.b j) ⊆ {.v1, .v2} := fun w hw ↦
        cleaningCounterexample_adj_b.mp hw
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        ((Set.ncard_insert_le _ _).trans (by simp))
    | u j =>
      have hsub : G.neighborSet (.u j) ⊆ {.v1, .v2, .v3, .z 0} := fun w hw ↦
        cleaningCounterexample_adj_u.mp hw
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
          ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
            ((Set.ncard_insert_le _ _).trans (by simp)) 1)) 1))
    | r i j =>
      have hsub : G.neighborSet (.r i j) ⊆ {.v3, .z i, .p1} := fun w hw ↦ by
        rcases cleaningCounterexample_adj_r.mp hw with h | h | ⟨_, _, h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
          ((Set.ncard_insert_le _ _).trans (by simp)) 1))
    | p1 =>
      have hsub : G.neighborSet .p1 ⊆ {.r 1 0, .c 0} := fun w hw ↦
        cleaningCounterexample_adj_p1.mp hw
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        ((Set.ncard_insert_le _ _).trans (by simp))
  -- Therefore every `φ x` lies in `{v1, v2, v3} ∪ {z i} ∪ {c k}`.
  -- Since `{v1, v2, v3} ∪ {z i}` has NO edges inside it nor to `{c k}`, and every `x` has an
  -- adjacent `y` in `K_{5,5}`, every `φ x` MUST be of the form `.c k`!
  have hall_c : ∀ x : Fin 5 ⊕ Fin 5, ∃ k : Fin 9, φ x = .c k := by
    intro x
    let y : Fin 5 ⊕ Fin 5 := match x with | Sum.inl _ => Sum.inr 0 | Sum.inr _ => Sum.inl 0
    have hxy : G.Adj (φ x) (φ y) :=
      φ.toHom.map_rel (by cases x <;> simp [y, completeBipartiteGraph])
    have hx_big : φ x = .v1 ∨ φ x = .v2 ∨ φ x = .v3 ∨ (∃ i, φ x = .z i) ∨ (∃ k, φ x = .c k) := by
      by_contra h
      push Not at h
      have := hdeg_small (φ x) h
      have := hdeg5 x
      omega
    have hy_big : φ y = .v1 ∨ φ y = .v2 ∨ φ y = .v3 ∨ (∃ i, φ y = .z i) ∨ (∃ k, φ y = .c k) := by
      by_contra h
      push Not at h
      have := hdeg_small (φ y) h
      have := hdeg5 y
      omega
    rcases hx_big with h | h | h | ⟨i, h⟩ | ⟨k, h⟩
    · rw [h] at hxy
      rcases hy_big with hy | hy | hy | ⟨j, hy⟩ | ⟨k, hy⟩ <;>
        rw [hy] at hxy <;> simp [G, cleaningCounterexample, cleaningAdj] at hxy
    · rw [h] at hxy
      rcases hy_big with hy | hy | hy | ⟨j, hy⟩ | ⟨k, hy⟩ <;>
        rw [hy] at hxy <;> simp [G, cleaningCounterexample, cleaningAdj] at hxy
    · rw [h] at hxy
      rcases hy_big with hy | hy | hy | ⟨j, hy⟩ | ⟨k, hy⟩ <;>
        rw [hy] at hxy <;> simp [G, cleaningCounterexample, cleaningAdj] at hxy
    · rw [h] at hxy
      rcases hy_big with hy | hy | hy | ⟨j, hy⟩ | ⟨k, hy⟩ <;>
        rw [hy] at hxy <;> simp [G, cleaningCounterexample, cleaningAdj] at hxy
    · exact ⟨k, h⟩
  choose fc hfc using hall_c
  have hfc_inj : Function.Injective fc := fun a b h ↦
    φ.injective ((hfc a).trans ((congrArg CleaningVert.c h).trans (hfc b).symm))
  have hcard := Fintype.card_le_of_injective fc hfc_inj
  simp at hcard

/-- Phase-1 standing assumption (`main.tex:405`) holds on `cleaningCounterexample M`:
every vertex's open neighborhood is covered by at most $8 = 2\nabla_1(G(M))$ vertices different
from itself
(`badDomAllSet (cleaningCounterexample M) (2 * grad (cleaningCounterexample M) 1) = ∅`). -/
theorem cleaningCounterexample_badDomAllSet_empty (M : ℕ) :
    badDomAllSet (cleaningCounterexample M) (2 * grad (cleaningCounterexample M) 1) = ∅ := by
  classical
  let G := cleaningCounterexample M
  rw [cleaningCounterexample_grad_eq_four M 1]
  ext x
  simp only [Set.mem_empty_iff_false, iff_false, mem_badDomAllSet_iff, not_not]
  have h8 : (2 * (4 : ℝ)) = (8 : ℕ) := by norm_num
  rw [h8]
  -- Helper: exhibit a finite set `Z` with `x ∉ Z`, `Z.ncard ≤ 8`, covering `N(x)`.
  cases x with
  | v1 =>
    refine ⟨{.v2}, Set.toFinite _, by simp, by simp, ?_⟩
    rw [isCover_iff]
    intro w hw
    rcases cleaningCounterexample_adj_v1.mp hw with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inr ⟨.v2, rfl, cleaningCounterexample_adj_v2.mpr (Or.inl ⟨j, rfl⟩)⟩
    · exact Or.inr ⟨.v2, rfl, cleaningCounterexample_adj_v2.mpr (Or.inr ⟨j, rfl⟩)⟩
  | v2 =>
    refine ⟨{.v1}, Set.toFinite _, by simp, by simp, ?_⟩
    rw [isCover_iff]
    intro w hw
    rcases cleaningCounterexample_adj_v2.mp hw with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inr ⟨.v1, rfl, cleaningCounterexample_adj_v1.mpr (Or.inl ⟨j, rfl⟩)⟩
    · exact Or.inr ⟨.v1, rfl, cleaningCounterexample_adj_v1.mpr (Or.inr ⟨j, rfl⟩)⟩
  | v3 =>
    let Z : Set (CleaningVert M) := Set.range CleaningVert.z
    refine ⟨Z, Set.toFinite _, (by rintro ⟨i, h⟩; cases h), ?_, ?_⟩
    · have hcard : Z.ncard = 8 := by
        rw [Set.ncard_range_of_injective (fun _ _ h ↦ CleaningVert.z.inj h), Nat.card_fin]
      rw [hcard]
    · rw [isCover_iff]
      intro w hw
      rcases cleaningCounterexample_adj_v3.mp hw with ⟨j, rfl⟩ | ⟨i, j, rfl⟩
      · exact Or.inr ⟨.z 0, ⟨0, rfl⟩, cleaningCounterexample_adj_z.mpr (Or.inl ⟨rfl, j, rfl⟩)⟩
      · exact Or.inr ⟨.z i, ⟨i, rfl⟩, cleaningCounterexample_adj_z.mpr (Or.inr ⟨j, rfl⟩)⟩
  | z i =>
    refine ⟨{.v3}, Set.toFinite _, by simp, by simp, ?_⟩
    rw [isCover_iff]
    intro w hw
    rcases cleaningCounterexample_adj_z.mp hw with ⟨_, j, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inr ⟨.v3, rfl, cleaningCounterexample_adj_v3.mpr (Or.inl ⟨j, rfl⟩)⟩
    · exact Or.inr ⟨.v3, rfl, cleaningCounterexample_adj_v3.mpr (Or.inr ⟨i, j, rfl⟩)⟩
  | b j =>
    refine ⟨{.v1, .v2}, Set.toFinite _, by simp, ?_, ?_⟩
    · have hle : (({.v1, .v2} : Set (CleaningVert M)).ncard) ≤ 2 :=
        (Set.ncard_insert_le _ _).trans (by simp)
      exact_mod_cast (hle.trans (by omega : 2 ≤ 8))
    · rw [isCover_iff]
      intro w hw
      exact Or.inl (cleaningCounterexample_adj_b.mp hw)
  | u j =>
    refine ⟨{.v1, .v2, .v3, .z 0}, Set.toFinite _, by simp, ?_, ?_⟩
    · have hle : (({.v1, .v2, .v3, .z 0} : Set (CleaningVert M)).ncard) ≤ 4 :=
        (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
          ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
            ((Set.ncard_insert_le _ _).trans (by simp)) 1)) 1)
      exact_mod_cast (hle.trans (by omega : 4 ≤ 8))
    · rw [isCover_iff]
      intro w hw
      exact Or.inl (cleaningCounterexample_adj_u.mp hw)
  | r i j =>
    refine ⟨{.v3, .z i, .p1}, Set.toFinite _, by simp, ?_, ?_⟩
    · have hle : (({.v3, .z i, .p1} : Set (CleaningVert M)).ncard) ≤ 3 :=
        (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
          ((Set.ncard_insert_le _ _).trans (by simp)) 1)
      exact_mod_cast (hle.trans (by omega : 3 ≤ 8))
    · rw [isCover_iff]
      intro w hw
      rcases cleaningCounterexample_adj_r.mp hw with h | h | ⟨_, _, h⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr h))
  | p1 =>
    refine ⟨{.r 1 0, .c 0}, Set.toFinite _, by simp, ?_, ?_⟩
    · have hle : (({.r 1 0, .c 0} : Set (CleaningVert M)).ncard) ≤ 2 :=
        (Set.ncard_insert_le _ _).trans (by simp)
      exact_mod_cast (hle.trans (by omega : 2 ≤ 8))
    · rw [isCover_iff]
      intro w hw
      exact Or.inl (cleaningCounterexample_adj_p1.mp hw)
  | c k =>
    let k' : Fin 9 := ⟨(k.1 + 1) % 9, Nat.mod_lt _ (by omega)⟩
    have hkk' : k ≠ k' := by
      intro h
      have hv := congrArg Fin.val h
      dsimp only [k'] at hv
      omega
    refine ⟨{.c k', .p1}, Set.toFinite _, ?_, ?_, ?_⟩
    · simp [hkk']
    · have hle : (({.c k', .p1} : Set (CleaningVert M)).ncard) ≤ 2 :=
        (Set.ncard_insert_le _ _).trans (by simp)
      exact_mod_cast (hle.trans (by omega : 2 ≤ 8))
    · rw [isCover_iff]
      intro w hw
      rcases cleaningCounterexample_adj_c.mp hw with ⟨_, rfl⟩ | ⟨k2, _, rfl⟩
      · exact Or.inl (Or.inr rfl)
      · by_cases heq : k2 = k'
        · exact Or.inl (Or.inl (congrArg CleaningVert.c heq))
        · exact Or.inr ⟨.c k', Or.inl rfl,
            cleaningCounterexample_adj_c.mpr (Or.inr ⟨k2, Ne.symm heq, rfl⟩)⟩

/-- Domination number bounds for `cleaningCounterexample M` ($M \ge 1$):
$10 \le \gamma(G(M)) \le 12$. -/
theorem cleaningCounterexample_dominationNumber_bounds {M : ℕ} (hM : 1 ≤ M) :
    10 ≤ dominationNumber (cleaningCounterexample M) ∧
    dominationNumber (cleaningCounterexample M) ≤ 12 := by
  classical
  let G := cleaningCounterexample M
  constructor
  · -- Lower bound: 10 pairwise disjoint closed neighborhoods `N[z 0], ..., N[z 7], N[c 1], N[b 0]`.
    obtain ⟨D, hDdom, hDcard⟩ := exists_min_isDominatingSet G
    rw [← hDcard]
    let j0 : Fin M := ⟨0, hM⟩
    let reps : Fin 10 → CleaningVert M := fun idx ↦
      if h : idx.1 < 8 then .z ⟨idx.1, h⟩
      else if idx.1 = 8 then .c 1
      else .b j0
    have hdisj : Pairwise fun a b : Fin 10 ↦
        Disjoint (closedNeighborSet G (reps a)) (closedNeighborSet G (reps b)) := by
      intro a b hne
      rw [Set.disjoint_left]
      intro x hxa hxb
      rw [mem_closedNeighborSet] at hxa hxb
      -- Classify `x` according to `reps a` and `reps b`!
      have hclass : ∀ (idx : Fin 10), x = reps idx ∨ G.Adj (reps idx) x →
          if h : idx.1 < 8 then
            x = .z ⟨idx.1, h⟩ ∨ (idx.1 = 0 ∧ ∃ j, x = .u j) ∨ (∃ j, x = .r ⟨idx.1, h⟩ j)
          else if idx.1 = 8 then
            ∃ k : Fin 9, x = .c k
          else
            x = .b j0 ∨ x = .v1 ∨ x = .v2 := by
        intro idx hx
        dsimp only [reps] at hx
        split_ifs at hx ⊢ with h1 h2
        · rcases hx with rfl | hadj
          · exact Or.inl rfl
          · rcases cleaningCounterexample_adj_z.mp hadj with ⟨hi0, j, rfl⟩ | ⟨j, rfl⟩
            · exact Or.inr (Or.inl ⟨congrArg Fin.val hi0, j, rfl⟩)
            · exact Or.inr (Or.inr ⟨j, rfl⟩)
        · rcases hx with rfl | hadj
          · exact ⟨1, rfl⟩
          · rcases cleaningCounterexample_adj_c.mp hadj with ⟨h10, _⟩ | ⟨k', _, rfl⟩
            · exact absurd h10 (by decide)
            · exact ⟨k', rfl⟩
        · rcases hx with rfl | hadj
          · exact Or.inl rfl
          · exact Or.inr (cleaningCounterexample_adj_b.mp hadj)
      have ha := hclass a hxa
      have hb := hclass b hxb
      split_ifs at ha with ha1 ha2 <;> split_ifs at hb with hb1 hb2
      · rcases ha with rfl | ⟨ha0, j, rfl⟩ | ⟨j, rfl⟩ <;>
          rcases hb with h | ⟨hb0, _, h⟩ | ⟨_, h⟩
        · exact hne (Fin.ext (congrArg (Fin.val : Fin 8 → ℕ) (CleaningVert.z.inj h)))
        · cases h
        · cases h
        · cases h
        · exact hne (Fin.ext (ha0.trans hb0.symm))
        · cases h
        · cases h
        · cases h
        · exact hne (Fin.ext (congrArg (Fin.val : Fin 8 → ℕ) (CleaningVert.r.inj h).1))
      · rcases ha with rfl | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> rcases hb with ⟨_, h⟩ <;> cases h
      · rcases ha with rfl | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;>
          rcases hb with h | h | h <;> cases h
      · rcases ha with ⟨_, rfl⟩
        rcases hb with h | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
      · exact hne (Fin.ext (ha2.trans hb2.symm))
      · rcases ha with ⟨_, rfl⟩
        rcases hb with h | h | h <;> cases h
      · rcases ha with rfl | rfl | rfl <;>
          rcases hb with h | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
      · rcases ha with rfl | rfl | rfl <;> rcases hb with ⟨_, h⟩ <;> cases h
      · exact hne (Fin.ext (by omega))
    have hhit : ∀ idx : Fin 10, ∃ d ∈ D, d ∈ closedNeighborSet G (reps idx) := by
      intro idx
      rcases (SimpleGraph.isDominatingSet_iff.mp hDdom) (reps idx) with h | ⟨d, hd, hadj⟩
      · exact ⟨reps idx, h, mem_closedNeighborSet.mpr (Or.inl rfl)⟩
      · exact ⟨d, hd, mem_closedNeighborSet.mpr (Or.inr hadj)⟩
    choose f hfD hfN using hhit
    have hfinj : Function.Injective f := by
      intro a b hab
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) (hfN a) (hab ▸ hfN b)
    have hsub : Set.range f ⊆ D := by rintro _ ⟨idx, rfl⟩; exact hfD idx
    have hle := Set.ncard_le_ncard hsub (Set.toFinite D)
    rw [Set.ncard_range_of_injective hfinj, Nat.card_fin] at hle
    exact hle
  · -- Upper bound: `D₀ = {v1, v2, v3, c 0} ∪ {z i | i : Fin 8}` has size 12 and dominates `G`.
    let D0 : Set (CleaningVert M) := {.v1, .v2, .v3, .c 0} ∪ Set.range CleaningVert.z
    have hD0dom : G.IsDominatingSet D0 := by
      rw [SimpleGraph.isDominatingSet_iff]
      intro x
      cases x with
      | v1 => exact Or.inl (Or.inl (Or.inl rfl))
      | v2 => exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
      | v3 => exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
      | z i => exact Or.inl (Or.inr ⟨i, rfl⟩)
      | b j => exact Or.inr ⟨.v1, Or.inl (Or.inl rfl),
          cleaningCounterexample_adj_b.mpr (Or.inl rfl)⟩
      | u j => exact Or.inr ⟨.v1, Or.inl (Or.inl rfl),
          cleaningCounterexample_adj_u.mpr (Or.inl rfl)⟩
      | r i j => exact Or.inr ⟨.v3, Or.inl (Or.inr (Or.inr (Or.inl rfl))),
          cleaningCounterexample_adj_r.mpr (Or.inl rfl)⟩
      | p1 => exact Or.inr ⟨.c 0, Or.inl (Or.inr (Or.inr (Or.inr rfl))),
          cleaningCounterexample_adj_p1.mpr (Or.inr rfl)⟩
      | c k =>
        by_cases hk : k = 0
        · subst hk; exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
        · exact Or.inr ⟨.c 0, Or.inl (Or.inr (Or.inr (Or.inr rfl))),
            cleaningCounterexample_adj_c.mpr (Or.inr ⟨0, hk, rfl⟩)⟩
    have hcard : D0.ncard ≤ 12 := by
      have h1 := Set.ncard_union_le ({.v1, .v2, .v3, .c 0} : Set (CleaningVert M))
        (Set.range CleaningVert.z)
      have h2 : ({.v1, .v2, .v3, .c 0} : Set (CleaningVert M)).ncard ≤ 4 :=
        (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
          ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
            ((Set.ncard_insert_le _ _).trans (by simp)) 1)) 1)
      have h3 : (Set.range (CleaningVert.z (M := M))).ncard = 8 := by
        rw [Set.ncard_range_of_injective (fun _ _ h ↦ CleaningVert.z.inj h), Nat.card_fin]
      change ({.v1, .v2, .v3, .c 0} ∪ Set.range CleaningVert.z : Set (CleaningVert M)).ncard ≤ 12
      omega
    exact (dominationNumber_le_ncard hD0dom).trans hcard

/-- Even the literal conclusion of `lem:neighborhood-dom2` (`main.tex:428-432`) holds on
`cleaningCounterexample M` for every minimum dominating set `D` (whenever `M ≥ 13`). -/
theorem cleaningCounterexample_lemma2_holds {M : ℕ} (hM : 13 ≤ M)
    {D : Set (CleaningVert M)} (hDdom : (cleaningCounterexample M).IsDominatingSet D)
    (hDmin : D.ncard = dominationNumber (cleaningCounterexample M)) :
    (badDomFromSet (cleaningCounterexample M) D
      (2 * grad (cleaningCounterexample M) 1)).ncard ≤
      2 * dominationNumber (cleaningCounterexample M) := by
  classical
  let G := cleaningCounterexample M
  have hgrad := cleaningCounterexample_grad_eq_four M 1
  have hbounds := cleaningCounterexample_dominationNumber_bounds (M := M) (by omega)
  let Core : Set (CleaningVert M) := {.v1, .v2, .v3} ∪ Set.range CleaningVert.z
  -- Every vertex outside `D ∪ Core` is NOT in `badDomFromSet G D 8`.
  have hsub : badDomFromSet G D (2 * grad G 1) ⊆ D ∪ Core := by
    intro x hx
    by_contra hnot
    have hxD : x ∉ D := fun h ↦ hnot (Or.inl h)
    have hxCore : x ∉ Core := fun h ↦ hnot (Or.inr h)
    rw [hgrad, mem_badDomFromSet_iff] at hx
    apply hx
    have h8 : (2 * (4 : ℝ)) = (8 : ℕ) := by norm_num
    rw [h8]
    -- Either `x = c 0` (covered by ≤ 2 vertices of `D \ {c 0}`), or `|N(x)| ≤ 8` (covered by
    -- picking one dominator in `D \ {x}` for each neighbor).
    by_cases hxc0 : x = .c 0
    · subst hxc0
      -- Some `d₁ ∈ D` dominates `c 1`; since `c 0 ∉ D`, `d₁ = c k'` for some `k' ≠ 0`!
      have hdom_c1 := (SimpleGraph.isDominatingSet_iff.mp hDdom) (.c 1)
      have hex_ck : ∃ k' : Fin 9, CleaningVert.c k' ∈ D ∧ k' ≠ 0 := by
        rcases hdom_c1 with h | ⟨d, hd, hadj⟩
        · exact ⟨1, h, by decide⟩
        · rcases cleaningCounterexample_adj_c.mp hadj with ⟨h10, _⟩ | ⟨k', _, rfl⟩
          · exact absurd h10 (by decide)
          · exact ⟨k', hd, fun hk0 ↦ hxD (hk0 ▸ hd)⟩
      obtain ⟨k', hk'D, hk'0⟩ := hex_ck
      -- Some `d₂ ∈ D` dominates `p1` (and `d₂ ≠ c 0` because `c 0 ∉ D`).
      have hex_p1 : ∃ d2 ∈ D, CleaningVert.p1 ∈ closedNeighborSet G d2 := by
        rcases (SimpleGraph.isDominatingSet_iff.mp hDdom) .p1 with h | ⟨d, hd, hadj⟩
        · exact ⟨.p1, h, mem_closedNeighborSet.mpr (Or.inl rfl)⟩
        · exact ⟨d, hd, mem_closedNeighborSet.mpr (Or.inr hadj.symm)⟩
      obtain ⟨d2, hd2D, hd2p1⟩ := hex_p1
      refine ⟨{.c k', d2}, Set.toFinite _, ?_, ?_, ?_, ?_⟩
      · intro z hz
        rcases hz with rfl | rfl
        · exact hk'D
        · exact hd2D
      · intro h
        rcases h with h | h
        · exact hk'0 (CleaningVert.c.inj h.symm)
        · exact hxD (h ▸ hd2D)
      · have hle : (({.c k', d2} : Set (CleaningVert M)).ncard) ≤ 2 :=
          (Set.ncard_insert_le _ _).trans (by simp)
        exact_mod_cast (hle.trans (by omega : 2 ≤ 8))
      · rw [isCover_iff]
        intro w hw
        rcases cleaningCounterexample_adj_c.mp hw with ⟨_, rfl⟩ | ⟨k2, _, rfl⟩
        · rcases mem_closedNeighborSet.mp hd2p1 with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr ⟨d2, Or.inr rfl, h⟩
        · by_cases heq : k2 = k'
          · exact Or.inl (Or.inl (congrArg CleaningVert.c heq))
          · exact Or.inr ⟨.c k', Or.inl rfl,
              cleaningCounterexample_adj_c.mpr (Or.inr ⟨k2, Ne.symm heq, rfl⟩)⟩
    · -- Otherwise `|N(x)| ≤ 8`!
      have hdeg_le8 : (G.neighborSet x).ncard ≤ 8 := by
        cases x with
        | v1 => exact (hxCore (Or.inl (Or.inl rfl))).elim
        | v2 => exact (hxCore (Or.inl (Or.inr (Or.inl rfl)))).elim
        | v3 => exact (hxCore (Or.inl (Or.inr (Or.inr rfl)))).elim
        | z i => exact (hxCore (Or.inr ⟨i, rfl⟩)).elim
        | b j =>
          have hsub' : G.neighborSet (.b j) ⊆ {.v1, .v2} := fun w hw ↦
            cleaningCounterexample_adj_b.mp hw
          have hle : ({.v1, .v2} : Set (CleaningVert M)).ncard ≤ 2 :=
            (Set.ncard_insert_le _ _).trans (by simp)
          exact ((Set.ncard_le_ncard hsub' (Set.toFinite _)).trans hle).trans (by omega)
        | u j =>
          have hsub' : G.neighborSet (.u j) ⊆ {.v1, .v2, .v3, .z 0} := fun w hw ↦
            cleaningCounterexample_adj_u.mp hw
          have hle : ({.v1, .v2, .v3, .z 0} : Set (CleaningVert M)).ncard ≤ 4 :=
            (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
              ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
                ((Set.ncard_insert_le _ _).trans (by simp)) 1)) 1)
          exact ((Set.ncard_le_ncard hsub' (Set.toFinite _)).trans hle).trans (by omega)
        | r i j =>
          have hsub' : G.neighborSet (.r i j) ⊆ {.v3, .z i, .p1} := fun w hw ↦ by
            rcases cleaningCounterexample_adj_r.mp hw with h | h | ⟨_, _, h⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
          have hle : ({.v3, .z i, .p1} : Set (CleaningVert M)).ncard ≤ 3 :=
            (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
              ((Set.ncard_insert_le _ _).trans (by simp)) 1)
          exact ((Set.ncard_le_ncard hsub' (Set.toFinite _)).trans hle).trans (by omega)
        | p1 =>
          have hsub' : G.neighborSet .p1 ⊆ {.r 1 0, .c 0} := fun w hw ↦
            cleaningCounterexample_adj_p1.mp hw
          have hle : ({.r 1 0, .c 0} : Set (CleaningVert M)).ncard ≤ 2 :=
            (Set.ncard_insert_le _ _).trans (by simp)
          exact ((Set.ncard_le_ncard hsub' (Set.toFinite _)).trans hle).trans (by omega)
        | c k =>
          have hk0 : k ≠ 0 := fun h ↦ hxc0 (congrArg CleaningVert.c h)
          have hsub' : G.neighborSet (.c k) ⊆ Set.range CleaningVert.c \ {.c k} := by
            intro w hw
            rcases cleaningCounterexample_adj_c.mp hw with ⟨h0, _⟩ | ⟨k', hne, rfl⟩
            · exact (hk0 h0).elim
            · exact ⟨⟨k', rfl⟩, fun h ↦ hne (CleaningVert.c.inj h.symm)⟩
          have hcard_c : (Set.range (CleaningVert.c (M := M)) \ {.c k}).ncard = 8 := by
            have h1 := Set.ncard_sdiff_singleton_of_mem
              (Set.mem_range_self k : CleaningVert.c k ∈ Set.range (CleaningVert.c (M := M)))
            rw [Set.ncard_range_of_injective (fun _ _ h ↦ CleaningVert.c.inj h), Nat.card_fin] at h1
            omega
          exact (Set.ncard_le_ncard hsub' (Set.toFinite _)).trans (by omega)
      -- For each `w ∈ N(x)`, choose `dom w ∈ D` covering `w`.
      have hdom_each : ∀ w : CleaningVert M, ∃ d ∈ D, w ∈ closedNeighborSet G d := by
        intro w
        rcases (SimpleGraph.isDominatingSet_iff.mp hDdom) w with h | ⟨d, hd, hadj⟩
        · exact ⟨w, h, mem_closedNeighborSet.mpr (Or.inl rfl)⟩
        · exact ⟨d, hd, mem_closedNeighborSet.mpr (Or.inr hadj.symm)⟩
      choose dom hdomD hdomN using hdom_each
      let Z : Set (CleaningVert M) := dom '' G.neighborSet x
      refine ⟨Z, Set.toFinite _, ?_, ?_, ?_, ?_⟩
      · rintro _ ⟨w, _, rfl⟩; exact hdomD w
      · rintro ⟨w, _, heq⟩; exact hxD (heq ▸ hdomD w)
      · have hle : Z.ncard ≤ 8 := (Set.ncard_image_le (Set.toFinite _)).trans hdeg_le8
        exact_mod_cast hle
      · rw [isCover_iff]
        intro w hw
        rcases mem_closedNeighborSet.mp (hdomN w) with heq | hadj
        · exact Or.inl ⟨w, hw, heq.symm⟩
        · exact Or.inr ⟨dom w, ⟨w, hw, rfl⟩, hadj⟩
  -- Since `|D| ≤ 12 < 13 ≤ M`, some `b j₀ ∉ D`, forcing `(D ∩ Core).Nonempty`.
  have hex_b : ∃ j0 : Fin M, CleaningVert.b j0 ∉ D := by
    by_contra hall
    push Not at hall
    have hsub_b : Set.range (CleaningVert.b (M := M)) ⊆ D := by
      rintro _ ⟨j, rfl⟩; exact hall j
    have hle := Set.ncard_le_ncard hsub_b (Set.toFinite D)
    rw [Set.ncard_range_of_injective (fun _ _ h ↦ CleaningVert.b.inj h), Nat.card_fin] at hle
    omega
  obtain ⟨j0, hj0⟩ := hex_b
  have hinter_ne : (D ∩ Core).Nonempty := by
    rcases (SimpleGraph.isDominatingSet_iff.mp hDdom) (.b j0) with h | ⟨d, hd, hadj⟩
    · exact (hj0 h).elim
    · rcases cleaningCounterexample_adj_b.mp hadj with rfl | rfl
      · exact ⟨.v1, hd, Or.inl (Or.inl rfl)⟩
      · exact ⟨.v2, hd, Or.inl (Or.inr (Or.inl rfl))⟩
  have hCore_le11 : Core.ncard ≤ 11 := by
    have h1 := Set.ncard_union_le ({.v1, .v2, .v3} : Set (CleaningVert M))
      (Set.range CleaningVert.z)
    have h2 : ({.v1, .v2, .v3} : Set (CleaningVert M)).ncard ≤ 3 :=
      (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
        ((Set.ncard_insert_le _ _).trans (by simp)) 1)
    have h3 : (Set.range (CleaningVert.z (M := M))).ncard = 8 := by
      rw [Set.ncard_range_of_injective (fun _ _ h ↦ CleaningVert.z.inj h), Nat.card_fin]
    change ({.v1, .v2, .v3} ∪ Set.range CleaningVert.z : Set (CleaningVert M)).ncard ≤ 11
    omega
  have hunion_eq := Set.ncard_union_add_ncard_inter D Core (Set.toFinite D) (Set.toFinite Core)
  have hinter_pos : 1 ≤ (D ∩ Core).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hinter_ne
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  change (badDomFromSet G D (2 * grad G 1)).ncard ≤ 2 * dominationNumber (cleaningCounterexample M)
  omega

end BasicProperties

end Papers.arxiv_2012_02701
