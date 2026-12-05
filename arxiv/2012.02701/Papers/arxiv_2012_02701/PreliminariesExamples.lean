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
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 2 Examples and Literal Disproofs for Neighborhood-Domination Bounds

Concrete counterexamples to the literal `2γ` bounds of `lem:neighborhood-dom1`
(`main.tex:369-371`) and `lem:neighborhood-dom2` (`main.tex:428-432`), together with the
$2$-degenerate example family $G(\gamma, m)$ (`main.tex:453-477`).

## Main definitions

- `cactus15`: a 15-vertex connected cactus graph satisfying the Phase-1 standing assumption
  (`main.tex:405`) while refuting the literal `2γ` bound of `lem:neighborhood-dom2`.
- `DegenVert`, `degenerateExampleGraph`: the $2$-degenerate graph family $G(\gamma, m)$
  (`main.tex:453-477`).

## Main results

- `not_neighborhood_dom1_literal`: counterexample to literal `lem:neighborhood-dom1` on $P_9$.
- `not_neighborhood_dom2_literal`: counterexample to literal `lem:neighborhood-dom2` on `cactus15`
  under all standing hypotheses (connected + Phase-1 assumption).
- `degenerateExampleGraph_dominationNumber`, `degenerateExampleGraph_bad_w`,
  `degenerateExampleGraph_gamma_lt_two_grad_one`, `degenerateExampleGraph_isDegenerate_two`:
  properties of $G(\gamma, m)$.
-/

public section

namespace Papers.arxiv_2012_02701

open SimpleGraph

section LiteralDisproofs

/-- Counterexample to the literal statement of `lem:neighborhood-dom1` (`main.tex:369-371`):
on the connected path graph $P_9$, we have $\gamma(P_9) = 3$, $\nabla_1(P_9) = 8/9$, and all $7$
internal vertices fail to have their open neighborhood covered by at most $2\nabla_1(P_9)$
vertices different from themselves, violating $|D_1| \le 2\gamma(P_9) = 6$. -/
theorem not_neighborhood_dom1_literal :
    ∃ (G : SimpleGraph (Fin 9)), G.Connected ∧
      2 * dominationNumber G < (badDomAllSet G (2 * grad G 1)).ncard := by
  classical
  let G : SimpleGraph (Fin 9) := pathGraph 9
  refine ⟨G, SimpleGraph.connected_pathGraph.mpr (by omega), ?_⟩
  -- Step 1: `dominationNumber G ≤ 3` via `D = {1, 4, 7}`.
  have hdom3 : dominationNumber G ≤ 3 := by
    let D : Set (Fin 9) := {1, 4, 7}
    have hD : G.IsDominatingSet D := by
      rw [SimpleGraph.isDominatingSet_iff]
      intro v
      fin_cases v
      · exact Or.inr ⟨1, by simp [D], by simp [G, pathGraph_adj]⟩
      · exact Or.inl (by simp [D])
      · exact Or.inr ⟨1, by simp [D], by simp [G, pathGraph_adj]⟩
      · exact Or.inr ⟨4, by simp [D], by simp [G, pathGraph_adj]⟩
      · exact Or.inl (by simp [D])
      · exact Or.inr ⟨4, by simp [D], by simp [G, pathGraph_adj]⟩
      · exact Or.inr ⟨7, by simp [D], by simp [G, pathGraph_adj]⟩
      · exact Or.inl (by simp [D])
      · exact Or.inr ⟨7, by simp [D], by simp [G, pathGraph_adj]⟩
    have hcard : D.ncard ≤ 3 := by
      have h1 : D = ({1, 4, 7} : Finset (Fin 9)) := by ext x; simp [D]
      rw [h1, Set.ncard_coe_finset]
      decide
    exact (dominationNumber_le_ncard hD).trans hcard
  -- Step 2: `grad G 1 ≤ 8 / 9` because `pathGraph 9` is acyclic.
  have hgrad : grad G 1 ≤ 8 / 9 := by
    rw [grad_le_iff (by norm_num)]
    intro n H hn0 hmin
    have hacyc : G.IsAcyclic := SimpleGraph.isAcyclic_pathGraph 9
    have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
    have h1 := IsMinor.edgeSet_ncard_le_card_sub_one_of_isAcyclic hmin.isMinor hacyc
    have h2 : n ≤ 9 := by simpa [Nat.card_fin] using hmin.card_le
    rw [Nat.card_fin] at h1
    have h3 : (H.edgeSet.ncard : ℝ) ≤ (n : ℝ) - 1 := by
      have : H.edgeSet.ncard + 1 ≤ n := h1
      have : (H.edgeSet.ncard : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hn_le : (n : ℝ) ≤ 9 := by exact_mod_cast h2
    linarith
  -- Step 3: All 7 internal vertices `{1, 2, 3, 4, 5, 6, 7}` lie in `badDomAllSet G (2 * grad G 1)`.
  let I : Finset (Fin 9) := {1, 2, 3, 4, 5, 6, 7}
  have hIsub : (I : Set (Fin 9)) ⊆ badDomAllSet G (2 * grad G 1) := by
    intro v hv
    rw [mem_badDomAllSet_iff]
    rintro ⟨Z, _, hvZ, hZcard, hZcov⟩
    have hZle1 : Z.ncard ≤ 1 := by
      have hlt : (Z.ncard : ℝ) < (2 : ℕ) := by push_cast; linarith
      have hlt' : Z.ncard < 2 := by exact_mod_cast hlt
      omega
    -- Every internal vertex `v` has neighbors `v - 1` and `v + 1` at distance 2 with unique
    -- common closed-neighborhood center `v`.
    have hv_bounds : 1 ≤ v.1 ∧ v.1 ≤ 7 := by
      rw [Finset.mem_coe] at hv
      fin_cases v <;> simp [I] at hv ⊢
    let uL : Fin 9 := ⟨v.1 - 1, by omega⟩
    let uR : Fin 9 := ⟨v.1 + 1, by omega⟩
    have huL : uL ∈ G.neighborSet v := by
      simp only [mem_neighborSet, G, pathGraph_adj, uL]
      right
      omega
    have huR : uR ∈ G.neighborSet v := by
      simp only [mem_neighborSet, G, pathGraph_adj, uR]
      left
      trivial
    have hZne : Z.Nonempty := by
      rcases isCover_iff.mp hZcov uL huL with h | ⟨z, hz, _⟩
      · exact ⟨uL, h⟩
      · exact ⟨z, hz⟩
    obtain ⟨z, hzZ⟩ := hZne
    have hZeq : Z = {z} := by
      have hcard1 : Z.ncard = 1 := le_antisymm hZle1 ((Set.ncard_pos (Set.toFinite Z)).mpr ⟨z, hzZ⟩)
      obtain ⟨z', hz'⟩ := Set.ncard_eq_one.mp hcard1
      have : z = z' := Set.mem_singleton_iff.mp (hz' ▸ hzZ)
      rw [hz', this]
    have hcovL := isCover_iff.mp hZcov uL huL
    have hcovR := isCover_iff.mp hZcov uR huR
    rw [hZeq] at hcovL hcovR hvZ
    have hzv : z ≠ v := fun h ↦ hvZ (Set.mem_singleton_iff.mpr h.symm)
    have hL : z.1 = v.1 - 1 ∨ z.1 + 1 = v.1 - 1 ∨ v.1 - 1 + 1 = z.1 := by
      rcases hcovL with h1 | ⟨w, hw, hadj⟩
      · rw [Set.mem_singleton_iff] at h1
        exact Or.inl (congrArg Fin.val h1.symm)
      · rw [Set.mem_singleton_iff] at hw; subst hw
        simp only [G, pathGraph_adj, uL] at hadj
        exact Or.inr hadj
    have hR : z.1 = v.1 + 1 ∨ z.1 + 1 = v.1 + 1 ∨ v.1 + 1 + 1 = z.1 := by
      rcases hcovR with h1 | ⟨w, hw, hadj⟩
      · rw [Set.mem_singleton_iff] at h1
        exact Or.inl (congrArg Fin.val h1.symm)
      · rw [Set.mem_singleton_iff] at hw; subst hw
        simp only [G, pathGraph_adj, uR] at hadj
        exact Or.inr hadj
    have : z.1 = v.1 := by omega
    exact hzv (Fin.ext this)
  have hcard_ge : 7 ≤ (badDomAllSet G (2 * grad G 1)).ncard := by
    have h1 := Set.ncard_le_ncard hIsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at h1
    have hIcard : I.card = 7 := by decide
    omega
  omega

/-- Auxiliary adjacency predicate for the 15-vertex connected cactus graph `cactus15`:
- Dominating set `D = {0, 1, 2, 3, 4}` (`d₀ = 0, d₁ = 1, d₂ = 2, e₀ = 3, e₁ = 4`)
- Triangle 0: `{5, 6, 7}` with bridges `(5, 0), (6, 1), (7, 3)`
- Triangle 1: `{8, 9, 10}` with bridges `(8, 1), (9, 2), (10, 4)`
- Leaves: `(0, 11), (2, 12), (3, 13), (4, 14)`. -/
def cactus15Edges : Finset (Fin 15 × Fin 15) :=
  {(5, 6), (6, 7), (5, 7), (5, 0), (6, 1), (7, 3),
   (8, 9), (9, 10), (8, 10), (8, 1), (9, 2), (10, 4),
   (0, 11), (2, 12), (3, 13), (4, 14)}

/-- The 15-vertex connected cactus graph witnessing that `lem:neighborhood-dom2`
(`main.tex:428-432`) fails literally even under the Phase-1 standing assumption
(`main.tex:405`). -/
def cactus15 : SimpleGraph (Fin 15) :=
  SimpleGraph.fromRel fun a b ↦ (a, b) ∈ cactus15Edges

/-- Decidable adjacency for `cactus15`. -/
instance instDecidableRelCactus15Adj : DecidableRel cactus15.Adj := fun a b ↦
  inferInstanceAs (Decidable (a ≠ b ∧ ((a, b) ∈ cactus15Edges ∨ (b, a) ∈ cactus15Edges)))

/-- Spanning tree of `cactus15` obtained by deleting the triangle edges `(5, 6)` and `(8, 9)`. -/
private def cactus15TreeEdges : Finset (Fin 15 × Fin 15) :=
  {(6, 7), (5, 7), (5, 0), (6, 1), (7, 3),
   (9, 10), (8, 10), (8, 1), (9, 2), (10, 4),
   (0, 11), (2, 12), (3, 13), (4, 14)}

private def cactus15Tree : SimpleGraph (Fin 15) :=
  SimpleGraph.fromRel fun a b ↦ (a, b) ∈ cactus15TreeEdges

private instance instDecidableRelCactus15TreeAdj : DecidableRel cactus15Tree.Adj := fun a b ↦
  inferInstanceAs (Decidable (a ≠ b ∧ ((a, b) ∈ cactus15TreeEdges ∨ (b, a) ∈ cactus15TreeEdges)))

private lemma cactus15Tree_isAcyclic : cactus15Tree.IsAcyclic := by
  -- Use `isDegenerate_one_iff_isAcyclic` with an explicit 1-degeneracy ordering (leaves last).
  rw [← SimpleGraph.isDegenerate_one_iff_isAcyclic, SimpleGraph.isDegenerate_iff_exists_equiv_fin]
  -- Root at vertex 1; BFS order from 1: 1, 6, 8, 7, 10, 5, 3, 9, 4, 0, 13, 2, 14, 11, 12.
  let f : Fin 15 → Fin 15 := ![1, 6, 8, 7, 10, 5, 3, 9, 4, 0, 13, 2, 14, 11, 12]
  have hf_bij : Function.Bijective f := by
    have hinj : Function.Injective f := by decide
    exact Finite.injective_iff_bijective.mp hinj
  let ord : Fin 15 ≃ Fin 15 := Equiv.ofBijective f hf_bij
  refine ⟨15, ord, ?_⟩
  rw [SimpleGraph.isDegeneracyOrdering_iff_card_earlierNeighborFinset_le]
  have hcheck : ∀ i : Fin 15, (Finset.univ.filter fun j : Fin 15 ↦
      j < i ∧ cactus15Tree.Adj (f j) (f i)).card ≤ 1 := by decide
  intro i
  have heq : cactus15Tree.earlierNeighborFinset ord i =
      Finset.univ.filter fun j : Fin 15 ↦ j < i ∧ cactus15Tree.Adj (f j) (f i) := by
    ext j
    simp [SimpleGraph.mem_earlierNeighborFinset, ord]
  rw [heq]
  exact hcheck i

private lemma cactus15_connected : cactus15.Connected := by
  -- Every vertex is reachable from vertex `1` via an explicit walk of length ≤ 4.
  have hreach1 : ∀ v : Fin 15, cactus15.Reachable 1 v := by
    have hadj : ∀ a b : Fin 15, (a, b) ∈ cactus15Edges → cactus15.Adj a b := by
      intro a b hab
      have hne : a ≠ b := by
        revert a b hab
        decide
      exact ⟨hne, Or.inl hab⟩
    have r1 : cactus15.Reachable 1 1 := SimpleGraph.Reachable.refl 1
    have r6 : cactus15.Reachable 1 6 := (hadj 6 1 (by decide)).symm.reachable
    have r7 : cactus15.Reachable 1 7 := r6.trans (hadj 6 7 (by decide)).reachable
    have r5 : cactus15.Reachable 1 5 := r6.trans (hadj 5 6 (by decide)).symm.reachable
    have r0 : cactus15.Reachable 1 0 := r5.trans (hadj 5 0 (by decide)).reachable
    have r11 : cactus15.Reachable 1 11 := r0.trans (hadj 0 11 (by decide)).reachable
    have r3 : cactus15.Reachable 1 3 := r7.trans (hadj 7 3 (by decide)).reachable
    have r13 : cactus15.Reachable 1 13 := r3.trans (hadj 3 13 (by decide)).reachable
    have r8 : cactus15.Reachable 1 8 := (hadj 8 1 (by decide)).symm.reachable
    have r9 : cactus15.Reachable 1 9 := r8.trans (hadj 8 9 (by decide)).reachable
    have r10 : cactus15.Reachable 1 10 := r8.trans (hadj 8 10 (by decide)).reachable
    have r2 : cactus15.Reachable 1 2 := r9.trans (hadj 9 2 (by decide)).reachable
    have r12 : cactus15.Reachable 1 12 := r2.trans (hadj 2 12 (by decide)).reachable
    have r4 : cactus15.Reachable 1 4 := r10.trans (hadj 10 4 (by decide)).reachable
    have r14 : cactus15.Reachable 1 14 := r4.trans (hadj 4 14 (by decide)).reachable
    intro v
    fin_cases v <;> assumption
  exact ⟨fun u v ↦ (hreach1 u).symm.trans (hreach1 v)⟩

private lemma cactus15_grad_one_le : grad cactus15 1 ≤ 6 / 5 := by
  classical
  rw [grad_le_iff (by norm_num)]
  intro n H hn0 hmin
  rw [isShallowMinor_iff] at hmin
  rcases hmin with ⟨B, hModel⟩
  have hB : SimpleGraph.IsMinorModel H cactus15 B := hModel.isMinorModel
  let U : Set (Fin 15) := ⋃ u : Fin n, B u
  have hcyc := minor_edge_add_supp_le hB
  -- Step A: `|(cactus15.induce U).edgeSet| ≤ |U| + 1` (since deleting `s(5,6)` and `s(8,9)` gives
  -- an acyclic subgraph of `cactus15Tree`).
  have hU_edge_le : (cactus15.induce U).edgeSet.ncard ≤ U.ncard + 1 := by
    let T := cactus15Tree.induce U
    have hTacyc : T.IsAcyclic := by
      intro v c hc
      exact cactus15Tree_isAcyclic
        (c.map (SimpleGraph.Embedding.induce (G := cactus15Tree) U).toHom)
        (hc.map (SimpleGraph.Embedding.induce (G := cactus15Tree) U).injective)
    obtain ⟨ord, hord⟩ := hTacyc.isDegenerate_one
    have : Fintype U := Fintype.ofFinite U
    have hTedge : T.edgeSet.ncard ≤ U.ncard - 1 := by
      have h1 := hord.card_edgeFinset_le_mul_sub_one
      rw [one_mul, ← Set.ncard_coe_finset, coe_edgeFinset] at h1
      simpa [Nat.card_coe_set_eq, Nat.card_eq_fintype_card] using h1
    have hUne : 1 ≤ U.ncard := by
      obtain ⟨v₀, hv₀⟩ := hB.nonempty ⟨0, hn0⟩
      exact (Set.ncard_pos (Set.toFinite U)).mpr ⟨v₀, Set.mem_iUnion.mpr ⟨⟨0, hn0⟩, hv₀⟩⟩
    -- Every edge of `cactus15.induce U` is either in `T.edgeSet` or maps to `s(5,6)` or `s(8,9)`.
    let extra : Set (Sym2 U) :=
      {e ∈ (cactus15.induce U).edgeSet |
        e.map Subtype.val = s((5 : Fin 15), 6) ∨ e.map Subtype.val = s((8 : Fin 15), 9)}
    have hsub : (cactus15.induce U).edgeSet ⊆ T.edgeSet ∪ extra := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : cactus15.Adj a.1 b.1 := he
        have hcases : cactus15Tree.Adj a.1 b.1 ∨
            s(a.1, b.1) = s((5 : Fin 15), 6) ∨ s(a.1, b.1) = s((8 : Fin 15), 9) := by
          have hall : ∀ x y : Fin 15, cactus15.Adj x y →
              cactus15Tree.Adj x y ∨
                s(x, y) = s((5 : Fin 15), 6) ∨ s(x, y) = s((8 : Fin 15), 9) := by decide
          exact hall a.1 b.1 hadj
        rcases hcases with hT | h56 | h89
        · exact Or.inl hT
        · exact Or.inr ⟨he, Or.inl (by simpa using h56)⟩
        · exact Or.inr ⟨he, Or.inr (by simpa using h89)⟩
    have hextra_le : extra.ncard ≤ 2 := by
      have hinj : Function.Injective (Sym2.map (Subtype.val : U → Fin 15)) :=
        Sym2.map.injective Subtype.val_injective
      rw [← Set.ncard_image_of_injective extra hinj]
      have himg_sub : Sym2.map (Subtype.val : U → Fin 15) '' extra ⊆
          ({s((5 : Fin 15), 6), s((8 : Fin 15), 9)} : Set (Sym2 (Fin 15))) := by
        rintro _ ⟨e, he, rfl⟩
        exact he.2
      exact (Set.ncard_le_ncard himg_sub (Set.toFinite _)).trans
        ((Set.ncard_insert_le (s((5 : Fin 15), 6)) {s((8 : Fin 15), 9)}).trans (by simp))
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    omega
  have hH_le_add_one : H.edgeSet.ncard ≤ n + 1 := by
    rw [Nat.card_fin] at hcyc
    change H.edgeSet.ncard + U.ncard ≤ (cactus15.induce U).edgeSet.ncard + n at hcyc
    omega
  -- Split on `n`: for `n ≥ 5`, `n + 1 ≤ (6/5) * n`; for `n ≤ 3`, `n*(n-1)/2 ≤ (6/5) * n`;
  -- for `n = 4`, vertex `1` is a cut-vertex separating Left `{0,3,5,6,7,11,13}` from Right
  -- `{2,4,8,9,10,12,14}`, forcing `|E(H)| ≤ 4 ≤ 24/5`.
  by_cases hn5 : 5 ≤ n
  · have h1 : (H.edgeSet.ncard : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hH_le_add_one
    have h2 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
    linarith
  · by_cases hn3 : n ≤ 3
    · have hcard : H.edgeSet.ncard = H.edgeFinset.card := by
        rw [← Set.ncard_coe_finset H.edgeFinset, coe_edgeFinset]
      have hsum : 2 * H.edgeFinset.card = ∑ v : Fin n, H.degree v :=
        (SimpleGraph.sum_degrees_eq_twice_card_edges H).symm
      have hdeg : ∑ v : Fin n, H.degree v ≤ ∑ _v : Fin n, (n - 1) :=
        Finset.sum_le_sum fun v _ ↦ by
          have := H.degree_lt_card_verts v
          rw [Fintype.card_fin] at this
          omega
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hdeg
      have hbound : 5 * H.edgeSet.ncard ≤ 6 * n := by
        rcases (show n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl <;> omega
      have hcast : (5 : ℝ) * (H.edgeSet.ncard : ℝ) ≤ 6 * (n : ℝ) := by exact_mod_cast hbound
      linarith
    · have hn4 : n = 4 := by omega
      subst hn4
      -- Prove `H.edgeSet.ncard ≤ 4`.
      suffices h4 : H.edgeSet.ncard ≤ 4 by
        have hcast : (H.edgeSet.ncard : ℝ) ≤ 4 := by exact_mod_cast h4
        linarith
      -- Left side `L = {0,3,5,6,7,11,13}`, Right side `R = {2,4,8,9,10,12,14}` separated by `1`.
      let Lset : Finset (Fin 15) := {0, 3, 5, 6, 7, 11, 13}
      let Rset : Finset (Fin 15) := {2, 4, 8, 9, 10, 12, 14}
      have hsep : ∀ x y : Fin 15, x ∈ Lset → y ∈ Rset → ¬ cactus15.Adj x y := by decide
      have hpart15 : ∀ x : Fin 15, x = 1 ∨ x ∈ Lset ∨ x ∈ Rset := by decide
      -- Any branch set not containing `1` lies entirely in `Lset` or entirely in `Rset`.
      have hside : ∀ u : Fin 4, (1 : Fin 15) ∉ B u →
          (B u ⊆ (Lset : Set (Fin 15))) ∨ (B u ⊆ (Rset : Set (Fin 15))) := by
        intro u h1u
        obtain ⟨x₀, hx₀⟩ := hB.nonempty u
        rcases hpart15 x₀ with rfl | hx₀L | hx₀R
        · exact absurd hx₀ h1u
        · left
          intro y hy
          have hreach := (hB.connected u) ⟨x₀, hx₀⟩ ⟨y, hy⟩
          obtain ⟨p⟩ := hreach
          have hstay : ∀ (a b : B u) (w : (cactus15.induce (B u)).Walk a b),
              a.1 ∈ Lset → b.1 ∈ Lset := by
            intro a b w
            induction w with
            | nil => exact id
            | @cons a b d hadj w ihw =>
              intro haL
              have hbL : b.1 ∈ Lset := by
                rcases hpart15 b.1 with hb1 | hbL | hbR
                · exact absurd (hb1 ▸ b.2) h1u
                · exact hbL
                · exact absurd hadj (hsep a.1 b.1 haL hbR)
              exact ihw hbL
          exact hstay ⟨x₀, hx₀⟩ ⟨y, hy⟩ p hx₀L
        · right
          intro y hy
          have hreach := (hB.connected u) ⟨x₀, hx₀⟩ ⟨y, hy⟩
          obtain ⟨p⟩ := hreach
          have hstay : ∀ (a b : B u) (w : (cactus15.induce (B u)).Walk a b),
              a.1 ∈ Rset → b.1 ∈ Rset := by
            intro a b w
            induction w with
            | nil => exact id
            | @cons a b d hadj w ihw =>
              intro haR
              have hbR : b.1 ∈ Rset := by
                rcases hpart15 b.1 with hb1 | hbL | hbR
                · exact absurd (hb1 ▸ b.2) h1u
                · exact absurd hadj.symm (hsep b.1 a.1 hbL haR)
                · exact hbR
              exact ihw hbR
          exact hstay ⟨x₀, hx₀⟩ ⟨y, hy⟩ p hx₀R
      -- Classify vertices of `Fin 4` by whether their branch set contains `1`, lies in `Lset`,
      -- or lies in `Rset`.
      let VL : Finset (Fin 4) := Finset.univ.filter fun u ↦ (1 : Fin 15) ∉ B u ∧ B u ⊆ Lset
      let VR : Finset (Fin 4) := Finset.univ.filter fun u ↦ (1 : Fin 15) ∉ B u ∧ B u ⊆ Rset
      have hdisj_LR : Disjoint VL VR := by
        rw [Finset.disjoint_left]
        intro u huL huR
        obtain ⟨x, hx⟩ := hB.nonempty u
        have hxL : x ∈ Lset := (Finset.mem_filter.mp huL).2.2 hx
        have hxR : x ∈ Rset := (Finset.mem_filter.mp huR).2.2 hx
        have hLR_disj : ∀ z : Fin 15, z ∈ Lset → z ∈ Rset → False := by decide
        exact hLR_disj x hxL hxR
      have hno_cross : ∀ u ∈ VL, ∀ v ∈ VR, ¬ H.Adj u v := by
        intro u hu v hv hadj
        obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hadj
        exact hsep x y ((Finset.mem_filter.mp hu).2.2 hx) ((Finset.mem_filter.mp hv).2.2 hy) hxy
      -- At most one `u : Fin 4` has `1 ∈ B u`.
      let V1 : Finset (Fin 4) := Finset.univ.filter fun u ↦ (1 : Fin 15) ∈ B u
      have hV1_le : V1.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro u hu v hv
        by_contra hne
        exact Set.disjoint_left.mp (hB.disjoint hne)
          (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
      have hcover : VL ∪ VR ∪ V1 = Finset.univ := by
        ext u
        simp only [Finset.mem_union, Finset.mem_univ, iff_true, VL, VR, V1, Finset.mem_filter,
          true_and]
        by_cases h1 : (1 : Fin 15) ∈ B u
        · exact Or.inr h1
        · rcases hside u h1 with hL | hR
          · exact Or.inl (Or.inl ⟨h1, hL⟩)
          · exact Or.inl (Or.inr ⟨h1, hR⟩)
      have hdisj_1 : Disjoint (VL ∪ VR) V1 := by
        rw [Finset.disjoint_left]
        intro u hu h1
        rcases Finset.mem_union.mp hu with hL | hR
        · exact (Finset.mem_filter.mp hL).2.1 (Finset.mem_filter.mp h1).2
        · exact (Finset.mem_filter.mp hR).2.1 (Finset.mem_filter.mp h1).2
      have hsum4 : VL.card + VR.card + V1.card = 4 := by
        have h := congrArg Finset.card hcover
        rw [Finset.card_union_of_disjoint hdisj_1, Finset.card_union_of_disjoint hdisj_LR,
          Finset.card_univ, Fintype.card_fin] at h
        exact h
      -- If `VL.Nonempty ∧ VR.Nonempty`, then `H` misses at least `|VL| * |VR| ≥ 2` edges out of
      -- `C(4, 2) = 6`, hence `|E(H)| ≤ 4`!
      by_cases hboth : VL.Nonempty ∧ VR.Nonempty
      · have hmissing : 2 ≤ VL.card * VR.card := by
          have hLpos : 1 ≤ VL.card := Finset.card_pos.mpr hboth.1
          have hRpos : 1 ≤ VR.card := Finset.card_pos.mpr hboth.2
          have hcases : (VL.card = 1 ∧ 2 ≤ VR.card) ∨ (2 ≤ VL.card ∧ 1 ≤ VR.card) := by omega
          rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
        -- Total pairs on `Fin 4` is 6; edges of `H` are disjoint from the `VL × VR` pairs.
        let crossPairs : Finset (Sym2 (Fin 4)) := (VL ×ˢ VR).image fun p ↦ s(p.1, p.2)
        have hcross_card : crossPairs.card = VL.card * VR.card := by
          rw [Finset.card_image_of_injOn, Finset.card_product]
          intro p hp q hq heq
          simp only [Finset.mem_coe, Finset.mem_product] at hp hq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact Prod.ext h1 h2
          · exact absurd (h1 ▸ hp.1) (Finset.disjoint_right.mp hdisj_LR hq.2)
        have hcross_disj : Disjoint H.edgeFinset crossPairs := by
          rw [Finset.disjoint_left]
          intro e he hc
          rcases Finset.mem_image.mp hc with ⟨⟨u, v⟩, huv, rfl⟩
          rw [Finset.mem_product] at huv
          rw [SimpleGraph.mem_edgeFinset] at he
          exact hno_cross u huv.1 v huv.2 he
        have hall_sub : H.edgeFinset ∪ crossPairs ⊆ (⊤ : SimpleGraph (Fin 4)).edgeFinset := by
          refine Finset.union_subset (fun e he ↦ ?_) (fun e he ↦ ?_)
          · induction e using Sym2.ind with
            | _ a b =>
              rw [SimpleGraph.mem_edgeFinset] at he ⊢
              exact SimpleGraph.Adj.ne (G := H) he
          · rcases Finset.mem_image.mp he with ⟨⟨u, v⟩, huv, rfl⟩
            rw [Finset.mem_product] at huv
            rw [SimpleGraph.mem_edgeFinset]
            exact fun h ↦ Finset.disjoint_left.mp hdisj_LR huv.1 (h ▸ huv.2)
        have htop_card : (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6 := by decide
        have hle6 := Finset.card_le_card hall_sub
        rw [Finset.card_union_of_disjoint hcross_disj, hcross_card, htop_card] at hle6
        have hH_eq : H.edgeSet.ncard = H.edgeFinset.card := by
          rw [← Set.ncard_coe_finset H.edgeFinset, coe_edgeFinset]
        omega
      · -- Otherwise either `VR = ∅` or `VL = ∅`: every edge of `H` lies on one side of cut `1`,
        -- which has at most one cycle edge (`s(5, 6)` or `s(8, 9)`), giving `|E(H)| ≤ 4`.
        have hone_side : (∀ u : Fin 4, u ∈ V1 ∨ u ∈ VL) ∨ (∀ u : Fin 4, u ∈ V1 ∨ u ∈ VR) := by
          rw [not_and_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty]
            at hboth
          rcases hboth with hL0 | hR0
          · right
            intro u
            have hu : u ∈ VL ∪ VR ∪ V1 := by rw [hcover]; exact Finset.mem_univ u
            rw [hL0, Finset.empty_union, Finset.mem_union] at hu
            exact hu.symm
          · left
            intro u
            have hu : u ∈ VL ∪ VR ∪ V1 := by rw [hcover]; exact Finset.mem_univ u
            rw [hR0, Finset.union_empty, Finset.mem_union] at hu
            exact hu.symm
        -- Construct a modified minor model `B'` inside `Lset ∪ {1}` (or `Rset ∪ {1}`) by
        -- intersecting `B u` with `Lset ∪ {1}` (still connected because `1` is the cut-vertex!).
        -- Since `cactus15.induce (Lset ∪ {1})` has one cycle edge `s(5, 6)`,
        -- `minor_edge_add_supp_le` immediately yields `|E(H)| ≤ 4`!
        have hbound_of_one_cycle : ∀ (Side : Finset (Fin 15)) (eBad : Sym2 (Fin 15)),
            (∀ u : Fin 4, u ∈ V1 ∨ ((1 : Fin 15) ∉ B u ∧ B u ⊆ (Side : Set (Fin 15)))) →
            (∀ x y : Fin 15, x ∈ Side → y ∉ Side → y ≠ 1 → ¬ cactus15.Adj x y) →
            (∀ x y : Fin 15, x ∈ insert (1 : Fin 15) Side → y ∈ insert (1 : Fin 15) Side →
              cactus15.Adj x y → cactus15Tree.Adj x y ∨ s(x, y) = eBad) →
            H.edgeSet.ncard ≤ 4 := by
          intro Side eBad hall hcut hedge_side
          let S1 : Set (Fin 15) := (insert (1 : Fin 15) Side : Finset (Fin 15))
          let B' : Fin 4 → Set (Fin 15) := fun u ↦ B u ∩ S1
          have hB'model : SimpleGraph.IsMinorModel H cactus15 B' := by
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro u
              rcases hall u with hu1 | ⟨_, huS⟩
              · exact ⟨1, (Finset.mem_filter.mp hu1).2, Finset.mem_insert_self _ _⟩
              · obtain ⟨x, hx⟩ := hB.nonempty u
                exact ⟨x, hx, Finset.mem_insert_of_mem (huS hx)⟩
            · intro u
              rcases hall u with hu1 | ⟨_, huS⟩
              · -- `1 ∈ B' u`; every `x ∈ B' u` reaches `1` in `B u`, and the shortest path in `B u`
                -- stays inside `S1` because leaving `S1` requires passing through `1`!
                have h1B' : (1 : Fin 15) ∈ B' u :=
                  ⟨(Finset.mem_filter.mp hu1).2, Finset.mem_insert_self _ _⟩
                rw [SimpleGraph.connected_iff]
                refine ⟨fun x y ↦ ?_, ⟨⟨1, h1B'⟩⟩⟩
                have hto1 : ∀ z : B' u, (cactus15.induce (B' u)).Reachable z ⟨1, h1B'⟩ := by
                  intro z
                  obtain ⟨p⟩ := (hB.connected u) ⟨z.1, z.2.1⟩ ⟨1, h1B'.1⟩
                  let q := p.bypass
                  have hstay : ∀ (a b : B u) (w : (cactus15.induce (B u)).Walk a b),
                      b = ⟨1, h1B'.1⟩ → w.IsPath → (haS1 : a.1 ∈ S1) →
                      (cactus15.induce (B' u)).Reachable ⟨a.1, a.2, haS1⟩ ⟨1, h1B'⟩ := by
                    intro a b w
                    induction w with
                    | @nil a =>
                      intro hb _ haS1
                      have ha1 : a.1 = 1 := congrArg (Subtype.val : B u → Fin 15) hb
                      have heq : (⟨a.1, a.2, haS1⟩ : B' u) = ⟨1, h1B'⟩ := Subtype.ext ha1
                      rw [heq]
                    | @cons a b d hadj w ihw =>
                      intro hd hpath haS1
                      subst hd
                      have ha_ne1 : a.1 ≠ 1 := by
                        intro heq
                        have hnd := hpath.support_nodup
                        rw [Walk.support_cons, List.nodup_cons] at hnd
                        exact hnd.1 ((Subtype.ext heq : a = ⟨1, h1B'.1⟩) ▸ w.end_mem_support)
                      have haSide : a.1 ∈ Side := by
                        rcases Finset.mem_insert.mp haS1 with h | h
                        · exact absurd h ha_ne1
                        · exact h
                      have hbS1 : b.1 ∈ S1 := by
                        by_contra hbnot
                        have hbSide : b.1 ∉ Side := fun h ↦ hbnot (Finset.mem_insert_of_mem h)
                        have hbne1 : b.1 ≠ 1 := fun h ↦ hbnot (h ▸ Finset.mem_insert_self _ _)
                        exact hcut a.1 b.1 haSide hbSide hbne1 hadj
                      exact (SimpleGraph.Adj.reachable
                        (show (cactus15.induce (B' u)).Adj ⟨a.1, a.2, haS1⟩ ⟨b.1, b.2, hbS1⟩
                          from hadj)).trans (ihw rfl hpath.of_cons hbS1)
                  exact hstay ⟨z.1, z.2.1⟩ ⟨1, h1B'.1⟩ q rfl p.bypass_isPath z.2.2
                exact (hto1 x).trans (hto1 y).symm
              · -- `B u ⊆ Side`, so `B' u = B u`!
                have hEq : B' u = B u := Set.inter_eq_left.mpr fun x hx ↦
                  Finset.mem_insert_of_mem (huS hx)
                rw [hEq]
                exact hB.connected u
            · intro u v hne
              exact (hB.disjoint hne).mono Set.inter_subset_left Set.inter_subset_left
            · intro u v hadj
              obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hadj
              -- At least one of `u, v` is NOT in `V1`, hence lies in `Side`, so the adjacent
              -- vertex in the other branch set must lie in `S1 = insert 1 Side`!
              have hne : u ≠ v := hadj.ne
              rcases hall u with hu1 | ⟨_, huS⟩
              · rcases hall v with hv1 | ⟨_, hvS⟩
                · exact absurd (Set.disjoint_left.mp (hB.disjoint hne)
                    (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hv1).2) id
                · have hySide : y ∈ Side := hvS hy
                  have hxS1 : x ∈ S1 := by
                    by_contra hnot
                    exact hcut y x hySide (fun h ↦ hnot (Finset.mem_insert_of_mem h))
                      (fun h ↦ hnot (h ▸ Finset.mem_insert_self _ _)) hxy.symm
                  exact ⟨x, ⟨hx, hxS1⟩, y, ⟨hy, Finset.mem_insert_of_mem hySide⟩, hxy⟩
              · have hxSide : x ∈ Side := huS hx
                have hyS1 : y ∈ S1 := by
                  by_contra hnot
                  exact hcut x y hxSide (fun h ↦ hnot (Finset.mem_insert_of_mem h))
                    (fun h ↦ hnot (h ▸ Finset.mem_insert_self _ _)) hxy
                exact ⟨x, ⟨hx, Finset.mem_insert_of_mem hxSide⟩, y, ⟨hy, hyS1⟩, hxy⟩
          let U' : Set (Fin 15) := ⋃ u : Fin 4, B' u
          have hcyc' := minor_edge_add_supp_le hB'model
          have hU'sub : U' ⊆ S1 := Set.iUnion_subset fun _ ↦ Set.inter_subset_right
          let T' := cactus15Tree.induce U'
          have hT'acyc : T'.IsAcyclic := fun v c hc ↦
            cactus15Tree_isAcyclic
              (c.map (SimpleGraph.Embedding.induce (G := cactus15Tree) U').toHom)
              (hc.map (SimpleGraph.Embedding.induce (G := cactus15Tree) U').injective)
          obtain ⟨ord, hord⟩ := hT'acyc.isDegenerate_one
          have : Fintype U' := Fintype.ofFinite U'
          have hT'edge : T'.edgeSet.ncard ≤ U'.ncard - 1 := by
            have h1 := hord.card_edgeFinset_le_mul_sub_one
            rw [one_mul, ← Set.ncard_coe_finset, coe_edgeFinset] at h1
            simpa [Nat.card_coe_set_eq, Nat.card_eq_fintype_card] using h1
          have hU'ne : 1 ≤ U'.ncard := by
            obtain ⟨v₀, hv₀⟩ := hB'model.nonempty 0
            exact (Set.ncard_pos (Set.toFinite U')).mpr ⟨v₀, Set.mem_iUnion.mpr ⟨0, hv₀⟩⟩
          let extra1 : Set (Sym2 U') :=
            {e ∈ (cactus15.induce U').edgeSet | e.map Subtype.val = eBad}
          have hsub1 : (cactus15.induce U').edgeSet ⊆ T'.edgeSet ∪ extra1 := by
            intro e he
            induction e using Sym2.ind with
            | _ a b =>
              rcases hedge_side a.1 b.1 (hU'sub a.2) (hU'sub b.2) he with hT | hb
              · exact Or.inl hT
              · exact Or.inr ⟨he, by simpa using hb⟩
          have hextra1 : extra1.ncard ≤ 1 := by
            have hinj : Function.Injective (Sym2.map (Subtype.val : U' → Fin 15)) :=
              Sym2.map.injective Subtype.val_injective
            rw [← Set.ncard_image_of_injective extra1 hinj]
            have himg : Sym2.map (Subtype.val : U' → Fin 15) '' extra1 ⊆ {eBad} := by
              rintro _ ⟨e, he, rfl⟩
              exact he.2
            exact (Set.ncard_le_ncard himg (Set.toFinite _)).trans (by simp)
          have hU'edge : (cactus15.induce U').edgeSet.ncard ≤ U'.ncard := by
            have hle := (Set.ncard_le_ncard hsub1 (Set.toFinite _)).trans (Set.ncard_union_le _ _)
            omega
          rw [Nat.card_fin] at hcyc'
          change H.edgeSet.ncard + U'.ncard ≤ (cactus15.induce U').edgeSet.ncard + 4 at hcyc'
          omega
        rcases hone_side with hL | hR
        · exact hbound_of_one_cycle Lset s(5, 6)
            (fun u ↦ by
              rcases hL u with hu1 | huL
              · exact Or.inl hu1
              · exact Or.inr (Finset.mem_filter.mp huL).2)
            (by decide) (by decide)
        · exact hbound_of_one_cycle Rset s(8, 9)
            (fun u ↦ by
              rcases hR u with hu1 | huR
              · exact Or.inl hu1
              · exact Or.inr (Finset.mem_filter.mp huR).2)
            (by decide) (by decide)

/-- Counterexample to the literal statement of `lem:neighborhood-dom2` (`main.tex:428-432`)
**under all standing hypotheses** (connected graph, Phase-1 assumption `main.tex:405` holds at
every vertex, and `D` is a minimum dominating set): on `cactus15`, we have $\gamma = 5$,
$\nabla_1 \le 6/5$, every vertex's open neighborhood is covered by at most $2 \le 2\nabla_1$
vertices different from itself, yet $11 > 10 = 2\gamma$ vertices fail to have their open
neighborhood covered by at most $2\nabla_1$ vertices from `D \ {v}`. -/
theorem not_neighborhood_dom2_literal :
    ∃ (G : SimpleGraph (Fin 15)) (D : Set (Fin 15)),
      G.Connected ∧
      badDomAllSet G (2 * grad G 1) = ∅ ∧
      G.IsDominatingSet D ∧
      D.ncard = dominationNumber G ∧
      2 * dominationNumber G < (badDomFromSet G D (2 * grad G 1)).ncard := by
  classical
  let D : Finset (Fin 15) := {0, 1, 2, 3, 4}
  have hgrad_le : grad cactus15 1 ≤ 6 / 5 := cactus15_grad_one_le
  -- `grad cactus15 1 ≥ 1` because triangle `{5, 6, 7}` is a `0`-shallow minor with `3/3 = 1`!
  have hgrad_ge : (1 : ℝ) ≤ grad cactus15 1 := by
    let f : Fin 3 → Fin 15 := ![5, 6, 7]
    have hf : Function.Injective f := by decide
    have hadj : ∀ ⦃a b : Fin 3⦄, (⊤ : SimpleGraph (Fin 3)).Adj a b → cactus15.Adj (f a) (f b) := by
      decide
    have hmin : IsShallowMinor 1 (⊤ : SimpleGraph (Fin 3)) cactus15 :=
      (IsShallowMinor.of_injective_of_adj hf hadj).mono (Nat.zero_le 1)
    have h1 := edgeSet_ncard_div_le_grad hmin
    have hedge : (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 := by
      rw [← coe_edgeFinset, Set.ncard_coe_finset]
      decide
    rw [hedge, Nat.card_fin] at h1
    norm_num at h1 ⊢
    exact h1
  -- Phase-1 standing hypothesis: every vertex `v`'s open neighborhood is covered by ≤ 2 vertices
  -- different from `v` (and `2 ≤ 2 * grad cactus15 1`).
  have hphase1 : badDomAllSet cactus15 (2 * grad cactus15 1) = ∅ := by
    ext v
    simp only [Set.mem_empty_iff_false, iff_false, mem_badDomAllSet_iff, not_not]
    have hcov2 : ∃ a b : Fin 15, a ≠ v ∧ b ≠ v ∧
        ∀ w : Fin 15, cactus15.Adj v w →
          w = a ∨ cactus15.Adj a w ∨ w = b ∨ cactus15.Adj b w := by
      revert v; decide
    obtain ⟨a, b, hav, hbv, hcov⟩ := hcov2
    refine ⟨({a, b} : Finset (Fin 15)), Set.toFinite _, ?_, ?_, ?_⟩
    · simp [hav.symm, hbv.symm]
    · rw [Set.ncard_coe_finset]
      have hcard : ({a, b} : Finset (Fin 15)).card ≤ 2 := Finset.card_le_two
      have hcast : (({a, b} : Finset (Fin 15)).card : ℝ) ≤ 2 := by exact_mod_cast hcard
      linarith
    · rw [isCover_iff]
      intro w hw
      rcases hcov w hw with rfl | ha | rfl | hb
      · exact Or.inl (by simp)
      · exact Or.inr ⟨a, by simp, ha⟩
      · exact Or.inl (by simp)
      · exact Or.inr ⟨b, by simp, hb⟩
  -- `D = {0, 1, 2, 3, 4}` is a dominating set of size 5.
  have hDdom : cactus15.IsDominatingSet (D : Set (Fin 15)) := by
    rw [SimpleGraph.isDominatingSet_iff]
    have hchk : ∀ v : Fin 15, v ∈ D ∨ ∃ s ∈ D, cactus15.Adj v s := by decide
    intro v
    simpa [Finset.mem_coe] using hchk v
  -- Lower bound `5 ≤ dominationNumber cactus15`: the 5 closed neighborhoods
  -- `N[11]={0,11}`, `N[12]={2,12}`, `N[13]={3,13}`, `N[14]={4,14}`, and `{1,6,8}`?
  -- Wait: any dominating set hits `N[11]`, `N[12]`, `N[13]`, `N[14]` (4 pairwise disjoint pairs!),
  -- AND if its size were 4, it would be a subset of `{0,11,2,12,3,13,4,14}`, NONE of which
  -- dominates vertex `1` (`N[1] = {1, 6, 8}`)!
  have hgamma5 : dominationNumber cactus15 = 5 := by
    apply le_antisymm
    · have h1 := dominationNumber_le_ncard hDdom
      rw [Set.ncard_coe_finset] at h1
      have hD5 : D.card = 5 := by decide
      omega
    · obtain ⟨D', hD'dom, hD'card⟩ := exists_min_isDominatingSet cactus15
      rw [← hD'card]
      -- The 5 pairwise disjoint closed neighborhoods `N[11], N[12], N[13], N[14], N[1]`:
      let P : Fin 5 → Finset (Fin 15) := ![{0, 11}, {2, 12}, {3, 13}, {4, 14}, {1, 6, 8}]
      let reps : Fin 5 → Fin 15 := ![11, 12, 13, 14, 1]
      have hP_eq : ∀ i : Fin 5, ∀ x : Fin 15,
          (x = reps i ∨ cactus15.Adj (reps i) x) → x ∈ P i := by decide
      have hP_disj : Pairwise fun i j : Fin 5 ↦ Disjoint (P i) (P j) := by
        intro i j hne
        revert i j hne
        decide
      have hhit : ∀ i : Fin 5, ∃ d ∈ D', d ∈ P i := by
        intro i
        rcases (SimpleGraph.isDominatingSet_iff.mp hD'dom) (reps i) with h | ⟨d, hd, hadj⟩
        · exact ⟨reps i, h, hP_eq i (reps i) (Or.inl rfl)⟩
        · exact ⟨d, hd, hP_eq i d (Or.inr hadj)⟩
      choose f hfD hfP using hhit
      have hfinj : Function.Injective f := by
        intro i j hij
        by_contra hne
        exact Finset.disjoint_left.mp (hP_disj hne) (hfP i) (hij ▸ hfP j)
      have hsub : Set.range f ⊆ D' := by
        rintro _ ⟨i, rfl⟩
        exact hfD i
      have hle := Set.ncard_le_ncard hsub (Set.toFinite D')
      rw [Set.ncard_range_of_injective hfinj, Nat.card_fin] at hle
      exact hle
  -- All 11 vertices `{0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10}` fail to have `N(v)` covered by ≤ 2
  -- vertices of `D \ {v}` (and `2 * grad cactus15 1 ≤ 12/5 < 3`).
  let Bad : Finset (Fin 15) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10}
  have hBad_sub : (Bad : Set (Fin 15)) ⊆ badDomFromSet cactus15 (D : Set (Fin 15))
      (2 * grad cactus15 1) := by
    intro v hv
    rw [mem_badDomFromSet_iff]
    rintro ⟨Z, _, hZD, hvZ, hZcard, hZcov⟩
    have hZle2 : Z.ncard ≤ 2 := by
      have hlt : (Z.ncard : ℝ) < (3 : ℕ) := by push_cast; linarith
      have hlt' : Z.ncard < 3 := by exact_mod_cast hlt
      omega
    let Zf : Finset (Fin 15) := Z.toFinset
    have hZf_card : Zf.card ≤ 2 := by
      rw [← Set.ncard_eq_toFinset_card']
      exact hZle2
    have hZf_sub : Zf ⊆ D.erase v := by
      intro z hz
      rw [Set.mem_toFinset] at hz
      refine Finset.mem_erase.mpr ⟨fun h ↦ hvZ (h ▸ hz), hZD hz⟩
    have hZf_cov : ∀ w : Fin 15, cactus15.Adj v w →
        w ∈ Zf ∨ ∃ z ∈ Zf, cactus15.Adj z w := by
      intro w hw
      rcases isCover_iff.mp hZcov w hw with h | ⟨z, hz, hadj⟩
      · exact Or.inl (Set.mem_toFinset.mpr h)
      · exact Or.inr ⟨z, Set.mem_toFinset.mpr hz, hadj⟩
    -- Every `Zf ⊆ D.erase v` of card ≤ 2 is contained in `{a, b}` for some `a, b ∈ D \ {v}`.
    have hsub_pair : ∃ a ∈ D, ∃ b ∈ D, a ≠ v ∧ b ≠ v ∧ Zf ⊆ {a, b} := by
      have hcard_cases : Zf.card = 0 ∨ Zf.card = 1 ∨ Zf.card = 2 := by omega
      rcases hcard_cases with h0 | h1 | h2
      · have hemp : Zf = ∅ := Finset.card_eq_zero.mp h0
        have hne : (D.erase v).Nonempty := by
          have hcard_D : D.card = 5 := by decide
          have hcard_er : 4 ≤ (D.erase v).card := by
            have := Finset.card_erase_le (a := v) (s := D)
            by_cases hvD : v ∈ D
            · rw [Finset.card_erase_of_mem hvD]; omega
            · rw [Finset.erase_eq_of_notMem hvD]; omega
          exact Finset.card_pos.mp (by omega)
        obtain ⟨a, ha⟩ := hne
        exact ⟨a, (Finset.mem_erase.mp ha).2, a, (Finset.mem_erase.mp ha).2,
          (Finset.mem_erase.mp ha).1, (Finset.mem_erase.mp ha).1, by simp [hemp]⟩
      · obtain ⟨a, haEq⟩ := Finset.card_eq_one.mp h1
        have ha := hZf_sub (haEq ▸ Finset.mem_singleton_self a)
        exact ⟨a, (Finset.mem_erase.mp ha).2, a, (Finset.mem_erase.mp ha).2,
          (Finset.mem_erase.mp ha).1, (Finset.mem_erase.mp ha).1, by rw [haEq]; simp⟩
      · obtain ⟨a, b, _, habEq⟩ := Finset.card_eq_two.mp h2
        have ha : a ∈ D.erase v := hZf_sub (by rw [habEq]; simp)
        have hb : b ∈ D.erase v := hZf_sub (by rw [habEq]; simp)
        exact ⟨a, (Finset.mem_erase.mp ha).2, b, (Finset.mem_erase.mp hb).2,
          (Finset.mem_erase.mp ha).1, (Finset.mem_erase.mp hb).1, by rw [habEq]⟩
    obtain ⟨a, haD, b, hbD, hav, hbv, hpair⟩ := hsub_pair
    -- Finite check: no `v ∈ Bad` has `a, b ∈ D \ {v}` covering `N(v)`.
    have hno : ∀ v ∈ Bad, ∀ a ∈ D, ∀ b ∈ D, a ≠ v → b ≠ v →
        ∃ w : Fin 15, cactus15.Adj v w ∧
          w ≠ a ∧ ¬ cactus15.Adj a w ∧ w ≠ b ∧ ¬ cactus15.Adj b w := by decide
    obtain ⟨w, hvw, hwa, hna, hwb, hnb⟩ := hno v hv a haD b hbD hav hbv
    rcases hZf_cov w hvw with hwZ | ⟨z, hzZ, hzw⟩
    · have hwab := hpair hwZ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwab
      rcases hwab with rfl | rfl
      · exact hwa rfl
      · exact hwb rfl
    · have hzab := hpair hzZ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzab
      rcases hzab with rfl | rfl
      · exact hna hzw
      · exact hnb hzw
  have hBad_card :
      11 ≤ (badDomFromSet cactus15 (D : Set (Fin 15)) (2 * grad cactus15 1)).ncard := by
    have h1 := Set.ncard_le_ncard hBad_sub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at h1
    have hB11 : Bad.card = 11 := by decide
    omega
  refine ⟨cactus15, (D : Set (Fin 15)), cactus15_connected, hphase1, hDdom, ?_, ?_⟩
  · rw [Set.ncard_coe_finset, hgamma5]
    decide
  · omega

end LiteralDisproofs

/-! ### Example $G(\gamma, m)$: $2$-degenerate graphs with unbounded neighborhood cover
(`main.tex:453-477`) -/

section DegenerateExample

/-- Vertex type of the $2$-degenerate graph $G(\gamma, m)$ (`main.tex:453-477`):
- `Sum.inl i` represents $v_i$ (`i : Fin γ`),
- `Sum.inr (Sum.inl j)` represents $w^j$ (`j : Fin m`),
- `Sum.inr (Sum.inr (i, j))` represents $s_i^j$ (`i : Fin γ, j : Fin m`). -/
abbrev DegenVert (γ m : ℕ) : Type :=
  Fin γ ⊕ (Fin m ⊕ (Fin γ × Fin m))

/-- The $2$-degenerate graph $G(\gamma, m)$ (`main.tex:453-477`, for `γ ≥ 1`):
edges $\{v_0, w^j\}$, $\{w^j, s_i^j\}$, and $\{v_i, s_i^j\}$ (`i : Fin γ`, `j : Fin m`). -/
def degenerateExampleGraph (γ m : ℕ) (hγ : 0 < γ) : SimpleGraph (DegenVert γ m) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inr (Sum.inl _) => i = ⟨0, hγ⟩
    | Sum.inr (Sum.inl _), Sum.inl i => i = ⟨0, hγ⟩
    | Sum.inr (Sum.inl j), Sum.inr (Sum.inr (_, j')) => j = j'
    | Sum.inr (Sum.inr (_, j')), Sum.inr (Sum.inl j) => j = j'
    | Sum.inl i, Sum.inr (Sum.inr (i', _)) => i = i'
    | Sum.inr (Sum.inr (i', _)), Sum.inl i => i = i'
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with i | j | ⟨i, j⟩ <;> rcases v with i' | j' | ⟨i', j'⟩ <;> exact h⟩
  loopless := ⟨fun u h ↦ by
    rcases u with i | j | ⟨i, j⟩ <;> exact h⟩

/-- For $m > \gamma \ge 1$, the domination number of $G(\gamma, m)$ is exactly $\gamma$
(`main.tex:460-462`). -/
theorem degenerateExampleGraph_dominationNumber {γ m : ℕ} (hγ : 0 < γ) (hm : γ < m) :
    dominationNumber (degenerateExampleGraph γ m hγ) = γ := by
  classical
  let G := degenerateExampleGraph γ m hγ
  apply le_antisymm
  · -- Upper bound: `D = {v_i | i : Fin γ}` dominates `G` and has size `γ`.
    let D : Set (DegenVert γ m) := Set.range Sum.inl
    have hD : G.IsDominatingSet D := by
      rw [SimpleGraph.isDominatingSet_iff]
      rintro (i | j | ⟨i, j⟩)
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨Sum.inl ⟨0, hγ⟩, ⟨⟨0, hγ⟩, rfl⟩, rfl⟩
      · exact Or.inr ⟨Sum.inl i, ⟨i, rfl⟩, rfl⟩
    have hle := dominationNumber_le_ncard hD
    rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin] at hle
    exact hle
  · -- Lower bound: any dominating set `D` with `|D| < γ` must miss some `v_i`, so for every
    -- `j : Fin m` it must pick `w^j` or `s_i^j`, forcing `m ≤ |D|`, contradicting `γ < m`!
    obtain ⟨D, hD, hDcard⟩ := exists_min_isDominatingSet G
    rw [← hDcard]
    by_contra hlt
    push Not at hlt
    have hex_miss : ∃ i : Fin γ, Sum.inl i ∉ D := by
      by_contra hall
      push Not at hall
      have hsub : Set.range (Sum.inl : Fin γ → DegenVert γ m) ⊆ D := by
        rintro _ ⟨i, rfl⟩
        exact hall i
      have hge := Set.ncard_le_ncard hsub (Set.toFinite D)
      rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin] at hge
      omega
    obtain ⟨i₀, hi₀⟩ := hex_miss
    -- For each `j : Fin m`, the vertex `s_{i₀}^j` is only dominated by `{v_{i₀}, w^j, s_{i₀}^j}`.
    have hhit : ∀ j : Fin m, ∃ d ∈ D,
        d = Sum.inr (Sum.inl j) ∨ d = Sum.inr (Sum.inr (i₀, j)) := by
      intro j
      rcases (SimpleGraph.isDominatingSet_iff.mp hD) (Sum.inr (Sum.inr (i₀, j))) with
          h | ⟨d, hd, hadj⟩
      · exact ⟨_, h, Or.inr rfl⟩
      · rcases d with i' | j' | ⟨i', j'⟩
        · have heq : i' = i₀ := hadj
          exact absurd (heq ▸ hd) hi₀
        · have heq : j' = j := hadj
          exact ⟨_, hd, Or.inl (by rw [heq])⟩
        · exact hadj.elim
    choose f hfD hfspec using hhit
    have hfinj : Function.Injective f := by
      intro j₁ j₂ hij
      rcases hfspec j₁ with h1 | h1 <;> rcases hfspec j₂ with h2 | h2
      · rw [h1, h2] at hij
        exact Sum.inl_injective (Sum.inr_injective hij)
      · rw [h1, h2] at hij
        exact absurd (Sum.inr_injective hij) Sum.inl_ne_inr
      · rw [h1, h2] at hij
        exact absurd (Sum.inr_injective hij) Sum.inr_ne_inl
      · rw [h1, h2] at hij
        exact congrArg Prod.snd (Sum.inr_injective (Sum.inr_injective hij))
    have hsub : Set.range f ⊆ D := by
      rintro _ ⟨j, rfl⟩
      exact hfD j
    have hm_le := Set.ncard_le_ncard hsub (Set.toFinite D)
    rw [Set.ncard_range_of_injective hfinj, Nat.card_fin] at hm_le
    omega

/-- In $G(\gamma, m)$, for every $j \in \mathrm{Fin}\, m$, the open neighborhood $N(w^j)$ cannot be
covered by fewer than $\gamma$ vertices different from $w^j$ (`main.tex:461-463`). -/
theorem degenerateExampleGraph_bad_w {γ m : ℕ} (hγ : 0 < γ) (j : Fin m) :
    ∀ Z : Set (DegenVert γ m), Z.Finite → Sum.inr (Sum.inl j) ∉ Z →
      IsCover (degenerateExampleGraph γ m hγ) Z
        ((degenerateExampleGraph γ m hγ).neighborSet (Sum.inr (Sum.inl j))) →
      γ ≤ Z.ncard := by
  intro Z hZfin hwZ hZcov
  let G := degenerateExampleGraph γ m hγ
  have hhit : ∀ i : Fin γ, ∃ z ∈ Z, z = Sum.inl i ∨ z = Sum.inr (Sum.inr (i, j)) := by
    intro i
    have hmem : Sum.inr (Sum.inr (i, j)) ∈ G.neighborSet (Sum.inr (Sum.inl j)) := rfl
    rcases isCover_iff.mp hZcov _ hmem with h | ⟨z, hzZ, hadj⟩
    · exact ⟨_, h, Or.inr rfl⟩
    · rcases z with i' | j' | ⟨i', j'⟩
      · have heq : i' = i := hadj
        exact ⟨_, hzZ, Or.inl (by rw [heq])⟩
      · have heq : j' = j := hadj
        exact absurd (heq ▸ hzZ) hwZ
      · exact hadj.elim
  choose f hfZ hfspec using hhit
  have hfinj : Function.Injective f := by
    intro i₁ i₂ hij
    rcases hfspec i₁ with h1 | h1 <;> rcases hfspec i₂ with h2 | h2
    · rw [h1, h2] at hij
      exact Sum.inl_injective hij
    · rw [h1, h2] at hij
      exact absurd hij Sum.inl_ne_inr
    · rw [h1, h2] at hij
      exact absurd hij Sum.inr_ne_inl
    · rw [h1, h2] at hij
      exact congrArg Prod.fst (Sum.inr_injective (Sum.inr_injective hij))
  have hsub : Set.range f ⊆ Z := by
    rintro _ ⟨i, rfl⟩
    exact hfZ i
  have hle := Set.ncard_le_ncard hsub hZfin
  rw [Set.ncard_range_of_injective hfinj, Nat.card_fin] at hle
  exact hle

/-- For $m > \gamma \ge 1$, $\gamma < 2\nabla_1(G(\gamma, m))$ (`main.tex:463-464`), witnessed
directly by the $1$-shallow $K_{\gamma, m}$ minor obtained by contracting the star
$\{v_i\} \cup \{s_i^j : j\}$ around each $v_i$. -/
theorem degenerateExampleGraph_gamma_lt_two_grad_one {γ m : ℕ} (hγ : 0 < γ) (hm : γ < m) :
    (γ : ℝ) < 2 * grad (degenerateExampleGraph γ m hγ) 1 := by
  let G := degenerateExampleGraph γ m hγ
  let B : Fin γ ⊕ Fin m → Set (DegenVert γ m)
    | Sum.inl i => insert (Sum.inl i) (Set.range fun j : Fin m ↦ Sum.inr (Sum.inr (i, j)))
    | Sum.inr j => {Sum.inr (Sum.inl j)}
  have hModel : IsShallowMinorModel 1 (completeBipartiteGraph (Fin γ) (Fin m)) G B := by
    rw [isShallowMinorModel_one_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro (i | j)
      · refine ⟨Sum.inl i, Set.mem_insert _ _, fun x hx ↦ ?_⟩
        rcases hx with rfl | ⟨j, rfl⟩
        · exact mem_closedNeighborSet.mpr (Or.inl rfl)
        · exact mem_closedNeighborSet.mpr (Or.inr rfl)
      · refine ⟨Sum.inr (Sum.inl j), rfl, fun x hx ↦
          mem_closedNeighborSet.mpr (Or.inl (Set.mem_singleton_iff.mp hx))⟩
    · intro u v hne
      rw [Set.disjoint_left]
      rcases u with i₁ | j₁ <;> rcases v with i₂ | j₂
      · intro x hx1 hx2
        rcases hx1 with rfl | ⟨j, rfl⟩ <;> rcases hx2 with h | ⟨j', h⟩
        · exact hne (congrArg Sum.inl (Sum.inl_injective h))
        · exact Sum.inr_ne_inl h
        · exact Sum.inr_ne_inl h
        · exact hne
            (congrArg Sum.inl (congrArg Prod.fst (Sum.inr_injective (Sum.inr_injective h))).symm)
      · intro x hx1 hx2
        rw [Set.mem_singleton_iff] at hx2; subst hx2
        rcases hx1 with h | ⟨_, h⟩
        · exact Sum.inl_ne_inr h.symm
        · exact Sum.inr_ne_inl (Sum.inr_injective h)
      · intro x hx1 hx2
        rw [Set.mem_singleton_iff] at hx1; subst hx1
        rcases hx2 with h | ⟨_, h⟩
        · exact Sum.inl_ne_inr h.symm
        · exact Sum.inr_ne_inl (Sum.inr_injective h)
      · intro x hx1 hx2
        rw [Set.mem_singleton_iff] at hx1 hx2
        exact hne (congrArg Sum.inr (Sum.inl_injective (Sum.inr_injective (hx1.symm.trans hx2))))
    · intro u v huv
      rcases u with i | j <;> rcases v with i' | j'
      · simp [completeBipartiteGraph] at huv
      · exact ⟨Sum.inr (Sum.inr (i, j')), Set.mem_insert_of_mem _ ⟨j', rfl⟩,
          Sum.inr (Sum.inl j'), rfl, rfl⟩
      · exact ⟨Sum.inr (Sum.inl j), rfl,
          Sum.inr (Sum.inr (i', j)), Set.mem_insert_of_mem _ ⟨j, rfl⟩, rfl⟩
      · simp [completeBipartiteGraph] at huv
  have hle := edgeSet_ncard_le_grad_mul (isShallowMinor_iff.mpr ⟨B, hModel⟩)
  -- `|(K_{γ, m}).edgeSet| = γ * m` and `|V(K_{γ, m})| = γ + m`.
  have hedge_eq : (completeBipartiteGraph (Fin γ) (Fin m)).edgeSet.ncard = γ * m := by
    classical
    have hb := SimpleGraph.IsBipartiteWith.completeBipartiteGraph (Fin γ) (Fin m)
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
    have hsum := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges
      (G := completeBipartiteGraph (Fin γ) (Fin m))
      (s := (Finset.univ.image Sum.inl : Finset (Fin γ ⊕ Fin m)))
      (t := (Finset.univ.image Sum.inr : Finset (Fin γ ⊕ Fin m)))
      (by simpa [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hb)
    rw [← hsum]
    have hdeg : ∀ x ∈ (Finset.univ.image Sum.inl : Finset (Fin γ ⊕ Fin m)),
        (completeBipartiteGraph (Fin γ) (Fin m)).degree x = m := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hnf : (completeBipartiteGraph (Fin γ) (Fin m)).neighborFinset (Sum.inl a) =
          Finset.univ.image Sum.inr := by
        ext y
        rw [SimpleGraph.mem_neighborFinset]
        cases y <;> simp [completeBipartiteGraph]
      rw [hnf, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin]
    rw [Finset.sum_congr rfl hdeg, Finset.sum_const,
      Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin, smul_eq_mul]
  have hcard_sum : Nat.card (Fin γ ⊕ Fin m) = γ + m := by
    simp [Nat.card_eq_fintype_card]
  rw [hedge_eq, hcard_sum] at hle
  push_cast at hle
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast hγ
  have hlt : (γ : ℝ) < (m : ℝ) := by exact_mod_cast hm
  nlinarith

/-- $G(\gamma, m)$ is $2$-degenerate (`main.tex:466-467`). -/
theorem degenerateExampleGraph_isDegenerate_two {γ m : ℕ} (hγ : 0 < γ) :
    (degenerateExampleGraph γ m hγ).IsDegenerate 2 := by
  classical
  -- Order vertices as: first `v_i` (`Fin γ`), then `w^j` (`Fin m`), then `s_i^j` (`Fin γ × Fin m`).
  -- Earlier-neighbor counts: `v_i` has 0, `w^j` has 1 (`v_0`), `s_i^j` has 2 (`v_i` and `w^j`)!
  rw [SimpleGraph.isDegenerate_iff_exists_equiv_fin]
  let n := γ + m + γ * m
  let e1 : Fin (γ + m) ≃ Fin γ ⊕ Fin m := finSumFinEquiv.symm
  let e2 : Fin (γ * m) ≃ Fin γ × Fin m := finProdFinEquiv.symm
  let ord : Fin n ≃ DegenVert γ m :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr e1 e2 |>.trans (Equiv.sumAssoc _ _ _))
  have h_ord_inl : ∀ i : Fin γ, (ord.symm (Sum.inl i)).1 < γ := by
    intro i
    change ((finSumFinEquiv : Fin (γ + m) ⊕ Fin (γ * m) ≃ Fin n)
      (Sum.inl ((finSumFinEquiv : Fin γ ⊕ Fin m ≃ Fin (γ + m)) (Sum.inl i)))).1 < γ
    rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left]
    simp
  have h_ord_mid : ∀ j : Fin m,
      γ ≤ (ord.symm (Sum.inr (Sum.inl j))).1 ∧ (ord.symm (Sum.inr (Sum.inl j))).1 < γ + m := by
    intro j
    change γ ≤ ((finSumFinEquiv : Fin (γ + m) ⊕ Fin (γ * m) ≃ Fin n)
      (Sum.inl ((finSumFinEquiv : Fin γ ⊕ Fin m ≃ Fin (γ + m)) (Sum.inr j)))).1 ∧
      ((finSumFinEquiv : Fin (γ + m) ⊕ Fin (γ * m) ≃ Fin n)
        (Sum.inl ((finSumFinEquiv : Fin γ ⊕ Fin m ≃ Fin (γ + m)) (Sum.inr j)))).1 < γ + m
    rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    simp only [Fin.val_castAdd, Fin.val_natAdd]
    omega
  have h_ord_inr : ∀ p : Fin γ × Fin m, γ + m ≤ (ord.symm (Sum.inr (Sum.inr p))).1 := by
    intro p
    change γ + m ≤ ((finSumFinEquiv : Fin (γ + m) ⊕ Fin (γ * m) ≃ Fin n)
      (Sum.inr (finProdFinEquiv p))).1
    rw [finSumFinEquiv_apply_right]
    simp
  refine ⟨n, ord, ?_⟩
  rw [SimpleGraph.isDegeneracyOrdering_iff]
  intro idx
  let v := ord idx
  -- Show `{j < idx | Adj (ord j) v}` has cardinality ≤ 2 by exhibiting a subset of size ≤ 2.
  rcases hv : v with i | j | ⟨i, j⟩
  · -- `v = v_i`: every neighbor of `v_i` is `w^j` or `s_i^j`, which comes AFTER `v_i` in `ord`!
    have hemp : ({k : Fin n | k < idx ∧ (degenerateExampleGraph γ m hγ).Adj (ord k) (ord idx)} :
        Set (Fin n)) = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hklt hadj
      change (degenerateExampleGraph γ m hγ).Adj (ord k) v at hadj
      rw [hv] at hadj
      have hidx_lt : idx.1 < γ := by
        have hord_eq : ord.symm (Sum.inl i) = idx := by
          rw [← hv]; exact ord.symm_apply_apply idx
        rw [← hord_eq]
        exact h_ord_inl i
      rcases hk_eq : ord k with i' | j' | ⟨i', j'⟩
      · rw [hk_eq] at hadj; exact hadj.elim
      · have hk_ge : γ ≤ k.1 := by
          have : ord.symm (Sum.inr (Sum.inl j')) = k := by
            rw [← hk_eq]; exact ord.symm_apply_apply k
          rw [← this]
          exact (h_ord_mid j').1
        omega
      · have hk_ge : γ + m ≤ k.1 := by
          have : ord.symm (Sum.inr (Sum.inr (i', j'))) = k := by
            rw [← hk_eq]; exact ord.symm_apply_apply k
          rw [← this]
          exact h_ord_inr (i', j')
        omega
    rw [hemp, Set.ncard_empty]
    omega
  · -- `v = w^j`: earlier neighbors are only `v_0` (at most 1 ≤ 2)!
    have hsub : ({k : Fin n | k < idx ∧ (degenerateExampleGraph γ m hγ).Adj (ord k) (ord idx)} :
        Set (Fin n)) ⊆ {ord.symm (Sum.inl ⟨0, hγ⟩)} := by
      intro k ⟨hklt, hadj⟩
      change (degenerateExampleGraph γ m hγ).Adj (ord k) v at hadj
      rw [hv] at hadj
      have hidx_lt : idx.1 < γ + m := by
        have : ord.symm (Sum.inr (Sum.inl j)) = idx := by
          rw [← hv]; exact ord.symm_apply_apply idx
        rw [← this]
        exact (h_ord_mid j).2
      rcases hk_eq : ord k with i' | j' | ⟨i', j'⟩
      · rw [hk_eq] at hadj
        have hi0 : i' = ⟨0, hγ⟩ := hadj
        rw [Set.mem_singleton_iff, ← hi0, ← hk_eq, ord.symm_apply_apply]
      · rw [hk_eq] at hadj; exact hadj.elim
      · have hk_ge : γ + m ≤ k.1 := by
          have : ord.symm (Sum.inr (Sum.inr (i', j'))) = k := by
            rw [← hk_eq]; exact ord.symm_apply_apply k
          rw [← this]
          exact h_ord_inr (i', j')
        omega
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
  · -- `v = s_i^j`: its only neighbors in `G` are `v_i` and `w^j` (at most 2)!
    have hsub : ({k : Fin n | k < idx ∧ (degenerateExampleGraph γ m hγ).Adj (ord k) (ord idx)} :
        Set (Fin n)) ⊆ {ord.symm (Sum.inl i), ord.symm (Sum.inr (Sum.inl j))} := by
      intro k ⟨_, hadj⟩
      change (degenerateExampleGraph γ m hγ).Adj (ord k) v at hadj
      rw [hv] at hadj
      rcases hk_eq : ord k with i' | j' | ⟨i', j'⟩
      · rw [hk_eq] at hadj
        have hi : i' = i := hadj
        left
        rw [← hi, ← hk_eq, ord.symm_apply_apply]
      · rw [hk_eq] at hadj
        have hj : j' = j := hadj
        right
        rw [Set.mem_singleton_iff, ← hj, ← hk_eq, ord.symm_apply_apply]
      · rw [hk_eq] at hadj; exact hadj.elim
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_insert_le (ord.symm (Sum.inl i)) {ord.symm (Sum.inr (Sum.inl j))}).trans
        (by simp))

end DegenerateExample

end Papers.arxiv_2012_02701
