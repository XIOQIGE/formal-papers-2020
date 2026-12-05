module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aliaksei Semchankau, Dmitry Shabanov, Ilya
   Shkredov, "Number of $A+B\ne C$ solutions in abelian groups and application to counting
   independent sets in hypergraphs", arXiv:2012.13433, https://arxiv.org/abs/2012.13433.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Combinatorics.Hypergraph.EvenSpectralIndep
public import PaperLib.Combinatorics.Hypergraph.SpectralTensor
public import Papers.arxiv_2012_13433.FirstAsymptotic
public import Papers.arxiv_2012_13433.FirstAsymptoticBounds
public import Papers.arxiv_2012_13433.RefinedAsymptotic

import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Counting Independent Sets in Linear Hypergraphs and the Mod Hypergraph

Formalization of Section 1.1 of `arXiv:2012.13433`, connecting sum-avoiding subset triples in
$\mathbb{Z}/d\mathbb{Z}$ to independent sets in the $3$-uniform, $3$-partite, $d$-regular linear
hypergraph $H^{\mathrm{mod}}_d$:

1. **Independent-set counting and Conjecture 1** (`hypergraphIndepSetCount`,
   `CohenPerkinsSarantisTetaliConjecture`): number $i(H)$ of vertex subsets containing no complete
   hyperedge, and the Cohen–Perkins–Sarantis–Tetali upper-bound conjecture for $d$-regular
   $k$-uniform linear hypergraphs.
2. **The mod hypergraph $H^{\mathrm{mod}}_d$** (`modUniformHypergraph`, `modHypergraph`):
   tripartite $3$-uniform $d$-regular linear hypergraph on
   $\mathbb{Z}/d\mathbb{Z} \sqcup \mathbb{Z}/d\mathbb{Z} \sqcup \mathbb{Z}/d\mathbb{Z}$ with
   hyperedges $\{(x, 1), (y, 2), (x + y, 3)\}$, its exact bijection
   $i(H^{\mathrm{mod}}_d) = \#\{(A, B, C) \subseteq (\mathbb{Z}/d\mathbb{Z})^3 : A + B \ne C\}$
   (`hypergraphIndepSetCount_modHypergraph_eq`), and lower bound
   $i(H^{\mathrm{mod}}_d) \ge 3 \cdot 4^d - 3 \cdot 2^d + 1$.
3. **Asymptotic formulas for $i(H^{\mathrm{mod}}_d)$**
   (`exists_const_hypergraphIndepSetCount_modHypergraph_sub_le`,
   `exists_const_hypergraphIndepSetCount_modHypergraph_refined_sub_le`): Theorem 2, proving
   $i(H^{\mathrm{mod}}_d) = 3 \cdot 4^d + O((4 - c_*)^d)$ and
   $i(H^{\mathrm{mod}}_d) = 3 \cdot 4^d + d \cdot 3^{d+1} + O((3 - c_*)^d)$.
4. **Disjoint-union log-density bounds and failure of unperturbed Conjecture 1**
   (`disjointCopiesModHypergraph`, `exists_const_logb_indepSetCount_disjointCopies_le`,
   `exists_const_logb_indepSetCount_disjointCopies_ge`,
   `not_cohenPerkinsSarantisTetaliConjecture`): asymptotic bounds for $m$ disjoint copies of
   $H^{\mathrm{mod}}_d$ and explicit refutation of the unperturbed conjecture at $k = d = 3$
   ($i(H^{\mathrm{mod}}_3) \ge 214 > 192$).

## Main declarations

- `Papers.arxiv_2012_13433.hypergraphIndepSetCount`
- `Papers.arxiv_2012_13433.CohenPerkinsSarantisTetaliConjecture`
- `Papers.arxiv_2012_13433.modHypergraph`
- `Papers.arxiv_2012_13433.hypergraphIndepSetCount_modHypergraph_eq`
- `Papers.arxiv_2012_13433.exists_const_hypergraphIndepSetCount_modHypergraph_sub_le`
- `Papers.arxiv_2012_13433.exists_const_hypergraphIndepSetCount_modHypergraph_refined_sub_le`
- `Papers.arxiv_2012_13433.disjointCopiesModHypergraph`
- `Papers.arxiv_2012_13433.exists_const_logb_indepSetCount_disjointCopies_le`
- `Papers.arxiv_2012_13433.exists_const_logb_indepSetCount_disjointCopies_ge`
- `Papers.arxiv_2012_13433.not_cohenPerkinsSarantisTetaliConjecture`

## Source correspondence

- `main.tex` (`arXiv:2012.13433`):
  - Section 1 (line 118): `hypergraphIndepSetCount`.
  - Section 1.1, Conjecture 1 (`\label{conj_cohen}`, lines 144–148):
    `CohenPerkinsSarantisTetaliConjecture`.
  - Section 1.1 (lines 154–165): `modUniformHypergraph`, `modHypergraph`,
    `modHypergraph_isUniform`, `modHypergraph_isLinear`, `modHypergraph_isRegularOfDegree`,
    `hypergraphIndepSetCount_modHypergraph_eq`, `hypergraphIndepSetCount_modHypergraph_ge`.
  - Section 1.1, Theorem 2 (`\label{theorem_ind_sets}`, lines 168–178,
    eqs. `\eqref{f:theorem_ind_sets_1}`–`\eqref{f:theorem_ind_sets_2}`):
    `exists_const_hypergraphIndepSetCount_modHypergraph_sub_le`,
    `exists_const_hypergraphIndepSetCount_modHypergraph_refined_sub_le`.
  - Section 1.1 (lines 179–188): `disjointCopiesModHypergraph`,
    `exists_const_logb_indepSetCount_disjointCopies_le`,
    `exists_const_logb_indepSetCount_disjointCopies_ge`,
    `not_cohenPerkinsSarantisTetaliConjecture`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2012_13433

/-! ### Hypergraph Independent Sets and Conjecture 1 -/

section HypergraphDefs

/-- The total number `i(H)` of independent vertex subsets `W : Finset V` of a finite hypergraph `H`
(subsets containing no complete hyperedge `e ∈ E(H)`). -/
noncomputable def hypergraphIndepSetCount {V : Type*} [Fintype V] (H : Hypergraph V) : ℕ := by
  classical
  exact #{W : Finset V | H.IsStrongIndep (W : Set V)}

/-- Definitional unfolding of `hypergraphIndepSetCount`. -/
lemma hypergraphIndepSetCount_def {V : Type*} [Fintype V] (H : Hypergraph V)
    [DecidablePred fun W : Finset V ↦ H.IsStrongIndep (W : Set V)] :
    hypergraphIndepSetCount H = #{W : Finset V | H.IsStrongIndep (W : Set V)} := by
  unfold hypergraphIndepSetCount
  convert rfl

/-- **Conjecture 1 (`\label{conj_cohen}`, Cohen–Perkins–Sarantis–Tetali)**: for every `d`-regular
`k`-uniform linear hypergraph `H` on a finite vertex set `V` of cardinality `n = Fintype.card V`
(`0 < n`, `0 < k`, `0 < d`), the normalized logarithmic independent-set count satisfies
`Real.logb 2 (hypergraphIndepSetCount H) / n ≤ (k - 1) / k + Real.logb 2 k / (k * d)`. -/
def CohenPerkinsSarantisTetaliConjecture : Prop :=
  ∀ (k d : ℕ), 0 < k → 0 < d →
    ∀ (V : Type) [Fintype V] [Nonempty V] (H : Hypergraph V),
      H.vertexSet = Set.univ → H.IsUniform k → H.IsLinear → H.IsRegularOfDegree d →
      Real.logb 2 (hypergraphIndepSetCount H : ℝ) / (Fintype.card V : ℝ) ≤
        ((k : ℝ) - 1) / (k : ℝ) + Real.logb 2 (k : ℝ) / ((k : ℝ) * (d : ℝ))

/-- Definitional unfolding of `CohenPerkinsSarantisTetaliConjecture`. -/
lemma cohenPerkinsSarantisTetaliConjecture_def :
    CohenPerkinsSarantisTetaliConjecture ↔
      ∀ (k d : ℕ), 0 < k → 0 < d →
        ∀ (V : Type) [Fintype V] [Nonempty V] (H : Hypergraph V),
          H.vertexSet = Set.univ → H.IsUniform k → H.IsLinear → H.IsRegularOfDegree d →
          Real.logb 2 (hypergraphIndepSetCount H : ℝ) / (Fintype.card V : ℝ) ≤
            ((k : ℝ) - 1) / (k : ℝ) + Real.logb 2 (k : ℝ) / ((k : ℝ) * (d : ℝ)) :=
  Iff.rfl

end HypergraphDefs

/-! ### The Mod Hypergraph $H^{\mathrm{mod}}_d$ -/

section ModHypergraph

/-- Vertex type `ZMod d ⊕ ZMod d ⊕ ZMod d` of the tripartite mod hypergraph `H^{mod}_d`. -/
abbrev ModHypergraphVertex (d : ℕ) := ZMod d ⊕ ZMod d ⊕ ZMod d

/-- Cardinality `3 * d` of `ModHypergraphVertex d`. -/
theorem card_modHypergraphVertex (d : ℕ) [NeZero d] :
    Fintype.card (ModHypergraphVertex d) = 3 * d := by
  simp only [ModHypergraphVertex, Fintype.card_sum, ZMod.card]
  ring

/-- The hyperedge `{inl x, inr (inl y), inr (inr (x + y))}` in `ModHypergraphVertex d`. -/
def modEdge (d : ℕ) (x y : ZMod d) : Finset (ModHypergraphVertex d) :=
  {Sum.inl x, Sum.inr (Sum.inl y), Sum.inr (Sum.inr (x + y))}

@[simp]
theorem card_modEdge (d : ℕ) (x y : ZMod d) : (modEdge d x y).card = 3 := by
  simp [modEdge]

private lemma modEdge_injective (d : ℕ) :
    Function.Injective (fun xy : ZMod d × ZMod d ↦ modEdge d xy.1 xy.2) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  dsimp only at h
  have hx : Sum.inl x₁ ∈ modEdge d x₂ y₂ := h ▸ by simp [modEdge]
  have hy : Sum.inr (Sum.inl y₁) ∈ modEdge d x₂ y₂ := h ▸ by simp [modEdge]
  simp only [modEdge, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, or_false, false_or] at hx hy
  exact Prod.ext hx hy

/-- The `3`-uniform hypergraph representation of `H^{mod}_d` in `TauCeti.UniformHypergraph`. -/
def modUniformHypergraph (d : ℕ) [NeZero d] :
    TauCeti.UniformHypergraph 3 (ModHypergraphVertex d) where
  edges := (Finset.univ : Finset (ZMod d × ZMod d)).image fun xy ↦ modEdge d xy.1 xy.2
  edge_card := by
    intro e he
    obtain ⟨xy, _, rfl⟩ := Finset.mem_image.mp he
    exact card_modEdge d xy.1 xy.2

/-- The mod hypergraph `H^{mod}_d` on `ZMod d ⊕ ZMod d ⊕ ZMod d` with hyperedges
`{(x, y, z) : x + y = z (mod d)}` (Section 1.1, line 154). -/
def modHypergraph (d : ℕ) [NeZero d] : Hypergraph (ModHypergraphVertex d) :=
  (modUniformHypergraph d).toHypergraph

@[simp]
theorem modHypergraph_vertexSet (d : ℕ) [NeZero d] :
    (modHypergraph d).vertexSet = Set.univ := by
  simp [modHypergraph]

theorem mem_modHypergraph_edgeSet_iff (d : ℕ) [NeZero d] (e : Set (ModHypergraphVertex d)) :
    e ∈ (modHypergraph d).edgeSet ↔
      ∃ x y : ZMod d, (modEdge d x y : Set (ModHypergraphVertex d)) = e := by
  simp only [modHypergraph, TauCeti.UniformHypergraph.toHypergraph_edgeSet, modUniformHypergraph,
    Finset.mem_image, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f, ⟨⟨x, y⟩, rfl⟩, rfl⟩
    exact ⟨x, y, rfl⟩
  · rintro ⟨x, y, rfl⟩
    exact ⟨modEdge d x y, ⟨⟨x, y⟩, rfl⟩, rfl⟩

/-- `H^{mod}_d` is `3`-uniform. -/
theorem modHypergraph_isUniform (d : ℕ) [NeZero d] :
    (modHypergraph d).IsUniform 3 :=
  (modUniformHypergraph d).isUniform_toHypergraph

/-- `H^{mod}_d` is a linear hypergraph (any two distinct edges share at most one vertex). -/
theorem modHypergraph_isLinear (d : ℕ) [NeZero d] :
    (modHypergraph d).IsLinear := by
  rw [Hypergraph.isLinear_def]
  intro e₁ he₁ e₂ he₂ hne u hu v hv
  obtain ⟨x₁, y₁, rfl⟩ := (mem_modHypergraph_edgeSet_iff d e₁).mp he₁
  obtain ⟨x₂, y₂, rfl⟩ := (mem_modHypergraph_edgeSet_iff d e₂).mp he₂
  have hxy_ne : (x₁, y₁) ≠ (x₂, y₂) := fun h ↦
    hne (congrArg
      (fun p : ZMod d × ZMod d ↦ (modEdge d p.1 p.2 : Set (ModHypergraphVertex d))) h)
  have hmem : ∀ w : ModHypergraphVertex d,
      w ∈ (modEdge d x₁ y₁ : Set _) ∩ (modEdge d x₂ y₂ : Set _) →
      (∃ a, w = Sum.inl a ∧ x₁ = x₂) ∨
      (∃ b, w = Sum.inr (Sum.inl b) ∧ y₁ = y₂) ∨
      (∃ c, w = Sum.inr (Sum.inr c) ∧ x₁ + y₁ = x₂ + y₂) := by
    intro w hw
    simp only [Set.mem_inter_iff, Finset.mem_coe, modEdge, Finset.mem_insert,
      Finset.mem_singleton] at hw
    rcases hw.1 with rfl | rfl | rfl
    · simp only [Sum.inl.injEq, reduceCtorEq, or_false] at hw
      exact Or.inl ⟨x₁, rfl, hw.2⟩
    · simp only [Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, false_or, or_false] at hw
      exact Or.inr (Or.inl ⟨y₁, rfl, hw.2⟩)
    · simp only [Sum.inr.injEq, reduceCtorEq, false_or] at hw
      exact Or.inr (Or.inr ⟨x₁ + y₁, rfl, hw.2⟩)
  rcases hmem u hu with ⟨a₁, rfl, hx⟩ | ⟨b₁, rfl, hy⟩ | ⟨c₁, rfl, hxy⟩ <;>
    rcases hmem v hv with ⟨a₂, rfl, hx'⟩ | ⟨b₂, rfl, hy'⟩ | ⟨c₂, rfl, hxy'⟩
  · have ha₁ : a₁ = x₁ := by simpa [modEdge] using hu.1
    have ha₂ : a₂ = x₁ := by simpa [modEdge] using hv.1
    subst ha₁ ha₂; rfl
  · exfalso; apply hxy_ne; exact Prod.ext hx hy'
  · exfalso; apply hxy_ne
    have hy_eq : y₁ = y₂ := add_left_cancel (hx ▸ hxy')
    exact Prod.ext hx hy_eq
  · exfalso; apply hxy_ne; exact Prod.ext hx' hy
  · have hb₁ : b₁ = y₁ := by simpa [modEdge] using hu.1
    have hb₂ : b₂ = y₁ := by simpa [modEdge] using hv.1
    subst hb₁ hb₂; rfl
  · exfalso; apply hxy_ne
    have hx_eq : x₁ = x₂ := add_right_cancel (hy ▸ hxy')
    exact Prod.ext hx_eq hy
  · exfalso; apply hxy_ne
    have hy_eq : y₁ = y₂ := add_left_cancel (hx' ▸ hxy)
    exact Prod.ext hx' hy_eq
  · exfalso; apply hxy_ne
    have hx_eq : x₁ = x₂ := add_right_cancel (hy' ▸ hxy)
    exact Prod.ext hx_eq hy'
  · have hc₁ : c₁ = x₁ + y₁ := by simpa [modEdge] using hu.1
    have hc₂ : c₂ = x₁ + y₁ := by simpa [modEdge] using hv.1
    subst hc₁ hc₂; rfl

/-- Every vertex of `H^{mod}_d` has degree `d`. -/
theorem modHypergraph_isRegularOfDegree (d : ℕ) [NeZero d] :
    (modHypergraph d).IsRegularOfDegree d := by
  intro v _
  rw [Hypergraph.degree_def]
  have hbij : (modHypergraph d).incEdges v =
      (fun t : ZMod d ↦ match v with
        | Sum.inl x => (modEdge d x t : Set (ModHypergraphVertex d))
        | Sum.inr (Sum.inl y) => (modEdge d t y : Set (ModHypergraphVertex d))
        | Sum.inr (Sum.inr z) => (modEdge d t (z - t) : Set (ModHypergraphVertex d))) ''
        (Set.univ : Set (ZMod d)) := by
    ext e
    simp only [Hypergraph.mem_incEdges_iff, mem_modHypergraph_edgeSet_iff, Set.mem_image,
      Set.mem_univ, true_and]
    cases v with
    | inl x =>
      constructor
      · rintro ⟨⟨x', y', rfl⟩, hv⟩
        simp only [Finset.mem_coe, modEdge, Finset.mem_insert, Finset.mem_singleton,
          Sum.inl.injEq, reduceCtorEq, or_false] at hv
        subst hv
        exact ⟨y', rfl⟩
      · rintro ⟨y, rfl⟩
        exact ⟨⟨x, y, rfl⟩, by simp [modEdge]⟩
    | inr v' =>
      cases v' with
      | inl y =>
        constructor
        · rintro ⟨⟨x', y', rfl⟩, hv⟩
          simp only [Finset.mem_coe, modEdge, Finset.mem_insert, Finset.mem_singleton,
            Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, false_or, or_false] at hv
          subst hv
          exact ⟨x', rfl⟩
        · rintro ⟨x, rfl⟩
          exact ⟨⟨x, y, rfl⟩, by simp [modEdge]⟩
      | inr z =>
        constructor
        · rintro ⟨⟨x', y', rfl⟩, hv⟩
          simp only [Finset.mem_coe, modEdge, Finset.mem_insert, Finset.mem_singleton,
            Sum.inr.injEq, reduceCtorEq, false_or] at hv
          dsimp only
          refine ⟨x', ?_⟩
          have hy' : z - x' = y' := by rw [hv]; ring
          rw [hy']
        · rintro ⟨x, rfl⟩
          refine ⟨⟨x, z - x, rfl⟩, ?_⟩
          have hsum : x + (z - x) = z := add_sub_cancel x z
          simp [modEdge, hsum]
  rw [hbij, Set.ncard_image_of_injective _ (fun t₁ t₂ h ↦ by
    cases v with
    | inl x =>
      dsimp only at h
      exact (Prod.mk.inj (modEdge_injective d (Finset.coe_injective h))).2
    | inr v' =>
      cases v' with
      | inl y =>
        dsimp only at h
        exact (Prod.mk.inj (modEdge_injective d (Finset.coe_injective h))).1
      | inr z =>
        dsimp only at h
        exact (Prod.mk.inj (modEdge_injective d (Finset.coe_injective h))).1),
    Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card]

/-- **Exact independent-set identity for `H^{mod}_d`**:
`hypergraphIndepSetCount (modHypergraph d) = sumAvoidingTripleCount (ZMod d)`. -/
theorem hypergraphIndepSetCount_modHypergraph_eq (d : ℕ) [NeZero d] :
    hypergraphIndepSetCount (modHypergraph d) = sumAvoidingTripleCount (ZMod d) := by
  classical
  rw [hypergraphIndepSetCount_def, sumAvoidingTripleCount_def]
  let toTriple : Finset (ModHypergraphVertex d) →
      Finset (ZMod d) × Finset (ZMod d) × Finset (ZMod d) := fun W ↦
    (Finset.univ.filter fun x ↦ Sum.inl x ∈ W,
     Finset.univ.filter fun y ↦ Sum.inr (Sum.inl y) ∈ W,
     Finset.univ.filter fun z ↦ Sum.inr (Sum.inr z) ∈ W)
  let ofTriple : Finset (ZMod d) × Finset (ZMod d) × Finset (ZMod d) →
      Finset (ModHypergraphVertex d) := fun ABC ↦
    ABC.1.image Sum.inl ∪ ABC.2.1.image (fun y ↦ Sum.inr (Sum.inl y)) ∪
      ABC.2.2.image (fun z ↦ Sum.inr (Sum.inr z))
  refine Finset.card_nbij' toTriple ofTriple ?_ ?_ ?_ ?_
  · intro W hW
    have hind : (modHypergraph d).IsStrongIndep (W : Set (ModHypergraphVertex d)) :=
      (Finset.mem_filter.mp hW).2
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, toTriple]
    intro a ha b hb c hc hab
    rw [Finset.mem_filter] at ha hb hc
    apply hind (modEdge d a b : Set (ModHypergraphVertex d))
      ((mem_modHypergraph_edgeSet_iff d _).mpr ⟨a, b, rfl⟩)
    intro w hw
    simp only [Finset.mem_coe, modEdge, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact ha.2
    · exact hb.2
    · exact hab ▸ hc.2
  · intro ABC hABC
    have htr : IsSumAvoidingTriple ABC.1 ABC.2.1 ABC.2.2 := (Finset.mem_filter.mp hABC).2
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Hypergraph.isStrongIndep_def]
    rintro _ he hsub
    obtain ⟨x, y, rfl⟩ := (mem_modHypergraph_edgeSet_iff d _).mp he
    have hx : Sum.inl x ∈ ofTriple ABC := hsub (by simp [modEdge])
    have hy : Sum.inr (Sum.inl y) ∈ ofTriple ABC := hsub (by simp [modEdge])
    have hz : Sum.inr (Sum.inr (x + y)) ∈ ofTriple ABC := hsub (by simp [modEdge])
    simp only [ofTriple, Finset.mem_union, Finset.mem_image, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq, and_false, exists_false, or_false, false_or,
      exists_eq_right] at hx hy hz
    exact htr x hx y hy (x + y) hz rfl
  · intro W _
    ext w
    rcases w with x | y | z <;>
      simp [toTriple, ofTriple, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  · intro ⟨A, B, C⟩ _
    ext x <;>
      simp [toTriple, ofTriple, Finset.mem_union, Finset.mem_image]

/-- Lower bound `3 * 4 ^ d - 3 * 2 ^ d + 1 ≤ hypergraphIndepSetCount (modHypergraph d)`
(Section 1.1, line 164). -/
theorem hypergraphIndepSetCount_modHypergraph_ge (d : ℕ) [NeZero d] :
    3 * 4 ^ d - 3 * 2 ^ d + 1 ≤ hypergraphIndepSetCount (modHypergraph d) := by
  rw [hypergraphIndepSetCount_modHypergraph_eq]
  simpa [ZMod.card] using sumAvoidingTripleCount_ge_empty (ZMod d)

/-- **Theorem 2, first asymptotic**: there exist absolute
constants `c_star ∈ (0, 4)` and `C_star > 0` such that for every `d ≥ 1` (`[NeZero d]`),
`|(hypergraphIndepSetCount (modHypergraph d) : ℝ) - 3 * 4 ^ d| ≤ C_star * (4 - c_star) ^ d`. -/
theorem exists_const_hypergraphIndepSetCount_modHypergraph_sub_le :
    ∃ c_star > 0, c_star < 4 ∧ ∃ C_star > 0,
      ∀ (d : ℕ) [NeZero d],
        |(hypergraphIndepSetCount (modHypergraph d) : ℝ) - 3 * (4 : ℝ) ^ d| ≤
          C_star * (4 - c_star) ^ d := by
  obtain ⟨c_star, hc_pos, hc_lt4, C_star, hC_pos, hgen⟩ :=
    exists_const_sumAvoidingTripleCount_sub_le
  refine ⟨c_star, hc_pos, hc_lt4, C_star, hC_pos, fun d _ ↦ ?_⟩
  rw [hypergraphIndepSetCount_modHypergraph_eq]
  simpa [ZMod.card] using hgen (ZMod d)

/-- **Theorem 2, second-order asymptotic**: there exist absolute
constants `c_star ∈ (0, 3)` and `C_star > 0` such that for every `d ≥ 1` (`[NeZero d]`),
`|(hypergraphIndepSetCount (modHypergraph d) : ℝ) - (3 * 4 ^ d + d * 3 ^ (d + 1))| ≤
C_star * (3 - c_star) ^ d`. -/
theorem exists_const_hypergraphIndepSetCount_modHypergraph_refined_sub_le :
    ∃ c_star > 0, c_star < 3 ∧ ∃ C_star > 0,
      ∀ (d : ℕ) [NeZero d],
        |(hypergraphIndepSetCount (modHypergraph d) : ℝ) -
          (3 * (4 : ℝ) ^ d + (d : ℝ) * (3 : ℝ) ^ (d + 1))| ≤
          C_star * (3 - c_star) ^ d := by
  obtain ⟨c_star, hc_pos, hc_lt3, C_star, hC_pos, hgen⟩ :=
    exists_const_sumAvoidingTripleCount_refined_sub_le
  refine ⟨c_star, hc_pos, hc_lt3, C_star, hC_pos, fun d _ ↦ ?_⟩
  rw [hypergraphIndepSetCount_modHypergraph_eq]
  have h1 := hgen (ZMod d)
  rw [ZMod.card] at h1
  have hpow : 3 * (d : ℝ) * (3 : ℝ) ^ d = (d : ℝ) * (3 : ℝ) ^ (d + 1) := by
    rw [pow_succ]; ring
  rwa [hpow] at h1

end ModHypergraph

/-! ### Disjoint Copies of $H^{\mathrm{mod}}_d$ and Refutation of Unperturbed Conjecture 1 -/

section DisjointCopiesAndRefutation

/-- The `3`-uniform hypergraph consisting of `m` disjoint copies of `H^{mod}_d`. -/
def disjointCopiesModUniformHypergraph (m d : ℕ) [NeZero d] :
    TauCeti.UniformHypergraph 3 (Fin m × ModHypergraphVertex d) where
  edges := ((Finset.univ : Finset (Fin m)) ×ˢ
    (Finset.univ : Finset (ZMod d × ZMod d))).image
    fun ixy ↦ (modEdge d ixy.2.1 ixy.2.2).image (fun v ↦ (ixy.1, v))
  edge_card := by
    intro e he
    obtain ⟨ixy, _, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
    exact card_modEdge d ixy.2.1 ixy.2.2

/-- The hypergraph consisting of `m` disjoint copies of `H^{mod}_d` on `m * (3 * d)` vertices
(Section 1.1, line 179). -/
def disjointCopiesModHypergraph (m d : ℕ) [NeZero d] :
    Hypergraph (Fin m × ModHypergraphVertex d) :=
  (disjointCopiesModUniformHypergraph m d).toHypergraph

@[simp]
theorem disjointCopiesModHypergraph_vertexSet (m d : ℕ) [NeZero d] :
    (disjointCopiesModHypergraph m d).vertexSet = Set.univ := by
  simp [disjointCopiesModHypergraph]

theorem mem_disjointCopiesModHypergraph_edgeSet_iff (m d : ℕ) [NeZero d]
    (e : Set (Fin m × ModHypergraphVertex d)) :
    e ∈ (disjointCopiesModHypergraph m d).edgeSet ↔
      ∃ (i : Fin m) (x y : ZMod d),
        (((modEdge d x y).image (fun v ↦ (i, v)) : Finset _) : Set _) = e := by
  simp only [disjointCopiesModHypergraph, TauCeti.UniformHypergraph.toHypergraph_edgeSet,
    disjointCopiesModUniformHypergraph, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f, ⟨⟨i, x, y⟩, rfl⟩, rfl⟩
    exact ⟨i, x, y, rfl⟩
  · rintro ⟨i, x, y, rfl⟩
    exact ⟨(modEdge d x y).image (fun v ↦ (i, v)), ⟨⟨i, x, y⟩, rfl⟩, rfl⟩

/-- `disjointCopiesModHypergraph m d` is `3`-uniform. -/
theorem disjointCopiesModHypergraph_isUniform (m d : ℕ) [NeZero d] :
    (disjointCopiesModHypergraph m d).IsUniform 3 :=
  (disjointCopiesModUniformHypergraph m d).isUniform_toHypergraph

/-- `disjointCopiesModHypergraph m d` is linear. -/
theorem disjointCopiesModHypergraph_isLinear (m d : ℕ) [NeZero d] :
    (disjointCopiesModHypergraph m d).IsLinear := by
  rw [Hypergraph.isLinear_def]
  intro e₁ he₁ e₂ he₂ hne u hu v hv
  obtain ⟨i₁, x₁, y₁, rfl⟩ := (mem_disjointCopiesModHypergraph_edgeSet_iff m d e₁).mp he₁
  obtain ⟨i₂, x₂, y₂, rfl⟩ := (mem_disjointCopiesModHypergraph_edgeSet_iff m d e₂).mp he₂
  rcases u with ⟨iu, vu⟩
  rcases v with ⟨iv, vv⟩
  simp only [Set.mem_inter_iff, Finset.coe_image, Set.mem_image, Finset.mem_coe,
    Prod.mk.injEq] at hu hv
  obtain ⟨wu1, hwu1, rfl, rfl⟩ := hu.1
  obtain ⟨wu2, hwu2, hi12, rfl⟩ := hu.2
  subst hi12
  obtain ⟨wv1, hwv1, hvi1, rfl⟩ := hv.1
  obtain ⟨wv2, hwv2, _, rfl⟩ := hv.2
  subst hvi1
  have he_ne' : (modEdge d x₁ y₁ : Set (ModHypergraphVertex d)) ≠
      (modEdge d x₂ y₂ : Set (ModHypergraphVertex d)) := by
    intro heq
    apply hne
    have hfin : modEdge d x₁ y₁ = modEdge d x₂ y₂ := Finset.coe_injective heq
    rw [hfin]
  have hlin := (modHypergraph_isLinear d).inter_subsingleton
    ((mem_modHypergraph_edgeSet_iff d _).mpr ⟨x₁, y₁, rfl⟩)
    ((mem_modHypergraph_edgeSet_iff d _).mpr ⟨x₂, y₂, rfl⟩) he_ne'
  have hvv := hlin ⟨hwu1, hwu2⟩ ⟨hwv1, hwv2⟩
  exact Prod.ext rfl hvv

/-- Every vertex of `disjointCopiesModHypergraph m d` has degree `d`. -/
theorem disjointCopiesModHypergraph_isRegularOfDegree (m d : ℕ) [NeZero d] :
    (disjointCopiesModHypergraph m d).IsRegularOfDegree d := by
  rintro ⟨i, v⟩ _
  rw [Hypergraph.degree_def]
  have hbij : (disjointCopiesModHypergraph m d).incEdges (i, v) =
      (fun e : Set (ModHypergraphVertex d) ↦ (Prod.mk i) '' e) ''
        ((modHypergraph d).incEdges v) := by
    ext e
    simp only [Hypergraph.mem_incEdges_iff, mem_disjointCopiesModHypergraph_edgeSet_iff,
      mem_modHypergraph_edgeSet_iff, Set.mem_image]
    constructor
    · rintro ⟨⟨j, x, y, rfl⟩, hiv⟩
      have hij : i = j := by
        simp only [Finset.coe_image, Set.mem_image, Prod.mk.injEq] at hiv
        obtain ⟨w, _, hw1, _⟩ := hiv
        exact hw1.symm
      subst hij
      refine ⟨(modEdge d x y : Set _), ⟨⟨x, y, rfl⟩, ?_⟩, ?_⟩
      · simp only [Finset.coe_image, Set.mem_image, Prod.mk.injEq, true_and] at hiv
        obtain ⟨w, hw, rfl⟩ := hiv
        exact hw
      · ext ⟨k, w⟩
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Prod.mk.injEq]
    · rintro ⟨e₀, ⟨⟨x, y, rfl⟩, hv⟩, rfl⟩
      refine ⟨⟨i, x, y, ?_⟩, ⟨v, hv, rfl⟩⟩
      ext ⟨k, w⟩
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Prod.mk.injEq]
  rw [hbij, Set.ncard_image_of_injective _ (fun e₁ e₂ h ↦ by
    ext w
    have hmem : (i, w) ∈ Prod.mk i '' e₁ ↔ (i, w) ∈ Prod.mk i '' e₂ := by rw [h]
    simpa using hmem)]
  exact modHypergraph_isRegularOfDegree d v (by simp)

/-- The number of independent sets in `m` disjoint copies of `H^{mod}_d` is `i(H^{mod}_d) ^ m`. -/
theorem hypergraphIndepSetCount_disjointCopiesModHypergraph (m d : ℕ) [NeZero d] :
    hypergraphIndepSetCount (disjointCopiesModHypergraph m d) =
      (hypergraphIndepSetCount (modHypergraph d)) ^ m := by
  classical
  rw [hypergraphIndepSetCount_def, hypergraphIndepSetCount_def]
  let Slice : Finset (Fin m × ModHypergraphVertex d) → (Fin m → Finset (ModHypergraphVertex d)) :=
    fun W i ↦ Finset.univ.filter fun v ↦ (i, v) ∈ W
  let Merge : (Fin m → Finset (ModHypergraphVertex d)) → Finset (Fin m × ModHypergraphVertex d) :=
    fun f ↦ Finset.univ.filter fun iv ↦ iv.2 ∈ f iv.1
  let IndSub : Finset (Finset (ModHypergraphVertex d)) :=
    (Finset.univ : Finset (Finset (ModHypergraphVertex d))).filter
      fun U ↦ (modHypergraph d).IsStrongIndep (U : Set (ModHypergraphVertex d))
  have hbij :
      #{W : Finset (Fin m × ModHypergraphVertex d) |
          (disjointCopiesModHypergraph m d).IsStrongIndep (W : Set _)} =
        #((Finset.univ : Finset (Fin m)).pi fun _ ↦ IndSub) := by
    refine Finset.card_nbij' (fun W i _ ↦ Slice W i) (fun f ↦ Merge fun i ↦ f i (Finset.mem_univ i))
      ?_ ?_ ?_ ?_
    · intro W hW
      have hind : (disjointCopiesModHypergraph m d).IsStrongIndep (W : Set _) :=
        (Finset.mem_filter.mp hW).2
      simp only [Finset.mem_coe, Finset.mem_pi, Finset.mem_univ, forall_true_left, IndSub,
        Finset.mem_filter, Hypergraph.isStrongIndep_def]
      refine fun i ↦ ⟨by simp, ?_⟩
      rintro _ he hsub
      obtain ⟨x, y, rfl⟩ := (mem_modHypergraph_edgeSet_iff d _).mp he
      apply hind (((modEdge d x y).image (fun v ↦ (i, v)) : Finset _) : Set _)
        ((mem_disjointCopiesModHypergraph_edgeSet_iff m d _).mpr ⟨i, x, y, rfl⟩)
      intro w hw
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hw) with ⟨v, hv, rfl⟩
      have hv' : v ∈ Slice W i := hsub hv
      exact (Finset.mem_filter.mp hv').2
    · intro f hf
      simp only [Finset.mem_coe, Finset.mem_pi, Finset.mem_univ, forall_true_left, IndSub,
        Finset.mem_filter, Hypergraph.isStrongIndep_def] at hf
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Hypergraph.isStrongIndep_def]
      rintro _ he hsub
      obtain ⟨i, x, y, rfl⟩ := (mem_disjointCopiesModHypergraph_edgeSet_iff m d _).mp he
      apply (hf i).2 (modEdge d x y : Set _) ((mem_modHypergraph_edgeSet_iff d _).mpr ⟨x, y, rfl⟩)
      intro v hv
      have hiv : (i, v) ∈ Merge fun j ↦ f j (Finset.mem_univ j) :=
        hsub (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v, hv, rfl⟩))
      exact (Finset.mem_filter.mp hiv).2
    · intro W _
      ext ⟨i, v⟩
      simp [Slice, Merge]
    · intro f _
      ext i hi v
      simp [Slice, Merge]
  rw [hbij, Finset.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Disjoint-union upper log-density bound (Section 1.1, line 181)**:
for `H` equal to `m ≥ 1` disjoint copies of `H^{mod}_d` (`d ≥ 1`),
`log₂ i(H) / n ≤ 2/3 + log₂ 3 / (3d) + C * (1 - ε)^d`. -/
theorem exists_const_logb_indepSetCount_disjointCopies_le :
    ∃ ε > 0, ε < 1 ∧ ∃ C > 0,
      ∀ (m d : ℕ) [NeZero d], 1 ≤ m → 1 ≤ d →
        Real.logb 2 (hypergraphIndepSetCount (disjointCopiesModHypergraph m d) : ℝ) /
          ((m * (3 * d) : ℕ) : ℝ) ≤
          2 / 3 + Real.logb 2 3 / (3 * (d : ℝ)) + C * (1 - ε) ^ d := by
  obtain ⟨c_star, hc_pos, hc_lt4, C_star, hC_pos, hasymp⟩ :=
    exists_const_hypergraphIndepSetCount_modHypergraph_sub_le
  set ε : ℝ := c_star / 4
  have hε0 : 0 < ε := by dsimp [ε]; linarith
  have hε1 : ε < 1 := by dsimp [ε]; linarith
  set C : ℝ := C_star / (9 * Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨ε, hε0, hε1, C, by positivity, fun m d _ hm hd ↦ ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcnt_pos : (0 : ℝ) < (hypergraphIndepSetCount (modHypergraph d) : ℝ) := by
    have hge := hypergraphIndepSetCount_modHypergraph_ge d
    have h1 : 1 ≤ 3 * 4 ^ d - 3 * 2 ^ d + 1 := by
      have : 1 ≤ 3 * 2 ^ d := Nat.mul_pos (by norm_num) Nat.one_le_two_pow
      have : 3 * 2 ^ d ≤ 3 * 4 ^ d := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by omega) d)
      omega
    exact Nat.cast_pos.mpr (by omega)
  have hub : (hypergraphIndepSetCount (modHypergraph d) : ℝ) ≤
      3 * (4 : ℝ) ^ d * (1 + (C_star / 3) * (1 - ε) ^ d) := by
    have h1 := (abs_le.mp (hasymp d)).2
    have hsplit : (4 - c_star) ^ d = (4 : ℝ) ^ d * (1 - ε) ^ d := by
      rw [← mul_pow]; congr 1; dsimp [ε]; ring
    rw [hsplit] at h1
    linarith
  have hlog_mod : Real.logb 2 (hypergraphIndepSetCount (modHypergraph d) : ℝ) ≤
      Real.logb 2 3 + 2 * (d : ℝ) + (C_star / (3 * Real.log 2)) * (1 - ε) ^ d := by
    have h4pow : (4 : ℝ) ^ d = (2 : ℝ) ^ (2 * d) := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, ← pow_mul]
    have hub_pos : 0 < 3 * (4 : ℝ) ^ d * (1 + (C_star / 3) * (1 - ε) ^ d) := by
      have : 0 ≤ (1 - ε) ^ d := pow_nonneg (by linarith) d
      positivity
    have hle1 := (Real.logb_le_logb (show (1 : ℝ) < 2 by norm_num) hcnt_pos hub_pos).mpr hub
    rw [Real.logb_mul (by positivity) (by
      have : 0 ≤ (1 - ε) ^ d := pow_nonneg (by linarith) d
      positivity),
      Real.logb_mul (by norm_num) (by positivity), h4pow,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hle1
    have hlog_add : Real.logb 2 (1 + (C_star / 3) * (1 - ε) ^ d) ≤
        (C_star / (3 * Real.log 2)) * (1 - ε) ^ d := by
      rw [Real.logb]
      have hln : Real.log (1 + (C_star / 3) * (1 - ε) ^ d) ≤ (C_star / 3) * (1 - ε) ^ d := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + (C_star / 3) * (1 - ε) ^ d by
          have : 0 ≤ (1 - ε) ^ d := pow_nonneg (by linarith) d
          positivity)]
      calc Real.log (1 + (C_star / 3) * (1 - ε) ^ d) / Real.log 2
          ≤ ((C_star / 3) * (1 - ε) ^ d) / Real.log 2 :=
            div_le_div_of_nonneg_right hln hlog2_pos.le
        _ = (C_star / (3 * Real.log 2)) * (1 - ε) ^ d := by ring
    push_cast at hle1
    linarith
  rw [hypergraphIndepSetCount_disjointCopiesModHypergraph, Nat.cast_pow, Real.logb_pow]
  have hden : ((m * (3 * d) : ℕ) : ℝ) = (m : ℝ) * (3 * (d : ℝ)) := by push_cast; ring
  rw [hden, mul_div_mul_left _ _ hm_pos.ne', div_le_iff₀ (by positivity)]
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have herr_nonneg : 0 ≤ (C_star / (3 * Real.log 2)) * (1 - ε) ^ d := by
    have : 0 ≤ (1 - ε) ^ d := pow_nonneg (by linarith) d
    positivity
  calc Real.logb 2 (hypergraphIndepSetCount (modHypergraph d) : ℝ)
      ≤ Real.logb 2 3 + 2 * (d : ℝ) + (C_star / (3 * Real.log 2)) * (1 - ε) ^ d := hlog_mod
    _ ≤ Real.logb 2 3 + 2 * (d : ℝ) +
          (C_star / (3 * Real.log 2)) * (1 - ε) ^ d * (d : ℝ) := by
        nlinarith
    _ = (2 / 3 + Real.logb 2 3 / (3 * (d : ℝ)) + C * (1 - ε) ^ d) * (3 * (d : ℝ)) := by
        dsimp [C]; field_simp [hd_pos.ne']; ring

/-- **Disjoint-union lower log-density bound (Section 1.1, line 186)**:
for `H` equal to `m ≥ 1` disjoint copies of `H^{mod}_d` and sufficiently large `d`,
`log₂ i(H) / n ≥ 2/3 + log₂ 3 / (3d) + c * (3^d / (d * 4^d))`. -/
theorem exists_const_logb_indepSetCount_disjointCopies_ge :
    ∃ c > 0, ∃ D₀ : ℕ,
      ∀ (m d : ℕ) [NeZero d], 1 ≤ m → D₀ ≤ d →
        2 / 3 + Real.logb 2 3 / (3 * (d : ℝ)) +
          c * ((3 : ℝ) ^ d / ((d : ℝ) * (4 : ℝ) ^ d)) ≤
          Real.logb 2 (hypergraphIndepSetCount (disjointCopiesModHypergraph m d) : ℝ) /
            ((m * (3 * d) : ℕ) : ℝ) := by
  obtain ⟨c_star, hc_pos, hc_lt3, C_star, hC_pos, href⟩ :=
    exists_const_hypergraphIndepSetCount_modHypergraph_refined_sub_le
  set r : ℝ := (3 - c_star) / 3
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  set δ : ℝ := r⁻¹ - 1
  have hδ0 : 0 < δ := sub_pos.mpr ((one_lt_inv₀ hr0).mpr hr1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let D₀ : ℕ := max 3 (⌈C_star / δ⌉₊ + 1)
  refine ⟨2 / (9 * Real.log 2), by positivity, D₀, fun m d _ hm hd ↦ ?_⟩
  have hd3_nat : 3 ≤ d := le_trans (le_max_left 3 _) hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pow : r ^ d ≤ 1 / ((d : ℝ) * δ) := by
    have h1 : (1 + δ) ^ d = (r ^ d)⁻¹ := by
      have : 1 + δ = r⁻¹ := by dsimp [δ]; ring
      rw [this, inv_pow]
    have hbern : 1 + (d : ℝ) * δ ≤ (1 + δ) ^ d := one_add_mul_le_pow (by linarith) d
    have hpos_dδ : 0 < (d : ℝ) * δ := by positivity
    have hpos_rp : 0 < r ^ d := pow_pos hr0 d
    rw [le_div_iff₀ hpos_dδ]
    have h2 : (r ^ d) * ((d : ℝ) * δ) ≤ (r ^ d) * (r ^ d)⁻¹ :=
      mul_le_mul_of_nonneg_left (by linarith) hpos_rp.le
    rw [mul_inv_cancel₀ hpos_rp.ne'] at h2
    linarith
  have herr_le : C_star * (3 - c_star) ^ d ≤ (d : ℝ) * (3 : ℝ) ^ d := by
    have hsplit : (3 - c_star) ^ d = r ^ d * (3 : ℝ) ^ d := by
      rw [← mul_pow]; congr 1; dsimp [r]; ring
    rw [hsplit, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hd_gt : C_star / δ < (d : ℝ) := by
      have hceil : ⌈C_star / δ⌉₊ + 1 ≤ d := le_trans (le_max_right 3 _) hd
      have h1 : (⌈C_star / δ⌉₊ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hceil
      linarith [Nat.le_ceil (C_star / δ)]
    have hC_lt : C_star < (d : ℝ) * δ := (div_lt_iff₀ hδ0).mp hd_gt
    calc C_star * r ^ d ≤ C_star * (1 / ((d : ℝ) * δ)) :=
          mul_le_mul_of_nonneg_left hr_pow hC_pos.le
      _ ≤ ((d : ℝ) * δ) * (1 / ((d : ℝ) * δ)) :=
          mul_le_mul_of_nonneg_right hC_lt.le (by positivity)
      _ = 1 := mul_one_div_cancel (by positivity)
      _ ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hlb_mod : 3 * (4 : ℝ) ^ d * (1 + (2 / 3 : ℝ) * ((d : ℝ) * (3 : ℝ) ^ d / (4 : ℝ) ^ d)) ≤
      (hypergraphIndepSetCount (modHypergraph d) : ℝ) := by
    have h1 := (abs_le.mp (href d)).1
    have hpow3 : (d : ℝ) * (3 : ℝ) ^ (d + 1) = 3 * ((d : ℝ) * (3 : ℝ) ^ d) := by
      rw [pow_succ]; ring
    have h4ne : ((4 : ℝ) ^ d) ≠ 0 := by positivity
    calc 3 * (4 : ℝ) ^ d * (1 + (2 / 3 : ℝ) * ((d : ℝ) * (3 : ℝ) ^ d / (4 : ℝ) ^ d))
        = 3 * (4 : ℝ) ^ d + 2 * ((d : ℝ) * (3 : ℝ) ^ d) := by field_simp [h4ne]
      _ ≤ 3 * (4 : ℝ) ^ d + (d : ℝ) * (3 : ℝ) ^ (d + 1) - C_star * (3 - c_star) ^ d := by
          linarith
      _ ≤ (hypergraphIndepSetCount (modHypergraph d) : ℝ) := by linarith
  set u : ℝ := (2 / 3 : ℝ) * ((d : ℝ) * (3 : ℝ) ^ d / (4 : ℝ) ^ d)
  have hu0 : 0 < u := by dsimp [u]; positivity
  have hu2 : u ≤ 2 := by
    have hbern : 1 + (d : ℝ) * (1 / 3 : ℝ) ≤ (1 + (1 / 3 : ℝ)) ^ d :=
      one_add_mul_le_pow (by norm_num) d
    have hpow43 : (1 + (1 / 3 : ℝ)) ^ d = (4 : ℝ) ^ d / (3 : ℝ) ^ d := by
      have h43 : (1 + (1 / 3 : ℝ)) = (4 : ℝ) / 3 := by norm_num
      rw [h43, div_pow]
    rw [hpow43] at hbern
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ d := by positivity
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ d := by positivity
    have hmul3 : (1 + (d : ℝ) * (1 / 3 : ℝ)) * (3 : ℝ) ^ d ≤ (4 : ℝ) ^ d :=
      (le_div_iff₀ h3pos).mp hbern
    have hd3 : (d : ℝ) * (3 : ℝ) ^ d ≤ 3 * (4 : ℝ) ^ d := by linarith
    have hfrac : (d : ℝ) * ((3 : ℝ) ^ d / (4 : ℝ) ^ d) ≤ 3 := by
      rw [← mul_div_assoc, div_le_iff₀ h4pos]
      exact hd3
    have hu_eq : u = (2 / 3 : ℝ) * ((d : ℝ) * ((3 : ℝ) ^ d / (4 : ℝ) ^ d)) := by
      dsimp [u]; ring
    linarith
  have hlog_u : u / (3 * Real.log 2) ≤ Real.logb 2 (1 + u) := by
    rw [Real.logb, le_div_iff₀ hlog2_pos]
    have hln : u / 3 ≤ Real.log (1 + u) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + u by linarith)
      have h2 : u / 3 ≤ 1 - (1 + u)⁻¹ := by
        rw [← one_div, one_sub_div (show 1 + u ≠ 0 by linarith), le_div_iff₀ (by linarith)]
        nlinarith
      linarith
    calc u / (3 * Real.log 2) * Real.log 2 = u / 3 := by field_simp [hlog2_pos.ne']
      _ ≤ Real.log (1 + u) := hln
  have hlog_mod : Real.logb 2 3 + 2 * (d : ℝ) + u / (3 * Real.log 2) ≤
      Real.logb 2 (hypergraphIndepSetCount (modHypergraph d) : ℝ) := by
    have h4pow : (4 : ℝ) ^ d = (2 : ℝ) ^ (2 * d) := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, ← pow_mul]
    have hlb_lhs_pos : 0 < 3 * (4 : ℝ) ^ d * (1 + u) := by positivity
    have hlb_rhs_pos : 0 < (hypergraphIndepSetCount (modHypergraph d) : ℝ) := by linarith
    have hle1 := (Real.logb_le_logb (show (1 : ℝ) < 2 by norm_num) hlb_lhs_pos hlb_rhs_pos).mpr
      hlb_mod
    rw [Real.logb_mul (by positivity) (by linarith),
      Real.logb_mul (by norm_num) (by positivity), h4pow,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hle1
    push_cast at hle1
    linarith
  rw [hypergraphIndepSetCount_disjointCopiesModHypergraph, Nat.cast_pow, Real.logb_pow]
  have hden : ((m * (3 * d) : ℕ) : ℝ) = (m : ℝ) * (3 * (d : ℝ)) := by push_cast; ring
  rw [hden, mul_div_mul_left _ _ hm_pos.ne', le_div_iff₀ (by positivity)]
  have hratio_nonneg : 0 ≤ (3 : ℝ) ^ d / (4 : ℝ) ^ d := by positivity
  have hstep : (2 / 3 + Real.logb 2 3 / (3 * (d : ℝ)) +
      2 / (9 * Real.log 2) * ((3 : ℝ) ^ d / ((d : ℝ) * (4 : ℝ) ^ d))) * (3 * (d : ℝ)) =
      Real.logb 2 3 + 2 * (d : ℝ) + (2 / (3 * Real.log 2)) * ((3 : ℝ) ^ d / (4 : ℝ) ^ d) := by
    field_simp [hd_pos.ne', hlog2_pos.ne', show ((4 : ℝ) ^ d) ≠ 0 by positivity]
    ring
  have hcmp : (2 / (3 * Real.log 2)) * ((3 : ℝ) ^ d / (4 : ℝ) ^ d) ≤ u / (3 * Real.log 2) := by
    have heq_u : u / (3 * Real.log 2) =
        ((2 / (9 * Real.log 2)) * (d : ℝ)) * ((3 : ℝ) ^ d / (4 : ℝ) ^ d) := by
      dsimp [u]; ring
    rw [heq_u]
    have hpos9 : 0 < 2 / (9 * Real.log 2) := by positivity
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3_nat
    have h3d : (2 / (9 * Real.log 2)) * 3 ≤ (2 / (9 * Real.log 2)) * (d : ℝ) :=
      mul_le_mul_of_nonneg_left hd3 hpos9.le
    have h3eq : (2 / (9 * Real.log 2)) * 3 = 2 / (3 * Real.log 2) := by ring
    have hcoeff_le : 2 / (3 * Real.log 2) ≤ (2 / (9 * Real.log 2)) * (d : ℝ) := h3eq ▸ h3d
    exact mul_le_mul_of_nonneg_right hcoeff_le hratio_nonneg
  calc (2 / 3 + Real.logb 2 3 / (3 * (d : ℝ)) +
          2 / (9 * Real.log 2) * ((3 : ℝ) ^ d / ((d : ℝ) * (4 : ℝ) ^ d))) * (3 * (d : ℝ))
      = Real.logb 2 3 + 2 * (d : ℝ) +
          (2 / (3 * Real.log 2)) * ((3 : ℝ) ^ d / (4 : ℝ) ^ d) := hstep
    _ ≤ Real.logb 2 3 + 2 * (d : ℝ) + u / (3 * Real.log 2) := by linarith
    _ ≤ Real.logb 2 (hypergraphIndepSetCount (modHypergraph d) : ℝ) := hlog_mod

/-- **Refutation of unperturbed Conjecture 1 at `k = 3, d = 3` (Section 1.1, line 188)**:
the `3`-uniform, `3`-regular linear hypergraph `H^{mod}_3` on `n = 9` vertices satisfies
`i(H^{mod}_3) ≥ 214 > 192 = 2 ^ (9 * (2/3 + log₂ 3 / 9))`, so unperturbed Conjecture 1 fails. -/
theorem not_cohenPerkinsSarantisTetaliConjecture : ¬ CohenPerkinsSarantisTetaliConjecture := by
  intro hconj
  rw [cohenPerkinsSarantisTetaliConjecture_def] at hconj
  have hbd := hconj 3 3 (by norm_num) (by norm_num) (ModHypergraphVertex 3) (modHypergraph 3)
    (modHypergraph_vertexSet 3) (modHypergraph_isUniform 3) (modHypergraph_isLinear 3)
    (modHypergraph_isRegularOfDegree 3)
  rw [card_modHypergraphVertex, hypergraphIndepSetCount_modHypergraph_eq] at hbd
  have hge : 214 ≤ sumAvoidingTripleCount (ZMod 3) := by
    have hval : sumAvoidingTripleCount (ZMod 3) = 214 := by
      rw [sumAvoidingTripleCount_eq_sum_two_pow]
      decide
    omega
  have hge_r : (214 : ℝ) ≤ (sumAvoidingTripleCount (ZMod 3) : ℝ) := by exact_mod_cast hge
  have hrhs : (2 : ℝ) ^ ((3 : ℝ) * 3 * (((3 : ℝ) - 1) / 3 + Real.logb 2 3 / (3 * 3))) = 192 := by
    have hexp : (3 : ℝ) * 3 * (((3 : ℝ) - 1) / 3 + Real.logb 2 3 / (3 * 3)) =
        6 + Real.logb 2 3 := by ring
    rw [hexp, Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hlog_gt : 6 + Real.logb 2 3 < Real.logb 2 (sumAvoidingTripleCount (ZMod 3) : ℝ) := by
    have h1 : Real.logb 2 192 < Real.logb 2 (sumAvoidingTripleCount (ZMod 3) : ℝ) :=
      Real.logb_lt_logb (by norm_num) (by norm_num) (by linarith)
    have h192 : (192 : ℝ) = (2 : ℝ) ^ (6 : ℝ) * 3 := by norm_num
    rw [h192, Real.logb_mul (by positivity) (by norm_num),
      Real.logb_rpow (by norm_num) (by norm_num)] at h1
    exact h1
  norm_num at hbd
  linarith

end DisjointCopiesAndRefutation

end Papers.arxiv_2012_13433
