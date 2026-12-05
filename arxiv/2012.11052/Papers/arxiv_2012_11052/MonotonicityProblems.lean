module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Baptist Gauci, Jean Paul Zerafa, "A
   note on fractional covers of a graph", arXiv:2012.11052, https://arxiv.org/abs/2012.11052,
   DOI: https://doi.org/10.26493/2590-9770.1398.fe9. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.Basic
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2012_11052.FractionalCovers

import PaperLib.Combinatorics.FractionalColoring.Duality
import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection

/-!
# Co-Normal Product Counterexample and Scaled Fractional Cover Monotonicity Problems

This module formalizes under standard Lean axioms the co-normal (disjunctive) graph product,
Bosica's exact scaled fractional $(k + 1)$-clique-free cover tuple
$(25 / 4, 5, 75 / 14, 5, 5)$ on $C_5 * C_5$, the universal clique lower bound
$\omega(G) \le k \cdot \mathbb{K}_k\text{-cover}_{\mathrm{f}}(G)$ and fractional chromatic
sandwich $\omega(G) \le \chi_{\mathrm{f}}(G) \le \chi(G)$, the monotonicity and constancy
problems for scaled fractional $(k + 1)$-clique-free cover sequences, and the affirmative
resolution showing that all finite perfect graphs (and in particular complete graphs and
bipartite graphs) have constant scaled $(k + 1)$-clique-free cover sequences equal to
$\omega(G)$.

## Main declarations

- **Co-normal product and symmetry**: `coNormalProd`, `coNormalProd_def`, `coNormalProd_adj`,
  `compl_coNormalProd_eq_strongProd_compl`, `coNormalProd_eq_compl_strongProd_compl`,
  `Iso.coNormalProdCongr`, `Iso.coNormalProdComm`, `Iso.coNormalProdAssoc`,
  `coNormalProd_isVertexTransitive`, `cycleGraph_isVertexTransitive`.
- **Exact invariants of $C_5 * C_5$**: `cliqueNum_coNormalProd_cycleGraph_five`,
  `maxCliqueFreeCard_coNormalProd_cycleGraph_five`,
  `scaledCliqueFreeCovers_coNormalProd_cycleGraph_five`.
- **Universal clique lower bound and fractional chromatic sandwich**:
  `cliqueNum_le_mul_fractionalCliqueFreeCover`, `cliqueNum_div_le_fractionalCliqueFreeCover`,
  `cliqueNum_le_fractionalChromaticNumber_and_le_chromaticNumber`,
  `IsPerfect.fractionalChromaticNumber_eq_cliqueNum`.
- **Monotonicity and constancy predicates and graph-class solutions**:
  `HasNonDecreasingScaledCovers`, `HasNonIncreasingScaledCovers`, `HasMonotoneScaledCovers`,
  `HasConstantScaledCovers`, `IsMonotoneScaledCoverClass`, `IsConstantScaledCoverClass`,
  `not_hasMonotoneScaledCovers_coNormalProd_cycleGraph_five`,
  `hasConstantScaledCovers_iff_forall_eq_cliqueNum`,
  `fractionalChromaticNumber_eq_cliqueNum_of_hasConstantScaledCovers`,
  `completeGraphClass`, `bipartiteGraphClass`, `perfectGraphClass`,
  `hasConstantScaledCovers_of_colorable_cliqueNum`, `hasConstantScaledCovers_of_isPerfect`,
  `hasConstantScaledCovers_top`, `hasConstantScaledCovers_of_isBipartite`,
  `isConstantScaledCoverClass_completeGraphClass`,
  `isConstantScaledCoverClass_bipartiteGraphClass`,
  `isConstantScaledCoverClass_perfectGraphClass`,
  `hasMonotoneScaledCovers_cycleGraph_five`, `not_hasConstantScaledCovers_cycleGraph_five`,
  `isMonotoneScaledCoverClass_cliqueFreeGraphClass_two`,
  `not_isConstantScaledCoverClass_cliqueFreeGraphClass_two`.

## Source correspondence

Corresponds to Section 2 (co-normal product example) and all of Section 4 of `Manuscript.tex`:
-  (line 111): `coNormalProd`, `cliqueNum_coNormalProd_cycleGraph_five`,
  `maxCliqueFreeCard_coNormalProd_cycleGraph_five`,
  `scaledCliqueFreeCovers_coNormalProd_cycleGraph_five`.
-  (lines 275–280): `HasNonDecreasingScaledCovers`,
  `HasNonIncreasingScaledCovers`, `HasMonotoneScaledCovers`, `IsMonotoneScaledCoverClass`,
  `not_hasMonotoneScaledCovers_coNormalProd_cycleGraph_five`,
  `isMonotoneScaledCoverClass_cliqueFreeGraphClass_two`.
-  and lines 281–292: `HasConstantScaledCovers`,
  `IsConstantScaledCoverClass`, `cliqueNum_le_mul_fractionalCliqueFreeCover`,
  `cliqueNum_le_fractionalChromaticNumber_and_le_chromaticNumber`,
  `IsPerfect.fractionalChromaticNumber_eq_cliqueNum`,
  `fractionalChromaticNumber_eq_cliqueNum_of_hasConstantScaledCovers`,
  `completeGraphClass`, `bipartiteGraphClass`, `perfectGraphClass`,
  `completeGraphClass_subset_perfectGraphClass`, `bipartiteGraphClass_subset_perfectGraphClass`,
  `hasConstantScaledCovers_of_colorable_cliqueNum`, `hasConstantScaledCovers_of_isPerfect`,
  `isConstantScaledCoverClass_completeGraphClass`,
  `isConstantScaledCoverClass_bipartiteGraphClass`,
  `isConstantScaledCoverClass_perfectGraphClass`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped SimpleGraph

namespace Papers.arxiv_2012_11052

/-! ### 1. Co-Normal (Disjunctive) Graph Product and Vertex-Transitivity -/

section CoNormalProd

/-- The co-normal (disjunctive) product $G * H$ of two simple graphs `G` and `H`: two pairs
`(u₁, v₁)` and `(u₂, v₂)` are adjacent if and only if `u₁` is adjacent to `u₂` in `G` or `v₁` is
adjacent to `v₂` in `H`. -/
def coNormalProd {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj p q := G.Adj p.1 q.1 ∨ H.Adj p.2 q.2
  symm := ⟨fun _ _ h ↦ h.imp G.adj_symm H.adj_symm⟩
  loopless := ⟨fun p h ↦ h.elim (G.loopless.irrefl p.1) (H.loopless.irrefl p.2)⟩
theorem coNormalProd_def {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    coNormalProd G H =
      { Adj := fun p q ↦ G.Adj p.1 q.1 ∨ H.Adj p.2 q.2
        symm := ⟨fun _ _ h ↦ h.imp G.adj_symm H.adj_symm⟩
        loopless := ⟨fun p h ↦ h.elim (G.loopless.irrefl p.1) (H.loopless.irrefl p.2)⟩ } := rfl
@[simp, grind =] theorem coNormalProd_adj {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {p q : V × W} : (coNormalProd G H).Adj p q ↔ G.Adj p.1 q.1 ∨ H.Adj p.2 q.2 := Iff.rfl

instance instDecidableRelCoNormalProdAdj {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (coNormalProd G H).Adj :=
  fun p q ↦ inferInstanceAs (Decidable (G.Adj p.1 q.1 ∨ H.Adj p.2 q.2))

/-- De Morgan duality between the co-normal product and the strong product:
`(coNormalProd G H)ᶜ = Gᶜ ⊠ Hᶜ`. -/
theorem compl_coNormalProd_eq_strongProd_compl {V W : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W) : (coNormalProd G H)ᶜ = Gᶜ ⊠ Hᶜ := by
  ext p q
  simp only [SimpleGraph.compl_adj, coNormalProd_adj, SimpleGraph.strongProd_adj, not_or]
  refine ⟨fun ⟨hne, h1, h2⟩ ↦ ⟨hne, ?_, ?_⟩, fun ⟨hne, h1, h2⟩ ↦ ⟨hne, ?_, ?_⟩⟩
  · exact (em (p.1 = q.1)).imp id fun hne1 ↦ ⟨hne1, h1⟩
  · exact (em (p.2 = q.2)).imp id fun hne2 ↦ ⟨hne2, h2⟩
  · exact h1.elim (fun heq ↦ heq ▸ G.loopless.irrefl p.1) And.right
  · exact h2.elim (fun heq ↦ heq ▸ H.loopless.irrefl p.2) And.right

theorem coNormalProd_eq_compl_strongProd_compl {V W : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W) : coNormalProd G H = (Gᶜ ⊠ Hᶜ)ᶜ := by
  rw [← compl_coNormalProd_eq_strongProd_compl, compl_compl]

/-- Congruence isomorphism for `coNormalProd`. -/
@[simps!, simps toEquiv] def Iso.coNormalProdCongr {V V' W W' : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {H : SimpleGraph W} {H' : SimpleGraph W'}
    (e₁ : G ≃g G') (e₂ : H ≃g H') : coNormalProd G H ≃g coNormalProd G' H' where
  toEquiv := e₁.toEquiv.prodCongr e₂.toEquiv
  map_rel_iff' {p q} := by simp [e₁.map_rel_iff, e₂.map_rel_iff]

/-- Commutativity isomorphism for `coNormalProd`. -/
@[simps!, simps toEquiv] def Iso.coNormalProdComm {V W : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W) : coNormalProd G H ≃g coNormalProd H G where
  toEquiv := Equiv.prodComm V W
  map_rel_iff' := by simp [or_comm]

/-- Associativity isomorphism for `coNormalProd`. -/
@[simps!, simps toEquiv] def Iso.coNormalProdAssoc {U V W : Type*} (G : SimpleGraph U)
    (H : SimpleGraph V) (I : SimpleGraph W) :
    coNormalProd (coNormalProd G H) I ≃g coNormalProd G (coNormalProd H I) where
  toEquiv := Equiv.prodAssoc U V W
  map_rel_iff' := by simp [or_assoc]

/-- The co-normal product of two vertex-transitive simple graphs is vertex-transitive. -/
theorem coNormalProd_isVertexTransitive {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsVertexTransitive) (hH : H.IsVertexTransitive) :
    (coNormalProd G H).IsVertexTransitive := fun p q ↦ by
  obtain ⟨φ₁, hφ₁⟩ := hG p.1 q.1
  obtain ⟨φ₂, hφ₂⟩ := hH p.2 q.2
  exact ⟨Iso.coNormalProdCongr φ₁ φ₂, Prod.ext hφ₁ hφ₂⟩

/-- Every cycle graph `SimpleGraph.cycleGraph n` is vertex-transitive via modular translation. -/
theorem cycleGraph_isVertexTransitive (n : ℕ) : (SimpleGraph.cycleGraph n).IsVertexTransitive := by
  match n with
  | 0 => intro u; exact u.elim0
  | 1 => intro u v; exact ⟨SimpleGraph.Iso.refl, Subsingleton.elim u v⟩
  | m + 2 =>
    intro u v
    let d : Fin (m + 2) := v - u
    refine ⟨{ toEquiv := ⟨(· + d), (· - d), fun x ↦ add_sub_cancel_right x d,
      fun x ↦ sub_add_cancel x d⟩, map_rel_iff' := ?_ }, add_sub_cancel u v⟩
    intro a b
    change (a + d) - (b + d) = 1 ∨ (b + d) - (a + d) = 1 ↔ a - b = 1 ∨ b - a = 1
    simp only [add_sub_add_right_eq_sub]

theorem cycleGraph_five_isVertexTransitive : (SimpleGraph.cycleGraph 5).IsVertexTransitive :=
  cycleGraph_isVertexTransitive 5

theorem coNormalProd_cycleGraph_five_isVertexTransitive :
    (coNormalProd (SimpleGraph.cycleGraph 5) (SimpleGraph.cycleGraph 5)).IsVertexTransitive :=
  coNormalProd_isVertexTransitive cycleGraph_five_isVertexTransitive
    cycleGraph_five_isVertexTransitive

end CoNormalProd

/-! ### 2. Structural Fiber Analysis and Bosica's Tuple on $C_5 * C_5$ -/

section CycleFiveCoNormalSquare

private abbrev c5Graph : SimpleGraph (Fin 5) := SimpleGraph.cycleGraph 5
private abbrev c5CoNormalSq : SimpleGraph (Fin 5 × Fin 5) := coNormalProd c5Graph c5Graph

private def prodFiber (S : Finset (Fin 5 × Fin 5)) (u : Fin 5) : Finset (Fin 5) :=
  Finset.univ.filter fun v ↦ (u, v) ∈ S

@[simp] private lemma mem_prodFiber_iff {S : Finset (Fin 5 × Fin 5)} {u v : Fin 5} :
    v ∈ prodFiber S u ↔ (u, v) ∈ S := by simp [prodFiber]

private lemma card_eq_sum_prodFiber (S : Finset (Fin 5 × Fin 5)) :
    S.card = ∑ u : Fin 5, (prodFiber S u).card := by
  have hS : S = Finset.univ.filter (· ∈ S) := by ext p; simp
  conv_lhs => rw [hS]
  rw [Finset.card_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun u _ ↦
    (Finset.card_filter (fun v : Fin 5 ↦ (u, v) ∈ S) Finset.univ).symm

private lemma sum_fin_five_shift {M : Type*} [AddCommMonoid M] (f : Fin 5 → M) (u₀ : Fin 5) :
    (∑ u : Fin 5, f u) = f u₀ + f (u₀ + 1) + f (u₀ + 2) + f (u₀ + 3) + f (u₀ + 4) := by
  let e : Fin 5 ≃ Fin 5 :=
    ⟨(u₀ + ·), (-u₀ + ·), fun x ↦ neg_add_cancel_left u₀ x, fun x ↦ add_neg_cancel_left u₀ x⟩
  rw [← Equiv.sum_comp e, Fin.sum_univ_five]
  change f (u₀ + 0) + f (u₀ + 1) + f (u₀ + 2) + f (u₀ + 3) + f (u₀ + 4) = _
  rw [add_zero]

private lemma c5_not_triangle :
    ∀ a b c : Fin 5, c5Graph.Adj a b → c5Graph.Adj b c → ¬ c5Graph.Adj a c := by decide

private lemma c5_adj_iff_shifts :
    ∀ a b : Fin 5, c5Graph.Adj a b ↔ b = a + 1 ∨ b = a + 4 := by decide

private lemma c5_not_adj_iff_shifts :
    ∀ a b : Fin 5, a ≠ b ∧ ¬ c5Graph.Adj a b ↔ b = a + 2 ∨ b = a + 3 := by decide

private lemma c5_only_two_nonadj :
    ∀ c₁ c₂ d : Fin 5, c₁ ≠ c₂ → ¬ c5Graph.Adj c₁ c₂ → ¬ c5Graph.Adj c₁ d →
      ¬ c5Graph.Adj c₂ d → d = c₁ ∨ d = c₂ := by decide

private lemma c5_nonadj_pair_symm :
    ∀ u₁ u₂ : Fin 5, u₁ ≠ u₂ → ¬ c5Graph.Adj u₁ u₂ → u₂ = u₁ + 2 ∨ u₁ = u₂ + 2 := by decide

private lemma c5_shift_facts : ∀ u : Fin 5,
    c5Graph.Adj u (u + 1) ∧ c5Graph.Adj u (u + 4) ∧
    c5Graph.Adj (u + 1) (u + 2) ∧ c5Graph.Adj (u + 2) (u + 3) ∧
    c5Graph.Adj (u + 3) (u + 4) ∧ c5Graph.Adj (u + 4) u ∧
    u ≠ u + 1 ∧ u ≠ u + 2 ∧ u ≠ u + 3 ∧ u ≠ u + 4 ∧
    u + 1 ≠ u + 2 ∧ u + 1 ≠ u + 3 ∧ u + 1 ≠ u + 4 ∧
    u + 2 ≠ u + 3 ∧ u + 2 ≠ u + 4 ∧ u + 3 ≠ u + 4 ∧
    ¬ c5Graph.Adj u (u + 2) ∧ ¬ c5Graph.Adj u (u + 3) ∧
    ¬ c5Graph.Adj (u + 1) (u + 4) ∧ ¬ c5Graph.Adj (u + 4) (u + 1) := by decide

private lemma c5_indep_card_le_two {T : Finset (Fin 5)}
    (hT : c5Graph.IsIndepSet (T : Set (Fin 5))) : T.card ≤ 2 := by
  have hstep (i : Fin 5) : (if i ∈ T then 1 else 0) + (if i + 1 ∈ T then 1 else 0) ≤ 1 := by
    by_cases hi : i ∈ T <;> by_cases hi1 : i + 1 ∈ T <;> simp only [hi, hi1, ↓reduceIte]
    · exact False.elim (hT hi hi1 (c5_shift_facts i).2.2.2.2.2.2.1 (c5_shift_facts i).1)
    · omega
    · omega
    · omega
  have hsum : (∑ i : Fin 5, ((if i ∈ T then 1 else 0) + (if i + 1 ∈ T then 1 else 0))) ≤ 5 :=
    (Finset.sum_le_sum fun i _ ↦ hstep i).trans (by simp)
  rw [Finset.sum_add_distrib] at hsum
  have h1 : (∑ i : Fin 5, if i ∈ T then 1 else 0) = T.card := by simp [Finset.sum_ite_mem]
  let e : Fin 5 ≃ Fin 5 :=
    ⟨(· + 1), (· - 1), fun x ↦ add_sub_cancel_right x 1, fun x ↦ sub_add_cancel x 1⟩
  have h2 : (∑ i : Fin 5, if i + 1 ∈ T then 1 else 0) = T.card :=
    (Equiv.sum_comp e fun i ↦ if i ∈ T then 1 else 0).trans h1
  omega

private lemma exists_adj_of_not_isIndepSet {T : Finset (Fin 5)}
    (h : ¬ c5Graph.IsIndepSet (T : Set (Fin 5))) :
    ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ c5Graph.Adj a b := by
  simp only [SimpleGraph.IsIndepSet, Set.Pairwise, Finset.mem_coe, not_forall, Classical.not_not]
    at h
  obtain ⟨a, ha, b, hb, hne, hadj⟩ := h
  exact ⟨a, ha, b, hb, hne, hadj⟩

private lemma not_mem_two_clique {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (hS : G.CliqueFreeOn (S : Set V) 2) {p₁ p₂ : V}
    (hm₁ : p₁ ∈ S) (hm₂ : p₂ ∈ S) (h12 : G.Adj p₁ p₂) : False := by
  classical
  refine hS (t := {p₁, p₂}) ?_ ⟨?_, Finset.card_pair (G.ne_of_adj h12)⟩
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · rw [Finset.coe_pair]; exact SimpleGraph.isClique_pair.mpr fun _ ↦ h12

private lemma not_mem_three_clique {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (hS : G.CliqueFreeOn (S : Set V) 3) {p₁ p₂ p₃ : V}
    (hm₁ : p₁ ∈ S) (hm₂ : p₂ ∈ S) (hm₃ : p₃ ∈ S)
    (h12 : G.Adj p₁ p₂) (h13 : G.Adj p₁ p₃) (h23 : G.Adj p₂ p₃) : False := by
  classical
  let t : Finset V := {p₁, p₂, p₃}
  have ht_sub : (t : Set V) ⊆ (S : Set V) := fun x hx ↦ by
    simp only [t, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have ht_card : t.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair (G.ne_of_adj h23)]
    simp [G.ne_of_adj h12, G.ne_of_adj h13]
  have ht_cl : G.IsClique (t : Set V) := fun x hx y hy hxy ↦ by
    have := h12.symm; have := h13.symm; have := h23.symm
    simp only [t, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all
  exact hS ht_sub ⟨ht_cl, ht_card⟩

private lemma not_mem_four_clique {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (hS : G.CliqueFreeOn (S : Set V) 4) {p₁ p₂ p₃ p₄ : V}
    (hm₁ : p₁ ∈ S) (hm₂ : p₂ ∈ S) (hm₃ : p₃ ∈ S) (hm₄ : p₄ ∈ S)
    (h12 : G.Adj p₁ p₂) (h13 : G.Adj p₁ p₃) (h14 : G.Adj p₁ p₄)
    (h23 : G.Adj p₂ p₃) (h24 : G.Adj p₂ p₄) (h34 : G.Adj p₃ p₄) : False := by
  classical
  let t : Finset V := {p₁, p₂, p₃, p₄}
  have ht_sub : (t : Set V) ⊆ (S : Set V) := fun x hx ↦ by
    simp only [t, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have ht_card : t.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_pair (G.ne_of_adj h34)]
    · simp [G.ne_of_adj h23, G.ne_of_adj h24]
    · simp [G.ne_of_adj h12, G.ne_of_adj h13, G.ne_of_adj h14]
  have ht_cl : G.IsClique (t : Set V) := fun x hx y hy hxy ↦ by
    have := h12.symm; have := h13.symm; have := h14.symm
    have := h23.symm; have := h24.symm; have := h34.symm
    simp only [t, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> simp_all
  exact hS ht_sub ⟨ht_cl, ht_card⟩

private lemma c5_clique_card_le_two {T : Finset (Fin 5)}
    (hT : c5Graph.IsClique (T : Set (Fin 5))) : T.card ≤ 2 := by
  by_contra! hgt
  obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq hgt
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp htcard
  have hmem := Finset.coe_subset.mpr hts
  exact c5_not_triangle a b c
    (hT (hmem (Finset.mem_coe.mpr (by simp))) (hmem (Finset.mem_coe.mpr (by simp))) hab)
    (hT (hmem (Finset.mem_coe.mpr (by simp))) (hmem (Finset.mem_coe.mpr (by simp))) hbc)
    (hT (hmem (Finset.mem_coe.mpr (by simp))) (hmem (Finset.mem_coe.mpr (by simp))) hac)

private lemma prodFiber_isClique_of_isClique {Q : Finset (Fin 5 × Fin 5)}
    (hQ : c5CoNormalSq.IsClique (Q : Set (Fin 5 × Fin 5))) (u : Fin 5) :
    c5Graph.IsClique (prodFiber Q u : Set (Fin 5)) := by
  intro v₁ hv₁ v₂ hv₂ hne
  exact (hQ (mem_prodFiber_iff.mp hv₁) (mem_prodFiber_iff.mp hv₂)
    (fun h ↦ hne (Prod.mk.inj h).2)).resolve_left (c5Graph.loopless.irrefl u)

private lemma prodFiber_empty_of_card_two_of_not_adj {Q : Finset (Fin 5 × Fin 5)}
    (hQ : c5CoNormalSq.IsClique (Q : Set (Fin 5 × Fin 5))) {u u' : Fin 5}
    (hc : (prodFiber Q u).card = 2) (hne : u ≠ u') (hnadj : ¬ c5Graph.Adj u u') :
    prodFiber Q u' = ∅ := by
  obtain ⟨v₁, v₂, hvne, hfib⟩ := Finset.card_eq_two.mp hc
  have hv₁ : (u, v₁) ∈ Q := mem_prodFiber_iff.mp (by rw [hfib]; simp)
  have hv₂ : (u, v₂) ∈ Q := mem_prodFiber_iff.mp (by rw [hfib]; simp)
  have hadj₁₂ : c5Graph.Adj v₁ v₂ :=
    (prodFiber_isClique_of_isClique hQ u) (by rw [hfib]; simp) (by rw [hfib]; simp) hvne
  refine Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_
  have hwQ : (u', w) ∈ Q := mem_prodFiber_iff.mp hw
  have hadj₁w : c5Graph.Adj v₁ w :=
    (hQ hv₁ hwQ (fun h ↦ hne (Prod.mk.inj h).1)).resolve_left hnadj
  have hadj₂w : c5Graph.Adj v₂ w :=
    (hQ hv₂ hwQ (fun h ↦ hne (Prod.mk.inj h).1)).resolve_left hnadj
  exact c5_not_triangle v₁ w v₂ hadj₁w hadj₂w.symm hadj₁₂

private lemma c5CoNormalSq_clique_card_le_four_of_fiber_two {Q : Finset (Fin 5 × Fin 5)}
    (hQ : c5CoNormalSq.IsClique (Q : Set (Fin 5 × Fin 5))) {u₀ : Fin 5}
    (hc : (prodFiber Q u₀).card = 2) : Q.card ≤ 4 := by
  have hle (u : Fin 5) : (prodFiber Q u).card ≤ 2 :=
    c5_clique_card_le_two (prodFiber_isClique_of_isClique hQ u)
  have hf := c5_shift_facts u₀
  have h2 : (prodFiber Q (u₀ + 2)).card = 0 := Finset.card_eq_zero.mpr
    (prodFiber_empty_of_card_two_of_not_adj hQ hc
      hf.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have h3 : (prodFiber Q (u₀ + 3)).card = 0 := Finset.card_eq_zero.mpr
    (prodFiber_empty_of_card_two_of_not_adj hQ hc
      hf.2.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have h14 : (prodFiber Q (u₀ + 1)).card + (prodFiber Q (u₀ + 4)).card ≤ 2 := by
    have hc1 := hle (u₀ + 1); have hc4 := hle (u₀ + 4)
    by_cases h1eq : (prodFiber Q (u₀ + 1)).card = 2
    · have h4zero : (prodFiber Q (u₀ + 4)).card = 0 := Finset.card_eq_zero.mpr
        (prodFiber_empty_of_card_two_of_not_adj hQ h1eq hf.2.2.2.2.2.2.2.2.2.2.2.2.1
          hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      omega
    · by_cases h4eq : (prodFiber Q (u₀ + 4)).card = 2
      · have h1zero : (prodFiber Q (u₀ + 1)).card = 0 := Finset.card_eq_zero.mpr
          (prodFiber_empty_of_card_two_of_not_adj hQ h4eq hf.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
            hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
        omega
      · omega
  rw [card_eq_sum_prodFiber, sum_fin_five_shift (fun u ↦ (prodFiber Q u).card) u₀]
  omega

private def diagClique (j : Fin 5) : Finset (Fin 5 × Fin 5) :=
  Finset.univ.image fun i : Fin 5 ↦ (i, j + 2 * i)

private lemma mem_diagClique_iff {j : Fin 5} {p : Fin 5 × Fin 5} :
    p ∈ diagClique j ↔ p.2 - 2 * p.1 = j := by
  simp only [diagClique, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hj ↦ ⟨p.1, Prod.ext rfl ?_⟩⟩
  · rw [← hi]; exact add_sub_cancel_right j (2 * i)
  · rw [← hj, sub_add_cancel]

private lemma diagClique_isNClique (j : Fin 5) : c5CoNormalSq.IsNClique 5 (diagClique j) := by
  have hadj_aux : ∀ i₁ i₂ : Fin 5, i₁ ≠ i₂ →
      c5Graph.Adj i₁ i₂ ∨ c5Graph.Adj (2 * i₁) (2 * i₂) := by decide
  refine ⟨fun p hp q hq hne ↦ ?_, ?_⟩
  · simp only [Finset.mem_coe, diagClique, Finset.mem_image, Finset.mem_univ, true_and] at hp hq
    obtain ⟨i₁, rfl⟩ := hp; obtain ⟨i₂, rfl⟩ := hq
    have hi : i₁ ≠ i₂ := fun h ↦ hne (congrArg (fun i ↦ (i, j + 2 * i)) h)
    rcases hadj_aux i₁ i₂ hi with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by simpa [SimpleGraph.cycleGraph_adj] using h2)
  · rw [diagClique, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]; simp

/-- The clique number of `coNormalProd (SimpleGraph.cycleGraph 5) (SimpleGraph.cycleGraph 5)` is
`5`. -/
@[simp] theorem cliqueNum_coNormalProd_cycleGraph_five :
    (coNormalProd (SimpleGraph.cycleGraph 5) (SimpleGraph.cycleGraph 5)).cliqueNum = 5 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨Q, hQ⟩ := c5CoNormalSq.exists_isNClique_cliqueNum
    rw [← hQ.card_eq]
    by_cases hex : ∃ u₀ : Fin 5, (prodFiber Q u₀).card = 2
    · obtain ⟨u₀, hu₀⟩ := hex
      exact (c5CoNormalSq_clique_card_le_four_of_fiber_two hQ.isClique hu₀).trans (by omega)
    · push Not at hex
      have hle1 (u : Fin 5) : (prodFiber Q u).card ≤ 1 := by
        have hle2 := c5_clique_card_le_two (prodFiber_isClique_of_isClique hQ.isClique u)
        have hne2 := hex u; omega
      rw [card_eq_sum_prodFiber]
      exact (Finset.sum_le_sum fun u _ ↦ hle1 u).trans (by simp)
  · exact (diagClique_isNClique 0).card_eq ▸ (diagClique_isNClique 0).isClique.card_le_cliqueNum

/-- For $k = 1$, the maximum independent set in $C_5 * C_5$ has size `4`. -/
theorem maxCliqueFreeCard_one_coNormalProd_cycleGraph_five :
    maxCliqueFreeCard 1 (coNormalProd (SimpleGraph.cycleGraph 5) (SimpleGraph.cycleGraph 5)) =
      4 := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun S hS ↦ ?_
    rw [mem_classSubgraphs_iff, inGraphClass_cliqueFreeGraphClass_induce_iff] at hS
    have hfib_indep (u : Fin 5) : c5Graph.IsIndepSet (prodFiber S u : Set (Fin 5)) :=
      fun v₁ hv₁ v₂ hv₂ _ hadj ↦
        not_mem_two_clique hS (mem_prodFiber_iff.mp hv₁) (mem_prodFiber_iff.mp hv₂) (Or.inr hadj)
    let U : Finset (Fin 5) := Finset.univ.filter fun u ↦ (prodFiber S u).Nonempty
    have hU_indep : c5Graph.IsIndepSet (U : Set (Fin 5)) := by
      intro u₁ hu₁ u₂ hu₂ _ hadj
      obtain ⟨v₁, hv₁⟩ := (Finset.mem_filter.mp hu₁).2
      obtain ⟨v₂, hv₂⟩ := (Finset.mem_filter.mp hu₂).2
      exact not_mem_two_clique hS (mem_prodFiber_iff.mp hv₁) (mem_prodFiber_iff.mp hv₂)
        (Or.inl hadj)
    have hU_card : U.card ≤ 2 := c5_indep_card_le_two hU_indep
    rw [card_eq_sum_prodFiber, ← Finset.sum_subset (Finset.subset_univ U)]
    · exact (Finset.sum_le_sum fun u _ ↦ c5_indep_card_le_two (hfib_indep u)).trans
        (by simp only [Finset.sum_const, smul_eq_mul]; omega)
    · intro u _ hu
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.not_nonempty_iff_eq_empty] at hu
      simp [hu]
  · let S₁ : Finset (Fin 5 × Fin 5) := ({0, 2} : Finset (Fin 5)) ×ˢ ({0, 2} : Finset (Fin 5))
    have h02 : ∀ a ∈ ({0, 2} : Finset (Fin 5)), ∀ b ∈ ({0, 2} : Finset (Fin 5)),
        ¬ c5Graph.Adj a b := by decide
    have hS₁ : S₁ ∈ classSubgraphs (cliqueFreeGraphClass 1) c5CoNormalSq := by
      rw [mem_classSubgraphs_iff, inGraphClass_cliqueFreeGraphClass_induce_iff]
      intro t ht hcl
      obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hcl.card_eq
      have hsub := Finset.coe_subset.mp ht
      have hp := Finset.mem_product.mp (hsub (by simp : p ∈ ({p, q} : Finset _)))
      have hq := Finset.mem_product.mp (hsub (by simp : q ∈ ({p, q} : Finset _)))
      rcases hcl.isClique (by simp) (by simp) hpq with h1 | h2
      · exact h02 p.1 hp.1 q.1 hq.1 h1
      · exact h02 p.2 hp.2 q.2 hq.2 h2
    have hcard : S₁.card = 4 := by decide
    exact hcard ▸ card_le_maxCliqueFreeCard hS₁

/-- For $k = 2$, the maximum $K_3$-free induced subgraph in $C_5 * C_5$ has size `10`. -/
@[simp] theorem maxCliqueFreeCard_two_coNormalProd_cycleGraph_five :
    maxCliqueFreeCard 2 (coNormalProd (SimpleGraph.cycleGraph 5) (SimpleGraph.cycleGraph 5)) =
      10 := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun S hS ↦ ?_
    rw [mem_classSubgraphs_iff, inGraphClass_cliqueFreeGraphClass_induce_iff] at hS
    have hno_edge_adj {u u' : Fin 5} (hne : ¬ c5Graph.IsIndepSet (prodFiber S u : Set (Fin 5)))
        (hadj : c5Graph.Adj u u') : prodFiber S u' = ∅ := by
      obtain ⟨v₁, hv₁, v₂, hv₂, _, hadj_v⟩ := exists_adj_of_not_isIndepSet hne
      exact Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦
        not_mem_three_clique hS (mem_prodFiber_iff.mp hv₁) (mem_prodFiber_iff.mp hv₂)
          (mem_prodFiber_iff.mp hw) (Or.inr hadj_v) (Or.inl hadj) (Or.inl hadj)
    let E : Finset (Fin 5) :=
      Finset.univ.filter fun u ↦ ¬ c5Graph.IsIndepSet (prodFiber S u : Set (Fin 5))
    have hE_indep : c5Graph.IsIndepSet (E : Set (Fin 5)) := by
      intro u₁ hu₁ u₂ hu₂ _ hadj
      have hem := hno_edge_adj (Finset.mem_filter.mp hu₁).2 hadj
      exact (Finset.mem_filter.mp hu₂).2 (by simp [hem])
    have hE_le : E.card ≤ 2 := c5_indep_card_le_two hE_indep
    have hcard_notE {u : Fin 5} (hu : u ∉ E) : (prodFiber S u).card ≤ 2 := by
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Classical.not_not] at hu
      exact c5_indep_card_le_two hu
    rcases Nat.lt_trichotomy E.card 1 with h0 | h1 | h2
    · have hE0 : E = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [card_eq_sum_prodFiber]
      exact (Finset.sum_le_sum fun u _ ↦ hcard_notE (by simp [hE0])).trans (by simp)
    · obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp h1
      have hmem₀ : u₀ ∈ E := by rw [hu₀]; simp
      have hf := c5_shift_facts u₀
      have hc0 : (prodFiber S u₀).card ≤ 5 := (prodFiber S u₀).card_le_univ
      have hc1 : (prodFiber S (u₀ + 1)).card = 0 :=
        Finset.card_eq_zero.mpr (hno_edge_adj (Finset.mem_filter.mp hmem₀).2 hf.1)
      have hc4 : (prodFiber S (u₀ + 4)).card = 0 :=
        Finset.card_eq_zero.mpr (hno_edge_adj (Finset.mem_filter.mp hmem₀).2 hf.2.1)
      have hc2 : (prodFiber S (u₀ + 2)).card ≤ 2 :=
        hcard_notE (by rw [hu₀, Finset.mem_singleton]; exact hf.2.2.2.2.2.2.2.1.symm)
      have hc3 : (prodFiber S (u₀ + 3)).card ≤ 2 :=
        hcard_notE (by rw [hu₀, Finset.mem_singleton]; exact hf.2.2.2.2.2.2.2.2.1.symm)
      rw [card_eq_sum_prodFiber, sum_fin_five_shift (fun u ↦ (prodFiber S u).card) u₀]
      omega
    · obtain ⟨u₁, u₂, hne12, hEeq⟩ := Finset.card_eq_two.mp (by omega : E.card = 2)
      have hu₁ : u₁ ∈ E := by rw [hEeq]; simp
      have hu₂ : u₂ ∈ E := by rw [hEeq]; simp
      have hnadj12 : ¬ c5Graph.Adj u₁ u₂ := hE_indep hu₁ hu₂ hne12
      have hdom : ∀ a b x : Fin 5, a ≠ b → ¬ c5Graph.Adj a b → x ≠ a → x ≠ b →
          c5Graph.Adj a x ∨ c5Graph.Adj b x := by decide
      rw [card_eq_sum_prodFiber, ← Finset.sum_subset (Finset.subset_univ E)]
      · rw [hEeq, Finset.sum_pair hne12]
        have hle1 : (prodFiber S u₁).card ≤ 5 := (prodFiber S u₁).card_le_univ
        have hle2 : (prodFiber S u₂).card ≤ 5 := (prodFiber S u₂).card_le_univ
        omega
      · intro x _ hx
        rw [hEeq, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        rcases hdom u₁ u₂ x hne12 hnadj12 hx.1 hx.2 with ha | hb
        · exact Finset.card_eq_zero.mpr (hno_edge_adj (Finset.mem_filter.mp hu₁).2 ha)
        · exact Finset.card_eq_zero.mpr (hno_edge_adj (Finset.mem_filter.mp hu₂).2 hb)
  · let S₂ : Finset (Fin 5 × Fin 5) := (Finset.univ : Finset (Fin 5)) ×ˢ ({0, 2} : Finset (Fin 5))
    have h02 : ∀ a ∈ ({0, 2} : Finset (Fin 5)), ∀ b ∈ ({0, 2} : Finset (Fin 5)),
        ¬ c5Graph.Adj a b := by decide
    have hS₂ : S₂ ∈ classSubgraphs (cliqueFreeGraphClass 2) c5CoNormalSq := by
      rw [mem_classSubgraphs_iff, inGraphClass_cliqueFreeGraphClass_induce_iff]
      intro t ht hcl
      obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.mp hcl.card_eq
      have hsub := Finset.coe_subset.mp ht
      have hp := Finset.mem_product.mp (hsub (by simp : p ∈ ({p, q, r} : Finset _)))
      have hq := Finset.mem_product.mp (hsub (by simp : q ∈ ({p, q, r} : Finset _)))
      have hr := Finset.mem_product.mp (hsub (by simp : r ∈ ({p, q, r} : Finset _)))
      have hadj_pq : c5Graph.Adj p.1 q.1 :=
        (hcl.isClique (by simp) (by simp) hpq).resolve_right (h02 p.2 hp.2 q.2 hq.2)
      have hadj_qr : c5Graph.Adj q.1 r.1 :=
        (hcl.isClique (by simp) (by simp) hqr).resolve_right (h02 q.2 hq.2 r.2 hr.2)
      have hadj_pr : c5Graph.Adj p.1 r.1 :=
        (hcl.isClique (by simp) (by simp) hpr).resolve_right (h02 p.2 hp.2 r.2 hr.2)
      exact c5_not_triangle p.1 q.1 r.1 hadj_pq hadj_qr hadj_pr
    have hcard : S₂.card = 10 := by decide
    exact hcard ▸ card_le_maxCliqueFreeCard hS₂

private lemma card_erase_le_four (x : Fin 5) {A : Finset (Fin 5)} (hx : x ∉ A) :
    A.card ≤ 4 :=
  (Finset.card_le_card (s := A) (t := Finset.univ.erase x) fun y hy ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ hx (heq ▸ hy), Finset.mem_univ y⟩).trans (by simp)

private lemma card_erase_two_le_three {x₁ x₂ : Fin 5} (hne : x₁ ≠ x₂) {A : Finset (Fin 5)}
    (hx₁ : x₁ ∉ A) (hx₂ : x₂ ∉ A) : A.card ≤ 3 := by
  have hsub : A ⊆ (Finset.univ.erase x₁).erase x₂ := fun y hy ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hx₂ (h ▸ hy),
      Finset.mem_erase.mpr ⟨fun h ↦ hx₁ (h ▸ hy), Finset.mem_univ y⟩⟩
  have hc : ((Finset.univ.erase x₁).erase x₂).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  exact (Finset.card_le_card hsub).trans hc.le

private lemma card_add_card_le_eight_of_two_forbidden {A B : Finset (Fin 5)}
    {a₁ a₂ b₁ b₂ : Fin 5} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
    (h1 : ¬ (a₁ ∈ A ∧ b₁ ∈ B)) (h2 : ¬ (a₂ ∈ A ∧ b₂ ∈ B)) :
    A.card + B.card ≤ 8 := by
  have hA5 : A.card ≤ 5 := A.card_le_univ
  have hB5 : B.card ≤ 5 := B.card_le_univ
  rw [not_and_or] at h1 h2
  rcases h1 with ha₁ | hb₁ <;> rcases h2 with ha₂ | hb₂
  · have := card_erase_two_le_three ha ha₁ ha₂; omega
  · have := card_erase_le_four a₁ ha₁; have := card_erase_le_four b₂ hb₂; omega
  · have := card_erase_le_four b₁ hb₁; have := card_erase_le_four a₂ ha₂; omega
  · have := card_erase_two_le_three hb hb₁ hb₂; omega

private lemma four_fiber_bound_k_three {A B C D : Finset (Fin 5)}
    (hC : c5Graph.IsIndepSet (C : Set (Fin 5)))
    (hD : c5Graph.IsIndepSet (D : Set (Fin 5)))
    (hforb : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ d ∈ D,
      ¬ (c5Graph.Adj a c ∧ c5Graph.Adj a b ∧ c5Graph.Adj b d)) :
    A.card + B.card + C.card + D.card ≤ 12 := by
  have hCc : C.card ≤ 2 := c5_indep_card_le_two hC
  have hDc : D.card ≤ 2 := c5_indep_card_le_two hD
  have hAc : A.card ≤ 5 := A.card_le_univ
  have hBc : B.card ≤ 5 := B.card_le_univ
  have hmiss {a b c d : Fin 5} (hc : c ∈ C) (hd : d ∈ D)
      (hac : c5Graph.Adj a c) (hab : c5Graph.Adj a b) (hbd : c5Graph.Adj b d) :
      ¬ (a ∈ A ∧ b ∈ B) :=
    fun ⟨ha, hb⟩ ↦ hforb a ha b hb c hc d hd ⟨hac, hab, hbd⟩
  by_cases hadjCD : ∃ c ∈ C, ∃ d ∈ D, c5Graph.Adj c d
  · obtain ⟨c, hc, d, hd, hcd⟩ := hadjCD
    have hf := c5_shift_facts c
    rcases (c5_adj_iff_shifts c d).mp hcd with rfl | rfl
    · have hAB : A.card + B.card ≤ 8 :=
        card_add_card_le_eight_of_two_forbidden (a₁ := c + 4) (a₂ := c + 1)
          (b₁ := c) (b₂ := c + 2) hf.2.2.2.2.2.2.2.2.2.2.2.2.1.symm hf.2.2.2.2.2.2.2.1
          (hmiss hc hd hf.2.2.2.2.2.1 hf.2.2.2.2.2.1 hf.1)
          (hmiss hc hd hf.1.symm hf.2.2.1 hf.2.2.1.symm)
      omega
    · have hAB : A.card + B.card ≤ 8 :=
        card_add_card_le_eight_of_two_forbidden (a₁ := c + 1) (a₂ := c + 4)
          (b₁ := c) (b₂ := c + 3) hf.2.2.2.2.2.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.1
          (hmiss hc hd hf.1.symm hf.1.symm hf.2.1)
          (hmiss hc hd hf.2.2.2.2.2.1 hf.2.2.2.2.1.symm hf.2.2.2.2.1)
      omega
  · push Not at hadjCD
    by_cases hCD2 : C.card + D.card ≤ 2
    · omega
    · by_cases hCD3 : C.card + D.card = 3
      · have hex_ne : ∃ c ∈ C, ∃ d ∈ D, c ≠ d := by
          by_cases hC2 : C.card = 2
          · obtain ⟨d, rfl⟩ := Finset.card_eq_one.mp (by omega : D.card = 1)
            obtain ⟨c₁, c₂, hne, hCeq⟩ := Finset.card_eq_two.mp hC2
            by_cases hc₁d : c₁ = d
            · exact ⟨c₂, by rw [hCeq]; simp, d, by simp, hc₁d ▸ hne.symm⟩
            · exact ⟨c₁, by rw [hCeq]; simp, d, by simp, hc₁d⟩
          · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp (by omega : C.card = 1)
            obtain ⟨d₁, d₂, hne, hDeq⟩ := Finset.card_eq_two.mp (by omega : D.card = 2)
            by_cases hcd₁ : c = d₁
            · exact ⟨c, by simp, d₂, by rw [hDeq]; simp, hcd₁ ▸ hne⟩
            · exact ⟨c, by simp, d₁, by rw [hDeq]; simp, hcd₁⟩
        obtain ⟨c, hc, d, hd, hne_cd⟩ := hex_ne
        have hf := c5_shift_facts c
        have hAB9 : A.card + B.card ≤ 9 := by
          rcases (c5_not_adj_iff_shifts c d).mp ⟨hne_cd, hadjCD c hc d hd⟩ with rfl | rfl
          · rcases not_and_or.mp
              (hmiss hc hd hf.2.2.2.2.2.1 hf.2.2.2.2.1.symm hf.2.2.2.1.symm) with ha | hb
            · have := card_erase_le_four _ ha; omega
            · have := card_erase_le_four _ hb; omega
          · rcases not_and_or.mp (hmiss hc hd hf.1.symm hf.2.2.1 hf.2.2.2.1) with ha | hb
            · have := card_erase_le_four _ ha; omega
            · have := card_erase_le_four _ hb; omega
        omega
      · obtain ⟨c₁, c₂, hne_c, hCeq⟩ := Finset.card_eq_two.mp (by omega : C.card = 2)
        have hc₁ : c₁ ∈ C := by rw [hCeq]; simp
        have hc₂ : c₂ ∈ C := by rw [hCeq]; simp
        have hnadj_c : ¬ c5Graph.Adj c₁ c₂ := hC hc₁ hc₂ hne_c
        have hsubDC : D ⊆ C := fun d hd ↦ by
          rw [hCeq, Finset.mem_insert, Finset.mem_singleton]
          exact c5_only_two_nonadj c₁ c₂ d hne_c hnadj_c (hadjCD c₁ hc₁ d hd) (hadjCD c₂ hc₂ d hd)
        have hDC : D = C := Finset.eq_of_subset_of_card_le hsubDC (by omega)
        have hd₁ : c₁ ∈ D := hDC ▸ hc₁
        have hd₂ : c₂ ∈ D := hDC ▸ hc₂
        rcases c5_nonadj_pair_symm c₁ c₂ hne_c hnadj_c with rfl | rfl
        · have hf := c5_shift_facts c₁
          have hAB : A.card + B.card ≤ 8 :=
            card_add_card_le_eight_of_two_forbidden (a₁ := c₁ + 4) (a₂ := c₁ + 3)
              (b₁ := c₁ + 3) (b₂ := c₁ + 4)
              hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              (hmiss hc₁ hd₂ hf.2.2.2.2.2.1 hf.2.2.2.2.1.symm hf.2.2.2.1.symm)
              (hmiss hc₂ hd₁ hf.2.2.2.1.symm hf.2.2.2.2.1 hf.2.2.2.2.2.1)
          omega
        · have hf := c5_shift_facts c₂
          have hAB : A.card + B.card ≤ 8 :=
            card_add_card_le_eight_of_two_forbidden (a₁ := c₂ + 4) (a₂ := c₂ + 3)
              (b₁ := c₂ + 3) (b₂ := c₂ + 4)
              hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              (hmiss hc₂ hd₁ hf.2.2.2.2.2.1 hf.2.2.2.2.1.symm hf.2.2.2.1.symm)
              (hmiss hc₁ hd₂ hf.2.2.2.1.symm hf.2.2.2.2.1 hf.2.2.2.2.2.1)
          omega

private def witnessKThree : Finset (Fin 5 × Fin 5) :=
  (({0} : Finset (Fin 5)) ×ˢ Finset.univ) ∪
  (({1} : Finset (Fin 5)) ×ˢ ({0, 2} : Finset (Fin 5))) ∪
  (({2} : Finset (Fin 5)) ×ˢ Finset.univ) ∪
  (({3} : Finset (Fin 5)) ×ˢ ({0} : Finset (Fin 5))) ∪
  (({4} : Finset (Fin 5)) ×ˢ ({0} : Finset (Fin 5)))

private lemma witnessKThree_cliqueFree : c5CoNormalSq.CliqueFreeOn (witnessKThree : Set _) 4 := by
  have h1_not_adj_34 : ∀ v₁ : Fin 5, v₁ ∈ ({0, 2} : Finset (Fin 5)) →
      ¬ c5CoNormalSq.Adj (1, v₁) (3, 0) ∧ ¬ c5CoNormalSq.Adj (1, v₁) (4, 0) := by decide
  have h02_zero_not_adj : ∀ a b : Fin 5,
      c5Graph.Adj a 0 → c5Graph.Adj b 0 → ¬ c5Graph.Adj a b := by decide
  intro Q hQ hcl
  have hfib_sub (u : Fin 5) : prodFiber Q u ⊆ prodFiber witnessKThree u := fun v hv ↦
    mem_prodFiber_iff.mpr (hQ (mem_prodFiber_iff.mp hv))
  have hfib1 : prodFiber witnessKThree 1 = {0, 2} := by decide
  have hfib3 : prodFiber witnessKThree 3 = {0} := by decide
  have hfib4 : prodFiber witnessKThree 4 = {0} := by decide
  have hQ1_le : (prodFiber Q 1).card ≤ 1 := by
    by_contra! hgt
    have hle2 : (prodFiber Q 1).card ≤ 2 :=
      (Finset.card_le_card (hfib_sub 1)).trans (by simp [hfib1])
    have heq2 : (prodFiber Q 1).card = 2 := by omega
    have hsub1 : prodFiber Q 1 ⊆ {0, 2} := hfib1 ▸ hfib_sub 1
    have hQ1_eq : prodFiber Q 1 = {0, 2} :=
      Finset.eq_of_subset_of_card_le hsub1 (by rw [heq2]; decide)
    have hadj02 : c5Graph.Adj 0 2 :=
      (prodFiber_isClique_of_isClique hcl.isClique 1) (by rw [hQ1_eq]; simp)
        (by rw [hQ1_eq]; simp) (by decide)
    exact absurd hadj02 (by decide)
  have hQ3_le : (prodFiber Q 3).card ≤ 1 :=
    (Finset.card_le_card (hfib_sub 3)).trans (by simp [hfib3])
  have hQ4_le : (prodFiber Q 4).card ≤ 1 :=
    (Finset.card_le_card (hfib_sub 4)).trans (by simp [hfib4])
  have hQ0_le : (prodFiber Q 0).card ≤ 2 :=
    c5_clique_card_le_two (prodFiber_isClique_of_isClique hcl.isClique 0)
  have hQ2_le : (prodFiber Q 2).card ≤ 2 :=
    c5_clique_card_le_two (prodFiber_isClique_of_isClique hcl.isClique 2)
  have hsum : (prodFiber Q 0).card + (prodFiber Q 1).card + (prodFiber Q 2).card +
      (prodFiber Q 3).card + (prodFiber Q 4).card = 4 := by
    have h := card_eq_sum_prodFiber Q
    rw [hcl.card_eq, Fin.sum_univ_five] at h; exact h.symm
  by_cases h1ne : (prodFiber Q 1).Nonempty
  · obtain ⟨v₁, hv₁⟩ := h1ne
    have hv₁_mem : v₁ ∈ ({0, 2} : Finset (Fin 5)) := hfib1 ▸ hfib_sub 1 hv₁
    have h1Q : (1, v₁) ∈ Q := mem_prodFiber_iff.mp hv₁
    have h3em : prodFiber Q 3 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v₃ hv₃ ↦ by
      have hv₃_eq : v₃ = 0 := Finset.mem_singleton.mp (hfib3 ▸ hfib_sub 3 hv₃)
      subst hv₃_eq
      exact (h1_not_adj_34 v₁ hv₁_mem).1
        (hcl.isClique h1Q (mem_prodFiber_iff.mp hv₃) (fun h ↦ by cases h))
    have h4em : prodFiber Q 4 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v₄ hv₄ ↦ by
      have hv₄_eq : v₄ = 0 := Finset.mem_singleton.mp (hfib4 ▸ hfib_sub 4 hv₄)
      subst hv₄_eq
      exact (h1_not_adj_34 v₁ hv₁_mem).2
        (hcl.isClique h1Q (mem_prodFiber_iff.mp hv₄) (fun h ↦ by cases h))
    have hc3 : (prodFiber Q 3).card = 0 := by simp [h3em]
    have hc4 : (prodFiber Q 4).card = 0 := by simp [h4em]
    by_cases hc0 : (prodFiber Q 0).card = 2
    · have hc2 : (prodFiber Q 2).card = 0 := Finset.card_eq_zero.mpr
        (prodFiber_empty_of_card_two_of_not_adj hcl.isClique hc0 (by decide) (by decide))
      omega
    · by_cases hc2 : (prodFiber Q 2).card = 2
      · have hc0' : (prodFiber Q 0).card = 0 := Finset.card_eq_zero.mpr
          (prodFiber_empty_of_card_two_of_not_adj hcl.isClique hc2 (by decide) (by decide))
        omega
      · omega
  · rw [Finset.not_nonempty_iff_eq_empty] at h1ne
    have hc1 : (prodFiber Q 1).card = 0 := by simp [h1ne]
    by_cases hc0 : (prodFiber Q 0).card = 2
    · have hc2 : (prodFiber Q 2).card = 0 := Finset.card_eq_zero.mpr
        (prodFiber_empty_of_card_two_of_not_adj hcl.isClique hc0 (by decide) (by decide))
      have hc3 : (prodFiber Q 3).card = 0 := Finset.card_eq_zero.mpr
        (prodFiber_empty_of_card_two_of_not_adj hcl.isClique hc0 (by decide) (by decide))
      omega
    · by_cases hc2 : (prodFiber Q 2).card = 2
      · have hc0' : (prodFiber Q 0).card = 0 := Finset.card_eq_zero.mpr
          (prodFiber_empty_of_card_two_of_not_adj hcl.isClique hc2 (by decide) (by decide))
        have hc4 : (prodFiber Q 4).card = 0 := Finset.card_eq_zero.mpr
          (prodFiber_empty_of_card_two_of_not_adj hcl.isClique hc2 (by decide) (by decide))
        omega
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by omega : (prodFiber Q 0).card = 1)
        obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (by omega : (prodFiber Q 2).card = 1)
        obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (by omega : (prodFiber Q 3).card = 1)
        obtain ⟨d, hd⟩ := Finset.card_eq_one.mp (by omega : (prodFiber Q 4).card = 1)
        have hc0_eq : c = 0 := Finset.mem_singleton.mp (hfib3 ▸ hfib_sub 3 (by rw [hc]; simp))
        have hd0_eq : d = 0 := Finset.mem_singleton.mp (hfib4 ▸ hfib_sub 4 (by rw [hd]; simp))
        subst hc0_eq; subst hd0_eq
        have haQ : (0, a) ∈ Q := mem_prodFiber_iff.mp (by rw [ha]; simp)
        have hbQ : (2, b) ∈ Q := mem_prodFiber_iff.mp (by rw [hb]; simp)
        have hcQ : (3, 0) ∈ Q := mem_prodFiber_iff.mp (by rw [hc]; simp)
        have hdQ : (4, 0) ∈ Q := mem_prodFiber_iff.mp (by rw [hd]; simp)
        have hn03 : ¬ c5Graph.Adj 0 3 := by decide
        have hn24 : ¬ c5Graph.Adj 2 4 := by decide
        have hn02 : ¬ c5Graph.Adj 0 2 := by decide
        exact h02_zero_not_adj a b
          ((hcl.isClique haQ hcQ (fun h ↦ by cases h)).resolve_left hn03)
          ((hcl.isClique hbQ hdQ (fun h ↦ by cases h)).resolve_left hn24)
          ((hcl.isClique haQ hbQ (fun h ↦ by cases h)).resolve_left hn02)

/-- For $k = 3$, the maximum $K_4$-free induced subgraph in $C_5 * C_5$ has size `14`. -/
@[simp] theorem maxCliqueFreeCard_three_coNormalProd_cycleGraph_five :
    maxCliqueFreeCard 3 (coNormalProd (SimpleGraph.cycleGraph 5) (SimpleGraph.cycleGraph 5)) =
      14 := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun S hS ↦ ?_
    rw [mem_classSubgraphs_iff, inGraphClass_cliqueFreeGraphClass_induce_iff] at hS
    let E : Finset (Fin 5) :=
      Finset.univ.filter fun u ↦ ¬ c5Graph.IsIndepSet (prodFiber S u : Set (Fin 5))
    have hE_indep : c5Graph.IsIndepSet (E : Set (Fin 5)) := by
      intro u₁ hu₁ u₂ hu₂ _ hadj_u
      obtain ⟨a₁, ha₁, a₂, ha₂, _, hadja⟩ :=
        exists_adj_of_not_isIndepSet (Finset.mem_filter.mp hu₁).2
      obtain ⟨b₁, hb₁, b₂, hb₂, _, hadjb⟩ :=
        exists_adj_of_not_isIndepSet (Finset.mem_filter.mp hu₂).2
      exact not_mem_four_clique hS
        (mem_prodFiber_iff.mp ha₁) (mem_prodFiber_iff.mp ha₂)
        (mem_prodFiber_iff.mp hb₁) (mem_prodFiber_iff.mp hb₂)
        (Or.inr hadja) (Or.inl hadj_u) (Or.inl hadj_u)
        (Or.inl hadj_u) (Or.inl hadj_u) (Or.inr hadjb)
    have hE_le : E.card ≤ 2 := c5_indep_card_le_two hE_indep
    have hind_notE {u : Fin 5} (hu : u ∉ E) :
        c5Graph.IsIndepSet (prodFiber S u : Set (Fin 5)) := by
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Classical.not_not] at hu
      exact hu
    rcases Nat.lt_trichotomy E.card 1 with h0 | h1 | h2
    · have hE0 : E = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [card_eq_sum_prodFiber]
      exact (Finset.sum_le_sum fun u _ ↦ c5_indep_card_le_two (hind_notE (by simp [hE0]))).trans
        (by simp)
    · obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp h1
      have hf := c5_shift_facts u₀
      have hc0 : (prodFiber S u₀).card ≤ 5 := (prodFiber S u₀).card_le_univ
      have hc1 : (prodFiber S (u₀ + 1)).card ≤ 2 := c5_indep_card_le_two
        (hind_notE (by rw [hu₀, Finset.mem_singleton]; exact hf.2.2.2.2.2.2.1.symm))
      have hc2 : (prodFiber S (u₀ + 2)).card ≤ 2 := c5_indep_card_le_two
        (hind_notE (by rw [hu₀, Finset.mem_singleton]; exact hf.2.2.2.2.2.2.2.1.symm))
      have hc3 : (prodFiber S (u₀ + 3)).card ≤ 2 := c5_indep_card_le_two
        (hind_notE (by rw [hu₀, Finset.mem_singleton]; exact hf.2.2.2.2.2.2.2.2.1.symm))
      have hc4 : (prodFiber S (u₀ + 4)).card ≤ 2 := c5_indep_card_le_two
        (hind_notE (by rw [hu₀, Finset.mem_singleton]; exact hf.2.2.2.2.2.2.2.2.2.1.symm))
      rw [card_eq_sum_prodFiber, sum_fin_five_shift (fun u ↦ (prodFiber S u).card) u₀]
      omega
    · obtain ⟨u₁, u₂, hne12, hEeq⟩ := Finset.card_eq_two.mp (by omega : E.card = 2)
      have hnadj12 : ¬ c5Graph.Adj u₁ u₂ :=
        hE_indep (by rw [hEeq]; simp) (by rw [hEeq]; simp) hne12
      have hpair : ∃ u₀ : Fin 5, E = {u₀, u₀ + 2} := by
        rcases c5_nonadj_pair_symm u₁ u₂ hne12 hnadj12 with rfl | rfl
        · exact ⟨u₁, hEeq⟩
        · exact ⟨u₂, by rw [hEeq, Finset.pair_comm]⟩
      obtain ⟨u₀, hEu₀⟩ := hpair
      have hf := c5_shift_facts u₀
      have hnot1 : u₀ + 1 ∉ E := by
        rw [hEu₀, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hf.2.2.2.2.2.2.1.symm, hf.2.2.2.2.2.2.2.2.2.2.1⟩
      have hnot3 : u₀ + 3 ∉ E := by
        rw [hEu₀, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hf.2.2.2.2.2.2.2.2.1.symm, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm⟩
      have hnot4 : u₀ + 4 ∉ E := by
        rw [hEu₀, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hf.2.2.2.2.2.2.2.2.2.1.symm, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm⟩
      have hc1 : (prodFiber S (u₀ + 1)).card ≤ 2 := c5_indep_card_le_two (hind_notE hnot1)
      have hforb : ∀ a ∈ prodFiber S u₀, ∀ b ∈ prodFiber S (u₀ + 2),
          ∀ c ∈ prodFiber S (u₀ + 3), ∀ d ∈ prodFiber S (u₀ + 4),
            ¬ (c5Graph.Adj a c ∧ c5Graph.Adj a b ∧ c5Graph.Adj b d) :=
        fun _ ha _ hb _ hc _ hd ⟨hac, hab, hbd⟩ ↦
          not_mem_four_clique hS
            (mem_prodFiber_iff.mp ha) (mem_prodFiber_iff.mp hb)
            (mem_prodFiber_iff.mp hc) (mem_prodFiber_iff.mp hd)
            (Or.inr hab) (Or.inr hac) (Or.inl hf.2.1)
            (Or.inl hf.2.2.2.1) (Or.inr hbd) (Or.inl hf.2.2.2.2.1)
      have h12 := four_fiber_bound_k_three (hind_notE hnot3) (hind_notE hnot4) hforb
      rw [card_eq_sum_prodFiber, sum_fin_five_shift (fun u ↦ (prodFiber S u).card) u₀]
      omega
  · have hmem : witnessKThree ∈ classSubgraphs (cliqueFreeGraphClass 3) c5CoNormalSq := by
      rw [mem_classSubgraphs_iff, inGraphClass_cliqueFreeGraphClass_induce_iff]
      exact witnessKThree_cliqueFree
    have hcard : witnessKThree.card = 14 := by decide
    exact hcard ▸ card_le_maxCliqueFreeCard hmem

/-- For $k = 4$, the maximum $K_5$-free induced subgraph in $C_5 * C_5$ has size `20`. -/
@[simp] theorem maxCliqueFreeCard_four_coNormalProd_cycleGraph_five :
    maxCliqueFreeCard 4 (coNormalProd (SimpleGraph.cycleGraph 5) (SimpleGraph.cycleGraph 5)) =
      20 := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun S hS ↦ ?_
    rw [mem_classSubgraphs_iff, inGraphClass_cliqueFreeGraphClass_induce_iff] at hS
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := fun p : Fin 5 × Fin 5 ↦ p.2 - 2 * p.1) (s := S) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
    have hslice (j : Fin 5) : (S.filter fun p ↦ p.2 - 2 * p.1 = j).card ≤ 4 := by
      have heq : (S.filter fun p ↦ p.2 - 2 * p.1 = j) = S ∩ diagClique j := by
        ext p; simp [mem_diagClique_iff]
      rw [heq]
      have hnot_sub : ¬ diagClique j ⊆ S := fun hsub ↦
        hS (Finset.coe_subset.mpr hsub) (diagClique_isNClique j)
      have hssub : S ∩ diagClique j ⊂ diagClique j := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.inter_subset_right, fun heq_i ↦ hnot_sub (heq_i ▸ Finset.inter_subset_left)⟩
      have hlt := Finset.card_lt_card hssub
      rw [(diagClique_isNClique j).card_eq] at hlt; omega
    rw [hpart]
    exact (Finset.sum_le_sum fun j _ ↦ hslice j).trans (by simp)
  · let S₄ : Finset (Fin 5 × Fin 5) :=
      ({0, 1, 2, 3} : Finset (Fin 5)) ×ˢ (Finset.univ : Finset (Fin 5))
    have hS₄ : S₄ ∈ classSubgraphs (cliqueFreeGraphClass 4) c5CoNormalSq := by
      rw [mem_classSubgraphs_iff, inGraphClass_cliqueFreeGraphClass_induce_iff]
      intro Q hQ hcl
      have h4_empty : prodFiber Q 4 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
        have hmem : (4, v) ∈ S₄ := hQ (mem_prodFiber_iff.mp hv)
        simp [S₄] at hmem
      by_cases hex : ∃ u₀ : Fin 5, (prodFiber Q u₀).card = 2
      · obtain ⟨u₀, hu₀⟩ := hex
        have hle4 := c5CoNormalSq_clique_card_le_four_of_fiber_two hcl.isClique hu₀
        rw [hcl.card_eq] at hle4; omega
      · push Not at hex
        have hle1 (u : Fin 5) : (prodFiber Q u).card ≤ 1 := by
          have hle2 := c5_clique_card_le_two (prodFiber_isClique_of_isClique hcl.isClique u)
          have hne2 := hex u; omega
        have hc0 := hle1 0; have hc1 := hle1 1; have hc2 := hle1 2; have hc3 := hle1 3
        have hc4 : (prodFiber Q 4).card = 0 := by simp [h4_empty]
        have hsum := card_eq_sum_prodFiber Q
        rw [hcl.card_eq, Fin.sum_univ_five] at hsum; omega
    have hcard : S₄.card = 20 := by decide
    exact hcard ▸ card_le_maxCliqueFreeCard hS₄

/-- For $k = 5$, the maximum $K_6$-free induced subgraph in $C_5 * C_5$ has size `25`. -/
@[simp] theorem maxCliqueFreeCard_five_coNormalProd_cycleGraph_five :
    maxCliqueFreeCard 5 (coNormalProd (SimpleGraph.cycleGraph 5) (SimpleGraph.cycleGraph 5)) =
      25 := by
  have h := maxCliqueFreeCard_cliqueNum
    (coNormalProd (SimpleGraph.cycleGraph 5) (SimpleGraph.cycleGraph 5))
  rw [cliqueNum_coNormalProd_cycleGraph_five] at h
  simpa using h

/-- Complete evaluation of $\beta_k(C_5 * C_5)$ for $1 \le k \le 5$:
$(\beta_1, \beta_2, \beta_3, \beta_4, \beta_5) = (4, 10, 14, 20, 25)$. -/
theorem maxCliqueFreeCard_coNormalProd_cycleGraph_five :
    maxCliqueFreeCard 1 (coNormalProd (SimpleGraph.cycleGraph 5) (SimpleGraph.cycleGraph 5)) = 4 ∧
    maxCliqueFreeCard 2 (coNormalProd (SimpleGraph.cycleGraph 5) (SimpleGraph.cycleGraph 5)) =
      10 ∧
    maxCliqueFreeCard 3 (coNormalProd (SimpleGraph.cycleGraph 5) (SimpleGraph.cycleGraph 5)) =
      14 ∧
    maxCliqueFreeCard 4 (coNormalProd (SimpleGraph.cycleGraph 5) (SimpleGraph.cycleGraph 5)) =
      20 ∧
    maxCliqueFreeCard 5 (coNormalProd (SimpleGraph.cycleGraph 5) (SimpleGraph.cycleGraph 5)) =
      25 :=
  ⟨maxCliqueFreeCard_one_coNormalProd_cycleGraph_five,
   maxCliqueFreeCard_two_coNormalProd_cycleGraph_five,
   maxCliqueFreeCard_three_coNormalProd_cycleGraph_five,
   maxCliqueFreeCard_four_coNormalProd_cycleGraph_five,
   maxCliqueFreeCard_five_coNormalProd_cycleGraph_five⟩

@[simp] theorem fractionalCliqueFreeCover_one_coNormalProd_cycleGraph_five :
    fractionalCliqueFreeCover 1
      (coNormalProd (SimpleGraph.cycleGraph 5) (SimpleGraph.cycleGraph 5)) = 25 / 4 := by
  rw [fractionalCliqueFreeCover_eq_div_of_isVertexTransitive
    coNormalProd_cycleGraph_five_isVertexTransitive (by omega),
    maxCliqueFreeCard_one_coNormalProd_cycleGraph_five]
  norm_num

@[simp] theorem fractionalCliqueFreeCover_two_coNormalProd_cycleGraph_five :
    fractionalCliqueFreeCover 2
      (coNormalProd (SimpleGraph.cycleGraph 5) (SimpleGraph.cycleGraph 5)) = 5 / 2 := by
  rw [fractionalCliqueFreeCover_eq_div_of_isVertexTransitive
    coNormalProd_cycleGraph_five_isVertexTransitive (by omega),
    maxCliqueFreeCard_two_coNormalProd_cycleGraph_five]
  norm_num

@[simp] theorem fractionalCliqueFreeCover_three_coNormalProd_cycleGraph_five :
    fractionalCliqueFreeCover 3
      (coNormalProd (SimpleGraph.cycleGraph 5) (SimpleGraph.cycleGraph 5)) = 25 / 14 := by
  rw [fractionalCliqueFreeCover_eq_div_of_isVertexTransitive
    coNormalProd_cycleGraph_five_isVertexTransitive (by omega),
    maxCliqueFreeCard_three_coNormalProd_cycleGraph_five]
  norm_num

@[simp] theorem fractionalCliqueFreeCover_four_coNormalProd_cycleGraph_five :
    fractionalCliqueFreeCover 4
      (coNormalProd (SimpleGraph.cycleGraph 5) (SimpleGraph.cycleGraph 5)) = 5 / 4 := by
  rw [fractionalCliqueFreeCover_eq_div_of_isVertexTransitive
    coNormalProd_cycleGraph_five_isVertexTransitive (by omega),
    maxCliqueFreeCard_four_coNormalProd_cycleGraph_five]
  norm_num

@[simp] theorem fractionalCliqueFreeCover_five_coNormalProd_cycleGraph_five :
    fractionalCliqueFreeCover 5
      (coNormalProd (SimpleGraph.cycleGraph 5) (SimpleGraph.cycleGraph 5)) = 1 := by
  rw [fractionalCliqueFreeCover_eq_div_of_isVertexTransitive
    coNormalProd_cycleGraph_five_isVertexTransitive (by omega),
    maxCliqueFreeCard_five_coNormalProd_cycleGraph_five]
  norm_num

/-- Bosica's exact scaled fractional $(k + 1)$-clique-free cover tuple on $C_5 * C_5$:
$(k \cdot \mathbb{K}_k\text{-cover}_{\mathrm{f}}(C_5 * C_5))_{1 \le k \le 5} =
(25 / 4, 5, 75 / 14, 5, 5)$. -/
theorem scaledCliqueFreeCovers_coNormalProd_cycleGraph_five :
    (1 : ℝ) * fractionalCliqueFreeCover 1
      (coNormalProd (SimpleGraph.cycleGraph 5) (SimpleGraph.cycleGraph 5)) = 25 / 4 ∧
    (2 : ℝ) * fractionalCliqueFreeCover 2
      (coNormalProd (SimpleGraph.cycleGraph 5) (SimpleGraph.cycleGraph 5)) = 5 ∧
    (3 : ℝ) * fractionalCliqueFreeCover 3
      (coNormalProd (SimpleGraph.cycleGraph 5) (SimpleGraph.cycleGraph 5)) = 75 / 14 ∧
    (4 : ℝ) * fractionalCliqueFreeCover 4
      (coNormalProd (SimpleGraph.cycleGraph 5) (SimpleGraph.cycleGraph 5)) = 5 ∧
    (5 : ℝ) * fractionalCliqueFreeCover 5
      (coNormalProd (SimpleGraph.cycleGraph 5) (SimpleGraph.cycleGraph 5)) = 5 := by
  simp only [fractionalCliqueFreeCover_one_coNormalProd_cycleGraph_five,
    fractionalCliqueFreeCover_two_coNormalProd_cycleGraph_five,
    fractionalCliqueFreeCover_three_coNormalProd_cycleGraph_five,
    fractionalCliqueFreeCover_four_coNormalProd_cycleGraph_five,
    fractionalCliqueFreeCover_five_coNormalProd_cycleGraph_five]
  norm_num

end CycleFiveCoNormalSquare

/-! ### 3. Universal Clique Lower Bound and Fractional Chromatic Sandwich -/

section CliqueLowerBoundAndSandwich

private lemma one_le_cliqueNum_of_nonempty {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) : 1 ≤ G.cliqueNum := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hcl : G.IsClique (({v₀} : Finset V) : Set V) := by simp
  simpa using hcl.card_le_cliqueNum

/-- Universal clique lower bound on any finite simple graph `G`: for `1 ≤ k`,
`(G.cliqueNum : ℝ) ≤ k * fractionalCliqueFreeCover k G`. -/
theorem cliqueNum_le_mul_fractionalCliqueFreeCover {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    (G.cliqueNum : ℝ) ≤ (k : ℝ) * fractionalCliqueFreeCover k G := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [← div_le_iff₀' hk_pos]
  refine le_fractionalCliqueFreeCover_of_forall hk fun f hf ↦ ?_
  rw [div_le_iff₀' hk_pos]
  obtain ⟨Q, hQ⟩ := G.exists_isNClique_cliqueNum
  let ℐ := classSubgraphs (cliqueFreeGraphClass k) G
  have hvw_ite (v : V) :
      classVertexWeight (cliqueFreeGraphClass k) G f v =
        ∑ S ∈ ℐ, if v ∈ S then f S else 0 := by
    rw [classVertexWeight_def, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext S; simp [ℐ]) fun _ _ ↦ rfl
  have hSQ_card {S : Finset V} (hS : S ∈ ℐ) : (Q ∩ S).card ≤ k := by
    have hcf : G.CliqueFreeOn (S : Set V) (k + 1) :=
      (inGraphClass_cliqueFreeGraphClass_induce_iff k G S).mp (mem_classSubgraphs_iff.mp hS)
    by_contra! hgt
    obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq hgt
    have htQ : (t : Set V) ⊆ (Q : Set V) :=
      Finset.coe_subset.mpr (hts.trans Finset.inter_subset_left)
    have htS : (t : Set V) ⊆ (S : Set V) :=
      Finset.coe_subset.mpr (hts.trans Finset.inter_subset_right)
    exact hcf htS ⟨hQ.isClique.subset htQ, htcard⟩
  calc
    (G.cliqueNum : ℝ) = (Q.card : ℝ) := by rw [← hQ.card_eq]
    _ = ∑ _v ∈ Q, (1 : ℝ) := by simp
    _ ≤ ∑ v ∈ Q, classVertexWeight (cliqueFreeGraphClass k) G f v :=
      Finset.sum_le_sum fun v _ ↦ hf.one_le_vertexWeight v
    _ = ∑ v ∈ Q, ∑ S ∈ ℐ, if v ∈ S then f S else 0 :=
      Finset.sum_congr rfl fun v _ ↦ hvw_ite v
    _ = ∑ S ∈ ℐ, ∑ v ∈ Q, if v ∈ S then f S else 0 := Finset.sum_comm
    _ = ∑ S ∈ ℐ, ((Q ∩ S).card : ℝ) * f S :=
      Finset.sum_congr rfl fun S _ ↦ by
        have hfilt : Q.filter (· ∈ S) = Q ∩ S := by ext v; simp
        rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ S ∈ ℐ, (k : ℝ) * f S :=
      Finset.sum_le_sum fun S hS ↦
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hSQ_card hS)) (hf.nonneg hS)
    _ = (k : ℝ) * classCoverWeight (cliqueFreeGraphClass k) G f := by
      rw [← Finset.mul_sum, classCoverWeight_def]

theorem cliqueNum_div_le_fractionalCliqueFreeCover {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    (G.cliqueNum : ℝ) / (k : ℝ) ≤ fractionalCliqueFreeCover k G := by
  rw [div_le_iff₀' (Nat.cast_pos.mpr hk)]
  exact cliqueNum_le_mul_fractionalCliqueFreeCover G hk

theorem cliqueNum_le_fractionalChromaticNumber {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (G.cliqueNum : ℝ) ≤ G.fractionalChromaticNumber := by
  simpa [fractionalCliqueFreeCover_one_eq_fractionalChromaticNumber] using
    cliqueNum_le_mul_fractionalCliqueFreeCover G (k := 1) le_rfl

/-- On any finite simple graph `G`,
`G.fractionalChromaticNumber ≤ (G.chromaticNumber.toNat : ℝ)`. -/
theorem fractionalChromaticNumber_le_chromaticNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) : G.fractionalChromaticNumber ≤ (G.chromaticNumber.toNat : ℝ) := by
  by_cases hem : IsEmpty V
  · rw [← fractionalCliqueFreeCover_one_eq_fractionalChromaticNumber,
      fractionalCliqueFreeCover_of_isEmpty]
    exact Nat.cast_nonneg _
  · have : Nonempty V := not_isEmpty_iff.mp hem
    simpa [fractionalCliqueFreeCover_one_eq_fractionalChromaticNumber] using
      mul_fractionalCliqueFreeCover_le_chromaticNumber G le_rfl (one_le_cliqueNum_of_nonempty G)

/-- Fractional chromatic number sandwich $\omega(G) \le \chi_{\mathrm{f}}(G) \le \chi(G)$ on any
finite simple graph `G`. -/
theorem cliqueNum_le_fractionalChromaticNumber_and_le_chromaticNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    (G.cliqueNum : ℝ) ≤ G.fractionalChromaticNumber ∧
      G.fractionalChromaticNumber ≤ (G.chromaticNumber.toNat : ℝ) :=
  ⟨cliqueNum_le_fractionalChromaticNumber G, fractionalChromaticNumber_le_chromaticNumber G⟩

private lemma chromaticNumber_eq_cliqueNum_of_isPerfect {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsPerfect) : G.chromaticNumber = G.cliqueNum := by
  have huniv := (SimpleGraph.isPerfect_iff_forall_set.mp hG) Set.univ
  rwa [SimpleGraph.chromaticNumber_congr (SimpleGraph.induceUnivIso G),
    SimpleGraph.cliqueNum_congr (SimpleGraph.induceUnivIso G)] at huniv

/-- Every finite perfect graph satisfies $\chi_{\mathrm{f}}(G) = \omega(G)$. -/
theorem IsPerfect.fractionalChromaticNumber_eq_cliqueNum {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsPerfect) :
    G.fractionalChromaticNumber = (G.cliqueNum : ℝ) := by
  obtain ⟨h1, h2⟩ := cliqueNum_le_fractionalChromaticNumber_and_le_chromaticNumber G
  have hχ : G.chromaticNumber.toNat = G.cliqueNum := by
    rw [chromaticNumber_eq_cliqueNum_of_isPerfect hG, ENat.toNat_natCast]
  exact le_antisymm (h2.trans_eq (by rw [hχ])) h1

theorem fractionalChromaticNumber_eq_cliqueNum_of_isPerfect {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsPerfect) :
    G.fractionalChromaticNumber = (G.cliqueNum : ℝ) :=
  IsPerfect.fractionalChromaticNumber_eq_cliqueNum hG

end CliqueLowerBoundAndSandwich

/-! ### 4. Scaled Fractional Cover Monotonicity, Constancy, and Perfect-Graph Solutions -/

section MonotonicityAndConstancy

/-- A finite simple graph `G` has non-decreasing scaled $(k + 1)$-clique-free cover numbers if
$(k \cdot \mathbb{K}_k\text{-cover}_{\mathrm{f}}(G))_{1 \le k \le \omega(G)}$ is non-decreasing. -/
def HasNonDecreasingScaledCovers {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ ⦃k₁ k₂ : ℕ⦄, 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ G.cliqueNum →
    (k₁ : ℝ) * fractionalCliqueFreeCover k₁ G ≤ (k₂ : ℝ) * fractionalCliqueFreeCover k₂ G
theorem hasNonDecreasingScaledCovers_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    HasNonDecreasingScaledCovers G ↔
      ∀ ⦃k₁ k₂ : ℕ⦄, 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ G.cliqueNum →
        (k₁ : ℝ) * fractionalCliqueFreeCover k₁ G ≤
          (k₂ : ℝ) * fractionalCliqueFreeCover k₂ G := Iff.rfl

/-- A finite simple graph `G` has non-increasing scaled $(k + 1)$-clique-free cover numbers if
$(k \cdot \mathbb{K}_k\text{-cover}_{\mathrm{f}}(G))_{1 \le k \le \omega(G)}$ is non-increasing. -/
def HasNonIncreasingScaledCovers {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ ⦃k₁ k₂ : ℕ⦄, 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ G.cliqueNum →
    (k₂ : ℝ) * fractionalCliqueFreeCover k₂ G ≤ (k₁ : ℝ) * fractionalCliqueFreeCover k₁ G
theorem hasNonIncreasingScaledCovers_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    HasNonIncreasingScaledCovers G ↔
      ∀ ⦃k₁ k₂ : ℕ⦄, 1 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ G.cliqueNum →
        (k₂ : ℝ) * fractionalCliqueFreeCover k₂ G ≤
          (k₁ : ℝ) * fractionalCliqueFreeCover k₁ G := Iff.rfl

/-- A finite simple graph `G` has monotonic scaled $(k + 1)$-clique-free cover numbers if the
sequence $(k \cdot \mathbb{K}_k\text{-cover}_{\mathrm{f}}(G))_{1 \le k \le \omega(G)}$ is either
non-decreasing or non-increasing. -/
def HasMonotoneScaledCovers {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  HasNonDecreasingScaledCovers G ∨ HasNonIncreasingScaledCovers G
theorem hasMonotoneScaledCovers_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    HasMonotoneScaledCovers G ↔
      HasNonDecreasingScaledCovers G ∨ HasNonIncreasingScaledCovers G := Iff.rfl

/-- A finite simple graph `G` has constant scaled $(k + 1)$-clique-free cover numbers if
$(k \cdot \mathbb{K}_k\text{-cover}_{\mathrm{f}}(G))_{1 \le k \le \omega(G)}$ takes a single value
across all $1 \le k \le \omega(G)$. -/
def HasConstantScaledCovers {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ ⦃k₁ k₂ : ℕ⦄, 1 ≤ k₁ → k₁ ≤ G.cliqueNum → 1 ≤ k₂ → k₂ ≤ G.cliqueNum →
    (k₁ : ℝ) * fractionalCliqueFreeCover k₁ G = (k₂ : ℝ) * fractionalCliqueFreeCover k₂ G
theorem hasConstantScaledCovers_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    HasConstantScaledCovers G ↔
      ∀ ⦃k₁ k₂ : ℕ⦄, 1 ≤ k₁ → k₁ ≤ G.cliqueNum → 1 ≤ k₂ → k₂ ≤ G.cliqueNum →
        (k₁ : ℝ) * fractionalCliqueFreeCover k₁ G =
          (k₂ : ℝ) * fractionalCliqueFreeCover k₂ G := Iff.rfl

theorem HasConstantScaledCovers.hasNonDecreasingScaledCovers {V : Type*} [Fintype V]
    {G : SimpleGraph V} (h : HasConstantScaledCovers G) : HasNonDecreasingScaledCovers G :=
  fun _ _ hk₁ h12 hk₂ ↦ (h hk₁ (h12.trans hk₂) (hk₁.trans h12) hk₂).le

theorem HasConstantScaledCovers.hasNonIncreasingScaledCovers {V : Type*} [Fintype V]
    {G : SimpleGraph V} (h : HasConstantScaledCovers G) : HasNonIncreasingScaledCovers G :=
  fun _ _ hk₁ h12 hk₂ ↦ (h (hk₁.trans h12) hk₂ hk₁ (h12.trans hk₂)).le

theorem HasConstantScaledCovers.hasMonotoneScaledCovers {V : Type*} [Fintype V]
    {G : SimpleGraph V} (h : HasConstantScaledCovers G) : HasMonotoneScaledCovers G :=
  Or.inl h.hasNonDecreasingScaledCovers

theorem hasConstantScaledCovers_iff_nonDecreasing_and_nonIncreasing {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    HasConstantScaledCovers G ↔
      HasNonDecreasingScaledCovers G ∧ HasNonIncreasingScaledCovers G := by
  refine ⟨fun h ↦ ⟨h.hasNonDecreasingScaledCovers, h.hasNonIncreasingScaledCovers⟩,
    fun ⟨hinc, hdec⟩ k₁ k₂ hk₁ h₁ω hk₂ h₂ω ↦ ?_⟩
  rcases le_total k₁ k₂ with hle | hge
  · exact le_antisymm (hinc hk₁ hle h₂ω) (hdec hk₁ hle h₂ω)
  · exact le_antisymm (hdec hk₂ hge h₁ω) (hinc hk₂ hge h₁ω)

theorem Iso.hasNonDecreasingScaledCovers_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    HasNonDecreasingScaledCovers G₁ ↔ HasNonDecreasingScaledCovers G₂ := by
  simp only [hasNonDecreasingScaledCovers_def, SimpleGraph.cliqueNum_congr e,
    Iso.fractionalCliqueFreeCover_eq _ e]

theorem Iso.hasNonIncreasingScaledCovers_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    HasNonIncreasingScaledCovers G₁ ↔ HasNonIncreasingScaledCovers G₂ := by
  simp only [hasNonIncreasingScaledCovers_def, SimpleGraph.cliqueNum_congr e,
    Iso.fractionalCliqueFreeCover_eq _ e]

theorem Iso.hasMonotoneScaledCovers_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    HasMonotoneScaledCovers G₁ ↔ HasMonotoneScaledCovers G₂ := by
  rw [hasMonotoneScaledCovers_def, hasMonotoneScaledCovers_def,
    Iso.hasNonDecreasingScaledCovers_iff e, Iso.hasNonIncreasingScaledCovers_iff e]

theorem Iso.hasConstantScaledCovers_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    HasConstantScaledCovers G₁ ↔ HasConstantScaledCovers G₂ := by
  simp only [hasConstantScaledCovers_def, SimpleGraph.cliqueNum_congr e,
    Iso.fractionalCliqueFreeCover_eq _ e]

/-- Graph-class predicate for isomorphism-closed classes `F` in which every nonempty finite graph
has a monotonic scaled $(k + 1)$-clique-free cover sequence. -/
def IsMonotoneScaledCoverClass (F : SimpleGraph.GraphClass) : Prop :=
  SimpleGraph.IsGraphClass F ∧
    ∀ ⦃V : Type⦄ [Fintype V] [Nonempty V] (G : SimpleGraph V), F G → HasMonotoneScaledCovers G
theorem isMonotoneScaledCoverClass_def (F : SimpleGraph.GraphClass) :
    IsMonotoneScaledCoverClass F ↔
      SimpleGraph.IsGraphClass F ∧
        ∀ ⦃V : Type⦄ [Fintype V] [Nonempty V] (G : SimpleGraph V),
          F G → HasMonotoneScaledCovers G := Iff.rfl

/-- Graph-class predicate for isomorphism-closed classes `F` in which every nonempty finite graph
has a constant scaled $(k + 1)$-clique-free cover sequence. -/
def IsConstantScaledCoverClass (F : SimpleGraph.GraphClass) : Prop :=
  SimpleGraph.IsGraphClass F ∧
    ∀ ⦃V : Type⦄ [Fintype V] [Nonempty V] (G : SimpleGraph V), F G → HasConstantScaledCovers G
theorem isConstantScaledCoverClass_def (F : SimpleGraph.GraphClass) :
    IsConstantScaledCoverClass F ↔
      SimpleGraph.IsGraphClass F ∧
        ∀ ⦃V : Type⦄ [Fintype V] [Nonempty V] (G : SimpleGraph V),
          F G → HasConstantScaledCovers G := Iff.rfl

theorem IsConstantScaledCoverClass.isMonotoneScaledCoverClass {F : SimpleGraph.GraphClass}
    (hF : IsConstantScaledCoverClass F) : IsMonotoneScaledCoverClass F :=
  ⟨hF.1, fun _ _ _ G hG ↦ (hF.2 G hG).hasMonotoneScaledCovers⟩

theorem not_hasNonDecreasingScaledCovers_coNormalProd_cycleGraph_five :
    ¬ HasNonDecreasingScaledCovers
      (coNormalProd (SimpleGraph.cycleGraph 5) (SimpleGraph.cycleGraph 5)) := by
  intro h
  have h12 := h (k₁ := 1) (k₂ := 2) (by omega) (by omega)
    (by rw [cliqueNum_coNormalProd_cycleGraph_five]; omega)
  rw [fractionalCliqueFreeCover_one_coNormalProd_cycleGraph_five,
    fractionalCliqueFreeCover_two_coNormalProd_cycleGraph_five] at h12
  norm_num at h12

theorem not_hasNonIncreasingScaledCovers_coNormalProd_cycleGraph_five :
    ¬ HasNonIncreasingScaledCovers
      (coNormalProd (SimpleGraph.cycleGraph 5) (SimpleGraph.cycleGraph 5)) := by
  intro h
  have h23 := h (k₁ := 2) (k₂ := 3) (by omega) (by omega)
    (by rw [cliqueNum_coNormalProd_cycleGraph_five]; omega)
  rw [fractionalCliqueFreeCover_two_coNormalProd_cycleGraph_five,
    fractionalCliqueFreeCover_three_coNormalProd_cycleGraph_five] at h23
  norm_num at h23

/-- The co-normal square $C_5 * C_5$ has neither non-decreasing nor non-increasing scaled
$(k + 1)$-clique-free cover numbers, hence its scaled cover sequence is not monotonic. -/
theorem not_hasMonotoneScaledCovers_coNormalProd_cycleGraph_five :
    ¬ HasMonotoneScaledCovers
      (coNormalProd (SimpleGraph.cycleGraph 5) (SimpleGraph.cycleGraph 5)) := by
  rintro (hinc | hdec)
  · exact not_hasNonDecreasingScaledCovers_coNormalProd_cycleGraph_five hinc
  · exact not_hasNonIncreasingScaledCovers_coNormalProd_cycleGraph_five hdec

theorem not_hasConstantScaledCovers_coNormalProd_cycleGraph_five :
    ¬ HasConstantScaledCovers
      (coNormalProd (SimpleGraph.cycleGraph 5) (SimpleGraph.cycleGraph 5)) :=
  fun h ↦ not_hasMonotoneScaledCovers_coNormalProd_cycleGraph_five h.hasMonotoneScaledCovers

/-- A finite simple graph `G` has constant scaled $(k + 1)$-clique-free cover numbers if and only
if `k * fractionalCliqueFreeCover k G = G.cliqueNum` for all `1 ≤ k ≤ G.cliqueNum`. -/
theorem hasConstantScaledCovers_iff_forall_eq_cliqueNum {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    HasConstantScaledCovers G ↔
      ∀ ⦃k : ℕ⦄, 1 ≤ k → k ≤ G.cliqueNum →
        (k : ℝ) * fractionalCliqueFreeCover k G = (G.cliqueNum : ℝ) := by
  by_cases hem : IsEmpty V
  · rw [hasConstantScaledCovers_def, G.cliqueNum_of_isEmpty]
    exact ⟨fun _ k hk₁ hk₂ ↦ by omega, fun _ k₁ k₂ hk₁ hk₂ _ _ ↦ by omega⟩
  · have : Nonempty V := not_isEmpty_iff.mp hem
    have h1_le_ω : 1 ≤ G.cliqueNum := one_le_cliqueNum_of_nonempty G
    refine ⟨fun hc k hk₁ hk₂ ↦ ?_, fun hall k₁ k₂ hk₁ h₁ω hk₂ h₂ω ↦
      (hall hk₁ h₁ω).trans (hall hk₂ h₂ω).symm⟩
    have heq := hc hk₁ hk₂ h1_le_ω le_rfl
    rwa [fractionalCliqueFreeCover_cliqueNum, mul_one] at heq

/-- Necessary condition for constant scaled cover numbers: if `HasConstantScaledCovers G`, then
$\chi_{\mathrm{f}}(G) = \omega(G)$. -/
theorem fractionalChromaticNumber_eq_cliqueNum_of_hasConstantScaledCovers {V : Type*} [Fintype V]
    {G : SimpleGraph V} (h : HasConstantScaledCovers G) :
    G.fractionalChromaticNumber = (G.cliqueNum : ℝ) := by
  by_cases hem : IsEmpty V
  · rw [G.cliqueNum_of_isEmpty, ← fractionalCliqueFreeCover_one_eq_fractionalChromaticNumber,
      fractionalCliqueFreeCover_of_isEmpty, Nat.cast_zero]
  · have : Nonempty V := not_isEmpty_iff.mp hem
    have h1 := (hasConstantScaledCovers_iff_forall_eq_cliqueNum G).mp h le_rfl
      (one_le_cliqueNum_of_nonempty G)
    simpa [fractionalCliqueFreeCover_one_eq_fractionalChromaticNumber] using h1

/-- The graph class of complete graphs (`H = ⊤`). -/
def completeGraphClass : SimpleGraph.GraphClass := fun ⦃_⦄ H ↦ H = ⊤
theorem completeGraphClass_def : completeGraphClass = fun ⦃_⦄ H ↦ H = ⊤ := rfl
@[simp, grind =] theorem completeGraphClass_apply {W : Type} (H : SimpleGraph W) :
    completeGraphClass H ↔ H = ⊤ := Iff.rfl
theorem isGraphClass_completeGraphClass : SimpleGraph.IsGraphClass completeGraphClass := by
  intro V W G H e hG; rw [completeGraphClass_apply] at hG ⊢; subst hG; ext u v
  rw [← e.symm.map_adj_iff, SimpleGraph.top_adj, SimpleGraph.top_adj, e.symm.injective.ne_iff]

/-- The graph class of bipartite simple graphs (`H.IsBipartite`). -/
def bipartiteGraphClass : SimpleGraph.GraphClass := fun ⦃_⦄ H ↦ H.IsBipartite
theorem bipartiteGraphClass_def : bipartiteGraphClass = fun ⦃_⦄ H ↦ H.IsBipartite := rfl
@[simp, grind =] theorem bipartiteGraphClass_apply {W : Type} (H : SimpleGraph W) :
    bipartiteGraphClass H ↔ H.IsBipartite := Iff.rfl
theorem isGraphClass_bipartiteGraphClass : SimpleGraph.IsGraphClass bipartiteGraphClass :=
  fun _ _ _ _ e hG ↦ (SimpleGraph.colorable_congr e).mp hG

/-- The graph class of Berge-perfect simple graphs (`H.IsPerfect`). -/
def perfectGraphClass : SimpleGraph.GraphClass := fun ⦃_⦄ H ↦ H.IsPerfect
theorem perfectGraphClass_def : perfectGraphClass = fun ⦃_⦄ H ↦ H.IsPerfect := rfl
@[simp, grind =] theorem perfectGraphClass_apply {W : Type} (H : SimpleGraph W) :
    perfectGraphClass H ↔ H.IsPerfect := Iff.rfl
theorem isGraphClass_perfectGraphClass : SimpleGraph.IsGraphClass perfectGraphClass :=
  fun _ _ _ _ e hG ↦ (SimpleGraph.Iso.isPerfect_iff e).mp hG

/-- Every complete simple graph is Berge-perfect, so `completeGraphClass ⊆ perfectGraphClass`. -/
theorem completeGraphClass_subset_perfectGraphClass :
    completeGraphClass.Subset perfectGraphClass := by
  intro V G hG; rw [completeGraphClass_apply] at hG; subst hG
  exact SimpleGraph.isChordal_top.isPerfect

/-- Every bipartite simple graph on an arbitrary vertex type is Berge-perfect. -/
theorem isPerfect_of_isBipartite {V : Type*} {G : SimpleGraph V} (hG : G.IsBipartite) :
    G.IsPerfect := by
  intro S hS
  classical
  let _ : Fintype S := hS.fintype
  let H : SimpleGraph S := G.induce S
  have hH_col : H.Colorable 2 := hG.of_hom (SimpleGraph.Embedding.induce S).toHom
  have hω_le_χ : (H.cliqueNum : ℕ∞) ≤ H.chromaticNumber := H.cliqueNum_le_chromaticNumber
  by_cases hem : IsEmpty S
  · have hχ : H.chromaticNumber = 0 :=
      le_antisymm (SimpleGraph.colorable_zero_iff.mpr hem).chromaticNumber_le zero_le
    change H.chromaticNumber = (H.cliqueNum : ℕ∞)
    rw [hχ, H.cliqueNum_of_isEmpty, Nat.cast_zero]
  · have : Nonempty S := not_isEmpty_iff.mp hem
    by_cases hbot : H = ⊥
    · have hχ_le : H.chromaticNumber ≤ 1 :=
        (SimpleGraph.colorable_one_iff.mpr hbot).chromaticNumber_le
      have h1_le_ω : (1 : ℕ∞) ≤ (H.cliqueNum : ℕ∞) := by
        exact_mod_cast one_le_cliqueNum_of_nonempty H
      exact le_antisymm (hχ_le.trans h1_le_ω) hω_le_χ
    · have hex_adj : ∃ x y : S, H.Adj x y := by
        by_contra! hall
        exact hbot (SimpleGraph.eq_bot_iff_forall_not_adj.mpr hall)
      obtain ⟨x, y, hadj⟩ := hex_adj
      have hχ_le : H.chromaticNumber ≤ 2 := hH_col.chromaticNumber_le
      have h2_le_ω : (2 : ℕ∞) ≤ (H.cliqueNum : ℕ∞) := by
        have hcl : H.IsClique (({x, y} : Finset S) : Set S) := by
          rw [Finset.coe_pair]; exact SimpleGraph.isClique_pair.mpr fun _ ↦ hadj
        have hle := hcl.card_le_cliqueNum
        rw [Finset.card_pair (H.ne_of_adj hadj)] at hle
        exact_mod_cast hle
      exact le_antisymm (hχ_le.trans h2_le_ω) hω_le_χ

theorem bipartiteGraphClass_subset_perfectGraphClass :
    bipartiteGraphClass.Subset perfectGraphClass :=
  fun _ _ hG ↦ isPerfect_of_isBipartite hG

/-- Any finite simple graph `G` that is $\omega(G)$-colorable has constant scaled
$(k + 1)$-clique-free cover numbers equal to $\omega(G)$ across $1 \le k \le \omega(G)$. -/
theorem hasConstantScaledCovers_of_colorable_cliqueNum {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hc : G.Colorable G.cliqueNum) : HasConstantScaledCovers G := by
  rw [hasConstantScaledCovers_iff_forall_eq_cliqueNum]
  intro k hk₁ hk₂
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk₁
  have hupper : (k : ℝ) * fractionalCliqueFreeCover k G ≤ (G.cliqueNum : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left
      (fractionalCliqueFreeCover_le_div_of_colorable hc hk₁ hk₂) hk_pos.le
    rwa [mul_div_cancel₀ _ hk_pos.ne'] at hmul
  exact le_antisymm hupper (cliqueNum_le_mul_fractionalCliqueFreeCover G hk₁)

/-- Affirmative resolution for perfect graphs: every finite perfect simple graph has constant
scaled $(k + 1)$-clique-free cover numbers across $1 \le k \le \omega(G)$. -/
theorem hasConstantScaledCovers_of_isPerfect {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsPerfect) : HasConstantScaledCovers G :=
  hasConstantScaledCovers_of_colorable_cliqueNum <|
    SimpleGraph.chromaticNumber_le_iff_colorable.mp
      (chromaticNumber_eq_cliqueNum_of_isPerfect hG).le

theorem hasConstantScaledCovers_top {V : Type*} [Fintype V] :
    HasConstantScaledCovers (⊤ : SimpleGraph V) :=
  hasConstantScaledCovers_of_isPerfect SimpleGraph.isChordal_top.isPerfect

theorem hasConstantScaledCovers_of_isBipartite {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsBipartite) : HasConstantScaledCovers G :=
  hasConstantScaledCovers_of_isPerfect (isPerfect_of_isBipartite hG)

/-- The class of perfect graphs is a constant scaled-cover graph class. -/
theorem isConstantScaledCoverClass_perfectGraphClass :
    IsConstantScaledCoverClass perfectGraphClass :=
  ⟨isGraphClass_perfectGraphClass, fun _ _ _ _ hG ↦ hasConstantScaledCovers_of_isPerfect hG⟩

/-- The class of complete graphs is a constant scaled-cover graph class. -/
theorem isConstantScaledCoverClass_completeGraphClass :
    IsConstantScaledCoverClass completeGraphClass :=
  ⟨isGraphClass_completeGraphClass, fun _ _ _ G hG ↦
    hasConstantScaledCovers_of_isPerfect (completeGraphClass_subset_perfectGraphClass G hG)⟩

/-- The class of bipartite graphs is a constant scaled-cover graph class. -/
theorem isConstantScaledCoverClass_bipartiteGraphClass :
    IsConstantScaledCoverClass bipartiteGraphClass :=
  ⟨isGraphClass_bipartiteGraphClass, fun _ _ _ G hG ↦
    hasConstantScaledCovers_of_isPerfect (bipartiteGraphClass_subset_perfectGraphClass G hG)⟩

/-- Every finite triangle-free graph (`G.CliqueFree 3`) has non-increasing scaled
$(k + 1)$-clique-free cover numbers across $1 \le k \le \omega(G)$. -/
theorem hasNonIncreasingScaledCovers_of_cliqueFree_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hcf : G.CliqueFree 3) : HasNonIncreasingScaledCovers G := by
  have hω_le : G.cliqueNum ≤ 2 := by
    obtain ⟨Q, hQ⟩ := G.exists_isNClique_cliqueNum
    rw [← hQ.card_eq]
    by_contra! hgt
    obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq hgt
    exact hcf t ⟨hQ.isClique.subset (Finset.coe_subset.mpr hts), htcard⟩
  intro k₁ k₂ hk₁ h12 hk₂
  by_cases heq : k₁ = k₂
  · subst heq; exact le_rfl
  · have hk₁_eq : k₁ = 1 := by omega
    have hk₂_eq : k₂ = 2 := by omega
    have hω_eq : G.cliqueNum = 2 := by omega
    subst hk₁_eq; subst hk₂_eq
    have : Nonempty V := by
      obtain ⟨Q, hQ⟩ := G.exists_isNClique_cliqueNum
      obtain ⟨v, _⟩ := Finset.card_pos.mp (by rw [hQ.card_eq, hω_eq]; omega)
      exact ⟨v⟩
    have hcov2 : fractionalCliqueFreeCover 2 G = 1 :=
      hω_eq ▸ fractionalCliqueFreeCover_cliqueNum G
    rw [hcov2, mul_one, Nat.cast_one, one_mul,
      fractionalCliqueFreeCover_one_eq_fractionalChromaticNumber]
    have hle := cliqueNum_le_fractionalChromaticNumber G
    rwa [hω_eq, Nat.cast_ofNat] at hle

theorem hasNonIncreasingScaledCovers_cycleGraph_five :
    HasNonIncreasingScaledCovers (SimpleGraph.cycleGraph 5) :=
  hasNonIncreasingScaledCovers_of_cliqueFree_three
    cycleGraph_five_mem_cliqueFree_two_not_colorable_two.1

/-- The 5-cycle `SimpleGraph.cycleGraph 5` has monotonic scaled cover numbers. -/
theorem hasMonotoneScaledCovers_cycleGraph_five :
    HasMonotoneScaledCovers (SimpleGraph.cycleGraph 5) :=
  Or.inr hasNonIncreasingScaledCovers_cycleGraph_five

theorem not_hasNonDecreasingScaledCovers_cycleGraph_five :
    ¬ HasNonDecreasingScaledCovers (SimpleGraph.cycleGraph 5) := by
  intro h
  have h12 := h (k₁ := 1) (k₂ := 2) (by omega) (by omega)
    (by rw [SimpleGraph.cliqueNum_cycleGraph_five])
  have hcov2 : fractionalCliqueFreeCover 2 (SimpleGraph.cycleGraph 5) = 1 := by
    simpa [SimpleGraph.cliqueNum_cycleGraph_five] using
      fractionalCliqueFreeCover_cliqueNum (SimpleGraph.cycleGraph 5)
  rw [fractionalCliqueFreeCover_one_eq_fractionalChromaticNumber,
    SimpleGraph.fractionalChromaticNumber_cycleGraph_five, hcov2] at h12
  norm_num at h12

/-- The 5-cycle `SimpleGraph.cycleGraph 5` does not have constant scaled cover numbers, showing
that constancy is strictly stronger than monotonicity. -/
theorem not_hasConstantScaledCovers_cycleGraph_five :
    ¬ HasConstantScaledCovers (SimpleGraph.cycleGraph 5) :=
  fun h ↦ not_hasNonDecreasingScaledCovers_cycleGraph_five h.hasNonDecreasingScaledCovers

/-- The class $\mathbb{K}_2$ of triangle-free simple graphs is a monotonic scaled-cover graph
class. -/
theorem isMonotoneScaledCoverClass_cliqueFreeGraphClass_two :
    IsMonotoneScaledCoverClass (cliqueFreeGraphClass 2) :=
  ⟨isGraphClass_cliqueFreeGraphClass 2,
    fun _ _ _ _ hG ↦ Or.inr (hasNonIncreasingScaledCovers_of_cliqueFree_three hG)⟩

/-- The class $\mathbb{K}_2$ of triangle-free simple graphs is not a constant scaled-cover graph
class (witnessed by `SimpleGraph.cycleGraph 5`). -/
theorem not_isConstantScaledCoverClass_cliqueFreeGraphClass_two :
    ¬ IsConstantScaledCoverClass (cliqueFreeGraphClass 2) :=
  fun h ↦ not_hasConstantScaledCovers_cycleGraph_five
    (h.2 (SimpleGraph.cycleGraph 5) cycleGraph_five_mem_cliqueFree_two_not_colorable_two.1)

/-- The class $\mathbb{K}_5$ of $K_6$-free simple graphs is not a monotonic scaled-cover graph
class (witnessed by $C_5 * C_5$). -/
theorem not_isMonotoneScaledCoverClass_cliqueFreeGraphClass_five :
    ¬ IsMonotoneScaledCoverClass (cliqueFreeGraphClass 5) := by
  intro h
  have hmem : cliqueFreeGraphClass 5
      (coNormalProd (SimpleGraph.cycleGraph 5) (SimpleGraph.cycleGraph 5)) := by
    rw [cliqueFreeGraphClass_apply]; intro t ht
    have hle := ht.isClique.card_le_cliqueNum
    rw [ht.card_eq, cliqueNum_coNormalProd_cycleGraph_five] at hle; omega
  exact not_hasMonotoneScaledCovers_coNormalProd_cycleGraph_five
    (h.2 (coNormalProd (SimpleGraph.cycleGraph 5) (SimpleGraph.cycleGraph 5)) hmem)

end MonotonicityAndConstancy

end Papers.arxiv_2012_11052
