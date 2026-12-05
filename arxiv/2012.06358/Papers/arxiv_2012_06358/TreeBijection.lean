module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Bellin, "Degrees in random uniform
   minimal factorizations", arXiv:2012.06358, https://arxiv.org/abs/2012.06358, DOI:
   https://doi.org/10.1016/j.disc.2021.112715. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.TreeGradient
public import Papers.arxiv_2012_06358.Defs
import TauCeti.GroupTheory.Perm.SwapFactors
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Bijections Between Minimal Factorizations, Edge-Labeled Rooted Trees, and Cayley Trees

This module formalizes, under standard Lean axioms, the combinatorial bijections between minimal
factorizations of the `n`-cycle, rooted edge-labeled trees, and labeled Cayley trees, together with
the greedy edge-path reconstruction algorithm:

1. **Vertex- and edge-labeled trees `\mathcal{F}(f)` (`VertexEdgeLabeledTree`,
   `labeledTreeOfFactorization`)**: associates to every minimal factorization `f ∈ \mathfrak{M}_n`
   (`2 ≤ n`) the tree on `{1, ..., n}` with edge labeled `ℓ ∈ {1, ..., n - 1}` between `a` and `b`
   (`a ≠ b`) iff the `ℓ`-th transposition of `f` swaps `a` and `b`, and proves injectivity of
   `\mathcal{F}`.
2. **Rooted edge-labeled trees `\mathfrak{C}'_n` and vertex-label erasure `\mathcal{E}`
   (`RootedEdgeLabeledRep`, `RootedEdgeLabeledIso`, `RootedEdgeLabeledTree`,
   `eraseVertexLabels`)**: quotient of concrete rooted edge-labeled trees on `Fin n` by root- and
   edge-label-preserving graph isomorphism, rigidity (uniqueness of isomorphisms), and the map
   `\mathcal{E}(f)` rooting `\mathcal{F}(f)` at `1` and erasing vertex labels.
3. **Greedy edge-path reconstruction `Next` and `Find_k`, exact recovery of `\mathcal{F}(f)`, and
   bijectivity of `\mathcal{E}` (`nextEdgePath`, `nextStepVertex`, `findPartial`, `findFull`,
   `findFull_eraseVertexLabels`, `eraseVertexLabelsEquiv`)**: shows that the right-to-left product
   of edge transpositions on any rooted edge-labeled tree coincides with `nextStepVertex`, moves a
   vertex along the exact edges of `nextEdgePath`, and forms a single `n`-cycle, yielding the
   recovery identity `Find_n(\mathcal{E}(f)) = \mathcal{F}(f)` and the bijection
   `\mathfrak{M}_n ≃ \mathfrak{C}'_n`.

## Main declarations

- `Papers.arxiv_2012_06358.VertexEdgeLabeledTree`,
  `Papers.arxiv_2012_06358.labeledTreeOfFactorization`,
  `Papers.arxiv_2012_06358.labeledTreeOfFactorization_edgeLabel_iff`,
  `Papers.arxiv_2012_06358.labeledTreeOfFactorization_injective`
- `Papers.arxiv_2012_06358.RootedEdgeLabeledRep`,
  `Papers.arxiv_2012_06358.RootedEdgeLabeledIso`,
  `Papers.arxiv_2012_06358.rootedEdgeLabeledIso_unique`,
  `Papers.arxiv_2012_06358.RootedEdgeLabeledTree`,
  `Papers.arxiv_2012_06358.eraseVertexLabels`
- `Papers.arxiv_2012_06358.nextEdgePath`, `Papers.arxiv_2012_06358.nextStepVertex`,
  `Papers.arxiv_2012_06358.repTranspositions`,
  `Papers.arxiv_2012_06358.prefixProd_repTranspositions_last`,
  `Papers.arxiv_2012_06358.card_move_repTranspositions_eq_length_nextEdgePath`,
  `Papers.arxiv_2012_06358.sameCycle_prefixProd_repTranspositions_last`,
  `Papers.arxiv_2012_06358.findPartial`, `Papers.arxiv_2012_06358.findFull`,
  `Papers.arxiv_2012_06358.findFull_eraseVertexLabels`,
  `Papers.arxiv_2012_06358.eraseVertexLabelsEquiv`

## Source correspondence

Source file: `main.tex`

- Section 2.1 (`the bij`): `VertexEdgeLabeledTree`, `labeledTreeOfFactorization`,
  `labeledTreeOfFactorization_injective`, `RootedEdgeLabeledTree`, `eraseVertexLabels`,
  `eraseVertexLabelsEquiv`, `nextEdgePath`, `nextStepVertex`, `findPartial`, `findFull`,
  `findFull_eraseVertexLabels`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_06358

/-! ### 1. Edge Transpositions and Vertex- and Edge-Labeled Trees `\mathcal{F}(f)` -/

/-- Canonical permutation on `α` swapping the two entries of `s(a, b) : Sym2 α`
(reducing to `1` on a diagonal pair `s(a, a)`). -/
def edgeSwap {α : Type*} [DecidableEq α] : Sym2 α → Equiv.Perm α :=
  Sym2.lift ⟨Equiv.swap, fun a b ↦ Equiv.swap_comm a b⟩

theorem edgeSwap_def {α : Type*} [DecidableEq α] :
    edgeSwap (α := α) = Sym2.lift ⟨Equiv.swap, fun a b ↦ Equiv.swap_comm a b⟩ := rfl

@[simp, grind =]
theorem edgeSwap_mk {α : Type*} [DecidableEq α] (a b : α) :
    edgeSwap s(a, b) = Equiv.swap a b := rfl

private lemma edgeSwap_isSwap_of_mem_edgeSet {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    (e : G.edgeSet) : (edgeSwap e.1).IsSwap := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ a b => exact ⟨a, b, (G.mem_edgeSet.mp he).ne, rfl⟩

/-- An edge transposition `edgeSwap e.1` moves `v` iff `v` is an endpoint of `e`. -/
theorem edgeSwap_apply_ne_self_iff {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    (e : G.edgeSet) (v : α) : edgeSwap e.1 v ≠ v ↔ v ∈ e.1 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := (G.mem_edgeSet.mp he).ne
    simp only [edgeSwap_mk, Sym2.mem_iff]
    rcases eq_or_ne v a with rfl | hva
    · simp [hab.symm]
    · rcases eq_or_ne v b with rfl | hvb
      · simp [hab]
      · simp [Equiv.swap_apply_of_ne_of_ne hva hvb, hva, hvb]

private lemma map_edgeSwap {α β : Type*} [DecidableEq α] [DecidableEq β] (φ : α ≃ β)
    (e : Sym2 α) (v : α) : φ (edgeSwap e v) = edgeSwap (Sym2.map φ e) (φ v) := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [edgeSwap_mk, Sym2.map_mk]
    rcases eq_or_ne v a with rfl | hva
    · simp
    · rcases eq_or_ne v b with rfl | hvb
      · simp
      · rw [Equiv.swap_apply_of_ne_of_ne hva hvb,
          Equiv.swap_apply_of_ne_of_ne (φ.injective.ne hva) (φ.injective.ne hvb)]

private lemma permCongr_edgeSwap {α β : Type*} [DecidableEq α] [DecidableEq β] (φ : α ≃ β)
    (e : Sym2 α) : φ.permCongr (edgeSwap e) = edgeSwap (Sym2.map φ e) := by
  ext y; rw [Equiv.permCongr_apply, map_edgeSwap, Equiv.apply_symm_apply]

private lemma swap_eq_swap_iff {α : Type*} [DecidableEq α] {a b c d : α} (hab : a ≠ b) :
    Equiv.swap a b = Equiv.swap c d ↔ s(a, b) = s(c, d) := by
  constructor
  · intro h
    have hmove : Equiv.swap c d a = b := by rw [← h, Equiv.swap_apply_left]
    have hne : Equiv.swap c d a ≠ a := by rw [hmove]; exact hab.symm
    rcases eq_or_ne a c with rfl | hac
    · rw [Equiv.swap_apply_left] at hmove; subst hmove; rfl
    · rcases eq_or_ne a d with rfl | had
      · rw [Equiv.swap_apply_right] at hmove; subst hmove; exact Sym2.eq_swap
      · exact (hne (Equiv.swap_apply_of_ne_of_ne hac had)).elim
  · intro hs
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Equiv.swap_comm _ _]

/-- A vertex- and edge-labeled tree on `vertexSet n = {1, ..., n}` whose `n - 1` edges are
bijectively labeled by `vertexSet (n - 1) = {1, ..., n - 1}`. -/
@[ext]
structure VertexEdgeLabeledTree (n : ℕ) where
  /-- Underlying simple graph on `{1, ..., n}`. -/
  graph : SimpleGraph (vertexSet n)
  /-- Proof that `graph` is a combinatorial tree. -/
  isTree : graph.IsTree
  /-- Bijective edge labeling into `{1, ..., n - 1}`. -/
  edgeLabel : graph.edgeSet ≃ vertexSet (n - 1)

/-- Extensionality criterion for `VertexEdgeLabeledTree n` from equality of underlying graphs and
pointwise agreement of edge labels. -/
theorem VertexEdgeLabeledTree.ext_of_graph_eq {n : ℕ} {T₁ T₂ : VertexEdgeLabeledTree n}
    (hG : T₁.graph = T₂.graph)
    (hL : ∀ (e : Sym2 (vertexSet n)) (he : e ∈ T₁.graph.edgeSet),
      T₁.edgeLabel ⟨e, he⟩ = T₂.edgeLabel ⟨e, hG ▸ he⟩) : T₁ = T₂ := by
  rcases T₁ with ⟨G₁, hT₁, L₁⟩; rcases T₂ with ⟨G₂, hT₂, L₂⟩
  dsimp only at hG hL; subst hG
  have hTeq : hT₁ = hT₂ := Subsingleton.elim _ _; subst hTeq
  congr 1; ext ⟨e, he⟩; exact congrArg Subtype.val (hL e he)

/-- Underlying graph on `vertexSet n` generated by the transpositions of `f`, with an edge between
distinct `a` and `b` iff some factor of `f` equals `Equiv.swap a b`. -/
def factorizationGraph {n : ℕ} (f : MinimalFactorization n) : SimpleGraph (vertexSet n) where
  Adj a b := a ≠ b ∧ ∃ i : Fin (n - 1), f.transpositions i = Equiv.swap a b
  symm := ⟨fun _ _ ⟨hab, i, hi⟩ ↦ ⟨hab.symm, i, by rw [hi, Equiv.swap_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp, grind =]
theorem factorizationGraph_adj {n : ℕ} (f : MinimalFactorization n) (a b : vertexSet n) :
    (factorizationGraph f).Adj a b ↔
      a ≠ b ∧ ∃ i : Fin (n - 1), f.transpositions i = Equiv.swap a b := Iff.rfl

/-- Canonical edge in `factorizationGraph f` associated to transposition index `i`. -/
noncomputable def factorizationEdgeOfIndex {n : ℕ} (f : MinimalFactorization n)
    (i : Fin (n - 1)) : (factorizationGraph f).edgeSet :=
  let hswap := f.isSwap i
  let a := Classical.choose hswap
  let b := Classical.choose (Classical.choose_spec hswap)
  have hb := Classical.choose_spec (Classical.choose_spec hswap)
  ⟨s(a, b), (factorizationGraph f).mem_edgeSet.mpr ⟨hb.1, i, hb.2⟩⟩

private lemma factorizationEdgeOfIndex_val_eq_iff {n : ℕ} (f : MinimalFactorization n)
    (i : Fin (n - 1)) {a b : vertexSet n} (_hab : a ≠ b) :
    (factorizationEdgeOfIndex f i).1 = s(a, b) ↔ f.transpositions i = Equiv.swap a b := by
  dsimp only [factorizationEdgeOfIndex]
  have hb := Classical.choose_spec (Classical.choose_spec (f.isSwap i))
  rw [← swap_eq_swap_iff hb.1]; exact ⟨fun h ↦ hb.2.trans h, fun h ↦ hb.2.symm.trans h⟩

private lemma edgeSwap_factorizationEdgeOfIndex {n : ℕ} (f : MinimalFactorization n)
    (i : Fin (n - 1)) : edgeSwap (factorizationEdgeOfIndex f i).1 = f.transpositions i := by
  dsimp only [factorizationEdgeOfIndex]
  have hb := Classical.choose_spec (Classical.choose_spec (f.isSwap i))
  rw [edgeSwap_mk]; exact hb.2.symm

private lemma reachable_of_perm_reachable {V : Type*} {G : SimpleGraph V} {σ : Equiv.Perm V}
    (hstep : ∀ v : V, G.Reachable v (σ v)) {u w : V} (hsc : σ.SameCycle u w) :
    G.Reachable u w := by
  have hpow : ∀ (k : ℕ) (x : V), G.Reachable x ((σ ^ k) x) := by
    intro k; induction k with
    | zero => intro x; simp
    | succ k ih => intro x; rw [pow_succ', Equiv.Perm.mul_apply]; exact (ih x).trans (hstep _)
  obtain ⟨z, rfl⟩ := hsc; rcases z with k | k
  · simpa using hpow k u
  · have hback : G.Reachable ((σ ^ Int.negSucc k) u) ((σ ^ (k + 1)) ((σ ^ Int.negSucc k) u)) :=
      hpow (k + 1) _
    rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add,
      show ((k + 1 : ℕ) : ℤ) + Int.negSucc k = 0 by omega, zpow_zero, Equiv.Perm.coe_one,
      id_eq] at hback
    exact hback.symm

private lemma connected_factorizationGraph {n : ℕ} (hn : 2 ≤ n) (f : MinimalFactorization n) :
    (factorizationGraph f).Connected := by
  have _ : Nonempty (vertexSet n) := ⟨⟨1, one_mem_vertexSet (by omega)⟩⟩
  have htrans : ∀ (i : Fin (n - 1)) (v : vertexSet n),
      (factorizationGraph f).Reachable v (f.transpositions i v) := by
    intro i v; obtain ⟨a, b, hab, heq⟩ := f.isSwap i
    have hadj : (factorizationGraph f).Adj a b := ⟨hab, i, heq⟩; rw [heq]
    rcases eq_or_ne v a with rfl | hva
    · rw [Equiv.swap_apply_left]; exact hadj.reachable
    · rcases eq_or_ne v b with rfl | hvb
      · rw [Equiv.swap_apply_right]; exact hadj.symm.reachable
      · rw [Equiv.swap_apply_of_ne_of_ne hva hvb]
  have hpref : ∀ (j : Fin (n - 1 + 1)) (v : vertexSet n),
      (factorizationGraph f).Reachable v (prefixProd f.transpositions j v) := by
    refine Fin.induction (fun v ↦ by simp) (fun i ih v ↦ ?_)
    rw [prefixProd_succ, Equiv.Perm.mul_apply]; exact (ih v).trans (htrans i _)
  have hlong : ∀ v : vertexSet n, (factorizationGraph f).Reachable v (longCycle n v) :=
    fun v ↦ f.prod_eq ▸ hpref (Fin.last (n - 1)) v
  exact SimpleGraph.Connected.mk fun u w ↦
    reachable_of_perm_reachable hlong (sameCycle_longCycle (by omega) u w)

private lemma isTree_and_bijective_factorization {n : ℕ} (hn : 2 ≤ n)
    (f : MinimalFactorization n) :
    (factorizationGraph f).IsTree ∧ Function.Bijective (factorizationEdgeOfIndex f) := by
  have hconn := connected_factorizationGraph hn f
  have hsurj : Function.Surjective (factorizationEdgeOfIndex f) := by
    rintro ⟨e, he⟩; induction e using Sym2.ind with | _ a b =>
      obtain ⟨hab, i, hi⟩ := (factorizationGraph f).mem_edgeSet.mp he
      exact ⟨i, Subtype.ext ((factorizationEdgeOfIndex_val_eq_iff f i hab).mpr hi)⟩
  have hle1 := Nat.card_le_card_of_surjective _ hsurj
  have hle2 := hconn.card_vert_le_card_edgeSet_add_one
  have hcardV : Nat.card (vertexSet n) = n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_vertexSet]
  have hcardFin : Nat.card (Fin (n - 1)) = n - 1 := Nat.card_fin (n - 1)
  have hcardE : Nat.card (factorizationGraph f).edgeSet = n - 1 := by omega
  have _ : Fintype (factorizationGraph f).edgeSet := Fintype.ofFinite _
  refine ⟨SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, by omega⟩, ?_⟩
  rw [Fintype.bijective_iff_surjective_and_card]
  exact ⟨hsurj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcardE]⟩

/-- For `2 ≤ n` and `f : MinimalFactorization n`, `factorizationGraph f` is a tree. -/
theorem factorizationGraph_isTree {n : ℕ} (hn : 2 ≤ n) (f : MinimalFactorization n) :
    (factorizationGraph f).IsTree := (isTree_and_bijective_factorization hn f).1

/-- For `2 ≤ n` and `f : MinimalFactorization n`, `factorizationEdgeOfIndex f` is bijective. -/
theorem factorizationEdgeOfIndex_bijective {n : ℕ} (hn : 2 ≤ n) (f : MinimalFactorization n) :
    Function.Bijective (factorizationEdgeOfIndex f) := (isTree_and_bijective_factorization hn f).2

/-- The vertex- and edge-labeled tree `\mathcal{F}(f)` associated to a minimal factorization
`f : MinimalFactorization n` (`2 ≤ n`), with an edge labeled `ℓ ∈ {1, ..., n - 1}` between distinct
`a` and `b` iff `f`'s `ℓ`-th transposition swaps `a` and `b`. -/
noncomputable def labeledTreeOfFactorization {n : ℕ} (hn : 2 ≤ n)
    (f : MinimalFactorization n) : VertexEdgeLabeledTree n where
  graph := factorizationGraph f
  isTree := factorizationGraph_isTree hn f
  edgeLabel :=
    (Equiv.ofBijective (factorizationEdgeOfIndex f)
      (factorizationEdgeOfIndex_bijective hn f)).symm.trans (finOrderIsoVertexSet (n - 1)).toEquiv

@[simp, grind =]
theorem labeledTreeOfFactorization_graph {n : ℕ} (hn : 2 ≤ n) (f : MinimalFactorization n) :
    (labeledTreeOfFactorization hn f).graph = factorizationGraph f := rfl

private lemma labeledTreeOfFactorization_edgeLabel_symm {n : ℕ} (hn : 2 ≤ n)
    (f : MinimalFactorization n) (ℓ : vertexSet (n - 1)) :
    ((labeledTreeOfFactorization hn f).edgeLabel.symm ℓ).1 =
      (factorizationEdgeOfIndex f ((finOrderIsoVertexSet (n - 1)).symm ℓ)).1 := rfl

/-- Characterization of `(labeledTreeOfFactorization hn f).edgeLabel.symm ℓ`: for distinct
`a, b ∈ vertexSet n`, the edge labeled `ℓ` has endpoints `s(a, b)` iff the corresponding
transposition of `f` equals `Equiv.swap a b`. -/
theorem labeledTreeOfFactorization_edgeLabel_symm_eq_iff {n : ℕ} (hn : 2 ≤ n)
    (f : MinimalFactorization n) (ℓ : vertexSet (n - 1)) {a b : vertexSet n} (hab : a ≠ b) :
    ((labeledTreeOfFactorization hn f).edgeLabel.symm ℓ).1 = s(a, b) ↔
      f.transpositions ((finOrderIsoVertexSet (n - 1)).symm ℓ) = Equiv.swap a b := by
  rw [labeledTreeOfFactorization_edgeLabel_symm]; exact factorizationEdgeOfIndex_val_eq_iff f _ hab

/-- Full characterization of `\mathcal{F}(f)`: an edge between `a` and `b` in
`labeledTreeOfFactorization hn f` carries label `ℓ ∈ vertexSet (n - 1)` iff `a ≠ b` and the
corresponding transposition of `f` equals `Equiv.swap a b`. -/
theorem labeledTreeOfFactorization_edgeLabel_iff {n : ℕ} (hn : 2 ≤ n)
    (f : MinimalFactorization n) (a b : vertexSet n) (ℓ : vertexSet (n - 1)) :
    (∃ he : s(a, b) ∈ (labeledTreeOfFactorization hn f).graph.edgeSet,
      (labeledTreeOfFactorization hn f).edgeLabel ⟨s(a, b), he⟩ = ℓ) ↔
      a ≠ b ∧ f.transpositions ((finOrderIsoVertexSet (n - 1)).symm ℓ) = Equiv.swap a b := by
  constructor
  · rintro ⟨he, rfl⟩
    have hab : a ≠ b := ((labeledTreeOfFactorization hn f).graph.mem_edgeSet.mp he).ne
    refine ⟨hab, (labeledTreeOfFactorization_edgeLabel_symm_eq_iff hn f _ hab).mp ?_⟩
    rw [Equiv.symm_apply_apply]
  · rintro ⟨hab, hswap⟩
    have he : s(a, b) ∈ (labeledTreeOfFactorization hn f).graph.edgeSet :=
      (factorizationGraph f).mem_edgeSet.mpr ⟨hab, _, hswap⟩
    refine ⟨he, (labeledTreeOfFactorization hn f).edgeLabel.symm.injective (Subtype.ext ?_)⟩
    rw [Equiv.symm_apply_apply]
    exact ((labeledTreeOfFactorization_edgeLabel_symm_eq_iff hn f ℓ hab).mpr hswap).symm

/-- Swapping the endpoints of the `i`-th labeled edge in `\mathcal{F}(f)` recovers
`f.transpositions i`. -/
theorem edgeSwap_labeledTreeOfFactorization {n : ℕ} (hn : 2 ≤ n) (f : MinimalFactorization n)
    (i : Fin (n - 1)) :
    edgeSwap ((labeledTreeOfFactorization hn f).edgeLabel.symm
      (finOrderIsoVertexSet (n - 1) i)).1 = f.transpositions i := by
  rw [labeledTreeOfFactorization_edgeLabel_symm, OrderIso.symm_apply_apply,
    edgeSwap_factorizationEdgeOfIndex]

/-- The map `\mathcal{F}` (`labeledTreeOfFactorization hn`) is injective on
`MinimalFactorization n`. -/
theorem labeledTreeOfFactorization_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (labeledTreeOfFactorization hn) := by
  intro f₁ f₂ h; ext i : 2
  rw [← edgeSwap_labeledTreeOfFactorization hn f₁ i,
    ← edgeSwap_labeledTreeOfFactorization hn f₂ i, h]

/-! ### 2. Rooted Edge-Labeled Trees `\mathfrak{C}'_n`, Rigidity, and `\mathcal{E}` -/

/-- Image of an edge `e ∈ G₁.edgeSet` under a graph isomorphism `φ : G₁ ≃g G₂`. -/
def isoMapEdge {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂)
    (e : G₁.edgeSet) : G₂.edgeSet :=
  ⟨Sym2.map φ e.1, by
    rcases e with ⟨e, he⟩; induction e using Sym2.ind with
    | _ u v => exact G₂.mem_edgeSet.mpr (φ.map_rel_iff'.mpr (G₁.mem_edgeSet.mp he))⟩

@[simp, grind =]
theorem isoMapEdge_coe {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂)
    (e : G₁.edgeSet) : (isoMapEdge φ e).1 = Sym2.map φ e.1 := rfl

/-- Edge-set equivalence induced by a graph isomorphism `φ : G₁ ≃g G₂`. -/
def isoEdgeEquiv {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) :
    G₁.edgeSet ≃ G₂.edgeSet where
  toFun := isoMapEdge φ
  invFun := isoMapEdge φ.symm
  left_inv e := Subtype.ext <| by
    rcases e with ⟨s, _⟩; induction s using Sym2.ind with | _ u v => simp [isoMapEdge_coe]
  right_inv e := Subtype.ext <| by
    rcases e with ⟨s, _⟩; induction s using Sym2.ind with | _ u v => simp [isoMapEdge_coe]

/-- Graph isomorphism `G.comap φ ≃g G` induced by any vertex equivalence `φ : V₁ ≃ V₂`. -/
def comapIso {V₁ V₂ : Type*} (G : SimpleGraph V₂) (φ : V₁ ≃ V₂) : G.comap φ ≃g G where
  toEquiv := φ
  map_rel_iff' := by intro _ _; rfl

/-- Concrete representative on `Fin n` of a rooted tree with `n - 1` edges bijectively labeled by
`vertexSet (n - 1) = {1, ..., n - 1}`. -/
structure RootedEdgeLabeledRep (n : ℕ) where
  /-- Underlying simple graph on `Fin n`. -/
  graph : SimpleGraph (Fin n)
  /-- Proof that `graph` is a combinatorial tree. -/
  isTree : graph.IsTree
  /-- Distinguished root vertex in `Fin n`. -/
  root : Fin n
  /-- Bijective edge labeling into `{1, ..., n - 1}`. -/
  edgeLabel : graph.edgeSet ≃ vertexSet (n - 1)

/-- Classical `Finite` instance on `RootedEdgeLabeledRep n`. -/
noncomputable instance instFiniteRootedEdgeLabeledRep (n : ℕ) :
    Finite (RootedEdgeLabeledRep n) := by
  refine Finite.of_injective
    (fun R : RootedEdgeLabeledRep n ↦
      (R.graph.Adj, R.root, fun ℓ : vertexSet (n - 1) ↦ (R.edgeLabel.symm ℓ).1)) ?_
  rintro ⟨G₁, hT₁, r₁, L₁⟩ ⟨G₂, hT₂, r₂, L₂⟩ h
  simp only [Prod.mk.injEq] at h; rcases h with ⟨hAdj, hr, hL⟩
  have hG : G₁ = G₂ := SimpleGraph.ext hAdj; subst hG hr
  have hTeq : hT₁ = hT₂ := Subsingleton.elim _ _; subst hTeq
  congr 1; apply Equiv.symm_bijective.injective
  ext ℓ : 1; exact Subtype.ext (congrFun hL ℓ)

/-- Classical `Fintype` instance on `RootedEdgeLabeledRep n`. -/
noncomputable instance instFintypeRootedEdgeLabeledRep (n : ℕ) :
    Fintype (RootedEdgeLabeledRep n) :=
  @Fintype.ofFinite (RootedEdgeLabeledRep n) (instFiniteRootedEdgeLabeledRep n)

/-- Root- and edge-label-preserving graph isomorphism relation between two concrete representatives
`R₁, R₂ : RootedEdgeLabeledRep n`. -/
def RootedEdgeLabeledIso {n : ℕ} (R₁ R₂ : RootedEdgeLabeledRep n) : Prop :=
  ∃ φ : R₁.graph ≃g R₂.graph,
    φ R₁.root = R₂.root ∧ ∀ e : R₁.graph.edgeSet, R₂.edgeLabel (isoMapEdge φ e) = R₁.edgeLabel e

theorem rootedEdgeLabeledIso_def {n : ℕ} (R₁ R₂ : RootedEdgeLabeledRep n) :
    RootedEdgeLabeledIso R₁ R₂ ↔ ∃ φ : R₁.graph ≃g R₂.graph,
      φ R₁.root = R₂.root ∧
        ∀ e : R₁.graph.edgeSet, R₂.edgeLabel (isoMapEdge φ e) = R₁.edgeLabel e := Iff.rfl

/-- **Rigidity of rooted edge-labeled trees**: any two root- and edge-label-preserving graph
isomorphisms between `R₁` and `R₂` are identical. -/
theorem rootedEdgeLabeledIso_unique {n : ℕ} {R₁ R₂ : RootedEdgeLabeledRep n}
    (φ₁ φ₂ : R₁.graph ≃g R₂.graph) (hr₁ : φ₁ R₁.root = R₂.root) (hr₂ : φ₂ R₁.root = R₂.root)
    (hL₁ : ∀ e : R₁.graph.edgeSet, R₂.edgeLabel (isoMapEdge φ₁ e) = R₁.edgeLabel e)
    (hL₂ : ∀ e : R₁.graph.edgeSet, R₂.edgeLabel (isoMapEdge φ₂ e) = R₁.edgeLabel e) :
    φ₁ = φ₂ := by
  ext v : 1
  suffices h : ∀ d (w : Fin n), R₁.graph.vertexLength R₁.root w = d → φ₁ w = φ₂ w from h _ v rfl
  intro d; induction d with
  | zero => intro w hw; rw [R₁.isTree.vertexLength_eq_zero_iff.mp hw, hr₁, hr₂]
  | succ d ih =>
    intro w hw
    have hne : w ≠ R₁.root := by rintro rfl; rw [SimpleGraph.vertexLength_self] at hw; omega
    let p := R₁.isTree.treeParent R₁.root w
    have hp_eq : φ₁ p = φ₂ p := ih p <| by
      have hlen := R₁.isTree.vertexLength_treeParent_add_one hne
      change R₁.graph.vertexLength R₁.root p + 1 = R₁.graph.vertexLength R₁.root w at hlen; omega
    have hadj : R₁.graph.Adj p w := R₁.isTree.adj_treeParent hne
    let e : R₁.graph.edgeSet := ⟨s(p, w), R₁.graph.mem_edgeSet.mpr hadj⟩
    have hs : s(φ₁ p, φ₁ w) = s(φ₂ p, φ₂ w) :=
      congrArg Subtype.val (R₂.edgeLabel.injective ((hL₁ e).trans (hL₂ e).symm))
    rw [hp_eq] at hs
    rcases Sym2.eq_iff.mp hs with ⟨_, hvw⟩ | ⟨_, hwp⟩
    · exact hvw
    · exact (hadj.ne (φ₁.injective (hp_eq.trans hwp.symm))).elim

/-- Root- and edge-label-preserving isomorphism forms an equivalence relation on
`RootedEdgeLabeledRep n`. -/
def rootedEdgeLabeledSetoid (n : ℕ) : Setoid (RootedEdgeLabeledRep n) where
  r := RootedEdgeLabeledIso
  iseqv := ⟨
    fun _ ↦ ⟨SimpleGraph.Iso.refl, rfl, fun _ ↦ congrArg _ (Subtype.ext (by simp))⟩,
    fun ⟨φ, hr, hL⟩ ↦ ⟨φ.symm, by rw [← hr]; simp, fun e ↦ by
      have he : isoMapEdge φ (isoMapEdge φ.symm e) = e := (isoEdgeEquiv φ).apply_symm_apply e
      rw [← hL (isoMapEdge φ.symm e), he]⟩,
    fun ⟨φ₁, hr₁, hL₁⟩ ⟨φ₂, hr₂, hL₂⟩ ↦ ⟨φ₁.trans φ₂, by simp [hr₁, hr₂], fun e ↦ by
      have he : isoMapEdge (φ₁.trans φ₂) e = isoMapEdge φ₂ (isoMapEdge φ₁ e) :=
        Subtype.ext (by simp [Sym2.map_map])
      rw [he, hL₂, hL₁]⟩⟩

/-- The type `\mathfrak{C}'_n` of rooted trees with `n` unlabeled vertices and `n - 1` edges
bijectively labeled from `1` to `n - 1`, realized as the isomorphism quotient of
`RootedEdgeLabeledRep n`. -/
def RootedEdgeLabeledTree (n : ℕ) : Type := Quotient (rootedEdgeLabeledSetoid n)

/-- Classical `Fintype` instance on `RootedEdgeLabeledTree n`. -/
noncomputable instance instFintypeRootedEdgeLabeledTree (n : ℕ) :
    Fintype (RootedEdgeLabeledTree n) :=
  @Fintype.ofFinite (RootedEdgeLabeledTree n)
    (@Quotient.finite (RootedEdgeLabeledRep n) (instFiniteRootedEdgeLabeledRep n)
      (rootedEdgeLabeledSetoid n))

/-- Transport a `VertexEdgeLabeledTree n` along `finOrderIsoVertexSet n : Fin n ≃o vertexSet n`,
rooting at vertex `1` (`1 ≤ n`), to obtain a concrete `RootedEdgeLabeledRep n`. -/
def repOfVertexEdgeLabeledTree {n : ℕ} (hn : 1 ≤ n) (T : VertexEdgeLabeledTree n) :
    RootedEdgeLabeledRep n :=
  let φ₀ := (finOrderIsoVertexSet n).toEquiv; let iso := comapIso T.graph φ₀
  { graph := T.graph.comap φ₀
    isTree := by exact iso.isTree_iff.mpr T.isTree
    root := φ₀.symm ⟨1, one_mem_vertexSet hn⟩
    edgeLabel := (isoEdgeEquiv iso).trans T.edgeLabel }

/-- Concrete representative on `Fin n` of `\mathcal{E}(f)` for `f : MinimalFactorization n`
(`2 ≤ n`). -/
noncomputable def eraseVertexLabelsRep {n : ℕ} (hn : 2 ≤ n) (f : MinimalFactorization n) :
    RootedEdgeLabeledRep n :=
  repOfVertexEdgeLabeledTree (by omega) (labeledTreeOfFactorization hn f)

/-- Vertex-label erasure map `\mathcal{E} : \mathfrak{M}_n → \mathfrak{C}'_n` (`2 ≤ n`), rooting
`\mathcal{F}(f)` at vertex `1` and passing to the isomorphism class of rooted edge-labeled trees. -/
noncomputable def eraseVertexLabels {n : ℕ} (hn : 2 ≤ n) (f : MinimalFactorization n) :
    RootedEdgeLabeledTree n :=
  ⟦eraseVertexLabelsRep hn f⟧

theorem eraseVertexLabels_def {n : ℕ} (hn : 2 ≤ n) (f : MinimalFactorization n) :
    eraseVertexLabels hn f = ⟦eraseVertexLabelsRep hn f⟧ := rfl

/-! ### 3. Greedy Edge-Path Algorithm `Next`, `Find_k`, and Bijectivity of `\mathcal{E}` -/

/-- Edge labels strictly greater than `bound` whose edge in `R` is incident to `v`. -/
noncomputable def incidentLargerLabels {n : ℕ} (R : RootedEdgeLabeledRep n) (bound : ℕ)
    (v : Fin n) : Finset (vertexSet (n - 1)) :=
  @Finset.filter (vertexSet (n - 1))
    (fun ℓ : vertexSet (n - 1) ↦ v ∈ (R.edgeLabel.symm ℓ).1 ∧ bound < ℓ.1)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

@[simp, grind =]
theorem mem_incidentLargerLabels {n : ℕ} {R : RootedEdgeLabeledRep n} {bound : ℕ} {v : Fin n}
    {ℓ : vertexSet (n - 1)} :
    ℓ ∈ incidentLargerLabels R bound v ↔ v ∈ (R.edgeLabel.symm ℓ).1 ∧ bound < ℓ.1 := by
  unfold incidentLargerLabels; simp

/-- Parameterized greedy increasing-edge-label path in `R` starting at `v` using only incident
edges whose label strictly exceeds `bound`. -/
noncomputable def nextEdgePathAux {n : ℕ} (R : RootedEdgeLabeledRep n) (bound : ℕ) (v : Fin n) :
    List R.graph.edgeSet :=
  if hS : (incidentLargerLabels R bound v).Nonempty then
    let ℓ₀ := (incidentLargerLabels R bound v).min' hS
    let e₀ := R.edgeLabel.symm ℓ₀
    e₀ :: nextEdgePathAux R ℓ₀.1 (edgeSwap e₀.1 v)
  else []
termination_by n - bound
decreasing_by
  have hmem := mem_incidentLargerLabels.mp (Finset.min'_mem (incidentLargerLabels R bound v) hS)
  have hℓ := mem_vertexSet_iff.mp ((incidentLargerLabels R bound v).min' hS).2; omega

/-- Simplification of `nextEdgePathAux` when no incident edge has label strictly above `bound`. -/
theorem nextEdgePathAux_of_not_nonempty {n : ℕ} {R : RootedEdgeLabeledRep n} {bound : ℕ}
    {v : Fin n} (hS : ¬ (incidentLargerLabels R bound v).Nonempty) :
    nextEdgePathAux R bound v = [] := by
  rw [nextEdgePathAux]; exact dite_eq_right_of_eq_false (eq_false hS)

/-- Unfolding of `nextEdgePathAux` when `incidentLargerLabels R bound v` is nonempty. -/
theorem nextEdgePathAux_of_nonempty {n : ℕ} {R : RootedEdgeLabeledRep n} {bound : ℕ}
    {v : Fin n} (hS : (incidentLargerLabels R bound v).Nonempty) :
    nextEdgePathAux R bound v =
      let ℓ₀ := (incidentLargerLabels R bound v).min' hS
      let e₀ := R.edgeLabel.symm ℓ₀
      e₀ :: nextEdgePathAux R ℓ₀.1 (edgeSwap e₀.1 v) := by
  rw [nextEdgePathAux]; exact dite_eq_left_of_eq_true (eq_true hS)

private lemma nextEdgePathAux_congr_bound {n : ℕ} (R : RootedEdgeLabeledRep n) {b₁ b₂ : ℕ}
    (v : Fin n) (h : incidentLargerLabels R b₁ v = incidentLargerLabels R b₂ v) :
    nextEdgePathAux R b₁ v = nextEdgePathAux R b₂ v := by
  by_cases hS₁ : (incidentLargerLabels R b₁ v).Nonempty
  · have hS₂ : (incidentLargerLabels R b₂ v).Nonempty := h ▸ hS₁
    have hmin : (incidentLargerLabels R b₁ v).min' hS₁ =
        (incidentLargerLabels R b₂ v).min' hS₂ := by congr 1
    rw [nextEdgePathAux_of_nonempty hS₁, nextEdgePathAux_of_nonempty hS₂]; dsimp only; rw [hmin]
  · exact (nextEdgePathAux_of_not_nonempty hS₁).trans
      (nextEdgePathAux_of_not_nonempty (h ▸ hS₁)).symm

/-- The greedy increasing-edge-label path in `R` starting at `v`. -/
noncomputable def nextEdgePath {n : ℕ} (R : RootedEdgeLabeledRep n) (v : Fin n) :
    List R.graph.edgeSet := nextEdgePathAux R 0 v

theorem nextEdgePath_def {n : ℕ} (R : RootedEdgeLabeledRep n) (v : Fin n) :
    nextEdgePath R v = nextEdgePathAux R 0 v := rfl

/-- Endpoint `Next(R, v)` reached by starting at `v` and traversing `nextEdgePath R v`. -/
noncomputable def nextStepVertex {n : ℕ} (R : RootedEdgeLabeledRep n) (v : Fin n) : Fin n :=
  (nextEdgePath R v).foldl (fun u e ↦ edgeSwap e.1 u) v

theorem nextStepVertex_def {n : ℕ} (R : RootedEdgeLabeledRep n) (v : Fin n) :
    nextStepVertex R v = (nextEdgePath R v).foldl (fun u e ↦ edgeSwap e.1 u) v := rfl

/-- Ordered `(n - 1)`-tuple of edge transpositions of `R`, where index `i` swaps the two endpoints
of the edge labeled `i + 1`. -/
def repTranspositions {n : ℕ} (R : RootedEdgeLabeledRep n) (i : Fin (n - 1)) :
    Equiv.Perm (Fin n) :=
  edgeSwap (R.edgeLabel.symm (finOrderIsoVertexSet (n - 1) i)).1

theorem repTranspositions_def {n : ℕ} (R : RootedEdgeLabeledRep n) (i : Fin (n - 1)) :
    repTranspositions R i =
      edgeSwap (R.edgeLabel.symm (finOrderIsoVertexSet (n - 1) i)).1 := rfl

private lemma nextEdgePathAux_ge_last {n : ℕ} (R : RootedEdgeLabeledRep n) (v : Fin n) :
    nextEdgePathAux R (n - 1) v = [] := by
  refine nextEdgePathAux_of_not_nonempty fun ⟨ℓ, hℓ⟩ ↦ ?_
  have h1 := (mem_incidentLargerLabels.mp hℓ).2
  have h2 := (mem_vertexSet_iff.mp ℓ.2).2; omega

private lemma step_nextEdgePathAux_prefixProd {n : ℕ} (R : RootedEdgeLabeledRep n) (v : Fin n)
    (j : Fin (n - 1)) :
    let u_cur := prefixProd (repTranspositions R) j.castSucc v
    let u_nxt := prefixProd (repTranspositions R) j.succ v
    let e_j := R.edgeLabel.symm (finOrderIsoVertexSet (n - 1) j)
    (u_cur = u_nxt ∧ nextEdgePathAux R j.1 u_cur = nextEdgePathAux R j.succ.1 u_nxt) ∨
      (u_cur ≠ u_nxt ∧
        nextEdgePathAux R j.1 u_cur = e_j :: nextEdgePathAux R j.succ.1 u_nxt) := by
  dsimp only
  let u_cur := prefixProd (repTranspositions R) j.castSucc v
  let ℓ_j := finOrderIsoVertexSet (n - 1) j; let e_j := R.edgeLabel.symm ℓ_j
  have hstep_u : prefixProd (repTranspositions R) j.succ v = edgeSwap e_j.1 u_cur := by
    rw [prefixProd_succ, Equiv.Perm.mul_apply, repTranspositions_def]
  by_cases hmem : u_cur ∈ e_j.1
  · right
    have hne : edgeSwap e_j.1 u_cur ≠ u_cur := (edgeSwap_apply_ne_self_iff e_j u_cur).mpr hmem
    refine ⟨by rw [hstep_u]; exact hne.symm, ?_⟩
    have hℓ_mem : ℓ_j ∈ incidentLargerLabels R j.1 u_cur := by
      rw [mem_incidentLargerLabels]; refine ⟨hmem, ?_⟩
      change j.1 < (finOrderIsoVertexSet (n - 1) j).1; rw [coe_finOrderIsoVertexSet_apply]; omega
    have hS : (incidentLargerLabels R j.1 u_cur).Nonempty := ⟨ℓ_j, hℓ_mem⟩
    have hmin : (incidentLargerLabels R j.1 u_cur).min' hS = ℓ_j := by
      refine le_antisymm (Finset.min'_le _ _ hℓ_mem) ?_
      have hm := (mem_incidentLargerLabels.mp (Finset.min'_mem _ hS)).2
      rw [Subtype.mk_le_mk, coe_finOrderIsoVertexSet_apply]; omega
    rw [nextEdgePathAux_of_nonempty hS]; dsimp only
    rw [hmin, hstep_u, show ℓ_j.1 = j.succ.1 by rw [coe_finOrderIsoVertexSet_apply, Fin.val_succ]]
  · left
    have hfix : edgeSwap e_j.1 u_cur = u_cur := by
      by_contra hne; exact hmem ((edgeSwap_apply_ne_self_iff e_j u_cur).mp hne)
    have hu_eq : u_cur = prefixProd (repTranspositions R) j.succ v := by rw [hstep_u, hfix]
    refine ⟨hu_eq, ?_⟩; rw [← hu_eq]; apply nextEdgePathAux_congr_bound; ext ℓ
    simp only [mem_incidentLargerLabels, Fin.val_succ]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩
    by_contra hle
    have hℓ_val : ℓ.1 = ℓ_j.1 := by rw [coe_finOrderIsoVertexSet_apply]; omega
    have hℓ_eq : ℓ = ℓ_j := Subtype.ext hℓ_val
    rw [hℓ_eq] at h1; exact hmem h1

/-- **Key Trajectory Lemma (endpoint)**: applying all `n - 1` edge transpositions of `R` in order
sends every vertex `v` to `nextStepVertex R v`. -/
theorem prefixProd_repTranspositions_last {n : ℕ} (R : RootedEdgeLabeledRep n) (v : Fin n) :
    prefixProd (repTranspositions R) (Fin.last (n - 1)) v = nextStepVertex R v := by
  let inv : Fin (n - 1 + 1) → Fin n := fun j ↦
    (nextEdgePathAux R j.1 (prefixProd (repTranspositions R) j v)).foldl
      (fun u e ↦ edgeSwap e.1 u) (prefixProd (repTranspositions R) j v)
  have hconst : ∀ j : Fin (n - 1 + 1), inv j = inv 0 := by
    refine Fin.induction rfl (fun j ih ↦ ?_); rw [← ih]; dsimp only [inv]
    rcases step_nextEdgePathAux_prefixProd R v j with ⟨hu, hp⟩ | ⟨_, hp⟩
    · rw [Fin.val_castSucc]; exact congrArg₂ (List.foldl _) hu.symm hp.symm
    · rw [Fin.val_castSucc, hp, List.foldl_cons, prefixProd_succ, Equiv.Perm.mul_apply,
        repTranspositions_def]
  have hlast := hconst (Fin.last (n - 1)); dsimp only [inv] at hlast
  simpa [Fin.val_last, nextEdgePathAux_ge_last, nextEdgePath_def, nextStepVertex_def] using hlast

/-- **Key Trajectory Lemma (move count)**: the number of transposition steps `i : Fin (n - 1)` at
which `prefixProd (repTranspositions R)` moves `v` equals `(nextEdgePath R v).length`. -/
theorem card_move_repTranspositions_eq_length_nextEdgePath {n : ℕ} (R : RootedEdgeLabeledRep n)
    (v : Fin n) :
    (Finset.univ.filter fun i : Fin (n - 1) ↦
      prefixProd (repTranspositions R) i.castSucc v ≠
        prefixProd (repTranspositions R) i.succ v).card = (nextEdgePath R v).length := by
  let P : Fin (n - 1) → Prop := fun i ↦
    prefixProd (repTranspositions R) i.castSucc v ≠ prefixProd (repTranspositions R) i.succ v
  let _ : DecidablePred P := fun _ ↦ Classical.propDecidable _
  let inv : Fin (n - 1 + 1) → ℕ := fun j ↦
    (Finset.univ.filter fun i : Fin (n - 1) ↦ i.1 < j.1 ∧ P i).card +
      (nextEdgePathAux R j.1 (prefixProd (repTranspositions R) j v)).length
  have hconst : ∀ j : Fin (n - 1 + 1), inv j = inv 0 := by
    refine Fin.induction rfl (fun j ih ↦ ?_); rw [← ih]; dsimp only [inv]
    rcases step_nextEdgePathAux_prefixProd R v j with ⟨hu, hp⟩ | ⟨hne, hp⟩
    · have hfilt : (Finset.univ.filter fun i : Fin (n - 1) ↦ i.1 < j.succ.1 ∧ P i) =
          (Finset.univ.filter fun i : Fin (n - 1) ↦ i.1 < j.1 ∧ P i) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
        refine ⟨fun ⟨hlt, hP⟩ ↦ ⟨?_, hP⟩, fun ⟨hlt, hP⟩ ↦ ⟨by omega, hP⟩⟩
        by_contra hge; obtain rfl : i = j := Fin.ext (by omega); exact hP hu
      rw [hfilt, Fin.val_castSucc]
      have hlen : (nextEdgePathAux R j.succ.1 (prefixProd (repTranspositions R) j.succ v)).length =
          (nextEdgePathAux R j.1 (prefixProd (repTranspositions R) j.castSucc v)).length := by
        rw [hp]
      rw [hlen]
    · have hfilt : (Finset.univ.filter fun i : Fin (n - 1) ↦ i.1 < j.succ.1 ∧ P i) =
          insert j (Finset.univ.filter fun i : Fin (n - 1) ↦ i.1 < j.1 ∧ P i) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.val_succ]
        refine ⟨fun ⟨hlt, hP⟩ ↦ ?_, ?_⟩
        · by_cases hij : i = j
          · exact Or.inl hij
          · exact Or.inr ⟨by have := Fin.ext_iff.not.mp hij; omega, hP⟩
        · rintro (rfl | ⟨hlt, hP⟩)
          · exact ⟨by omega, hne⟩
          · exact ⟨by omega, hP⟩
      rw [hfilt, Finset.card_insert_of_notMem (by simp), Fin.val_castSucc]
      have hlen : (nextEdgePathAux R j.1 (prefixProd (repTranspositions R) j.castSucc v)).length =
          (nextEdgePathAux R j.succ.1 (prefixProd (repTranspositions R) j.succ v)).length + 1 := by
        rw [hp, List.length_cons]
      rw [hlen]; omega
  have hlast := hconst (Fin.last (n - 1)); dsimp only [inv] at hlast
  have hfilt_last : (Finset.univ.filter fun i : Fin (n - 1) ↦ i.1 < (Fin.last (n - 1)).1 ∧ P i) =
      Finset.univ.filter P := by ext i; simp [Fin.val_last]
  have hfilt_zero : (Finset.univ.filter fun i : Fin (n - 1) ↦ i.1 < (0 : Fin (n - 1 + 1)).1 ∧ P i) =
      ∅ := by ext i; simp
  rw [hfilt_last, Fin.val_last, nextEdgePathAux_ge_last, List.length_nil, add_zero, hfilt_zero,
    Finset.card_empty, zero_add, Fin.val_zero, prefixProd_zero, Equiv.Perm.coe_one, id_eq,
    ← nextEdgePath_def] at hlast
  convert hlast

/-! #### Single-Cycle Theorem for Edge-Labeled Trees -/

private def prefixGraph {n : ℕ} (R : RootedEdgeLabeledRep n) (j : Fin (n - 1 + 1)) :
    SimpleGraph (Fin n) where
  Adj u w := u ≠ w ∧ ∃ i : Fin (n - 1), i.1 < j.1 ∧
    (R.edgeLabel.symm (finOrderIsoVertexSet (n - 1) i)).1 = s(u, w)
  symm := ⟨fun _ _ ⟨hne, i, hi, heq⟩ ↦ ⟨hne.symm, i, hi, by rw [heq, Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma prefixGraph_le {n : ℕ} (R : RootedEdgeLabeledRep n) (j : Fin (n - 1 + 1)) :
    prefixGraph R j ≤ R.graph := by
  rintro u w ⟨_, i, _, heq⟩
  have hmem := (R.edgeLabel.symm (finOrderIsoVertexSet (n - 1) i)).2
  rw [heq] at hmem; exact R.graph.mem_edgeSet.mp hmem

private lemma prefixGraph_succ_eq_sup_edge {n : ℕ} (R : RootedEdgeLabeledRep n) (j : Fin (n - 1))
    {a b : Fin n} (he : (R.edgeLabel.symm (finOrderIsoVertexSet (n - 1) j)).1 = s(a, b)) :
    prefixGraph R j.succ = prefixGraph R j.castSucc ⊔ SimpleGraph.edge a b := by
  ext u w
  simp only [prefixGraph, Fin.val_succ, Fin.val_castSucc, SimpleGraph.sup_adj,
    SimpleGraph.edge_adj]
  constructor
  · rintro ⟨hne, i, hi, hi_eq⟩
    by_cases hij : i = j
    · subst hij; exact Or.inr ⟨Sym2.eq_iff.mp (hi_eq.symm.trans he), hne⟩
    · exact Or.inl ⟨hne, i, by have := Fin.ext_iff.not.mp hij; omega, hi_eq⟩
  · rintro (⟨hne, i, hi, hi_eq⟩ | ⟨huw, hne⟩)
    · exact ⟨hne, i, by omega, hi_eq⟩
    · exact ⟨hne, j, by omega, he.trans (Sym2.eq_iff.mpr huw).symm⟩

private lemma reachable_sup_edge_iff {V : Type*} (G : SimpleGraph V) (a b u w : V) (hab : a ≠ b) :
    (G ⊔ SimpleGraph.edge a b).Reachable u w ↔
      G.Reachable u w ∨ ((G.Reachable u a ∨ G.Reachable u b) ∧
        (G.Reachable w a ∨ G.Reachable w b)) := by
  let M : V → V → Prop := fun x y ↦
    G.Reachable x y ∨ ((G.Reachable x a ∨ G.Reachable x b) ∧ (G.Reachable y a ∨ G.Reachable y b))
  have htrans : ∀ {x y z}, M x y → M y z → M x z := by
    rintro x y z (hxy | ⟨hx, hy⟩) (hyz | ⟨hy', hz⟩)
    · exact Or.inl (hxy.trans hyz)
    · exact Or.inr ⟨hy'.imp hxy.trans hxy.trans, hz⟩
    · exact Or.inr ⟨hx, hy.imp (fun h ↦ hyz.symm.trans h) (fun h ↦ hyz.symm.trans h)⟩
    · exact Or.inr ⟨hx, hz⟩
  constructor
  · rintro ⟨p⟩; induction p with
    | nil => exact Or.inl SimpleGraph.Reachable.rfl
    | @cons x y z hadj _ ih =>
      refine htrans ?_ ih
      rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hadj
      rcases hadj with hG | ⟨hs, _⟩
      · exact Or.inl hG.reachable
      · rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨Or.inl .rfl, Or.inr .rfl⟩
        · exact Or.inr ⟨Or.inr .rfl, Or.inl .rfl⟩
  · have hle : ∀ {x y}, G.Reachable x y → (G ⊔ SimpleGraph.edge a b).Reachable x y :=
      fun h ↦ h.mono le_sup_left
    have he : (G ⊔ SimpleGraph.edge a b).Reachable a b :=
      SimpleGraph.Adj.reachable ((SimpleGraph.sup_adj _ _ _ _).mpr
        (Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, hab⟩)))
    rintro (huw | ⟨hu, hw⟩)
    · exact hle huw
    · exact (hu.elim hle fun hub ↦ (hle hub).trans he.symm).trans
        (hw.elim hle fun hwb ↦ (hle hwb).trans he.symm).symm

private lemma sameCycle_prefixProd_iff_reachable_prefixGraph {n : ℕ}
    (R : RootedEdgeLabeledRep n) (j : Fin (n - 1 + 1)) (u w : Fin n) :
    (prefixProd (repTranspositions R) j).SameCycle u w ↔ (prefixGraph R j).Reachable u w := by
  revert u w; refine Fin.induction (fun u w ↦ ?_) (fun j ih u w ↦ ?_) j
  · have hbot : prefixGraph R 0 = ⊥ := by ext x y; simp [prefixGraph]
    rw [prefixProd_zero, hbot, Equiv.Perm.sameCycle_one, SimpleGraph.reachable_bot]
  · rcases Sym2.mk_surjective (R.edgeLabel.symm (finOrderIsoVertexSet (n - 1) j)).1 with
      ⟨⟨a, b⟩, he_j'⟩
    have he_j : (R.edgeLabel.symm (finOrderIsoVertexSet (n - 1) j)).1 = s(a, b) := he_j'.symm
    have hab : a ≠ b :=
      (R.graph.mem_edgeSet.mp (he_j ▸ (R.edgeLabel.symm (finOrderIsoVertexSet (n - 1) j)).2)).ne
    have hsup := prefixGraph_succ_eq_sup_edge R j he_j
    have hacyc : (prefixGraph R j.castSucc ⊔ SimpleGraph.edge a b).IsAcyclic :=
      hsup ▸ R.isTree.isAcyclic.anti (prefixGraph_le R j.succ)
    have hnot_adj : ¬ (prefixGraph R j.castSucc).Adj a b := by
      rintro ⟨_, i, hlt, hi_eq⟩
      rw [Fin.val_castSucc] at hlt
      have hij := (finOrderIsoVertexSet (n - 1)).injective
        (R.edgeLabel.symm.injective (Subtype.ext (hi_eq.trans he_j.symm)))
      subst hij; omega
    have hnot_reach : ¬ (prefixGraph R j.castSucc).Reachable a b := fun hr ↦
      (SimpleGraph.isAcyclic_sup_fromEdgeSet_iff.mp hacyc).2 hr |>.elim hab hnot_adj
    let σ := prefixProd (repTranspositions R) j.castSucc
    have hstep : prefixProd (repTranspositions R) j.succ = Equiv.swap a b * σ := by
      rw [prefixProd_succ, repTranspositions_def, he_j, edgeSwap_mk]
    have hab_sc : (Equiv.swap a b * σ).SameCycle a b :=
      TauCeti.sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
        (σ.injective.mem_periodicPts b) (mt (ih a b).mp hnot_reach)
    rw [hstep, hsup, reachable_sup_edge_iff _ a b u w hab]
    constructor
    · intro hsc
      rcases hsc.sameCycle_or_of_swap_mul with huw | ⟨hu, hw⟩
      · exact Or.inl ((ih u w).mp huw)
      · exact Or.inr ⟨hu.imp (ih u a).mp (ih u b).mp, hw.imp (ih w a).mp (ih w b).mp⟩
    · rintro (huw | ⟨hu, hw⟩)
      · exact hab_sc.swap_mul_of_sameCycle ((ih u w).mpr huw)
      · exact (hu.elim (fun h ↦ hab_sc.swap_mul_of_sameCycle ((ih u a).mpr h))
          fun h ↦ (hab_sc.swap_mul_of_sameCycle ((ih u b).mpr h)).trans hab_sc.symm).trans
          (hw.elim (fun h ↦ hab_sc.swap_mul_of_sameCycle ((ih w a).mpr h))
            fun h ↦ (hab_sc.swap_mul_of_sameCycle ((ih w b).mpr h)).trans hab_sc.symm).symm

/-- **Single-Cycle Theorem**: on any rooted edge-labeled tree `R : RootedEdgeLabeledRep n`, the full
product of `repTranspositions R` acts transitively as a single cycle on `Fin n`. -/
theorem sameCycle_prefixProd_repTranspositions_last {n : ℕ} (R : RootedEdgeLabeledRep n)
    (u w : Fin n) :
    (prefixProd (repTranspositions R) (Fin.last (n - 1))).SameCycle u w := by
  have hlast : prefixGraph R (Fin.last (n - 1)) = R.graph := by
    apply le_antisymm (prefixGraph_le R _)
    intro x y hadj
    let e : R.graph.edgeSet := ⟨s(x, y), R.graph.mem_edgeSet.mpr hadj⟩
    let i := (finOrderIsoVertexSet (n - 1)).symm (R.edgeLabel e)
    refine ⟨hadj.ne, i, by rw [Fin.val_last]; exact i.isLt, ?_⟩
    dsimp only [i]; rw [OrderIso.apply_symm_apply, Equiv.symm_apply_apply]
  rw [sameCycle_prefixProd_iff_reachable_prefixGraph, hlast]; exact R.isTree.connected u w

private lemma iterate_nextStepVertex_eq_pow {n : ℕ} (R : RootedEdgeLabeledRep n) (m : ℕ)
    (v : Fin n) :
    (nextStepVertex R)^[m] v = ((prefixProd (repTranspositions R) (Fin.last (n - 1))) ^ m) v := by
  have hfun : nextStepVertex R = ⇑(prefixProd (repTranspositions R) (Fin.last (n - 1))) :=
    funext fun x ↦ (prefixProd_repTranspositions_last R x).symm
  rw [hfun, ← Equiv.Perm.coe_pow]

private lemma minimalPeriod_le_card {α : Type*} [Fintype α] (σ : Equiv.Perm α) (r : α) :
    Function.minimalPeriod (⇑σ) r ≤ Fintype.card α := by
  let p := Function.minimalPeriod (⇑σ) r
  have hinj : Function.Injective (fun i : Fin p ↦ (σ ^ i.1) r) := by
    intro i j hij; by_contra hne
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this hij.symm (Ne.symm hne) (by have := Fin.ext_iff.not.mp hne; omega)
    have hdiff : (σ ^ (j.1 - i.1)) r = r := by
      apply (σ ^ i.1).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hlt.le]; exact hij.symm
    have hper : Function.IsPeriodicPt (⇑σ) (j.1 - i.1) r := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]; exact hdiff
    exact Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (by omega)
      (by change j.1 - i.1 < p; have hj := j.isLt; omega) hper
  have hcard := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin] at hcard; exact hcard

/-- For `1 ≤ n` and any `R : RootedEdgeLabeledRep n`, iterating `nextStepVertex R` from `R.root`
gives a bijection `vertexSet n → Fin n`. -/
theorem repVertexEquiv_bijective {n : ℕ} (_hn : 1 ≤ n) (R : RootedEdgeLabeledRep n) :
    Function.Bijective (fun k : vertexSet n ↦ (nextStepVertex R)^[k.1 - 1] R.root) := by
  let σ := prefixProd (repTranspositions R) (Fin.last (n - 1))
  let p := Function.minimalPeriod (⇑σ) R.root
  have hper : R.root ∈ Function.periodicPts (⇑σ) := σ.injective.mem_periodicPts R.root
  have hp_pos : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hp_fix : Function.IsPeriodicPt (⇑σ) p R.root := Function.isPeriodicPt_minimalPeriod (⇑σ) _
  have hp_le : p ≤ n := by simpa using minimalPeriod_le_card σ R.root
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨fun w ↦ ?_, by rw [Fintype.card_coe, card_vertexSet, Fintype.card_fin]⟩
  obtain ⟨r, -, hr⟩ :=
    (sameCycle_prefixProd_repTranspositions_last R R.root w).exists_pos_pow_eq_of_mem_periodicPts
      hper
  have hmod_lt : r % p < n := lt_of_lt_of_le (Nat.mod_lt _ hp_pos) hp_le
  refine ⟨⟨r % p + 1, mem_vertexSet_iff.mpr ⟨by omega, by omega⟩⟩, ?_⟩
  dsimp only; rw [Nat.add_sub_cancel, iterate_nextStepVertex_eq_pow]
  change (⇑σ)^[r % p] R.root = w; rw [hp_fix.iterate_mod_apply r, ← Equiv.Perm.coe_pow]; exact hr

/-- Canonical vertex-labeling bijection `vertexSet n ≃ Fin n` (`1 ≤ n`) on `R`, assigning label
`k ∈ {1, ..., n}` to `(nextStepVertex R)^[k - 1] R.root`. -/
noncomputable def repVertexEquiv {n : ℕ} (hn : 1 ≤ n) (R : RootedEdgeLabeledRep n) :
    vertexSet n ≃ Fin n :=
  Equiv.ofBijective _ (repVertexEquiv_bijective hn R)

@[simp, grind =]
theorem repVertexEquiv_apply {n : ℕ} (hn : 1 ≤ n) (R : RootedEdgeLabeledRep n) (k : vertexSet n) :
    repVertexEquiv hn R k = (nextStepVertex R)^[k.1 - 1] R.root := rfl

private lemma iterate_nextStepVertex_self {n : ℕ} (hn : 1 ≤ n) (R : RootedEdgeLabeledRep n) :
    (nextStepVertex R)^[n] R.root = R.root := by
  let σ := prefixProd (repTranspositions R) (Fin.last (n - 1))
  let p := Function.minimalPeriod (⇑σ) R.root
  have hper : R.root ∈ Function.periodicPts (⇑σ) := σ.injective.mem_periodicPts R.root
  have hp_fix : Function.IsPeriodicPt (⇑σ) p R.root := Function.isPeriodicPt_minimalPeriod (⇑σ) _
  have hp_ge : n ≤ p := by
    by_contra hlt
    have hp_lt : p < n := Nat.lt_of_not_le hlt
    have hp_pos : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hper
    let v₁ : vertexSet n := ⟨1, one_mem_vertexSet hn⟩
    let v_p : vertexSet n := ⟨p + 1, mem_vertexSet_iff.mpr ⟨by omega, by omega⟩⟩
    have h1 : repVertexEquiv hn R v₁ = repVertexEquiv hn R v_p := by
      simp only [repVertexEquiv_apply, iterate_nextStepVertex_eq_pow]
      change (⇑σ)^[0] R.root = (⇑σ)^[p] R.root
      exact hp_fix.symm
    have hidx : v₁ = v_p := (repVertexEquiv hn R).injective h1
    have hval := congrArg Subtype.val hidx
    dsimp only [v₁, v_p] at hval; omega
  have hpn : p = n := le_antisymm (by simpa using minimalPeriod_le_card σ R.root) hp_ge
  rw [iterate_nextStepVertex_eq_pow, Equiv.Perm.coe_pow]
  exact (congrArg (fun k ↦ ((⇑σ)^[k]) R.root) hpn.symm).trans hp_fix

/-! #### Isomorphism Covariance of `nextEdgePath` and `nextStepVertex`, `Find_k`, and `Find_n` -/

private lemma incidentLargerLabels_iso {n : ℕ} {R₁ R₂ : RootedEdgeLabeledRep n}
    (φ : R₁.graph ≃g R₂.graph)
    (hL : ∀ e : R₁.graph.edgeSet, R₂.edgeLabel (isoMapEdge φ e) = R₁.edgeLabel e)
    (bound : ℕ) (v : Fin n) :
    incidentLargerLabels R₂ bound (φ v) = incidentLargerLabels R₁ bound v := by
  have hsymm : ∀ ℓ : vertexSet (n - 1),
      R₂.edgeLabel.symm ℓ = isoMapEdge φ (R₁.edgeLabel.symm ℓ) := fun ℓ ↦
    R₂.edgeLabel.injective (by rw [Equiv.apply_symm_apply, hL, Equiv.apply_symm_apply])
  ext ℓ; simp only [mem_incidentLargerLabels, hsymm ℓ, isoMapEdge_coe]
  refine and_congr_left fun _ ↦ ?_
  induction (R₁.edgeLabel.symm ℓ).1 using Sym2.ind with | _ a b => simp [φ.injective.eq_iff]

private lemma nextEdgePathAux_iso {n : ℕ} {R₁ R₂ : RootedEdgeLabeledRep n}
    (φ : R₁.graph ≃g R₂.graph)
    (hL : ∀ e : R₁.graph.edgeSet, R₂.edgeLabel (isoMapEdge φ e) = R₁.edgeLabel e)
    (bound : ℕ) (v : Fin n) :
    nextEdgePathAux R₂ bound (φ v) = (nextEdgePathAux R₁ bound v).map (isoMapEdge φ) := by
  have hS_eq := incidentLargerLabels_iso φ hL bound v
  by_cases hS₁ : (incidentLargerLabels R₁ bound v).Nonempty
  · have hS₂ : (incidentLargerLabels R₂ bound (φ v)).Nonempty := hS_eq.symm ▸ hS₁
    have hmin : (incidentLargerLabels R₂ bound (φ v)).min' hS₂ =
        (incidentLargerLabels R₁ bound v).min' hS₁ := by congr 1
    let ℓ₀ := (incidentLargerLabels R₁ bound v).min' hS₁
    have he₀ : R₂.edgeLabel.symm ℓ₀ = isoMapEdge φ (R₁.edgeLabel.symm ℓ₀) :=
      R₂.edgeLabel.injective (by rw [Equiv.apply_symm_apply, hL, Equiv.apply_symm_apply])
    rw [nextEdgePathAux_of_nonempty hS₂, nextEdgePathAux_of_nonempty hS₁, List.map_cons]
    dsimp only; rw [hmin]
    change R₂.edgeLabel.symm ℓ₀ ::
        nextEdgePathAux R₂ ℓ₀.1 (edgeSwap (R₂.edgeLabel.symm ℓ₀).1 (φ v)) =
      isoMapEdge φ (R₁.edgeLabel.symm ℓ₀) ::
        (nextEdgePathAux R₁ ℓ₀.1 (edgeSwap (R₁.edgeLabel.symm ℓ₀).1 v)).map (isoMapEdge φ)
    rw [he₀]
    have hsw : edgeSwap (isoMapEdge φ (R₁.edgeLabel.symm ℓ₀)).1 (φ v) =
        φ (edgeSwap (R₁.edgeLabel.symm ℓ₀).1 v) := by
      rw [isoMapEdge_coe]; exact (map_edgeSwap φ.toEquiv _ v).symm
    rw [hsw, nextEdgePathAux_iso φ hL ℓ₀.1]
  · rw [nextEdgePathAux_of_not_nonempty (hS_eq.symm ▸ hS₁),
      nextEdgePathAux_of_not_nonempty hS₁, List.map_nil]
termination_by n - bound
decreasing_by
  have hmem := mem_incidentLargerLabels.mp (Finset.min'_mem (incidentLargerLabels R₁ bound v) hS₁)
  have hℓ := mem_vertexSet_iff.mp ((incidentLargerLabels R₁ bound v).min' hS₁).2; omega

/-- Root- and edge-label-preserving graph isomorphisms map `nextEdgePath` covariantly. -/
theorem nextEdgePath_iso {n : ℕ} {R₁ R₂ : RootedEdgeLabeledRep n} (φ : R₁.graph ≃g R₂.graph)
    (hL : ∀ e : R₁.graph.edgeSet, R₂.edgeLabel (isoMapEdge φ e) = R₁.edgeLabel e) (v : Fin n) :
    nextEdgePath R₂ (φ v) = (nextEdgePath R₁ v).map (isoMapEdge φ) :=
  nextEdgePathAux_iso φ hL 0 v

/-- Root- and edge-label-preserving graph isomorphisms commute with `nextStepVertex`. -/
theorem nextStepVertex_iso {n : ℕ} {R₁ R₂ : RootedEdgeLabeledRep n} (φ : R₁.graph ≃g R₂.graph)
    (hL : ∀ e : R₁.graph.edgeSet, R₂.edgeLabel (isoMapEdge φ e) = R₁.edgeLabel e) (v : Fin n) :
    nextStepVertex R₂ (φ v) = φ (nextStepVertex R₁ v) := by
  rw [nextStepVertex_def, nextStepVertex_def, nextEdgePath_iso φ hL v]
  suffices h : ∀ (L : List R₁.graph.edgeSet) (u : Fin n),
      (L.map (isoMapEdge φ)).foldl (fun x e ↦ edgeSwap e.1 x) (φ u) =
        φ (L.foldl (fun x e ↦ edgeSwap e.1 x) u) from h _ v
  intro L; induction L with
  | nil => intro u; rfl
  | cons e L ih =>
    intro u; rw [List.map_cons, List.foldl_cons, List.foldl_cons, isoMapEdge_coe]
    have hsw : edgeSwap (Sym2.map (⇑φ) e.1) (φ u) = φ (edgeSwap e.1 u) :=
      (map_edgeSwap φ.toEquiv e.1 u).symm
    rw [hsw, ih]

/-- Root- and edge-label-preserving graph isomorphisms intertwine `repVertexEquiv`. -/
theorem repVertexEquiv_iso {n : ℕ} (hn : 1 ≤ n) {R₁ R₂ : RootedEdgeLabeledRep n}
    (φ : R₁.graph ≃g R₂.graph) (hroot : φ R₁.root = R₂.root)
    (hL : ∀ e : R₁.graph.edgeSet, R₂.edgeLabel (isoMapEdge φ e) = R₁.edgeLabel e)
    (k : vertexSet n) :
    repVertexEquiv hn R₂ k = φ (repVertexEquiv hn R₁ k) := by
  rw [repVertexEquiv_apply, repVertexEquiv_apply, ← hroot]
  suffices h : ∀ m : ℕ, (nextStepVertex R₂)^[m] (φ R₁.root) =
      φ ((nextStepVertex R₁)^[m] R₁.root) from h _
  intro m; induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ', Function.comp_apply, ih, nextStepVertex_iso φ hL,
      ← Function.comp_apply (f := nextStepVertex R₁), ← Function.iterate_succ']

/-- Concrete representative of a rooted edge-labeled tree on `Fin n` equipped with an injective
partial vertex labeling of `vertexSet k = {1, ..., k}`. -/
structure PartialLabeledRep (n k : ℕ) where
  /-- Underlying rooted edge-labeled tree representative. -/
  base : RootedEdgeLabeledRep n
  /-- Injective assignment of labels `1, ..., k` to vertices in `Fin n`. -/
  partialLabeling : vertexSet k ↪ Fin n

/-- Equivalence relation of root-, edge-label-, and partial-vertex-label-preserving graph
isomorphisms on `PartialLabeledRep n k`. -/
def partialLabeledSetoid (n k : ℕ) : Setoid (PartialLabeledRep n k) where
  r P₁ P₂ := ∃ φ : P₁.base.graph ≃g P₂.base.graph,
    φ P₁.base.root = P₂.base.root ∧
      (∀ e : P₁.base.graph.edgeSet, P₂.base.edgeLabel (isoMapEdge φ e) = P₁.base.edgeLabel e) ∧
      ∀ m : vertexSet k, φ (P₁.partialLabeling m) = P₂.partialLabeling m
  iseqv := ⟨
    fun _ ↦ ⟨SimpleGraph.Iso.refl, rfl, fun _ ↦ congrArg _ (Subtype.ext (by simp)), fun _ ↦ rfl⟩,
    fun ⟨φ, hr, hL, hV⟩ ↦ ⟨φ.symm, by rw [← hr]; simp,
      fun e ↦ by
        have h : isoMapEdge φ (isoMapEdge φ.symm e) = e := (isoEdgeEquiv φ).apply_symm_apply e
        rw [← hL (isoMapEdge φ.symm e), h],
      fun m ↦ by rw [← hV m]; simp⟩,
    fun ⟨φ₁, hr₁, hL₁, hV₁⟩ ⟨φ₂, hr₂, hL₂, hV₂⟩ ↦ ⟨φ₁.trans φ₂, by simp [hr₁, hr₂], fun e ↦ by
      have he : isoMapEdge (φ₁.trans φ₂) e = isoMapEdge φ₂ (isoMapEdge φ₁ e) :=
        Subtype.ext (by simp [Sym2.map_map])
      rw [he, hL₂, hL₁], fun m ↦ by simp [hV₁ m, hV₂ m]⟩⟩

/-- Isomorphism class of a rooted edge-labeled tree on `n` vertices with `k` partially assigned
vertex labels `{1, ..., k}`. -/
def PartiallyLabeledTree (n k : ℕ) : Type := Quotient (partialLabeledSetoid n k)

/-- Partial vertex-label reconstruction `Find_k(t)` (`2 ≤ n`, `1 ≤ k ≤ n`), assigning labels
`1, ..., k` to the first `k` iterates `0, ..., k - 1` of `nextStepVertex` from the root. -/
noncomputable def findPartial {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (hk : 1 ≤ k ∧ k ≤ n) :
    RootedEdgeLabeledTree n → PartiallyLabeledTree n k :=
  let mkRep : RootedEdgeLabeledRep n → PartiallyLabeledTree n k := fun R ↦
    ⟦{ base := R
       partialLabeling :=
         { toFun := fun m ↦ repVertexEquiv (by omega) R
             ⟨m.1, mem_vertexSet_iff.mpr ⟨(mem_vertexSet_iff.mp m.2).1,
               (mem_vertexSet_iff.mp m.2).2.trans hk.2⟩⟩
           inj' := fun m₁ m₂ hm ↦ by
             have hsub := congrArg Subtype.val ((repVertexEquiv (by omega) R).injective hm)
             exact Subtype.ext hsub } }⟧
  Quotient.lift mkRep (fun R₁ R₂ ⟨φ, hr, hL⟩ ↦
    Quotient.sound ⟨φ, hr, hL, fun _ ↦ (repVertexEquiv_iso (by omega) φ hr hL _).symm⟩)

/-- Concrete full vertex-label reconstruction `Find_n(R)` on a representative
`R : RootedEdgeLabeledRep n` (`2 ≤ n`), transporting `R` along `repVertexEquiv _ R`. -/
noncomputable def findFullRep {n : ℕ} (hn : 2 ≤ n) (R : RootedEdgeLabeledRep n) :
    VertexEdgeLabeledTree n :=
  let ψ := repVertexEquiv (by omega) R; let iso := comapIso R.graph ψ
  { graph := R.graph.comap ψ
    isTree := by exact iso.isTree_iff.mpr R.isTree
    edgeLabel := (isoEdgeEquiv iso).trans R.edgeLabel }

/-- Invariance of `findFullRep hn` under root- and edge-label-preserving isomorphism. -/
theorem findFullRep_congr {n : ℕ} (hn : 2 ≤ n) {R₁ R₂ : RootedEdgeLabeledRep n}
    (h : RootedEdgeLabeledIso R₁ R₂) : findFullRep hn R₁ = findFullRep hn R₂ := by
  obtain ⟨φ, hr, hL⟩ := h
  have hψ := repVertexEquiv_iso (by omega) φ hr hL
  have hG : (findFullRep hn R₁).graph = (findFullRep hn R₂).graph := by
    ext u w
    change R₁.graph.Adj (repVertexEquiv (by omega) R₁ u) (repVertexEquiv (by omega) R₁ w) ↔
      R₂.graph.Adj (repVertexEquiv (by omega) R₂ u) (repVertexEquiv (by omega) R₂ w)
    rw [hψ u, hψ w]; exact φ.map_rel_iff'.symm
  refine VertexEdgeLabeledTree.ext_of_graph_eq hG fun e he ↦ ?_
  let iso₁ := comapIso R₁.graph (repVertexEquiv (by omega) R₁)
  let iso₂ := comapIso R₂.graph (repVertexEquiv (by omega) R₂)
  have he₂ : e ∈ (findFullRep hn R₂).graph.edgeSet := hG ▸ he
  have hmap : isoMapEdge iso₂ ⟨e, he₂⟩ = isoMapEdge φ (isoMapEdge iso₁ ⟨e, he⟩) := by
    apply Subtype.ext; induction e using Sym2.ind with | _ u w =>
      rw [isoMapEdge_coe, isoMapEdge_coe, isoMapEdge_coe, Sym2.map_mk, Sym2.map_mk, Sym2.map_mk]
      change s(repVertexEquiv (by omega) R₂ u, repVertexEquiv (by omega) R₂ w) =
        s(φ (repVertexEquiv (by omega) R₁ u), φ (repVertexEquiv (by omega) R₁ w))
      rw [hψ u, hψ w]
  change R₁.edgeLabel (isoMapEdge iso₁ ⟨e, he⟩) = R₂.edgeLabel (isoMapEdge iso₂ ⟨e, he₂⟩)
  rw [hmap, hL]

/-- Full vertex-label reconstruction `Find_n : \mathfrak{C}'_n → VertexEdgeLabeledTree n` (`2 ≤ n`),
descending `findFullRep hn` to the isomorphism quotient. -/
noncomputable def findFull {n : ℕ} (hn : 2 ≤ n) :
    RootedEdgeLabeledTree n → VertexEdgeLabeledTree n :=
  Quotient.lift (findFullRep hn) (fun _ _ h ↦ findFullRep_congr hn h)

@[simp, grind =]
theorem findFull_mk {n : ℕ} (hn : 2 ≤ n) (R : RootedEdgeLabeledRep n) :
    findFull hn ⟦R⟧ = findFullRep hn R := rfl

/-- In `eraseVertexLabelsRep hn f`, the `i`-th edge transposition is `f.transpositions i`
conjugated by `(finOrderIsoVertexSet n).symm`. -/
theorem repTranspositions_eraseVertexLabelsRep {n : ℕ} (hn : 2 ≤ n)
    (f : MinimalFactorization n) (i : Fin (n - 1)) :
    repTranspositions (eraseVertexLabelsRep hn f) i =
      (finOrderIsoVertexSet n).toEquiv.symm.permCongr (f.transpositions i) := by
  rw [repTranspositions_def, ← edgeSwap_labeledTreeOfFactorization hn f i, permCongr_edgeSwap]; rfl

/-- Conjugation distributes over `prefixProd`. -/
theorem prefixProd_permCongr {α β : Type*} {m : ℕ} (φ : α ≃ β) (τ : Fin m → Equiv.Perm α)
    (j : Fin (m + 1)) :
    prefixProd (fun i ↦ φ.permCongr (τ i)) j = φ.permCongr (prefixProd τ j) := by
  refine Fin.induction (by ext y; simp) (fun i ih ↦ ?_) j
  rw [prefixProd_succ, prefixProd_succ, ih, Equiv.permCongr_mul]

private lemma iterate_finRotate_zero {n : ℕ} (hn : 1 ≤ n) :
    ∀ {r : ℕ} (hr : r < n), (finRotate n)^[r] ⟨0, hn⟩ = ⟨r, hr⟩
  | 0, _ => rfl
  | r + 1, hr => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Function.iterate_succ', Function.comp_apply, iterate_finRotate_zero hn (by omega),
      finRotate_of_lt (by omega : r < m)]

private lemma repVertexEquiv_eraseVertexLabelsRep {n : ℕ} (hn : 2 ≤ n)
    (f : MinimalFactorization n) :
    repVertexEquiv (by omega) (eraseVertexLabelsRep hn f) =
      (finOrderIsoVertexSet n).toEquiv.symm := by
  let φ₀ := (finOrderIsoVertexSet n).toEquiv
  have hnext : nextStepVertex (eraseVertexLabelsRep hn f) = ⇑(finRotate n) := by
    funext v; rw [← prefixProd_repTranspositions_last]
    have hfn : repTranspositions (eraseVertexLabelsRep hn f) =
        fun i ↦ φ₀.symm.permCongr (f.transpositions i) :=
      funext (repTranspositions_eraseVertexLabelsRep hn f)
    rw [hfn, prefixProd_permCongr, f.prod_eq, longCycle_def]; simp [φ₀]
  ext m : 1; rw [repVertexEquiv_apply, hnext]
  have hroot : (eraseVertexLabelsRep hn f).root = ⟨0, by omega⟩ := rfl
  have hm := mem_vertexSet_iff.mp m.2
  rw [hroot, iterate_finRotate_zero (by omega) (by omega : m.1 - 1 < n)]; rfl

/-- **Exact reconstruction of `\mathcal{F}(f)` from `\mathcal{E}(f)`**: applying `findFull hn`
(`Find_n`) to `eraseVertexLabels hn f` recovers `labeledTreeOfFactorization hn f`. -/
theorem findFull_eraseVertexLabels {n : ℕ} (hn : 2 ≤ n) (f : MinimalFactorization n) :
    findFull hn (eraseVertexLabels hn f) = labeledTreeOfFactorization hn f := by
  rw [eraseVertexLabels_def, findFull_mk]
  have hψ := repVertexEquiv_eraseVertexLabelsRep hn f
  have hG : (findFullRep hn (eraseVertexLabelsRep hn f)).graph =
      (labeledTreeOfFactorization hn f).graph := by
    ext u w
    change (labeledTreeOfFactorization hn f).graph.Adj
        ((finOrderIsoVertexSet n).toEquiv (repVertexEquiv (by omega) (eraseVertexLabelsRep hn f) u))
        ((finOrderIsoVertexSet n).toEquiv (repVertexEquiv (by omega) (eraseVertexLabelsRep hn f) w))
      ↔ (labeledTreeOfFactorization hn f).graph.Adj u w
    rw [hψ]; simp
  refine VertexEdgeLabeledTree.ext_of_graph_eq hG fun e he ↦ ?_
  let φ₀ := (finOrderIsoVertexSet n).toEquiv
  let ψ := repVertexEquiv (by omega) (eraseVertexLabelsRep hn f)
  change (labeledTreeOfFactorization hn f).edgeLabel
      (isoMapEdge (comapIso _ φ₀) (isoMapEdge (comapIso _ ψ) ⟨e, he⟩))
    = (labeledTreeOfFactorization hn f).edgeLabel ⟨e, hG ▸ he⟩
  congr 1; apply Subtype.ext; rw [isoMapEdge_coe, isoMapEdge_coe]
  have hψ' : ∀ x, ψ x = φ₀.symm x := fun x ↦ congrFun (congrArg DFunLike.coe hψ) x
  induction e using Sym2.ind with | _ u w =>
    rw [Sym2.map_mk, Sym2.map_mk]
    change s(φ₀ (ψ u), φ₀ (ψ w)) = s(u, w)
    rw [hψ' u, hψ' w, φ₀.apply_symm_apply, φ₀.apply_symm_apply]

private noncomputable def factorizationOfRep {n : ℕ} (hn : 2 ≤ n) (R : RootedEdgeLabeledRep n) :
    MinimalFactorization n :=
  let T := findFullRep hn R; let ψ := repVertexEquiv (by omega) R
  { transpositions := fun i ↦ edgeSwap (T.edgeLabel.symm (finOrderIsoVertexSet (n - 1) i)).1
    isSwap := fun i ↦ edgeSwap_isSwap_of_mem_edgeSet _
    prod_eq := by
      have hτ : (fun i : Fin (n - 1) ↦
            edgeSwap (T.edgeLabel.symm (finOrderIsoVertexSet (n - 1) i)).1) =
          fun i ↦ ψ.symm.permCongr (repTranspositions R i) := by
        ext i; rw [repTranspositions_def, permCongr_edgeSwap]; rfl
      rw [hτ, prefixProd_permCongr]; ext m : 1
      rw [Equiv.permCongr_apply, prefixProd_repTranspositions_last]
      apply ψ.injective; rw [Equiv.apply_symm_apply]
      have hm := mem_vertexSet_iff.mp m.2
      have hψm : nextStepVertex R (ψ m) = (nextStepVertex R)^[m.1] R.root := by
        dsimp only [ψ]; rw [repVertexEquiv_apply, ← Function.iterate_succ_apply' (nextStepVertex R)]
        congr 1; omega
      change nextStepVertex R (ψ m) = ψ (longCycle n m); rw [hψm]
      by_cases hlt : m.1 < n
      · dsimp only [ψ]; rw [repVertexEquiv_apply, longCycle_apply_lt hlt, Nat.add_sub_cancel]
      · have heq : m.1 = n := by omega
        dsimp only [ψ]; rw [repVertexEquiv_apply, longCycle_apply_eq (by omega) heq, Nat.sub_self,
          Function.iterate_zero, id_eq, heq, iterate_nextStepVertex_self (by omega) R] }

private lemma eraseVertexLabels_factorizationOfRep {n : ℕ} (hn : 2 ≤ n)
    (R : RootedEdgeLabeledRep n) :
    eraseVertexLabels hn (factorizationOfRep hn R) = ⟦R⟧ := by
  let f := factorizationOfRep hn R; let T := findFullRep hn R
  have hTf : labeledTreeOfFactorization hn f = T := by
    have hG : (labeledTreeOfFactorization hn f).graph = T.graph := by
      ext a b; rw [labeledTreeOfFactorization_graph, factorizationGraph_adj]; constructor
      · rintro ⟨hab, i, hi⟩
        rcases h_e : T.edgeLabel.symm (finOrderIsoVertexSet (n - 1) i) with ⟨s, hs⟩
        induction s using Sym2.ind with | _ x y =>
          have hxy : x ≠ y := (T.graph.mem_edgeSet.mp hs).ne
          have h1 : Equiv.swap x y = Equiv.swap a b := by
            have h_sw : edgeSwap (T.edgeLabel.symm (finOrderIsoVertexSet (n - 1) i)).1 =
                Equiv.swap a b := hi
            rw [h_e, edgeSwap_mk] at h_sw; exact h_sw
          rw [(swap_eq_swap_iff hxy).mp h1] at hs; exact T.graph.mem_edgeSet.mp hs
      · intro hadj; refine ⟨hadj.ne, (finOrderIsoVertexSet (n - 1)).symm
            (T.edgeLabel ⟨s(a, b), T.graph.mem_edgeSet.mpr hadj⟩), ?_⟩
        change edgeSwap (T.edgeLabel.symm _).1 = Equiv.swap a b
        rw [OrderIso.apply_symm_apply, Equiv.symm_apply_apply, edgeSwap_mk]
    refine VertexEdgeLabeledTree.ext_of_graph_eq hG fun e he ↦ ?_
    induction e using Sym2.ind with | _ a b =>
      have hab : a ≠ b := ((labeledTreeOfFactorization hn f).graph.mem_edgeSet.mp he).ne
      let ℓ := T.edgeLabel ⟨s(a, b), hG ▸ he⟩
      have hswap : f.transpositions ((finOrderIsoVertexSet (n - 1)).symm ℓ) = Equiv.swap a b := by
        change edgeSwap (T.edgeLabel.symm _).1 = Equiv.swap a b
        rw [OrderIso.apply_symm_apply]; dsimp only [ℓ]; rw [Equiv.symm_apply_apply, edgeSwap_mk]
      exact ((labeledTreeOfFactorization_edgeLabel_iff hn f a b ℓ).mpr ⟨hab, hswap⟩).2
  rw [eraseVertexLabels_def]; apply Quotient.sound
  rw [show eraseVertexLabelsRep hn f = repOfVertexEdgeLabeledTree (by omega) T by
    rw [eraseVertexLabelsRep, hTf]]
  let φ₀ := (finOrderIsoVertexSet n).toEquiv; let ψ := repVertexEquiv (by omega) R
  let iso : (repOfVertexEdgeLabeledTree (by omega) T).graph ≃g R.graph :=
    comapIso R.graph (φ₀.trans ψ)
  refine ⟨iso, ?_, fun e ↦ ?_⟩
  · change ψ (φ₀ (φ₀.symm ⟨1, one_mem_vertexSet (by omega)⟩)) = R.root
    rw [Equiv.apply_symm_apply]; dsimp only [ψ]
    rw [repVertexEquiv_apply, Nat.sub_self, Function.iterate_zero, id_eq]
  · change R.edgeLabel (isoMapEdge iso e) =
      R.edgeLabel (isoMapEdge (comapIso R.graph ψ) (isoMapEdge (comapIso T.graph φ₀) e))
    congr 1; apply Subtype.ext
    rcases e with ⟨s, _⟩; induction s using Sym2.ind with | _ x y => rfl

/-- Bijectivity of `eraseVertexLabels hn : MinimalFactorization n → RootedEdgeLabeledTree n`. -/
theorem eraseVertexLabels_bijective {n : ℕ} (hn : 2 ≤ n) :
    Function.Bijective (eraseVertexLabels hn) :=
  ⟨fun f₁ f₂ h ↦ labeledTreeOfFactorization_injective hn <| by
      rw [← findFull_eraseVertexLabels hn f₁, ← findFull_eraseVertexLabels hn f₂, h],
   fun t ↦ Quotient.inductionOn t fun R ↦
      ⟨factorizationOfRep hn R, eraseVertexLabels_factorizationOfRep hn R⟩⟩

/-- **Bijectivity of `\mathcal{E}`**: for `2 ≤ n`, erasing vertex labels gives an equivalence
`MinimalFactorization n ≃ RootedEdgeLabeledTree n`. -/
noncomputable def eraseVertexLabelsEquiv {n : ℕ} (hn : 2 ≤ n) :
    MinimalFactorization n ≃ RootedEdgeLabeledTree n :=
  Equiv.ofBijective (eraseVertexLabels hn) (eraseVertexLabels_bijective hn)

@[simp, grind =]
theorem eraseVertexLabelsEquiv_apply {n : ℕ} (hn : 2 ≤ n) (f : MinimalFactorization n) :
    eraseVertexLabelsEquiv hn f = eraseVertexLabels hn f := rfl

end Papers.arxiv_2012_06358
