module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Corinzia, Paolo Penna, Wojciech
   Szpankowski, Joachim M. Buhmann, "Statistical and computational thresholds for the planted
   $k$-densest sub-hypergraph problem", arXiv:2011.11500 (v1), https://arxiv.org/abs/2011.11500.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Data.Finset.Sort

/-!
# Planted $k$-Densest Sub-Hypergraph: Hyperedges, Solutions, and Tensor Score

This module formalizes the core combinatorial and multilinear objects of Luca Corinzia, Paolo
Penna, Wojciech Szpankowski, and Joachim M. Buhmann, *Statistical and computational thresholds for
the planted $k$-densest sub-hypergraph problem* (`arXiv:2011.11500v1`): $d$-uniform hyperedges,
$k$-element candidate node subsets $\mathcal{C}_{p,k}$, order-$d$ tensor contractions and mappings,
strictly increasing observation tensors, and the sub-hypergraph weight sum $S(\mathbf{x})$.

## Main declarations

* `Papers.arxiv_2011_11500.Hyperedge`, `Papers.arxiv_2011_11500.Solution`: canonical
  $d$-uniform hyperedges (from `TauCeti.UniformHypergraph.complete d (Fin p)`) and $k$-element
  candidate node subsets $\mathcal{C}_{p,k}$.
* `Papers.arxiv_2011_11500.solutionIndicator`, `Papers.arxiv_2011_11500.solutionOverlap`,
  `Papers.arxiv_2011_11500.solutionEdges`: indicator vectors in $\{0, 1\}^p \subset \mathbb{R}^p$,
  pairwise node overlap $\langle \mathbf{x}, \hat{\mathbf{x}} \rangle$, and induced $d$-hyperedge
  sets of cardinality $\binom{k}{d}$.
* `Papers.arxiv_2011_11500.tensorOuterProd`, `Papers.arxiv_2011_11500.tensorOuterPow`,
  `Papers.arxiv_2011_11500.tensorContract`, `Papers.arxiv_2011_11500.tensorInner`,
  `Papers.arxiv_2011_11500.tensorMap`, `Papers.arxiv_2011_11500.ObsVec`,
  `Papers.arxiv_2011_11500.observedTensor`, `Papers.arxiv_2011_11500.subhypergraphScore`:
  order-$d$ tensor algebra, unfolded $\binom{p}{d}$-dimensional hyperedge observation vectors,
  strictly increasing hyperedge observation tensor $\mathbf{Y}$, and sub-hypergraph weight sum
  $S(\mathbf{x})$.

## Source correspondence

* `sections/setting.tex`:
  * Eq. (1): `tensorMap`.
  * Eq. (2): `ObsVec`, `embedObsTensor`, `observedTensor`.
  * Eq. (3): `subhypergraphScore`,
    `subhypergraphScore_eq_tensorInner_embedObsTensor`,
    `subhypergraphScore_eq_inner_tensorMap`, `exists_sum_tensorMap_ne_subhypergraphScore`.

## Formalization notes

* In `sections/setting.tex` (Eq. (3), line 24) of `arXiv:2011.11500v1`, the
  middle equality writes $S(\mathbf{x}) = \sum_i \mathbf{Y}\{\mathbf{x}\}_i =
  \langle \mathbf{Y}, \mathbf{x}^{\otimes d} \rangle$. By Eq. (1) (line 13),
  $\mathbf{Y}\{\mathbf{x}\}_i$ does not multiply by $x_i$, so the true identity is
  $S(\mathbf{x}) = \sum_i x_i \mathbf{Y}\{\mathbf{x}\}_i$
  (`subhypergraphScore_eq_inner_tensorMap`), whereas $\sum_i \mathbf{Y}\{\mathbf{x}\}_i$ differs on
  $p = 3, k = 2, d = 2$ (`exists_sum_tensorMap_ne_subhypergraphScore`). See
  `Papers/arxiv_2011_11500/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2011_11500

open Set

/-! ### 1. Hyperedges, Candidate Solutions, and Combinatorial Overlaps -/

/-- A $d$-uniform hyperedge on $p$ vertices `Fin p`, represented as an edge of the canonical
complete $d$-uniform hypergraph `TauCeti.UniformHypergraph.complete d (Fin p)`. -/
@[ext]
structure Hyperedge (p d : ℕ) where
  /-- Underlying `d`-element vertex set. -/
  verts : Finset (Fin p)
  /-- Membership in `(TauCeti.UniformHypergraph.complete d (Fin p)).edges`. -/
  mem_edges : verts ∈ (TauCeti.UniformHypergraph.complete d (Fin p)).edges
  deriving DecidableEq

/-- Canonical equivalence between `Hyperedge p d` and `{s // s ∈ (complete d (Fin p)).edges}`. -/
def Hyperedge.equivSubtype (p d : ℕ) :
    Hyperedge p d ≃ {s : Finset (Fin p) // s ∈ (TauCeti.UniformHypergraph.complete d (Fin p)).edges}
    where
  toFun e := ⟨e.verts, e.mem_edges⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite enumeration of `Hyperedge p d`. -/
scoped instance instFintypeHyperedge (p d : ℕ) : Fintype (Hyperedge p d) :=
  Fintype.ofEquiv _ (Hyperedge.equivSubtype p d).symm

/-- Discrete measurable space on `Hyperedge p d`. -/
scoped instance instMeasurableSpaceHyperedge (p d : ℕ) : MeasurableSpace (Hyperedge p d) := ⊤

/-- Singleton measurability on `Hyperedge p d`. -/
scoped instance instMeasurableSingletonClassHyperedge (p d : ℕ) :
    MeasurableSingletonClass (Hyperedge p d) :=
  ⟨fun _ ↦ trivial⟩

/-- Every `e : Hyperedge p d` has cardinality `d`. -/
@[simp, grind =]
theorem Hyperedge.card_verts {p d : ℕ} (e : Hyperedge p d) : e.verts.card = d :=
  TauCeti.UniformHypergraph.mem_edges_complete.mp e.mem_edges

/-- Constructor for `Hyperedge p d` from a `d`-element `Finset (Fin p)`. -/
def Hyperedge.mkOfCard {p d : ℕ} (s : Finset (Fin p)) (hs : s.card = d) : Hyperedge p d :=
  ⟨s, TauCeti.UniformHypergraph.mem_edges_complete.mpr hs⟩

@[simp, grind =]
theorem Hyperedge.verts_mkOfCard {p d : ℕ} (s : Finset (Fin p)) (hs : s.card = d) :
    (Hyperedge.mkOfCard s hs).verts = s := by
  rfl

/-- There are $\binom{p}{d}$ hyperedges in `Hyperedge p d`. -/
@[simp, grind =]
theorem card_hyperedge (p d : ℕ) : Fintype.card (Hyperedge p d) = Nat.choose p d := by
  rw [Fintype.card_congr (Hyperedge.equivSubtype p d), Fintype.card_coe,
    TauCeti.UniformHypergraph.card_edges_complete, Fintype.card_fin]

/-- A candidate $k$-node solution $\mathbf{x} \in \mathcal{C}_{p,k}$, represented canonically as a
$k$-element subset of `Fin p`. -/
@[ext]
structure Solution (p k : ℕ) where
  /-- Underlying `k`-element vertex subset. -/
  nodes : Finset (Fin p)
  /-- Membership in `(Finset.univ : Finset (Fin p)).powersetCard k`. -/
  mem_powersetCard : nodes ∈ (Finset.univ : Finset (Fin p)).powersetCard k
  deriving DecidableEq

/-- Canonical equivalence between `Solution p k` and `{s // s ∈ univ.powersetCard k}`. -/
def Solution.equivSubtype (p k : ℕ) :
    Solution p k ≃ {s : Finset (Fin p) // s ∈ (Finset.univ : Finset (Fin p)).powersetCard k} where
  toFun x := ⟨x.nodes, x.mem_powersetCard⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite enumeration of `Solution p k`. -/
scoped instance instFintypeSolution (p k : ℕ) : Fintype (Solution p k) :=
  Fintype.ofEquiv _ (Solution.equivSubtype p k).symm

/-- Discrete measurable space on `Solution p k`. -/
scoped instance instMeasurableSpaceSolution (p k : ℕ) : MeasurableSpace (Solution p k) := ⊤

/-- Singleton measurability on `Solution p k`. -/
scoped instance instMeasurableSingletonClassSolution (p k : ℕ) :
    MeasurableSingletonClass (Solution p k) :=
  ⟨fun _ ↦ trivial⟩

/-- Every `x : Solution p k` has cardinality `k`. -/
@[simp, grind =]
theorem Solution.card_nodes {p k : ℕ} (x : Solution p k) : x.nodes.card = k :=
  (Finset.mem_powersetCard.mp x.mem_powersetCard).2

/-- Constructor for `Solution p k` from a `k`-element `Finset (Fin p)`. -/
def Solution.mkOfCard {p k : ℕ} (s : Finset (Fin p)) (hs : s.card = k) : Solution p k :=
  ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩⟩

@[simp, grind =]
theorem Solution.nodes_mkOfCard {p k : ℕ} (s : Finset (Fin p)) (hs : s.card = k) :
    (Solution.mkOfCard s hs).nodes = s := by
  rfl

/-- There are $\binom{p}{k}$ candidate solutions in $\mathcal{C}_{p,k}$. -/
@[simp, grind =]
theorem card_solution (p k : ℕ) : Fintype.card (Solution p k) = Nat.choose p k := by
  rw [Fintype.card_congr (Solution.equivSubtype p k), Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- `Solution p k` is nonempty whenever `k ≤ p`. -/
theorem nonempty_solution_of_le {p k : ℕ} (hkp : k ≤ p) : Nonempty (Solution p k) :=
  Fintype.card_pos_iff.mp (by rw [card_solution]; exact Nat.choose_pos hkp)

/-- The $\{0, 1\}^p \subset \mathbb{R}^p$ indicator vector of `x : Solution p k`. -/
def solutionIndicator {p k : ℕ} (x : Solution p k) : Fin p → ℝ :=
  fun i ↦ if i ∈ x.nodes then 1 else 0

theorem solutionIndicator_def {p k : ℕ} (x : Solution p k) :
    solutionIndicator x = fun i ↦ if i ∈ x.nodes then 1 else 0 := by
  rfl

@[simp, grind =]
theorem solutionIndicator_apply {p k : ℕ} (x : Solution p k) (i : Fin p) :
    solutionIndicator x i = if i ∈ x.nodes then 1 else 0 := by
  rfl

/-- Coordinates of `solutionIndicator x` satisfy $x_i^2 = x_i$. -/
theorem solutionIndicator_mul_self {p k : ℕ} (x : Solution p k) (i : Fin p) :
    solutionIndicator x i * solutionIndicator x i = solutionIndicator x i := by
  by_cases hi : i ∈ x.nodes <;> simp [hi]

/-- Coordinates of `solutionIndicator x` satisfy $\sum_{i=1}^p x_i = k$. -/
@[grind =]
theorem sum_solutionIndicator {p k : ℕ} (x : Solution p k) :
    (∑ i : Fin p, solutionIndicator x i) = (k : ℝ) := by
  simp only [solutionIndicator_apply, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Solution.card_nodes]

/-- Bijection between `Solution p k` and binary vectors
`{v : Fin p → ℝ // (∀ i, v i = 0 ∨ v i = 1) ∧ ∑ i, v i = k}` defining $\mathcal{C}_{p,k}$. -/
def solutionEquivBinaryVec (p k : ℕ) :
    Solution p k ≃ {v : Fin p → ℝ // (∀ i, v i = 0 ∨ v i = 1) ∧ (∑ i : Fin p, v i) = (k : ℝ)} where
  toFun x := ⟨solutionIndicator x,
    ⟨fun i ↦ by by_cases hi : i ∈ x.nodes <;> simp [hi], sum_solutionIndicator x⟩⟩
  invFun v := Solution.mkOfCard (Finset.univ.filter fun i ↦ v.1 i = 1) (by
    have hsum : (∑ i : Fin p, v.1 i) = ((Finset.univ.filter fun i ↦ v.1 i = 1).card : ℝ) := by
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases v.2.1 i with h0 | h1
      · simp [h0]
      · simp [h1]
    exact_mod_cast hsum.symm.trans v.2.2)
  left_inv x := by
    ext i
    simp only [Solution.nodes_mkOfCard, Finset.mem_filter, Finset.mem_univ, true_and,
      solutionIndicator_apply, ite_eq_left_iff, zero_ne_one, imp_false, Decidable.not_not]
  right_inv v := by
    ext i
    simp only [solutionIndicator_apply, Solution.nodes_mkOfCard, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rcases v.2.1 i with h0 | h1
    · simp [h0]
    · simp [h1]

/-- Number of shared nodes $\langle \mathbf{x}, \mathbf{y} \rangle = |x \cap y|$. -/
def solutionOverlap {p k : ℕ} (x y : Solution p k) : ℕ :=
  (x.nodes ∩ y.nodes).card

theorem solutionOverlap_def {p k : ℕ} (x y : Solution p k) :
    solutionOverlap x y = (x.nodes ∩ y.nodes).card := by
  rfl

@[simp, grind =]
theorem solutionOverlap_self {p k : ℕ} (x : Solution p k) : solutionOverlap x x = k := by
  rw [solutionOverlap_def, Finset.inter_self, Solution.card_nodes]

theorem solutionOverlap_comm {p k : ℕ} (x y : Solution p k) :
    solutionOverlap x y = solutionOverlap y x := by
  rw [solutionOverlap_def, solutionOverlap_def, Finset.inter_comm]

theorem solutionOverlap_le {p k : ℕ} (x y : Solution p k) : solutionOverlap x y ≤ k := by
  rw [solutionOverlap_def]
  exact (Finset.card_le_card Finset.inter_subset_left).trans_eq x.card_nodes

/-- The Euclidean dot product $\sum_i x_i y_i$ equals `solutionOverlap x y`. -/
theorem sum_mul_solutionIndicator_eq_overlap {p k : ℕ} (x y : Solution p k) :
    (∑ i : Fin p, solutionIndicator x i * solutionIndicator y i) = (solutionOverlap x y : ℝ) := by
  rw [solutionOverlap_def]
  have hprod : ∀ i : Fin p,
      solutionIndicator x i * solutionIndicator y i =
        if i ∈ x.nodes ∩ y.nodes then 1 else 0 := by
    intro i
    by_cases hx : i ∈ x.nodes
    · by_cases hy : i ∈ y.nodes <;> simp [hx, hy]
    · simp [hx]
  simp_rw [hprod]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Two solutions in $\mathcal{C}_{p,k}$ have overlap $k$ if and only if they are equal. -/
@[simp]
theorem solutionOverlap_eq_self_iff {p k : ℕ} (x y : Solution p k) :
    solutionOverlap x y = k ↔ x = y := by
  constructor
  · intro h
    ext1
    have heq : x.nodes ∩ y.nodes = x.nodes :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        (by rw [Solution.card_nodes, ← solutionOverlap_def, h])
    exact Finset.eq_of_subset_of_card_le (heq ▸ Finset.inter_subset_right)
      (by rw [Solution.card_nodes, Solution.card_nodes])
  · rintro rfl
    exact solutionOverlap_self x

/-- The set of uniform $d$-hyperedges whose vertices lie in `x : Solution p k`. -/
def solutionEdges {p k : ℕ} (d : ℕ) (x : Solution p k) : Finset (Hyperedge p d) :=
  Finset.univ.filter fun e : Hyperedge p d ↦ e.verts ⊆ x.nodes

theorem solutionEdges_def {p k : ℕ} (d : ℕ) (x : Solution p k) :
    solutionEdges d x = Finset.univ.filter fun e : Hyperedge p d ↦ e.verts ⊆ x.nodes := by
  rfl

@[simp, grind =]
theorem mem_solutionEdges_iff {p k d : ℕ} {x : Solution p k} {e : Hyperedge p d} :
    e ∈ solutionEdges d x ↔ e.verts ⊆ x.nodes := by
  simp [solutionEdges_def]

/-- Every solution `x : Solution p k` induces exactly $\binom{k}{d}$ hyperedges. -/
@[simp, grind =]
theorem card_solutionEdges {p k : ℕ} (d : ℕ) (x : Solution p k) :
    (solutionEdges d x).card = Nat.choose k d := by
  have hbij : (solutionEdges d x).card = (x.nodes.powersetCard d).card := by
    refine Finset.card_bij (fun e _ ↦ e.verts) ?_ ?_ ?_
    · intro e he
      exact Finset.mem_powersetCard.mpr ⟨mem_solutionEdges_iff.mp he, e.card_verts⟩
    · intro e₁ _ e₂ _ h
      exact Hyperedge.ext h
    · intro s hs
      rcases Finset.mem_powersetCard.mp hs with ⟨hsx, hscard⟩
      exact ⟨Hyperedge.mkOfCard s hscard, mem_solutionEdges_iff.mpr hsx, rfl⟩
  rw [hbij, Finset.card_powersetCard, x.card_nodes]

/-- Two solutions `x, y : Solution p k` share $\binom{\langle x, y \rangle}{d}$ hyperedges. -/
@[simp, grind =]
theorem card_inter_solutionEdges {p k : ℕ} (d : ℕ) (x y : Solution p k) :
    (solutionEdges d x ∩ solutionEdges d y).card = Nat.choose (solutionOverlap x y) d := by
  rw [solutionOverlap_def, ← Finset.card_powersetCard d (x.nodes ∩ y.nodes)]
  refine Finset.card_bij (fun e _ ↦ e.verts) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_inter, mem_solutionEdges_iff] at he
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_inter he.1 he.2, e.card_verts⟩
  · intro e₁ _ e₂ _ h
    exact Hyperedge.ext h
  · intro s hs
    rcases Finset.mem_powersetCard.mp hs with ⟨hsub, hscard⟩
    refine ⟨Hyperedge.mkOfCard s hscard, ?_, rfl⟩
    simp only [Finset.mem_inter, mem_solutionEdges_iff, Hyperedge.verts_mkOfCard]
    exact ⟨hsub.trans Finset.inter_subset_left, hsub.trans Finset.inter_subset_right⟩

/-- Set difference `solutionEdges d x \ solutionEdges d y` has size
$\binom{k}{d} - \binom{\langle x, y \rangle}{d}$. -/
theorem card_sdiff_solutionEdges {p k : ℕ} (d : ℕ) (x y : Solution p k) :
    (solutionEdges d x \ solutionEdges d y).card =
      Nat.choose k d - Nat.choose (solutionOverlap x y) d := by
  have h := Finset.card_sdiff_add_card_inter (solutionEdges d x) (solutionEdges d y)
  rw [card_solutionEdges, card_inter_solutionEdges] at h
  omega

/-! ### 2. Order-$d$ Tensor Notation and Observation Model -/

/-- Outer product $\mathbf{U} \otimes \mathbf{V}$ of tensors of orders $d_1$ and $d_2$. -/
def tensorOuterProd {p d₁ d₂ : ℕ} (U : (Fin d₁ → Fin p) → ℝ) (V : (Fin d₂ → Fin p) → ℝ) :
    (Fin (d₁ + d₂) → Fin p) → ℝ :=
  fun idx ↦ U (fun j ↦ idx (Fin.castAdd d₂ j)) * V (fun j ↦ idx (Fin.natAdd d₁ j))

@[simp, grind =]
theorem tensorOuterProd_apply {p d₁ d₂ : ℕ} (U : (Fin d₁ → Fin p) → ℝ)
    (V : (Fin d₂ → Fin p) → ℝ) (idx : Fin (d₁ + d₂) → Fin p) :
    tensorOuterProd U V idx =
      U (fun j ↦ idx (Fin.castAdd d₂ j)) * V (fun j ↦ idx (Fin.natAdd d₁ j)) := by
  rfl

/-- $d$-th outer power $\mathbf{x}^{\otimes d} \in (\mathbb{R}^p)^{\otimes d}$. -/
def tensorOuterPow {p : ℕ} (x : Fin p → ℝ) (d : ℕ) : (Fin d → Fin p) → ℝ :=
  fun idx ↦ ∏ j : Fin d, x (idx j)

@[simp, grind =]
theorem tensorOuterPow_apply {p : ℕ} (x : Fin p → ℝ) (d : ℕ) (idx : Fin d → Fin p) :
    tensorOuterPow x d idx = ∏ j : Fin d, x (idx j) := by
  rfl

/-- Partial tensor contraction $\langle \mathbf{U}, \mathbf{V} \rangle$. -/
def tensorContract {p d₁ d₂ : ℕ} (U : (Fin (d₁ + d₂) → Fin p) → ℝ)
    (V : (Fin d₂ → Fin p) → ℝ) : (Fin d₁ → Fin p) → ℝ :=
  fun prefixIdx ↦ ∑ tailIdx : Fin d₂ → Fin p,
    U (Fin.append prefixIdx tailIdx) * V tailIdx

@[simp, grind =]
theorem tensorContract_apply {p d₁ d₂ : ℕ} (U : (Fin (d₁ + d₂) → Fin p) → ℝ)
    (V : (Fin d₂ → Fin p) → ℝ) (prefixIdx : Fin d₁ → Fin p) :
    tensorContract U V prefixIdx =
      ∑ tailIdx : Fin d₂ → Fin p, U (Fin.append prefixIdx tailIdx) * V tailIdx := by
  rfl

/-- Scalar inner product $\langle \mathbf{U}, \mathbf{V} \rangle$ of order-$d$ tensors. -/
def tensorInner {p d : ℕ} (U V : (Fin d → Fin p) → ℝ) : ℝ :=
  ∑ idx : Fin d → Fin p, U idx * V idx

theorem tensorInner_def {p d : ℕ} (U V : (Fin d → Fin p) → ℝ) :
    tensorInner U V = ∑ idx : Fin d → Fin p, U idx * V idx := by
  rfl

/-- Multilinear tensor-to-vector map $\mathbf{U}\{\mathbf{x}\} : \mathbb{R}^p \to \mathbb{R}^p$
(Eq. (1)). -/
def tensorMap {p : ℕ} : {d : ℕ} → ((Fin d → Fin p) → ℝ) → (Fin p → ℝ) → (Fin p → ℝ)
  | 0, _, _ => 0
  | _ + 1, U, x => fun i ↦ ∑ rest : Fin _ → Fin p, U (Fin.cons i rest) * ∏ j, x (rest j)

@[simp, grind =]
theorem tensorMap_succ_apply {p m : ℕ} (U : (Fin (m + 1) → Fin p) → ℝ) (x : Fin p → ℝ)
    (i : Fin p) :
    tensorMap U x i = ∑ rest : Fin m → Fin p, U (Fin.cons i rest) * ∏ j : Fin m, x (rest j) := by
  rfl

/-- Unfolded observation vector space $\mathbb{R}^{\binom{p}{d}}$ indexed by `Hyperedge p d`. -/
abbrev ObsVec (p d : ℕ) : Type := Hyperedge p d → ℝ

/-- Strict-increase predicate $i_1 < i_2 < \dots < i_d$ on `idx : Fin d → Fin p`. -/
abbrev IsStrictlyIncreasingTuple {p d : ℕ} (idx : Fin d → Fin p) : Prop :=
  StrictMono idx

/-- Canonical equivalence between strictly increasing tuples `idx : Fin d → Fin p` and
`Hyperedge p d`, via `Finset.orderEmbOfFin`. -/
def strictlyIncreasingTupleEquivHyperedge (p d : ℕ) :
    {idx : Fin d → Fin p // IsStrictlyIncreasingTuple idx} ≃ Hyperedge p d where
  toFun idx := Hyperedge.mkOfCard (Finset.univ.map ⟨idx.1, idx.2.injective⟩) (by simp)
  invFun e := ⟨fun j ↦ e.verts.orderEmbOfFin e.card_verts j,
    (e.verts.orderEmbOfFin e.card_verts).strictMono⟩
  left_inv idx := by
    apply Subtype.ext
    exact (Finset.orderEmbOfFin_unique (by simp)
      (fun j ↦ Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩) idx.2).symm
  right_inv e := by
    ext a
    simp only [Hyperedge.verts_mkOfCard, Finset.mem_map, Finset.mem_univ,
      Function.Embedding.coeFn_mk, true_and]
    have hrange := Finset.range_orderEmbOfFin e.verts e.card_verts
    constructor
    · rintro ⟨j, rfl⟩
      exact Finset.orderEmbOfFin_mem e.verts e.card_verts j
    · intro ha
      have ha' : a ∈ Set.range (e.verts.orderEmbOfFin e.card_verts) := by
        rwa [hrange, Finset.mem_coe]
      exact ha'

@[simp, grind =]
theorem strictlyIncreasingTupleEquivHyperedge_apply_verts {p d : ℕ}
    (idx : {idx : Fin d → Fin p // IsStrictlyIncreasingTuple idx}) :
    (strictlyIncreasingTupleEquivHyperedge p d idx).verts =
      Finset.univ.map ⟨idx.1, idx.2.injective⟩ := by
  rfl

/-- Embedding an unfolded hyperedge weight vector `Y : ObsVec p d` into an order-$d$ tensor on
$\mathbb{R}^p$ supported on strictly increasing tuples $i_1 < \dots < i_d$
(Eq. (2)). -/
def embedObsTensor {p d : ℕ} (Y : ObsVec p d) : (Fin d → Fin p) → ℝ :=
  fun idx ↦ if h : IsStrictlyIncreasingTuple idx then
    Y (strictlyIncreasingTupleEquivHyperedge p d ⟨idx, h⟩)
  else 0

@[simp, grind =]
theorem embedObsTensor_of_strictMono {p d : ℕ} (Y : ObsVec p d) (idx : Fin d → Fin p)
    (h : IsStrictlyIncreasingTuple idx) :
    embedObsTensor Y idx = Y (strictlyIncreasingTupleEquivHyperedge p d ⟨idx, h⟩) := by
  simp [embedObsTensor, h]

@[simp, grind =]
theorem embedObsTensor_of_not_strictMono {p d : ℕ} (Y : ObsVec p d) (idx : Fin d → Fin p)
    (h : ¬ IsStrictlyIncreasingTuple idx) :
    embedObsTensor Y idx = 0 := by
  simp [embedObsTensor, h]

/-- Full order-$d$ observation tensor
$\mathbf{Y} = (\beta \mathbf{x}^{\otimes d} + \mathbf{Z})\mathbbm{1}_{\{i_1 < \dots < i_d\}}$
(Eq. (2)). -/
def observedTensor {p k d : ℕ} (β : ℝ) (x : Solution p k) (Z : (Fin d → Fin p) → ℝ) :
    (Fin d → Fin p) → ℝ :=
  fun idx ↦ if IsStrictlyIncreasingTuple idx then
    β * tensorOuterPow (solutionIndicator x) d idx + Z idx
  else 0

@[simp, grind =]
theorem observedTensor_apply {p k d : ℕ} (β : ℝ) (x : Solution p k) (Z : (Fin d → Fin p) → ℝ)
    (idx : Fin d → Fin p) :
    observedTensor β x Z idx =
      if IsStrictlyIncreasingTuple idx then
        β * tensorOuterPow (solutionIndicator x) d idx + Z idx
      else 0 := by
  rfl

/-- Sum of hyperedge weights $S(\hat{\mathbf{x}}) = \sum_{e \subseteq \hat{\mathbf{x}}} Y_e$
inside a candidate solution (Eq. (3)). -/
def subhypergraphScore {p k : ℕ} (d : ℕ) (Y : ObsVec p d) (xHat : Solution p k) : ℝ :=
  ∑ e ∈ solutionEdges d xHat, Y e

theorem subhypergraphScore_def {p k : ℕ} (d : ℕ) (Y : ObsVec p d) (xHat : Solution p k) :
    subhypergraphScore d Y xHat = ∑ e ∈ solutionEdges d xHat, Y e := by
  rfl

/-- Exact tensor-contraction identity $S(\hat{\mathbf{x}}) =
\langle \mathbf{Y}, \hat{\mathbf{x}}^{\otimes d} \rangle$ (Eq. (3)). -/
theorem subhypergraphScore_eq_tensorInner_embedObsTensor {p k d : ℕ} (Y : ObsVec p d)
    (xHat : Solution p k) :
    subhypergraphScore d Y xHat =
      tensorInner (embedObsTensor Y) (tensorOuterPow (solutionIndicator xHat) d) := by
  rw [tensorInner_def, subhypergraphScore_def]
  let S_inc := Finset.univ.filter fun idx : Fin d → Fin p ↦ IsStrictlyIncreasingTuple idx
  have hsplit : (∑ idx : Fin d → Fin p,
      embedObsTensor Y idx * tensorOuterPow (solutionIndicator xHat) d idx) =
      ∑ idx : {idx : Fin d → Fin p // IsStrictlyIncreasingTuple idx},
        Y (strictlyIncreasingTupleEquivHyperedge p d idx) *
          tensorOuterPow (solutionIndicator xHat) d idx.1 := by
    have h1 : (∑ idx : Fin d → Fin p,
        embedObsTensor Y idx * tensorOuterPow (solutionIndicator xHat) d idx) =
        ∑ idx ∈ S_inc, embedObsTensor Y idx * tensorOuterPow (solutionIndicator xHat) d idx := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S_inc) fun idx _ hnot ↦ ?_
      simp only [S_inc, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      simp [embedObsTensor_of_not_strictMono Y idx hnot]
    have h2 : (∑ idx ∈ S_inc,
        embedObsTensor Y idx * tensorOuterPow (solutionIndicator xHat) d idx) =
        ∑ idx : {idx : Fin d → Fin p // IsStrictlyIncreasingTuple idx},
          embedObsTensor Y idx.1 * tensorOuterPow (solutionIndicator xHat) d idx.1 :=
      Finset.sum_subtype S_inc (fun idx ↦ by simp [S_inc])
        (fun idx ↦ embedObsTensor Y idx * tensorOuterPow (solutionIndicator xHat) d idx)
    rw [h1, h2]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [embedObsTensor_of_strictMono Y idx.1 idx.2]
  rw [hsplit]
  let eqv := strictlyIncreasingTupleEquivHyperedge p d
  have hbij : (∑ idx : {idx : Fin d → Fin p // IsStrictlyIncreasingTuple idx},
      Y (eqv idx) * tensorOuterPow (solutionIndicator xHat) d idx.1) =
      ∑ e : Hyperedge p d,
        Y e * tensorOuterPow (solutionIndicator xHat) d (eqv.symm e).1 := by
    simpa only [Equiv.symm_apply_apply] using
      eqv.sum_comp fun e ↦ Y e * tensorOuterPow (solutionIndicator xHat) d (eqv.symm e).1
  rw [hbij]
  have hprod : ∀ e : Hyperedge p d,
      tensorOuterPow (solutionIndicator xHat) d (eqv.symm e).1 =
      if e ∈ solutionEdges d xHat then 1 else 0 := by
    intro e
    rw [tensorOuterPow_apply]
    by_cases hmem_edge : e ∈ solutionEdges d xHat
    · simp only [hmem_edge, ↓reduceIte]
      have hsub := mem_solutionEdges_iff.mp hmem_edge
      refine Finset.prod_eq_one fun j _ ↦ ?_
      have hmem : (eqv.symm e).1 j ∈ e.verts :=
        Finset.orderEmbOfFin_mem e.verts e.card_verts j
      simp [solutionIndicator_apply, hsub hmem]
    · simp only [hmem_edge, ↓reduceIte]
      have hsub : ¬ e.verts ⊆ xHat.nodes := fun h ↦ hmem_edge (mem_solutionEdges_iff.mpr h)
      obtain ⟨a, hae, hax⟩ := Finset.not_subset.mp hsub
      have hrange := Finset.range_orderEmbOfFin e.verts e.card_verts
      have ha' : a ∈ Set.range (e.verts.orderEmbOfFin e.card_verts) := by
        rwa [hrange, Finset.mem_coe]
      rcases ha' with ⟨j, hj⟩
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      change solutionIndicator xHat (e.verts.orderEmbOfFin e.card_verts j) = 0
      rw [hj]
      simp [solutionIndicator_apply, hax]
  simp_rw [hprod, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter]

/-- Repaired middle identity for Eq. (3) when $d = m + 1$:
$S(\hat{\mathbf{x}}) = \sum_i \hat{x}_i \mathbf{Y}\{\hat{\mathbf{x}}\}_i$. -/
theorem subhypergraphScore_eq_inner_tensorMap {p k m : ℕ} (Y : ObsVec p (m + 1))
    (xHat : Solution p k) :
    subhypergraphScore (m + 1) Y xHat =
      ∑ i : Fin p,
        solutionIndicator xHat i *
          tensorMap (embedObsTensor Y) (solutionIndicator xHat) i := by
  rw [subhypergraphScore_eq_tensorInner_embedObsTensor, tensorInner_def]
  have hcons := (Equiv.sum_comp (Fin.consEquiv fun _ : Fin (m + 1) ↦ Fin p)
    fun idx ↦ embedObsTensor Y idx * tensorOuterPow (solutionIndicator xHat) (m + 1) idx).symm
  rw [hcons, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tensorMap_succ_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun rest _ ↦ ?_
  change embedObsTensor Y (Fin.cons i rest) *
      tensorOuterPow (solutionIndicator xHat) (m + 1) (Fin.cons i rest) =
    solutionIndicator xHat i * (embedObsTensor Y (Fin.cons i rest) * ∏ j, _)
  rw [tensorOuterPow_apply, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

/-- Genuine-carrier counterexample to the un-weighted middle expression
$\sum_i \mathbf{Y}\{\mathbf{x}\}_i$ in Eq. (3) on $p = 3, k = 2, d = 2$. -/
theorem exists_sum_tensorMap_ne_subhypergraphScore :
    ∃ (Y : ObsVec 3 2) (x : Solution 3 2),
      (∑ i : Fin 3, tensorMap (embedObsTensor Y) (solutionIndicator x) i) ≠
        subhypergraphScore 2 Y x := by
  let x : Solution 3 2 := Solution.mkOfCard {(1 : Fin 3), (2 : Fin 3)} (by decide)
  let idx01 : Fin 2 → Fin 3 := ![0, 1]
  have hinc01 : IsStrictlyIncreasingTuple idx01 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [idx01]
  let e₀₁ : Hyperedge 3 2 := strictlyIncreasingTupleEquivHyperedge 3 2 ⟨idx01, hinc01⟩
  let Y : ObsVec 3 2 := fun e ↦ if e = e₀₁ then 1 else 0
  refine ⟨Y, x, ?_⟩
  have h0_not_x : (0 : Fin 3) ∉ x.nodes := by
    change (0 : Fin 3) ∉ ({(1 : Fin 3), (2 : Fin 3)} : Finset (Fin 3))
    decide
  have h1_mem_x : (1 : Fin 3) ∈ x.nodes := by
    change (1 : Fin 3) ∈ ({(1 : Fin 3), (2 : Fin 3)} : Finset (Fin 3))
    decide
  have hscore : subhypergraphScore 2 Y x = 0 := by
    rw [subhypergraphScore_def]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    rw [mem_solutionEdges_iff] at he
    have hne : e ≠ e₀₁ := by
      intro h
      subst h
      have h0_mem : (0 : Fin 3) ∈ e₀₁.verts :=
        Finset.mem_map.mpr ⟨0, Finset.mem_univ 0, rfl⟩
      exact h0_not_x (he h0_mem)
    simp [Y, hne]
  have hnonneg : ∀ (i : Fin 3) (rest : Fin 1 → Fin 3),
      0 ≤ embedObsTensor Y (Fin.cons i rest) * solutionIndicator x (rest 0) := by
    intro i rest
    refine mul_nonneg ?_ ?_
    · by_cases h : IsStrictlyIncreasingTuple (Fin.cons i rest)
      · rw [embedObsTensor_of_strictMono Y _ h]
        by_cases he : strictlyIncreasingTupleEquivHyperedge 3 2 ⟨Fin.cons i rest, h⟩ = e₀₁ <;>
          simp [Y, he]
      · simp [embedObsTensor_of_not_strictMono Y _ h]
    · by_cases hx : rest 0 ∈ x.nodes <;> simp [solutionIndicator_apply, hx]
  have hpos : 0 < ∑ i : Fin 3, tensorMap (embedObsTensor Y) (solutionIndicator x) i := by
    have hle1 : tensorMap (embedObsTensor Y) (solutionIndicator x) 0 ≤
        ∑ i : Fin 3, tensorMap (embedObsTensor Y) (solutionIndicator x) i :=
      Finset.single_le_sum
        (f := fun i : Fin 3 ↦ tensorMap (embedObsTensor Y) (solutionIndicator x) i)
        (fun i _ ↦ Finset.sum_nonneg fun rest _ ↦ by
          simpa [Fin.prod_univ_one] using hnonneg i rest) (Finset.mem_univ 0)
    have hle2 : embedObsTensor Y (Fin.cons 0 fun _ : Fin 1 ↦ 1) * solutionIndicator x 1 ≤
        tensorMap (embedObsTensor Y) (solutionIndicator x) 0 := by
      rw [tensorMap_succ_apply]
      have hterm := Finset.single_le_sum (f := fun rest : Fin 1 → Fin 3 ↦
        embedObsTensor Y (Fin.cons 0 rest) * ∏ j : Fin 1, solutionIndicator x (rest j))
        (fun rest _ ↦ by simpa [Fin.prod_univ_one] using hnonneg 0 rest)
        (Finset.mem_univ (fun _ : Fin 1 ↦ (1 : Fin 3)))
      simpa [Fin.prod_univ_one] using hterm
    have heq_idx : (Fin.cons (0 : Fin 3) fun _ : Fin 1 ↦ (1 : Fin 3)) = idx01 := by
      ext j
      fin_cases j <;> rfl
    have heval : embedObsTensor Y (Fin.cons 0 fun _ : Fin 1 ↦ 1) * solutionIndicator x 1 = 1 := by
      rw [heq_idx, embedObsTensor_of_strictMono Y idx01 hinc01]
      simp [Y, e₀₁, solutionIndicator_apply, h1_mem_x]
    linarith
  rw [hscore]
  exact hpos.ne'


end Papers.arxiv_2011_11500

end
