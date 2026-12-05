module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Guigues, "Concerning Iterative
   Graph Normalization and Maximum Weight Independent Sets", arXiv:2012.07764 (v1),
   https://arxiv.org/abs/2012.07764. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Birkhoff
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2012_07764.Defs
public import Papers.arxiv_2012_07764.Basic
public import Papers.arxiv_2012_07764.FixedPointsAndBasins
public import Papers.arxiv_2012_07764.Stability
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Iterative Cross Normalization and the Assignment Problem

Formalization of the softmax zero-temperature parallel (§4), the bipartite assignment problem via
the line graph of $K_{n,m}$ and Birkhoff–von Neumann (§7), matrix row/column/cross normalization
and its Kronecker vectorization to graph normalization on the line-dual of $K_{n,n}$ (§7), and
the four specialization theorems (permutation equivariance, normalizable matchings, density $2$
with spectral radius $h'(0)/2$ and attractivity, and the repaired attraction basin with its
$10 \times 10$ monotonicity counterexample) for `arXiv:2012.07764v1`.

## Main declarations
* `softmax`, `tendsto_softmax_zero_of_unique_max`: Softmax and zero-temperature limit (§4).
* `lineDualGraph`, `lineDualGraph_iso_lineGraph`, `assignmentValue`,
  `assignmentValue_eq_mwisValue`, `maximal_isIndepSet_lineDualGraph_iff_perm`,
  `isBinaryMatrix_matching_iff`, `isPerfectMatching_iff_permMatrix`,
  `assignmentValue_eq_sup_perm`, `zeroPadCols`, `assignmentValue_zeroPadCols`,
  `birkhoff_von_neumann_eq_convexHull`, `exists_eq_sum_perm_doublyStochastic`:
  assignment problem reduction, square reduction, and Birkhoff–von Neumann (§7).
* `rowNorm`, `colNorm`, `crossSum`, `crossNorm`, `actCrossNorm`, `crossNormIter`,
  `IsRowNormalizable`, `IsColNormalizable`, `IsCrossNormalizable`,
  `isCrossNormalizable_iff_isRowNormalizable_or_isColNormalizable`, `matVec`, `unvec`,
  `adjMatrix_lineDualGraph_eq_kronecker`, `shiftedAdjMatrix_lineDualGraph_eq_kronecker`,
  `isRegularOfDegree_lineDualGraph`, `matVec_crossNorm_eq_graphNorm`:
  matrix normalization and Kronecker vectorization (§7).
* `crossNorm_permMatrix_mul`, `actCrossNorm_permMatrix_mul`,
  `isCrossNormalizable_matching_iff_permMatrix`, `subsetDensity_lineDualGraph_perm`,
  `crossNorm_permMatrix_spectralRadius`, `crossNorm_permMatrix_attractive`,
  `crossNorm_id_permMatrix_attractive`, `crossNorm_basin_monotone_counterexample`,
  `crossNorm_basin_convergence_repaired`: the four assignment-problem specializations (§7).

## Source correspondence
* `IterativeGraphNormalization.tex` §4 L591--602; §7 L1298--1385.

## Formalization Notes
* §7 Bullet 4 (L1377--1384): componentwise monotonicity on `j = σ i` in the cross-normalization
  basin fails in general under `1/2 < X i (σ i)` and `X i j < 1 / (4n - 4)` alone, even when
  `X = crossNorm Y` (`crossNorm_basin_monotone_counterexample`, `10 × 10`);
  `crossNorm_basin_convergence_repaired` establishes basin convergence to `σ.permMatrix ℝ`,
  strict AP optimality of `σ`, monotone decay outside `σ`, and monotonicity on `σ` when
  `∀ i, crossSum X i (σ i) ≤ 1`.
-/

namespace Papers.arxiv_2012_07764

public section

open SimpleGraph Matrix
open scoped Kronecker

section Softmax

/-- Softmax operator at temperature `τ : ℝ` on a finite weight vector `x : V → ℝ`. -/
noncomputable def softmax {V : Type*} [Fintype V] (τ : ℝ) (x : V → ℝ) (i : V) : ℝ :=
  Real.exp (x i / τ) / ∑ j : V, Real.exp (x j / τ)

theorem softmax_def {V : Type*} [Fintype V] (τ : ℝ) (x : V → ℝ) :
    softmax τ x = fun i ↦ Real.exp (x i / τ) / ∑ j : V, Real.exp (x j / τ) := by rfl

@[simp]
theorem softmax_apply {V : Type*} [Fintype V] (τ : ℝ) (x : V → ℝ) (i : V) :
    softmax τ x i = Real.exp (x i / τ) / ∑ j : V, Real.exp (x j / τ) := by rfl

/-- Every entry of `softmax τ x` is strictly positive. -/
theorem softmax_pos {V : Type*} [Fintype V] (τ : ℝ) (x : V → ℝ) (i : V) :
    0 < softmax τ x i :=
  div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨i, Finset.mem_univ i⟩)

/-- For a nonempty finite domain, the entries of `softmax τ x` sum to `1`. -/
theorem sum_softmax_eq_one {V : Type*} [Fintype V] [Nonempty V] (τ : ℝ) (x : V → ℝ) :
    ∑ i : V, softmax τ x i = 1 := by
  simp only [softmax_apply, ← Finset.sum_div]
  have hpos : 0 < ∑ j : V, Real.exp (x j / τ) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  exact div_self hpos.ne'

private theorem tendsto_exp_neg_div_nhdsGT_zero {c : ℝ} (hc : c < 0) :
    Filter.Tendsto (fun τ : ℝ ↦ Real.exp (c / τ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hinv : Filter.Tendsto (fun τ : ℝ ↦ τ⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero
  have hbot : Filter.Tendsto (fun τ : ℝ ↦ c / τ) (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
    simpa only [div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop_of_neg hc hinv
  exact Real.tendsto_exp_atBot.comp hbot

private lemma tendsto_finset_sum_zero' {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds 0)) :
    Filter.Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact tendsto_const_nhds
  | @insert a t ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Zero-temperature limit of Softmax: if `i₀` is the unique strict maximizer of `x`, then
`softmax τ x → Pi.single i₀ 1` as `τ → 0⁺`. -/
theorem tendsto_softmax_zero_of_unique_max {V : Type*} [Fintype V] [DecidableEq V]
    {x : V → ℝ} {i₀ : V} (hmax : ∀ j ≠ i₀, x j < x i₀) :
    Filter.Tendsto (fun τ ↦ softmax τ x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Pi.single i₀ 1)) := by
  rw [tendsto_pi_nhds]
  intro i
  have hrewrite (τ : ℝ) :
      softmax τ x i = Real.exp ((x i - x i₀) / τ) /
        (1 + ∑ j ∈ Finset.univ.erase i₀, Real.exp ((x j - x i₀) / τ)) := by
    rw [softmax_apply, ← div_div_div_cancel_right₀ (Real.exp_ne_zero (x i₀ / τ))
      (Real.exp (x i / τ)) (∑ j : V, Real.exp (x j / τ))]
    congr 1
    · rw [← Real.exp_sub, sub_div]
    · rw [Finset.sum_div, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
        div_self (Real.exp_ne_zero _)]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ by rw [← Real.exp_sub, sub_div]
  simp_rw [hrewrite]
  have hsum_zero :
      Filter.Tendsto (fun τ : ℝ ↦ ∑ j ∈ Finset.univ.erase i₀, Real.exp ((x j - x i₀) / τ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_finset_sum_zero' (Finset.univ.erase i₀) fun j hj ↦
      tendsto_exp_neg_div_nhdsGT_zero (sub_neg.mpr (hmax j (Finset.ne_of_mem_erase hj)))
  have hden :
      Filter.Tendsto (fun τ : ℝ ↦ 1 + ∑ j ∈ Finset.univ.erase i₀, Real.exp ((x j - x i₀) / τ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hsum_zero
  by_cases hi : i = i₀
  · subst hi
    simp only [Pi.single_eq_same, sub_self, zero_div, Real.exp_zero]
    simpa only [one_div, inv_one] using hden.inv₀ one_ne_zero
  · rw [Pi.single_eq_of_ne hi]
    have hdiv := (tendsto_exp_neg_div_nhdsGT_zero (sub_neg.mpr (hmax i hi))).div hden one_ne_zero
    simpa only [Pi.div_def, zero_div] using hdiv

end Softmax

section BipartiteMatchingAndBirkhoff

/-- Line-dual graph on `V₁ × V₂`: edges correspond to pairs `(a, b) ∈ V₁ × V₂` of the complete
bipartite graph `(V₁, V₂)`, adjacent iff distinct and sharing an endpoint. -/
def lineDualGraph (V₁ V₂ : Type*) : SimpleGraph (V₁ × V₂) where
  Adj p q := p ≠ q ∧ (p.1 = q.1 ∨ p.2 = q.2)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem lineDualGraph_adj {V₁ V₂ : Type*} (p q : V₁ × V₂) :
    (lineDualGraph V₁ V₂).Adj p q ↔ p ≠ q ∧ (p.1 = q.1 ∨ p.2 = q.2) := by
  unfold lineDualGraph; rfl

instance instDecidableRelLineDualGraphAdj {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂] :
    DecidableRel (lineDualGraph V₁ V₂).Adj := fun p q ↦
  decidable_of_iff (p ≠ q ∧ (p.1 = q.1 ∨ p.2 = q.2)) (lineDualGraph_adj p q).symm

private def edgeToPair {V₁ V₂ : Type*} (e : Sym2 (V₁ ⊕ V₂)) : Option (V₁ × V₂) :=
  Sym2.lift
    ⟨fun x y ↦ match x, y with
      | .inl a, .inr b => some (a, b)
      | .inr b, .inl a => some (a, b)
      | _, _ => none,
      fun x y ↦ by cases x <;> cases y <;> rfl⟩ e

private lemma edgeToPair_mk {V₁ V₂ : Type*} (a : V₁) (b : V₂) :
    edgeToPair s(Sum.inl a, Sum.inr b) = some (a, b) := rfl

private lemma edgeToPair_mk_symm {V₁ V₂ : Type*} (a : V₁) (b : V₂) :
    edgeToPair s(Sum.inr b, Sum.inl a) = some (a, b) := rfl

private lemma edgeToPair_isSome {V₁ V₂ : Type*} {e : Sym2 (V₁ ⊕ V₂)}
    (he : e ∈ (completeBipartiteGraph V₁ V₂).edgeSet) : (edgeToPair e).isSome := by
  induction e using Sym2.ind with
  | _ x y =>
    cases x <;> cases y <;>
      first | rfl | exact absurd he (by simp [completeBipartiteGraph_adj])

/-- Canonical graph isomorphism between `lineDualGraph V₁ V₂` and Mathlib's line graph
`(completeBipartiteGraph V₁ V₂).lineGraph`. -/
def lineDualGraph_iso_lineGraph (V₁ V₂ : Type*) :
    lineDualGraph V₁ V₂ ≃g (completeBipartiteGraph V₁ V₂).lineGraph where
  toFun p := ⟨s(.inl p.1, .inr p.2), Or.inl ⟨rfl, rfl⟩⟩
  invFun e := (edgeToPair e.1).get (edgeToPair_isSome e.2)
  left_inv p := by simp [edgeToPair_mk]
  right_inv e := by
    rcases e with ⟨e', he⟩
    induction e' using Sym2.ind with
    | _ x y =>
      rcases x with a | b <;> rcases y with a' | b'
      · simp [completeBipartiteGraph_adj] at he
      · simp [edgeToPair_mk]
      · apply Subtype.ext; dsimp only
        have hget :
            (edgeToPair s(Sum.inr b, Sum.inl a')).get (edgeToPair_isSome he) = (a', b) := by
          simp [edgeToPair_mk_symm]
        rw [hget, Sym2.eq_swap]
      · simp [completeBipartiteGraph_adj] at he
  map_rel_iff' := by
    intro p q
    simp only [SimpleGraph.lineGraph_adj_iff_exists, lineDualGraph_adj, ne_eq]
    have heq : s(Sum.inl p.1, Sum.inr p.2) = s(Sum.inl q.1, Sum.inr q.2) ↔ p = q := by
      rw [Sym2.eq_iff]
      exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2))
        (fun h ↦ absurd h.1 (by simp)), fun h ↦ Or.inl (h ▸ ⟨rfl, rfl⟩)⟩
    have hex : (∃ v : V₁ ⊕ V₂,
        v ∈ s(Sum.inl p.1, Sum.inr p.2) ∧ v ∈ s(Sum.inl q.1, Sum.inr q.2)) ↔
        (p.1 = q.1 ∨ p.2 = q.2) := by
      constructor
      · rintro ⟨v, hv1, hv2⟩; cases v
        · simp only [Sym2.mem_iff, Sum.inl.injEq, reduceCtorEq, or_false] at hv1 hv2
          exact Or.inl (hv1.symm.trans hv2)
        · simp only [Sym2.mem_iff, reduceCtorEq, Sum.inr.injEq, false_or] at hv1 hv2
          exact Or.inr (hv1.symm.trans hv2)
      · rintro (h1 | h2)
        · exact ⟨.inl p.1, by simp, by simp [h1]⟩
        · exact ⟨.inr p.2, by simp, by simp [h2]⟩
    exact and_congr (not_congr (Subtype.mk_eq_mk.trans heq)) hex

@[simp]
theorem lineDualGraph_iso_lineGraph_apply {V₁ V₂ : Type*} (p : V₁ × V₂) :
    ((lineDualGraph_iso_lineGraph V₁ V₂ p : (completeBipartiteGraph V₁ V₂).edgeSet) :
        Sym2 (V₁ ⊕ V₂)) = s(.inl p.1, .inr p.2) := by
  unfold lineDualGraph_iso_lineGraph; rfl

/-- Characterization of independent sets of `lineDualGraph V₁ V₂` as edge sets without shared
endpoints. -/
theorem isIndepSet_lineDualGraph_iff {V₁ V₂ : Type*} (S : Set (V₁ × V₂)) :
    (lineDualGraph V₁ V₂).IsIndepSet S ↔
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
  simp only [SimpleGraph.isIndepSet_iff, Set.Pairwise, lineDualGraph_adj, not_and, not_or]
  exact forall₂_congr fun p _ ↦ forall₂_congr fun q _ ↦
    ⟨fun h hne ↦ h hne hne, fun h hne _ ↦ h hne⟩

/-- Bipartite subgraph of `completeBipartiteGraph V₁ V₂` spanned by an edge subset
`S : Set (V₁ × V₂)`. -/
def matchingSubgraph {V₁ V₂ : Type*} (S : Set (V₁ × V₂)) :
    (completeBipartiteGraph V₁ V₂).Subgraph where
  verts := {v | (∃ a, v = .inl a ∧ ∃ b, (a, b) ∈ S) ∨
    (∃ b, v = .inr b ∧ ∃ a, (a, b) ∈ S)}
  Adj v w := (∃ a b, v = .inl a ∧ w = .inr b ∧ (a, b) ∈ S) ∨
    (∃ a b, v = .inr b ∧ w = .inl a ∧ (a, b) ∈ S)
  adj_sub := by
    rintro v w (⟨a, b, rfl, rfl, _⟩ | ⟨a, b, rfl, rfl, _⟩) <;> simp [completeBipartiteGraph_adj]
  edge_vert := by
    rintro v w (⟨a, b, rfl, rfl, hab⟩ | ⟨a, b, rfl, rfl, hab⟩)
    exacts [Or.inl ⟨a, rfl, b, hab⟩, Or.inr ⟨b, rfl, a, hab⟩]
  symm := ⟨by
    rintro v w (⟨a, b, rfl, rfl, hab⟩ | ⟨a, b, rfl, rfl, hab⟩)
    exacts [Or.inr ⟨a, b, rfl, rfl, hab⟩, Or.inl ⟨a, b, rfl, rfl, hab⟩]⟩

@[simp]
theorem matchingSubgraph_adj {V₁ V₂ : Type*} (S : Set (V₁ × V₂)) (a : V₁) (b : V₂) :
    (matchingSubgraph S).Adj (.inl a) (.inr b) ↔ (a, b) ∈ S := by
  unfold matchingSubgraph; dsimp only
  constructor
  · rintro (⟨a', b', h1, h2, hab⟩ | ⟨_, _, h1, _⟩)
    · rcases Sum.inl.inj h1 with rfl; rcases Sum.inr.inj h2 with rfl; exact hab
    · exact absurd h1 (by simp)
  · exact fun hab ↦ Or.inl ⟨a, b, rfl, rfl, hab⟩

theorem matchingSubgraph_isMatching_iff {V₁ V₂ : Type*} (S : Set (V₁ × V₂)) :
    (matchingSubgraph S).IsMatching ↔ (lineDualGraph V₁ V₂).IsIndepSet S := by
  rw [isIndepSet_lineDualGraph_iff]
  constructor
  · intro hM p hp q hq hpq
    refine ⟨fun h1 ↦ hpq (Prod.ext h1 (Sum.inr.inj (hM.eq_of_adj_left
      ((matchingSubgraph_adj S p.1 p.2).mpr hp)
      ((matchingSubgraph_adj S p.1 q.2).mpr (by simpa [h1] using hq))))),
      fun h2 ↦ hpq (Prod.ext (Sum.inl.inj (hM.eq_of_adj_right
      ((matchingSubgraph_adj S p.1 p.2).mpr hp)
      ((matchingSubgraph_adj S q.1 p.2).mpr (by simpa [h2] using hq)))) h2)⟩
  · intro hS v hv
    rcases hv with ⟨a, rfl, b, hab⟩ | ⟨b, rfl, a, hab⟩
    · refine ⟨.inr b, (matchingSubgraph_adj S a b).mpr hab, fun w hw ↦ ?_⟩
      rcases hw with ⟨a', b', h1, rfl, hab'⟩ | ⟨_, _, h1, _⟩
      · rcases Sum.inl.inj h1 with rfl
        rw [by_contra fun hne : b' ≠ b ↦
          (hS (a, b') hab' (a, b) hab (fun h ↦ hne (Prod.ext_iff.mp h).2)).1 rfl]
      · exact absurd h1 (by simp)
    · refine ⟨.inl a, ((matchingSubgraph_adj S a b).mpr hab).symm, fun w hw ↦ ?_⟩
      rcases hw with ⟨_, _, h1, _⟩ | ⟨a', b', h1, rfl, hab'⟩
      · exact absurd h1 (by simp)
      · rcases Sum.inr.inj h1 with rfl
        rw [by_contra fun hne : a' ≠ a ↦
          (hS (a', b) hab' (a, b) hab (fun h ↦ hne (Prod.ext_iff.mp h).1)).2 rfl]

/-- Bridge to Mathlib's `SimpleGraph.Subgraph.IsMatching`: `S : Set (V₁ × V₂)` is an
independent set of `lineDualGraph V₁ V₂` iff it is the edge set of a matching of
`completeBipartiteGraph V₁ V₂`. -/
theorem isIndepSet_lineDualGraph_iff_exists_isMatching {V₁ V₂ : Type*} (S : Set (V₁ × V₂)) :
    (lineDualGraph V₁ V₂).IsIndepSet S ↔
      ∃ M : (completeBipartiteGraph V₁ V₂).Subgraph,
        M.IsMatching ∧ S = {p : V₁ × V₂ | M.Adj (.inl p.1) (.inr p.2)} := by
  constructor
  · intro hS
    exact ⟨matchingSubgraph S, (matchingSubgraph_isMatching_iff S).mpr hS,
      by ext ⟨a, b⟩; exact (matchingSubgraph_adj S a b).symm⟩
  · rintro ⟨M, hM, rfl⟩
    rw [isIndepSet_lineDualGraph_iff]
    intro p hp q hq hpq
    exact ⟨fun h1 ↦ hpq (Prod.ext h1 (Sum.inr.inj (hM.eq_of_adj_left hp (by simpa [h1] using hq)))),
      fun h2 ↦ hpq (Prod.ext (Sum.inl.inj (hM.eq_of_adj_right hp (by simpa [h2] using hq))) h2)⟩

/-- Optimal value of the bipartite assignment problem (AP) on weight matrix `X`. -/
noncomputable def assignmentValue {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (X : Matrix V₁ V₂ ℝ) : ℝ := by
  classical
  exact Finset.univ.sup' ⟨∅, Finset.mem_univ _⟩ fun S : Finset (V₁ × V₂) ↦
    if (lineDualGraph V₁ V₂).IsIndepSet (S : Set (V₁ × V₂)) then ∑ p ∈ S, X p.1 p.2 else 0

theorem assignmentValue_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] (X : Matrix V₁ V₂ ℝ) :
    assignmentValue X =
      by
        classical
        exact Finset.univ.sup' ⟨∅, Finset.mem_univ _⟩ fun S : Finset (V₁ × V₂) ↦
          if (lineDualGraph V₁ V₂).IsIndepSet (S : Set (V₁ × V₂)) then ∑ p ∈ S, X p.1 p.2
          else 0 := by
  unfold assignmentValue; rfl

/-- AP is an instance of MWIS on `lineDualGraph V₁ V₂`. -/
theorem assignmentValue_eq_mwisValue {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (X : Matrix V₁ V₂ ℝ) :
    assignmentValue X = mwisValue (lineDualGraph V₁ V₂) (fun p : V₁ × V₂ ↦ X p.1 p.2) := by
  classical
  rw [assignmentValue_def, mwisValue_def]
  exact Finset.sup'_congr ⟨∅, Finset.mem_univ _⟩ rfl fun _ _ ↦ by split_ifs <;> rfl

theorem le_assignmentValue_of_isMatching {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (X : Matrix V₁ V₂ ℝ) {M : (completeBipartiteGraph V₁ V₂).Subgraph} (hM : M.IsMatching) :
    setWeight (fun p : V₁ × V₂ ↦ X p.1 p.2) {p : V₁ × V₂ | M.Adj (.inl p.1) (.inr p.2)} ≤
      assignmentValue X := by
  classical
  let S : Finset (V₁ × V₂) :=
    Finset.univ.filter (fun p : V₁ × V₂ ↦ M.Adj (.inl p.1) (.inr p.2))
  have hS : (lineDualGraph V₁ V₂).IsIndepSet (S : Set (V₁ × V₂)) :=
    (isIndepSet_lineDualGraph_iff_exists_isMatching (S : Set (V₁ × V₂))).mpr
      ⟨M, hM, by ext p; simp [S]⟩
  have hle := le_mwisValue_of_isIndepSet (G := lineDualGraph V₁ V₂)
    (w := fun p : V₁ × V₂ ↦ X p.1 p.2) hS
  rw [← assignmentValue_eq_mwisValue] at hle
  rw [setWeight_def]
  exact le_trans (le_of_eq (Finset.sum_congr (by ext p; simp [S]) fun _ _ ↦ rfl)) hle

theorem exists_isMatching_eq_assignmentValue {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (X : Matrix V₁ V₂ ℝ) :
    ∃ M : (completeBipartiteGraph V₁ V₂).Subgraph, M.IsMatching ∧
      assignmentValue X =
        setWeight (fun p : V₁ × V₂ ↦ X p.1 p.2) {p : V₁ × V₂ | M.Adj (.inl p.1) (.inr p.2)} := by
  classical
  obtain ⟨S, hS, hval⟩ := exists_isIndepSet_eq_mwisValue (lineDualGraph V₁ V₂)
    (fun p : V₁ × V₂ ↦ X p.1 p.2)
  obtain ⟨M, hM, hSet⟩ := (isIndepSet_lineDualGraph_iff_exists_isMatching (S : Set (V₁ × V₂))).mp hS
  refine ⟨M, hM, ?_⟩
  rw [assignmentValue_eq_mwisValue, hval, setWeight_def]
  exact Finset.sum_congr (by ext p; simpa [Set.mem_ofPred_eq] using congrArg (p ∈ ·) hSet)
    fun _ _ ↦ rfl

private lemma isIndepSet_lineDualGraph_perm {ι : Type*} (σ : Equiv.Perm ι) :
    (lineDualGraph ι ι).IsIndepSet {p : ι × ι | p.2 = σ p.1} := by
  rw [isIndepSet_lineDualGraph_iff]
  intro p hp q hq hpq
  simp only [Set.mem_ofPred_eq] at hp hq
  exact ⟨fun h1 ↦ hpq (Prod.ext h1 (by rw [hp, hq, h1])),
    fun h2 ↦ hpq (Prod.ext (σ.injective (by rw [← hp, ← hq, h2])) h2)⟩

private lemma exists_perm_of_isIndepSet_lineDualGraph {ι : Type*} [Finite ι]
    {S : Finset (ι × ι)} (hS : (lineDualGraph ι ι).IsIndepSet (S : Set (ι × ι))) :
    ∃ σ : Equiv.Perm ι, ∀ p ∈ S, p.2 = σ p.1 := by
  let _ := Fintype.ofFinite ι
  classical
  have hS' := (isIndepSet_lineDualGraph_iff (S : Set (ι × ι))).mp hS
  let A : Finset ι := S.image Prod.fst
  let B : Finset ι := S.image Prod.snd
  have hA : A.card = S.card := Finset.card_image_of_injOn fun p hp q hq hpq ↦
    by_contra fun hne ↦ (hS' p hp q hq hne).1 hpq
  have hB : B.card = S.card := Finset.card_image_of_injOn fun p hp q hq hpq ↦
    by_contra fun hne ↦ (hS' p hp q hq hne).2 hpq
  let e : ↥(Aᶜ : Finset ι) ≃ ↥(Bᶜ : Finset ι) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe, Finset.card_compl, hA, hB])
  let g : ι → ι := fun i ↦ if hi : i ∈ A then (Classical.choose (Finset.mem_image.mp hi)).2
    else (e ⟨i, Finset.mem_compl.mpr hi⟩).1
  have hgB {i : ι} (hi : i ∈ A) : g i ∈ B := by
    dsimp only [g]; split_ifs
    exact Finset.mem_image.mpr ⟨_, (Classical.choose_spec (Finset.mem_image.mp hi)).1, rfl⟩
  have hgNB {i : ι} (hi : i ∉ A) : g i ∉ B := by
    dsimp only [g]; split_ifs
    exact Finset.mem_compl.mp (e ⟨i, Finset.mem_compl.mpr hi⟩).2
  have hg_inj : Function.Injective g := fun i₁ i₂ heq ↦ by
    by_cases h1 : i₁ ∈ A <;> by_cases h2 : i₂ ∈ A
    · have hp1 := Classical.choose_spec (Finset.mem_image.mp h1)
      have hp2 := Classical.choose_spec (Finset.mem_image.mp h2)
      have heq' : (Classical.choose (Finset.mem_image.mp h1)).2 =
          (Classical.choose (Finset.mem_image.mp h2)).2 := by
        simpa only [g, h1, h2, ↓reduceDIte] using heq
      by_contra hne
      exact (hS' _ hp1.1 _ hp2.1 (fun h ↦ hne (by rw [← hp1.2, ← hp2.2, h]))).2 heq'
    · exact absurd (heq ▸ hgB h1) (hgNB h2)
    · exact absurd (heq.symm ▸ hgB h2) (hgNB h1)
    · have heq' : (e ⟨i₁, Finset.mem_compl.mpr h1⟩).1 =
          (e ⟨i₂, Finset.mem_compl.mpr h2⟩).1 := by
        simpa only [g, h1, h2, ↓reduceDIte] using heq
      exact congrArg Subtype.val (e.injective (Subtype.ext heq'))
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj), fun p hp ↦ ?_⟩
  have hpA : p.1 ∈ A := Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hpc := Classical.choose_spec (Finset.mem_image.mp hpA)
  change p.2 = g p.1
  rw [show g p.1 = (Classical.choose (Finset.mem_image.mp hpA)).2 from by
    simp only [g, hpA, ↓reduceDIte]]
  by_contra hne
  exact (hS' p hp _ hpc.1 (fun h ↦ hne (Prod.ext_iff.mp h).2)).1 hpc.2.symm

/-- Maximal independent sets of `lineDualGraph ι ι` are graphs of permutations. -/
theorem maximal_isIndepSet_lineDualGraph_iff_perm {ι : Type*} [Finite ι] (S : Set (ι × ι)) :
    Maximal (lineDualGraph ι ι).IsIndepSet S ↔
      ∃ σ : Equiv.Perm ι, S = {p : ι × ι | p.2 = σ p.1} := by
  let _ := Fintype.ofFinite ι
  classical
  constructor
  · rintro ⟨hS, hmax⟩
    let Sfin : Finset (ι × ι) := (Set.toFinite S).toFinset
    obtain ⟨σ, hσ⟩ := exists_perm_of_isIndepSet_lineDualGraph (S := Sfin) (by simpa [Sfin] using hS)
    exact ⟨σ, Set.Subset.antisymm (fun p hp ↦ hσ p (by simpa [Sfin] using hp))
      (hmax (isIndepSet_lineDualGraph_perm σ) fun p hp ↦ hσ p (by simpa [Sfin] using hp))⟩
  · rintro ⟨σ, rfl⟩
    refine ⟨isIndepSet_lineDualGraph_perm σ, fun T hT hsub p hpT ↦ ?_⟩
    have hT' := (isIndepSet_lineDualGraph_iff T).mp hT
    by_contra hpS
    exact (hT' p hpT (p.1, σ p.1) (hsub rfl)
      (fun h ↦ hpS (by simpa [Set.mem_ofPred_eq] using (Prod.ext_iff.mp h).2))).1 rfl

/-- The indicator vector of `{(i, j) | j = σ i}` viewed as a matrix equals `σ.permMatrix ℝ`. -/
theorem of_indVec_perm_eq_permMatrix {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) :
    Matrix.of (fun i j ↦ indVec {p : ι × ι | p.2 = σ p.1} (i, j)) = σ.permMatrix ℝ := by
  ext i j
  simp only [Matrix.of_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  by_cases h : j = σ i
  · simp [h]
  · simp [h, ne_comm, indVec_apply_notMem]

private lemma isIndepSet_binaryMatrix {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hnn : ∀ i j, 0 ≤ M i j) (hrow : ∀ i, ∑ j, M i j ≤ 1) (hcol : ∀ j, ∑ i, M i j ≤ 1) :
    (lineDualGraph ι ι).IsIndepSet {p : ι × ι | M p.1 p.2 = 1} := by
  rw [isIndepSet_lineDualGraph_iff]
  rintro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 hpq
  simp only [Set.mem_ofPred_eq] at h1 h2
  dsimp only at h1 h2 ⊢
  refine ⟨fun hi ↦ ?_, fun hj ↦ ?_⟩
  · have hne : j₁ ≠ j₂ := fun h ↦ hpq (Prod.ext hi h)
    have hle := Finset.add_le_sum (fun j _ ↦ hnn i₁ j) (Finset.mem_univ j₁) (Finset.mem_univ j₂) hne
    rw [← hi] at h2; linarith [hrow i₁]
  · have hne : i₁ ≠ i₂ := fun h ↦ hpq (Prod.ext h hj)
    have hle := Finset.add_le_sum (fun i _ ↦ hnn i j₁) (Finset.mem_univ i₁) (Finset.mem_univ i₂) hne
    rw [← hj] at h2; linarith [hcol j₁]

/-- Indicator matrices of bipartite matchings are precisely the binary matrices whose row and
column sums are all `≤ 1`. -/
theorem isBinaryMatrix_matching_iff {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : ∀ i j, M i j = 0 ∨ M i j = 1) :
    (∃ N : (completeBipartiteGraph ι ι).Subgraph, N.IsMatching ∧
        ∀ i j, M i j = 1 ↔ N.Adj (.inl i) (.inr j)) ↔
      (∀ i, ∑ j, M i j ≤ 1) ∧ (∀ j, ∑ i, M i j ≤ 1) := by
  classical
  constructor
  · rintro ⟨N, hN, hM_eq⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · by_cases hex : ∃ j₀, N.Adj (.inl i) (.inr j₀)
      · obtain ⟨j₀, hj₀⟩ := hex
        rw [Finset.sum_eq_single j₀
          (fun j _ hj ↦ (hM i j).resolve_right fun h1 ↦
            hj (Sum.inr.inj (hN.eq_of_adj_left ((hM_eq i j).mp h1) hj₀)))
          (fun h ↦ absurd (Finset.mem_univ j₀) h)]
        linarith [(hM_eq i j₀).mpr hj₀]
      · push Not at hex
        have h0 : ∑ j, M i j = 0 := Finset.sum_eq_zero fun j _ ↦
          (hM i j).resolve_right fun h1 ↦ hex j ((hM_eq i j).mp h1)
        linarith
    · by_cases hex : ∃ i₀, N.Adj (.inl i₀) (.inr j)
      · obtain ⟨i₀, hi₀⟩ := hex
        rw [Finset.sum_eq_single i₀
          (fun i _ hi ↦ (hM i j).resolve_right fun h1 ↦
            hi (Sum.inl.inj (hN.eq_of_adj_right ((hM_eq i j).mp h1) hi₀)))
          (fun h ↦ absurd (Finset.mem_univ i₀) h)]
        linarith [(hM_eq i₀ j).mpr hi₀]
      · push Not at hex
        have h0 : ∑ i, M i j = 0 := Finset.sum_eq_zero fun i _ ↦
          (hM i j).resolve_right fun h1 ↦ hex i ((hM_eq i j).mp h1)
        linarith
  · rintro ⟨hrow, hcol⟩
    have hnn : ∀ i j, 0 ≤ M i j := fun i j ↦ by rcases hM i j with h0 | h1 <;> linarith
    obtain ⟨N, hN, hSet⟩ := (isIndepSet_lineDualGraph_iff_exists_isMatching
      {p : ι × ι | M p.1 p.2 = 1}).mp (isIndepSet_binaryMatrix hnn hrow hcol)
    exact ⟨N, hN, fun i j ↦ by simpa using congrArg ((i, j) ∈ ·) hSet⟩

/-- Perfect matching binary matrices coincide with permutation matrices. -/
theorem isPerfectMatching_iff_permMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : ∀ i j, M i j = 0 ∨ M i j = 1) :
    M ∈ doublyStochastic ℝ ι ↔ ∃ σ : Equiv.Perm ι, M = σ.permMatrix ℝ := by
  classical
  constructor
  · intro hds
    have hrow := sum_row_of_mem_doublyStochastic hds
    have hcol := sum_col_of_mem_doublyStochastic hds
    let S : Finset (ι × ι) := Finset.univ.filter fun p : ι × ι ↦ M p.1 p.2 = 1
    have hS : (lineDualGraph ι ι).IsIndepSet (S : Set (ι × ι)) := by
      have hi := isIndepSet_binaryMatrix (fun i j ↦ nonneg_of_mem_doublyStochastic hds)
        (fun i ↦ (hrow i).le) (fun j ↦ (hcol j).le)
      simpa [S, show (S : Set (ι × ι)) = {p : ι × ι | M p.1 p.2 = 1} from by ext p; simp [S]]
        using hi
    obtain ⟨σ, hσ⟩ := exists_perm_of_isIndepSet_lineDualGraph hS
    have hM_perm : ∀ i j, M i j = 1 → j = σ i := fun i j hij ↦
      hσ (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)
    have hM_diag : ∀ i, M i (σ i) = 1 := fun i ↦ by
      by_contra hne
      have h0 : M i (σ i) = 0 := (hM i (σ i)).resolve_right hne
      have hall : ∀ j, M i j = 0 := fun j ↦
        if hj : j = σ i then hj ▸ h0 else (hM i j).resolve_right fun h1 ↦ hj (hM_perm i j h1)
      have hsum := hrow i
      rw [Finset.sum_eq_zero fun j _ ↦ hall j] at hsum; norm_num at hsum
    refine ⟨σ, ?_⟩
    ext i j
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq]
    by_cases hj : σ i = j
    · subst hj; simp [hM_diag i]
    · simp only [hj, ↓reduceIte]
      exact (hM i j).resolve_right fun h1 ↦ hj (hM_perm i j h1).symm
  · rintro ⟨σ, rfl⟩; exact permMatrix_mem_doublyStochastic

/-- A subgraph of `completeBipartiteGraph ι ι` is a perfect matching iff it is induced by a
permutation `σ : Equiv.Perm ι`. -/
theorem isPerfectMatching_subgraph_iff_perm {ι : Type*}
    (N : (completeBipartiteGraph ι ι).Subgraph) :
    N.IsPerfectMatching ↔
      ∃ σ : Equiv.Perm ι, ∀ i j, N.Adj (.inl i) (.inr j) ↔ j = σ i := by
  classical
  constructor
  · intro hN
    rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hN
    have hex : ∀ i, ∃! j, N.Adj (.inl i) (.inr j) := fun i ↦ by
      obtain ⟨w, hw, huniq⟩ := hN (.inl i)
      cases w with
      | inl _ => exact absurd (N.adj_sub hw) (by simp [completeBipartiteGraph_adj])
      | inr j => exact ⟨j, hw, fun j' hj' ↦ Sum.inr.inj (huniq (.inr j') hj')⟩
    let f : ι → ι := fun i ↦ Classical.choose (hex i).exists
    have hf (i : ι) : N.Adj (.inl i) (.inr (f i)) := Classical.choose_spec (hex i).exists
    have hinj : Function.Injective f := fun i₁ i₂ heq ↦ by
      obtain ⟨w, _, huniq⟩ := hN (.inr (f i₁))
      exact Sum.inl.inj ((huniq (.inl i₁) (hf i₁).symm).trans
        (huniq (.inl i₂) (by simpa [heq] using (hf i₂).symm)).symm)
    have hsurj : Function.Surjective f := fun j ↦ by
      obtain ⟨w, hw, _⟩ := hN (.inr j)
      cases w with
      | inl i => exact ⟨i, (hex i).unique (hf i) hw.symm⟩
      | inr _ => exact absurd (N.adj_sub hw) (by simp [completeBipartiteGraph_adj])
    refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun i j ↦ ?_⟩
    exact ⟨fun hij ↦ (hex i).unique hij (hf i), fun h ↦ h ▸ hf i⟩
  · rintro ⟨σ, hσ⟩
    rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
    rintro (i | j)
    · refine ⟨.inr (σ i), (hσ i (σ i)).mpr rfl, fun w hw ↦ ?_⟩
      rcases w with _ | j
      · exact absurd (N.adj_sub hw) (by simp [completeBipartiteGraph_adj])
      · rw [(hσ i j).mp hw]
    · refine ⟨.inl (σ⁻¹ j), ((hσ (σ⁻¹ j) j).mpr (σ.apply_symm_apply j).symm).symm, fun w hw ↦ ?_⟩
      rcases w with i | _
      · rw [(hσ i j).mp hw.symm]; exact congrArg Sum.inl (σ.symm_apply_apply i).symm
      · exact absurd (N.adj_sub hw) (by simp [completeBipartiteGraph_adj])

/-- For nonnegative square `X`, the assignment value is the maximum trace `∑ i, X i (σ i)`
over all permutations `σ : Equiv.Perm ι`. -/
theorem assignmentValue_eq_sup_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℝ} (hX : ∀ i j, 0 ≤ X i j) :
    assignmentValue X =
      Finset.univ.sup' Finset.univ_nonempty fun σ : Equiv.Perm ι ↦ ∑ i, X i (σ i) := by
  classical
  apply le_antisymm
  · obtain ⟨S, hS, hval⟩ := exists_isIndepSet_eq_mwisValue (lineDualGraph ι ι)
      (fun p : ι × ι ↦ X p.1 p.2)
    rw [assignmentValue_eq_mwisValue, hval]
    obtain ⟨σ, hσ⟩ := exists_perm_of_isIndepSet_lineDualGraph hS
    have hS' := (isIndepSet_lineDualGraph_iff (S : Set (ι × ι))).mp hS
    have hsum_eq : ∑ p ∈ S, X p.1 p.2 = ∑ i ∈ S.image Prod.fst, X i (σ i) :=
      Finset.sum_bij (fun p _ ↦ p.1) (fun p hp ↦ Finset.mem_image.mpr ⟨p, hp, rfl⟩)
        (fun p hp q hq hpq ↦ by_contra fun hne ↦ (hS' p hp q hq hne).1 hpq)
        (fun i hi ↦ let ⟨p, hp, hpe⟩ := Finset.mem_image.mp hi; ⟨p, hp, hpe⟩)
        (fun p hp ↦ by simp [hσ p hp])
    have hle_full : ∑ i ∈ S.image Prod.fst, X i (σ i) ≤ ∑ i, X i (σ i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ hX i (σ i)
    exact (hsum_eq ▸ hle_full).trans (Finset.le_sup' (fun τ : Equiv.Perm ι ↦ ∑ i, X i (τ i))
      (Finset.mem_univ σ))
  · refine Finset.sup'_le _ _ fun σ _ ↦ ?_
    let S : Finset (ι × ι) := Finset.univ.image fun i ↦ (i, σ i)
    have hS : (lineDualGraph ι ι).IsIndepSet (S : Set (ι × ι)) := by
      rw [isIndepSet_lineDualGraph_iff]
      rintro p h1 q h2 hpq
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, S] at h1 h2
      obtain ⟨a₁, rfl⟩ := h1; obtain ⟨a₂, rfl⟩ := h2
      have hne : a₁ ≠ a₂ := fun h ↦ hpq (by simp [h])
      exact ⟨hne, σ.injective.ne hne⟩
    have hsum : ∑ p ∈ S, X p.1 p.2 = ∑ i, X i (σ i) :=
      Finset.sum_image (f := fun p : ι × ι ↦ X p.1 p.2) fun a _ b _ hab ↦ (Prod.ext_iff.mp hab).1
    have hle := le_mwisValue_of_isIndepSet (G := lineDualGraph ι ι)
      (w := fun p : ι × ι ↦ X p.1 p.2) hS
    rwa [← assignmentValue_eq_mwisValue, hsum] at hle

/-- Zero-padding of an `n × m` matrix (`m ≤ n`) to an `n × n` square matrix by appending
`n - m` zero columns. -/
def zeroPadCols {n m : ℕ} (_hm : m ≤ n) (X : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if h : j.val < m then X i ⟨j.val, h⟩ else 0

@[simp]
theorem zeroPadCols_apply {n m : ℕ} (hm : m ≤ n) (X : Matrix (Fin n) (Fin m) ℝ)
    (i j : Fin n) :
    zeroPadCols hm X i j = if h : j.val < m then X i ⟨j.val, h⟩ else 0 := by
  unfold zeroPadCols; rfl

/-- Zero-padding `m ≤ n` preserves the optimal assignment value. -/
theorem assignmentValue_zeroPadCols {n m : ℕ} (hm : m ≤ n) (X : Matrix (Fin n) (Fin m) ℝ) :
    assignmentValue (zeroPadCols hm X) = assignmentValue X := by
  classical
  apply le_antisymm
  · obtain ⟨T, hT, hval⟩ := exists_isIndepSet_eq_mwisValue (lineDualGraph (Fin n) (Fin n))
      (fun p : Fin n × Fin n ↦ zeroPadCols hm X p.1 p.2)
    rw [assignmentValue_eq_mwisValue, hval]
    let T' : Finset (Fin n × Fin n) := T.filter fun p ↦ p.2.val < m
    let f : ↥T' → Fin n × Fin m := fun p ↦ (p.1.1, ⟨p.1.2.val, (Finset.mem_filter.mp p.2).2⟩)
    let S : Finset (Fin n × Fin m) := T'.attach.image f
    have hT' := (isIndepSet_lineDualGraph_iff (T : Set (Fin n × Fin n))).mp hT
    have hS : (lineDualGraph (Fin n) (Fin m)).IsIndepSet (S : Set (Fin n × Fin m)) := by
      rw [isIndepSet_lineDualGraph_iff]
      intro p hp q hq hpq
      simp only [Finset.coe_image, Finset.coe_attach, Set.image_univ, Set.mem_range,
        Subtype.exists, S] at hp hq
      obtain ⟨p', hp', rfl⟩ := hp; obtain ⟨q', hq', rfl⟩ := hq
      have h' := hT' p' (Finset.mem_filter.mp hp').1 q' (Finset.mem_filter.mp hq').1
        (fun h ↦ hpq (by subst h; rfl))
      exact ⟨h'.1, fun h ↦ h'.2 (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))⟩
    have hsum1 : ∑ p ∈ T, zeroPadCols hm X p.1 p.2 = ∑ p ∈ T', zeroPadCols hm X p.1 p.2 := by
      have hzero : ∑ p ∈ T.filter (fun p ↦ ¬ p.2.val < m), zeroPadCols hm X p.1 p.2 = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by simp [(Finset.mem_filter.mp hp).2]
      rw [← Finset.sum_filter_add_sum_filter_not T (fun p ↦ p.2.val < m), hzero, add_zero]
    have hsum2 : ∑ p ∈ T', zeroPadCols hm X p.1 p.2 = ∑ q ∈ S, X q.1 q.2 := by
      rw [← Finset.sum_attach T' (fun p ↦ zeroPadCols hm X p.1 p.2), Finset.sum_image
        (f := fun q : Fin n × Fin m ↦ X q.1 q.2) (g := f) fun _ _ _ _ heq ↦
          Subtype.ext <| Prod.ext (congrArg (Prod.fst : Fin n × Fin m → Fin n) heq)
            (Fin.ext (congrArg (fun x : Fin n × Fin m ↦ x.2.val) heq))]
      exact Finset.sum_congr rfl fun p _ ↦ by simp [f, (Finset.mem_filter.mp p.2).2]
    rw [hsum1, hsum2, assignmentValue_eq_mwisValue]
    exact le_mwisValue_of_isIndepSet (G := lineDualGraph (Fin n) (Fin m)) hS
  · obtain ⟨S, hS, hval⟩ := exists_isIndepSet_eq_mwisValue (lineDualGraph (Fin n) (Fin m))
      (fun p : Fin n × Fin m ↦ X p.1 p.2)
    rw [assignmentValue_eq_mwisValue, hval]
    let g : Fin n × Fin m → Fin n × Fin n := fun p ↦ (p.1, Fin.castLE hm p.2)
    let T : Finset (Fin n × Fin n) := S.image g
    have hS' := (isIndepSet_lineDualGraph_iff (S : Set (Fin n × Fin m))).mp hS
    have hT : (lineDualGraph (Fin n) (Fin n)).IsIndepSet (T : Set (Fin n × Fin n)) := by
      rw [isIndepSet_lineDualGraph_iff]
      rintro p hp q hq hpq
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, T] at hp hq
      obtain ⟨p', hp'S, rfl⟩ := hp; obtain ⟨q', hq'S, rfl⟩ := hq
      have h' := hS' p' hp'S q' hq'S (fun h ↦ hpq (by rw [h]))
      exact ⟨h'.1, fun h ↦ h'.2 (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))⟩
    have hsum : ∑ p ∈ S, X p.1 p.2 = ∑ q ∈ T, zeroPadCols hm X q.1 q.2 := by
      rw [Finset.sum_image (f := fun q : Fin n × Fin n ↦ zeroPadCols hm X q.1 q.2) (g := g)
        fun _ _ _ _ h ↦ Prod.ext (congrArg (Prod.fst : Fin n × Fin n → Fin n) h)
          (Fin.ext (congrArg (fun x : Fin n × Fin n ↦ x.2.val) h))]
      exact Finset.sum_congr rfl fun p _ ↦ by simp [g, p.2.isLt]
    rw [hsum, assignmentValue_eq_mwisValue]
    exact le_mwisValue_of_isIndepSet (G := lineDualGraph (Fin n) (Fin n)) hT

/-- Birkhoff–von Neumann theorem: the Birkhoff polytope `doublyStochastic ℝ ι` is the
convex hull of the permutation matrices. -/
theorem birkhoff_von_neumann_eq_convexHull {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (doublyStochastic ℝ ι : Set (Matrix ι ι ℝ)) =
      convexHull ℝ {σ.permMatrix ℝ | σ : Equiv.Perm ι} :=
  doublyStochastic_eq_convexHull_permMatrix

/-- Every doubly stochastic matrix is a convex combination of permutation matrices. -/
theorem exists_eq_sum_perm_doublyStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M ∈ doublyStochastic ℝ ι) :
    ∃ w : Equiv.Perm ι → ℝ,
      (∀ σ, 0 ≤ w σ) ∧ ∑ σ, w σ = 1 ∧ ∑ σ, w σ • σ.permMatrix ℝ = M :=
  exists_eq_sum_perm_of_mem_doublyStochastic hM

/-- The extreme points of the Birkhoff polytope are the permutation matrices. -/
theorem extremePoints_doublyStochastic_eq_permMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Set.extremePoints ℝ (doublyStochastic ℝ ι : Set (Matrix ι ι ℝ)) =
      {σ.permMatrix ℝ | σ : Equiv.Perm ι} :=
  extremePoints_doublyStochastic

end BipartiteMatchingAndBirkhoff

section CrossNormalizationAndKronecker

/-- All-ones `ι × ι` real matrix `1 1^t`. -/
def allOnesMatrix (ι : Type*) : Matrix ι ι ℝ := Matrix.of fun _ _ ↦ 1

theorem allOnesMatrix_def (ι : Type*) : allOnesMatrix ι = Matrix.of fun _ _ ↦ 1 := by rfl

@[simp]
theorem allOnesMatrix_apply (ι : Type*) (i j : ι) : allOnesMatrix ι i j = 1 := by rfl

/-- Row normalization `ℛ(A) = A ⊘ (A 1 1^t)`. -/
noncomputable def rowNorm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ A i j / ∑ k : ι, A i k

theorem rowNorm_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    rowNorm A = Matrix.of fun i j ↦ A i j / ∑ k : ι, A i k := by rfl

@[simp]
theorem rowNorm_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (i j : ι) :
    rowNorm A i j = A i j / ∑ k : ι, A i k := by rfl

theorem rowNorm_eq_div_mul_allOnes {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (i j : ι) :
    rowNorm A i j = A i j / (A * allOnesMatrix ι) i j := by
  simp [Matrix.mul_apply, rowNorm_apply]

/-- Column normalization `𝒞(A) = A ⊘ (1 1^t A)`. -/
noncomputable def colNorm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ A i j / ∑ k : ι, A k j

theorem colNorm_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    colNorm A = Matrix.of fun i j ↦ A i j / ∑ k : ι, A k j := by rfl

@[simp]
theorem colNorm_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (i j : ι) :
    colNorm A i j = A i j / ∑ k : ι, A k j := by rfl

theorem colNorm_eq_div_allOnes_mul {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (i j : ι) :
    colNorm A i j = A i j / (allOnesMatrix ι * A) i j := by
  simp [Matrix.mul_apply, colNorm_apply]

/-- Cross-neighborhood sum `(A 1 1^t + 1 1^t A - A)_{ij} = ∑_k A_{ik} + ∑_k A_{kj} - A_{ij}`. -/
noncomputable def crossSum {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ (∑ k : ι, A i k) + (∑ k : ι, A k j) - A i j

theorem crossSum_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    crossSum A = Matrix.of fun i j ↦ (∑ k : ι, A i k) + (∑ k : ι, A k j) - A i j := by rfl

@[simp]
theorem crossSum_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (i j : ι) :
    crossSum A i j = (∑ k : ι, A i k) + (∑ k : ι, A k j) - A i j := by rfl

theorem crossSum_eq_mul_allOnes {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    crossSum A = A * allOnesMatrix ι + allOnesMatrix ι * A - A := by
  ext i j; simp [crossSum_apply, Matrix.mul_apply]

/-- Unactivated cross normalization `𝒳(A) = A ⊘ (A 1 1^t + 1 1^t A - A)`. -/
noncomputable def crossNorm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ A i j / crossSum A i j

theorem crossNorm_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    crossNorm A = Matrix.of fun i j ↦ A i j / crossSum A i j := by rfl

@[simp]
theorem crossNorm_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (i j : ι) :
    crossNorm A i j = A i j / crossSum A i j := by rfl

theorem crossNorm_eq_div_mul_allOnes {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (i j : ι) :
    crossNorm A i j = A i j / (A * allOnesMatrix ι + allOnesMatrix ι * A - A) i j := by
  rw [crossNorm_apply, ← crossSum_eq_mul_allOnes]

/-- Activated cross normalization `𝒳_h(A)`. -/
noncomputable def actCrossNorm {ι : Type*} [Fintype ι] (h : ℝ → ℝ) (A : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ h (crossNorm A i j)

theorem actCrossNorm_def {ι : Type*} [Fintype ι] (h : ℝ → ℝ) (A : Matrix ι ι ℝ) :
    actCrossNorm h A = Matrix.of fun i j ↦ h (crossNorm A i j) := by rfl

@[simp]
theorem actCrossNorm_apply {ι : Type*} [Fintype ι] (h : ℝ → ℝ) (A : Matrix ι ι ℝ) (i j : ι) :
    actCrossNorm h A i j = h (crossNorm A i j) := by rfl

/-- `k`-th iterate of iterative cross normalization (`ICN`). -/
noncomputable def crossNormIter {ι : Type*} [Fintype ι] (h : ℝ → ℝ) (k : ℕ)
    (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (actCrossNorm h)^[k] A

theorem crossNormIter_def {ι : Type*} [Fintype ι] (h : ℝ → ℝ) (k : ℕ) (A : Matrix ι ι ℝ) :
    crossNormIter h k A = (actCrossNorm h)^[k] A := by rfl

@[simp]
theorem crossNormIter_zero {ι : Type*} [Fintype ι] (h : ℝ → ℝ) (A : Matrix ι ι ℝ) :
    crossNormIter h 0 A = A := by rfl

@[simp]
theorem crossNormIter_succ {ι : Type*} [Fintype ι] (h : ℝ → ℝ) (k : ℕ) (A : Matrix ι ι ℝ) :
    crossNormIter h (k + 1) A = actCrossNorm h (crossNormIter h k A) :=
  Function.iterate_succ_apply' (actCrossNorm h) k A

/-- Column-stacked vectorization `vec(A)` mapping `(j, i) ↦ A i j`. -/
def matVec {ι : Type*} (A : Matrix ι ι ℝ) : ι × ι → ℝ := fun p ↦ A p.2 p.1

theorem matVec_def {ι : Type*} (A : Matrix ι ι ℝ) : matVec A = fun p ↦ A p.2 p.1 := by rfl

@[simp]
theorem matVec_apply {ι : Type*} (A : Matrix ι ι ℝ) (p : ι × ι) :
    matVec A p = A p.2 p.1 := by rfl

/-- Inverse of column-stacked vectorization `vec(A)`. -/
def unvec {ι : Type*} (v : ι × ι → ℝ) : Matrix ι ι ℝ := Matrix.of fun i j ↦ v (j, i)

theorem unvec_def {ι : Type*} (v : ι × ι → ℝ) :
    unvec v = Matrix.of fun i j ↦ v (j, i) := by rfl

@[simp]
theorem unvec_apply {ι : Type*} (v : ι × ι → ℝ) (i j : ι) : unvec v i j = v (j, i) := by rfl

@[simp]
theorem unvec_matVec {ι : Type*} (A : Matrix ι ι ℝ) : unvec (matVec A) = A := by ext i j; simp

@[simp]
theorem matVec_unvec {ι : Type*} (v : ι × ι → ℝ) : matVec (unvec v) = v := by ext ⟨j, i⟩; simp

private lemma neighborFinset_lineDualGraph_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j i : ι) :
    (lineDualGraph ι ι).neighborFinset (j, i) =
      (Finset.univ.erase i).image (j, ·) ∪ (Finset.univ.erase j).image (·, i) := by
  ext ⟨j', i'⟩
  simp only [SimpleGraph.mem_neighborFinset, lineDualGraph_adj, ne_eq,
    Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨hne, h1 | h2⟩
    · left; exact ⟨i', fun h ↦ hne (Prod.ext h1 h.symm), Prod.ext h1 rfl⟩
    · right; exact ⟨j', fun h ↦ hne (Prod.ext h.symm h2), Prod.ext rfl h2⟩
  · rintro (⟨a, ha, ha_eq⟩ | ⟨b, hb, hb_eq⟩)
    · rcases Prod.mk.inj ha_eq with ⟨rfl, rfl⟩
      exact ⟨fun h ↦ ha (Prod.mk.inj h).2.symm, Or.inl rfl⟩
    · rcases Prod.mk.inj hb_eq with ⟨rfl, rfl⟩
      exact ⟨fun h ↦ hb (Prod.mk.inj h).1.symm, Or.inr rfl⟩

private lemma disjoint_neighborFinset_parts {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j i : ι) :
    Disjoint ((Finset.univ.erase i).image (j, ·)) ((Finset.univ.erase j).image (·, i)) := by
  rw [Finset.disjoint_left]
  rintro p hp1 hp2
  simp only [Finset.mem_image, Finset.mem_erase] at hp1 hp2
  rcases hp1 with ⟨i', ⟨hi', _⟩, rfl⟩; rcases hp2 with ⟨j', ⟨_, _⟩, hj'_eq⟩
  exact hi' (Prod.ext_iff.mp hj'_eq.symm).2

private lemma sum_neighborFinset_matVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (j i : ι) :
    A i j + ∑ q ∈ (lineDualGraph ι ι).neighborFinset (j, i), matVec A q = crossSum A i j := by
  rw [neighborFinset_lineDualGraph_eq, Finset.sum_union (disjoint_neighborFinset_parts j i),
    Finset.sum_image (f := matVec A) (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).2),
    Finset.sum_image (f := matVec A) (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).1), crossSum_apply]
  simp only [matVec_apply]
  linarith [Finset.add_sum_erase Finset.univ (fun x ↦ A x j) (Finset.mem_univ i),
    Finset.add_sum_erase Finset.univ (fun x ↦ A i x) (Finset.mem_univ j)]

/-- Row normalizability: `A ≥ 0` and every row sum is strictly positive. -/
def IsRowNormalizable {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ ∀ i, 0 < ∑ j, A i j

theorem isRowNormalizable_iff {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    IsRowNormalizable A ↔ (∀ i j, 0 ≤ A i j) ∧ ∀ i, 0 < ∑ j, A i j := Iff.rfl

/-- Column normalizability: `A ≥ 0` and every column sum is strictly positive. -/
def IsColNormalizable {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ ∀ j, 0 < ∑ i, A i j

theorem isColNormalizable_iff {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    IsColNormalizable A ↔ (∀ i j, 0 ≤ A i j) ∧ ∀ j, 0 < ∑ i, A i j := Iff.rfl

/-- Cross normalizability: `matVec A` is normalizable on `lineDualGraph ι ι`. -/
def IsCrossNormalizable {ι : Type*} (A : Matrix ι ι ℝ) : Prop :=
  IsNormalizable (lineDualGraph ι ι) (matVec A)

theorem isCrossNormalizable_def {ι : Type*} (A : Matrix ι ι ℝ) :
    IsCrossNormalizable A ↔ IsNormalizable (lineDualGraph ι ι) (matVec A) := Iff.rfl

/-- `IsCrossNormalizable A` iff `A ≥ 0` and every `crossSum A i j > 0`. -/
theorem isCrossNormalizable_iff_crossSum_pos {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    IsCrossNormalizable A ↔ (∀ i j, 0 ≤ A i j) ∧ ∀ i j, 0 < crossSum A i j := by
  classical
  rw [isCrossNormalizable_def, isNormalizable_iff (lineDualGraph ι ι) (matVec A)]
  refine and_congr ⟨fun h i j ↦ h (j, i), fun h ⟨j, i⟩ ↦ h i j⟩ ⟨fun h i j ↦ ?_, fun h ⟨j, i⟩ ↦ ?_⟩
  · rw [← sum_neighborFinset_matVec A j i]; exact h (j, i)
  · rw [matVec_apply, sum_neighborFinset_matVec A j i]; exact h i j

/-- Cross-normalizability is strictly larger than row or column normalizability, coinciding
with their union. -/
theorem isCrossNormalizable_iff_isRowNormalizable_or_isColNormalizable {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) :
    IsCrossNormalizable A ↔ IsRowNormalizable A ∨ IsColNormalizable A := by
  classical
  rw [isCrossNormalizable_iff_crossSum_pos, isRowNormalizable_iff, isColNormalizable_iff]
  constructor
  · rintro ⟨hnn, hcs⟩
    by_cases hrow : ∀ i, 0 < ∑ j, A i j
    · exact Or.inl ⟨hnn, hrow⟩
    · push Not at hrow
      obtain ⟨i₀, hi₀⟩ := hrow
      have hi₀_eq : ∑ j, A i₀ j = 0 :=
        le_antisymm hi₀ (Finset.sum_nonneg fun j _ ↦ hnn i₀ j)
      have hi₀_entry : ∀ j, A i₀ j = 0 := fun j ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnn i₀ k).mp hi₀_eq j (Finset.mem_univ j)
      refine Or.inr ⟨hnn, fun j ↦ ?_⟩
      have hpos := hcs i₀ j
      rwa [crossSum_apply, hi₀_eq, hi₀_entry j, zero_add, sub_zero] at hpos
  · rintro (⟨hnn, hrow⟩ | ⟨hnn, hcol⟩)
    · refine ⟨hnn, fun i j ↦ ?_⟩
      rw [crossSum_apply]
      linarith [hrow i, Finset.single_le_sum (fun k _ ↦ hnn k j) (Finset.mem_univ i)]
    · refine ⟨hnn, fun i j ↦ ?_⟩
      rw [crossSum_apply]
      linarith [hcol j, Finset.single_le_sum (fun k _ ↦ hnn i k) (Finset.mem_univ j)]

/-- Strictness witness: a `2 × 2` cross-normalizable matrix that is not row-normalizable. -/
theorem exists_isCrossNormalizable_not_isRowNormalizable :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, IsCrossNormalizable A ∧ ¬ IsRowNormalizable A := by
  refine ⟨!![1, 1; 0, 0], ?_, fun h ↦ by
    rw [isRowNormalizable_iff] at h; have := h.2 1; simp [Fin.sum_univ_two] at this⟩
  rw [isCrossNormalizable_iff_isRowNormalizable_or_isColNormalizable, isColNormalizable_iff]
  refine Or.inr ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp, fun j ↦ ?_⟩
  fin_cases j <;> simp [Fin.sum_univ_two]

/-- Strictness witness: a `2 × 2` cross-normalizable matrix that is not
column-normalizable. -/
theorem exists_isCrossNormalizable_not_isColNormalizable :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, IsCrossNormalizable A ∧ ¬ IsColNormalizable A := by
  refine ⟨!![1, 0; 1, 0], ?_, fun h ↦ by
    rw [isColNormalizable_iff] at h; have := h.2 1; simp [Fin.sum_univ_two] at this⟩
  rw [isCrossNormalizable_iff_isRowNormalizable_or_isColNormalizable, isRowNormalizable_iff]
  refine Or.inl ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp, fun i ↦ ?_⟩
  fin_cases i <;> simp [Fin.sum_univ_two]

/-- Kronecker formula for the adjacency matrix of `lineDualGraph ι ι`. -/
theorem adjMatrix_lineDualGraph_eq_kronecker (ι : Type*) [DecidableEq ι] :
    (lineDualGraph ι ι).adjMatrix ℝ =
      allOnesMatrix ι ⊗ₖ (1 : Matrix ι ι ℝ) + (1 : Matrix ι ι ℝ) ⊗ₖ allOnesMatrix ι -
        (2 : ℝ) • (1 : Matrix (ι × ι) (ι × ι) ℝ) := by
  ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
  simp only [SimpleGraph.adjMatrix_apply, lineDualGraph_adj, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, kronecker_apply, allOnesMatrix_apply,
    Matrix.one_apply, Prod.ext_iff, ne_eq]
  by_cases hj : j₁ = j₂ <;> by_cases hi : i₁ = i₂ <;> simp [hj, hi]; norm_num

/-- Kronecker formula for `shiftedAdjMatrix (lineDualGraph ι ι)`. -/
theorem shiftedAdjMatrix_lineDualGraph_eq_kronecker (ι : Type*) [DecidableEq ι] :
    shiftedAdjMatrix (lineDualGraph ι ι) =
      allOnesMatrix ι ⊗ₖ (1 : Matrix ι ι ℝ) + (1 : Matrix ι ι ℝ) ⊗ₖ allOnesMatrix ι -
        (1 : Matrix (ι × ι) (ι × ι) ℝ) := by
  rw [shiftedAdjMatrix_def, adjMatrix_lineDualGraph_eq_kronecker, two_smul]
  ext p q; simp [sub_eq_add_neg, add_assoc]

/-- Diagonal block `(j, i₁), (j, i₂)` of `shiftedAdjMatrix (lineDualGraph ι ι)` is
`allOnesMatrix ι`. -/
theorem shiftedAdjMatrix_lineDualGraph_block_diag (ι : Type*) [DecidableEq ι]
    (j i₁ i₂ : ι) :
    shiftedAdjMatrix (lineDualGraph ι ι) (j, i₁) (j, i₂) = allOnesMatrix ι i₁ i₂ := by
  rw [shiftedAdjMatrix_lineDualGraph_eq_kronecker]
  simp only [Matrix.sub_apply, Matrix.add_apply, kronecker_apply, allOnesMatrix_apply,
    Matrix.one_apply, ↓reduceIte, Prod.ext_iff, true_and]
  by_cases hi : i₁ = i₂ <;> simp [hi]

/-- Off-diagonal block `(j₁, i₁), (j₂, i₂)` (`j₁ ≠ j₂`) of
`shiftedAdjMatrix (lineDualGraph ι ι)` is `I`. -/
theorem shiftedAdjMatrix_lineDualGraph_block_offdiag (ι : Type*) [DecidableEq ι]
    {j₁ j₂ : ι} (hj : j₁ ≠ j₂) (i₁ i₂ : ι) :
    shiftedAdjMatrix (lineDualGraph ι ι) (j₁, i₁) (j₂, i₂) = (1 : Matrix ι ι ℝ) i₁ i₂ := by
  rw [shiftedAdjMatrix_lineDualGraph_eq_kronecker]
  simp only [Matrix.sub_apply, Matrix.add_apply, kronecker_apply, allOnesMatrix_apply,
    Matrix.one_apply, hj, ↓reduceIte, Prod.ext_iff, false_and]
  ring

/-- `lineDualGraph ι ι` is `(2n - 2)`-regular. -/
theorem isRegularOfDegree_lineDualGraph (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (lineDualGraph ι ι).IsRegularOfDegree (2 * Fintype.card ι - 2) := by
  intro ⟨j, i⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_lineDualGraph_eq,
    Finset.card_union_of_disjoint (disjoint_neighborFinset_parts j i),
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2),
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1),
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ]
  have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  omega

/-- Vectorized `crossSum` equals `(C + I) vec(A)`. -/
theorem matVec_crossSum_eq_shiftedAdjMatrix_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    matVec (crossSum A) = shiftedAdjMatrix (lineDualGraph ι ι) *ᵥ matVec A := by
  ext ⟨j, i⟩
  rw [matVec_apply, shiftedAdjMatrix_mulVec_apply, matVec_apply, sum_neighborFinset_matVec]

/-- Vectorized `crossNorm` equals `graphNorm` on `lineDualGraph ι ι`. -/
theorem matVec_crossNorm_eq_graphNorm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    matVec (crossNorm A) = graphNorm (lineDualGraph ι ι) (matVec A) := by
  classical
  ext ⟨j, i⟩
  rw [matVec_apply, crossNorm_apply, graphNorm_apply, matVec_apply, sum_neighborFinset_matVec]

/-- Vectorized `actCrossNorm` equals `actGraphNorm` on `lineDualGraph ι ι`. -/
theorem matVec_actCrossNorm_eq_actGraphNorm {ι : Type*} [Fintype ι] (h : ℝ → ℝ)
    (A : Matrix ι ι ℝ) :
    matVec (actCrossNorm h A) = actGraphNorm (lineDualGraph ι ι) h (matVec A) := by
  ext ⟨j, i⟩
  rw [matVec_apply, actCrossNorm_apply, actGraphNorm_apply, ← matVec_crossNorm_eq_graphNorm,
    matVec_apply]

/-- Vectorized `crossNormIter` equals `actGraphNormIter` on `lineDualGraph ι ι`. -/
theorem matVec_crossNormIter_eq_actGraphNormIter {ι : Type*} [Fintype ι] (h : ℝ → ℝ)
    (k : ℕ) (A : Matrix ι ι ℝ) :
    matVec (crossNormIter h k A) = actGraphNormIter (lineDualGraph ι ι) h k (matVec A) := by
  induction k with
  | zero => simp [actGraphNormIter_zero]
  | succ k ih =>
    rw [crossNormIter_succ, actGraphNormIter_succ, matVec_actCrossNorm_eq_actGraphNorm, ih]

end CrossNormalizationAndKronecker

section AssignmentSpecializations

/-- Any pair of permutations `(σ, τ)` induces a graph automorphism of `lineDualGraph ι ι`. -/
def lineDualGraph_permAut {ι : Type*} (σ τ : Equiv.Perm ι) :
    lineDualGraph ι ι ≃g lineDualGraph ι ι where
  toEquiv := Equiv.prodCongr τ σ⁻¹
  map_rel_iff' := by
    intro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
    simp only [lineDualGraph_adj, Equiv.prodCongr_apply, Prod.map_apply, ne_eq, Prod.ext_iff,
      τ.injective.eq_iff, σ⁻¹.injective.eq_iff]

private lemma permMatrix_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ τ : Equiv.Perm ι) (A : Matrix ι ι ℝ) (i j : ι) :
    (σ.permMatrix ℝ * A * τ.permMatrix ℝ) i j = A (σ i) (τ⁻¹ j) := by
  simp only [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_eq_single (τ.symm j)]
  · simp
  · intro k _ hkne
    exact ite_eq_right_iff.mpr fun h ↦ absurd (by rw [← τ.symm_apply_apply k, h]) hkne
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma matVec_permMatrix_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ τ : Equiv.Perm ι) (A : Matrix ι ι ℝ) :
    matVec (σ.permMatrix ℝ * A * τ.permMatrix ℝ) =
      matVec A ∘ (lineDualGraph_permAut σ τ).symm := by
  ext ⟨j, i⟩
  change (σ.permMatrix ℝ * A * τ.permMatrix ℝ) i j = A ((σ⁻¹).symm i) (τ.symm j)
  rw [permMatrix_mul_apply, show (σ⁻¹).symm = σ from rfl]
  rfl

/-- Matrix cross normalization commutes with pre- and post-multiplication by permutation
matrices. -/
theorem crossNorm_permMatrix_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ τ : Equiv.Perm ι) (A : Matrix ι ι ℝ) :
    crossNorm (σ.permMatrix ℝ * A * τ.permMatrix ℝ) =
      σ.permMatrix ℝ * crossNorm A * τ.permMatrix ℝ := by
  rw [← unvec_matVec (crossNorm (σ.permMatrix ℝ * A * τ.permMatrix ℝ)),
    ← unvec_matVec (σ.permMatrix ℝ * crossNorm A * τ.permMatrix ℝ)]
  congr 1
  rw [matVec_crossNorm_eq_graphNorm, matVec_permMatrix_mul,
    graphNorm_comp_symm, ← matVec_crossNorm_eq_graphNorm, ← matVec_permMatrix_mul]

/-- Activated cross normalization commutes with pre- and post-multiplication by permutation
matrices. -/
theorem actCrossNorm_permMatrix_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ℝ → ℝ) (σ τ : Equiv.Perm ι) (A : Matrix ι ι ℝ) :
    actCrossNorm h (σ.permMatrix ℝ * A * τ.permMatrix ℝ) =
      σ.permMatrix ℝ * actCrossNorm h A * τ.permMatrix ℝ := by
  rw [← unvec_matVec (actCrossNorm h (σ.permMatrix ℝ * A * τ.permMatrix ℝ)),
    ← unvec_matVec (σ.permMatrix ℝ * actCrossNorm h A * τ.permMatrix ℝ)]
  congr 1
  rw [matVec_actCrossNorm_eq_actGraphNorm, matVec_permMatrix_mul,
    actGraphNorm_comp_symm, ← matVec_actCrossNorm_eq_actGraphNorm, ← matVec_permMatrix_mul]

/-- Every iterate of `crossNormIter` commutes with pre- and post-multiplication by permutation
matrices. -/
theorem crossNormIter_permMatrix_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ℝ → ℝ) (k : ℕ) (σ τ : Equiv.Perm ι) (A : Matrix ι ι ℝ) :
    crossNormIter h k (σ.permMatrix ℝ * A * τ.permMatrix ℝ) =
      σ.permMatrix ℝ * crossNormIter h k A * τ.permMatrix ℝ := by
  induction k with
  | zero => simp
  | succ k ih => rw [crossNormIter_succ, crossNormIter_succ, ih, actCrossNorm_permMatrix_mul]

/-- Support of `matVec (σ.permMatrix ℝ)` is `{p : ι × ι | p.1 = σ p.2}`. -/
@[simp]
theorem supp_matVec_permMatrix {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) :
    supp (matVec (σ.permMatrix ℝ)) = {p : ι × ι | p.1 = σ p.2} := by
  ext ⟨j, i⟩
  simp only [mem_supp_iff, matVec_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Set.mem_ofPred_eq]
  by_cases h : j = σ i
  · simp [h]
  · simp [h, Ne.symm h]

private lemma isBinaryVec_matVec_permMatrix {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) :
    IsBinaryVec (matVec (σ.permMatrix ℝ)) := by
  rw [isBinaryVec_iff]
  rintro ⟨j, i⟩
  simp only [matVec_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq]
  split_ifs <;> simp

private lemma indVec_supp_matVec_permMatrix {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) :
    indVec (supp (matVec (σ.permMatrix ℝ))) = matVec (σ.permMatrix ℝ) :=
  indVec_supp_eq_of_isBinaryVec (isBinaryVec_matVec_permMatrix σ)

/-- The support of `matVec (σ.permMatrix ℝ)` is a maximal independent set of `lineDualGraph ι ι`. -/
theorem maximal_isIndepSet_supp_matVec_permMatrix {ι : Type*} [Finite ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) :
    Maximal (lineDualGraph ι ι).IsIndepSet (supp (matVec (σ.permMatrix ℝ))) := by
  rw [maximal_isIndepSet_lineDualGraph_iff_perm]
  refine ⟨σ⁻¹, ?_⟩
  ext ⟨j, i⟩
  simp [supp_matVec_permMatrix, Equiv.eq_symm_apply, eq_comm]

/-- A binary matching matrix is cross-normalizable iff it is a permutation matrix. -/
theorem isCrossNormalizable_matching_iff_permMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hbin : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hmatch : (∀ i, ∑ j, M i j ≤ 1) ∧ (∀ j, ∑ i, M i j ≤ 1)) :
    IsCrossNormalizable M ↔ ∃ σ : Equiv.Perm ι, M = σ.permMatrix ℝ := by
  have hbin_vec : IsBinaryVec (matVec M) :=
    (isBinaryVec_iff (matVec M)).mpr fun ⟨j, i⟩ ↦ hbin i j
  have hnn : ∀ i j, 0 ≤ M i j := fun i j ↦ by rcases hbin i j with h0 | h1 <;> linarith
  have hsupp : ∀ j i, (j, i) ∈ supp (matVec M) ↔ M i j = 1 := fun j i ↦ by
    simp only [mem_supp_iff, matVec_apply]
    exact ⟨fun h ↦ (hbin i j).resolve_left fun h0 ↦ by linarith, fun h ↦ by linarith⟩
  have hind0 := (isIndepSet_lineDualGraph_iff _).mp
    (isIndepSet_binaryMatrix hnn hmatch.1 hmatch.2)
  have hind : (lineDualGraph ι ι).IsIndepSet (supp (matVec M)) := by
    rw [isIndepSet_lineDualGraph_iff]
    rintro ⟨j₁, i₁⟩ h1 ⟨j₂, i₂⟩ h2 hne
    have h' := hind0 (i₁, j₁) ((hsupp j₁ i₁).mp h1) (i₂, j₂) ((hsupp j₂ i₂).mp h2)
      (fun h ↦ hne (Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1))
    exact ⟨h'.2, h'.1⟩
  rw [isCrossNormalizable_def, ← indVec_supp_eq_of_isBinaryVec hbin_vec,
    isNormalizable_indVec_iff_maximal_isIndepSet hind, maximal_isIndepSet_lineDualGraph_iff_perm]
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨τ⁻¹, ?_⟩
    ext i j
    have hmem : M i j = 1 ↔ j = τ⁻¹ i := by
      rw [← hsupp j i, hτ]; simp [Set.mem_ofPred_eq, Equiv.eq_symm_apply, eq_comm]
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq]
    by_cases hj : τ⁻¹ i = j
    · simp [hj, hmem.mpr hj.symm]
    · simp only [hj, ↓reduceIte]
      exact (hbin i j).resolve_right fun h1 ↦ hj (hmem.mp h1).symm
  · rintro ⟨σ, rfl⟩
    exact ⟨σ⁻¹, by ext ⟨j, i⟩; simp [supp_matVec_permMatrix, Equiv.eq_symm_apply, eq_comm]⟩

private lemma compl_supp_matVec_permMatrix_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (σ : Equiv.Perm ι) :
    ((supp (matVec (σ.permMatrix ℝ)))ᶜ).Nonempty := by
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  exact ⟨(b, σ⁻¹ a), by simp [supp_matVec_permMatrix, hab.symm]⟩

/-- For `n ≥ 2`, the subset density of a permutation matrix in `lineDualGraph ι ι` is `2`. -/
theorem subsetDensity_lineDualGraph_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (σ : Equiv.Perm ι) :
    subsetDensity (lineDualGraph ι ι) (supp (matVec (σ.permMatrix ℝ))) = 2 := by
  let S := supp (matVec (σ.permMatrix ℝ))
  have hSc : (Sᶜ).Nonempty := compl_supp_matVec_permMatrix_nonempty hcard σ
  obtain ⟨⟨j, i⟩, hji, heq⟩ := exists_eq_subsetDensity (lineDualGraph ι ι) hSc
  have hjne : j ≠ σ i := by simpa [S, supp_matVec_permMatrix] using hji
  have hinter : (lineDualGraph ι ι).neighborSet (j, i) ∩ S = {(j, σ⁻¹ j), (σ i, i)} := by
    ext ⟨j', i'⟩
    simp only [SimpleGraph.mem_neighborSet, lineDualGraph_adj, S, supp_matVec_permMatrix,
      Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, ne_eq]
    constructor
    · rintro ⟨⟨_, hjeq | hieq⟩, rfl⟩
      · left; exact Prod.ext hjeq.symm (by rw [hjeq]; simp)
      · right; exact Prod.ext (by rw [hieq]) hieq.symm
    · rintro (h | h)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨⟨fun h' ↦ hjne (by rw [(Prod.mk.inj h').2]; simp), Or.inl rfl⟩, by simp⟩
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨⟨fun h' ↦ hjne (Prod.mk.inj h').1, Or.inr rfl⟩, rfl⟩
  have hne_pair : ((j, σ⁻¹ j) : ι × ι) ≠ (σ i, i) := fun h ↦ hjne (Prod.ext_iff.mp h).1
  rw [← heq, hinter, Set.ncard_pair hne_pair]

/-- For `n ≥ 2` and `0 ≤ h' 0`, the Jacobian of activated cross normalization at
`σ.permMatrix ℝ` has spectral radius `h' 0 / 2`. -/
theorem crossNorm_permMatrix_spectralRadius {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (h' : ℝ → ℝ) (hh0 : 0 ≤ h' 0) (σ : Equiv.Perm ι) :
    IsGreatest (abs '' spectrum ℝ (actGraphNormJacobian (lineDualGraph ι ι) h'
      (matVec (σ.permMatrix ℝ)))) (h' 0 / 2) := by
  have hsr := actGraphNormJacobian_spectralRadius_of_mis (lineDualGraph ι ι) h'
    (maximal_isIndepSet_supp_matVec_permMatrix σ)
    (compl_supp_matVec_permMatrix_nonempty hcard σ) hh0
  rw [indVec_supp_matVec_permMatrix, subsetDensity_lineDualGraph_perm hcard σ] at hsr
  norm_num at hsr ⊢
  exact hsr

private lemma continuous_unvec {ι : Type*} :
    Continuous (unvec : (ι × ι → ℝ) → Matrix ι ι ℝ) :=
  continuous_matrix fun i j ↦ by simpa [unvec_apply] using continuous_apply (j, i)

private lemma supp_matVec_permMatrix_eq_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι ≤ 1) (σ : Equiv.Perm ι) :
    supp (matVec (σ.permMatrix ℝ)) = Set.univ := by
  have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard
  ext ⟨j, i⟩
  simp [supp_matVec_permMatrix, Subsingleton.elim j (σ i)]

/-- Every permutation matrix is locally attractive under activated cross normalization whenever
`h'(0) < 2` (or `Fintype.card ι ≤ 1`). -/
theorem crossNorm_permMatrix_attractive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) {h : ℝ → ℝ} (hh : IsActivationFun h)
    (hc1 : ContinuousWithinAt h (Set.Iic 1) 1) {h0 : ℝ}
    (hd0 : HasDerivWithinAt h h0 (Set.Ici 0) 0)
    (hcond : Fintype.card ι ≤ 1 ∨ h0 < 2) :
    ∃ δ > 0, ∀ X : Matrix ι ι ℝ, (∀ i j, 0 ≤ X i j) →
      (∀ i j, |X i j - σ.permMatrix ℝ i j| < δ) →
        IsCrossNormalizable X ∧
          Filter.Tendsto (fun k ↦ crossNormIter h k X) Filter.atTop (nhds (σ.permMatrix ℝ)) := by
  have hcond' : supp (matVec (σ.permMatrix ℝ)) = Set.univ ∨
      h0 < (subsetDensity (lineDualGraph ι ι) (supp (matVec (σ.permMatrix ℝ))) : ℝ) := by
    by_cases h1 : Fintype.card ι ≤ 1
    · exact Or.inl (supp_matVec_permMatrix_eq_univ h1 σ)
    · have h2 : 2 ≤ Fintype.card ι := by omega
      right; rw [subsetDensity_lineDualGraph_perm h2 σ]; norm_num; exact hcond.resolve_left h1
  obtain ⟨δ, hδ, hbasin⟩ := mis_attractive_of_deriv_zero_lt_density (lineDualGraph ι ι)
    (maximal_isIndepSet_supp_matVec_permMatrix σ) hh hc1 hd0 hcond'
  refine ⟨δ, hδ, fun X hX_nn hX_close ↦ ?_⟩
  have hnorm : ‖matVec X - indVec (supp (matVec (σ.permMatrix ℝ)))‖ < δ := by
    rw [indVec_supp_matVec_permMatrix, pi_norm_lt_iff hδ]
    intro ⟨j, i⟩; simpa [Real.norm_eq_abs] using hX_close i j
  obtain ⟨hxn, htend⟩ := hbasin (matVec X) (fun ⟨j, i⟩ ↦ hX_nn i j) hnorm
  refine ⟨hxn, ?_⟩
  have htend' : Filter.Tendsto (fun k ↦ unvec (actGraphNormIter (lineDualGraph ι ι) h k (matVec X)))
      Filter.atTop (nhds (unvec (indVec (supp (matVec (σ.permMatrix ℝ)))))) :=
    continuous_unvec.continuousAt.tendsto.comp htend
  rw [indVec_supp_matVec_permMatrix, unvec_matVec] at htend'
  simpa [Function.comp_def, ← matVec_crossNormIter_eq_actGraphNormIter] using htend'

/-- Repaired basin theorem: convergence to `σ.permMatrix ℝ`, off-diagonal monotone decay,
diagonal monotonicity under `∀ i, crossSum X i (σ i) ≤ 1`, and strict AP optimality of `σ`. -/
theorem crossNorm_basin_convergence_repaired {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (σ : Equiv.Perm ι) {X : Matrix ι ι ℝ}
    (hnn : ∀ i j, 0 ≤ X i j) (hdiag : ∀ i, 1 / 2 < X i (σ i))
    (hoff : ∀ i j, j ≠ σ i → X i j < 1 / (4 * (Fintype.card ι : ℝ) - 4)) :
    IsCrossNormalizable X ∧
    (∀ k, (∀ i j, 0 ≤ crossNormIter id k X i j) ∧
      (∀ i, 1 / 2 < crossNormIter id k X i (σ i)) ∧
      (∀ i j, j ≠ σ i → crossNormIter id k X i j < 1 / (4 * (Fintype.card ι : ℝ) - 4))) ∧
    (∀ i j, j ≠ σ i → Antitone (fun k ↦ crossNormIter id k X i j) ∧
      Filter.Tendsto (fun k ↦ crossNormIter id k X i j) Filter.atTop (nhds 0)) ∧
    (∀ i, Filter.Tendsto (fun k ↦ crossNormIter id k X i (σ i)) Filter.atTop (nhds 1)) ∧
    Filter.Tendsto (fun k ↦ crossNormIter id k X) Filter.atTop (nhds (σ.permMatrix ℝ)) ∧
    ((∀ i, crossSum X i (σ i) ≤ 1) →
      ∀ i, Monotone (fun k ↦ crossNormIter id k X i (σ i))) ∧
    (∀ τ : Equiv.Perm ι, τ ≠ σ → ∑ i, X i (τ i) < ∑ i, X i (σ i)) ∧
    assignmentValue X = ∑ i, X i (σ i) := by
  let S := supp (matVec (σ.permMatrix ℝ))
  let dS : ℝ := 2 * (Fintype.card ι : ℝ) - 2
  have hcardR : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
  have h2dS : 2 * dS = 4 * (Fintype.card ι : ℝ) - 4 := by dsimp [dS]; ring
  have hdS_pos : 0 < dS := by dsimp [dS]; linarith
  have hdens : 2 ≤ subsetDensity (lineDualGraph ι ι) S := by
    rw [subsetDensity_lineDualGraph_perm hcard σ]
  have hdeg : ∀ p ∈ S, ((lineDualGraph ι ι).degree p : ℝ) ≤ dS := fun p _ ↦ by
    rw [(isRegularOfDegree_lineDualGraph ι).degree_eq p, Nat.cast_sub (by omega), Nat.cast_mul]
    dsimp [dS]; linarith
  have hS_iff : ∀ j i, (j, i) ∈ S ↔ j = σ i := fun j i ↦ by simp [S, supp_matVec_permMatrix]
  have hbasin := basin_convergence_repaired (x := matVec X)
    (maximal_isIndepSet_supp_matVec_permMatrix σ)
    (compl_supp_matVec_permMatrix_nonempty hcard σ) hdens hdS_pos hdeg
    (fun ⟨j, i⟩ ↦ hnn i j)
    (fun ⟨j, i⟩ hmem ↦ by simpa only [matVec_apply, (hS_iff j i).mp hmem] using hdiag i)
    (fun ⟨j, i⟩ hnot ↦ by rw [h2dS]; exact hoff i j ((hS_iff j i).not.mp hnot))
  have hbridge : ∀ k i j,
      graphNormIter (lineDualGraph ι ι) k (matVec X) (j, i) =
        crossNormIter id k X i j := fun k i j ↦ by
    rw [← actGraphNormIter_id, ← matVec_crossNormIter_eq_actGraphNormIter, matVec_apply]
  have hxnorm : IsCrossNormalizable X := by
    rw [isCrossNormalizable_iff_crossSum_pos]
    refine ⟨hnn, fun i j ↦ ?_⟩
    rw [crossSum_apply]
    linarith [hdiag i, Finset.single_le_sum (fun k _ ↦ hnn i k) (Finset.mem_univ (σ i)),
      Finset.single_le_sum (fun k _ ↦ hnn k j) (Finset.mem_univ i)]
  have htend_mat :
      Filter.Tendsto (fun k ↦ crossNormIter id k X) Filter.atTop (nhds (σ.permMatrix ℝ)) := by
    have ht := continuous_unvec.continuousAt.tendsto.comp hbasin.2.2.2.1
    rw [Function.comp_def, indVec_supp_matVec_permMatrix, unvec_matVec] at ht
    refine ht.congr' ?_
    filter_upwards with k
    rw [← actGraphNormIter_id, ← matVec_crossNormIter_eq_actGraphNormIter, unvec_matVec]
  have hopt : ∀ τ : Equiv.Perm ι, τ ≠ σ → ∑ i, X i (τ i) < ∑ i, X i (σ i) := fun τ hτ ↦ by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, τ i₀ ≠ σ i₀ := by
      by_contra hnone; push Not at hnone; exact hτ (Equiv.ext hnone)
    have h4 : (4 : ℝ) ≤ 4 * (Fintype.card ι : ℝ) - 4 := by linarith
    have hlt : ∀ i, τ i ≠ σ i → X i (τ i) < X i (σ i) := fun i hi ↦ by
      have h1 := hoff i (τ i) hi
      have h2 : 1 / (4 * (Fintype.card ι : ℝ) - 4) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) h4
      linarith [hdiag i]
    exact Finset.sum_lt_sum (fun i _ ↦ if hi : τ i = σ i then by rw [hi] else (hlt i hi).le)
      ⟨i₀, Finset.mem_univ i₀, hlt i₀ hi₀⟩
  have hval : assignmentValue X = ∑ i, X i (σ i) := by
    rw [assignmentValue_eq_sup_perm hnn]
    exact le_antisymm (Finset.sup'_le _ _ fun τ _ ↦
      if hτ : τ = σ then by rw [hτ] else (hopt τ hτ).le)
      (Finset.le_sup' (fun τ : Equiv.Perm ι ↦ ∑ i, X i (τ i)) (Finset.mem_univ σ))
  refine ⟨hxnorm, fun k ↦ ?_, fun i j hj ↦ ?_, fun i ↦ ?_, htend_mat, fun hcs i ↦ ?_, hopt, hval⟩
  · rcases hbasin.1 k with ⟨h1, h2, h3⟩
    exact ⟨fun i j ↦ by simpa only [hbridge] using h1 (j, i),
      fun i ↦ by simpa only [hbridge] using h2 (σ i, i) ((hS_iff (σ i) i).mpr rfl),
      fun i j hj ↦ by simpa only [hbridge, h2dS] using h3 (j, i) ((hS_iff j i).not.mpr hj)⟩
  · simpa only [hbridge] using hbasin.2.1 (j, i) ((hS_iff j i).not.mpr hj)
  · simpa only [hbridge] using hbasin.2.2.1 (σ i, i) ((hS_iff (σ i) i).mpr rfl)
  · have hcw : ∀ p ∈ S, matVec X p + compWeight (lineDualGraph ι ι) (matVec X) p ≤ 1 := by
      rintro ⟨j, i'⟩ hp; rcases (hS_iff j i').mp hp with rfl
      rw [compWeight_apply, matVec_apply, sum_neighborFinset_matVec]; exact hcs i'
    simpa only [hbridge] using hbasin.2.2.2.2 hcw (σ i, i) ((hS_iff (σ i) i).mpr rfl)

/-- Every permutation matrix is locally attractive under unactivated cross normalization
(`h = id`). -/
theorem crossNorm_id_permMatrix_attractive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) :
    ∃ δ > 0, ∀ X : Matrix ι ι ℝ, (∀ i j, 0 ≤ X i j) →
      (∀ i j, |X i j - σ.permMatrix ℝ i j| < δ) →
        IsCrossNormalizable X ∧
          Filter.Tendsto (fun k ↦ crossNormIter id k X) Filter.atTop (nhds (σ.permMatrix ℝ)) := by
  by_cases h1 : Fintype.card ι ≤ 1
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp h1
    refine ⟨1 / 2, by norm_num, fun X _ hX_close ↦ ?_⟩
    have hX_pos : ∀ i j, 0 < X i j := fun i j ↦ by
      have hp : σ.permMatrix ℝ i j = 1 := by
        simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Subsingleton.elim (σ i) j]
      linarith [(abs_lt.mp (hp ▸ hX_close i j)).1]
    have h1step (Y : Matrix ι ι ℝ) (hY : ∀ i j, 0 < Y i j) :
        actCrossNorm id Y = σ.permMatrix ℝ := by
      ext i j
      have hu : (Finset.univ : Finset ι) = {i} := by ext k; simp [Subsingleton.elim k i]
      have hsum : crossSum Y i j = Y i j := by
        simp only [crossSum_apply, Subsingleton.elim j i, hu, Finset.sum_singleton]; ring
      rw [actCrossNorm_apply, id_eq, crossNorm_apply, hsum, div_self (hY i j).ne']
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Subsingleton.elim (σ i) j]
    have hstep (k : ℕ) : crossNormIter id (k + 1) X = σ.permMatrix ℝ := by
      induction k with
      | zero => simpa [crossNormIter_succ] using h1step X hX_pos
      | succ k ih =>
        rw [crossNormIter_succ, ih]
        exact h1step _ fun i j ↦ by
          simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Subsingleton.elim (σ i) j]
    exact ⟨IsNormalizable.of_pos fun ⟨j, i⟩ ↦ hX_pos i j,
      (Filter.tendsto_add_atTop_iff_nat 1).mp ((funext hstep).symm ▸ tendsto_const_nhds)⟩
  · have h2 : 2 ≤ Fintype.card ι := by omega
    have hcardR : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast h2
    let δ : ℝ := 1 / (4 * (Fintype.card ι : ℝ) - 4)
    have hδ_le : δ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    refine ⟨δ, div_pos one_pos (by linarith), fun X hX_nn hX_close ↦ ?_⟩
    have hb := crossNorm_basin_convergence_repaired h2 σ hX_nn
      (fun i ↦ by
        have hp : σ.permMatrix ℝ i (σ i) = 1 := by
          simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
        linarith [(abs_lt.mp (hp ▸ hX_close i (σ i))).1])
      (fun i j hj ↦ by
        have hp : σ.permMatrix ℝ i j = 0 := by
          simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hj.symm]
        have habs := hX_close i j
        rw [hp, sub_zero, abs_of_nonneg (hX_nn i j)] at habs
        exact habs)
    exact ⟨hb.1, hb.2.2.2.2.1⟩

/-- Counterexample (`10 × 10`): componentwise monotonicity on `σ = id` fails under
`1/2 < X i i` and `j ≠ i → X i j < 1 / (4 * 10 - 4)` alone, even when `X = crossNorm Y`. -/
theorem crossNorm_basin_monotone_counterexample :
    let Y : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1
      else if i = 0 ∨ j = 0 then 36 / 1000
      else if i = j then 1 / 10
      else 1 / 10000
    let X : Matrix (Fin 10) (Fin 10) ℝ := crossNorm Y
    IsCrossNormalizable Y ∧ IsCrossNormalizable X ∧
      (∀ i j, 0 ≤ X i j) ∧ (∀ i, 1 / 2 < X i i) ∧
      (∀ i j, j ≠ i → X i j < 1 / (4 * (10 : ℝ) - 4)) ∧
      X 0 0 = 125 / 206 ∧ crossNorm X 0 0 = 44525 / 77897 ∧ crossNorm X 0 0 < X 0 0 := by
  intro Y X
  have hY_pos : ∀ i j, 0 < Y i j := fun i j ↦ by dsimp [Y]; split_ifs <;> norm_num
  have hY_symm : ∀ i j, Y i j = Y j i := fun i j ↦ by
    dsimp [Y]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hij : i = j <;>
      simp [hi, hj, hij, eq_comm]
  have hX_symm : ∀ i j, X i j = X j i := fun i j ↦ by
    simp only [X, crossNorm_apply, crossSum_apply]
    rw [hY_symm i j, add_comm (∑ k, Y i k), Finset.sum_congr rfl (fun k _ ↦ hY_symm k j),
      Finset.sum_congr rfl (fun k _ ↦ hY_symm i k)]
  have hrow0 : ∑ m : Fin 10, Y 0 m = 331 / 250 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 10)),
      Finset.sum_congr rfl fun m hm ↦ show Y 0 m = 36 / 1000 from by
        simp [Y, Finset.ne_of_mem_erase hm],
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    simp [Y]; norm_num
  have hrowk : ∀ k : Fin 10, k ≠ 0 → ∑ m : Fin 10, Y k m = 171 / 1250 := fun k hk ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 10)),
      ← Finset.add_sum_erase (Finset.univ.erase 0) _ (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩),
      Finset.sum_congr rfl fun m hm ↦ show Y k m = 1 / 10000 from by
        simp [Y, hk, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm),
          (Finset.ne_of_mem_erase hm).symm],
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    simp [Y, hk]; norm_num
  have hcol0 : ∑ m : Fin 10, Y m 0 = 331 / 250 := by
    rw [← hrow0]; exact Finset.sum_congr rfl fun m _ ↦ hY_symm m 0
  have hcolk : ∀ k : Fin 10, k ≠ 0 → ∑ m : Fin 10, Y m k = 171 / 1250 := fun k hk ↦ by
    rw [← hrowk k hk]; exact Finset.sum_congr rfl fun m _ ↦ hY_symm m k
  have hX00 : X 0 0 = 125 / 206 := by
    simp only [X, crossNorm_apply, crossSum_apply, hrow0, hcol0]; simp [Y]; norm_num
  have hXkk : ∀ k : Fin 10, k ≠ 0 → X k k = 125 / 217 := fun k hk ↦ by
    simp only [X, crossNorm_apply, crossSum_apply, hrowk k hk, hcolk k hk]; simp [Y, hk]; norm_num
  have hX0k : ∀ k : Fin 10, k ≠ 0 → X 0 k = 45 / 1781 := fun k hk ↦ by
    simp only [X, crossNorm_apply, crossSum_apply, hrow0, hcolk k hk]; simp [Y, hk]; norm_num
  have hXk0 : ∀ k : Fin 10, k ≠ 0 → X k 0 = 45 / 1781 := fun k hk ↦ by
    rw [hX_symm, hX0k k hk]
  have hXjk : ∀ j k : Fin 10, j ≠ 0 → k ≠ 0 → j ≠ k → X j k = 1 / 2735 := fun j k hj hk hjk ↦ by
    simp only [X, crossNorm_apply, crossSum_apply, hrowk j hj, hcolk k hk]
    simp [Y, hj, hk, hjk]; norm_num
  have hX_pos : ∀ i j, 0 < X i j := fun i j ↦ by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      [rw [hi, hj, hX00]; rw [hi, hX0k j hj]; rw [hj, hXk0 i hi];
       by_cases hij : i = j <;> [rw [hij, hXkk j hj]; rw [hXjk i j hi hj hij]]] <;> norm_num
  have hX_row0 : ∑ m : Fin 10, X 0 m = 125 / 206 + 9 * (45 / 1781) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 10)),
      Finset.sum_congr rfl (fun m hm ↦ hX0k m (Finset.ne_of_mem_erase hm)), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hX00]; norm_num
  have hcrossX00 : crossNorm X 0 0 = 44525 / 77897 := by
    have hX_col0 : ∑ m : Fin 10, X m 0 = 125 / 206 + 9 * (45 / 1781) := by
      rw [← hX_row0]; exact Finset.sum_congr rfl fun m _ ↦ hX_symm m 0
    rw [crossNorm_apply, crossSum_apply, hX_row0, hX_col0, hX00]; norm_num
  refine ⟨IsNormalizable.of_pos fun ⟨j, i⟩ ↦ hY_pos i j,
    IsNormalizable.of_pos fun ⟨j, i⟩ ↦ hX_pos i j, fun i j ↦ (hX_pos i j).le,
    fun i ↦ by by_cases hi : i = 0 <;> [rw [hi, hX00]; rw [hXkk i hi]] <;> norm_num,
    fun i j hij ↦ by
      by_cases hi : i = 0 <;> [rw [hi, hX0k j (hi ▸ hij)];
        by_cases hj : j = 0 <;> [rw [hj, hXk0 i hi]; rw [hXjk i j hi hj hij.symm]]] <;> norm_num,
    hX00, hcrossX00, by rw [hcrossX00, hX00]; norm_num⟩

end AssignmentSpecializations

end

end Papers.arxiv_2012_07764
