module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory Glover and Mark Kempton,
   "Spectral properties of the non-backtracking matrix of a graph", arXiv:2011.09385 (v1),
   https://arxiv.org/abs/2011.09385. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2011_09385.Defs
public import Papers.arxiv_2011_09385.RegularDecompositionBase

import PaperLib.Combinatorics.SimpleGraph.OddGirth
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.LinearCombination
import Papers.arxiv_2011_09385.BipartiteAdjacency
import Papers.arxiv_2011_09385.BlockDecomposition
import Papers.arxiv_2011_09385.Cycles
import Papers.arxiv_2011_09385.EigenvalueBounds
import Papers.arxiv_2011_09385.RegularDecomposition
import Papers.arxiv_2011_09385.RegularIrreducible
import Papers.arxiv_2011_09385.SpectralRadiusBounds
import Papers.arxiv_2011_09385.Trees
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Section 5.1 Tree `K`-Spectrum, Bipartite `B`/`K` TFAE, and Non-Vacuity Witnesses

Formalization of Corollary 5.9.1, Theorem 5.9, `K₁` boundary characterizations, and
intended-domain joint-hypothesis non-vacuity witnesses on irregular bipartite/non-bipartite graphs
and trees for Cory Glover and Mark Kempton, *Spectral properties of the non-backtracking matrix of
a graph* (`arXiv:2011.09385v1`), placed strictly inside `namespace Papers.arxiv_2011_09385` under
standard Lean axioms.

## Main declarations

- **Corollary 5.9.1**:
  `Papers.arxiv_2011_09385.charpoly_iharaMatrix_of_isTree`,
  `Papers.arxiv_2011_09385.spectrum_iharaMatrix_of_isTree`,
  `Papers.arxiv_2011_09385.one_mem_spectrum_iharaMatrix_of_isTree`,
  `Papers.arxiv_2011_09385.neg_one_mem_spectrum_iharaMatrix_of_isTree`,
  `Papers.arxiv_2011_09385.zero_mem_spectrum_iharaMatrix_of_isTree`,
  `Papers.arxiv_2011_09385.realSpectralRadius_iharaMatrix_of_isTree`,
  `Papers.arxiv_2011_09385.rootMultiplicity_zero_charpoly_iharaMatrix_of_isTree`,
  `Papers.arxiv_2011_09385.card_leaves_le_rootMultiplicity_zero_iharaMatrix_of_isTree`,
  `Papers.arxiv_2011_09385.iharaMatrix_mulVec_single_of_degree_eq_one`,
  `Papers.arxiv_2011_09385.zero_notMem_spectrum_iharaMatrix_bot_fin_one`.
- **Theorem 5.9**:
  `Papers.arxiv_2011_09385.tfae_isBipartite_nonBacktracking_ihara`,
  `Papers.arxiv_2011_09385.tfae_isBipartite_nonBacktracking_ihara_of_nontrivial`,
  `Papers.arxiv_2011_09385.isBipartite_iff_neg_one_mem_spectrum_iharaMatrix`,
  `Papers.arxiv_2011_09385.isBipartite_iff_spectrum_nonBacktrackingMatrix_symm`,
  `Papers.arxiv_2011_09385.isBipartite_iff_spectrum_iharaMatrix_symm`,
  `Papers.arxiv_2011_09385.isBipartite_iff_neg_realSpectralRadius_mem_spectrum_nonBacktracking`,
  `Papers.arxiv_2011_09385.neg_realSpectralRadius_notMem_spectrum_nonBacktracking_bot_fin_one`.
- **Non-vacuity witnesses**:
  `Papers.arxiv_2011_09385.diamondGraph_witness`,
  `Papers.arxiv_2011_09385.completeBipartiteGraph_two_three_witness`,
  `Papers.arxiv_2011_09385.starThree_tree_witness`,
  `Papers.arxiv_2011_09385.completeGraph_four_lubetzkyPeres_witness`.

## Source correspondence

`arXiv:2011.09385v1` — `draft.tex:855-973` (Section 5.1):
- Theorem 5.9 (`draft.tex:855-866`):
  `tfae_isBipartite_nonBacktracking_ihara`,
  `tfae_isBipartite_nonBacktracking_ihara_of_nontrivial`,
  `isBipartite_iff_neg_one_mem_spectrum_iharaMatrix`,
  `isBipartite_iff_spectrum_nonBacktrackingMatrix_symm`,
  `isBipartite_iff_spectrum_iharaMatrix_symm`,
  `isBipartite_iff_neg_realSpectralRadius_mem_spectrum_nonBacktracking`.
- Corollary 5.9.1 (`draft.tex:960-963`):
  `charpoly_iharaMatrix_of_isTree`, `spectrum_iharaMatrix_of_isTree`,
  `one_mem_spectrum_iharaMatrix_of_isTree`, `neg_one_mem_spectrum_iharaMatrix_of_isTree`,
  `zero_mem_spectrum_iharaMatrix_of_isTree`, `realSpectralRadius_iharaMatrix_of_isTree`,
  `rootMultiplicity_zero_charpoly_iharaMatrix_of_isTree`,
  `card_leaves_le_rootMultiplicity_zero_iharaMatrix_of_isTree`,
  `iharaMatrix_mulVec_single_of_degree_eq_one`.

## Formalization notes

`zero_notMem_spectrum_iharaMatrix_bot_fin_one` and
`neg_realSpectralRadius_notMem_spectrum_nonBacktracking_bot_fin_one` document the standard
`2 ≤ |V|` boundary on `K₁`.
-/

public section

namespace Papers.arxiv_2011_09385

open Finset Matrix SimpleGraph
open scoped Polynomial NNReal ENNReal

/-! ### 1. Corollary 5.9.1 (`k-tree`): Characteristic Polynomial and Spectrum of `K` for Trees -/

section Corollary591

/-- **Corollary 5.9.1 (characteristic polynomial of `K`)** (`\label{k-tree}`): for any finite tree
`G` and any commutative ring `R`, `(iharaMatrix G R).charpoly =
(Polynomial.X ^ 2 - 1) * Polynomial.X ^ (2 * (Fintype.card V - 1))`. -/
theorem charpoly_iharaMatrix_of_isTree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) (R : Type*) [CommRing R] :
    (iharaMatrix G R).charpoly =
      ((Polynomial.X : R[X]) ^ 2 - 1) * Polynomial.X ^ (2 * (Fintype.card V - 1)) := by
  have hid := pow_X_sq_sub_one_mul_charpoly_nonBacktrackingMatrix G R
  have hcard : #G.edgeFinset + 1 = Fintype.card V := hT.card_edgeFinset
  have he_sub : Fintype.card V - 1 = #G.edgeFinset := by omega
  rw [charpoly_nonBacktrackingMatrix_of_isTree G hT R, he_sub, ← hcard, pow_succ, mul_assoc] at hid
  rw [he_sub]
  exact (((Polynomial.monic_X_pow_sub_C (1 : R) (by norm_num)).pow
    #G.edgeFinset).isRegular.left hid).symm

/-- **Corollary 5.9.1 (spectrum of `K` for trees)**: over any field `𝔽`,
`spectrum 𝔽 (iharaMatrix G 𝔽) = if 2 ≤ Fintype.card V then {0, 1, -1} else {1, -1}`. -/
theorem spectrum_iharaMatrix_of_isTree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) (𝔽 : Type*) [Field 𝔽] :
    spectrum 𝔽 (iharaMatrix G 𝔽) = if 2 ≤ Fintype.card V then {0, 1, -1} else {1, -1} := by
  ext μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    charpoly_iharaMatrix_of_isTree G hT 𝔽, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X, mul_eq_zero, sub_eq_zero, sq_eq_one_iff]
  split_ifs with h2
  · have hne : 2 * (Fintype.card V - 1) ≠ 0 := by omega
    simp [pow_eq_zero_iff hne]; tauto
  · have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
    have h0 : 2 * (Fintype.card V - 1) = 0 := by omega
    simp [h0]

/-- **Corollary 5.9.1 (`1 ∈ σ(K)`)**: for any finite tree `G`,
`1 ∈ spectrum 𝔽 (iharaMatrix G 𝔽)`. -/
theorem one_mem_spectrum_iharaMatrix_of_isTree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) (𝔽 : Type*) [Field 𝔽] :
    (1 : 𝔽) ∈ spectrum 𝔽 (iharaMatrix G 𝔽) := by
  rw [spectrum_iharaMatrix_of_isTree G hT 𝔽]; split_ifs <;> simp

/-- **Corollary 5.9.1 (`-1 ∈ σ(K)`)**: for any finite tree `G`,
`-1 ∈ spectrum 𝔽 (iharaMatrix G 𝔽)`. -/
theorem neg_one_mem_spectrum_iharaMatrix_of_isTree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) (𝔽 : Type*) [Field 𝔽] :
    (-1 : 𝔽) ∈ spectrum 𝔽 (iharaMatrix G 𝔽) := by
  rw [spectrum_iharaMatrix_of_isTree G hT 𝔽]; split_ifs <;> simp

/-- **Corollary 5.9.1 (`0 ∈ σ(K)`)**: for any finite tree `G` with at least two vertices,
`0 ∈ spectrum 𝔽 (iharaMatrix G 𝔽)`. -/
theorem zero_mem_spectrum_iharaMatrix_of_isTree {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (𝔽 : Type*) [Field 𝔽] :
    (0 : 𝔽) ∈ spectrum 𝔽 (iharaMatrix G 𝔽) := by
  have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff_nontrivial.mpr ‹Nontrivial V›
  rw [spectrum_iharaMatrix_of_isTree G hT 𝔽]
  simp [h2]

/-- Real spectral radius of `iharaMatrix G ℝ` equals `1` for any finite tree `G`. -/
theorem realSpectralRadius_iharaMatrix_of_isTree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) :
    (iharaMatrix G ℝ).realSpectralRadius = 1 := by
  have : Nonempty V := hT.connected.nonempty
  have hof : ENNReal.ofReal (iharaMatrix G ℝ).realSpectralRadius = ENNReal.ofReal 1 := by
    rw [(iharaMatrix G ℝ).ofReal_realSpectralRadius_eq, spectralRadius_eq_of_unital]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun μ hμ ↦ ?_
      have hμ' : μ ∈ spectrum ℂ (iharaMatrix G ℂ) := by simpa [map_iharaMatrix] using hμ
      rw [spectrum_iharaMatrix_of_isTree G hT ℂ] at hμ'
      split_ifs at hμ' <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hμ' <;>
        rcases hμ' with rfl | rfl | rfl <;> simp
    · have h1 : (1 : ℂ) ∈ spectrum ℂ ((iharaMatrix G ℝ).map Complex.ofRealHom) := by
        simpa [map_iharaMatrix] using one_mem_spectrum_iharaMatrix_of_isTree G hT ℂ
      rw [ENNReal.ofReal_one, show (1 : ℝ≥0∞) = (‖(1 : ℂ)‖₊ : ℝ≥0∞) by simp]
      exact le_iSup₂_of_le (1 : ℂ) h1 le_rfl
  exact (ENNReal.ofReal_eq_ofReal_iff (iharaMatrix G ℝ).realSpectralRadius_nonneg
    zero_le_one).mp hof

/-- **Corollary 5.9.1 (algebraic multiplicity of `0`)**: for any finite tree `G` and any field `𝔽`,
`(iharaMatrix G 𝔽).charpoly.rootMultiplicity 0 = 2 * (Fintype.card V - 1)`. -/
theorem rootMultiplicity_zero_charpoly_iharaMatrix_of_isTree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) (𝔽 : Type*) [Field 𝔽] :
    (iharaMatrix G 𝔽).charpoly.rootMultiplicity 0 = 2 * (Fintype.card V - 1) := by
  have h1 : (Polynomial.X : 𝔽[X]) ^ 2 - 1 ≠ 0 := fun h0 ↦ by
    have := congrArg (Polynomial.eval 0) h0; norm_num at this
  have h2 : (Polynomial.X : 𝔽[X]) ^ (2 * (Fintype.card V - 1)) ≠ 0 :=
    pow_ne_zero _ Polynomial.X_ne_zero
  rw [charpoly_iharaMatrix_of_isTree G hT 𝔽, Polynomial.rootMultiplicity_mul (mul_ne_zero h1 h2)]
  have hr0 : ((Polynomial.X : 𝔽[X]) ^ 2 - 1).rootMultiplicity 0 = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot.def])
  rw [hr0, zero_add, show (Polynomial.X : 𝔽[X]) ^ (2 * (Fintype.card V - 1)) =
      (Polynomial.X - Polynomial.C (0 : 𝔽)) ^ (2 * (Fintype.card V - 1)) by simp,
    Polynomial.rootMultiplicity_X_sub_C_pow]

/-- **Corollary 5.9.1 (leaf lower bound on multiplicity of `0`)**: for every finite tree `G`, the
number of leaves `#{v : V | G.degree v = 1}` is at most the algebraic multiplicity of `0` in
`(iharaMatrix G 𝔽).charpoly`. -/
theorem card_leaves_le_rootMultiplicity_zero_iharaMatrix_of_isTree {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (𝔽 : Type*) [Field 𝔽] :
    #{v : V | G.degree v = 1} ≤ (iharaMatrix G 𝔽).charpoly.rootMultiplicity 0 := by
  rw [rootMultiplicity_zero_charpoly_iharaMatrix_of_isTree G hT 𝔽]
  rcases le_or_gt (Fintype.card V) 1 with h1 | h2
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1
    have hempty : Finset.univ.filter (fun v : V ↦ G.degree v = 1) = ∅ := by
      ext v; simp
    rw [hempty, Finset.card_empty]; exact Nat.zero_le _
  · have hle : #{v : V | G.degree v = 1} ≤ Fintype.card V := by
      simpa using Finset.card_filter_le (Finset.univ : Finset V) (fun v ↦ G.degree v = 1)
    omega

/-- Explicit `0`-eigenvector of `iharaMatrix G R` supported on the second half at any leaf `v`
(`G.degree v = 1`), matching the paper's leaf eigenvector construction. -/
theorem iharaMatrix_mulVec_single_of_degree_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} (hdeg : G.degree v = 1)
    (R : Type*) [CommRing R] :
    iharaMatrix G R *ᵥ Sum.elim 0 (Pi.single v (1 : R)) = 0 := by
  rw [iharaMatrix_mulVec_sumElim, Matrix.mulVec_zero, zero_add, neg_zero]
  ext (u | u)
  · simp only [Sum.elim_inl, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      G.degMatrix_mulVec_apply, Pi.zero_apply]
    by_cases huv : v = u
    · subst huv; simp [hdeg]
    · simp [Pi.single_eq_of_ne (Ne.symm huv)]
  · rfl

/-- Boundary note for `K₁`: `(⊥ : SimpleGraph (Fin 1))` is a tree with `0` leaves and
`0 ∉ spectrum ℂ (iharaMatrix (⊥ : SimpleGraph (Fin 1)) ℂ)`. -/
theorem zero_notMem_spectrum_iharaMatrix_bot_fin_one :
    (0 : ℂ) ∉ spectrum ℂ (iharaMatrix (⊥ : SimpleGraph (Fin 1)) ℂ) := by
  have hT : (⊥ : SimpleGraph (Fin 1)).IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨(SimpleGraph.connected_iff_exists_forall_reachable _).mpr
      ⟨0, fun j ↦ by rw [Fin.eq_zero j]⟩, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      SimpleGraph.edgeFinset_bot, Finset.card_empty, Fintype.card_fin]
  rw [spectrum_iharaMatrix_of_isTree _ hT ℂ]
  simp

end Corollary591

/-! ### 2. Theorem 5.9 (`b-bipartite`): Non-Backtracking & `K` Spectrum TFAE -/

section Theorem59

private lemma conj_neg_iharaMatrix_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hbip : G.IsBipartite) :
    ∃ U : Matrix (V ⊕ V) (V ⊕ V) ℂ, U * U = 1 ∧ U * iharaMatrix G ℂ * U = -iharaMatrix G ℂ := by
  obtain ⟨c⟩ := hbip
  let s : V → ℂ := fun v ↦ if c v = 0 then 1 else -1
  have hs_sq : ∀ v : V, s v * s v = 1 := fun v ↦ by dsimp [s]; split_ifs <;> norm_num
  have hs_adj : ∀ u v : V, G.Adj u v → s u * s v = -1 := fun u v huv ↦ by
    have hne : c u ≠ c v := c.valid huv
    have hcu := (c u).isLt; have hcv := (c v).isLt
    dsimp [s]; split_ifs with hu hv <;> simp_all
    omega
  let U : Matrix (V ⊕ V) (V ⊕ V) ℂ := Matrix.diagonal (Sum.elim s (fun v ↦ -s v))
  refine ⟨U, ?_, ?_⟩
  · rw [Matrix.diagonal_mul_diagonal]
    ext (u | u) (v | v)
    · by_cases huv : u = v
      · subst huv; simp [hs_sq]
      · simp [huv]
    · simp
    · simp
    · by_cases huv : u = v
      · subst huv; simp [hs_sq]
      · simp [huv]
  · ext (u | u) (v | v)
    · simp only [U, Matrix.diagonal_mul, Matrix.mul_diagonal, Sum.elim_inl,
        iharaMatrix_apply_inl_inl, Matrix.neg_apply, adjMatrix_apply]
      by_cases huv : G.Adj u v
      · simp [huv, hs_adj u v huv]
      · simp [huv]
    · simp only [U, Matrix.diagonal_mul, Matrix.mul_diagonal, Sum.elim_inl, Sum.elim_inr,
        iharaMatrix_apply_inl_inr, Matrix.neg_apply]
      by_cases huv : u = v
      · subst huv
        simp only [Matrix.sub_apply, degMatrix, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        have hsq := hs_sq u
        calc s u * ((G.degree u : ℂ) - 1) * -s u
            = -(s u * s u) * ((G.degree u : ℂ) - 1) := by ring
          _ = -((G.degree u : ℂ) - 1) := by rw [hsq]; ring
      · simp [degMatrix, huv]
    · simp only [U, Matrix.diagonal_mul, Matrix.mul_diagonal, Sum.elim_inr, Sum.elim_inl,
        iharaMatrix_apply_inr_inl, Matrix.neg_apply, neg_neg]
      by_cases huv : u = v
      · subst huv
        simp only [Matrix.one_apply_eq]
        have hsq := hs_sq u
        calc -s u * -1 * s u = s u * s u := by ring
          _ = 1 := hsq
      · simp [huv]
    · simp [U]

private lemma conj_neg_nonBacktrackingMatrix_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hbip : G.IsBipartite) :
    ∃ U : Matrix G.Dart G.Dart ℂ, U * U = 1 ∧
      U * nonBacktrackingMatrix G ℂ * U = -nonBacktrackingMatrix G ℂ := by
  obtain ⟨c⟩ := hbip
  let s : V → ℂ := fun v ↦ if c v = 0 then 1 else -1
  have hs_sq : ∀ v : V, s v * s v = 1 := fun v ↦ by dsimp [s]; split_ifs <;> norm_num
  have hs_adj : ∀ u v : V, G.Adj u v → s u * s v = -1 := fun u v huv ↦ by
    have hne : c u ≠ c v := c.valid huv
    have hcu := (c u).isLt; have hcv := (c v).isLt
    dsimp [s]; split_ifs with hu hv <;> simp_all
    omega
  let U : Matrix G.Dart G.Dart ℂ := Matrix.diagonal fun d ↦ s d.fst
  refine ⟨U, ?_, ?_⟩
  · rw [Matrix.diagonal_mul_diagonal]
    ext d₁ d₂
    by_cases hd : d₁ = d₂
    · subst hd; simp [hs_sq]
    · simp [hd]
  · ext d₁ d₂
    simp only [U, Matrix.diagonal_mul, Matrix.mul_diagonal, nonBacktrackingMatrix_apply,
      Matrix.neg_apply]
    by_cases h : d₁.snd = d₂.fst ∧ d₁.fst ≠ d₂.snd
    · rcases h with ⟨h1, h2⟩
      simp only [h1, h2, ne_eq, not_false_eq_true, and_self, ↓reduceIte, mul_one]
      rw [← h1, hs_adj d₁.fst d₁.snd d₁.adj]
    · simp [h]

private lemma walk_neg_sign_of_adj_complex {V : Type*} {G : SimpleGraph V} {y : V → ℂ}
    (hadj : ∀ u v : V, G.Adj u v → y u = -y v) {u v : V} (p : G.Walk u v) :
    y v = (-1 : ℂ) ^ p.length * y u := by
  induction p with
  | nil => simp
  | cons h _ ih => simp only [Walk.length_cons, pow_succ, mul_assoc]; rw [ih, hadj _ _ h]; ring

private lemma isBipartite_of_neg_one_mem_spectrum_iharaMatrix {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hmem : (-1 : ℂ) ∈ spectrum ℂ (iharaMatrix G ℂ)) : G.IsBipartite := by
  obtain ⟨v, hv0, hKv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hmem
  set y : V → ℂ := v ∘ Sum.inr
  have hveq : v = Sum.elim (-((-1 : ℂ)) • y) y := eq_sumElim_of_iharaMatrix_mulVec_eq_smul G hKv
  have hy0 : y ≠ 0 := fun hy ↦ hv0 (by rw [hveq, hy, smul_zero]; ext (u | u) <;> rfl)
  have hquad : (-1 : ℂ) ^ 2 • y - (-1 : ℂ) • (G.adjMatrix ℂ *ᵥ y) +
      (G.degMatrix ℂ - 1) *ᵥ y = 0 := by
    rw [← iharaMatrix_mulVec_sumElim_neg_smul_eq_smul_iff G (-1) y, ← hveq]; exact hKv
  have hDA : (G.degMatrix ℂ + G.adjMatrix ℂ) *ᵥ y = 0 := by
    rw [Matrix.add_mulVec]
    ext u
    have hqu := congrFun hquad u
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.sub_mulVec, Matrix.one_mulVec] at hqu ⊢
    linear_combination hqu
  have hdot : (star y ⬝ᵥ ((G.degMatrix ℂ + G.adjMatrix ℂ) *ᵥ y)).re = 0 := by
    rw [hDA, dotProduct_zero, Complex.zero_re]
  have hconj_mul : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  have hsw : ∀ u w : V, (star (y w) * y u).re = (star (y u) * y w).re := fun u w ↦ by
    have hst : star (star (y w) * y u) = star (y u) * y w := by simp [mul_comm]
    rw [← hst, Complex.star_def, Complex.conj_re]
  have hdeg_re : (star y ⬝ᵥ (G.degMatrix ℂ *ᵥ y)).re =
      ∑ u : V, (G.degree u : ℝ) * ‖y u‖ ^ 2 := by
    rw [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Pi.star_apply, G.degMatrix_mulVec_apply, mul_left_comm (star (y u)),
      hconj_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hadj_re : (star y ⬝ᵥ (G.adjMatrix ℂ *ᵥ y)).re =
      ∑ u : V, ∑ w : V, if G.Adj u w then (star (y u) * y w).re else 0 := by
    rw [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Pi.star_apply, Matrix.mulVec, dotProduct, adjMatrix_apply, ite_mul, one_mul,
      zero_mul, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_; split_ifs <;> simp
  have hsum_add : ∑ u : V, ∑ w : V,
      (if G.Adj u w then (star (y u + y w) * (y u + y w)).re else 0) = 0 := by
    have h1 : ∀ u : V, ∑ w : V, (if G.Adj u w then ‖y u‖ ^ 2 else 0) =
        (G.degree u : ℝ) * ‖y u‖ ^ 2 := fun u ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1
      rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
    have h2 : ∑ u : V, ∑ w : V, (if G.Adj u w then ‖y w‖ ^ 2 else 0) =
        ∑ u : V, (G.degree u : ℝ) * ‖y u‖ ^ 2 := by
      rw [Finset.sum_comm]; simp_rw [G.adj_comm, h1]
    have hite : ∀ u w : V, (if G.Adj u w then (star (y u + y w) * (y u + y w)).re else 0) =
        (if G.Adj u w then ‖y u‖ ^ 2 else 0) + (if G.Adj u w then ‖y w‖ ^ 2 else 0) +
          (if G.Adj u w then 2 * (star (y u) * y w).re else 0) := fun u w ↦ by
      split_ifs
      · have hid : star (y u + y w) * (y u + y w) =
            star (y u) * y u + star (y w) * y w + (star (y u) * y w + star (y w) * y u) := by
          simp only [star_add]; ring
        rw [hid, Complex.add_re, Complex.add_re, Complex.add_re, hconj_mul, hconj_mul,
          Complex.ofReal_re, Complex.ofReal_re, hsw]; ring
      · ring
    have htot : ∑ u : V, ∑ w : V,
        (if G.Adj u w then (star (y u + y w) * (y u + y w)).re else 0) =
        (∑ u : V, (G.degree u : ℝ) * ‖y u‖ ^ 2) +
          (∑ u : V, (G.degree u : ℝ) * ‖y u‖ ^ 2) +
          2 * ∑ u : V, ∑ w : V, (if G.Adj u w then (star (y u) * y w).re else 0) := by
      simp_rw [hite, Finset.sum_add_distrib, h1, h2]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> ring
    rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, hdeg_re, hadj_re] at hdot
    rw [htot]
    linarith
  have hterm0 : ∀ u ∈ (Finset.univ : Finset V), ∀ w ∈ (Finset.univ : Finset V),
      (if G.Adj u w then (star (y u + y w) * (y u + y w)).re else 0) = 0 := by
    have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
      Finset.sum_nonneg fun w _ ↦ by
        split_ifs
        · rw [hconj_mul, Complex.ofReal_re]; exact sq_nonneg _
        · exact le_rfl).mp hsum_add
    intro u hu w hw
    exact (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ by
      split_ifs
      · rw [hconj_mul, Complex.ofReal_re]; exact sq_nonneg _
      · exact le_rfl).mp (hrow0 u hu) w hw
  have hadj_opp : ∀ u w : V, G.Adj u w → y u = -y w := fun u w huw ↦ by
    have h0 := hterm0 u (Finset.mem_univ u) w (Finset.mem_univ w)
    simp only [huw, ↓reduceIte, hconj_mul, Complex.ofReal_re, sq_eq_zero_iff, norm_eq_zero] at h0
    exact eq_neg_of_add_eq_zero_left h0
  by_contra hnotbip
  obtain ⟨u, c, _, hodd⟩ :=
    not_not.mp ((SimpleGraph.isBipartite_iff_not_exists_odd_isCycle (G := G)).not.mp hnotbip)
  have hwalk := walk_neg_sign_of_adj_complex hadj_opp c
  rw [hodd.neg_one_pow] at hwalk
  have hu0 : y u = 0 := by
    have h2 : (2 : ℂ) * y u = 0 := by linear_combination hwalk
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  apply hy0; ext v; obtain ⟨p⟩ := hconn u v
  rw [walk_neg_sign_of_adj_complex hadj_opp p, hu0, mul_zero]; rfl

private lemma neg_real_perron_spectrum_implies_bipartite_of_irreducible
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hnotcyc : ¬ G.IsRegularOfDegree 2) (hdeg : ∀ v : V, 2 ≤ G.degree v)
    (hmem : -((nonBacktrackingMatrix G ℝ).realSpectralRadius : ℂ) ∈
      spectrum ℂ (nonBacktrackingMatrix G ℂ)) : G.IsBipartite := by
  have hirred := nonBacktrackingMatrix_isIrreducible G hconn hnotcyc hdeg
  have : Nonempty V := hconn.nonempty
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have h2 : 2 ≤ G.degree v₀ := hdeg v₀
  rw [← G.card_neighborFinset_eq_degree] at h2
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v₀).card)
  have hnt : Nontrivial V := ⟨⟨v₀, w₀, G.ne_of_adj ((G.mem_neighborFinset v₀ w₀).mp hw₀)⟩⟩
  have : Nonempty G.Dart := nonempty_dart_of_connected hconn
  obtain ⟨r, wR, wL, hr_pos, hwR_pos, hwL_pos, hBwR, hwLB, _⟩ :=
    Matrix.exists_left_right_perron_eigenvectors hirred
  have hr_eq : (nonBacktrackingMatrix G ℝ).realSpectralRadius = r :=
    Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
      (nonBacktrackingMatrix_nonneg G ℝ) hwR_pos hBwR
  rw [hr_eq] at hmem
  obtain ⟨z, hz0, hBz⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hmem
  let B := nonBacktrackingMatrix G ℝ
  let absZ : G.Dart → ℝ := fun d ↦ ‖z d‖
  have hB_le : ∀ d₁ : G.Dart, r * absZ d₁ ≤ (B *ᵥ absZ) d₁ := fun d₁ ↦ by
    have hnorm : r * absZ d₁ = ‖(nonBacktrackingMatrix G ℂ *ᵥ z) d₁‖ := by
      rw [hBz]; simp [absZ, abs_of_pos hr_pos]
    rw [hnorm, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d₂ _ ↦ ?_)
    have h01 : nonBacktrackingMatrix G ℂ d₁ d₂ = ((B d₁ d₂ : ℝ) : ℂ) := by
      simp [B, nonBacktrackingMatrix_apply]; split_ifs <;> simp
    rw [h01, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (nonBacktrackingMatrix_nonneg G ℝ d₁ d₂)]
  have hdot0 : dotProduct wL (B *ᵥ absZ - r • absZ) = 0 := by
    rw [dotProduct_sub, Matrix.dotProduct_mulVec, hwLB, smul_dotProduct, dotProduct_smul, sub_self]
  have hterm0 : ∀ d₁ ∈ (Finset.univ : Finset G.Dart),
      wL d₁ * ((B *ᵥ absZ) d₁ - r * absZ d₁) = 0 := by
    refine (Finset.sum_eq_zero_iff_of_nonneg fun d₁ _ ↦ ?_).mp hdot0
    exact mul_nonneg (hwL_pos d₁).le (sub_nonneg.mpr (hB_le d₁))
  have hB_abs : B *ᵥ absZ = r • absZ := by
    ext d₁
    exact sub_eq_zero.mp ((mul_eq_zero.mp (hterm0 d₁ (Finset.mem_univ d₁))).resolve_left
      (hwL_pos d₁).ne')
  have habs_ne : absZ ≠ 0 := fun h0 ↦ hz0 (funext fun d ↦ norm_eq_zero.mp (congrFun h0 d))
  have habs_pos : ∀ d : G.Dart, 0 < absZ d :=
    hirred.pos_of_mulVec_eq_smul (fun d ↦ norm_nonneg _) habs_ne hB_abs
  let u : G.Dart → ℂ := fun d ↦ z d / (absZ d : ℂ)
  have hu_norm : ∀ d : G.Dart, ‖u d‖ = 1 := fun d ↦ by
    have hpos : absZ d ≠ 0 := (habs_pos d).ne'
    simp [u, absZ, div_self hpos]
  have hstep : ∀ d₁ d₂ : G.Dart, B d₁ d₂ = 1 → u d₂ = -u d₁ := by
    intro d₁ d₂ hB1
    have hsum_zero : ∑ d : G.Dart,
        B d₁ d * absZ d * (1 + (star (u d₁) * u d).re) = 0 := by
      have h1 : (∑ d : G.Dart, B d₁ d * absZ d * 1) = r * absZ d₁ := by
        simp_rw [mul_one]; exact congrFun hB_abs d₁
      have h2 : (∑ d : G.Dart, B d₁ d * absZ d * (star (u d₁) * u d).re) =
          -(r * absZ d₁) := by
        have hsumC : ∑ d : G.Dart, (B d₁ d : ℂ) * z d = (-r : ℂ) * z d₁ := by
          have hz1 := congrFun hBz d₁
          simp only [Matrix.mulVec, dotProduct, nonBacktrackingMatrix_apply, ite_mul, one_mul,
            zero_mul, Pi.smul_apply, smul_eq_mul] at hz1
          simp only [B, nonBacktrackingMatrix_apply, apply_ite ((↑) : ℝ → ℂ),
            Complex.ofReal_one, Complex.ofReal_zero, ite_mul, one_mul, zero_mul]
          exact hz1
        have hzu : z d₁ = (absZ d₁ : ℂ) * u d₁ := by
          have hne : (absZ d₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (habs_pos d₁).ne'
          simp [u, mul_div_cancel₀ _ hne]
        have hstar : star (u d₁) * u d₁ = 1 := by
          rw [Complex.star_def, Complex.conj_mul', hu_norm d₁]; simp
        have hre : (star (u d₁) * ∑ d : G.Dart, (B d₁ d : ℂ) * z d).re =
            -(r * absZ d₁) := by
          calc (star (u d₁) * ∑ d : G.Dart, (B d₁ d : ℂ) * z d).re
              = (star (u d₁) * ((-r : ℂ) * z d₁)).re := by rw [hsumC]
            _ = (star (u d₁) * ((-r : ℂ) * ((absZ d₁ : ℂ) * u d₁))).re := by rw [hzu]
            _ = (((-r : ℂ) * (absZ d₁ : ℂ)) * (star (u d₁) * u d₁)).re := by ring_nf
            _ = (((-r : ℂ) * (absZ d₁ : ℂ)) * 1).re := by rw [hstar]
            _ = -(r * absZ d₁) := by simp
        rw [← hre, Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        have hzd : z d = (absZ d : ℂ) * u d := by
          have hne : (absZ d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (habs_pos d).ne'
          simp [u, mul_div_cancel₀ _ hne]
        rw [hzd]
        have hmul : star (u d₁) * ((B d₁ d : ℂ) * ((absZ d : ℂ) * u d)) =
            ((B d₁ d * absZ d : ℝ) : ℂ) * (star (u d₁) * u d) := by push_cast; ring
        rw [hmul, Complex.re_ofReal_mul]
      calc ∑ d : G.Dart, B d₁ d * absZ d * (1 + (star (u d₁) * u d).re)
          = (∑ d : G.Dart, B d₁ d * absZ d * 1) +
              ∑ d : G.Dart, B d₁ d * absZ d * (star (u d₁) * u d).re := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun d _ ↦ by ring
        _ = r * absZ d₁ + -(r * absZ d₁) := by rw [h1, h2]
        _ = 0 := add_neg_cancel _
    have hnn : ∀ d ∈ (Finset.univ : Finset G.Dart),
        0 ≤ B d₁ d * absZ d * (1 + (star (u d₁) * u d).re) := fun d _ ↦ by
      refine mul_nonneg (mul_nonneg (nonBacktrackingMatrix_nonneg G ℝ d₁ d) (habs_pos d).le) ?_
      have hnorm_prod : ‖star (u d₁) * u d‖ = 1 := by
        rw [norm_mul, norm_star, hu_norm d₁, hu_norm d, mul_one]
      have hre_ge : -(1 : ℝ) ≤ (star (u d₁) * u d).re := by
        have h1 := Complex.re_le_norm (-(star (u d₁) * u d))
        rw [Complex.neg_re, norm_neg, hnorm_prod] at h1
        linarith
      linarith
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_zero d₂ (Finset.mem_univ d₂)
    rw [hB1, one_mul] at h0
    have hre1 : (star (u d₁) * u d₂).re = -1 := by
      have h2 := (mul_eq_zero.mp h0).resolve_left (habs_pos d₂).ne'
      linarith
    have him0 : (star (u d₁) * u d₂).im = 0 := by
      have hnormSq : ‖star (u d₁) * u d₂‖ ^ 2 = 1 := by
        rw [norm_mul, norm_star, hu_norm d₁, hu_norm d₂]; norm_num
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre1] at hnormSq
      nlinarith
    have hprod : star (u d₁) * u d₂ = -1 := Complex.ext hre1 (by simpa using him0)
    have hstar : u d₁ * star (u d₁) = 1 := by
      rw [Complex.star_def, mul_comm, Complex.conj_mul', hu_norm d₁]; simp
    calc u d₂ = (u d₁ * star (u d₁)) * u d₂ := by rw [hstar, one_mul]
      _ = u d₁ * (star (u d₁) * u d₂) := mul_assoc _ _ _
      _ = u d₁ * (-1) := by rw [hprod]
      _ = -u d₁ := mul_neg_one _
  by_contra hnotbip
  obtain ⟨v, c, hc, hodd⟩ :=
    not_not.mp ((SimpleGraph.isBipartite_iff_not_exists_odd_isCycle (G := G)).not.mp hnotbip)
  have hcnil : ¬ c.Nil := by
    intro h; cases h; have := hc.three_le_length; simp at this
  have hdnil : c.darts ≠ [] := Walk.darts_eq_nil.not.mpr hcnil
  have hnb : ∀ (a b : V) (p : G.Walk a b), p.IsPath →
      List.IsChain (fun d₁ d₂ : G.Dart ↦ B d₁ d₂ = 1) p.darts := by
    intro a b p
    induction p with
    | nil => intro _; exact .nil
    | @cons a w b h₁ q ih =>
      intro hq
      cases q with
      | nil => exact .singleton _
      | @cons _ w₂ _ h₂ q' =>
        have hne : a ≠ w₂ := fun heq ↦ ((Walk.cons_isPath_iff h₁ _).mp hq).2 (by simp [heq])
        have hB1 : B ⟨(a, w), h₁⟩ ⟨(w, w₂), h₂⟩ = 1 := by
          simp [B, nonBacktrackingMatrix_apply, hne]
        exact .cons_cons hB1 (ih hq.of_cons)
  have hchain : List.IsChain (fun d₁ d₂ : G.Dart ↦ B d₁ d₂ = 1) c.darts := by
    rcases Walk.not_nil_iff.mp hcnil with ⟨v₁, h₁, q, hcq⟩
    cases hq_cases : q with
    | nil =>
      exfalso; have := hc.three_le_length; rw [hcq, hq_cases] at this; simp at this
    | @cons _ v₂ _ h₂ q' =>
      have htail : (Walk.cons h₂ q').IsPath := by
        have := hc.isPath_tail; rwa [hcq, hq_cases] at this
      have hne : v ≠ v₂ := fun heq ↦ by
        have hlen : 3 ≤ c.length := hc.three_le_length
        have hget : c.getVert 2 = v := by rw [hcq, hq_cases]; simpa using heq.symm
        have h0 := (hc.getVert_endpoint_iff (by omega)).mp hget
        omega
      have hB1 : B ⟨(v, v₁), h₁⟩ ⟨(v₁, v₂), h₂⟩ = 1 := by
        simp [B, nonBacktrackingMatrix_apply, hne]
      rw [hcq, hq_cases]
      exact .cons_cons hB1 (hnb _ _ _ htail)
  have hwrap : B (c.lastDart hcnil) (c.firstDart hcnil) = 1 := by
    have hlen : 3 ≤ c.length := hc.three_le_length
    have hne : c.penultimate ≠ c.snd := by
      have hlast_fst : c.penultimate = c.getVert (c.length - 1) := rfl
      have hfirst_snd : c.snd = c.getVert 1 := by
        rcases Walk.not_nil_iff.mp hcnil with ⟨_, _, _, hcq⟩
        rw [hcq]
      rw [hlast_fst, hfirst_snd]
      intro heq
      have hinj := hc.getVert_injOn' (show c.length - 1 ≤ c.length - 1 by rfl)
        (show 1 ≤ c.length - 1 by omega) heq
      omega
    simp [B, nonBacktrackingMatrix_apply, hne]
  have hchain_u : ∀ (l : List G.Dart) (d₀ : G.Dart),
      List.IsChain (fun d₁ d₂ ↦ B d₁ d₂ = 1) (d₀ :: l) →
      u ((d₀ :: l).getLast (List.cons_ne_nil _ _)) = (-1 : ℂ) ^ l.length * u d₀ := by
    intro l
    induction l with
    | nil => intro d₀ _; simp
    | cons d₁ l' ih =>
      intro d₀ hch
      have h1 : B d₀ d₁ = 1 := (List.isChain_cons_cons.mp hch).1
      have h2 := (List.isChain_cons_cons.mp hch).2
      rw [List.getLast_cons (List.cons_ne_nil _ _), ih d₁ h2, hstep d₀ d₁ h1]
      simp [pow_succ]
  cases hd : c.darts with
  | nil => exact absurd hd hdnil
  | cons d₀ ds =>
    have hhead : d₀ = c.firstDart hcnil := by
      rw [← Walk.head_darts_eq_firstDart hdnil]; simp [hd]
    have hlast : (d₀ :: ds).getLast (List.cons_ne_nil _ _) = c.lastDart hcnil := by
      rw [← Walk.getLast_darts_eq_lastDart hdnil]; simp [hd]
    have hlast_u := hchain_u ds d₀ (hd ▸ hchain)
    have hwrap_u := hstep (c.lastDart hcnil) (c.firstDart hcnil) hwrap
    have hlen_ds : ds.length + 1 = c.length := by
      have := Walk.length_darts c; rw [hd, List.length_cons] at this; exact this
    rw [hlast, hhead] at hlast_u
    rw [hlast_u, ← hhead] at hwrap_u
    have hneg_pow : (-1 : ℂ) ^ (ds.length + 1) = -1 := by rw [hlen_ds]; exact hodd.neg_one_pow
    have hcontra : u d₀ = -u d₀ := by
      calc u d₀ = -((-1 : ℂ) ^ ds.length * u d₀) := hwrap_u
        _ = (-1 : ℂ) ^ (ds.length + 1) * u d₀ := by rw [pow_succ]; ring
        _ = -u d₀ := by rw [hneg_pow, neg_one_mul]
    have hu0 : u d₀ = 0 := by
      have h2 : (2 : ℂ) * u d₀ = 0 := by linear_combination hcontra
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have hn1 := hu_norm d₀
    rw [hu0, norm_zero] at hn1
    norm_num at hn1

private lemma isBipartite_of_neg_realSpectralRadius_mem_spectrum_nonBacktrackingMatrix
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hmem : -((nonBacktrackingMatrix G ℝ).realSpectralRadius : ℂ) ∈
      spectrum ℂ (nonBacktrackingMatrix G ℂ)) : G.IsBipartite := by
  by_cases hacyc : G.IsAcyclic
  · exact (⟨hconn, hacyc⟩ : G.IsTree).isBipartite
  · obtain ⟨S, k, hS_ne, hS_conn, _, hS_deg, hS_bip, _, hC, hrad⟩ :=
      exists_core_induce_charpoly G hconn hacyc
    let G' := G.induce (S : Set V)
    have : Nonempty (S : Set V) := hS_ne.to_subtype
    have hr1 : 1 ≤ (nonBacktrackingMatrix G' ℝ).realSpectralRadius :=
      realSpectralRadius_ge_one_of_two_le_degree G' hS_conn hS_deg
    have hmem' : -((nonBacktrackingMatrix G' ℝ).realSpectralRadius : ℂ) ∈
        spectrum ℂ (nonBacktrackingMatrix G' ℂ) := by
      rw [hrad] at hmem
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hC,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, mul_eq_zero] at hmem
      have hne0 : -((nonBacktrackingMatrix G' ℝ).realSpectralRadius : ℂ) ≠ 0 := fun h0 ↦ by
        have h' : (nonBacktrackingMatrix G' ℝ).realSpectralRadius = 0 :=
          Complex.ofReal_injective (neg_eq_zero.mp h0)
        linarith
      exact Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
        (hmem.resolve_left (pow_ne_zero _ hne0))
    rw [hS_bip]
    by_cases hreg2 : G'.IsRegularOfDegree 2
    · obtain ⟨n, hn, ⟨e⟩⟩ :=
        (isRegularOfDegree_two_iff_exists_iso_cycleGraph G' hS_conn).mp hreg2
      have hnt' : Nontrivial (S : Set V) := Fintype.one_lt_card_iff_nontrivial.mp (by
        rw [Fintype.card_congr e.toEquiv, Fintype.card_fin]; omega)
      have hr_eq1 : (nonBacktrackingMatrix G' ℝ).realSpectralRadius = 1 := by
        rw [realSpectralRadius_nonBacktrackingMatrix_eq_sub_one_of_isRegularOfDegree
          G' hS_conn hreg2]; norm_num
      rw [hr_eq1, Complex.ofReal_one, Matrix.mem_spectrum_iff_isRoot_charpoly,
        Polynomial.IsRoot.def,
        ← Matrix.charpoly_reindex (isoDartEquiv e), reindex_nonBacktrackingMatrix ℂ e,
        charpoly_nonBacktrackingMatrix_cycleGraph ℂ hn] at hmem'
      have hev : ((-1 : ℂ) ^ n - 1) ^ 2 = 0 := by simpa using hmem'
      have hpow : (-1 : ℂ) ^ n = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hev)
      have heven : Even n := by
        rcases Nat.even_or_odd n with hev | hodd
        · exact hev
        · rw [hodd.neg_one_pow] at hpow; norm_num at hpow
      have hcyc_bip : (cycleGraph n).IsBipartite := SimpleGraph.IsBipartite.cycleGraph_of_even heven
      obtain ⟨c⟩ := hcyc_bip
      exact ⟨c.comp e.toHom⟩
    · exact neg_real_perron_spectrum_implies_bipartite_of_irreducible G' hS_conn hreg2 hS_deg hmem'

/-- **Theorem 5.9 (`\label{b-bipartite}`, general connected form)**: for any connected finite
simple graph `G`, bipartiteness, multiplicity-symmetry and set-symmetry of `σ(K)`,
multiplicity-symmetry and set-symmetry of `σ(B)`, `-ρ(K) ∈ σ(K)`, and `-1 ∈ σ(K)` are all
equivalent. -/
theorem tfae_isBipartite_nonBacktracking_ihara {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    List.TFAE
      [ G.IsBipartite,
        ∀ μ : ℂ, (iharaMatrix G ℂ).charpoly.rootMultiplicity μ =
          (iharaMatrix G ℂ).charpoly.rootMultiplicity (-μ),
        ∀ μ : ℂ, μ ∈ spectrum ℂ (iharaMatrix G ℂ) ↔ -μ ∈ spectrum ℂ (iharaMatrix G ℂ),
        ∀ μ : ℂ, (nonBacktrackingMatrix G ℂ).charpoly.rootMultiplicity μ =
          (nonBacktrackingMatrix G ℂ).charpoly.rootMultiplicity (-μ),
        ∀ μ : ℂ, μ ∈ spectrum ℂ (nonBacktrackingMatrix G ℂ) ↔
          -μ ∈ spectrum ℂ (nonBacktrackingMatrix G ℂ),
        -((iharaMatrix G ℝ).realSpectralRadius : ℂ) ∈ spectrum ℂ (iharaMatrix G ℂ),
        (-1 : ℂ) ∈ spectrum ℂ (iharaMatrix G ℂ) ] := by
  have : Nonempty V := hconn.nonempty
  have h12 : G.IsBipartite → ∀ μ : ℂ,
      (iharaMatrix G ℂ).charpoly.rootMultiplicity μ =
        (iharaMatrix G ℂ).charpoly.rootMultiplicity (-μ) := fun hbip μ ↦ by
    obtain ⟨U, hUU, hconj⟩ := conj_neg_iharaMatrix_of_isBipartite G hbip
    exact rootMultiplicity_symm_of_conj_neg (iharaMatrix G ℂ) U hUU hconj μ
  have h23 : (∀ μ : ℂ, (iharaMatrix G ℂ).charpoly.rootMultiplicity μ =
      (iharaMatrix G ℂ).charpoly.rootMultiplicity (-μ)) →
      (∀ μ : ℂ, μ ∈ spectrum ℂ (iharaMatrix G ℂ) ↔
        -μ ∈ spectrum ℂ (iharaMatrix G ℂ)) := fun h μ ↦ by
    simp only [Matrix.mem_spectrum_iff_isRoot_charpoly,
      ← Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic _).ne_zero, h μ]
  have h37 : (∀ μ : ℂ, μ ∈ spectrum ℂ (iharaMatrix G ℂ) ↔
      -μ ∈ spectrum ℂ (iharaMatrix G ℂ)) →
      (-1 : ℂ) ∈ spectrum ℂ (iharaMatrix G ℂ) := fun h ↦
    (h 1).mp (one_mem_spectrum_iharaMatrix G ℂ)
  have h71 : (-1 : ℂ) ∈ spectrum ℂ (iharaMatrix G ℂ) → G.IsBipartite :=
    isBipartite_of_neg_one_mem_spectrum_iharaMatrix G hconn
  have h14 : G.IsBipartite → ∀ μ : ℂ,
      (nonBacktrackingMatrix G ℂ).charpoly.rootMultiplicity μ =
        (nonBacktrackingMatrix G ℂ).charpoly.rootMultiplicity (-μ) := fun hbip μ ↦ by
    obtain ⟨U, hUU, hconj⟩ := conj_neg_nonBacktrackingMatrix_of_isBipartite G hbip
    exact rootMultiplicity_symm_of_conj_neg (nonBacktrackingMatrix G ℂ) U hUU hconj μ
  have h45 : (∀ μ : ℂ, (nonBacktrackingMatrix G ℂ).charpoly.rootMultiplicity μ =
      (nonBacktrackingMatrix G ℂ).charpoly.rootMultiplicity (-μ)) →
      (∀ μ : ℂ, μ ∈ spectrum ℂ (nonBacktrackingMatrix G ℂ) ↔
        -μ ∈ spectrum ℂ (nonBacktrackingMatrix G ℂ)) := fun h μ ↦ by
    simp only [Matrix.mem_spectrum_iff_isRoot_charpoly,
      ← Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic _).ne_zero, h μ]
  have h36 : (∀ μ : ℂ, μ ∈ spectrum ℂ (iharaMatrix G ℂ) ↔
      -μ ∈ spectrum ℂ (iharaMatrix G ℂ)) →
      -((iharaMatrix G ℝ).realSpectralRadius : ℂ) ∈ spectrum ℂ (iharaMatrix G ℂ) := fun h ↦
    (h _).mp (realSpectralRadius_iharaMatrix_mem_spectrum_complex G hconn)
  have h61 : -((iharaMatrix G ℝ).realSpectralRadius : ℂ) ∈ spectrum ℂ (iharaMatrix G ℂ) →
      G.IsBipartite := by
    intro hmem
    by_cases hacyc : G.IsAcyclic
    · exact (⟨hconn, hacyc⟩ : G.IsTree).isBipartite
    · have h3 : 3 ≤ Fintype.card V := SimpleGraph.three_le_card_of_not_isAcyclic hacyc
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      have hle := card_le_card_edgeFinset_add_one_of_connected G hconn
      have hne : Fintype.card V ≠ #G.edgeFinset + 1 := fun heq ↦ hacyc
        ((SimpleGraph.isTree_iff_connected_and_card).mpr ⟨hconn, by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← G.edgeFinset_card]
          exact heq.symm⟩).isAcyclic
      have hB_mem : -((nonBacktrackingMatrix G ℝ).realSpectralRadius : ℂ) ∈
          spectrum ℂ (nonBacktrackingMatrix G ℂ) := by
        rw [← realSpectralRadius_iharaMatrix_eq_nonBacktrackingMatrix G (by omega)]
        exact spectrum_iharaMatrix_subset_spectrum_nonBacktrackingMatrix G ℂ (by omega) hmem
      exact isBipartite_of_neg_realSpectralRadius_mem_spectrum_nonBacktrackingMatrix G hconn hB_mem
  have h51 : (∀ μ : ℂ, μ ∈ spectrum ℂ (nonBacktrackingMatrix G ℂ) ↔
      -μ ∈ spectrum ℂ (nonBacktrackingMatrix G ℂ)) → G.IsBipartite := by
    intro hB
    by_cases hnt : Nontrivial V
    · exact isBipartite_of_neg_realSpectralRadius_mem_spectrum_nonBacktrackingMatrix G hconn
        ((hB _).mp (realSpectralRadius_nonBacktrackingMatrix_mem_spectrum_complex G hconn))
    · rw [not_nontrivial_iff_subsingleton] at hnt
      have hbot : G = ⊥ := Subsingleton.elim G ⊥
      subst hbot; exact SimpleGraph.IsBipartite.bot V
  tfae_have 1 → 2 := h12
  tfae_have 2 → 3 := h23
  tfae_have 3 → 6 := h36
  tfae_have 6 → 1 := h61
  tfae_have 3 → 7 := h37
  tfae_have 7 → 1 := h71
  tfae_have 1 → 4 := h14
  tfae_have 4 → 5 := h45
  tfae_have 5 → 1 := h51
  tfae_finish

/-- **Theorem 5.9 (`\label{b-bipartite}`, full 6-part equivalence with `(v)`)**: for any connected
finite simple graph `G` on a nontrivial vertex type `V` (at least one edge), the six items of
Theorem 5.9 (including multiplicity- and set-symmetry of `σ(K)` and `σ(B)`, `-ρ(K) ∈ σ(K)`,
`-ρ(B) ∈ σ(B)`, and `-1 ∈ σ(K)`) are all equivalent. -/
theorem tfae_isBipartite_nonBacktracking_ihara_of_nontrivial {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    List.TFAE
      [ G.IsBipartite,
        ∀ μ : ℂ, (iharaMatrix G ℂ).charpoly.rootMultiplicity μ =
          (iharaMatrix G ℂ).charpoly.rootMultiplicity (-μ),
        ∀ μ : ℂ, μ ∈ spectrum ℂ (iharaMatrix G ℂ) ↔ -μ ∈ spectrum ℂ (iharaMatrix G ℂ),
        ∀ μ : ℂ, (nonBacktrackingMatrix G ℂ).charpoly.rootMultiplicity μ =
          (nonBacktrackingMatrix G ℂ).charpoly.rootMultiplicity (-μ),
        ∀ μ : ℂ, μ ∈ spectrum ℂ (nonBacktrackingMatrix G ℂ) ↔
          -μ ∈ spectrum ℂ (nonBacktrackingMatrix G ℂ),
        -((iharaMatrix G ℝ).realSpectralRadius : ℂ) ∈ spectrum ℂ (iharaMatrix G ℂ),
        -((nonBacktrackingMatrix G ℝ).realSpectralRadius : ℂ) ∈
          spectrum ℂ (nonBacktrackingMatrix G ℂ),
        (-1 : ℂ) ∈ spectrum ℂ (iharaMatrix G ℂ) ] := by
  have hbase := tfae_isBipartite_nonBacktracking_ihara G hconn
  tfae_have 1 ↔ 2 := hbase.out 1 2
  tfae_have 1 ↔ 3 := hbase.out 1 3
  tfae_have 1 ↔ 4 := hbase.out 1 4
  tfae_have 1 ↔ 5 := hbase.out 1 5
  tfae_have 1 ↔ 6 := hbase.out 1 6
  tfae_have 1 ↔ 8 := hbase.out 1 7
  tfae_have 5 → 7 := fun hB ↦
    (hB _).mp (realSpectralRadius_nonBacktrackingMatrix_mem_spectrum_complex G hconn)
  tfae_have 7 → 1 :=
    isBipartite_of_neg_realSpectralRadius_mem_spectrum_nonBacktrackingMatrix G hconn
  tfae_finish

/-- **Theorem 5.9 `(i) ↔ (vi)`**: a connected finite graph `G` is bipartite if and only if
`-1 ∈ spectrum ℂ (iharaMatrix G ℂ)`. -/
theorem isBipartite_iff_neg_one_mem_spectrum_iharaMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    G.IsBipartite ↔ (-1 : ℂ) ∈ spectrum ℂ (iharaMatrix G ℂ) :=
  (tfae_isBipartite_nonBacktracking_ihara G hconn).out 1 7

/-- **Theorem 5.9 `(i) ↔ (iii)`**: a connected finite graph `G` is bipartite if and only if
`spectrum ℂ (nonBacktrackingMatrix G ℂ)` is symmetric under negation. -/
theorem isBipartite_iff_spectrum_nonBacktrackingMatrix_symm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    G.IsBipartite ↔
      ∀ μ : ℂ, μ ∈ spectrum ℂ (nonBacktrackingMatrix G ℂ) ↔
        -μ ∈ spectrum ℂ (nonBacktrackingMatrix G ℂ) :=
  (tfae_isBipartite_nonBacktracking_ihara G hconn).out 1 5

/-- **Theorem 5.9 `(i) ↔ (ii)`**: a connected finite graph `G` is bipartite if and only if
`spectrum ℂ (iharaMatrix G ℂ)` is symmetric under negation. -/
theorem isBipartite_iff_spectrum_iharaMatrix_symm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    G.IsBipartite ↔
      ∀ μ : ℂ, μ ∈ spectrum ℂ (iharaMatrix G ℂ) ↔ -μ ∈ spectrum ℂ (iharaMatrix G ℂ) :=
  (tfae_isBipartite_nonBacktracking_ihara G hconn).out 1 3

/-- **Theorem 5.9 `(i) ↔ (v)`**: for any connected finite graph `G` on a nontrivial vertex type `V`,
`G` is bipartite if and only if `-(ρ(B) : ℂ) ∈ spectrum ℂ (nonBacktrackingMatrix G ℂ)`. -/
theorem isBipartite_iff_neg_realSpectralRadius_mem_spectrum_nonBacktracking
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    G.IsBipartite ↔
      -((nonBacktrackingMatrix G ℝ).realSpectralRadius : ℂ) ∈
        spectrum ℂ (nonBacktrackingMatrix G ℂ) :=
  (tfae_isBipartite_nonBacktracking_ihara_of_nontrivial G hconn).out 1 7

/-- Boundary note for `K₁`: `(⊥ : SimpleGraph (Fin 1))` is connected and bipartite, yet `(v)`
fails vacuously because `(nonBacktrackingMatrix (⊥ : SimpleGraph (Fin 1)) ℂ).Dart` is empty. -/
theorem neg_realSpectralRadius_notMem_spectrum_nonBacktracking_bot_fin_one :
    -((nonBacktrackingMatrix (⊥ : SimpleGraph (Fin 1)) ℝ).realSpectralRadius : ℂ) ∉
      spectrum ℂ (nonBacktrackingMatrix (⊥ : SimpleGraph (Fin 1)) ℂ) := by
  have : IsEmpty (⊥ : SimpleGraph (Fin 1)).Dart :=
    ⟨fun d ↦ (⊥ : SimpleGraph (Fin 1)).ne_of_adj d.adj
      ((Fin.eq_zero d.fst).trans (Fin.eq_zero d.snd).symm)⟩
  intro hmem
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_isEmpty] at hmem
  simp at hmem

end Theorem59

/-! ### 3. Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- Decidable adjacency relation for `completeBipartiteGraph`. -/
scoped instance instDecidableRelCompleteBipartiteGraphAdj {V W : Type*} :
    DecidableRel (completeBipartiteGraph V W).Adj := fun v w ↦
  inferInstanceAs (Decidable (v.isLeft ∧ w.isRight ∨ v.isRight ∧ w.isLeft))

private lemma connected_diamondGraph : SimpleGraph.diamondGraph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨1, fun v ↦ ?_⟩
  fin_cases v
  · exact Adj.reachable (by decide)
  · exact Reachable.refl 1
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)

/-- Non-vacuity witness on the irregular non-bipartite diamond graph (`K₄ - e`): satisfies all
joint hypotheses of Proposition 2.3, Proposition 5.1, Theorem 5.4, Proposition 5.5, Lemma 5.6,
Theorem 5.7, and Theorems 5.8–5.9, with `1 < ρ(B)` and `-1 ∉ σ(K)`. -/
theorem diamondGraph_witness :
    SimpleGraph.diamondGraph.Connected ∧ ¬SimpleGraph.diamondGraph.IsBipartite ∧
      ¬SimpleGraph.diamondGraph.IsRegularOfDegree 2 ∧
      2 ≤ SimpleGraph.diamondGraph.minDegree ∧
      SimpleGraph.diamondGraph.maxDegree = 3 ∧
      (nonBacktrackingMatrix SimpleGraph.diamondGraph ℝ).IsIrreducible ∧
      1 < (nonBacktrackingMatrix SimpleGraph.diamondGraph ℝ).realSpectralRadius ∧
      (-1 : ℂ) ∉ spectrum ℂ (iharaMatrix SimpleGraph.diamondGraph ℂ) := by
  have hconn := connected_diamondGraph
  have hnotbip : ¬SimpleGraph.diamondGraph.IsBipartite := by
    intro hbip
    have heven := SimpleGraph.isBipartite_iff_forall_walk_even.mp hbip
    let w : SimpleGraph.diamondGraph.Walk 0 0 :=
      .cons (by decide : SimpleGraph.diamondGraph.Adj 0 1)
        (.cons (by decide : SimpleGraph.diamondGraph.Adj 1 2)
          (.cons (by decide : SimpleGraph.diamondGraph.Adj 2 0) .nil))
    have h3 : Even w.length := heven 0 w
    have hlen : w.length = 3 := rfl
    rw [hlen] at h3
    exact absurd h3 (by decide)
  have hnotreg2 : ¬SimpleGraph.diamondGraph.IsRegularOfDegree 2 := by
    intro hreg
    have hdeg : SimpleGraph.diamondGraph.degree 1 = 2 := hreg.degree_eq 1
    have h3 : SimpleGraph.diamondGraph.degree 1 = 3 := by decide
    omega
  have hmin : 2 ≤ SimpleGraph.diamondGraph.minDegree := by
    apply SimpleGraph.diamondGraph.le_minDegree_of_forall_le_degree
    intro v; fin_cases v <;> decide
  have hmax : SimpleGraph.diamondGraph.maxDegree = 3 := by
    refine le_antisymm
      (SimpleGraph.diamondGraph.maxDegree_le_of_forall_degree_le _ fun v ↦ ?_) ?_
    · fin_cases v <;> decide
    · rw [← show SimpleGraph.diamondGraph.degree 1 = 3 by decide]
      exact SimpleGraph.diamondGraph.degree_le_maxDegree 1
  have hirred := nonBacktrackingMatrix_isIrreducible_of_minDegree
    SimpleGraph.diamondGraph hconn hnotreg2 hmin
  have hgt1 := one_lt_realSpectralRadius_nonBacktrackingMatrix
    SimpleGraph.diamondGraph hconn hnotreg2 hmin
  have hnmem : (-1 : ℂ) ∉ spectrum ℂ (iharaMatrix SimpleGraph.diamondGraph ℂ) := by
    rw [← isBipartite_iff_neg_one_mem_spectrum_iharaMatrix SimpleGraph.diamondGraph hconn]
    exact hnotbip
  exact ⟨hconn, hnotbip, hnotreg2, hmin, hmax, hirred, hgt1, hnmem⟩

/-- Non-vacuity witness on the irregular connected bipartite graph `K_{2,3}` (`d_min = 2`,
`d_max = 3`): satisfies all joint hypotheses of Proposition 2.3, Proposition 5.1, Theorem 5.4,
Proposition 5.5, Lemma 5.6, Theorem 5.7, and Theorems 5.8–5.9, and realizes all conclusions
`-1 ∈ σ(K)`, `-(ρ(B) : ℂ) ∈ σ(B)`, and `-ρ(A) ∈ σ(A)`. -/
theorem completeBipartiteGraph_two_three_witness :
    (completeBipartiteGraph (Fin 2) (Fin 3)).Connected ∧
      (completeBipartiteGraph (Fin 2) (Fin 3)).IsBipartite ∧
      ¬(completeBipartiteGraph (Fin 2) (Fin 3)).IsRegularOfDegree 2 ∧
      2 ≤ (completeBipartiteGraph (Fin 2) (Fin 3)).minDegree ∧
      1 < (nonBacktrackingMatrix (completeBipartiteGraph (Fin 2) (Fin 3)) ℝ).realSpectralRadius ∧
      (-1 : ℂ) ∈ spectrum ℂ (iharaMatrix (completeBipartiteGraph (Fin 2) (Fin 3)) ℂ) ∧
      -((nonBacktrackingMatrix (completeBipartiteGraph (Fin 2) (Fin 3)) ℝ).realSpectralRadius : ℂ) ∈
        spectrum ℂ (nonBacktrackingMatrix (completeBipartiteGraph (Fin 2) (Fin 3)) ℂ) ∧
      -(completeBipartiteGraph (Fin 2) (Fin 3)).adjSpectralRadius ∈
        spectrum ℝ ((completeBipartiteGraph (Fin 2) (Fin 3)).adjMatrix ℝ) := by
  have hconn : (completeBipartiteGraph (Fin 2) (Fin 3)).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨Sum.inl 0, ?_⟩
    rintro (i | j)
    · exact (Adj.reachable (show (completeBipartiteGraph (Fin 2) (Fin 3)).Adj
          (Sum.inl 0) (Sum.inr 0) by simp)).trans
        (Adj.reachable (show (completeBipartiteGraph (Fin 2) (Fin 3)).Adj
          (Sum.inr 0) (Sum.inl i) by simp))
    · exact Adj.reachable (show (completeBipartiteGraph (Fin 2) (Fin 3)).Adj
        (Sum.inl 0) (Sum.inr j) by simp)
  have hbip : (completeBipartiteGraph (Fin 2) (Fin 3)).IsBipartite :=
    SimpleGraph.IsBipartite.completeBipartiteGraph _ _
  have hnotreg2 : ¬(completeBipartiteGraph (Fin 2) (Fin 3)).IsRegularOfDegree 2 := by
    intro hreg
    have hdeg := hreg.degree_eq (Sum.inl 0)
    have h3 : (completeBipartiteGraph (Fin 2) (Fin 3)).degree (Sum.inl 0) = 3 := by decide
    omega
  have hmin : 2 ≤ (completeBipartiteGraph (Fin 2) (Fin 3)).minDegree := by
    apply (completeBipartiteGraph (Fin 2) (Fin 3)).le_minDegree_of_forall_le_degree
    rintro (i | j)
    · fin_cases i <;> decide
    · fin_cases j <;> decide
  have hgt1 := one_lt_realSpectralRadius_nonBacktrackingMatrix
    (completeBipartiteGraph (Fin 2) (Fin 3)) hconn hnotreg2 hmin
  have hn1 := (isBipartite_iff_neg_one_mem_spectrum_iharaMatrix
    (completeBipartiteGraph (Fin 2) (Fin 3)) hconn).mp hbip
  have hBneg := (isBipartite_iff_neg_realSpectralRadius_mem_spectrum_nonBacktracking
    (completeBipartiteGraph (Fin 2) (Fin 3)) hconn).mp hbip
  have hAneg := (isBipartite_iff_neg_adjSpectralRadius_mem_spectrum
    (completeBipartiteGraph (Fin 2) (Fin 3)) hconn).mp hbip
  exact ⟨hconn, hbip, hnotreg2, hmin, hgt1, hn1, hBneg, hAneg⟩

/-- Non-vacuity witness for Corollary 5.9.1 on the 4-vertex star tree `K_{1,3}` (`3` leaves,
`0, 1, -1 ∈ σ(K)`, `3 ≤ rootMultiplicity 0 = 6`). -/
theorem starThree_tree_witness :
    (completeBipartiteGraph (Fin 1) (Fin 3)).IsTree ∧
      #{v : Fin 1 ⊕ Fin 3 | (completeBipartiteGraph (Fin 1) (Fin 3)).degree v = 1} = 3 ∧
      (0 : ℂ) ∈ spectrum ℂ (iharaMatrix (completeBipartiteGraph (Fin 1) (Fin 3)) ℂ) ∧
      (1 : ℂ) ∈ spectrum ℂ (iharaMatrix (completeBipartiteGraph (Fin 1) (Fin 3)) ℂ) ∧
      (-1 : ℂ) ∈ spectrum ℂ (iharaMatrix (completeBipartiteGraph (Fin 1) (Fin 3)) ℂ) ∧
      (iharaMatrix (completeBipartiteGraph (Fin 1) (Fin 3)) ℂ).charpoly.rootMultiplicity 0 =
        6 := by
  have hconn : (completeBipartiteGraph (Fin 1) (Fin 3)).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨Sum.inl 0, ?_⟩
    rintro (i | j)
    · rw [Fin.eq_zero i]
    · exact Adj.reachable (by simp)
  have hT : (completeBipartiteGraph (Fin 1) (Fin 3)).IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    have hsum : ∑ v : Fin 1 ⊕ Fin 3, (completeBipartiteGraph (Fin 1) (Fin 3)).degree v =
        2 * #(completeBipartiteGraph (Fin 1) (Fin 3)).edgeFinset :=
      (completeBipartiteGraph (Fin 1) (Fin 3)).sum_degrees_eq_twice_card_edges
    have hdeg_sum :
        ∑ v : Fin 1 ⊕ Fin 3, (completeBipartiteGraph (Fin 1) (Fin 3)).degree v = 6 := by decide
    have hcardV : Fintype.card (Fin 1 ⊕ Fin 3) = 4 := by decide
    omega
  have hleaves :
      #{v : Fin 1 ⊕ Fin 3 | (completeBipartiteGraph (Fin 1) (Fin 3)).degree v = 1} = 3 := by
    decide
  have h0 := zero_mem_spectrum_iharaMatrix_of_isTree
    (completeBipartiteGraph (Fin 1) (Fin 3)) hT ℂ
  have h1 := one_mem_spectrum_iharaMatrix_of_isTree
    (completeBipartiteGraph (Fin 1) (Fin 3)) hT ℂ
  have hn1 := neg_one_mem_spectrum_iharaMatrix_of_isTree
    (completeBipartiteGraph (Fin 1) (Fin 3)) hT ℂ
  have hmult :
      (iharaMatrix (completeBipartiteGraph (Fin 1) (Fin 3)) ℂ).charpoly.rootMultiplicity 0 =
        6 := by
    rw [rootMultiplicity_zero_charpoly_iharaMatrix_of_isTree
      (completeBipartiteGraph (Fin 1) (Fin 3)) hT ℂ]
    decide
  exact ⟨hT, hleaves, h0, h1, hn1, hmult⟩

/-- Non-vacuity witness on `completeGraph (Fin 4)` verifying joint hypotheses of Theorem 4.1
(`exists_unitary_blockDiagonal_nonBacktrackingMatrix`) on a connected `3`-regular graph. -/
theorem completeGraph_four_lubetzkyPeres_witness :
    (completeGraph (Fin 4)).Connected ∧ (completeGraph (Fin 4)).IsRegularOfDegree 3 ∧
      ∃ (U : Matrix (completeGraph (Fin 4)).Dart (completeGraph (Fin 4)).Dart ℂ)
        (e : (completeGraph (Fin 4)).Dart ≃ Unit ⊕ (Fin 3 × Fin 2) ⊕ Fin 3 ⊕ Fin 2)
        (θ θ' α : Fin 3 → ℂ),
        U ∈ Matrix.unitaryGroup (completeGraph (Fin 4)).Dart ℂ ∧
          (Uᴴ * nonBacktrackingMatrix (completeGraph (Fin 4)) ℂ * U).reindex e e =
            lubetzkyPeresBlockMatrix 3 θ θ' α := by
  have hconn : (completeGraph (Fin 4)).Connected := SimpleGraph.connected_top
  have hreg : (completeGraph (Fin 4)).IsRegularOfDegree 3 := IsRegularOfDegree.top (V := Fin 4)
  obtain ⟨U, e, θ, θ', α, hU, hblk, _⟩ :=
    exists_unitary_blockDiagonal_nonBacktrackingMatrix (completeGraph (Fin 4)) hconn hreg le_rfl
  have hE : #(completeGraph (Fin 4)).edgeFinset = 6 := by decide
  let ePos := finCongr (by rw [hE, Fintype.card_fin] :
    #(completeGraph (Fin 4)).edgeFinset - Fintype.card (Fin 4) + 1 = 3)
  let eNeg := finCongr (by rw [hE, Fintype.card_fin] :
    #(completeGraph (Fin 4)).edgeFinset - Fintype.card (Fin 4) = 2)
  let e3 := finCongr (by rw [Fintype.card_fin] : Fintype.card (Fin 4) - 1 = 3)
  let f := Equiv.sumCongr (Equiv.refl Unit)
    (Equiv.sumCongr (Equiv.prodCongr e3 (Equiv.refl (Fin 2))) (Equiv.sumCongr ePos eNeg))
  refine ⟨hconn, hreg, U, e.trans f, θ ∘ e3.symm, θ' ∘ e3.symm, α ∘ e3.symm, hU, ?_⟩
  ext k₁ k₂
  have h1 : (Uᴴ * nonBacktrackingMatrix (completeGraph (Fin 4)) ℂ * U).reindex
      (e.trans f) (e.trans f) k₁ k₂ =
      ((Uᴴ * nonBacktrackingMatrix (completeGraph (Fin 4)) ℂ * U).reindex e e).reindex f f k₁ k₂ :=
    rfl
  rw [h1, hblk]
  rcases k₁ with ⟨⟩ | ⟨⟨i₁, j₁⟩ | ⟨a₁ | b₁⟩⟩ <;> rcases k₂ with ⟨⟩ | ⟨⟨i₂, j₂⟩ | ⟨a₂ | b₂⟩⟩
  all_goals simp [f, e3.symm.injective.eq_iff, ePos.symm.injective.eq_iff,
    eNeg.symm.injective.eq_iff]

end NonVacuity

end Papers.arxiv_2011_09385
