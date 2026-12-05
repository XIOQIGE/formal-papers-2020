module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory Glover and Mark Kempton,
   "Spectral properties of the non-backtracking matrix of a graph", arXiv:2011.09385 (v1),
   https://arxiv.org/abs/2011.09385. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2011_09385.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.LinearCombination
import Papers.arxiv_2011_09385.BlockDecomposition
import Papers.arxiv_2011_09385.RegularIrreducible
import Papers.arxiv_2011_09385.Trees
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive

/-!
# Section 5 Eigenvalue Bounds for the Non-Backtracking Matrix

Formalization of Section 5 eigenvalue bounds (Proposition 5.1, Proposition 5.3 with normalization
repair, and Theorem 5.4) together with shared spectral-radius helpers for Cory Glover and Mark
Kempton, *Spectral properties of the non-backtracking matrix of a graph* (`arXiv:2011.09385v1`),
placed strictly inside `namespace Papers.arxiv_2011_09385` and proved under standard Lean axioms.

## Main declarations

- **Shared spectral-radius and core-reduction helpers** (inside `Papers.arxiv_2011_09385`):
  `Papers.arxiv_2011_09385.adjSpectralRadius_eq_of_isRegularOfDegree`,
  `Papers.arxiv_2011_09385.realSpectralRadius_le_of_mulVec_le_smul`,
  `Papers.arxiv_2011_09385.realSpectralRadius_eq_of_charpoly_eq_X_pow_mul`,
  `Papers.arxiv_2011_09385.realSpectralRadius_nonBacktrackingMatrix_of_isTree`,
  `Papers.arxiv_2011_09385.nonempty_dart_of_connected`,
  `realSpectralRadius_nonBacktrackingMatrix_eq_sub_one_of_isRegularOfDegree`,
  `Papers.arxiv_2011_09385.exists_core_induce_of_not_isAcyclic`,
  `Papers.arxiv_2011_09385.card_le_card_edgeFinset_of_two_le_minDegree`,
  `Papers.arxiv_2011_09385.complex_quadratic_eq_zero_iff`.
- **Proposition 5.1 (and `K₁` boundary)**:
  `Papers.arxiv_2011_09385.realSpectralRadius_nonBacktrackingMatrix_le_maxDegree_sub_one`,
  `Papers.arxiv_2011_09385.realSpectralRadius_nonBacktrackingMatrix_eq_maxDegree_sub_one_iff`,
  `Papers.arxiv_2011_09385.prop51_boundary_bot_fin_one`.
- **Proposition 5.3**:
  `Papers.arxiv_2011_09385.erratum_iharaMatrix_eigenvalue_formula_completeGraph_three`,
  `Papers.arxiv_2011_09385.not_iharaMatrix_eigenvalue_formula_unnormalized`,
  `Papers.arxiv_2011_09385.iharaMatrix_eigenvalue_eq_of_dotProduct_ne_zero`,
  `Papers.arxiv_2011_09385.iharaMatrix_eigenvalue_eq_of_dotProduct_eq_one`,
  `Papers.arxiv_2011_09385.iharaMatrix_real_eigenvalue_quadratic`,
  `Papers.arxiv_2011_09385.iharaMatrix_real_eigenvalue_eq_of_dotProduct_eq_one`.
- **Theorem 5.4**:
  `Papers.arxiv_2011_09385.one_le_norm_of_mem_spectrum_nonBacktrackingMatrix`.

## Source correspondence

`arXiv:2011.09385v1` — `draft.tex:564-567, 625-630, 687-739`:
- Proposition 5.1 (`draft.tex:564-567`):
  `realSpectralRadius_nonBacktrackingMatrix_le_maxDegree_sub_one`,
  `realSpectralRadius_nonBacktrackingMatrix_eq_maxDegree_sub_one_iff`,
  `prop51_boundary_bot_fin_one` (noting the `[Nontrivial V]` `K₁` empty-dart boundary where
  `maxDegree = 0` and `ρ(B) = 0 > -1`).
- Proposition 5.3 (`draft.tex:625-630`):
  `erratum_iharaMatrix_eigenvalue_formula_completeGraph_three`,
  `not_iharaMatrix_eigenvalue_formula_unnormalized`,
  `iharaMatrix_eigenvalue_eq_of_dotProduct_ne_zero`,
  `iharaMatrix_eigenvalue_eq_of_dotProduct_eq_one`,
  `iharaMatrix_real_eigenvalue_quadratic`, `iharaMatrix_real_eigenvalue_eq_of_dotProduct_eq_one`.
- Theorem 5.4 (`draft.tex:687-739`):
  `one_le_norm_of_mem_spectrum_nonBacktrackingMatrix`.

## Formalization notes

- **Proposition 5.3 (`draft.tex:625-630`)**: The stated quadratic formula omits the denominator
  `xᵀ y` when `xᵀ y ≠ 0` is not normalized to `1`. On `completeGraph (Fin 3)` with
  `x = y = (1, 1, 1)` (`xᵀ y = 3`), `λ = 2`, `μ = 1` satisfies the eigenvector equations while
  `(λ ± √(λ² - 4 xᵀ(D - I)y)) / 2 = 1 ± i √2 ≠ 1`. Sharp repairs include `1 / (xᵀ y)` or assume
  `xᵀ y = 1`.
- **Proposition 5.1 `K₁` boundary (`draft.tex:564-567`)**: On `(⊥ : SimpleGraph (Fin 1))`, `G` is
  connected and `0`-regular with `maxDegree = 0`, while `G.Dart` is empty (`0 × 0` matrix `B`,
  `ρ(B) = 0 > -1`), documented in `prop51_boundary_bot_fin_one`.
-/

public section

namespace Papers.arxiv_2011_09385

open Finset Matrix SimpleGraph
open scoped Polynomial NNReal ENNReal

/-! ### 0. Adjacency Spectral Radius for Regular Graphs and Core Helpers -/

section Helpers

/-- For any nonempty `d`-regular finite simple graph, `G.adjSpectralRadius = d`. -/
theorem adjSpectralRadius_eq_of_isRegularOfDegree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.adjSpectralRadius = (d : ℝ) := by
  have hnn : ∀ i j : V, 0 ≤ G.adjMatrix ℝ i j := fun i j ↦ by
    simp only [adjMatrix_apply]; split_ifs <;> norm_num
  have hAv : G.adjMatrix ℝ *ᵥ (fun _ ↦ (1 : ℝ)) = (d : ℝ) • (fun _ ↦ (1 : ℝ)) := by
    ext v; simp [hreg.degree_eq v]
  exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hnn (fun _ ↦ zero_lt_one) hAv

/-- Submultiplicative upper bound on `A.realSpectralRadius` from `A *ᵥ v ≤ r • v` with `v > 0`. -/
lemma realSpectralRadius_le_of_mulVec_le_smul {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {v : ι → ℝ} (hv : ∀ i, 0 < v i) {r : ℝ}
    (hr : 0 ≤ r) (hAv : A *ᵥ v ≤ r • v) : A.realSpectralRadius ≤ r := by
  classical
  have hof : ENNReal.ofReal A.realSpectralRadius ≤ ENNReal.ofReal r := by
    rw [A.ofReal_realSpectralRadius_eq, spectralRadius_eq_of_unital]
    refine iSup₂_le fun μ hμ ↦ ?_
    obtain ⟨z, hz, hAz⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    have hmap : A.map (↑) = A.map Complex.ofRealHom := by ext i j; simp
    have hAz' : A.map (↑) *ᵥ z = μ • z := by rw [hmap]; exact hAz
    have hnorm := Matrix.norm_le_of_mulVec_le_smul hA hv hAv hz hAz'
    rw [ENNReal.coe_nnreal_eq, coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal hnorm
  exact (ENNReal.ofReal_le_ofReal_iff hr).mp hof

private lemma realSpectralRadius_le_of_spectrum_subset {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M : Matrix α α ℝ) (N : Matrix β β ℝ)
    (hMN : ∀ μ : ℂ, μ ≠ 0 → μ ∈ spectrum ℂ (M.map Complex.ofRealHom : Matrix α α ℂ) →
      μ ∈ spectrum ℂ (N.map Complex.ofRealHom : Matrix β β ℂ)) :
    M.realSpectralRadius ≤ N.realSpectralRadius := by
  have hof : ENNReal.ofReal M.realSpectralRadius ≤ ENNReal.ofReal N.realSpectralRadius := by
    rw [M.ofReal_realSpectralRadius_eq, N.ofReal_realSpectralRadius_eq,
      spectralRadius_eq_of_unital, spectralRadius_eq_of_unital]
    refine iSup₂_le fun μ hμ ↦ ?_
    by_cases h0 : μ = 0
    · subst h0; simp only [nnNorm_zero, ENNReal.coe_zero, zero_le]
    · exact le_iSup₂_of_le μ (hMN μ h0 hμ) le_rfl
  exact (ENNReal.ofReal_le_ofReal_iff N.realSpectralRadius_nonneg).mp hof

/-- Two real matrices whose characteristic polynomials differ only by a power of `X` have the
same real spectral radius. -/
lemma realSpectralRadius_eq_of_charpoly_eq_X_pow_mul {ι₁ ι₂ : Type*} [Fintype ι₁]
    [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] (A : Matrix ι₁ ι₁ ℝ) (B : Matrix ι₂ ι₂ ℝ)
    (k : ℕ) (hchar : A.charpoly = Polynomial.X ^ k * B.charpoly) :
    A.realSpectralRadius = B.realSpectralRadius := by
  have hspec : ∀ μ : ℂ, μ ≠ 0 →
      (μ ∈ spectrum ℂ (A.map Complex.ofRealHom : Matrix ι₁ ι₁ ℂ) ↔
        μ ∈ spectrum ℂ (B.map Complex.ofRealHom : Matrix ι₂ ι₂ ℂ)) := fun μ hμ ↦ by
    simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
      Matrix.charpoly_map, hchar, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, mul_eq_zero,
      pow_ne_zero k hμ, false_or]
  exact le_antisymm
    (realSpectralRadius_le_of_spectrum_subset A B fun μ h0 hμ ↦ (hspec μ h0).mp hμ)
    (realSpectralRadius_le_of_spectrum_subset B A fun μ h0 hμ ↦ (hspec μ h0).mpr hμ)

/-- For any finite tree `G`, the real spectral radius of `nonBacktrackingMatrix G ℝ` is `0`. -/
lemma realSpectralRadius_nonBacktrackingMatrix_of_isTree {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) :
    (nonBacktrackingMatrix G ℝ).realSpectralRadius = 0 := by
  have hof : ENNReal.ofReal (nonBacktrackingMatrix G ℝ).realSpectralRadius ≤ ENNReal.ofReal 0 := by
    rw [(nonBacktrackingMatrix G ℝ).ofReal_realSpectralRadius_eq, spectralRadius_eq_of_unital]
    refine iSup₂_le fun μ hμ ↦ ?_
    have hroot :
        Polynomial.IsRoot ((nonBacktrackingMatrix G ℝ).map Complex.ofRealHom).charpoly μ :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ
    rw [Polynomial.IsRoot, Matrix.charpoly_map, charpoly_nonBacktrackingMatrix_of_isTree G hT ℝ,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_pow, Polynomial.eval_X] at hroot
    have hmu0 : μ = 0 := by
      by_cases h0 : 2 * (Fintype.card V - 1) = 0
      · rw [h0, pow_zero] at hroot; exact False.elim (one_ne_zero hroot)
      · exact eq_zero_of_pow_eq_zero hroot
    subst hmu0; simp
  exact le_antisymm ((ENNReal.ofReal_le_ofReal_iff le_rfl).mp hof)
    (nonBacktrackingMatrix G ℝ).realSpectralRadius_nonneg

/-- Any connected simple graph on a nontrivial vertex type has a dart. -/
lemma nonempty_dart_of_connected {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) : Nonempty G.Dart := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V; obtain ⟨p⟩ := hconn u v
  exact ⟨p.firstDart (Walk.not_nil_of_ne huv)⟩

/-- For any connected `d`-regular finite graph on a nontrivial vertex type, `ρ(B) = d - 1`. -/
lemma realSpectralRadius_nonBacktrackingMatrix_eq_sub_one_of_isRegularOfDegree
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    (nonBacktrackingMatrix G ℝ).realSpectralRadius = (d : ℝ) - 1 := by
  have : Nonempty G.Dart := nonempty_dart_of_connected hconn
  have hBv : nonBacktrackingMatrix G ℝ *ᵥ (fun _ ↦ (1 : ℝ)) =
      ((d : ℝ) - 1) • (fun _ ↦ (1 : ℝ)) := by
    ext d₁; simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul]
    rw [sum_nonBacktrackingMatrix_row, hreg.degree_eq d₁.snd]
  exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
    (nonBacktrackingMatrix_nonneg G ℝ) (fun _ ↦ zero_lt_one) hBv

private lemma exists_adj_mem_notMem_of_walk {V : Type*} {G : SimpleGraph V} {S : Set V} :
    ∀ {u v : V}, G.Walk u v → u ∈ S → v ∉ S → ∃ a ∈ S, ∃ b ∉ S, G.Adj a b
  | _, _, .nil, hu, hv => absurd hu hv
  | u, _, .cons (v := w) huw p, hu, hv => by
    by_cases hw : w ∈ S
    · exact exists_adj_mem_notMem_of_walk p hw hv
    · exact ⟨u, hu, w, hw, huw⟩

private lemma degree_induce_lt_of_adj_notMem {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {a : V} (ha : a ∈ S) {b : V}
    (hb : b ∉ S) (hab : G.Adj a b) :
    (G.induce (S : Set V)).degree ⟨a, ha⟩ < G.degree a := by
  classical
  rw [← G.card_neighborFinset_eq_degree, ← (G.induce (S : Set V)).card_neighborFinset_eq_degree]
  have hsub : (Finset.image (fun w : (S : Set V) ↦ w.1)
      ((G.induce (S : Set V)).neighborFinset ⟨a, ha⟩)) ⊂ G.neighborFinset a := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨b, (G.mem_neighborFinset a b).mpr hab, fun hmem ↦ ?_⟩
      simp only [Finset.mem_image] at hmem; obtain ⟨w, _, rfl⟩ := hmem; exact hb w.2
    · intro x hx
      simp only [Finset.mem_image] at hx; obtain ⟨w, hw, rfl⟩ := hx
      exact (G.mem_neighborFinset a w.1).mpr
        (((G.induce (S : Set V)).mem_neighborFinset ⟨a, ha⟩ w).mp hw)
  rw [← Finset.card_image_of_injective _ Subtype.val_injective]
  exact Finset.card_lt_card hsub

private lemma card_ne_eq_card_sub_one {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {x : V | x ≠ v} = Fintype.card V - 1 := by
  have e : ({x : V | x ≠ v} : Set V) ≃ {x : V // x ≠ v} :=
    Equiv.subtypeEquivRight fun _ ↦ Iff.of_eq Set.mem_ofPred_eq
  rw [Fintype.card_congr e, Fintype.card_subtype_compl]
  have h1 : Fintype.card {x : V // x = v} = 1 := Fintype.card_unique; rw [h1]

private lemma not_isAcyclic_induce_ne_of_degree_eq_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hnotacyc : ¬ G.IsAcyclic) {v : V}
    (hdeg : G.degree v = 1) : ¬ (G.induce {x : V | x ≠ v}).IsAcyclic := by
  rw [SimpleGraph.not_isAcyclic_iff_exists_isCycle] at hnotacyc ⊢
  obtain ⟨u, c, hc⟩ := hnotacyc
  have hnot : v ∉ c.support := fun hmem ↦ by
    have h2 := SimpleGraph.two_le_degree_of_mem_cycle_support hc hmem; omega
  have hmem : ∀ z ∈ c.support, z ∈ ({x : V | x ≠ v} : Set V) := fun z hz heq ↦ hnot (heq ▸ hz)
  refine ⟨⟨u, hmem u c.start_mem_support⟩, c.induce {x : V | x ≠ v} hmem, ?_⟩
  exact SimpleGraph.Walk.IsCycle.of_map (by rw [Walk.map_induce]; exact hc)

private def induceFinsetMapIso {V : Type*} (G : SimpleGraph V) {s : Set V} (S₁ : Finset s) :
    (G.induce (S₁.map ⟨Subtype.val, Subtype.val_injective⟩ : Set V)) ≃g
      ((G.induce s).induce (S₁ : Set s)) where
  toFun x := ⟨⟨x.1, by
    have hx := x.2
    simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨y, _, hy⟩ := hx; exact hy ▸ y.2⟩, by
    have hx := x.2
    simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have : (⟨x.1, hyx ▸ y.2⟩ : s) = y := Subtype.ext hyx.symm
    exact this ▸ hy⟩
  invFun y := ⟨y.1.1, by
    simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe]
    exact ⟨y.1, y.2, rfl⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by rfl

private lemma exists_core_induce_of_not_isAcyclic_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.Connected → ¬ G.IsAcyclic →
      ∃ S : Finset V, S.Nonempty ∧ (G.induce (S : Set V)).Connected ∧
        ¬ (G.induce (S : Set V)).IsAcyclic ∧
        (∀ w : (S : Set V), 2 ≤ (G.induce (S : Set V)).degree w) ∧
        (nonBacktrackingMatrix G ℝ).realSpectralRadius =
          (nonBacktrackingMatrix (G.induce (S : Set V)) ℝ).realSpectralRadius ∧
        ((∀ v : V, 2 ≤ G.degree v) → S = Finset.univ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ G _ hn hconn hnotacyc
    by_cases hall : ∀ v : V, 2 ≤ G.degree v
    · let e : G.induce ((Finset.univ : Finset V) : Set V) ≃g G :=
        { toFun := Subtype.val, invFun := fun v ↦ ⟨v, by simp⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := by rfl }
      refine ⟨Finset.univ, Finset.univ_nonempty_iff.mpr hconn.nonempty,
        e.connected_iff.mpr hconn, fun hacyc ↦ hnotacyc (e.symm.isAcyclic_iff.mpr hacyc),
        fun w ↦ by rw [← e.degree_eq w]; exact hall w.1, ?_, fun _ ↦ rfl⟩
      have hchar : (nonBacktrackingMatrix G ℝ).charpoly =
          Polynomial.X ^ 0 *
            (nonBacktrackingMatrix (G.induce ((Finset.univ : Finset V) : Set V)) ℝ).charpoly := by
        rw [pow_zero, one_mul, ← Matrix.charpoly_reindex (isoDartEquiv e),
          reindex_nonBacktrackingMatrix ℝ e]
      exact realSpectralRadius_eq_of_charpoly_eq_X_pow_mul _ _ 0 hchar
    · push Not at hall; obtain ⟨v, hv⟩ := hall
      have h3 : 3 ≤ Fintype.card V := SimpleGraph.three_le_card_of_not_isAcyclic hnotacyc
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      have hmin1 : 1 ≤ G.minDegree := hconn.preconnected.minDegree_pos_of_nontrivial
      have hv1 : 1 ≤ G.degree v := hmin1.trans (G.minDegree_le_degree v)
      have hdeg : G.degree v = 1 := by omega
      let s : Set V := {x : V | x ≠ v}; let G₁ := G.induce s
      have hs_eq : s = ({v}ᶜ : Set V) := rfl
      have hconn₁ : G₁.Connected := by
        dsimp only [G₁]; rw [hs_eq]; exact hconn.induce_compl_singleton_of_degree_eq_one hdeg
      have hnotacyc₁ : ¬ G₁.IsAcyclic := not_isAcyclic_induce_ne_of_degree_eq_one G hnotacyc hdeg
      have hcard₁ : Fintype.card s < n := by rw [card_ne_eq_card_sub_one v, hn]; omega
      obtain ⟨S₁, hS₁_ne, hS₁_conn, hS₁_notacyc, hS₁_deg, hS₁_rad, _⟩ :=
        ih (Fintype.card s) hcard₁ G₁ rfl hconn₁ hnotacyc₁
      let S : Finset V := S₁.map ⟨Subtype.val, Subtype.val_injective⟩
      let eiso := induceFinsetMapIso G S₁
      have hB_eq : (nonBacktrackingMatrix G ℝ).realSpectralRadius =
          (nonBacktrackingMatrix G₁ ℝ).realSpectralRadius :=
        realSpectralRadius_eq_of_charpoly_eq_X_pow_mul _ _ 2
          (charpoly_nonBacktrackingMatrix_eq_X_sq_mul_induce_ne G hdeg ℝ)
      have hB_iso : (nonBacktrackingMatrix (G.induce (S : Set V)) ℝ).realSpectralRadius =
          (nonBacktrackingMatrix (G₁.induce (S₁ : Set s)) ℝ).realSpectralRadius := by
        refine realSpectralRadius_eq_of_charpoly_eq_X_pow_mul _ _ 0 ?_
        rw [pow_zero, one_mul, ← Matrix.charpoly_reindex (isoDartEquiv eiso),
          reindex_nonBacktrackingMatrix ℝ eiso]
      refine ⟨S, Finset.map_nonempty.mpr hS₁_ne, eiso.connected_iff.mpr hS₁_conn,
        fun hacyc ↦ hS₁_notacyc (eiso.isAcyclic_iff.mp hacyc),
        fun w ↦ by rw [← eiso.degree_eq w]; exact hS₁_deg (eiso w), ?_,
        fun hall2 ↦ absurd (hall2 v) (by omega)⟩
      rw [hB_eq, hS₁_rad, hB_iso]

/-- Iterated leaf-peeling core of a connected non-acyclic finite simple graph: extracts an induced
connected non-acyclic subgraph with minimum degree `≥ 2` and identical non-backtracking spectral
radius. -/
lemma exists_core_induce_of_not_isAcyclic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) (hnotacyc : ¬ G.IsAcyclic) :
    ∃ S : Finset V, S.Nonempty ∧ (G.induce (S : Set V)).Connected ∧
      ¬ (G.induce (S : Set V)).IsAcyclic ∧
      (∀ w : (S : Set V), 2 ≤ (G.induce (S : Set V)).degree w) ∧
      (nonBacktrackingMatrix G ℝ).realSpectralRadius =
        (nonBacktrackingMatrix (G.induce (S : Set V)) ℝ).realSpectralRadius ∧
      ((∀ v : V, 2 ≤ G.degree v) → S = Finset.univ) :=
  exists_core_induce_of_not_isAcyclic_aux (Fintype.card V) G rfl hconn hnotacyc

/-- If `2 ≤ G.minDegree`, then `Fintype.card V ≤ #G.edgeFinset`. -/
lemma card_le_card_edgeFinset_of_two_le_minDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hmin : 2 ≤ G.minDegree) :
    Fintype.card V ≤ #G.edgeFinset := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have h2 : ∑ _v : V, 2 ≤ ∑ v : V, G.degree v :=
    Finset.sum_le_sum fun v _ ↦ hmin.trans (G.minDegree_le_degree v)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
  omega

/-- Quadratic root equivalence over `ℂ` via `Complex.sqrt`. -/
lemma complex_quadratic_eq_zero_iff (lam c μ : ℂ) :
    μ ^ 2 - lam * μ + c = 0 ↔
      μ = (lam + Complex.sqrt (lam ^ 2 - 4 * c)) / 2 ∨
      μ = (lam - Complex.sqrt (lam ^ 2 - 4 * c)) / 2 := by
  have hfac : μ ^ 2 - lam * μ + c =
      (μ - (lam + Complex.sqrt (lam ^ 2 - 4 * c)) / 2) *
        (μ - (lam - Complex.sqrt (lam ^ 2 - 4 * c)) / 2) := by
    have hs : Complex.sqrt (lam ^ 2 - 4 * c) ^ 2 = lam ^ 2 - 4 * c := Complex.sq_sqrt _
    calc μ ^ 2 - lam * μ + c
        = μ ^ 2 - lam * μ + (lam ^ 2 - Complex.sqrt (lam ^ 2 - 4 * c) ^ 2) / 4 := by
          rw [hs]; ring
      _ = (μ - (lam + Complex.sqrt (lam ^ 2 - 4 * c)) / 2) *
            (μ - (lam - Complex.sqrt (lam ^ 2 - 4 * c)) / 2) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

end Helpers

/-! ### 1. Proposition 5.1: Maximum Degree Bound and Regularity Equality Criterion -/

section Prop51

/-- **Proposition 5.1 (upper bound)** (`draft.tex:564-567`): for any connected finite simple
graph `G` on a nontrivial vertex type `V`, `ρ(B) ≤ G.maxDegree - 1`. -/
theorem realSpectralRadius_nonBacktrackingMatrix_le_maxDegree_sub_one
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    (nonBacktrackingMatrix G ℝ).realSpectralRadius ≤ (G.maxDegree : ℝ) - 1 := by
  have hmin1 : 1 ≤ G.minDegree := hconn.preconnected.minDegree_pos_of_nontrivial
  have hmax1 : 1 ≤ G.maxDegree := hmin1.trans G.minDegree_le_maxDegree
  have hnonneg : 0 ≤ (G.maxDegree : ℝ) - 1 := by
    have : (1 : ℝ) ≤ G.maxDegree := by exact_mod_cast hmax1
    linarith
  have hBv : nonBacktrackingMatrix G ℝ *ᵥ (fun _ ↦ (1 : ℝ)) ≤
      ((G.maxDegree : ℝ) - 1) • (fun _ ↦ (1 : ℝ)) := fun d₁ ↦ by
    simp only [Matrix.mulVec, dotProduct, mul_one, sum_nonBacktrackingMatrix_row, Pi.smul_apply,
      smul_eq_mul]
    have hle : (G.degree d₁.snd : ℝ) ≤ G.maxDegree := by
      exact_mod_cast G.degree_le_maxDegree d₁.snd
    linarith
  exact realSpectralRadius_le_of_mulVec_le_smul (nonBacktrackingMatrix_nonneg G ℝ)
    (fun _ ↦ zero_lt_one) hnonneg hBv

/-- **Proposition 5.1 (equality criterion)** (`draft.tex:564-567`): for any connected finite
simple graph `G` on a nontrivial vertex type `V`, `ρ(B) = G.maxDegree - 1` if and only if `G`
is regular (`∃ d : ℕ, G.IsRegularOfDegree d`). -/
theorem realSpectralRadius_nonBacktrackingMatrix_eq_maxDegree_sub_one_iff
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    (nonBacktrackingMatrix G ℝ).realSpectralRadius = (G.maxDegree : ℝ) - 1 ↔
      ∃ d : ℕ, G.IsRegularOfDegree d := by
  constructor
  · intro heq
    have hmin1 : 1 ≤ G.minDegree := hconn.preconnected.minDegree_pos_of_nontrivial
    by_cases hmax : G.maxDegree ≤ 1
    · refine ⟨1, fun v ↦ ?_⟩
      have h1 : 1 ≤ G.degree v := hmin1.trans (G.minDegree_le_degree v)
      have h2 : G.degree v ≤ 1 := (G.degree_le_maxDegree v).trans hmax
      omega
    · have hmax2 : 2 ≤ G.maxDegree := by omega
      have hnotacyc : ¬ G.IsAcyclic := fun hacyc ↦ by
        have hzero := realSpectralRadius_nonBacktrackingMatrix_of_isTree G ⟨hconn, hacyc⟩
        rw [hzero] at heq
        have : (2 : ℝ) ≤ G.maxDegree := by exact_mod_cast hmax2
        linarith
      obtain ⟨S, hS_ne, hS_conn, _, hS_deg, hS_rad, _⟩ :=
        exists_core_induce_of_not_isAcyclic G hconn hnotacyc
      let G' := G.induce (S : Set V)
      have hG'_nonempty : Nonempty (S : Set V) := hS_ne.to_subtype
      have hall_deg_eq_max : ∀ w : (S : Set V), G'.degree w = G.maxDegree := by
        by_cases hreg2 : G'.IsRegularOfDegree 2
        · have hG'_nontriv : Nontrivial (S : Set V) := by
            obtain ⟨w₀⟩ := hG'_nonempty
            have h2 : 2 ≤ G'.degree w₀ := hS_deg w₀
            rw [← G'.card_neighborFinset_eq_degree] at h2
            obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (G'.neighborFinset w₀).card)
            exact ⟨⟨w₀, z, G'.ne_of_adj ((G'.mem_neighborFinset _ _).mp hz)⟩⟩
          have hrad1 : (nonBacktrackingMatrix G' ℝ).realSpectralRadius = 1 := by
            rw [realSpectralRadius_nonBacktrackingMatrix_eq_sub_one_of_isRegularOfDegree
              G' hS_conn hreg2]; norm_num
          rw [← hS_rad, heq] at hrad1
          have hmax_eq2 : G.maxDegree = 2 := by
            exact_mod_cast (show (G.maxDegree : ℝ) = 2 by linarith)
          intro w; rw [hreg2.degree_eq w, hmax_eq2]
        · have hirred : (nonBacktrackingMatrix G' ℝ).IsIrreducible :=
            nonBacktrackingMatrix_isIrreducible G' hS_conn hreg2 hS_deg
          have : Nonempty G'.Dart := by
            obtain ⟨w₀⟩ := hG'_nonempty
            have h2 : 2 ≤ G'.degree w₀ := hS_deg w₀
            rw [← G'.card_neighborFinset_eq_degree] at h2
            obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (G'.neighborFinset w₀).card)
            exact ⟨⟨(w₀, z), (G'.mem_neighborFinset _ _).mp hz⟩⟩
          obtain ⟨r, u, v, _, hu_pos, hv_pos, hBu, hvB, _⟩ :=
            Matrix.exists_left_right_perron_eigenvectors hirred
          have hr_eq : r = (G.maxDegree : ℝ) - 1 := by
            rw [← Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
              (nonBacktrackingMatrix_nonneg G' ℝ) hu_pos hBu, ← hS_rad, heq]
          have hdot1 : v ⬝ᵥ (nonBacktrackingMatrix G' ℝ *ᵥ (fun _ ↦ (1 : ℝ))) =
              ((G.maxDegree : ℝ) - 1) * (v ⬝ᵥ (fun _ ↦ (1 : ℝ))) := by
            rw [Matrix.dotProduct_mulVec, hvB, hr_eq, smul_dotProduct, smul_eq_mul]
          have hdiff0 : ∑ d : G'.Dart, v d * ((G.maxDegree : ℝ) - (G'.degree d.snd : ℝ)) = 0 := by
            have h1 : v ⬝ᵥ (nonBacktrackingMatrix G' ℝ *ᵥ (fun _ ↦ (1 : ℝ))) =
                ∑ d : G'.Dart, v d * ((G'.degree d.snd : ℝ) - 1) := by
              simp only [dotProduct, Matrix.mulVec, mul_one, sum_nonBacktrackingMatrix_row]
            have h2 : ((G.maxDegree : ℝ) - 1) * (v ⬝ᵥ (fun _ ↦ (1 : ℝ))) =
                ∑ d : G'.Dart, v d * ((G.maxDegree : ℝ) - 1) := by
              simp only [dotProduct, mul_one, Finset.mul_sum]
              exact Finset.sum_congr rfl fun d _ ↦ mul_comm _ _
            rw [h1, h2] at hdot1
            have hsub : ∑ d : G'.Dart, v d * ((G.maxDegree : ℝ) - 1) -
                ∑ d : G'.Dart, v d * ((G'.degree d.snd : ℝ) - 1) = 0 := sub_eq_zero.mpr hdot1.symm
            rw [← Finset.sum_sub_distrib] at hsub
            exact (Finset.sum_congr rfl fun d _ ↦ by ring).trans hsub
          have hnn : ∀ d ∈ (Finset.univ : Finset G'.Dart),
              0 ≤ v d * ((G.maxDegree : ℝ) - (G'.degree d.snd : ℝ)) := fun d _ ↦ by
            refine mul_nonneg (hv_pos d).le (sub_nonneg.mpr ?_)
            have hle1 : G'.degree d.snd ≤ G.degree d.snd.1 := by
              classical
              rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
              exact Finset.card_le_card_of_injOn (fun z ↦ z.1)
                (fun z hz ↦ (G.mem_neighborFinset _ _).mpr ((G'.mem_neighborFinset _ _).mp hz))
                (fun z₁ _ z₂ _ h ↦ Subtype.ext h)
            exact_mod_cast hle1.trans (G.degree_le_maxDegree d.snd.1)
          have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff0
          intro w
          have hw2 : 2 ≤ G'.degree w := hS_deg w
          rw [← G'.card_neighborFinset_eq_degree] at hw2
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (G'.neighborFinset w).card)
          let d : G'.Dart := ⟨(z, w), ((G'.mem_neighborFinset w z).mp hz).symm⟩
          have hsub0 : (G.maxDegree : ℝ) - (G'.degree w : ℝ) = 0 :=
            (mul_eq_zero.mp (hzero d (Finset.mem_univ d))).resolve_left (hv_pos d).ne'
          exact_mod_cast (sub_eq_zero.mp hsub0).symm
      have hSuniv : S = Finset.univ := by
        by_contra hne
        have hv_ex : ∃ b : V, b ∉ S := by
          by_contra hallS; push Not at hallS; exact hne (Finset.eq_univ_iff_forall.mpr hallS)
        obtain ⟨b, hb⟩ := hv_ex; obtain ⟨u, hu⟩ := hS_ne; obtain ⟨p⟩ := hconn u b
        obtain ⟨a, ha, b', hb', hab'⟩ := exists_adj_mem_notMem_of_walk p hu hb
        have hlt := degree_induce_lt_of_adj_notMem G ha hb' hab'
        have ha_eq : G'.degree ⟨a, ha⟩ = G.maxDegree := hall_deg_eq_max ⟨a, ha⟩
        dsimp only [G'] at ha_eq
        have ha_le : G.degree a ≤ G.maxDegree := G.degree_le_maxDegree a
        omega
      refine ⟨G.maxDegree, fun x ↦ ?_⟩
      have hxS : x ∈ S := hSuniv ▸ Finset.mem_univ x
      have hdeg_eq : G'.degree ⟨x, hxS⟩ = G.degree x := by
        classical
        rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun z _ ↦ z.1)
          (fun z hz ↦ (G.mem_neighborFinset x z.1).mpr ((G'.mem_neighborFinset _ _).mp hz))
          (fun _ _ _ _ h ↦ Subtype.ext h) fun y hy ↦
          ⟨⟨y, hSuniv ▸ Finset.mem_univ y⟩,
            (G'.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset x y).mp hy), rfl⟩
      rw [← hdeg_eq]; exact hall_deg_eq_max ⟨x, hxS⟩
  · rintro ⟨d, hreg⟩
    have : Nonempty V := hconn.nonempty
    rw [hreg.maxDegree_eq]
    exact realSpectralRadius_nonBacktrackingMatrix_eq_sub_one_of_isRegularOfDegree G hconn hreg

/-- Boundary note for Proposition 5.1 on `K₁`: `(⊥ : SimpleGraph (Fin 1))` is connected and
`0`-regular with `maxDegree = 0` and empty dart set, so `ρ(B) = 0 > -1 = maxDegree - 1`. -/
theorem prop51_boundary_bot_fin_one :
    (⊥ : SimpleGraph (Fin 1)).Connected ∧
      (⊥ : SimpleGraph (Fin 1)).IsRegularOfDegree 0 ∧
      (nonBacktrackingMatrix (⊥ : SimpleGraph (Fin 1)) ℝ).realSpectralRadius = 0 ∧
      ((⊥ : SimpleGraph (Fin 1)).maxDegree : ℝ) - 1 = -1 ∧
      ¬ ((nonBacktrackingMatrix (⊥ : SimpleGraph (Fin 1)) ℝ).realSpectralRadius ≤
        ((⊥ : SimpleGraph (Fin 1)).maxDegree : ℝ) - 1) ∧
      (nonBacktrackingMatrix (⊥ : SimpleGraph (Fin 1)) ℝ).realSpectralRadius ≠
        ((⊥ : SimpleGraph (Fin 1)).maxDegree : ℝ) - 1 := by
  have hconn : (⊥ : SimpleGraph (Fin 1)).Connected :=
    (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
      ⟨0, fun j ↦ by rw [Fin.eq_zero j]⟩
  have hreg : (⊥ : SimpleGraph (Fin 1)).IsRegularOfDegree 0 := fun v ↦ by simp
  have hT : (⊥ : SimpleGraph (Fin 1)).IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      SimpleGraph.edgeFinset_bot, Finset.card_empty, Fintype.card_fin]
  have hrad : (nonBacktrackingMatrix (⊥ : SimpleGraph (Fin 1)) ℝ).realSpectralRadius = 0 :=
    realSpectralRadius_nonBacktrackingMatrix_of_isTree _ hT
  have hmax : ((⊥ : SimpleGraph (Fin 1)).maxDegree : ℝ) - 1 = -1 := by
    rw [hreg.maxDegree_eq]; norm_num
  refine ⟨hconn, hreg, hrad, hmax, ?_, ?_⟩ <;> linarith

end Prop51

/-! ### 2. Proposition 5.3 and Erratum 4 -/

section Prop53

/-- **Erratum 4 disproof** (`\label{thm:mu-equation}`, `draft.tex:625-630`): on
`completeGraph (Fin 3)` with `μ = 1`, `λ = 2`, `x = y = (1, 1, 1)`, all hypotheses of Proposition
5.3 hold (`xᵀ y = 3 ≠ 0`), yet `μ` equals neither `(λ ± √(λ² - 4 xᵀ(D - I)y)) / 2` because the
normalization factor `1 / (xᵀ y)` is missing. -/
theorem erratum_iharaMatrix_eigenvalue_formula_completeGraph_three :
    ∃ (μ lam : ℂ) (x y : Fin 3 → ℂ),
      (completeGraph (Fin 3)).Connected ∧
      μ ∈ spectrum ℂ (iharaMatrix (completeGraph (Fin 3)) ℂ) ∧
      iharaMatrix (completeGraph (Fin 3)) ℂ *ᵥ Sum.elim (-μ • y) y =
        μ • Sum.elim (-μ • y) y ∧
      lam ∈ spectrum ℂ ((completeGraph (Fin 3)).adjMatrix ℂ) ∧
      (completeGraph (Fin 3)).adjMatrix ℂ *ᵥ x = lam • x ∧
      Sum.elim (-μ • y) y ≠ 0 ∧ x ≠ 0 ∧ y ≠ 0 ∧ dotProduct x y ≠ 0 ∧
      μ ≠ (lam + Complex.sqrt (lam ^ 2 - 4 * dotProduct x
        (((completeGraph (Fin 3)).degMatrix ℂ - 1) *ᵥ y))) / 2 ∧
      μ ≠ (lam - Complex.sqrt (lam ^ 2 - 4 * dotProduct x
        (((completeGraph (Fin 3)).degMatrix ℂ - 1) *ᵥ y))) / 2 := by
  let G := completeGraph (Fin 3)
  let x : Fin 3 → ℂ := fun _ ↦ 1; let y : Fin 3 → ℂ := fun _ ↦ 1
  have hAx : G.adjMatrix ℂ *ᵥ x = (2 : ℂ) • x := by
    ext i; fin_cases i <;> simp [G, x, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hKy : iharaMatrix G ℂ *ᵥ Sum.elim (-(1 : ℂ) • y) y =
      (1 : ℂ) • Sum.elim (-(1 : ℂ) • y) y := by
    rw [iharaMatrix_mulVec_sumElim_neg_smul_eq_smul_iff]
    ext i; fin_cases i <;> simp [G, y, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      degMatrix] <;> norm_num
  have hy0 : y ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [y] at this
  have hx0 : x ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [x] at this
  have hxy0 : Sum.elim (-(1 : ℂ) • y) y ≠ 0 := fun h ↦ by
    have := congrFun h (Sum.inr 0); norm_num [y] at this
  have hdot : dotProduct x y = 3 := by simp [x, y, dotProduct]
  have hdeg_dot : dotProduct x ((G.degMatrix ℂ - 1) *ᵥ y) = 3 := by
    simp [G, x, y, dotProduct, Matrix.mulVec, degMatrix, Fin.sum_univ_three]; norm_num
  have hsq_ne : Complex.sqrt ((2 : ℂ) ^ 2 - 4 * 3) ≠ 0 := fun h0 ↦ by
    have hsq := Complex.sq_sqrt ((2 : ℂ) ^ 2 - 4 * 3); rw [h0] at hsq; norm_num at hsq
  refine ⟨1, 2, x, y, connected_top,
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨_, hxy0, hKy⟩, hKy,
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨x, hx0, hAx⟩, hAx,
    hxy0, hx0, hy0, by rw [hdot]; norm_num, ?_, ?_⟩
  · rw [hdeg_dot]; intro h; apply hsq_ne
    have h2 : (2 : ℂ) = 2 + Complex.sqrt ((2 : ℂ) ^ 2 - 4 * 3) := by linear_combination 2 * h
    linear_combination -h2
  · rw [hdeg_dot]; intro h; apply hsq_ne
    have h2 : (2 : ℂ) = 2 - Complex.sqrt ((2 : ℂ) ^ 2 - 4 * 3) := by linear_combination 2 * h
    linear_combination h2

/-- **Erratum 4 (universal refutation)** (`\label{thm:mu-equation}`, `draft.tex:625-630`): the
unnormalized quadratic formula of Proposition 5.3 is false as stated. -/
theorem not_iharaMatrix_eigenvalue_formula_unnormalized :
    ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → ∀ (μ lam : ℂ) (x y : V → ℂ),
        μ ∈ spectrum ℂ (iharaMatrix G ℂ) →
        iharaMatrix G ℂ *ᵥ Sum.elim (-μ • y) y = μ • Sum.elim (-μ • y) y →
        lam ∈ spectrum ℂ (G.adjMatrix ℂ) → G.adjMatrix ℂ *ᵥ x = lam • x → dotProduct x y ≠ 0 →
        μ = (lam + Complex.sqrt (lam ^ 2 - 4 * dotProduct x ((G.degMatrix ℂ - 1) *ᵥ y))) / 2 ∨
        μ = (lam - Complex.sqrt (lam ^ 2 - 4 * dotProduct x ((G.degMatrix ℂ - 1) *ᵥ y))) / 2) := by
  intro hall
  obtain ⟨μ, lam, x, y, hconn, hKmem, hK, hAmem, hA, _, _, _, hdot, hne1, hne2⟩ :=
    erratum_iharaMatrix_eigenvalue_formula_completeGraph_three
  rcases hall (Fin 3) (completeGraph (Fin 3)) hconn μ lam x y hKmem hK hAmem hA hdot with h | h
  exacts [hne1 h, hne2 h]

/-- **Proposition 5.3 (sharp repair, unnormalized)** (`\label{thm:mu-equation}`): if
`K *ᵥ [-μ y, y] = μ [-μ y, y]`, `A *ᵥ x = λ x`, and `x ⬝ᵥ y ≠ 0`, then
`μ = (λ ± √(λ² - 4 (xᵀ(D - I)y) / (xᵀ y))) / 2`. -/
theorem iharaMatrix_eigenvalue_eq_of_dotProduct_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ lam : ℂ} {x y : V → ℂ}
    (hK : iharaMatrix G ℂ *ᵥ Sum.elim (-μ • y) y = μ • Sum.elim (-μ • y) y)
    (hA : G.adjMatrix ℂ *ᵥ x = lam • x) (hxynz : dotProduct x y ≠ 0) :
    μ = (lam + Complex.sqrt
        (lam ^ 2 - 4 * dotProduct x ((G.degMatrix ℂ - 1) *ᵥ y) / dotProduct x y)) / 2 ∨
      μ = (lam - Complex.sqrt
        (lam ^ 2 - 4 * dotProduct x ((G.degMatrix ℂ - 1) *ᵥ y) / dotProduct x y)) / 2 := by
  have hquad : μ ^ 2 • y - μ • (G.adjMatrix ℂ *ᵥ y) + (G.degMatrix ℂ - 1) *ᵥ y = 0 :=
    (iharaMatrix_mulVec_sumElim_neg_smul_eq_smul_iff G μ y).mp hK
  have hdot0 : dotProduct x
      (μ ^ 2 • y - μ • (G.adjMatrix ℂ *ᵥ y) + (G.degMatrix ℂ - 1) *ᵥ y) = 0 := by
    rw [hquad, dotProduct_zero]
  have hxAy : dotProduct x (G.adjMatrix ℂ *ᵥ y) = lam * dotProduct x y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, G.transpose_adjMatrix, hA,
      smul_dotProduct, smul_eq_mul]
  rw [dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, hxAy] at hdot0
  have hscal : μ ^ 2 - lam * μ + dotProduct x ((G.degMatrix ℂ - 1) *ᵥ y) / dotProduct x y = 0 := by
    field_simp [hxynz]; linear_combination hdot0
  have hq := (complex_quadratic_eq_zero_iff lam
    (dotProduct x ((G.degMatrix ℂ - 1) *ᵥ y) / dotProduct x y) μ).mp hscal
  simpa only [mul_div_assoc] using hq

/-- **Proposition 5.3 (sharp repair, normalized)** (`\label{thm:mu-equation}`): when
`x ⬝ᵥ y = 1`, `μ = (λ ± √(λ² - 4 xᵀ(D - I)y)) / 2`. -/
theorem iharaMatrix_eigenvalue_eq_of_dotProduct_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ lam : ℂ} {x y : V → ℂ}
    (hK : iharaMatrix G ℂ *ᵥ Sum.elim (-μ • y) y = μ • Sum.elim (-μ • y) y)
    (hA : G.adjMatrix ℂ *ᵥ x = lam • x) (hxy1 : dotProduct x y = 1) :
    μ = (lam + Complex.sqrt (lam ^ 2 - 4 * dotProduct x ((G.degMatrix ℂ - 1) *ᵥ y))) / 2 ∨
      μ = (lam - Complex.sqrt (lam ^ 2 - 4 * dotProduct x ((G.degMatrix ℂ - 1) *ᵥ y))) / 2 := by
  have h := iharaMatrix_eigenvalue_eq_of_dotProduct_ne_zero G hK hA
    (by rw [hxy1]; exact one_ne_zero)
  simpa [hxy1] using h

/-- **Proposition 5.3 (real quadratic identity)**: for real `μ, λ` and `x, y : V → ℝ` with
`x ⬝ᵥ y = 1`, `μ² - λ μ + xᵀ(D - I)y = 0`. -/
theorem iharaMatrix_real_eigenvalue_quadratic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ lam : ℝ} {x y : V → ℝ}
    (hK : iharaMatrix G ℝ *ᵥ Sum.elim (-μ • y) y = μ • Sum.elim (-μ • y) y)
    (hA : G.adjMatrix ℝ *ᵥ x = lam • x) (hxy1 : dotProduct x y = 1) :
    μ ^ 2 - lam * μ + dotProduct x ((G.degMatrix ℝ - 1) *ᵥ y) = 0 := by
  have hquad : μ ^ 2 • y - μ • (G.adjMatrix ℝ *ᵥ y) + (G.degMatrix ℝ - 1) *ᵥ y = 0 :=
    (iharaMatrix_mulVec_sumElim_neg_smul_eq_smul_iff G μ y).mp hK
  have hdot0 : dotProduct x
      (μ ^ 2 • y - μ • (G.adjMatrix ℝ *ᵥ y) + (G.degMatrix ℝ - 1) *ᵥ y) = 0 := by
    rw [hquad, dotProduct_zero]
  have hxAy : dotProduct x (G.adjMatrix ℝ *ᵥ y) = lam * dotProduct x y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, G.transpose_adjMatrix, hA,
      smul_dotProduct, smul_eq_mul]
  rw [dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, hxAy, hxy1, mul_one] at hdot0
  linear_combination hdot0

/-- **Proposition 5.3 (real square-root form)**: for real `μ, λ` and `x, y : V → ℝ` with
`x ⬝ᵥ y = 1`, `4 xᵀ(D - I)y ≤ λ²` and `μ = (λ ± √(λ² - 4 xᵀ(D - I)y)) / 2`. -/
theorem iharaMatrix_real_eigenvalue_eq_of_dotProduct_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ lam : ℝ} {x y : V → ℝ}
    (hK : iharaMatrix G ℝ *ᵥ Sum.elim (-μ • y) y = μ • Sum.elim (-μ • y) y)
    (hA : G.adjMatrix ℝ *ᵥ x = lam • x) (hxy1 : dotProduct x y = 1) :
    4 * dotProduct x ((G.degMatrix ℝ - 1) *ᵥ y) ≤ lam ^ 2 ∧
      (μ = (lam + Real.sqrt (lam ^ 2 - 4 * dotProduct x ((G.degMatrix ℝ - 1) *ᵥ y))) / 2 ∨
        μ = (lam - Real.sqrt (lam ^ 2 - 4 * dotProduct x ((G.degMatrix ℝ - 1) *ᵥ y))) / 2) := by
  set c := dotProduct x ((G.degMatrix ℝ - 1) *ᵥ y)
  have hq := iharaMatrix_real_eigenvalue_quadratic G hK hA hxy1
  have hsq : (2 * μ - lam) ^ 2 = lam ^ 2 - 4 * c := by linear_combination 4 * hq
  have hnonneg : 0 ≤ lam ^ 2 - 4 * c := by rw [← hsq]; exact sq_nonneg _
  refine ⟨by linarith, ?_⟩
  have hfac : (2 * μ - lam - Real.sqrt (lam ^ 2 - 4 * c)) *
      (2 * μ - lam + Real.sqrt (lam ^ 2 - 4 * c)) = 0 := by
    calc (2 * μ - lam - Real.sqrt (lam ^ 2 - 4 * c)) *
          (2 * μ - lam + Real.sqrt (lam ^ 2 - 4 * c))
        = (2 * μ - lam) ^ 2 - Real.sqrt (lam ^ 2 - 4 * c) ^ 2 := by ring
      _ = (lam ^ 2 - 4 * c) - (lam ^ 2 - 4 * c) := by rw [hsq, Real.sq_sqrt hnonneg]
      _ = 0 := sub_self _
  rcases mul_eq_zero.mp hfac with h | h
  · left; linarith
  · right; linarith

end Prop53

/-! ### 3. Theorem 5.4: Lower Bound on the Modulus of All Eigenvalues of `B` -/

section Thm54

/-- **Theorem 5.4 (`\label{thm:smallest-eig}`, `draft.tex:687-739`)**: for any finite simple
graph `G` with minimum degree `2 ≤ G.minDegree`, every eigenvalue `μ ∈ spectrum ℂ B` satisfies
`1 ≤ ‖μ‖`. The Hermitian quadratic-form proof works for all graphs with `2 ≤ G.minDegree`
without requiring connectedness. -/
theorem one_le_norm_of_mem_spectrum_nonBacktrackingMatrix
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : 2 ≤ G.minDegree) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (nonBacktrackingMatrix G ℂ)) :
    1 ≤ ‖μ‖ := by
  by_cases hpm : μ = 1 ∨ μ = -1
  · rcases hpm with rfl | rfl <;> simp
  · have hmemK : μ ∈ spectrum ℂ (iharaMatrix G ℂ) := by
      have hset := spectrum_nonBacktrackingMatrix_diff_pm_one G ℂ
      have h1 : μ ∈ {z ∈ spectrum ℂ (nonBacktrackingMatrix G ℂ) | z ≠ 1 ∧ z ≠ -1} :=
        ⟨hμ, not_or.mp hpm⟩
      rw [hset] at h1
      exact h1.1
    obtain ⟨v, hv0, hKv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hmemK
    set y : V → ℂ := v ∘ Sum.inr
    have hveq : v = Sum.elim (-μ • y) y := eq_sumElim_of_iharaMatrix_mulVec_eq_smul G hKv
    have hy0 : y ≠ 0 := fun hy ↦ hv0 (by rw [hveq, hy, smul_zero]; ext (u | u) <;> rfl)
    have hquad : μ ^ 2 • y - μ • (G.adjMatrix ℂ *ᵥ y) + (G.degMatrix ℂ - 1) *ᵥ y = 0 := by
      rw [← iharaMatrix_mulVec_sumElim_neg_smul_eq_smul_iff G μ y, ← hveq]; exact hKv
    have hdot0 : dotProduct (star y)
        (μ ^ 2 • y - μ • (G.adjMatrix ℂ *ᵥ y) + (G.degMatrix ℂ - 1) *ᵥ y) = 0 := by
      rw [hquad, dotProduct_zero]
    let s : ℝ := ∑ u : V, ‖y u‖ ^ 2
    let r : ℝ := ∑ u : V, ((G.degree u : ℝ) - 1) * ‖y u‖ ^ 2
    let a : ℝ := ∑ u : V, ∑ w : V, if G.Adj u w then (star (y u) * y w).re else 0
    have hs_pos : 0 < s := by
      obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hy0
      exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hu₀))
        (Finset.single_le_sum (fun u _ ↦ sq_nonneg ‖y u‖) (Finset.mem_univ u₀))
    have hsr : s ≤ r := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      have hu2 : (2 : ℝ) ≤ G.degree u := by exact_mod_cast hmin.trans (G.minDegree_le_degree u)
      nlinarith [sq_nonneg ‖y u‖]
    have hconj_mul : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    have hsy : dotProduct (star y) y = (s : ℂ) := by
      simp only [dotProduct, Pi.star_apply, hconj_mul, s, Complex.ofReal_sum]
    have hry : dotProduct (star y) ((G.degMatrix ℂ - 1) *ᵥ y) = (r : ℂ) := by
      have hterm : ∀ u : V, star (y u) * (((G.degMatrix ℂ - 1) *ᵥ y) u) =
          ((((G.degree u : ℝ) - 1) * ‖y u‖ ^ 2 : ℝ) : ℂ) := fun u ↦ by
        simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, G.degMatrix_mulVec_apply]
        calc star (y u) * ((G.degree u : ℂ) * y u - y u)
            = ((G.degree u : ℂ) - 1) * (star (y u) * y u) := by ring
          _ = (((G.degree u : ℝ) - 1 : ℝ) : ℂ) * ((‖y u‖ ^ 2 : ℝ) : ℂ) := by
              rw [hconj_mul]; simp
          _ = ((((G.degree u : ℝ) - 1) * ‖y u‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      simp only [dotProduct, Pi.star_apply, hterm, r, Complex.ofReal_sum]
    have hay : dotProduct (star y) (G.adjMatrix ℂ *ᵥ y) = (a : ℂ) := by
      have hsum : dotProduct (star y) (G.adjMatrix ℂ *ᵥ y) =
          ∑ u : V, ∑ w : V, if G.Adj u w then star (y u) * y w else 0 := by
        simp only [dotProduct, Pi.star_apply, Matrix.mulVec, adjMatrix_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
        split_ifs <;> simp
      have hconj : star (dotProduct (star y) (G.adjMatrix ℂ *ᵥ y)) =
          dotProduct (star y) (G.adjMatrix ℂ *ᵥ y) := by
        rw [hsum, star_sum]
        simp_rw [star_sum, apply_ite star, star_zero, star_mul, star_star, mul_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
        simp only [G.adj_comm w u]
      have him : (dotProduct (star y) (G.adjMatrix ℂ *ᵥ y)).im = 0 := by
        have := congrArg Complex.im hconj
        simp only [Complex.star_def, Complex.conj_im] at this; linarith
      have hre : (dotProduct (star y) (G.adjMatrix ℂ *ᵥ y)).re = a := by
        rw [hsum, Complex.re_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Complex.re_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_; split_ifs <;> simp
      exact Complex.ext hre (by simpa using him)
    have hsw : ∀ u w : V, (star (y w) * y u).re = (star (y u) * y w).re := fun u w ↦ by
      have hst : star (star (y w) * y u) = star (y u) * y w := by simp [mul_comm]
      rw [← hst, Complex.star_def, Complex.conj_re]
    have hnorm_sub : ∀ u w : V, (star (y u - y w) * (y u - y w)).re =
        ‖y u‖ ^ 2 + ‖y w‖ ^ 2 - 2 * (star (y u) * y w).re := fun u w ↦ by
      have hid : star (y u - y w) * (y u - y w) =
          star (y u) * y u + star (y w) * y w - (star (y u) * y w + star (y w) * y u) := by
        simp only [star_sub]; ring
      rw [hid, Complex.sub_re, Complex.add_re, Complex.add_re, hconj_mul, hconj_mul,
        Complex.ofReal_re, Complex.ofReal_re, hsw]; ring
    have hnorm_add : ∀ u w : V, (star (y u + y w) * (y u + y w)).re =
        ‖y u‖ ^ 2 + ‖y w‖ ^ 2 + 2 * (star (y u) * y w).re := fun u w ↦ by
      have hid : star (y u + y w) * (y u + y w) =
          star (y u) * y u + star (y w) * y w + (star (y u) * y w + star (y w) * y u) := by
        simp only [star_add]; ring
      rw [hid, Complex.add_re, Complex.add_re, Complex.add_re, hconj_mul, hconj_mul,
        Complex.ofReal_re, Complex.ofReal_re, hsw]; ring
    have hrs_eq : ∑ u : V, ∑ w : V, (if G.Adj u w then ‖y u‖ ^ 2 else 0) = r + s := by
      have h1 : ∀ u : V, ∑ w : V, (if G.Adj u w then ‖y u‖ ^ 2 else 0) =
          (G.degree u : ℝ) * ‖y u‖ ^ 2 := fun u ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1
        rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
      simp_rw [h1, r, s, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ by ring
    have hrs_eq2 : ∑ u : V, ∑ w : V, (if G.Adj u w then ‖y w‖ ^ 2 else 0) = r + s := by
      rw [Finset.sum_comm]; simpa only [G.adj_comm] using hrs_eq
    have h2a : ∑ u : V, ∑ w : V, (if G.Adj u w then 2 * (star (y u) * y w).re else 0) =
        2 * a := by
      simp only [a, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> ring
    have ha_le : a ≤ r + s := by
      have hnn : 0 ≤ ∑ u : V, ∑ w : V,
          if G.Adj u w then (star (y u - y w) * (y u - y w)).re else 0 :=
        Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun w _ ↦ by
          split_ifs; · rw [hconj_mul, Complex.ofReal_re]; exact sq_nonneg _
          · exact le_rfl
      have hite : ∀ u w : V, (if G.Adj u w then (star (y u - y w) * (y u - y w)).re else 0) =
          (if G.Adj u w then ‖y u‖ ^ 2 else 0) + (if G.Adj u w then ‖y w‖ ^ 2 else 0) -
            (if G.Adj u w then 2 * (star (y u) * y w).re else 0) := fun u w ↦ by
        split_ifs; · exact hnorm_sub u w
        · ring
      simp_rw [hite, Finset.sum_sub_distrib, Finset.sum_add_distrib, hrs_eq, hrs_eq2, h2a] at hnn
      linarith
    have hneg_le_a : -(r + s) ≤ a := by
      have hnn : 0 ≤ ∑ u : V, ∑ w : V,
          if G.Adj u w then (star (y u + y w) * (y u + y w)).re else 0 :=
        Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun w _ ↦ by
          split_ifs; · rw [hconj_mul, Complex.ofReal_re]; exact sq_nonneg _
          · exact le_rfl
      have hite : ∀ u w : V, (if G.Adj u w then (star (y u + y w) * (y u + y w)).re else 0) =
          (if G.Adj u w then ‖y u‖ ^ 2 else 0) + (if G.Adj u w then ‖y w‖ ^ 2 else 0) +
            (if G.Adj u w then 2 * (star (y u) * y w).re else 0) := fun u w ↦ by
        split_ifs; · exact hnorm_add u w
        · ring
      simp_rw [hite, Finset.sum_add_distrib, hrs_eq, hrs_eq2, h2a] at hnn
      linarith
    rw [dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, hsy, hay, hry] at hdot0
    let a' : ℝ := a / s; let r' : ℝ := r / s
    have hr'_ge : 1 ≤ r' := (one_le_div hs_pos).mpr hsr
    have ha'_abs : |a'| ≤ r' + 1 := by
      rw [abs_div, abs_of_pos hs_pos, div_le_iff₀ hs_pos]
      have h1 : |a| ≤ r + s := abs_le.mpr ⟨hneg_le_a, ha_le⟩
      have h2 : (r' + 1) * s = r + s := by dsimp [r']; field_simp [hs_pos.ne']
      linarith
    have hqC : μ ^ 2 - (a' : ℂ) * μ + (r' : ℂ) = 0 := by
      have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      dsimp only [a', r']; push_cast; field_simp [hsC]; linear_combination hdot0
    by_cases him : μ.im = 0
    · have hqR : μ.re ^ 2 - a' * μ.re + r' = 0 := by
        simpa [sq, him] using congrArg Complex.re hqC
      have hnorm_eq : ‖μ‖ = |μ.re| := by
        have hμ : μ = (μ.re : ℂ) := Complex.ext rfl him
        nth_rw 1 [hμ]; rw [Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm_eq]; by_contra! hlt
      have ham : a' * μ.re ≤ (r' + 1) * |μ.re| := by
        refine (le_abs_self _).trans ?_; rw [abs_mul]
        exact mul_le_mul_of_nonneg_right ha'_abs (abs_nonneg μ.re)
      have hpos : 0 < (1 - |μ.re|) * (r' - |μ.re|) := mul_pos (by linarith) (by linarith)
      have hge0 : (1 - |μ.re|) * (r' - |μ.re|) ≤ 0 := by
        have hsq : |μ.re| ^ 2 = μ.re ^ 2 := sq_abs μ.re; nlinarith
      linarith
    · have him0 : (2 * μ.re - a') * μ.im = 0 := by
        have himC := congrArg Complex.im hqC
        simp only [sq, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.zero_im, zero_mul, add_zero] at himC
        linarith
      have h2re : 2 * μ.re = a' := sub_eq_zero.mp ((mul_eq_zero.mp him0).resolve_right him)
      have hre0 : μ.re ^ 2 - μ.im ^ 2 - a' * μ.re + r' = 0 := by
        have hreC := congrArg Complex.re hqC
        simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.zero_re] at hreC
        linear_combination hreC
      have hnorm_sq : ‖μ‖ ^ 2 = r' := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        linear_combination -hre0 + μ.re * (sub_eq_zero.mpr h2re)
      have h1_le_sq : (1 : ℝ) ^ 2 ≤ ‖μ‖ ^ 2 := by rw [one_pow, hnorm_sq]; exact hr'_ge
      exact (abs_le_of_sq_le_sq' h1_le_sq (norm_nonneg μ)).2

end Thm54

end Papers.arxiv_2011_09385
