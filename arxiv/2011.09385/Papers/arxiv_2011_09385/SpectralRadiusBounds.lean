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

import PaperLib.Combinatorics.SimpleGraph.PendantPruning
import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.LinearCombination
import Papers.arxiv_2011_09385.BlockDecomposition
import Papers.arxiv_2011_09385.EigenvalueBounds
import Papers.arxiv_2011_09385.RegularIrreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive

/-!
# Section 5 Spectral Radius Bounds for the Non-Backtracking Matrix

Formalization of Section 5 spectral-radius bounds (Proposition 5.5, Lemma 5.6, Theorem 5.7, and
Corollary 5.7.1 with sharp edge-vertex bound repair) for Cory Glover and Mark Kempton, *Spectral
properties of the non-backtracking matrix of a graph* (`arXiv:2011.09385v1`), placed strictly
inside `namespace Papers.arxiv_2011_09385` and proved under standard Lean axioms.

## Main declarations

- **Proposition 5.5** (inside `Papers.arxiv_2011_09385`):
  `Papers.arxiv_2011_09385.realSpectralRadius_nonBacktrackingMatrix_le_iharaMatrix`,
  `Papers.arxiv_2011_09385.realSpectralRadius_iharaMatrix_eq_nonBacktrackingMatrix`,
  `realSpectralRadius_iharaMatrix_eq_nonBacktrackingMatrix_of_not_isAcyclic`,
  `Papers.arxiv_2011_09385.one_lt_realSpectralRadius_nonBacktrackingMatrix`,
  `Papers.arxiv_2011_09385.one_lt_realSpectralRadius_iharaMatrix`.
- **Lemma 5.6**:
  `Papers.arxiv_2011_09385.exists_neg_smul_perron_of_iharaMatrix_mulVec`,
  `Papers.arxiv_2011_09385.forall_pos_of_iharaMatrix_mulVec_realSpectralRadius`,
  `Papers.arxiv_2011_09385.exists_pos_eigenvector_iharaMatrix_realSpectralRadius`.
- **Theorem 5.7** (inside `Papers.arxiv_2011_09385`):
  `four_mul_dotProduct_deg_sub_one_le_adjSpectralRadius_sq_of_eigenvectors`,
  `Papers.arxiv_2011_09385.four_mul_dotProduct_deg_sub_one_le_adjSpectralRadius_sq`,
  `Papers.arxiv_2011_09385.realSpectralRadius_nonBacktrackingMatrix_le`.
- **Corollary 5.7.1**:
  `Papers.arxiv_2011_09385.erratum_realSpectralRadius_upper_bound_completeGraph_three`,
  `Papers.arxiv_2011_09385.erratum_realSpectralRadius_upper_bound_completeGraph_five`,
  `Papers.arxiv_2011_09385.not_realSpectralRadius_upper_bound_literal_corollary`,
  `Papers.arxiv_2011_09385.adjSpectralRadius_le_sqrt_two_mul_card_edges_sub_card_add_one`,
  `Papers.arxiv_2011_09385.realSpectralRadius_nonBacktrackingMatrix_le_hong`.

## Source correspondence

`arXiv:2011.09385v1` — `draft.tex:748-836`:
- Proposition 5.5 (`draft.tex:748-764`):
  `realSpectralRadius_nonBacktrackingMatrix_le_iharaMatrix`,
  `realSpectralRadius_iharaMatrix_eq_nonBacktrackingMatrix`,
  `realSpectralRadius_iharaMatrix_eq_nonBacktrackingMatrix_of_not_isAcyclic`,
  `one_lt_realSpectralRadius_nonBacktrackingMatrix`, `one_lt_realSpectralRadius_iharaMatrix`.
- Lemma 5.6 (`draft.tex:771-800`):
  `exists_neg_smul_perron_of_iharaMatrix_mulVec`,
  `forall_pos_of_iharaMatrix_mulVec_realSpectralRadius`,
  `exists_pos_eigenvector_iharaMatrix_realSpectralRadius`.
- Theorem 5.7 (`draft.tex:802-827`):
  `four_mul_dotProduct_deg_sub_one_le_adjSpectralRadius_sq_of_eigenvectors`,
  `four_mul_dotProduct_deg_sub_one_le_adjSpectralRadius_sq`,
  `realSpectralRadius_nonBacktrackingMatrix_le`.
- Corollary 5.7.1 (`draft.tex:832-836`):
  `erratum_realSpectralRadius_upper_bound_completeGraph_three`,
  `erratum_realSpectralRadius_upper_bound_completeGraph_five`,
  `not_realSpectralRadius_upper_bound_literal_corollary`,
  `adjSpectralRadius_le_sqrt_two_mul_card_edges_sub_card_add_one`,
  `realSpectralRadius_nonBacktrackingMatrix_le_hong`.

## Formalization notes

- **Corollary 5.7.1 (`draft.tex:832-836`)**: The literal upper bound
  `(√(2m - n - 1) + √(2m - n - 4 d_min + 3)) / 2` misquotes Hong–Shu–Fang / Das–Kumar (`- 1`
  instead of `+ 1`) and fails on `completeGraph (Fin 3)` (`1 > √2 / 2`) and `completeGraph (Fin 5)`
  (`3 > (√14 + √2) / 2`, where both radicands `14` and `2` are positive). The sharp repair replaces
  `2m - n - 1` by `2m - n + 1` and `2m - n - 4 d_min + 3` by `2m - n - 4 d_min + 5`.
-/

public section

namespace Papers.arxiv_2011_09385

open Finset Matrix SimpleGraph
open scoped NNReal ENNReal

/-! ### 4. Proposition 5.5: Strict Lower Bound `1 < ρ(K) = ρ(B)` -/

section Prop55

/-- For any finite simple graph on a nonempty vertex type, `ρ(B) ≤ ρ(K)`. -/
theorem realSpectralRadius_nonBacktrackingMatrix_le_iharaMatrix
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (nonBacktrackingMatrix G ℝ).realSpectralRadius ≤ (iharaMatrix G ℝ).realSpectralRadius := by
  have h1 : (1 : ℂ) ∈ spectrum ℂ (iharaMatrix G ℂ) := one_mem_spectrum_iharaMatrix G ℂ
  have hof : ENNReal.ofReal (nonBacktrackingMatrix G ℝ).realSpectralRadius ≤
      ENNReal.ofReal (iharaMatrix G ℝ).realSpectralRadius := by
    rw [(nonBacktrackingMatrix G ℝ).ofReal_realSpectralRadius_eq,
      (iharaMatrix G ℝ).ofReal_realSpectralRadius_eq, spectralRadius_eq_of_unital,
      spectralRadius_eq_of_unital]
    refine iSup₂_le fun μ hμ ↦ ?_
    by_cases hpm : μ = 1 ∨ μ = -1
    · have hnorm1 : (‖μ‖₊ : ℝ≥0∞) = (‖(1 : ℂ)‖₊ : ℝ≥0∞) := by
        rcases hpm with rfl | rfl <;> simp
      rw [hnorm1]
      have h1' : (1 : ℂ) ∈ spectrum ℂ ((iharaMatrix G ℝ).map Complex.ofRealHom) := by
        simpa [map_iharaMatrix] using h1
      exact le_iSup₂_of_le (1 : ℂ) h1' le_rfl
    · have hset := spectrum_nonBacktrackingMatrix_diff_pm_one G ℂ
      have hμ' : μ ∈ {z ∈ spectrum ℂ (nonBacktrackingMatrix G ℂ) | z ≠ 1 ∧ z ≠ -1} := by
        refine ⟨?_, not_or.mp hpm⟩
        simpa [map_nonBacktrackingMatrix] using hμ
      rw [hset] at hμ'
      have hμK : μ ∈ spectrum ℂ ((iharaMatrix G ℝ).map Complex.ofRealHom) := by
        simpa [map_iharaMatrix] using hμ'.1
      exact le_iSup₂_of_le μ hμK le_rfl
  exact (ENNReal.ofReal_le_ofReal_iff (iharaMatrix G ℝ).realSpectralRadius_nonneg).mp hof

/-- Whenever `|V| ≤ #G.edgeFinset` and `Nonempty V`, `ρ(K) = ρ(B)`. -/
theorem realSpectralRadius_iharaMatrix_eq_nonBacktrackingMatrix
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hle : Fintype.card V ≤ #G.edgeFinset) :
    (iharaMatrix G ℝ).realSpectralRadius = (nonBacktrackingMatrix G ℝ).realSpectralRadius := by
  refine le_antisymm ?_ (realSpectralRadius_nonBacktrackingMatrix_le_iharaMatrix G)
  have hof : ENNReal.ofReal (iharaMatrix G ℝ).realSpectralRadius ≤
      ENNReal.ofReal (nonBacktrackingMatrix G ℝ).realSpectralRadius := by
    rw [(iharaMatrix G ℝ).ofReal_realSpectralRadius_eq,
      (nonBacktrackingMatrix G ℝ).ofReal_realSpectralRadius_eq, spectralRadius_eq_of_unital,
      spectralRadius_eq_of_unital]
    refine iSup₂_le fun μ hμ ↦ ?_
    have hμB : μ ∈ spectrum ℂ ((nonBacktrackingMatrix G ℝ).map Complex.ofRealHom) := by
      have hsub := spectrum_iharaMatrix_subset_spectrum_nonBacktrackingMatrix G ℂ hle
      have hμ' : μ ∈ spectrum ℂ (iharaMatrix G ℂ) := by simpa [map_iharaMatrix] using hμ
      simpa [map_nonBacktrackingMatrix] using hsub hμ'
    exact le_iSup₂_of_le μ hμB le_rfl
  exact (ENNReal.ofReal_le_ofReal_iff (nonBacktrackingMatrix G ℝ).realSpectralRadius_nonneg).mp hof

/-- For any connected non-acyclic finite simple graph `G`, `ρ(K) = ρ(B)`. -/
theorem realSpectralRadius_iharaMatrix_eq_nonBacktrackingMatrix_of_not_isAcyclic
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hnotacyc : ¬ G.IsAcyclic) :
    (iharaMatrix G ℝ).realSpectralRadius = (nonBacktrackingMatrix G ℝ).realSpectralRadius := by
  have : Nonempty V := hconn.nonempty
  have hcard := card_le_card_edgeFinset_add_one_of_connected G hconn
  have hne : Fintype.card V ≠ #G.edgeFinset + 1 := fun heq ↦ hnotacyc <|
    ((SimpleGraph.isTree_iff_connected_and_card).mpr ⟨hconn, by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← G.edgeFinset_card]
      exact heq.symm⟩).isAcyclic
  exact realSpectralRadius_iharaMatrix_eq_nonBacktrackingMatrix G (by omega)

/-- **Proposition 5.5 (`\label{thm:lower-bound-spectral-radius}`, `B` form)**: if `G` is
connected, not `2`-regular (not a cycle), and `2 ≤ G.minDegree`, then `1 < ρ(B)`. -/
theorem one_lt_realSpectralRadius_nonBacktrackingMatrix
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hnotcyc : ¬ G.IsRegularOfDegree 2) (hmin : 2 ≤ G.minDegree) :
    1 < (nonBacktrackingMatrix G ℝ).realSpectralRadius := by
  have : Nonempty V := hconn.nonempty
  have hirred := nonBacktrackingMatrix_isIrreducible_of_minDegree G hconn hnotcyc hmin
  have hv₀_ex : ∃ v₀ : V, 3 ≤ G.degree v₀ := by
    by_contra hno; push Not at hno; apply hnotcyc; intro v
    have h2 := hmin.trans (G.minDegree_le_degree v); have hlt := hno v; omega
  obtain ⟨v₀, hv₀⟩ := hv₀_ex
  rw [← G.card_neighborFinset_eq_degree] at hv₀
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v₀).card)
  let d₀ : G.Dart := ⟨(x, v₀), ((G.mem_neighborFinset v₀ x).mp hx).symm⟩
  have : Nonempty G.Dart := ⟨d₀⟩
  obtain ⟨r, w, u, _, hw_pos, hu_pos, hBw, huB, _⟩ :=
    Matrix.exists_left_right_perron_eigenvectors hirred
  have hr_eq : (nonBacktrackingMatrix G ℝ).realSpectralRadius = r :=
    Matrix.realSpectralRadius_eq_of_mulVec_eq_smul (nonBacktrackingMatrix_nonneg G ℝ) hw_pos hBw
  have hle_row : ∀ d ∈ (Finset.univ : Finset G.Dart),
      u d * 1 ≤ u d * (nonBacktrackingMatrix G ℝ *ᵥ (fun _ ↦ (1 : ℝ))) d := fun d _ ↦ by
    have hrow : (nonBacktrackingMatrix G ℝ *ᵥ (fun _ ↦ (1 : ℝ))) d = (G.degree d.snd : ℝ) - 1 := by
      simp only [Matrix.mulVec, dotProduct, mul_one]; rw [sum_nonBacktrackingMatrix_row]
    have h2 : (2 : ℝ) ≤ G.degree d.snd := by exact_mod_cast hmin.trans (G.minDegree_le_degree _)
    rw [hrow, mul_one]; exact le_mul_of_one_le_right (hu_pos d).le (by linarith)
  have hlt_row : u d₀ * 1 < u d₀ * (nonBacktrackingMatrix G ℝ *ᵥ (fun _ ↦ (1 : ℝ))) d₀ := by
    have hrow : (nonBacktrackingMatrix G ℝ *ᵥ (fun _ ↦ (1 : ℝ))) d₀ =
        (G.degree v₀ : ℝ) - 1 := by
      simp only [Matrix.mulVec, dotProduct, mul_one]; exact sum_nonBacktrackingMatrix_row G ℝ d₀
    have h3 : (3 : ℝ) ≤ G.degree v₀ := by rw [← G.card_neighborFinset_eq_degree]; exact_mod_cast hv₀
    rw [hrow, mul_one]; exact lt_mul_of_one_lt_right (hu_pos d₀) (by linarith)
  have hsum_lt := Finset.sum_lt_sum hle_row ⟨d₀, Finset.mem_univ d₀, hlt_row⟩
  have hrhs : ∑ d : G.Dart, u d * (nonBacktrackingMatrix G ℝ *ᵥ (fun _ ↦ (1 : ℝ))) d =
      r * ∑ d : G.Dart, u d := by
    change u ⬝ᵥ (nonBacktrackingMatrix G ℝ *ᵥ (fun _ ↦ (1 : ℝ))) = _
    rw [Matrix.dotProduct_mulVec, huB, smul_dotProduct, smul_eq_mul]; simp [dotProduct]
  have husum : 0 < ∑ d : G.Dart, u d := Finset.sum_pos (fun d _ ↦ hu_pos d) Finset.univ_nonempty
  have h1_lt_r : 1 < r := by
    have h1 : (∑ d : G.Dart, u d) < r * (∑ d : G.Dart, u d) := by
      simpa [mul_one, hrhs] using hsum_lt
    nlinarith
  rwa [hr_eq]

/-- **Proposition 5.5 (`\label{thm:lower-bound-spectral-radius}`, `K` form)**: if `G` is
connected, not `2`-regular (not a cycle), and `2 ≤ G.minDegree`, then `1 < ρ(K)`. -/
theorem one_lt_realSpectralRadius_iharaMatrix
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hnotcyc : ¬ G.IsRegularOfDegree 2) (hmin : 2 ≤ G.minDegree) :
    1 < (iharaMatrix G ℝ).realSpectralRadius := by
  have : Nonempty V := hconn.nonempty
  rw [realSpectralRadius_iharaMatrix_eq_nonBacktrackingMatrix G
    (card_le_card_edgeFinset_of_two_le_minDegree G hmin)]
  exact one_lt_realSpectralRadius_nonBacktrackingMatrix G hconn hnotcyc hmin

end Prop55

/-! ### 5. Lemma 5.6: Positivity of the Perron-Eigenvalue `y`-Component for `K` -/

section Lemma56

/-- **Lemma 5.6 (lifted Perron proportionality)** (`\label{thm:y-positive}`, `draft.tex:771-800`):
if `y` satisfies `K *ᵥ [-ρ(K) y, y] = ρ(K) [-ρ(K) y, y]` with `∃ k, 0 < y k`, then its lifted
vector `fromCols S Tᵀ *ᵥ [-ρ(K) y, y]` is a strictly negative scalar multiple `c • w_perron`
(`c < 0`) of any positive right Perron eigenvector `w_perron` of `B`. -/
theorem exists_neg_smul_perron_of_iharaMatrix_mulVec
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hnotcyc : ¬ G.IsRegularOfDegree 2) (hmin : 2 ≤ G.minDegree)
    {y : V → ℝ}
    (hKy : iharaMatrix G ℝ *ᵥ Sum.elim (-(iharaMatrix G ℝ).realSpectralRadius • y) y =
      (iharaMatrix G ℝ).realSpectralRadius •
        Sum.elim (-(iharaMatrix G ℝ).realSpectralRadius • y) y)
    (hyk : ∃ k : V, 0 < y k)
    {w_perron : G.Dart → ℝ} (hw_pos : ∀ d : G.Dart, 0 < w_perron d)
    (hBw : nonBacktrackingMatrix G ℝ *ᵥ w_perron =
      (nonBacktrackingMatrix G ℝ).realSpectralRadius • w_perron) :
    ∃ c : ℝ, c < 0 ∧
      Matrix.fromCols (dartHeadMatrix G ℝ) (dartTailMatrix G ℝ)ᵀ *ᵥ
        Sum.elim (-(iharaMatrix G ℝ).realSpectralRadius • y) y = c • w_perron := by
  have : Nonempty V := hconn.nonempty
  have hcard_le : Fintype.card V ≤ #G.edgeFinset :=
    card_le_card_edgeFinset_of_two_le_minDegree G hmin
  have hρ_eq : (iharaMatrix G ℝ).realSpectralRadius =
      (nonBacktrackingMatrix G ℝ).realSpectralRadius :=
    realSpectralRadius_iharaMatrix_eq_nonBacktrackingMatrix G hcard_le
  have hρ_gt1 : 1 < (iharaMatrix G ℝ).realSpectralRadius :=
    one_lt_realSpectralRadius_iharaMatrix G hconn hnotcyc hmin
  let ρ : ℝ := (iharaMatrix G ℝ).realSpectralRadius
  let w' : G.Dart → ℝ :=
    Matrix.fromCols (dartHeadMatrix G ℝ) (dartTailMatrix G ℝ)ᵀ *ᵥ Sum.elim (-ρ • y) y
  have hBw' : nonBacktrackingMatrix G ℝ *ᵥ w' =
      (nonBacktrackingMatrix G ℝ).realSpectralRadius • w' := by
    have h1 := nonBacktrackingMatrix_mulVec_fromCols_dartHead_transpose_dartTail G hKy
    simpa [w', ρ, hρ_eq] using h1
  have hirred := nonBacktrackingMatrix_isIrreducible_of_minDegree G hconn hnotcyc hmin
  obtain ⟨c, hc⟩ := hirred.exists_eq_smul_of_mulVec_eq_smul hw_pos hBw hBw'
  refine ⟨c, ?_, hc⟩
  rcases lt_trichotomy c 0 with hlt | rfl | hgt
  · exact hlt
  · exfalso
    have hv_ne : Sum.elim (-ρ • y) y ≠ 0 := fun h0 ↦ by
      obtain ⟨k, hk⟩ := hyk
      have := congrFun h0 (Sum.inr k)
      simp at this
      linarith
    have hw'_ne := fromCols_dartHead_transpose_dartTail_mulVec_ne_zero G hKy hv_ne
      (ne_of_gt hρ_gt1) (by linarith)
    rw [zero_smul] at hc
    exact hw'_ne hc
  · exfalso
    obtain ⟨k, hk⟩ := hyk
    have hk_deg : 2 ≤ G.degree k := hmin.trans (G.minDegree_le_degree k)
    rw [← G.card_neighborFinset_eq_degree] at hk_deg
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset k).card)
    have hki : G.Adj k i := (G.mem_neighborFinset k i).mp hi
    let d₁ : G.Dart := ⟨(k, i), hki⟩
    let d₂ : G.Dart := ⟨(i, k), hki.symm⟩
    have h1 : 0 < w' d₁ := by rw [hc]; exact mul_pos hgt (hw_pos d₁)
    have h2 : 0 < w' d₂ := by rw [hc]; exact mul_pos hgt (hw_pos d₂)
    have hd1 : w' d₁ = y k - ρ * y i := by simp [w', d₁]; ring
    have hd2 : w' d₂ = y i - ρ * y k := by simp [w', d₂]; ring
    rw [hd1] at h1
    rw [hd2] at h2
    have hmul : ρ * (ρ * y k) < ρ * y i :=
      mul_lt_mul_of_pos_left (sub_pos.mp h2) (by linarith)
    have hlt' : ρ ^ 2 * y k < y k := by nlinarith
    have hsq1 : 1 < ρ ^ 2 := by nlinarith
    nlinarith

/-- **Lemma 5.6 (`\label{thm:y-positive}`, entrywise positivity)** (`draft.tex:771-800`): if `G`
is connected, not `2`-regular, and `2 ≤ G.minDegree`, then any `y : V → ℝ` with
`K *ᵥ [-ρ(K) y, y] = ρ(K) [-ρ(K) y, y]` and `∃ k, 0 < y k` satisfies `∀ v, 0 < y v`. -/
theorem forall_pos_of_iharaMatrix_mulVec_realSpectralRadius
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hnotcyc : ¬ G.IsRegularOfDegree 2) (hmin : 2 ≤ G.minDegree)
    {y : V → ℝ}
    (hKy : iharaMatrix G ℝ *ᵥ Sum.elim (-(iharaMatrix G ℝ).realSpectralRadius • y) y =
      (iharaMatrix G ℝ).realSpectralRadius •
        Sum.elim (-(iharaMatrix G ℝ).realSpectralRadius • y) y)
    (hyk : ∃ k : V, 0 < y k) : ∀ v : V, 0 < y v := by
  have hirred := nonBacktrackingMatrix_isIrreducible_of_minDegree G hconn hnotcyc hmin
  have : Nonempty V := hconn.nonempty
  obtain ⟨k, hk⟩ := hyk
  have hk_deg : 2 ≤ G.degree k := hmin.trans (G.minDegree_le_degree k)
  rw [← G.card_neighborFinset_eq_degree] at hk_deg
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset k).card)
  have : Nonempty G.Dart := ⟨⟨(k, i), (G.mem_neighborFinset k i).mp hi⟩⟩
  obtain ⟨r, w_perron, _, _, hw_pos, _, hBw, _, _⟩ :=
    Matrix.exists_left_right_perron_eigenvectors hirred
  have hr_eq : (nonBacktrackingMatrix G ℝ).realSpectralRadius = r :=
    Matrix.realSpectralRadius_eq_of_mulVec_eq_smul (nonBacktrackingMatrix_nonneg G ℝ) hw_pos hBw
  rw [← hr_eq] at hBw
  obtain ⟨c, hc_neg, hc⟩ := exists_neg_smul_perron_of_iharaMatrix_mulVec G hconn hnotcyc hmin hKy
    ⟨k, hk⟩ hw_pos hBw
  have hρ_pos : 0 < (iharaMatrix G ℝ).realSpectralRadius :=
    zero_lt_one.trans (one_lt_realSpectralRadius_iharaMatrix G hconn hnotcyc hmin)
  have hadj_pos : ∀ {u w : V}, G.Adj u w → 0 < y u → 0 < y w := fun {u w} huw hu ↦ by
    let d : G.Dart := ⟨(u, w), huw⟩
    have hd_neg : (Matrix.fromCols (dartHeadMatrix G ℝ) (dartTailMatrix G ℝ)ᵀ *ᵥ
        Sum.elim (-(iharaMatrix G ℝ).realSpectralRadius • y) y) d < 0 := by
      rw [hc, Pi.smul_apply, smul_eq_mul]
      exact mul_neg_of_neg_of_pos hc_neg (hw_pos d)
    simp only [d, fromCols_dartHead_transpose_dartTail_mulVec_apply, Sum.elim_inl, Sum.elim_inr,
      Pi.smul_apply, smul_eq_mul] at hd_neg
    have hmul_pos : 0 < (iharaMatrix G ℝ).realSpectralRadius * y w := by linarith
    exact pos_of_mul_pos_right hmul_pos hρ_pos.le
  have hwalk_pos : ∀ {u w : V} (p : G.Walk u w), 0 < y u → 0 < y w := fun p hu ↦ by
    induction p with
    | nil => exact hu
    | cons hadj _ ih => exact ih (hadj_pos hadj hu)
  intro v
  obtain ⟨p⟩ := hconn k v
  exact hwalk_pos p hk

/-- **Lemma 5.6 (`\label{thm:y-positive}`, existence)** (`draft.tex:771-800`): if `G` is
connected, not `2`-regular, and `2 ≤ G.minDegree`, then `iharaMatrix G ℝ` admits an eigenvector
`Sum.elim (-ρ(K) • y) y` for `ρ(K)` with `∀ v, 0 < y v`. -/
theorem exists_pos_eigenvector_iharaMatrix_realSpectralRadius
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hnotcyc : ¬ G.IsRegularOfDegree 2) (hmin : 2 ≤ G.minDegree) :
    ∃ y : V → ℝ, (∀ v : V, 0 < y v) ∧
      iharaMatrix G ℝ *ᵥ Sum.elim (-(iharaMatrix G ℝ).realSpectralRadius • y) y =
        (iharaMatrix G ℝ).realSpectralRadius •
          Sum.elim (-(iharaMatrix G ℝ).realSpectralRadius • y) y := by
  have : Nonempty V := hconn.nonempty
  have hirred := nonBacktrackingMatrix_isIrreducible_of_minDegree G hconn hnotcyc hmin
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hv₀_deg : 2 ≤ G.degree v₀ := hmin.trans (G.minDegree_le_degree v₀)
  rw [← G.card_neighborFinset_eq_degree] at hv₀_deg
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v₀).card)
  have : Nonempty G.Dart := ⟨⟨(v₀, w₀), (G.mem_neighborFinset v₀ w₀).mp hw₀⟩⟩
  obtain ⟨r, u, _, _, hu_pos, _, hBu, _, _⟩ :=
    Matrix.exists_left_right_perron_eigenvectors hirred
  have hr_eq : (nonBacktrackingMatrix G ℝ).realSpectralRadius = r :=
    Matrix.realSpectralRadius_eq_of_mulVec_eq_smul (nonBacktrackingMatrix_nonneg G ℝ) hu_pos hBu
  have hcard_le : Fintype.card V ≤ #G.edgeFinset :=
    card_le_card_edgeFinset_of_two_le_minDegree G hmin
  have hρ_eq : (iharaMatrix G ℝ).realSpectralRadius = r :=
    (realSpectralRadius_iharaMatrix_eq_nonBacktrackingMatrix G hcard_le).trans hr_eq
  have hρ_gt1 : 1 < (iharaMatrix G ℝ).realSpectralRadius :=
    one_lt_realSpectralRadius_iharaMatrix G hconn hnotcyc hmin
  let ρ := (iharaMatrix G ℝ).realSpectralRadius
  have hu_ne : u ≠ 0 := fun h0 ↦ (hu_pos ⟨(v₀, w₀), (G.mem_neighborFinset v₀ w₀).mp hw₀⟩).ne'
    (by simp [h0])
  have hB_spec : ρ ∈ spectrum ℝ (nonBacktrackingMatrix G ℝ) :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨u, hu_ne, by simpa [ρ, hρ_eq] using hBu⟩
  have hK_spec : ρ ∈ spectrum ℝ (iharaMatrix G ℝ) := by
    have hset := spectrum_nonBacktrackingMatrix_diff_pm_one G ℝ
    have h1 : ρ ∈ {z ∈ spectrum ℝ (nonBacktrackingMatrix G ℝ) | z ≠ 1 ∧ z ≠ -1} :=
      ⟨hB_spec, ne_of_gt hρ_gt1, by linarith⟩
    rw [hset] at h1
    exact h1.1
  obtain ⟨z, hz0, hKz⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hK_spec
  set y₀ : V → ℝ := z ∘ Sum.inr
  have hzeq : z = Sum.elim (-ρ • y₀) y₀ := eq_sumElim_of_iharaMatrix_mulVec_eq_smul G hKz
  have hy₀_ne : y₀ ≠ 0 := fun h0 ↦ hz0 (by rw [hzeq, h0, smul_zero]; ext (a | a) <;> rfl)
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hy₀_ne
  let y : V → ℝ := if 0 < y₀ k then y₀ else -y₀
  have hKy : iharaMatrix G ℝ *ᵥ Sum.elim (-ρ • y) y = ρ • Sum.elim (-ρ • y) y := by
    dsimp only [y]
    split_ifs
    · exact hzeq ▸ hKz
    · have hneg : Sum.elim (-ρ • (-y₀)) (-y₀) = -z := by
        rw [hzeq]; ext (a | a) <;> simp [smul_neg, neg_neg]
      rw [hneg, Matrix.mulVec_neg, hKz, smul_neg]
  have hyk : ∃ k : V, 0 < y k := ⟨k, by
    dsimp only [y]
    split_ifs with hlt
    · exact hlt
    · exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hlt) hk)⟩
  exact ⟨y, forall_pos_of_iharaMatrix_mulVec_realSpectralRadius G hconn hnotcyc hmin hKy hyk, hKy⟩

end Lemma56

/-! ### 6. Theorem 5.7: Adjacency Spectral Radius Upper Bound on `ρ(B)` -/

section Thm57

/-- **Discriminant nonnegativity for normalized real eigenvectors**: for any `x, y : V → ℝ` with
`A x = ρ(A) x`, `K [-ρ(K) y, y] = ρ(K) [-ρ(K) y, y]`, and `x ⬝ᵥ y = 1`, we automatically have
`4 xᵀ(D - I)y ≤ ρ(A)²`. -/
theorem four_mul_dotProduct_deg_sub_one_le_adjSpectralRadius_sq_of_eigenvectors
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {x y : V → ℝ} (hx : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hKy : iharaMatrix G ℝ *ᵥ Sum.elim (-(iharaMatrix G ℝ).realSpectralRadius • y) y =
      (iharaMatrix G ℝ).realSpectralRadius •
        Sum.elim (-(iharaMatrix G ℝ).realSpectralRadius • y) y)
    (hxy1 : dotProduct x y = 1) :
    4 * dotProduct x ((G.degMatrix ℝ - 1) *ᵥ y) ≤ G.adjSpectralRadius ^ 2 :=
  (iharaMatrix_real_eigenvalue_eq_of_dotProduct_eq_one G hKy hx hxy1).1

/-- **Existence of normalized positive Perron eigenvectors satisfying `4 xᵀ(D - I)y ≤ ρ(A)²`**:
under the hypotheses of Lemma 5.6, positive normalized eigenvectors `x, y > 0` with `x ⬝ᵥ y = 1`
exist and automatically satisfy `ρ(A) ≥ 2 √(xᵀ(D - I)y)`. -/
theorem four_mul_dotProduct_deg_sub_one_le_adjSpectralRadius_sq
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hnotcyc : ¬ G.IsRegularOfDegree 2) (hmin : 2 ≤ G.minDegree) :
    ∃ x y : V → ℝ, (∀ v : V, 0 < x v) ∧ (∀ v : V, 0 < y v) ∧ x ⬝ᵥ y = 1 ∧
      G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x ∧
      iharaMatrix G ℝ *ᵥ Sum.elim (-(iharaMatrix G ℝ).realSpectralRadius • y) y =
        (iharaMatrix G ℝ).realSpectralRadius •
          Sum.elim (-(iharaMatrix G ℝ).realSpectralRadius • y) y ∧
      4 * dotProduct x ((G.degMatrix ℝ - 1) *ᵥ y) ≤ G.adjSpectralRadius ^ 2 := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨x, hx_pos, _, hx_eig⟩ := hconn.exists_pos_unit_eigenvector_adjSpectralRadius
  obtain ⟨y₀, hy₀_pos, hy₀_eig⟩ :=
    exists_pos_eigenvector_iharaMatrix_realSpectralRadius G hconn hnotcyc hmin
  have hxy_pos : 0 < dotProduct x y₀ :=
    Finset.sum_pos (fun v _ ↦ mul_pos (hx_pos v) (hy₀_pos v)) Finset.univ_nonempty
  let y : V → ℝ := (dotProduct x y₀)⁻¹ • y₀
  have hy_pos : ∀ v : V, 0 < y v := fun v ↦ mul_pos (inv_pos.mpr hxy_pos) (hy₀_pos v)
  have hxy1 : dotProduct x y = 1 := by
    rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hxy_pos.ne']
  have hKy : iharaMatrix G ℝ *ᵥ Sum.elim (-(iharaMatrix G ℝ).realSpectralRadius • y) y =
      (iharaMatrix G ℝ).realSpectralRadius •
        Sum.elim (-(iharaMatrix G ℝ).realSpectralRadius • y) y := by
    have hsm : Sum.elim (-(iharaMatrix G ℝ).realSpectralRadius • y) y =
        (dotProduct x y₀)⁻¹ • Sum.elim (-(iharaMatrix G ℝ).realSpectralRadius • y₀) y₀ := by
      ext (v | v) <;> simp [y, smul_smul]; ring
    rw [hsm, Matrix.mulVec_smul, hy₀_eig, smul_comm]
  exact ⟨x, y, hx_pos, hy_pos, hxy1, hx_eig, hKy,
    four_mul_dotProduct_deg_sub_one_le_adjSpectralRadius_sq_of_eigenvectors G hx_eig hKy hxy1⟩

private lemma realSpectralRadius_nonBacktrackingMatrix_le_of_minDegree
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hnotacyc : ¬ G.IsAcyclic) (hmin : 2 ≤ G.minDegree) :
    (nonBacktrackingMatrix G ℝ).realSpectralRadius ≤
      (G.adjSpectralRadius + Real.sqrt (G.adjSpectralRadius ^ 2 - 4 * ((G.minDegree : ℝ) - 1))) /
        2 := by
  have : Nonempty V := hconn.nonempty
  have h3 : 3 ≤ Fintype.card V := SimpleGraph.three_le_card_of_not_isAcyclic hnotacyc
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_cases hreg2 : G.IsRegularOfDegree 2
  · have hB1 : (nonBacktrackingMatrix G ℝ).realSpectralRadius = 1 := by
      rw [realSpectralRadius_nonBacktrackingMatrix_eq_sub_one_of_isRegularOfDegree
        G hconn hreg2]; norm_num
    have hA2 : G.adjSpectralRadius = 2 := by
      rw [adjSpectralRadius_eq_of_isRegularOfDegree G hreg2]; norm_num
    rw [hB1, hA2, hreg2.minDegree_eq]; norm_num
  · obtain ⟨x, y, hx_pos, hy_pos, hxy1, hx_eig, hKy, h4le⟩ :=
      four_mul_dotProduct_deg_sub_one_le_adjSpectralRadius_sq G hconn hreg2 hmin
    have hKeqB : (iharaMatrix G ℝ).realSpectralRadius =
        (nonBacktrackingMatrix G ℝ).realSpectralRadius :=
      realSpectralRadius_iharaMatrix_eq_nonBacktrackingMatrix_of_not_isAcyclic G hconn hnotacyc
    have hq := iharaMatrix_real_eigenvalue_quadratic G hKy hx_eig hxy1
    set c : ℝ := dotProduct x ((G.degMatrix ℝ - 1) *ᵥ y)
    have hsq : (2 * (iharaMatrix G ℝ).realSpectralRadius - G.adjSpectralRadius) ^ 2 =
        G.adjSpectralRadius ^ 2 - 4 * c := by linear_combination 4 * hq
    have hle_sqrt : 2 * (iharaMatrix G ℝ).realSpectralRadius - G.adjSpectralRadius ≤
        Real.sqrt (G.adjSpectralRadius ^ 2 - 4 * c) :=
      Real.le_sqrt_of_sq_le (le_of_eq hsq)
    have hmin_le_c : (G.minDegree : ℝ) - 1 ≤ c := by
      have hterm : ∀ v : V, ((G.minDegree : ℝ) - 1) * (x v * y v) ≤
          x v * ((G.degMatrix ℝ - 1) *ᵥ y) v := fun v ↦ by
        simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, G.degMatrix_mulVec_apply]
        have hdeg : (G.minDegree : ℝ) ≤ G.degree v := by
          exact_mod_cast G.minDegree_le_degree v
        have hxyv : 0 ≤ x v * y v := mul_nonneg (hx_pos v).le (hy_pos v).le
        nlinarith
      have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hterm v
      rw [← Finset.mul_sum] at hsum
      have hdot : ∑ v : V, x v * y v = 1 := by simpa [dotProduct] using hxy1
      rw [hdot, mul_one] at hsum; exact hsum
    have hsqrt_le : Real.sqrt (G.adjSpectralRadius ^ 2 - 4 * c) ≤
        Real.sqrt (G.adjSpectralRadius ^ 2 - 4 * ((G.minDegree : ℝ) - 1)) :=
      Real.sqrt_le_sqrt (by linarith)
    rw [hKeqB] at hle_sqrt; linarith

/-- **Theorem 5.7 (`\label{thm:upper-bound}`, `draft.tex:802-806`)**: for every connected finite
simple graph `G`, `ρ(B) ≤ (ρ(A) + √(ρ(A)² - 4 (d_min - 1))) / 2`. The condition
`ρ(A) ≥ 2 √(xᵀ(D - I)y)` from the paper always holds for the normalized positive Perron
eigenvectors and is therefore redundant. -/
theorem realSpectralRadius_nonBacktrackingMatrix_le
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) :
    (nonBacktrackingMatrix G ℝ).realSpectralRadius ≤
      (G.adjSpectralRadius + Real.sqrt (G.adjSpectralRadius ^ 2 - 4 * ((G.minDegree : ℝ) - 1))) /
        2 := by
  by_cases hacyc : G.IsAcyclic
  · have hzero := realSpectralRadius_nonBacktrackingMatrix_of_isTree G ⟨hconn, hacyc⟩
    rw [hzero]
    exact div_nonneg (add_nonneg G.adjSpectralRadius_nonneg (Real.sqrt_nonneg _)) (by norm_num)
  · obtain ⟨S, hS_ne, hS_conn, hS_notacyc, hS_deg, hS_rad, hall_eq⟩ :=
      exists_core_induce_of_not_isAcyclic G hconn hacyc
    let G' := G.induce (S : Set V)
    have : Nonempty (S : Set V) := hS_ne.to_subtype
    have hmin' : 2 ≤ G'.minDegree := G'.le_minDegree_of_forall_le_degree 2 hS_deg
    have hB' := realSpectralRadius_nonBacktrackingMatrix_le_of_minDegree G' hS_conn hS_notacyc hmin'
    by_cases hSuniv : S = Finset.univ
    · have hall2 : ∀ v : V, 2 ≤ G.degree v := fun v ↦ by
        have hvS : v ∈ S := hSuniv ▸ Finset.mem_univ v
        have hdeg_eq : G'.degree ⟨v, hvS⟩ = G.degree v := by
          classical
          rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun z _ ↦ z.1)
            (fun z hz ↦ (G.mem_neighborFinset v z.1).mpr ((G'.mem_neighborFinset _ _).mp hz))
            (fun _ _ _ _ h ↦ Subtype.ext h) fun y hy ↦
            ⟨⟨y, hSuniv ▸ Finset.mem_univ y⟩,
              (G'.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset v y).mp hy), rfl⟩
        rw [← hdeg_eq]; exact hS_deg ⟨v, hvS⟩
      have : Nonempty V := hconn.nonempty
      exact realSpectralRadius_nonBacktrackingMatrix_le_of_minDegree G hconn hacyc
        (G.le_minDegree_of_forall_le_degree 2 hall2)
    · have hSlt : (S : Set V) ≠ Set.univ := fun heq ↦
        hSuniv (Finset.eq_univ_iff_forall.mpr fun v ↦ Finset.mem_coe.mp (heq ▸ Set.mem_univ v))
      have hA_lt : G'.adjSpectralRadius < G.adjSpectralRadius :=
        hconn.adjSpectralRadius_induce_lt_of_ssubset hS_ne hSlt
      have hB'_le_A' : (nonBacktrackingMatrix G' ℝ).realSpectralRadius ≤ G'.adjSpectralRadius := by
        have h2' : (2 : ℝ) ≤ G'.minDegree := by exact_mod_cast hmin'
        have hsqrt_le : Real.sqrt (G'.adjSpectralRadius ^ 2 - 4 * ((G'.minDegree : ℝ) - 1)) ≤
            G'.adjSpectralRadius :=
          (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq G'.adjSpectralRadius_nonneg)
        linarith
      have hnot_all : ¬ ∀ v : V, 2 ≤ G.degree v := fun h ↦ hSuniv (hall_eq h)
      push Not at hnot_all; obtain ⟨v, hv⟩ := hnot_all
      have h3 : 3 ≤ Fintype.card V := SimpleGraph.three_le_card_of_not_isAcyclic hacyc
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      have hmin1 : 1 ≤ G.minDegree := hconn.preconnected.minDegree_pos_of_nontrivial
      have hle_deg : G.minDegree ≤ G.degree v := G.minDegree_le_degree v
      have hmin_eq1 : G.minDegree = 1 := by omega
      rw [hmin_eq1]
      have hrhs : (G.adjSpectralRadius +
          Real.sqrt (G.adjSpectralRadius ^ 2 - 4 * (((1 : ℕ) : ℝ) - 1))) / 2 =
          G.adjSpectralRadius := by norm_num [Real.sqrt_sq G.adjSpectralRadius_nonneg]
      rw [hrhs, hS_rad]; exact hB'_le_A'.trans hA_lt.le

end Thm57

/-! ### 7. Corollary 5.7.1: Edge-Vertex Bound and Erratum 5 -/

section Cor571

private lemma card_edgeFinset_completeGraph (n : ℕ) :
    #(completeGraph (Fin n)).edgeFinset = n * (n - 1) / 2 := by
  have hsum := (completeGraph (Fin n)).sum_degrees_eq_twice_card_edges
  have hdeg : ∑ _v : Fin n, (completeGraph (Fin n)).degree _v = n * (n - 1) := by
    simp [Finset.sum_const, smul_eq_mul]
  rw [hdeg] at hsum
  omega

/-- **Erratum 5 disproof (`K₃`)** (Corollary 5.7.1, `draft.tex:832-836`): on
`completeGraph (Fin 3)`, with `x = (1, 1, 1)` and `y = (1/3, 1/3, 1/3)`, `G` is connected and
`ρ(A) ≥ 2 √(xᵀ(D - I)y)` holds, yet the literal bound
`(√(2m - n - 1) + √(2m - n - 4 d_min + 3)) / 2 = √2 / 2 < 1 = ρ(B)` fails. -/
theorem erratum_realSpectralRadius_upper_bound_completeGraph_three :
    let G := completeGraph (Fin 3)
    let x : Fin 3 → ℝ := fun _ ↦ 1
    let y : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
    G.Connected ∧
      dotProduct x y = 1 ∧
      G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x ∧
      iharaMatrix G ℝ *ᵥ Sum.elim (-(iharaMatrix G ℝ).realSpectralRadius • y) y =
        (iharaMatrix G ℝ).realSpectralRadius •
          Sum.elim (-(iharaMatrix G ℝ).realSpectralRadius • y) y ∧
      2 * Real.sqrt (dotProduct x ((G.degMatrix ℝ - 1) *ᵥ y)) ≤ G.adjSpectralRadius ∧
      (Real.sqrt (2 * (#G.edgeFinset : ℝ) - (Fintype.card (Fin 3) : ℝ) - 1) +
        Real.sqrt (2 * (#G.edgeFinset : ℝ) - (Fintype.card (Fin 3) : ℝ) -
          4 * (G.minDegree : ℝ) + 3)) / 2 <
        (nonBacktrackingMatrix G ℝ).realSpectralRadius := by
  let G := completeGraph (Fin 3)
  let x : Fin 3 → ℝ := fun _ ↦ 1
  let y : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
  have hreg : G.IsRegularOfDegree 2 := by simpa [G] using IsRegularOfDegree.top (V := Fin 3)
  have hA : G.adjSpectralRadius = 2 := adjSpectralRadius_eq_of_isRegularOfDegree G hreg
  have hB : (nonBacktrackingMatrix G ℝ).realSpectralRadius = 1 := by
    rw [realSpectralRadius_nonBacktrackingMatrix_eq_sub_one_of_isRegularOfDegree
      G connected_top hreg]; norm_num
  have hE : #G.edgeFinset = 3 := by simpa [G] using card_edgeFinset_completeGraph 3
  have hKeqB : (iharaMatrix G ℝ).realSpectralRadius =
      (nonBacktrackingMatrix G ℝ).realSpectralRadius :=
    realSpectralRadius_iharaMatrix_eq_nonBacktrackingMatrix G (by rw [hE, Fintype.card_fin])
  have hAx : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x := by
    rw [hA]; ext i; simp [x, hreg.degree_eq i]
  have hKy : iharaMatrix G ℝ *ᵥ Sum.elim (-(iharaMatrix G ℝ).realSpectralRadius • y) y =
      (iharaMatrix G ℝ).realSpectralRadius •
        Sum.elim (-(iharaMatrix G ℝ).realSpectralRadius • y) y := by
    rw [hKeqB, hB, iharaMatrix_mulVec_sumElim_neg_smul_eq_smul_iff]
    ext i; simp [y, Matrix.sub_mulVec, Matrix.one_mulVec, G.degMatrix_mulVec_apply,
      hreg.degree_eq i]
  have hdot1 : dotProduct x y = 1 := by simp [x, y, dotProduct]
  have hdeg_dot : dotProduct x ((G.degMatrix ℝ - 1) *ᵥ y) = 1 := by
    simp [x, y, dotProduct, Matrix.sub_mulVec, Matrix.one_mulVec, G.degMatrix_mulVec_apply,
      hreg.degree_eq]; norm_num
  have hmin : G.minDegree = 2 := by simp [G]
  refine ⟨connected_top, hdot1, hAx, hKy, ?_, ?_⟩
  · rw [hA, hdeg_dot]; norm_num
  · rw [hB, hE, hmin, Fintype.card_fin]; push_cast
    have hsqrt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hneg : (2 : ℝ) * 3 - 3 - 4 * 2 + 3 ≤ 0 := by norm_num
    rw [Real.sqrt_eq_zero_of_nonpos hneg]; linarith

/-- **Erratum 5 disproof (`K₅`, strictly positive radicands)** (Corollary 5.7.1,
`draft.tex:832-836`): on `completeGraph (Fin 5)` (`n = 5`, `m = 10`, `d_min = 4`), BOTH radicands
`2m - n - 1 = 14 > 0` and `2m - n - 4 d_min + 3 = 2 > 0` are strictly positive and all
hypotheses hold (`x = 1`, `y = 1/5`), yet `(√14 + √2) / 2 < 3 = ρ(B)`. -/
theorem erratum_realSpectralRadius_upper_bound_completeGraph_five :
    let G := completeGraph (Fin 5)
    let x : Fin 5 → ℝ := fun _ ↦ 1
    let y : Fin 5 → ℝ := fun _ ↦ (1 / 5 : ℝ)
    G.Connected ∧ dotProduct x y = 1 ∧ G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x ∧
      iharaMatrix G ℝ *ᵥ Sum.elim (-(iharaMatrix G ℝ).realSpectralRadius • y) y =
        (iharaMatrix G ℝ).realSpectralRadius •
          Sum.elim (-(iharaMatrix G ℝ).realSpectralRadius • y) y ∧
      2 * Real.sqrt (dotProduct x ((G.degMatrix ℝ - 1) *ᵥ y)) ≤ G.adjSpectralRadius ∧
      0 < 2 * (#G.edgeFinset : ℝ) - (Fintype.card (Fin 5) : ℝ) - 1 ∧
      0 < 2 * (#G.edgeFinset : ℝ) - (Fintype.card (Fin 5) : ℝ) - 4 * (G.minDegree : ℝ) + 3 ∧
      (Real.sqrt (2 * (#G.edgeFinset : ℝ) - (Fintype.card (Fin 5) : ℝ) - 1) +
        Real.sqrt (2 * (#G.edgeFinset : ℝ) - (Fintype.card (Fin 5) : ℝ) -
          4 * (G.minDegree : ℝ) + 3)) / 2 <
        (nonBacktrackingMatrix G ℝ).realSpectralRadius := by
  let G := completeGraph (Fin 5)
  let x : Fin 5 → ℝ := fun _ ↦ 1
  let y : Fin 5 → ℝ := fun _ ↦ (1 / 5 : ℝ)
  have hreg : G.IsRegularOfDegree 4 := by simpa [G] using IsRegularOfDegree.top (V := Fin 5)
  have hA : G.adjSpectralRadius = 4 := adjSpectralRadius_eq_of_isRegularOfDegree G hreg
  have hB : (nonBacktrackingMatrix G ℝ).realSpectralRadius = 3 := by
    rw [realSpectralRadius_nonBacktrackingMatrix_eq_sub_one_of_isRegularOfDegree
      G connected_top hreg]; norm_num
  have hE : #G.edgeFinset = 10 := by simpa [G] using card_edgeFinset_completeGraph 5
  have hKeqB : (iharaMatrix G ℝ).realSpectralRadius =
      (nonBacktrackingMatrix G ℝ).realSpectralRadius :=
    realSpectralRadius_iharaMatrix_eq_nonBacktrackingMatrix G
      (by rw [hE, Fintype.card_fin]; omega)
  have hAx : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x := by
    rw [hA]; ext i; simp [x, hreg.degree_eq i]
  have hKy : iharaMatrix G ℝ *ᵥ Sum.elim (-(iharaMatrix G ℝ).realSpectralRadius • y) y =
      (iharaMatrix G ℝ).realSpectralRadius •
        Sum.elim (-(iharaMatrix G ℝ).realSpectralRadius • y) y := by
    rw [hKeqB, hB, iharaMatrix_mulVec_sumElim_neg_smul_eq_smul_iff]
    ext i; simp [y, Matrix.sub_mulVec, Matrix.one_mulVec, G.degMatrix_mulVec_apply,
      hreg.degree_eq i]; norm_num
  have hdot1 : dotProduct x y = 1 := by simp [x, y, dotProduct]
  have hdeg_dot : dotProduct x ((G.degMatrix ℝ - 1) *ᵥ y) = 3 := by
    simp [x, y, dotProduct, Matrix.sub_mulVec, Matrix.one_mulVec, G.degMatrix_mulVec_apply,
      hreg.degree_eq]; norm_num
  have hmin : G.minDegree = 4 := by simp [G]
  refine ⟨connected_top, hdot1, hAx, hKy, ?_, ?_, ?_, ?_⟩
  · rw [hA, hdeg_dot]; have hsqrt3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    linarith
  · rw [hE, Fintype.card_fin]; norm_num
  · rw [hE, hmin, Fintype.card_fin]; norm_num
  · rw [hB, hE, hmin, Fintype.card_fin]; push_cast
    have hsqrt14 : Real.sqrt 14 < (3.8 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsqrt2 : Real.sqrt 2 < (1.5 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h1 : (2 : ℝ) * 10 - 5 - 1 = 14 := by norm_num
    have h2 : (2 : ℝ) * 10 - 5 - 4 * 4 + 3 = 2 := by norm_num
    rw [h1, h2]; linarith

/-- **Erratum 5 (universal refutation)** (Corollary 5.7.1, `draft.tex:832-836`): the literal
edge-vertex bound `(√(2m - n - 1) + √(2m - n - 4 d_min + 3)) / 2` fails universally. -/
theorem not_realSpectralRadius_upper_bound_literal_corollary :
    ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → ∀ (x y : V → ℝ),
        dotProduct x y = 1 → G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x →
        iharaMatrix G ℝ *ᵥ Sum.elim (-(iharaMatrix G ℝ).realSpectralRadius • y) y =
          (iharaMatrix G ℝ).realSpectralRadius •
            Sum.elim (-(iharaMatrix G ℝ).realSpectralRadius • y) y →
        2 * Real.sqrt (dotProduct x ((G.degMatrix ℝ - 1) *ᵥ y)) ≤ G.adjSpectralRadius →
        (nonBacktrackingMatrix G ℝ).realSpectralRadius ≤
          (Real.sqrt (2 * (#G.edgeFinset : ℝ) - (Fintype.card V : ℝ) - 1) +
            Real.sqrt (2 * (#G.edgeFinset : ℝ) - (Fintype.card V : ℝ) -
              4 * (G.minDegree : ℝ) + 3)) / 2) := by
  intro hall
  obtain ⟨hconn, hdot, hAx, hKy, hdisc, _, _, hlt⟩ :=
    erratum_realSpectralRadius_upper_bound_completeGraph_five
  have hle := hall (Fin 5) (completeGraph (Fin 5)) hconn (fun _ ↦ 1) (fun _ ↦ (1 / 5 : ℝ))
    hdot hAx hKy hdisc
  linarith

/-- **Hong–Shu–Fang / Das–Kumar adjacency bound**: for every connected finite simple graph `G`,
`G.adjSpectralRadius ≤ √(2 * #G.edgeFinset - Fintype.card V + 1)`. -/
theorem adjSpectralRadius_le_sqrt_two_mul_card_edges_sub_card_add_one
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    G.adjSpectralRadius ≤
      Real.sqrt (2 * (#G.edgeFinset : ℝ) - (Fintype.card V : ℝ) + 1) := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · have hbot : G = ⊥ := Subsingleton.elim G ⊥
    subst hbot; rw [adjSpectralRadius_bot]; exact Real.sqrt_nonneg _
  · have hmin1 : 1 ≤ G.minDegree := hconn.preconnected.minDegree_pos_of_nontrivial
    have hsq := G.adjSpectralRadius_sq_sub_le_of_forall_le_degree (r := 1)
      fun v ↦ hmin1.trans (G.minDegree_le_degree v)
    simp only [Nat.cast_one, sub_self, zero_mul, sub_zero, mul_one] at hsq
    exact Real.le_sqrt_of_sq_le (by linarith)

/-- **Corollary 5.7.1 (sharp repair)**: for every connected finite simple graph `G`,
`ρ(B) ≤ (√(2m - n + 1) + √(2m - n - 4 d_min + 5)) / 2`. -/
theorem realSpectralRadius_nonBacktrackingMatrix_le_hong
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) :
    (nonBacktrackingMatrix G ℝ).realSpectralRadius ≤
      (Real.sqrt (2 * (#G.edgeFinset : ℝ) - (Fintype.card V : ℝ) + 1) +
        Real.sqrt (2 * (#G.edgeFinset : ℝ) - (Fintype.card V : ℝ) -
          4 * (G.minDegree : ℝ) + 5)) / 2 := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · have : IsEmpty G.Dart := ⟨fun d ↦ G.ne_of_adj d.adj (Subsingleton.elim _ _)⟩
    rw [Matrix.realSpectralRadius_isEmpty]
    exact div_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)
  · have hmin1 : 1 ≤ G.minDegree := hconn.preconnected.minDegree_pos_of_nontrivial
    have hsq : G.adjSpectralRadius ^ 2 ≤ 2 * (#G.edgeFinset : ℝ) - (Fintype.card V : ℝ) + 1 := by
      have h := G.adjSpectralRadius_sq_sub_le_of_forall_le_degree (r := 1)
        fun v ↦ hmin1.trans (G.minDegree_le_degree v)
      simp only [Nat.cast_one, sub_self, zero_mul, sub_zero, mul_one] at h
      linarith
    have hA_le := adjSpectralRadius_le_sqrt_two_mul_card_edges_sub_card_add_one G hconn
    have hrad_le : Real.sqrt (G.adjSpectralRadius ^ 2 - 4 * ((G.minDegree : ℝ) - 1)) ≤
        Real.sqrt (2 * (#G.edgeFinset : ℝ) - (Fintype.card V : ℝ) -
          4 * (G.minDegree : ℝ) + 5) := Real.sqrt_le_sqrt (by linarith)
    exact (realSpectralRadius_nonBacktrackingMatrix_le G hconn).trans (by linarith)

end Cor571

end Papers.arxiv_2011_09385
