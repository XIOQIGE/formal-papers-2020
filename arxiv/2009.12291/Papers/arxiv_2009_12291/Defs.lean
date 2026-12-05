module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yacine Al-Najjar, Walid Ben-Ameur, Jeremie
   Leguay, "On the Approximability of Robust Network Design", arXiv:2009.12291,
   https://arxiv.org/abs/2009.12291, DOI: https://doi.org/10.1016/j.tcs.2021.01.026. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.FineGrained.SatisfiabilityHypothesis
public import CslibFrontier.Computability.Complexity.FineGrained.Sparsification
public import CslibFrontier.Computability.PCP.Approximation.MaxExactThreeSAT
public import PaperLib.Optimization.Combinatorial.RobustNetworkDesign
public import PaperLib.Optimization.Combinatorial.RobustNetworkDuality
public import PaperLib.Optimization.Combinatorial.RobustNetworkReduction
public import PaperLib.Optimization.Combinatorial.RobustNetworkEncoding

/-!
# Shared Definitions for "On the Approximability of Robust Network Design" (`arXiv:2009.12291`)

This module collects the paper-facing definitions and abbreviations for our formalization of
Al-Najjar, Ben-Ameur, and Leguay, *On the Approximability of Robust Network Design*
(`arXiv:2009.12291`, *Theoretical Computer Science*, 2021), recalling the canonical network,
duality, encoding, and ellipsoid-reduction carriers from `PaperLib` and the complexity-theoretic
carriers (`P`, `NP`, `ETH`, `SH`, `GapExactThreeSAT`) from `CslibFrontier`.

## Main definitions

* `Papers.«arxiv-2009.12291».pcpSoundness`: the concrete PCP soundness constant
  `ρ = 1 - 1 / (3 * 2 ^ 77)` from `Cslib.Complexity.GapExactThreeSAT_npHard`.
* `Papers.«arxiv-2009.12291».pcpGapRat`: the rational gap `1 - ρ = 1 / (3 * 2 ^ 77)`.
* `Papers.«arxiv-2009.12291».maxDegree`: maximum vertex degree `Δ(G)` of an encoded network.
* `Papers.«arxiv-2009.12291».polytopeEncodingSize`: binary encoding size of an extended
  formulation `A d + B ψ ≤ b`.
* `Papers.«arxiv-2009.12291».Conjecture_3_1_ETH`: Conjecture 3.1 (the Exponential Time Hypothesis,
  recalled from `Cslib.Complexity.ETH`).

## Main results

* `Papers.«arxiv-2009.12291».conjecture_3_1_ETH_iff_clause_form`: equivalence of
  `Conjecture_3_1_ETH` with the clause-count formulation of Conjecture 3.1.
-/

public section

namespace Papers.arxiv_2009_12291

open PaperLib PaperLib.RobustNetwork Cslib.Complexity

/-- Concrete PCP soundness constant `ρ = 1 - 1 / (3 * 2 ^ 77)` from Dinur's PCP theorem
(`Cslib.Complexity.GapExactThreeSAT_npHard`). -/
noncomputable def pcpSoundness : ℝ :=
  1 - 1 / ((3 * 2 ^ 77 : ℕ) : ℝ)

/-- Exact rational gap `1 - ρ = 1 / (3 * 2 ^ 77)`. -/
def pcpGapRat : ℚ :=
  1 / (3 * 2 ^ 77 : ℕ)

/-- Exact rational denominator `3 * 2 ^ 77` of `pcpGapRat`. -/
def pcpGapDen : ℕ :=
  3 * 2 ^ 77

theorem pcpSoundness_eq : pcpSoundness = (1 : ℝ) - 1 / (3 * 2 ^ 77) := by
  unfold pcpSoundness; norm_num

/-- `GapExactThreeSAT pcpSoundness` is not in `PromiseP` unless `P = NP`. -/
theorem gapExactThreeSAT_pcpSoundness_notMem_PromiseP {β : Type} {enc : β ↪ List Bool}
    (hPNP : P enc ≠ NP enc) :
    GapExactThreeSAT pcpSoundness ∉ PromiseP encCNF := by
  rw [pcpSoundness_eq]
  exact GapExactThreeSAT_notMem_PromiseP hPNP

theorem pcpGapRat_eq : pcpGapRat = 1 / (3 * 2 ^ 77 : ℕ) := by rfl

theorem pcpGapDen_eq : pcpGapDen = 3 * 2 ^ 77 := by rfl

theorem pcpGapRat_cast : (pcpGapRat : ℝ) = 1 - pcpSoundness := by
  unfold pcpGapRat pcpSoundness
  push_cast
  ring

theorem pcpSoundness_lt_one : pcpSoundness < 1 := by
  unfold pcpSoundness; norm_num

theorem pcpGapRat_pos : (0 : ℚ) < pcpGapRat := by
  unfold pcpGapRat; norm_num

theorem pcpSoundness_pos : 0 < pcpSoundness := by
  unfold pcpSoundness; norm_num

theorem pcpSoundness_ge_half : (1 : ℝ) / 2 ≤ pcpSoundness := by
  unfold pcpSoundness; norm_num

theorem one_add_pcpSoundness_pos : 0 < 1 + pcpSoundness := by
  unfold pcpSoundness; norm_num

theorem one_sub_pcpSoundness_eq_inv_den : 1 - pcpSoundness = 1 / (pcpGapDen : ℝ) := by
  unfold pcpSoundness pcpGapDen; push_cast; ring

theorem one_le_pcpGapDen_real : (1 : ℝ) ≤ (pcpGapDen : ℝ) := by
  unfold pcpGapDen; norm_num

theorem pcpGapDen_pos_real : (0 : ℝ) < (pcpGapDen : ℝ) := by
  unfold pcpGapDen; norm_num

theorem pcpGapDen_le_two_pow_80 : pcpGapDen ≤ 2 ^ 80 := by
  unfold pcpGapDen; norm_num

theorem pcpGapDen_pos : 0 < pcpGapDen := by
  unfold pcpGapDen; norm_num

theorem pcpGapRat_le_half : pcpGapRat ≤ 1 / 2 := by
  unfold pcpGapRat; norm_num

theorem one_sub_pcpGapRat_pos : (0 : ℚ) < 1 - pcpGapRat := by
  unfold pcpGapRat; norm_num

theorem one_sub_pcpGapRat_cast : ((1 - pcpGapRat : ℚ) : ℝ) = pcpSoundness := by
  push_cast; rw [pcpGapRat_cast]; ring

theorem pcpGapDen_mul_pcpGapRat_cast : (pcpGapDen : ℝ) * (pcpGapRat : ℝ) = 1 := by
  unfold pcpGapDen pcpGapRat; push_cast; ring

/-- Degree of vertex `v` in an undirected `EncodedNetwork` (each edge `(u, w)` contributes
`1` for each endpoint equal to `v`, so a self-loop contributes `2`). -/
def vertexDegree (N : EncodedNetwork) (v : ℕ) : ℕ :=
  N.edges.foldl (fun acc e => acc + (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)) 0

theorem vertexDegree_eq_foldl (N : EncodedNetwork) (v : ℕ) :
    vertexDegree N v =
      N.edges.foldl (fun acc e => acc + (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0))
        0 := by rfl

/-- Maximum vertex degree `Δ(G)` of an `EncodedNetwork`. -/
def maxDegree (N : EncodedNetwork) : ℕ :=
  (List.range N.numVertices).foldl (fun acc v => max acc (vertexDegree N v)) 0

theorem maxDegree_eq_foldl (N : EncodedNetwork) :
    maxDegree N =
      (List.range N.numVertices).foldl (fun acc v => max acc (vertexDegree N v)) 0 := by rfl

/-- Binary encoding size of an extended formulation `A d + B ψ ≤ b`. -/
def polytopeEncodingSize (P : EncodedPolytope) : ℕ :=
  (encEncodedPolytope P).length

theorem polytopeEncodingSize_eq (P : EncodedPolytope) :
    polytopeEncodingSize P = (encEncodedPolytope P).length := by rfl

/-- **Conjecture 3.1 (Exponential Time Hypothesis)**: there is a constant `δ > 0` such that no
algorithm solves 3-SAT in time `O(2 ^ (δ * n))` (equivalently, `O(2 ^ (δ * m))` in the number of
clauses `m` by the Sparsification Lemma). Recalled from `Cslib.Complexity.ETH`. -/
abbrev Conjecture_3_1_ETH : Prop :=
  Cslib.Complexity.ETH

/-- Equivalence of `Conjecture_3_1_ETH` with the clause-count formulation of Conjecture 3.1. -/
theorem conjecture_3_1_ETH_iff_clause_form :
    Conjecture_3_1_ETH ↔ ¬DecidableInSubexpTime ThreeSAT encCNF List.length :=
  ETH_iff_not_decidableInSubexpTime_length

end Papers.arxiv_2009_12291
