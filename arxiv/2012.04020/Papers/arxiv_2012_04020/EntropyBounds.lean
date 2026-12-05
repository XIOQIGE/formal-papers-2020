/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xandru Mifsud, "λ–Core distance
   partitions", arXiv:2012.04020, https://arxiv.org/abs/2012.04020, DOI:
   https://doi.org/10.1016/j.laa.2020.12.012. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2012_04020.EquitableReconstruction

/-!
# Information Content and Entropy Bounds of $\lambda$-Core Distance Partitions

Formalization of the information-theoretic topological index $I_\lambda$ associated with the
$\lambda$-core distance partition ($\lambda$-CDP) of a finite connected simple graph:

1. **Finite probability schemes and CDP entropy**: `finpartitionPMF`,
   `entropy`, `entropyBase`, `cdpPMF`,
   `cdpEntropy`, `cdpEntropyBase`, and equality with discrete Shannon
   entropy `InformationTheory.pmfShannonEntropyReal`.
2. **Weighted arithmetic mean and log-sum comparisons**: `cdpWeightedMean`,
   `logSumInequality` with proportionality equality characterization,
   refinement bounds (`entropy_le_cdpEntropy_add_cdpWeightedMean`), constructible
   eigenvalue entropy comparison (`cdpEntropy_le_of_isConstructibleFrom`), and the
   equitable-partition corollary (`cdpEntropy_le_of_equitable`).
3. **Minimum–maximum bounds and extremal structure**: `cdpEntropyLowerShiftBound`,
   `cdpEntropyUpperShiftBound`, `cdpEntropyLowerBound`,
   `cdpEntropyUpperBound`, `minmaxBdds`, and
   `minmaxBdds_unshifted`, equality characterizations in terms of block count and
   maximum core distance (`cdpEntropy_eq_lowerBound_iff_card_parts_eq_two`,
   `cdpEntropy_eq_upperBound_iff_card_parts_eq`), and the binary-entropy maximum at
   $n / 2$ (`cdpEntropyLowerBound_le_half`,
   `cdpEntropyLowerBound_eq_log_two_iff`).
4. **Concrete witnesses**: `pathGraph 3` at $\lambda = 0$ (and $\mu = \sqrt{2}$) for $\mathbf{A}$,
   attaining `cdpEntropyLowerBound 3 2` and witnessing the equitable comparison.

## Main declarations

- **Section 3.1 (Finite probability schemes & entropy)**: `finpartitionPMF`
  (`_def`, `_apply`), `entropy` (`_def`, `_nonneg`), `entropyBase`
  (`_def`, `_exp_one`, `_eq_sum_logb`, `_nonneg`),
  `finpartitionEntropy_eq_pmfShannonEntropyReal`,
  `sum_card_cdpLayerFinset`, `cdpPMF` (`_def`, `_apply`),
  `cdpEntropy` (`_def`, `_nonneg`), `cdpEntropyBase` (`_def`,
  `_exp_one`, `_eq_sum_logb`, `_nonneg`), `cdpEntropy_eq_pmfShannonEntropyReal`,
  `cdpEntropy_eq_finpartitionEntropy`,
  `cdpEntropyBase_eq_finpartitionEntropyBase`.
- **Section 3.2 (Weighted mean & eigenvalue comparisons)**: `cdpWeightedMean`
  (`_def`, `_const`, `_div_const`), `logSumInequality`,
  `logSumInequality_eq_iff_const`, `logSumInequalityBase`,
  `logSumInequalityBase_eq_iff_const`,
  `entropy_le_cdpEntropy_add_cdpWeightedMean`,
  `entropy_le_cdpEntropy_add_cdpWeightedMean_of_biUnion`,
  `entropyBase_le_cdpEntropyBase_add_cdpWeightedMean`,
  `cdpEntropy_le_of_le`, `cdpEntropyBase_le_of_le`,
  `cdpEntropy_le_of_isConstructibleFrom`,
  `cdpEntropyBase_le_of_isConstructibleFrom`,
  `cdpEntropy_le_of_equitable`, `cdpEntropyBase_le_of_equitable`.
- **Section 3.3 (Minimum–maximum bounds & extremal structure)**:
  `cdpEntropyLowerShiftBound`, `cdpEntropyUpperShiftBound`,
  `cdpEntropyLowerBound`, `cdpEntropyUpperBound`,
  `minmaxBdds`, `minmaxBdds_unshifted`, `minmaxBddsBase`,
  `minmaxBddsBase_unshifted`,
  `cdpEntropy_eq_lowerBound_iff_card_parts_eq_two`,
  `cdpEntropy_eq_lowerBound_iff_maxCoreDist_eq_one`,
  `cdpEntropy_eq_upperBound_iff_card_parts_eq`,
  `cdpEntropy_eq_upperBound_iff_maxCoreDist_eq`,
  `cdpEntropyLowerBound_le_half`, `cdpEntropyLowerBound_eq_log_two_iff`.
- **Concrete witnesses**: `cdpEntropy_pathGraph_three`,
  `cdpEntropy_pathGraph_three_eq_lowerBound`,
  `cdpEntropy_le_of_equitable_witness_pathGraph_three`.

## Source correspondence

Corresponds to `main.tex`, Section 3
(`Information Content of Graphs and Topological Indices`, lines 230–315):
- Unlabelled Theorem (lines 238–240): `cdpPMF`, `cdpEntropy`,
  `cdpEntropyBase`, `cdpEntropy_eq_pmfShannonEntropyReal`,
  `cdpEntropy_eq_finpartitionEntropy`.
- Weighted mean $W_\lambda$ (lines 244–245): `cdpWeightedMean`.
- Theorem `\label{logsum}` (lines 249–251): `logSumInequality`,
  `logSumInequality_eq_iff_const`, `logSumInequalityBase`.
- Proposition (lines 253–258): `entropy_le_cdpEntropy_add_cdpWeightedMean`,
  `entropy_le_cdpEntropy_add_cdpWeightedMean_of_biUnion`,
  `entropyBase_le_cdpEntropyBase_add_cdpWeightedMean`.
- Proposition (lines 272–274): `cdpEntropy_le_of_isConstructibleFrom`,
  `cdpEntropy_le_of_le`, `cdpEntropyBase_le_of_isConstructibleFrom`.
- Corollary (lines 278–280): `cdpEntropy_le_of_equitable`,
  `cdpEntropyBase_le_of_equitable`.
- Proposition `\label{minmaxBdds}` (lines 288–295): `cdpEntropyLowerShiftBound`,
  `cdpEntropyUpperShiftBound`, `cdpEntropyLowerBound`,
  `cdpEntropyUpperBound`, `minmaxBdds`, `minmaxBdds_unshifted`,
  `minmaxBddsBase`.
- Remark `\label{structComm}` (lines 312–314) and Figure 2 caption (`\label{fig:entropyPlt}`,
  line 308):
  `cdpEntropy_eq_lowerBound_iff_card_parts_eq_two`,
  `cdpEntropy_eq_upperBound_iff_card_parts_eq`,
  `cdpEntropyLowerBound_le_half`, `cdpEntropyLowerBound_eq_log_two_iff`.

## Formalization Notes

None. (Standard positivity guards `0 < y i` for `i ∈ s` in `logSumInequality`
and standing hypotheses `G.Connected` and `γA ≠ 0` are made explicit.)
-/

@[expose] public section

namespace Papers.arxiv_2012_04020

open SimpleGraph Matrix Finpartition InformationTheory

open scoped BigOperators ENNReal Matrix Polynomial

/-! ### 1. Finite Probability Schemes and CDP Entropy (Section 3.1) -/


section Entropy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Probability mass function on the blocks `P.parts` of a finite partition of `Finset.univ` on a
nonempty finite vertex set `V`, assigning `|p| / |V|` to each block `p ∈ P.parts`. -/
noncomputable def finpartitionPMF [Nonempty V] (P : Finpartition (Finset.univ : Finset V)) :
    PMF P.parts :=
  PMF.ofFintype (fun p : P.parts ↦ (p.1.card : ℝ≥0∞) / Fintype.card V) (by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul,
      Finset.sum_coe_sort P.parts (fun p ↦ (p.card : ℝ≥0∞)),
      ← Nat.cast_sum, P.sum_card_parts, Finset.card_univ]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))

/-- Definitional expansion of `finpartitionPMF`. -/
theorem finpartitionPMF_def [Nonempty V] (P : Finpartition (Finset.univ : Finset V)) :
    (finpartitionPMF P) =
      PMF.ofFintype (fun p : P.parts ↦ (p.1.card : ℝ≥0∞) / Fintype.card V) (by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul,
          Finset.sum_coe_sort P.parts (fun p ↦ (p.card : ℝ≥0∞)),
          ← Nat.cast_sum, P.sum_card_parts, Finset.card_univ]
        exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _)) := rfl

/-- Pointwise mass of `finpartitionPMF`. -/
@[simp, grind =]
theorem finpartitionPMF_apply [Nonempty V] (P : Finpartition (Finset.univ : Finset V))
    (p : P.parts) :
    (finpartitionPMF P) p = (p.1.card : ℝ≥0∞) / Fintype.card V := rfl

/-- Natural-logarithm Shannon entropy `-∑ p ∈ P.parts, (|p| / |V|) * log (|p| / |V|)` associated
with a finite partition `P` of `Finset.univ : Finset V`. -/
noncomputable def entropy (P : Finpartition (Finset.univ : Finset V)) : ℝ :=
  ∑ p ∈ P.parts, Real.negMulLog ((p.card : ℝ) / Fintype.card V)

/-- Definitional expansion of `entropy`. -/
theorem entropy_def (P : Finpartition (Finset.univ : Finset V)) :
    (entropy P) = ∑ p ∈ P.parts, Real.negMulLog ((p.card : ℝ) / Fintype.card V) := rfl

/-- Partition entropy `entropy P` is nonnegative. -/
theorem entropy_nonneg (P : Finpartition (Finset.univ : Finset V)) : 0 ≤ (entropy P) := by
  rw [entropy_def]
  refine Finset.sum_nonneg fun p _ ↦ Real.negMulLog_nonneg (by positivity) ?_
  by_cases hV : Fintype.card V = 0
  · simp [hV]
  · exact div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_univ p)) (Nat.cast_nonneg _)

/-- Base-`b` Shannon entropy of a finite partition `P` of `Finset.univ : Finset V`, defined as
`P.entropy / Real.log b`. -/
noncomputable def entropyBase (P : Finpartition (Finset.univ : Finset V)) (b : ℝ) : ℝ :=
  (entropy P) / Real.log b

/-- Definitional expansion of `entropyBase`. -/
theorem entropyBase_def (P : Finpartition (Finset.univ : Finset V)) (b : ℝ) :
    (entropyBase P) b = (entropy P) / Real.log b := rfl

/-- Base-`e` partition entropy agrees with `entropy`. -/
@[simp]
theorem entropyBase_exp_one (P : Finpartition (Finset.univ : Finset V)) :
    (entropyBase P) (Real.exp 1) = (entropy P) := by
  simp [entropyBase_def]

/-- Expression of `entropyBase` as a negative sum of `(p.card / |V|) * logb b (...)`.
-/
theorem entropyBase_eq_sum_logb (P : Finpartition (Finset.univ : Finset V)) (b : ℝ) :
    (entropyBase P) b =
      -∑ p ∈ P.parts,
        ((p.card : ℝ) / Fintype.card V) * Real.logb b ((p.card : ℝ) / Fintype.card V) := by
  rw [entropyBase_def, entropy_def, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Real.negMulLog, Real.logb]
  ring

/-- For `1 < b`, base-`b` partition entropy `entropyBase P b` is nonnegative. -/
theorem entropyBase_nonneg (P : Finpartition (Finset.univ : Finset V)) {b : ℝ} (hb : 1 < b) :
    0 ≤ (entropyBase P) b :=
  div_nonneg (entropy_nonneg P) (Real.log_pos hb).le

/-- `entropy P` equals the real-valued Shannon entropy of `P.finpartitionPMF`. -/
theorem finpartitionEntropy_eq_pmfShannonEntropyReal [Nonempty V]
    (P : Finpartition (Finset.univ : Finset V)) :
    (entropy P) = InformationTheory.pmfShannonEntropyReal (finpartitionPMF P) := by
  rw [entropy_def, InformationTheory.pmfShannonEntropyReal_def,
    ← Finset.sum_coe_sort P.parts (fun p ↦ Real.negMulLog ((p.card : ℝ) / Fintype.card V))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [finpartitionPMF_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

end Entropy



section CDPEntropy

variable {V : Type*}

/-- The cardinalities of the `λ`-CDP layers `G.cdpLayerFinset γA γD γI γJ lam i` sum to
`Fintype.card V`, proved from `(G.cdpFinpartition γA γD γI γJ lam).sum_card_parts`. -/
theorem sum_card_cdpLayerFinset (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] :
    ∑ i : Fin ((maxCoreDist G) γA γD γI γJ lam + 1),
        ((cdpLayerFinset G) γA γD γI γJ lam i).card = Fintype.card V := by
  classical
  let nonEmptyIdx :=
    Finset.univ.filter fun i : Fin ((maxCoreDist G) γA γD γI γJ lam + 1) ↦
      ((cdpLayerFinset G) γA γD γI γJ lam i).Nonempty
  have hfilt_eq : ∀ a : V,
      @Finset.filter V (fun b ↦ ((coreDistSetoid G) γA γD γI γJ lam).r a b)
          (Classical.decRel _ a) Finset.univ =
        (cdpLayerFinset G) γA γD γI γJ lam ((cdpIndex G) γA γD γI γJ lam a) := fun a ↦ by
    ext b
    simp [coreDistSetoid_iff, eq_comm]
  have himg : nonEmptyIdx.image ((cdpLayerFinset G) γA γD γI γJ lam) =
      ((cdpFinpartition G) γA γD γI γJ lam).parts := by
    ext p
    rw [cdpFinpartition_def, Finpartition.ofSetoid, Finpartition.ofSetSetoid_parts,
      Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hi).2
      have ha_idx : (cdpIndex G) γA γD γI γJ lam a = i :=
        Fin.ext (((mem_cdpLayerFinset_iff G) γA γD γI γJ lam i a).mp ha)
      exact ⟨a, Finset.mem_univ a, by rw [hfilt_eq a, ha_idx]⟩
    · rintro ⟨a, -, rfl⟩
      refine ⟨(cdpIndex G) γA γD γI γJ lam a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        (hfilt_eq a).symm⟩
      exact ⟨a, by simp [mem_cdpLayerFinset_iff]⟩
  have hinj : Set.InjOn ((cdpLayerFinset G) γA γD γI γJ lam) (nonEmptyIdx : Set _) := by
    intro i hi _ hj hij
    obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hi).2
    have hvj : v ∈ (cdpLayerFinset G) γA γD γI γJ lam _ := hij ▸ hv
    rw [mem_cdpLayerFinset_iff] at hv hvj
    exact Fin.ext (hv.symm.trans hvj)
  have hsum_filt :
      ∑ i : Fin ((maxCoreDist G) γA γD γI γJ lam + 1),
          ((cdpLayerFinset G) γA γD γI γJ lam i).card =
        ∑ i ∈ nonEmptyIdx, ((cdpLayerFinset G) γA γD γI γJ lam i).card := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    rw [Finset.mem_filter, not_and, Finset.not_nonempty_iff_eq_empty] at hi
    rw [hi (Finset.mem_univ i), Finset.card_empty]
  rw [hsum_filt, ← Finset.sum_image hinj, himg,
    ((cdpFinpartition G) γA γD γI γJ lam).sum_card_parts,
    Finset.card_univ]

/-- Finite probability scheme `i ↦ |V_{λ, i}| / n` associated with the `lam`-core distance
partition of a connected finite simple graph `G`. -/
noncomputable def cdpPMF (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hconn : G.Connected) :
    PMF (Fin ((maxCoreDist G) γA γD γI γJ lam + 1)) :=
  PMF.ofFintype
    (fun i ↦ (((cdpLayerFinset G) γA γD γI γJ lam i).card : ℝ≥0∞) / Fintype.card V) (by
      have : Nonempty V := hconn.nonempty
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum,
        (sum_card_cdpLayerFinset G) γA γD γI γJ lam]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _))

/-- Definitional expansion of `cdpPMF`. -/
theorem cdpPMF_def (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hconn : G.Connected) :
    (cdpPMF G) γA γD γI γJ lam hconn =
      PMF.ofFintype
        (fun i ↦ (((cdpLayerFinset G) γA γD γI γJ lam i).card : ℝ≥0∞) / Fintype.card V) (by
          have : Nonempty V := hconn.nonempty
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum,
            (sum_card_cdpLayerFinset G) γA γD γI γJ lam]
          exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
            (ENNReal.natCast_ne_top _)) := rfl

/-- Pointwise probability assigned to layer `i` by `cdpPMF`. -/
@[simp, grind =]
theorem cdpPMF_apply (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hconn : G.Connected) (i : Fin ((maxCoreDist G) γA γD γI γJ lam + 1)) :
    (cdpPMF G) γA γD γI γJ lam hconn i =
      (((cdpLayerFinset G) γA γD γI γJ lam i).card : ℝ≥0∞) / Fintype.card V := rfl

/-- Topological entropy index `I_λ = -∑_{i=0}^{D_λ} (|V_{λ,i}| / n) log (|V_{λ,i}| / n)`
associated with the `lam`-CDP of `G` (using the natural logarithm). -/
noncomputable def cdpEntropy (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : ℝ :=
  ∑ i : Fin ((maxCoreDist G) γA γD γI γJ lam + 1),
    Real.negMulLog ((((cdpLayerFinset G) γA γD γI γJ lam i).card : ℝ) / Fintype.card V)

/-- Definitional expansion of `cdpEntropy`. -/
theorem cdpEntropy_def (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    (cdpEntropy G) γA γD γI γJ lam =
      ∑ i : Fin ((maxCoreDist G) γA γD γI γJ lam + 1),
        Real.negMulLog ((((cdpLayerFinset G) γA γD γI γJ lam i).card : ℝ) / Fintype.card V) := rfl

/-- Nonnegativity of `cdpEntropy`. -/
theorem cdpEntropy_nonneg (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    0 ≤ (cdpEntropy G) γA γD γI γJ lam := by
  rw [cdpEntropy_def]
  refine Finset.sum_nonneg fun i _ ↦ Real.negMulLog_nonneg (by positivity) ?_
  by_cases hV : Fintype.card V = 0
  · simp [hV]
  · exact div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_univ _)) (Nat.cast_nonneg _)

/-- Base-`b` topological entropy index `I_λ / log b` associated with the `lam`-CDP of `G`. -/
noncomputable def cdpEntropyBase (G : SimpleGraph V) (γA γD γI γJ lam b : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] : ℝ :=
  (cdpEntropy G) γA γD γI γJ lam / Real.log b

/-- Definitional expansion of `cdpEntropyBase`. -/
theorem cdpEntropyBase_def (G : SimpleGraph V) (γA γD γI γJ lam b : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    (cdpEntropyBase G) γA γD γI γJ lam b = (cdpEntropy G) γA γD γI γJ lam / Real.log b := rfl

/-- Base-`e` topological entropy index `cdpEntropyBase` equals
`cdpEntropy`. -/
@[simp]
theorem cdpEntropyBase_exp_one (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] :
    (cdpEntropyBase G) γA γD γI γJ lam (Real.exp 1) = (cdpEntropy G) γA γD γI γJ lam := by
  simp [cdpEntropyBase_def]

/-- Expression of `cdpEntropyBase` in terms of `Real.logb b`. -/
theorem cdpEntropyBase_eq_sum_logb (G : SimpleGraph V) (γA γD γI γJ lam b : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] :
    (cdpEntropyBase G) γA γD γI γJ lam b =
      -∑ i : Fin ((maxCoreDist G) γA γD γI γJ lam + 1),
        ((((cdpLayerFinset G) γA γD γI γJ lam i).card : ℝ) / Fintype.card V) *
          Real.logb b ((((cdpLayerFinset G) γA γD γI γJ lam i).card : ℝ) / Fintype.card V) := by
  rw [cdpEntropyBase_def, cdpEntropy_def, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.negMulLog, Real.logb]
  ring

/-- For `1 < b`, `cdpEntropyBase` is nonnegative. -/
theorem cdpEntropyBase_nonneg (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {b : ℝ} (hb : 1 < b) :
    0 ≤ (cdpEntropyBase G) γA γD γI γJ lam b :=
  div_nonneg ((cdpEntropy_nonneg G) γA γD γI γJ lam) (Real.log_pos hb).le

/-- On a connected finite simple graph, `G.cdpEntropy` equals the real-valued Shannon entropy
`InformationTheory.pmfShannonEntropyReal` of `G.cdpPMF`. -/
theorem cdpEntropy_eq_pmfShannonEntropyReal (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected) :
    (cdpEntropy G) γA γD γI γJ lam =
      InformationTheory.pmfShannonEntropyReal ((cdpPMF G) γA γD γI γJ lam hconn) := by
  rw [cdpEntropy_def, InformationTheory.pmfShannonEntropyReal_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cdpPMF_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- When `G` is connected and `lam` is an eigenvalue of `G.univAdjMatrix γA γD γI γJ`,
`G.cdpEntropy γA γD γI γJ lam` coincides with `(G.cdpFinpartition γA γD γI γJ lam).entropy`. -/
theorem cdpEntropy_eq_finpartitionEntropy (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) :
    (cdpEntropy G) γA γD γI γJ lam = (entropy ((cdpFinpartition G) γA γD γI γJ lam)) := by
  rw [cdpEntropy_def, entropy_def,
    (cdpFinpartition_parts_eq_image G) γA γD γI γJ lam hconn hlam,
    Finset.sum_image fun i _ j _ hij ↦ (cdpLayerFinset_injective G) γA γD γI γJ lam hconn hlam hij]

/-- Base-`b` version of `cdpEntropy_eq_finpartitionEntropy`. -/
theorem cdpEntropyBase_eq_finpartitionEntropyBase (G : SimpleGraph V) (γA γD γI γJ lam b : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) :
    (cdpEntropyBase G) γA γD γI γJ lam b =
      entropyBase ((cdpFinpartition G) γA γD γI γJ lam) b := by
  rw [cdpEntropyBase_def, entropyBase_def,
    (cdpEntropy_eq_finpartitionEntropy G) γA γD γI γJ lam hconn hlam]

end CDPEntropy


/-! ### 2. Weighted Mean, Log-Sum Inequality, and Eigenvalue Comparisons -/


section LogSum

/-- **Log-sum inequality**: for nonnegative `x i` and strictly positive `y i` on `i ∈ s`,
`(∑ i ∈ s, x i) * log ((∑ i ∈ s, x i) / ∑ i ∈ s, y i) ≤ ∑ i ∈ s, x i * log (x i / y i)`. -/
theorem logSumInequality {ι : Type*} (s : Finset ι) {x y : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 < y i) :
    (∑ i ∈ s, x i) * Real.log ((∑ i ∈ s, x i) / ∑ i ∈ s, y i) ≤
      ∑ i ∈ s, x i * Real.log (x i / y i) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · exact sum_mul_log_div_le hs hx hy

/-- **Equality in the log-sum inequality**: equality holds if and only if `x i = c * y i` on `s`
for some constant `c : ℝ`. -/
theorem logSumInequality_eq_iff_const {ι : Type*} (s : Finset ι) {x y : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 < y i) :
    (∑ i ∈ s, x i) * Real.log ((∑ i ∈ s, x i) / ∑ i ∈ s, y i) =
        (∑ i ∈ s, x i * Real.log (x i / y i)) ↔
      ∃ c : ℝ, ∀ i ∈ s, x i = c * y i := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · rw [sum_mul_log_div_eq_iff hs hx hy]
    have hY : 0 < ∑ j ∈ s, y j := Finset.sum_pos hy hs
    constructor
    · intro h
      refine ⟨(∑ j ∈ s, x j) / (∑ j ∈ s, y j), fun i hi ↦ ?_⟩
      have hi' := h i hi
      field_simp [hY.ne'] at hi' ⊢
      linarith
    · rintro ⟨c, hc⟩ i hi
      have hsum : ∑ j ∈ s, x j = c * ∑ j ∈ s, y j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj ↦ hc j hj
      rw [hc i hi, hsum]
      ring

/-- **Base-`b` log-sum inequality (`1 < b`)**: for `1 < b`, nonnegative `x i`, and strictly
positive `y i` on `i ∈ s`,
`(∑ i ∈ s, x i) * logb b ((∑ i ∈ s, x i) / ∑ i ∈ s, y i) ≤ ∑ i ∈ s, x i * logb b (x i / y i)`.
-/
theorem logSumInequalityBase {ι : Type*} (s : Finset ι) {b : ℝ} (hb : 1 < b) {x y : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 < y i) :
    (∑ i ∈ s, x i) * Real.logb b ((∑ i ∈ s, x i) / ∑ i ∈ s, y i) ≤
      ∑ i ∈ s, x i * Real.logb b (x i / y i) := by
  have hlog : 0 < Real.log b := Real.log_pos hb
  simp_rw [Real.logb, ← mul_div_assoc, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (logSumInequality s hx hy) hlog.le

/-- **Equality in the base-`b` log-sum inequality (`1 < b`)**: equality holds if and only if
`x i = c * y i` on `s` for some constant `c : ℝ`. -/
theorem logSumInequalityBase_eq_iff_const {ι : Type*} (s : Finset ι) {b : ℝ} (hb : 1 < b)
    {x y : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 < y i) :
    (∑ i ∈ s, x i) * Real.logb b ((∑ i ∈ s, x i) / ∑ i ∈ s, y i) =
        (∑ i ∈ s, x i * Real.logb b (x i / y i)) ↔
      ∃ c : ℝ, ∀ i ∈ s, x i = c * y i := by
  have hlog : 0 < Real.log b := Real.log_pos hb
  simp_rw [Real.logb, ← mul_div_assoc, ← Finset.sum_div, div_left_inj₀ hlog.ne']
  exact logSumInequality_eq_iff_const s hx hy

end LogSum



section WeightedMean

variable {V : Type*}

/-- Weighted arithmetic mean `W_λ(x) = (1 / n) ∑_{i=0}^{D_λ} |V_{λ, i}| * x i` associated
with the `lam`-CDP of `G`. -/
noncomputable def cdpWeightedMean (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj]
    (x : Fin ((maxCoreDist G) γA γD γI γJ lam + 1) → ℝ) : ℝ :=
  (∑ i : Fin ((maxCoreDist G) γA γD γI γJ lam + 1),
    (((cdpLayerFinset G) γA γD γI γJ lam i).card : ℝ) * x i) / Fintype.card V

/-- Definitional expansion of `cdpWeightedMean`. -/
theorem cdpWeightedMean_def (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj]
    (x : Fin ((maxCoreDist G) γA γD γI γJ lam + 1) → ℝ) :
    (cdpWeightedMean G) γA γD γI γJ lam x =
      (∑ i : Fin ((maxCoreDist G) γA γD γI γJ lam + 1),
        (((cdpLayerFinset G) γA γD γI γJ lam i).card : ℝ) * x i) / Fintype.card V := rfl

/-- Constant-vector evaluation of `cdpWeightedMean`. -/
theorem cdpWeightedMean_const (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected) (c : ℝ) :
    (cdpWeightedMean G) γA γD γI γJ lam (fun _ ↦ c) = c := by
  have : Nonempty V := hconn.nonempty
  have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [cdpWeightedMean_def, ← Finset.sum_mul, ← Nat.cast_sum,
    (sum_card_cdpLayerFinset G) γA γD γI γJ lam, mul_div_cancel_left₀ c hV]

/-- Scaling `x` by dividing by a constant `c` divides `cdpWeightedMean` by `c`. -/
theorem cdpWeightedMean_div_const (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj]
    (x : Fin ((maxCoreDist G) γA γD γI γJ lam + 1) → ℝ) (c : ℝ) :
    (cdpWeightedMean G) γA γD γI γJ lam (fun i ↦ x i / c) =
      (cdpWeightedMean G) γA γD γI γJ lam x / c := by
  simp only [cdpWeightedMean_def, mul_div_assoc', ← Finset.sum_div, div_div, mul_comm c]

end WeightedMean



section RefinementEntropyBound

private lemma entropy_sum_block_le {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (G : SimpleGraph V) (γA γD γI γJ lam : ℝ)
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam)
    (i : Fin ((maxCoreDist G) γA γD γI γJ lam + 1)) (S : Finset (Finset V))
    (hSP : S ⊆ P.parts) (hSne : S.Nonempty)
    (hS_eq : (cdpLayerFinset G) γA γD γI γJ lam i = S.biUnion id) :
    ∑ p ∈ S, Real.negMulLog ((p.card : ℝ) / Fintype.card V) ≤
      Real.negMulLog ((((cdpLayerFinset G) γA γD γI γJ lam i).card : ℝ) / Fintype.card V) +
        ((((cdpLayerFinset G) γA γD γI γJ lam i).card : ℝ) * Real.log (S.card : ℝ)) /
          Fintype.card V := by
  have : Nonempty V := hconn.nonempty
  set n : ℝ := (Fintype.card V : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_card : ∑ p ∈ S, (p.card : ℝ) = ((cdpLayerFinset G) γA γD γI γJ lam i).card := by
    rw [hS_eq, Finset.card_biUnion (P.disjoint.subset hSP), Nat.cast_sum]
    rfl
  have hk_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hSne)
  have hL_pos : (0 : ℝ) < ((cdpLayerFinset G) γA γD γI γJ lam i).card :=
    Nat.cast_pos.mpr
      (Finset.card_pos.mpr ((cdpLayerFinset_nonempty G) γA γD γI γJ lam hconn hlam i))
  have hls := logSumInequality S (x := fun p ↦ (p.card : ℝ)) (y := fun _ ↦ n)
    (fun p _ ↦ Nat.cast_nonneg _) (fun _ _ ↦ hn)
  have hsum_y : ∑ _p ∈ S, n = (S.card : ℝ) * n := by simp
  rw [hsum_card, hsum_y] at hls
  have hdiv :
      -(∑ p ∈ S, (p.card : ℝ) * Real.log ((p.card : ℝ) / n)) / n ≤
        -(((cdpLayerFinset G) γA γD γI γJ lam i).card : ℝ) *
            Real.log ((((cdpLayerFinset G) γA γD γI γJ lam i).card : ℝ) / ((S.card : ℝ) * n)) /
          n := by
    simpa only [neg_div, neg_mul] using div_le_div_of_nonneg_right (neg_le_neg hls) hn.le
  have hlhs :
      -(∑ p ∈ S, (p.card : ℝ) * Real.log ((p.card : ℝ) / n)) / n =
        ∑ p ∈ S, Real.negMulLog ((p.card : ℝ) / n) := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Real.negMulLog]
    ring
  have hlog_eq :
      Real.log ((((cdpLayerFinset G) γA γD γI γJ lam i).card : ℝ) / ((S.card : ℝ) * n)) =
        Real.log ((((cdpLayerFinset G) γA γD γI γJ lam i).card : ℝ) / n) -
          Real.log (S.card : ℝ) := by
    rw [show (((cdpLayerFinset G) γA γD γI γJ lam i).card : ℝ) / ((S.card : ℝ) * n) =
        ((((cdpLayerFinset G) γA γD γI γJ lam i).card : ℝ) / n) / (S.card : ℝ) by
      field_simp [hn.ne', hk_pos.ne']]
    exact Real.log_div (div_pos hL_pos hn).ne' hk_pos.ne'
  have hrhs :
      -(((cdpLayerFinset G) γA γD γI γJ lam i).card : ℝ) *
            Real.log ((((cdpLayerFinset G) γA γD γI γJ lam i).card : ℝ) / ((S.card : ℝ) * n)) /
          n =
        Real.negMulLog ((((cdpLayerFinset G) γA γD γI γJ lam i).card : ℝ) / n) +
          ((((cdpLayerFinset G) γA γD γI γJ lam i).card : ℝ) * Real.log (S.card : ℝ)) / n := by
    rw [hlog_eq, Real.negMulLog]
    ring
  rwa [hlhs, hrhs] at hdiv

/-- Explicit subcollection entropy refinement bound: if each layer `V_{λ, i}` of
`G.cdpFinpartition γA γD γI γJ lam` is the union of a nonempty subcollection `S i ⊆ P.parts` of
blocks of a partition `P` of `Finset.univ`, then
`P.entropy ≤ G.cdpEntropy ... + G.cdpWeightedMean ... (fun i ↦ Real.log (S i).card)`. -/
theorem entropy_le_cdpEntropy_add_cdpWeightedMean_of_biUnion {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (G : SimpleGraph V) (γA γD γI γJ lam : ℝ)
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam)
    (S : Fin ((maxCoreDist G) γA γD γI γJ lam + 1) → Finset (Finset V))
    (hSP : ∀ i, S i ⊆ P.parts) (hSne : ∀ i, (S i).Nonempty)
    (hS_eq : ∀ i, (cdpLayerFinset G) γA γD γI γJ lam i = (S i).biUnion id) :
    (entropy P) ≤
      (cdpEntropy G) γA γD γI γJ lam +
        (cdpWeightedMean G) γA γD γI γJ lam (fun i ↦ Real.log ((S i).card : ℝ)) := by
  have hP_parts : P.parts = Finset.univ.biUnion S := by
    refine Finset.Subset.antisymm (fun p hp ↦ ?_) (Finset.biUnion_subset.mpr fun i _ ↦ hSP i)
    obtain ⟨v, hvp⟩ := P.nonempty_of_mem_parts hp
    let i := (cdpIndex G) γA γD γI γJ lam v
    have hvi : v ∈ (cdpLayerFinset G) γA γD γI γJ lam i := by
      simp [i, mem_cdpLayerFinset_iff]
    rw [hS_eq i, Finset.mem_biUnion] at hvi
    obtain ⟨p', hp'S, hvp'⟩ := hvi
    obtain rfl := P.eq_of_mem_parts hp (hSP i hp'S) hvp hvp'
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp'S⟩
  have hdisj :
      ((Finset.univ : Finset (Fin ((maxCoreDist G) γA γD γI γJ lam + 1))) : Set _).PairwiseDisjoint
        S := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpi hpj
    obtain ⟨v, hvp⟩ := P.nonempty_of_mem_parts (hSP i hpi)
    have hvi : v ∈ (cdpLayerFinset G) γA γD γI γJ lam i := by
      rw [hS_eq i]; exact Finset.mem_biUnion.mpr ⟨p, hpi, hvp⟩
    have hvj : v ∈ (cdpLayerFinset G) γA γD γI γJ lam j := by
      rw [hS_eq j]; exact Finset.mem_biUnion.mpr ⟨p, hpj, hvp⟩
    rw [mem_cdpLayerFinset_iff] at hvi hvj
    exact hij (Fin.ext (hvi.symm.trans hvj))
  have hent :
      (entropy P) =
        ∑ i : Fin ((maxCoreDist G) γA γD γI γJ lam + 1),
          ∑ p ∈ S i, Real.negMulLog ((p.card : ℝ) / Fintype.card V) := by
    rw [entropy_def, hP_parts, Finset.sum_biUnion hdisj]
  have hsum_le :
      ∑ i : Fin ((maxCoreDist G) γA γD γI γJ lam + 1),
          ∑ p ∈ S i, Real.negMulLog ((p.card : ℝ) / Fintype.card V) ≤
        ∑ i : Fin ((maxCoreDist G) γA γD γI γJ lam + 1),
          (Real.negMulLog ((((cdpLayerFinset G) γA γD γI γJ lam i).card : ℝ) / Fintype.card V) +
            ((((cdpLayerFinset G) γA γD γI γJ lam i).card : ℝ) * Real.log ((S i).card : ℝ)) /
              Fintype.card V) :=
    Finset.sum_le_sum fun i _ ↦
      entropy_sum_block_le P G γA γD γI γJ lam hconn hlam i (S i) (hSP i) (hSne i) (hS_eq i)
  rw [← hent, Finset.sum_add_distrib, ← Finset.sum_div] at hsum_le
  simpa only [cdpEntropy_def, cdpWeightedMean_def] using hsum_le

/-- Partition refinement entropy bound: if `P ≤ G.cdpFinpartition γA γD γI γJ lam`, then `0 < k i`
for every layer `i`, where `k i := (P.parts.filter (· ⊆ G.cdpLayerFinset ...)).card`, and
`P.entropy ≤ G.cdpEntropy ... + G.cdpWeightedMean ... (fun i ↦ Real.log (k i))`. -/
theorem entropy_le_cdpEntropy_add_cdpWeightedMean {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (G : SimpleGraph V) (γA γD γI γJ lam : ℝ)
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam)
    (hP : P ≤ (cdpFinpartition G) γA γD γI γJ lam) :
    let k : Fin ((maxCoreDist G) γA γD γI γJ lam + 1) → ℕ :=
      fun i ↦ (P.parts.filter (· ⊆ (cdpLayerFinset G) γA γD γI γJ lam i)).card
    (∀ i, 0 < k i) ∧
      (entropy P) ≤
        (cdpEntropy G) γA γD γI γJ lam +
          (cdpWeightedMean G) γA γD γI γJ lam (fun i ↦ Real.log (k i)) := by
  let S : Fin ((maxCoreDist G) γA γD γI γJ lam + 1) → Finset (Finset V) :=
    fun i ↦ P.parts.filter (· ⊆ (cdpLayerFinset G) γA γD γI γJ lam i)
  have hSP : ∀ i, S i ⊆ P.parts := fun i ↦ Finset.filter_subset _ _
  have hSne : ∀ i, (S i).Nonempty := fun i ↦ by
    have hmem := ((mem_cdpFinpartition_parts_iff G) γA γD γI γJ lam hconn hlam _).mpr ⟨i, rfl⟩
    obtain ⟨p, hp, hpi⟩ := Finpartition.exists_le_of_le hP hmem
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hpi⟩⟩
  have hS_eq : ∀ i, (cdpLayerFinset G) γA γD γI γJ lam i = (S i).biUnion id := fun i ↦ by
    refine Finset.Subset.antisymm (fun v hv ↦ ?_)
      (Finset.biUnion_subset.mpr fun p hp ↦ (Finset.mem_filter.mp hp).2)
    obtain ⟨p, hp, hvp⟩ := P.exists_mem (Finset.mem_univ v)
    obtain ⟨q, hq, hpq⟩ := hP hp
    have hmem := ((mem_cdpFinpartition_parts_iff G) γA γD γI γJ lam hconn hlam _).mpr ⟨i, rfl⟩
    obtain rfl := ((cdpFinpartition G) γA γD γI γJ lam).eq_of_mem_parts hq hmem (hpq hvp) hv
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpq⟩, hvp⟩
  refine ⟨fun i ↦ Finset.card_pos.mpr (hSne i),
    (entropy_le_cdpEntropy_add_cdpWeightedMean_of_biUnion P) G γA γD γI γJ lam hconn hlam S hSP hSne
      hS_eq⟩

/-- Base-`b` (`1 < b`) version of `entropy_le_cdpEntropy_add_cdpWeightedMean`. -/
theorem entropyBase_le_cdpEntropyBase_add_cdpWeightedMean {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (G : SimpleGraph V) (γA γD γI γJ lam b : ℝ)
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam)
    (hb : 1 < b) (hP : P ≤ (cdpFinpartition G) γA γD γI γJ lam) :
    let k : Fin ((maxCoreDist G) γA γD γI γJ lam + 1) → ℕ :=
      fun i ↦ (P.parts.filter (· ⊆ (cdpLayerFinset G) γA γD γI γJ lam i)).card
    (∀ i, 0 < k i) ∧
      (entropyBase P) b ≤
        (cdpEntropyBase G) γA γD γI γJ lam b +
          (cdpWeightedMean G) γA γD γI γJ lam (fun i ↦ Real.logb b (k i)) := by
  obtain ⟨hk, hle⟩ := (entropy_le_cdpEntropy_add_cdpWeightedMean P) G γA γD γI γJ lam hconn hlam hP
  refine ⟨hk, ?_⟩
  have hlog : 0 < Real.log b := Real.log_pos hb
  have hdiv := div_le_div_of_nonneg_right hle hlog.le
  rw [add_div, ← cdpWeightedMean_div_const] at hdiv
  simpa only [entropyBase_def, cdpEntropyBase_def, Real.logb] using hdiv

end RefinementEntropyBound



section CDPEntropyComparison

variable {V : Type*}

/-- Refinement entropy comparison between two eigenvalues: if the `lam`-CDP refines the `μ`-CDP,
then there exist `D_μ + 1` positive integers `k i` such that
`I_λ ≤ I_μ + W_μ(log k_0, ..., log k_{D_μ})`. -/
theorem cdpEntropy_le_of_le (G : SimpleGraph V) (γA γD γI γJ lam μ : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam)
    (hμ : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot μ)
    (hle : (cdpFinpartition G) γA γD γI γJ lam ≤ (cdpFinpartition G) γA γD γI γJ μ) :
    ∃ k : Fin ((maxCoreDist G) γA γD γI γJ μ + 1) → ℕ,
      (∀ i, 0 < k i) ∧
        (cdpEntropy G) γA γD γI γJ lam ≤
          (cdpEntropy G) γA γD γI γJ μ +
            (cdpWeightedMean G) γA γD γI γJ μ (fun i ↦ Real.log (k i)) := by
  obtain ⟨hk, hbd⟩ :=
    (entropy_le_cdpEntropy_add_cdpWeightedMean ((cdpFinpartition G) γA γD γI γJ lam))
      G γA γD γI γJ μ hconn hμ hle
  rw [← (cdpEntropy_eq_finpartitionEntropy G) γA γD γI γJ lam hconn hlam] at hbd
  exact ⟨_, hk, hbd⟩

/-- Base-`b` (`1 < b`) version of `cdpEntropy_le_of_le`. -/
theorem cdpEntropyBase_le_of_le (G : SimpleGraph V) (γA γD γI γJ lam μ b : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam)
    (hμ : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot μ) (hb : 1 < b)
    (hle : (cdpFinpartition G) γA γD γI γJ lam ≤ (cdpFinpartition G) γA γD γI γJ μ) :
    ∃ k : Fin ((maxCoreDist G) γA γD γI γJ μ + 1) → ℕ,
      (∀ i, 0 < k i) ∧
        (cdpEntropyBase G) γA γD γI γJ lam b ≤
          (cdpEntropyBase G) γA γD γI γJ μ b +
            (cdpWeightedMean G) γA γD γI γJ μ (fun i ↦ Real.logb b (k i)) := by
  obtain ⟨hk, hbd⟩ :=
    (entropyBase_le_cdpEntropyBase_add_cdpWeightedMean ((cdpFinpartition G) γA γD γI γJ lam))
      G γA γD γI γJ μ b hconn hμ hb hle
  rw [← (cdpEntropyBase_eq_finpartitionEntropyBase G) γA γD γI γJ lam b hconn hlam] at hbd
  exact ⟨_, hk, hbd⟩

/-- Constructibility entropy comparison between two eigenvalues: if the `μ`-CDP can be constructed
from the `lam`-CDP, then there exist `D_μ + 1` positive integers `k i` such that
`I_λ ≤ I_μ + W_μ(log k_0, ..., log k_{D_μ})`. -/
theorem cdpEntropy_le_of_isConstructibleFrom (G : SimpleGraph V) (γA γD γI γJ lam μ : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam)
    (hμ : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot μ)
    (hconst : (IsConstructibleFrom ((cdpFinpartition G) γA γD γI γJ μ))
      ((cdpFinpartition G) γA γD γI γJ lam)) :
    ∃ k : Fin ((maxCoreDist G) γA γD γI γJ μ + 1) → ℕ,
      (∀ i, 0 < k i) ∧
        (cdpEntropy G) γA γD γI γJ lam ≤
          (cdpEntropy G) γA γD γI γJ μ +
            (cdpWeightedMean G) γA γD γI γJ μ (fun i ↦ Real.log (k i)) :=
  (cdpEntropy_le_of_le G) γA γD γI γJ lam μ hconn hlam hμ
    (isConstructibleFrom_iff_le.mp hconst)

/-- Base-`b` (`1 < b`) version of `cdpEntropy_le_of_isConstructibleFrom`. -/
theorem cdpEntropyBase_le_of_isConstructibleFrom (G : SimpleGraph V) (γA γD γI γJ lam μ b : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam)
    (hμ : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot μ) (hb : 1 < b)
    (hconst : (IsConstructibleFrom ((cdpFinpartition G) γA γD γI γJ μ))
      ((cdpFinpartition G) γA γD γI γJ lam)) :
    ∃ k : Fin ((maxCoreDist G) γA γD γI γJ μ + 1) → ℕ,
      (∀ i, 0 < k i) ∧
        (cdpEntropyBase G) γA γD γI γJ lam b ≤
          (cdpEntropyBase G) γA γD γI γJ μ b +
            (cdpWeightedMean G) γA γD γI γJ μ (fun i ↦ Real.logb b (k i)) :=
  (cdpEntropyBase_le_of_le G) γA γD γI γJ lam μ b hconn hlam hμ hb
    (isConstructibleFrom_iff_le.mp hconst)

/-- Equitable-partition entropy comparison: if the `lam`-CDP is an equitable partition with divisor
matrix `B`, `μ` is an eigenvalue of `B` with `m_U(μ) = m_B(μ)`, and `γA ≠ 0`, then there exist
`D_μ + 1` positive integers `k i` such that `I_λ ≤ I_μ + W_μ(log k_0, ..., log k_{D_μ})`. -/
theorem cdpEntropy_le_of_equitable (G : SimpleGraph V) (γA γD γI γJ lam μ : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected) (hγA : γA ≠ 0)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam)
    {B : Matrix (Fin ((maxCoreDist G) γA γD γI γJ lam + 1))
      (Fin ((maxCoreDist G) γA γD γI γJ lam + 1)) ℝ}
    (hUC : (univAdjMatrix G) γA γD γI γJ * (cdpCharMatrix G) γA γD γI γJ lam =
      (cdpCharMatrix G) γA γD γI γJ lam * B)
    (hμ : B.charpoly.IsRoot μ)
    (hm : ((univAdjMatrix G) γA γD γI γJ).charpoly.roots.count μ = B.charpoly.roots.count μ) :
    ∃ k : Fin ((maxCoreDist G) γA γD γI γJ μ + 1) → ℕ,
      (∀ i, 0 < k i) ∧
        (cdpEntropy G) γA γD γI γJ lam ≤
          (cdpEntropy G) γA γD γI γJ μ +
            (cdpWeightedMean G) γA γD γI γJ μ (fun i ↦ Real.log (k i)) := by
  have hμ_U := (isRoot_univAdjMatrix_of_mul_cdpCharMatrix_eq G) γA γD γI γJ lam hlam hUC hμ
  obtain ⟨_, _, _, _, _, hrec⟩ := (eqCVThm G) γA γD γI γJ lam μ hconn hγA hlam hUC hμ
  exact (cdpEntropy_le_of_isConstructibleFrom G) γA γD γI γJ lam μ hconn hlam hμ_U (hrec hm).2.2

/-- Base-`b` (`1 < b`) version of `cdpEntropy_le_of_equitable`. -/
theorem cdpEntropyBase_le_of_equitable (G : SimpleGraph V) (γA γD γI γJ lam μ b : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected) (hγA : γA ≠ 0)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) (hb : 1 < b)
    {B : Matrix (Fin ((maxCoreDist G) γA γD γI γJ lam + 1))
      (Fin ((maxCoreDist G) γA γD γI γJ lam + 1)) ℝ}
    (hUC : (univAdjMatrix G) γA γD γI γJ * (cdpCharMatrix G) γA γD γI γJ lam =
      (cdpCharMatrix G) γA γD γI γJ lam * B)
    (hμ : B.charpoly.IsRoot μ)
    (hm : ((univAdjMatrix G) γA γD γI γJ).charpoly.roots.count μ = B.charpoly.roots.count μ) :
    ∃ k : Fin ((maxCoreDist G) γA γD γI γJ μ + 1) → ℕ,
      (∀ i, 0 < k i) ∧
        (cdpEntropyBase G) γA γD γI γJ lam b ≤
          (cdpEntropyBase G) γA γD γI γJ μ b +
            (cdpWeightedMean G) γA γD γI γJ μ (fun i ↦ Real.logb b (k i)) := by
  have hμ_U := (isRoot_univAdjMatrix_of_mul_cdpCharMatrix_eq G) γA γD γI γJ lam hlam hUC hμ
  obtain ⟨_, _, _, _, _, hrec⟩ := (eqCVThm G) γA γD γI γJ lam μ hconn hγA hlam hUC hμ
  exact (cdpEntropyBase_le_of_isConstructibleFrom G) γA γD γI γJ lam μ b hconn hlam hμ_U hb
    (hrec hm).2.2

end CDPEntropyComparison

/-! ### 3. Minimum–Maximum Bounds and Extremal Structure -/

section MinMaxBounds

/-- Shifted lower bound term for `I_λ + (k / n) * log (k / n)`:
`0` when `k = n` and `-((n - k) / n) * log ((n - k) / n)` otherwise. -/
noncomputable def cdpEntropyLowerShiftBound (n k : ℕ) : ℝ :=
  if k = n then 0 else -(((n - k : ℕ) : ℝ) / n) * Real.log (((n - k : ℕ) : ℝ) / n)

/-- Definitional expansion of `cdpEntropyLowerShiftBound`. -/
theorem cdpEntropyLowerShiftBound_def (n k : ℕ) :
    cdpEntropyLowerShiftBound n k =
      if k = n then 0
      else -(((n - k : ℕ) : ℝ) / n) * Real.log (((n - k : ℕ) : ℝ) / n) := rfl

/-- `cdpEntropyLowerShiftBound n k` equals `Real.negMulLog (((n - k : ℕ) : ℝ) / n)`
for all `n k : ℕ`. -/
theorem cdpEntropyLowerShiftBound_eq_negMulLog {n k : ℕ} :
    cdpEntropyLowerShiftBound n k = Real.negMulLog (((n - k : ℕ) : ℝ) / n) := by
  rw [cdpEntropyLowerShiftBound_def, Real.negMulLog]
  split_ifs with h
  · simp [h]
  · rfl

/-- Shifted upper bound term `-((n - k) / n) * log (1 / n)` for `I_λ + (k / n) * log (k / n)`. -/
noncomputable def cdpEntropyUpperShiftBound (n k : ℕ) : ℝ :=
  -(((n - k : ℕ) : ℝ) / n) * Real.log (1 / (n : ℝ))

/-- Definitional expansion of `cdpEntropyUpperShiftBound`. -/
theorem cdpEntropyUpperShiftBound_def (n k : ℕ) :
    cdpEntropyUpperShiftBound n k = -(((n - k : ℕ) : ℝ) / n) * Real.log (1 / (n : ℝ)) := rfl

/-- At `k = n`, `cdpEntropyUpperShiftBound n n = 0`. -/
@[simp]
theorem cdpEntropyUpperShiftBound_self (n : ℕ) : cdpEntropyUpperShiftBound n n = 0 := by
  simp [cdpEntropyUpperShiftBound_def]

/-- Lower bound `Real.binEntropy (k / n)` on `I_λ` for `n` vertices and `k` core vertices. -/
noncomputable def cdpEntropyLowerBound (n k : ℕ) : ℝ := Real.binEntropy ((k : ℝ) / n)

/-- Definitional expansion of `cdpEntropyLowerBound`. -/
theorem cdpEntropyLowerBound_def (n k : ℕ) :
    cdpEntropyLowerBound n k = Real.binEntropy ((k : ℝ) / n) := rfl

/-- At `k = n` (`n > 0`), `cdpEntropyLowerBound n n = 0`. -/
@[simp]
theorem cdpEntropyLowerBound_self {n : ℕ} (hn : 0 < n) : cdpEntropyLowerBound n n = 0 := by
  rw [cdpEntropyLowerBound_def, div_self (Nat.cast_ne_zero.mpr hn.ne'), Real.binEntropy_one]

/-- Decomposition
`cdpEntropyLowerBound n k = Real.negMulLog (k / n) + cdpEntropyLowerShiftBound n k`
for `k ≤ n` and `0 < n`. -/
theorem cdpEntropyLowerBound_eq_negMulLog_add_shift {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    cdpEntropyLowerBound n k =
      Real.negMulLog ((k : ℝ) / n) + cdpEntropyLowerShiftBound n k := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [cdpEntropyLowerBound_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    cdpEntropyLowerShiftBound_eq_negMulLog,
    show (1 : ℝ) - (k : ℝ) / n = ((n - k : ℕ) : ℝ) / n by
      rw [Nat.cast_sub hk]; field_simp [hn']]

/-- Upper bound `Real.negMulLog (k / n) + cdpEntropyUpperShiftBound n k` on `I_λ`. -/
noncomputable def cdpEntropyUpperBound (n k : ℕ) : ℝ :=
  Real.negMulLog ((k : ℝ) / n) + cdpEntropyUpperShiftBound n k

/-- Definitional expansion of `cdpEntropyUpperBound`. -/
theorem cdpEntropyUpperBound_def (n k : ℕ) :
    cdpEntropyUpperBound n k = Real.negMulLog ((k : ℝ) / n) + cdpEntropyUpperShiftBound n k := rfl

/-- At `k = n` (`0 < n`), `cdpEntropyUpperBound n n = 0`. -/
@[simp]
theorem cdpEntropyUpperBound_self {n : ℕ} (hn : 0 < n) : cdpEntropyUpperBound n n = 0 := by
  rw [cdpEntropyUpperBound_def, cdpEntropyUpperShiftBound_self, add_zero,
    div_self (Nat.cast_ne_zero.mpr hn.ne'), Real.negMulLog_one]

variable {V : Type*}

private lemma sum_succ_card_cdpLayerFinset (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) :
    ∑ i : Fin ((maxCoreDist G) γA γD γI γJ lam),
        ((cdpLayerFinset G) γA γD γI γJ lam i.succ).card =
      Fintype.card V - ((coreVertices G) γA γD γI γJ lam).ncard := by
  have hsum := (sum_card_cdpLayerFinset G) γA γD γI γJ lam
  rw [Fin.sum_univ_succ, (card_cdpLayerFinset_zero G) γA γD γI γJ lam hconn hlam] at hsum
  omega

private lemma cdpEntropy_eq_negMulLog_add_sum_succ (G : SimpleGraph V) (γA γD γI γJ lam : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) :
    (cdpEntropy G) γA γD γI γJ lam =
      Real.negMulLog ((((coreVertices G) γA γD γI γJ lam).ncard : ℝ) / Fintype.card V) +
        ∑ i : Fin ((maxCoreDist G) γA γD γI γJ lam),
          Real.negMulLog
            ((((cdpLayerFinset G) γA γD γI γJ lam i.succ).card : ℝ) / Fintype.card V) := by
  rw [cdpEntropy_def, Fin.sum_univ_succ,
    (card_cdpLayerFinset_zero G) γA γD γI γJ lam hconn hlam]

/-- Shifted minimum–maximum bounds on `I_λ`: for `n = |V|` and `k = |CV_λ|`, we have `1 ≤ k ≤ n`
and `cdpEntropyLowerShiftBound n k ≤ I_λ + (k / n) * log (k / n) ≤ cdpEntropyUpperShiftBound n k`.
-/
theorem minmaxBdds (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) :
    let n := Fintype.card V
    let k := ((coreVertices G) γA γD γI γJ lam).ncard
    1 ≤ k ∧ k ≤ n ∧
      cdpEntropyLowerShiftBound n k ≤
        (cdpEntropy G) γA γD γI γJ lam + ((k : ℝ) / n) * Real.log ((k : ℝ) / n) ∧
      (cdpEntropy G) γA γD γI γJ lam + ((k : ℝ) / n) * Real.log ((k : ℝ) / n) ≤
        cdpEntropyUpperShiftBound n k := by
  intro n k
  have hk_pos : 1 ≤ k :=
    ((coreVertices_nonempty G) γA γD γI γJ lam hlam).ncard_pos
  have hDle : (maxCoreDist G) γA γD γI γJ lam + k ≤ n :=
    (maxCoreDist_add_ncard_coreVertices_le G) γA γD γI γJ lam hconn hlam
  have hk_le : k ≤ n := by omega
  have : Nonempty V := hconn.nonempty
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hsplit := (cdpEntropy_eq_negMulLog_add_sum_succ G) γA γD γI γJ lam hconn hlam
  have hshift :
      (cdpEntropy G) γA γD γI γJ lam + ((k : ℝ) / n) * Real.log ((k : ℝ) / n) =
        ∑ i : Fin ((maxCoreDist G) γA γD γI γJ lam),
          Real.negMulLog ((((cdpLayerFinset G) γA γD γI γJ lam i.succ).card : ℝ) / n) := by
    rw [hsplit, Real.negMulLog]
    change -((k : ℝ) / n) * Real.log ((k : ℝ) / n) + _ + ((k : ℝ) / n) * Real.log ((k : ℝ) / n) = _
    ring
  refine ⟨hk_pos, hk_le, ?_, ?_⟩ <;> rw [hshift]
  · rcases eq_or_lt_of_le hk_le with hkn | hk_lt
    · have hD0 : (maxCoreDist G) γA γD γI γJ lam = 0 := by omega
      rw [cdpEntropyLowerShiftBound_eq_negMulLog, hkn, Nat.sub_self, Nat.cast_zero, zero_div,
        Real.negMulLog_zero]
      exact Finset.sum_eq_zero (fun i _ ↦ False.elim (by have := i.isLt; omega)) |>.ge
    · have hsum_succ :
          ∑ i : Fin ((maxCoreDist G) γA γD γI γJ lam),
              (((cdpLayerFinset G) γA γD γI γJ lam i.succ).card : ℝ) = ((n - k : ℕ) : ℝ) := by
        exact_mod_cast (sum_succ_card_cdpLayerFinset G) γA γD γI γJ lam hconn hlam
      have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk_lt)
      calc cdpEntropyLowerShiftBound n k
          = ((n - k : ℕ) : ℝ) / n * (-Real.log (((n - k : ℕ) : ℝ) / n)) := by
            rw [cdpEntropyLowerShiftBound_eq_negMulLog, Real.negMulLog]; ring
        _ = ∑ i : Fin ((maxCoreDist G) γA γD γI γJ lam),
              ((((cdpLayerFinset G) γA γD γI γJ lam i.succ).card : ℝ) / n) *
                (-Real.log (((n - k : ℕ) : ℝ) / n)) := by
            rw [← Finset.sum_mul, ← Finset.sum_div, hsum_succ]
        _ ≤ ∑ i : Fin ((maxCoreDist G) γA γD γI γJ lam),
              Real.negMulLog ((((cdpLayerFinset G) γA γD γI γJ lam i.succ).card : ℝ) / n) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hci_pos : (0 : ℝ) < ((cdpLayerFinset G) γA γD γI γJ lam i.succ).card :=
              Nat.cast_pos.mpr
                (Finset.card_pos.mpr
                  ((cdpLayerFinset_nonempty G) γA γD γI γJ lam hconn hlam i.succ))
            have hci_le : (((cdpLayerFinset G) γA γD γI γJ lam i.succ).card : ℝ) ≤ (n - k : ℕ) :=
              Nat.cast_le.mpr <|
                (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
                  ((sum_succ_card_cdpLayerFinset G) γA γD γI γJ lam hconn hlam).le
            have hlog :
                Real.log ((((cdpLayerFinset G) γA γD γI γJ lam i.succ).card : ℝ) / n) ≤
                  Real.log (((n - k : ℕ) : ℝ) / n) :=
              Real.log_le_log (div_pos hci_pos hn_pos)
                (div_le_div_of_nonneg_right hci_le hn_pos.le)
            rw [Real.negMulLog, neg_mul, ← mul_neg]
            exact mul_le_mul_of_nonneg_left (neg_le_neg hlog) (div_nonneg hci_pos.le hn_pos.le)
  · have hsum_succ :
        ∑ i : Fin ((maxCoreDist G) γA γD γI γJ lam),
            (((cdpLayerFinset G) γA γD γI γJ lam i.succ).card : ℝ) = ((n - k : ℕ) : ℝ) := by
      exact_mod_cast (sum_succ_card_cdpLayerFinset G) γA γD γI γJ lam hconn hlam
    calc ∑ i : Fin ((maxCoreDist G) γA γD γI γJ lam),
            Real.negMulLog ((((cdpLayerFinset G) γA γD γI γJ lam i.succ).card : ℝ) / n)
        ≤ ∑ i : Fin ((maxCoreDist G) γA γD γI γJ lam),
            ((((cdpLayerFinset G) γA γD γI γJ lam i.succ).card : ℝ) / n) *
              (-Real.log (1 / (n : ℝ))) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hci_ge1 : (1 : ℝ) ≤ ((cdpLayerFinset G) γA γD γI γJ lam i.succ).card :=
            Nat.one_le_cast.mpr
              (Finset.card_pos.mpr ((cdpLayerFinset_nonempty G) γA γD γI γJ lam hconn hlam i.succ))
          have hlog :
              Real.log (1 / (n : ℝ)) ≤
                Real.log ((((cdpLayerFinset G) γA γD γI γJ lam i.succ).card : ℝ) / n) :=
            Real.log_le_log (div_pos zero_lt_one hn_pos)
              (div_le_div_of_nonneg_right hci_ge1 hn_pos.le)
          rw [Real.negMulLog, neg_mul, ← mul_neg]
          exact mul_le_mul_of_nonneg_left (neg_le_neg hlog)
            (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
      _ = cdpEntropyUpperShiftBound n k := by
          rw [← Finset.sum_mul, ← Finset.sum_div, hsum_succ, cdpEntropyUpperShiftBound_def]
          ring

/-- Unshifted minimum–maximum bounds on `I_λ`:
`cdpEntropyLowerBound n k ≤ I_λ ≤ cdpEntropyUpperBound n k`. -/
theorem minmaxBdds_unshifted (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) :
    let n := Fintype.card V
    let k := ((coreVertices G) γA γD γI γJ lam).ncard
    1 ≤ k ∧ k ≤ n ∧
      cdpEntropyLowerBound n k ≤ (cdpEntropy G) γA γD γI γJ lam ∧
      (cdpEntropy G) γA γD γI γJ lam ≤ cdpEntropyUpperBound n k := by
  obtain ⟨hk_pos, hk_le, hlo, hhi⟩ := (minmaxBdds G) γA γD γI γJ lam hconn hlam
  have : Nonempty V := hconn.nonempty
  have hn_pos : 0 < Fintype.card V := Fintype.card_pos
  refine ⟨hk_pos, hk_le, ?_, ?_⟩
  · rw [cdpEntropyLowerBound_eq_negMulLog_add_shift hn_pos hk_le, Real.negMulLog]
    linarith
  · rw [cdpEntropyUpperBound_def, Real.negMulLog]
    linarith

/-- Base-`b` (`1 < b`) shifted form of `minmaxBdds`. -/
theorem minmaxBddsBase (G : SimpleGraph V) (γA γD γI γJ lam b : ℝ) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) (hb : 1 < b) :
    let n := Fintype.card V
    let k := ((coreVertices G) γA γD γI γJ lam).ncard
    1 ≤ k ∧ k ≤ n ∧
      cdpEntropyLowerShiftBound n k / Real.log b ≤
        (cdpEntropyBase G) γA γD γI γJ lam b + ((k : ℝ) / n) * Real.logb b ((k : ℝ) / n) ∧
      (cdpEntropyBase G) γA γD γI γJ lam b + ((k : ℝ) / n) * Real.logb b ((k : ℝ) / n) ≤
        cdpEntropyUpperShiftBound n k / Real.log b := by
  obtain ⟨hk_pos, hk_le, hlo, hhi⟩ := (minmaxBdds G) γA γD γI γJ lam hconn hlam
  have hlog : 0 < Real.log b := Real.log_pos hb
  refine ⟨hk_pos, hk_le, ?_, ?_⟩
  · have hdiv := div_le_div_of_nonneg_right hlo hlog.le
    rwa [add_div, ← cdpEntropyBase_def, mul_div_assoc, ← Real.logb] at hdiv
  · have hdiv := div_le_div_of_nonneg_right hhi hlog.le
    rwa [add_div, ← cdpEntropyBase_def, mul_div_assoc, ← Real.logb] at hdiv

/-- Base-`b` (`1 < b`) unshifted form of `minmaxBdds_unshifted`. -/
theorem minmaxBddsBase_unshifted (G : SimpleGraph V) (γA γD γI γJ lam b : ℝ) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) (hb : 1 < b) :
    let n := Fintype.card V
    let k := ((coreVertices G) γA γD γI γJ lam).ncard
    1 ≤ k ∧ k ≤ n ∧
      cdpEntropyLowerBound n k / Real.log b ≤ (cdpEntropyBase G) γA γD γI γJ lam b ∧
      (cdpEntropyBase G) γA γD γI γJ lam b ≤ cdpEntropyUpperBound n k / Real.log b := by
  obtain ⟨hk_pos, hk_le, hlo, hhi⟩ := (minmaxBdds_unshifted G) γA γD γI γJ lam hconn hlam
  have hlog : 0 < Real.log b := Real.log_pos hb
  exact ⟨hk_pos, hk_le, div_le_div_of_nonneg_right hlo hlog.le,
    div_le_div_of_nonneg_right hhi hlog.le⟩

/-- When all vertices are `lam`-core (`|CV_λ| = |V|`), `G.cdpEntropy` vanishes and the `λ`-CDP has
`1` block. -/
theorem cdpEntropy_eq_zero_of_ncard_coreVertices_eq_card (G : SimpleGraph V) (γA γD γI γJ lam : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam)
    (hkn : ((coreVertices G) γA γD γI γJ lam).ncard = Fintype.card V) :
    (cdpEntropy G) γA γD γI γJ lam = 0 ∧
      ((cdpFinpartition G) γA γD γI γJ lam).parts.card = 1 := by
  have hDle := (maxCoreDist_add_ncard_coreVertices_le G) γA γD γI γJ lam hconn hlam
  have hD0 : (maxCoreDist G) γA γD γI γJ lam = 0 := by omega
  have hparts : ((cdpFinpartition G) γA γD γI γJ lam).parts.card = 1 := by
    rw [(card_cdpFinpartition_parts G) γA γD γI γJ lam hconn hlam, hD0]
  have hent : (cdpEntropy G) γA γD γI γJ lam = 0 := by
    have : Nonempty V := hconn.nonempty
    have hsum0 :
        ∑ i : Fin ((maxCoreDist G) γA γD γI γJ lam),
            Real.negMulLog
              ((((cdpLayerFinset G) γA γD γI γJ lam i.succ).card : ℝ) / Fintype.card V) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ False.elim (by have := i.isLt; omega)
    rw [(cdpEntropy_eq_negMulLog_add_sum_succ G) γA γD γI γJ lam hconn hlam, hsum0,
      add_zero, hkn, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), Real.negMulLog_one]
  exact ⟨hent, hparts⟩

/-- Lower-bound equality characterization (`maxCoreDist` form): when `k < n`,
`I_λ = cdpEntropyLowerBound n k` if and only if `G.maxCoreDist γA γD γI γJ lam = 1`. -/
theorem cdpEntropy_eq_lowerBound_iff_maxCoreDist_eq_one (G : SimpleGraph V) (γA γD γI γJ lam : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam)
    (hk_lt : ((coreVertices G) γA γD γI γJ lam).ncard < Fintype.card V) :
    (cdpEntropy G) γA γD γI γJ lam =
        cdpEntropyLowerBound (Fintype.card V) ((coreVertices G) γA γD γI γJ lam).ncard ↔
      (maxCoreDist G) γA γD γI γJ lam = 1 := by
  set n := Fintype.card V
  set k := ((coreVertices G) γA γD γI γJ lam).ncard
  set D := (maxCoreDist G) γA γD γI γJ lam
  have : Nonempty V := hconn.nonempty
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hk_le : k ≤ n := hk_lt.le
  have hnk_nat : 0 < n - k := Nat.sub_pos_of_lt hk_lt
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr hnk_nat
  have hsum_succ :
      ∑ i : Fin D, (((cdpLayerFinset G) γA γD γI γJ lam i.succ).card : ℝ) = ((n - k : ℕ) : ℝ) := by
    exact_mod_cast (sum_succ_card_cdpLayerFinset G) γA γD γI γJ lam hconn hlam
  have hdiff :
      (cdpEntropy G) γA γD γI γJ lam - cdpEntropyLowerBound n k =
        ∑ i : Fin D,
          ((((cdpLayerFinset G) γA γD γI γJ lam i.succ).card : ℝ) / n) *
            (Real.log (((n - k : ℕ) : ℝ) / n) -
              Real.log ((((cdpLayerFinset G) γA γD γI γJ lam i.succ).card : ℝ) / n)) := by
    rw [(cdpEntropy_eq_negMulLog_add_sum_succ G) γA γD γI γJ lam hconn hlam,
      cdpEntropyLowerBound_eq_negMulLog_add_shift Fintype.card_pos hk_le,
      cdpEntropyLowerShiftBound_eq_negMulLog]
    have hlow :
        Real.negMulLog (((n - k : ℕ) : ℝ) / n) =
          ∑ i : Fin D,
            ((((cdpLayerFinset G) γA γD γI γJ lam i.succ).card : ℝ) / n) *
              (-Real.log (((n - k : ℕ) : ℝ) / n)) := by
      rw [← Finset.sum_mul, ← Finset.sum_div, hsum_succ, Real.negMulLog]; ring
    rw [add_sub_add_left_eq_sub, hlow, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.negMulLog]
    ring
  have hterm_nn : ∀ i : Fin D,
      0 ≤ ((((cdpLayerFinset G) γA γD γI γJ lam i.succ).card : ℝ) / n) *
        (Real.log (((n - k : ℕ) : ℝ) / n) -
          Real.log ((((cdpLayerFinset G) γA γD γI γJ lam i.succ).card : ℝ) / n)) := fun i ↦ by
    have hci_pos : (0 : ℝ) < ((cdpLayerFinset G) γA γD γI γJ lam i.succ).card :=
      Nat.cast_pos.mpr
        (Finset.card_pos.mpr ((cdpLayerFinset_nonempty G) γA γD γI γJ lam hconn hlam i.succ))
    have hci_le : (((cdpLayerFinset G) γA γD γI γJ lam i.succ).card : ℝ) ≤ (n - k : ℕ) :=
      Nat.cast_le.mpr <|
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
          ((sum_succ_card_cdpLayerFinset G) γA γD γI γJ lam hconn hlam).le
    have hlog := Real.log_le_log (div_pos hci_pos hn_pos)
      (div_le_div_of_nonneg_right hci_le hn_pos.le)
    exact mul_nonneg (div_nonneg hci_pos.le hn_pos.le) (sub_nonneg.mpr hlog)
  rw [← sub_eq_zero, hdiff, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm_nn i]
  constructor
  · intro h
    have hci : ∀ i : Fin D, ((cdpLayerFinset G) γA γD γI γJ lam i.succ).card = n - k := fun i ↦ by
      have hi := h i (Finset.mem_univ i)
      have hci_pos : (0 : ℝ) < ((cdpLayerFinset G) γA γD γI γJ lam i.succ).card :=
        Nat.cast_pos.mpr
          (Finset.card_pos.mpr ((cdpLayerFinset_nonempty G) γA γD γI γJ lam hconn hlam i.succ))
      rw [mul_eq_zero, or_iff_right (div_pos hci_pos hn_pos).ne', sub_eq_zero,
        Real.log_injOn_pos.eq_iff (Set.mem_Ioi.mpr (div_pos hnk_pos hn_pos))
          (Set.mem_Ioi.mpr (div_pos hci_pos hn_pos)),
        div_left_inj₀ hn_pos.ne'] at hi
      exact_mod_cast hi.symm
    have hmul : D * (n - k) = n - k := by
      have hnat := (sum_succ_card_cdpLayerFinset G) γA γD γI γJ lam hconn hlam
      change ∑ i : Fin D, ((cdpLayerFinset G) γA γD γI γJ lam i.succ).card = n - k at hnat
      simp_rw [hci, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hnat
      exact hnat
    have h1 : D * (n - k) = 1 * (n - k) := by simpa using hmul
    exact Nat.eq_of_mul_eq_mul_right hnk_nat h1
  · intro hD1 i _
    have hnat := (sum_succ_card_cdpLayerFinset G) γA γD γI γJ lam hconn hlam
    change ∑ j : Fin D, ((cdpLayerFinset G) γA γD γI γJ lam j.succ).card = n - k at hnat
    have hi0 : i = ⟨0, hD1 ▸ Nat.zero_lt_one⟩ := Fin.ext (by omega)
    have hsum1 :
        ∑ j : Fin D, ((cdpLayerFinset G) γA γD γI γJ lam j.succ).card =
          ((cdpLayerFinset G) γA γD γI γJ lam i.succ).card := by
      rw [Finset.sum_eq_single i (fun j _ hji ↦ absurd (Fin.ext (by omega)) hji)
        (fun h ↦ absurd (Finset.mem_univ i) h)]
    rw [hsum1] at hnat
    rw [hnat, sub_self, mul_zero]

/-- Lower-bound equality characterization (block-count form): when `k < n`,
`I_λ = cdpEntropyLowerBound n k` if and only if
`(G.cdpFinpartition γA γD γI γJ lam).parts.card = 2`. -/
theorem cdpEntropy_eq_lowerBound_iff_card_parts_eq_two (G : SimpleGraph V) (γA γD γI γJ lam : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam)
    (hk_lt : ((coreVertices G) γA γD γI γJ lam).ncard < Fintype.card V) :
    (cdpEntropy G) γA γD γI γJ lam =
        cdpEntropyLowerBound (Fintype.card V) ((coreVertices G) γA γD γI γJ lam).ncard ↔
      ((cdpFinpartition G) γA γD γI γJ lam).parts.card = 2 := by
  rw [(cdpEntropy_eq_lowerBound_iff_maxCoreDist_eq_one G) γA γD γI γJ lam hconn hlam hk_lt,
    (card_cdpFinpartition_parts G) γA γD γI γJ lam hconn hlam]
  omega

/-- Upper-bound equality characterization (`maxCoreDist` form):
`I_λ = cdpEntropyUpperBound n k` if and only if `G.maxCoreDist γA γD γI γJ lam = n - k`. -/
theorem cdpEntropy_eq_upperBound_iff_maxCoreDist_eq (G : SimpleGraph V) (γA γD γI γJ lam : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) :
    (cdpEntropy G) γA γD γI γJ lam =
        cdpEntropyUpperBound (Fintype.card V) ((coreVertices G) γA γD γI γJ lam).ncard ↔
      (maxCoreDist G) γA γD γI γJ lam =
        Fintype.card V - ((coreVertices G) γA γD γI γJ lam).ncard := by
  set n := Fintype.card V
  set k := ((coreVertices G) γA γD γI γJ lam).ncard
  set D := (maxCoreDist G) γA γD γI γJ lam
  have : Nonempty V := hconn.nonempty
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_succ :
      ∑ i : Fin D, (((cdpLayerFinset G) γA γD γI γJ lam i.succ).card : ℝ) = ((n - k : ℕ) : ℝ) := by
    exact_mod_cast (sum_succ_card_cdpLayerFinset G) γA γD γI γJ lam hconn hlam
  have hdiff :
      cdpEntropyUpperBound n k - (cdpEntropy G) γA γD γI γJ lam =
        ∑ i : Fin D,
          ((((cdpLayerFinset G) γA γD γI γJ lam i.succ).card : ℝ) / n) *
            (Real.log ((((cdpLayerFinset G) γA γD γI γJ lam i.succ).card : ℝ) / n) -
              Real.log (1 / (n : ℝ))) := by
    rw [(cdpEntropy_eq_negMulLog_add_sum_succ G) γA γD γI γJ lam hconn hlam,
      cdpEntropyUpperBound_def, cdpEntropyUpperShiftBound_def]
    have hup :
        -(((n - k : ℕ) : ℝ) / n) * Real.log (1 / (n : ℝ)) =
          ∑ i : Fin D,
            ((((cdpLayerFinset G) γA γD γI γJ lam i.succ).card : ℝ) / n) *
              (-Real.log (1 / (n : ℝ))) := by
      rw [← Finset.sum_mul, ← Finset.sum_div, hsum_succ]; ring
    rw [add_sub_add_left_eq_sub, hup, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.negMulLog]
    ring
  have hterm_nn : ∀ i : Fin D,
      0 ≤ ((((cdpLayerFinset G) γA γD γI γJ lam i.succ).card : ℝ) / n) *
        (Real.log ((((cdpLayerFinset G) γA γD γI γJ lam i.succ).card : ℝ) / n) -
          Real.log (1 / (n : ℝ))) := fun i ↦ by
    have hci_ge1 : (1 : ℝ) ≤ ((cdpLayerFinset G) γA γD γI γJ lam i.succ).card :=
      Nat.one_le_cast.mpr
        (Finset.card_pos.mpr ((cdpLayerFinset_nonempty G) γA γD γI γJ lam hconn hlam i.succ))
    have hlog := Real.log_le_log (div_pos zero_lt_one hn_pos)
      (div_le_div_of_nonneg_right hci_ge1 hn_pos.le)
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hlog)
  rw [eq_comm, ← sub_eq_zero, hdiff, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm_nn i]
  constructor
  · intro h
    have hci : ∀ i : Fin D, ((cdpLayerFinset G) γA γD γI γJ lam i.succ).card = 1 := fun i ↦ by
      have hi := h i (Finset.mem_univ i)
      have hci_pos : (0 : ℝ) < ((cdpLayerFinset G) γA γD γI γJ lam i.succ).card :=
        Nat.cast_pos.mpr
          (Finset.card_pos.mpr ((cdpLayerFinset_nonempty G) γA γD γI γJ lam hconn hlam i.succ))
      rw [mul_eq_zero, or_iff_right (div_pos hci_pos hn_pos).ne', sub_eq_zero,
        Real.log_injOn_pos.eq_iff (Set.mem_Ioi.mpr (div_pos hci_pos hn_pos))
          (Set.mem_Ioi.mpr (div_pos zero_lt_one hn_pos)),
        div_left_inj₀ hn_pos.ne'] at hi
      exact_mod_cast hi
    have hnat := (sum_succ_card_cdpLayerFinset G) γA γD γI γJ lam hconn hlam
    change ∑ i : Fin D, ((cdpLayerFinset G) γA γD γI γJ lam i.succ).card = n - k at hnat
    simp_rw [hci, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one] at hnat
    exact hnat
  · intro hD i _
    have hnat := (sum_succ_card_cdpLayerFinset G) γA γD γI γJ lam hconn hlam
    change ∑ j : Fin D, ((cdpLayerFinset G) γA γD γI γJ lam j.succ).card = n - k at hnat
    have hge1 : ∀ j : Fin D, 1 ≤ ((cdpLayerFinset G) γA γD γI γJ lam j.succ).card := fun j ↦
      Finset.card_pos.mpr ((cdpLayerFinset_nonempty G) γA γD γI γJ lam hconn hlam j.succ)
    have hsum_sub :
        ∑ j : Fin D, (((cdpLayerFinset G) γA γD γI γJ lam j.succ).card - 1) = 0 := by
      have h1 :
          ∑ j : Fin D, (((cdpLayerFinset G) γA γD γI γJ lam j.succ).card - 1 + 1) = n - k := by
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hnat
        exact Nat.sub_add_cancel (hge1 j)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one] at h1
      omega
    have hci1 : ((cdpLayerFinset G) γA γD γI γJ lam i.succ).card = 1 := by
      have hi0 := Finset.sum_eq_zero_iff.mp hsum_sub i (Finset.mem_univ i)
      have := hge1 i
      omega
    rw [hci1, Nat.cast_one, sub_self, mul_zero]

/-- Upper-bound equality characterization (block-count form):
`I_λ = cdpEntropyUpperBound n k` if and only if
`(G.cdpFinpartition γA γD γI γJ lam).parts.card = n - k + 1`. -/
theorem cdpEntropy_eq_upperBound_iff_card_parts_eq (G : SimpleGraph V) (γA γD γI γJ lam : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) :
    (cdpEntropy G) γA γD γI γJ lam =
        cdpEntropyUpperBound (Fintype.card V) ((coreVertices G) γA γD γI γJ lam).ncard ↔
      ((cdpFinpartition G) γA γD γI γJ lam).parts.card =
        Fintype.card V - ((coreVertices G) γA γD γI γJ lam).ncard + 1 := by
  rw [(cdpEntropy_eq_upperBound_iff_maxCoreDist_eq G) γA γD γI γJ lam hconn hlam,
    (card_cdpFinpartition_parts G) γA γD γI γJ lam hconn hlam]
  omega

/-- For fixed `n ≥ 2` and `k ≤ n`, the lower bound `cdpEntropyLowerBound n k` is maximized at
`k = n / 2` (exact maximum for even `n`, and nearest-integer maximum for odd `n`). -/
theorem cdpEntropyLowerBound_le_half {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n) :
    cdpEntropyLowerBound n k ≤ cdpEntropyLowerBound n (n / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hhalf_mem : ((n / 2 : ℕ) : ℝ) / n ∈ Set.Icc (0 : ℝ) (2⁻¹ : ℝ) := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hn_pos]
    have hle : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n 2
    linarith
  rcases le_or_gt k (n / 2) with hle | hgt
  · have hk_mem : (k : ℝ) / n ∈ Set.Icc (0 : ℝ) (2⁻¹ : ℝ) := by
      refine ⟨by positivity, le_trans ?_ hhalf_mem.2⟩
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) hn_pos.le
    exact Real.binEntropy_strictMonoOn.monotoneOn hk_mem hhalf_mem
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) hn_pos.le)
  · have hnk_le : n - k ≤ n / 2 := by omega
    have hnk_mem : ((n - k : ℕ) : ℝ) / n ∈ Set.Icc (0 : ℝ) (2⁻¹ : ℝ) := by
      refine ⟨by positivity, le_trans ?_ hhalf_mem.2⟩
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hnk_le) hn_pos.le
    rw [cdpEntropyLowerBound_def, ← Real.binEntropy_one_sub,
      show (1 : ℝ) - (k : ℝ) / n = ((n - k : ℕ) : ℝ) / n by
        rw [Nat.cast_sub hk]; field_simp [hn_pos.ne']]
    exact Real.binEntropy_strictMonoOn.monotoneOn hnk_mem hhalf_mem
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hnk_le) hn_pos.le)

/-- Universal upper bound on the lower-bound curve: `cdpEntropyLowerBound n k ≤ Real.log 2`. -/
theorem cdpEntropyLowerBound_le_log_two (n k : ℕ) :
    cdpEntropyLowerBound n k ≤ Real.log 2 :=
  Real.binEntropy_le_log_two

/-- Exact attainment of `Real.log 2` on the lower-bound curve: for `n ≥ 2`,
`cdpEntropyLowerBound n k = Real.log 2` if and only if `2 * k = n`. -/
theorem cdpEntropyLowerBound_eq_log_two_iff {n k : ℕ} (hn : 2 ≤ n) :
    cdpEntropyLowerBound n k = Real.log 2 ↔ 2 * k = n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [cdpEntropyLowerBound_def, Real.binEntropy_eq_log_two,
    show (k : ℝ) / n = 2⁻¹ ↔ (2 : ℝ) * k = n by
      rw [div_eq_iff hn_pos.ne', mul_comm (2⁻¹ : ℝ), ← div_eq_mul_inv, eq_div_iff (by norm_num),
        mul_comm]]
  exact_mod_cast Iff.rfl

end MinMaxBounds

/-! ### 4. Concrete Witnesses on `pathGraph 3` -/

section ConcreteWitness

private lemma cdpLayerFinset_pathGraph_three_zero :
    (cdpLayerFinset (pathGraph 3)) 1 0 0 0 0
        ⟨0, by rw [maxCoreDist_pathGraph_three]; omega⟩ = ({0, 2} : Finset (Fin 3)) := by
  have hconn := connected_pathGraph_three
  have hlam := isRoot_zero_univAdjMatrix_pathGraph_three
  ext v
  have h0 : ((coreDist (pathGraph 3)) 1 0 0 0 0 v = 0) ↔ v ∈ ({0, 2} : Set (Fin 3)) := by
    rw [(coreDist_eq_zero_iff (pathGraph 3)) 1 0 0 0 0 hconn hlam v, coreVertices_pathGraph_three]
  simpa [mem_cdpLayerFinset_iff] using h0

private lemma cdpLayerFinset_pathGraph_three_one :
    (cdpLayerFinset (pathGraph 3)) 1 0 0 0 0
        ⟨1, by rw [maxCoreDist_pathGraph_three]; omega⟩ = ({1} : Finset (Fin 3)) := by
  have hconn := connected_pathGraph_three
  have hlam := isRoot_zero_univAdjMatrix_pathGraph_three
  have hd0 : (coreDist (pathGraph 3)) 1 0 0 0 0 0 = 0 :=
    ((coreDist_eq_zero_iff (pathGraph 3)) 1 0 0 0 0 hconn hlam 0).mpr
      (by rw [coreVertices_pathGraph_three]; simp)
  have hd2 : (coreDist (pathGraph 3)) 1 0 0 0 0 2 = 0 :=
    ((coreDist_eq_zero_iff (pathGraph 3)) 1 0 0 0 0 hconn hlam 2).mpr
      (by rw [coreVertices_pathGraph_three]; simp)
  have hd1_le : (coreDist (pathGraph 3)) 1 0 0 0 0 1 ≤ 1 := by
    have hle := (coreDist_le_maxCoreDist (pathGraph 3)) 1 0 0 0 0 1
    rwa [maxCoreDist_pathGraph_three] at hle
  have hd1_ne : (coreDist (pathGraph 3)) 1 0 0 0 0 1 ≠ 0 := fun h0 ↦ by
    have hmem := ((coreDist_eq_zero_iff (pathGraph 3)) 1 0 0 0 0 hconn hlam 1).mp h0
    rw [coreVertices_pathGraph_three] at hmem
    simp at hmem
  have hd1 : (coreDist (pathGraph 3)) 1 0 0 0 0 1 = 1 := by omega
  ext v
  fin_cases v <;> simp [mem_cdpLayerFinset_iff, hd0, hd1, hd2]

/-- On `pathGraph 3` at `lam = 0` for `A`, the `0`-CDP entropy equals
`-(2 / 3) * log (2 / 3) - (1 / 3) * log (1 / 3)`. -/
theorem cdpEntropy_pathGraph_three :
    (cdpEntropy (pathGraph 3)) 1 0 0 0 0 =
      -(2 / 3 : ℝ) * Real.log (2 / 3) - (1 / 3 : ℝ) * Real.log (1 / 3) := by
  have hD := maxCoreDist_pathGraph_three
  let e : Fin ((maxCoreDist (pathGraph 3)) 1 0 0 0 0 + 1) ≃ Fin 2 := finCongr (by rw [hD])
  rw [cdpEntropy_def, ← Equiv.sum_comp e.symm, Fin.sum_univ_two]
  have h0 :
      (cdpLayerFinset (pathGraph 3)) 1 0 0 0 0 (e.symm 0) =
        (cdpLayerFinset (pathGraph 3)) 1 0 0 0 0 ⟨0, by rw [hD]; omega⟩ := rfl
  have h1 :
      (cdpLayerFinset (pathGraph 3)) 1 0 0 0 0 (e.symm 1) =
        (cdpLayerFinset (pathGraph 3)) 1 0 0 0 0 ⟨1, by rw [hD]; omega⟩ := rfl
  rw [h0, h1, cdpLayerFinset_pathGraph_three_zero, cdpLayerFinset_pathGraph_three_one]
  norm_num [Real.negMulLog, Fintype.card_fin]
  ring

/-- On `pathGraph 3` at `lam = 0` for `A`, `|CV_0| = 2`, the `0`-CDP has `2` blocks, and
`(pathGraph 3).cdpEntropy 1 0 0 0 0` is strictly positive and attains `cdpEntropyLowerBound 3 2`.
-/
theorem cdpEntropy_pathGraph_three_eq_lowerBound :
    ((coreVertices (pathGraph 3)) 1 0 0 0 0).ncard = 2 ∧
      ((cdpFinpartition (pathGraph 3)) 1 0 0 0 0).parts.card = 2 ∧
      0 < (cdpEntropy (pathGraph 3)) 1 0 0 0 0 ∧
      (cdpEntropy (pathGraph 3)) 1 0 0 0 0 = cdpEntropyLowerBound 3 2 := by
  have hncard : ((coreVertices (pathGraph 3)) 1 0 0 0 0).ncard = 2 := by
    rw [coreVertices_pathGraph_three]
    have hcoe : ({0, 2} : Set (Fin 3)) = (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by simp
    rw [hcoe, Set.ncard_coe_finset]
    decide
  have hlow : (cdpEntropy (pathGraph 3)) 1 0 0 0 0 = cdpEntropyLowerBound 3 2 := by
    rw [cdpEntropyLowerBound_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      Real.negMulLog, Real.negMulLog, cdpEntropy_pathGraph_three]
    norm_num
    ring
  have hpos : 0 < (cdpEntropy (pathGraph 3)) 1 0 0 0 0 := by
    rw [hlow, cdpEntropyLowerBound_def]
    exact Real.binEntropy_pos (by norm_num) (by norm_num)
  exact ⟨hncard, card_cdpFinpartition_parts_pathGraph_three, hpos, hlow⟩

/-- Concrete equitable-comparison witness on `pathGraph 3` at `lam = 0` and `μ = Real.sqrt 2`:
`I_0 = binEntropy (2 / 3) ≤ I_{√2} + W_{√2}(log 2) = log 2`. -/
theorem cdpEntropy_le_of_equitable_witness_pathGraph_three :
    ∃ k : Fin ((maxCoreDist (pathGraph 3)) 1 0 0 0 (Real.sqrt 2) + 1) → ℕ,
      (∀ i, 0 < k i) ∧
        (cdpEntropy (pathGraph 3)) 1 0 0 0 0 ≤
          (cdpEntropy (pathGraph 3)) 1 0 0 0 (Real.sqrt 2) +
            (cdpWeightedMean (pathGraph 3)) 1 0 0 0 (Real.sqrt 2) (fun i ↦ Real.log (k i)) := by
  obtain ⟨_, hμ, hm, _⟩ := eqCVThm_witness_pathGraph_three
  exact (cdpEntropy_le_of_equitable (pathGraph 3)) 1 0 0 0 0 (Real.sqrt 2)
    connected_pathGraph_three (by norm_num) isRoot_zero_univAdjMatrix_pathGraph_three
    mul_cdpCharMatrix_pathGraph_three hμ hm

end ConcreteWitness


end Papers.arxiv_2012_04020
