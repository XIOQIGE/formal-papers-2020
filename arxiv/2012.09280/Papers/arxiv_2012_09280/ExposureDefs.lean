module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Griffiths, Christoph Koch, Matheus
   Secco, "Deviation probabilities for arithmetic progressions and irregular discrete
   structures", arXiv:2012.09280, https://arxiv.org/abs/2012.09280, DOI:
   https://doi.org/10.1214/23-ejp1012. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.SetBernoulli
public import Papers.arxiv_2012_09280.HypergraphDefs

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Probability.Distributions.Uniform.Permutation
import TauCeti.Probability.UniformSampling

/-!
# Random Subset Models, Binomial Conditioning, and Sequential Exposure Process

Paper-specific random subset models ($B_m$ and $B_p$), sequential vertex-ordering exposure
process, exact conditional expectation identities, and non-vacuity witness on `Fin 4` for
Griffiths–Koch–Secco (`arXiv:2012.09280`):

1. **Random subset counts & deviations**: `uniformSubsetMeasure`, `inducedCount`, `partialCount`,
   `bernoulliDev`, `uniformMean`, `uniformDev`, exact falling-factorial formula `uniformMean_eq`,
   and Bernoulli-to-uniform conditioning `setBernoulli_univ_real_eq_sum_binomial_mul_uniform`.
2. **Uniform vertex ordering & exposure filtration**: `VertexOrdering`, `uniformOrderingMeasure`,
   `orderingPrefix`, `orderingFiltration`, `map_orderingPrefix_uniformOrderingMeasure`, and exact
   pointwise conditional expectation `condExp_orderingFiltration_step`.
3. **Sequential exposure process**: `stepIncrement`, `centeredIncrement`, `degreeProcess`,
   `approxRawTerm`, `approxErrorTerm`, `approxErrorTerm_eq_sub_condExp`, and `degreeQuadVar`.
4. **Witness**: `starFinFour_active_witness` on `Fin 4`.

## Main declarations

- `Papers.«arxiv-2012.09280».uniformSubsetMeasure`
- `Papers.«arxiv-2012.09280».WeightedUniformHypergraph.inducedCount`
- `Papers.«arxiv-2012.09280».WeightedUniformHypergraph.partialCount`
- `Papers.«arxiv-2012.09280».WeightedUniformHypergraph.bernoulliDev`
- `Papers.«arxiv-2012.09280».WeightedUniformHypergraph.uniformMean`
- `Papers.«arxiv-2012.09280».WeightedUniformHypergraph.uniformDev`
- `Papers.«arxiv-2012.09280».setBernoulli_univ_real_eq_sum_binomial_mul_uniformSubsetMeasure`
- `Papers.«arxiv-2012.09280».VertexOrdering`
- `Papers.«arxiv-2012.09280».uniformOrderingMeasure`
- `Papers.«arxiv-2012.09280».orderingPrefix`
- `Papers.«arxiv-2012.09280».orderingFiltration`
- `Papers.«arxiv-2012.09280».WeightedUniformHypergraph.stepIncrement`
- `Papers.«arxiv-2012.09280».WeightedUniformHypergraph.centeredIncrement`
- `Papers.«arxiv-2012.09280».WeightedUniformHypergraph.degreeProcess`
- `Papers.«arxiv-2012.09280».WeightedUniformHypergraph.approxRawTerm`
- `Papers.«arxiv-2012.09280».WeightedUniformHypergraph.approxErrorTerm`
- `Papers.«arxiv-2012.09280».WeightedUniformHypergraph.degreeQuadVar`
- `Papers.«arxiv-2012.09280».WeightedUniformHypergraph.starFinFour_active_witness`

## Source correspondence

`irreg.tex`:
- Sec. 1: `inducedCount`, `bernoulliDev`, `uniformSubsetMeasure`, `uniformMean`, `uniformDev`,
  `degreeProcess`.
- Sec. 2.1 (`\label{sec:Mart}`): `VertexOrdering`, `uniformOrderingMeasure`, `orderingPrefix`,
  `orderingFiltration`, `partialCount`, `stepIncrement`, `centeredIncrement`.
- Sec. 4 (`\label{sec:ellto1}`): `approxRawTerm`, `approxErrorTerm`,
  `approxErrorTerm_eq_sub_condExp`.
- Sec. 6 (`\label{sec:var}`): `degreeQuadVar`.
- Sec. 8 (`\label{sec:pworld}`, `\label{eq:mtop}`):
  `setBernoulli_univ_real_eq_sum_binomial_mul_uniformSubsetMeasure`.

## Formalization notes

- Sec. 6 (`irreg.tex`, line 1045) writes $\mathbb{E}[X^{\mathcal{H}}(B_i)^2 \mid B_{i-1}]$ inside a
  sum already multiplied by $(t^{k-1}(1-t)/(1-s))^2$, omitting subscript $1$ on
  $X_1^{\mathcal{H}}(B_i)$; Prop. 6.1 (line 1129) and Prop. 7.1 (line 1167) confirm
  $V^{\mathcal{H}}(m) = \sum_{i=1}^m (t^{k-1}(1-t)/(1-s))^2
  \mathbb{E}[X_1^{\mathcal{H}}(B_i)^2 \mid B_{i-1}]$, formalized as `degreeQuadVar`.
-/

public section

namespace Papers.arxiv_2012_09280

open MeasureTheory ProbabilityTheory TauCeti
open scoped ENNReal Finset NNReal

/-! ### 1. Random Subset Models: Uniform `B_m` and Bernoulli `B_p` -/

/-- Uniform probability measure on `m`-element subsets `{S : Set V | S.ncard = m}` of `V`. -/
noncomputable def uniformSubsetMeasure (V : Type*) (m : ℕ) : Measure (Set V) :=
  ProbabilityTheory.uniformOn {S : Set V | S.ncard = m}

theorem uniformSubsetMeasure_def (V : Type*) (m : ℕ) :
    uniformSubsetMeasure V m = ProbabilityTheory.uniformOn {S : Set V | S.ncard = m} := by
  dsimp only [uniformSubsetMeasure]

/-- `uniformSubsetMeasure V m` is a probability measure whenever `m ≤ Fintype.card V`. -/
theorem isProbabilityMeasure_uniformSubsetMeasure {V : Type*} [Fintype V] {m : ℕ}
    (hm : m ≤ Fintype.card V) : IsProbabilityMeasure (uniformSubsetMeasure V m) := by
  obtain ⟨B, -, hB⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (by simpa using hm)
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _)
    ⟨(B : Set V), by rw [Set.mem_ofPred_eq, Set.ncard_coe_finset, hB]⟩

private lemma natCard_setOf_ncard_eq {V : Type*} [Fintype V] (m : ℕ) :
    Nat.card {S : Set V // S ∈ {S : Set V | S.ncard = m}} = (Fintype.card V).choose m := by
  rw [Nat.card_eq_fintype_card, Set.fintypeCard_eq_ncard]
  simpa using Set.ncard_powerset_ncard (Set.finite_univ (α := V)) m

private lemma card_powersetCard_filter_superset {V : Type*} [DecidableEq V] {A B : Finset V}
    (hAB : A ⊆ B) {r : ℕ} (hAr : #A ≤ r) :
    #((B.powersetCard r).filter (A ⊆ ·)) = (#B - #A).choose (r - #A) := by
  have hbij : #((B.powersetCard r).filter (A ⊆ ·)) = #((B \ A).powersetCard (r - #A)) := by
    refine Finset.card_bij (fun R _ ↦ R \ A) (fun R hR ↦ ?_)
      (fun _ h₁ _ h₂ hEq ↦ ?_) (fun T hT ↦ ?_)
    · obtain ⟨hRB, hAR⟩ := Finset.mem_filter.mp hR
      obtain ⟨hRsub, hRc⟩ := Finset.mem_powersetCard.mp hRB
      exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hRsub le_rfl,
        by rw [Finset.card_sdiff_of_subset hAR, hRc]⟩
    · rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp h₁).2,
        ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp h₂).2, hEq]
    · obtain ⟨hTsub, hTc⟩ := Finset.mem_powersetCard.mp hT
      have hd : Disjoint A T := Disjoint.mono_right hTsub disjoint_sdiff_self_right
      exact ⟨A ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.union_subset hAB (hTsub.trans Finset.sdiff_subset),
          by rw [Finset.card_union_of_disjoint hd, hTc]; omega⟩, Finset.subset_union_left⟩,
        Finset.union_sdiff_cancel_left hd⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hAB]

namespace WeightedUniformHypergraph

section SubsetModelsFinite

variable {k : ℕ} {V : Type*} [Finite V] (H : WeightedUniformHypergraph k V)

/-- Induced edge-weight count $N^{\mathcal{H}}(S) = \sum_{e \subseteq S} w(e)$ of `H` in `S`. -/
noncomputable def inducedCount (S : Set V) : ℝ := let _ := Fintype.ofFinite V
  ∑ e : Finset V, ({T : Set V | (e : Set V) ⊆ T}).indicator (fun _ ↦ H.weight e) S

/-- Partial edge-fill count $N_\ell^{\mathcal{H}}(B) = \sum_e w(e) \binom{|e \cap B|}{\ell}$. -/
noncomputable def partialCount (ℓ : ℕ) (B : Finset V) : ℝ :=
  let _ := Fintype.ofFinite V; let _ := Classical.decEq V
  ∑ e : Finset V, H.weight e * ((#(e ∩ B)).choose ℓ : ℝ)

/-- Bernoulli deviation $D^{\mathcal{H}}(B_p) = N^{\mathcal{H}}(S) - p^k e(\mathcal{H})$. -/
noncomputable def bernoulliDev (p : ℝ) (S : Set V) : ℝ := H.inducedCount S - p ^ k * H.edgeWeightSum

theorem bernoulliDev_def (p : ℝ) (S : Set V) :
    H.bernoulliDev p S = H.inducedCount S - p ^ k * H.edgeWeightSum := by
  dsimp only [bernoulliDev]

/-- Expected induced edge weight $L^{\mathcal{H}}(m) = \mathbb{E}[N^{\mathcal{H}}(B_m)]$. -/
noncomputable def uniformMean (m : ℕ) : ℝ := ∫ S, H.inducedCount S ∂uniformSubsetMeasure V m

theorem uniformMean_def (m : ℕ) :
    H.uniformMean m = ∫ S, H.inducedCount S ∂uniformSubsetMeasure V m := by
  dsimp only [uniformMean]

/-- Uniform `m`-subset deviation $D^{\mathcal{H}}(B_m)$. -/
noncomputable def uniformDev (m : ℕ) (S : Set V) : ℝ := H.inducedCount S - H.uniformMean m

theorem uniformDev_def (m : ℕ) (S : Set V) :
    H.uniformDev m S = H.inducedCount S - H.uniformMean m := by
  dsimp only [uniformDev]

end SubsetModelsFinite

section SubsetModelsFintypeDefs

variable {k : ℕ} {V : Type*} [Fintype V] (H : WeightedUniformHypergraph k V)

theorem inducedCount_def (S : Set V) : H.inducedCount S =
    ∑ e : Finset V, ({T : Set V | (e : Set V) ⊆ T}).indicator (fun _ ↦ H.weight e) S := by
  dsimp only [inducedCount]; congr!

theorem partialCount_eq_sum_choose [DecidableEq V] (ℓ : ℕ) (B : Finset V) :
    H.partialCount ℓ B = ∑ e : Finset V, H.weight e * ((#(e ∩ B)).choose ℓ : ℝ) := by
  dsimp only [partialCount]; rw [Subsingleton.elim (Fintype.ofFinite V) ‹Fintype V›]
  exact Finset.sum_congr rfl fun e _ ↦ by congr!

/-- Equivalence of `partialCount` with the weighted sum over `#S = ℓ` and `S ⊆ e ∩ B`. -/
theorem partialCount_eq_sum_subsets [DecidableEq V] (ℓ : ℕ) (B : Finset V) :
    H.partialCount ℓ B = ∑ e : Finset V,
      ∑ S ∈ (Finset.univ : Finset V).powersetCard ℓ, if S ⊆ e ∩ B then H.weight e else 0 := by
  rw [partialCount_eq_sum_choose]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hfilt : ((Finset.univ : Finset V).powersetCard ℓ).filter (· ⊆ e ∩ B) =
      (e ∩ B).powersetCard ℓ := by ext S; simp [Finset.mem_powersetCard, and_comm]
  rw [← Finset.sum_filter, hfilt, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul,
    mul_comm]

end SubsetModelsFintypeDefs

section SubsetModelsLemmas

variable {k : ℕ} {V : Type*} [Finite V] (H : WeightedUniformHypergraph k V)

theorem partialCount_eq_sum_powersetCard_setDegree (ℓ : ℕ) (B : Finset V) :
    H.partialCount ℓ B = ∑ S ∈ B.powersetCard ℓ, H.setDegree S := by
  let _ := Fintype.ofFinite V; let _ := Classical.decEq V
  rw [partialCount_eq_sum_subsets, Finset.sum_comm]; simp_rw [H.setDegree_eq_sum_ite]
  rw [← Finset.sum_subset (Finset.powersetCard_mono (Finset.subset_univ B)) fun S hS hSB ↦
    Finset.sum_eq_zero fun e _ ↦ ite_eq_right fun hSeB ↦ hSB <| Finset.mem_powersetCard.mpr
      ⟨hSeB.trans Finset.inter_subset_right, (Finset.mem_powersetCard.mp hS).2⟩]
  exact Finset.sum_congr rfl fun S hS ↦ Finset.sum_congr rfl fun e _ ↦ by
    simp [Finset.subset_inter_iff, (Finset.mem_powersetCard.mp hS).1]

@[simp, grind =] theorem partialCount_self (B : Finset V) :
    H.partialCount k B = H.inducedCount (B : Set V) := by
  let _ := Fintype.ofFinite V; let _ := Classical.decEq V
  rw [partialCount_eq_sum_choose, inducedCount_def]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  rcases eq_or_lt_of_le (H.weight_nonneg e) with hw | hw
  · simp [← hw]
  · have hek := H.card_eq_of_weight_pos hw
    by_cases heB : e ⊆ B
    · rw [Finset.inter_eq_left.mpr heB, hek, Nat.choose_self]
      simp [Set.indicator, Finset.coe_subset.mpr heB]
    · have hlt : #(e ∩ B) < k := hek ▸ Finset.card_lt_card
        ⟨Finset.inter_subset_left, fun h ↦ heB (h.trans Finset.inter_subset_right)⟩
      have hnsub : ¬ ((e : Set V) ⊆ (B : Set V)) := by simpa [Finset.coe_subset] using heB
      rw [Nat.choose_eq_zero_of_lt hlt]; simp [Set.indicator, hnsub]

@[simp, grind =] theorem partialCount_one (B : Finset V) :
    H.partialCount 1 B = ∑ x ∈ B, H.degree x := by
  rw [partialCount_eq_sum_powersetCard_setDegree, Finset.powersetCard_one, Finset.sum_map]
  exact Finset.sum_congr rfl fun x _ ↦ (H.degree_def x).symm

@[simp, grind =] theorem degHypergraph_inducedCount_coe (B : Finset V) :
    H.degHypergraph.inducedCount (B : Set V) = ∑ x ∈ B, H.degree x := by
  rw [← H.degHypergraph.partialCount_self B, partialCount_one]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [degree_def, H.degHypergraph.setDegree_eq_weight_of_card_eq (Finset.card_singleton x),
      degHypergraph_weight_singleton]

@[simp, grind =] theorem degSqHypergraph_inducedCount_coe (B : Finset V) :
    H.degSqHypergraph.inducedCount (B : Set V) = ∑ x ∈ B, H.degree x ^ 2 := by
  rw [← H.degSqHypergraph.partialCount_self B, partialCount_one]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [degree_def, H.degSqHypergraph.setDegree_eq_weight_of_card_eq (Finset.card_singleton x),
      degSqHypergraph_weight_singleton]

/-- Exact expectation $\mathbb{E}[N^{\mathcal{H}}(B_p)] = p^k e(\mathcal{H})$ under `setBer`. -/
@[simp, grind =] theorem integral_inducedCount_setBernoulli (p : unitInterval) :
    ∫ S, H.inducedCount S ∂setBer((Set.univ : Set V), p) = (p : ℝ) ^ k * H.edgeWeightSum := by
  let _ := Fintype.ofFinite V; simp_rw [H.inducedCount_def]
  rw [integral_finsetSum Finset.univ fun e _ ↦
      (integrable_const _).indicator (ProbabilityTheory.measurableSet_subset_finset e),
    H.edgeWeightSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [integral_indicator_const _ (ProbabilityTheory.measurableSet_subset_finset e), smul_eq_mul,
    ProbabilityTheory.setBernoulli_real_subset_finset p (Set.subset_univ (e : Set V))]
  rcases eq_or_lt_of_le (H.weight_nonneg e) with hw | hw <;>
    [simp [← hw]; rw [H.card_eq_of_weight_pos hw]]

end SubsetModelsLemmas

section UniformMeanFintype

variable {k : ℕ} {V : Type*} [Fintype V] (H : WeightedUniformHypergraph k V)

/-- Exact falling-factorial formula
$L^{\mathcal{H}}(m) = \frac{(m)_k}{(|V|)_k} e(\mathcal{H})$. -/
theorem uniformMean_eq {m : ℕ} (hm : m ≤ Fintype.card V) : H.uniformMean m =
    (m.descFactorial k : ℝ) / ((Fintype.card V).descFactorial k : ℝ) * H.edgeWeightSum := by
  let _ := Classical.decEq V; let _ := isProbabilityMeasure_uniformSubsetMeasure hm
  rw [uniformMean_def]; simp_rw [H.inducedCount_def]
  rw [integral_finsetSum Finset.univ fun e _ ↦
      (integrable_const _).indicator (ProbabilityTheory.measurableSet_subset_finset e),
    H.edgeWeightSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [integral_indicator_const _ (ProbabilityTheory.measurableSet_subset_finset e), smul_eq_mul]
  rcases eq_or_lt_of_le (H.weight_nonneg e) with hw | hw
  · simp [← hw]
  · have hek := H.card_eq_of_weight_pos hw
    have hkN : k ≤ Fintype.card V := hek ▸ Finset.card_le_univ e
    congr 1
    classical
    rw [uniformSubsetMeasure_def, measureReal_def, TauCeti.Probability.uniformOn_toReal,
      natCard_setOf_ncard_eq, Nat.card_eq_fintype_card, Set.fintypeCard_eq_ncard,
      ← Set.ncard_preimage_of_injective_subset_range Finset.coe_injective (fun S _ ↦
        (Finset.mem_range_coe_iff).mpr (Set.toFinite S)),
      show ((↑) : Finset V → Set V) ⁻¹' ({S : Set V | S.ncard = m} ∩ {T | (e : Set V) ⊆ T}) =
        (((Finset.univ : Finset V).powersetCard m).filter (e ⊆ ·) : Set (Finset V)) by ext B; simp,
      Set.ncard_coe_finset]
    by_cases hkm : k ≤ m
    · rw [card_powersetCard_filter_superset (Finset.subset_univ e) (hek ▸ hkm), Finset.card_univ,
        hek, div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne')
          (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hkN).ne')]
      have hch := Nat.choose_mul (n := Fintype.card V) hkm
      norm_cast
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
      calc (Fintype.card V - k).choose (m - k) * (k.factorial * (Fintype.card V).choose k)
          = k.factorial * ((Fintype.card V).choose k * (Fintype.card V - k).choose (m - k)) := by
            ring
        _ = k.factorial * ((Fintype.card V).choose m * m.choose k) := by rw [hch]
        _ = k.factorial * m.choose k * (Fintype.card V).choose m := by ring
    · have hempty : ((Finset.univ : Finset V).powersetCard m).filter (e ⊆ ·) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro B hB heB; have := Finset.card_le_card heB
        rw [hek, (Finset.mem_powersetCard.mp hB).2] at this; omega
      rw [hempty, Finset.card_empty, Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hkm)]; simp

end UniformMeanFintype

end WeightedUniformHypergraph

/-- **Bernoulli-to-uniform conditioning decomposition** (`eq:mtop`). -/
theorem setBernoulli_univ_real_eq_sum_binomial_mul_uniformSubsetMeasure {V : Type*} [Fintype V]
    (p : unitInterval) (E : Set (Set V)) : (setBer((Set.univ : Set V), p)).real E =
      ∑ m ∈ Finset.range (Fintype.card V + 1),
        (ProbabilityTheory.binomial (Fintype.card V) p).real {m} *
          (uniformSubsetMeasure V m).real E := by
  classical
  let E₀ : Finset (Set V) := E.toFinite.toFinset
  conv_lhs => rw [show E = ⋃ S ∈ E₀, ({S} : Set (Set V)) by ext S; simp [E₀]]
  rw [measureReal_biUnion_finset (fun S _ T _ hne ↦ Set.disjoint_singleton.mpr hne)
    (fun _ _ ↦ measurableSet_singleton _), ← Finset.sum_fiberwise_of_maps_to
    (fun S _ ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr
      (by simpa using Set.ncard_le_ncard (Set.subset_univ S) Set.finite_univ))))]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hS_mass : ∀ S ∈ E₀.filter (fun S ↦ S.ncard = m), (setBer((Set.univ : Set V), p)).real {S} =
      (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (Fintype.card V - m) := fun S hS ↦ by
    rw [ProbabilityTheory.setBernoulli_real_singleton p (Set.subset_univ S) Set.finite_univ,
      Set.ncard_sdiff' (Set.subset_univ S) Set.finite_univ, Set.ncard_univ,
      Nat.card_eq_fintype_card, (Finset.mem_filter.mp hS).2]
  rw [Finset.sum_congr rfl hS_mass, Finset.sum_const, nsmul_eq_mul,
    ProbabilityTheory.binomial_real_singleton, uniformSubsetMeasure_def, measureReal_def,
    TauCeti.Probability.uniformOn_toReal, natCard_setOf_ncard_eq, Nat.card_eq_fintype_card,
    Set.fintypeCard_eq_ncard, show {S : Set V | S.ncard = m} ∩ E =
      ((E₀.filter (fun S ↦ S.ncard = m)) : Set (Set V)) by ext S; simp [E₀, and_comm],
    Set.ncard_coe_finset]
  have hcm : ((Fintype.card V).choose m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).ne'
  field_simp [hcm]

/-! ### 2. Uniform Vertex Ordering Model and Sequential Exposure Process -/

/-- A linear ordering `(b₁, …, b_{|V|})` of `V` as a bijection `Fin (Fintype.card V) ≃ V`. -/
@[ext] structure VertexOrdering (V : Type*) [Fintype V] where
  /-- Underlying equivalence `Fin (Fintype.card V) ≃ V`. -/
  toEquiv : Fin (Fintype.card V) ≃ V

section OrderingModel

variable {V : Type*} [Fintype V]

/-- Every finite vertex type admits at least one `VertexOrdering`. -/
@[expose] noncomputable instance instNonemptyVertexOrdering : Nonempty (VertexOrdering V) :=
  ⟨⟨(Fintype.equivFin V).symm⟩⟩

/-- Canonical `Fintype` instance on `VertexOrdering V`, of cardinality `(|V|)!`. -/
noncomputable instance instFintypeVertexOrdering : Fintype (VertexOrdering V) :=
  Fintype.ofEquiv (Equiv.Perm (Fin (Fintype.card V)))
    ⟨fun π ↦ ⟨π.trans (Fintype.equivFin V).symm⟩, fun ω ↦ ω.toEquiv.trans (Fintype.equivFin V),
      fun π ↦ by ext j; simp, fun ω ↦ by ext j; simp⟩

variable (V) in
@[simp, grind =] theorem card_vertexOrdering :
    Fintype.card (VertexOrdering V) = (Fintype.card V).factorial := by
  rw [← Fintype.card_congr ⟨fun π : Equiv.Perm (Fin (Fintype.card V)) ↦
      (⟨π.trans (Fintype.equivFin V).symm⟩ : VertexOrdering V),
    fun ω ↦ ω.toEquiv.trans (Fintype.equivFin V), fun π ↦ by ext j; simp, fun ω ↦ by ext j; simp⟩,
    Fintype.card_perm, Fintype.card_fin]

/-- Discrete measurable space (`⊤`) on `VertexOrdering V`. -/
instance instMeasurableSpaceVertexOrdering : MeasurableSpace (VertexOrdering V) := ⊤

/-- Discrete measurable-set structure on `VertexOrdering V`. -/
@[expose] instance instDiscreteMeasurableSpaceVertexOrdering :
    DiscreteMeasurableSpace (VertexOrdering V) := ⟨fun _ ↦ trivial⟩

/-- Singleton measurability on `VertexOrdering V`. -/
@[expose] instance instMeasurableSingletonClassVertexOrdering :
    MeasurableSingletonClass (VertexOrdering V) := inferInstance

variable (V) in
/-- Uniform probability measure on all vertex orderings `VertexOrdering V`. -/
noncomputable def uniformOrderingMeasure : Measure (VertexOrdering V) :=
  ProbabilityTheory.uniformOn Set.univ

variable (V) in
theorem uniformOrderingMeasure_def :
    uniformOrderingMeasure V = ProbabilityTheory.uniformOn Set.univ := by
  dsimp only [uniformOrderingMeasure]

/-- `uniformOrderingMeasure V` is unconditionally a probability measure. -/
instance instIsProbabilityMeasureUniformOrderingMeasure :
    IsProbabilityMeasure (uniformOrderingMeasure V) :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

@[simp, grind =] theorem uniformOrderingMeasure_singleton (ω : VertexOrdering V) :
    uniformOrderingMeasure V {ω} = ((Fintype.card V).factorial : ℝ≥0∞)⁻¹ := by
  let _ := Classical.decEq (VertexOrdering V)
  rw [uniformOrderingMeasure_def, ← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
  simp

theorem eq_of_ae_eq_uniformOrderingMeasure {α : Type*} {f g : VertexOrdering V → α}
    (h : f =ᵐ[uniformOrderingMeasure V] g) (ω : VertexOrdering V) : f ω = g ω := by
  by_contra hne
  have hle := measure_mono (μ := uniformOrderingMeasure V)
    (fun _ h' ↦ (Set.mem_singleton_iff.mp h') ▸ hne : ({ω} : Set _) ⊆ {ω' | f ω' ≠ g ω'})
  rw [ae_iff.mp h, nonpos_iff_eq_zero, uniformOrderingMeasure_singleton] at hle
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _) hle

/-- Prefix finset $B_i = \{b_1, \dots, b_{\min(i, |V|)}\}$ of the first `i` ordered vertices
of `ω`. -/
def orderingPrefix (ω : VertexOrdering V) (i : ℕ) : Finset V :=
  (Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ j.val < i)).map ω.toEquiv.toEmbedding

theorem orderingPrefix_def (ω : VertexOrdering V) (i : ℕ) : orderingPrefix ω i =
    (Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ j.val < i)).map
      ω.toEquiv.toEmbedding := by
  dsimp only [orderingPrefix]

@[simp, grind =] theorem mem_orderingPrefix_iff {ω : VertexOrdering V} {i : ℕ} {x : V} :
    x ∈ orderingPrefix ω i ↔ ∃ j : Fin (Fintype.card V), j.val < i ∧ ω.toEquiv j = x := by
  simp only [orderingPrefix_def, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.coe_toEmbedding]

/-- Exact cardinality $|B_i| = \min(i, |V|)$ of `orderingPrefix ω i`. -/
@[simp, grind =] theorem card_orderingPrefix (ω : VertexOrdering V) (i : ℕ) :
    #(orderingPrefix ω i) = min i (Fintype.card V) := by
  rw [orderingPrefix_def, Finset.card_map]
  refine (Finset.card_bij (fun j hj ↦ (⟨j.val, lt_min (Finset.mem_filter.mp hj).2 j.isLt⟩ :
      Fin (min i (Fintype.card V)))) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj_iff.mp h))
    (fun r _ ↦ ⟨⟨r.val, r.isLt.trans_le (min_le_right _ _)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt.trans_le (min_le_left _ _)⟩, rfl⟩)).trans ?_
  simp

theorem notMem_orderingPrefix_pred (ω : VertexOrdering V) {i : ℕ} (hi1 : 1 ≤ i)
    (hiN : i ≤ Fintype.card V) : ω.toEquiv ⟨i - 1, by omega⟩ ∉ orderingPrefix ω (i - 1) := by
  rw [mem_orderingPrefix_iff]; rintro ⟨j, hj, heq⟩
  have := congrArg Fin.val (ω.toEquiv.injective heq); simp at this; omega

theorem orderingPrefix_eq_cons (ω : VertexOrdering V) {i : ℕ} (hi1 : 1 ≤ i)
    (hiN : i ≤ Fintype.card V) : orderingPrefix ω i =
      (orderingPrefix ω (i - 1)).cons (ω.toEquiv ⟨i - 1, by omega⟩)
        (notMem_orderingPrefix_pred ω hi1 hiN) := by
  ext x; simp only [mem_orderingPrefix_iff, Finset.mem_cons]
  refine ⟨fun ⟨j, hj, hx⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hj) with hjeq | hjlt
    · exact Or.inl (hx ▸ congrArg ω.toEquiv (Fin.ext (by simpa using hjeq)))
    · exact Or.inr ⟨j, hjlt, hx⟩
  · rcases h with rfl | ⟨j, hj, hx⟩ <;>
      [exact ⟨⟨i - 1, by omega⟩, by simp; omega, rfl⟩; exact ⟨j, by omega, hx⟩]

/-- Pushing `uniformOrderingMeasure V` forward along `orderingPrefix · m` yields
`uniformSubsetMeasure V m`. -/
theorem map_orderingPrefix_uniformOrderingMeasure {m : ℕ} (hm : m ≤ Fintype.card V) :
    Measure.map (fun ω ↦ (orderingPrefix ω m : Set V)) (uniformOrderingMeasure V) =
      uniformSubsetMeasure V m := by
  classical
  let _ : MeasurableSpace (Equiv.Perm V) := ⊤
  let _ : DiscreteMeasurableSpace (Equiv.Perm V) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (Finset V) := ⊤
  let _ : DiscreteMeasurableSpace (Finset V) := ⟨fun _ ↦ trivial⟩
  let e₀ := Fintype.equivFin V
  let φ : Equiv.Perm V ≃ VertexOrdering V :=
    ⟨fun π ↦ ⟨e₀.symm.trans π⟩, fun ω ↦ e₀.trans ω.toEquiv,
      fun π ↦ by ext x; simp, fun ω ↦ by ext j; simp⟩
  let s₀ := (Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ j.val < m)).map e₀.symm.toEmbedding
  have hs₀_card : #s₀ = m := by
    have hc := card_orderingPrefix ⟨e₀.symm⟩ m; rw [orderingPrefix_def, Nat.min_eq_left hm] at hc
    exact hc
  have hcomp : (fun ω : VertexOrdering V ↦ (orderingPrefix ω m : Set V)) ∘ φ =
      (fun B : Finset V ↦ (B : Set V)) ∘ (fun π : Equiv.Perm V ↦ s₀.map π.toEmbedding) := by
    funext π; ext x
    simp only [Function.comp_apply, Finset.mem_coe, mem_orderingPrefix_iff, Finset.mem_map,
      Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding, φ, s₀]
    exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨e₀.symm j, ⟨j, hj, rfl⟩, hx⟩, fun ⟨_, ⟨j, hj, rfl⟩, hx⟩ ↦ ⟨j, hj, hx⟩⟩
  have hbij : Set.BijOn (fun B : Finset V ↦ (B : Set V)) (Set.powersetCard V m)
      {S : Set V | S.ncard = m} :=
    ⟨fun B hB ↦ (Set.ncard_coe_finset B).trans hB, Finset.coe_injective.injOn, fun S hS ↦
      ⟨S.toFinite.toFinset, by
        change #S.toFinite.toFinset = m
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; exact hS,
        Set.Finite.coe_toFinset S.toFinite⟩⟩
  rw [uniformOrderingMeasure_def, ← φ.map_uniformOn_univ,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete, hcomp,
    ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, s₀.map_uniformOn_perm,
    hs₀_card, hbij.map_uniformOn, uniformSubsetMeasure_def]

/-- Prefix tuple `(b₁, …, b_{\min(i, |V|)})` of the first `i` ordered vertices of `ω`. -/
def orderingTuplePrefix (i : ℕ) (ω : VertexOrdering V)
    (j : {j : Fin (Fintype.card V) // j.val < i}) : V := ω.toEquiv j.1

variable (V) in
/-- Prefix filtration on `VertexOrdering V` generated by the first `i` ordered vertices. -/
def orderingFiltration : MeasureTheory.Filtration ℕ (⊤ : MeasurableSpace (VertexOrdering V)) where
  seq i := MeasurableSpace.comap (orderingTuplePrefix (V := V) i) ⊤
  mono' i₁ i₂ hle := by
    dsimp only
    let proj : ({j : Fin (Fintype.card V) // j.val < i₂} → V) →
        ({j : Fin (Fintype.card V) // j.val < i₁} → V) := fun g j ↦ g ⟨j.1, j.2.trans_le hle⟩
    rw [show orderingTuplePrefix (V := V) i₁ = proj ∘ orderingTuplePrefix (V := V) i₂ from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top
  le' _ := le_top

variable (V) in
theorem orderingFiltration_def (i : ℕ) :
    orderingFiltration V i = MeasurableSpace.comap (orderingTuplePrefix (V := V) i) ⊤ := by
  dsimp only [orderingFiltration]

theorem measurableSet_orderingFiltration_iff {i : ℕ} {A : Set (VertexOrdering V)} :
    MeasurableSet[orderingFiltration V i] A ↔ ∀ ω₁ ω₂ : VertexOrdering V,
      (∀ j : Fin (Fintype.card V), j.val < i → ω₁.toEquiv j = ω₂.toEquiv j) →
        (ω₁ ∈ A ↔ ω₂ ∈ A) := by
  rw [orderingFiltration_def, MeasurableSpace.measurableSet_comap]
  refine ⟨fun ⟨B, _, hB⟩ ω₁ ω₂ hpre ↦ ?_, fun hpre ↦ ⟨orderingTuplePrefix i '' A, trivial, ?_⟩⟩
  · subst hB; simp [show orderingTuplePrefix i ω₁ = orderingTuplePrefix i ω₂ from
      funext fun j ↦ hpre j.1 j.2]
  · ext ω; simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun ⟨ω', hω', heq⟩ ↦ (hpre ω' ω fun j hj ↦ congrFun heq ⟨j, hj⟩).mp hω',
      fun hω ↦ ⟨ω, hω, rfl⟩⟩

theorem stronglyMeasurable_orderingFiltration_iff {i : ℕ} {f : VertexOrdering V → ℝ} :
    StronglyMeasurable[orderingFiltration V i] f ↔ ∀ ω₁ ω₂ : VertexOrdering V,
      (∀ j : Fin (Fintype.card V), j.val < i → ω₁.toEquiv j = ω₂.toEquiv j) → f ω₁ = f ω₂ := by
  refine ⟨fun hf ω₁ ω₂ hpre ↦ Set.mem_singleton_iff.mp
    ((measurableSet_orderingFiltration_iff.mp (hf.measurable (measurableSet_singleton _))
      ω₁ ω₂ hpre).mpr (Set.mem_singleton _)), fun hpre ↦ ?_⟩
  classical
  let g : ({j : Fin (Fintype.card V) // j.val < i} → V) → ℝ := fun p ↦
    if hp : ∃ ω : VertexOrdering V, orderingTuplePrefix i ω = p then f hp.choose else 0
  have hfg : f = g ∘ orderingTuplePrefix i := by
    ext ω; have hex : ∃ ω', orderingTuplePrefix i ω' = orderingTuplePrefix i ω := ⟨ω, rfl⟩
    simp only [Function.comp_apply, g, dite_eq_left hex]
    exact hpre ω hex.choose fun j hj ↦ (congrFun hex.choose_spec ⟨j, hj⟩).symm
  have hm : Measurable[orderingFiltration V i] (g ∘ orderingTuplePrefix i) :=
    fun s _ ↦ ⟨g ⁻¹' s, trivial, rfl⟩
  rw [hfg]; exact hm.stronglyMeasurable

/-- `[DecidableEq]`-free pointwise conditional expectation formula given `orderingFiltration`. -/
theorem condExp_orderingFiltration_step_sub {i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ Fintype.card V)
    (F : Finset V → V → ℝ) (ω : VertexOrdering V) :
    (uniformOrderingMeasure V)[fun ω' ↦
        F (orderingPrefix ω' (i - 1)) (ω'.toEquiv ⟨i - 1, by omega⟩) |
        orderingFiltration V (i - 1)] ω =
      (∑ x : V, F (orderingPrefix ω (i - 1)) x -
        ∑ x ∈ orderingPrefix ω (i - 1), F (orderingPrefix ω (i - 1)) x) /
        (Fintype.card V - (i - 1) : ℝ) := by
  set k := i - 1; have hkN : k < Fintype.card V := by omega
  let rhs : VertexOrdering V → ℝ := fun ω' ↦
    (∑ x : V, F (orderingPrefix ω' k) x - ∑ x ∈ orderingPrefix ω' k, F (orderingPrefix ω' k) x) /
      (Fintype.card V - k : ℝ)
  have hpre_eq : ∀ ω₁ ω₂ : VertexOrdering V,
      (∀ j : Fin (Fintype.card V), j.val < k → ω₁.toEquiv j = ω₂.toEquiv j) →
        orderingPrefix ω₁ k = orderingPrefix ω₂ k := fun ω₁ ω₂ h ↦ by
    ext x; simp only [mem_orderingPrefix_iff]
    exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨j, hj, (h j hj).symm.trans hx⟩,
      fun ⟨j, hj, hx⟩ ↦ ⟨j, hj, (h j hj).trans hx⟩⟩
  have hsm : StronglyMeasurable[orderingFiltration V k] rhs :=
    stronglyMeasurable_orderingFiltration_iff.mpr fun ω₁ ω₂ h ↦ by simp only [rhs, hpre_eq ω₁ ω₂ h]
  have hae : rhs =ᵐ[uniformOrderingMeasure V]
      (uniformOrderingMeasure V)[fun ω' ↦ F (orderingPrefix ω' k) (ω'.toEquiv ⟨k, hkN⟩) |
        orderingFiltration V k] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq ((orderingFiltration V).le k)
      Integrable.of_finite (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun A hA _ ↦ ?_)
      hsm.aestronglyMeasurable
    let T : Finset (Fin (Fintype.card V)) := Finset.univ.filter (fun r ↦ r.val < k)
    let S : Finset (Fin (Fintype.card V)) := Tᶜ
    have hS_card : #S = Fintype.card V - k := by
      rw [Finset.card_compl, Fintype.card_fin]; have hc := card_orderingPrefix ω k
      rw [orderingPrefix_def, Finset.card_map, Nat.min_eq_left hkN.le] at hc; exact congrArg _ hc
    have hrhs : ∀ ω' : VertexOrdering V,
        rhs ω' = (∑ r ∈ S, F (orderingPrefix ω' k) (ω'.toEquiv r)) / (Fintype.card V - k : ℝ) := by
      intro ω'; dsimp only [rhs]; congr 1
      have hlt : ∑ x ∈ orderingPrefix ω' k, F (orderingPrefix ω' k) x =
          ∑ r ∈ T, F (orderingPrefix ω' k) (ω'.toEquiv r) := by
        rw [orderingPrefix_def, Finset.sum_map]; rfl
      rw [(Equiv.sum_comp ω'.toEquiv (F (orderingPrefix ω' k))).symm, hlt,
        ← Finset.sum_compl_add_sum T]; ring
    simp_rw [hrhs, div_eq_inv_mul]
    rw [integral_const_mul, integral_finsetSum S (fun _ _ ↦ Integrable.of_finite.integrableOn)]
    have hswap : ∀ r ∈ S,
        ∫ ω' in A, F (orderingPrefix ω' k) (ω'.toEquiv r) ∂uniformOrderingMeasure V =
        ∫ ω' in A, F (orderingPrefix ω' k) (ω'.toEquiv ⟨k, hkN⟩) ∂uniformOrderingMeasure V := by
      intro r hr; have hkr : k ≤ r.val := by simpa [S, T] using hr
      let Φ : VertexOrdering V ≃ VertexOrdering V :=
        ⟨fun ω' ↦ ⟨(Equiv.swap ⟨k, hkN⟩ r).trans ω'.toEquiv⟩,
          fun ω' ↦ ⟨(Equiv.swap ⟨k, hkN⟩ r).trans ω'.toEquiv⟩,
          fun ω' ↦ by ext j; simp, fun ω' ↦ by ext j; simp⟩
      have hfix : ∀ ω' : VertexOrdering V, ∀ j : Fin (Fintype.card V), j.val < k →
          (Φ ω').toEquiv j = ω'.toEquiv j := fun ω' j hj ↦ by
        have hj1 : j ≠ ⟨k, hkN⟩ := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
        have hj2 : j ≠ r := fun h ↦ by have := congrArg Fin.val h; omega
        simp [Φ, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
      have hAm : MeasurableSet A := (orderingFiltration V).le k A hA
      rw [← integral_indicator hAm, ← integral_indicator hAm, uniformOrderingMeasure_def,
        TauCeti.Probability.integral_uniformOn_univ, TauCeti.Probability.integral_uniformOn_univ,
        ← Equiv.sum_comp Φ]
      congr 2; ext ω'
      have hmem := measurableSet_orderingFiltration_iff.mp hA (Φ ω') ω' (hfix ω')
      by_cases hω' : ω' ∈ A <;> [
        (rw [Set.indicator_of_mem (hmem.mpr hω'), Set.indicator_of_mem hω',
          hpre_eq (Φ ω') ω' (hfix ω')]; simp [Φ]);
        rw [Set.indicator_of_notMem (mt hmem.mp hω'), Set.indicator_of_notMem hω']]
    have hpos : (0 : ℝ) < (Fintype.card V : ℝ) - (k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hkN)
    rw [Finset.sum_congr rfl hswap, Finset.sum_const, hS_card, nsmul_eq_mul, Nat.cast_sub hkN.le,
      ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  have hpt := (eq_of_ae_eq_uniformOrderingMeasure hae ω).symm
  dsimp only [rhs] at hpt; rw [hpt]; simp only [k, Nat.cast_sub hi1, Nat.cast_one]

/-- **Exact pointwise conditional expectation formula** over `Finset.univ \ orderingPrefix`. -/
theorem condExp_orderingFiltration_step [DecidableEq V] {i : ℕ} (hi1 : 1 ≤ i)
    (hiN : i ≤ Fintype.card V) (F : Finset V → V → ℝ) (ω : VertexOrdering V) :
    (uniformOrderingMeasure V)[fun ω' ↦
        F (orderingPrefix ω' (i - 1)) (ω'.toEquiv ⟨i - 1, by omega⟩) |
        orderingFiltration V (i - 1)] ω =
      (∑ x ∈ Finset.univ \ orderingPrefix ω (i - 1), F (orderingPrefix ω (i - 1)) x) /
        (Fintype.card V - (i - 1) : ℝ) := by
  rw [condExp_orderingFiltration_step_sub hi1 hiN F ω,
    ← Finset.sum_sdiff (Finset.subset_univ (orderingPrefix ω (i - 1))), sub_eq_add_neg,
    add_assoc, add_neg_cancel, add_zero]

end OrderingModel

namespace WeightedUniformHypergraph

section SequentialProcess

variable {k : ℕ} {V : Type*} [Fintype V] (H : WeightedUniformHypergraph k V)

/-- One-step partial-count increment $A_\ell^{\mathcal{H}}(B_i)$. -/
noncomputable def stepIncrement (ℓ i : ℕ) (ω : VertexOrdering V) : ℝ :=
  H.partialCount ℓ (orderingPrefix ω i) - H.partialCount ℓ (orderingPrefix ω (i - 1))

theorem stepIncrement_def (ℓ i : ℕ) (ω : VertexOrdering V) : H.stepIncrement ℓ i ω =
    H.partialCount ℓ (orderingPrefix ω i) - H.partialCount ℓ (orderingPrefix ω (i - 1)) := by
  dsimp only [stepIncrement]

/-- At `ℓ = 1` and `1 ≤ i ≤ |V|`, $A_1^{\mathcal{H}}(B_i) = d_{\mathcal{H}}(b_i)$. -/
theorem stepIncrement_one_eq_degree {i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ Fintype.card V)
    (ω : VertexOrdering V) : H.stepIncrement 1 i ω = H.degree (ω.toEquiv ⟨i - 1, by omega⟩) := by
  rw [stepIncrement_def, partialCount_one, partialCount_one, orderingPrefix_eq_cons ω hi1 hiN,
    Finset.sum_cons, add_sub_cancel_right]

/-- Centered martingale increment $X_\ell^{\mathcal{H}}(B_i)$. -/
noncomputable def centeredIncrement (ℓ i : ℕ) (ω : VertexOrdering V) : ℝ :=
  H.stepIncrement ℓ i ω -
    (uniformOrderingMeasure V)[H.stepIncrement ℓ i | orderingFiltration V (i - 1)] ω

theorem centeredIncrement_def (ℓ i : ℕ) (ω : VertexOrdering V) : H.centeredIncrement ℓ i ω =
    H.stepIncrement ℓ i ω -
      (uniformOrderingMeasure V)[H.stepIncrement ℓ i | orderingFiltration V (i - 1)] ω := by
  dsimp only [centeredIncrement]

@[simp, grind =] theorem condExp_centeredIncrement (ℓ i : ℕ) (ω : VertexOrdering V) :
    (uniformOrderingMeasure V)[H.centeredIncrement ℓ i | orderingFiltration V (i - 1)] ω = 0 := by
  let g := (uniformOrderingMeasure V)[H.stepIncrement ℓ i | orderingFiltration V (i - 1)]
  have hsub := condExp_sub (μ := uniformOrderingMeasure V) (m := orderingFiltration V (i - 1))
    (Integrable.of_finite (f := H.stepIncrement ℓ i)) (Integrable.of_finite (f := g))
  have hidem := condExp_condExp_of_le (μ := uniformOrderingMeasure V)
    (f := H.stepIncrement ℓ i) le_rfl ((orderingFiltration V).le (i - 1))
  rw [show H.centeredIncrement ℓ i = H.stepIncrement ℓ i - g from rfl,
    eq_of_ae_eq_uniformOrderingMeasure hsub ω, Pi.sub_apply,
    eq_of_ae_eq_uniformOrderingMeasure hidem ω, sub_self]

/-- Degree martingale process $\Lambda^{\mathcal{H}}(B_m)$. -/
noncomputable def degreeProcess (m : ℕ) (ω : VertexOrdering V) : ℝ :=
  ∑ i ∈ Finset.Icc 1 m, ((m : ℝ) / Fintype.card V) ^ (k - 1) * (1 - (m : ℝ) / Fintype.card V) /
    (1 - (i : ℝ) / Fintype.card V) * H.centeredIncrement 1 i ω

theorem degreeProcess_def (m : ℕ) (ω : VertexOrdering V) : H.degreeProcess m ω =
    ∑ i ∈ Finset.Icc 1 m, ((m : ℝ) / Fintype.card V) ^ (k - 1) * (1 - (m : ℝ) / Fintype.card V) /
      (1 - (i : ℝ) / Fintype.card V) * H.centeredIncrement 1 i ω := by
  dsimp only [degreeProcess]

/-- Uncentered link-approximation term $T_\ell(B_i)$ from Section 4. -/
noncomputable def approxRawTerm (ℓ i : ℕ) (ω : VertexOrdering V) : ℝ :=
  H.stepIncrement ℓ i ω - ((k - 1).choose (ℓ - 1) : ℝ) *
    (((i - 1).descFactorial (ℓ - 1) : ℝ) / ((Fintype.card V - 1).descFactorial (ℓ - 1) : ℝ)) *
    H.stepIncrement 1 i ω

theorem approxRawTerm_def (ℓ i : ℕ) (ω : VertexOrdering V) : H.approxRawTerm ℓ i ω =
    H.stepIncrement ℓ i ω - ((k - 1).choose (ℓ - 1) : ℝ) *
      (((i - 1).descFactorial (ℓ - 1) : ℝ) / ((Fintype.card V - 1).descFactorial (ℓ - 1) : ℝ)) *
      H.stepIncrement 1 i ω := by
  dsimp only [approxRawTerm]

/-- Centered increment-approximation error $Y_\ell(B_i)$ from Section 4. -/
noncomputable def approxErrorTerm (ℓ i : ℕ) (ω : VertexOrdering V) : ℝ :=
  H.centeredIncrement ℓ i ω - ((k - 1).choose (ℓ - 1) : ℝ) *
    (((i - 1).descFactorial (ℓ - 1) : ℝ) / ((Fintype.card V - 1).descFactorial (ℓ - 1) : ℝ)) *
    H.centeredIncrement 1 i ω

theorem approxErrorTerm_def (ℓ i : ℕ) (ω : VertexOrdering V) : H.approxErrorTerm ℓ i ω =
    H.centeredIncrement ℓ i ω - ((k - 1).choose (ℓ - 1) : ℝ) *
      (((i - 1).descFactorial (ℓ - 1) : ℝ) / ((Fintype.card V - 1).descFactorial (ℓ - 1) : ℝ)) *
      H.centeredIncrement 1 i ω := by
  dsimp only [approxErrorTerm]

/-- Pointwise centering identity
$Y_\ell(B_i) = T_\ell(B_i) - \mathbb{E}[T_\ell(B_i) \mid \mathcal{F}_{i-1}]$. -/
theorem approxErrorTerm_eq_sub_condExp (ℓ i : ℕ) (ω : VertexOrdering V) :
    H.approxErrorTerm ℓ i ω = H.approxRawTerm ℓ i ω -
      (uniformOrderingMeasure V)[H.approxRawTerm ℓ i | orderingFiltration V (i - 1)] ω := by
  set c : ℝ := ((k - 1).choose (ℓ - 1) : ℝ) *
    (((i - 1).descFactorial (ℓ - 1) : ℝ) / ((Fintype.card V - 1).descFactorial (ℓ - 1) : ℝ))
  have hsub := condExp_sub (μ := uniformOrderingMeasure V) (m := orderingFiltration V (i - 1))
    (Integrable.of_finite (f := H.stepIncrement ℓ i))
    (Integrable.of_finite (f := c • H.stepIncrement 1 i))
  have hsmul := condExp_smul (μ := uniformOrderingMeasure V) c (H.stepIncrement 1 i)
    (orderingFiltration V (i - 1))
  rw [approxErrorTerm_def, centeredIncrement_def, centeredIncrement_def, approxRawTerm_def,
    show H.approxRawTerm ℓ i = H.stepIncrement ℓ i - c • H.stepIncrement 1 i from rfl,
    eq_of_ae_eq_uniformOrderingMeasure hsub ω, Pi.sub_apply,
    eq_of_ae_eq_uniformOrderingMeasure hsmul ω, Pi.smul_apply, smul_eq_mul]; ring

/-- Predictable quadratic variation $V^{\mathcal{H}}(m)$ of `H.degreeProcess m`. -/
noncomputable def degreeQuadVar (m : ℕ) (ω : VertexOrdering V) : ℝ :=
  ∑ i ∈ Finset.Icc 1 m, (((m : ℝ) / Fintype.card V) ^ (k - 1) * (1 - (m : ℝ) / Fintype.card V) /
    (1 - (i : ℝ) / Fintype.card V)) ^ 2 *
      (uniformOrderingMeasure V)[fun ω' ↦ H.centeredIncrement 1 i ω' ^ 2 |
        orderingFiltration V (i - 1)] ω

theorem degreeQuadVar_def (m : ℕ) (ω : VertexOrdering V) : H.degreeQuadVar m ω =
    ∑ i ∈ Finset.Icc 1 m, (((m : ℝ) / Fintype.card V) ^ (k - 1) * (1 - (m : ℝ) / Fintype.card V) /
      (1 - (i : ℝ) / Fintype.card V)) ^ 2 *
        (uniformOrderingMeasure V)[fun ω' ↦ H.centeredIncrement 1 i ω' ^ 2 |
          orderingFiltration V (i - 1)] ω := by
  dsimp only [degreeQuadVar]

end SequentialProcess

/-! ### 3. `[Nontrivial]` Non-Vacuity Witness on `Fin 4` -/

section Witnesses

/-- Irregular $2$-uniform $3$-star hypergraph $\{\{0, 1\}, \{0, 2\}, \{0, 3\}\}$ on `Fin 4`. -/
noncomputable def starFinFour : WeightedUniformHypergraph 2 (Fin 4) :=
  ofUniform (⟨{{0, 1}, {0, 2}, {0, 3}}, by decide⟩ : UniformHypergraph 2 (Fin 4))

/-- On `[Nontrivial]` `Fin 4`, `starFinFour` actively witnesses the variance lower-bound hypotheses
(`r = 2`, `k = 2`, `C = 64`) and satisfies `uniformMean 2 = 1 / 2`. -/
theorem starFinFour_active_witness :
    starFinFour.maxSetDegree 2 ≤ 64 ∧
      (Fintype.card (Fin 4) : ℝ) ^ (2 * 2 - 2) / 64 ≤ starFinFour.degreeVariance ∧
      starFinFour.uniformMean 2 = 1 / 2 := by
  have hd : ∀ x : Fin 4, starFinFour.degree x = if x = 0 then 3 else 1 := fun x ↦ by
    rw [starFinFour, degree_def, ofUniform_setDegree]
    fin_cases x <;> exact_mod_cast (by decide : #(_ : Finset _) = _)
  refine ⟨(starFinFour.maxSetDegree_le_iff (by norm_num)).mpr fun R hR ↦ ?_, ?_, ?_⟩
  · rw [starFinFour.setDegree_eq_weight_of_card_eq hR]
    simp only [starFinFour, ofUniform_weight_eq_ite]; split_ifs <;> norm_num
  · have havg : starFinFour.avgDegree = 3 / 2 := by
      rw [avgDegree_def, Fin.sum_univ_four, hd 0, hd 1, hd 2, hd 3, Fintype.card_fin]; norm_num
    rw [degreeVariance_def, Fin.sum_univ_four, hd 0, hd 1, hd 2, hd 3, havg, Fintype.card_fin]
    norm_num
  · rw [starFinFour.uniformMean_eq (by simp : 2 ≤ Fintype.card (Fin 4)), Fintype.card_fin]
    have he : starFinFour.edgeWeightSum = 3 := by
      rw [starFinFour, ofUniform_edgeWeightSum]
      exact_mod_cast (by decide : #({{0, 1}, {0, 2}, {0, 3}} : Finset (Finset (Fin 4))) = 3)
    rw [he]; norm_num [Nat.descFactorial]

end Witnesses

end WeightedUniformHypergraph

end Papers.arxiv_2012_09280
