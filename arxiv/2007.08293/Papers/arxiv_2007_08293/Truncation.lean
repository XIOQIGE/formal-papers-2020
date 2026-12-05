module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Friedrich, Andreas Göbel, Martin S.
   Krejca, Marcus Pappik, "Polymer Dynamics via Cliques: New Conditions for Approximations",
   arXiv:2007.08293, https://arxiv.org/abs/2007.08293, DOI:
   https://doi.org/10.1016/j.tcs.2022.11.035. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2007_08293.Defs

import all Papers.arxiv_2007_08293.Defs
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Clique Truncation and Preservation Bounds

Monotonicity and finite-union submultiplicativity of restricted partition functions, total-variation
distance between Gibbs distributions and restricted Gibbs distributions, the clique truncation
lemma (`lemma:clique_truncation`), the clique truncation condition tail bound (`lemma:ctc`), the
model truncation corollary (`lemma:model_truncation`), and preservation of clique covers, weight
ratios, `SatisfiesPMC`, `SatisfiesSPMC`, `SatisfiesFPC`, and self-reducibility prefixes under
`truncModel`.

## Main declarations

- `Papers.arxiv_2007_08293.restrictedPartitionFunction_mono`,
  `Papers.arxiv_2007_08293.restrictedPartitionFunction_union_le`,
  `Papers.arxiv_2007_08293.restrictedPartitionFunction_iUnion_le`
- `Papers.arxiv_2007_08293.probTvDist_gibbsMeasure_restrictedGibbsMeasure`
- `Papers.arxiv_2007_08293.clique_truncation`, `Papers.arxiv_2007_08293.ctc_implies_tail_le`,
  `Papers.arxiv_2007_08293.model_truncation`
- `Papers.arxiv_2007_08293.truncCliqueCover`,
  `Papers.arxiv_2007_08293.truncRestrictedFamilyEquiv`,
  `Papers.arxiv_2007_08293.truncPolymerFamilyEquiv`,
  `Papers.arxiv_2007_08293.truncToPolymerFamily`
- `Papers.arxiv_2007_08293.restrictedPartitionFunction_truncCliqueCover_le`,
  `Papers.arxiv_2007_08293.zMax_truncModel_le`,
  `Papers.arxiv_2007_08293.zWeight_le_truncModel`,
  `Papers.arxiv_2007_08293.truncModel_satisfiesPMC`,
  `Papers.arxiv_2007_08293.truncModel_satisfiesSPMC`,
  `Papers.arxiv_2007_08293.partitionFunction_truncModel_eq`,
  `Papers.arxiv_2007_08293.gibbsMeasure_truncModel_map`

## Source correspondence

- `content/clique_truncation.tex`: `lemma:clique_truncation`,
  `lemma:ctc`, `lemma:model_truncation`, and truncation setup (`def:size`, `def:truncation`).
- `content/appendix.tex` (Appendix D): proofs of
  `lemma:clique_truncation`, `lemma:ctc`, and preservation properties used in `thm:sampling_trunc`.

## Formalization Notes

None for the results in this module. Notice that `lemma:clique_truncation`, `lemma:ctc`, and
`lemma:model_truncation` hold for all `ε > 0` (the paper states `ε ∈ (0, 1)`, whose upper bound
`ε < 1` is unused in the proofs).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2007_08293

section RestrictedAlgebra

variable {C : Type*}

/-- Monotonicity of `restrictedPartitionFunction` under subset inclusion `B₁ ⊆ B₂`. -/
theorem restrictedPartitionFunction_mono (P : PolymerModel C) {B₁ B₂ : Set C} (hB : B₁ ⊆ B₂) :
    restrictedPartitionFunction P B₁ ≤ restrictedPartitionFunction P B₂ := by
  let ι : RestrictedFamily P B₁ → RestrictedFamily P B₂ :=
    fun Γ ↦ ⟨Γ.val, Γ.isFamily, Γ.subset.trans hB⟩
  have hι : Function.Injective ι := by
    intro Γ₁ Γ₂ h
    have hval : (ι Γ₁).val = (ι Γ₂).val := congrArg (RestrictedFamily.val (B := B₂)) h
    exact RestrictedFamily.ext hval
  have heq :
      (fun Γ : RestrictedFamily P B₁ ↦ familyWeight P Γ.toPolymerFamily) =
        (fun Γ : RestrictedFamily P B₂ ↦ familyWeight P Γ.toPolymerFamily) ∘ ι := by
    ext Γ
    simp [familyWeight_def, ι]
  rw [restrictedPartitionFunction_def, restrictedPartitionFunction_def, heq]
  exact tsum_comp_le_tsum_of_inj (summable_restrictedFamilyWeight P B₂)
    (fun Γ ↦ familyWeight_nonneg P Γ.toPolymerFamily) hι

/-- Every restricted partition function is bounded above by the full partition function. -/
theorem restrictedPartitionFunction_le_partitionFunction (P : PolymerModel C) (B : Set C) :
    restrictedPartitionFunction P B ≤ partitionFunction P := by
  calc
    restrictedPartitionFunction P B ≤ restrictedPartitionFunction P Set.univ :=
      restrictedPartitionFunction_mono P (Set.subset_univ B)
    _ = partitionFunction P := restrictedPartitionFunction_univ P

/-- Two-set submultiplicativity of `restrictedPartitionFunction`: valid for arbitrary (possibly
infinite countable) polymer spaces `C` and not necessarily disjoint subsets `S₁, S₂`. -/
theorem restrictedPartitionFunction_union_le (P : PolymerModel C) (S₁ S₂ : Set C) :
    restrictedPartitionFunction P (S₁ ∪ S₂) ≤
      restrictedPartitionFunction P S₁ * restrictedPartitionFunction P S₂ := by
  classical
  let φ : RestrictedFamily P (S₁ ∪ S₂) → RestrictedFamily P S₁ × RestrictedFamily P S₂ :=
    fun Γ ↦
      (⟨Γ.val.filter (· ∈ S₁),
          fun a ha b hb hne ↦
            Γ.isFamily a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne,
          fun x hx ↦ by
            simp only [Finset.mem_coe, Finset.mem_filter] at hx
            exact hx.2⟩,
       ⟨Γ.val.filter (· ∉ S₁),
          fun a ha b hb hne ↦
            Γ.isFamily a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne,
          fun x hx ↦ by
            simp only [Finset.mem_coe, Finset.mem_filter] at hx
            exact (Γ.subset hx.1).resolve_left hx.2⟩)
  have hφ_inj : Function.Injective φ := by
    intro Γ₁ Γ₂ h
    have h1 : Γ₁.val.filter (· ∈ S₁) = Γ₂.val.filter (· ∈ S₁) :=
      congrArg (fun p : RestrictedFamily P S₁ × RestrictedFamily P S₂ ↦ p.1.val) h
    have h2 : Γ₁.val.filter (· ∉ S₁) = Γ₂.val.filter (· ∉ S₁) :=
      congrArg (fun p : RestrictedFamily P S₁ × RestrictedFamily P S₂ ↦ p.2.val) h
    ext1
    calc
      Γ₁.val = Γ₁.val.filter (· ∈ S₁) ∪ Γ₁.val.filter (· ∉ S₁) :=
        (Finset.filter_union_filter_not_eq (· ∈ S₁) Γ₁.val).symm
      _ = Γ₂.val.filter (· ∈ S₁) ∪ Γ₂.val.filter (· ∉ S₁) := by rw [h1, h2]
      _ = Γ₂.val := Finset.filter_union_filter_not_eq (· ∈ S₁) Γ₂.val
  let f₁ : RestrictedFamily P S₁ → ℝ := fun Γ ↦ familyWeight P Γ.toPolymerFamily
  let f₂ : RestrictedFamily P S₂ → ℝ := fun Γ ↦ familyWeight P Γ.toPolymerFamily
  let g : RestrictedFamily P S₁ × RestrictedFamily P S₂ → ℝ := fun p ↦ f₁ p.1 * f₂ p.2
  have hs₁ : Summable f₁ := summable_restrictedFamilyWeight P S₁
  have hs₂ : Summable f₂ := summable_restrictedFamilyWeight P S₂
  have hsg : Summable g :=
    hs₁.mul_of_nonneg hs₂ (fun Γ ↦ familyWeight_nonneg P Γ.toPolymerFamily)
      (fun Γ ↦ familyWeight_nonneg P Γ.toPolymerFamily)
  have hg_nonneg : ∀ p, 0 ≤ g p := fun p ↦
    mul_nonneg (familyWeight_nonneg P p.1.toPolymerFamily)
      (familyWeight_nonneg P p.2.toPolymerFamily)
  have hwt :
      (fun Γ : RestrictedFamily P (S₁ ∪ S₂) ↦ familyWeight P Γ.toPolymerFamily) = g ∘ φ := by
    ext Γ
    simp only [Function.comp_apply, g, f₁, f₂, familyWeight_def,
      RestrictedFamily.toPolymerFamily_val, φ]
    exact (Finset.prod_filter_mul_prod_filter_not Γ.val (· ∈ S₁) P.weight).symm
  have hprod : (∑' Γ, f₁ Γ) * (∑' Γ, f₂ Γ) = ∑' p, g p := hs₁.tsum_mul_tsum hs₂ hsg
  rw [restrictedPartitionFunction_def, restrictedPartitionFunction_def,
    restrictedPartitionFunction_def, hwt]
  change (∑' Γ, g (φ Γ)) ≤ (∑' Γ, f₁ Γ) * (∑' Γ, f₂ Γ)
  rw [hprod]
  exact tsum_comp_le_tsum_of_inj hsg hg_nonneg hφ_inj

/-- Finite-indexed union submultiplicativity of `restrictedPartitionFunction` over a `Finset`. -/
theorem restrictedPartitionFunction_biUnion_le {ι : Type*} (P : PolymerModel C) (I : Finset ι)
    (S : ι → Set C) :
    restrictedPartitionFunction P (⋃ i ∈ I, S i) ≤
      ∏ i ∈ I, restrictedPartitionFunction P (S i) := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert a I ha ih =>
    rw [Finset.set_biUnion_insert, Finset.prod_insert ha]
    refine (restrictedPartitionFunction_union_le P (S a) (⋃ i ∈ I, S i)).trans ?_
    exact mul_le_mul_of_nonneg_left ih (restrictedPartitionFunction_pos P (S a)).le

/-- Finite-union submultiplicativity of `restrictedPartitionFunction` over a `Fintype`. -/
theorem restrictedPartitionFunction_iUnion_le {ι : Type*} [Fintype ι] (P : PolymerModel C)
    (S : ι → Set C) :
    restrictedPartitionFunction P (⋃ i, S i) ≤ ∏ i, restrictedPartitionFunction P (S i) := by
  simpa using restrictedPartitionFunction_biUnion_le P (Finset.univ : Finset ι) S

/-- Any subset of a polymer clique is a polymer clique. -/
theorem isPolymerClique_mono {P : PolymerModel C} {A B : Set C} (hAB : A ⊆ B)
    (hB : IsPolymerClique P B) : IsPolymerClique P A := by
  rw [isPolymerClique_iff] at hB ⊢
  exact fun γ hγ γ' hγ' ↦ hB γ (hAB hγ) γ' (hAB hγ')

/-- The truncated set `truncSet s B k` is a subset of `B`. -/
theorem truncSet_subset (s : SizeFunction C) (B : Set C) (k : ℝ) :
    truncSet s B k ⊆ B :=
  fun _ hγ ↦ (mem_truncSet_iff.mp hγ).1

/-- The truncation tail `truncTailSet s B k` is a subset of `B`. -/
theorem truncTailSet_subset (s : SizeFunction C) (B : Set C) (k : ℝ) :
    truncTailSet s B k ⊆ B :=
  fun _ hγ ↦ (mem_truncTailSet_iff.mp hγ).1

/-- `truncSet s B k` and `truncTailSet s B k` partition `B`. -/
theorem truncSet_union_truncTailSet (s : SizeFunction C) (B : Set C) (k : ℝ) :
    truncSet s B k ∪ truncTailSet s B k = B := by
  ext γ
  simp only [Set.mem_union, mem_truncSet_iff, mem_truncTailSet_iff]
  exact ⟨fun h ↦ h.elim And.left And.left,
    fun hB ↦ (le_or_gt (s γ) k).elim (fun h ↦ Or.inl ⟨hB, h⟩) (fun h ↦ Or.inr ⟨hB, h⟩)⟩

/-- `truncSet` commutes with arbitrary unions. -/
theorem truncSet_iUnion {ι : Type*} (s : SizeFunction C) (S : ι → Set C) (k : ℝ) :
    truncSet s (⋃ i, S i) k = ⋃ i, truncSet s (S i) k := by
  ext γ
  simp

/-- `truncTailSet` commutes with arbitrary unions. -/
theorem truncTailSet_iUnion {ι : Type*} (s : SizeFunction C) (S : ι → Set C) (k : ℝ) :
    truncTailSet s (⋃ i, S i) k = ⋃ i, truncTailSet s (S i) k := by
  ext γ
  simp

/-- Partition function split across truncation threshold `k`:
`Z ≤ Z_{\mid C^{≤ k}} * Z_{\mid C^{> k}}`. -/
theorem partitionFunction_le_trunc_mul_tail (P : PolymerModel C) (s : SizeFunction C) (k : ℝ) :
    partitionFunction P ≤
      restrictedPartitionFunction P (truncSet s Set.univ k) *
        restrictedPartitionFunction P (truncTailSet s Set.univ k) := by
  calc
    partitionFunction P = restrictedPartitionFunction P Set.univ :=
      (restrictedPartitionFunction_univ P).symm
    _ = restrictedPartitionFunction P (truncSet s Set.univ k ∪ truncTailSet s Set.univ k) := by
      rw [truncSet_union_truncTailSet]
    _ ≤ restrictedPartitionFunction P (truncSet s Set.univ k) *
          restrictedPartitionFunction P (truncTailSet s Set.univ k) :=
      restrictedPartitionFunction_union_le P _ _

end RestrictedAlgebra

section TotalVariation

variable {C : Type*}

private lemma ennreal_tsum_eq_tsum_comp_of_injective {α β : Type*} {ι : α → β}
    (hι : Function.Injective ι) {f : β → ℝ≥0∞} (hf : ∀ b, b ∉ Set.range ι → f b = 0) :
    (∑' b : β, f b) = ∑' a : α, f (ι a) := by
  classical
  have heq : ∀ b : β, f b = ∑' a : α, if ι a = b then f (ι a) else 0 := by
    intro b
    by_cases hb : b ∈ Set.range ι
    · rcases hb with ⟨a₀, rfl⟩
      rw [tsum_eq_single a₀]
      · exact (ite_eq_left_iff.mpr fun h ↦ absurd rfl h).symm
      · intro a ha
        exact ite_eq_right_iff.mpr fun h ↦ absurd (hι h) ha
    · rw [hf b hb]
      symm
      exact tsum_eq_zero_iff.mpr fun a ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨a, h⟩ hb
  calc
    ∑' b : β, f b = ∑' b : β, ∑' a : α, (if ι a = b then f (ι a) else 0) :=
      tsum_congr heq
    _ = ∑' a : α, ∑' b : β, (if ι a = b then f (ι a) else 0) :=
      tsum_comm (f := fun b a ↦ if ι a = b then f (ι a) else 0)
    _ = ∑' a : α, f (ι a) := by
      refine tsum_congr fun a ↦ ?_
      rw [tsum_eq_single (ι a)]
      · exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      · intro b hb
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hb

private lemma gibbsMeasure_inter_range_eq (P : PolymerModel C) (B : Set C)
    (A : Set (PolymerFamily P)) :
    gibbsMeasure P (A ∩ Set.range (RestrictedFamily.toPolymerFamily (P := P) (B := B))) =
      ENNReal.ofReal (restrictedPartitionFunction P B / partitionFunction P) *
        ((restrictedGibbsMeasure P B).map RestrictedFamily.toPolymerFamily) A := by
  let ι : RestrictedFamily P B → PolymerFamily P := RestrictedFamily.toPolymerFamily
  have hι_inj : Function.Injective ι := RestrictedFamily.toPolymerFamily_injective P B
  have hι_meas : Measurable ι := measurable_of_countable ι
  have hZ : 0 < partitionFunction P := partitionFunction_pos P
  have hZ_B : 0 < restrictedPartitionFunction P B := restrictedPartitionFunction_pos P B
  have hratio_nonneg : 0 ≤ restrictedPartitionFunction P B / partitionFunction P :=
    div_nonneg hZ_B.le hZ.le
  rw [Measure.map_apply hι_meas (MeasurableSet.of_discrete),
    gibbsMeasure_def, restrictedGibbsMeasure_def,
    PMF.toMeasure_apply _ (MeasurableSet.of_discrete),
    PMF.toMeasure_apply _ (MeasurableSet.of_discrete)]
  have hvanish :
      ∀ Γ : PolymerFamily P, Γ ∉ Set.range ι →
        (A ∩ Set.range ι).indicator (fun x ↦ gibbsPMF P x) Γ = 0 := by
    intro Γ hΓ
    simp [Set.indicator_of_notMem, hΓ]
  rw [ennreal_tsum_eq_tsum_comp_of_injective hι_inj hvanish, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun Γ₀ ↦ ?_
  by_cases hΓ₀ : Γ₀ ∈ ι ⁻¹' A
  · have hmem : ι Γ₀ ∈ A ∩ Set.range ι := ⟨hΓ₀, ⟨Γ₀, rfl⟩⟩
    simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hΓ₀,
      gibbsPMF_apply, restrictedGibbsPMF_apply]
    rw [← ENNReal.ofReal_mul hratio_nonneg]
    congr 1
    dsimp only [ι]
    field_simp [hZ_B.ne', hZ.ne']
  · have hnot : ι Γ₀ ∉ A ∩ Set.range ι := fun h ↦ hΓ₀ h.1
    simp [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hΓ₀]

/-- Exact total-variation distance between the Gibbs distribution and the restricted Gibbs
distribution on `B ⊆ C` (`appendix.tex:664`): `d_TV(μ, μ_{\mid B}) = (Z - Z_{\mid B}) / Z`. -/
theorem probTvDist_gibbsMeasure_restrictedGibbsMeasure (P : PolymerModel C) (B : Set C) :
    probTvDist (gibbsMeasure P)
        ((restrictedGibbsMeasure P B).map RestrictedFamily.toPolymerFamily) =
      (partitionFunction P - restrictedPartitionFunction P B) / partitionFunction P := by
  let ι : RestrictedFamily P B → PolymerFamily P := RestrictedFamily.toPolymerFamily
  let μ : Measure (PolymerFamily P) := gibbsMeasure P
  let ν : Measure (PolymerFamily P) := (restrictedGibbsMeasure P B).map ι
  let S : Set (PolymerFamily P) := Set.range ι
  have hι_meas : Measurable ι := measurable_of_countable ι
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (μ := restrictedGibbsMeasure P B)
      hι_meas.aemeasurable).mpr inferInstance
  have hμ_univ : μ.real Set.univ = 1 := by
    rw [measureReal_def, measure_univ, ENNReal.toReal_one]
  have hν_univ : ν.real Set.univ = 1 := by
    rw [measureReal_def, measure_univ, ENNReal.toReal_one]
  have hZ : 0 < partitionFunction P := partitionFunction_pos P
  have hZ_B : 0 < restrictedPartitionFunction P B := restrictedPartitionFunction_pos P B
  have hZ_le : restrictedPartitionFunction P B ≤ partitionFunction P :=
    restrictedPartitionFunction_le_partitionFunction P B
  have hratio_nonneg : 0 ≤ restrictedPartitionFunction P B / partitionFunction P :=
    div_nonneg hZ_B.le hZ.le
  have hratio_le_one : restrictedPartitionFunction P B / partitionFunction P ≤ 1 :=
    div_le_one_of_le₀ hZ_le hZ.le
  have hcompl_eq :
      (1 : ℝ) - restrictedPartitionFunction P B / partitionFunction P =
        (partitionFunction P - restrictedPartitionFunction P B) / partitionFunction P :=
    one_sub_div hZ.ne'
  have hcompl_nonneg :
      0 ≤ (partitionFunction P - restrictedPartitionFunction P B) / partitionFunction P :=
    div_nonneg (sub_nonneg.mpr hZ_le) hZ.le
  have hreal_inter : ∀ A : Set (PolymerFamily P),
      μ.real (A ∩ S) = (restrictedPartitionFunction P B / partitionFunction P) * ν.real A := by
    intro A
    rw [measureReal_def, gibbsMeasure_inter_range_eq P B A,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hratio_nonneg, ← measureReal_def]
  have hν_S : ν.real S = 1 := by
    rw [measureReal_def, Measure.map_apply hι_meas (MeasurableSet.of_discrete)]
    have hpre : ι ⁻¹' S = Set.univ := by ext x; simp [S]
    rw [hpre, measure_univ, ENNReal.toReal_one]
  have hν_Sc : ν.real Sᶜ = 0 := by
    rw [measureReal_compl (MeasurableSet.of_discrete), hν_univ, hν_S, sub_self]
  have hμ_S : μ.real S = restrictedPartitionFunction P B / partitionFunction P := by
    simpa [Set.univ_inter, hν_S] using hreal_inter Set.univ
  have hμ_Sc :
      μ.real Sᶜ =
        (partitionFunction P - restrictedPartitionFunction P B) / partitionFunction P := by
    rw [measureReal_compl (MeasurableSet.of_discrete), hμ_univ, hμ_S, hcompl_eq]
  rw [probTvDist_eq_iSup_abs_measureReal_sub]
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun A ↦ ?_
    by_cases hA : MeasurableSet A
    · rw [ciSup_pos hA]
      have hsplit : A = (A ∩ S) ∪ (A ∩ Sᶜ) := (Set.inter_union_compl A S).symm
      have hdisj : Disjoint (A ∩ S) (A ∩ Sᶜ) := disjoint_compl_right.mono inf_le_right inf_le_right
      have hμ_split : μ.real A = μ.real (A ∩ S) + μ.real (A ∩ Sᶜ) := by
        conv_lhs => rw [hsplit]
        exact measureReal_union hdisj (MeasurableSet.of_discrete)
      have hμ_compl_le : μ.real (A ∩ Sᶜ) ≤
          (partitionFunction P - restrictedPartitionFunction P B) / partitionFunction P :=
        (measureReal_mono Set.inter_subset_right).trans_eq hμ_Sc
      have hν_le_one : ν.real A ≤ 1 :=
        (measureReal_mono (μ := ν) (Set.subset_univ A)).trans_eq hν_univ
      have h1 :
          μ.real A - ν.real A ≤
            (partitionFunction P - restrictedPartitionFunction P B) / partitionFunction P := by
        rw [hμ_split, hreal_inter A]
        nlinarith [measureReal_nonneg (μ := ν) (s := A)]
      have h2 :
          ν.real A - μ.real A ≤
            (partitionFunction P - restrictedPartitionFunction P B) / partitionFunction P := by
        rw [hμ_split, hreal_inter A]
        have hμ_inter_nonneg : 0 ≤ μ.real (A ∩ Sᶜ) := measureReal_nonneg
        nlinarith
      exact abs_sub_le_iff.mpr ⟨h1, h2⟩
    · exact (hA (MeasurableSet.of_discrete)).elim
  · have hbdd :
        BddAbove (Set.range fun A : Set (PolymerFamily P) ↦
          ⨆ (_ : MeasurableSet A), |μ.real A - ν.real A|) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨A, rfl⟩
      dsimp only
      by_cases hA : MeasurableSet A
      · rw [ciSup_pos hA]
        exact (abs_measureReal_sub_le_probTvDist μ ν hA).trans (probTvDist_le_one μ ν)
      · exact (hA (MeasurableSet.of_discrete)).elim
    have hS_at :
        |μ.real Sᶜ - ν.real Sᶜ| =
          (partitionFunction P - restrictedPartitionFunction P B) / partitionFunction P := by
      rw [hμ_Sc, hν_Sc, sub_zero, abs_of_nonneg hcompl_nonneg]
    have hsup_eq :
        (⨆ (_ : MeasurableSet Sᶜ), |μ.real Sᶜ - ν.real Sᶜ|) =
          |μ.real Sᶜ - ν.real Sᶜ| :=
      ciSup_pos (MeasurableSet.of_discrete)
    calc
      (partitionFunction P - restrictedPartitionFunction P B) / partitionFunction P
          = |μ.real Sᶜ - ν.real Sᶜ| := hS_at.symm
      _ = ⨆ (_ : MeasurableSet Sᶜ), |μ.real Sᶜ - ν.real Sᶜ| := hsup_eq.symm
      _ ≤ ⨆ (A : Set (PolymerFamily P)) (_ : MeasurableSet A), |μ.real A - ν.real A| :=
        le_ciSup hbdd Sᶜ

/-- The pushforward of the empty restricted Gibbs measure to `PolymerFamily P` is
`Measure.dirac ∅`. -/
theorem restrictedGibbsMeasure_empty_map (P : PolymerModel C) :
    (restrictedGibbsMeasure P ∅).map RestrictedFamily.toPolymerFamily =
      Measure.dirac (∅ : PolymerFamily P) := by
  have hι_meas : Measurable (RestrictedFamily.toPolymerFamily (P := P) (B := ∅)) :=
    measurable_of_countable _
  have huniq : ∀ Γ : RestrictedFamily P ∅, Γ = ∅ := fun Γ ↦ by
    ext1
    have hsub : (Γ.val : Set C) ⊆ ∅ := Γ.subset
    rw [Set.subset_empty_iff, Finset.coe_eq_empty] at hsub
    exact hsub
  have hpmf : restrictedGibbsPMF P ∅ = PMF.pure (∅ : RestrictedFamily P ∅) := by
    ext Γ
    rcases huniq Γ with rfl
    simp [restrictedGibbsPMF_apply, familyWeight_def]
  have hemp : (∅ : RestrictedFamily P ∅).toPolymerFamily = (∅ : PolymerFamily P) := by
    ext1
    simp
  rw [restrictedGibbsMeasure_def, hpmf, PMF.toMeasure_pure, Measure.map_dirac' hι_meas, hemp]

end TotalVariation

section TruncationTheorems

variable {C : Type*}

/-- Clique truncation lemma (`lemma:clique_truncation`, `clique_truncation.tex:31-41`,
`appendix.tex:643-667`): if each clique tail has total polymer weight at most `ε / m` for `ε > 0`,
then `exp (-ε) ≤ Z_{\mid C^{≤ k}} / Z ≤ 1` and the total-variation distance between `μ` and
`μ_{\mid C^{≤ k}}` is at most `ε`. -/
theorem clique_truncation (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    (s : SizeFunction C) (k ε : ℝ) (hε : 0 < ε)
    (htail : ∀ i : Fin m, (∑' γ : truncTailSet s (Λ.clique i) k, P.weight γ.1) ≤ ε / m) :
    Real.exp (-ε) ≤
        restrictedPartitionFunction P (truncSet s Set.univ k) / partitionFunction P ∧
      restrictedPartitionFunction P (truncSet s Set.univ k) / partitionFunction P ≤ 1 ∧
      probTvDist (gibbsMeasure P)
        ((restrictedGibbsMeasure P (truncSet s Set.univ k)).map
          RestrictedFamily.toPolymerFamily) ≤ ε := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr Λ.pos
  have hZ_pos : 0 < partitionFunction P := partitionFunction_pos P
  have hZ_le_pos : 0 < restrictedPartitionFunction P (truncSet s Set.univ k) :=
    restrictedPartitionFunction_pos P (truncSet s Set.univ k)
  have hcover : (⋃ i : Fin m, Λ.clique i) = Set.univ := by
    ext γ
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact Λ.cover γ
  have htail_union : truncTailSet s Set.univ k = ⋃ i : Fin m, truncTailSet s (Λ.clique i) k := by
    rw [← hcover, truncTailSet_iUnion]
  have htail_le_prod :
      restrictedPartitionFunction P (truncTailSet s Set.univ k) ≤
        ∏ i : Fin m, restrictedPartitionFunction P (truncTailSet s (Λ.clique i) k) := by
    rw [htail_union]
    exact restrictedPartitionFunction_iUnion_le P fun i ↦ truncTailSet s (Λ.clique i) k
  have hfactor_le :
      ∀ i : Fin m,
        restrictedPartitionFunction P (truncTailSet s (Λ.clique i) k) ≤ 1 + ε / m := by
    intro i
    have hclique : IsPolymerClique P (truncTailSet s (Λ.clique i) k) :=
      isPolymerClique_mono (truncTailSet_subset s (Λ.clique i) k) (Λ.isClique i)
    rw [restrictedPartitionFunction_clique hclique]
    linarith [htail i]
  have hprod_le :
      (∏ i : Fin m, restrictedPartitionFunction P (truncTailSet s (Λ.clique i) k)) ≤
        (1 + ε / m) ^ m := by
    calc
      (∏ i : Fin m, restrictedPartitionFunction P (truncTailSet s (Λ.clique i) k)) ≤
          ∏ _i : Fin m, (1 + ε / m) := by
        refine Finset.prod_le_prod₀ ?_ fun i _ ↦ hfactor_le i
        intro i _
        exact (restrictedPartitionFunction_pos P (truncTailSet s (Λ.clique i) k)).le
      _ = (1 + ε / m) ^ m := by simp
  have hexp_step : 1 + ε / m ≤ Real.exp (ε / m) := by
    linarith [Real.add_one_le_exp (ε / m)]
  have hbase_nonneg : 0 ≤ 1 + ε / (m : ℝ) := add_nonneg zero_le_one (div_nonneg hε.le hm_pos.le)
  have htail_exp : restrictedPartitionFunction P (truncTailSet s Set.univ k) ≤ Real.exp ε := by
    calc
      restrictedPartitionFunction P (truncTailSet s Set.univ k) ≤ (1 + ε / m) ^ m :=
        htail_le_prod.trans hprod_le
      _ ≤ (Real.exp (ε / m)) ^ m := pow_le_pow_left₀ hbase_nonneg hexp_step m
      _ = Real.exp ((m : ℝ) * (ε / m)) := (Real.exp_nat_mul (ε / m) m).symm
      _ = Real.exp ε := by rw [mul_div_cancel₀ _ hm_pos.ne']
  have hZ_mul_exp :
      partitionFunction P ≤
        restrictedPartitionFunction P (truncSet s Set.univ k) * Real.exp ε := by
    calc
      partitionFunction P ≤
          restrictedPartitionFunction P (truncSet s Set.univ k) *
            restrictedPartitionFunction P (truncTailSet s Set.univ k) :=
        partitionFunction_le_trunc_mul_tail P s k
      _ ≤ restrictedPartitionFunction P (truncSet s Set.univ k) * Real.exp ε :=
        mul_le_mul_of_nonneg_left htail_exp hZ_le_pos.le
  have hratio_lower :
      Real.exp (-ε) ≤
        restrictedPartitionFunction P (truncSet s Set.univ k) / partitionFunction P := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos ε) hZ_pos, one_mul]
    exact hZ_mul_exp
  have hratio_upper :
      restrictedPartitionFunction P (truncSet s Set.univ k) / partitionFunction P ≤ 1 :=
    div_le_one_of_le₀ (restrictedPartitionFunction_le_partitionFunction P _) hZ_pos.le
  have htv_le :
      probTvDist (gibbsMeasure P)
          ((restrictedGibbsMeasure P (truncSet s Set.univ k)).map
            RestrictedFamily.toPolymerFamily) ≤ ε := by
    rw [probTvDist_gibbsMeasure_restrictedGibbsMeasure, ← one_sub_div hZ_pos.ne']
    have h1 : 1 - Real.exp (-ε) ≤ ε := by
      linarith [Real.add_one_le_exp (-ε)]
    linarith
  exact ⟨hratio_lower, hratio_upper, htv_le⟩

/-- Clique truncation condition tail bound (`lemma:ctc`, `clique_truncation.tex:57-66`,
`appendix.tex:669-685`): if `Λ` satisfies `SatisfiesCTC P Λ s g gInv B`, then for every
`ε' > 0` and every `k ≥ gInv (B / ε')`, the tail weight satisfies
`∑' γ : truncTailSet s Λ k, P.weight γ.1 ≤ ε'`. -/
theorem ctc_implies_tail_le {P : PolymerModel C} {Λ : Set C} {s : SizeFunction C}
    {g gInv : ℝ → ℝ} {B ε' k : ℝ} (hctc : SatisfiesCTC P Λ s g gInv B)
    (hε' : 0 < ε') (hk : gInv (B / ε') ≤ k) :
    (∑' γ : truncTailSet s Λ k, P.weight γ.1) ≤ ε' := by
  rcases satisfiesCTC_iff.mp hctc with
    ⟨hg_mono, hg_pos, hg_right, _, hB, hsumm, hsum_le⟩
  have hdiv_pos : 0 < B / ε' := div_pos hB hε'
  have hgk_ge : B / ε' ≤ g k := by
    calc
      B / ε' = g (gInv (B / ε')) := (hg_right (B / ε') hdiv_pos).symm
      _ ≤ g k := hg_mono hk
  have hpoint :
      ∀ γ : truncTailSet s Λ k, (B / ε') * P.weight γ.1 ≤ g (s γ.1) * P.weight γ.1 := by
    intro γ
    have hk_lt : k < s γ.1 := (mem_truncTailSet_iff.mp γ.2).2
    have hle : B / ε' ≤ g (s γ.1) := hgk_ge.trans (hg_mono hk_lt.le)
    exact mul_le_mul_of_nonneg_right hle (P.weight_pos γ.1).le
  let ι : truncTailSet s Λ k → Λ := fun γ ↦ ⟨γ.1, (mem_truncTailSet_iff.mp γ.2).1⟩
  have hι_inj : Function.Injective ι := by
    intro a b h
    have hval : (ι a).1 = (ι b).1 := congrArg Subtype.val h
    exact Subtype.ext hval
  have hsumm_sub_g : Summable fun γ : truncTailSet s Λ k ↦ g (s γ.1) * P.weight γ.1 :=
    hsumm.comp_injective hι_inj
  have hsumm_sub_mul : Summable fun γ : truncTailSet s Λ k ↦ (B / ε') * P.weight γ.1 :=
    Summable.of_nonneg_of_le
      (fun γ ↦ mul_nonneg hdiv_pos.le (P.weight_pos γ.1).le) hpoint hsumm_sub_g
  have hmul_sum_le :
      (B / ε') * (∑' γ : truncTailSet s Λ k, P.weight γ.1) ≤ B := by
    calc
      (B / ε') * (∑' γ : truncTailSet s Λ k, P.weight γ.1)
          = ∑' γ : truncTailSet s Λ k, (B / ε') * P.weight γ.1 := tsum_mul_left.symm
      _ ≤ ∑' γ : truncTailSet s Λ k, g (s γ.1) * P.weight γ.1 :=
        hsumm_sub_mul.tsum_le_tsum hpoint hsumm_sub_g
      _ ≤ ∑' γ : Λ, g (s γ.1) * P.weight γ.1 :=
        tsum_comp_le_tsum_of_inj hsumm
          (fun γ ↦ mul_nonneg (hg_pos (s γ.1)).le (P.weight_pos γ.1).le) hι_inj
      _ ≤ B := hsum_le
  have hle_div : (∑' γ : truncTailSet s Λ k, P.weight γ.1) ≤ B / (B / ε') :=
    (le_div_iff₀' hdiv_pos).mpr hmul_sum_le
  have heq : B / (B / ε') = ε' := by
    field_simp [hB.ne', hε'.ne']
  exact hle_div.trans_eq heq

/-- Model truncation corollary (`lemma:model_truncation`, `clique_truncation.tex:71-77`):
if every clique `Λ.clique i` satisfies `SatisfiesCTC P (Λ.clique i) s g gInv B`, then for every
`ε > 0` and every `k ≥ gInv (B * m / ε)`, the truncated partition function and Gibbs distribution
satisfy `exp (-ε) ≤ Z_{\mid C^{≤ k}} / Z ≤ 1` and `d_TV(μ, μ_{\mid C^{≤ k}}) ≤ ε`. -/
theorem model_truncation (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    (s : SizeFunction C) {g gInv : ℝ → ℝ} {B : ℝ} (k ε : ℝ) (hε : 0 < ε)
    (hctc : ∀ i : Fin m, SatisfiesCTC P (Λ.clique i) s g gInv B)
    (hk : gInv (B * m / ε) ≤ k) :
    Real.exp (-ε) ≤
        restrictedPartitionFunction P (truncSet s Set.univ k) / partitionFunction P ∧
      restrictedPartitionFunction P (truncSet s Set.univ k) / partitionFunction P ≤ 1 ∧
      probTvDist (gibbsMeasure P)
        ((restrictedGibbsMeasure P (truncSet s Set.univ k)).map
          RestrictedFamily.toPolymerFamily) ≤ ε := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr Λ.pos
  have hε' : 0 < ε / m := div_pos hε hm_pos
  have hk' : gInv (B / (ε / m)) ≤ k := by
    rwa [div_div_eq_mul_div]
  exact clique_truncation P Λ s k ε hε fun i ↦ ctc_implies_tail_le (hctc i) hε' hk'

end TruncationTheorems

section TruncationPreservation

variable {C : Type*}

@[simp]
theorem truncModel_incompat (P : PolymerModel C) (s : SizeFunction C) {k : ℝ}
    (hne : (truncSet s Set.univ k).Nonempty) (γ γ' : truncSet s Set.univ k) :
    (truncModel P s hne).incompat γ γ' ↔ P.incompat γ.1 γ'.1 := by
  rw [PolymerModel.incompat_iff, PolymerModel.incompat_iff, Subtype.ext_iff]
  rfl

@[simp]
theorem truncModel_weight (P : PolymerModel C) (s : SizeFunction C) {k : ℝ}
    (hne : (truncSet s Set.univ k).Nonempty) (γ : truncSet s Set.univ k) :
    (truncModel P s hne).weight γ = P.weight γ.1 := by rfl

/-- Characterization of polymer families in the truncated model `truncModel P s hne`. -/
theorem isPolymerFamily_truncModel_iff (P : PolymerModel C) (s : SizeFunction C) {k : ℝ}
    (hne : (truncSet s Set.univ k).Nonempty) (Γ : Finset (truncSet s Set.univ k)) :
    IsPolymerFamily (truncModel P s hne) Γ ↔
      IsPolymerFamily P (Γ.map (Function.Embedding.subtype _)) := by
  simp only [isPolymerFamily_iff, Finset.mem_map, Function.Embedding.coe_subtype,
    truncModel_incompat]
  constructor
  · intro h a ⟨γ₁, hγ₁, ha⟩ b ⟨γ₂, hγ₂, hb⟩ hne_ab
    subst ha hb
    exact h γ₁ hγ₁ γ₂ hγ₂ (fun h_eq ↦ hne_ab (congrArg Subtype.val h_eq))
  · intro h γ₁ hγ₁ γ₂ hγ₂ hne_γ
    exact h γ₁.1 ⟨γ₁, hγ₁, rfl⟩ γ₂.1 ⟨γ₂, hγ₂, rfl⟩ (fun h_eq ↦ hne_γ (Subtype.ext h_eq))

/-- Induced clique cover on `truncModel P s hne` obtained by intersecting each clique of `Λ` with
`truncSet s Set.univ k`. -/
def truncCliqueCover (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    (s : SizeFunction C) {k : ℝ} (hne : (truncSet s Set.univ k).Nonempty) :
    CliqueCover (truncModel P s hne) m where
  pos := Λ.pos
  clique i := {γ : truncSet s Set.univ k | γ.1 ∈ Λ.clique i}
  isClique i := by
    rw [isPolymerClique_iff]
    intro γ hγ γ' hγ'
    exact (truncModel_incompat P s hne γ γ').mpr (Λ.isClique i γ.1 hγ γ'.1 hγ')
  cover γ := Λ.cover γ.1

lemma truncCliqueCover_clique_def (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    (s : SizeFunction C) {k : ℝ} (hne : (truncSet s Set.univ k).Nonempty) (i : Fin m) :
    (truncCliqueCover P Λ s hne).clique i = {γ : truncSet s Set.univ k | γ.1 ∈ Λ.clique i} := by
  rfl

@[simp]
lemma mem_truncCliqueCover_clique (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    (s : SizeFunction C) {k : ℝ} (hne : (truncSet s Set.univ k).Nonempty) (i : Fin m)
    (γ : truncSet s Set.univ k) :
    γ ∈ (truncCliqueCover P Λ s hne).clique i ↔ γ.1 ∈ Λ.clique i := by
  rw [truncCliqueCover_clique_def]
  rfl

/-- Canonical equivalence between restricted polymer families of `truncModel P s hne` over
`Subtype.val ⁻¹' B` and restricted polymer families of `P` over `truncSet s B k`. -/
noncomputable def truncRestrictedFamilyEquiv (P : PolymerModel C) (s : SizeFunction C) {k : ℝ}
    (hne : (truncSet s Set.univ k).Nonempty) (B : Set C) :
    RestrictedFamily (truncModel P s hne) (Subtype.val ⁻¹' B) ≃
      RestrictedFamily P (truncSet s B k) where
  toFun Γ :=
    ⟨Γ.val.map (Function.Embedding.subtype _),
      (isPolymerFamily_truncModel_iff P s hne Γ.val).mp Γ.isFamily,
      fun x hx ↦ by
        simp only [Finset.mem_coe, Finset.mem_map, Function.Embedding.coe_subtype] at hx
        rcases hx with ⟨γ, hγ, rfl⟩
        exact ⟨Γ.subset hγ, (mem_truncSet_iff.mp γ.2).2⟩⟩
  invFun Δ := by
    classical
    refine ⟨Δ.val.subtype (· ∈ truncSet s Set.univ k), ?_, ?_⟩
    · rw [isPolymerFamily_truncModel_iff]
      intro a ha b hb hne_ab
      simp only [Finset.mem_map, Function.Embedding.coe_subtype, Finset.mem_subtype] at ha hb
      rcases ha with ⟨γ₁, hγ₁, rfl⟩
      rcases hb with ⟨γ₂, hγ₂, rfl⟩
      exact Δ.isFamily γ₁.1 hγ₁ γ₂.1 hγ₂ hne_ab
    · intro γ hγ
      simp only [Finset.mem_coe, Finset.mem_subtype] at hγ
      exact (mem_truncSet_iff.mp (Δ.subset hγ)).1
  left_inv Γ := by
    classical
    ext x
    simp only [Finset.mem_subtype, Finset.mem_map, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  right_inv Δ := by
    classical
    ext x
    simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      exact hγ
    · intro hx
      have hx_trunc : x ∈ truncSet s Set.univ k :=
        ⟨Set.mem_univ x, (mem_truncSet_iff.mp (Δ.subset hx)).2⟩
      exact ⟨⟨x, hx_trunc⟩, hx, rfl⟩

@[simp]
lemma truncRestrictedFamilyEquiv_apply_val (P : PolymerModel C) (s : SizeFunction C) {k : ℝ}
    (hne : (truncSet s Set.univ k).Nonempty) (B : Set C)
    (Γ : RestrictedFamily (truncModel P s hne) (Subtype.val ⁻¹' B)) :
    (truncRestrictedFamilyEquiv P s hne B Γ).val =
      Γ.val.map (Function.Embedding.subtype _) := by
  rfl

/-- Weight preservation under `truncRestrictedFamilyEquiv`. -/
theorem familyWeight_truncRestrictedFamilyEquiv (P : PolymerModel C) (s : SizeFunction C) {k : ℝ}
    (hne : (truncSet s Set.univ k).Nonempty) (B : Set C)
    (Γ : RestrictedFamily (truncModel P s hne) (Subtype.val ⁻¹' B)) :
    familyWeight P (truncRestrictedFamilyEquiv P s hne B Γ).toPolymerFamily =
      familyWeight (truncModel P s hne) Γ.toPolymerFamily := by
  simp only [familyWeight_def, RestrictedFamily.toPolymerFamily_val,
    truncRestrictedFamilyEquiv_apply_val, Finset.prod_map, Function.Embedding.coe_subtype,
    truncModel_weight]

/-- Restricted partition functions of `truncModel P s hne` coincide with restricted partition
functions of `P` intersected with `truncSet s Set.univ k`. -/
theorem restrictedPartitionFunction_truncModel_eq (P : PolymerModel C) (s : SizeFunction C)
    {k : ℝ} (hne : (truncSet s Set.univ k).Nonempty) (B : Set C) :
    restrictedPartitionFunction (truncModel P s hne) (Subtype.val ⁻¹' B) =
      restrictedPartitionFunction P (truncSet s B k) := by
  rw [restrictedPartitionFunction_def, restrictedPartitionFunction_def,
    ← (truncRestrictedFamilyEquiv P s hne B).tsum_eq]
  refine tsum_congr fun Γ ↦ ?_
  exact (familyWeight_truncRestrictedFamilyEquiv P s hne B Γ).symm

/-- Canonical equivalence between `PolymerFamily (truncModel P s hne)` and
`RestrictedFamily P (truncSet s Set.univ k)`. -/
noncomputable def truncPolymerFamilyEquiv (P : PolymerModel C) (s : SizeFunction C) {k : ℝ}
    (hne : (truncSet s Set.univ k).Nonempty) :
    PolymerFamily (truncModel P s hne) ≃ RestrictedFamily P (truncSet s Set.univ k) where
  toFun Γ :=
    ⟨Γ.val.map (Function.Embedding.subtype _),
      (isPolymerFamily_truncModel_iff P s hne Γ.val).mp Γ.prop,
      fun x hx ↦ by
        simp only [Finset.mem_coe, Finset.mem_map, Function.Embedding.coe_subtype] at hx
        rcases hx with ⟨γ, _, rfl⟩
        exact γ.2⟩
  invFun Δ := by
    classical
    refine ⟨Δ.val.subtype (· ∈ truncSet s Set.univ k), ?_⟩
    rw [isPolymerFamily_truncModel_iff]
    intro a ha b hb hne_ab
    simp only [Finset.mem_map, Function.Embedding.coe_subtype, Finset.mem_subtype] at ha hb
    rcases ha with ⟨γ₁, hγ₁, rfl⟩
    rcases hb with ⟨γ₂, hγ₂, rfl⟩
    exact Δ.isFamily γ₁.1 hγ₁ γ₂.1 hγ₂ hne_ab
  left_inv Γ := by
    classical
    ext x
    simp only [Finset.mem_subtype, Finset.mem_map, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  right_inv Δ := by
    classical
    ext x
    simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      exact hγ
    · intro hx
      exact ⟨⟨x, Δ.subset hx⟩, hx, rfl⟩

@[simp]
lemma truncPolymerFamilyEquiv_apply_val (P : PolymerModel C) (s : SizeFunction C) {k : ℝ}
    (hne : (truncSet s Set.univ k).Nonempty) (Γ : PolymerFamily (truncModel P s hne)) :
    (truncPolymerFamilyEquiv P s hne Γ).val = Γ.val.map (Function.Embedding.subtype _) := by
  rfl

/-- Forgetful embedding from `PolymerFamily (truncModel P s hne)` into `PolymerFamily P`. -/
noncomputable def truncToPolymerFamily {P : PolymerModel C} {s : SizeFunction C} {k : ℝ}
    {hne : (truncSet s Set.univ k).Nonempty} (Γ : PolymerFamily (truncModel P s hne)) :
    PolymerFamily P :=
  (truncPolymerFamilyEquiv P s hne Γ).toPolymerFamily

lemma truncToPolymerFamily_def {P : PolymerModel C} {s : SizeFunction C} {k : ℝ}
    {hne : (truncSet s Set.univ k).Nonempty} (Γ : PolymerFamily (truncModel P s hne)) :
    truncToPolymerFamily Γ = (truncPolymerFamilyEquiv P s hne Γ).toPolymerFamily := by rfl

@[simp]
lemma truncToPolymerFamily_val {P : PolymerModel C} {s : SizeFunction C} {k : ℝ}
    {hne : (truncSet s Set.univ k).Nonempty} (Γ : PolymerFamily (truncModel P s hne)) :
    (truncToPolymerFamily Γ).val = Γ.val.map (Function.Embedding.subtype _) := by rfl

@[simp]
lemma truncToPolymerFamily_empty (P : PolymerModel C) (s : SizeFunction C) {k : ℝ}
    (hne : (truncSet s Set.univ k).Nonempty) :
    truncToPolymerFamily (∅ : PolymerFamily (truncModel P s hne)) = ∅ := by
  ext1
  simp

/-- Injectivity of `truncToPolymerFamily`. -/
theorem truncToPolymerFamily_injective (P : PolymerModel C) (s : SizeFunction C) {k : ℝ}
    (hne : (truncSet s Set.univ k).Nonempty) :
    Function.Injective
      (truncToPolymerFamily (P := P) (s := s) (k := k) (hne := hne)) := by
  intro Γ₁ Γ₂ h
  have h1 := congrArg PolymerFamily.val h
  simp only [truncToPolymerFamily_val] at h1
  ext1
  exact Finset.map_injective (Function.Embedding.subtype _) h1

/-- Weight preservation under `truncToPolymerFamily`. -/
theorem familyWeight_truncToPolymerFamily (P : PolymerModel C) (s : SizeFunction C) {k : ℝ}
    (hne : (truncSet s Set.univ k).Nonempty) (Γ : PolymerFamily (truncModel P s hne)) :
    familyWeight P (truncToPolymerFamily Γ) = familyWeight (truncModel P s hne) Γ := by
  simp only [familyWeight_def, truncToPolymerFamily_val, Finset.prod_map,
    Function.Embedding.coe_subtype, truncModel_weight]

/-- The partition function of `truncModel P s hne` equals `Z_{\mid C^{≤ k}}`. -/
theorem partitionFunction_truncModel_eq (P : PolymerModel C) (s : SizeFunction C) {k : ℝ}
    (hne : (truncSet s Set.univ k).Nonempty) :
    partitionFunction (truncModel P s hne) =
      restrictedPartitionFunction P (truncSet s Set.univ k) := by
  have heq : (Subtype.val ⁻¹' Set.univ : Set (truncSet s Set.univ k)) = Set.univ := rfl
  rw [← restrictedPartitionFunction_univ (truncModel P s hne), ← heq,
    restrictedPartitionFunction_truncModel_eq]

/-- Clique partition functions of `truncCliqueCover P Λ s hne` equal those of `P` restricted to
`truncSet s (Λ.clique i) k`. -/
theorem restrictedPartitionFunction_truncCliqueCover_eq (P : PolymerModel C) {m : ℕ}
    (Λ : CliqueCover P m) (s : SizeFunction C) {k : ℝ} (hne : (truncSet s Set.univ k).Nonempty)
    (i : Fin m) :
    restrictedPartitionFunction (truncModel P s hne) ((truncCliqueCover P Λ s hne).clique i) =
      restrictedPartitionFunction P (truncSet s (Λ.clique i) k) := by
  have heq :
      (truncCliqueCover P Λ s hne).clique i =
        (Subtype.val ⁻¹' Λ.clique i : Set (truncSet s Set.univ k)) := by
    ext γ
    simp
  rw [heq, restrictedPartitionFunction_truncModel_eq]

/-- Clique truncation does not increase the restricted partition function of any clique. -/
theorem restrictedPartitionFunction_truncCliqueCover_le (P : PolymerModel C) {m : ℕ}
    (Λ : CliqueCover P m) (s : SizeFunction C) {k : ℝ} (hne : (truncSet s Set.univ k).Nonempty)
    (i : Fin m) :
    restrictedPartitionFunction (truncModel P s hne) ((truncCliqueCover P Λ s hne).clique i) ≤
      restrictedPartitionFunction P (Λ.clique i) := by
  rw [restrictedPartitionFunction_truncCliqueCover_eq]
  exact restrictedPartitionFunction_mono P (truncSet_subset s (Λ.clique i) k)

/-- Truncation does not increase `zMax`. -/
theorem zMax_truncModel_le (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    (s : SizeFunction C) {k : ℝ} (hne : (truncSet s Set.univ k).Nonempty) :
    zMax (truncModel P s hne) (truncCliqueCover P Λ s hne) ≤ zMax P Λ := by
  rw [zMax_def]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  exact (restrictedPartitionFunction_truncCliqueCover_le P Λ s hne i).trans (le_zMax P Λ i)

/-- Truncation does not decrease `zWeight` (`z_γ ≤ z^{(≤ k)}_γ`). -/
theorem zWeight_le_truncModel (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    (s : SizeFunction C) {k : ℝ} (hne : (truncSet s Set.univ k).Nonempty)
    (γ : truncSet s Set.univ k) :
    zWeight P Λ γ.1 ≤ zWeight (truncModel P s hne) (truncCliqueCover P Λ s hne) γ := by
  classical
  rw [zWeight_eq_sum, zWeight_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : γ.1 ∈ Λ.clique i
  · have hi' : γ ∈ (truncCliqueCover P Λ s hne).clique i := (mem_truncCliqueCover_clique ..).mpr hi
    simp only [hi, hi', ↓reduceIte]
    exact one_div_le_one_div_of_le
      (restrictedPartitionFunction_pos (truncModel P s hne)
        ((truncCliqueCover P Λ s hne).clique i))
      (restrictedPartitionFunction_truncCliqueCover_le P Λ s hne i)
  · have hi' : γ ∉ (truncCliqueCover P Λ s hne).clique i :=
      fun h ↦ hi ((mem_truncCliqueCover_clique ..).mp h)
    simp [hi, hi']

/-- Truncation preserves `SatisfiesPMC` with `fun γ ↦ f γ.1`. -/
theorem truncModel_satisfiesPMC {P : PolymerModel C} {f : C → ℝ} (hf : SatisfiesPMC P f)
    (s : SizeFunction C) {k : ℝ} (hne : (truncSet s Set.univ k).Nonempty) :
    SatisfiesPMC (truncModel P s hne) (fun γ ↦ f γ.1) := by
  rcases satisfiesPMC_iff.mp hf with ⟨hf_pos, hf_sum⟩
  rw [satisfiesPMC_iff]
  refine ⟨fun γ ↦ hf_pos γ.1, fun γ ↦ ?_⟩
  let ι :
      {γ' : truncSet s Set.univ k // (truncModel P s hne).incompat γ' γ ∧ γ' ≠ γ} →
        {γ' : C // P.incompat γ' γ.1 ∧ γ' ≠ γ.1} :=
    fun γ' ↦ ⟨γ'.1.1, (truncModel_incompat P s hne γ'.1 γ).mp γ'.2.1,
      fun h ↦ γ'.2.2 (Subtype.ext h)⟩
  have hι_inj : Function.Injective ι := by
    intro a b h
    have hval : (ι a).1 = (ι b).1 :=
      congrArg (fun x : {γ' : C // P.incompat γ' γ.1 ∧ γ' ≠ γ.1} ↦ x.1) h
    exact Subtype.ext (Subtype.ext hval)
  have hterm :
      (fun γ' : {γ' : truncSet s Set.univ k //
          (truncModel P s hne).incompat γ' γ ∧ γ' ≠ γ} ↦
        f γ'.1.1 * ((truncModel P s hne).weight γ'.1 / (1 + (truncModel P s hne).weight γ'.1))) =
      (fun γ' : {γ' : C // P.incompat γ' γ.1 ∧ γ' ≠ γ.1} ↦
        f γ'.1 * (P.weight γ'.1 / (1 + P.weight γ'.1))) ∘ ι := by
    ext γ'
    simp [ι]
  have hnn : ∀ γ' : {γ' : C // P.incompat γ' γ.1 ∧ γ' ≠ γ.1},
      0 ≤ f γ'.1 * (P.weight γ'.1 / (1 + P.weight γ'.1)) := fun γ' ↦
    mul_nonneg (hf_pos γ'.1).le
      (div_nonneg (P.weight_pos γ'.1).le (by linarith [P.weight_pos γ'.1]))
  rw [hterm]
  exact ⟨(hf_sum γ.1).1.comp_injective hι_inj,
    (tsum_comp_le_tsum_of_inj (hf_sum γ.1).1 hnn hι_inj).trans (hf_sum γ.1).2⟩

/-- Truncation preserves `SatisfiesSPMC` with `fun γ ↦ f γ.1`. -/
theorem truncModel_satisfiesSPMC {P : PolymerModel C} {f : C → ℝ} (hf : SatisfiesSPMC P f)
    (s : SizeFunction C) {k : ℝ} (hne : (truncSet s Set.univ k).Nonempty) :
    SatisfiesSPMC (truncModel P s hne) (fun γ ↦ f γ.1) := by
  rcases satisfiesSPMC_iff.mp hf with ⟨hf_pos, hf_sum⟩
  rw [satisfiesSPMC_iff]
  refine ⟨fun γ ↦ hf_pos γ.1, fun γ ↦ ?_⟩
  let ι :
      {γ' : truncSet s Set.univ k // (truncModel P s hne).incompat γ' γ} →
        {γ' : C // P.incompat γ' γ.1} :=
    fun γ' ↦ ⟨γ'.1.1, (truncModel_incompat P s hne γ'.1 γ).mp γ'.2⟩
  have hι_inj : Function.Injective ι := by
    intro a b h
    have hval : (ι a).1 = (ι b).1 := congrArg (fun x : {γ' : C // P.incompat γ' γ.1} ↦ x.1) h
    exact Subtype.ext (Subtype.ext hval)
  have hterm :
      (fun γ' : {γ' : truncSet s Set.univ k // (truncModel P s hne).incompat γ' γ} ↦
        f γ'.1.1 * (truncModel P s hne).weight γ'.1) =
      (fun γ' : {γ' : C // P.incompat γ' γ.1} ↦ f γ'.1 * P.weight γ'.1) ∘ ι := by
    ext γ'
    simp [ι]
  have hnn : ∀ γ' : {γ' : C // P.incompat γ' γ.1}, 0 ≤ f γ'.1 * P.weight γ'.1 := fun γ' ↦
    mul_nonneg (hf_pos γ'.1).le (P.weight_pos γ'.1).le
  rw [hterm]
  exact ⟨(hf_sum γ.1).1.comp_injective hι_inj,
    (tsum_comp_le_tsum_of_inj (hf_sum γ.1).1 hnn hι_inj).trans (hf_sum γ.1).2⟩

/-- Truncation preserves `SatisfiesFPC` with `fun γ ↦ f γ.1`. -/
theorem truncModel_satisfiesFPC {P : PolymerModel C} {f : C → ℝ} (hf : SatisfiesFPC P f)
    (s : SizeFunction C) {k : ℝ} (hne : (truncSet s Set.univ k).Nonempty) :
    SatisfiesFPC (truncModel P s hne) (fun γ ↦ f γ.1) := by
  rcases satisfiesFPC_iff.mp hf with ⟨hf_pos, hf_sum⟩
  rw [satisfiesFPC_iff]
  refine ⟨fun γ ↦ hf_pos γ.1, fun γ ↦ ?_⟩
  let ι :
      RestrictedFamily (truncModel P s hne) {γ' | (truncModel P s hne).incompat γ' γ} →
        RestrictedFamily P {γ' | P.incompat γ' γ.1} :=
    fun Γ ↦
      ⟨Γ.val.map (Function.Embedding.subtype _),
        (isPolymerFamily_truncModel_iff P s hne Γ.val).mp Γ.isFamily,
        fun x hx ↦ by
          simp only [Finset.mem_coe, Finset.mem_map, Function.Embedding.coe_subtype] at hx
          rcases hx with ⟨γ', hγ', rfl⟩
          exact (truncModel_incompat P s hne γ' γ).mp (Γ.subset hγ')⟩
  have hι_inj : Function.Injective ι := fun Γ₁ Γ₂ h ↦ by
    have h1 := congrArg RestrictedFamily.val h
    ext1
    exact Finset.map_injective (Function.Embedding.subtype _) h1
  have hterm :
      (fun Γ : RestrictedFamily (truncModel P s hne) {γ' | (truncModel P s hne).incompat γ' γ} ↦
        ∏ γ' ∈ Γ.val, f γ'.1 * (truncModel P s hne).weight γ') =
      (fun Γ : RestrictedFamily P {γ' | P.incompat γ' γ.1} ↦ ∏ γ' ∈ Γ.val, f γ' * P.weight γ') ∘
        ι := by
    ext Γ
    simp [ι]
  have hnn : ∀ Γ : RestrictedFamily P {γ' | P.incompat γ' γ.1},
      0 ≤ ∏ γ' ∈ Γ.val, f γ' * P.weight γ' := fun Γ ↦
    Finset.prod_nonneg fun γ' _ ↦ mul_nonneg (hf_pos γ').le (P.weight_pos γ').le
  rw [hterm]
  exact ⟨(hf_sum γ.1).1.comp_injective hι_inj,
    (tsum_comp_le_tsum_of_inj (hf_sum γ.1).1 hnn hι_inj).trans (hf_sum γ.1).2⟩

/-- Truncation preserves `SatisfiesCTC` on `Subtype.val ⁻¹' Λ`. -/
theorem truncModel_satisfiesCTC {P : PolymerModel C} {Λ : Set C} {s : SizeFunction C}
    {g gInv : ℝ → ℝ} {B : ℝ} (hctc : SatisfiesCTC P Λ s g gInv B) {k : ℝ}
    (hne : (truncSet s Set.univ k).Nonempty) :
    SatisfiesCTC (truncModel P s hne) (Subtype.val ⁻¹' Λ)
      ⟨fun γ ↦ s γ.1, fun γ ↦ s.pos γ.1⟩ g gInv B := by
  rcases satisfiesCTC_iff.mp hctc with
    ⟨hg_mono, hg_pos, hg_right, hg_left, hB, hsumm, hsum_le⟩
  rw [satisfiesCTC_iff]
  refine ⟨hg_mono, hg_pos, hg_right, hg_left, hB, ?_⟩
  let ι : (Subtype.val ⁻¹' Λ : Set (truncSet s Set.univ k)) → Λ :=
    fun γ ↦ ⟨γ.1.1, γ.2⟩
  have hι_inj : Function.Injective ι := by
    intro a b h
    have hval : (ι a).1 = (ι b).1 := congrArg (fun x : Λ ↦ x.1) h
    exact Subtype.ext (Subtype.ext hval)
  have hterm :
      (fun γ : (Subtype.val ⁻¹' Λ : Set (truncSet s Set.univ k)) ↦
        g (s γ.1.1) * (truncModel P s hne).weight γ.1) =
      (fun γ : Λ ↦ g (s γ.1) * P.weight γ.1) ∘ ι := by
    ext γ
    simp [ι]
  have hnn : ∀ γ : Λ, 0 ≤ g (s γ.1) * P.weight γ.1 := fun γ ↦
    mul_nonneg (hg_pos (s γ.1)).le (P.weight_pos γ.1).le
  rw [hterm]
  exact ⟨hsumm.comp_injective hι_inj,
    (tsum_comp_le_tsum_of_inj hsumm hnn hι_inj).trans hsum_le⟩

/-- Pushing forward the Gibbs measure of `truncModel P s hne` along `truncPolymerFamilyEquiv`
yields `restrictedGibbsMeasure P (truncSet s Set.univ k)`. -/
theorem gibbsMeasure_truncModel_map_equiv (P : PolymerModel C) (s : SizeFunction C) {k : ℝ}
    (hne : (truncSet s Set.univ k).Nonempty) :
    (gibbsMeasure (truncModel P s hne)).map (truncPolymerFamilyEquiv P s hne) =
      restrictedGibbsMeasure P (truncSet s Set.univ k) := by
  let e := truncPolymerFamilyEquiv P s hne
  have he_meas : Measurable e := measurable_of_countable e
  rw [gibbsMeasure_def, restrictedGibbsMeasure_def,
    PMF.toMeasure_map (p := gibbsPMF (truncModel P s hne)) (hf := he_meas)]
  congr 1
  ext Δ
  rw [PMF.map_apply]
  have hsingle : ∀ Γ : PolymerFamily (truncModel P s hne),
      Γ ≠ e.symm Δ → (if Δ = e Γ then gibbsPMF (truncModel P s hne) Γ else 0) = 0 := by
    intro Γ hne_symm
    have hneq : Δ ≠ e Γ := fun h ↦ hne_symm (e.eq_symm_apply.mpr h.symm)
    simp [hneq]
  rw [tsum_eq_single (e.symm Δ) hsingle]
  have hΔ : e (e.symm Δ) = Δ := e.apply_symm_apply Δ
  have hite :
      (if Δ = e (e.symm Δ) then gibbsPMF (truncModel P s hne) (e.symm Δ) else 0) =
        gibbsPMF (truncModel P s hne) (e.symm Δ) :=
    ite_eq_left_iff.mpr fun h ↦ absurd hΔ.symm h
  rw [hite, gibbsPMF_apply, restrictedGibbsPMF_apply, partitionFunction_truncModel_eq]
  have hwt :
      familyWeight (truncModel P s hne) (e.symm Δ) = familyWeight P Δ.toPolymerFamily := by
    rw [← familyWeight_truncToPolymerFamily P s hne (e.symm Δ)]
    congr 1
    simp only [truncToPolymerFamily_def, e]
    rw [(truncPolymerFamilyEquiv P s hne).apply_symm_apply Δ]
  rw [hwt]

/-- Pushing forward the Gibbs measure of `truncModel P s hne` along `truncToPolymerFamily`
coincides with pushing forward `restrictedGibbsMeasure P (truncSet s Set.univ k)` along
`RestrictedFamily.toPolymerFamily`. -/
theorem gibbsMeasure_truncModel_map (P : PolymerModel C) (s : SizeFunction C) {k : ℝ}
    (hne : (truncSet s Set.univ k).Nonempty) :
    (gibbsMeasure (truncModel P s hne)).map truncToPolymerFamily =
      (restrictedGibbsMeasure P (truncSet s Set.univ k)).map RestrictedFamily.toPolymerFamily := by
  have he_meas : Measurable (truncPolymerFamilyEquiv P s hne) := measurable_of_countable _
  have hr_meas :
      Measurable (RestrictedFamily.toPolymerFamily (P := P) (B := truncSet s Set.univ k)) :=
    measurable_of_countable _
  have hcomp :
      (truncToPolymerFamily (P := P) (s := s) (k := k) (hne := hne)) =
        RestrictedFamily.toPolymerFamily ∘ truncPolymerFamilyEquiv P s hne := rfl
  rw [hcomp, ← Measure.map_map hr_meas he_meas, gibbsMeasure_truncModel_map_equiv]

/-- Pushforward along `truncToPolymerFamily` does not increase `probTvDist`. -/
theorem probTvDist_map_truncToPolymerFamily_le (P : PolymerModel C) (s : SizeFunction C) {k : ℝ}
    (hne : (truncSet s Set.univ k).Nonempty)
    (μ ν : Measure (PolymerFamily (truncModel P s hne)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    probTvDist (μ.map truncToPolymerFamily) (ν.map truncToPolymerFamily) ≤ probTvDist μ ν := by
  have hf : Measurable (truncToPolymerFamily (P := P) (s := s) (k := k) (hne := hne)) :=
    measurable_of_countable _
  have hμ_prob : IsProbabilityMeasure (μ.map truncToPolymerFamily) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hν_prob : IsProbabilityMeasure (ν.map truncToPolymerFamily) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [probTvDist_eq_iSup_abs_measureReal_sub]
  refine ciSup_le fun A ↦ ?_
  by_cases hA : MeasurableSet A
  · rw [ciSup_pos hA]
    rw [measureReal_def, Measure.map_apply hf hA, ← measureReal_def,
      measureReal_def (ν.map _), Measure.map_apply hf hA, ← measureReal_def]
    exact abs_measureReal_sub_le_probTvDist μ ν (MeasurableSet.of_discrete)
  · exact (hA (MeasurableSet.of_discrete)).elim

/-- Self-reducibility prefixes of `truncCliqueCover P Λ s hne` are preimages of those of `Λ`. -/
theorem selfReducibilityPrefix_truncCliqueCover (P : PolymerModel C) {m : ℕ}
    (Λ : CliqueCover P m) (s : SizeFunction C) {k : ℝ} (hne : (truncSet s Set.univ k).Nonempty)
    (j : ℕ) :
    selfReducibilityPrefix (truncCliqueCover P Λ s hne) j =
      Subtype.val ⁻¹' selfReducibilityPrefix Λ j := by
  ext γ
  simp only [selfReducibilityPrefix_def, Set.mem_preimage, Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    split_ifs at hi ⊢ with hij
    · exact (mem_truncCliqueCover_clique ..).mp hi
    · exact hi
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    split_ifs at hi ⊢ with hij
    · exact (mem_truncCliqueCover_clique ..).mpr hi
    · exact hi

/-- Restricted partition functions of self-reducibility prefixes in `truncModel P s hne` equal
those of `P` on `truncSet s (selfReducibilityPrefix Λ j) k`. -/
theorem restrictedPartitionFunction_selfReducibilityPrefix_truncCliqueCover (P : PolymerModel C)
    {m : ℕ} (Λ : CliqueCover P m) (s : SizeFunction C) {k : ℝ}
    (hne : (truncSet s Set.univ k).Nonempty) (j : ℕ) :
    restrictedPartitionFunction (truncModel P s hne)
        (selfReducibilityPrefix (truncCliqueCover P Λ s hne) j) =
      restrictedPartitionFunction P (truncSet s (selfReducibilityPrefix Λ j) k) := by
  rw [selfReducibilityPrefix_truncCliqueCover, restrictedPartitionFunction_truncModel_eq]

/-- Restricted partition functions of self-reducibility prefixes do not increase under truncation.
-/
theorem restrictedPartitionFunction_selfReducibilityPrefix_truncCliqueCover_le (P : PolymerModel C)
    {m : ℕ} (Λ : CliqueCover P m) (s : SizeFunction C) {k : ℝ}
    (hne : (truncSet s Set.univ k).Nonempty) (j : ℕ) :
    restrictedPartitionFunction (truncModel P s hne)
        (selfReducibilityPrefix (truncCliqueCover P Λ s hne) j) ≤
      restrictedPartitionFunction P (selfReducibilityPrefix Λ j) := by
  rw [restrictedPartitionFunction_selfReducibilityPrefix_truncCliqueCover]
  exact restrictedPartitionFunction_mono P (truncSet_subset s (selfReducibilityPrefix Λ j) k)

end TruncationPreservation

end Papers.arxiv_2007_08293
