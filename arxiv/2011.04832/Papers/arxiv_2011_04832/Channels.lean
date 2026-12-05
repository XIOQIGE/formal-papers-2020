module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Govinda M. Kamath, Tavor Z. Baharav, Ilan
   Shomorony, "Adaptive Learning of Rank-One Models for Efficient Pairwise Sequence Alignment",
   arXiv:2011.04832 (v1), https://arxiv.org/abs/2011.04832. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_04832.Defs
public import PaperLib.Probability.Concentration.MatrixBernstein.HoeffdingComparison
public import PaperLib.Topology.MetricSpace.JaccardMetric

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Min-Hash, Binary Channel Models, Identifiability, and Matched Filter (`arXiv:2011.04832v1`)

Formalizes the sequence-alignment min-hash derivation (Eqs. (2)–(3) in `intro.tex`),
Z-channel (Eq. (4)) and binary symmetric channel (Eq. (8)) models (`model.tex`),
model identifiability (`model.tex`), general binary channel rank-2 mean (Appendix A in
`app_spectral.tex`), statement-discrepancy counterexamples (`README.md ## Formalization Notes`),
and matched-filter unbiasedness and Hoeffding concentration (Eq. (9), `analysis.tex`) from
`arXiv:2011.04832v1`, under standard Lean axioms.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Papers.arxiv_2011_04832

/-! ### 1. Min-Hash Collision Probability and MHAP Unbiasedness (`eq:prjk`, `eq:mhap`) -/

section MinHash

private lemma minHashValue_eq_of_isMin {U : Type*} (S : Finset U) (hS : S.Nonempty)
    {f : U → ℕ} {x : U} (hx : x ∈ S) (hmin : ∀ y ∈ S, f x ≤ f y) :
    minHashValue S hS f = f x := by
  rw [minHashValue_def]
  exact le_antisymm (Finset.min'_le _ _ (Finset.mem_image_of_mem f hx))
    (Finset.le_min' _ _ _ fun z hz ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz; exact hmin y hy)

private lemma exists_min_mem {U : Type*} (S : Finset U) (hS : S.Nonempty) (f : U → ℕ) :
    ∃ x ∈ S, minHashValue S hS f = f x ∧ ∀ y ∈ S, f x ≤ f y := by
  obtain ⟨x, hxS, hfx⟩ := Finset.mem_image.mp
    (Finset.min'_mem (S.image f) (Finset.image_nonempty.mpr hS))
  exact ⟨x, hxS, by rw [minHashValue_def, hfx],
    fun y hyS ↦ hfx ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem f hyS)⟩

lemma existsUnique_min_of_injective {U : Type*} (S : Finset U) (hS : S.Nonempty)
    {f : U → ℕ} (hf : Function.Injective f) :
    ∃! x₀, x₀ ∈ S ∧ ∀ y ∈ S, f x₀ ≤ f y := by
  obtain ⟨x₀, hx₀S, _, hmin⟩ := exists_min_mem S hS f
  exact ⟨x₀, ⟨hx₀S, hmin⟩, fun x' ⟨hx'S, hmin'⟩ ↦ hf (le_antisymm (hmin' x₀ hx₀S) (hmin x' hx'S))⟩

theorem minHashValue_eq_iff_exists_min_inter {U : Type*} [DecidableEq U]
    {A B : Finset U} (hA : A.Nonempty) (hB : B.Nonempty)
    {f : U → ℕ} (hf : Function.Injective f) :
    minHashValue A hA f = minHashValue B hB f ↔ ∃ x ∈ A ∩ B, ∀ y ∈ A ∪ B, f x ≤ f y := by
  constructor
  · intro heq
    obtain ⟨xA, hxA, hvalA, hminA⟩ := exists_min_mem A hA f
    obtain ⟨xB, hxB, hvalB, hminB⟩ := exists_min_mem B hB f
    obtain rfl : xA = xB := hf (hvalA.symm.trans (heq.trans hvalB))
    exact ⟨xA, Finset.mem_inter.mpr ⟨hxA, hxB⟩,
      fun y hy ↦ (Finset.mem_union.mp hy).elim (hminA y) (hminB y)⟩
  · rintro ⟨x, hx, hmin⟩; obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
    exact (minHashValue_eq_of_isMin A hA hxA fun y hy ↦ hmin y (Finset.mem_union_left B hy)).trans
      (minHashValue_eq_of_isMin B hB hxB fun y hy ↦ hmin y (Finset.mem_union_right A hy)).symm

private def minHashMinimizerSet {U : Type*} [Fintype U] [DecidableEq U]
    (S : Finset U) (x : U) : Finset (U ≃ Fin (Fintype.card U)) :=
  Finset.univ.filter fun σ ↦ ∀ y ∈ S, (σ x).1 ≤ (σ y).1

private lemma card_minHashMinimizerSet_eq {U : Type*} [Fintype U] [DecidableEq U]
    (S : Finset U) {x₁ x₂ : U} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) :
    (minHashMinimizerSet S x₁).card = (minHashMinimizerSet S x₂).card := by
  let e : (U ≃ Fin (Fintype.card U)) ≃ (U ≃ Fin (Fintype.card U)) :=
    { toFun := fun σ ↦ (Equiv.swap x₁ x₂).trans σ
      invFun := fun σ ↦ (Equiv.swap x₁ x₂).trans σ
      left_inv := fun σ ↦ by ext y; simp
      right_inv := fun σ ↦ by ext y; simp }
  have hswap {y : U} (hy : y ∈ S) : Equiv.swap x₁ x₂ y ∈ S := by
    rw [Equiv.swap_apply_def]; split_ifs <;> simp [*]
  refine Finset.card_bij (fun σ _ ↦ e σ) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro σ hσ; simp only [minHashMinimizerSet, Finset.mem_filter, Finset.mem_univ, true_and]
      at hσ ⊢
    exact fun y hy ↦ by simpa [e] using hσ (Equiv.swap x₁ x₂ y) (hswap hy)
  · intro τ hτ; refine ⟨e.symm τ, ?_, e.apply_symm_apply τ⟩
    simp only [minHashMinimizerSet, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    exact fun y hy ↦ by simpa [e] using hτ (Equiv.swap x₁ x₂ y) (hswap hy)

private lemma pairwiseDisjoint_minHashMinimizerSet {U : Type*} [Fintype U] [DecidableEq U]
    (S : Finset U) : Set.PairwiseDisjoint (S : Set U) (minHashMinimizerSet S) := by
  intro x₁ _ x₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
  intro σ h1 h2
  simp only [minHashMinimizerSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact hne (σ.injective (Fin.ext (le_antisymm (h1 x₂ ‹_›) (h2 x₁ ‹_›))))

/-- Equation (`eq:prjk`, `intro.tex:30`): under a uniformly distributed bijection
`π : Ω → (U ≃ Fin (Fintype.card U))`, the probability that two nonempty finite sets `A, B`
have equal min-hash values equals their Jaccard similarity `Finset.jaccardSimilarity A B`. -/
theorem prob_minHash_eq_jaccardSim {Ω U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype U] [DecidableEq U]
    {π : Ω → (U ≃ Fin (Fintype.card U))} (hπ : IsUniformFintype π μ)
    (A B : Finset U) (hA : A.Nonempty) (hB : B.Nonempty) :
    μ.real {ω | minHashValue A hA (fun x ↦ (π ω x).1) =
      minHashValue B hB (fun x ↦ (π ω x).1)} = Finset.jaccardSimilarity A B := by
  classical
  let S : Finset U := A ∪ B
  have hS : S.Nonempty := hA.mono Finset.subset_union_left
  have ⟨x₀, hx₀S⟩ := hS
  let c : ℕ := (minHashMinimizerSet S x₀).card
  have hcard : ∀ x ∈ S, (minHashMinimizerSet S x).card = c :=
    fun x hx ↦ card_minHashMinimizerSet_eq S hx hx₀S
  have huniv : S.biUnion (minHashMinimizerSet S) = Finset.univ := by
    ext σ; simp only [Finset.mem_biUnion, minHashMinimizerSet, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    obtain ⟨x, hxS, _, hmin⟩ := exists_min_mem S hS (fun u ↦ (σ u).1); exact ⟨x, hxS, hmin⟩
  have hdisj := pairwiseDisjoint_minHashMinimizerSet S
  have htotal : S.card * c = Fintype.card (U ≃ Fin (Fintype.card U)) := by
    rw [← smul_eq_mul, ← Finset.sum_const, Finset.sum_congr rfl fun x hx ↦ (hcard x hx).symm,
      ← Finset.card_biUnion hdisj, huniv, Finset.card_univ]
  have hc_pos : 0 < c := by
    by_contra hc0; have hc_eq : c = 0 := by omega
    rw [hc_eq, mul_zero] at htotal
    have : Nonempty (U ≃ Fin (Fintype.card U)) := ⟨Fintype.equivFin U⟩
    exact absurd htotal.symm Fintype.card_ne_zero
  let E : Finset (U ≃ Fin (Fintype.card U)) := (A ∩ B).biUnion (minHashMinimizerSet S)
  have hset :
      {ω | minHashValue A hA (fun x ↦ (π ω x).1) = minHashValue B hB (fun x ↦ (π ω x).1)} =
        π ⁻¹' (E : Set (U ≃ Fin (Fintype.card U))) := by
    ext ω; rw [Set.mem_ofPred_eq, minHashValue_eq_iff_exists_min_inter hA hB
      (f := fun x ↦ (π ω x).1) (Fin.val_injective.comp (π ω).injective)]
    simp [E, S, minHashMinimizerSet]
  have hE_card : E.card = (A ∩ B).card * c := by
    rw [Finset.card_biUnion (hdisj.subset (by exact_mod_cast Finset.inter_subset_union)),
      Finset.sum_congr rfl fun x hx ↦ hcard x (Finset.inter_subset_union hx),
      Finset.sum_const, smul_eq_mul]
  rw [hset, hπ.measureReal_preimage_finset E, hE_card, ← htotal,
    Finset.jaccardSimilarity_eq_div_union hS]
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
  dsimp [S]; push_cast; field_simp [hcR]

lemma kmerSet_nonempty {α : Type*} [DecidableEq α] {k : ℕ} {s : List α}
    (hk : k ≤ s.length) : (kmerSet k s).Nonempty := by
  rw [kmerSet_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h]
  exact (Finset.nonempty_range_iff.mpr (by omega)).image _

private lemma minHashValue_subtype_eq {α : Type*} [DecidableEq α]
    (S U : Finset α) (hSU : S ⊆ U) (hS : S.Nonempty)
    (hS' : (S.subtype (· ∈ U)).Nonempty) (g : ↥U → ℕ) :
    minHashValue S hS (fun x ↦ if hx : x ∈ U then g ⟨x, hx⟩ else 0) =
      minHashValue (S.subtype (· ∈ U)) hS' g := by
  rw [minHashValue_def, minHashValue_def]; congr 1; ext n
  simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists]
  exact ⟨fun ⟨x, hxS, h⟩ ↦ ⟨x, hSU hxS, hxS, by simpa [hSU hxS] using h⟩,
    fun ⟨x, hxU, hxS, h⟩ ↦ ⟨x, hxS, by simpa [hxU] using h⟩⟩

/-- Specialization of `prob_minHash_eq_jaccardSim` to `kmerSet` inside a finite `k`-mer
universe `U : Finset (List α)` (`intro.tex:21-33`). -/
theorem prob_minHash_kmerSet_eq_jaccardSim {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [DecidableEq α] (k : ℕ) {s₀ s₁ : List α} (hk₀ : k ≤ s₀.length) (hk₁ : k ≤ s₁.length)
    (U : Finset (List α)) (hs₀ : kmerSet k s₀ ⊆ U) (hs₁ : kmerSet k s₁ ⊆ U)
    {π : Ω → (↥U ≃ Fin (Fintype.card ↥U))} (hπ : IsUniformFintype π μ) :
    μ.real {ω | minHashValue (kmerSet k s₀) (kmerSet_nonempty hk₀)
      (fun x ↦ if hx : x ∈ U then (π ω ⟨x, hx⟩).1 else 0) =
      minHashValue (kmerSet k s₁) (kmerSet_nonempty hk₁)
        (fun x ↦ if hx : x ∈ U then (π ω ⟨x, hx⟩).1 else 0)} =
      Finset.jaccardSimilarity (kmerSet k s₀) (kmerSet k s₁) := by
  let A' : Finset ↥U := (kmerSet k s₀).subtype (· ∈ U)
  let B' : Finset ↥U := (kmerSet k s₁).subtype (· ∈ U)
  have hA' : A'.Nonempty :=
    let ⟨x, hx⟩ := kmerSet_nonempty hk₀; ⟨⟨x, hs₀ hx⟩, Finset.mem_subtype.mpr hx⟩
  have hB' : B'.Nonempty :=
    let ⟨x, hx⟩ := kmerSet_nonempty hk₁; ⟨⟨x, hs₁ hx⟩, Finset.mem_subtype.mpr hx⟩
  have hset :
      {ω | minHashValue (kmerSet k s₀) (kmerSet_nonempty hk₀)
        (fun x ↦ if hx : x ∈ U then (π ω ⟨x, hx⟩).1 else 0) =
        minHashValue (kmerSet k s₁) (kmerSet_nonempty hk₁)
          (fun x ↦ if hx : x ∈ U then (π ω ⟨x, hx⟩).1 else 0)} =
      {ω | minHashValue A' hA' (fun x ↦ (π ω x).1) =
        minHashValue B' hB' (fun x ↦ (π ω x).1)} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    rw [minHashValue_subtype_eq (kmerSet k s₀) U hs₀ _ hA' (fun x ↦ (π ω x).1),
      minHashValue_subtype_eq (kmerSet k s₁) U hs₁ _ hB' (fun x ↦ (π ω x).1)]
  have hU_sub : (kmerSet k s₀ ∪ kmerSet k s₁).Nonempty :=
    (kmerSet_nonempty hk₀).mono Finset.subset_union_left
  rw [hset, prob_minHash_eq_jaccardSim hπ A' B' hA' hB',
    Finset.jaccardSimilarity_eq_div_union (hA'.mono Finset.subset_union_left),
    Finset.jaccardSimilarity_eq_div_union hU_sub,
    show A' ∩ B' = (kmerSet k s₀ ∩ kmerSet k s₁).subtype (· ∈ U) by ext x; simp [A', B'],
    show A' ∪ B' = (kmerSet k s₀ ∪ kmerSet k s₁).subtype (· ∈ U) by ext x; simp [A', B'],
    Finset.card_subtype, Finset.card_subtype,
    Finset.filter_true_of_mem fun x hx ↦ hs₀ (Finset.inter_subset_left hx),
    Finset.filter_true_of_mem fun x hx ↦ (Finset.mem_union.mp hx).elim (hs₀ ·) (hs₁ ·)]

/-- Concrete non-vacuous witness for `prob_minHash_eq_jaccardSim` on `Equiv.Perm (Fin 3)`
with `A = {0, 1}` and `B = {1, 2}` (collision probability `1 / 3`). -/
theorem minHash_jaccard_witness :
    let A : Finset (Fin 3) := {0, 1}
    let B : Finset (Fin 3) := {1, 2}
    ∃ (m : MeasurableSpace (Equiv.Perm (Fin 3))) (μ : @Measure (Equiv.Perm (Fin 3)) m),
      @IsProbabilityMeasure _ m μ ∧
      @IsUniformFintype (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)) m _
        (id : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3)) μ ∧
      μ.real {π : Equiv.Perm (Fin 3) |
        minHashValue A ⟨0, by decide⟩ (fun x ↦ (π x).1) =
        minHashValue B ⟨1, by decide⟩ (fun x ↦ (π x).1)} = 1 / 3 := by
  intro A B
  let m : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
  have : @MeasurableSingletonClass (Equiv.Perm (Fin 3)) m := ⟨fun _ ↦ trivial⟩
  obtain ⟨μ, hμ_prob, hμ_unif⟩ := @exists_isUniformFintype (Equiv.Perm (Fin 3)) _ _ m _
  refine ⟨m, μ, hμ_prob, hμ_unif,
    (@prob_minHash_eq_jaccardSim (Equiv.Perm (Fin 3)) (Fin 3) m μ _ _ id hμ_unif
      A B ⟨0, by decide⟩ ⟨1, by decide⟩).trans ?_⟩
  rw [Finset.jaccardSimilarity_eq_div_union ⟨0, by decide⟩,
    show (A ∩ B).card = 1 from by decide,
    show (A ∪ B).card = 3 from by decide]; norm_num

/-- Equation (`eq:mhap`, `intro.tex:43`): the MHAP empirical collision estimator
`mhapEstimate` is an unbiased estimator of `Finset.jaccardSimilarity A B`. -/
theorem mhapEstimate_integral_eq {Ω U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [DecidableEq U] {m : ℕ} (hm : 0 < m)
    (A B : Finset U) (hA : A.Nonempty) (hB : B.Nonempty) (h : Fin m → Ω → U → ℕ)
    (hmeas : ∀ j, MeasurableSet {ω | minHashValue A hA (h j ω) = minHashValue B hB (h j ω)})
    (hprob : ∀ j, μ.real {ω | minHashValue A hA (h j ω) = minHashValue B hB (h j ω)} =
      Finset.jaccardSimilarity A B) :
    ∫ ω, mhapEstimate A B hA hB (fun j ↦ h j ω) ∂μ = Finset.jaccardSimilarity A B := by
  let S : Fin m → Set Ω :=
    fun j ↦ {ω | minHashValue A hA (h j ω) = minHashValue B hB (h j ω)}
  have hfun : (fun ω ↦ mhapEstimate A B hA hB (fun j ↦ h j ω)) =
      fun ω ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, (S j).indicator (1 : Ω → ℝ) ω := by
    ext ω; rw [mhapEstimate_def]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hmem : minHashValue A hA (h j ω) = minHashValue B hB (h j ω) <;> simp [S, hmem]
  rw [hfun, integral_const_mul, integral_finsetSum Finset.univ
    (f := fun j ω ↦ (S j).indicator (1 : Ω → ℝ) ω)
    fun j _ ↦ (integrable_const (1 : ℝ)).indicator (hmeas j)]
  have hterm j : ∫ ω, (S j).indicator (1 : Ω → ℝ) ω ∂μ = Finset.jaccardSimilarity A B :=
    (integral_indicator_one (hmeas j)).trans (hprob j)
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hm.ne']

/-- Corollary of `mhapEstimate_integral_eq` when each hash evaluation comes from a uniformly
distributed bijection `π j` on `U`. -/
theorem mhapEstimate_integral_eq_of_isUniformFintype {Ω U : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype U] [DecidableEq U] {m : ℕ} (hm : 0 < m)
    (A B : Finset U) (hA : A.Nonempty) (hB : B.Nonempty)
    {π : Fin m → Ω → (U ≃ Fin (Fintype.card U))} (hπ : ∀ j, IsUniformFintype (π j) μ) :
    ∫ ω, mhapEstimate A B hA hB (fun j x ↦ (π j ω x).1) ∂μ =
      Finset.jaccardSimilarity A B := by
  have : Nonempty (U ≃ Fin (Fintype.card U)) := ⟨Fintype.equivFin U⟩
  have hprob : IsProbabilityMeasure μ := (hπ ⟨0, hm⟩).isProbabilityMeasure
  exact mhapEstimate_integral_eq hm A B hA hB (fun j ω x ↦ (π j ω x).1)
    (fun j ↦ (hπ j).measurable_preimage
      {σ | minHashValue A hA (fun x ↦ (σ x).1) = minHashValue B hB (fun x ↦ (σ x).1)})
    fun j ↦ prob_minHash_eq_jaccardSim (hπ j) A B hA hB

end MinHash

/-! ### 2. Z-Channel (`eq:pqmodel`), Symmetric Channel (`eq:symmetricmodel`), and Erratum 1 -/

section Channels

private lemma zero_one_mem_of_hasLaw_bernoulli {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {p : unitInterval} (hX : HasLaw X (bernoulliMeasure (1 : ℝ) 0 p) μ) :
    ∀ᵐ ω ∂μ, X ω ∈ ({0, 1} : Set ℝ) := by
  have hs : MeasurableSet (({0, 1} : Set ℝ)ᶜ) :=
    ((MeasurableSet.singleton (1 : ℝ)).insert 0).compl
  refine ae_iff.mpr ?_; change μ (X ⁻¹' ({0, 1} : Set ℝ)ᶜ) = 0
  rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable hs, hX.map_eq,
    bernoulliMeasure_apply_of_notMem_of_notMem p hs (by simp) (by simp)]

private lemma hasLaw_bernoulli_of_ae_mem_zero_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY_ae : AEMeasurable Y μ)
    (hY01 : ∀ᵐ ω ∂μ, Y ω ∈ ({0, 1} : Set ℝ))
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hE : ∫ ω, Y ω ∂μ = r) :
    HasLaw Y (bernoulliMeasure (1 : ℝ) 0 ⟨r, hr⟩) μ := by
  let S : Set Ω := hY_ae.mk Y ⁻¹' ({1} : Set ℝ)
  have hS : MeasurableSet S := hY_ae.measurable_mk (MeasurableSet.singleton 1)
  have h_ae : Y =ᵐ[μ] S.indicator (1 : Ω → ℝ) := by
    filter_upwards [hY01, hY_ae.ae_eq_mk] with ω hω hmk
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
    rcases hω with h | h
    · rw [h, Set.indicator_of_notMem (by simp [S, ← hmk, h])]
    · rw [h, Set.indicator_of_mem (by simp [S, ← hmk, h]), Pi.one_apply]
  have hS_real : μ.real S = r := by
    rw [← integral_indicator_one hS, ← integral_congr_ae h_ae, hE]
  have hlaw := hasLaw_indicator_one_bernoulliMeasure (P := μ) (M := ℝ) hS.nullMeasurableSet
  rw [show (⟨μ.real S, by simp⟩ : unitInterval) = ⟨r, hr⟩ from Subtype.ext hS_real] at hlaw
  exact hlaw.congr h_ae

private lemma mem_zero_one_of_eq {x : ℝ} (hx : x ∈ ({0, 1} : Set ℝ)) : x = 0 ∨ x = 1 := by
  simpa using hx

private lemma iIndepFun_pair_of_sum_elim {ι Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {f g : ι → Ω → ℝ} (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (h : iIndepFun (Sum.elim f g) μ) : iIndepFun (fun i ω ↦ (f i ω, g i ω)) μ := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  let m1 : ι → MeasurableSpace Ω := fun i ↦ MeasurableSpace.comap (f i) inferInstance
  let m2 : ι → MeasurableSpace Ω := fun i ↦ MeasurableSpace.comap (g i) inferInstance
  let π : ι → Set (Set Ω) := fun i ↦
    {s | ∃ A B, MeasurableSet[m1 i] A ∧ MeasurableSet[m2 i] B ∧ s = A ∩ B}
  have hpi : ∀ i, IsPiSystem (π i) := by
    rintro i _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
    exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, by ext ω; simp; tauto⟩
  have hgen : ∀ i, m1 i ⊔ m2 i = MeasurableSpace.generateFrom (π i) := fun i ↦ le_antisymm
    (sup_le (fun s hs ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨s, Set.univ, hs, MeasurableSet.univ, (Set.inter_univ s).symm⟩)
      (fun s hs ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, s, MeasurableSet.univ, hs, (Set.univ_inter s).symm⟩))
    (MeasurableSpace.generateFrom_le fun s ⟨A, B, hA, hB, hs⟩ ↦
      hs ▸ (le_sup_left (a := m1 i) (b := m2 i) _ hA).inter
        (le_sup_right (a := m1 i) (b := m2 i) _ hB))
  have hind_sets : iIndepSets π μ := by
    classical
    rw [iIndepSets_iff]; intro S s hs
    choose A B hA hB hs_eq using fun i (hi : i ∈ S) ↦ hs i hi
    let setsT : ι ⊕ ι → Set Ω := Sum.elim
      (fun i ↦ if hi : i ∈ S then A i hi else Set.univ)
      (fun i ↦ if hi : i ∈ S then B i hi else Set.univ)
    have hbi := h.iIndep.meas_biInter (S := S.disjSum S) (s := setsT) <| by
      rintro (i | i) hi
      · rw [Finset.inl_mem_disjSum] at hi
        change MeasurableSet[m1 i] (setsT (Sum.inl i)); simpa [setsT, hi] using hA i hi
      · rw [Finset.inr_mem_disjSum] at hi
        change MeasurableSet[m2 i] (setsT (Sum.inr i)); simpa [setsT, hi] using hB i hi
    have hbi_lhs : (⋂ e ∈ S.disjSum S, setsT e) = ⋂ i ∈ S, s i := by
      ext ω; simp only [Set.mem_iInter, Finset.mem_disjSum, setsT]
      refine ⟨fun hω i hi ↦ hs_eq i hi ▸
        ⟨by simpa [hi] using hω _ (Or.inl ⟨i, hi, rfl⟩),
          by simpa [hi] using hω _ (Or.inr ⟨i, hi, rfl⟩)⟩, ?_⟩
      rintro hω _ (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · simpa [hi] using (hs_eq i hi ▸ hω i hi).1
      · simpa [hi] using (hs_eq i hi ▸ hω i hi).2
    have hbi_rhs : (∏ e ∈ S.disjSum S, μ (setsT e)) = ∏ i ∈ S, μ (s i) := by
      rw [Finset.prod_disjSum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hp := h.indepFun (i := Sum.inl i) (j := Sum.inr i) (by simp)
      simpa [setsT, hi, hs_eq i hi] using (hp.meas_inter (hA i hi) (hB i hi)).symm
    rw [← hbi_lhs, hbi, hbi_rhs]
  rw [iIndepFun_iff_iIndep]
  refine iIndep_of_iIndep_of_le
    (iIndepSets.iIndep (fun i ↦ sup_le (hf i).comap_le (hg i).comap_le) π hpi hgen hind_sets)
    fun i s ⟨U, hU, hs⟩ ↦ hs ▸ ((measurable_iff_comap_le.mpr le_rfl).mono le_sup_left le_rfl
      |>.prodMk ((measurable_iff_comap_le.mpr le_rfl).mono le_sup_right le_rfl)) hU

private lemma bernoulli_mul_integral_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B : Ω → ℝ} {p q : unitInterval}
    (hA : HasLaw A (bernoulliMeasure (1 : ℝ) 0 p) μ)
    (hB : HasLaw B (bernoulliMeasure (1 : ℝ) 0 q) μ) (hind : A ⟂ᵢ[μ] B) :
    ∫ ω, A ω ∂μ = (p : ℝ) ∧ ∫ ω, B ω ∂μ = (q : ℝ) ∧
      ∫ ω, A ω * B ω ∂μ = (p : ℝ) * (q : ℝ) ∧
      Integrable A μ ∧ Integrable B μ ∧ Integrable (fun ω ↦ A ω * B ω) μ := by
  have hintA := hA.integrable (integrable_bernoulliMeasure 1 0 _ id)
  have hintB := hB.integrable (integrable_bernoulliMeasure 1 0 _ id)
  have hEA : ∫ ω, A ω ∂μ = p := by rw [hA.integral_eq, integral_bernoulliMeasure]; simp
  have hEB : ∫ ω, B ω ∂μ = q := by rw [hB.integral_eq, integral_bernoulliMeasure]; simp
  exact ⟨hEA, hEB, by rw [IndepFun.integral_fun_mul_eq_mul_integral hind
    hA.aemeasurable.aestronglyMeasurable hB.aemeasurable.aestronglyMeasurable, hEA, hEB],
    hintA, hintB, IndepFun.integrable_mul hind hintA hintB⟩

/-- Z-channel / OR-model (`eq:pqmodel`, `intro.tex:56-72`, `model.tex:55-69`):
if `A ~ Ber(p)` and `B ~ Ber(q)` are independent, then `Y = max A B` has `Ber(p + q - p q)` law
and expectation `p + q - p q = (1 - p)(q - 1) + 1`, and `X = Y - 1` has expectation
`(1 - p)(q - 1)`. -/
theorem zChannel_or_ae_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B : Ω → ℝ} {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hA : HasLaw A (bernoulliMeasure (1 : ℝ) 0 ⟨p, hp⟩) μ)
    (hB : HasLaw B (bernoulliMeasure (1 : ℝ) 0 ⟨q, hq⟩) μ) :
    (fun ω ↦ max (A ω) (B ω)) =ᵐ[μ] (fun ω ↦ A ω + B ω - A ω * B ω) := by
  filter_upwards [zero_one_mem_of_hasLaw_bernoulli hA, zero_one_mem_of_hasLaw_bernoulli hB] with
    ω hAω hBω
  rcases mem_zero_one_of_eq hAω with hA | hA <;>
    rcases mem_zero_one_of_eq hBω with hB | hB <;> simp [hA, hB]

theorem zChannel_hasLaw_or {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : Ω → ℝ} {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hA : HasLaw A (bernoulliMeasure (1 : ℝ) 0 ⟨p, hp⟩) μ)
    (hB : HasLaw B (bernoulliMeasure (1 : ℝ) 0 ⟨q, hq⟩) μ) (hind : A ⟂ᵢ[μ] B) :
    ∃ hmem : p + q - p * q ∈ Set.Icc (0 : ℝ) 1,
      HasLaw (fun ω ↦ max (A ω) (B ω))
        (bernoulliMeasure (1 : ℝ) 0 ⟨p + q - p * q, hmem⟩) μ := by
  have hmem : p + q - p * q ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hp.1, hp.2, hq.1, hq.2], by nlinarith [hp.1, hp.2, hq.1, hq.2]⟩
  refine ⟨hmem, ?_⟩
  obtain ⟨hEA, hEB, hEAB, hintA, hintB, hintAB⟩ := bernoulli_mul_integral_eq hA hB hind
  have hY01 : ∀ᵐ ω ∂μ, max (A ω) (B ω) ∈ ({0, 1} : Set ℝ) := by
    filter_upwards [zero_one_mem_of_hasLaw_bernoulli hA, zero_one_mem_of_hasLaw_bernoulli hB] with
      ω hAω hBω
    rcases mem_zero_one_of_eq hAω with hA | hA <;>
      rcases mem_zero_one_of_eq hBω with hB | hB <;> simp [hA, hB]
  have hint_sum : Integrable (fun ω ↦ A ω + B ω) μ := hintA.add hintB
  have hE : ∫ ω, max (A ω) (B ω) ∂μ = p + q - p * q := by
    rw [integral_congr_ae (zChannel_or_ae_eq hp hq hA hB),
      integral_sub hint_sum hintAB, integral_add hintA hintB, hEA, hEB, hEAB]
  exact hasLaw_bernoulli_of_ae_mem_zero_one
    (continuous_max.measurable.comp_aemeasurable (hA.aemeasurable.prodMk hB.aemeasurable))
    hY01 hmem hE

theorem zChannel_integral_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : Ω → ℝ} {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hA : HasLaw A (bernoulliMeasure (1 : ℝ) 0 ⟨p, hp⟩) μ)
    (hB : HasLaw B (bernoulliMeasure (1 : ℝ) 0 ⟨q, hq⟩) μ) (hind : A ⟂ᵢ[μ] B) :
    ∫ ω, max (A ω) (B ω) ∂μ = p + q - p * q ∧
      ∫ ω, max (A ω) (B ω) ∂μ = (1 - p) * (q - 1) + 1 ∧
      ∫ ω, (max (A ω) (B ω) - 1) ∂μ = (1 - p) * (q - 1) := by
  obtain ⟨_, hlaw⟩ := zChannel_hasLaw_or hp hq hA hB hind
  have hint := hlaw.integrable (integrable_bernoulliMeasure 1 0 _ id)
  have hE : ∫ ω, max (A ω) (B ω) ∂μ = p + q - p * q := by
    rw [hlaw.integral_eq, integral_bernoulliMeasure]; simp
  refine ⟨hE, by rw [hE]; ring, ?_⟩
  rw [integral_sub hint (integrable_const (1 : ℝ)), integral_const, smul_eq_mul,
    probReal_univ, one_mul, hE]; ring

/-- Sign-flipped Z-channel `X' = 1 - max A B` gives a genuine `IsRankOneBernoulliModel`
with parameters `1 - p` and `1 - q`. -/
theorem zChannel_flip_isRankOneBernoulliModel {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : Fin n → ℝ} {q : Fin m → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ j, q j ∈ Set.Icc (0 : ℝ) 1)
    {A B : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hA_meas : ∀ i j, Measurable (fun ω ↦ A ω i j))
    (hB_meas : ∀ i j, Measurable (fun ω ↦ B ω i j))
    (hA_law : ∀ i j, HasLaw (fun ω ↦ A ω i j) (bernoulliMeasure (1 : ℝ) 0 ⟨p i, hp i⟩) μ)
    (hB_law : ∀ i j, HasLaw (fun ω ↦ B ω i j) (bernoulliMeasure (1 : ℝ) 0 ⟨q j, hq j⟩) μ)
    (hind : iIndepFun (Sum.elim (fun (k : Fin n × Fin m) ω ↦ A ω k.1 k.2)
      (fun (k : Fin n × Fin m) ω ↦ B ω k.1 k.2)) μ) :
    IsRankOneBernoulliModel n m μ (fun i ↦ 1 - p i) (fun j ↦ 1 - q j)
      (fun ω ↦ Matrix.of fun i j ↦ 1 - max (A ω i j) (B ω i j)) := by
  rw [isRankOneBernoulliModel_def]
  refine ⟨inferInstance, fun i j ↦ measurable_const.sub ((hA_meas i j).max (hB_meas i j)),
    (iIndepFun_pair_of_sum_elim (fun (k : Fin n × Fin m) ↦ hA_meas k.1 k.2)
      (fun (k : Fin n × Fin m) ↦ hB_meas k.1 k.2) hind).comp
      (fun _ z ↦ 1 - max z.1 z.2) (fun _ ↦ measurable_const.sub continuous_max.measurable),
    fun i j ↦ ?_⟩
  have hmem : (1 - p i) * (1 - q j) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [(hp i).1, (hp i).2, (hq j).1, (hq j).2],
      by nlinarith [(hp i).1, (hp i).2, (hq j).1, (hq j).2]⟩
  obtain ⟨_, hY_law⟩ := zChannel_hasLaw_or (hp i) (hq j) (hA_law i j) (hB_law i j)
    (hind.indepFun (i := Sum.inl (i, j)) (j := Sum.inr (i, j)) (by simp))
  have hEY : ∫ ω, max (A ω i j) (B ω i j) ∂μ = p i + q j - p i * q j := by
    rw [hY_law.integral_eq, integral_bernoulliMeasure]; simp
  have hX01 : ∀ᵐ ω ∂μ, 1 - max (A ω i j) (B ω i j) ∈ ({0, 1} : Set ℝ) := by
    filter_upwards [zero_one_mem_of_hasLaw_bernoulli hY_law] with ω hω
    rcases mem_zero_one_of_eq hω with h | h <;> simp [h]
  have hEX : ∫ ω, (1 - max (A ω i j) (B ω i j)) ∂μ = (1 - p i) * (1 - q j) := by
    rw [integral_sub (integrable_const (1 : ℝ))
      (hY_law.integrable (integrable_bernoulliMeasure 1 0 _ id)), integral_const, smul_eq_mul,
      probReal_univ, one_mul, hEY]; ring
  exact ⟨hmem, hasLaw_bernoulli_of_ae_mem_zero_one
    (measurable_const.sub ((hA_meas i j).max (hB_meas i j))).aemeasurable hX01 hmem hEX⟩

/-- Erratum 1 counterexample (`model.tex:68`): for `n = m = 1`, `p 0 = 1/2`, `q 0 = 1/2`,
`E[Y_{0,0} - 1] = -1/4 ≠ 1/4 = (1 - p 0) * (1 - q 0)`. -/
theorem zChannel_erratum_counterexample :
    let p : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let q : Fin 1 → ℝ := fun _ ↦ 1 / 2
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (A B : Ω → Matrix (Fin 1) (Fin 1) ℝ),
      IsProbabilityMeasure μ ∧
      (∀ i j, Measurable (fun ω ↦ A ω i j)) ∧ (∀ i j, Measurable (fun ω ↦ B ω i j)) ∧
      (∀ i j, HasLaw (fun ω ↦ A ω i j) (bernoulliMeasure (1 : ℝ) 0 ⟨p i, by norm_num⟩) μ) ∧
      (∀ i j, HasLaw (fun ω ↦ B ω i j) (bernoulliMeasure (1 : ℝ) 0 ⟨q j, by norm_num⟩) μ) ∧
      (∀ i j, (fun ω ↦ A ω i j) ⟂ᵢ[μ] (fun ω ↦ B ω i j)) ∧
      ∫ ω, (max (A ω 0 0) (B ω 0 0) - 1) ∂μ = -1 / 4 ∧
      ∫ ω, (max (A ω 0 0) (B ω 0 0) - 1) ∂μ ≠ (1 - p 0) * (1 - q 0) := by
  intro p q
  let ν : Measure ℝ := bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num⟩
  let μ : Measure (ℝ × ℝ) := ν.prod ν
  let A : ℝ × ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun ω ↦ Matrix.of fun _ _ ↦ ω.1
  let B : ℝ × ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun ω ↦ Matrix.of fun _ _ ↦ ω.2
  have hA_law : ∀ i j, HasLaw (fun ω ↦ A ω i j) ν μ := fun _ _ ↦ measurePreserving_fst.hasLaw
  have hB_law : ∀ i j, HasLaw (fun ω ↦ B ω i j) ν μ := fun _ _ ↦ measurePreserving_snd.hasLaw
  have hind : ∀ i j, (fun ω ↦ A ω i j) ⟂ᵢ[μ] (fun ω ↦ B ω i j) :=
    fun _ _ ↦ indepFun_prod measurable_id measurable_id
  have hz := (zChannel_integral_eq (p := p 0) (q := q 0) (by norm_num) (by norm_num)
    (hA_law 0 0) (hB_law 0 0) (hind 0 0)).2.2
  exact ⟨ℝ × ℝ, inferInstance, μ, A, B, inferInstance,
    fun _ _ ↦ measurable_fst, fun _ _ ↦ measurable_snd, hA_law, hB_law, hind,
    by rw [hz]; norm_num [p, q], by rw [hz]; norm_num [p, q]⟩

/-- Binary Symmetric Channel (`eq:symmetricmodel`, `model.tex:74-91`): for independent
`A ~ Ber(p)` and `B ~ Ber(q)`, the XOR `Y = A + B - 2 A B` follows `Ber(p + q - 2 p q)`
and `X = Y - 1 / 2` satisfies `E[X] = (p - 1 / 2) * (1 - 2 * q)`. -/
theorem bsc_hasLaw_xor {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : Ω → ℝ} {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hA : HasLaw A (bernoulliMeasure (1 : ℝ) 0 ⟨p, hp⟩) μ)
    (hB : HasLaw B (bernoulliMeasure (1 : ℝ) 0 ⟨q, hq⟩) μ) (hind : A ⟂ᵢ[μ] B) :
    ∃ hmem : p + q - 2 * p * q ∈ Set.Icc (0 : ℝ) 1,
      HasLaw (fun ω ↦ A ω + B ω - 2 * (A ω * B ω))
        (bernoulliMeasure (1 : ℝ) 0 ⟨p + q - 2 * p * q, hmem⟩) μ := by
  have hmem : p + q - 2 * p * q ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hp.1, hp.2, hq.1, hq.2], by nlinarith [hp.1, hp.2, hq.1, hq.2]⟩
  refine ⟨hmem, ?_⟩
  obtain ⟨hEA, hEB, hEAB, hintA, hintB, hintAB⟩ := bernoulli_mul_integral_eq hA hB hind
  have hY_ae : AEMeasurable (fun ω ↦ A ω + B ω - 2 * (A ω * B ω)) μ :=
    (hA.aemeasurable.add hB.aemeasurable).sub
      (aemeasurable_const.mul (hA.aemeasurable.mul hB.aemeasurable))
  have hY01 : ∀ᵐ ω ∂μ, A ω + B ω - 2 * (A ω * B ω) ∈ ({0, 1} : Set ℝ) := by
    filter_upwards [zero_one_mem_of_hasLaw_bernoulli hA, zero_one_mem_of_hasLaw_bernoulli hB] with
      ω hAω hBω
    rcases mem_zero_one_of_eq hAω with hA | hA <;>
      rcases mem_zero_one_of_eq hBω with hB | hB <;> simp [hA, hB]; norm_num
  have hint_sum : Integrable (fun ω ↦ A ω + B ω) μ := hintA.add hintB
  have hint_two : Integrable (fun ω ↦ 2 * (A ω * B ω)) μ := hintAB.const_mul 2
  have hE : ∫ ω, (A ω + B ω - 2 * (A ω * B ω)) ∂μ = p + q - 2 * p * q := by
    rw [integral_sub hint_sum hint_two, integral_add hintA hintB,
      integral_const_mul, hEA, hEB, hEAB]; ring
  exact hasLaw_bernoulli_of_ae_mem_zero_one hY_ae hY01 hmem hE

theorem bsc_integral_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : Ω → ℝ} {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hA : HasLaw A (bernoulliMeasure (1 : ℝ) 0 ⟨p, hp⟩) μ)
    (hB : HasLaw B (bernoulliMeasure (1 : ℝ) 0 ⟨q, hq⟩) μ) (hind : A ⟂ᵢ[μ] B) :
    ∫ ω, (A ω + B ω - 2 * (A ω * B ω) - 1 / 2) ∂μ = (p - 1 / 2) * (1 - 2 * q) ∧
      p + q - 2 * p * q = 1 / 2 + (2 * p - 1) * (1 - 2 * q) / 2 := by
  obtain ⟨_, hlaw⟩ := bsc_hasLaw_xor hp hq hA hB hind
  have hE : ∫ ω, (A ω + B ω - 2 * (A ω * B ω)) ∂μ = p + q - 2 * p * q := by
    rw [hlaw.integral_eq, integral_bernoulliMeasure]; simp
  refine ⟨?_, by ring⟩
  rw [integral_sub (hlaw.integrable (integrable_bernoulliMeasure 1 0 _ id))
    (integrable_const (1 / 2 : ℝ)), integral_const, smul_eq_mul, probReal_univ, one_mul, hE]
  ring

end Channels

/-! ### 3. Model Identifiability (`model.tex:100-117`) -/

section Identifiability

theorem isRankOneBernoulliModel_smul {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u : Fin n → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hX : IsRankOneBernoulliModel n m μ u v X) {α : ℝ} (hα : α ≠ 0) :
    IsRankOneBernoulliModel n m μ (α • u) (α⁻¹ • v) X := by
  rw [isRankOneBernoulliModel_def]
  refine ⟨hX.isProbabilityMeasure, hX.measurable_entry, hX.iIndepFun, fun i j ↦ ?_⟩
  have hprod : (α • u) i * (α⁻¹ • v) j = u i * v j := by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, mul_left_comm (u i), ← mul_assoc, mul_inv_cancel₀ hα, one_mul]
  obtain ⟨huv, hlaw⟩ := hX.hasLaw_entry i j
  refine ⟨hprod ▸ huv, ?_⟩
  convert hlaw using 2; exact Subtype.ext hprod

/-- If two rank-one factorizations agree entrywise (`u i * v j = u' i * v' j`), `u ≠ 0`,
`v, v' ≥ 0`, and `∑ j, v j ^ 2 = ∑ j, v' j ^ 2`, then `v' = v`. -/
theorem rankOne_v_eq_of_normSq_eq {n m : ℕ} {u u' : Fin n → ℝ} {v v' : Fin m → ℝ}
    (hprod : ∀ i j, u i * v j = u' i * v' j) (hu : ∃ i, u i ≠ 0)
    (hv_nn : ∀ j, 0 ≤ v j) (hv'_nn : ∀ j, 0 ≤ v' j)
    (hnorm : ∑ j : Fin m, v j ^ 2 = ∑ j : Fin m, v' j ^ 2) : v' = v := by
  obtain ⟨i₀, hi₀⟩ := hu
  by_cases hnorm0 : ∑ j : Fin m, v j ^ 2 = 0
  · have hz {w : Fin m → ℝ} (hw : ∑ j, w j ^ 2 = 0) (j : Fin m) : w j = 0 := sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (w k)).mp hw j (Finset.mem_univ j))
    ext j; rw [hz hnorm0 j, hz (hnorm.symm.trans hnorm0) j]
  · have hu'i₀ : u' i₀ ≠ 0 := fun h0 ↦ hnorm0 (Finset.sum_eq_zero fun j _ ↦ by
      simp [(mul_eq_zero.mp (by simpa [h0] using hprod i₀ j)).resolve_left hi₀])
    let c : ℝ := u i₀ / u' i₀
    have hv'_eq : ∀ j, v' j = c * v j := fun j ↦ by
      dsimp [c]; rw [div_mul_eq_mul_div, eq_div_iff hu'i₀]; linarith [hprod i₀ j]
    have hsum_sq : ∑ j : Fin m, v' j ^ 2 = c ^ 2 * ∑ j : Fin m, v j ^ 2 := by
      simp_rw [hv'_eq, mul_pow, ← Finset.mul_sum]
    have hc_sq : c ^ 2 = 1 := mul_right_cancel₀ hnorm0 (by rw [one_mul, ← hsum_sq, hnorm])
    obtain ⟨j₀, hj₀_pos⟩ : ∃ j₀, 0 < v j₀ := by
      by_contra hnone; push Not at hnone
      exact hnorm0 (Finset.sum_eq_zero fun j _ ↦ by simp [le_antisymm (hnone j) (hv_nn j)])
    have hc_nn : 0 ≤ c :=
      nonneg_of_mul_nonneg_left (by simpa [hv'_eq j₀] using hv'_nn j₀) hj₀_pos
    have hc1 : c = 1 := (sq_eq_one_iff.mp hc_sq).elim id fun h ↦ by linarith
    ext j; rw [hv'_eq j, hc1, one_mul]

/-- Model identifiability (`model.tex:100-117`): when `v` has nonzero norm, knowing `‖v‖`
together with nonnegativity of `v, v'` uniquely identifies both `v' = v` and `u' = u`. -/
theorem rankOne_identifiable_of_normSq_eq {n m : ℕ} {u u' : Fin n → ℝ} {v v' : Fin m → ℝ}
    (hprod : ∀ i j, u i * v j = u' i * v' j) (hu : ∃ i, u i ≠ 0) (hv : ∃ j, v j ≠ 0)
    (hv_nn : ∀ j, 0 ≤ v j) (hv'_nn : ∀ j, 0 ≤ v' j)
    (hnorm : ∑ j : Fin m, v j ^ 2 = ∑ j : Fin m, v' j ^ 2) : v' = v ∧ u' = u := by
  have hv_eq := rankOne_v_eq_of_normSq_eq hprod hu hv_nn hv'_nn hnorm
  obtain ⟨j₀, hj₀⟩ := hv
  exact ⟨hv_eq, funext fun i ↦ (mul_right_cancel₀ hj₀ (hv_eq ▸ hprod i j₀)).symm⟩

end Identifiability

/-! ### 4. General Binary Channel Rank-2 Model (`app:rank2`) and Erratum 2 -/

section RankTwo

/-- Probabilistic general binary channel `BC(q₀, q₁)` (`fig:channels`(c), `app_spectral.tex`):
if input `A ~ Ber(p)` is independent of `(E₀, E₁)` with `E₀ ~ Ber(q₀)` (`0 → 1`) and
`E₁ ~ Ber(q₁)` (`1 → 0`), then `Y = A * (1 - E₁) + (1 - A) * E₀` follows
`Ber(p * (1 - q₁) + (1 - p) * q₀)`. -/
theorem generalBinaryChannel_hasLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A E₀ E₁ : Ω → ℝ} {p q₀ q₁ : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq₀ : q₀ ∈ Set.Icc (0 : ℝ) 1) (hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1)
    (hA : HasLaw A (bernoulliMeasure (1 : ℝ) 0 ⟨p, hp⟩) μ)
    (hE₀ : HasLaw E₀ (bernoulliMeasure (1 : ℝ) 0 ⟨q₀, hq₀⟩) μ)
    (hE₁ : HasLaw E₁ (bernoulliMeasure (1 : ℝ) 0 ⟨q₁, hq₁⟩) μ)
    (hind : A ⟂ᵢ[μ] (fun ω ↦ (E₀ ω, E₁ ω))) :
    ∃ hmem : p * (1 - q₁) + (1 - p) * q₀ ∈ Set.Icc (0 : ℝ) 1,
      HasLaw (fun ω ↦ A ω * (1 - E₁ ω) + (1 - A ω) * E₀ ω)
        (bernoulliMeasure (1 : ℝ) 0 ⟨p * (1 - q₁) + (1 - p) * q₀, hmem⟩) μ := by
  have hmem : p * (1 - q₁) + (1 - p) * q₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hp.1, hp.2, hq₀.1, hq₀.2, hq₁.1, hq₁.2],
      by nlinarith [hp.1, hp.2, hq₀.1, hq₀.2, hq₁.1, hq₁.2]⟩
  refine ⟨hmem, ?_⟩
  let Y : Ω → ℝ := fun ω ↦ A ω * (1 - E₁ ω) + (1 - A ω) * E₀ ω
  have hY_ae : AEMeasurable Y μ :=
    (hA.aemeasurable.mul (aemeasurable_const.sub hE₁.aemeasurable)).add
      ((aemeasurable_const.sub hA.aemeasurable).mul hE₀.aemeasurable)
  have hY01 : ∀ᵐ ω ∂μ, Y ω ∈ ({0, 1} : Set ℝ) := by
    filter_upwards [zero_one_mem_of_hasLaw_bernoulli hA, zero_one_mem_of_hasLaw_bernoulli hE₀,
      zero_one_mem_of_hasLaw_bernoulli hE₁] with ω hAω hE₀ω hE₁ω
    rcases mem_zero_one_of_eq hAω with hA | hA <;>
      rcases mem_zero_one_of_eq hE₀ω with h0 | h0 <;>
      rcases mem_zero_one_of_eq hE₁ω with h1 | h1 <;> simp [Y, hA, h0, h1]
  obtain ⟨hEA, hEE₀, hEAE₀, hintA, hintE₀, hintAE₀⟩ :=
    bernoulli_mul_integral_eq hA hE₀ (hind.comp measurable_id measurable_fst)
  obtain ⟨_, _, hEAE₁, _, _, hintAE₁⟩ :=
    bernoulli_mul_integral_eq hA hE₁ (hind.comp measurable_id measurable_snd)
  have hsub1 : Integrable (fun ω ↦ A ω - A ω * E₁ ω) μ := hintA.sub hintAE₁
  have hsub2 : Integrable (fun ω ↦ E₀ ω - A ω * E₀ ω) μ := hintE₀.sub hintAE₀
  have hY_eq : Y = fun ω ↦ (A ω - A ω * E₁ ω) + (E₀ ω - A ω * E₀ ω) := by
    ext ω; dsimp [Y]; ring
  have hEY : ∫ ω, Y ω ∂μ = p * (1 - q₁) + (1 - p) * q₀ := by
    rw [hY_eq, integral_add hsub1 hsub2, integral_sub hintA hintAE₁,
      integral_sub hintE₀ hintAE₀, hEA, hEE₀, hEAE₀, hEAE₁]; ring
  exact hasLaw_bernoulli_of_ae_mem_zero_one hY_ae hY01 hmem hEY

theorem generalBinaryChannel_integral_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A E₀ E₁ : Ω → ℝ} {p q₀ q₁ : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq₀ : q₀ ∈ Set.Icc (0 : ℝ) 1) (hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1)
    (hA : HasLaw A (bernoulliMeasure (1 : ℝ) 0 ⟨p, hp⟩) μ)
    (hE₀ : HasLaw E₀ (bernoulliMeasure (1 : ℝ) 0 ⟨q₀, hq₀⟩) μ)
    (hE₁ : HasLaw E₁ (bernoulliMeasure (1 : ℝ) 0 ⟨q₁, hq₁⟩) μ)
    (hind : A ⟂ᵢ[μ] (fun ω ↦ (E₀ ω, E₁ ω))) :
    ∫ ω, (A ω * (1 - E₁ ω) + (1 - A ω) * E₀ ω) ∂μ = p * (1 - q₁) + (1 - p) * q₀ := by
  obtain ⟨_, hlaw⟩ := generalBinaryChannel_hasLaw hp hq₀ hq₁ hA hE₀ hE₁ hind
  rw [hlaw.integral_eq, integral_bernoulliMeasure]; simp

/-- General binary channel mean matrix factorization (`app:rank2`, `app_spectral.tex:15-20`). -/
theorem generalBinaryChannel_meanMatrix_eq {n m : ℕ} (p : Fin n → ℝ) (q₀ q₁ : Fin m → ℝ) :
    Matrix.of (fun i j ↦ p i * (1 - q₁ j) + (1 - p i) * q₀ j) =
      Matrix.vecMulVec p (fun j ↦ 1 - q₁ j) + Matrix.vecMulVec (fun i ↦ 1 - p i) q₀ := by
  ext i j; simp [Matrix.vecMulVec]

theorem generalBinaryChannel_meanMatrix_rank_le {n m : ℕ} (p : Fin n → ℝ) (q₀ q₁ : Fin m → ℝ) :
    (Matrix.of (fun i j ↦ p i * (1 - q₁ j) + (1 - p i) * q₀ j)).rank ≤ 2 := by
  rw [generalBinaryChannel_meanMatrix_eq]
  exact (Matrix.rank_add_le _ _).trans (add_le_add
    (Matrix.rank_vecMulVec_le p (fun j ↦ 1 - q₁ j))
    (Matrix.rank_vecMulVec_le (fun i ↦ 1 - p i) q₀))

/-- Erratum 2 counterexample (`app_spectral.tex:17`): for `n = m = 1`, `p 0 = 3/4`,
`q₀ 0 = 1/2` (`P(0 → 1)`), and `q₁ 0 = 0` (`P(1 → 0)`), the true mean is `7/8`, whereas the
swapped formula printed in `app_spectral.tex:17` evaluates to `3/8`. -/
theorem generalBinaryChannel_erratum_counterexample :
    let p : Fin 1 → ℝ := fun _ ↦ 3 / 4
    let q₀ : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let q₁ : Fin 1 → ℝ := fun _ ↦ 0
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (A E₀ E₁ : Ω → ℝ),
      IsProbabilityMeasure μ ∧ Measurable A ∧ Measurable E₀ ∧ Measurable E₁ ∧
      HasLaw A (bernoulliMeasure (1 : ℝ) 0 ⟨p 0, by norm_num⟩) μ ∧
      HasLaw E₀ (bernoulliMeasure (1 : ℝ) 0 ⟨q₀ 0, by norm_num⟩) μ ∧
      HasLaw E₁ (bernoulliMeasure (1 : ℝ) 0 ⟨q₁ 0, by norm_num⟩) μ ∧
      A ⟂ᵢ[μ] (fun ω ↦ (E₀ ω, E₁ ω)) ∧
      ∫ ω, (A ω * (1 - E₁ ω) + (1 - A ω) * E₀ ω) ∂μ = 7 / 8 ∧
      ∫ ω, (A ω * (1 - E₁ ω) + (1 - A ω) * E₀ ω) ∂μ ≠
        p 0 * (1 - q₀ 0) + (1 - p 0) * q₁ 0 := by
  intro p q₀ q₁
  let νA := bernoulliMeasure (1 : ℝ) 0 ⟨3 / 4, by norm_num⟩
  let ν₀ := bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num⟩
  let ν₁ := bernoulliMeasure (1 : ℝ) 0 ⟨0, by norm_num⟩
  let μ : Measure (ℝ × (ℝ × ℝ)) := νA.prod (ν₀.prod ν₁)
  let A : ℝ × (ℝ × ℝ) → ℝ := Prod.fst
  let E₀ : ℝ × (ℝ × ℝ) → ℝ := fun ω ↦ ω.2.1
  let E₁ : ℝ × (ℝ × ℝ) → ℝ := fun ω ↦ ω.2.2
  have hA : HasLaw A νA μ := measurePreserving_fst.hasLaw
  have hE₀ : HasLaw E₀ ν₀ μ := (measurePreserving_fst.comp measurePreserving_snd).hasLaw
  have hE₁ : HasLaw E₁ ν₁ μ := (measurePreserving_snd.comp measurePreserving_snd).hasLaw
  have hind : A ⟂ᵢ[μ] (fun ω ↦ (E₀ ω, E₁ ω)) := indepFun_prod measurable_id measurable_id
  have hE := generalBinaryChannel_integral_eq (p := p 0) (q₀ := q₀ 0) (q₁ := q₁ 0)
    (by norm_num) (by norm_num) (by norm_num) hA hE₀ hE₁ hind
  refine ⟨ℝ × (ℝ × ℝ), inferInstance, μ, A, E₀, E₁, inferInstance,
    measurable_fst, measurable_fst.comp measurable_snd, measurable_snd.comp measurable_snd,
    hA, hE₀, hE₁, hind, by rw [hE]; norm_num [p, q₀, q₁], by rw [hE]; norm_num [p, q₀, q₁]⟩

end RankTwo

/-! ### 5. Matched Filter Unbiasedness and Concentration (`analysis.tex:38-43`) -/

section MatchedFilter

/-- Unbiasedness of the matched filter (`analysis.tex:38-43`). -/
theorem matchedFilter_integral_eq {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Fin n → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hX : IsRankOneBernoulliModel n m μ u v X) (hv : ∑ j : Fin m, v j ^ 2 ≠ 0) (i : Fin n) :
    ∫ ω, matchedFilter (X ω) v i ∂μ = u i := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have hE j : ∫ ω, X ω i j ∂μ = u i * v j := by
    rw [(hX.hasLaw_entry i j).2.integral_eq, integral_bernoulliMeasure]; simp
  rw [show (fun ω ↦ matchedFilter (X ω) v i) =
      fun ω ↦ (∑ j : Fin m, X ω i j * v j) / (∑ j : Fin m, v j ^ 2) from
      funext fun ω ↦ matchedFilter_def _ _ _,
    integral_div, integral_finsetSum _ fun j _ ↦
      ((hX.hasLaw_entry i j).2.integrable (integrable_bernoulliMeasure 1 0 _ id)).mul_const _]
  simp_rw [integral_mul_const, hE]
  rw [show (∑ j : Fin m, u i * v j * v j) = u i * ∑ j : Fin m, v j ^ 2 from by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
    mul_div_cancel_right₀ _ hv]

/-- Hoeffding concentration for the matched filter (`analysis.tex:42-43`). -/
theorem matchedFilter_concentration {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Fin n → ℝ} {v : Fin m → ℝ} {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hX : IsRankOneBernoulliModel n m μ u v X) (hv : ∑ j : Fin m, v j ^ 2 ≠ 0) (i : Fin n)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |matchedFilter (X ω) v i - u i|} ≤
      2 * Real.exp (-2 * (∑ j : Fin m, v j ^ 2) * ε ^ 2) := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  let S : ℝ := ∑ j : Fin m, v j ^ 2
  have hS_pos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ sq_nonneg (v j)) hv.symm
  let W : Fin m → Ω → ℝ := fun j ω ↦ (v j / S) * (X ω i j - u i * v j)
  have hdiff ω : matchedFilter (X ω) v i - u i = ∑ j : Fin m, W j ω := by
    rw [matchedFilter_def]
    have hs1 : (∑ j : Fin m, v j / S * X ω i j) = (∑ j : Fin m, X ω i j * v j) / S := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hs2 : (∑ j : Fin m, v j / S * (u i * v j)) = (u i * ∑ j : Fin m, v j ^ 2) / S := by
      rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [W, mul_sub, Finset.sum_sub_distrib, hs1, hs2, S, mul_div_cancel_right₀ _ hv]
  have hind_W : iIndepFun W μ :=
    (hX.iIndepFun.precomp (g := fun j : Fin m ↦ (i, j)) fun _ _ h ↦ by simpa using h).comp
      (fun j x ↦ (v j / S) * (x - u i * v j))
      fun j ↦ measurable_const.mul (measurable_id.sub measurable_const)
  let c₀ : ℝ≥0 := (1 / 2 : ℝ≥0) ^ 2
  let c : Fin m → ℝ≥0 := fun j ↦ ⟨(v j / S) ^ 2, sq_nonneg _⟩ * c₀
  have hsubG j : HasSubgaussianMGF (W j) (c j) μ := by
    obtain ⟨_, hlaw⟩ := hX.hasLaw_entry i j
    have hmem : ∀ᵐ ω ∂μ, X ω i j ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [zero_one_mem_of_hasLaw_bernoulli hlaw] with ω hω
      rcases mem_zero_one_of_eq hω with h | h <;> simp [h]
    have hEj : μ[fun ω ↦ X ω i j] = u i * v j := by
      rw [hlaw.integral_eq, integral_bernoulliMeasure]; simp
    have hb := hasSubgaussianMGF_of_mem_Icc (hX.measurable_entry i j).aemeasurable hmem
    rw [hEj, show (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 = c₀ from by simp [c₀]] at hb
    exact hb.const_mul (v j / S)
  have hsum_c : (∑ j : Fin m, (c j : ℝ)) = 1 / (4 * S) := by
    have hc_val j : (c j : ℝ) = v j ^ 2 / S ^ 2 * (1 / 4) := by
      change (v j / S) ^ 2 * (1 / 2 : ℝ) ^ 2 = v j ^ 2 / S ^ 2 * (1 / 4); ring
    simp_rw [hc_val, ← Finset.sum_mul, ← Finset.sum_div]
    change S / S ^ 2 * (1 / 4) = 1 / (4 * S); field_simp [hS_pos.ne']
  have hexp_eq : -ε ^ 2 / (2 * ∑ j : Fin m, (c j : ℝ)) = -2 * S * ε ^ 2 := by
    rw [hsum_c]; field_simp [hS_pos.ne']; norm_num
  have hupper : μ.real {ω | ε ≤ ∑ j : Fin m, W j ω} ≤ Real.exp (-2 * S * ε ^ 2) := by
    simpa [NNReal.coe_sum, hexp_eq] using HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      hind_W (s := Finset.univ) (fun j _ ↦ hsubG j) hε
  have hlower : μ.real {ω | ε ≤ -∑ j : Fin m, W j ω} ≤ Real.exp (-2 * S * ε ^ 2) := by
    simpa [Finset.sum_neg_distrib, NNReal.coe_sum, hexp_eq] using
      HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
        (hind_W.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg)
        (s := Finset.univ) (fun j _ ↦ (hsubG j).neg) hε
  rw [show {ω | ε ≤ |matchedFilter (X ω) v i - u i|} =
      {ω | ε ≤ ∑ j : Fin m, W j ω} ∪ {ω | ε ≤ -∑ j : Fin m, W j ω} from by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, hdiff ω, le_abs', le_neg, or_comm]]
  exact (measureReal_union_le _ _).trans
    ((add_le_add hupper hlower).trans_eq (by ring))

/-- Corollary of `matchedFilter_concentration` under `IsBoundedRankOneModel` (`0 < m`). -/
theorem matchedFilter_concentration_of_bounded {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c C : ℝ} {u : Fin n → ℝ} {v : Fin m → ℝ}
    {X : Ω → Matrix (Fin n) (Fin m) ℝ}
    (hX : IsBoundedRankOneModel n m μ c C u v X) (hm : 0 < m) (i : Fin n)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |matchedFilter (X ω) v i - u i|} ≤
      2 * Real.exp (-2 * c ^ 2 * (m : ℝ) * ε ^ 2) := by
  have hsum_lb : c ^ 2 * (m : ℝ) ≤ ∑ j : Fin m, v j ^ 2 :=
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] :
      c ^ 2 * (m : ℝ) = ∑ _ : Fin m, c ^ 2).trans_le
      (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ hX.c_pos.le (hX.v_mem j).1 2)
  have hsum_ne : ∑ j : Fin m, v j ^ 2 ≠ 0 :=
    (lt_of_lt_of_le (mul_pos (sq_pos_of_pos hX.c_pos) (Nat.cast_pos.mpr hm)) hsum_lb).ne'
  exact (matchedFilter_concentration hX.isRankOne hsum_ne i hε).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hsum_lb, sq_nonneg ε]))
      (by norm_num))

end MatchedFilter

end Papers.arxiv_2011_04832
