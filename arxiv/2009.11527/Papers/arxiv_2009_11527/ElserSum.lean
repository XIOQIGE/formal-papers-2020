module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "The Elser nuclei sum
   revisited", arXiv:2009.11527 (v9), https://arxiv.org/abs/2009.11527v9, DOI:
   https://doi.org/10.46298/dmtcs.7012. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2009_11527.Defs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Order.WellFoundedSet

/-!
# Elser's Nuclei Sum, Edge-Shade Cancellation, and Multigraph Examples (`arXiv:2009.11527v9`)

This module proves the multigraph edge-shade alternating-sum theorems, pandemicity cancellation,
parity corollaries, Elser's connected-nuclei bijection and alternating sum, and the concrete
multigraph and 4-cycle examples (including the naive vertex-reachability counterexample) from
Darij Grinberg, *The Elser nuclei sum revisited* (`arXiv:2009.11527v9`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2009_11527.exists_isCompleteMatching_not_subset_shade`,
  `Papers.arxiv_2009_11527.finsum_not_subset_shade_eq_zero`,
  `Papers.arxiv_2009_11527.finsum_subset_shade_eq_zero`: relative sign-reversing matching engine
  on subsets of a finite ground set `U`.
- `Papers.arxiv_2009_11527.elser_edgeShade_not_subset_finsum`,
  `Papers.arxiv_2009_11527.elser_edgeShade_subset_finsum`,
  `Papers.arxiv_2009_11527.elser_pandemic_finsum`,
  `Papers.arxiv_2009_11527.ncard_even_pandemic_eq_ncard_odd_pandemic`,
  `Papers.arxiv_2009_11527.even_ncard_pandemic`: edge-shade and pandemic alternating sums and
  parity corollaries.
- `Papers.arxiv_2009_11527.IsNucleus.isPandemic_edgeSet`,
  `Papers.arxiv_2009_11527.IsNucleus.ext_edgeSet`,
  `Papers.arxiv_2009_11527.nucleusOfPandemic`,
  `Papers.arxiv_2009_11527.nucleusEquivPandemic`,
  `Papers.arxiv_2009_11527.elser_nucleus_finsum`: bijection between nuclei containing `v` and
  pandemic edge subsets, plus Elser's nucleus alternating sum.
- `Papers.arxiv_2009_11527.example1Graph`, `Papers.arxiv_2009_11527.example2Graph`: worked
  6-vertex multigraph and 4-cycle examples, pandemic classification, and naive all-vertex
  reachability counterexample.

## Source correspondence

- `elsersum-journal.tex` (`thm.elser-Shade0`, `thm.elser-Shade1`,
  `thm.elser0`): `elser_edgeShade_not_subset_finsum`, `elser_edgeShade_subset_finsum`,
  `elser_pandemic_finsum`, `ncard_even_pandemic_eq_ncard_odd_pandemic`, `even_ncard_pandemic`.
- `elsersum-journal.tex` (`sec.elser`, Remark on nuclei):
  `IsNucleus.isPandemic_edgeSet`, `IsNucleus.ext_edgeSet`, `nucleusOfPandemic`,
  `nucleusEquivPandemic`, `elser_nucleus_finsum`.
- `elsersum-journal.tex` (`exa.example1`, `exa.example2`):
  `example1Graph`, `edgeShade_example1Graph_e1_e2`, `edgeShade_example1Graph_e1_e2_e5`,
  `edgeShade_example1Graph_e1_e2_e3`, `isPandemic_example1Graph_e1_e2_e3_e4`,
  `edgeShade_example1Graph_e1`, `edgeShade_example1Graph_e8`, `example2Graph`,
  `isPandemic_example2Graph_iff`, `finsum_example2Graph_all_vertices_infected`.
-/

public section

namespace Papers.arxiv_2009_11527

open scoped Graph

/-! ### Relative sign-reversing matching engine and Elser's edge-shade sums -/

section ShadeMatchingEngine

variable {α : Type*}

/-- Well-ordering minimum toggle constructs a complete matching on `{F ⊆ U | ¬ G ⊆ Shade F}`
whenever toggling any `u ∈ G \ Shade F` preserves `Shade F` on subsets of `U`. -/
theorem exists_isCompleteMatching_not_subset_shade {U G : Set α} (hG : G ⊆ U)
    {Shade : Set α → Set α}
    (htog : ∀ ⦃F : Set α⦄, F ⊆ U → ∀ ⦃u : α⦄, u ∈ G → u ∉ Shade F →
      Shade (F ∪ {u}) = Shade F ∧ Shade (F \ {u}) = Shade F) :
    ∃ μ : {F : Set α | F ⊆ U ∧ ¬ G ⊆ Shade F} → {F : Set α | F ⊆ U ∧ ¬ G ⊆ Shade F},
      IsCompleteMatching {F : Set α | F ⊆ U ∧ ¬ G ⊆ Shade F} μ := by
  classical
  let 𝒜 : Set (Set α) := {F : Set α | F ⊆ U ∧ ¬ G ⊆ Shade F}
  let wf : WellFounded (WellOrderingRel (α := α)) := IsWellOrder.wf
  let ε : 𝒜 → α := fun F ↦ wf.min (G \ Shade F.1) (Set.not_subset.mp F.2.2)
  have hε_mem : ∀ F : 𝒜, ε F ∈ G \ Shade F.1 := fun F ↦
    wf.min_mem (G \ Shade F.1) (Set.not_subset.mp F.2.2)
  have hShade_union : ∀ F : 𝒜, Shade (F.1 ∪ {ε F}) = Shade F.1 := fun F ↦
    (htog F.2.1 (hε_mem F).1 (hε_mem F).2).1
  have hShade_sdiff : ∀ F : 𝒜, Shade (F.1 \ {ε F}) = Shade F.1 := fun F ↦
    (htog F.2.1 (hε_mem F).1 (hε_mem F).2).2
  let μ : 𝒜 → 𝒜 := fun F ↦
    if ε F ∈ F.1 then
      ⟨F.1 \ {ε F}, Set.sdiff_subset.trans F.2.1, fun hsub ↦ F.2.2 (hShade_sdiff F ▸ hsub)⟩
    else
      ⟨F.1 ∪ {ε F}, Set.union_subset F.2.1 (Set.singleton_subset_iff.mpr (hG (hε_mem F).1)),
        fun hsub ↦ F.2.2 (hShade_union F ▸ hsub)⟩
  have hμ_apply : ∀ G : 𝒜, (μ G).1 = if ε G ∈ G.1 then G.1 \ {ε G} else G.1 ∪ {ε G} := fun G ↦ by
    dsimp only [μ]; split_ifs <;> rfl
  have hShade_μ : ∀ F : 𝒜, Shade (μ F).1 = Shade F.1 := fun F ↦ by
    rw [hμ_apply]; split_ifs
    · exact hShade_sdiff F
    · exact hShade_union F
  have min_eq : ∀ {s₁ s₂ : Set α} (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty),
      s₁ = s₂ → wf.min s₁ h₁ = wf.min s₂ h₂ := by
    rintro s _ _ _ rfl; rfl
  have hε_μ : ∀ F : 𝒜, ε (μ F) = ε F := fun F ↦ by
    have hEq : G \ Shade (μ F).1 = G \ Shade F.1 := by rw [hShade_μ F]
    exact min_eq _ _ hEq
  refine ⟨μ, isCompleteMatching_iff.mpr ⟨isInvolution_iff_involutive.mpr fun F ↦ Subtype.ext ?_,
    fun F ↦ ?_⟩⟩
  · by_cases h : ε F ∈ F.1
    · have hμ_val : (μ F).1 = F.1 \ {ε F} := by rw [hμ_apply, ite_eq_left h]
      have hnot : ε (μ F) ∉ (μ F).1 := by rw [hε_μ F, hμ_val]; simp
      rw [hμ_apply (μ F), ite_eq_right hnot, hε_μ F, hμ_val, Set.sdiff_union_self,
        Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr h)]
    · have hμ_val : (μ F).1 = F.1 ∪ {ε F} := by rw [hμ_apply, ite_eq_right h]
      have hmem : ε (μ F) ∈ (μ F).1 := by rw [hε_μ F, hμ_val]; simp
      rw [hμ_apply (μ F), ite_eq_left hmem, hε_μ F, hμ_val]
      ext x; by_cases hxe : x = ε F <;> simp [hxe, h]
  · by_cases h : ε F ∈ F.1
    · left; refine setCovers_iff.mpr ⟨ε F, ?_, ?_⟩
      · simp [μ, h]
      · simp only [μ, h, ↓reduceIte, Set.sdiff_union_self]
        exact (Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr h)).symm
    · right; exact setCovers_iff.mpr ⟨ε F, by simp [μ, h], by simp [μ, h]⟩

/-- Relative `toFinset` alternating-sum cancellation over `{F ⊆ U | ¬ G ⊆ Shade F}`. -/
theorem sum_toFinset_not_subset_shade_eq_zero {U G : Set α} (hU : U.Finite) (hG : G ⊆ U)
    {Shade : Set α → Set α}
    (htog : ∀ ⦃F : Set α⦄, F ⊆ U → ∀ ⦃u : α⦄, u ∈ G → u ∉ Shade F →
      Shade (F ∪ {u}) = Shade F ∧ Shade (F \ {u}) = Shade F)
    (h𝒜 : {F : Set α | F ⊆ U ∧ ¬ G ⊆ Shade F}.Finite :=
      hU.powerset.subset fun _ h ↦ h.1) :
    ∑ F ∈ h𝒜.toFinset, (-1 : ℤ) ^ F.ncard = 0 := by
  obtain ⟨μ, hμ⟩ := exists_isCompleteMatching_not_subset_shade hG htog
  exact sum_toFinset_neg_one_pow_ncard_eq_zero_of_isCompleteMatching h𝒜
    (fun _ hF ↦ hU.subset hF.1) hμ

/-- Relative `finsum` cancellation over `{F ⊆ U | ¬ G ⊆ Shade F}`. -/
theorem finsum_not_subset_shade_eq_zero {U G : Set α} (hU : U.Finite) (hG : G ⊆ U)
    {Shade : Set α → Set α}
    (htog : ∀ ⦃F : Set α⦄, F ⊆ U → ∀ ⦃u : α⦄, u ∈ G → u ∉ Shade F →
      Shade (F ∪ {u}) = Shade F ∧ Shade (F \ {u}) = Shade F) :
    ∑ᶠ F ∈ {F : Set α | F ⊆ U ∧ ¬ G ⊆ Shade F}, (-1 : ℤ) ^ F.ncard = 0 := by
  have h𝒜 : {F : Set α | F ⊆ U ∧ ¬ G ⊆ Shade F}.Finite := hU.powerset.subset fun _ h ↦ h.1
  rw [finsum_mem_eq_finite_toFinset_sum _ h𝒜]
  exact sum_toFinset_not_subset_shade_eq_zero hU hG htog h𝒜

/-- Relative `toFinset` alternating-sum cancellation over `{F ⊆ U | G ⊆ Shade F}` for nonempty
finite `U`. -/
theorem sum_toFinset_subset_shade_eq_zero {U G : Set α} (hU : U.Finite) (hne : U.Nonempty)
    (hG : G ⊆ U) {Shade : Set α → Set α}
    (htog : ∀ ⦃F : Set α⦄, F ⊆ U → ∀ ⦃u : α⦄, u ∈ G → u ∉ Shade F →
      Shade (F ∪ {u}) = Shade F ∧ Shade (F \ {u}) = Shade F)
    (h𝒜 : {F : Set α | F ⊆ U ∧ G ⊆ Shade F}.Finite := hU.powerset.subset fun _ h ↦ h.1) :
    ∑ F ∈ h𝒜.toFinset, (-1 : ℤ) ^ F.ncard = 0 := by
  classical
  have h𝒜₀ : {F : Set α | F ⊆ U ∧ ¬ G ⊆ Shade F}.Finite := hU.powerset.subset fun _ h ↦ h.1
  have hdisj : Disjoint h𝒜.toFinset h𝒜₀.toFinset := by
    rw [Finset.disjoint_left]
    intro F h₁ h₂
    exact (h𝒜₀.mem_toFinset.mp h₂).2 (h𝒜.mem_toFinset.mp h₁).2
  have hunion : h𝒜.toFinset ∪ h𝒜₀.toFinset = hU.powerset.toFinset := by
    ext F; simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_powerset_iff,
      Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hFU ↦ if h : G ⊆ Shade F then Or.inl ⟨hFU, h⟩ else Or.inr ⟨hFU, h⟩⟩
  have htot := sum_toFinset_powerset_neg_one_pow_ncard_eq_zero hU hne
  rw [← hunion, Finset.sum_union hdisj,
    sum_toFinset_not_subset_shade_eq_zero hU hG htog h𝒜₀, add_zero] at htot
  exact htot

/-- Relative `finsum` cancellation over `{F ⊆ U | G ⊆ Shade F}` for nonempty finite `U`. -/
theorem finsum_subset_shade_eq_zero {U G : Set α} (hU : U.Finite) (hne : U.Nonempty) (hG : G ⊆ U)
    {Shade : Set α → Set α}
    (htog : ∀ ⦃F : Set α⦄, F ⊆ U → ∀ ⦃u : α⦄, u ∈ G → u ∉ Shade F →
      Shade (F ∪ {u}) = Shade F ∧ Shade (F \ {u}) = Shade F) :
    ∑ᶠ F ∈ {F : Set α | F ⊆ U ∧ G ⊆ Shade F}, (-1 : ℤ) ^ F.ncard = 0 := by
  have h𝒜 : {F : Set α | F ⊆ U ∧ G ⊆ Shade F}.Finite := hU.powerset.subset fun _ h ↦ h.1
  rw [finsum_mem_eq_finite_toFinset_sum _ h𝒜]
  exact sum_toFinset_subset_shade_eq_zero hU hne hG htog h𝒜

private lemma finsum_neg_one_pow_ncard_eq_even_sub_odd {𝒮 : Set (Set α)} (h𝒮 : 𝒮.Finite) :
    ∑ᶠ F ∈ 𝒮, (-1 : ℤ) ^ F.ncard =
      ({F ∈ 𝒮 | Even F.ncard}.ncard : ℤ) - ({F ∈ 𝒮 | Odd F.ncard}.ncard : ℤ) := by
  classical
  have hE : {F ∈ 𝒮 | Even F.ncard}.Finite := h𝒮.subset fun _ h ↦ h.1
  have hO : {F ∈ 𝒮 | Odd F.ncard}.Finite := h𝒮.subset fun _ h ↦ h.1
  have hdisj : Disjoint hE.toFinset hO.toFinset := by
    rw [Finset.disjoint_left]
    intro F h₁ h₂
    exact (Nat.not_odd_iff_even.mpr (hE.mem_toFinset.mp h₁).2) (hO.mem_toFinset.mp h₂).2
  have hunion : hE.toFinset ∪ hO.toFinset = h𝒮.toFinset := by
    ext F; simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hF ↦ (Nat.even_or_odd F.ncard).imp (fun he ↦ ⟨hF, he⟩) (fun ho ↦ ⟨hF, ho⟩)⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ h𝒮, ← hunion, Finset.sum_union hdisj]
  have hsumE : ∑ F ∈ hE.toFinset, (-1 : ℤ) ^ F.ncard = ({F ∈ 𝒮 | Even F.ncard}.ncard : ℤ) := by
    have hcongr : ∑ F ∈ hE.toFinset, (-1 : ℤ) ^ F.ncard = ∑ _ ∈ hE.toFinset, (1 : ℤ) :=
      Finset.sum_congr rfl fun F hF ↦ (hE.mem_toFinset.mp hF).2.neg_one_pow
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card _ hE]
  have hsumO : ∑ F ∈ hO.toFinset, (-1 : ℤ) ^ F.ncard = -({F ∈ 𝒮 | Odd F.ncard}.ncard : ℤ) := by
    have hcongr : ∑ F ∈ hO.toFinset, (-1 : ℤ) ^ F.ncard = ∑ _ ∈ hO.toFinset, (-1 : ℤ) :=
      Finset.sum_congr rfl fun F hF ↦ (hO.mem_toFinset.mp hF).2.neg_one_pow
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_neg_one, Set.ncard_eq_toFinset_card _ hO]
  rw [hsumE, hsumO, sub_eq_add_neg]

end ShadeMatchingEngine

section EdgeShadeTheorems

variable {V E : Type*} {Γ : Graph V E} {v : V}

/-- `toFinset` form of non-subset edge-shade cancellation (`G ⊈ edgeShade Γ v F`). -/
theorem elser_edgeShade_not_subset_sum (hfin : E(Γ).Finite) {G : Set E} (hG : G ⊆ E(Γ))
    (h𝒜 : {F : Set E | F ⊆ E(Γ) ∧ ¬ G ⊆ edgeShade Γ v F}.Finite :=
      hfin.powerset.subset fun _ h ↦ h.1) :
    ∑ F ∈ h𝒜.toFinset, (-1 : ℤ) ^ F.ncard = 0 :=
  sum_toFinset_not_subset_shade_eq_zero hfin hG
    (fun _ _ _ _ hu ↦ ⟨edgeShade_union_singleton_of_notMem hu,
      edgeShade_sdiff_singleton_of_notMem hu⟩) h𝒜

/-- Alternating `finsum` over `F ⊆ E(Γ)` whose edge shade does not contain `G ⊆ E(Γ)` vanishes. -/
theorem elser_edgeShade_not_subset_finsum [Finite E(Γ)] {G : Set E} (hG : G ⊆ E(Γ)) :
    ∑ᶠ F ∈ {F : Set E | F ⊆ E(Γ) ∧ ¬ G ⊆ edgeShade Γ v F}, (-1 : ℤ) ^ F.ncard = 0 :=
  finsum_not_subset_shade_eq_zero (Set.toFinite E(Γ)) hG fun _ _ _ _ hu ↦
    ⟨edgeShade_union_singleton_of_notMem hu, edgeShade_sdiff_singleton_of_notMem hu⟩

/-- `toFinset` form of subset edge-shade cancellation (`G ⊆ edgeShade Γ v F`) when `E(Γ) ≠ ∅`. -/
theorem elser_edgeShade_subset_sum (hfin : E(Γ).Finite) (hE : E(Γ).Nonempty) {G : Set E}
    (hG : G ⊆ E(Γ))
    (h𝒜 : {F : Set E | F ⊆ E(Γ) ∧ G ⊆ edgeShade Γ v F}.Finite :=
      hfin.powerset.subset fun _ h ↦ h.1) :
    ∑ F ∈ h𝒜.toFinset, (-1 : ℤ) ^ F.ncard = 0 :=
  sum_toFinset_subset_shade_eq_zero hfin hE hG
    (fun _ _ _ _ hu ↦ ⟨edgeShade_union_singleton_of_notMem hu,
      edgeShade_sdiff_singleton_of_notMem hu⟩) h𝒜

/-- When `E(Γ)` is finite and nonempty, the alternating `finsum` over `F ⊆ E(Γ)` satisfying
`G ⊆ edgeShade Γ v F` vanishes. -/
theorem elser_edgeShade_subset_finsum [Finite E(Γ)] (hE : E(Γ).Nonempty) {G : Set E}
    (hG : G ⊆ E(Γ)) :
    ∑ᶠ F ∈ {F : Set E | F ⊆ E(Γ) ∧ G ⊆ edgeShade Γ v F}, (-1 : ℤ) ^ F.ncard = 0 :=
  finsum_subset_shade_eq_zero (Set.toFinite E(Γ)) hE hG fun _ _ _ _ hu ↦
    ⟨edgeShade_union_singleton_of_notMem hu, edgeShade_sdiff_singleton_of_notMem hu⟩

/-- `toFinset` form of Elser's pandemic alternating-sum theorem on a finite multigraph. -/
theorem elser_pandemic_sum (hfin : E(Γ).Finite) (hE : E(Γ).Nonempty)
    (h𝒜 : {F : Set E | IsPandemic Γ v F}.Finite :=
      hfin.powerset.subset fun _ h ↦ (isPandemic_iff.mp h).1) :
    ∑ F ∈ h𝒜.toFinset, (-1 : ℤ) ^ F.ncard = 0 := by
  have hEq : {F : Set E | IsPandemic Γ v F} =
      {F : Set E | F ⊆ E(Γ) ∧ E(Γ) ⊆ edgeShade Γ v F} := by
    ext F; exact isPandemic_iff_edgeSet_subset_edgeShade
  have h𝒜' : {F : Set E | F ⊆ E(Γ) ∧ E(Γ) ⊆ edgeShade Γ v F}.Finite := hEq ▸ h𝒜
  have hto : h𝒜.toFinset = h𝒜'.toFinset := by
    ext F; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact isPandemic_iff_edgeSet_subset_edgeShade
  rw [hto]
  exact elser_edgeShade_subset_sum hfin hE Set.Subset.rfl h𝒜'

/-- For any finite multigraph `Γ` with `E(Γ)` nonempty, `∑_{F pandemic} (-1)^{|F|} = 0`. -/
theorem elser_pandemic_finsum [Finite E(Γ)] (hE : E(Γ).Nonempty) :
    ∑ᶠ F ∈ {F : Set E | IsPandemic Γ v F}, (-1 : ℤ) ^ F.ncard = 0 := by
  have hEq : {F : Set E | IsPandemic Γ v F} =
      {F : Set E | F ⊆ E(Γ) ∧ E(Γ) ⊆ edgeShade Γ v F} := by
    ext F; exact isPandemic_iff_edgeSet_subset_edgeShade
  rw [hEq]
  exact elser_edgeShade_subset_finsum hE Set.Subset.rfl

/-- When `E(Γ)` is finite and nonempty, there are equally many even-sized and odd-sized pandemic
subsets of `E(Γ)`. -/
theorem ncard_even_pandemic_eq_ncard_odd_pandemic [Finite E(Γ)] (hE : E(Γ).Nonempty) :
    {F : Set E | IsPandemic Γ v F ∧ Even F.ncard}.ncard =
      {F : Set E | IsPandemic Γ v F ∧ Odd F.ncard}.ncard := by
  have h𝒮 : {F : Set E | IsPandemic Γ v F}.Finite :=
    (Set.toFinite E(Γ)).powerset.subset fun _ h ↦ (isPandemic_iff.mp h).1
  have hzero := elser_pandemic_finsum (v := v) hE
  rw [finsum_neg_one_pow_ncard_eq_even_sub_odd h𝒮, sub_eq_zero] at hzero
  exact Int.ofNat.inj hzero

/-- When `E(Γ)` is finite and nonempty, the total number of pandemic subsets of `E(Γ)` is even. -/
theorem even_ncard_pandemic [Finite E(Γ)] (hE : E(Γ).Nonempty) :
    Even {F : Set E | IsPandemic Γ v F}.ncard := by
  have h𝒮 : {F : Set E | IsPandemic Γ v F}.Finite :=
    (Set.toFinite E(Γ)).powerset.subset fun _ h ↦ (isPandemic_iff.mp h).1
  have hE_fin : {F : Set E | IsPandemic Γ v F ∧ Even F.ncard}.Finite :=
    h𝒮.subset fun _ h ↦ h.1
  have hO_fin : {F : Set E | IsPandemic Γ v F ∧ Odd F.ncard}.Finite :=
    h𝒮.subset fun _ h ↦ h.1
  have hdisj : Disjoint {F : Set E | IsPandemic Γ v F ∧ Even F.ncard}
      {F : Set E | IsPandemic Γ v F ∧ Odd F.ncard} :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ (Nat.not_odd_iff_even.mpr h₁.2) h₂.2
  have hunion : {F : Set E | IsPandemic Γ v F ∧ Even F.ncard} ∪
      {F : Set E | IsPandemic Γ v F ∧ Odd F.ncard} = {F : Set E | IsPandemic Γ v F} := by
    ext F; simp only [Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hF ↦ (Nat.even_or_odd F.ncard).imp (fun he ↦ ⟨hF, he⟩) (fun ho ↦ ⟨hF, ho⟩)⟩
  rw [← hunion, Set.ncard_union_eq hdisj hE_fin hO_fin,
    ncard_even_pandemic_eq_ncard_odd_pandemic hE]
  exact ⟨_, rfl⟩

end EdgeShadeTheorems

/-! ### Elser's connected nuclei bijection and nucleus alternating sum -/

section NucleiBijection

variable {V E : Type*} {Γ : Graph V E} {v : V}

private def walkOfLE {H G : Graph V E} (hHG : H ≤ G) {x y : V} : H.Walk x y → G.Walk x y
  | .nil => .nil
  | .cons e h p => .cons e (h.mono hHG) (walkOfLE hHG p)

private lemma edges_walkOfLE {H G : Graph V E} (hHG : H ≤ G) {x y : V} (p : H.Walk x y) :
    (walkOfLE hHG p).edges = p.edges := by
  induction p with
  | nil => simp [walkOfLE]
  | cons e h p ih => simp [walkOfLE, ih]

/-- If `N` is a nucleus of `Γ` containing `v`, then `E(N)` is a pandemic subset of `E(Γ)`. -/
theorem IsNucleus.isPandemic_edgeSet {N : Graph V E} (hN : IsNucleus Γ N) (hvN : v ∈ V(N)) :
    IsPandemic Γ v E(N) := by
  rcases isNucleus_iff.mp hN with ⟨hNle, hNconn, hcover⟩
  refine isPandemic_iff.mpr ⟨hNle.edgeSet_mono, fun e he ↦ ?_⟩
  obtain ⟨w, hwN, hinc⟩ := hcover e he
  refine (hNconn.reachable hvN hwN).elim fun pN ↦ ?_
  obtain ⟨p', hp'⟩ := exists_isEdgePath_iff_exists_walk.mpr ⟨walkOfLE hNle pN, fun e' he' ↦ by
    rw [edges_walkOfLE] at he'; exact pN.edges_subset_edgeSet he'⟩
  exact edgeInfects_iff.mpr ⟨w, hinc, p', hp'⟩

private lemma vertexSet_eq_of_connected_le {N : Graph V E} (hNle : N ≤ Γ) (hNconn : N.Connected)
    (hvN : v ∈ V(N)) : V(N) = {v} ∪ {w : V | ∃ e ∈ E(N), Γ.Inc e w} := by
  ext w; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  refine ⟨fun hwN ↦ ?_, ?_⟩
  · refine (hNconn.reachable hwN hvN).elim fun q ↦ ?_
    cases q with
    | nil => exact Or.inl rfl
    | cons e hlink _ => exact Or.inr ⟨e, hlink.edge_mem, hlink.inc_left.mono hNle⟩
  · rintro (rfl | ⟨e, heN, hinc⟩)
    · exact hvN
    · exact ((hNle.inc_congr heN).mpr hinc).vertex_mem

/-- Every nucleus `N` of `Γ` containing `v` is uniquely determined by its edge set `E(N)`. -/
theorem IsNucleus.ext_edgeSet {N₁ N₂ : Graph V E} (hN₁ : IsNucleus Γ N₁) (hN₂ : IsNucleus Γ N₂)
    (hv₁ : v ∈ V(N₁)) (hv₂ : v ∈ V(N₂)) (hE : E(N₁) = E(N₂)) : N₁ = N₂ := by
  rcases isNucleus_iff.mp hN₁ with ⟨h₁le, h₁conn, _⟩
  rcases isNucleus_iff.mp hN₂ with ⟨h₂le, h₂conn, _⟩
  refine (Graph.Compatible.of_le_le h₁le h₂le).ext ?_ hE
  rw [vertexSet_eq_of_connected_le h₁le h₁conn hv₁,
    vertexSet_eq_of_connected_le h₂le h₂conn hv₂, hE]

/-- The nucleus subgraph of `Γ` containing `v` associated to a pandemic edge set `F`. -/
def nucleusOfPandemic (v : V) {F : Set E} (hF : IsPandemic Γ v F) : Graph V E where
  vertexSet := {v} ∪ {w : V | ∃ e ∈ F, Γ.Inc e w}
  IsLink e x y := e ∈ F ∧ Γ.IsLink e x y
  edgeSet := F
  isLink_symm _ _ := ⟨fun _ _ h ↦ ⟨h.1, h.2.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := h₁.2.left_eq_or_eq h₂.2
  edge_mem_iff_exists_isLink _ :=
    ⟨fun he ↦ let ⟨x, y, hl⟩ := Γ.exists_isLink_of_mem_edgeSet ((isPandemic_iff.mp hF).1 he)
      ⟨x, y, he, hl⟩, fun ⟨_, _, he, _⟩ ↦ he⟩
  left_mem_of_isLink _ _ _ h := Or.inr ⟨_, h.1, h.2.inc_left⟩

theorem nucleusOfPandemic_def (v : V) {F : Set E} (hF : IsPandemic Γ v F) :
    V(nucleusOfPandemic v hF) = {v} ∪ {w : V | ∃ e ∈ F, Γ.Inc e w} ∧
      E(nucleusOfPandemic v hF) = F ∧
      ∀ e x y, (nucleusOfPandemic v hF).IsLink e x y ↔ e ∈ F ∧ Γ.IsLink e x y := by
  exact ⟨rfl, rfl, fun _ _ _ ↦ Iff.rfl⟩

theorem mem_vertexSet_nucleusOfPandemic {v : V} {F : Set E}
    (hF : IsPandemic Γ v F) {w : V} :
    w ∈ V(nucleusOfPandemic v hF) ↔ w = v ∨ ∃ e ∈ F, Γ.Inc e w := by rfl

@[simp, grind =] theorem edgeSet_nucleusOfPandemic {v : V} {F : Set E}
    (hF : IsPandemic Γ v F) : E(nucleusOfPandemic v hF) = F := by rfl

theorem nucleusOfPandemic_isLink {v : V} {F : Set E}
    (hF : IsPandemic Γ v F) {e : E} {x y : V} :
    (nucleusOfPandemic v hF).IsLink e x y ↔ e ∈ F ∧ Γ.IsLink e x y := by rfl

/-- The root vertex `v` belongs to `V(nucleusOfPandemic v hF)`. -/
theorem root_mem_vertexSet_nucleusOfPandemic {v : V} {F : Set E}
    (hF : IsPandemic Γ v F) : v ∈ V(nucleusOfPandemic v hF) :=
  (mem_vertexSet_nucleusOfPandemic hF).mpr (Or.inl rfl)

private def liftWalkNucleus {v : V} {F : Set E} (hF : IsPandemic Γ v F) {x y : V} :
    (p : Γ.Walk x y) → (∀ e ∈ p.edges, e ∈ F) → (nucleusOfPandemic v hF).Walk x y
  | .nil, _ => .nil
  | .cons e h q, he => .cons e ((nucleusOfPandemic_isLink hF).mpr ⟨he e (by simp), h⟩)
      (liftWalkNucleus hF q fun e' he' ↦ he e' (by simp [he']))

/-- For any pandemic `F`, `nucleusOfPandemic v hF` is a nucleus of `Γ` when `v ∈ V(Γ)`. -/
theorem isNucleus_nucleusOfPandemic (hv : v ∈ V(Γ)) {F : Set E} (hF : IsPandemic Γ v F) :
    IsNucleus Γ (nucleusOfPandemic v hF) := by
  have hFpan := isPandemic_iff.mp hF
  have hle : nucleusOfPandemic v hF ≤ Γ :=
    { vertexSet_mono := fun w hw ↦ by
        rcases (mem_vertexSet_nucleusOfPandemic hF).mp hw with rfl | ⟨e, _, hinc⟩
        · exact hv
        · exact hinc.vertex_mem
      isLink_mono := fun _ _ _ h ↦ ((nucleusOfPandemic_isLink hF).mp h).2 }
  have hvN : v ∈ V(nucleusOfPandemic v hF) := root_mem_vertexSet_nucleusOfPandemic hF
  have hreach_v : ∀ w ∈ V(nucleusOfPandemic v hF), (nucleusOfPandemic v hF).Reachable v w := by
    intro w hw
    rcases (mem_vertexSet_nucleusOfPandemic hF).mp hw with rfl | ⟨e, heF, hinc_w⟩
    · exact Graph.Reachable.refl hvN
    · obtain ⟨u, hinc_u, p, hp⟩ := edgeInfects_iff.mp (hFpan.2 e (hFpan.1 heF))
      have hvu : (nucleusOfPandemic v hF).Reachable v u :=
        (liftWalkNucleus hF p (isEdgePath_iff.mp hp).2).reachable hvN
      rcases hinc_w.eq_or_eq_of_isLink hinc_u.isLink_other with rfl | rfl
      · exact hvu
      · exact hvu.trans
          (((nucleusOfPandemic_isLink hF).mpr ⟨heF, hinc_u.isLink_other⟩).reachable)
  refine isNucleus_iff.mpr ⟨hle, ?_, fun e heΓ ↦ ?_⟩
  · exact Graph.connected_iff_forall_reachable.mpr
      ⟨⟨v, hvN⟩, fun x y hx hy ↦ (hreach_v x hx).symm.trans (hreach_v y hy)⟩
  · obtain ⟨w, hinc, p, hp⟩ := edgeInfects_iff.mp (hFpan.2 e heΓ)
    refine ⟨w, (mem_vertexSet_nucleusOfPandemic hF).mpr ?_, hinc⟩
    have hrev : ∀ e' ∈ p.reverse.edges, e' ∈ F := fun e' he' ↦
      (isEdgePath_iff.mp hp).2 e' (by simpa [Graph.Walk.edges_reverse] using he')
    cases hq : p.reverse with
    | nil => exact Or.inl rfl
    | cons e' hlink _ =>
      exact Or.inr ⟨e', hrev e' (by simp [hq]), hlink.inc_left⟩

/-- Bijection between nuclei of `Γ` containing `v` and pandemic subsets of `E(Γ)` via `N ↦ E(N)`. -/
def nucleusEquivPandemic (hv : v ∈ V(Γ)) :
    {N : Graph V E // IsNucleus Γ N ∧ v ∈ V(N)} ≃ {F : Set E // IsPandemic Γ v F} where
  toFun N := ⟨E(N.1), N.2.1.isPandemic_edgeSet N.2.2⟩
  invFun F := ⟨nucleusOfPandemic v F.2, isNucleus_nucleusOfPandemic hv F.2,
    root_mem_vertexSet_nucleusOfPandemic F.2⟩
  left_inv N := Subtype.ext (IsNucleus.ext_edgeSet
    (isNucleus_nucleusOfPandemic hv (N.2.1.isPandemic_edgeSet N.2.2)) N.2.1
    (root_mem_vertexSet_nucleusOfPandemic (N.2.1.isPandemic_edgeSet N.2.2)) N.2.2
    (edgeSet_nucleusOfPandemic (N.2.1.isPandemic_edgeSet N.2.2)))
  right_inv F := Subtype.ext (edgeSet_nucleusOfPandemic F.2)

theorem nucleusEquivPandemic_def (hv : v ∈ V(Γ))
    (N : {N : Graph V E // IsNucleus Γ N ∧ v ∈ V(N)}) :
    (nucleusEquivPandemic hv N).1 = E(N.1) := by rfl

@[simp, grind =] theorem coe_nucleusEquivPandemic_apply (hv : v ∈ V(Γ))
    (N : {N : Graph V E // IsNucleus Γ N ∧ v ∈ V(N)}) :
    ((nucleusEquivPandemic hv N : {F : Set E // IsPandemic Γ v F}) : Set E) = E(N.1) := by rfl

/-- Elser's original nucleus alternating-sum formula `∑_{N nucleus, v ∈ V(N)} (-1)^{|E(N)|} = 0`,
generalized from connected simple graphs to arbitrary finite multigraphs `Γ` with `v ∈ V(Γ)`. -/
theorem elser_nucleus_finsum [Finite E(Γ)] (hv : v ∈ V(Γ)) (hE : E(Γ).Nonempty) :
    ∑ᶠ N ∈ {N : Graph V E | IsNucleus Γ N ∧ v ∈ V(N)}, (-1 : ℤ) ^ E(N).ncard = 0 := by
  classical
  have hP_fin : {F : Set E | IsPandemic Γ v F}.Finite :=
    (Set.toFinite E(Γ)).powerset.subset fun _ h ↦ (isPandemic_iff.mp h).1
  have hN_fin : {N : Graph V E | IsNucleus Γ N ∧ v ∈ V(N)}.Finite := by
    let _instFP : Fintype {F : Set E // IsPandemic Γ v F} := hP_fin.fintype
    refine ((Set.finite_univ (α := {F : Set E // IsPandemic Γ v F})).image
      (fun F ↦ ((nucleusEquivPandemic hv).symm F).1)).subset ?_
    intro N hN
    exact ⟨⟨E(N), hN.1.isPandemic_edgeSet hN.2⟩, trivial,
      congrArg Subtype.val ((nucleusEquivPandemic hv).left_inv ⟨N, hN⟩)⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ hN_fin]
  have hbij : ∑ N ∈ hN_fin.toFinset, (-1 : ℤ) ^ E(N).ncard =
      ∑ F ∈ hP_fin.toFinset, (-1 : ℤ) ^ F.ncard :=
    Finset.sum_bij (fun N _ ↦ E(N))
      (fun N hN ↦ hP_fin.mem_toFinset.mpr
        (let h := hN_fin.mem_toFinset.mp hN; h.1.isPandemic_edgeSet h.2))
      (fun N₁ h₁ N₂ h₂ hEq ↦ IsNucleus.ext_edgeSet
        (hN_fin.mem_toFinset.mp h₁).1 (hN_fin.mem_toFinset.mp h₂).1
        (hN_fin.mem_toFinset.mp h₁).2 (hN_fin.mem_toFinset.mp h₂).2 hEq)
      (fun F hF ↦ let hp := hP_fin.mem_toFinset.mp hF
        ⟨nucleusOfPandemic v hp, hN_fin.mem_toFinset.mpr
          ⟨isNucleus_nucleusOfPandemic hv hp, root_mem_vertexSet_nucleusOfPandemic hp⟩,
          edgeSet_nucleusOfPandemic hp⟩)
      (fun _ _ ↦ rfl)
  rw [hbij]
  exact elser_pandemic_sum (Set.toFinite E(Γ)) hE hP_fin

end NucleiBijection

/-! ### Worked multigraph example (6 vertices, 8 edges with parallel pair) -/

private lemma edgeShade_eq_of_closed_reachable {V E : Type*} {Γ : Graph V E} {v : V} {F : Set E}
    {R : Set V} (hvR : v ∈ R)
    (hreach : ∀ u ∈ R, ∃ p : Γ.Walk v u, ∀ e ∈ p.edges, e ∈ F)
    (hclosed : ∀ ⦃e : E⦄, e ∈ F → ∀ ⦃x y : V⦄, Γ.IsLink e x y → x ∈ R → y ∈ R) :
    edgeShade Γ v F = {e ∈ E(Γ) | ∃ w ∈ R, Γ.Inc e w} := by
  have hwalk : ∀ {x y : V} (p : Γ.Walk x y), (∀ e ∈ p.edges, e ∈ F) → x ∈ R → y ∈ R := by
    intro x y p hp hx
    induction p with
    | nil => exact hx
    | cons e h q ih =>
      exact ih (fun e' he' ↦ hp e' (by simp [he'])) (hclosed (hp e (by simp)) h hx)
  ext e; simp only [mem_edgeShade_iff, edgeInfects_iff, Set.mem_sep_iff]
  refine ⟨fun ⟨w, hinc, p, hp⟩ ↦ ⟨hinc.edge_mem, w, hwalk p (isEdgePath_iff.mp hp).2 hvR, hinc⟩,
    fun ⟨_, w, hwR, hinc⟩ ↦ ⟨w, hinc, exists_isEdgePath_iff_exists_walk.mpr (hreach w hwR)⟩⟩

/-- Vertex carrier of the 6-vertex multigraph example (`v, p, w, q, t, r`). -/
inductive Ex1Vert : Type
  | v | p | w | q | t | r
  deriving DecidableEq

/-- Explicit finite enumeration of `Ex1Vert`. -/
instance instFintypeEx1Vert : Fintype Ex1Vert :=
  ⟨{.v, .p, .w, .q, .t, .r}, fun x ↦ by cases x <;> simp⟩

/-- Edge carrier of the 6-vertex multigraph example (`e1..e8`, with `e4, e7` parallel on `r, t`). -/
inductive Ex1Edge : Type
  | e1 | e2 | e3 | e4 | e5 | e6 | e7 | e8
  deriving DecidableEq

/-- Explicit finite enumeration of `Ex1Edge`. -/
instance instFintypeEx1Edge : Fintype Ex1Edge :=
  ⟨{.e1, .e2, .e3, .e4, .e5, .e6, .e7, .e8}, fun x ↦ by cases x <;> simp⟩

/-- Unordered endpoint pair of each edge in the 6-vertex multigraph example. -/
def ex1Ends : Ex1Edge → Sym2 Ex1Vert
  | .e1 => s(.v, .p)
  | .e2 => s(.p, .q)
  | .e3 => s(.q, .r)
  | .e4 => s(.r, .t)
  | .e5 => s(.t, .w)
  | .e6 => s(.w, .v)
  | .e7 => s(.t, .r)
  | .e8 => s(.q, .w)

theorem ex1Ends_def (e : Ex1Edge) : ex1Ends e = match e with
    | .e1 => s(.v, .p) | .e2 => s(.p, .q) | .e3 => s(.q, .r) | .e4 => s(.r, .t)
    | .e5 => s(.t, .w) | .e6 => s(.w, .v) | .e7 => s(.t, .r) | .e8 => s(.q, .w) := by
  cases e <;> rfl

/-- The 6-vertex, 8-edge undirected multigraph `example1Graph`. -/
def example1Graph : Graph Ex1Vert Ex1Edge where
  vertexSet := Set.univ
  IsLink e x y := s(x, y) = ex1Ends e
  edgeSet := Set.univ
  isLink_symm _ _ := ⟨fun _ _ h ↦ Sym2.eq_swap.trans h⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ :=
    (Sym2.eq_iff.mp (h₁.trans h₂.symm)).imp And.left And.left
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ by cases e <;> [exact ⟨.v, .p, rfl⟩; exact ⟨.p, .q, rfl⟩; exact ⟨.q, .r, rfl⟩;
      exact ⟨.r, .t, rfl⟩; exact ⟨.t, .w, rfl⟩; exact ⟨.w, .v, rfl⟩; exact ⟨.t, .r, rfl⟩;
      exact ⟨.q, .w, rfl⟩], fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

theorem example1Graph_def :
    V(example1Graph) = Set.univ ∧ E(example1Graph) = Set.univ ∧
      ∀ e x y, example1Graph.IsLink e x y ↔ s(x, y) = ex1Ends e :=
  ⟨rfl, rfl, fun _ _ _ ↦ Iff.rfl⟩

@[simp, grind =] theorem vertexSet_example1Graph : V(example1Graph) = Set.univ := by rfl
@[simp, grind =] theorem edgeSet_example1Graph : E(example1Graph) = Set.univ := by rfl
@[simp, grind =] theorem example1Graph_isLink {e : Ex1Edge} {x y : Ex1Vert} :
    example1Graph.IsLink e x y ↔ s(x, y) = ex1Ends e := by rfl

private lemma example1Graph_inc_iff {e : Ex1Edge} {u : Ex1Vert} :
    example1Graph.Inc e u ↔ u ∈ ex1Ends e := by
  constructor
  · rintro ⟨z, h⟩
    have hm : u ∈ (s(u, z) : Sym2 Ex1Vert) := Sym2.mem_mk_left u z
    rwa [example1Graph_isLink.mp h] at hm
  · intro hu
    exact ⟨Sym2.Mem.other hu, example1Graph_isLink.mpr (Sym2.other_spec hu)⟩

/-- In `example1Graph`, `{e1, e2}` infects precisely `{e1, e2, e3, e6, e8}`. -/
theorem edgeShade_example1Graph_e1_e2 :
    edgeShade example1Graph .v {.e1, .e2} = {.e1, .e2, .e3, .e6, .e8} := by
  have h1 : example1Graph.IsLink .e1 .v .p := by simp [ex1Ends_def]
  have h2 : example1Graph.IsLink .e2 .p .q := by simp [ex1Ends_def]
  rw [edgeShade_eq_of_closed_reachable (R := {.v, .p, .q}) (by simp) ?_ ?_]
  · ext e; cases e <;> simp [example1Graph_inc_iff, ex1Ends_def]
  · rintro (_ | _ | _ | _ | _ | _) hu <;> simp at hu
    · exact ⟨.nil, by simp⟩
    · exact ⟨h1.toWalk, by simp⟩
    · exact ⟨.cons .e1 h1 h2.toWalk, by simp⟩
  · rintro (_ | _) he x y hlink hx <;> simp at he
    · cases x <;> cases y <;> simp [ex1Ends_def] at hlink hx ⊢
    · cases x <;> cases y <;> simp [ex1Ends_def] at hlink hx ⊢

/-- Adding `e5` to `{e1, e2}` in `example1Graph` does not change its shade. -/
theorem edgeShade_example1Graph_e1_e2_e5 :
    edgeShade example1Graph .v {.e1, .e2, .e5} = {.e1, .e2, .e3, .e6, .e8} := by
  have hset : ({.e1, .e2, .e5} : Set Ex1Edge) = {.e1, .e2} ∪ {.e5} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]; tauto
  rw [hset, edgeShade_union_singleton_of_notMem, edgeShade_example1Graph_e1_e2]
  rw [edgeShade_example1Graph_e1_e2]; simp

/-- In `example1Graph`, `{e1, e2, e3}` infects every edge except `e5`. -/
theorem edgeShade_example1Graph_e1_e2_e3 :
    edgeShade example1Graph .v {.e1, .e2, .e3} = Set.univ \ {.e5} := by
  have h1 : example1Graph.IsLink .e1 .v .p := by simp [ex1Ends_def]
  have h2 : example1Graph.IsLink .e2 .p .q := by simp [ex1Ends_def]
  have h3 : example1Graph.IsLink .e3 .q .r := by simp [ex1Ends_def]
  rw [edgeShade_eq_of_closed_reachable (R := {.v, .p, .q, .r}) (by simp) ?_ ?_]
  · ext e; cases e <;> simp [example1Graph_inc_iff, ex1Ends_def]
  · rintro (_ | _ | _ | _ | _ | _) hu <;> simp at hu
    · exact ⟨.nil, by simp⟩
    · exact ⟨h1.toWalk, by simp⟩
    · exact ⟨.cons .e1 h1 h2.toWalk, by simp⟩
    · exact ⟨.cons .e1 h1 (.cons .e2 h2 h3.toWalk), by simp⟩
  · rintro (_ | _ | _) he x y hlink hx <;> simp at he
    all_goals cases x <;> cases y <;> simp [ex1Ends_def] at hlink hx ⊢

/-- In `example1Graph`, `{e1, e2, e3, e4}` is pandemic. -/
theorem isPandemic_example1Graph_e1_e2_e3_e4 :
    IsPandemic example1Graph .v {.e1, .e2, .e3, .e4} := by
  rw [isPandemic_iff_edgeSet_subset_edgeShade]
  refine ⟨by simp, fun e _ ↦ ?_⟩
  have hsub : ({.e1, .e2, .e3} : Set Ex1Edge) ⊆ {.e1, .e2, .e3, .e4} := by
    intro x hx; simp at hx ⊢; tauto
  by_cases he5 : e = .e5
  · subst he5
    have h1 : example1Graph.IsLink .e1 .v .p := by simp [ex1Ends_def]
    have h2 : example1Graph.IsLink .e2 .p .q := by simp [ex1Ends_def]
    have h3 : example1Graph.IsLink .e3 .q .r := by simp [ex1Ends_def]
    have h4 : example1Graph.IsLink .e4 .r .t := by simp [ex1Ends_def]
    have h5 : example1Graph.Inc .e5 .t := by simp [example1Graph_inc_iff, ex1Ends_def]
    refine mem_edgeShade_iff.mpr (edgeInfects_iff.mpr ⟨.t, h5, ?_⟩)
    exact exists_isEdgePath_iff_exists_walk.mpr
      ⟨.cons .e1 h1 (.cons .e2 h2 (.cons .e3 h3 h4.toWalk)), by simp⟩
  · exact edgeShade_mono hsub (by rw [edgeShade_example1Graph_e1_e2_e3]; simp [he5])

/-- In `example1Graph`, `{e1}` infects `{e1, e2, e6}`. -/
theorem edgeShade_example1Graph_e1 :
    edgeShade example1Graph .v {.e1} = {.e1, .e2, .e6} := by
  have h1 : example1Graph.IsLink .e1 .v .p := by simp [ex1Ends_def]
  rw [edgeShade_eq_of_closed_reachable (R := {.v, .p}) (by simp) ?_ ?_]
  · ext e; cases e <;> simp [example1Graph_inc_iff, ex1Ends_def]
  · rintro (_ | _ | _ | _ | _ | _) hu <;> simp at hu
    · exact ⟨.nil, by simp⟩
    · exact ⟨h1.toWalk, by simp⟩
  · rintro e rfl x y hlink hx
    cases x <;> cases y <;> simp [ex1Ends_def] at hlink hx ⊢

/-- In `example1Graph`, `{e8}` infects `{e1, e6}`. -/
theorem edgeShade_example1Graph_e8 :
    edgeShade example1Graph .v {.e8} = {.e1, .e6} := by
  rw [edgeShade_eq_of_closed_reachable (R := {.v}) (by simp) ?_ ?_]
  · ext e; cases e <;> simp [example1Graph_inc_iff, ex1Ends_def]
  · rintro _ rfl; exact ⟨.nil, by simp⟩
  · rintro e rfl x y hlink rfl
    cases y <;> simp [ex1Ends_def] at hlink ⊢

/-! ### Worked 4-cycle example and naive vertex-reachability counterexample -/

/-- Vertex carrier of the 4-cycle `example2Graph` (`v, p, q, w`). -/
inductive Ex2Vert : Type
  | v | p | q | w
  deriving DecidableEq

/-- Explicit finite enumeration of `Ex2Vert`. -/
instance instFintypeEx2Vert : Fintype Ex2Vert :=
  ⟨{.v, .p, .q, .w}, fun x ↦ by cases x <;> simp⟩

/-- Edge carrier of the 4-cycle `example2Graph` (`e1:(v,p), e2:(p,q), e3:(q,w), e4:(w,v)`). -/
inductive Ex2Edge : Type
  | e1 | e2 | e3 | e4
  deriving DecidableEq

/-- Explicit finite enumeration of `Ex2Edge`. -/
instance instFintypeEx2Edge : Fintype Ex2Edge :=
  ⟨{.e1, .e2, .e3, .e4}, fun x ↦ by cases x <;> simp⟩

/-- Unordered endpoint pair of each edge of the 4-cycle `example2Graph`. -/
def ex2Ends : Ex2Edge → Sym2 Ex2Vert
  | .e1 => s(.v, .p)
  | .e2 => s(.p, .q)
  | .e3 => s(.q, .w)
  | .e4 => s(.w, .v)

theorem ex2Ends_def (e : Ex2Edge) : ex2Ends e = match e with
    | .e1 => s(.v, .p) | .e2 => s(.p, .q) | .e3 => s(.q, .w) | .e4 => s(.w, .v) := by
  cases e <;> rfl

/-- The 4-cycle graph `example2Graph` with vertices `v, p, q, w` and edges `e1, e2, e3, e4`. -/
def example2Graph : Graph Ex2Vert Ex2Edge where
  vertexSet := Set.univ
  IsLink e x y := s(x, y) = ex2Ends e
  edgeSet := Set.univ
  isLink_symm _ _ := ⟨fun _ _ h ↦ Sym2.eq_swap.trans h⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ :=
    (Sym2.eq_iff.mp (h₁.trans h₂.symm)).imp And.left And.left
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ by cases e <;> [exact ⟨.v, .p, rfl⟩; exact ⟨.p, .q, rfl⟩; exact ⟨.q, .w, rfl⟩;
      exact ⟨.w, .v, rfl⟩], fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

theorem example2Graph_def :
    V(example2Graph) = Set.univ ∧ E(example2Graph) = Set.univ ∧
      ∀ e x y, example2Graph.IsLink e x y ↔ s(x, y) = ex2Ends e :=
  ⟨rfl, rfl, fun _ _ _ ↦ Iff.rfl⟩

@[simp, grind =] theorem vertexSet_example2Graph : V(example2Graph) = Set.univ := by rfl
@[simp, grind =] theorem edgeSet_example2Graph : E(example2Graph) = Set.univ := by rfl
@[simp, grind =] theorem example2Graph_isLink {e : Ex2Edge} {x y : Ex2Vert} :
    example2Graph.IsLink e x y ↔ s(x, y) = ex2Ends e := by rfl

private lemma example2Graph_inc_iff {e : Ex2Edge} {u : Ex2Vert} :
    example2Graph.Inc e u ↔ u ∈ ex2Ends e := by
  constructor
  · rintro ⟨z, h⟩
    have hm : u ∈ (s(u, z) : Sym2 Ex2Vert) := Sym2.mem_mk_left u z
    rwa [example2Graph_isLink.mp h] at hm
  · intro hu
    exact ⟨Sym2.Mem.other hu, example2Graph_isLink.mpr (Sym2.other_spec hu)⟩

private lemma ex2_walk_stays {F : Set Ex2Edge} {R : Set Ex2Vert}
    (hclosed : ∀ ⦃e : Ex2Edge⦄, e ∈ F → ∀ ⦃x y : Ex2Vert⦄, example2Graph.IsLink e x y →
      x ∈ R → y ∈ R)
    {x y : Ex2Vert} (p : example2Graph.Walk x y) (hp : ∀ e ∈ p.edges, e ∈ F) (hx : x ∈ R) :
    y ∈ R := by
  induction p with
  | nil => exact hx
  | cons e h q ih => exact ih (fun e' he' ↦ hp e' (by simp [he'])) (hclosed (hp e (by simp)) h hx)

/-- The pandemic subsets of `example2Graph` are precisely `{e1,e2}`, `{e1,e4}`, `{e3,e4}`,
`{e1,e2,e3}`, `{e1,e3,e4}`, `{e1,e2,e4}`, `{e2,e3,e4}`, and `{e1,e2,e3,e4}`. -/
theorem isPandemic_example2Graph_iff {F : Set Ex2Edge} :
    IsPandemic example2Graph .v F ↔
      F = {.e1, .e2} ∨ F = {.e1, .e4} ∨ F = {.e3, .e4} ∨ F = {.e1, .e2, .e3} ∨
        F = {.e1, .e3, .e4} ∨ F = {.e1, .e2, .e4} ∨ F = {.e2, .e3, .e4} ∨
        F = {.e1, .e2, .e3, .e4} := by
  have h1 : example2Graph.IsLink .e1 .v .p := by simp [ex2Ends_def]
  have h2 : example2Graph.IsLink .e2 .p .q := by simp [ex2Ends_def]
  have h3 : example2Graph.IsLink .e3 .w .q := by simp [ex2Ends_def]
  have h4 : example2Graph.IsLink .e4 .v .w := by simp [ex2Ends_def]
  have hp12 : IsPandemic example2Graph .v {.e1, .e2} := by
    refine isPandemic_iff.mpr ⟨by simp, fun e _ ↦ ?_⟩
    cases e
    · exact edgeInfects_of_inc_root h1.inc_left
    · exact edgeInfects_iff.mpr
        ⟨.p, h2.inc_left, exists_isEdgePath_iff_exists_walk.mpr ⟨h1.toWalk, by simp⟩⟩
    · exact edgeInfects_iff.mpr ⟨.q, h3.inc_right, exists_isEdgePath_iff_exists_walk.mpr
        ⟨.cons .e1 h1 h2.toWalk, by simp⟩⟩
    · exact edgeInfects_of_inc_root h4.inc_left
  have hp14 : IsPandemic example2Graph .v {.e1, .e4} := by
    refine isPandemic_iff.mpr ⟨by simp, fun e _ ↦ ?_⟩
    cases e
    · exact edgeInfects_of_inc_root h1.inc_left
    · exact edgeInfects_iff.mpr
        ⟨.p, h2.inc_left, exists_isEdgePath_iff_exists_walk.mpr ⟨h1.toWalk, by simp⟩⟩
    · exact edgeInfects_iff.mpr
        ⟨.w, h3.inc_left, exists_isEdgePath_iff_exists_walk.mpr ⟨h4.toWalk, by simp⟩⟩
    · exact edgeInfects_of_inc_root h4.inc_left
  have hp34 : IsPandemic example2Graph .v {.e3, .e4} := by
    refine isPandemic_iff.mpr ⟨by simp, fun e _ ↦ ?_⟩
    cases e
    · exact edgeInfects_of_inc_root h1.inc_left
    · exact edgeInfects_iff.mpr ⟨.q, h2.inc_right, exists_isEdgePath_iff_exists_walk.mpr
        ⟨.cons .e4 h4 h3.toWalk, by simp⟩⟩
    · exact edgeInfects_iff.mpr
        ⟨.w, h3.inc_left, exists_isEdgePath_iff_exists_walk.mpr ⟨h4.toWalk, by simp⟩⟩
    · exact edgeInfects_of_inc_root h4.inc_left
  have hmono : ∀ {A B : Set Ex2Edge}, A ⊆ B → IsPandemic example2Graph .v A →
      IsPandemic example2Graph .v B := fun hAB hA ↦
    isPandemic_iff.mpr ⟨by simp, fun e he ↦ ((isPandemic_iff.mp hA).2 e he).mono hAB⟩
  constructor
  · intro hpan
    by_cases he1 : Ex2Edge.e1 ∈ F <;> by_cases he2 : Ex2Edge.e2 ∈ F <;>
      by_cases he3 : Ex2Edge.e3 ∈ F <;> by_cases he4 : Ex2Edge.e4 ∈ F
    · right; right; right; right; right; right; right
      ext e; cases e <;> simp [he1, he2, he3, he4]
    · right; right; right; left; ext e; cases e <;> simp [he1, he2, he3, he4]
    · right; right; right; right; right; left; ext e; cases e <;> simp [he1, he2, he3, he4]
    · left; ext e; cases e <;> simp [he1, he2, he3, he4]
    · right; right; right; right; left; ext e; cases e <;> simp [he1, he2, he3, he4]
    · exfalso
      obtain ⟨u, hinc, p, hp⟩ := edgeInfects_iff.mp ((isPandemic_iff.mp hpan).2 .e3 trivial)
      have hu : u ∈ ({.v, .p} : Set Ex2Vert) := ex2_walk_stays (fun e he x y hl hx ↦ by
        cases e <;> cases x <;> cases y <;> simp [ex2Ends_def, he2, he4] at he hl hx ⊢)
        p (isEdgePath_iff.mp hp).2 (by simp)
      cases u <;> simp [example2Graph_inc_iff, ex2Ends_def] at hinc hu
    · right; left; ext e; cases e <;> simp [he1, he2, he3, he4]
    · exfalso
      obtain ⟨u, hinc, p, hp⟩ := edgeInfects_iff.mp ((isPandemic_iff.mp hpan).2 .e3 trivial)
      have hu : u ∈ ({.v, .p} : Set Ex2Vert) := ex2_walk_stays (fun e he x y hl hx ↦ by
        cases e <;> cases x <;> cases y <;> simp [ex2Ends_def, he2, he3, he4] at he hl hx ⊢)
        p (isEdgePath_iff.mp hp).2 (by simp)
      cases u <;> simp [example2Graph_inc_iff, ex2Ends_def] at hinc hu
    · right; right; right; right; right; right; left; ext e; cases e <;> simp [he1, he2, he3, he4]
    · exfalso
      obtain ⟨u, hinc, p, hp⟩ := edgeInfects_iff.mp ((isPandemic_iff.mp hpan).2 .e2 trivial)
      have hu : u = .v := ex2_walk_stays (R := {.v}) (fun e he x y hl hx ↦ by
        cases e <;> cases x <;> cases y <;> simp [ex2Ends_def, he1, he4] at he hl hx ⊢)
        p (isEdgePath_iff.mp hp).2 rfl
      subst hu; simp [example2Graph_inc_iff, ex2Ends_def] at hinc
    · exfalso
      obtain ⟨u, hinc, p, hp⟩ := edgeInfects_iff.mp ((isPandemic_iff.mp hpan).2 .e2 trivial)
      have hu : u ∈ ({.v, .w} : Set Ex2Vert) := ex2_walk_stays (fun e he x y hl hx ↦ by
        cases e <;> cases x <;> cases y <;> simp [ex2Ends_def, he1, he3] at he hl hx ⊢)
        p (isEdgePath_iff.mp hp).2 (by simp)
      cases u <;> simp [example2Graph_inc_iff, ex2Ends_def] at hinc hu
    · exfalso
      obtain ⟨u, hinc, p, hp⟩ := edgeInfects_iff.mp ((isPandemic_iff.mp hpan).2 .e2 trivial)
      have hu : u = .v := ex2_walk_stays (R := {.v}) (fun e he x y hl hx ↦ by
        cases e <;> cases x <;> cases y <;> simp [ex2Ends_def, he1, he3, he4] at he hl hx ⊢)
        p (isEdgePath_iff.mp hp).2 rfl
      subst hu; simp [example2Graph_inc_iff, ex2Ends_def] at hinc
    · right; right; left; ext e; cases e <;> simp [he1, he2, he3, he4]
    · exfalso
      obtain ⟨u, hinc, p, hp⟩ := edgeInfects_iff.mp ((isPandemic_iff.mp hpan).2 .e2 trivial)
      have hu : u = .v := ex2_walk_stays (R := {.v}) (fun e he x y hl hx ↦ by
        cases e <;> cases x <;> cases y <;> simp [ex2Ends_def, he1, he2, he4] at he hl hx ⊢)
        p (isEdgePath_iff.mp hp).2 rfl
      subst hu; simp [example2Graph_inc_iff, ex2Ends_def] at hinc
    · exfalso
      obtain ⟨u, hinc, p, hp⟩ := edgeInfects_iff.mp ((isPandemic_iff.mp hpan).2 .e2 trivial)
      have hu : u ∈ ({.v, .w} : Set Ex2Vert) := ex2_walk_stays (fun e he x y hl hx ↦ by
        cases e <;> cases x <;> cases y <;> simp [ex2Ends_def, he1, he2, he3] at he hl hx ⊢)
        p (isEdgePath_iff.mp hp).2 (by simp)
      cases u <;> simp [example2Graph_inc_iff, ex2Ends_def] at hinc hu
    · exfalso
      obtain ⟨u, hinc, p, hp⟩ := edgeInfects_iff.mp ((isPandemic_iff.mp hpan).2 .e2 trivial)
      have hu : u = .v := ex2_walk_stays (R := {.v}) (fun e he x y hl hx ↦ by
        cases e <;> cases x <;> cases y <;> simp [he1, he2, he3, he4] at he hl hx ⊢)
        p (isEdgePath_iff.mp hp).2 rfl
      subst hu; simp [example2Graph_inc_iff, ex2Ends_def] at hinc
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact hp12
    · exact hp14
    · exact hp34
    · exact hmono (by intro x hx; simp at hx ⊢; tauto) hp12
    · exact hmono (by intro x hx; simp at hx ⊢; tauto) hp14
    · exact hmono (by intro x hx; simp at hx ⊢; tauto) hp14
    · exact hmono (by intro x hx; simp at hx ⊢; tauto) hp34
    · exact hmono (by intro x _; cases x <;> simp) hp12

/-- Alternating sum over pandemic subsets of `example2Graph` equals `0`. -/
theorem finsum_pandemic_example2Graph :
    ∑ᶠ F ∈ {F : Set Ex2Edge | IsPandemic example2Graph .v F}, (-1 : ℤ) ^ F.ncard = 0 := by
  have instFin : Finite E(example2Graph) := Set.toFinite _
  exact elser_pandemic_finsum ⟨.e1, trivial⟩

/-- Subsets `F : Set Ex2Edge` having an `F`-path from `v` to every vertex of `example2Graph` are
precisely the five subsets of size at least `3`. -/
theorem all_vertices_reachable_example2Graph_iff {F : Set Ex2Edge} :
    (∀ u ∈ V(example2Graph), ∃ p : example2Graph.Walk .v u, IsEdgePath example2Graph F p) ↔
      F = {.e1, .e2, .e3} ∨ F = {.e1, .e2, .e4} ∨ F = {.e1, .e3, .e4} ∨
        F = {.e2, .e3, .e4} ∨ F = {.e1, .e2, .e3, .e4} := by
  have h1 : example2Graph.IsLink .e1 .v .p := by simp [ex2Ends_def]
  have h2 : example2Graph.IsLink .e2 .p .q := by simp [ex2Ends_def]
  have h3 : example2Graph.IsLink .e3 .q .w := by simp [ex2Ends_def]
  have h4 : example2Graph.IsLink .e4 .v .w := by simp [ex2Ends_def]
  constructor
  · intro hall
    have hcard : 3 ≤ F.ncard := by
      by_contra hlt
      by_cases he1 : Ex2Edge.e1 ∈ F <;> by_cases he2 : Ex2Edge.e2 ∈ F <;>
        by_cases he3 : Ex2Edge.e3 ∈ F <;> by_cases he4 : Ex2Edge.e4 ∈ F
      · have hEq : F = Set.univ := by ext e; cases e <;> simp [he1, he2, he3, he4]
        rw [hEq, Set.ncard_univ, Nat.card_eq_fintype_card] at hlt; exact hlt (by decide)
      · have hsub : ({.e1, .e2, .e3} : Set Ex2Edge) ⊆ F := by
          rintro (_ | _ | _ | _) h <;> simp at h <;> assumption
        have hc : ({.e1, .e2, .e3} : Set Ex2Edge).ncard = 3 := by simp
        exact hlt (hc ▸ Set.ncard_le_ncard hsub (Set.toFinite F))
      · have hsub : ({.e1, .e2, .e4} : Set Ex2Edge) ⊆ F := by
          rintro (_ | _ | _ | _) h <;> simp at h <;> assumption
        have hc : ({.e1, .e2, .e4} : Set Ex2Edge).ncard = 3 := by simp
        exact hlt (hc ▸ Set.ncard_le_ncard hsub (Set.toFinite F))
      · obtain ⟨p, hp⟩ := hall .w trivial
        have hw : Ex2Vert.w ∈ ({.v, .p, .q} : Set Ex2Vert) := ex2_walk_stays
          (fun e he x y hl hx ↦ by
            cases e <;> cases x <;> cases y <;> simp [ex2Ends_def, he3, he4] at he hl hx ⊢)
          p (isEdgePath_iff.mp hp).2 (by simp)
        simp at hw
      · have hsub : ({.e1, .e3, .e4} : Set Ex2Edge) ⊆ F := by
          rintro (_ | _ | _ | _) h <;> simp at h <;> assumption
        have hc : ({.e1, .e3, .e4} : Set Ex2Edge).ncard = 3 := by simp
        exact hlt (hc ▸ Set.ncard_le_ncard hsub (Set.toFinite F))
      · obtain ⟨p, hp⟩ := hall .w trivial
        have hw : Ex2Vert.w ∈ ({.v, .p} : Set Ex2Vert) := ex2_walk_stays
          (fun e he x y hl hx ↦ by
            cases e <;> cases x <;> cases y <;> simp [ex2Ends_def, he2, he4] at he hl hx ⊢)
          p (isEdgePath_iff.mp hp).2 (by simp)
        simp at hw
      · obtain ⟨p, hp⟩ := hall .q trivial
        have hq : Ex2Vert.q ∈ ({.v, .p, .w} : Set Ex2Vert) := ex2_walk_stays
          (fun e he x y hl hx ↦ by
            cases e <;> cases x <;> cases y <;> simp [ex2Ends_def, he2, he3] at he hl hx ⊢)
          p (isEdgePath_iff.mp hp).2 (by simp)
        simp at hq
      · obtain ⟨p, hp⟩ := hall .w trivial
        have hw : Ex2Vert.w ∈ ({.v, .p} : Set Ex2Vert) := ex2_walk_stays
          (fun e he x y hl hx ↦ by
            cases e <;> cases x <;> cases y <;> simp [ex2Ends_def, he2, he3, he4] at he hl hx ⊢)
          p (isEdgePath_iff.mp hp).2 (by simp)
        simp at hw
      · have hsub : ({.e2, .e3, .e4} : Set Ex2Edge) ⊆ F := by
          rintro (_ | _ | _ | _) h <;> simp at h <;> assumption
        have hc : ({.e2, .e3, .e4} : Set Ex2Edge).ncard = 3 := by simp
        exact hlt (hc ▸ Set.ncard_le_ncard hsub (Set.toFinite F))
      · obtain ⟨p, hp⟩ := hall .p trivial
        have hp' : Ex2Vert.p = .v := ex2_walk_stays (R := {.v})
          (fun e he x y hl hx ↦ by
            cases e <;> cases x <;> cases y <;> simp [ex2Ends_def, he1, he4] at he hl hx ⊢)
          p (isEdgePath_iff.mp hp).2 rfl
        cases hp'
      · obtain ⟨p, hp⟩ := hall .p trivial
        have hp' : Ex2Vert.p ∈ ({.v, .w} : Set Ex2Vert) := ex2_walk_stays
          (fun e he x y hl hx ↦ by
            cases e <;> cases x <;> cases y <;> simp [ex2Ends_def, he1, he3] at he hl hx ⊢)
          p (isEdgePath_iff.mp hp).2 (by simp)
        simp at hp'
      · obtain ⟨p, hp⟩ := hall .p trivial
        have hp' : Ex2Vert.p = .v := ex2_walk_stays (R := {.v})
          (fun e he x y hl hx ↦ by
            cases e <;> cases x <;> cases y <;> simp [ex2Ends_def, he1, he3, he4] at he hl hx ⊢)
          p (isEdgePath_iff.mp hp).2 rfl
        cases hp'
      · obtain ⟨p, hp⟩ := hall .p trivial
        have hp' : Ex2Vert.p ∈ ({.v, .w, .q} : Set Ex2Vert) := ex2_walk_stays
          (fun e he x y hl hx ↦ by
            cases e <;> cases x <;> cases y <;> simp [ex2Ends_def, he1, he2] at he hl hx ⊢)
          p (isEdgePath_iff.mp hp).2 (by simp)
        simp at hp'
      · obtain ⟨p, hp⟩ := hall .p trivial
        have hp' : Ex2Vert.p = .v := ex2_walk_stays (R := {.v})
          (fun e he x y hl hx ↦ by
            cases e <;> cases x <;> cases y <;> simp [ex2Ends_def, he1, he2, he4] at he hl hx ⊢)
          p (isEdgePath_iff.mp hp).2 rfl
        cases hp'
      · obtain ⟨p, hp⟩ := hall .p trivial
        have hp' : Ex2Vert.p ∈ ({.v, .w} : Set Ex2Vert) := ex2_walk_stays
          (fun e he x y hl hx ↦ by
            cases e <;> cases x <;> cases y <;> simp [ex2Ends_def, he1, he2, he3] at he hl hx ⊢)
          p (isEdgePath_iff.mp hp).2 (by simp)
        simp at hp'
      · obtain ⟨p, hp⟩ := hall .p trivial
        have hp' : Ex2Vert.p = .v := ex2_walk_stays (R := {.v})
          (fun e he x y hl hx ↦ by
            cases e <;> cases x <;> cases y <;> simp [he1, he2, he3, he4] at he hl hx ⊢)
          p (isEdgePath_iff.mp hp).2 rfl
        cases hp'
    by_cases he1 : Ex2Edge.e1 ∈ F <;> by_cases he2 : Ex2Edge.e2 ∈ F <;>
      by_cases he3 : Ex2Edge.e3 ∈ F <;> by_cases he4 : Ex2Edge.e4 ∈ F
    · right; right; right; right; ext e; cases e <;> simp [he1, he2, he3, he4]
    · left; ext e; cases e <;> simp [he1, he2, he3, he4]
    · right; left; ext e; cases e <;> simp [he1, he2, he3, he4]
    · exfalso; have hEq : F = {.e1, .e2} := by ext e; cases e <;> simp [he1, he2, he3, he4]
      rw [hEq] at hcard; simp at hcard
    · right; right; left; ext e; cases e <;> simp [he1, he2, he3, he4]
    · exfalso; have hEq : F = {.e1, .e3} := by ext e; cases e <;> simp [he1, he2, he3, he4]
      rw [hEq] at hcard; simp at hcard
    · exfalso; have hEq : F = {.e1, .e4} := by ext e; cases e <;> simp [he1, he2, he3, he4]
      rw [hEq] at hcard; simp at hcard
    · exfalso; have hEq : F = {.e1} := by ext e; cases e <;> simp [he1, he2, he3, he4]
      rw [hEq] at hcard; simp at hcard
    · right; right; right; left; ext e; cases e <;> simp [he1, he2, he3, he4]
    · exfalso; have hEq : F = {.e2, .e3} := by ext e; cases e <;> simp [he1, he2, he3, he4]
      rw [hEq] at hcard; simp at hcard
    · exfalso; have hEq : F = {.e2, .e4} := by ext e; cases e <;> simp [he1, he2, he3, he4]
      rw [hEq] at hcard; simp at hcard
    · exfalso; have hEq : F = {.e2} := by ext e; cases e <;> simp [he1, he2, he3, he4]
      rw [hEq] at hcard; simp at hcard
    · exfalso; have hEq : F = {.e3, .e4} := by ext e; cases e <;> simp [he1, he2, he3, he4]
      rw [hEq] at hcard; simp at hcard
    · exfalso; have hEq : F = {.e3} := by ext e; cases e <;> simp [he1, he2, he3, he4]
      rw [hEq] at hcard; simp at hcard
    · exfalso; have hEq : F = {.e4} := by ext e; cases e <;> simp [he1, he2, he3, he4]
      rw [hEq] at hcard; simp at hcard
    · exfalso; have hEq : F = ∅ := by ext e; cases e <;> simp [he1, he2, he3, he4]
      rw [hEq] at hcard; simp at hcard
  · rintro (rfl | rfl | rfl | rfl | rfl) u _ <;> refine exists_isEdgePath_iff_exists_walk.mpr ?_
    · cases u
      · exact ⟨.nil, by simp⟩
      · exact ⟨h1.toWalk, by simp⟩
      · exact ⟨.cons .e1 h1 h2.toWalk, by simp⟩
      · exact ⟨.cons .e1 h1 (.cons .e2 h2 h3.toWalk), by simp⟩
    · cases u
      · exact ⟨.nil, by simp⟩
      · exact ⟨h1.toWalk, by simp⟩
      · exact ⟨.cons .e1 h1 h2.toWalk, by simp⟩
      · exact ⟨h4.toWalk, by simp⟩
    · cases u
      · exact ⟨.nil, by simp⟩
      · exact ⟨h1.toWalk, by simp⟩
      · exact ⟨.cons .e4 h4 h3.symm.toWalk, by simp⟩
      · exact ⟨h4.toWalk, by simp⟩
    · cases u
      · exact ⟨.nil, by simp⟩
      · exact ⟨.cons .e4 h4 (.cons .e3 h3.symm h2.symm.toWalk), by simp⟩
      · exact ⟨.cons .e4 h4 h3.symm.toWalk, by simp⟩
      · exact ⟨h4.toWalk, by simp⟩
    · cases u
      · exact ⟨.nil, by simp⟩
      · exact ⟨h1.toWalk, by simp⟩
      · exact ⟨.cons .e1 h1 h2.toWalk, by simp⟩
      · exact ⟨h4.toWalk, by simp⟩

/-- Naive vertex-reachability pandemicity fails Elser's cancellation on `example2Graph`: the
alternating sum over subsets reaching all vertices equals `-3 ≠ 0`. -/
theorem finsum_example2Graph_all_vertices_infected :
    (∑ᶠ F ∈ {F : Set Ex2Edge |
      ∀ u ∈ V(example2Graph), ∃ p : example2Graph.Walk .v u, IsEdgePath example2Graph F p},
      (-1 : ℤ) ^ F.ncard) = -3 ∧ (-3 : ℤ) ≠ 0 := by
  classical
  let S : Finset (Set Ex2Edge) :=
    {{.e1, .e2, .e3}, {.e1, .e2, .e4}, {.e1, .e3, .e4}, {.e2, .e3, .e4}, {.e1, .e2, .e3, .e4}}
  have hEq : {F : Set Ex2Edge |
      ∀ u ∈ V(example2Graph), ∃ p : example2Graph.Walk .v u, IsEdgePath example2Graph F p} =
      (S : Set (Set Ex2Edge)) := by
    ext F
    rw [Set.mem_ofPred_eq, all_vertices_reachable_example2Graph_iff]
    simp [S]
  refine ⟨?_, by decide⟩
  rw [hEq, finsum_mem_coe_finset]
  have h123 : ({.e1, .e2, .e3} : Set Ex2Edge).ncard = 3 := by simp
  have h124 : ({.e1, .e2, .e4} : Set Ex2Edge).ncard = 3 := by simp
  have h134 : ({.e1, .e3, .e4} : Set Ex2Edge).ncard = 3 := by simp
  have h234 : ({.e2, .e3, .e4} : Set Ex2Edge).ncard = 3 := by simp
  have h1234 : ({.e1, .e2, .e3, .e4} : Set Ex2Edge).ncard = 4 := by simp
  have hne1 : ({.e1, .e2, .e3} : Set Ex2Edge) ≠ {.e1, .e2, .e4} := by
    intro h; have := Set.ext_iff.mp h .e3; simp at this
  have hne2 : ({.e1, .e2, .e3} : Set Ex2Edge) ≠ {.e1, .e3, .e4} := by
    intro h; have := Set.ext_iff.mp h .e2; simp at this
  have hne3 : ({.e1, .e2, .e3} : Set Ex2Edge) ≠ {.e2, .e3, .e4} := by
    intro h; have := Set.ext_iff.mp h .e1; simp at this
  have hne4 : ({.e1, .e2, .e3} : Set Ex2Edge) ≠ {.e1, .e2, .e3, .e4} := by
    intro h; have := Set.ext_iff.mp h .e4; simp at this
  have hne5 : ({.e1, .e2, .e4} : Set Ex2Edge) ≠ {.e1, .e3, .e4} := by
    intro h; have := Set.ext_iff.mp h .e2; simp at this
  have hne6 : ({.e1, .e2, .e4} : Set Ex2Edge) ≠ {.e2, .e3, .e4} := by
    intro h; have := Set.ext_iff.mp h .e1; simp at this
  have hne7 : ({.e1, .e2, .e4} : Set Ex2Edge) ≠ {.e1, .e2, .e3, .e4} := by
    intro h; have := Set.ext_iff.mp h .e3; simp at this
  have hne8 : ({.e1, .e3, .e4} : Set Ex2Edge) ≠ {.e2, .e3, .e4} := by
    intro h; have := Set.ext_iff.mp h .e1; simp at this
  have hne9 : ({.e1, .e3, .e4} : Set Ex2Edge) ≠ {.e1, .e2, .e3, .e4} := by
    intro h; have := Set.ext_iff.mp h .e2; simp at this
  have hne10 : ({.e2, .e3, .e4} : Set Ex2Edge) ≠ {.e1, .e2, .e3, .e4} := by
    intro h; have := Set.ext_iff.mp h .e1; simp at this
  simp [S, Finset.sum_insert, hne1, hne2, hne3, hne4, hne5, hne6, hne7, hne8, hne9, hne10,
    h123, h124, h134, h234, h1234]

end Papers.arxiv_2009_11527
