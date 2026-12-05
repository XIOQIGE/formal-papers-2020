module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chong Shen, Xiaoyong Xi, Xiaoquan Xu,
   Dongsheng Zhao, "On open well-filtered spaces", arXiv:2001.07397v3,
   https://arxiv.org/abs/2001.07397v3, DOI: https://doi.org/10.23638/LMCS-16(4:18)2020. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.DomainTopology.OpenWellFiltered

/-!
# Open Well-Filtered Spaces and the Well-Filteredness Hierarchy

This module formalizes Sections 2, 3, and 4 (excluding Example 4.13) of Chong Shen, Xiaoyong Xi,
Xiaoquan Xu, and Dongsheng Zhao, *On open well-filtered spaces* (arXiv:2001.07397v3, *Logical
Methods in Computer Science* 16(4), 2020), built atop the reusable domain-topology infrastructure
in `PaperLib.Topology.DomainTopology`.

Where the source paper imposes a blanket $T_0$ hypothesis across Sections 2--4, every result whose
statement and proof hold on arbitrary topological spaces omits `[T0Space X]`, while results that
genuinely use $T_0$ separation
(`Papers.arxiv_2001_07397.TopologicalSpace.remark1_part1_sierpinski`, unique generic points in
`Papers.arxiv_2001_07397.TopologicalSpace.thm_th_unique_genericPoint_of_coreCompact_openWF` and
`Papers.arxiv_2001_07397.TopologicalSpace.cor_th_unique_genericPoint_of_coreCompact_wellFiltered`,
and unique least upper bounds in
`Papers.arxiv_2001_07397.TopologicalSpace.prop_pro_kou_unique_lub_specialization` and
`Papers.arxiv_2001_07397.TopologicalSpace.prop_pro_kou_unique_lub_specialization_of_countable`)
include `[T0Space X]` explicitly.

## Main declarations

- **Section 2 (Preliminaries)**:
  `Papers.arxiv_2001_07397.TopologicalSpace.saturated_iff_eq_sInter_isOpen`,
  `Papers.arxiv_2001_07397.TopologicalSpace.remark1_part1_sierpinski`,
  `Papers.arxiv_2001_07397.TopologicalSpace.relCompact_subcover_iff_of_isOpen`,
  `Papers.arxiv_2001_07397.TopologicalSpace.relCompact_iUnion_iff_of_isOpen`,
  `Papers.arxiv_2001_07397.TopologicalSpace.relCompact_iff_subset_of_compactSaturated`,
  `Papers.arxiv_2001_07397.TopologicalSpace.relCompactFiltered_iff_filtered_of_compactSaturated`,
  `Papers.arxiv_2001_07397.TopologicalSpace.sober_imp_isWellFiltered`,
  `Papers.arxiv_2001_07397.TopologicalSpace.isOmegaWellFiltered_iff_indexed`,
  `Papers.arxiv_2001_07397.TopologicalSpace.prop_chain_antitone_wf`,
  `Papers.arxiv_2001_07397.TopologicalSpace.lem_llrudin_minimal_irreducible`.
- **Section 3 (Saturated well-filtered spaces)**:
  `Papers.arxiv_2001_07397.TopologicalSpace.exists_subset_of_iInter_saturated`,
  `Papers.arxiv_2001_07397.TopologicalSpace.isSaturatedWellFiltered_iff_indexed`,
  `Papers.arxiv_2001_07397.TopologicalSpace.isSaturatedOmegaWellFiltered_iff_indexed`,
  `Papers.arxiv_2001_07397.TopologicalSpace.prop_sec3_relCompactChain_iff`,
  `Papers.arxiv_2001_07397.TopologicalSpace.prop_comp_nonempty_compactSaturated`,
  `Papers.arxiv_2001_07397.TopologicalSpace.prop_comp_nonempty_compactSaturated_sInter`,
  `Papers.arxiv_2001_07397.TopologicalSpace.prop_chaincomp_nonempty_compactSaturated`,
  `Papers.arxiv_2001_07397.TopologicalSpace.prop_chaincomp_nonempty_compactSaturated_sInter`,
  `Papers.arxiv_2001_07397.TopologicalSpace.thm_th1_saturatedOmegaWF_iff_omegaWF`,
  `Papers.arxiv_2001_07397.TopologicalSpace.thm_th2_saturatedWF_iff_wellFiltered`.
- **Section 4 (Open well-filtered spaces, sobriety, local compactness, and Kou's property)**:
  `Papers.arxiv_2001_07397.TopologicalSpace.exists_subset_of_iInter_open`,
  `Papers.arxiv_2001_07397.TopologicalSpace.isOpenWellFiltered_iff_indexed`,
  `Papers.arxiv_2001_07397.TopologicalSpace.rem_wfiswfo_wellFiltered_imp_openWF`,
  `Papers.arxiv_2001_07397.TopologicalSpace.isOpenOmegaWellFiltered_iff_indexed`,
  `Papers.arxiv_2001_07397.TopologicalSpace.prop_sec4_relCompactChain_iff`,
  `Papers.arxiv_2001_07397.TopologicalSpace.prop45_p1_witness_prop`,
  `Papers.arxiv_2001_07397.TopologicalSpace.prop45_p1_disproof`,
  `Papers.arxiv_2001_07397.TopologicalSpace.prop45_p1_disproof_indexed`,
  `Papers.arxiv_2001_07397.TopologicalSpace.prop46_p2_witness_prop`,
  `Papers.arxiv_2001_07397.TopologicalSpace.prop46_p2_disproof`,
  `Papers.arxiv_2001_07397.TopologicalSpace.repaired_p1_compactSaturated`,
  `Papers.arxiv_2001_07397.TopologicalSpace.repaired_p1_compactSaturated_sInter`,
  `Papers.arxiv_2001_07397.TopologicalSpace.repaired_p1_nonempty_compactSaturated`,
  `Papers.arxiv_2001_07397.TopologicalSpace.repaired_p1_nonempty_compactSaturated_sInter`,
  `Papers.arxiv_2001_07397.TopologicalSpace.repaired_p2_compactSaturated`,
  `Papers.arxiv_2001_07397.TopologicalSpace.repaired_p2_compactSaturated_sInter`,
  `Papers.arxiv_2001_07397.TopologicalSpace.repaired_p2_nonempty_compactSaturated`,
  `Papers.arxiv_2001_07397.TopologicalSpace.repaired_p2_nonempty_compactSaturated_sInter`,
  `Papers.arxiv_2001_07397.TopologicalSpace.thm_th_quasiSober_of_coreCompact_openWF`,
  `Papers.arxiv_2001_07397.TopologicalSpace.thm_th_unique_genericPoint_of_coreCompact_openWF`,
  `Papers.arxiv_2001_07397.TopologicalSpace.cor_th_quasiSober_of_coreCompact_wellFiltered`,
  `Papers.arxiv_2001_07397.TopologicalSpace.cor_th_unique_genericPoint_of_coreCompact_wellFiltered`,
  `Papers.arxiv_2001_07397.TopologicalSpace.thm_th3_locallyCompact_of_coreCompact_openOmegaWF`,
  `Papers.arxiv_2001_07397.TopologicalSpace.cor_c1_coreCompact_iff_locallyCompact_of_wellFiltered`,
  `Papers.arxiv_2001_07397.TopologicalSpace.prop_pro_kou_lub_specialization`,
  `Papers.arxiv_2001_07397.TopologicalSpace.prop_pro_kou_unique_lub_specialization`,
  `Papers.arxiv_2001_07397.TopologicalSpace.prop_pro_kou_lub_specialization_of_countable`,
  `Papers.arxiv_2001_07397.TopologicalSpace.prop_pro_kou_unique_lub_specialization_of_countable`,
  `Papers.arxiv_2001_07397.TopologicalSpace.joint_nonvacuity_coreCompact_openWF_prop`,
  `Papers.arxiv_2001_07397.TopologicalSpace.joint_nonvacuity_wellFiltered_cocountableSetNat`.

## Source correspondence

- `On_Open_well-filtered_spaces_v3_.tex`:
  - Section 2 (Preliminaries, lines 106--202):
    - Saturated-set open-intersection characterization (lines 118--119):
      `Papers.arxiv_2001_07397.TopologicalSpace.saturated_iff_eq_sInter_isOpen`.
    - Remark 2.1(1) (lines 145--146, Sierpiński witness that finite subcovers do not imply
      inclusion): `Papers.arxiv_2001_07397.TopologicalSpace.remark1_part1_sierpinski`.
    - Remark 2.1(2) (lines 148--149, open-target subcover characterization of $A \ll B$):
      `Papers.arxiv_2001_07397.TopologicalSpace.relCompact_subcover_iff_of_isOpen`,
      `Papers.arxiv_2001_07397.TopologicalSpace.relCompact_iUnion_iff_of_isOpen`.
    - Remark 2.1(3) (lines 151--152, compact-saturated collapse of $\ll$ and $\ll$-filteredness):
      `Papers.arxiv_2001_07397.TopologicalSpace.relCompact_iff_subset_of_compactSaturated`,
    `Papers.arxiv_2001_07397.TopologicalSpace.relCompactFiltered_iff_filtered_of_compactSaturated`.
    - Sobriety implies well-filteredness (line 159):
      `Papers.arxiv_2001_07397.TopologicalSpace.sober_imp_isWellFiltered`.
    - Definition 2.2 (lines 163--166, $\omega$-well-filtered spaces via indexed sequences):
      `Papers.arxiv_2001_07397.TopologicalSpace.isOmegaWellFiltered_iff_indexed`.
    - Proposition 2.3 (lines 168--184, descending-chain characterization of
      $\omega$-well-filteredness):
      `Papers.arxiv_2001_07397.TopologicalSpace.prop_chain_antitone_wf`.
    - Lemma 2.4 (lines 187--201, $\ll$-Rudin lemma for $\ll$-filtered families):
      `Papers.arxiv_2001_07397.TopologicalSpace.lem_llrudin_minimal_irreducible`.
  - Section 3 (Saturated well-filtered spaces, lines 204--329):
    - Definition 3.1 (lines 210--213, saturated well-filtered spaces via indexed families):
      `Papers.arxiv_2001_07397.TopologicalSpace.exists_subset_of_iInter_saturated`,
      `Papers.arxiv_2001_07397.TopologicalSpace.isSaturatedWellFiltered_iff_indexed`.
    - Definition 3.2 (lines 215--218, saturated $\omega$-well-filtered spaces via sequences):
      `Papers.arxiv_2001_07397.TopologicalSpace.isSaturatedOmegaWellFiltered_iff_indexed`.
    - Proposition 3.3 (lines 224--228, descending $\ll$-chain characterization of saturated
      $\omega$-well-filteredness):
      `Papers.arxiv_2001_07397.TopologicalSpace.prop_sec3_relCompactChain_iff`.
    - Proposition 3.4 (lines 232--242, nonempty compact saturated intersection of $\ll$-filtered
      nonempty saturated families):
      `Papers.arxiv_2001_07397.TopologicalSpace.prop_comp_nonempty_compactSaturated`,
      `Papers.arxiv_2001_07397.TopologicalSpace.prop_comp_nonempty_compactSaturated_sInter`.
    - Proposition 3.5 (lines 245--247, nonempty compact saturated intersection of countable
      $\ll$-filtered nonempty saturated families):
      `Papers.arxiv_2001_07397.TopologicalSpace.prop_chaincomp_nonempty_compactSaturated`,
      `Papers.arxiv_2001_07397.TopologicalSpace.prop_chaincomp_nonempty_compactSaturated_sInter`.
    - Theorem 3.6 (lines 251--293, saturated $\omega$-well-filtered $\iff$ $\omega$-well-filtered):
      `Papers.arxiv_2001_07397.TopologicalSpace.thm_th1_saturatedOmegaWF_iff_omegaWF`.
    - Theorem 3.7 (lines 296--328, saturated well-filtered $\iff$ well-filtered):
      `Papers.arxiv_2001_07397.TopologicalSpace.thm_th2_saturatedWF_iff_wellFiltered`.
  - Section 4 (Open well-filtered spaces, lines 332--425):
    - Definition 4.1 (lines 337--340, open well-filtered spaces via indexed families):
      `Papers.arxiv_2001_07397.TopologicalSpace.exists_subset_of_iInter_open`,
      `Papers.arxiv_2001_07397.TopologicalSpace.isOpenWellFiltered_iff_indexed`.
    - Remark 4.2 (lines 343--345, well-filtered $\Rightarrow$ open well-filtered):
      `Papers.arxiv_2001_07397.TopologicalSpace.rem_wfiswfo_wellFiltered_imp_openWF`.
    - Definition 4.3 (lines 348--351, open $\omega$-well-filtered spaces via sequences):
      `Papers.arxiv_2001_07397.TopologicalSpace.isOpenOmegaWellFiltered_iff_indexed`.
    - Proposition 4.4 (lines 355--359, descending $\ll$-chain characterization of open
      $\omega$-well-filteredness):
      `Papers.arxiv_2001_07397.TopologicalSpace.prop_sec4_relCompactChain_iff`.
    - Proposition 4.5 and Proposition 4.6 (lines 363--369, unguarded-nonemptiness counterexamples
      on `Prop`, guardless compact-saturated theorems, and memberwise-nonempty intersection
      theorems):
      `Papers.arxiv_2001_07397.TopologicalSpace.prop45_p1_witness_prop`,
      `Papers.arxiv_2001_07397.TopologicalSpace.prop45_p1_disproof`,
      `Papers.arxiv_2001_07397.TopologicalSpace.prop45_p1_disproof_indexed`,
      `Papers.arxiv_2001_07397.TopologicalSpace.prop46_p2_witness_prop`,
      `Papers.arxiv_2001_07397.TopologicalSpace.prop46_p2_disproof`,
      `Papers.arxiv_2001_07397.TopologicalSpace.repaired_p1_compactSaturated`,
      `Papers.arxiv_2001_07397.TopologicalSpace.repaired_p1_compactSaturated_sInter`,
      `Papers.arxiv_2001_07397.TopologicalSpace.repaired_p1_nonempty_compactSaturated`,
      `Papers.arxiv_2001_07397.TopologicalSpace.repaired_p1_nonempty_compactSaturated_sInter`,
      `Papers.arxiv_2001_07397.TopologicalSpace.repaired_p2_compactSaturated`,
      `Papers.arxiv_2001_07397.TopologicalSpace.repaired_p2_compactSaturated_sInter`,
      `Papers.arxiv_2001_07397.TopologicalSpace.repaired_p2_nonempty_compactSaturated`,
      `Papers.arxiv_2001_07397.TopologicalSpace.repaired_p2_nonempty_compactSaturated_sInter`.
    - Theorem 4.7 (lines 371--388, core-compact open well-filtered $\Rightarrow$ sober):
      `Papers.arxiv_2001_07397.TopologicalSpace.thm_th_quasiSober_of_coreCompact_openWF`,
      `Papers.arxiv_2001_07397.TopologicalSpace.thm_th_unique_genericPoint_of_coreCompact_openWF`.
    - Corollary 4.8 (lines 393--395, core-compact well-filtered $\Rightarrow$ sober):
      `Papers.arxiv_2001_07397.TopologicalSpace.cor_th_quasiSober_of_coreCompact_wellFiltered`,
  `Papers.arxiv_2001_07397.TopologicalSpace.cor_th_unique_genericPoint_of_coreCompact_wellFiltered`.
    - Theorem 4.9 (lines 398--405, core-compact open $\omega$-well-filtered $\Rightarrow$ locally
      compact):
      `Papers.arxiv_2001_07397.TopologicalSpace.thm_th3_locallyCompact_of_coreCompact_openOmegaWF`.
    - Corollary 4.11 (lines 414--416, core-compact $\iff$ locally compact on well-filtered spaces):
  `Papers.arxiv_2001_07397.TopologicalSpace.cor_c1_coreCompact_iff_locallyCompact_of_wellFiltered`.
    - Proposition 4.12 (lines 422--424, Kou's countable directed supremum property on
      $\omega$-well-filtered spaces):
      `Papers.arxiv_2001_07397.TopologicalSpace.prop_pro_kou_lub_specialization`,
      `Papers.arxiv_2001_07397.TopologicalSpace.prop_pro_kou_unique_lub_specialization`,
      `Papers.arxiv_2001_07397.TopologicalSpace.prop_pro_kou_lub_specialization_of_countable`,
    `Papers.arxiv_2001_07397.TopologicalSpace.prop_pro_kou_unique_lub_specialization_of_countable`.
    - Intended-domain joint non-vacuity and sharpness witnesses:
      `Papers.arxiv_2001_07397.TopologicalSpace.joint_nonvacuity_coreCompact_openWF_prop`,
      `Papers.arxiv_2001_07397.TopologicalSpace.joint_nonvacuity_wellFiltered_cocountableSetNat`.
-/

public section

open Set Filter Topology
open PaperLib (CoreCompactSpace)
open scoped Cardinal

universe u

namespace Papers.arxiv_2001_07397

open _root_.TopologicalSpace

namespace TopologicalSpace

/-! ### Section 2: Preliminaries -/

section Section2

/-- A subset $A \subseteq X$ of a topological space is saturated (`StableUnderGeneralization A`) if
and only if $A$ equals the intersection of all open subsets containing $A$. -/
theorem saturated_iff_eq_sInter_isOpen {X : Type*} [TopologicalSpace X] {A : Set X} :
    StableUnderGeneralization A ↔ A = ⋂₀ {U : Set X | IsOpen U ∧ A ⊆ U} := by
  constructor
  · intro hsat
    refine Subset.antisymm (subset_sInter fun U hU ↦ hU.2) fun x hx ↦ ?_
    by_contra hxA
    have hsub : A ⊆ (closure ({x} : Set X))ᶜ := fun y hyA hycl ↦
      hxA (hsat (specializes_iff_mem_closure.mpr hycl) hyA)
    exact hx (closure ({x} : Set X))ᶜ ⟨isClosed_closure.isOpen_compl, hsub⟩
      (subset_closure (mem_singleton x))
  · intro hA x y hxy hyA
    rw [hA] at hyA ⊢
    exact fun U hU ↦ hxy.mem_open hU.1 (hyA U hU)

/-- On Sierpiński space `Prop`, the topology is $T_0$ and every open cover of `{False}` admits a
finite subcover of `{True}`, yet `¬ RelCompact {True} {False}` because `{True} ⊈ {False}`. -/
theorem remark1_part1_sierpinski :
    T0Space Prop ∧
      (∀ 𝒮 : Set (Set Prop), (∀ U ∈ 𝒮, IsOpen U) → ({False} : Set Prop) ⊆ ⋃₀ 𝒮 →
        ∃ ℱ ⊆ 𝒮, ℱ.Finite ∧ ({True} : Set Prop) ⊆ ⋃₀ ℱ) ∧
      ¬ RelCompact ({True} : Set Prop) {False} :=
  ⟨t0Space_prop, forall_finite_subcover_prop_true_false, not_relCompact_prop_true_false⟩

/-- When $B \subseteq X$ is open, $A \ll B$ holds if and only if every open set-family cover of $B$
admits a finite subfamily covering $A$. -/
theorem relCompact_subcover_iff_of_isOpen {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hB : IsOpen B) :
    RelCompact A B ↔
      ∀ 𝒮 : Set (Set X), (∀ U ∈ 𝒮, IsOpen U) → B ⊆ ⋃₀ 𝒮 → ∃ ℱ ⊆ 𝒮, ℱ.Finite ∧ A ⊆ ⋃₀ ℱ :=
  relCompact_iff_subcover_of_isOpen hB

/-- When $B \subseteq X$ is open (`X : Type u`), $A \ll B$ holds if and only if every
`Type u`-indexed open cover of $B$ admits a `Finset` subcover of $A$. -/
theorem relCompact_iUnion_iff_of_isOpen {X : Type u} [TopologicalSpace X] {A B : Set X}
    (hB : IsOpen B) :
    RelCompact A B ↔
      ∀ {ι : Type u} (W : ι → Set X), (∀ i : ι, IsOpen (W i)) → B ⊆ ⋃ i, W i →
        ∃ F : Finset ι, A ⊆ ⋃ i ∈ F, W i := by
  rw [relCompact_iff_subcover_of_isOpen hB]
  constructor
  · intro h ι W hW hcov
    exact ((relCompact_iff_subcover_of_isOpen hB).mpr h).exists_finite_subcover_iUnion W hW hcov
  · intro h 𝒮 h𝒮 hcov
    obtain ⟨F, hAF⟩ := h (fun U : 𝒮 ↦ (U : Set X)) (fun U ↦ h𝒮 U.1 U.2)
      (by rwa [← sUnion_eq_iUnion])
    exact ⟨Subtype.val '' (F : Set 𝒮), image_subset_iff.mpr fun U _ ↦ U.2,
      F.finite_toSet.image _, by simpa using hAF⟩

/-- For any compact saturated subset $Q \subseteq X$, $A \ll Q$ is equivalent to $A \subseteq Q$. -/
theorem relCompact_iff_subset_of_compactSaturated {X : Type*} [TopologicalSpace X]
    {A Q : Set X} (hQ : IsCompactSaturated Q) :
    RelCompact A Q ↔ A ⊆ Q :=
  relCompact_iff_subset_of_isCompactSaturated hQ

/-- For a family $\mathcal{A}$ of compact saturated subsets of $X$, $\ll$-filteredness coincides
with downward-directedness under inclusion (`TopologicalSpace.IsFilteredFamily`). -/
theorem relCompactFiltered_iff_filtered_of_compactSaturated {X : Type*} [TopologicalSpace X]
    {𝒜 : Set (Set X)} (hQ : ∀ Q ∈ 𝒜, IsCompactSaturated Q) :
    IsRelCompactFilteredFamily 𝒜 ↔ IsFilteredFamily 𝒜 :=
  isRelCompactFilteredFamily_iff_isFilteredFamily_of_forall_isCompactSaturated hQ

/-- Every quasi-sober topological space is well-filtered. -/
theorem sober_imp_isWellFiltered {X : Type*} [TopologicalSpace X] [QuasiSober X] :
    IsWellFilteredSpace X :=
  IsWellFilteredSpace.of_quasiSober

/-- A topological space $X$ is $\omega$-well-filtered if and only if for every `ℕ`-indexed sequence
$K : \mathbb{N} \to \mathcal{P}(X)$ of compact saturated sets with $\ll$-filtered range and every
open set $U$, $\bigcap_{n \in \mathbb{N}} K_n \subseteq U$ implies $K_n \subseteq U$ for some
$n \in \mathbb{N}$. -/
theorem isOmegaWellFiltered_iff_indexed {X : Type*} [TopologicalSpace X] :
    IsOmegaWellFilteredSpace X ↔
      ∀ ⦃K : ℕ → Set X⦄, IsRelCompactFilteredFamily (Set.range K) →
        (∀ n : ℕ, IsCompactSaturated (K n)) →
        ∀ ⦃U : Set X⦄, IsOpen U → (⋂ n, K n) ⊆ U → ∃ n : ℕ, K n ⊆ U := by
  rw [isOmegaWellFilteredSpace_iff_range]
  refine ⟨fun h K hKrel hKcs U hU hsub ↦ h hKrel.isFilteredFamily hKcs hU hsub,
    fun h K hKfilt hKcs U hU hsub ↦ h ?_ hKcs hU hsub⟩
  exact (isRelCompactFilteredFamily_iff_isFilteredFamily_of_forall_isCompactSaturated
    (forall_mem_range.mpr hKcs)).mpr hKfilt

/-- A topological space $X$ is $\omega$-well-filtered if and only if for every descending chain
$K_0 \supseteq K_1 \supseteq \cdots$ of compact saturated subsets and every open set $U$,
$\bigcap_{n \in \mathbb{N}} K_n \subseteq U$ implies $K_n \subseteq U$ for some $n$. -/
theorem prop_chain_antitone_wf {X : Type*} [TopologicalSpace X] :
    IsOmegaWellFilteredSpace X ↔
      ∀ ⦃K : ℕ → Set X⦄, Antitone K → (∀ n : ℕ, IsCompactSaturated (K n)) →
        ∀ ⦃U : Set X⦄, IsOpen U → (⋂ n, K n) ⊆ U → ∃ n : ℕ, K n ⊆ U :=
  isOmegaWellFilteredSpace_iff_antitone

/-- For any $\ll$-filtered family $\mathcal{A}$ of subsets of a topological space $X$, every closed
subset $C \subseteq X$ intersecting all members of $\mathcal{A}$ contains an inclusion-minimal
closed hitting subset $F \in m(\mathcal{A})$, and any such $F$ is irreducible. -/
theorem lem_llrudin_minimal_irreducible {X : Type*} [TopologicalSpace X]
    {𝒜 : Set (Set X)} (h𝒜 : IsRelCompactFilteredFamily 𝒜)
    {C : Set X} (hC : IsClosed C) (hhit : ∀ A ∈ 𝒜, (C ∩ A).Nonempty) :
    ∃ F ∈ minimalHitCloseds 𝒜, F ⊆ C ∧ IsClosed F ∧ IsIrreducible F :=
  exists_minimal_isIrreducible_hitCloseds_of_isRelCompactFilteredFamily h𝒜
    (mem_hitCloseds_iff.mpr ⟨hC, hhit⟩)

end Section2

/-! ### Section 3: Saturated well-filtered spaces -/

section Section3

/-- In a saturated well-filtered space, if an indexed family $A : \iota \to \mathcal{P}(X)$ of
saturated subsets has $\ll$-filtered range and $\bigcap_{i} A_i \subseteq U$ for an open set $U$,
then $A_i \subseteq U$ for some $i : \iota$. -/
theorem exists_subset_of_iInter_saturated {X : Type*} [TopologicalSpace X]
    [IsSaturatedWellFilteredSpace X] {ι : Type*} {A : ι → Set X}
    (hA : IsRelCompactFilteredFamily (Set.range A))
    (hsat : ∀ i : ι, StableUnderGeneralization (A i))
    {U : Set X} (hU : IsOpen U) (hsub : (⋂ i, A i) ⊆ U) :
    ∃ i : ι, A i ⊆ U := by
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ :=
    IsSaturatedWellFilteredSpace.exists_subset_of_sInter_subset hA
      (forall_mem_range.mpr hsat) hU (by rwa [sInter_range])
  exact ⟨i, hi⟩

/-- Indexed-family characterization of saturated well-filteredness: `X : Type u` is saturated
well-filtered if and only if every `Type u`-indexed family of saturated sets with $\ll$-filtered
range whose intersection lies in an open set $U$ contains a member contained in $U$. -/
theorem isSaturatedWellFiltered_iff_indexed {X : Type u} [TopologicalSpace X] :
    IsSaturatedWellFilteredSpace X ↔
      ∀ {ι : Type u} (A : ι → Set X),
        IsRelCompactFilteredFamily (Set.range A) →
        (∀ i : ι, StableUnderGeneralization (A i)) →
        ∀ ⦃U : Set X⦄, IsOpen U → (⋂ i, A i) ⊆ U → ∃ i : ι, A i ⊆ U := by
  constructor
  · intro hSWF ι A hA hsat U hU hsub
    exact @exists_subset_of_iInter_saturated X _ hSWF ι A hA hsat U hU hsub
  · intro h
    rw [isSaturatedWellFilteredSpace_iff]
    intro 𝒜 h𝒜 hsat U hU hsub
    have hrange : Set.range (Subtype.val : 𝒜 → Set X) = 𝒜 := Subtype.range_coe
    obtain ⟨⟨A₀, hA₀⟩, hA₀U⟩ := h (Subtype.val : 𝒜 → Set X) (hrange.symm ▸ h𝒜)
      (fun i ↦ hsat i.1 i.2) hU (by rwa [← sInter_eq_iInter])
    exact ⟨A₀, hA₀, hA₀U⟩

/-- Sequence characterization of saturated $\omega$-well-filteredness: $X$ is saturated
$\omega$-well-filtered if and only if for every sequence $A : \mathbb{N} \to \mathcal{P}(X)$ of
saturated sets with $\ll$-filtered range and every open set $U$,
$\bigcap_{n \in \mathbb{N}} A_n \subseteq U$ implies $A_n \subseteq U$ for some $n$. -/
theorem isSaturatedOmegaWellFiltered_iff_indexed {X : Type*} [TopologicalSpace X] :
    IsSaturatedOmegaWellFilteredSpace X ↔
      ∀ ⦃A : ℕ → Set X⦄, IsRelCompactFilteredFamily (Set.range A) →
        (∀ n : ℕ, StableUnderGeneralization (A n)) →
        ∀ ⦃U : Set X⦄, IsOpen U → (⋂ n, A n) ⊆ U → ∃ n : ℕ, A n ⊆ U :=
  isSaturatedOmegaWellFilteredSpace_iff_range

/-- Descending $\ll$-chain characterization of saturated $\omega$-well-filteredness: $X$ is
saturated $\omega$-well-filtered if and only if for every descending $\ll$-chain of saturated sets
and every open set $U$, $\bigcap_{n \in \mathbb{N}} A_n \subseteq U$ implies $A_n \subseteq U$ for
some $n \in \mathbb{N}$. -/
theorem prop_sec3_relCompactChain_iff {X : Type*} [TopologicalSpace X] :
    IsSaturatedOmegaWellFilteredSpace X ↔
      ∀ ⦃A : ℕ → Set X⦄, IsRelCompactChain A →
        (∀ n : ℕ, StableUnderGeneralization (A n)) →
        ∀ ⦃U : Set X⦄, IsOpen U → (⋂ n, A n) ⊆ U → ∃ n : ℕ, A n ⊆ U :=
  isSaturatedOmegaWellFilteredSpace_iff_isRelCompactChain

/-- In a saturated well-filtered space, the intersection $\bigcap_{i} A_i$ of any indexed family of
nonempty saturated subsets with $\ll$-filtered range is nonempty and compact saturated. -/
theorem prop_comp_nonempty_compactSaturated {X : Type*} [TopologicalSpace X]
    [IsSaturatedWellFilteredSpace X] {ι : Type*} {A : ι → Set X}
    (hA : IsRelCompactFilteredFamily (Set.range A))
    (hsat : ∀ i : ι, StableUnderGeneralization (A i))
    (hne : ∀ i : ι, (A i).Nonempty) :
    (⋂ i, A i).Nonempty ∧ IsCompactSaturated (⋂ i, A i) := by
  simpa only [sInter_range] using
    IsSaturatedWellFilteredSpace.nonempty_and_isCompactSaturated_sInter hA
      (forall_mem_range.mpr hsat) (forall_mem_range.mpr hne)

/-- Set-family form of nonempty compact-saturated intersections in saturated well-filtered spaces:
for any $\ll$-filtered family $\mathcal{A}$ of nonempty saturated subsets, `⋂₀ 𝒜` is nonempty and
compact saturated. -/
theorem prop_comp_nonempty_compactSaturated_sInter {X : Type*} [TopologicalSpace X]
    [IsSaturatedWellFilteredSpace X] {𝒜 : Set (Set X)}
    (h𝒜 : IsRelCompactFilteredFamily 𝒜)
    (hsat : ∀ A ∈ 𝒜, StableUnderGeneralization A)
    (hne : ∀ A ∈ 𝒜, A.Nonempty) :
    (⋂₀ 𝒜).Nonempty ∧ IsCompactSaturated (⋂₀ 𝒜) :=
  IsSaturatedWellFilteredSpace.nonempty_and_isCompactSaturated_sInter h𝒜 hsat hne

/-- In a saturated $\omega$-well-filtered space, the intersection $\bigcap_{n \in \mathbb{N}} A_n$
of any sequence of nonempty saturated subsets with $\ll$-filtered range is nonempty and compact
saturated. -/
theorem prop_chaincomp_nonempty_compactSaturated {X : Type*} [TopologicalSpace X]
    [IsSaturatedOmegaWellFilteredSpace X] {A : ℕ → Set X}
    (hA : IsRelCompactFilteredFamily (Set.range A))
    (hsat : ∀ n : ℕ, StableUnderGeneralization (A n))
    (hne : ∀ n : ℕ, (A n).Nonempty) :
    (⋂ n, A n).Nonempty ∧ IsCompactSaturated (⋂ n, A n) := by
  simpa only [sInter_range] using
    IsSaturatedOmegaWellFilteredSpace.nonempty_and_isCompactSaturated_sInter hA
      (countable_range A) (forall_mem_range.mpr hsat) (forall_mem_range.mpr hne)

/-- Set-family form of countable nonempty compact-saturated intersections in saturated
$\omega$-well-filtered spaces. -/
theorem prop_chaincomp_nonempty_compactSaturated_sInter {X : Type*} [TopologicalSpace X]
    [IsSaturatedOmegaWellFilteredSpace X] {𝒜 : Set (Set X)}
    (h𝒜 : IsRelCompactFilteredFamily 𝒜) (hcnt : 𝒜.Countable)
    (hsat : ∀ A ∈ 𝒜, StableUnderGeneralization A)
    (hne : ∀ A ∈ 𝒜, A.Nonempty) :
    (⋂₀ 𝒜).Nonempty ∧ IsCompactSaturated (⋂₀ 𝒜) :=
  IsSaturatedOmegaWellFilteredSpace.nonempty_and_isCompactSaturated_sInter h𝒜 hcnt hsat hne

/-- A topological space is saturated $\omega$-well-filtered if and only if it is
$\omega$-well-filtered. -/
theorem thm_th1_saturatedOmegaWF_iff_omegaWF {X : Type*} [TopologicalSpace X] :
    IsSaturatedOmegaWellFilteredSpace X ↔ IsOmegaWellFilteredSpace X :=
  isSaturatedOmegaWellFilteredSpace_iff_isOmegaWellFilteredSpace

/-- A topological space is saturated well-filtered if and only if it is well-filtered. -/
theorem thm_th2_saturatedWF_iff_wellFiltered {X : Type*} [TopologicalSpace X] :
    IsSaturatedWellFilteredSpace X ↔ IsWellFilteredSpace X :=
  isSaturatedWellFilteredSpace_iff_isWellFilteredSpace

end Section3

/-! ### Section 4: Open well-filtered spaces, sobriety, and local compactness -/

section Section4Definitions

/-- In an open well-filtered space, if an arbitrary indexed family $U : \iota \to \mathcal{P}(X)$
of open subsets has $\ll$-filtered range and $\bigcap_{i} U_i \subseteq V$ for an open set $V$, then
$U_i \subseteq V$ for some $i : \iota$. -/
theorem exists_subset_of_iInter_open {X : Type*} [TopologicalSpace X]
    [IsOpenWellFilteredSpace X] {ι : Type*} {U : ι → Set X}
    (hU : IsRelCompactFilteredFamily (Set.range U))
    (hopen : ∀ i : ι, IsOpen (U i))
    {V : Set X} (hV : IsOpen V) (hsub : (⋂ i, U i) ⊆ V) :
    ∃ i : ι, U i ⊆ V := by
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ :=
    IsOpenWellFilteredSpace.exists_subset_of_sInter_subset hU
      (forall_mem_range.mpr hopen) hV (by rwa [sInter_range])
  exact ⟨i, hi⟩

/-- Indexed-family characterization of open well-filteredness: `X : Type u` is open well-filtered
if and only if every `Type u`-indexed family of open sets with $\ll$-filtered range whose
intersection lies in an open set $V$ contains a member contained in $V$. -/
theorem isOpenWellFiltered_iff_indexed {X : Type u} [TopologicalSpace X] :
    IsOpenWellFilteredSpace X ↔
      ∀ {ι : Type u} (U : ι → Set X),
        IsRelCompactFilteredFamily (Set.range U) →
        (∀ i : ι, IsOpen (U i)) →
        ∀ ⦃V : Set X⦄, IsOpen V → (⋂ i, U i) ⊆ V → ∃ i : ι, U i ⊆ V := by
  constructor
  · intro hOWF ι U hU hopen V hV hsub
    exact @exists_subset_of_iInter_open X _ hOWF ι U hU hopen V hV hsub
  · intro h
    rw [isOpenWellFilteredSpace_iff]
    intro 𝒰 h𝒰 hopen V hV hsub
    have hrange : Set.range (Subtype.val : 𝒰 → Set X) = 𝒰 := Subtype.range_coe
    obtain ⟨⟨U₀, hU₀⟩, hU₀V⟩ := h (Subtype.val : 𝒰 → Set X) (hrange.symm ▸ h𝒰)
      (fun i ↦ hopen i.1 i.2) hV (by rwa [← sInter_eq_iInter])
    exact ⟨U₀, hU₀, hU₀V⟩

/-- Every well-filtered topological space is open well-filtered. -/
theorem rem_wfiswfo_wellFiltered_imp_openWF {X : Type*} [TopologicalSpace X]
    [IsWellFilteredSpace X] :
    IsOpenWellFilteredSpace X :=
  IsWellFilteredSpace.isOpenWellFilteredSpace

/-- Sequence characterization of open $\omega$-well-filteredness: $X$ is open
$\omega$-well-filtered if and only if for every sequence $U : \mathbb{N} \to \mathcal{P}(X)$ of open
sets with $\ll$-filtered range and every open set $V$, $\bigcap_{n \in \mathbb{N}} U_n \subseteq V$
implies $U_n \subseteq V$ for some $n \in \mathbb{N}$. -/
theorem isOpenOmegaWellFiltered_iff_indexed {X : Type*} [TopologicalSpace X] :
    IsOpenOmegaWellFilteredSpace X ↔
      ∀ ⦃U : ℕ → Set X⦄, IsRelCompactFilteredFamily (Set.range U) →
        (∀ n : ℕ, IsOpen (U n)) →
        ∀ ⦃V : Set X⦄, IsOpen V → (⋂ n, U n) ⊆ V → ∃ n : ℕ, U n ⊆ V :=
  isOpenOmegaWellFilteredSpace_iff_range

/-- Descending $\ll$-chain characterization of open $\omega$-well-filteredness: $X$ is open
$\omega$-well-filtered if and only if for every descending $\ll$-chain of open sets and every open
set $V$, $\bigcap_{n \in \mathbb{N}} U_n \subseteq V$ implies $U_n \subseteq V$ for some
$n \in \mathbb{N}$. -/
theorem prop_sec4_relCompactChain_iff {X : Type*} [TopologicalSpace X] :
    IsOpenOmegaWellFilteredSpace X ↔
      ∀ ⦃U : ℕ → Set X⦄, IsRelCompactChain U → (∀ n : ℕ, IsOpen (U n)) →
        ∀ ⦃V : Set X⦄, IsOpen V → (⋂ n, U n) ⊆ V → ∃ n : ℕ, U n ⊆ V :=
  isOpenOmegaWellFilteredSpace_iff_isRelCompactChain

end Section4Definitions

section Section4Propositions45And46

/-- Counterexample witness on Sierpiński space `Prop`: `Prop` is $T_0$ and open well-filtered, and
`{(∅ : Set Prop)}` is a $\ll$-filtered family of open sets whose intersection is empty. -/
theorem prop45_p1_witness_prop :
    T0Space Prop ∧
      IsOpenWellFilteredSpace Prop ∧
      IsRelCompactFilteredFamily ({(∅ : Set Prop)} : Set (Set Prop)) ∧
      (∀ U ∈ ({(∅ : Set Prop)} : Set (Set Prop)), IsOpen U) ∧
      ⋂₀ ({(∅ : Set Prop)} : Set (Set Prop)) = ∅ :=
  ⟨t0Space_prop, isOpenWellFilteredSpace_prop, sInter_singleton_empty_prop.1,
    sInter_singleton_empty_prop.2.1, sInter_singleton_empty_prop.2.2⟩

/-- Disproof of the literal unguarded set-family nonemptiness claim for $\ll$-filtered open families
in $T_0$ open well-filtered spaces. -/
theorem prop45_p1_disproof :
    ¬ (∀ (X : Type) [TopologicalSpace X] [T0Space X] [IsOpenWellFilteredSpace X]
        (𝒰 : Set (Set X)),
        IsRelCompactFilteredFamily 𝒰 → (∀ U ∈ 𝒰, IsOpen U) →
          (⋂₀ 𝒰).Nonempty ∧ IsCompactSaturated (⋂₀ 𝒰)) := by
  intro h
  obtain ⟨hT0, hOWF, hrel, hopen, hempty⟩ := prop45_p1_witness_prop
  have hne := (@h Prop inferInstance hT0 hOWF {(∅ : Set Prop)} hrel hopen).1
  exact not_nonempty_empty (hempty ▸ hne)

/-- Disproof of the literal unguarded indexed-family nonemptiness claim for $\ll$-filtered indexed
open families in $T_0$ open well-filtered spaces. -/
theorem prop45_p1_disproof_indexed :
    ¬ (∀ (X : Type) [TopologicalSpace X] [T0Space X] [IsOpenWellFilteredSpace X]
        (ι : Type) (U : ι → Set X),
        IsRelCompactFilteredFamily (Set.range U) → (∀ i : ι, IsOpen (U i)) →
          (⋂ i, U i).Nonempty ∧ IsCompactSaturated (⋂ i, U i)) := by
  intro h
  have hT0 : T0Space Prop := prop45_p1_witness_prop.1
  have hOWF : IsOpenWellFilteredSpace Prop := prop45_p1_witness_prop.2.1
  have hrel : IsRelCompactFilteredFamily ({(∅ : Set Prop)} : Set (Set Prop)) :=
    prop45_p1_witness_prop.2.2.1
  have hrange : Set.range (fun _ : PUnit ↦ (∅ : Set Prop)) = {(∅ : Set Prop)} :=
    Set.range_const
  have hne := (@h Prop inferInstance hT0 hOWF PUnit (fun _ ↦ ∅)
    (hrange.symm ▸ hrel) (fun _ ↦ isOpen_empty)).1
  rw [iInter_const] at hne
  exact not_nonempty_empty hne

/-- Counterexample witness on Sierpiński space `Prop` for countable open families: `Prop` is $T_0$
and open $\omega$-well-filtered, and the constant sequence `fun _ : ℕ ↦ (∅ : Set Prop)` has
$\ll$-filtered range of open sets with empty intersection. -/
theorem prop46_p2_witness_prop :
    T0Space Prop ∧
      IsOpenOmegaWellFilteredSpace Prop ∧
      IsRelCompactFilteredFamily (Set.range (fun _ : ℕ ↦ (∅ : Set Prop))) ∧
      (∀ n : ℕ, IsOpen ((fun _ : ℕ ↦ (∅ : Set Prop)) n)) ∧
      (⋂ n : ℕ, (fun _ : ℕ ↦ (∅ : Set Prop)) n) = ∅ := by
  have hT0 : T0Space Prop := prop45_p1_witness_prop.1
  have hOWF : IsOpenWellFilteredSpace Prop := prop45_p1_witness_prop.2.1
  have hrel : IsRelCompactFilteredFamily ({(∅ : Set Prop)} : Set (Set Prop)) :=
    prop45_p1_witness_prop.2.2.1
  have hOOWF : IsOpenOmegaWellFilteredSpace Prop :=
    @IsOpenWellFilteredSpace.isOpenOmegaWellFilteredSpace Prop _ hOWF
  have hrange : Set.range (fun _ : ℕ ↦ (∅ : Set Prop)) = {(∅ : Set Prop)} :=
    Set.range_const
  exact ⟨hT0, hOOWF, hrange.symm ▸ hrel, fun _ ↦ isOpen_empty, iInter_const (∅ : Set Prop)⟩

/-- Disproof of the literal unguarded countable-sequence nonemptiness claim for $\ll$-filtered open
sequences in $T_0$ open $\omega$-well-filtered spaces. -/
theorem prop46_p2_disproof :
    ¬ (∀ (X : Type) [TopologicalSpace X] [T0Space X] [IsOpenOmegaWellFilteredSpace X]
        (U : ℕ → Set X),
        IsRelCompactFilteredFamily (Set.range U) → (∀ n : ℕ, IsOpen (U n)) →
          (⋂ n, U n).Nonempty ∧ IsCompactSaturated (⋂ n, U n)) := by
  intro h
  obtain ⟨hT0, hOOWF, hrel, hopen, hempty⟩ := prop46_p2_witness_prop
  have hne := (@h Prop inferInstance hT0 hOOWF (fun _ ↦ ∅) hrel hopen).1
  exact not_nonempty_empty (hempty ▸ hne)

/-- Guardless compact-saturated intersection theorem for open well-filtered spaces (indexed form):
for any indexed family $U : \iota \to \mathcal{P}(X)$ of open sets with $\ll$-filtered range,
$\bigcap_{i} U_i$ is compact saturated (without requiring nonemptiness of the members). -/
theorem repaired_p1_compactSaturated {X : Type*} [TopologicalSpace X]
    [IsOpenWellFilteredSpace X] {ι : Type*} {U : ι → Set X}
    (hU : IsRelCompactFilteredFamily (Set.range U)) (hopen : ∀ i : ι, IsOpen (U i)) :
    IsCompactSaturated (⋂ i, U i) := by
  simpa only [sInter_range] using
    IsOpenWellFilteredSpace.isCompactSaturated_sInter hU (forall_mem_range.mpr hopen)

/-- Guardless compact-saturated intersection theorem for open well-filtered spaces (set-family
form): for any $\ll$-filtered family $\mathcal{U}$ of open sets, `⋂₀ 𝒰` is compact saturated. -/
theorem repaired_p1_compactSaturated_sInter {X : Type*} [TopologicalSpace X]
    [IsOpenWellFilteredSpace X] {𝒰 : Set (Set X)}
    (h𝒰 : IsRelCompactFilteredFamily 𝒰) (hopen : ∀ U ∈ 𝒰, IsOpen U) :
    IsCompactSaturated (⋂₀ 𝒰) :=
  IsOpenWellFilteredSpace.isCompactSaturated_sInter h𝒰 hopen

/-- Nonempty compact-saturated intersection theorem for open well-filtered spaces (indexed form):
for any indexed family $U : \iota \to \mathcal{P}(X)$ of nonempty open sets with $\ll$-filtered
range, $\bigcap_{i} U_i$ is nonempty and compact saturated. -/
theorem repaired_p1_nonempty_compactSaturated {X : Type*} [TopologicalSpace X]
    [IsOpenWellFilteredSpace X] {ι : Type*} {U : ι → Set X}
    (hU : IsRelCompactFilteredFamily (Set.range U)) (hopen : ∀ i : ι, IsOpen (U i))
    (hne : ∀ i : ι, (U i).Nonempty) :
    (⋂ i, U i).Nonempty ∧ IsCompactSaturated (⋂ i, U i) := by
  simpa only [sInter_range] using
    IsOpenWellFilteredSpace.nonempty_and_isCompactSaturated_sInter hU
      (forall_mem_range.mpr hopen) (forall_mem_range.mpr hne)

/-- Nonempty compact-saturated intersection theorem for open well-filtered spaces (set-family
form): for any $\ll$-filtered family $\mathcal{U}$ of nonempty open sets, `⋂₀ 𝒰` is nonempty and
compact saturated. -/
theorem repaired_p1_nonempty_compactSaturated_sInter {X : Type*} [TopologicalSpace X]
    [IsOpenWellFilteredSpace X] {𝒰 : Set (Set X)}
    (h𝒰 : IsRelCompactFilteredFamily 𝒰) (hopen : ∀ U ∈ 𝒰, IsOpen U)
    (hne : ∀ U ∈ 𝒰, U.Nonempty) :
    (⋂₀ 𝒰).Nonempty ∧ IsCompactSaturated (⋂₀ 𝒰) :=
  IsOpenWellFilteredSpace.nonempty_and_isCompactSaturated_sInter h𝒰 hopen hne

/-- Guardless compact-saturated intersection theorem for open $\omega$-well-filtered spaces
(sequence form): for any sequence $U : \mathbb{N} \to \mathcal{P}(X)$ of open sets with
$\ll$-filtered range, $\bigcap_{n \in \mathbb{N}} U_n$ is compact saturated. -/
theorem repaired_p2_compactSaturated {X : Type*} [TopologicalSpace X]
    [IsOpenOmegaWellFilteredSpace X] {U : ℕ → Set X}
    (hU : IsRelCompactFilteredFamily (Set.range U)) (hopen : ∀ n : ℕ, IsOpen (U n)) :
    IsCompactSaturated (⋂ n, U n) := by
  simpa only [sInter_range] using
    IsOpenOmegaWellFilteredSpace.isCompactSaturated_sInter hU (countable_range U)
      (forall_mem_range.mpr hopen)

/-- Guardless compact-saturated intersection theorem for open $\omega$-well-filtered spaces
(countable set-family form). -/
theorem repaired_p2_compactSaturated_sInter {X : Type*} [TopologicalSpace X]
    [IsOpenOmegaWellFilteredSpace X] {𝒰 : Set (Set X)}
    (h𝒰 : IsRelCompactFilteredFamily 𝒰) (hcnt : 𝒰.Countable) (hopen : ∀ U ∈ 𝒰, IsOpen U) :
    IsCompactSaturated (⋂₀ 𝒰) :=
  IsOpenOmegaWellFilteredSpace.isCompactSaturated_sInter h𝒰 hcnt hopen

/-- Nonempty compact-saturated intersection theorem for open $\omega$-well-filtered spaces
(sequence form): for any sequence $U : \mathbb{N} \to \mathcal{P}(X)$ of nonempty open sets with
$\ll$-filtered range, $\bigcap_{n \in \mathbb{N}} U_n$ is nonempty and compact saturated. -/
theorem repaired_p2_nonempty_compactSaturated {X : Type*} [TopologicalSpace X]
    [IsOpenOmegaWellFilteredSpace X] {U : ℕ → Set X}
    (hU : IsRelCompactFilteredFamily (Set.range U)) (hopen : ∀ n : ℕ, IsOpen (U n))
    (hne : ∀ n : ℕ, (U n).Nonempty) :
    (⋂ n, U n).Nonempty ∧ IsCompactSaturated (⋂ n, U n) := by
  simpa only [sInter_range] using
    IsOpenOmegaWellFilteredSpace.nonempty_and_isCompactSaturated_sInter hU (countable_range U)
      (forall_mem_range.mpr hopen) (forall_mem_range.mpr hne)

/-- Nonempty compact-saturated intersection theorem for open $\omega$-well-filtered spaces
(countable set-family form). -/
theorem repaired_p2_nonempty_compactSaturated_sInter {X : Type*} [TopologicalSpace X]
    [IsOpenOmegaWellFilteredSpace X] {𝒰 : Set (Set X)}
    (h𝒰 : IsRelCompactFilteredFamily 𝒰) (hcnt : 𝒰.Countable) (hopen : ∀ U ∈ 𝒰, IsOpen U)
    (hne : ∀ U ∈ 𝒰, U.Nonempty) :
    (⋂₀ 𝒰).Nonempty ∧ IsCompactSaturated (⋂₀ 𝒰) :=
  IsOpenOmegaWellFilteredSpace.nonempty_and_isCompactSaturated_sInter h𝒰 hcnt hopen hne

end Section4Propositions45And46

section Section4MainTheorems

/-- Every core-compact open well-filtered topological space is quasi-sober. -/
theorem thm_th_quasiSober_of_coreCompact_openWF {X : Type*} [TopologicalSpace X]
    [CoreCompactSpace X] [IsOpenWellFilteredSpace X] :
    QuasiSober X :=
  quasiSober_of_coreCompactSpace_of_isOpenWellFilteredSpace

/-- In a $T_0$ core-compact open well-filtered space, every irreducible closed subset has a unique
generic point (sobriety). -/
theorem thm_th_unique_genericPoint_of_coreCompact_openWF {X : Type*} [TopologicalSpace X]
    [T0Space X] [CoreCompactSpace X] [IsOpenWellFilteredSpace X]
    {A : Set X} (hA : IsIrreducible A) (hAcl : IsClosed A) :
    ∃! x : X, IsGenericPoint x A :=
  existsUnique_isGenericPoint_of_coreCompactSpace_of_isOpenWellFilteredSpace hA hAcl

/-- Every core-compact well-filtered topological space is quasi-sober. -/
theorem cor_th_quasiSober_of_coreCompact_wellFiltered {X : Type*} [TopologicalSpace X]
    [CoreCompactSpace X] [IsWellFilteredSpace X] :
    QuasiSober X :=
  quasiSober_of_coreCompactSpace_of_isWellFilteredSpace

/-- In a $T_0$ core-compact well-filtered space, every irreducible closed subset has a unique
generic point (answering the Jia--Jung problem). -/
theorem cor_th_unique_genericPoint_of_coreCompact_wellFiltered {X : Type*} [TopologicalSpace X]
    [T0Space X] [CoreCompactSpace X] [IsWellFilteredSpace X]
    {A : Set X} (hA : IsIrreducible A) (hAcl : IsClosed A) :
    ∃! x : X, IsGenericPoint x A :=
  existsUnique_isGenericPoint_of_coreCompactSpace_of_isWellFilteredSpace hA hAcl

/-- Every core-compact open $\omega$-well-filtered topological space is locally compact. -/
theorem thm_th3_locallyCompact_of_coreCompact_openOmegaWF {X : Type*} [TopologicalSpace X]
    [CoreCompactSpace X] [IsOpenOmegaWellFilteredSpace X] :
    LocallyCompactSpace X :=
  locallyCompactSpace_of_coreCompactSpace_of_isOpenOmegaWellFilteredSpace

/-- A well-filtered topological space is core-compact if and only if it is locally compact. -/
theorem cor_c1_coreCompact_iff_locallyCompact_of_wellFiltered {X : Type*} [TopologicalSpace X]
    [IsWellFilteredSpace X] :
    CoreCompactSpace X ↔ LocallyCompactSpace X :=
  coreCompactSpace_iff_locallyCompactSpace_of_isWellFilteredSpace

/-- In an $\omega$-well-filtered space, every specialization-directed subset $D \subseteq X$ of
cardinality at most $\aleph_0$ admits a least upper bound in `Specialization X`. -/
theorem prop_pro_kou_lub_specialization {X : Type*} [TopologicalSpace X]
    [IsOmegaWellFilteredSpace X] {D : Set X} (hD : IsDirectedSet D)
    (hcard : #D ≤ Cardinal.aleph0) :
    ∃ u : Specialization X, IsLUB (Specialization.ofEquiv ⁻¹' D) u :=
  hD.exists_isLUB_specialization_of_cardinal_le hcard

/-- In a $T_0$ $\omega$-well-filtered space, every specialization-directed subset $D \subseteq X$
of cardinality at most $\aleph_0$ admits a unique least upper bound in `Specialization X`. -/
theorem prop_pro_kou_unique_lub_specialization {X : Type*} [TopologicalSpace X]
    [T0Space X] [IsOmegaWellFilteredSpace X] {D : Set X} (hD : IsDirectedSet D)
    (hcard : #D ≤ Cardinal.aleph0) :
    ∃! u : Specialization X, IsLUB (Specialization.ofEquiv ⁻¹' D) u :=
  hD.existsUnique_isLUB_specialization_of_cardinal_le hcard

/-- Countable-set form of Kou's directed supremum property on $\omega$-well-filtered spaces (without
$T_0$ separation). -/
theorem prop_pro_kou_lub_specialization_of_countable {X : Type*} [TopologicalSpace X]
    [IsOmegaWellFilteredSpace X] {D : Set X} (hD : IsDirectedSet D) (hcnt : D.Countable) :
    ∃ u : Specialization X, IsLUB (Specialization.ofEquiv ⁻¹' D) u :=
  hD.exists_isLUB_specialization_of_countable hcnt

/-- Countable-set form of Kou's unique directed supremum property on $T_0$ $\omega$-well-filtered
spaces. -/
theorem prop_pro_kou_unique_lub_specialization_of_countable {X : Type*} [TopologicalSpace X]
    [T0Space X] [IsOmegaWellFilteredSpace X] {D : Set X} (hD : IsDirectedSet D)
    (hcnt : D.Countable) :
    ∃! u : Specialization X, IsLUB (Specialization.ofEquiv ⁻¹' D) u :=
  hD.existsUnique_isLUB_specialization_of_countable hcnt

end Section4MainTheorems

/-! ### Intended-domain joint non-vacuity and sharpness witnesses -/

section JointNonVacuity

/-- Joint non-vacuity on the non-Hausdorff, non-regular $T_0$ Sierpiński space `Prop`: `Prop`
simultaneously satisfies `Nontrivial`, `T0Space`, `¬ RegularSpace`, `CoreCompactSpace`,
`IsWellFilteredSpace`, `IsOmegaWellFilteredSpace`, `IsOpenWellFilteredSpace`,
`IsOpenOmegaWellFilteredSpace`, `QuasiSober`, and `LocallyCompactSpace`; admits the nonempty
$\ll$-filtered open family `{{True}}` with nonempty compact saturated intersection; admits the
two-point irreducible closed set `Set.univ` with a unique generic point; and admits the two-point
directed set `Set.univ` of cardinality at most $\aleph_0$ with a unique specialization supremum. -/
theorem joint_nonvacuity_coreCompact_openWF_prop :
    Nontrivial Prop ∧
      T0Space Prop ∧
      ¬ RegularSpace Prop ∧
      CoreCompactSpace Prop ∧
      IsWellFilteredSpace Prop ∧
      IsOmegaWellFilteredSpace Prop ∧
      IsOpenWellFilteredSpace Prop ∧
      IsOpenOmegaWellFilteredSpace Prop ∧
      QuasiSober Prop ∧
      LocallyCompactSpace Prop ∧
      (IsRelCompactFilteredFamily ({({True} : Set Prop)} : Set (Set Prop)) ∧
        (∀ U ∈ ({({True} : Set Prop)} : Set (Set Prop)), IsOpen U ∧ U.Nonempty) ∧
        (⋂₀ ({({True} : Set Prop)} : Set (Set Prop))).Nonempty ∧
        IsCompactSaturated (⋂₀ ({({True} : Set Prop)} : Set (Set Prop)))) ∧
      (IsIrreducible (Set.univ : Set Prop) ∧ IsClosed (Set.univ : Set Prop) ∧
        ∃! x : Prop, IsGenericPoint x (Set.univ : Set Prop)) ∧
      (IsDirectedSet (Set.univ : Set Prop) ∧ #(Set.univ : Set Prop) ≤ Cardinal.aleph0 ∧
        ∃! u : Specialization Prop,
          IsLUB (Specialization.ofEquiv ⁻¹' (Set.univ : Set Prop)) u) := by
  let hT0 : T0Space Prop := t0Space_prop
  let hQS : QuasiSober Prop := quasiSober_prop
  have hfin_prop : (Set.univ : Set Prop).Finite := by
    have huniv : (Set.univ : Set Prop) = {True, False} := by
      ext p
      simp only [mem_univ, mem_insert_iff, mem_singleton_iff, true_iff]
      by_cases hp : p
      · exact Or.inl (eq_true hp)
      · exact Or.inr (eq_false hp)
    rw [huniv]
    exact (finite_singleton False).insert True
  let hCC : CoreCompactSpace Prop := by
    let _ : LocallyCompactSpace Prop :=
      ⟨fun _ n hn ↦ ⟨n, hn, Subset.rfl, (hfin_prop.subset (subset_univ n)).isCompact⟩⟩
    exact inferInstance
  let hWF : IsWellFilteredSpace Prop := IsWellFilteredSpace.of_quasiSober
  let hOWF : IsOmegaWellFilteredSpace Prop := IsWellFilteredSpace.isOmegaWellFilteredSpace
  let hOpenWF : IsOpenWellFilteredSpace Prop := isOpenWellFilteredSpace_prop
  let hOpenOWF : IsOpenOmegaWellFilteredSpace Prop :=
    IsOpenWellFilteredSpace.isOpenOmegaWellFilteredSpace
  let hLC : LocallyCompactSpace Prop := thm_th3_locallyCompact_of_coreCompact_openOmegaWF
  have hTrue_spec : ∀ p : Prop, True ⤳ p := fun p ↦ by
    by_cases hp : p
    · exact (eq_true hp).symm ▸ specializes_rfl
    · have hpF : p = False := eq_false hp
      subst hpF
      exact specializes_iff_nhds.mpr (nhds_false ▸ le_top)
  have hcl_true : closure ({True} : Set Prop) = Set.univ :=
    Subset.antisymm (subset_univ _) fun p _ ↦ specializes_iff_mem_closure.mp (hTrue_spec p)
  have hNotReg : ¬ RegularSpace Prop := by
    intro _
    have hmem : ({True} : Set Prop) ∈ 𝓝 True :=
      isOpen_singleton_true.mem_nhds (mem_singleton True)
    obtain ⟨s, ⟨hs_nhds, hs_closed⟩, hs_sub⟩ := (closed_nhds_basis True).mem_iff.mp hmem
    have hTrue_s : ({True} : Set Prop) ⊆ s := singleton_subset_iff.mpr (mem_of_mem_nhds hs_nhds)
    have hFalse_s : False ∈ s := by
      have : Set.univ ⊆ s := by
        rw [← hcl_true, ← hs_closed.closure_eq]
        exact closure_mono hTrue_s
      exact this (mem_univ False)
    have hFT : False = True := hs_sub hFalse_s
    exact Eq.mp hFT.symm trivial
  have hirr_univ : IsIrreducible (Set.univ : Set Prop) := hcl_true ▸ isIrreducible_singleton.closure
  have hdir_univ : IsDirectedSet (Set.univ : Set Prop) :=
    isDirectedSet_iff.mpr ⟨⟨True, mem_univ True⟩,
      fun x _ y _ ↦ ⟨True, mem_univ True, hTrue_spec x, hTrue_spec y⟩⟩
  have hcard_univ : #(Set.univ : Set Prop) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have hrel_true : IsRelCompactFilteredFamily ({({True} : Set Prop)} : Set (Set Prop)) := by
    refine isRelCompactFilteredFamily_iff.mpr ⟨⟨{True}, mem_singleton _⟩, fun A₁ A₂ h₁ h₂ ↦ ?_⟩
    rw [mem_singleton_iff] at h₁ h₂
    subst h₁ h₂
    exact ⟨{True}, mem_singleton _, isCompact_singleton.relCompact_self,
      isCompact_singleton.relCompact_self⟩
  have hopen_true : ∀ U ∈ ({({True} : Set Prop)} : Set (Set Prop)), IsOpen U := fun U hU ↦
    mem_singleton_iff.mp hU ▸ isOpen_singleton_true
  have hne_true : ∀ U ∈ ({({True} : Set Prop)} : Set (Set Prop)), U.Nonempty := fun U hU ↦
    mem_singleton_iff.mp hU ▸ singleton_nonempty True
  have hp1 := repaired_p1_nonempty_compactSaturated_sInter hrel_true hopen_true hne_true
  exact ⟨inferInstance, hT0, hNotReg, hCC, hWF, hOWF, hOpenWF, hOpenOWF, hQS, hLC,
    ⟨hrel_true, fun U hU ↦ ⟨hopen_true U hU, hne_true U hU⟩, hp1.1, hp1.2⟩,
    ⟨hirr_univ, isClosed_univ,
      thm_th_unique_genericPoint_of_coreCompact_openWF hirr_univ isClosed_univ⟩,
    ⟨hdir_univ, hcard_univ, prop_pro_kou_unique_lub_specialization hdir_univ hcard_univ⟩⟩

/-- Joint non-vacuity and sharpness witness on the uncountable cocountable space
`CocountableSetNat`: `CocountableSetNat` is nontrivial, uncountable, $T_1$ (hence $T_0$),
non-Hausdorff, well-filtered, and open well-filtered, yet neither core-compact nor quasi-sober,
demonstrating that `CoreCompactSpace` cannot be omitted when deducing sobriety from (open)
well-filteredness. -/
theorem joint_nonvacuity_wellFiltered_cocountableSetNat :
    Nontrivial CocountableSetNat ∧
      ¬ (Set.univ : Set CocountableSetNat).Countable ∧
      T1Space CocountableSetNat ∧
      T0Space CocountableSetNat ∧
      ¬ T2Space CocountableSetNat ∧
      IsWellFilteredSpace CocountableSetNat ∧
      IsOpenWellFilteredSpace CocountableSetNat ∧
      ¬ CoreCompactSpace CocountableSetNat ∧
      ¬ QuasiSober CocountableSetNat :=
  ⟨inferInstance, not_countable_univ_cocountableSetNat, inferInstance, inferInstance,
    fun hT2 ↦ by let _ := hT2; exact not_quasiSober_cocountableSetNat inferInstance,
    isWellFilteredSpace_cocountableSetNat, isOpenWellFilteredSpace_cocountableSetNat,
    not_coreCompactSpace_cocountableSetNat, not_quasiSober_cocountableSetNat⟩

end JointNonVacuity

end TopologicalSpace

end Papers.arxiv_2001_07397
