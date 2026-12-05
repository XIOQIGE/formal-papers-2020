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
public import Papers.arxiv_2001_07397.JohnstonePoset

/-!
# Johnstone-Type Counterexample, Conclusions 1--2, and Figure 2 Hierarchy

This module completes the formalization of Example 4.13 (clause `(c4)` and the open
well-filteredness vs. non-$\omega$-well-filteredness conclusions), Conclusions 1--2, and the
implication and strictness summary in Figure 2 of Shen--Xi--Xu--Zhao
(`On_Open_well-filtered_spaces_v3_.tex`).

## Main declarations (in `namespace Papers.arxiv_2001_07397`)

- `Order.relCompact_withScott_modifiedJohnstonePoset_iff_eq_empty`: clause `(c4)` of Example 4.13,
  proving that for Scott-open subsets $U, V$ of
  `Topology.WithScott Order.ModifiedJohnstonePoset`, `RelCompact U V ↔ U = ∅`.
- `Order.mem_empty_of_isRelCompactFilteredFamily_isOpen_modifiedJohnstonePoset`,
  `Order.sInter_eq_empty_of_isRelCompactFilteredFamily_isOpen_modifiedJohnstonePoset`: every
  $\ll$-filtered family of Scott-open subsets of `Topology.WithScott Order.ModifiedJohnstonePoset`
  contains `∅` and has empty intersection.
- `Order.isOpenWellFilteredSpace_withScott_modifiedJohnstonePoset`,
  `Order.isOpenOmegaWellFilteredSpace_withScott_modifiedJohnstonePoset`: positive separation
  properties on `Topology.WithScott Order.ModifiedJohnstonePoset`.
- `Order.not_isOmegaWellFilteredSpace_withScott_modifiedJohnstonePoset`,
  `Order.not_isSaturatedOmegaWellFilteredSpace_withScott_modifiedJohnstonePoset`,
  `Order.not_isWellFilteredSpace_withScott_modifiedJohnstonePoset`,
  `Order.not_isSaturatedWellFilteredSpace_withScott_modifiedJohnstonePoset`,
  `Order.not_quasiSober_withScott_modifiedJohnstonePoset`,
  `Order.not_coreCompactSpace_withScott_modifiedJohnstonePoset`,
  `Order.not_locallyCompactSpace_withScott_modifiedJohnstonePoset`: failure of
  $\omega$-well-filteredness (via Kou's countable directed join theorem on the ascending chain
  `Set.range ModifiedJohnstonePoset.ofNat`) and derived failures of saturated
  $\omega$-well-filteredness, well-filteredness, saturated well-filteredness, quasi-sobriety,
  core-compactness, and local compactness on `Topology.WithScott Order.ModifiedJohnstonePoset`.
- `Order.isDSpace_withScott_johnstoneDcpo`: positive $d$-space witness on Johnstone's original
  dcpo `Topology.WithScott Order.JohnstoneDcpo`.
- `Order.joint_nonvacuity_modifiedJohnstonePoset`: intended-domain joint non-vacuity bundling
  `T0Space`, `IsOpenWellFilteredSpace`, `IsOpenOmegaWellFilteredSpace`, and the failures of
  `IsOmegaWellFilteredSpace`, `IsDSpace`, and `CoreCompactSpace` on the single Scott space
  `Topology.WithScott Order.ModifiedJohnstonePoset`.
- `TopologicalSpace.conclusion1_openWellFiltered_not_dSpace`,
  `TopologicalSpace.conclusion2_openWellFiltered_not_omegaWellFiltered`: Conclusions 1 and 2,
  exhibiting a $T_0$ open well-filtered space that is neither a $d$-space nor
  $\omega$-well-filtered.
- `TopologicalSpace.figure2_implications`,
  `TopologicalSpace.figure2_sober_unique_genericPoint`,
  `TopologicalSpace.figure2_strictness_separations`: all 10 implications of Figure 2 (including
  both directions of the `↔` equivalences), unique generic points under `T0Space`, and $T_0$
  strictness separations via `Topology.WithScott Order.ModifiedJohnstonePoset` and
  `TopologicalSpace.CocountableSetNat`.

## Source correspondence

- `On_Open_well-filtered_spaces_v3_.tex`:
  - Example 4.13 clause `(c4)` (lines 489--499):
    `Order.relCompact_withScott_modifiedJohnstonePoset_iff_eq_empty`.
  - Example 4.13 open well-filteredness and non-$\omega$-well-filteredness conclusions
    (lines 504--506):
    `Order.mem_empty_of_isRelCompactFilteredFamily_isOpen_modifiedJohnstonePoset`,
    `Order.sInter_eq_empty_of_isRelCompactFilteredFamily_isOpen_modifiedJohnstonePoset`,
    `Order.isOpenWellFilteredSpace_withScott_modifiedJohnstonePoset`,
    `Order.isOpenOmegaWellFilteredSpace_withScott_modifiedJohnstonePoset`,
    `Order.not_isOmegaWellFilteredSpace_withScott_modifiedJohnstonePoset`,
    `Order.not_isSaturatedOmegaWellFilteredSpace_withScott_modifiedJohnstonePoset`,
    `Order.not_isWellFilteredSpace_withScott_modifiedJohnstonePoset`,
    `Order.not_isSaturatedWellFilteredSpace_withScott_modifiedJohnstonePoset`,
    `Order.not_quasiSober_withScott_modifiedJohnstonePoset`,
    `Order.not_coreCompactSpace_withScott_modifiedJohnstonePoset`,
    `Order.not_locallyCompactSpace_withScott_modifiedJohnstonePoset`,
    `Order.isDSpace_withScott_johnstoneDcpo`,
    `Order.joint_nonvacuity_modifiedJohnstonePoset`.
  - Conclusion 1 (line 511): `TopologicalSpace.conclusion1_openWellFiltered_not_dSpace`.
  - Conclusion 2 (line 512): `TopologicalSpace.conclusion2_openWellFiltered_not_omegaWellFiltered`.
  - Figure 2 (lines 519--533): `TopologicalSpace.figure2_implications`,
    `TopologicalSpace.figure2_sober_unique_genericPoint`,
    `TopologicalSpace.figure2_strictness_separations`.
-/

public section

open Set Topology
open PaperLib (CoreCompactSpace)

namespace Papers.arxiv_2001_07397

open _root_.Order
open scoped Order

namespace Order

/-! ### Scott-topology transport helpers -/

private def specOrderIsoWithScott (P : Type*) [Preorder P] :
    P ≃o Specialization (Topology.WithScott P) where
  toEquiv := Topology.WithScott.toScott.trans Specialization.toEquiv
  map_rel_iff' {x y} := by
    change Topology.WithScott.toScott y ⤳ Topology.WithScott.toScott x ↔ x ≤ y
    rw [specializes_iff_mem_closure, Topology.IsScott.closure_singleton, Set.mem_Iic]
    rfl

private lemma isOpen_preimage_toScott {P : Type*} [Preorder P] {U : Set (Topology.WithScott P)}
    (hU : IsOpen U) :
    IsOpen[Topology.scott P Set.univ] (Topology.WithScott.toScott ⁻¹' U) := by
  let t : TopologicalSpace P := Topology.scott P Set.univ
  have hs : @Topology.IsScott P Set.univ _ t := ⟨rfl⟩
  exact (@Topology.IsScott.withScottHomeomorph P _ t hs).symm.continuous.isOpen_preimage U hU

private lemma isOpen_preimage_ofScott {P : Type*} [Preorder P] {W : Set P}
    (hW : IsOpen[Topology.scott P Set.univ] W) :
    IsOpen (Topology.WithScott.ofScott ⁻¹' W) := by
  let t : TopologicalSpace P := Topology.scott P Set.univ
  have hs : @Topology.IsScott P Set.univ _ t := ⟨rfl⟩
  exact (@Topology.IsScott.withScottHomeomorph P _ t hs).continuous.isOpen_preimage W hW

/-! ### Clause `(c4)` and open well-filteredness of `Topology.WithScott ModifiedJohnstonePoset` -/

/-- For Scott-open subsets `U` and `V` of `Topology.WithScott Order.ModifiedJohnstonePoset`,
`U` is relatively compact in `V` if and only if `U = ∅`. -/
theorem relCompact_withScott_modifiedJohnstonePoset_iff_eq_empty
    {U V : Set (Topology.WithScott ModifiedJohnstonePoset)} :
    IsOpen U → IsOpen V → (TopologicalSpace.RelCompact U V ↔ U = ∅) := by
  intro hU _
  constructor
  · intro hrel
    by_contra hUne
    have hUne' : U.Nonempty := Set.nonempty_iff_ne_empty.mpr hUne
    let U₀ : Set ModifiedJohnstonePoset := Topology.WithScott.toScott ⁻¹' U
    have hU₀ : IsOpen[Topology.scott ModifiedJohnstonePoset Set.univ] U₀ :=
      isOpen_preimage_toScott hU
    have hU₀ne : U₀.Nonempty := by
      obtain ⟨x, hx⟩ := hUne'
      exact ⟨Topology.WithScott.ofScott x, by
        change Topology.WithScott.toScott (Topology.WithScott.ofScott x) ∈ U
        rwa [Topology.WithScott.toScott_ofScott]⟩
    let n₀ : ℕ+ := scottTopThreshold U₀ hU₀ hU₀ne
    let f : ℕ+ → ℕ+ := fun k ↦
      if h : n₀ ≤ k then scottColThreshold U₀ hU₀ k (scottTopThreshold_spec hU₀ hU₀ne h) else 1
    let W : ℕ+ → Set (Topology.WithScott ModifiedJohnstonePoset) :=
      fun n ↦ Topology.WithScott.ofScott ⁻¹' (tailDownSet f n)ᶜ
    let 𝒟 : Set (Set (Topology.WithScott ModifiedJohnstonePoset)) := W '' Set.Ici n₀
    have h𝒟open : ∀ O ∈ 𝒟, IsOpen O := by
      rintro _ ⟨n, _, rfl⟩
      exact isOpen_preimage_ofScott (isOpen_compl_tailDownSet f n)
    have h𝒟ne : 𝒟.Nonempty := ⟨W n₀, n₀, Set.mem_Ici.mpr le_rfl, rfl⟩
    have h𝒟dir : DirectedOn (· ⊆ ·) 𝒟 := by
      rintro _ ⟨n₁, hn₁, rfl⟩ _ ⟨n₂, hn₂, rfl⟩
      refine ⟨W (max n₁ n₂), ⟨max n₁ n₂, le_trans hn₁ (le_max_left n₁ n₂), rfl⟩, ?_, ?_⟩
      · exact Set.preimage_mono
          (Set.compl_subset_compl.mpr (tailDownSet_antitone f (le_max_left n₁ n₂)))
      · exact Set.preimage_mono
          (Set.compl_subset_compl.mpr (tailDownSet_antitone f (le_max_right n₁ n₂)))
    have hcov : V ⊆ ⋃₀ 𝒟 := by
      intro x _
      have hxuniv : Topology.WithScott.ofScott x ∈ (⋃ n ≥ n₀, (tailDownSet f n)ᶜ) := by
        rw [iUnion_compl_tailDownSet_eq_univ f n₀]
        exact Set.mem_univ _
      obtain ⟨n, hn, hxn⟩ := Set.mem_iUnion₂.mp hxuniv
      exact Set.mem_sUnion.mpr ⟨W n, ⟨n, hn, rfl⟩, hxn⟩
    obtain ⟨_, ⟨n, hn, rfl⟩, hUW⟩ :=
      hrel.elim_directedOn_cover h𝒟open h𝒟ne h𝒟dir hcov
    have hn' : n₀ ≤ n := Set.mem_Ici.mp hn
    have htop : ModifiedJohnstonePoset.ofJ ⟨n, ⊤⟩ ∈ U₀ := scottTopThreshold_spec hU₀ hU₀ne hn'
    have hcol : ModifiedJohnstonePoset.ofJ ⟨n, (f n : WithTop ℕ+)⟩ ∈ U₀ := by
      change ModifiedJohnstonePoset.ofJ
        ⟨n, ((if h : n₀ ≤ n then
          scottColThreshold U₀ hU₀ n (scottTopThreshold_spec hU₀ hU₀ne h) else 1 : ℕ+) :
            WithTop ℕ+)⟩ ∈ U₀
      split_ifs
      exact scottColThreshold_spec hU₀ htop
    have hmemU : Topology.WithScott.toScott (ModifiedJohnstonePoset.ofJ ⟨n, (f n : WithTop ℕ+)⟩) ∈
        U := hcol
    have hmemW : Topology.WithScott.toScott (ModifiedJohnstonePoset.ofJ ⟨n, (f n : WithTop ℕ+)⟩) ∈
        W n := hUW hmemU
    exact hmemW (by
      rw [Topology.WithScott.ofScott_toScott]
      exact ofJ_coe_self_mem_tailDownSet f n)
  · rintro rfl
    exact TopologicalSpace.relCompact_empty

/-- Every $\ll$-filtered family of Scott-open subsets of `Topology.WithScott
Order.ModifiedJohnstonePoset` contains `∅`. -/
theorem mem_empty_of_isRelCompactFilteredFamily_isOpen_modifiedJohnstonePoset
    {𝒰 : Set (Set (Topology.WithScott ModifiedJohnstonePoset))}
    (h𝒰 : TopologicalSpace.IsRelCompactFilteredFamily 𝒰)
    (hopen : ∀ U ∈ 𝒰, IsOpen U) :
    (∅ : Set (Topology.WithScott ModifiedJohnstonePoset)) ∈ 𝒰 := by
  obtain ⟨U, hU⟩ := h𝒰.nonempty
  obtain ⟨U', hU', hrel⟩ := h𝒰.exists_relCompact hU
  have hU'eq : U' = ∅ :=
    (relCompact_withScott_modifiedJohnstonePoset_iff_eq_empty
      (hopen U' hU') (hopen U hU)).mp hrel
  exact hU'eq ▸ hU'

/-- Every $\ll$-filtered family of Scott-open subsets of `Topology.WithScott
Order.ModifiedJohnstonePoset` has empty intersection. -/
theorem sInter_eq_empty_of_isRelCompactFilteredFamily_isOpen_modifiedJohnstonePoset
    {𝒰 : Set (Set (Topology.WithScott ModifiedJohnstonePoset))}
    (h𝒰 : TopologicalSpace.IsRelCompactFilteredFamily 𝒰)
    (hopen : ∀ U ∈ 𝒰, IsOpen U) :
    ⋂₀ 𝒰 = (∅ : Set (Topology.WithScott ModifiedJohnstonePoset)) :=
  Set.eq_empty_of_subset_empty
    (Set.sInter_subset_of_mem
      (mem_empty_of_isRelCompactFilteredFamily_isOpen_modifiedJohnstonePoset h𝒰 hopen))

/-- `Topology.WithScott Order.ModifiedJohnstonePoset` is an open well-filtered space. -/
theorem isOpenWellFilteredSpace_withScott_modifiedJohnstonePoset :
    TopologicalSpace.IsOpenWellFilteredSpace (Topology.WithScott ModifiedJohnstonePoset) := by
  refine ⟨fun 𝒰 h𝒰 hopen V _ _ ↦ ?_⟩
  exact ⟨∅, mem_empty_of_isRelCompactFilteredFamily_isOpen_modifiedJohnstonePoset h𝒰 hopen,
    Set.empty_subset V⟩

/-- `Topology.WithScott Order.ModifiedJohnstonePoset` is an open $\omega$-well-filtered space. -/
theorem isOpenOmegaWellFilteredSpace_withScott_modifiedJohnstonePoset :
    TopologicalSpace.IsOpenOmegaWellFilteredSpace
      (Topology.WithScott ModifiedJohnstonePoset) :=
  let _ : TopologicalSpace.IsOpenWellFilteredSpace (Topology.WithScott ModifiedJohnstonePoset) :=
    isOpenWellFilteredSpace_withScott_modifiedJohnstonePoset
  TopologicalSpace.IsOpenWellFilteredSpace.isOpenOmegaWellFilteredSpace

/-! ### Failure of $\omega$-well-filteredness and derived separations on $\Sigma P$ -/

/-- `Topology.WithScott Order.ModifiedJohnstonePoset` is not $\omega$-well-filtered, witnessed by
the countable directed chain `Set.range (fun n : ℕ+ ↦ Topology.WithScott.toScott
(Order.ModifiedJohnstonePoset.ofNat n))` having no least upper bound. -/
theorem not_isOmegaWellFilteredSpace_withScott_modifiedJohnstonePoset :
    ¬ TopologicalSpace.IsOmegaWellFilteredSpace (Topology.WithScott ModifiedJohnstonePoset) := by
  intro hOWF
  let e := specOrderIsoWithScott ModifiedJohnstonePoset
  let D : Set (Topology.WithScott ModifiedJohnstonePoset) :=
    Set.range (fun n : ℕ+ ↦ Topology.WithScott.toScott (ModifiedJohnstonePoset.ofNat n))
  have hDdir : TopologicalSpace.IsDirectedSet D := by
    refine TopologicalSpace.isDirectedSet_iff.mpr ⟨⟨_, 1, rfl⟩, ?_⟩
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    refine ⟨Topology.WithScott.toScott (ModifiedJohnstonePoset.ofNat (max m n)),
      ⟨max m n, rfl⟩, ?_, ?_⟩
    · exact (e.map_rel_iff.mpr (ofNat_le_ofNat_iff.mpr (le_max_left m n)))
    · exact (e.map_rel_iff.mpr (ofNat_le_ofNat_iff.mpr (le_max_right m n)))
  have hDcnt : D.Countable := Set.countable_range _
  obtain ⟨u, hu⟩ := hDdir.exists_isLUB_specialization_of_countable hDcnt
  have hImg : e.symm '' (Specialization.ofEquiv ⁻¹' D) =
      Set.range ModifiedJohnstonePoset.ofNat := by
    ext x
    constructor
    · rintro ⟨s, ⟨n, hn⟩, rfl⟩
      exact ⟨n, congrArg Topology.WithScott.ofScott hn⟩
    · rintro ⟨n, rfl⟩
      refine ⟨e (.ofNat n), ⟨n, rfl⟩, ?_⟩
      exact e.symm_apply_apply (.ofNat n)
  have hlub : IsLUB (Set.range ModifiedJohnstonePoset.ofNat) (e.symm u) := by
    rw [← hImg]
    exact e.symm.isLUB_image'.mpr hu
  cases h : e.symm u with
  | ofNat m =>
    have hle : (m : ℕ) + 1 ≤ (m : ℕ) :=
      ofNat_le_ofNat_iff.mp ((h ▸ hlub.1) ⟨(m : ℕ).succPNat, rfl⟩)
    exact Nat.not_succ_le_self (m : ℕ) hle
  | ofJ y =>
    have hle : (y.fst : ℕ) + 1 ≤ (y.fst : ℕ) :=
      (ofNat_le_ofJ_iff.mp ((h ▸ hlub.1) ⟨(y.fst : ℕ).succPNat, rfl⟩)).2
    exact Nat.not_succ_le_self (y.fst : ℕ) hle

/-- `Topology.WithScott Order.ModifiedJohnstonePoset` is not saturated $\omega$-well-filtered. -/
theorem not_isSaturatedOmegaWellFilteredSpace_withScott_modifiedJohnstonePoset :
    ¬ TopologicalSpace.IsSaturatedOmegaWellFilteredSpace
      (Topology.WithScott ModifiedJohnstonePoset) :=
  fun h ↦ not_isOmegaWellFilteredSpace_withScott_modifiedJohnstonePoset
    (TopologicalSpace.isSaturatedOmegaWellFilteredSpace_iff_isOmegaWellFilteredSpace.mp h)

/-- `Topology.WithScott Order.ModifiedJohnstonePoset` is not well-filtered. -/
theorem not_isWellFilteredSpace_withScott_modifiedJohnstonePoset :
    ¬ TopologicalSpace.IsWellFilteredSpace (Topology.WithScott ModifiedJohnstonePoset) :=
  fun h ↦ not_isOmegaWellFilteredSpace_withScott_modifiedJohnstonePoset
    (@TopologicalSpace.IsWellFilteredSpace.isOmegaWellFilteredSpace _ _ h)

/-- `Topology.WithScott Order.ModifiedJohnstonePoset` is not saturated well-filtered. -/
theorem not_isSaturatedWellFilteredSpace_withScott_modifiedJohnstonePoset :
    ¬ TopologicalSpace.IsSaturatedWellFilteredSpace
      (Topology.WithScott ModifiedJohnstonePoset) :=
  fun h ↦ not_isWellFilteredSpace_withScott_modifiedJohnstonePoset
    (TopologicalSpace.isSaturatedWellFilteredSpace_iff_isWellFilteredSpace.mp h)

/-- `Topology.WithScott Order.ModifiedJohnstonePoset` is not quasi-sober. -/
theorem not_quasiSober_withScott_modifiedJohnstonePoset :
    ¬ QuasiSober (Topology.WithScott ModifiedJohnstonePoset) :=
  fun h ↦ not_isWellFilteredSpace_withScott_modifiedJohnstonePoset
    (@TopologicalSpace.IsWellFilteredSpace.of_quasiSober _ _ h)

/-- `Topology.WithScott Order.ModifiedJohnstonePoset` is not core-compact, since a core-compact
open well-filtered space would be quasi-sober and hence well-filtered. -/
theorem not_coreCompactSpace_withScott_modifiedJohnstonePoset :
    ¬ CoreCompactSpace (Topology.WithScott ModifiedJohnstonePoset) := by
  intro _
  let _ : TopologicalSpace.IsOpenWellFilteredSpace (Topology.WithScott ModifiedJohnstonePoset) :=
    isOpenWellFilteredSpace_withScott_modifiedJohnstonePoset
  exact not_quasiSober_withScott_modifiedJohnstonePoset
    TopologicalSpace.quasiSober_of_coreCompactSpace_of_isOpenWellFilteredSpace

/-- `Topology.WithScott Order.ModifiedJohnstonePoset` is not locally compact. -/
theorem not_locallyCompactSpace_withScott_modifiedJohnstonePoset :
    ¬ LocallyCompactSpace (Topology.WithScott ModifiedJohnstonePoset) :=
  fun _ ↦ not_coreCompactSpace_withScott_modifiedJohnstonePoset inferInstance

/-! ### Positive $d$-space witness on `Order.JohnstoneDcpo` and joint non-vacuity -/

/-- Johnstone's original dcpo equipped with the Scott topology (`Topology.WithScott
Order.JohnstoneDcpo`) is a $d$-space. -/
theorem isDSpace_withScott_johnstoneDcpo :
    TopologicalSpace.IsDSpace (Topology.WithScott JohnstoneDcpo) := by
  rw [TopologicalSpace.isDSpace_iff_isDirectedComplete_and_isOpen_scott]
  let e := specOrderIsoWithScott JohnstoneDcpo
  refine ⟨(isDirectedComplete_iff_of_orderIso e).mp instIsDirectedCompleteJohnstoneDcpo, ?_⟩
  intro U hU
  let U₀ : Set JohnstoneDcpo := Topology.WithScott.toScott ⁻¹' U
  have hU₀ : IsOpen[Topology.scott JohnstoneDcpo Set.univ] U₀ := isOpen_preimage_toScott hU
  let tJ : TopologicalSpace JohnstoneDcpo := Topology.scott JohnstoneDcpo Set.univ
  have hIJ : @Topology.IsScott JohnstoneDcpo Set.univ _ tJ := ⟨rfl⟩
  have hU₀' := (@Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
    JohnstoneDcpo Set.univ _ tJ U₀ hIJ).mp hU₀
  have hU₀up : IsUpperSet U₀ := hU₀'.1
  have hU₀inacc : DirSupInacc U₀ := dirSupInaccOn_univ.mp hU₀'.2
  let tS : TopologicalSpace (Specialization (Topology.WithScott JohnstoneDcpo)) :=
    Topology.scott (Specialization (Topology.WithScott JohnstoneDcpo)) Set.univ
  have hIS : @Topology.IsScott (Specialization (Topology.WithScott JohnstoneDcpo))
      Set.univ _ tS := ⟨rfl⟩
  have hpre : Specialization.ofEquiv ⁻¹' U = e.symm ⁻¹' U₀ := by
    ext s
    rfl
  rw [hpre]
  change @IsOpen (Specialization (Topology.WithScott JohnstoneDcpo)) tS (e.symm ⁻¹' U₀)
  rw [@Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
    (Specialization (Topology.WithScott JohnstoneDcpo)) Set.univ _ tS (e.symm ⁻¹' U₀) hIS,
    dirSupInaccOn_univ]
  refine ⟨fun a b hab ha ↦ hU₀up (e.symm.monotone hab) ha, fun D hDne hDdir u hDlub hu ↦ ?_⟩
  have hD₀dir : DirectedOn (· ≤ ·) (e.symm '' D) :=
    directedOn_image.mpr (hDdir.mono fun _ _ h ↦ e.symm.monotone h)
  obtain ⟨_, ⟨d, hdD, rfl⟩, hdU⟩ :=
    hU₀inacc (hDne.image e.symm) hD₀dir (e.symm.isLUB_image'.mpr hDlub) hu
  exact ⟨d, hdD, hdU⟩

/-- Joint non-vacuity on the single genuine Scott space `Topology.WithScott
Order.ModifiedJohnstonePoset`: it is $T_0$, open well-filtered, and open $\omega$-well-filtered,
while failing $\omega$-well-filteredness, the $d$-space property, and core-compactness. -/
theorem joint_nonvacuity_modifiedJohnstonePoset :
    T0Space (Topology.WithScott ModifiedJohnstonePoset) ∧
      TopologicalSpace.IsOpenWellFilteredSpace (Topology.WithScott ModifiedJohnstonePoset) ∧
      TopologicalSpace.IsOpenOmegaWellFilteredSpace (Topology.WithScott ModifiedJohnstonePoset) ∧
      ¬ TopologicalSpace.IsOmegaWellFilteredSpace (Topology.WithScott ModifiedJohnstonePoset) ∧
      ¬ TopologicalSpace.IsDSpace (Topology.WithScott ModifiedJohnstonePoset) ∧
      ¬ CoreCompactSpace (Topology.WithScott ModifiedJohnstonePoset) :=
  ⟨t0Space_withScott_modifiedJohnstonePoset,
   isOpenWellFilteredSpace_withScott_modifiedJohnstonePoset,
   isOpenOmegaWellFilteredSpace_withScott_modifiedJohnstonePoset,
   not_isOmegaWellFilteredSpace_withScott_modifiedJohnstonePoset,
   not_isDSpace_withScott_modifiedJohnstonePoset,
   not_coreCompactSpace_withScott_modifiedJohnstonePoset⟩

end Order

open _root_.TopologicalSpace

namespace TopologicalSpace

/-! ### Conclusions 1--2 and Figure 2 hierarchy summary -/

/-- An open well-filtered $T_0$ space need not be a $d$-space, witnessed by `Topology.WithScott
Order.ModifiedJohnstonePoset`. -/
theorem conclusion1_openWellFiltered_not_dSpace :
    ∃ (X : Type) (_ : TopologicalSpace X),
      T0Space X ∧ IsOpenWellFilteredSpace X ∧ ¬ IsDSpace X :=
  ⟨Topology.WithScott Order.ModifiedJohnstonePoset, inferInstance,
   Order.t0Space_withScott_modifiedJohnstonePoset,
   Order.isOpenWellFilteredSpace_withScott_modifiedJohnstonePoset,
   Order.not_isDSpace_withScott_modifiedJohnstonePoset⟩

/-- An open well-filtered $T_0$ space need not be $\omega$-well-filtered, witnessed by
`Topology.WithScott Order.ModifiedJohnstonePoset`. -/
theorem conclusion2_openWellFiltered_not_omegaWellFiltered :
    ∃ (X : Type) (_ : TopologicalSpace X),
      T0Space X ∧ IsOpenWellFilteredSpace X ∧ ¬ IsOmegaWellFilteredSpace X :=
  ⟨Topology.WithScott Order.ModifiedJohnstonePoset, inferInstance,
   Order.t0Space_withScott_modifiedJohnstonePoset,
   Order.isOpenWellFilteredSpace_withScott_modifiedJohnstonePoset,
   Order.not_isOmegaWellFilteredSpace_withScott_modifiedJohnstonePoset⟩

/-- All ten implications among separation and compactness properties for topological spaces:
- `QuasiSober X → IsWellFilteredSpace X`;
- `IsWellFilteredSpace X ↔ IsSaturatedWellFilteredSpace X`;
- `IsWellFilteredSpace X → IsSaturatedOmegaWellFilteredSpace X`;
- `IsSaturatedWellFilteredSpace X → IsOpenWellFilteredSpace X`;
- `IsSaturatedWellFilteredSpace X → IsOmegaWellFilteredSpace X`;
- `CoreCompactSpace X → IsOpenWellFilteredSpace X → QuasiSober X`;
- `IsOpenWellFilteredSpace X → IsOpenOmegaWellFilteredSpace X`;
- `IsSaturatedOmegaWellFilteredSpace X ↔ IsOmegaWellFilteredSpace X`;
- `IsOmegaWellFilteredSpace X → IsOpenOmegaWellFilteredSpace X`;
- `CoreCompactSpace X → IsOpenOmegaWellFilteredSpace X → LocallyCompactSpace X`. -/
theorem figure2_implications {X : Type*} [TopologicalSpace X] :
    (QuasiSober X → IsWellFilteredSpace X) ∧
      (IsWellFilteredSpace X ↔ IsSaturatedWellFilteredSpace X) ∧
      (IsWellFilteredSpace X → IsSaturatedOmegaWellFilteredSpace X) ∧
      (IsSaturatedWellFilteredSpace X → IsOpenWellFilteredSpace X) ∧
      (IsSaturatedWellFilteredSpace X → IsOmegaWellFilteredSpace X) ∧
      (CoreCompactSpace X → IsOpenWellFilteredSpace X → QuasiSober X) ∧
      (IsOpenWellFilteredSpace X → IsOpenOmegaWellFilteredSpace X) ∧
      (IsSaturatedOmegaWellFilteredSpace X ↔ IsOmegaWellFilteredSpace X) ∧
      (IsOmegaWellFilteredSpace X → IsOpenOmegaWellFilteredSpace X) ∧
      (CoreCompactSpace X → IsOpenOmegaWellFilteredSpace X → LocallyCompactSpace X) :=
  ⟨fun _ ↦ IsWellFilteredSpace.of_quasiSober,
   isSaturatedWellFilteredSpace_iff_isWellFilteredSpace.symm,
   fun _ ↦ isSaturatedOmegaWellFilteredSpace_iff_isOmegaWellFilteredSpace.mpr
     IsWellFilteredSpace.isOmegaWellFilteredSpace,
   fun _ ↦ IsSaturatedWellFilteredSpace.isOpenWellFilteredSpace,
   fun h ↦ @IsWellFilteredSpace.isOmegaWellFilteredSpace X _
     (isSaturatedWellFilteredSpace_iff_isWellFilteredSpace.mp h),
   fun _ _ ↦ quasiSober_of_coreCompactSpace_of_isOpenWellFilteredSpace,
   fun _ ↦ IsOpenWellFilteredSpace.isOpenOmegaWellFilteredSpace,
   isSaturatedOmegaWellFilteredSpace_iff_isOmegaWellFilteredSpace,
   fun _ ↦ IsOmegaWellFilteredSpace.isOpenOmegaWellFilteredSpace,
   fun _ _ ↦ locallyCompactSpace_of_coreCompactSpace_of_isOpenOmegaWellFilteredSpace⟩

/-- In a $T_0$ core-compact open well-filtered space, every irreducible closed subset has a unique
generic point (completing the sobriety conclusion of the core-compactness implication). -/
theorem figure2_sober_unique_genericPoint {X : Type*} [TopologicalSpace X]
    [T0Space X] [CoreCompactSpace X] [IsOpenWellFilteredSpace X]
    {A : Set X} (hA : IsIrreducible A) (hAcl : IsClosed A) :
    ∃! x : X, IsGenericPoint x A :=
  existsUnique_isGenericPoint_of_coreCompactSpace_of_isOpenWellFilteredSpace hA hAcl

/-- Strictness separations on genuine $T_0$ spaces:
1. `Topology.WithScott Order.ModifiedJohnstonePoset` is $T_0$, open well-filtered, and open
   $\omega$-well-filtered, yet not $\omega$-well-filtered, not saturated $\omega$-well-filtered, not
   well-filtered, not saturated well-filtered, not a $d$-space, not core-compact, not locally
   compact, and not quasi-sober.
2. `TopologicalSpace.CocountableSetNat` is $T_0$ and well-filtered, yet not quasi-sober, not
   core-compact, and not locally compact. -/
theorem figure2_strictness_separations :
    (∃ (X : Type) (_ : TopologicalSpace X),
      T0Space X ∧ IsOpenWellFilteredSpace X ∧ IsOpenOmegaWellFilteredSpace X ∧
        ¬ IsOmegaWellFilteredSpace X ∧ ¬ IsSaturatedOmegaWellFilteredSpace X ∧
        ¬ IsWellFilteredSpace X ∧ ¬ IsSaturatedWellFilteredSpace X ∧
        ¬ IsDSpace X ∧ ¬ CoreCompactSpace X ∧ ¬ LocallyCompactSpace X ∧ ¬ QuasiSober X) ∧
    (∃ (Y : Type) (_ : TopologicalSpace Y),
      T0Space Y ∧ IsWellFilteredSpace Y ∧ ¬ QuasiSober Y ∧
        ¬ CoreCompactSpace Y ∧ ¬ LocallyCompactSpace Y) :=
  ⟨⟨Topology.WithScott Order.ModifiedJohnstonePoset, inferInstance,
    Order.t0Space_withScott_modifiedJohnstonePoset,
    Order.isOpenWellFilteredSpace_withScott_modifiedJohnstonePoset,
    Order.isOpenOmegaWellFilteredSpace_withScott_modifiedJohnstonePoset,
    Order.not_isOmegaWellFilteredSpace_withScott_modifiedJohnstonePoset,
    Order.not_isSaturatedOmegaWellFilteredSpace_withScott_modifiedJohnstonePoset,
    Order.not_isWellFilteredSpace_withScott_modifiedJohnstonePoset,
    Order.not_isSaturatedWellFilteredSpace_withScott_modifiedJohnstonePoset,
    Order.not_isDSpace_withScott_modifiedJohnstonePoset,
    Order.not_coreCompactSpace_withScott_modifiedJohnstonePoset,
    Order.not_locallyCompactSpace_withScott_modifiedJohnstonePoset,
    Order.not_quasiSober_withScott_modifiedJohnstonePoset⟩,
   ⟨CocountableSetNat, inferInstance,
    inferInstance,
    isWellFilteredSpace_cocountableSetNat,
    not_quasiSober_cocountableSetNat,
    not_coreCompactSpace_cocountableSetNat,
    fun _ ↦ not_coreCompactSpace_cocountableSetNat inferInstance⟩⟩

end TopologicalSpace

end Papers.arxiv_2001_07397
