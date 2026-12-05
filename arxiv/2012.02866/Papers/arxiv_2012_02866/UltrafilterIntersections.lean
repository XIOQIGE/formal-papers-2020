module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Kadets, Dmytro Seliutin,
   "Conglomerated filters, statistical measures, and representations by ultrafilters",
   arXiv:2012.02866v1, https://arxiv.org/abs/2012.02866v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Continuum
public import Papers.arxiv_2012_02866.Defs

import PaperLib.SetTheory.Cardinal.ContinuumInvariants
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Intersections of Ultrafilter Families and Minimal Representations

This module formalizes under standard Lean axioms Section 3 of Vladimir Kadets and Dmytro
Seliutin, *Conglomerated filters, statistical measures, and representations by ultrafilters*
(`arXiv:2012.02866v1`, `main.tex`, lines 316–531).

Recall that in Mathlib's dual refinement order on `Filter ℕ`, set-theoretic filter inclusion
$\mathfrak{F}_1 \subseteq \mathfrak{F}_2$ corresponds to `F₂ ≤ F₁`, binary filter intersection
$\mathfrak{F}_0 \cap \mathfrak{U}$ corresponds to `F₀ ⊔ (U : Filter ℕ)`, and the intersection
$\bigcap \mathcal{W}$ of a collection of ultrafilters on `ℕ` is `ultrafilterInter W`.

## Main declarations

- **Grill monotonicity and complement exclusion**:
  - `isPositiveSet_mono_of_le`, `isPositiveSet_of_le_of_mem`: grill inclusion
    $\mathcal{G}(\mathfrak{F}_2) \subseteq \mathcal{G}(\mathfrak{F}_1)$ and
    $\mathfrak{F}_2 \subseteq \mathcal{G}(\mathfrak{F}_1)$ for filters with `F₂ ≤ F₁`.
  - `notMem_iff_isPositiveSet_compl`: characterization $A \notin \mathfrak{F} \iff
    \mathbb{N} \setminus A \in \mathcal{G}(\mathfrak{F})$.
- **Canonical and continuum-bounded ultrafilter representations**:
  - `isUltrafilterRep_setOf_isFree_le`: every free filter on `ℕ` is represented by the collection
    of all free ultrafilters refining it.
  - `exists_ultrafilterRep_card_le_continuum`: every free filter on `ℕ` admits a representation by
    at most continuum-many (`Cardinal.continuum`) free ultrafilters.
- **Union membership and uniqueness of finite ultrafilter intersections**:
  - `iUnion_mem_iSup_of_mem`, `biUnion_mem_ultrafilterInter`: indexed unions of members belong to
    the filter intersection.
  - `mem_of_finite_of_le_ultrafilterInter`, `eq_of_finite_of_ultrafilterInter_eq`: uniqueness of
    finite ultrafilter intersections.
  - `isMinimalUltrafilterColl_of_finite`, `isMinRepresentable_ultrafilterInter_of_finite`:
    minimality of finite nontrivial collections of free ultrafilters and min-representability of
    non-empty finite intersections.
- **Disjoint splitting, trace restrictions, and extremely not min-representable filters**:
  - `exists_disjoint_union_and_filterTrace_eq`: disjoint decomposition $D = A \sqcup B$ and trace
    equality $(\mathfrak{F}_0 \cap \mathfrak{U})|_A = \mathfrak{U}|_A$ when
    $\mathfrak{F}_0 \not\subseteq \mathfrak{U}$.
  - `exists_mem_filterTrace_eq_of_isMinimalUltrafilterRep`: for every member $\mathfrak{U}$ of a
    minimal representation of $\mathfrak{F}$, some $A \in \mathfrak{U}$ satisfies
    $\mathfrak{F}|_A = \mathfrak{U}|_A$.
  - `IsExtremelyNotMinRepresentable.not_isMinRepresentable`,
    `IsExtremelyNotMinRepresentable.ultrafilterInter_diff_singleton_eq`,
    `IsExtremelyNotMinRepresentable.ultrafilterInter_diff_finite_eq`: non-min-representability and
    invariance of representations under deleting singletons or finite subsets.
  - `isExtremelyNotMinRepresentable_cofinite`, `isExtremelyNotMinRepresentable_summableFilter`,
    `isExtremelyNotMinRepresentable_erdosUlamFilter`,
    `isExtremelyNotMinRepresentable_statisticalConvFilter`: the Fréchet filter, all free summable
    filters, all Erdős–Ulam filters, and the statistical convergence filter are extremely not
    min-representable.
- **Minimal representations of prescribed cardinality**:
  - `two_le_card_of_isMinimalUltrafilterColl`, `not_exists_isMinimalUltrafilterRep_of_card_lt_two`,
    `not_exists_isMinimalUltrafilterRep_card_zero`, `not_exists_isMinimalUltrafilterRep_card_one`:
    necessity of the lower bound $2 \le \alpha$ for minimal representations.
  - `exists_isFree_isMinimalUltrafilterRep_of_card_le_continuum`,
    `exists_isFree_isMinimalUltrafilterRep_of_card_lt_continuum`: existence of a free filter with a
    minimal representation of exact cardinality $\alpha$ for every $2 \le \alpha \le \mathfrak{c}$
    (and in particular $2 \le \alpha < \mathfrak{c}$).
- **Disjoint partition characterization and countable non-uniqueness**:
  - `exists_partition_of_countable_isMinimalUltrafilterColl`,
    `exists_partition_of_countable_isMinimalUltrafilterRep`,
    `exists_partition_of_finite_ultrafilterColl`: partition of $\mathbb{N}$ into disjoint sets
    $N_k \in \mathfrak{U}_k$ and disjoint-union membership characterization for finite or
    countably infinite minimal collections of free ultrafilters.
  - `exists_isFree_ultrafilter_notMem_of_infinite_minimal`,
    `exists_isFree_ultrafilter_notMem_of_countable_infinite_isMinimalUltrafilterRep`: every
    countably infinite minimal ultrafilter collection admits an external free ultrafilter refining
    its intersection, witnessing non-uniqueness of countable ultrafilter representations.
- **Inavoidable ultrafilters and uniqueness of minimal representations**:
  - `isInavoidable_of_exists_filterTrace_eq`, `exists_filterTrace_eq_of_isInavoidable`,
    `isInavoidable_iff_exists_filterTrace_eq`: equivalence between inavoidability of $\mathfrak{U}$
    for $\mathfrak{F}$ and existence of $A \in \mathfrak{U}$ with
    $\mathfrak{F}|_A = \mathfrak{U}|_A$.
  - `isInavoidable_of_mem_isMinimalUltrafilterRep`,
    `subset_of_isMinimalUltrafilterRep_of_isUltrafilterRep`,
    `isMinimalUltrafilterRep_unique`: every member of a minimal representation is inavoidable, so a
    minimal representation of a filter is contained in every representation and is therefore unique.

## Source correspondence

Corresponds to Section 3 (`\label{section:intersection}`, lines 316–531) of
`main.tex` (`arXiv:2012.02866v1`):
- `\label{lem-filters-incl}`, `\label{lem-filters-excl}` (lines 328–343):
  `isPositiveSet_mono_of_le`, `isPositiveSet_of_le_of_mem`, `notMem_iff_isPositiveSet_compl`.
- Line 344 and `\label{thm-continuum}` (lines 344–353): `isUltrafilterRep_setOf_isFree_le`,
  `exists_ultrafilterRep_card_le_continuum`.
- `\label{lem-incl-union}`, `\label{lem-incl}`, `\label{thm-incl}`, and line 392 (lines 357–393):
  `iUnion_mem_iSup_of_mem`, `biUnion_mem_ultrafilterInter`,
  `mem_of_finite_of_le_ultrafilterInter`, `eq_of_finite_of_ultrafilterInter_eq`,
  `isMinimalUltrafilterColl_of_finite`, `isMinRepresentable_ultrafilterInter_of_finite`.
- `\label{lem-filt-notin-ultfilt}`, `\label{thm-restriction-ultraf}`, and lines 420–423
  (lines 395–424): `exists_disjoint_union_and_filterTrace_eq`,
  `exists_mem_filterTrace_eq_of_isMinimalUltrafilterRep`,
  `IsExtremelyNotMinRepresentable.not_isMinRepresentable`,
  `IsExtremelyNotMinRepresentable.ultrafilterInter_diff_singleton_eq`,
  `IsExtremelyNotMinRepresentable.ultrafilterInter_diff_finite_eq`.
- First `\label{thm-repr-for-minimal}` (lines 425–432):
  `isExtremelyNotMinRepresentable_cofinite`, `isExtremelyNotMinRepresentable_summableFilter`,
  `isExtremelyNotMinRepresentable_erdosUlamFilter`,
  `isExtremelyNotMinRepresentable_statisticalConvFilter`.
- `\label{thm-uncountable-minimal}` (lines 437–443):
  `two_le_card_of_isMinimalUltrafilterColl`, `not_exists_isMinimalUltrafilterRep_of_card_lt_two`,
  `not_exists_isMinimalUltrafilterRep_card_zero`, `not_exists_isMinimalUltrafilterRep_card_one`,
  `exists_isFree_isMinimalUltrafilterRep_of_card_le_continuum`,
  `exists_isFree_isMinimalUltrafilterRep_of_card_lt_continuum`.
- Second `\label{thm-repr-for-minimal}` and `\label{coroll-repr-for-fin-int}` (lines 451–475):
  `exists_partition_of_countable_isMinimalUltrafilterColl`,
  `exists_partition_of_countable_isMinimalUltrafilterRep`,
  `exists_partition_of_finite_ultrafilterColl`.
- `\label{thm_inf_int}` (lines 482–503):
  `exists_isFree_ultrafilter_notMem_of_infinite_minimal`,
  `exists_isFree_ultrafilter_notMem_of_countable_infinite_isMinimalUltrafilterRep`.
- Line 511, `\label{lem-inavoidable-inverse}`, and `\label{thm_min-unique}` (lines 511–531):
  `exists_filterTrace_eq_of_isInavoidable`, `isInavoidable_of_exists_filterTrace_eq`,
  `isInavoidable_iff_exists_filterTrace_eq`, `isInavoidable_of_mem_isMinimalUltrafilterRep`,
  `subset_of_isMinimalUltrafilterRep_of_isUltrafilterRep`, `isMinimalUltrafilterRep_unique`.

## Formalization notes

- In `arXiv:2012.02866v1`, Section 3, Definition 3.8 (`\label{def-min coll}`, lines 384–388)
  requires
  every minimal collection $W$ of free ultrafilters to contain at least two elements
  (`W.Nontrivial`, so $2 \le |W|$). Theorem 3.13 (`\label{thm-uncountable-minimal}`, lines 437–439)
  states that for every cardinality $\alpha < \mathfrak{c}$ there exists a free filter with a
  minimal representation of cardinality $\alpha$, omitting the lower bound $2 \le \alpha$. For
  $\alpha = 0$ and $\alpha = 1$, no minimal representation exists under Definition 3.8
  (`not_exists_isMinimalUltrafilterRep_of_card_lt_two`,
  `not_exists_isMinimalUltrafilterRep_card_zero`,
  `not_exists_isMinimalUltrafilterRep_card_one`). With the lower bound $2 \le \alpha$ made
  explicit, the authors' almost-disjoint-family construction establishes the result for all
  $2 \le \alpha \le \mathfrak{c}$ (`exists_isFree_isMinimalUltrafilterRep_of_card_le_continuum`,
  `exists_isFree_isMinimalUltrafilterRep_of_card_lt_continuum`).
-/

@[expose] public section

namespace Papers.arxiv_2012_02866

open scoped Function

/-! ### 1. Grill monotonicity and complement exclusion -/

/-- Monotonicity of filter grills: if `F₂ ≤ F₁` (meaning $\mathfrak{F}_1 \subseteq \mathfrak{F}_2$
as collections of subsets of `ℕ`), then every `F₂`-positive set is `F₁`-positive. -/
theorem isPositiveSet_mono_of_le {F₁ F₂ : Filter ℕ} (h : F₂ ≤ F₁) {B : Set ℕ}
    (hB : F₂.IsPositiveSet B) :
    F₁.IsPositiveSet B :=
  hB.of_le h

/-- If `F₂` is a free filter on `ℕ` and `F₂ ≤ F₁`, then every set belonging to `F₂` is
`F₁`-positive ($\mathfrak{F}_2 \subseteq \mathcal{G}(\mathfrak{F}_1)$). -/
theorem isPositiveSet_of_le_of_mem {F₁ F₂ : Filter ℕ} (hF₂ : F₂.IsFree) (h : F₂ ≤ F₁) {B : Set ℕ}
    (hB : B ∈ F₂) :
    F₁.IsPositiveSet B :=
  fun hBc ↦ hF₂.neBot.ne
    (Filter.empty_mem_iff_bot.mp (Set.inter_compl_self B ▸ Filter.inter_mem hB (h hBc)))

/-- A subset $A \subseteq \mathbb{N}$ fails to belong to a filter `F` if and only if its complement
$A^c$ belongs to the grill of `F` (`F.IsPositiveSet Aᶜ`). -/
theorem notMem_iff_isPositiveSet_compl {F : Filter ℕ} {A : Set ℕ} :
    A ∉ F ↔ F.IsPositiveSet Aᶜ := by
  rw [Filter.isPositiveSet_iff, compl_compl]

/-! ### 2. Canonical and continuum-bounded ultrafilter representations -/

/-- Given a free filter `F` on `ℕ` and a subset `A ∉ F`, there exists a free ultrafilter `U`
refining `F` such that `A ∉ U`. -/
private lemma exists_isFree_ultrafilter_le_and_notMem {F : Filter ℕ} (hF : F.IsFree) {A : Set ℕ}
    (hA : A ∉ F) :
    ∃ U : Ultrafilter ℕ, U.IsFree ∧ (U : Filter ℕ) ≤ F ∧ A ∉ U := by
  have hpos : F.IsPositiveSet Aᶜ := notMem_iff_isPositiveSet_compl.mp hA
  have hne : (F ⊓ Filter.principal Aᶜ).NeBot := hpos.neBot_inf_principal
  let U : Ultrafilter ℕ := Ultrafilter.of (F ⊓ Filter.principal Aᶜ)
  have hU_le : (U : Filter ℕ) ≤ F ⊓ Filter.principal Aᶜ := Ultrafilter.of_le _
  have hU_F : (U : Filter ℕ) ≤ F := hU_le.trans inf_le_left
  have hU_free : U.IsFree := (Ultrafilter.isFree_iff U).mpr (hU_F.trans hF.le_cofinite)
  have hAc_mem : Aᶜ ∈ U := by
    have hle_p : (U : Filter ℕ) ≤ Filter.principal Aᶜ := hU_le.trans inf_le_right
    exact Ultrafilter.mem_coe.mp (Filter.le_principal_iff.mp hle_p)
  have hA_not : A ∉ U := fun hAU ↦
    U.empty_notMem (Set.inter_compl_self A ▸ Filter.inter_mem hAU hAc_mem)
  exact ⟨U, hU_free, hU_F, hA_not⟩

/-- Every free filter `F` on `ℕ` equals the intersection of all free ultrafilters refining `F`. -/
theorem isUltrafilterRep_setOf_isFree_le {F : Filter ℕ} (hF : F.IsFree) :
    IsUltrafilterRep {U : Ultrafilter ℕ | U.IsFree ∧ (U : Filter ℕ) ≤ F} F := by
  rw [isUltrafilterRep_iff]
  refine ⟨fun _ hU ↦ hU.1, ?_⟩
  ext B
  rw [mem_ultrafilterInter_iff]
  refine ⟨fun hall ↦ ?_, fun hBF U hU ↦ Ultrafilter.mem_coe.mp (hU.2 hBF)⟩
  by_contra hBnot
  obtain ⟨U, hU_free, hU_le, hBU⟩ := exists_isFree_ultrafilter_le_and_notMem hF hBnot
  exact hBU (hall U ⟨hU_free, hU_le⟩)

/-- Every free filter `F` on `ℕ` admits an ultrafilter representation `W` whose cardinality is at
most the continuum $\mathfrak{c}$. -/
theorem exists_ultrafilterRep_card_le_continuum {F : Filter ℕ} (hF : F.IsFree) :
    ∃ W : Set (Ultrafilter ℕ), IsUltrafilterRep W F ∧ Cardinal.mk W ≤ Cardinal.continuum := by
  let S : Set (Set ℕ) := {A : Set ℕ | A ∉ F}
  let u : ↥S → Ultrafilter ℕ := fun A ↦
    Classical.choose (exists_isFree_ultrafilter_le_and_notMem hF A.2)
  have hu_spec : ∀ A : ↥S,
      (u A).IsFree ∧ (u A : Filter ℕ) ≤ F ∧ A.1 ∉ u A :=
    fun A ↦ Classical.choose_spec (exists_isFree_ultrafilter_le_and_notMem hF A.2)
  let W : Set (Ultrafilter ℕ) := Set.range u
  refine ⟨W, ?_, ?_⟩
  · rw [isUltrafilterRep_iff]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨A, rfl⟩
      exact (hu_spec A).1
    · ext B
      rw [mem_ultrafilterInter_iff]
      refine ⟨fun hall ↦ ?_, ?_⟩
      · by_contra hBnot
        exact (hu_spec ⟨B, hBnot⟩).2.2 (hall (u ⟨B, hBnot⟩) ⟨⟨B, hBnot⟩, rfl⟩)
      · rintro hBF _ ⟨A, rfl⟩
        exact Ultrafilter.mem_coe.mp ((hu_spec A).2.1 hBF)
  · have hset_nat : Cardinal.mk (Set ℕ) = Cardinal.continuum := by
      rw [Cardinal.mk_set, Cardinal.mk_denumerable ℕ, Cardinal.two_power_aleph0]
    exact Cardinal.mk_range_le.trans ((Cardinal.mk_set_le S).trans_eq hset_nat)

/-! ### 3. Union membership and uniqueness of finite ultrafilter intersections -/

/-- Given an indexed family of filters `F : Γ → Filter ℕ` and subsets `B γ ∈ F γ` for all
`γ : Γ`, the union $\bigcup_{\gamma \in \Gamma} B_\gamma$ belongs to `⨆ γ : Γ, F γ`. -/
theorem iUnion_mem_iSup_of_mem {Γ : Type*} {F : Γ → Filter ℕ} {B : Γ → Set ℕ}
    (hB : ∀ γ : Γ, B γ ∈ F γ) :
    (⋃ γ : Γ, B γ) ∈ ⨆ γ : Γ, F γ := by
  rw [Filter.mem_iSup]
  intro γ
  exact Filter.mem_of_superset (hB γ) (Set.subset_iUnion B γ)

/-- Given a collection `W` of ultrafilters on `ℕ` and sets `B U ∈ U` for every `U ∈ W`, the union
$\bigcup_{\mathfrak{U} \in \mathcal{W}} B_{\mathfrak{U}}$ belongs to `ultrafilterInter W`. -/
theorem biUnion_mem_ultrafilterInter {W : Set (Ultrafilter ℕ)} {B : Ultrafilter ℕ → Set ℕ}
    (hB : ∀ U ∈ W, B U ∈ U) :
    (⋃ U ∈ W, B U) ∈ ultrafilterInter W := by
  rw [mem_ultrafilterInter_iff]
  intro U hU
  exact Filter.mem_of_superset (hB U hU) (Set.subset_biUnion_of_mem hU)

/-- If `W` is a finite collection of ultrafilters on `ℕ` and an ultrafilter `U` refines
`ultrafilterInter W` ($\bigcap \mathcal{W} \subseteq \mathfrak{U}$), then `U ∈ W`. -/
theorem mem_of_finite_of_le_ultrafilterInter {W : Set (Ultrafilter ℕ)} (hW : W.Finite)
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ ultrafilterInter W) :
    U ∈ W := by
  classical
  by_contra hnot
  have hex : ∀ V : ↥W, ∃ B ∈ V.1, B ∉ U := by
    rintro ⟨V, hVW⟩
    by_contra! hall
    have hVU : V = U := by
      ext S
      refine ⟨hall S, fun hSU ↦ ?_⟩
      by_contra hSV
      have hScV : Sᶜ ∈ V := V.compl_mem_iff_notMem.mpr hSV
      exact U.empty_notMem (Set.inter_compl_self S ▸ Filter.inter_mem hSU (hall Sᶜ hScV))
    exact hnot (hVU ▸ hVW)
  let B : Ultrafilter ℕ → Set ℕ := fun V ↦
    if hV : V ∈ W then Classical.choose (hex ⟨V, hV⟩) else ∅
  have hB_mem : ∀ V ∈ W, B V ∈ V := fun V hVW ↦ by
    dsimp only [B]
    split_ifs
    exact (Classical.choose_spec (hex ⟨V, hVW⟩)).1
  have hBc_U : ∀ V ∈ W, (B V)ᶜ ∈ (U : Filter ℕ) := fun V hVW ↦ by
    dsimp only [B]
    split_ifs
    exact Ultrafilter.mem_coe.mpr
      (U.compl_mem_iff_notMem.mpr (Classical.choose_spec (hex ⟨V, hVW⟩)).2)
  have hinter_U : (⋂ V ∈ W, (B V)ᶜ) ∈ (U : Filter ℕ) := (Filter.biInter_mem hW).mpr hBc_U
  have hunion_U : (⋃ V ∈ W, B V) ∈ (U : Filter ℕ) :=
    hU (biUnion_mem_ultrafilterInter hB_mem)
  have hcompl : (⋃ V ∈ W, B V)ᶜ = ⋂ V ∈ W, (B V)ᶜ := Set.compl_iUnion₂ _
  rw [← hcompl] at hinter_U
  exact U.empty_notMem
    (Ultrafilter.mem_coe.mp (Set.inter_compl_self _ ▸ Filter.inter_mem hunion_U hinter_U))

/-- Finite ultrafilter representations are unique: if `W₁` and `W₂` are finite collections of
ultrafilters on `ℕ` with `ultrafilterInter W₁ = ultrafilterInter W₂`, then `W₁ = W₂`. -/
theorem eq_of_finite_of_ultrafilterInter_eq {W₁ W₂ : Set (Ultrafilter ℕ)}
    (hW₁ : W₁.Finite) (hW₂ : W₂.Finite) (hEq : ultrafilterInter W₁ = ultrafilterInter W₂) :
    W₁ = W₂ := by
  refine Set.Subset.antisymm (fun U hU ↦ ?_) (fun U hU ↦ ?_)
  · exact mem_of_finite_of_le_ultrafilterInter hW₂ (hEq ▸ le_ultrafilterInter hU)
  · exact mem_of_finite_of_le_ultrafilterInter hW₁ (hEq.symm ▸ le_ultrafilterInter hU)

/-- Every finite collection of at least two free ultrafilters on `ℕ` is minimal. -/
theorem isMinimalUltrafilterColl_of_finite {W : Set (Ultrafilter ℕ)} (hW_fin : W.Finite)
    (hW_free : ∀ U ∈ W, U.IsFree) (hW_nt : W.Nontrivial) :
    IsMinimalUltrafilterColl W := by
  rw [isMinimalUltrafilterColl_iff]
  refine ⟨hW_free, hW_nt, fun U hU hEq ↦ ?_⟩
  have hset_eq : W = W \ {U} := eq_of_finite_of_ultrafilterInter_eq hW_fin hW_fin.sdiff hEq
  have hmem_diff : U ∈ W \ {U} := by
    nth_rw 1 [hset_eq] at hU
    exact hU
  exact hmem_diff.2 (Set.mem_singleton U)

/-- The intersection of any non-empty finite collection of free ultrafilters on `ℕ` is
min-representable. -/
theorem isMinRepresentable_ultrafilterInter_of_finite {W : Set (Ultrafilter ℕ)}
    (hW_fin : W.Finite) (hW_ne : W.Nonempty) (hW_free : ∀ U ∈ W, U.IsFree) :
    IsMinRepresentable (ultrafilterInter W) := by
  rw [isMinRepresentable_iff]
  rcases hW_ne.exists_eq_singleton_or_nontrivial with ⟨U, rfl⟩ | hW_nt
  · exact Or.inl ⟨U, hW_free U (Set.mem_singleton U), (ultrafilterInter_singleton U).symm⟩
  · exact Or.inr ⟨W, isMinimalUltrafilterColl_of_finite hW_fin hW_free hW_nt, rfl⟩

/-! ### 4. Disjoint splitting and trace ultrafilter restrictions -/

/-- If `U` is an ultrafilter on `ℕ` that does not refine a filter `F₀`
($\mathfrak{F}_0 \not\subseteq \mathfrak{U}$), then every set `D ∈ F₀ ⊔ (U : Filter ℕ)` splits as a
disjoint union `D = A ∪ B` with `A ∈ U`, `B ∈ F₀`, and identical traces
`filterTrace (F₀ ⊔ (U : Filter ℕ)) A = filterTrace (U : Filter ℕ) A`. -/
theorem exists_disjoint_union_and_filterTrace_eq {F₀ : Filter ℕ} {U : Ultrafilter ℕ}
    (hnot : ¬ ((U : Filter ℕ) ≤ F₀)) {D : Set ℕ} (hD : D ∈ F₀ ⊔ (U : Filter ℕ)) :
    ∃ A ∈ U, ∃ B ∈ F₀, Disjoint A B ∧ A ∪ B = D ∧
      filterTrace (F₀ ⊔ (U : Filter ℕ)) A = filterTrace (U : Filter ℕ) A := by
  have hexK : ∃ K ∈ F₀, K ∉ (U : Filter ℕ) := by
    by_contra! hall
    exact hnot hall
  obtain ⟨K, hKF₀, hKU⟩ := hexK
  obtain ⟨hDF₀, hDU⟩ := Filter.mem_sup.mp hD
  let A : Set ℕ := D \ K
  let B : Set ℕ := D ∩ K
  have hKcU : Kᶜ ∈ U := U.compl_mem_iff_notMem.mpr (Ultrafilter.mem_coe.not.mp hKU)
  have hAU : A ∈ U := Filter.inter_mem (Ultrafilter.mem_coe.mp hDU) hKcU
  have hBF₀ : B ∈ F₀ := Filter.inter_mem hDF₀ hKF₀
  have hdisj : Disjoint A B :=
    Set.disjoint_left.mpr fun _ hxA hxB ↦ hxA.2 hxB.2
  have hunion : A ∪ B = D := Set.sdiff_union_inter D K
  refine ⟨A, hAU, B, hBF₀, hdisj, hunion, ?_⟩
  refine le_antisymm ?_ (filterTrace_mono le_sup_right A)
  intro S hS
  obtain ⟨C, hCU, rfl⟩ := mem_filterTrace_iff.mp hS
  refine mem_filterTrace_iff.mpr ⟨(C ∩ A) ∪ K, ?_, ?_⟩
  · refine Filter.mem_sup.mpr ⟨Filter.mem_of_superset hKF₀ Set.subset_union_right, ?_⟩
    exact Filter.mem_of_superset (Filter.inter_mem hCU (Ultrafilter.mem_coe.mpr hAU))
      Set.subset_union_left
  · ext x
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff]
    have hxA : x.1 ∈ A := x.2
    have hxK : x.1 ∉ K := hxA.2
    exact ⟨fun h ↦ h.elim And.left (fun hk ↦ (hxK hk).elim), fun hxC ↦ Or.inl ⟨hxC, hxA⟩⟩

/-- If `W` is a minimal representation of a filter `F` on `ℕ`, then for every `U ∈ W` there exists
`A ∈ U` such that `filterTrace F A = filterTrace (U : Filter ℕ) A`. -/
theorem exists_mem_filterTrace_eq_of_isMinimalUltrafilterRep {F : Filter ℕ}
    {W : Set (Ultrafilter ℕ)} (hW : IsMinimalUltrafilterRep W F) {U : Ultrafilter ℕ}
    (hU : U ∈ W) :
    ∃ A ∈ U, filterTrace F A = filterTrace (U : Filter ℕ) A := by
  rw [isMinimalUltrafilterRep_iff] at hW
  rcases hW with ⟨hmin, rfl⟩
  rw [isMinimalUltrafilterColl_iff] at hmin
  let F₀ : Filter ℕ := ultrafilterInter (W \ {U})
  have hsup : F₀ ⊔ (U : Filter ℕ) = ultrafilterInter W := by
    rw [sup_comm]
    exact ultrafilterInter_sup_of_mem hU
  have hnot : ¬ ((U : Filter ℕ) ≤ F₀) := fun hle ↦
    hmin.2.2 U hU (hsup.symm.trans (sup_eq_left.mpr hle))
  obtain ⟨A, hAU, _, _, _, _, htrace⟩ := exists_disjoint_union_and_filterTrace_eq hnot
    (Filter.univ_mem : Set.univ ∈ F₀ ⊔ (U : Filter ℕ))
  rw [hsup] at htrace
  exact ⟨A, hAU, htrace⟩

/-- No extremely not min-representable filter on `ℕ` is min-representable. -/
theorem IsExtremelyNotMinRepresentable.not_isMinRepresentable {F : Filter ℕ}
    (hF : IsExtremelyNotMinRepresentable F) :
    ¬ IsMinRepresentable F := by
  rw [isExtremelyNotMinRepresentable_iff] at hF
  intro hmin
  rw [isMinRepresentable_iff] at hmin
  rcases hmin with ⟨U, _, rfl⟩ | ⟨W, hW⟩
  · have hne : (U : Filter ℕ).NeBot := U.neBot
    have hpos : (U : Filter ℕ).IsPositiveSet Set.univ :=
      Filter.IsPositiveSet.of_mem Filter.univ_mem
    exact hF.2 Set.univ hpos
      (exists_ultrafilter_filterTrace_of_mem_ultrafilter (Ultrafilter.mem_coe.mp Filter.univ_mem))
  · obtain ⟨U, hUW⟩ := hW.1.2.1.nonempty
    obtain ⟨A, hAU, htrace⟩ := exists_mem_filterTrace_eq_of_isMinimalUltrafilterRep hW hUW
    have hU_free : (U : Filter ℕ).IsFree :=
      (Ultrafilter.isFree_iff_coe_isFree U).mp (hW.1.1 U hUW)
    have hU_le : (U : Filter ℕ) ≤ F := hW.2 ▸ le_ultrafilterInter hUW
    have hpos : F.IsPositiveSet A :=
      isPositiveSet_of_le_of_mem hU_free hU_le (Ultrafilter.mem_coe.mpr hAU)
    obtain ⟨V, hV⟩ := exists_ultrafilter_filterTrace_of_mem_ultrafilter hAU
    exact hF.2 A hpos ⟨V, hV.trans htrace.symm⟩

/-- For an extremely not min-representable filter `F`, removing any member `U ∈ W` from an
ultrafilter representation `W` of `F` leaves the intersection unchanged:
`ultrafilterInter (W \ {U}) = F`. -/
theorem IsExtremelyNotMinRepresentable.ultrafilterInter_diff_singleton_eq {F : Filter ℕ}
    (hF : IsExtremelyNotMinRepresentable F) {W : Set (Ultrafilter ℕ)}
    (hW : IsUltrafilterRep W F) {U : Ultrafilter ℕ} (hU : U ∈ W) :
    ultrafilterInter (W \ {U}) = F := by
  rw [isExtremelyNotMinRepresentable_iff] at hF
  rw [isUltrafilterRep_iff] at hW
  by_contra hne
  let F₀ : Filter ℕ := ultrafilterInter (W \ {U})
  have hsup : F₀ ⊔ (U : Filter ℕ) = F := by
    rw [sup_comm, ultrafilterInter_sup_of_mem hU, hW.2]
  have hnot : ¬ ((U : Filter ℕ) ≤ F₀) := fun hle ↦
    hne ((sup_eq_left.mpr hle).symm.trans hsup)
  obtain ⟨A, hAU, _, _, _, _, htrace⟩ := exists_disjoint_union_and_filterTrace_eq hnot
    (Filter.univ_mem : Set.univ ∈ F₀ ⊔ (U : Filter ℕ))
  rw [hsup] at htrace
  have hU_free : (U : Filter ℕ).IsFree :=
    (Ultrafilter.isFree_iff_coe_isFree U).mp (hW.1 U hU)
  have hU_le : (U : Filter ℕ) ≤ F := hW.2 ▸ le_ultrafilterInter hU
  have hpos : F.IsPositiveSet A :=
    isPositiveSet_of_le_of_mem hU_free hU_le (Ultrafilter.mem_coe.mpr hAU)
  obtain ⟨V, hV⟩ := exists_ultrafilter_filterTrace_of_mem_ultrafilter hAU
  exact hF.2 A hpos ⟨V, hV.trans htrace.symm⟩

/-- Removing any finite collection `S` of ultrafilters from a representation `W` of an extremely
not min-representable filter `F` yields another representation of `F`. -/
theorem IsExtremelyNotMinRepresentable.ultrafilterInter_diff_finite_eq {F : Filter ℕ}
    (hF : IsExtremelyNotMinRepresentable F) {W S : Set (Ultrafilter ℕ)}
    (hW : IsUltrafilterRep W F) (hS : S.Finite) :
    IsUltrafilterRep (W \ S) F := by
  refine Set.Finite.induction_on S hS (by simpa only [Set.sdiff_empty] using hW) ?_
  intro U T _ _ ih
  have heq : W \ insert U T = (W \ T) \ {U} := by
    ext V
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [heq]
  by_cases hUT : U ∈ W \ T
  · refine (isUltrafilterRep_iff).mpr ⟨fun V hV ↦ (isUltrafilterRep_iff.mp ih).1 V hV.1, ?_⟩
    exact hF.ultrafilterInter_diff_singleton_eq ih hUT
  · have hsame : (W \ T) \ {U} = W \ T := by
      ext V
      simp only [Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hVU ↦ hUT (hVU ▸ h)⟩⟩
    rwa [hsame]

/-! ### 5. Fréchet, summable, and Erdős–Ulam filters are extremely not min-representable -/

/-- Positive-set splitting criterion: if `F` is a free filter on `ℕ` such that every `F`-positive
set `A` contains a subset `B ⊆ A` with both `B` and `A \ B` `F`-positive, then `F` is extremely not
min-representable. -/
private lemma isExtremelyNotMinRepresentable_of_forall_isPositiveSet_split {F : Filter ℕ}
    (hF : F.IsFree)
    (hsplit : ∀ A : Set ℕ, F.IsPositiveSet A →
      ∃ B ⊆ A, F.IsPositiveSet B ∧ F.IsPositiveSet (A \ B)) :
    IsExtremelyNotMinRepresentable F := by
  rw [isExtremelyNotMinRepresentable_iff]
  refine ⟨hF, fun A hA ⟨V, hV⟩ ↦ ?_⟩
  obtain ⟨B, hBA, hB_pos, hAB_pos⟩ := hsplit A hA
  let S : Set ↥A := (Subtype.val : ↥A → ℕ) ⁻¹' B
  rcases V.mem_or_compl_mem S with hSV | hScV
  · have hS_tr : S ∈ filterTrace F A := hV ▸ Ultrafilter.mem_coe.mpr hSV
    obtain ⟨C, hCF, hC_eq⟩ := mem_filterTrace_iff.mp hS_tr
    have hsub : C ⊆ (A \ B)ᶜ := fun n hnC ⟨hnA, hnB⟩ ↦ by
      have hx : (⟨n, hnA⟩ : ↥A) ∈ (Subtype.val : ↥A → ℕ) ⁻¹' C := hnC
      rw [hC_eq] at hx
      exact hnB hx
    exact (Filter.isPositiveSet_iff.mp hAB_pos) (Filter.mem_of_superset hCF hsub)
  · have hSc_tr : Sᶜ ∈ filterTrace F A := hV ▸ Ultrafilter.mem_coe.mpr hScV
    obtain ⟨C, hCF, hC_eq⟩ := mem_filterTrace_iff.mp hSc_tr
    have hsub : C ⊆ Bᶜ := fun n hnC hnB ↦ by
      have hx : (⟨n, hBA hnB⟩ : ↥A) ∈ (Subtype.val : ↥A → ℕ) ⁻¹' C := hnC
      rw [hC_eq] at hx
      exact hx hnB
    exact (Filter.isPositiveSet_iff.mp hB_pos) (Filter.mem_of_superset hCF hsub)

/-- Disjointness of even-indexed and odd-indexed intervals `[d (2 * j), d (2 * j + 1))` and
`[d (2 * m + 1), d (2 * m + 2))` for a monotone sequence `d : ℕ → ℕ`. -/
private lemma disjoint_Ico_even_odd_of_monotone {d : ℕ → ℕ} (hd : Monotone d) (j m : ℕ) :
    Disjoint (Set.Ico (d (2 * j)) (d (2 * j + 1))) (Set.Ico (d (2 * m + 1)) (d (2 * m + 2))) := by
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  rcases le_or_gt j m with hjm | hmj
  · have hle : d (2 * j + 1) ≤ d (2 * m + 1) := hd (by omega)
    exact (hx₁.2.trans_le hle).not_ge hx₂.1
  · have hle : d (2 * m + 2) ≤ d (2 * j) := hd (by omega)
    exact (hx₂.2.trans_le hle).not_ge hx₁.1

/-- The Fréchet filter `Filter.cofinite` on `ℕ` is extremely not min-representable. -/
theorem isExtremelyNotMinRepresentable_cofinite :
    IsExtremelyNotMinRepresentable (Filter.cofinite : Filter ℕ) := by
  refine isExtremelyNotMinRepresentable_of_forall_isPositiveSet_split Filter.isFree_cofinite ?_
  intro A hA
  have hA_inf : A.Infinite := Filter.isFree_cofinite.isPositiveSet_infinite hA
  let e : ℕ ↪ ↥A := hA_inf.natEmbedding
  have he_inj : ∀ {m n : ℕ}, (e m : ℕ) = (e n : ℕ) → m = n :=
    fun h ↦ e.injective (Subtype.ext h)
  let B : Set ℕ := Set.range fun k : ℕ ↦ (e (2 * k) : ℕ)
  have hBA : B ⊆ A := by
    rintro _ ⟨k, rfl⟩
    exact (e (2 * k)).2
  have hB_inf : B.Infinite :=
    Set.infinite_range_of_injective fun m n h ↦ by
      have hmn := he_inj h
      omega
  have hAB_inf : (A \ B).Infinite := by
    refine (Set.infinite_range_of_injective (f := fun k : ℕ ↦ (e (2 * k + 1) : ℕ)) fun m n h ↦ by
      have hmn := he_inj h
      omega).mono ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨(e (2 * k + 1)).2, ?_⟩
    rintro ⟨m, hm⟩
    have hmn := he_inj hm
    omega
  refine ⟨B, hBA, ?_, ?_⟩
  · rw [Filter.isPositiveSet_iff, Filter.mem_cofinite, compl_compl]
    exact hB_inf
  · rw [Filter.isPositiveSet_iff, Filter.mem_cofinite, compl_compl]
    exact hAB_inf

/-- Helper: if a sequence `f : ℕ → ℝ` has block sums `1 ≤ ∑ i ∈ Finset.Ico (a k) (b k), f i` along
two sequences `a, b : ℕ → ℕ` tending to `∞` with `a k ≤ b k`, then `f` is not summable. -/
private lemma not_summable_of_one_le_sum_Ico {f : ℕ → ℝ} {a b : ℕ → ℕ}
    (ha : Filter.Tendsto a Filter.atTop Filter.atTop)
    (hb : Filter.Tendsto b Filter.atTop Filter.atTop)
    (hab : ∀ k : ℕ, a k ≤ b k)
    (hsum : ∀ k : ℕ, 1 ≤ ∑ i ∈ Finset.Ico (a k) (b k), f i) :
    ¬ Summable f := by
  intro hf
  let P : ℕ → ℝ := fun N ↦ ∑ i ∈ Finset.range N, f i
  have hP : Filter.Tendsto P Filter.atTop (nhds (∑' i : ℕ, f i)) := hf.hasSum.tendsto_sum_nat
  have hdiff : Filter.Tendsto (fun k : ℕ ↦ P (b k) - P (a k)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_apply, sub_self] using (hP.comp hb).sub (hP.comp ha)
  have hge : ∀ k : ℕ, 1 ≤ P (b k) - P (a k) := fun k ↦ by
    have hsplit : P (a k) + ∑ i ∈ Finset.Ico (a k) (b k), f i = P (b k) :=
      Finset.sum_range_add_sum_Ico f (hab k)
    linarith [hsum k]
  have hlim : (1 : ℝ) ≤ 0 := ge_of_tendsto' hdiff hge
  linarith

/-- Every free summable filter `Filter.summableFilter s` associated with a non-negative divergent
series `s : ℕ → ℝ` is extremely not min-representable. -/
theorem isExtremelyNotMinRepresentable_summableFilter {s : ℕ → ℝ} (hs : ∀ k : ℕ, 0 ≤ s k)
    (hdiv : ¬ Summable s) :
    IsExtremelyNotMinRepresentable (Filter.summableFilter s) := by
  have hfree : (Filter.summableFilter s).IsFree := Filter.isFree_summableFilter_iff.mpr hdiv
  refine isExtremelyNotMinRepresentable_of_forall_isPositiveSet_split hfree ?_
  intro A hA
  let sA : ℕ → ℝ := A.indicator s
  have hsA_nonneg : ∀ k : ℕ, 0 ≤ sA k := fun k ↦ Set.indicator_nonneg (fun j _ ↦ hs j) k
  have hsA_div : ¬ Summable sA := by
    rw [← summable_subtype_iff_indicator]
    exact Filter.isPositiveSet_summableFilter_iff.mp hA
  have htend : Filter.Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, sA i)
      Filter.atTop Filter.atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hsA_nonneg).mp hsA_div
  have hex : ∀ m : ℕ, ∃ N > m, 1 ≤ ∑ i ∈ Finset.Ico m N, sA i := fun m ↦ by
    have hev := (htend.eventually_ge_atTop ((∑ i ∈ Finset.range m, sA i) + 1)).and
      (Filter.eventually_gt_atTop m)
    obtain ⟨N, hN_sum, hN_gt⟩ := hev.exists
    have hsplit := Finset.sum_range_add_sum_Ico sA hN_gt.le
    exact ⟨N, hN_gt, by linarith⟩
  let d : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ Classical.choose (hex prev)
  have hd_lt : ∀ n : ℕ, d n < d (n + 1) :=
    fun n ↦ (Classical.choose_spec (hex (d n))).1
  have hd_sum : ∀ n : ℕ, 1 ≤ ∑ i ∈ Finset.Ico (d n) (d (n + 1)), sA i :=
    fun n ↦ (Classical.choose_spec (hex (d n))).2
  have hd_strict : StrictMono d := strictMono_nat_of_lt_succ hd_lt
  let E : Set ℕ := ⋃ j : ℕ, Set.Ico (d (2 * j)) (d (2 * j + 1))
  let B : Set ℕ := A ∩ E
  refine ⟨B, Set.inter_subset_left, ?_, ?_⟩
  · rw [Filter.isPositiveSet_summableFilter_iff]
    change ¬ Summable (s ∘ (Subtype.val : ↥B → ℕ))
    rw [summable_subtype_iff_indicator]
    refine not_summable_of_one_le_sum_Ico (a := fun j ↦ d (2 * j)) (b := fun j ↦ d (2 * j + 1))
      (hd_strict.tendsto_atTop.comp (Filter.tendsto_id.const_mul_atTop' (by norm_num : 0 < 2)))
      (hd_strict.tendsto_atTop.comp
        ((Filter.tendsto_add_atTop_nat 1).comp
          (Filter.tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))))
      (fun j ↦ (hd_lt (2 * j)).le) fun j ↦ ?_
    have heq : ∑ i ∈ Finset.Ico (d (2 * j)) (d (2 * j + 1)), B.indicator s i =
        ∑ i ∈ Finset.Ico (d (2 * j)) (d (2 * j + 1)), sA i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiE : i ∈ E := Set.mem_iUnion.mpr ⟨j, Finset.mem_Ico.mp hi⟩
      by_cases hiA : i ∈ A <;> simp [B, sA, hiA, hiE]
    rw [heq]
    exact hd_sum (2 * j)
  · rw [Filter.isPositiveSet_summableFilter_iff]
    change ¬ Summable (s ∘ (Subtype.val : ↥(A \ B) → ℕ))
    rw [summable_subtype_iff_indicator]
    refine not_summable_of_one_le_sum_Ico
      (a := fun m ↦ d (2 * m + 1)) (b := fun m ↦ d (2 * m + 2))
      (hd_strict.tendsto_atTop.comp
        ((Filter.tendsto_add_atTop_nat 1).comp
          (Filter.tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))))
      (hd_strict.tendsto_atTop.comp
        ((Filter.tendsto_add_atTop_nat 2).comp
          (Filter.tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))))
      (fun m ↦ (hd_lt (2 * m + 1)).le) fun m ↦ ?_
    have heq : ∑ i ∈ Finset.Ico (d (2 * m + 1)) (d (2 * m + 2)), (A \ B).indicator s i =
        ∑ i ∈ Finset.Ico (d (2 * m + 1)) (d (2 * m + 2)), sA i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_notE : i ∉ E := by
        rintro ⟨_, ⟨j, rfl⟩, hij⟩
        exact (disjoint_Ico_even_odd_of_monotone hd_strict.monotone j m).notMem_of_mem_left
          hij (Finset.mem_Ico.mp hi)
      by_cases hiA : i ∈ A <;> simp [B, sA, hiA, hi_notE]
    rw [heq]
    exact hd_sum (2 * m + 1)

/-- Every Erdős–Ulam filter `erdosUlamFilter s hs hdiv` associated with a non-negative divergent
series `s : ℕ → ℝ` is extremely not min-representable. -/
theorem isExtremelyNotMinRepresentable_erdosUlamFilter {s : ℕ → ℝ} (hs : ∀ k : ℕ, 0 ≤ s k)
    (hdiv : ¬ Summable s) :
    IsExtremelyNotMinRepresentable (erdosUlamFilter s hs hdiv) := by
  refine isExtremelyNotMinRepresentable_of_forall_isPositiveSet_split
    (isFree_erdosUlamFilter s hs hdiv) ?_
  intro A hA
  have hα_pos : 0 < erdosUlamDensity s A :=
    (isPositiveSet_erdosUlamFilter_iff hs hdiv).mp hA
  set α : ℝ := erdosUlamDensity s A
  have hex : ∀ m : ℕ, ∃ k ≥ m, α / 2 < erdosUlamRatio s (A ∩ Set.Ico m (k + 1)) k := fun m ↦ by
    have hsplit : A = (A ∩ Set.Iio m) ∪ (A ∩ Set.Ici m) := by
      ext x
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ici]
      exact ⟨fun hx ↦ (lt_or_ge x m).elim (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr ⟨hx, h⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hfin_zero : erdosUlamDensity s (A ∩ Set.Iio m) = 0 :=
      erdosUlamDensity_of_finite hs hdiv ((Set.finite_Iio m).subset Set.inter_subset_right)
    have htail_ge : α ≤ erdosUlamDensity s (A ∩ Set.Ici m) := by
      have hle := erdosUlamDensity_union_le hs (A ∩ Set.Iio m) (A ∩ Set.Ici m)
      rw [← hsplit, hfin_zero, zero_add] at hle
      exact hle
    have hlt : α / 2 < Filter.limsup (erdosUlamRatio s (A ∩ Set.Ici m)) Filter.atTop := by
      rw [← erdosUlamDensity_def]
      linarith
    have hfreq := Filter.frequently_lt_of_lt_limsup
      (isCoboundedUnder_erdosUlamRatio hs (A ∩ Set.Ici m)) hlt
    obtain ⟨k, hkm, hk_gt⟩ := Filter.frequently_atTop.mp hfreq m
    have hratio_eq : erdosUlamRatio s (A ∩ Set.Ico m (k + 1)) k =
        erdosUlamRatio s (A ∩ Set.Ici m) k := by
      rw [erdosUlamRatio_def, erdosUlamRatio_def]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i < k + 1 := Finset.mem_range.mp hi
      by_cases hiA : i ∈ A <;> by_cases him : m ≤ i <;>
        simp [Set.mem_Ico, Set.mem_Ici, hiA, him, hik]
    exact ⟨k, hkm, hratio_eq.symm ▸ hk_gt⟩
  let step : ℕ → ℕ := fun m ↦ Classical.choose (hex m)
  have hstep_ge : ∀ m : ℕ, m ≤ step m := fun m ↦ (Classical.choose_spec (hex m)).1
  have hstep_gt : ∀ m : ℕ, α / 2 < erdosUlamRatio s (A ∩ Set.Ico m (step m + 1)) (step m) :=
    fun m ↦ (Classical.choose_spec (hex m)).2
  let d : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ step prev + 1
  have hd_succ : ∀ n : ℕ, d (n + 1) = step (d n) + 1 := fun _ ↦ rfl
  have hd_strict : StrictMono d :=
    strictMono_nat_of_lt_succ fun n ↦ Nat.lt_succ_of_le (hstep_ge (d n))
  let E : Set ℕ := ⋃ j : ℕ, Set.Ico (d (2 * j)) (d (2 * j + 1))
  let B : Set ℕ := A ∩ E
  refine ⟨B, Set.inter_subset_left, ?_, ?_⟩
  · rw [isPositiveSet_erdosUlamFilter_iff hs hdiv]
    have hfreq : ∃ᶠ k : ℕ in Filter.atTop, α / 2 ≤ erdosUlamRatio s B k := by
      refine Filter.frequently_atTop.mpr fun N ↦ ⟨step (d (2 * N)), ?_, ?_⟩
      · exact (Nat.le_mul_of_pos_left N (by norm_num)).trans
          ((hd_strict.id_le (2 * N)).trans (hstep_ge (d (2 * N))))
      · have hsub : A ∩ Set.Ico (d (2 * N)) (step (d (2 * N)) + 1) ⊆ B := by
          intro x ⟨hxA, hxI⟩
          exact ⟨hxA, Set.mem_iUnion.mpr ⟨N, hd_succ (2 * N) ▸ hxI⟩⟩
        exact (hstep_gt (d (2 * N))).le.trans (erdosUlamRatio_mono hs hsub _)
    have hle : α / 2 ≤ erdosUlamDensity s B :=
      Filter.le_limsup_of_frequently_le hfreq (isBoundedUnder_erdosUlamRatio hs B)
    linarith
  · rw [isPositiveSet_erdosUlamFilter_iff hs hdiv]
    have hfreq : ∃ᶠ k : ℕ in Filter.atTop, α / 2 ≤ erdosUlamRatio s (A \ B) k := by
      refine Filter.frequently_atTop.mpr fun N ↦ ⟨step (d (2 * N + 1)), ?_, ?_⟩
      · have hN : N ≤ 2 * N + 1 := by omega
        exact hN.trans ((hd_strict.id_le (2 * N + 1)).trans (hstep_ge (d (2 * N + 1))))
      · have hsub : A ∩ Set.Ico (d (2 * N + 1)) (step (d (2 * N + 1)) + 1) ⊆ A \ B := by
          intro x ⟨hxA, hxI⟩
          refine ⟨hxA, fun ⟨_, hxE⟩ ↦ ?_⟩
          obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hxE
          have hxI' : x ∈ Set.Ico (d (2 * N + 1)) (d (2 * N + 2)) :=
            hd_succ (2 * N + 1) ▸ hxI
          exact (disjoint_Ico_even_odd_of_monotone hd_strict.monotone j N).notMem_of_mem_left
            hxj hxI'
        exact (hstep_gt (d (2 * N + 1))).le.trans (erdosUlamRatio_mono hs hsub _)
    have hle : α / 2 ≤ erdosUlamDensity s (A \ B) :=
      Filter.le_limsup_of_frequently_le hfreq (isBoundedUnder_erdosUlamRatio hs (A \ B))
    linarith

/-- The statistical convergence filter `statisticalConvFilter` on `ℕ` is extremely not
min-representable. -/
theorem isExtremelyNotMinRepresentable_statisticalConvFilter :
    IsExtremelyNotMinRepresentable statisticalConvFilter := by
  rw [statisticalConvFilter_eq_erdosUlamFilter_const_one]
  exact isExtremelyNotMinRepresentable_erdosUlamFilter (fun _ ↦ zero_le_one) not_summable_const_one

/-! ### 6. Minimal representations of prescribed cardinality -/

/-- Every minimal collection `W` of free ultrafilters on `ℕ` has cardinality at least `2`. -/
theorem two_le_card_of_isMinimalUltrafilterColl {W : Set (Ultrafilter ℕ)}
    (hW : IsMinimalUltrafilterColl W) :
    (2 : Cardinal.{0}) ≤ Cardinal.mk W := by
  obtain ⟨U₁, hU₁, U₂, hU₂, hne⟩ := (isMinimalUltrafilterColl_iff.mp hW).2.1
  let f : Bool → ↥W := fun b ↦ if b then ⟨U₁, hU₁⟩ else ⟨U₂, hU₂⟩
  have hf : Function.Injective f := by
    rintro (_ | _) (_ | _) h <;> simp [f, hne, hne.symm] at h ⊢
  simpa only [Cardinal.mk_bool] using Cardinal.mk_le_of_injective hf

/-- No filter on `ℕ` possesses a minimal ultrafilter representation of cardinality strictly less
than `2`. -/
theorem not_exists_isMinimalUltrafilterRep_of_card_lt_two {α : Cardinal.{0}} (hα : α < 2) :
    ¬ ∃ (F : Filter ℕ) (W : Set (Ultrafilter ℕ)),
      F.IsFree ∧ IsMinimalUltrafilterRep W F ∧ Cardinal.mk W = α := by
  rintro ⟨_, W, _, hW, rfl⟩
  exact hα.not_ge (two_le_card_of_isMinimalUltrafilterColl (isMinimalUltrafilterRep_iff.mp hW).1)

/-- No free filter on `ℕ` possesses a minimal ultrafilter representation of cardinality `0`. -/
theorem not_exists_isMinimalUltrafilterRep_card_zero :
    ¬ ∃ (F : Filter ℕ) (W : Set (Ultrafilter ℕ)),
      F.IsFree ∧ IsMinimalUltrafilterRep W F ∧ Cardinal.mk W = 0 :=
  not_exists_isMinimalUltrafilterRep_of_card_lt_two (by norm_num)

/-- No free filter on `ℕ` possesses a minimal ultrafilter representation of cardinality `1`. -/
theorem not_exists_isMinimalUltrafilterRep_card_one :
    ¬ ∃ (F : Filter ℕ) (W : Set (Ultrafilter ℕ)),
      F.IsFree ∧ IsMinimalUltrafilterRep W F ∧ Cardinal.mk W = 1 :=
  not_exists_isMinimalUltrafilterRep_of_card_lt_two (by norm_num)

/-- For every cardinal `α` satisfying `2 ≤ α ≤ Cardinal.continuum`, there exists a free filter `F`
on `ℕ` with a minimal ultrafilter representation `W` of cardinality exactly `α`. -/
theorem exists_isFree_isMinimalUltrafilterRep_of_card_le_continuum {α : Cardinal.{0}}
    (hα₂ : 2 ≤ α) (hαc : α ≤ Cardinal.continuum) :
    ∃ (F : Filter ℕ) (W : Set (Ultrafilter ℕ)),
      F.IsFree ∧ IsMinimalUltrafilterRep W F ∧ Cardinal.mk W = α := by
  have hmad := Topology.isMaximalAlmostDisjointFamily_continuumMadFamily
  have hle_mad : α ≤ Cardinal.mk Topology.continuumMadFamily :=
    Cardinal.mk_continuumMadFamily.symm ▸ hαc
  obtain ⟨Γ, hΓ_sub, hΓ_card⟩ := Cardinal.le_mk_iff_exists_subset.mp hle_mad
  have hΓ_ad : Topology.IsAlmostDisjointFamily Γ := hmad.isAlmostDisjointFamily.mono hΓ_sub
  have hne_bot : ∀ A : ↥Γ, (Filter.cofinite ⊓ Filter.principal A.1).NeBot := fun A ↦ by
    have hpos : (Filter.cofinite : Filter ℕ).IsPositiveSet A.1 := by
      rw [Filter.isPositiveSet_iff, Filter.mem_cofinite, compl_compl]
      exact hΓ_ad.infinite_of_mem A.2
    exact hpos.neBot_inf_principal
  let u : ↥Γ → Ultrafilter ℕ := fun A ↦
    @Ultrafilter.of ℕ (Filter.cofinite ⊓ Filter.principal A.1) (hne_bot A)
  have hu_le : ∀ A : ↥Γ, (u A : Filter ℕ) ≤ Filter.cofinite ⊓ Filter.principal A.1 :=
    fun A ↦ @Ultrafilter.of_le ℕ (Filter.cofinite ⊓ Filter.principal A.1) (hne_bot A)
  have hu_free : ∀ A : ↥Γ, (u A).IsFree := fun A ↦
    (Ultrafilter.isFree_iff (u A)).mpr ((hu_le A).trans inf_le_left)
  have hu_mem : ∀ A : ↥Γ, A.1 ∈ u A := fun A ↦
    Ultrafilter.mem_coe.mp (Filter.le_principal_iff.mp ((hu_le A).trans inf_le_right))
  have hu_inj : Function.Injective u := fun A B hAB ↦ by
    by_contra hne
    have hfin : (A.1 ∩ B.1).Finite :=
      hΓ_ad.finite_inter A.2 B.2 (Subtype.coe_ne_coe.mpr hne)
    have hinter_mem : A.1 ∩ B.1 ∈ (u A : Filter ℕ) :=
      Filter.inter_mem (Ultrafilter.mem_coe.mpr (hu_mem A))
        (Ultrafilter.mem_coe.mpr (hAB ▸ hu_mem B))
    exact ((Ultrafilter.isFree_iff_coe_isFree (u A)).mp (hu_free A)).notMem_of_finite
      hfin hinter_mem
  let W : Set (Ultrafilter ℕ) := Set.range u
  have hW_card : Cardinal.mk W = α := by
    have hrange := Cardinal.mk_range_eq_of_injective hu_inj
    simpa only [Cardinal.lift_id, hΓ_card] using hrange
  have hW_nt : W.Nontrivial := by
    have h1lt : (1 : Cardinal.{0}) < Cardinal.mk W :=
      (by norm_num : (1 : Cardinal.{0}) < 2).trans_le (hW_card.symm ▸ hα₂)
    have : Nontrivial ↥W := Cardinal.one_lt_iff_nontrivial.mp h1lt
    exact Set.nontrivial_coe_sort.mp inferInstance
  have hW_free : ∀ U ∈ W, U.IsFree := by
    rintro _ ⟨A, rfl⟩
    exact hu_free A
  have hW_min : IsMinimalUltrafilterColl W := by
    rw [isMinimalUltrafilterColl_iff]
    refine ⟨hW_free, hW_nt, ?_⟩
    rintro _ ⟨B, rfl⟩ hEq
    let D : Set ℕ := ⋃ (A : ↥Γ) (_ : A ≠ B), (A.1 \ B.1)
    have hD_mem_diff : D ∈ ultrafilterInter (W \ {u B}) := by
      rw [mem_ultrafilterInter_iff]
      rintro _ ⟨⟨A, rfl⟩, hnot_eq⟩
      have hAB : A ≠ B := fun h ↦ hnot_eq (Set.mem_singleton_iff.mpr (congrArg u h))
      have hfin : (A.1 ∩ B.1).Finite :=
        hΓ_ad.finite_inter A.2 B.2 (Subtype.coe_ne_coe.mpr hAB)
      have hcompl_mem : (A.1 ∩ B.1)ᶜ ∈ (u A : Filter ℕ) :=
        ((Ultrafilter.isFree_iff_coe_isFree (u A)).mp (hu_free A)).compl_mem_of_finite hfin
      have hdiff_mem : A.1 \ B.1 ∈ u A := by
        have heq : A.1 \ B.1 = A.1 ∩ (A.1 ∩ B.1)ᶜ := by
          ext n
          simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff]
          tauto
        rw [heq]
        exact Filter.inter_mem (hu_mem A) (Ultrafilter.mem_coe.mp hcompl_mem)
      exact Filter.mem_of_superset hdiff_mem fun _ hn ↦ Set.mem_iUnion₂.mpr ⟨A, hAB, hn⟩
    have hD_mem_W : D ∈ ultrafilterInter W := hEq ▸ hD_mem_diff
    have hD_mem_B : D ∈ u B := mem_ultrafilterInter_iff.mp hD_mem_W (u B) ⟨B, rfl⟩
    have hdisj : D ∩ B.1 = ∅ := by
      ext n
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and, D,
        Set.mem_iUnion, Set.mem_sdiff]
      rintro ⟨_, _, _, hnB⟩
      exact hnB
    exact (u B).empty_notMem (hdisj ▸ Filter.inter_mem hD_mem_B (hu_mem B))
  refine ⟨ultrafilterInter W, W, ?_, ?_, hW_card⟩
  · exact isFree_ultrafilterInter hW_nt.nonempty hW_free
  · rw [isMinimalUltrafilterRep_iff]
    exact ⟨hW_min, rfl⟩

/-- For every cardinal `α` satisfying `2 ≤ α` and `α < Cardinal.continuum`, there exists a free
filter `F` on `ℕ` with a minimal ultrafilter representation `W` of cardinality `α`. -/
theorem exists_isFree_isMinimalUltrafilterRep_of_card_lt_continuum {α : Cardinal.{0}}
    (hα₂ : 2 ≤ α) (hαc : α < Cardinal.continuum) :
    ∃ (F : Filter ℕ) (W : Set (Ultrafilter ℕ)),
      F.IsFree ∧ IsMinimalUltrafilterRep W F ∧ Cardinal.mk W = α :=
  exists_isFree_isMinimalUltrafilterRep_of_card_le_continuum hα₂ hαc.le

/-! ### 7. Disjoint partition structure of finite or countable minimal collections -/

/-- For any finite or countably infinite minimal indexed family `U : ι → Ultrafilter ℕ` of distinct
free ultrafilters on `ℕ`, there exists a pairwise disjoint partition `N : ι → Set ℕ` of `ℕ` with
`N k ∈ U k` for every `k : ι`, and a set `A ⊆ ℕ` belongs to `ultrafilterInter (Set.range U)` if
and only if `A` is the union of sets `B k ∈ U k` satisfying `B k ⊆ N k`. -/
theorem exists_partition_of_countable_isMinimalUltrafilterColl {ι : Type*} [Countable ι]
    {U : ι → Ultrafilter ℕ} (hinj : Function.Injective U)
    (hW : IsMinimalUltrafilterColl (Set.range U)) :
    ∃ N : ι → Set ℕ, Pairwise (Disjoint on N) ∧ (⋃ k : ι, N k) = Set.univ ∧
      (∀ k : ι, N k ∈ U k) ∧
      ∀ A : Set ℕ, A ∈ ultrafilterInter (Set.range U) ↔
        ∃ B : ι → Set ℕ, (∀ k : ι, B k ∈ U k ∧ B k ⊆ N k) ∧ A = ⋃ k : ι, B k := by
  classical
  let W : Set (Ultrafilter ℕ) := Set.range U
  obtain ⟨_, hW_nt, hW_min⟩ := isMinimalUltrafilterColl_iff.mp hW
  obtain ⟨_, ⟨k₀, -⟩⟩ := hW_nt.nonempty
  have hexM : ∀ k : ι, ∃ M ∈ U k, ∀ j : ι, j ≠ k → Mᶜ ∈ U j := fun k ↦ by
    have hnot_le : ¬ ((U k : Filter ℕ) ≤ ultrafilterInter (W \ {U k})) := fun hle ↦ by
      have hsup := ultrafilterInter_sup_of_mem (U := U k) (Set.mem_range_self k)
      exact hW_min (U k) (Set.mem_range_self k) (hsup.symm.trans (sup_eq_right.mpr hle))
    have hexC : ∃ C ∈ ultrafilterInter (W \ {U k}), C ∉ (U k : Filter ℕ) := by
      by_contra! hall
      exact hnot_le hall
    obtain ⟨C, hCW, hCU⟩ := hexC
    refine ⟨Cᶜ, (U k).compl_mem_iff_notMem.mpr (Ultrafilter.mem_coe.not.mp hCU), fun j hjk ↦ ?_⟩
    rw [compl_compl]
    exact mem_ultrafilterInter_iff.mp hCW (U j)
      ⟨Set.mem_range_self j, Set.mem_singleton_iff.not.mpr (hinj.ne hjk)⟩
  let M : ι → Set ℕ := fun k ↦ Classical.choose (hexM k)
  have hM_mem : ∀ k : ι, M k ∈ U k := fun k ↦ (Classical.choose_spec (hexM k)).1
  have hM_compl : ∀ k j : ι, j ≠ k → (M k)ᶜ ∈ U j := fun k ↦ (Classical.choose_spec (hexM k)).2
  obtain ⟨f, hf⟩ := exists_injective_nat ι
  let N' : ι → Set ℕ := fun k ↦ M k ∩ ⋂ (j : ι) (_ : f j < f k), (M j)ᶜ
  have hN'_mem : ∀ k : ι, N' k ∈ U k := fun k ↦ by
    have hfin : {j : ι | f j < f k}.Finite := (Set.finite_Iio (f k)).preimage hf.injOn
    have hinter : (⋂ j ∈ {j : ι | f j < f k}, (M j)ᶜ) ∈ (U k : Filter ℕ) :=
      (Filter.biInter_mem hfin).mpr fun j hj ↦
        Ultrafilter.mem_coe.mpr (hM_compl j k fun h ↦ (h ▸ hj : f k < f k).false)
    exact Filter.inter_mem (hM_mem k) (Ultrafilter.mem_coe.mp hinter)
  have hN'_disj : Pairwise (Disjoint on N') := fun k₁ k₂ hk ↦ by
    refine Set.disjoint_left.mpr fun n hn₁ hn₂ ↦ ?_
    rcases lt_or_gt_of_ne (hf.ne hk) with hlt | hgt
    · have hn_not : n ∈ (M k₁)ᶜ := Set.mem_iInter₂.mp hn₂.2 k₁ hlt
      exact hn_not hn₁.1
    · have hn_not : n ∈ (M k₂)ᶜ := Set.mem_iInter₂.mp hn₁.2 k₂ hgt
      exact hn_not hn₂.1
  let R : Set ℕ := (⋃ j : ι, N' j)ᶜ
  let N : ι → Set ℕ := fun k ↦ if k = k₀ then N' k₀ ∪ R else N' k
  have hR_disj : ∀ k : ι, Disjoint R (N' k) := fun k ↦
    Set.disjoint_left.mpr fun n hnR hnN ↦ hnR (Set.mem_iUnion.mpr ⟨k, hnN⟩)
  have hN_univ : (⋃ k : ι, N k) = Set.univ := by
    ext n
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hn : ∃ j : ι, n ∈ N' j
    · obtain ⟨j, hj⟩ := hn
      refine ⟨j, ?_⟩
      dsimp only [N]
      split_ifs with hjk
      · subst hjk
        exact Or.inl hj
      · exact hj
    · refine ⟨k₀, ?_⟩
      dsimp only [N]
      rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      exact Or.inr fun hmem ↦ hn (Set.mem_iUnion.mp hmem)
  have hN_mem : ∀ k : ι, N k ∈ U k := fun k ↦ by
    dsimp only [N]
    split_ifs with hk
    · subst hk
      exact Filter.mem_of_superset (hN'_mem k) Set.subset_union_left
    · exact hN'_mem k
  refine ⟨N, ?_, hN_univ, hN_mem, ?_⟩
  · intro k₁ k₂ hk
    change Disjoint (N k₁) (N k₂)
    by_cases h₁ : k₁ = k₀ <;> by_cases h₂ : k₂ = k₀
    · exact (hk (h₁.trans h₂.symm)).elim
    · subst h₁
      dsimp only [N]
      rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, ite_eq_right_iff.mpr fun h ↦ (h₂ h).elim]
      exact (hN'_disj hk).union_left (hR_disj k₂)
    · subst h₂
      dsimp only [N]
      rw [ite_eq_right_iff.mpr fun h ↦ (h₁ h).elim, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      exact (hN'_disj hk).union_right (hR_disj k₁).symm
    · dsimp only [N]
      rw [ite_eq_right_iff.mpr fun h ↦ (h₁ h).elim, ite_eq_right_iff.mpr fun h ↦ (h₂ h).elim]
      exact hN'_disj hk
  · intro A
    refine ⟨fun hA ↦ ⟨fun k ↦ A ∩ N k, fun k ↦ ?_, ?_⟩, ?_⟩
    · exact ⟨Filter.inter_mem (mem_ultrafilterInter_iff.mp hA (U k) (Set.mem_range_self k))
        (hN_mem k), Set.inter_subset_right⟩
    · rw [← Set.inter_iUnion, hN_univ, Set.inter_univ]
    · rintro ⟨B, hB, rfl⟩
      rw [mem_ultrafilterInter_iff]
      rintro _ ⟨k, rfl⟩
      exact Filter.mem_of_superset (hB k).1 (Set.subset_iUnion B k)

/-- Set-indexed partition characterization for a countable minimal representation `W` of a filter
`F` on `ℕ`. -/
theorem exists_partition_of_countable_isMinimalUltrafilterRep {F : Filter ℕ}
    {W : Set (Ultrafilter ℕ)} (hW_cnt : W.Countable) (hW : IsMinimalUltrafilterRep W F) :
    ∃ N : ↥W → Set ℕ, Pairwise (Disjoint on N) ∧ (⋃ U : ↥W, N U) = Set.univ ∧
      (∀ U : ↥W, N U ∈ U.1) ∧
      ∀ A : Set ℕ, A ∈ F ↔
        ∃ B : ↥W → Set ℕ, (∀ U : ↥W, B U ∈ U.1 ∧ B U ⊆ N U) ∧ A = ⋃ U : ↥W, B U := by
  have : Countable ↥W := hW_cnt.to_subtype
  obtain ⟨hmin, rfl⟩ := isMinimalUltrafilterRep_iff.mp hW
  have hrange : Set.range (Subtype.val : ↥W → Ultrafilter ℕ) = W := Subtype.range_coe
  have hres := exists_partition_of_countable_isMinimalUltrafilterColl Subtype.val_injective
    (hrange.symm ▸ hmin)
  rwa [hrange] at hres

/-- For any finite family `U : Fin n → Ultrafilter ℕ` ($n \ge 2$) of pairwise distinct free
ultrafilters on `ℕ`, there exists a pairwise disjoint partition `N : Fin n → Set ℕ` of `ℕ` with
`N k ∈ U k` for every `k : Fin n`, and `A ∈ ultrafilterInter (Set.range U)` if and only if `A` is
the union of sets `B k ∈ U k` with `B k ⊆ N k`. -/
theorem exists_partition_of_finite_ultrafilterColl {n : ℕ} (hn : 2 ≤ n)
    {U : Fin n → Ultrafilter ℕ} (hinj : Function.Injective U)
    (hfree : ∀ k : Fin n, (U k).IsFree) :
    ∃ N : Fin n → Set ℕ, Pairwise (Disjoint on N) ∧ (⋃ k : Fin n, N k) = Set.univ ∧
      (∀ k : Fin n, N k ∈ U k) ∧
      ∀ A : Set ℕ, A ∈ ultrafilterInter (Set.range U) ↔
        ∃ B : Fin n → Set ℕ, (∀ k : Fin n, B k ∈ U k ∧ B k ⊆ N k) ∧ A = ⋃ k : Fin n, B k := by
  have hfree_range : ∀ V ∈ Set.range U, V.IsFree := by
    rintro _ ⟨k, rfl⟩
    exact hfree k
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hnt : (Set.range U).Nontrivial :=
    ⟨U i₀, Set.mem_range_self i₀, U i₁, Set.mem_range_self i₁, hinj.ne hi₀₁⟩
  exact exists_partition_of_countable_isMinimalUltrafilterColl hinj
    (isMinimalUltrafilterColl_of_finite (Set.finite_range U) hfree_range hnt)

/-! ### 8. Non-uniqueness of countably infinite minimal representations -/

/-- For any countably infinite minimal indexed collection `U : ℕ → Ultrafilter ℕ` of distinct free
ultrafilters on `ℕ`, there exists a free ultrafilter `U₀ ∉ Set.range U` refining
`ultrafilterInter (Set.range U)` such that
`ultrafilterInter (insert U₀ (Set.range U)) = ultrafilterInter (Set.range U)`. -/
theorem exists_isFree_ultrafilter_notMem_of_infinite_minimal {U : ℕ → Ultrafilter ℕ}
    (hinj : Function.Injective U) (hW : IsMinimalUltrafilterColl (Set.range U)) :
    ∃ U₀ : Ultrafilter ℕ, U₀.IsFree ∧ (U₀ : Filter ℕ) ≤ ultrafilterInter (Set.range U) ∧
      U₀ ∉ Set.range U ∧
      ultrafilterInter (insert U₀ (Set.range U)) = ultrafilterInter (Set.range U) := by
  obtain ⟨N, hN_disj, _, hN_mem, _⟩ :=
    exists_partition_of_countable_isMinimalUltrafilterColl hinj hW
  let G : Filter ℕ :=
    { sets := {A : Set ℕ | ∃ j : ℕ, ∀ k > j, A ∩ N k ∈ U k}
      univ_sets := ⟨0, fun k _ ↦ by simpa only [Set.univ_inter] using hN_mem k⟩
      sets_of_superset := fun {A D} ⟨j, hj⟩ hAD ↦
        ⟨j, fun k hk ↦ Filter.mem_of_superset (hj k hk) (Set.inter_subset_inter_left (N k) hAD)⟩
      inter_sets := fun {A B} ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ ↦
        ⟨max j₁ j₂, fun k hk ↦ by
          have h₁ : A ∩ N k ∈ U k := hj₁ k ((le_max_left j₁ j₂).trans_lt hk)
          have h₂ : B ∩ N k ∈ U k := hj₂ k ((le_max_right j₁ j₂).trans_lt hk)
          have heq : (A ∩ B) ∩ N k = (A ∩ N k) ∩ (B ∩ N k) := by
            ext x
            simp only [Set.mem_inter_iff]
            tauto
          rw [heq]
          exact Filter.inter_mem h₁ h₂⟩ }
  have hG_neBot : G.NeBot := Filter.neBot_iff.mpr fun hbot ↦ by
    have hemp : (∅ : Set ℕ) ∈ G := hbot.symm ▸ Filter.empty_mem_iff_bot.mpr rfl
    obtain ⟨j, hj⟩ := hemp
    have hmem := hj (j + 1) (Nat.lt_succ_self j)
    rw [Set.empty_inter] at hmem
    exact (U (j + 1)).empty_notMem hmem
  have hG_le : G ≤ ultrafilterInter (Set.range U) := fun A hA ↦
    ⟨0, fun k _ ↦ Filter.inter_mem
      (mem_ultrafilterInter_iff.mp hA (U k) (Set.mem_range_self k)) (hN_mem k)⟩
  -- Note: `T k = ⋃ m > k, N m` is the tail union (where `main.tex` line 499 printed `\bigcap`).
  let T : ℕ → Set ℕ := fun k ↦ ⋃ m > k, N m
  have hT_G : ∀ k : ℕ, T k ∈ G := fun k ↦
    ⟨k, fun m hm ↦ Filter.mem_of_superset (hN_mem m)
      fun _ hn ↦ ⟨Set.mem_iUnion₂.mpr ⟨m, hm, hn⟩, hn⟩⟩
  have hT_notU : ∀ k : ℕ, T k ∉ U k := fun k hTU ↦ by
    have hdisj : Disjoint (T k) (N k) :=
      Set.disjoint_iUnion₂_left.mpr fun m hm ↦ hN_disj hm.ne'
    exact (U k).empty_notMem (hdisj.inter_eq ▸ Filter.inter_mem hTU (hN_mem k))
  let U₀ : Ultrafilter ℕ := @Ultrafilter.of ℕ G hG_neBot
  have hU₀_G : (U₀ : Filter ℕ) ≤ G := @Ultrafilter.of_le ℕ G hG_neBot
  have hU₀_inter : (U₀ : Filter ℕ) ≤ ultrafilterInter (Set.range U) := hU₀_G.trans hG_le
  have hfree_inter : (ultrafilterInter (Set.range U)).IsFree :=
    isFree_ultrafilterInter ⟨U 0, Set.mem_range_self 0⟩ (isMinimalUltrafilterColl_iff.mp hW).1
  have hU₀_free : U₀.IsFree :=
    (Ultrafilter.isFree_iff U₀).mpr (hU₀_inter.trans hfree_inter.le_cofinite)
  have hU₀_notMem : U₀ ∉ Set.range U := by
    rintro ⟨k, hk⟩
    have hmem : T k ∈ U₀ := Ultrafilter.mem_coe.mp (hU₀_G (hT_G k))
    exact hT_notU k (hk ▸ hmem)
  refine ⟨U₀, hU₀_free, hU₀_inter, hU₀_notMem, ?_⟩
  rw [ultrafilterInter_insert]
  exact sup_eq_right.mpr hU₀_inter

/-- Set-level formulation of non-uniqueness for countably infinite minimal ultrafilter
representations: if `W` is a countably infinite minimal representation of `F`, there exists a free
ultrafilter `U₀ ∉ W` refining `F` such that `insert U₀ W` also represents `F`. -/
theorem exists_isFree_ultrafilter_notMem_of_countable_infinite_isMinimalUltrafilterRep
    {F : Filter ℕ} {W : Set (Ultrafilter ℕ)} (hW_cnt : W.Countable) (hW_inf : W.Infinite)
    (hW : IsMinimalUltrafilterRep W F) :
    ∃ U₀ : Ultrafilter ℕ, U₀.IsFree ∧ (U₀ : Filter ℕ) ≤ F ∧ U₀ ∉ W ∧
      IsUltrafilterRep (insert U₀ W) F := by
  have hcard : Cardinal.mk ↥W = Cardinal.aleph0 :=
    le_antisymm (Cardinal.le_aleph0_iff_set_countable.mpr hW_cnt)
      (Cardinal.aleph0_le_mk_set.mpr hW_inf)
  obtain ⟨e⟩ := Cardinal.eq.mp ((Cardinal.mk_denumerable ℕ).trans hcard.symm)
  let U : ℕ → Ultrafilter ℕ := fun k ↦ (e k).1
  have hinj : Function.Injective U := Subtype.val_injective.comp e.injective
  have hrange : Set.range U = W := by
    ext V
    refine ⟨?_, fun hVW ↦ ⟨e.symm ⟨V, hVW⟩, congrArg Subtype.val (e.apply_symm_apply ⟨V, hVW⟩)⟩⟩
    rintro ⟨k, rfl⟩
    exact (e k).2
  obtain ⟨hmin, rfl⟩ := isMinimalUltrafilterRep_iff.mp hW
  obtain ⟨U₀, hU₀_free, hU₀_le, hU₀_not, hinsert⟩ :=
    exists_isFree_ultrafilter_notMem_of_infinite_minimal hinj (hrange.symm ▸ hmin)
  rw [hrange] at hU₀_le hU₀_not hinsert
  refine ⟨U₀, hU₀_free, hU₀_le, hU₀_not, ?_⟩
  rw [isUltrafilterRep_iff]
  refine ⟨?_, hinsert⟩
  rintro V (rfl | hVW)
  · exact hU₀_free
  · exact (isMinimalUltrafilterColl_iff.mp hmin).1 V hVW

/-! ### 9. Inavoidable ultrafilters and uniqueness of minimal representations -/

/-- If there exists `A ∈ U` such that `filterTrace F A = filterTrace (U : Filter ℕ) A`, then the
ultrafilter `U` is inavoidable for `F`. -/
theorem isInavoidable_of_exists_filterTrace_eq {F : Filter ℕ} {U : Ultrafilter ℕ}
    (h : ∃ A ∈ U, filterTrace F A = filterTrace (U : Filter ℕ) A) :
    IsInavoidable U F := by
  obtain ⟨A, hAU, htrace⟩ := h
  have hinf_eq : F ⊓ Filter.principal A = (U : Filter ℕ) := by
    have hU_inf : (U : Filter ℕ) ⊓ Filter.principal A = (U : Filter ℕ) :=
      inf_eq_left.mpr (Filter.le_principal_iff.mpr (Ultrafilter.mem_coe.mpr hAU))
    exact (filterTrace_eq_iff_inf_principal_eq.mp htrace).trans hU_inf
  have hAc_notF : Aᶜ ∉ F := fun hAc ↦ by
    have hemp : (∅ : Set ℕ) ∈ F ⊓ Filter.principal A := by
      rw [← Set.compl_inter_self A]
      exact Filter.inter_mem (Filter.mem_inf_of_left hAc)
        (Filter.mem_inf_of_right (Filter.mem_principal_self A))
    rw [hinf_eq] at hemp
    exact U.empty_notMem (Ultrafilter.mem_coe.mp hemp)
  rw [isInavoidable_iff]
  intro W hW
  obtain ⟨_, rfl⟩ := isUltrafilterRep_iff.mp hW
  have hexV : ∃ V ∈ W, Aᶜ ∉ V := by
    by_contra! hall
    exact hAc_notF (mem_ultrafilterInter_iff.mpr hall)
  obtain ⟨V, hVW, hAcV⟩ := hexV
  have hAV : A ∈ V := V.compl_notMem_iff.mp hAcV
  have hV_le_U : (V : Filter ℕ) ≤ (U : Filter ℕ) := by
    rw [← hinf_eq]
    exact le_inf (le_ultrafilterInter hVW)
      (Filter.le_principal_iff.mpr (Ultrafilter.mem_coe.mpr hAV))
  have hVU : V = U := by
    ext S
    refine ⟨fun hSV ↦ ?_, fun hSU ↦ Ultrafilter.mem_coe.mp (hV_le_U (Ultrafilter.mem_coe.mpr hSU))⟩
    by_contra hSU
    have hScU : Sᶜ ∈ U := U.compl_mem_iff_notMem.mpr hSU
    have hScV : Sᶜ ∈ V := Ultrafilter.mem_coe.mp (hV_le_U (Ultrafilter.mem_coe.mpr hScU))
    exact V.empty_notMem (Set.inter_compl_self S ▸ Filter.inter_mem hSV hScV)
  exact hVU ▸ hVW

/-- If `F` is a free filter on `ℕ` and `U` is inavoidable for `F`, then `U` is free and there
exists `A ∈ U` such that `filterTrace F A = filterTrace (U : Filter ℕ) A`. -/
theorem exists_filterTrace_eq_of_isInavoidable {F : Filter ℕ} (hF : F.IsFree) {U : Ultrafilter ℕ}
    (hU_inav : IsInavoidable U F) :
    U.IsFree ∧ ∃ A ∈ U, filterTrace F A = filterTrace (U : Filter ℕ) A := by
  let W_all : Set (Ultrafilter ℕ) := {V : Ultrafilter ℕ | V.IsFree ∧ (V : Filter ℕ) ≤ F}
  have hrep_all : IsUltrafilterRep W_all F := isUltrafilterRep_setOf_isFree_le hF
  have hU_mem : U ∈ W_all := (isInavoidable_iff.mp hU_inav) W_all hrep_all
  refine ⟨hU_mem.1, ?_⟩
  let F₀ : Filter ℕ := ultrafilterInter (W_all \ {U})
  have hsup : F₀ ⊔ (U : Filter ℕ) = F := by
    rw [sup_comm, ultrafilterInter_sup_of_mem hU_mem, (isUltrafilterRep_iff.mp hrep_all).2]
  have hnot : ¬ ((U : Filter ℕ) ≤ F₀) := fun hle ↦ by
    have hF₀_eq : F₀ = F := (sup_eq_left.mpr hle).symm.trans hsup
    have hrep_diff : IsUltrafilterRep (W_all \ {U}) F :=
      isUltrafilterRep_iff.mpr ⟨fun _ hV ↦ hV.1.1, hF₀_eq⟩
    have hmem_diff : U ∈ W_all \ {U} := (isInavoidable_iff.mp hU_inav) (W_all \ {U}) hrep_diff
    exact hmem_diff.2 (Set.mem_singleton U)
  obtain ⟨A, hAU, _, _, _, _, htrace⟩ := exists_disjoint_union_and_filterTrace_eq hnot
    (Filter.univ_mem : Set.univ ∈ F₀ ⊔ (U : Filter ℕ))
  rw [hsup] at htrace
  exact ⟨A, hAU, htrace⟩

/-- For any free filter `F` on `ℕ` and any ultrafilter `U` on `ℕ`, `U` is inavoidable for `F` if
and only if there exists `A ∈ U` such that `filterTrace F A = filterTrace (U : Filter ℕ) A`. -/
theorem isInavoidable_iff_exists_filterTrace_eq {F : Filter ℕ} (hF : F.IsFree)
    {U : Ultrafilter ℕ} :
    IsInavoidable U F ↔ ∃ A ∈ U, filterTrace F A = filterTrace (U : Filter ℕ) A :=
  ⟨fun h ↦ (exists_filterTrace_eq_of_isInavoidable hF h).2, isInavoidable_of_exists_filterTrace_eq⟩

/-- Every member `U` of a minimal ultrafilter representation `W` of `F` is inavoidable for `F`. -/
theorem isInavoidable_of_mem_isMinimalUltrafilterRep {F : Filter ℕ} {W : Set (Ultrafilter ℕ)}
    (hW : IsMinimalUltrafilterRep W F) {U : Ultrafilter ℕ} (hU : U ∈ W) :
    IsInavoidable U F :=
  isInavoidable_of_exists_filterTrace_eq
    (exists_mem_filterTrace_eq_of_isMinimalUltrafilterRep hW hU)

/-- Any minimal ultrafilter representation `W_min` of `F` is contained in every ultrafilter
representation `W` of `F`. -/
theorem subset_of_isMinimalUltrafilterRep_of_isUltrafilterRep {F : Filter ℕ}
    {W_min W : Set (Ultrafilter ℕ)} (hW_min : IsMinimalUltrafilterRep W_min F)
    (hW : IsUltrafilterRep W F) :
    W_min ⊆ W := by
  intro U hU
  exact (isInavoidable_iff.mp (isInavoidable_of_mem_isMinimalUltrafilterRep hW_min hU)) W hW

/-- Minimal ultrafilter representations are unique: if `W₁` and `W₂` are minimal representations
of the same filter `F` on `ℕ`, then `W₁ = W₂`. -/
theorem isMinimalUltrafilterRep_unique {F : Filter ℕ} {W₁ W₂ : Set (Ultrafilter ℕ)}
    (hW₁ : IsMinimalUltrafilterRep W₁ F) (hW₂ : IsMinimalUltrafilterRep W₂ F) :
    W₁ = W₂ :=
  Set.Subset.antisymm
    (subset_of_isMinimalUltrafilterRep_of_isUltrafilterRep hW₁ hW₂.isUltrafilterRep)
    (subset_of_isMinimalUltrafilterRep_of_isUltrafilterRep hW₂ hW₁.isUltrafilterRep)

end Papers.arxiv_2012_02866
