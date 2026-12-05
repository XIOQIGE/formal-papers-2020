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

public import PaperLib.AlgebraicTopology.SimplicialComplex.DiscreteMorseMatching
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.Graph.Subgraph
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Powerset
public import Mathlib.Order.Cover
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Grade
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Shade Preliminaries (`arXiv:2009.11527v9`)

Foundational set-theoretic matchings, undirected multigraph infection, pandemic subsets, nuclei,
edge shades, and abstract shade-map preliminaries for Darij Grinberg, *The Elser nuclei sum
revisited* (`arXiv:2009.11527v9`), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2009_11527.SetCovers`, `Papers.arxiv_2009_11527.FinsetCovers`: single-element
  covering relations on `Set E` and `Finset E`.
- `Papers.arxiv_2009_11527.powerSet`, `Papers.arxiv_2009_11527.powerSetOf`: power sets.
- `Papers.arxiv_2009_11527.IsInvolution`, `Papers.arxiv_2009_11527.IsCompleteMatching`,
  `Papers.arxiv_2009_11527.IsCompleteFinsetMatching`: involutions and complete matchings with
  alternating-sum cancellation and parity-equinumerosity lemmas.
- `Papers.arxiv_2009_11527.IsEdgePath`, `Papers.arxiv_2009_11527.EdgeInfects`,
  `Papers.arxiv_2009_11527.IsPandemic`, `Papers.arxiv_2009_11527.IsNucleus`,
  `Papers.arxiv_2009_11527.edgeShade`, `Papers.arxiv_2009_11527.edgeShadeSub`: multigraph
  infection, pandemicity, nuclei, and edge shades with monotonicity and toggle invariance.
- `Papers.arxiv_2009_11527.IsShadeMap`, `Papers.arxiv_2009_11527.IsInclusionPreserving`,
  `Papers.arxiv_2009_11527.IsInclusionReversing`, `Papers.arxiv_2009_11527.dualShade`,
  `Papers.arxiv_2009_11527.dualInclusionShadeEquiv`: abstract shade maps, monotonicity duality,
  and finite disjoint union/difference invariance.

## Source correspondence

- `elsersum-journal.tex` (`sec.elser`): `IsEdgePath`,
  `EdgeInfects`, `IsPandemic`, `IsNucleus`.
- `elsersum-journal.tex` (`subsect.sets`, `def.sets.prec-sets`,
  `def.sets.PE`, `def.sets.invol`, `def.sets.comp-match`, `lem.sets.srvinv`, `lem.toggle`):
  `SetCovers`, `FinsetCovers`, `powerSet`, `powerSetOf`, `IsInvolution`, `IsCompleteMatching`,
  `IsCompleteFinsetMatching`, `sum_neg_one_pow_ncard_eq_zero_of_isCompleteMatching`,
  `sum_neg_one_pow_card_eq_zero_of_isCompleteFinsetMatching`,
  `sum_powerset_neg_one_pow_card_eq_zero`, `finsum_powerset_neg_one_pow_ncard_eq_zero`.
- `elsersum-journal.tex` (`def.Shade`, `lem.Shade-monoton`,
  `lem.Shade-tog`, `eq.lem.Shade-tog.union`, `eq.lem.Shade-tog.diff`): `edgeShade`,
  `edgeShadeSub`, `edgeShade_mono`, `edgeShade_union_singleton_of_notMem`,
  `edgeShade_sdiff_singleton_of_notMem`.
- `elsersum-journal.tex` (`def.Shade.shademap`,
  `def.inclusion-pres`, `prop.Shade.dual`, `lem.Shade.FuG`, `lem.Shade.FoG`): `IsShadeMap`,
  `IsInclusionPreserving`, `IsInclusionReversing`, `dualShade`, `dualInclusionShadeEquiv`,
  `IsShadeMap.union_eq_of_finite_disjoint`, `IsShadeMap.sdiff_eq_of_finite_disjoint`.
-/

public section

namespace Papers.arxiv_2009_11527

open scoped Graph

/-! ### Set-theoretical covering, involutions, and complete matchings -/

section SetNotions

variable {E : Type*}

/-- A set `B` covers `A` by a single element (`A ≺ B`) iff `A ⋖ B` in `Set E`. -/
public abbrev SetCovers (A B : Set E) : Prop := A ⋖ B
theorem setCovers_def (A B : Set E) : SetCovers A B ↔ ∃ b ∈ B \ A, B = A ∪ {b} :=
  Set.covBy_iff_exists_mem_sdiff_union
theorem setCovers_iff {A B : Set E} : SetCovers A B ↔ ∃ b ∈ B \ A, B = A ∪ {b} :=
  Set.covBy_iff_exists_mem_sdiff_union

/-- Equivalent formulation of `SetCovers` via `insert` of an element outside `A`. -/
theorem setCovers_iff_exists_notMem_insert {A B : Set E} :
    SetCovers A B ↔ ∃ b ∉ A, B = insert b A := by
  rw [setCovers_iff]
  exact ⟨fun ⟨b, ⟨_, hbA⟩, hB⟩ ↦ ⟨b, hbA, hB.trans Set.union_singleton⟩,
    fun ⟨b, hbA, hB⟩ ↦ ⟨b, ⟨hB ▸ Set.mem_insert b A, hbA⟩, hB.trans Set.union_singleton.symm⟩⟩

/-- If `SetCovers A B`, then `A ⊆ B`. -/
theorem SetCovers.subset {A B : Set E} (h : SetCovers A B) : A ⊆ B := h.le

/-- If `SetCovers A B`, then `A` is a strict subset of `B`. -/
theorem SetCovers.ssubset {A B : Set E} (h : SetCovers A B) : A ⊂ B := h.lt

/-- Covering sets are distinct. -/
theorem SetCovers.ne {A B : Set E} (h : SetCovers A B) : A ≠ B := CovBy.ne h

/-- Set covering `SetCovers A B` coincides with the lattice covering relation `A ⋖ B`. -/
theorem setCovers_iff_covBy {A B : Set E} : SetCovers A B ↔ A ⋖ B := Iff.rfl

/-- For arbitrary sets `A, B`, `SetCovers A B` holds iff `A ⊆ B` and `(B \ A).ncard = 1`. -/
theorem setCovers_iff_subset_and_ncard_sdiff_eq_one {A B : Set E} :
    SetCovers A B ↔ A ⊆ B ∧ (B \ A).ncard = 1 :=
  Set.covBy_iff_ncard_sdiff_eq_one

/-- If `B` is finite and `SetCovers A B`, then `B.ncard = A.ncard + 1`. -/
theorem SetCovers.ncard_eq {A B : Set E} (hB : B.Finite) (h : SetCovers A B) :
    B.ncard = A.ncard + 1 := by
  rcases setCovers_iff_exists_notMem_insert.mp h with ⟨b, hbA, rfl⟩
  exact Set.ncard_insert_of_notMem hbA (hB.subset (Set.subset_insert b A))

/-- Covering relation on `Finset E` (`A ⋖ B`, equivalent to `SetCovers` on coerced sets). -/
public abbrev FinsetCovers (A B : Finset E) : Prop := A ⋖ B
theorem finsetCovers_def (A B : Finset E) :
    FinsetCovers A B ↔ SetCovers (A : Set E) (B : Set E) :=
  (Finset.coe_covBy_coe (s := A) (t := B)).symm
theorem finsetCovers_iff {A B : Finset E} :
    FinsetCovers A B ↔ ∃ b ∈ B, b ∉ A ∧ (B : Set E) = (A : Set E) ∪ {b} := by
  simp only [finsetCovers_def, setCovers_iff, Set.mem_sdiff, Finset.mem_coe, and_assoc]

/-- Finite-set covering `FinsetCovers A B` coincides with the lattice relation `A ⋖ B`. -/
theorem finsetCovers_iff_covBy {A B : Finset E} : FinsetCovers A B ↔ A ⋖ B := Iff.rfl

/-- If `FinsetCovers A B`, then `B.card = A.card + 1`. -/
theorem FinsetCovers.card_eq {A B : Finset E} (h : FinsetCovers A B) : B.card = A.card + 1 :=
  (Nat.covBy_iff_add_one_eq.mp (CovBy.card_finset h)).symm

/-- Distinctness for `FinsetCovers`. -/
theorem FinsetCovers.ne {A B : Finset E} (h : FinsetCovers A B) : A ≠ B := CovBy.ne h

/-- The power set `𝒫(E)` of a type `E`, viewed as the universal set of subsets of `E`. -/
def powerSet (E : Type*) : Set (Set E) := Set.univ
theorem powerSet_def (E : Type*) : powerSet E = Set.univ := by rfl
@[simp] theorem mem_powerSet (F : Set E) : F ∈ powerSet E := trivial

/-- The power set `𝒫(S)` of a subset `S : Set E`. -/
def powerSetOf (S : Set E) : Set (Set E) := S.powerset
theorem powerSetOf_def (S : Set E) : powerSetOf S = S.powerset := by rfl
@[simp, grind =] theorem mem_powerSetOf_iff {S F : Set E} : F ∈ powerSetOf S ↔ F ⊆ S := Iff.rfl

/-- A self-map `μ : α → α` is an involution if `Function.Involutive μ`. -/
public abbrev IsInvolution {α : Type*} (μ : α → α) : Prop := Function.Involutive μ
theorem isInvolution_def {α : Type*} (μ : α → α) : IsInvolution μ ↔ μ ∘ μ = id :=
  ⟨fun h ↦ funext h, fun h x ↦ congr_fun h x⟩
theorem isInvolution_iff_involutive {α : Type*} {μ : α → α} :
    IsInvolution μ ↔ Function.Involutive μ := Iff.rfl

/-- Applying an involution twice returns the original element. -/
theorem IsInvolution.apply_apply {α : Type*} {μ : α → α} (h : IsInvolution μ) (x : α) :
    μ (μ x) = x := h x

/-- Every involution is bijective. -/
theorem IsInvolution.bijective {α : Type*} {μ : α → α} (h : IsInvolution μ) :
    Function.Bijective μ := Function.Involutive.bijective h

/-- A complete matching of `𝒜 ⊆ 𝒫(E)` is an involution `μ : 𝒜 → 𝒜` such that every `F ∈ 𝒜`
satisfies `μ(F) ≺ F` or `F ≺ μ(F)`. -/
public abbrev IsCompleteMatching (𝒜 : Set (Set E)) (μ : 𝒜 → 𝒜) : Prop :=
  Set.IsCompleteMatching 𝒜 μ
theorem isCompleteMatching_def (𝒜 : Set (Set E)) (μ : 𝒜 → 𝒜) : IsCompleteMatching 𝒜 μ ↔
    IsInvolution μ ∧ ∀ F : 𝒜, SetCovers (μ F).1 F.1 ∨ SetCovers F.1 (μ F).1 :=
  Set.isCompleteMatching_iff
theorem isCompleteMatching_iff {𝒜 : Set (Set E)} {μ : 𝒜 → 𝒜} :
    IsCompleteMatching 𝒜 μ ↔
      IsInvolution μ ∧ ∀ F : 𝒜, SetCovers (μ F).1 F.1 ∨ SetCovers F.1 (μ F).1 :=
  Set.isCompleteMatching_iff

/-- A complete matching has no fixed points. -/
theorem IsCompleteMatching.ne_self {𝒜 : Set (Set E)} {μ : 𝒜 → 𝒜}
    (hμ : IsCompleteMatching 𝒜 μ) (F : 𝒜) : μ F ≠ F :=
  Set.IsCompleteMatching.ne_self hμ F

/-- Finite-set version of a complete matching on `𝒜 : Finset (Finset E)`. -/
public abbrev IsCompleteFinsetMatching (𝒜 : Finset (Finset E)) (μ : 𝒜 → 𝒜) : Prop :=
  Finset.IsCompleteMatching 𝒜 μ
theorem isCompleteFinsetMatching_def (𝒜 : Finset (Finset E)) (μ : 𝒜 → 𝒜) :
    IsCompleteFinsetMatching 𝒜 μ ↔
      IsInvolution μ ∧ ∀ F : 𝒜, FinsetCovers (μ F).1 F.1 ∨ FinsetCovers F.1 (μ F).1 :=
  Finset.isCompleteMatching_iff
theorem isCompleteFinsetMatching_iff {𝒜 : Finset (Finset E)} {μ : 𝒜 → 𝒜} :
    IsCompleteFinsetMatching 𝒜 μ ↔
      IsInvolution μ ∧ ∀ F : 𝒜, FinsetCovers (μ F).1 F.1 ∨ FinsetCovers F.1 (μ F).1 :=
  Finset.isCompleteMatching_iff

/-- A complete matching on a finite family of finite sets has no fixed points. -/
theorem IsCompleteFinsetMatching.ne_self {𝒜 : Finset (Finset E)} {μ : 𝒜 → 𝒜}
    (hμ : IsCompleteFinsetMatching 𝒜 μ) (F : 𝒜) : μ F ≠ F :=
  Finset.IsCompleteMatching.ne_self hμ F

private lemma neg_one_pow_add_eq_zero_of_succ {a b : ℕ} (h : a = b + 1 ∨ b = a + 1) :
    (-1 : ℤ) ^ a + (-1 : ℤ) ^ b = 0 := by rcases h with rfl | rfl <;> ring

/-- Alternating-sum cancellation for a complete matching on a finite family of finite sets. -/
theorem sum_neg_one_pow_card_eq_zero_of_isCompleteFinsetMatching
    {𝒜 : Finset (Finset E)} {μ : 𝒜 → 𝒜} (hμ : IsCompleteFinsetMatching 𝒜 μ) :
    ∑ F ∈ 𝒜, (-1 : ℤ) ^ F.card = 0 :=
  Finset.sum_neg_one_pow_card_eq_zero_of_isCompleteMatching hμ

/-- A complete matching on `𝒜 : Finset (Finset E)` pairs even-sized and odd-sized members. -/
theorem card_filter_even_eq_card_filter_odd_of_isCompleteFinsetMatching
    {𝒜 : Finset (Finset E)} {μ : 𝒜 → 𝒜} (hμ : IsCompleteFinsetMatching 𝒜 μ) :
    ({F ∈ 𝒜 | Even F.card}).card = ({F ∈ 𝒜 | Odd F.card}).card :=
  Finset.card_even_eq_card_odd_of_isCompleteMatching hμ

/-- Alternating-sum cancellation over `h𝒜.toFinset` for a complete matching of finite sets. -/
theorem sum_toFinset_neg_one_pow_ncard_eq_zero_of_isCompleteMatching
    {𝒜 : Set (Set E)} (h𝒜 : 𝒜.Finite) (hfin : ∀ F ∈ 𝒜, F.Finite) {μ : 𝒜 → 𝒜}
    (hμ : IsCompleteMatching 𝒜 μ) : ∑ F ∈ h𝒜.toFinset, (-1 : ℤ) ^ F.ncard = 0 := by
  classical
  obtain ⟨hinv, hcov⟩ := isCompleteMatching_iff.mp hμ
  let instFintype𝒜 : Fintype 𝒜 := h𝒜.fintype
  have hbij : ∑ F ∈ h𝒜.toFinset, (-1 : ℤ) ^ F.ncard = ∑ F : 𝒜, (-1 : ℤ) ^ F.1.ncard :=
    Finset.sum_bij (fun F hF ↦ ⟨F, h𝒜.mem_toFinset.mp hF⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun F _ ↦ ⟨F.1, h𝒜.mem_toFinset.mpr F.2, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hbij]
  refine Finset.sum_involution (fun F _ ↦ μ F) (fun F _ ↦ ?_)
    (fun F _ _ ↦ Set.IsCompleteMatching.ne_self hμ F) (fun F _ ↦ Finset.mem_univ _)
    (fun F _ ↦ hinv F)
  exact neg_one_pow_add_eq_zero_of_succ
    ((hcov F).imp (fun h ↦ SetCovers.ncard_eq (hfin F.1 F.2) h)
      (fun h ↦ SetCovers.ncard_eq (hfin (μ F).1 (μ F).2) h))

/-- Alternating `finsum` cancellation for a complete matching of a finite family of sets. -/
theorem finsum_neg_one_pow_ncard_eq_zero_of_isCompleteMatching
    {𝒜 : Set (Set E)} (h𝒜 : 𝒜.Finite) (hfin : ∀ F ∈ 𝒜, F.Finite) {μ : 𝒜 → 𝒜}
    (hμ : IsCompleteMatching 𝒜 μ) : ∑ᶠ F ∈ 𝒜, (-1 : ℤ) ^ F.ncard = 0 := by
  rw [finsum_mem_eq_finite_toFinset_sum _ h𝒜]
  exact sum_toFinset_neg_one_pow_ncard_eq_zero_of_isCompleteMatching h𝒜 hfin hμ

/-- Alternating `finsum` cancellation for a complete matching of `𝒜 ⊆ 𝒫(E)` on finite `E`. -/
theorem sum_neg_one_pow_ncard_eq_zero_of_isCompleteMatching [Finite E]
    {𝒜 : Set (Set E)} {μ : 𝒜 → 𝒜} (hμ : IsCompleteMatching 𝒜 μ) :
    ∑ᶠ F ∈ 𝒜, (-1 : ℤ) ^ F.ncard = 0 :=
  finsum_neg_one_pow_ncard_eq_zero_of_isCompleteMatching (Set.toFinite 𝒜)
    (fun F _ ↦ Set.toFinite F) hμ

/-- Parity-equinumerosity of even-sized and odd-sized members under a complete matching. -/
theorem ncard_even_eq_ncard_odd_of_isCompleteMatching
    {𝒜 : Set (Set E)} (h𝒜 : 𝒜.Finite) (hfin : ∀ F ∈ 𝒜, F.Finite) {μ : 𝒜 → 𝒜}
    (hμ : IsCompleteMatching 𝒜 μ) :
    {F ∈ 𝒜 | Even F.ncard}.ncard = {F ∈ 𝒜 | Odd F.ncard}.ncard := by
  classical
  obtain ⟨hinv, hcov⟩ := isCompleteMatching_iff.mp hμ
  have hEvenFin : {F ∈ 𝒜 | Even F.ncard}.Finite := h𝒜.subset fun _ h ↦ h.1
  have hOddFin : {F ∈ 𝒜 | Odd F.ncard}.Finite := h𝒜.subset fun _ h ↦ h.1
  rw [Set.ncard_eq_toFinset_card _ hEvenFin, Set.ncard_eq_toFinset_card _ hOddFin]
  have hflip : ∀ F : 𝒜, Even (μ F).1.ncard ↔ Odd F.1.ncard := fun F ↦ by
    rcases hcov F with hcovF | hcovF
    · rw [SetCovers.ncard_eq (hfin F.1 F.2) hcovF, Nat.odd_add_one, Nat.not_odd_iff_even]
    · rw [SetCovers.ncard_eq (hfin (μ F).1 (μ F).2) hcovF, Nat.even_add_one, Nat.not_even_iff_odd]
  refine Finset.card_bij (fun F hF ↦ (μ ⟨F, (hEvenFin.mem_toFinset.mp hF).1⟩).1) ?_
    (fun _ _ _ _ hEq ↦ congrArg Subtype.val (hinv.bijective.1 (Subtype.ext hEq))) ?_
  · intro F hF
    obtain ⟨hF𝒜, heven⟩ := hEvenFin.mem_toFinset.mp hF
    refine hOddFin.mem_toFinset.mpr ⟨(μ ⟨F, hF𝒜⟩).2, ?_⟩
    rw [← Nat.not_even_iff_odd, hflip ⟨F, hF𝒜⟩, ← Nat.not_even_iff_odd]
    exact fun hnot ↦ hnot heven
  · intro G hG
    obtain ⟨hG𝒜, hodd⟩ := hOddFin.mem_toFinset.mp hG
    exact ⟨(μ ⟨G, hG𝒜⟩).1,
      hEvenFin.mem_toFinset.mpr ⟨(μ ⟨G, hG𝒜⟩).2, (hflip ⟨G, hG𝒜⟩).mpr hodd⟩,
      congrArg Subtype.val (hinv ⟨G, hG𝒜⟩)⟩

/-- For any nonempty `U : Finset E`, `∑_{F ⊆ U} (-1)^{|F|} = 0`, proved via an element-toggling
complete matching on `U.powerset`. -/
theorem sum_powerset_neg_one_pow_card_eq_zero {U : Finset E} (hU : U.Nonempty) :
    ∑ F ∈ U.powerset, (-1 : ℤ) ^ F.card = 0 := by
  classical
  obtain ⟨u, hu⟩ := hU
  let μ : U.powerset → U.powerset := fun F ↦
    if u ∈ F.1 then ⟨F.1.erase u, Finset.mem_powerset.mpr
      ((Finset.erase_subset u F.1).trans (Finset.mem_powerset.mp F.2))⟩
    else ⟨insert u F.1, Finset.mem_powerset.mpr
      (Finset.insert_subset_iff.mpr ⟨hu, Finset.mem_powerset.mp F.2⟩)⟩
  refine sum_neg_one_pow_card_eq_zero_of_isCompleteFinsetMatching (μ := μ)
    (isCompleteFinsetMatching_iff.mpr
      ⟨isInvolution_iff_involutive.mpr fun F ↦ Subtype.ext ?_, fun F ↦ ?_⟩)
  · by_cases huF : u ∈ F.1
    · simp [μ, huF, Finset.notMem_erase u F.1, Finset.insert_erase huF]
    · simp [μ, huF, Finset.mem_insert_self u F.1, Finset.erase_insert huF]
  · by_cases huF : u ∈ F.1
    · exact Or.inl ((finsetCovers_def _ _).mpr (setCovers_iff_exists_notMem_insert.mpr
        ⟨u, by simp [μ, huF], by simp [μ, huF, Set.insert_sdiff_self_of_mem huF]⟩))
    · exact Or.inr ((finsetCovers_def _ _).mpr (setCovers_iff_exists_notMem_insert.mpr
        ⟨u, by simpa using huF, by simp [μ, huF]⟩))

/-- Element-toggling complete matching cancellation over `hfin.powerset.toFinset` for nonempty
finite `U : Set E`. -/
theorem sum_toFinset_powerset_neg_one_pow_ncard_eq_zero {U : Set E}
    (hfin : U.Finite) (hU : U.Nonempty) :
    ∑ F ∈ hfin.powerset.toFinset, (-1 : ℤ) ^ F.ncard = 0 := by
  classical
  obtain ⟨u, hu⟩ := hU
  let μ : U.powerset → U.powerset := fun F ↦
    if u ∈ F.1 then ⟨F.1 \ {u}, Set.sdiff_subset.trans F.2⟩
    else ⟨insert u F.1, Set.insert_subset hu F.2⟩
  refine sum_toFinset_neg_one_pow_ncard_eq_zero_of_isCompleteMatching hfin.powerset
    (fun F hF ↦ hfin.subset hF) (μ := μ)
    (isCompleteMatching_iff.mpr
      ⟨isInvolution_iff_involutive.mpr fun F ↦ Subtype.ext ?_, fun F ↦ ?_⟩)
  · by_cases huF : u ∈ F.1
    · simp [μ, huF, show u ∉ F.1 \ {u} from fun h ↦ h.2 rfl, Set.insert_sdiff_self_of_mem huF]
    · ext x; by_cases hxu : x = u <;> simp [μ, huF, hxu]
  · by_cases huF : u ∈ F.1
    · exact Or.inl (setCovers_iff_exists_notMem_insert.mpr
        ⟨u, by simp [μ, huF], by simp [μ, huF, Set.insert_sdiff_self_of_mem huF]⟩)
    · exact Or.inr (setCovers_iff_exists_notMem_insert.mpr ⟨u, huF, by simp [μ, huF]⟩)

/-- Alternating `finsum` cancellation over all subsets of a nonempty finite set `U : Set E`. -/
theorem finsum_powerset_neg_one_pow_ncard_eq_zero {U : Set E}
    (hfin : U.Finite) (hU : U.Nonempty) : ∑ᶠ F ∈ {F : Set E | F ⊆ U}, (-1 : ℤ) ^ F.ncard = 0 := by
  change ∑ᶠ F ∈ U.powerset, (-1 : ℤ) ^ F.ncard = 0
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin.powerset]
  exact sum_toFinset_powerset_neg_one_pow_ncard_eq_zero hfin hU

end SetNotions

/-! ### Multigraph infection, pandemic subsets, nuclei, and edge shades -/

section MultigraphShade

variable {V E : Type*}

/-- A walk `p` in `G` is an `F`-path if `p` is a path and every edge of `p` belongs to `F`. -/
def IsEdgePath (G : Graph V E) (F : Set E) {x y : V} (p : G.Walk x y) : Prop :=
  p.IsPath ∧ ∀ e ∈ p.edges, e ∈ F
theorem isEdgePath_def (G : Graph V E) (F : Set E) {x y : V} (p : G.Walk x y) :
    IsEdgePath G F p ↔ p.IsPath ∧ ∀ e ∈ p.edges, e ∈ F := Iff.rfl
theorem isEdgePath_iff {G : Graph V E} {F : Set E} {x y : V} {p : G.Walk x y} :
    IsEdgePath G F p ↔ p.IsPath ∧ ∀ e ∈ p.edges, e ∈ F := Iff.rfl

/-- The trivial edgeless walk at `x` is an `F`-path for every set `F`. -/
theorem isEdgePath_nil (G : Graph V E) (F : Set E) (x : V) :
    IsEdgePath G F (.nil : G.Walk x x) :=
  ⟨Graph.Walk.isPath_iff_nil.mpr Graph.Walk.nil_nil, by simp⟩

/-- Monotonicity of `IsEdgePath` in the allowed edge set `F`. -/
theorem IsEdgePath.mono {G : Graph V E} {A B : Set E} (hAB : A ⊆ B) {x y : V} {p : G.Walk x y}
    (hp : IsEdgePath G A p) : IsEdgePath G B p := ⟨hp.1, fun e he ↦ hAB (hp.2 e he)⟩

/-- Existence of an `F`-path from `x` to `y` is equivalent to existence of a walk in `F`. -/
theorem exists_isEdgePath_iff_exists_walk {G : Graph V E} {F : Set E} {x y : V} :
    (∃ p : G.Walk x y, IsEdgePath G F p) ↔ ∃ p : G.Walk x y, ∀ e ∈ p.edges, e ∈ F := by
  classical
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p, hp.2⟩,
    fun ⟨p, hp⟩ ↦ ⟨p.bypass, p.bypass_isPath, fun e he ↦ hp e (p.edges_bypass_subset_edges he)⟩⟩

/-- Relative to root `v`, `F` infects edge `e` if an `F`-path reaches some endpoint of `e`. -/
def EdgeInfects (G : Graph V E) (v : V) (F : Set E) (e : E) : Prop :=
  ∃ w : V, G.Inc e w ∧ ∃ p : G.Walk v w, IsEdgePath G F p
theorem edgeInfects_def (G : Graph V E) (v : V) (F : Set E) (e : E) :
    EdgeInfects G v F e ↔ ∃ w : V, G.Inc e w ∧ ∃ p : G.Walk v w, IsEdgePath G F p := Iff.rfl
theorem edgeInfects_iff {G : Graph V E} {v : V} {F : Set E} {e : E} :
    EdgeInfects G v F e ↔ ∃ w : V, G.Inc e w ∧ ∃ p : G.Walk v w, IsEdgePath G F p := Iff.rfl

/-- Every infected edge belongs to `E(G)`. -/
theorem EdgeInfects.edge_mem {G : Graph V E} {v : V} {F : Set E} {e : E}
    (h : EdgeInfects G v F e) : e ∈ E(G) := by rcases h with ⟨_, hinc, -⟩; exact hinc.edge_mem

/-- Any edge incident to the root vertex `v` is infected by every subset `F`. -/
theorem edgeInfects_of_inc_root {G : Graph V E} {v : V} {F : Set E} {e : E}
    (h : G.Inc e v) : EdgeInfects G v F e := ⟨v, h, .nil, isEdgePath_nil G F v⟩

/-- Monotonicity of edge infection in `F`. -/
theorem EdgeInfects.mono {G : Graph V E} {v : V} {A B : Set E} (hAB : A ⊆ B) {e : E}
    (h : EdgeInfects G v A e) : EdgeInfects G v B e := by
  rcases h with ⟨w, hinc, p, hp⟩; exact ⟨w, hinc, p, hp.mono hAB⟩

/-- Intersecting `F` with `E(G)` does not change which edges `F` infects. -/
theorem edgeInfects_inter_edgeSet {G : Graph V E} {v : V} {F : Set E} {e : E} :
    EdgeInfects G v (F ∩ E(G)) e ↔ EdgeInfects G v F e :=
  ⟨fun h ↦ h.mono Set.inter_subset_left, fun ⟨w, hinc, p, hp, he⟩ ↦
    ⟨w, hinc, p, hp, fun e' he' ↦ ⟨he e' he', p.edges_subset_edgeSet he'⟩⟩⟩

/-- A subset `F ⊆ E(G)` is pandemic with respect to `(G, v)` if `F` infects every edge of `G`. -/
def IsPandemic (G : Graph V E) (v : V) (F : Set E) : Prop :=
  F ⊆ E(G) ∧ ∀ e ∈ E(G), EdgeInfects G v F e
theorem isPandemic_def (G : Graph V E) (v : V) (F : Set E) :
    IsPandemic G v F ↔ F ⊆ E(G) ∧ ∀ e ∈ E(G), EdgeInfects G v F e := Iff.rfl
theorem isPandemic_iff {G : Graph V E} {v : V} {F : Set E} :
    IsPandemic G v F ↔ F ⊆ E(G) ∧ ∀ e ∈ E(G), EdgeInfects G v F e := Iff.rfl

/-- A subgraph `N ≤ G` is a nucleus if `N` is connected and meets every edge of `G`. -/
def IsNucleus (G : Graph V E) (N : Graph V E) : Prop :=
  N ≤ G ∧ N.Connected ∧ ∀ e ∈ E(G), ∃ w ∈ V(N), G.Inc e w
theorem isNucleus_def (G : Graph V E) (N : Graph V E) :
    IsNucleus G N ↔ N ≤ G ∧ N.Connected ∧ ∀ e ∈ E(G), ∃ w ∈ V(N), G.Inc e w := Iff.rfl
theorem isNucleus_iff {G : Graph V E} {N : Graph V E} :
    IsNucleus G N ↔ N ≤ G ∧ N.Connected ∧ ∀ e ∈ E(G), ∃ w ∈ V(N), G.Inc e w := Iff.rfl

/-- The edge shade `edgeShade G v F` of `F` is the set of all edges of `G` infected by `F`. -/
def edgeShade (G : Graph V E) (v : V) (F : Set E) : Set E := {e ∈ E(G) | EdgeInfects G v F e}
theorem edgeShade_def (G : Graph V E) (v : V) (F : Set E) :
    edgeShade G v F = {e ∈ E(G) | EdgeInfects G v F e} := by rfl
@[simp, grind =] theorem mem_edgeShade_iff {G : Graph V E} {v : V} {F : Set E} {e : E} :
    e ∈ edgeShade G v F ↔ EdgeInfects G v F e := ⟨fun h ↦ h.2, fun h ↦ ⟨h.edge_mem, h⟩⟩

/-- Every element of `edgeShade G v F` belongs to `E(G)`. -/
theorem edgeShade_subset_edgeSet (G : Graph V E) (v : V) (F : Set E) : edgeShade G v F ⊆ E(G) :=
  fun _ h ↦ h.1

/-- Pandemicity of `F` is equivalent to `F ⊆ E(G)` and `E(G) ⊆ edgeShade G v F`. -/
theorem isPandemic_iff_edgeSet_subset_edgeShade {G : Graph V E} {v : V} {F : Set E} :
    IsPandemic G v F ↔ F ⊆ E(G) ∧ E(G) ⊆ edgeShade G v F := by
  simp [isPandemic_iff, Set.subset_def]

/-- Subtype-carrier edge shade operator on `Set E(G)`. -/
def edgeShadeSub (G : Graph V E) (v : V) (F : Set E(G)) : Set E(G) :=
  {e : E(G) | EdgeInfects G v (Subtype.val '' F) e.1}
theorem edgeShadeSub_def (G : Graph V E) (v : V) (F : Set E(G)) :
    edgeShadeSub G v F = {e : E(G) | EdgeInfects G v (Subtype.val '' F) e.1} := by rfl
@[simp, grind =] theorem mem_edgeShadeSub_iff {G : Graph V E} {v : V} {F : Set E(G)} {e : E(G)} :
    e ∈ edgeShadeSub G v F ↔ EdgeInfects G v (Subtype.val '' F) e.1 := Iff.rfl

/-- Pushing `edgeShadeSub G v F` forward along `Subtype.val` recovers `edgeShade G v`. -/
theorem image_val_edgeShadeSub (G : Graph V E) (v : V) (F : Set E(G)) :
    Subtype.val '' edgeShadeSub G v F = edgeShade G v (Subtype.val '' F) := by
  ext e; exact ⟨fun ⟨⟨e, _⟩, h, hEq⟩ ↦ hEq ▸ mem_edgeShade_iff.mpr h,
    fun h ↦ ⟨⟨e, edgeShade_subset_edgeSet G v _ h⟩, mem_edgeShade_iff.mp h, rfl⟩⟩

/-- Monotonicity of `edgeShade` with respect to set inclusion. -/
theorem edgeShade_mono {G : Graph V E} {v : V} {A B : Set E} (hAB : A ⊆ B) :
    edgeShade G v A ⊆ edgeShade G v B :=
  fun _ he ↦ mem_edgeShade_iff.mpr ((mem_edgeShade_iff.mp he).mono hAB)

/-- Monotonicity of `edgeShadeSub` with respect to set inclusion. -/
theorem edgeShadeSub_mono {G : Graph V E} {v : V} {A B : Set E(G)} (hAB : A ⊆ B) :
    edgeShadeSub G v A ⊆ edgeShadeSub G v B :=
  fun _ he ↦ mem_edgeShadeSub_iff.mpr ((mem_edgeShadeSub_iff.mp he).mono (Set.image_mono hAB))

private lemma walk_edges_mem_of_notMem_edgeShade {G : Graph V E} {v : V} {F : Set E} {u : E}
    (hu : u ∉ edgeShade G v F) : ∀ n : ℕ, ∀ {w : V} (p : G.Walk v w), p.length = n →
      (∀ e ∈ p.edges, e ∈ F ∪ {u}) → ∀ e ∈ p.edges, e ∈ F := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w p hlen hp e he
    rcases hp e he with heF | rfl
    · exact heF
    · exfalso
      rcases Graph.Walk.mem_edges_iff_exists_append.mp he with ⟨x, y, hlink, q, r, rfl⟩
      have hqlen : q.length < n := by
        rw [← hlen, Graph.Walk.length_append, Graph.Walk.length_cons]; omega
      have hqF : ∀ e' ∈ q.edges, e' ∈ F := ih q.length hqlen q rfl fun e' he' ↦
        hp e' (by rw [Graph.Walk.edges_append]; exact List.mem_append_left _ he')
      obtain ⟨q', hq'⟩ := exists_isEdgePath_iff_exists_walk.mpr ⟨q, hqF⟩
      exact hu (mem_edgeShade_iff.mpr ⟨x, hlink.inc_left, q', hq'⟩)

/-- Adding an uninfected element `u ∉ edgeShade G v F` leaves `edgeShade G v` unchanged. -/
theorem edgeShade_union_singleton_of_notMem {G : Graph V E} {v : V} {F : Set E} {u : E}
    (hu : u ∉ edgeShade G v F) : edgeShade G v (F ∪ {u}) = edgeShade G v F := by
  refine Set.Subset.antisymm (fun e he ↦ ?_) (edgeShade_mono Set.subset_union_left)
  rcases mem_edgeShade_iff.mp he with ⟨w, hinc, p, hp, hedges⟩
  exact mem_edgeShade_iff.mpr
    ⟨w, hinc, p, hp, walk_edges_mem_of_notMem_edgeShade hu p.length p rfl hedges⟩

/-- Removing an uninfected element `u ∉ edgeShade G v F` leaves `edgeShade G v` unchanged. -/
theorem edgeShade_sdiff_singleton_of_notMem {G : Graph V E} {v : V} {F : Set E} {u : E}
    (hu : u ∉ edgeShade G v F) : edgeShade G v (F \ {u}) = edgeShade G v F := by
  have hu' : u ∉ edgeShade G v (F \ {u}) := fun h ↦ hu (edgeShade_mono Set.sdiff_subset h)
  rw [← edgeShade_union_singleton_of_notMem hu', Set.sdiff_union_self,
    edgeShade_union_singleton_of_notMem hu]

/-- Adding an uninfected edge `u ∉ edgeShadeSub G v F` leaves `edgeShadeSub G v` unchanged. -/
theorem edgeShadeSub_union_singleton_of_notMem {G : Graph V E} {v : V} {F : Set E(G)} {u : E(G)}
    (hu : u ∉ edgeShadeSub G v F) : edgeShadeSub G v (F ∪ {u}) = edgeShadeSub G v F := by
  have hu' : u.1 ∉ edgeShade G v (Subtype.val '' F) := by simpa using hu
  ext e
  simp only [mem_edgeShadeSub_iff, Set.image_union, Set.image_singleton, ← mem_edgeShade_iff]
  rw [edgeShade_union_singleton_of_notMem hu']

/-- Removing an uninfected edge `u ∉ edgeShadeSub G v F` leaves `edgeShadeSub G v` unchanged. -/
theorem edgeShadeSub_sdiff_singleton_of_notMem {G : Graph V E} {v : V} {F : Set E(G)} {u : E(G)}
    (hu : u ∉ edgeShadeSub G v F) : edgeShadeSub G v (F \ {u}) = edgeShadeSub G v F := by
  have hu' : u.1 ∉ edgeShade G v (Subtype.val '' F) := by simpa using hu
  ext e; simp only [mem_edgeShadeSub_iff, Set.image_sdiff Subtype.val_injective,
    Set.image_singleton, ← mem_edgeShade_iff]
  rw [edgeShade_sdiff_singleton_of_notMem hu']

end MultigraphShade

/-! ### Abstract shade maps, monotonicity duality, and finite toggle invariance -/

section AbstractShade

variable {E : Type*}

/-- A map `Shade : Set E → Set E` is an abstract shade map on `E` if toggling any `u ∉ Shade F`
into or out of `F` leaves `Shade F` unchanged. -/
def IsShadeMap (Shade : Set E → Set E) : Prop :=
  (∀ F : Set E, ∀ u ∉ Shade F, Shade (F ∪ {u}) = Shade F) ∧
    (∀ F : Set E, ∀ u ∉ Shade F, Shade (F \ {u}) = Shade F)
theorem isShadeMap_def (Shade : Set E → Set E) :
    IsShadeMap Shade ↔ (∀ F : Set E, ∀ u ∉ Shade F, Shade (F ∪ {u}) = Shade F) ∧
      (∀ F : Set E, ∀ u ∉ Shade F, Shade (F \ {u}) = Shade F) := Iff.rfl
theorem isShadeMap_iff {Shade : Set E → Set E} :
    IsShadeMap Shade ↔ (∀ F : Set E, ∀ u ∉ Shade F, Shade (F ∪ {u}) = Shade F) ∧
      (∀ F : Set E, ∀ u ∉ Shade F, Shade (F \ {u}) = Shade F) := Iff.rfl

/-- First shade-map axiom: adjoining `u ∉ Shade F` preserves `Shade F`. -/
theorem IsShadeMap.union_singleton {Shade : Set E → Set E} (hS : IsShadeMap Shade)
    {F : Set E} {u : E} (hu : u ∉ Shade F) : Shade (F ∪ {u}) = Shade F := hS.1 F u hu

/-- `insert` form of the first shade-map axiom. -/
theorem IsShadeMap.insert {Shade : Set E → Set E} (hS : IsShadeMap Shade)
    {F : Set E} {u : E} (hu : u ∉ Shade F) : Shade (insert u F) = Shade F := by
  rw [← Set.union_singleton]; exact hS.union_singleton hu

/-- Second shade-map axiom: deleting `u ∉ Shade F` preserves `Shade F`. -/
theorem IsShadeMap.sdiff_singleton {Shade : Set E → Set E} (hS : IsShadeMap Shade)
    {F : Set E} {u : E} (hu : u ∉ Shade F) : Shade (F \ {u}) = Shade F := hS.2 F u hu

/-- Inclusion-preserving property (`A ⊆ B → Shade A ⊆ Shade B`) for `Shade : Set E → Set E`. -/
def IsInclusionPreserving (Shade : Set E → Set E) : Prop :=
  ∀ ⦃A B : Set E⦄, A ⊆ B → Shade A ⊆ Shade B
theorem isInclusionPreserving_def (Shade : Set E → Set E) :
    IsInclusionPreserving Shade ↔ ∀ ⦃A B : Set E⦄, A ⊆ B → Shade A ⊆ Shade B := Iff.rfl
@[simp, grind =] theorem isInclusionPreserving_iff_monotone {Shade : Set E → Set E} :
    IsInclusionPreserving Shade ↔ Monotone Shade := Iff.rfl

/-- Inclusion-reversing property (`A ⊆ B → Shade B ⊆ Shade A`) for `Shade : Set E → Set E`. -/
def IsInclusionReversing (Shade : Set E → Set E) : Prop :=
  ∀ ⦃A B : Set E⦄, A ⊆ B → Shade B ⊆ Shade A
theorem isInclusionReversing_def (Shade : Set E → Set E) :
    IsInclusionReversing Shade ↔ ∀ ⦃A B : Set E⦄, A ⊆ B → Shade B ⊆ Shade A := Iff.rfl
@[simp, grind =] theorem isInclusionReversing_iff_antitone {Shade : Set E → Set E} :
    IsInclusionReversing Shade ↔ Antitone Shade := Iff.rfl

/-- Dual operator `dualShade Shade` sending each subset `F : Set E` to `Shade (Set.univ \ F)`. -/
def dualShade (Shade : Set E → Set E) (F : Set E) : Set E := Shade (Set.univ \ F)
theorem dualShade_def (Shade : Set E → Set E) :
    dualShade Shade = fun F ↦ Shade (Set.univ \ F) := by rfl
@[simp, grind =] theorem dualShade_apply (Shade : Set E → Set E) (F : Set E) :
    dualShade Shade F = Shade Fᶜ := by rw [dualShade_def, Set.compl_eq_univ_sdiff]
@[simp] theorem dualShade_dualShade (Shade : Set E → Set E) :
    dualShade (dualShade Shade) = Shade := by ext F x; simp

/-- `Shade` is inclusion-preserving if and only if `dualShade Shade` is inclusion-reversing. -/
theorem isInclusionPreserving_iff_isInclusionReversing_dualShade {Shade : Set E → Set E} :
    IsInclusionPreserving Shade ↔ IsInclusionReversing (dualShade Shade) :=
  ⟨fun h _ _ hAB ↦ by simpa using h (Set.compl_subset_compl.mpr hAB),
    fun h A B hAB ↦ by simpa using h (A := Bᶜ) (B := Aᶜ) (Set.compl_subset_compl.mpr hAB)⟩

private lemma IsShadeMap.dual {Shade : Set E → Set E} (hS : IsShadeMap Shade) :
    IsShadeMap (dualShade Shade) := by
  refine ⟨fun F u hu ↦ ?_, fun F u hu ↦ ?_⟩
  · have hu' : u ∉ Shade Fᶜ := by simpa using hu
    have hset : (F ∪ {u})ᶜ = Fᶜ \ {u} := by ext x; simp [and_comm]
    rw [dualShade_apply, hset, hS.sdiff_singleton hu', ← dualShade_apply Shade F]
  · have hu' : u ∉ Shade Fᶜ := by simpa using hu
    have hset : (F \ {u})ᶜ = Fᶜ ∪ {u} := by ext x; by_cases hxu : x = u <;> simp [hxu]
    rw [dualShade_apply, hset, hS.union_singleton hu', ← dualShade_apply Shade F]

/-- `Shade` is a shade map if and only if `dualShade Shade` is a shade map. -/
theorem isShadeMap_iff_isShadeMap_dualShade {Shade : Set E → Set E} :
    IsShadeMap Shade ↔ IsShadeMap (dualShade Shade) :=
  ⟨fun h ↦ h.dual, fun h ↦ dualShade_dualShade Shade ▸ h.dual⟩

/-- Canonical involution equivalence between inclusion-preserving shade maps and
inclusion-reversing shade maps on `E` given by `dualShade`. -/
def dualInclusionShadeEquiv (E : Type*) :
    {S : Set E → Set E // IsShadeMap S ∧ IsInclusionPreserving S} ≃
      {S : Set E → Set E // IsShadeMap S ∧ IsInclusionReversing S} where
  toFun S := ⟨dualShade S.1, isShadeMap_iff_isShadeMap_dualShade.mp S.2.1,
    isInclusionPreserving_iff_isInclusionReversing_dualShade.mp S.2.2⟩
  invFun S := ⟨dualShade S.1, isShadeMap_iff_isShadeMap_dualShade.mp S.2.1,
    fun _ _ hAB ↦ by simpa using S.2.2 (Set.compl_subset_compl.mpr hAB)⟩
  left_inv S := Subtype.ext (dualShade_dualShade S.1)
  right_inv S := Subtype.ext (dualShade_dualShade S.1)

theorem dualInclusionShadeEquiv_def (E : Type*)
    (S : {S : Set E → Set E // IsShadeMap S ∧ IsInclusionPreserving S}) :
    (dualInclusionShadeEquiv E S).1 = dualShade S.1 := by rfl
@[simp, grind =] theorem coe_dualInclusionShadeEquiv_apply
    (S : {S : Set E → Set E // IsShadeMap S ∧ IsInclusionPreserving S}) :
    (dualInclusionShadeEquiv E S : Set E → Set E) = dualShade S.1 := by rfl
@[simp, grind =] theorem coe_dualInclusionShadeEquiv_symm_apply
    (S : {S : Set E → Set E // IsShadeMap S ∧ IsInclusionReversing S}) :
    ((dualInclusionShadeEquiv E).symm S : Set E → Set E) = dualShade S.1 := by rfl

/-- Taking the union of `A` with any finite subset `B` disjoint from `Shade A` leaves `Shade A`
unchanged. -/
theorem IsShadeMap.union_eq_of_finite_disjoint {Shade : Set E → Set E} (hS : IsShadeMap Shade)
    {A B : Set E} (hB : B.Finite) (hdisj : B ∩ Shade A = ∅) : Shade (A ∪ B) = Shade A := by
  induction B, hB using Set.Finite.induction_on with
  | empty => simp
  | @insert b s _ _ ih =>
    have hAs : Shade (A ∪ s) = Shade A := ih
      (Set.eq_empty_of_subset (Set.inter_subset_inter_left _ (Set.subset_insert b s)) hdisj)
    have hb : b ∉ Shade (A ∪ s) := hAs ▸ fun hbA ↦
      Set.eq_empty_iff_forall_notMem.mp hdisj b ⟨Set.mem_insert b s, hbA⟩
    have hunion : A ∪ Insert.insert b s = (A ∪ s) ∪ {b} := by ext x; simp
    rw [hunion, hS.union_singleton hb, hAs]

/-- Deleting any finite subset `B` disjoint from `Shade A` from `A` leaves `Shade A` unchanged. -/
theorem IsShadeMap.sdiff_eq_of_finite_disjoint {Shade : Set E → Set E} (hS : IsShadeMap Shade)
    {A B : Set E} (hB : B.Finite) (hdisj : B ∩ Shade A = ∅) : Shade (A \ B) = Shade A := by
  induction B, hB using Set.Finite.induction_on with
  | empty => simp
  | @insert b s _ _ ih =>
    have hAs : Shade (A \ s) = Shade A := ih
      (Set.eq_empty_of_subset (Set.inter_subset_inter_left _ (Set.subset_insert b s)) hdisj)
    have hb : b ∉ Shade (A \ s) := hAs ▸ fun hbA ↦
      Set.eq_empty_iff_forall_notMem.mp hdisj b ⟨Set.mem_insert b s, hbA⟩
    have hdiff : A \ Insert.insert b s = (A \ s) \ {b} := by ext x; simp [and_comm, and_left_comm]
    rw [hdiff, hS.sdiff_singleton hb, hAs]

end AbstractShade

/-- Multigraph `edgeShade G v` is a shade map on `E`. -/
theorem isShadeMap_edgeShade {V E : Type*} (G : Graph V E) (v : V) : IsShadeMap (edgeShade G v) :=
  ⟨fun _ _ hu ↦ edgeShade_union_singleton_of_notMem hu,
    fun _ _ hu ↦ edgeShade_sdiff_singleton_of_notMem hu⟩

/-- Subtype-carrier multigraph `edgeShadeSub G v` is a shade map on `E(G)`. -/
theorem isShadeMap_edgeShadeSub {V E : Type*} (G : Graph V E) (v : V) :
    IsShadeMap (edgeShadeSub G v) :=
  ⟨fun _ _ hu ↦ edgeShadeSub_union_singleton_of_notMem hu,
    fun _ _ hu ↦ edgeShadeSub_sdiff_singleton_of_notMem hu⟩

/-- Multigraph `edgeShade G v` is inclusion-preserving. -/
theorem isInclusionPreserving_edgeShade {V E : Type*} (G : Graph V E) (v : V) :
    IsInclusionPreserving (edgeShade G v) := fun _ _ hAB ↦ edgeShade_mono hAB

/-- Subtype-carrier multigraph `edgeShadeSub G v` is inclusion-preserving. -/
theorem isInclusionPreserving_edgeShadeSub {V E : Type*} (G : Graph V E) (v : V) :
    IsInclusionPreserving (edgeShadeSub G v) := fun _ _ hAB ↦ edgeShadeSub_mono hAB

end Papers.arxiv_2009_11527
