module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Skutin, "Maximal Lie subalgebras
   of locally nilpotent derivations", arXiv:2002.02745v1, https://arxiv.org/abs/2002.02745, DOI:
   https://doi.org/10.1070/SM9360. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_02745.KernelTranscendence
public import Papers.arxiv_2002_02745.LocallyNilpotentSet

import Papers.arxiv_2002_02745.AbelianBound
import Papers.arxiv_2002_02745.PolynomialRealization

/-!
# Finite-Subset Characterization and Chain Unions of Locally Nilpotent Derivation Sets

Characterization of locally nilpotent sets of derivations via their finite subsets and closure of
locally nilpotent derivation sets under directed unions, chains, and ascending sequences on
characteristic-zero integral domains of finite transcendence degree, following Section 4 of
A. Skutin, *Maximal Lie subalgebras of locally nilpotent derivations* (`arXiv:2002.02745v1`):

1. **Base-field scalar reduction to `⊥ : Subalgebra R B`**: invariance of
   `Derivation.IsLocallyNilpotentSet` and `LieSubalgebra.IsLND` under
   `Derivation.botScalarsEquiv` and `LieSubalgebra.mapBotScalars`, aligning the base-field
   universe with that of the ambient algebra $B$.
2. **Finite-subset criterion for locally nilpotent sets of derivations**: over a
   characteristic-zero field $K$, a set $S \subseteq \mathrm{Der}_K(B)$ of derivations on an
   integral domain $B$ with $\mathrm{tr.deg}_K(B) < \infty$ is locally nilpotent if and only if
   every finite subset $S' \subseteq S$ is locally nilpotent. The sufficiency proof proceeds by
   strong induction on $\mathrm{tr.deg}_K(B)$, passing to the generated Lie subalgebra
   $\mathcal{A} = \langle S \rangle_{\mathrm{Lie}}$, localizing at
   $\ker \mathcal{A} \setminus \{0\}$ to reduce to $\ker \mathcal{A} = K$, selecting a finitely
   generated LND Lie subalgebra $\mathcal{B} \subseteq \mathcal{A}$ cutting out both
   $\ker \mathcal{A} = K$ and $\ker \mathcal{A}^{(1)}$, triangularizing $\mathcal{B}$ to find a
   nonconstant polynomial variable $x_1 \in \ker \mathcal{A}^{(1)}$, localizing
   $\ker(\mathcal{A} \to \mathcal{A}|_{\ker \mathcal{A}^{(1)}})$ at $K[x_1] \setminus \{0\}$,
   bounding the abelian image $\mathcal{A}|_{\ker \mathcal{A}^{(1)}}$ in finite dimension, and
   extending by finitely many coset representatives.
3. **Closure under ascending sequences, chains, and directed unions**: any union of an ascending
   sequence, chain, or directed family of locally nilpotent sets of derivations of $B$ is locally
   nilpotent.

## Main declarations

- **Base-field scalar invariance**:
  `Derivation.isLocallyNilpotentSet_image_botScalarsEquiv_iff`,
  `LieSubalgebra.isLND_mapBotScalars_iff`.
- **Finite-subset characterization**:
  `Derivation.isLocallyNilpotentSet_of_forall_finite`,
  `Derivation.isLocallyNilpotentSet_iff_forall_finite`,
  `Derivation.isLocallyNilpotentSet_iff_forall_finset`.
- **Closure under directed unions, chains, and ascending sequences**:
  `Derivation.isLocallyNilpotentSet_sUnion_of_directedOn`,
  `Derivation.isLocallyNilpotentSet_sUnion_of_isChain`,
  `Derivation.isLocallyNilpotentSet_iUnion_of_directed`,
  `Derivation.isLocallyNilpotentSet_iUnion_of_monotone`.

## Source correspondence

- `main.tex`, lines 264–275 (characterization of locally nilpotent
  sets of derivations $S \subseteq \mathrm{Der}_{\mathbb{K}}(B)$ via local nilpotency of every
  finite subset $S' \subseteq S$):
  `Derivation.isLocallyNilpotentSet_of_forall_finite`,
  `Derivation.isLocallyNilpotentSet_iff_forall_finite`,
  `Derivation.isLocallyNilpotentSet_iff_forall_finset`.
- `main.tex`, lines 276–278 (local nilpotency of the union
  $\bigcup_{i \ge 1} S_i$ of an ascending chain $S_1 \subseteq S_2 \subseteq \dots$ of locally
  nilpotent derivation sets, together with general chain and directed-union forms used for Zorn's
  lemma):
  `Derivation.isLocallyNilpotentSet_iUnion_of_monotone`,
  `Derivation.isLocallyNilpotentSet_sUnion_of_isChain`,
  `Derivation.isLocallyNilpotentSet_sUnion_of_directedOn`,
  `Derivation.isLocallyNilpotentSet_iUnion_of_directed`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2002_02745

open scoped _root_.Papers.arxiv_2002_02745.Subalgebra _root_.Papers.arxiv_2002_02745.Derivation

universe u v

/-! ### 1. Base-field scalar reduction for locally nilpotent sets -/

namespace Derivation

open _root_.Derivation

section BotScalarsSet

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

private theorem seqProd_botScalarsEquiv (D : ℕ → Derivation R B B) (k : ℕ) (b : B) :
    Module.End.seqProd (fun i ↦ (botScalarsEquiv R B (D i)).toLinearMap) k b =
      Module.End.seqProd (fun i ↦ (D i).toLinearMap) k b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Module.End.seqProd_apply_succ, Module.End.seqProd_apply_succ, ih, coeFn_coe, coeFn_coe,
      botScalarsEquiv_apply]

/-- Transporting a set `S` of `R`-derivations of `B` across `Derivation.botScalarsEquiv R B`
preserves and reflects `Derivation.IsLocallyNilpotentSet`. -/
@[simp]
theorem isLocallyNilpotentSet_image_botScalarsEquiv_iff (S : Set (Derivation R B B)) :
    IsLocallyNilpotentSet (botScalarsEquiv R B '' S) ↔ IsLocallyNilpotentSet S := by
  rw [isLocallyNilpotentSet_iff_seq, isLocallyNilpotentSet_iff_seq]
  refine ⟨fun h D hD b ↦ ?_, fun h E hE b ↦ ?_⟩
  · obtain ⟨k, hk, hkb⟩ := h (fun i ↦ botScalarsEquiv R B (D i))
      (fun i ↦ ⟨D i, hD i, rfl⟩) b
    rw [seqProd_botScalarsEquiv] at hkb
    exact ⟨k, hk, hkb⟩
  · let D : ℕ → Derivation R B B := fun i ↦ (hE i).choose
    have hDS : ∀ i : ℕ, D i ∈ S := fun i ↦ (hE i).choose_spec.1
    have hDE : ∀ i : ℕ, botScalarsEquiv R B (D i) = E i := fun i ↦ (hE i).choose_spec.2
    obtain ⟨k, hk, hkb⟩ := h D hDS b
    refine ⟨k, hk, ?_⟩
    have hfun : (fun i ↦ (E i).toLinearMap) =
        fun i ↦ (botScalarsEquiv R B (D i)).toLinearMap :=
      funext fun i ↦ congrArg Derivation.toLinearMap (hDE i).symm
    rwa [hfun, seqProd_botScalarsEquiv]

end BotScalarsSet

end Derivation

namespace LieSubalgebra

open _root_.LieSubalgebra

/-- Transporting a Lie subalgebra `L` of `Derivation R B B` to `↥(⊥ : Subalgebra R B)` via
`LieSubalgebra.mapBotScalars` preserves and reflects `LieSubalgebra.IsLND`. -/
@[simp]
theorem isLND_mapBotScalars_iff {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (L : LieSubalgebra R (Derivation R B B)) :
    IsLND (mapBotScalars L) ↔ IsLND L := by
  rw [isLND_iff, isLND_iff]
  refine ⟨fun h D hD ↦ ?_, fun h E hE ↦ ?_⟩
  · have hmem : Derivation.botScalarsEquiv R B D ∈ mapBotScalars L := by
      rw [mem_mapBotScalars_iff, LieEquiv.symm_apply_apply]
      exact hD
    exact (Derivation.isLocallyNilpotent_botScalarsEquiv_iff D).mp (h _ hmem)
  · have hmem : (Derivation.botScalarsEquiv R B).symm E ∈ L :=
      (mem_mapBotScalars_iff L E).mp hE
    have hln := h _ hmem
    rw [← Derivation.isLocallyNilpotent_botScalarsEquiv_iff, LieEquiv.apply_symm_apply] at hln
    exact hln

end LieSubalgebra

/-! ### 2. Finite-subset lifting for Lie spans, localizations, and commutator subalgebras -/

namespace Derivation

open _root_.Derivation

section FiniteLieSpanHelpers

private theorem lieSpan_mono_subset {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {S₁ S₂ : Set L} (h : S₁ ⊆ S₂) :
    LieSubalgebra.lieSpan R L S₁ ≤ LieSubalgebra.lieSpan R L S₂ :=
  LieSubalgebra.lieSpan_le.mpr (Set.Subset.trans h LieSubalgebra.subset_lieSpan)

private theorem exists_finite_subset_mem_lieSpan {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {S : Set L} {x : L} (hx : x ∈ LieSubalgebra.lieSpan R L S) :
    ∃ S₀ ⊆ S, S₀.Finite ∧ x ∈ LieSubalgebra.lieSpan R L S₀ := by
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem w hw =>
    exact ⟨{w}, Set.singleton_subset_iff.mpr hw, Set.finite_singleton w,
      LieSubalgebra.subset_lieSpan (Set.mem_singleton w)⟩
  | zero =>
    exact ⟨∅, Set.empty_subset S, Set.finite_empty, (LieSubalgebra.lieSpan R L ∅).zero_mem⟩
  | add u v _ _ ihu ihv =>
    obtain ⟨S₁, hS₁, hfin₁, hu₁⟩ := ihu
    obtain ⟨S₂, hS₂, hfin₂, hv₂⟩ := ihv
    exact ⟨S₁ ∪ S₂, Set.union_subset hS₁ hS₂, hfin₁.union hfin₂,
      (LieSubalgebra.lieSpan R L (S₁ ∪ S₂)).add_mem
        (lieSpan_mono_subset Set.subset_union_left hu₁)
        (lieSpan_mono_subset Set.subset_union_right hv₂)⟩
  | smul r u _ ihu =>
    obtain ⟨S₁, hS₁, hfin₁, hu₁⟩ := ihu
    exact ⟨S₁, hS₁, hfin₁, (LieSubalgebra.lieSpan R L S₁).smul_mem r hu₁⟩
  | lie u v _ _ ihu ihv =>
    obtain ⟨S₁, hS₁, hfin₁, hu₁⟩ := ihu
    obtain ⟨S₂, hS₂, hfin₂, hv₂⟩ := ihv
    exact ⟨S₁ ∪ S₂, Set.union_subset hS₁ hS₂, hfin₁.union hfin₂,
      (LieSubalgebra.lieSpan R L (S₁ ∪ S₂)).lie_mem
        (lieSpan_mono_subset Set.subset_union_left hu₁)
        (lieSpan_mono_subset Set.subset_union_right hv₂)⟩

private theorem exists_finite_subset_subset_lieSpan {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {S F : Set L} (hF : F.Finite)
    (hFS : F ⊆ (LieSubalgebra.lieSpan R L S : Set L)) :
    ∃ S₀ ⊆ S, S₀.Finite ∧ F ⊆ (LieSubalgebra.lieSpan R L S₀ : Set L) := by
  induction F, hF using Set.Finite.induction_on with
  | empty =>
    exact ⟨∅, Set.empty_subset S, Set.finite_empty, Set.empty_subset _⟩
  | @insert a G _ _ ih =>
    obtain ⟨S₁, hS₁, hfin₁, ha₁⟩ :=
      exists_finite_subset_mem_lieSpan (hFS (Set.mem_insert a G))
    obtain ⟨S₂, hS₂, hfin₂, hG₂⟩ :=
      ih (Set.Subset.trans (Set.subset_insert a G) hFS)
    refine ⟨S₁ ∪ S₂, Set.union_subset hS₁ hS₂, hfin₁.union hfin₂, ?_⟩
    refine Set.insert_subset (lieSpan_mono_subset Set.subset_union_left ha₁) ?_
    exact fun x hx ↦ lieSpan_mono_subset Set.subset_union_right (hG₂ hx)

private theorem forall_finite_isLocallyNilpotentSet_lieSpan
    {K B : Type*} [Field K] [CharZero K] [CommRing B] [IsDomain B] [Algebra K B]
    (hB : Algebra.trdeg K B < Cardinal.aleph0) {S : Set (Derivation K B B)}
    (hfin : ∀ S' ⊆ S, S'.Finite → IsLocallyNilpotentSet S')
    {F : Set (Derivation K B B)}
    (hFA : F ⊆ (LieSubalgebra.lieSpan K (Derivation K B B) S : Set (Derivation K B B)))
    (hF : F.Finite) :
    IsLocallyNilpotentSet F := by
  obtain ⟨S₀, hS₀S, hS₀_fin, hF_sub⟩ := exists_finite_subset_subset_lieSpan hF hFA
  exact (isLocallyNilpotentSet_lieSpan hB (hfin S₀ hS₀S hS₀_fin)).mono hF_sub

end FiniteLieSpanHelpers

section FiniteLocalizeHelpers

private theorem exists_finite_subset_localizeSubalgebra
    {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    {S : Set (Derivation R B B)} (A₀ : Subalgebra R B)
    (hA₀ : ∀ D ∈ S, A₀ ≤ D.kerSubalgebra)
    {F' : Set (Derivation (FractionRing A₀) (Subalgebra.LocDomain A₀) (Subalgebra.LocDomain A₀))}
    (hF' : F'.Finite)
    (hF'S : F' ⊆
      {localizeSubalgebra D A₀ (hA₀ D hD) | (D : Derivation R B B) (hD : D ∈ S)}) :
    ∃ (F₀ : Set (Derivation R B B)) (hF₀S : F₀ ⊆ S), F₀.Finite ∧
      F' ⊆ {localizeSubalgebra D A₀ (hA₀ D (hF₀S hD)) |
        (D : Derivation R B B) (hD : D ∈ F₀)} := by
  suffices h : ∃ F₀ : Set (Derivation R B B), F₀ ⊆ S ∧ F₀.Finite ∧
      ∀ E ∈ F', ∃ (D : Derivation R B B) (hDS : D ∈ S),
        D ∈ F₀ ∧ localizeSubalgebra D A₀ (hA₀ D hDS) = E by
    obtain ⟨F₀, hF₀S, hF₀_fin, hlift⟩ := h
    refine ⟨F₀, hF₀S, hF₀_fin, fun E hE ↦ ?_⟩
    obtain ⟨D, _, hDF₀, rfl⟩ := hlift E hE
    exact ⟨D, hDF₀, rfl⟩
  induction F', hF' using Set.Finite.induction_on with
  | empty =>
    exact ⟨∅, Set.empty_subset S, Set.finite_empty, fun _ h ↦ False.elim h⟩
  | @insert E₀ G _ _ ih =>
    obtain ⟨D₀, hD₀S, rfl⟩ := hF'S (Set.mem_insert E₀ G)
    obtain ⟨F₀, hF₀S, hF₀_fin, hG_lift⟩ :=
      ih (Set.Subset.trans (Set.subset_insert _ G) hF'S)
    refine ⟨insert D₀ F₀, Set.insert_subset hD₀S hF₀S, hF₀_fin.insert D₀, fun E hE ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hE with rfl | hEG
    · exact ⟨D₀, hD₀S, Set.mem_insert D₀ F₀, rfl⟩
    · obtain ⟨D, hDS, hDF₀, hDE⟩ := hG_lift E hEG
      exact ⟨D, hDS, Set.mem_insert_of_mem D₀ hDF₀, hDE⟩

private theorem forall_finite_isLocallyNilpotentSet_localizeSubalgebra
    {R B : Type*} [CommRing R] [CommRing B] [IsDomain B] [Algebra R B]
    {S : Set (Derivation R B B)}
    (hfin : ∀ F ⊆ S, F.Finite → IsLocallyNilpotentSet F)
    (A₀ : Subalgebra R B) (hA₀ : ∀ D ∈ S, A₀ ≤ D.kerSubalgebra)
    {F' : Set (Derivation (FractionRing A₀) (Subalgebra.LocDomain A₀) (Subalgebra.LocDomain A₀))}
    (hF'S : F' ⊆
      {localizeSubalgebra D A₀ (hA₀ D hD) | (D : Derivation R B B) (hD : D ∈ S)})
    (hF' : F'.Finite) :
    IsLocallyNilpotentSet F' := by
  obtain ⟨F₀, hF₀S, hF₀_fin, hF'_sub⟩ := exists_finite_subset_localizeSubalgebra A₀ hA₀ hF' hF'S
  have hF₀_ln : IsLocallyNilpotentSet F₀ := hfin F₀ hF₀S hF₀_fin
  have hloc_ln : IsLocallyNilpotentSet
      {localizeSubalgebra D A₀ (hA₀ D (hF₀S hD)) | (D : Derivation R B B) (hD : D ∈ F₀)} :=
    (isLocallyNilpotentSet_localizeSubalgebra_iff F₀ A₀ fun D hD ↦ hA₀ D (hF₀S hD)).mpr hF₀_ln
  exact hloc_ln.mono hF'_sub

end FiniteLocalizeHelpers

section DerivedOneHelpers

private def ambientDerivedOne {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (𝒜 : LieSubalgebra R L) : LieSubalgebra R L :=
  ((LieAlgebra.derivedSeries R 𝒜 1).toLieSubalgebra).map 𝒜.incl

private theorem ambientDerivedOne_le {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (𝒜 : LieSubalgebra R L) :
    ambientDerivedOne 𝒜 ≤ 𝒜 := by
  rintro _ ⟨x, _, rfl⟩
  exact x.2

private theorem lie_mem_ambientDerivedOne {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {𝒜 : LieSubalgebra R L} {x y : L} (hx : x ∈ 𝒜) (hy : y ∈ 𝒜) :
    ⁅x, y⁆ ∈ ambientDerivedOne 𝒜 := by
  let u : 𝒜 := ⟨x, hx⟩
  let v : 𝒜 := ⟨y, hy⟩
  have huv : ⁅u, v⁆ ∈ (LieAlgebra.derivedSeries R 𝒜 1 : Submodule R 𝒜) := by
    rw [LieAlgebra.coe_derivedSeries_one_eq]
    exact Submodule.subset_span ⟨u, v, rfl⟩
  exact ⟨⁅u, v⁆, huv, rfl⟩

private theorem lie_mem_ambientDerivedOne_of_mem_left {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {𝒜 : LieSubalgebra R L} {h d : L}
    (hh : h ∈ ambientDerivedOne 𝒜) (hd : d ∈ 𝒜) :
    ⁅h, d⁆ ∈ ambientDerivedOne 𝒜 := by
  rcases hh with ⟨w, hw, rfl⟩
  let u : 𝒜 := ⟨d, hd⟩
  have hwu : ⁅w, u⁆ ∈ LieAlgebra.derivedSeries R 𝒜 1 := by
    rw [← lie_skew]
    exact (LieAlgebra.derivedSeries R 𝒜 1).neg_mem (LieSubmodule.lie_mem _ hw)
  exact ⟨⁅w, u⁆, hwu, rfl⟩

private theorem mem_ambientDerivedOne_iff_mem_span {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {𝒜 : LieSubalgebra R L} {z : L} :
    z ∈ ambientDerivedOne 𝒜 ↔
      z ∈ Submodule.span R {w : L | ∃ x ∈ 𝒜, ∃ y ∈ 𝒜, ⁅x, y⁆ = w} := by
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨w, hw, rfl⟩
    have hw_span : w ∈ Submodule.span R {⁅u, v⁆ | (u : 𝒜) (v : 𝒜)} := by
      rw [← LieAlgebra.coe_derivedSeries_one_eq]
      exact hw
    have hmap := Submodule.mem_map_of_mem (f := 𝒜.toSubmodule.subtype) hw_span
    rw [LinearMap.map_span] at hmap
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨_, ⟨u, v, rfl⟩, rfl⟩
    exact ⟨u.1, u.2, v.1, v.2, rfl⟩
  · have hle : Submodule.span R {w : L | ∃ x ∈ 𝒜, ∃ y ∈ 𝒜, ⁅x, y⁆ = w} ≤
        (ambientDerivedOne 𝒜).toSubmodule := by
      rw [Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact lie_mem_ambientDerivedOne hx hy
    exact hle hz

private theorem ambientDerivedOne_mono {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {ℬ 𝒜 : LieSubalgebra R L} (h : ℬ ≤ 𝒜) :
    ambientDerivedOne ℬ ≤ ambientDerivedOne 𝒜 := by
  intro z hz
  rw [mem_ambientDerivedOne_iff_mem_span] at hz ⊢
  refine Submodule.span_mono ?_ hz
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact ⟨x, h hx, y, h hy, rfl⟩

private theorem exists_finite_subset_mem_bracket_span {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {𝒜 : LieSubalgebra R L} {z : L} (hz : z ∈ ambientDerivedOne 𝒜) :
    ∃ G ⊆ (𝒜 : Set L), G.Finite ∧
      z ∈ Submodule.span R {w : L | ∃ x ∈ G, ∃ y ∈ G, ⁅x, y⁆ = w} := by
  rw [mem_ambientDerivedOne_iff_mem_span] at hz
  induction hz using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨x, hx, y, hy, rfl⟩
    refine ⟨{x, y}, Set.insert_subset hx (Set.singleton_subset_iff.mpr hy),
      (Set.finite_singleton y).insert x, ?_⟩
    exact Submodule.subset_span
      ⟨x, Set.mem_insert x {y}, y, Set.mem_insert_of_mem x (Set.mem_singleton y), rfl⟩
  | zero =>
    exact ⟨∅, Set.empty_subset _, Set.finite_empty, Submodule.zero_mem _⟩
  | add u v _ _ ihu ihv =>
    obtain ⟨G₁, hG₁, hfin₁, hu₁⟩ := ihu
    obtain ⟨G₂, hG₂, hfin₂, hv₂⟩ := ihv
    refine ⟨G₁ ∪ G₂, Set.union_subset hG₁ hG₂, hfin₁.union hfin₂, ?_⟩
    have hsub₁ : {w : L | ∃ x ∈ G₁, ∃ y ∈ G₁, ⁅x, y⁆ = w} ⊆
        {w : L | ∃ x ∈ G₁ ∪ G₂, ∃ y ∈ G₁ ∪ G₂, ⁅x, y⁆ = w} := by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact ⟨x, Or.inl hx, y, Or.inl hy, rfl⟩
    have hsub₂ : {w : L | ∃ x ∈ G₂, ∃ y ∈ G₂, ⁅x, y⁆ = w} ⊆
        {w : L | ∃ x ∈ G₁ ∪ G₂, ∃ y ∈ G₁ ∪ G₂, ⁅x, y⁆ = w} := by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact ⟨x, Or.inr hx, y, Or.inr hy, rfl⟩
    exact Submodule.add_mem _ (Submodule.span_mono hsub₁ hu₁) (Submodule.span_mono hsub₂ hv₂)
  | smul r u _ ihu =>
    obtain ⟨G₁, hG₁, hfin₁, hu₁⟩ := ihu
    exact ⟨G₁, hG₁, hfin₁, Submodule.smul_mem _ r hu₁⟩

private theorem exists_finite_subset_ambientDerivedOne {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {𝒜 : LieSubalgebra R L} {F : Set L} (hF : F.Finite)
    (hF𝒜 : F ⊆ (ambientDerivedOne 𝒜 : Set L)) :
    ∃ G ⊆ (𝒜 : Set L), G.Finite ∧
      ∀ ℬ : LieSubalgebra R L, G ⊆ (ℬ : Set L) → F ⊆ (ambientDerivedOne ℬ : Set L) := by
  induction F, hF using Set.Finite.induction_on with
  | empty =>
    exact ⟨∅, Set.empty_subset _, Set.finite_empty, fun _ _ ↦ Set.empty_subset _⟩
  | @insert z F' _ _ ih =>
    obtain ⟨G₁, hG₁, hfin₁, hz_span⟩ :=
      exists_finite_subset_mem_bracket_span (hF𝒜 (Set.mem_insert z F'))
    obtain ⟨G₂, hG₂, hfin₂, hF'_sub⟩ :=
      ih (Set.Subset.trans (Set.subset_insert z F') hF𝒜)
    refine ⟨G₁ ∪ G₂, Set.union_subset hG₁ hG₂, hfin₁.union hfin₂, fun ℬ hGℬ ↦ ?_⟩
    have hG₁ℬ : G₁ ⊆ (ℬ : Set L) := Set.Subset.trans Set.subset_union_left hGℬ
    have hG₂ℬ : G₂ ⊆ (ℬ : Set L) := Set.Subset.trans Set.subset_union_right hGℬ
    have hzℬ : z ∈ ambientDerivedOne ℬ := by
      rw [mem_ambientDerivedOne_iff_mem_span]
      refine Submodule.span_mono ?_ hz_span
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact ⟨x, hG₁ℬ hx, y, hG₁ℬ hy, rfl⟩
    exact Set.insert_subset hzℬ (hF'_sub ℬ hG₂ℬ)

private theorem conjAlgEquivOfEquiv_mem_ambientDerivedOne_triangular
    {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] {n : ℕ}
    (φ : MvPolynomial (Fin n) R ≃ₐ[R] B)
    {ℬ : LieSubalgebra R (Derivation R B B)}
    (hφ_tri : ∀ D ∈ ℬ, conjAlgEquivOfEquiv φ.symm D ∈ triangularLieSubalgebra R (Fin n))
    {E : Derivation R B B} (hE : E ∈ ambientDerivedOne ℬ) :
    conjAlgEquivOfEquiv φ.symm E ∈
      ((LieAlgebra.derivedSeries R (triangularLieSubalgebra R (Fin n)) 1).toLieSubalgebra).map
        (triangularLieSubalgebra R (Fin n)).incl := by
  rw [mem_ambientDerivedOne_iff_mem_span] at hE
  let ψ := conjLieEquiv φ.symm
  have hle : Submodule.span R {w : Derivation R B B | ∃ x ∈ ℬ, ∃ y ∈ ℬ, ⁅x, y⁆ = w} ≤
      (ambientDerivedOne (triangularLieSubalgebra R (Fin n))).toSubmodule.comap
        ψ.toLinearEquiv.toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change ψ ⁅x, y⁆ ∈ ambientDerivedOne (triangularLieSubalgebra R (Fin n))
    rw [ψ.map_lie]
    exact lie_mem_ambientDerivedOne (hφ_tri x hx) (hφ_tri y hy)
  exact hle hE

private theorem exists_finite_subset_ker_union_span
    {R L₁ L₂ : Type*} [CommRing R] [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L₂] [LieAlgebra R L₂] (π : L₁ →ₗ⁅R⁆ L₂) [Module.Finite R ↥π.range] :
    ∃ G' : Set L₁, G'.Finite ∧
      (⊤ : Submodule R L₁) ≤ Submodule.span R ((π.ker : Set L₁) ∪ G') := by
  obtain ⟨G₀, hG₀_span⟩ := Module.Finite.fg_top (R := R) (M := ↥π.range)
  let liftFun : ↥π.range → L₁ := fun u ↦ u.2.choose
  let G' : Set L₁ := liftFun '' (G₀ : Set ↥π.range)
  have hspan_lift : ∀ z : ↥π.range, z ∈ Submodule.span R (G₀ : Set ↥π.range) →
      ∃ w : L₁, w ∈ Submodule.span R G' ∧ π w = z.1 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem u hu =>
      exact ⟨u.2.choose, Submodule.subset_span ⟨u, hu, rfl⟩, u.2.choose_spec⟩
    | zero =>
      exact ⟨0, Submodule.zero_mem _, map_zero π⟩
    | add u v _ _ ihu ihv =>
      obtain ⟨w₁, hw₁, hπ₁⟩ := ihu
      obtain ⟨w₂, hw₂, hπ₂⟩ := ihv
      exact ⟨w₁ + w₂, Submodule.add_mem _ hw₁ hw₂, by rw [map_add, hπ₁, hπ₂]; rfl⟩
    | smul r u _ ihu =>
      obtain ⟨w₁, hw₁, hπ₁⟩ := ihu
      exact ⟨r • w₁, Submodule.smul_mem _ r hw₁, by rw [_root_.map_smul, hπ₁]; rfl⟩
  refine ⟨G', G₀.finite_toSet.image liftFun, fun x _ ↦ ?_⟩
  have hx_range : (⟨π x, x, rfl⟩ : ↥π.range) ∈ Submodule.span R (G₀ : Set ↥π.range) := by
    rw [hG₀_span]
    exact Submodule.mem_top
  obtain ⟨w, hwG, hπw⟩ := hspan_lift ⟨π x, x, rfl⟩ hx_range
  have hdiff_ker : x - w ∈ (π.ker : Set L₁) := by
    rw [SetLike.mem_coe, LieHom.mem_ker, map_sub, hπw]
    exact sub_self (π x)
  have h₁ : x - w ∈ Submodule.span R ((π.ker : Set L₁) ∪ G') :=
    Submodule.subset_span (Or.inl hdiff_ker)
  have h₂ : w ∈ Submodule.span R ((π.ker : Set L₁) ∪ G') :=
    Submodule.span_mono Set.subset_union_right hwG
  have hadd := Submodule.add_mem _ h₁ h₂
  rwa [sub_add_cancel] at hadd

end DerivedOneHelpers

/-! ### 3. Finite-subset characterization of locally nilpotent derivation sets -/

section TrivialKernelInductionStep

private theorem trdeg_adjoin_X_zero_pos
    {K : Type u} {B : Type v} [Field K] [CommRing B] [Algebra K B] {n : ℕ}
    (hn : 0 < n) (φ : MvPolynomial (Fin n) K ≃ₐ[K] B) :
    0 < Algebra.trdeg K (Algebra.adjoin K ({φ (MvPolynomial.X ⟨0, hn⟩)} : Set B)) := by
  let X₀ : MvPolynomial (Fin n) K := MvPolynomial.X ⟨0, hn⟩
  let x₁ : B := φ X₀
  let A₁ : Subalgebra K B := Algebra.adjoin K ({x₁} : Set B)
  let y : A₁ := ⟨x₁, Algebra.subset_adjoin (Set.mem_singleton x₁)⟩
  let g : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (ULift.{v} Unit) K :=
    MvPolynomial.aeval fun _ : Fin n ↦ MvPolynomial.X (ULift.up ())
  let f : MvPolynomial (ULift.{v} Unit) K →ₐ[K] A₁ :=
    MvPolynomial.aeval fun _ : ULift.{v} Unit ↦ y
  have hret : g.comp (φ.symm.toAlgHom.comp (A₁.val.comp f)) =
      AlgHom.id K (MvPolynomial (ULift.{v} Unit) K) := by
    refine MvPolynomial.algHom_ext fun u ↦ ?_
    have hu : ULift.up () = u := Subsingleton.elim _ _
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.id_apply, f, g,
      MvPolynomial.aeval_X]
    change (MvPolynomial.aeval fun _ : Fin n ↦ MvPolynomial.X (ULift.up ()))
      (φ.symm (φ X₀)) = MvPolynomial.X u
    rw [φ.symm_apply_apply, MvPolynomial.aeval_X, hu]
  have hind : AlgebraicIndependent K (fun _ : ULift.{v} Unit ↦ y) := by
    rw [algebraicIndependent_iff_injective_aeval]
    intro p₁ p₂ hp
    have hcongr := congrArg (fun a : A₁ ↦ g (φ.symm (A₁.val a))) hp
    simpa [AlgHom.comp_apply] using
      (DFunLike.congr_fun hret p₁).symm.trans (hcongr.trans (DFunLike.congr_fun hret p₂))
  have hone : (1 : Cardinal.{v}) ≤ Algebra.trdeg K A₁ := by
    simpa using hind.cardinalMk_le_trdeg
  exact lt_of_lt_of_le (zero_lt_one : (0 : Cardinal.{v}) < 1) hone

private def restrictToSetKerDerivedOneLieHom
    {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (𝒜 : LieSubalgebra R (Derivation R B B)) :
    𝒜 →ₗ⁅R⁆ Derivation R (setKerSubalgebra (ambientDerivedOne 𝒜 : Set (Derivation R B B)))
        (setKerSubalgebra (ambientDerivedOne 𝒜 : Set (Derivation R B B))) :=
  let C : Subalgebra R B := setKerSubalgebra (ambientDerivedOne 𝒜 : Set (Derivation R B B))
  have hC_inv : ∀ (D : 𝒜) (c : C), D.1 c.1 ∈ C := fun D c ↦ by
    rw [mem_setKerSubalgebra_iff]
    intro H hH
    have hHD : ⁅H, D.1⁆ ∈ ambientDerivedOne 𝒜 :=
      lie_mem_ambientDerivedOne_of_mem_left hH D.2
    have hHc : H c.1 = 0 := (mem_setKerSubalgebra_iff.mp c.2) H hH
    have hbr : ⁅H, D.1⁆ c.1 = 0 := (mem_setKerSubalgebra_iff.mp c.2) ⁅H, D.1⁆ hHD
    rw [commutator_apply, hHc, map_zero, sub_zero] at hbr
    exact hbr
  { toFun := fun D ↦
      { toLinearMap :=
          { toFun := fun c ↦ ⟨D.1 c.1, hC_inv D c⟩
            map_add' := fun c₁ c₂ ↦ Subtype.ext (map_add D.1 c₁.1 c₂.1)
            map_smul' := fun r c ↦ Subtype.ext (D.1.map_smul r c.1) }
        map_one_eq_zero' := Subtype.ext D.1.map_one_eq_zero
        leibniz' := fun c₁ c₂ ↦ Subtype.ext (D.1.leibniz c₁.1 c₂.1) }
    map_add' := fun _ _ ↦ by ext; rfl
    map_smul' := fun _ _ ↦ by ext; rfl
    map_lie' := fun {_ _} ↦ by ext; rfl }

private theorem coe_iterate_restrictToSetKerDerivedOneLieHom
    {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (𝒜 : LieSubalgebra R (Derivation R B B)) (D : 𝒜) (m : ℕ)
    (c : setKerSubalgebra (ambientDerivedOne 𝒜 : Set (Derivation R B B))) :
    ((⇑(restrictToSetKerDerivedOneLieHom 𝒜 D))^[m] c : B) = (⇑D.1)^[m] c.1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

private theorem exists_subalgebra_le_setKer_ambientDerivedOne
    {K : Type u} {B : Type v} [Field K] [CharZero K] [CommRing B] [IsDomain B] [Algebra K B]
    (hB : Algebra.trdeg K B < Cardinal.aleph0)
    (hn_pos : 0 < (Algebra.trdeg K B).toNat)
    {𝒜 : LieSubalgebra K (Derivation K B B)}
    (hfin : ∀ F ⊆ (𝒜 : Set (Derivation K B B)), F.Finite → IsLocallyNilpotentSet F)
    (hker : setKerSubalgebra (𝒜 : Set (Derivation K B B)) = ⊥) :
    ∃ A₁ : Subalgebra K B,
      A₁ ≤ setKerSubalgebra (ambientDerivedOne 𝒜 : Set (Derivation K B B)) ∧
      (Algebra.trdeg (FractionRing A₁) (Subalgebra.LocDomain A₁)).toNat <
        (Algebra.trdeg K B).toNat := by
  obtain ⟨F₁, hF₁𝒜, -, hF₁_ker⟩ :=
    exists_finset_setKerSubalgebra_eq hB (𝒜 : Set (Derivation K B B))
  obtain ⟨F₂, hF₂𝒜₁, -, hF₂_ker⟩ :=
    exists_finset_setKerSubalgebra_eq hB (ambientDerivedOne 𝒜 : Set (Derivation K B B))
  obtain ⟨G₂, hG₂𝒜, hG₂_fin, hG₂_der⟩ :=
    exists_finite_subset_ambientDerivedOne F₂.finite_toSet hF₂𝒜₁
  let F₀ : Set (Derivation K B B) := (F₁ : Set (Derivation K B B)) ∪ G₂
  have hF₀𝒜 : F₀ ⊆ (𝒜 : Set (Derivation K B B)) := Set.union_subset hF₁𝒜 hG₂𝒜
  have hF₀_fin : F₀.Finite := F₁.finite_toSet.union hG₂_fin
  let ℬ : LieSubalgebra K (Derivation K B B) :=
    LieSubalgebra.lieSpan K (Derivation K B B) F₀
  have hℬ_le : ℬ ≤ 𝒜 := LieSubalgebra.lieSpan_le.mpr hF₀𝒜
  have hℬ_ln : IsLocallyNilpotentSet (ℬ : Set (Derivation K B B)) :=
    isLocallyNilpotentSet_lieSpan hB (hfin F₀ hF₀𝒜 hF₀_fin)
  have hℬ_ker : setKerSubalgebra (ℬ : Set (Derivation K B B)) = ⊥ := by
    refine le_antisymm ?_ bot_le
    rw [← hker, ← hF₁_ker]
    exact setKerSubalgebra_antitone
      (Set.Subset.trans Set.subset_union_left LieSubalgebra.subset_lieSpan)
  have hℬ₁_ker :
      setKerSubalgebra (ambientDerivedOne ℬ : Set (Derivation K B B)) =
        setKerSubalgebra (ambientDerivedOne 𝒜 : Set (Derivation K B B)) := by
    refine le_antisymm ?_ (setKerSubalgebra_antitone (ambientDerivedOne_mono hℬ_le))
    rw [← hF₂_ker]
    exact setKerSubalgebra_antitone (hG₂_der ℬ
      (Set.Subset.trans Set.subset_union_right LieSubalgebra.subset_lieSpan))
  obtain ⟨m, φ, hφ_tri⟩ :=
    exists_algEquiv_mvPolynomial_triangular_of_isLocallyNilpotentSet hB hℬ_ln hℬ_ker
  have hm_pos : 0 < m := by
    have hm_eq : (Algebra.trdeg K B).toNat = m := toNat_trdeg_eq_of_algEquiv_mvPolynomial φ
    omega
  let x₁ : B := φ (MvPolynomial.X ⟨0, hm_pos⟩)
  let A₁ : Subalgebra K B := Algebra.adjoin K ({x₁} : Set B)
  refine ⟨A₁, ?_,
    Subalgebra.toNat_trdeg_locDomain_lt_of_pos A₁ hB (trdeg_adjoin_X_zero_pos hm_pos φ)⟩
  rw [← hℬ₁_ker, Algebra.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe,
    mem_setKerSubalgebra_iff]
  intro E hE
  have hconj_mem := conjAlgEquivOfEquiv_mem_ambientDerivedOne_triangular φ hφ_tri hE
  have hzero := apply_X_zero_eq_zero_of_mem_derivedSeries_one hm_pos hconj_mem
  rw [conjAlgEquivOfEquiv_apply, AlgEquiv.symm_symm] at hzero
  exact φ.symm.injective (hzero.trans (map_zero φ.symm).symm)

private theorem isLocallyNilpotentSet_of_forall_finite_of_setKer_eq_bot
    {K B : Type v} [Field K] [CharZero K] [CommRing B] [IsDomain B] [Algebra K B]
    (hB : Algebra.trdeg K B < Cardinal.aleph0)
    {𝒜 : LieSubalgebra K (Derivation K B B)}
    (hfin : ∀ F ⊆ (𝒜 : Set (Derivation K B B)), F.Finite → IsLocallyNilpotentSet F)
    (hker : setKerSubalgebra (𝒜 : Set (Derivation K B B)) = ⊥)
    (ih : ∀ {K₁ B₁ : Type v} [Field K₁] [CharZero K₁] [CommRing B₁] [IsDomain B₁]
      [Algebra K₁ B₁],
      Algebra.trdeg K₁ B₁ < Cardinal.aleph0 →
      (Algebra.trdeg K₁ B₁).toNat < (Algebra.trdeg K B).toNat →
      ∀ {T : Set (Derivation K₁ B₁ B₁)},
        (∀ F ⊆ T, F.Finite → IsLocallyNilpotentSet F) →
        IsLocallyNilpotentSet T) :
    IsLocallyNilpotentSet (𝒜 : Set (Derivation K B B)) := by
  rcases Nat.eq_zero_or_pos (Algebra.trdeg K B).toNat with hn0 | hn_pos
  · obtain ⟨N, hN⟩ := Cardinal.lt_aleph0.mp hB
    have hN0 : N = 0 := by
      rw [hN, Cardinal.toNat_natCast] at hn0
      exact hn0
    have htr0 : Algebra.trdeg K B = 0 := by simp [hN, hN0]
    have hzero_ln : IsLocallyNilpotentSet ({(0 : Derivation K B B)} : Set _) := by
      rw [isLocallyNilpotentSet_singleton_iff, ← isLocallyNilpotent_toLinearMap_iff,
        coe_zero_linearMap]
      exact Module.End.isLocallyNilpotent_zero
    exact hzero_ln.mono fun D _ ↦ Set.mem_singleton_iff.mpr (eq_zero_of_trdeg_eq_zero htr0 D)
  · obtain ⟨A₁, hA₁_le_C, htr_A₁_lt⟩ :=
      exists_subalgebra_le_setKer_ambientDerivedOne hB hn_pos hfin hker
    let C : Subalgebra K B :=
      setKerSubalgebra (ambientDerivedOne 𝒜 : Set (Derivation K B B))
    let π := restrictToSetKerDerivedOneLieHom 𝒜
    let 𝒦 : LieSubalgebra K (Derivation K B B) := (π.ker.toLieSubalgebra).map 𝒜.incl
    have h𝒦_le : 𝒦 ≤ 𝒜 := by rintro _ ⟨x, _, rfl⟩; exact x.2
    have h𝒜₁_le_𝒦 : ambientDerivedOne 𝒜 ≤ 𝒦 := by
      intro H hH
      have hH𝒜 : H ∈ 𝒜 := ambientDerivedOne_le 𝒜 hH
      refine ⟨⟨H, hH𝒜⟩, LieHom.mem_ker.mpr ?_, rfl⟩
      ext c
      exact (mem_setKerSubalgebra_iff.mp c.2) H hH
    have h𝒦_A₁ : ∀ D ∈ (𝒦 : Set (Derivation K B B)), A₁ ≤ D.kerSubalgebra := by
      rintro _ ⟨x, hx_ker, rfl⟩ b hb
      have hc : b ∈ C := hA₁_le_C hb
      rw [mem_kerSubalgebra_iff]
      have hπ0 : π x = 0 := LieHom.mem_ker.mp hx_ker
      exact congrArg (fun T : Derivation K C C ↦ (T ⟨b, hc⟩).1) hπ0
    have h𝒦_ln : IsLocallyNilpotentSet (𝒦 : Set (Derivation K B B)) := by
      have h𝒦_fin : ∀ F ⊆ (𝒦 : Set (Derivation K B B)), F.Finite → IsLocallyNilpotentSet F :=
        fun F hF𝒦 hF ↦ hfin F (Set.Subset.trans hF𝒦 h𝒦_le) hF
      have hloc_ln : IsLocallyNilpotentSet
          {localizeSubalgebra D A₁ (h𝒦_A₁ D hD) |
            (D : Derivation K B B) (hD : D ∈ (𝒦 : Set _))} :=
        ih (Subalgebra.trdeg_locDomain_lt_aleph0 A₁ hB) htr_A₁_lt
          (fun _ hF'S hF' ↦
            forall_finite_isLocallyNilpotentSet_localizeSubalgebra h𝒦_fin A₁ h𝒦_A₁ hF'S hF')
      exact (isLocallyNilpotentSet_localizeSubalgebra_iff (𝒦 : Set _) A₁ h𝒦_A₁).mp hloc_ln
    have hAb_range : IsLieAbelian ↥π.range := by
      refine ⟨fun u v ↦ ?_⟩
      rcases u with ⟨_, x, rfl⟩
      rcases v with ⟨_, y, rfl⟩
      apply Subtype.ext
      change ⁅π x, π y⁆ = 0
      rw [← π.map_lie]
      ext c
      exact (mem_setKerSubalgebra_iff.mp c.2) ⁅x.1, y.1⁆
        (lie_mem_ambientDerivedOne x.2 y.2)
    have hC_trdeg : Algebra.trdeg K C < Cardinal.aleph0 :=
      (_root_.trdeg_le_of_injective C.val Subtype.val_injective).trans_lt hB
    have hLND_𝒜 : ∀ D ∈ 𝒜, D.IsLocallyNilpotent := fun D hD ↦
      isLocallyNilpotentSet_singleton_iff.mp
        (hfin {D} (Set.singleton_subset_iff.mpr hD) (Set.finite_singleton D))
    have hLND_range : LieSubalgebra.IsLND π.range := by
      refine (LieSubalgebra.isLND_iff π.range).mpr ?_
      rintro _ ⟨x, rfl⟩
      rw [isLocallyNilpotent_iff]
      intro c
      obtain ⟨k, hk⟩ := (isLocallyNilpotent_iff x.1).mp (hLND_𝒜 x.1 x.2) c.1
      refine ⟨k, Subtype.ext ?_⟩
      change ((⇑(restrictToSetKerDerivedOneLieHom 𝒜 x))^[k] c : B) = 0
      rw [coe_iterate_restrictToSetKerDerivedOneLieHom 𝒜 x k c, hk]
    have hker_range : setKerSubalgebra (π.range : Set (Derivation K C C)) = ⊥ := by
      rw [setKerSubalgebra_eq_bot_iff]
      intro c hc
      have hcB : ∀ D ∈ (𝒜 : Set (Derivation K B B)), D c.1 = 0 := fun D hD ↦
        congrArg Subtype.val (hc (π ⟨D, hD⟩) ⟨⟨D, hD⟩, rfl⟩)
      obtain ⟨k, hk⟩ := (setKerSubalgebra_eq_bot_iff _).mp hker c.1 hcB
      exact ⟨k, Subtype.ext hk⟩
    have hFin_range : Module.Finite K ↥π.range :=
      LieSubalgebra.finite_of_isLieAbelian hC_trdeg hLND_range hker_range
    obtain ⟨G', hG'_fin, hG'_span⟩ := exists_finite_subset_ker_union_span π
    let G : Set (Derivation K B B) := Subtype.val '' G'
    have hG_fin : G.Finite := hG'_fin.image Subtype.val
    have hG_sub : G ⊆ (𝒜 : Set (Derivation K B B)) := by
      rintro _ ⟨x, _, rfl⟩
      exact x.2
    have h𝒜_sub_span :
        (𝒜 : Set (Derivation K B B)) ⊆
          (Submodule.span K ((𝒦 : Set (Derivation K B B)) ∪ G) : Set _) := by
      intro D hD
      have hx_span : (⟨D, hD⟩ : 𝒜) ∈ Submodule.span K ((π.ker : Set 𝒜) ∪ G') :=
        hG'_span Submodule.mem_top
      have hmap := Submodule.mem_map_of_mem (f := 𝒜.toSubmodule.subtype) hx_span
      rw [LinearMap.map_span] at hmap
      refine Submodule.span_mono ?_ hmap
      rintro _ ⟨x, hx | hx, rfl⟩
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr ⟨x, hx, rfl⟩
    have hunion_ln : IsLocallyNilpotentSet ((𝒦 : Set (Derivation K B B)) ∪ G) := by
      refine h𝒦_ln.union_of_finite_lie_mem hG_fin (fun D hDG ↦ hLND_𝒜 D (hG_sub hDG)) ?_
      intro D₁ h₁ D₂ h₂
      have hD₁𝒜 : D₁ ∈ 𝒜 := h₁.elim (fun h ↦ h𝒦_le h) fun h ↦ hG_sub h
      have hD₂𝒜 : D₂ ∈ 𝒜 := h₂.elim (fun h ↦ h𝒦_le h) fun h ↦ hG_sub h
      exact h𝒜₁_le_𝒦 (lie_mem_ambientDerivedOne hD₁𝒜 hD₂𝒜)
    exact (isLocallyNilpotentSet_span_iff.mpr hunion_ln).mono h𝒜_sub_span

private theorem isLocallyNilpotentSet_of_forall_finite_sameUniv :
    ∀ (n : ℕ) {K B : Type v} [Field K] [CharZero K] [CommRing B] [IsDomain B] [Algebra K B],
      Algebra.trdeg K B < Cardinal.aleph0 →
      (Algebra.trdeg K B).toNat = n →
      ∀ {S : Set (Derivation K B B)},
        (∀ S' ⊆ S, S'.Finite → IsLocallyNilpotentSet S') →
        IsLocallyNilpotentSet S := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K B _ _ _ _ _ hB hn S hfin
    let 𝒜 : LieSubalgebra K (Derivation K B B) :=
      LieSubalgebra.lieSpan K (Derivation K B B) S
    have h𝒜_fin : ∀ F ⊆ (𝒜 : Set (Derivation K B B)), F.Finite → IsLocallyNilpotentSet F :=
      fun _ hFA hF ↦ forall_finite_isLocallyNilpotentSet_lieSpan hB hfin hFA hF
    let A₀ : Subalgebra K B := setKerSubalgebra (𝒜 : Set (Derivation K B B))
    have hA₀ : ∀ D ∈ (𝒜 : Set (Derivation K B B)), A₀ ≤ D.kerSubalgebra :=
      fun _ hD ↦ setKerSubalgebra_le_kerSubalgebra hD
    let S_loc :
        Set (Derivation (FractionRing A₀) (Subalgebra.LocDomain A₀) (Subalgebra.LocDomain A₀)) :=
      {localizeSubalgebra D A₀ (hA₀ D hD) | (D : Derivation K B B) (hD : D ∈ (𝒜 : Set _))}
    have hB' :
        Algebra.trdeg (FractionRing A₀) (Subalgebra.LocDomain A₀) < Cardinal.aleph0 :=
      Subalgebra.trdeg_locDomain_lt_aleph0 A₀ hB
    have htr_le : (Algebra.trdeg (FractionRing A₀) (Subalgebra.LocDomain A₀)).toNat ≤ n := by
      have hsum := Subalgebra.toNat_trdeg_add_toNat_trdeg_locDomain A₀ hB
      omega
    have hS_loc_fin : ∀ F' ⊆ S_loc, F'.Finite → IsLocallyNilpotentSet F' :=
      fun _ hF'S hF' ↦ forall_finite_isLocallyNilpotentSet_localizeSubalgebra h𝒜_fin A₀ hA₀ hF'S hF'
    let 𝒜' : LieSubalgebra (FractionRing A₀)
        (Derivation (FractionRing A₀) (Subalgebra.LocDomain A₀) (Subalgebra.LocDomain A₀)) :=
      LieSubalgebra.lieSpan (FractionRing A₀) _ S_loc
    have h𝒜'_fin : ∀ F' ⊆
        (𝒜' :
          Set (Derivation (FractionRing A₀) (Subalgebra.LocDomain A₀) (Subalgebra.LocDomain A₀))),
        F'.Finite → IsLocallyNilpotentSet F' :=
      fun _ hF'A hF' ↦ forall_finite_isLocallyNilpotentSet_lieSpan hB' hS_loc_fin hF'A hF'
    have h𝒜'_ker :
        setKerSubalgebra
          (𝒜' : Set (Derivation (FractionRing A₀)
            (Subalgebra.LocDomain A₀) (Subalgebra.LocDomain A₀))) = ⊥ := by
      rw [setKerSubalgebra_lieSpan]
      exact setKerSubalgebra_localizeSubalgebra_eq_bot (𝒜 : Set _) A₀ rfl hA₀
    have h𝒜'_ln :
        IsLocallyNilpotentSet
          (𝒜' : Set (Derivation (FractionRing A₀)
            (Subalgebra.LocDomain A₀) (Subalgebra.LocDomain A₀))) := by
      refine isLocallyNilpotentSet_of_forall_finite_of_setKer_eq_bot hB' h𝒜'_fin h𝒜'_ker ?_
      intro K₁ B₁ _ _ _ _ _ hB₁ hlt T hT_fin
      exact ih _ (lt_of_lt_of_le hlt htr_le) hB₁ rfl hT_fin
    have hS_loc_ln : IsLocallyNilpotentSet S_loc := h𝒜'_ln.mono LieSubalgebra.subset_lieSpan
    have h𝒜_ln : IsLocallyNilpotentSet (𝒜 : Set (Derivation K B B)) :=
      (isLocallyNilpotentSet_localizeSubalgebra_iff (𝒜 : Set _) A₀ hA₀).mp hS_loc_ln
    exact h𝒜_ln.mono LieSubalgebra.subset_lieSpan

end TrivialKernelInductionStep

section FiniteSubsetsMain

variable {K B : Type*} [Field K] [CharZero K] [CommRing B] [IsDomain B] [Algebra K B]

/-- Over a characteristic-zero field `K`, if `B` is an integral domain of finite transcendence
degree over `K` and every finite subset `S' ⊆ S` of a derivation set `S ⊆ Der_K(B)` is locally
nilpotent, then `S` itself is a locally nilpotent set of derivations of `B`. -/
theorem isLocallyNilpotentSet_of_forall_finite
    (hB : Algebra.trdeg K B < Cardinal.aleph0)
    {S : Set (Derivation K B B)}
    (hfin : ∀ S' ⊆ S, S'.Finite → IsLocallyNilpotentSet S') :
    IsLocallyNilpotentSet S := by
  let S₀ : Set (Derivation ↥(⊥ : Subalgebra K B) B B) := botScalarsEquiv K B '' S
  have hB₀ : Algebra.trdeg ↥(⊥ : Subalgebra K B) B < Cardinal.aleph0 := by
    rwa [Algebra.trdeg_bot_subalgebra]
  have hS₀_fin : ∀ F₀ ⊆ S₀, F₀.Finite → IsLocallyNilpotentSet F₀ := by
    intro F₀ hF₀S hF₀
    let F : Set (Derivation K B B) := (botScalarsEquiv K B).symm '' F₀
    have hFS : F ⊆ S := by
      rintro _ ⟨E, hEF₀, rfl⟩
      rcases hF₀S hEF₀ with ⟨D, hDS, rfl⟩
      rwa [LieEquiv.symm_apply_apply]
    have himg : botScalarsEquiv K B '' F = F₀ := by
      ext E
      simp only [F, Set.mem_image]
      refine ⟨?_, fun hE ↦ ⟨(botScalarsEquiv K B).symm E, ⟨E, hE, rfl⟩,
        (botScalarsEquiv K B).apply_symm_apply E⟩⟩
      rintro ⟨_, ⟨E', hE', rfl⟩, rfl⟩
      rwa [LieEquiv.apply_symm_apply]
    rw [← himg, isLocallyNilpotentSet_image_botScalarsEquiv_iff]
    exact hfin F hFS (hF₀.image _)
  exact (isLocallyNilpotentSet_image_botScalarsEquiv_iff S).mp
    (isLocallyNilpotentSet_of_forall_finite_sameUniv
      (Algebra.trdeg ↥(⊥ : Subalgebra K B) B).toNat hB₀ rfl hS₀_fin)

/-- Over a characteristic-zero field `K`, a set `S` of `K`-derivations on an integral domain `B`
of finite transcendence degree over `K` is locally nilpotent if and only if every finite subset
`S' ⊆ S` is locally nilpotent. -/
theorem isLocallyNilpotentSet_iff_forall_finite
    (hB : Algebra.trdeg K B < Cardinal.aleph0)
    {S : Set (Derivation K B B)} :
    IsLocallyNilpotentSet S ↔
      ∀ S' ⊆ S, S'.Finite → IsLocallyNilpotentSet S' :=
  ⟨fun hS _ hS'S _ ↦ hS.mono hS'S, isLocallyNilpotentSet_of_forall_finite hB⟩

/-- `Finset` formulation of `Derivation.isLocallyNilpotentSet_iff_forall_finite`: over a
characteristic-zero field `K`, a set `S` of `K`-derivations on an integral domain `B` of finite
transcendence degree over `K` is locally nilpotent if and only if `(↑F : Set _)` is locally
nilpotent for every `F : Finset (Derivation K B B)` with `(↑F : Set _) ⊆ S`. -/
theorem isLocallyNilpotentSet_iff_forall_finset
    (hB : Algebra.trdeg K B < Cardinal.aleph0)
    {S : Set (Derivation K B B)} :
    IsLocallyNilpotentSet S ↔
      ∀ F : Finset (Derivation K B B), (↑F : Set (Derivation K B B)) ⊆ S →
        IsLocallyNilpotentSet (↑F : Set (Derivation K B B)) := by
  rw [isLocallyNilpotentSet_iff_forall_finite hB]
  refine ⟨fun h F hFS ↦ h (↑F) hFS F.finite_toSet, fun h S' hS'S hS' ↦ ?_⟩
  rw [← hS'.coe_toFinset]
  exact h hS'.toFinset (by simpa using hS'S)

end FiniteSubsetsMain

/-! ### 4. Closure under directed unions, chains, and ascending sequences -/

section DirectedAndChainUnions

private theorem empty_or_exists_subset_of_finite_subset_sUnion_of_directedOn {α : Type*}
    {c : Set (Set α)} (hc : DirectedOn (· ⊆ ·) c) {F : Set α} (hF : F.Finite)
    (hFc : F ⊆ ⋃₀ c) :
    F = ∅ ∨ ∃ s ∈ c, F ⊆ s := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact Or.inl rfl
  | @insert a G _ _ ih =>
    obtain ⟨s₁, hs₁c, has₁⟩ := Set.mem_sUnion.mp (hFc (Set.mem_insert a G))
    rcases ih (Set.Subset.trans (Set.subset_insert a G) hFc) with rfl | ⟨s₂, hs₂c, hGs₂⟩
    · exact Or.inr ⟨s₁, hs₁c, Set.insert_subset has₁ (Set.empty_subset s₁)⟩
    · obtain ⟨s₃, hs₃c, hs₁₃, hs₂₃⟩ := hc s₁ hs₁c s₂ hs₂c
      exact Or.inr ⟨s₃, hs₃c, Set.insert_subset (hs₁₃ has₁) (Set.Subset.trans hGs₂ hs₂₃)⟩

variable {K B : Type*} [Field K] [CharZero K] [CommRing B] [IsDomain B] [Algebra K B]

/-- Over a characteristic-zero field `K`, if `B` is an integral domain of finite transcendence
degree over `K` and `c` is a directed family of locally nilpotent sets of `K`-derivations of `B`,
then `⋃₀ c` is locally nilpotent. -/
theorem isLocallyNilpotentSet_sUnion_of_directedOn
    (hB : Algebra.trdeg K B < Cardinal.aleph0)
    {c : Set (Set (Derivation K B B))} (hc : DirectedOn (· ⊆ ·) c)
    (hS : ∀ s ∈ c, IsLocallyNilpotentSet s) :
    IsLocallyNilpotentSet (⋃₀ c) := by
  rw [isLocallyNilpotentSet_iff_forall_finite hB]
  intro F hFc hF
  rcases empty_or_exists_subset_of_finite_subset_sUnion_of_directedOn hc hF hFc with
    rfl | ⟨s, hsc, hFs⟩
  · exact isLocallyNilpotentSet_empty
  · exact (hS s hsc).mono hFs

/-- Over a characteristic-zero field `K`, if `B` is an integral domain of finite transcendence
degree over `K` and `c` is an inclusion chain of locally nilpotent sets of `K`-derivations of `B`,
then `⋃₀ c` is locally nilpotent. -/
theorem isLocallyNilpotentSet_sUnion_of_isChain
    (hB : Algebra.trdeg K B < Cardinal.aleph0)
    {c : Set (Set (Derivation K B B))} (hc : IsChain (· ⊆ ·) c)
    (hS : ∀ s ∈ c, IsLocallyNilpotentSet s) :
    IsLocallyNilpotentSet (⋃₀ c) :=
  isLocallyNilpotentSet_sUnion_of_directedOn hB hc.directedOn hS

/-- Over a characteristic-zero field `K`, if `B` is an integral domain of finite transcendence
degree over `K` and `S : ι → Set (Derivation K B B)` is a directed family of locally nilpotent
sets of derivations of `B`, then `⋃ i, S i` is locally nilpotent. -/
theorem isLocallyNilpotentSet_iUnion_of_directed {ι : Type*}
    (hB : Algebra.trdeg K B < Cardinal.aleph0)
    {S : ι → Set (Derivation K B B)} (hdir : Directed (· ⊆ ·) S)
    (hS : ∀ i : ι, IsLocallyNilpotentSet (S i)) :
    IsLocallyNilpotentSet (⋃ i : ι, S i) := by
  rw [← Set.sUnion_range]
  refine isLocallyNilpotentSet_sUnion_of_directedOn hB ?_ ?_
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    obtain ⟨k, hik, hjk⟩ := hdir i j
    exact ⟨S k, ⟨k, rfl⟩, hik, hjk⟩
  · rintro _ ⟨i, rfl⟩
    exact hS i

/-- Over a characteristic-zero field `K`, if `B` is an integral domain of finite transcendence
degree over `K` and `S : ℕ → Set (Derivation K B B)` is a monotone ascending sequence of locally
nilpotent sets of derivations of `B`, then `⋃ i : ℕ, S i` is locally nilpotent. -/
theorem isLocallyNilpotentSet_iUnion_of_monotone
    (hB : Algebra.trdeg K B < Cardinal.aleph0)
    {S : ℕ → Set (Derivation K B B)} (hmono : Monotone S)
    (hS : ∀ i : ℕ, IsLocallyNilpotentSet (S i)) :
    IsLocallyNilpotentSet (⋃ i : ℕ, S i) :=
  isLocallyNilpotentSet_iUnion_of_directed hB hmono.directed_le hS

end DirectedAndChainUnions

end Derivation

end Papers.arxiv_2002_02745
