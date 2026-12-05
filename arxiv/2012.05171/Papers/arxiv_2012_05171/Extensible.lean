module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serge Bouc, "Germs in a poset",
   arXiv:2012.05171 (v1), https://arxiv.org/abs/2012.05171v1. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_05171.Reconstruction

/-!
# Germ Extensible Subsets and the Power-Set Interval Partition

This module formalizes Section 3 of Serge Bouc, *"Germs in a poset"* (`arXiv:2012.05171v1`),
developing germ extensible subsets of finite lattices, the canonical join map
$\nu_U : G(U) \to T$, the inverse order isomorphism $G(U) \simeq \overline{G}(U)$, the canonical
germ extensible base of any subset $S \subseteq T$, and the interval partition
$\mathcal{P}(T) = \bigsqcup_U [U, \overline{G}(U)]$, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_05171.germJoinMap`,
  `Papers.arxiv_2012_05171.IsGermExtensible`,
  `Papers.arxiv_2012_05171.germClosureImage`,
  `Papers.arxiv_2012_05171.germJoinMapOfNonempty`,
  `Papers.arxiv_2012_05171.IsGermExtensibleOfNonempty`,
  `Papers.arxiv_2012_05171.germClosureImageOfNonempty`: the canonical join map
  $\nu_U : G(U) \to T$, germ extensibility of $U \subseteq T$, and its image $\overline{G}(U)$.
- `Papers.arxiv_2012_05171.isGermExtensible_iff`,
  `Papers.arxiv_2012_05171.isGermExtensible_iff'`,
  `Papers.arxiv_2012_05171.germClosureImageIso`,
  `Papers.arxiv_2012_05171.coe_germClosureImageIso_apply`,
  `Papers.arxiv_2012_05171.coe_germClosureImageIso_symm_apply`,
  `Papers.arxiv_2012_05171.germClosureImage_bijective_and_inv`: characterization of germ
  extensibility via strict join inequalities on $\mathrm{Grm}(U)$ and the order isomorphism
  $G(U) \simeq \overline{G}(U)$.
- `Papers.arxiv_2012_05171.germExtensibleBase`,
  `Papers.arxiv_2012_05171.germExtensibleBase_unique`,
  `Papers.arxiv_2012_05171.germExtensibleBase_spec`,
  `Papers.arxiv_2012_05171.germExtensibleBase_eq_and_spec`,
  `Papers.arxiv_2012_05171.existsUnique_isGermExtensible_subset`,
  `Papers.arxiv_2012_05171.existsUnique_germExtensible_between`,
  `Papers.arxiv_2012_05171.existsUnique_germExtensible_between_of_nonempty`,
  `Papers.arxiv_2012_05171.powerSet_interval_disjoint`,
  `Papers.arxiv_2012_05171.powerSet_interval_partition`: existence, uniqueness, and explicit
  formula for the germ extensible base $U \subseteq S \subseteq \overline{G}(U)$, and the interval
  partition $\mathcal{P}(T) = \bigsqcup_U [U, \overline{G}(U)]$.

## Source correspondence

- `main.tex` (Section 3, `arXiv:2012.05171v1`):
  - : `Papers.arxiv_2012_05171.germJoinMap`,
    `Papers.arxiv_2012_05171.IsGermExtensible`,
    `Papers.arxiv_2012_05171.germClosureImage`,
    `Papers.arxiv_2012_05171.germJoinMapOfNonempty`,
    `Papers.arxiv_2012_05171.IsGermExtensibleOfNonempty`,
    `Papers.arxiv_2012_05171.germClosureImageOfNonempty`
  - : `Papers.arxiv_2012_05171.isGermExtensible_iff`,
    `Papers.arxiv_2012_05171.isGermExtensible_iff'`,
    `Papers.arxiv_2012_05171.germClosureImageIso`,
    `Papers.arxiv_2012_05171.coe_germClosureImageIso_apply`,
    `Papers.arxiv_2012_05171.coe_germClosureImageIso_symm_apply`,
    `Papers.arxiv_2012_05171.germClosureImage_bijective_and_inv`
  - : `Papers.arxiv_2012_05171.germExtensibleBase`,
    `Papers.arxiv_2012_05171.germExtensibleBase_unique`,
    `Papers.arxiv_2012_05171.germExtensibleBase_spec`,
    `Papers.arxiv_2012_05171.germExtensibleBase_eq_and_spec`,
    `Papers.arxiv_2012_05171.existsUnique_isGermExtensible_subset`,
    `Papers.arxiv_2012_05171.existsUnique_germExtensible_between`,
    `Papers.arxiv_2012_05171.existsUnique_germExtensible_between_of_nonempty`,
    `Papers.arxiv_2012_05171.powerSet_interval_disjoint`,
    `Papers.arxiv_2012_05171.powerSet_interval_partition`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_05171

open Set

section GermExtensible

variable {T : Type*} [Lattice T] [BoundedOrder T] [Finite T]

/-- The canonical join map `\nu_U : G(U) →o T` sending `s ∈ G(U)` to the supremum of its
elements in `T`. -/
noncomputable def germJoinMap (U : Set T) : GermClosure U →o T where
  toFun s := ((s.1 : Set U).toFinite.toFinset).sup Subtype.val
  monotone' _ _ hst := Finset.sup_mono fun _ hu ↦
    (Set.Finite.mem_toFinset _).mpr (hst ((Set.Finite.mem_toFinset _).mp hu))

/-- Definitional unfolding of `germJoinMap`. -/
theorem germJoinMap_def (U : Set T) (s : GermClosure U) :
    germJoinMap U s = ((s.1 : Set U).toFinite.toFinset).sup Subtype.val := by rfl

lemma germJoinMap_apply (U : Set T) (s : GermClosure U) :
    germJoinMap U s = ((s.1 : Set U).toFinite.toFinset).sup Subtype.val := by rfl

@[simp]
lemma germJoinMap_bot (U : Set T) :
    germJoinMap U ⊥ = ⊥ := by
  rw [germJoinMap_apply]
  have hEmpty : ((⊥ : GermClosure U).1 : Set U).toFinite.toFinset = ∅ := by
    ext u
    simp [coe_bot_germClosure]
  rw [hEmpty, Finset.sup_empty]

@[simp]
lemma germJoinMap_germEmbed (U : Set T) (u : U) :
    germJoinMap U (germEmbed U u) = u := by
  rw [germJoinMap_apply]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun v hv ↦ ?_
    rw [Set.Finite.mem_toFinset, SetLike.mem_coe, coe_germEmbed, LowerSet.mem_Iic_iff] at hv
    exact hv
  · refine Finset.le_sup (f := Subtype.val) ?_
    rw [Set.Finite.mem_toFinset, SetLike.mem_coe, coe_germEmbed, LowerSet.mem_Iic_iff]

@[simp]
lemma germJoinMap_Iio (U : Set T) (r : U) (hMem : LowerSet.Iio r ∈ germClosureSet U) :
    germJoinMap U ⟨LowerSet.Iio r, hMem⟩ =
      ({u : U | u < r}.toFinite.toFinset).sup Subtype.val := by rfl

@[simp]
lemma germJoinMap_lowerConeIn (U : Set T) (B : Set U)
    (hMem : lowerConeIn B ∈ germClosureSet U) :
    germJoinMap U ⟨lowerConeIn B, hMem⟩ =
      ({u : U | ∀ b ∈ B, u ≤ b}.toFinite.toFinset).sup Subtype.val := by
  rw [germJoinMap_apply]
  have hSet : ((lowerConeIn B : LowerSet U) : Set U) = {u : U | ∀ b ∈ B, u ≤ b} := by
    ext u
    rw [SetLike.mem_coe, mem_lowerConeIn_iff, Set.mem_ofPred_eq]
  have hFinset : ((lowerConeIn B : LowerSet U) : Set U).toFinite.toFinset =
      {u : U | ∀ b ∈ B, u ≤ b}.toFinite.toFinset := by
    ext u
    simp [hSet]
  rw [hFinset]

lemma germJoinMap_lowerConeIn_le_inf (U : Set T) (B : Set U) :
    germJoinMap U ⟨lowerConeIn B, lowerConeIn_mem_germClosureSet B⟩ ≤
      (B.toFinite.toFinset).inf Subtype.val := by
  rw [germJoinMap_lowerConeIn]
  refine Finset.sup_le fun u hu ↦ Finset.le_inf fun b hb ↦ ?_
  rw [Set.Finite.mem_toFinset] at hu hb
  exact hu b hb

/-- A subset `U` of a finite bounded lattice `T` is germ extensible in `T` if the canonical join
map `germJoinMap U : G(U) → T` is injective. -/
def IsGermExtensible (U : Set T) : Prop :=
  Function.Injective (germJoinMap U)

/-- Definitional unfolding of `IsGermExtensible`. -/
theorem isGermExtensible_def (U : Set T) :
    IsGermExtensible U = Function.Injective (germJoinMap U) := by rfl

/-- Characterization of `IsGermExtensible` as injectivity of `germJoinMap U`. -/
theorem isGermExtensible_iff_injective {U : Set T} :
    IsGermExtensible U ↔ Function.Injective (germJoinMap U) := by rfl

/-- The image `\overline{G}(U) = \nu_U(G(U))` of the germ closure `G(U)` in `T`. -/
noncomputable def germClosureImage (U : Set T) : Set T :=
  Set.range (germJoinMap U)

/-- Definitional unfolding of `germClosureImage`. -/
theorem germClosureImage_def (U : Set T) :
    germClosureImage U = Set.range (germJoinMap U) := by rfl

@[simp, grind =]
lemma mem_germClosureImage_iff {U : Set T} {t : T} :
    t ∈ germClosureImage U ↔ ∃ s : GermClosure U, germJoinMap U s = t := by rfl

private lemma principalLowerIn_germJoinMap_of_forall_lt {U : Set T}
    (hLt : ∀ r : U, IsGerm r →
      (({u : U | u < r}.toFinite.toFinset).sup Subtype.val : T) < r)
    (s : GermClosure U) :
    principalLowerIn U (germJoinMap U s) = s.1 := by
  have hs := s.2
  rw [mem_germClosureSet_iff, mem_germLambdaSet_iff, mem_germHatSet_iff] at hs
  rcases hs with ⟨B, hB⟩ | ⟨r, hr, hrEq⟩
  · set m : T := (B.toFinite.toFinset).inf Subtype.val
    have hm : germJoinMap U s ≤ m := by
      have hsEq : s = ⟨lowerConeIn B, lowerConeIn_mem_germClosureSet B⟩ := Subtype.ext hB
      rw [hsEq]
      exact germJoinMap_lowerConeIn_le_inf U B
    refine SetLike.ext fun v ↦ ?_
    rw [mem_principalLowerIn_iff, hB, mem_lowerConeIn_iff]
    refine ⟨fun hv b hb ↦ ?_, fun hv ↦ Finset.le_sup (f := Subtype.val) ?_⟩
    · exact hv.trans (hm.trans (Finset.inf_le (f := Subtype.val)
        ((Set.Finite.mem_toFinset _).mpr hb)))
    · rw [Set.Finite.mem_toFinset, SetLike.mem_coe, hB, mem_lowerConeIn_iff]
      exact hv
  · have hStrict : germJoinMap U s < (r : T) := by
      have hsEq : s = ⟨LowerSet.Iio r, hrEq ▸ s.2⟩ := Subtype.ext hrEq
      rw [hsEq, germJoinMap_Iio]
      exact hLt r hr
    refine SetLike.ext fun v ↦ ?_
    rw [mem_principalLowerIn_iff, hrEq, LowerSet.mem_Iio_iff]
    refine ⟨fun hv ↦ hv.trans_lt hStrict, fun hv ↦ Finset.le_sup (f := Subtype.val) ?_⟩
    rw [Set.Finite.mem_toFinset, SetLike.mem_coe, hrEq, LowerSet.mem_Iio_iff]
    exact hv

/-- Characterization of germ extensibility: `U ⊆ T` is germ extensible in `T` if and only if
every germ `r` of `U` strictly dominates the join in `T` of `{u ∈ U | u < r}`. -/
theorem isGermExtensible_iff {U : Set T} :
    IsGermExtensible U ↔
      ∀ r : U, IsGerm r → (({u : U | u < r}.toFinite.toFinset).sup Subtype.val : T) < r := by
  rw [isGermExtensible_iff_injective]
  refine ⟨fun hU r hr ↦ ?_, fun hLt s₁ s₂ hEq ↦ ?_⟩
  · let s₁ : GermClosure U := ⟨LowerSet.Iio r, Iio_mem_germClosureSet hr⟩
    let s₂ : GermClosure U := germEmbed U r
    have hLe : germJoinMap U s₁ ≤ germJoinMap U s₂ := (germJoinMap U).monotone fun u hu ↦ by
      rw [SetLike.mem_coe, LowerSet.mem_Iio_iff] at hu
      rw [SetLike.mem_coe, coe_germEmbed, LowerSet.mem_Iic_iff]
      exact hu.le
    have hNe : germJoinMap U s₁ ≠ germJoinMap U s₂ := by
      intro hEq
      have hsEq : s₁ = s₂ := hU hEq
      have hrMem : r ∈ s₁.1 := by
        have hVal := congrArg Subtype.val hsEq
        rw [hVal, coe_germEmbed, LowerSet.mem_Iic_iff]
      exact lt_irrefl r (LowerSet.mem_Iio_iff.mp hrMem)
    have hLt' := lt_of_le_of_ne hLe hNe
    simpa [s₁, s₂] using hLt'
  · refine Subtype.ext ?_
    rw [← principalLowerIn_germJoinMap_of_forall_lt hLt s₁,
      ← principalLowerIn_germJoinMap_of_forall_lt hLt s₂, hEq]

/-- Left-inverse characterization of germ extensibility: `U ⊆ T` is germ extensible in `T` if and
only if `t ↦ U_{\le t}` is a left inverse to `germJoinMap U`. -/
theorem isGermExtensible_iff' {U : Set T} :
    IsGermExtensible U ↔
      ∀ s : GermClosure U, principalLowerIn U (germJoinMap U s) = s.1 := by
  refine ⟨fun hU ↦ principalLowerIn_germJoinMap_of_forall_lt (isGermExtensible_iff.mp hU),
    fun hInv ↦ isGermExtensible_iff_injective.mpr fun s₁ s₂ hEq ↦ Subtype.ext ?_⟩
  rw [← hInv s₁, ← hInv s₂, hEq]

lemma principalLowerIn_germJoinMap_eq {U : Set T} (hU : IsGermExtensible U) (s : GermClosure U) :
    principalLowerIn U (germJoinMap U s) = s.1 :=
  isGermExtensible_iff'.mp hU s

lemma principalLowerIn_mem_germClosureSet {U : Set T} (hU : IsGermExtensible U)
    {t : T} (ht : t ∈ germClosureImage U) :
    principalLowerIn U t ∈ germClosureSet U := by
  obtain ⟨s, rfl⟩ := mem_germClosureImage_iff.mp ht
  rw [principalLowerIn_germJoinMap_eq hU s]
  exact s.2

@[simp]
lemma germJoinMap_principalLowerIn {U : Set T} (hU : IsGermExtensible U)
    {t : T} (ht : t ∈ germClosureImage U) :
    germJoinMap U ⟨principalLowerIn U t, principalLowerIn_mem_germClosureSet hU ht⟩ = t := by
  obtain ⟨s, rfl⟩ := mem_germClosureImage_iff.mp ht
  have hsEq : (⟨principalLowerIn U (germJoinMap U s),
      principalLowerIn_mem_germClosureSet hU (mem_germClosureImage_iff.mpr ⟨s, rfl⟩)⟩ :
      GermClosure U) = s :=
    Subtype.ext (principalLowerIn_germJoinMap_eq hU s)
  rw [hsEq]

lemma germJoinMap_le_iff {U : Set T} (hU : IsGermExtensible U) {s₁ s₂ : GermClosure U} :
    germJoinMap U s₁ ≤ germJoinMap U s₂ ↔ s₁ ≤ s₂ := by
  refine ⟨fun hle ↦ ?_, fun hle ↦ (germJoinMap U).monotone hle⟩
  change s₁.1 ≤ s₂.1
  rw [← principalLowerIn_germJoinMap_eq hU s₁, ← principalLowerIn_germJoinMap_eq hU s₂]
  exact principalLowerIn_mono hle

/-- When `U ⊆ T` is germ extensible in `T`, the canonical join map `germJoinMap U` induces an
order isomorphism `G(U) ≃o \overline{G}(U)` with inverse `t ↦ {u ∈ U | u ≤ t}`. -/
noncomputable def germClosureImageIso {U : Set T} (hU : IsGermExtensible U) :
    GermClosure U ≃o germClosureImage U where
  toFun s := ⟨germJoinMap U s, mem_germClosureImage_iff.mpr ⟨s, rfl⟩⟩
  invFun t := ⟨principalLowerIn U (t : T), principalLowerIn_mem_germClosureSet hU t.2⟩
  left_inv s := Subtype.ext (principalLowerIn_germJoinMap_eq hU s)
  right_inv t := Subtype.ext (germJoinMap_principalLowerIn hU t.2)
  map_rel_iff' := germJoinMap_le_iff hU

@[simp]
lemma coe_germClosureImageIso_apply {U : Set T} (hU : IsGermExtensible U) (s : GermClosure U) :
    ((germClosureImageIso hU s : germClosureImage U) : T) = germJoinMap U s := by rfl

@[simp]
lemma coe_germClosureImageIso_symm_apply {U : Set T} (hU : IsGermExtensible U)
    (t : germClosureImage U) :
    ((germClosureImageIso hU).symm t : GermClosure U).1 = principalLowerIn U (t : T) := by rfl

/-- Explicit bijection and two-sided inverse for a germ extensible subset `U` of a finite bounded
lattice `T`: the restriction of `germJoinMap U` to `germClosureImage U` is bijective with
two-sided inverse `t ↦ principalLowerIn U t` (whose underlying set is `{u ∈ U | u ≤ t}`). -/
theorem germClosureImage_bijective_and_inv {U : Set T} (hU : IsGermExtensible U) :
    Function.Bijective (fun s : GermClosure U ↦
        (⟨germJoinMap U s, mem_germClosureImage_iff.mpr ⟨s, rfl⟩⟩ : germClosureImage U)) ∧
      (∀ s : GermClosure U,
        (principalLowerIn U (germJoinMap U s) : Set U) =
          {u : U | (u : T) ≤ germJoinMap U s} ∧
          principalLowerIn U (germJoinMap U s) = s.1) ∧
      (∀ t : germClosureImage U,
        ∃ hs : principalLowerIn U (t : T) ∈ germClosureSet U,
          germJoinMap U ⟨principalLowerIn U (t : T), hs⟩ = (t : T)) :=
  ⟨(germClosureImageIso hU).bijective,
    fun s ↦ ⟨principalLowerIn_def U (germJoinMap U s), principalLowerIn_germJoinMap_eq hU s⟩,
    fun t ↦ ⟨principalLowerIn_mem_germClosureSet hU t.2,
      germJoinMap_principalLowerIn hU t.2⟩⟩

/-- The canonical germ extensible base `U` of a subset `S ⊆ T`, obtained by removing from `S` all
germs `s ∈ \mathrm{Grm}(S)` that equal the join in `T` of `{t ∈ S | t < s}`. -/
noncomputable def germExtensibleBase (S : Set T) : Set T :=
  S \ {x : T | ∃ hx : x ∈ S, IsGerm (⟨x, hx⟩ : S) ∧
    x = ({t : S | t < ⟨x, hx⟩}.toFinite.toFinset).sup Subtype.val}

/-- Definitional unfolding of `germExtensibleBase`. -/
theorem germExtensibleBase_def (S : Set T) :
    germExtensibleBase S =
      S \ {x : T | ∃ hx : x ∈ S, IsGerm (⟨x, hx⟩ : S) ∧
        x = ({t : S | t < ⟨x, hx⟩}.toFinite.toFinset).sup Subtype.val} := by rfl

lemma germExtensibleBase_subset (S : Set T) :
    germExtensibleBase S ⊆ S := by
  rw [germExtensibleBase_def]
  exact Set.sdiff_subset

@[simp, grind =]
lemma mem_germExtensibleBase_iff {S : Set T} {x : T} :
    x ∈ germExtensibleBase S ↔ ∃ hx : x ∈ S, ¬(IsGerm (⟨x, hx⟩ : S) ∧
      x = ({t : S | t < ⟨x, hx⟩}.toFinite.toFinset).sup Subtype.val) := by
  rw [germExtensibleBase_def]
  exact ⟨fun ⟨hxS, hxNot⟩ ↦ ⟨hxS, fun h ↦ hxNot ⟨hxS, h⟩⟩,
    fun ⟨hxS, hxNot⟩ ↦ ⟨hxS, fun ⟨_, h⟩ ↦ hxNot h⟩⟩

private lemma isGermExtension_germExtensibleBase (S : Set T) :
    IsGermExtension {x : S | (x : T) ∈ germExtensibleBase S} := by
  rw [isGermExtension_iff]
  intro s
  by_cases hs : (s : T) ∈ germExtensibleBase S
  · exact Or.inl hs
  · refine Or.inr ?_
    by_contra hsGerm
    exact hs (mem_germExtensibleBase_iff.mpr ⟨s.2, fun h ↦ hsGerm h.1⟩)

private lemma isGermExtensible_germExtensibleBase (S : Set T) :
    IsGermExtensible (germExtensibleBase S) := by
  set V := germExtensibleBase S
  have hVS : V ⊆ S := germExtensibleBase_subset S
  let V_S : Set S := {x : S | (x : T) ∈ V}
  let eV : V ≃o V_S :=
    { toFun := fun w ↦ ⟨⟨w.1, hVS w.2⟩, w.2⟩
      invFun := fun w ↦ ⟨w.1.1, w.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  refine isGermExtensible_iff.mpr fun v hv ↦ ?_
  have hvS : IsGerm (eV v) := (isGerm_orderIso_iff eV).mpr hv
  obtain ⟨_, hDich⟩ :=
    isGerm_or_exists_isGreatest_of_isGermExtension (isGermExtension_germExtensibleBase S) hvS
  let vS : S := ⟨v.1, hVS v.2⟩
  have hvSEq : ((eV v : V_S) : S) = vS := rfl
  rw [hvSEq] at hDich
  rcases hDich with ⟨_, hPair⟩ | ⟨s, hsGreatest, _, _, _⟩
  · have hvNotEq : (v : T) ≠ ({t : S | t < vS}.toFinite.toFinset).sup Subtype.val := by
      have hvProp := (mem_germExtensibleBase_iff.mp v.2).2
      exact fun hEq ↦ hvProp ⟨isGerm_iff.mpr ⟨_, hPair⟩, hEq⟩
    have hvLe : ({t : S | t < vS}.toFinite.toFinset).sup Subtype.val ≤ (v : T) := by
      refine Finset.sup_le fun t ht ↦ ?_
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ht
      exact ht.le
    have hvLt : ({t : S | t < vS}.toFinite.toFinset).sup Subtype.val < (v : T) :=
      lt_of_le_of_ne hvLe hvNotEq.symm
    refine lt_of_le_of_lt ?_ hvLt
    refine Finset.sup_le fun w hw ↦ ?_
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hw
    exact Finset.le_sup (f := (Subtype.val : S → T)) (b := ⟨w.1, hVS w.2⟩)
      ((Set.Finite.mem_toFinset _).mpr hw)
  · have hsLt : (s : T) < (v : T) := hsGreatest.1
    refine lt_of_le_of_lt ?_ hsLt
    refine Finset.sup_le fun w hw ↦ ?_
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hw
    exact hsGreatest.2 (show (⟨w.1, hVS w.2⟩ : S) ∈ Set.Iio vS from hw)

private lemma subset_germClosureImage_germExtensibleBase (S : Set T) :
    S ⊆ germClosureImage (germExtensibleBase S) := by
  set V := germExtensibleBase S
  have hVS : V ⊆ S := germExtensibleBase_subset S
  let f : V ↪o S :=
    ⟨⟨fun v ↦ ⟨v.1, hVS v.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩, Iff.rfl⟩
  have hExtRange : IsGermExtension (Set.range f) := by
    have hEq : Set.range f = {x : S | (x : T) ∈ V} := by
      ext x
      exact ⟨fun ⟨v, hv⟩ ↦ hv ▸ v.2, fun hx ↦ ⟨⟨x.1, hx⟩, rfl⟩⟩
    rw [hEq]
    exact isGermExtension_germExtensibleBase S
  let j := germExtensionMap f hExtRange
  have hjEq : ∀ x : S, germJoinMap V (j x) = (x : T) := by
    intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      refine le_antisymm ?_ ?_
      · rw [germJoinMap_apply]
        refine Finset.sup_le fun v hv ↦ ?_
        rw [Set.Finite.mem_toFinset, coe_germExtensionMap_apply, Set.mem_ofPred_eq] at hv
        exact hv
      · by_cases hxV : (x : T) ∈ V
        · let v : V := ⟨x.1, hxV⟩
          have hjx : j x = germEmbed V v :=
            germExtensionMap_apply_eq f hExtRange v
          rw [hjx, germJoinMap_germEmbed]
        · have hxSup : (x : T) = ({t : S | t < x}.toFinite.toFinset).sup Subtype.val := by
            by_contra hNe
            exact hxV (mem_germExtensibleBase_iff.mpr ⟨x.2, fun h ↦ hNe h.2⟩)
          rw [hxSup]
          refine Finset.sup_le fun t ht ↦ ?_
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ht
          rw [← ih t ht]
          exact (germJoinMap V).monotone (j.monotone ht.le)
  intro x hx
  exact mem_germClosureImage_iff.mpr ⟨j ⟨x, hx⟩, hjEq ⟨x, hx⟩⟩

private lemma isGermExtension_of_subset_germClosureImage {U S : Set T}
    (hU : IsGermExtensible U) (hUS : U ⊆ S) (hSU : S ⊆ germClosureImage U) :
    IsGermExtension {x : S | (x : T) ∈ U} := by
  let φ := germClosureImageIso hU
  let S' : Set (GermClosure U) := {y : GermClosure U | germJoinMap U y ∈ S}
  have hBaseS' : germBase U ⊆ S' := by
    intro y hy
    obtain ⟨u, rfl⟩ := mem_germBase_iff.mp hy
    change germJoinMap U (germEmbed U u) ∈ S
    rw [germJoinMap_germEmbed]
    exact hUS u.2
  have hExtS' := isGermExtension_germBase_of_subset hBaseS'
  let eS : S ≃o S' :=
    { toFun := fun x ↦ ⟨φ.symm ⟨x.1, hSU x.2⟩, by
        change germJoinMap U (φ.symm ⟨x.1, hSU x.2⟩) ∈ S
        have hEq : (φ.symm ⟨x.1, hSU x.2⟩ : GermClosure U) =
            ⟨principalLowerIn U x.1, principalLowerIn_mem_germClosureSet hU (hSU x.2)⟩ :=
          Subtype.ext (coe_germClosureImageIso_symm_apply hU ⟨x.1, hSU x.2⟩)
        rw [hEq, germJoinMap_principalLowerIn hU (hSU x.2)]
        exact x.2⟩
      invFun := fun y ↦ ⟨germJoinMap U y.1, y.2⟩
      left_inv := fun x ↦ Subtype.ext (by
        have hEq : (φ.symm ⟨x.1, hSU x.2⟩ : GermClosure U) =
            ⟨principalLowerIn U x.1, principalLowerIn_mem_germClosureSet hU (hSU x.2)⟩ :=
          Subtype.ext (coe_germClosureImageIso_symm_apply hU ⟨x.1, hSU x.2⟩)
        change germJoinMap U (φ.symm ⟨x.1, hSU x.2⟩) = x.1
        rw [hEq, germJoinMap_principalLowerIn hU (hSU x.2)])
      right_inv := fun y ↦ Subtype.ext (Subtype.ext (by
        change (φ.symm ⟨germJoinMap U y.1, hSU y.2⟩).1 = y.1.1
        rw [coe_germClosureImageIso_symm_apply, principalLowerIn_germJoinMap_eq hU y.1]))
      map_rel_iff' := fun {x₁ x₂} ↦ by
        change φ.symm ⟨x₁.1, hSU x₁.2⟩ ≤ φ.symm ⟨x₂.1, hSU x₂.2⟩ ↔ (x₁ : T) ≤ (x₂ : T)
        rw [(φ.symm).le_iff_le]
        rfl }
  rw [isGermExtension_iff]
  intro x
  by_cases hxU : (x : T) ∈ U
  · exact Or.inl hxU
  · refine Or.inr ?_
    have hxNotBase : (eS x : GermClosure U) ∉ germBase U := by
      intro hxMem
      obtain ⟨u, huEq⟩ := mem_germBase_iff.mp hxMem
      have hxEq : (x : T) = u.1 := by
        calc (x : T) = germJoinMap U (eS x).1 := by
              have h := congrArg Subtype.val (eS.left_inv x)
              exact h.symm
          _ = germJoinMap U (germEmbed U u) := by rw [← huEq]
          _ = u.1 := germJoinMap_germEmbed U u
      exact hxU (hxEq ▸ u.2)
    exact (isGerm_orderIso_iff eS).mp
      ((isGermExtension_iff.mp hExtS' (eS x)).resolve_left hxNotBase)

private lemma subset_germExtensibleBase {U S : Set T}
    (hU : IsGermExtensible U) (hUS : U ⊆ S) (hSU : S ⊆ germClosureImage U) :
    U ⊆ germExtensibleBase S := by
  have hExtUS := isGermExtension_of_subset_germClosureImage hU hUS hSU
  let U_S : Set S := {x : S | (x : T) ∈ U}
  let eU : U ≃o U_S :=
    { toFun := fun u ↦ ⟨⟨u.1, hUS u.2⟩, u.2⟩
      invFun := fun u ↦ ⟨u.1.1, u.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  intro x hxU
  refine mem_germExtensibleBase_iff.mpr ⟨hUS hxU, fun ⟨hxGermS, hxEq⟩ ↦ ?_⟩
  have hxGermUS : IsGerm (⟨⟨x, hUS hxU⟩, hxU⟩ : U_S) :=
    isGerm_of_isGerm_subtype hExtUS (show (⟨x, hUS hxU⟩ : S) ∈ U_S from hxU) hxGermS
  have hxGermU : IsGerm (⟨x, hxU⟩ : U) :=
    (isGerm_orderIso_iff eU).mp hxGermUS
  have hLtU : (({u : U | u < ⟨x, hxU⟩}.toFinite.toFinset).sup Subtype.val : T) < x :=
    isGermExtensible_iff.mp hU ⟨x, hxU⟩ hxGermU
  have hLeS : ({t : S | t < ⟨x, hUS hxU⟩}.toFinite.toFinset).sup Subtype.val ≤
      (({u : U | u < ⟨x, hxU⟩}.toFinite.toFinset).sup Subtype.val : T) := by
    refine Finset.sup_le fun t ht ↦ ?_
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ht
    have htImg := hSU t.2
    rw [← germJoinMap_principalLowerIn hU htImg, germJoinMap_apply]
    refine Finset.sup_le fun u hu ↦ ?_
    rw [Set.Finite.mem_toFinset, SetLike.mem_coe, mem_principalLowerIn_iff] at hu
    have huLt : u < ⟨x, hxU⟩ := hu.trans_lt ht
    refine Finset.le_sup (f := Subtype.val) ?_
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact huLt
  exact not_lt_of_ge (le_trans (le_of_eq hxEq) hLeS) hLtU

/-- Uniqueness of the germ extensible base `U` satisfying `U ⊆ S ⊆ \overline{G}(U)`. -/
theorem germExtensibleBase_unique {S U : Set T}
    (hU : IsGermExtensible U) (hUS : U ⊆ S) (hSU : S ⊆ germClosureImage U) :
    U = germExtensibleBase S := by
  set V := germExtensibleBase S
  have hUV : U ⊆ V := subset_germExtensibleBase hU hUS hSU
  have hVS : V ⊆ S := germExtensibleBase_subset S
  have hExtUV := isGermExtension_of_subset_germClosureImage hU hUV (hVS.trans hSU)
  refine Set.Subset.antisymm hUV fun v hvV ↦ ?_
  by_contra hvU
  have hvGermV : IsGerm (⟨v, hvV⟩ : V) :=
    (isGermExtension_iff.mp hExtUV ⟨v, hvV⟩).resolve_left hvU
  have hLtV : (({w : V | w < ⟨v, hvV⟩}.toFinite.toFinset).sup Subtype.val : T) < v :=
    isGermExtensible_iff.mp (isGermExtensible_germExtensibleBase S) ⟨v, hvV⟩ hvGermV
  obtain ⟨s, hsEq⟩ := mem_germClosureImage_iff.mp (hSU (hVS hvV))
  have hvLe : v ≤ (({w : V | w < ⟨v, hvV⟩}.toFinite.toFinset).sup Subtype.val : T) := by
    calc v = germJoinMap U s := hsEq.symm
      _ = ((s.1 : Set U).toFinite.toFinset).sup Subtype.val := germJoinMap_apply U s
      _ ≤ (({w : V | w < ⟨v, hvV⟩}.toFinite.toFinset).sup Subtype.val : T) := by
        refine Finset.sup_le fun u hu ↦ ?_
        rw [Set.Finite.mem_toFinset, SetLike.mem_coe] at hu
        have huvLe : (u : T) ≤ v := by
          rw [← hsEq, germJoinMap_apply]
          exact Finset.le_sup (f := Subtype.val) ((Set.Finite.mem_toFinset _).mpr hu)
        have huvNe : (⟨u.1, hUV u.2⟩ : V) ≠ ⟨v, hvV⟩ :=
          fun hEq ↦ hvU (Subtype.mk.inj hEq ▸ u.2)
        have huvLt : (⟨u.1, hUV u.2⟩ : V) < ⟨v, hvV⟩ := lt_of_le_of_ne huvLe huvNe
        exact Finset.le_sup (f := (Subtype.val : V → T)) (b := ⟨u.1, hUV u.2⟩)
          ((Set.Finite.mem_toFinset _).mpr huvLt)
  exact not_lt_of_ge hvLe hLtV

/-- Specification of `germExtensibleBase`: for every `S ⊆ T`, `germExtensibleBase S` is germ
extensible in `T` and satisfies `germExtensibleBase S ⊆ S ⊆ \overline{G}(germExtensibleBase S)`. -/
theorem germExtensibleBase_spec (S : Set T) :
    IsGermExtensible (germExtensibleBase S) ∧
      germExtensibleBase S ⊆ S ∧
      S ⊆ germClosureImage (germExtensibleBase S) :=
  ⟨isGermExtensible_germExtensibleBase S, germExtensibleBase_subset S,
    subset_germClosureImage_germExtensibleBase S⟩

/-- Explicit formula and specification for the unique germ extensible base `U` of `S ⊆ T`:
`U = S \ {s ∈ \mathrm{Grm}(S) | s = \bigvee_{t ∈ S, t < s} t}`, `U` is germ extensible in `T`,
and `U ⊆ S ⊆ \overline{G}(U)`. -/
theorem germExtensibleBase_eq_and_spec (S : Set T) :
    germExtensibleBase S =
        S \ (Subtype.val '' {s ∈ germSet S |
          (s : T) = ({t : S | t < s}.toFinite.toFinset).sup Subtype.val}) ∧
      germExtensibleBase S =
        S \ {x : T | ∃ hx : x ∈ S, (⟨x, hx⟩ : S) ∈ germSet S ∧
          x = ({t : S | t < ⟨x, hx⟩}.toFinite.toFinset).sup Subtype.val} ∧
      IsGermExtensible (germExtensibleBase S) ∧
      germExtensibleBase S ⊆ S ∧
      S ⊆ germClosureImage (germExtensibleBase S) := by
  have hEq1 : germExtensibleBase S =
      S \ (Subtype.val '' {s ∈ germSet S |
        (s : T) = ({t : S | t < s}.toFinite.toFinset).sup Subtype.val}) := by
    rw [germExtensibleBase_def]
    congr 1
    ext x
    simp only [Set.mem_image, mem_germSet_iff, Subtype.exists]
    refine ⟨fun ⟨hx, hg, heq⟩ ↦ ⟨x, hx, ⟨hg, heq⟩, rfl⟩, ?_⟩
    rintro ⟨y, hy, ⟨hg, heq⟩, rfl⟩
    exact ⟨hy, hg, heq⟩
  have hEq2 : germExtensibleBase S =
      S \ {x : T | ∃ hx : x ∈ S, (⟨x, hx⟩ : S) ∈ germSet S ∧
        x = ({t : S | t < ⟨x, hx⟩}.toFinite.toFinset).sup Subtype.val} := by
    rw [germExtensibleBase_def]
    simp only [mem_germSet_iff]
  exact ⟨hEq1, hEq2, germExtensibleBase_spec S⟩

/-- Interval partition of the power set of a finite bounded lattice: for every `S ⊆ T`, there
exists a unique germ extensible subset `U` of `T` such that `U ⊆ S ⊆ \overline{G}(U)`. -/
theorem existsUnique_isGermExtensible_subset (S : Set T) :
    ∃! U : Set T, IsGermExtensible U ∧ U ⊆ S ∧ S ⊆ germClosureImage U :=
  ⟨germExtensibleBase S, germExtensibleBase_spec S,
    fun _ ⟨hU, hUS, hSU⟩ ↦ germExtensibleBase_unique hU hUS hSU⟩

/-- Alias for `existsUnique_isGermExtensible_subset` matching Section 3 nomenclature. -/
theorem existsUnique_germExtensible_between (S : Set T) :
    ∃! U : Set T, IsGermExtensible U ∧ U ⊆ S ∧ S ⊆ germClosureImage U :=
  existsUnique_isGermExtensible_subset S

/-- Distinct germ extensible subsets `U₁ ≠ U₂` of a finite bounded lattice `T` have disjoint
intervals `[U₁, \overline{G}(U₁)]` and `[U₂, \overline{G}(U₂)]`. -/
theorem powerSet_interval_disjoint {U₁ U₂ : Set T}
    (hU₁ : IsGermExtensible U₁) (hU₂ : IsGermExtensible U₂) (hne : U₁ ≠ U₂) :
    Disjoint (Set.Icc U₁ (germClosureImage U₁)) (Set.Icc U₂ (germClosureImage U₂)) := by
  rw [Set.disjoint_left]
  intro S hS₁ hS₂
  have hBase₁ : U₁ = germExtensibleBase S := germExtensibleBase_unique hU₁ hS₁.1 hS₁.2
  have hBase₂ : U₂ = germExtensibleBase S := germExtensibleBase_unique hU₂ hS₂.1 hS₂.2
  exact hne (hBase₁.trans hBase₂.symm)

end GermExtensible

/-- Interval partition of the power set of a finite bounded lattice `T`: the intervals
`[U, \overline{G}(U)]` indexed by germ extensible subsets `U` of `T` are pairwise disjoint and
cover `Set.univ : Set (Set T)`. -/
theorem powerSet_interval_partition (T : Type*) [Lattice T] [BoundedOrder T] [Finite T] :
    (Pairwise fun U₁ U₂ : {U : Set T // IsGermExtensible U} ↦
      Disjoint (Set.Icc U₁.1 (germClosureImage U₁.1))
        (Set.Icc U₂.1 (germClosureImage U₂.1))) ∧
      (⋃ U : {U : Set T // IsGermExtensible U},
        Set.Icc U.1 (germClosureImage U.1)) = Set.univ := by
  refine ⟨fun U₁ U₂ hne ↦ ?_, ?_⟩
  · exact powerSet_interval_disjoint U₁.2 U₂.2 (fun hEq ↦ hne (Subtype.ext hEq))
  · refine Set.eq_univ_iff_forall.mpr fun S ↦ Set.mem_iUnion.mpr ?_
    obtain ⟨hExt, hUS, hSU⟩ := germExtensibleBase_spec S
    exact ⟨⟨germExtensibleBase S, hExt⟩, hUS, hSU⟩

section NonemptyFiniteLatticeBridges

private lemma exists_boundedOrder (T : Type*) [Lattice T] [Finite T] [Nonempty T] :
    Nonempty (BoundedOrder T) := by
  obtain ⟨topVal, _, hTopMax⟩ :=
    wellFounded_gt.has_min (Set.univ : Set T) Set.univ_nonempty
  obtain ⟨botVal, _, hBotMin⟩ :=
    wellFounded_lt.has_min (Set.univ : Set T) Set.univ_nonempty
  refine ⟨{
    top := topVal
    le_top := fun x ↦ by
      have hlt : ¬ topVal < topVal ⊔ x := fun h ↦ hTopMax (topVal ⊔ x) trivial h
      exact (eq_of_le_of_not_lt le_sup_left hlt) ▸ le_sup_right
    bot := botVal
    bot_le := fun x ↦ by
      have hlt : ¬ botVal ⊓ x < botVal := fun h ↦ hBotMin (botVal ⊓ x) trivial h
      exact (eq_of_le_of_not_lt inf_le_left hlt) ▸ inf_le_right
  }⟩

private lemma boundedOrder_eq_of_lattice {T : Type*} [PartialOrder T] :
    ∀ b₁ b₂ : BoundedOrder T, b₁ = b₂
  | { top := t₁, le_top := ht₁, bot := bt₁, bot_le := hbt₁ },
    { top := t₂, le_top := ht₂, bot := bt₂, bot_le := hbt₂ } => by
    have hT : t₁ = t₂ := le_antisymm (ht₂ t₁) (ht₁ t₂)
    have hB : bt₁ = bt₂ := le_antisymm (hbt₁ bt₂) (hbt₂ bt₁)
    subst hT hB
    rfl

/-- Canonical join map `\nu_U : G(U) →o T` on any nonempty finite lattice `T` without an
explicit `BoundedOrder` binder. -/
noncomputable def germJoinMapOfNonempty (T : Type*) [Lattice T] [Finite T] [Nonempty T]
    (U : Set T) : GermClosure U →o T :=
  @germJoinMap T _ (Classical.choice (exists_boundedOrder T)) _ U

/-- Germ extensibility of `U ⊆ T` on any nonempty finite lattice `T` without an explicit
`BoundedOrder` binder. -/
def IsGermExtensibleOfNonempty {T : Type*} [Lattice T] [Finite T] [Nonempty T]
    (U : Set T) : Prop :=
  Function.Injective (germJoinMapOfNonempty T U)

/-- Image `\overline{G}(U)` of the germ closure in any nonempty finite lattice `T` without an
explicit `BoundedOrder` binder. -/
noncomputable def germClosureImageOfNonempty {T : Type*} [Lattice T] [Finite T] [Nonempty T]
    (U : Set T) : Set T :=
  Set.range (germJoinMapOfNonempty T U)

lemma germJoinMapOfNonempty_eq
    {T : Type*} [Lattice T] [BoundedOrder T] [Finite T] (U : Set T) :
    germJoinMapOfNonempty T U = germJoinMap U := by
  unfold germJoinMapOfNonempty
  congr 1
  exact boundedOrder_eq_of_lattice _ _

lemma isGermExtensibleOfNonempty_iff
    {T : Type*} [Lattice T] [BoundedOrder T] [Finite T] (U : Set T) :
    IsGermExtensibleOfNonempty U ↔ IsGermExtensible U := by
  unfold IsGermExtensibleOfNonempty
  rw [germJoinMapOfNonempty_eq, isGermExtensible_iff_injective]

lemma germClosureImageOfNonempty_eq
    {T : Type*} [Lattice T] [BoundedOrder T] [Finite T] (U : Set T) :
    germClosureImageOfNonempty U = germClosureImage U := by
  unfold germClosureImageOfNonempty
  rw [germJoinMapOfNonempty_eq, germClosureImage_def]

/-- Existence and uniqueness of the germ extensible base `U` with `U ⊆ S ⊆ \overline{G}(U)` for
any nonempty finite lattice `T` without an explicit `BoundedOrder` binder. -/
theorem existsUnique_germExtensible_between_of_nonempty
    {T : Type*} [Lattice T] [Finite T] [Nonempty T] (S : Set T) :
    ∃! U : Set T,
      IsGermExtensibleOfNonempty U ∧ U ⊆ S ∧ S ⊆ germClosureImageOfNonempty U := by
  let _ : BoundedOrder T := Classical.choice (exists_boundedOrder T)
  simp only [isGermExtensibleOfNonempty_iff, germClosureImageOfNonempty_eq]
  exact existsUnique_isGermExtensible_subset S

end NonemptyFiniteLatticeBridges

end Papers.arxiv_2012_05171
