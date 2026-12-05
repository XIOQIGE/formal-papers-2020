module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatyana Ivanova, "Contact
   join-semilattices", arXiv:2012.00148, https://arxiv.org/abs/2012.00148, DOI:
   https://doi.org/10.1007/s11225-022-09994-1. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_00148.CjsRepresentation

/-!
# Representation Theorems for Distributive Contact Join-Semilattices

This module develops Section 6 of Ivanova (2022):

1. Construction of abstract points from prime ideals (`AbstractPoint.ofPrimeIdeal`), abstract-point
   inclusions inside clans (`AbstractPoint.exists_mem_subset_clan`), and clan decomposition as a
   union of pairwise-contact abstract points (`AbstractPoint.exists_set_sUnion_eq_of_clan`).
2. Pairwise contact of elements in an abstract point (`AbstractPoint.contact_of_mem`) and the
   canonical injection `AbstractPoint.toContactClan` viewing every abstract point as a clan.
3. Abstract-point separation lemmas: both via clans (`AbstractPoint.exists_mem_notMem`) and directly
   via Grätzer's prime ideal separation theorem (`AbstractPoint.exists_mem_notMem_direct`).
4. Relational contact `AbstractPoint.contactRel` on `AbstractPoint B`, the canonical embedding
   `AbstractPoint.setEmbedding : B → Set (AbstractPoint B)`, both clan-based and direct proofs of
   contact preservation (`AbstractPoint.setEmbedding_contact_iff` and
   `AbstractPoint.setEmbedding_contact_iff_direct`), and relational representation theorems
   (unconditional `exists_rel_dcjs_embedding`, sharp `[Nontrivial B]`
   `exists_nonempty_rel_dcjs_embedding`, plus `PUnit` boundary counterexample).
5. Topological representation theorem: every DCJS embeds into `TopologicalSpace.RegularCloseds X`
   for a compact, semiregular, $T_0$ space `X`, together with an intended-domain witness on
   `TopologicalSpace.RegularCloseds ℝ`.

## Main declarations

- `AbstractPoint.ofPrimeIdeal`, `AbstractPoint.mem_ofPrimeIdeal`,
  `AbstractPoint.ofPrimeIdeal_injective`
- `AbstractPoint.exists_mem_subset_clan`, `AbstractPoint.clan_eq_biUnion_abstractPoints`,
  `AbstractPoint.exists_set_sUnion_eq_of_clan`
- `AbstractPoint.contact_of_mem`, `AbstractPoint.toContactClan`,
  `AbstractPoint.toContactClan_injective`
- `AbstractPoint.exists_mem_notMem`, `AbstractPoint.exists_mem_notMem_direct`,
  `AbstractPoint.nonempty_iff_nontrivial`
- `AbstractPoint.contactRel`, `AbstractPoint.contactRel_refl`, `AbstractPoint.contactRel_symm`,
  `AbstractPoint.setEmbedding`, `AbstractPoint.setEmbedding_injective`,
  `AbstractPoint.setEmbedding_contact_iff`, `AbstractPoint.setEmbedding_contact_iff_direct`
- `IsDistribContactJoinSemilattice.exists_rel_dcjs_embedding`,
  `IsDistribContactJoinSemilattice.exists_nonempty_rel_dcjs_embedding`,
  `IsDistribContactJoinSemilattice.punit_not_exists_nonempty_rel_embedding`,
  `IsDistribContactJoinSemilattice.exists_compact_semiregular_t0_dcjs_embedding`,
  `regularCloseds_dcjs_real_embedding_witness`

## Source correspondence

From Ivanova (2022), *Contact join-semilattices* (`arXiv:2012.00148`), Section 6:
- Definition 6.1: `AbstractPoint` from `Defs`.
- Lemma 6.2: `AbstractPoint.ofPrimeIdeal` (generalized to any prime ideal `P : Order.Ideal B`,
  since `⊥ ∈ P` and `⊤ ∉ P` follow automatically from `Order.Ideal.IsPrime`).
- Lemma 6.3: `AbstractPoint.exists_mem_subset_clan`.
- Lemma 6.4: `AbstractPoint.exists_set_sUnion_eq_of_clan`.
- Lemma 6.5: `AbstractPoint.contact_of_mem`.
- Corollary 6.6: `AbstractPoint.toContactClan`.
- Lemma 6.7 (and Second proof): `AbstractPoint.exists_mem_notMem`,
  `AbstractPoint.exists_mem_notMem_direct`.
- Theorem 6.8 (and Second proof): `IsDistribContactJoinSemilattice.exists_rel_dcjs_embedding`,
  `IsDistribContactJoinSemilattice.exists_nonempty_rel_dcjs_embedding`,
  `AbstractPoint.setEmbedding_contact_iff_direct`.
- Theorem 6.9: `IsDistribContactJoinSemilattice.exists_compact_semiregular_t0_dcjs_embedding`.

## Formalization Notes

- Theorem 6.8: when `0 = 1` in `B` (`PUnit`), `AbstractPoint B` is empty and no bounded
  join-semilattice injection maps `B` into `Set W` for any nonempty `W`
  (`punit_not_exists_nonempty_rel_embedding`). Without `Nonempty W`, `exists_rel_dcjs_embedding`
  holds unconditionally; under `[Nontrivial B]`, `exists_nonempty_rel_dcjs_embedding` provides a
  nonempty relational frame `(W, R)`.
-/

@[expose] public section

namespace Papers.arxiv_2012_00148

universe u

/-! ### Prime Ideals, Clan Decomposition, and Abstract Points -/

namespace AbstractPoint

section PrimeIdealBridge

variable {B : Type*} [SemilatticeSup B] [BoundedOrder B]

/-- The complement `(P : Set B)ᶜ` of a prime ideal `P : Order.Ideal B` is an `AbstractPoint B`
(since `⊥ ∈ P` and primality `(P : Set B) ≠ Set.univ` implies `⊤ ∉ P`). -/
def ofPrimeIdeal (P : Order.Ideal B) (hP : P.IsPrime) : AbstractPoint B where
  carrier := (P : Set B)ᶜ
  top_mem' htop :=
    (Order.Ideal.isPrime_iff_ne_univ_and_compl_directed.mp hP).1
      (Set.eq_univ_of_forall fun x ↦ P.lower le_top htop)
  bot_notMem' hbot := hbot P.bot_mem
  mem_of_le' _ _ hx hxy :=
    (Order.isPFilter_iff_mem_of_le.mp
      (Order.Ideal.isPrime_iff_compl_isPFilter.mp hP).2).2.1 hx hxy
  exists_le_mem' _ _ hx hy :=
    (Order.isPFilter_iff_mem_of_le.mp
      (Order.Ideal.isPrime_iff_compl_isPFilter.mp hP).2).2.2 hx hy
  mem_or_mem_of_sup_mem' x y hxy := by
    by_contra hnone
    rw [not_or] at hnone
    have hx : x ∈ P := not_not.mp hnone.1
    have hy : y ∈ P := not_not.mp hnone.2
    exact hxy (P.sup_mem hx hy)

/-- Definitional unfolding of `AbstractPoint.ofPrimeIdeal`. -/
lemma ofPrimeIdeal_def (P : Order.Ideal B) (hP : P.IsPrime) :
    (ofPrimeIdeal P hP : Set B) = (P : Set B)ᶜ := rfl

/-- Membership characterization for `AbstractPoint.ofPrimeIdeal`. -/
@[simp, grind =]
lemma mem_ofPrimeIdeal {P : Order.Ideal B} {hP : P.IsPrime} {x : B} :
    x ∈ ofPrimeIdeal P hP ↔ x ∉ P := Iff.rfl

/-- `AbstractPoint.ofPrimeIdeal` is injective on prime ideals. -/
theorem ofPrimeIdeal_injective :
    Function.Injective (fun P : {P : Order.Ideal B // P.IsPrime} ↦ ofPrimeIdeal P.1 P.2) := by
  rintro ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩ h
  apply Subtype.ext
  ext x
  dsimp only at h
  have hx : x ∈ ofPrimeIdeal P₁ hP₁ ↔ x ∈ ofPrimeIdeal P₂ hP₂ := by rw [h]
  simpa only [mem_ofPrimeIdeal, SetLike.mem_coe, not_iff_not] using hx

end PrimeIdealBridge

section ClanDecomposition

variable {B : Type*} [SemilatticeSup B] [BoundedOrder B]
variable [IsDistribJoinSemilattice B] [ContactRel B]

/-- Every element `a ∈ Γ` of a clan `Γ : ContactClan B` in a distributive bounded
join-semilattice with contact lies in some abstract point `U ⊆ Γ`. -/
theorem exists_mem_subset_clan (Γ : ContactClan B) {a : B} (ha : a ∈ Γ) :
    ∃ U : AbstractPoint B, a ∈ U ∧ (U : Set B) ⊆ Γ := by
  let F : Order.PFilter B := Order.PFilter.principal a
  let I : Order.Ideal B := Order.Ideal.ofSupIff (Γ : Set B)ᶜ ⟨⊥, Γ.bot_notMem⟩
    (fun {_ _} ↦ (not_congr Γ.sup_mem_iff).trans not_or)
  have hdisj : Disjoint (I : Set B) (F : Set B) := by
    rw [Set.disjoint_left]
    intro x hxI hxF
    have hxnot : x ∉ Γ := hxI
    rw [SetLike.mem_coe, Order.PFilter.mem_principal] at hxF
    exact hxnot (Γ.mem_of_le ha hxF)
  obtain ⟨P, hPprime, hIP, hPF⟩ := IsDistribJoinSemilattice.exists_prime_ideal_disjoint hdisj
  refine ⟨ofPrimeIdeal P hPprime, ?_, fun x hxU ↦ ?_⟩
  · have haF : a ∈ (F : Set B) := Order.PFilter.mem_principal.mpr le_rfl
    exact fun haP ↦ Set.disjoint_left.mp hPF haP haF
  · by_contra hxnot
    exact hxU (hIP ((Order.Ideal.mem_ofSupIff (I := (Γ : Set B)ᶜ) ⟨⊥, Γ.bot_notMem⟩ _).mpr hxnot))

/-- Every clan `Γ : ContactClan B` equals the union of all abstract points contained in `Γ`. -/
theorem clan_eq_biUnion_abstractPoints (Γ : ContactClan B) :
    (Γ : Set B) = ⋃ U ∈ {U : AbstractPoint B | (U : Set B) ⊆ Γ}, (U : Set B) := by
  ext x
  simp only [SetLike.mem_coe, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  refine ⟨fun hx ↦ ?_, fun ⟨U, hUsub, hxU⟩ ↦ hUsub hxU⟩
  obtain ⟨U, hxU, hUsub⟩ := exists_mem_subset_clan Γ hx
  exact ⟨U, hUsub, hxU⟩

/-- Every clan `Γ : ContactClan B` admits a family `S` of abstract points whose union is `Γ` and
such that any elements belonging to abstract points `U, V ∈ S` are in contact. -/
theorem exists_set_sUnion_eq_of_clan (Γ : ContactClan B) :
    ∃ S : Set (AbstractPoint B),
      (Γ : Set B) = (⋃ U ∈ S, (U : Set B)) ∧
        ∀ U ∈ S, ∀ V ∈ S, ∀ x ∈ U, ∀ y ∈ V, ContactRel.contact x y := by
  refine ⟨{U : AbstractPoint B | (U : Set B) ⊆ Γ}, clan_eq_biUnion_abstractPoints Γ, ?_⟩
  intro U hU V hV x hxU y hyV
  exact Γ.contact_of_mem (hU hxU) (hV hyV)

end ClanDecomposition

section AbstractPointClans

variable {B : Type*} [SemilatticeSup B] [BoundedOrder B] [ContactRel B]
variable [IsDistribContactJoinSemilattice B]

/-- Any two elements of an `AbstractPoint B` in a DCJS are in contact. -/
theorem contact_of_mem (U : AbstractPoint B) {x y : B} (hx : x ∈ U) (hy : y ∈ U) :
    ContactRel.contact x y := by
  obtain ⟨z, hzU, hzx, hzy⟩ := U.exists_le_mem hx hy
  have hzne : z ≠ ⊥ := fun hbot ↦ U.bot_notMem (hbot ▸ hzU)
  have hzz := IsDistribContactJoinSemilattice.contact_self hzne
  have hxz : ContactRel.contact x z :=
    IsDistribContactJoinSemilattice.contact_symm
      (IsDistribContactJoinSemilattice.contact_mono_right hzz hzx)
  exact IsDistribContactJoinSemilattice.contact_mono_right hxz hzy

/-- Every abstract point of a DCJS determines a `ContactClan B`. -/
def toContactClan (U : AbstractPoint B) : ContactClan B where
  carrier := (U : Set B)
  top_mem' := U.top_mem
  bot_notMem' := U.bot_notMem
  mem_of_le' _ _ hx hxy := U.mem_of_le hx hxy
  contact_of_mem' _ _ hx hy := contact_of_mem U hx hy
  mem_or_mem_of_sup_mem' _ _ hxy := U.mem_or_mem_of_sup_mem hxy

/-- Membership characterization for `AbstractPoint.toContactClan`. -/
@[simp, grind =]
lemma mem_toContactClan {U : AbstractPoint B} {x : B} :
    x ∈ toContactClan U ↔ x ∈ U := Iff.rfl

/-- `AbstractPoint.toContactClan` is injective. -/
theorem toContactClan_injective :
    Function.Injective (toContactClan (B := B)) := by
  intro U V h
  refine SetLike.ext fun x ↦ ?_
  rw [← mem_toContactClan, h, mem_toContactClan]

end AbstractPointClans

section Separation

/-- In a DCJS `B`, whenever `¬ t ≤ u`, there exists `U : AbstractPoint B` with `t ∈ U` and
`u ∉ U` (proved via CJS clan separation). -/
theorem exists_mem_notMem {B : Type*} [SemilatticeSup B] [BoundedOrder B] [ContactRel B]
    [IsDistribContactJoinSemilattice B] {t u : B} (htu : ¬ t ≤ u) :
    ∃ U : AbstractPoint B, t ∈ U ∧ u ∉ U := by
  obtain ⟨Γ, htΓ, huΓ⟩ := IsContactJoinSemilattice.exists_clan_mem_notMem htu
  obtain ⟨U, htU, hUsub⟩ := exists_mem_subset_clan Γ htΓ
  exact ⟨U, htU, fun huU ↦ huΓ (hUsub huU)⟩

/-- Direct clan-free proof of abstract-point separation in any distributive bounded join-semilattice
`[IsDistribJoinSemilattice B]`: whenever `¬ t ≤ u`, there exists `U : AbstractPoint B` with
`t ∈ U` and `u ∉ U`. -/
theorem exists_mem_notMem_direct {B : Type*} [SemilatticeSup B] [BoundedOrder B]
    [IsDistribJoinSemilattice B] {t u : B} (htu : ¬ t ≤ u) :
    ∃ U : AbstractPoint B, t ∈ U ∧ u ∉ U := by
  let I : Order.Ideal B := Order.Ideal.principal u
  let F : Order.PFilter B := Order.PFilter.principal t
  have hdisj : Disjoint (I : Set B) (F : Set B) := by
    rw [Set.disjoint_left]
    intro x hxI hxF
    rw [SetLike.mem_coe, Order.Ideal.mem_principal] at hxI
    rw [SetLike.mem_coe, Order.PFilter.mem_principal] at hxF
    exact htu (hxF.trans hxI)
  obtain ⟨P, hPprime, hIP, hPF⟩ := IsDistribJoinSemilattice.exists_prime_ideal_disjoint hdisj
  refine ⟨ofPrimeIdeal P hPprime, ?_, ?_⟩
  · exact fun htP ↦ Set.disjoint_left.mp hPF htP (Order.PFilter.mem_principal.mpr le_rfl)
  · simp [hIP (Order.Ideal.mem_principal.mpr le_rfl)]

/-- `AbstractPoint B` is nonempty if and only if the bounded distributive join-semilattice `B`
is nontrivial (`⊥ ≠ ⊤`). -/
theorem nonempty_iff_nontrivial {B : Type*} [SemilatticeSup B] [BoundedOrder B]
    [IsDistribJoinSemilattice B] :
    Nonempty (AbstractPoint B) ↔ Nontrivial B := by
  refine ⟨fun ⟨U⟩ ↦ ⟨⟨⊥, ⊤, fun h ↦ U.bot_notMem (h ▸ U.top_mem)⟩⟩, fun _ ↦ ?_⟩
  have hnot : ¬ (⊤ : B) ≤ (⊥ : B) := fun h ↦ bot_ne_top (le_bot_iff.mp h).symm
  obtain ⟨U, -, -⟩ := exists_mem_notMem_direct hnot
  exact ⟨U⟩

end Separation

/-! ### Canonical Relational Relation and Set Embedding on `AbstractPoint B` -/

section RelationalEmbedding

section ContactRelDef

variable {B : Type u} [SemilatticeSup B] [BoundedOrder B] [ContactRel B]

/-- Relational adjacency on `AbstractPoint B`: `U` and `V` are related iff every element of `U` is
in contact with every element of `V`. -/
def contactRel (U V : AbstractPoint B) : Prop :=
  ∀ a ∈ U, ∀ b ∈ V, ContactRel.contact a b

/-- Definitional unfolding of `AbstractPoint.contactRel`. -/
lemma contactRel_def (U V : AbstractPoint B) :
    contactRel U V = ∀ a ∈ U, ∀ b ∈ V, ContactRel.contact a b := rfl

/-- Characterization of `AbstractPoint.contactRel`. -/
@[simp, grind =]
lemma contactRel_iff {U V : AbstractPoint B} :
    contactRel U V ↔ ∀ a ∈ U, ∀ b ∈ V, ContactRel.contact a b := Iff.rfl

end ContactRelDef

section SetEmbeddingDefs

/-- Canonical embedding `a ↦ {U ∈ AbstractPoint B | a ∈ U}` into sets of abstract points. -/
def setEmbedding (B : Type u) [SemilatticeSup B] [BoundedOrder B] (a : B) :
    Set (AbstractPoint B) :=
  {U | a ∈ U}

variable {B : Type u} [SemilatticeSup B] [BoundedOrder B]

/-- Definitional unfolding of `AbstractPoint.setEmbedding`. -/
lemma setEmbedding_def (a : B) : setEmbedding B a = {U | a ∈ U} := rfl

/-- Membership characterization for `AbstractPoint.setEmbedding`. -/
@[simp, grind =]
lemma mem_setEmbedding {a : B} {U : AbstractPoint B} : U ∈ setEmbedding B a ↔ a ∈ U := Iff.rfl

@[simp]
lemma setEmbedding_bot : setEmbedding B (⊥ : B) = ∅ := by
  ext U; simp

@[simp]
lemma setEmbedding_top : setEmbedding B (⊤ : B) = Set.univ := by
  ext U; simp

@[simp]
lemma setEmbedding_sup (a b : B) :
    setEmbedding B (a ⊔ b) = setEmbedding B a ∪ setEmbedding B b := by
  ext U; simp

variable [IsDistribJoinSemilattice B]

/-- `AbstractPoint.setEmbedding B` is injective. -/
theorem setEmbedding_injective : Function.Injective (setEmbedding B) := by
  intro a b hab
  by_contra hne
  have hnot : ¬ a ≤ b ∨ ¬ b ≤ a := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    exact hne (le_antisymm h.1 h.2)
  rcases hnot with h1 | h2
  · obtain ⟨U, haU, hbU⟩ := exists_mem_notMem_direct h1
    have hb' : U ∈ setEmbedding B b := hab ▸ mem_setEmbedding.mpr haU
    exact hbU (mem_setEmbedding.mp hb')
  · obtain ⟨U, hbU, haU⟩ := exists_mem_notMem_direct h2
    have ha' : U ∈ setEmbedding B a := hab.symm ▸ mem_setEmbedding.mpr hbU
    exact haU (mem_setEmbedding.mp ha')

/-- `AbstractPoint.setEmbedding B` preserves and reflects the partial order. -/
theorem setEmbedding_le_iff {a b : B} :
    setEmbedding B a ≤ setEmbedding B b ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun hab U ha ↦ U.mem_of_le ha hab⟩
  by_contra hnot
  obtain ⟨U, haU, hbU⟩ := exists_mem_notMem_direct hnot
  exact hbU (h haU)

end SetEmbeddingDefs

section ContactPreservation

variable {B : Type u} [SemilatticeSup B] [BoundedOrder B] [ContactRel B]
variable [IsDistribContactJoinSemilattice B]

/-- `AbstractPoint.contactRel` is reflexive on `AbstractPoint B`. -/
theorem contactRel_refl (U : AbstractPoint B) : contactRel U U :=
  fun _ hx _ hy ↦ contact_of_mem U hx hy

/-- `AbstractPoint.contactRel` is symmetric on `AbstractPoint B`. -/
theorem contactRel_symm ⦃U V : AbstractPoint B⦄ (h : contactRel U V) : contactRel V U :=
  fun b hb a ha ↦ IsDistribContactJoinSemilattice.contact_symm (h a ha b hb)

/-- Contact preservation and reflection for `AbstractPoint.setEmbedding B` (proved via CJS clan
separation and `AbstractPoint.exists_set_sUnion_eq_of_clan`). -/
theorem setEmbedding_contact_iff (a b : B) :
    @ContactRel.contact (Set (AbstractPoint B)) (ContactRel.rel contactRel)
      (setEmbedding B a) (setEmbedding B b) ↔ ContactRel.contact a b := by
  refine ⟨?_, ?_⟩
  · rintro ⟨U, haU, V, hbV, hUV⟩
    exact hUV a haU b hbV
  · intro hab
    obtain ⟨Γ, haΓ, hbΓ⟩ := IsContactJoinSemilattice.exists_clan_mem_of_contact hab
    obtain ⟨S, hΓeq, hS⟩ := exists_set_sUnion_eq_of_clan Γ
    have haS : a ∈ ⋃ U ∈ S, (U : Set B) := by rw [← hΓeq]; exact haΓ
    have hbS : b ∈ ⋃ U ∈ S, (U : Set B) := by rw [← hΓeq]; exact hbΓ
    simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop] at haS hbS
    obtain ⟨U, hUS, haU⟩ := haS
    obtain ⟨V, hVS, hbV⟩ := hbS
    exact ⟨U, haU, V, hbV, fun x hxU y hyV ↦ hS U hUS V hVS x hxU y hyV⟩

private lemma dcjs_contact_sup_left_iff {a b c : B} :
    ContactRel.contact (a ⊔ b) c ↔ ContactRel.contact a c ∨ ContactRel.contact b c := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases IsDistribContactJoinSemilattice.contact_sup_right
        (IsDistribContactJoinSemilattice.contact_symm h) with h1 | h2
    · exact Or.inl (IsDistribContactJoinSemilattice.contact_symm h1)
    · exact Or.inr (IsDistribContactJoinSemilattice.contact_symm h2)
  · rcases h with h1 | h2
    · exact IsDistribContactJoinSemilattice.contact_symm
        (IsDistribContactJoinSemilattice.contact_mono_right
          (IsDistribContactJoinSemilattice.contact_symm h1) le_sup_left)
    · exact IsDistribContactJoinSemilattice.contact_symm
        (IsDistribContactJoinSemilattice.contact_mono_right
          (IsDistribContactJoinSemilattice.contact_symm h2) le_sup_right)

/-- Direct clan-free proof of contact preservation and reflection for `AbstractPoint.setEmbedding B`
(constructing prime ideals via `P = {x | ¬ x C b}` and `I = {x | ∃ y ∈ F, ¬ x C y}`). -/
theorem setEmbedding_contact_iff_direct (a b : B) :
    @ContactRel.contact (Set (AbstractPoint B)) (ContactRel.rel contactRel)
      (setEmbedding B a) (setEmbedding B b) ↔ ContactRel.contact a b := by
  refine ⟨fun ⟨U, haU, V, hbV, hUV⟩ ↦ hUV a haU b hbV, fun hab ↦ ?_⟩
  let P : Order.Ideal B := Order.Ideal.ofSupIff {x : B | ¬ ContactRel.contact x b}
    ⟨⊥, fun hbot ↦ IsDistribContactJoinSemilattice.ne_bot_of_contact hbot rfl⟩
    (fun {x y} ↦ by simp only [Set.mem_ofPred_eq, dcjs_contact_sup_left_iff, not_or])
  have hdisjP : Disjoint (P : Set B) (Order.PFilter.principal a : Set B) := by
    rw [Set.disjoint_left]
    intro x hxP hxF
    have hxnot : ¬ ContactRel.contact x b := hxP
    rw [SetLike.mem_coe, Order.PFilter.mem_principal] at hxF
    exact hxnot (IsDistribContactJoinSemilattice.contact_symm
      (IsDistribContactJoinSemilattice.contact_mono_right
        (IsDistribContactJoinSemilattice.contact_symm hab) hxF))
  obtain ⟨P', hP'prime, hPP', hP'F⟩ :=
    IsDistribJoinSemilattice.exists_prime_ideal_disjoint hdisjP
  let F : AbstractPoint B := ofPrimeIdeal P' hP'prime
  have haF : a ∈ F := fun haP' ↦
    Set.disjoint_left.mp hP'F haP' (Order.PFilter.mem_principal.mpr le_rfl)
  have hFb : ∀ y ∈ F, ContactRel.contact y b := by
    intro y hyF
    by_contra hnc
    exact hyF (hPP'
      ((Order.Ideal.mem_ofSupIff (I := {x : B | ¬ ContactRel.contact x b}) _ _).mpr hnc))
  let I : Order.Ideal B := Order.Ideal.ofSupIff {x : B | ∃ y ∈ F, ¬ ContactRel.contact x y}
    ⟨⊥, ⊤, F.top_mem, fun hbot ↦ IsDistribContactJoinSemilattice.ne_bot_of_contact hbot rfl⟩
    (fun {x y} ↦ by
      refine ⟨fun ⟨z, hzF, hnc⟩ ↦ ⟨⟨z, hzF, fun h1 ↦ hnc ?_⟩, ⟨z, hzF, fun h2 ↦ hnc ?_⟩⟩, ?_⟩
      · exact IsDistribContactJoinSemilattice.contact_symm
          (IsDistribContactJoinSemilattice.contact_mono_right
            (IsDistribContactJoinSemilattice.contact_symm h1) le_sup_left)
      · exact IsDistribContactJoinSemilattice.contact_symm
          (IsDistribContactJoinSemilattice.contact_mono_right
            (IsDistribContactJoinSemilattice.contact_symm h2) le_sup_right)
      · rintro ⟨⟨z₁, hz₁, hnc₁⟩, ⟨z₂, hz₂, hnc₂⟩⟩
        obtain ⟨z, hzF, hz₁le, hz₂le⟩ := F.exists_le_mem hz₁ hz₂
        refine ⟨z, hzF, fun hsup ↦ ?_⟩
        rcases dcjs_contact_sup_left_iff.mp hsup with hx | hy
        · exact hnc₁ (IsDistribContactJoinSemilattice.contact_mono_right hx hz₁le)
        · exact hnc₂ (IsDistribContactJoinSemilattice.contact_mono_right hy hz₂le))
  have hdisjI : Disjoint (I : Set B) (Order.PFilter.principal b : Set B) := by
    rw [Set.disjoint_left]
    intro x hxI hxF
    obtain ⟨y, hyF, hnc⟩ :=
      (Order.Ideal.mem_ofSupIff (I := {x : B | ∃ y ∈ F, ¬ ContactRel.contact x y}) _ _).mp hxI
    rw [SetLike.mem_coe, Order.PFilter.mem_principal] at hxF
    exact hnc (IsDistribContactJoinSemilattice.contact_symm
      (IsDistribContactJoinSemilattice.contact_mono_right (hFb y hyF) hxF))
  obtain ⟨I', hI'prime, hII', hI'F⟩ :=
    IsDistribJoinSemilattice.exists_prime_ideal_disjoint hdisjI
  let F₁ : AbstractPoint B := ofPrimeIdeal I' hI'prime
  have hbF₁ : b ∈ F₁ := fun hbI' ↦
    Set.disjoint_left.mp hI'F hbI' (Order.PFilter.mem_principal.mpr le_rfl)
  refine ⟨F, haF, F₁, hbF₁, fun x hxF y hyF₁ ↦ ?_⟩
  by_contra hnc
  have hyI : y ∈ I :=
    (Order.Ideal.mem_ofSupIff (I := {x : B | ∃ y ∈ F, ¬ ContactRel.contact x y}) _ _).mpr
      ⟨x, hxF, fun hyx ↦ hnc (IsDistribContactJoinSemilattice.contact_symm hyx)⟩
  exact hyF₁ (hII' hyI)

end ContactPreservation

end RelationalEmbedding

end AbstractPoint

/-! ### Relational and Topological Representation Theorems for DCJS -/

namespace IsDistribContactJoinSemilattice

section Representation

variable (B : Type u) [SemilatticeSup B] [BoundedOrder B] [ContactRel B]
variable [IsDistribContactJoinSemilattice B]

/-- Unconditional relational representation theorem of DCJS: every DCJS `B` embeds isomorphically
into the relational contact algebra `(Set W, ContactRel.rel R)` over `(AbstractPoint B,
AbstractPoint.contactRel)`, where `R` is reflexive and symmetric. -/
theorem exists_rel_dcjs_embedding :
    ∃ (W : Type u) (R : W → W → Prop) (h : B → Set W),
      (∀ x : W, R x x) ∧
        (∀ ⦃x y : W⦄, R x y → R y x) ∧
        @IsContactAlgebra (Set W) _ (ContactRel.rel R) ∧
        @IsDistribContactJoinSemilattice (Set W) _ _ (ContactRel.rel R) ∧
        Function.Injective h ∧
        h ⊥ = ∅ ∧
        h ⊤ = Set.univ ∧
        (∀ a b, h (a ⊔ b) = h a ∪ h b) ∧
        (∀ a b, h a ⊆ h b ↔ a ≤ b) ∧
        (∀ a b, @ContactRel.contact (Set W) (ContactRel.rel R) (h a) (h b) ↔
          ContactRel.contact a b) :=
  ⟨AbstractPoint B, AbstractPoint.contactRel, AbstractPoint.setEmbedding B,
    AbstractPoint.contactRel_refl, AbstractPoint.contactRel_symm,
    Set.isContactAlgebra_rel AbstractPoint.contactRel_refl AbstractPoint.contactRel_symm,
    set_isDistribContactJoinSemilattice_rel AbstractPoint.contactRel_refl
      AbstractPoint.contactRel_symm,
    AbstractPoint.setEmbedding_injective, AbstractPoint.setEmbedding_bot,
    AbstractPoint.setEmbedding_top, AbstractPoint.setEmbedding_sup,
    fun _ _ ↦ AbstractPoint.setEmbedding_le_iff, AbstractPoint.setEmbedding_contact_iff⟩

/-- Sharp relational representation theorem of DCJS: every **nontrivial** (`[Nontrivial B]`) DCJS
`B` embeds isomorphically into the relational contact algebra `(Set W, ContactRel.rel R)` for a
**nonempty** relational system `(W, R)`. -/
theorem exists_nonempty_rel_dcjs_embedding [Nontrivial B] :
    ∃ (W : Type u) (_ : Nonempty W) (R : W → W → Prop) (h : B → Set W),
      (∀ x : W, R x x) ∧
        (∀ ⦃x y : W⦄, R x y → R y x) ∧
        @IsContactAlgebra (Set W) _ (ContactRel.rel R) ∧
        @IsDistribContactJoinSemilattice (Set W) _ _ (ContactRel.rel R) ∧
        Function.Injective h ∧
        h ⊥ = ∅ ∧
        h ⊤ = Set.univ ∧
        (∀ a b, h (a ⊔ b) = h a ∪ h b) ∧
        (∀ a b, h a ⊆ h b ↔ a ≤ b) ∧
        (∀ a b, @ContactRel.contact (Set W) (ContactRel.rel R) (h a) (h b) ↔
          ContactRel.contact a b) :=
  ⟨AbstractPoint B, AbstractPoint.nonempty_iff_nontrivial.mpr inferInstance,
    AbstractPoint.contactRel, AbstractPoint.setEmbedding B,
    AbstractPoint.contactRel_refl, AbstractPoint.contactRel_symm,
    Set.isContactAlgebra_rel AbstractPoint.contactRel_refl AbstractPoint.contactRel_symm,
    set_isDistribContactJoinSemilattice_rel AbstractPoint.contactRel_refl
      AbstractPoint.contactRel_symm,
    AbstractPoint.setEmbedding_injective, AbstractPoint.setEmbedding_bot,
    AbstractPoint.setEmbedding_top, AbstractPoint.setEmbedding_sup,
    fun _ _ ↦ AbstractPoint.setEmbedding_le_iff, AbstractPoint.setEmbedding_contact_iff⟩

/-- Boundary counterexample: the degenerate one-element (`0 = 1`) DCJS `PUnit` admits no bounded
embedding into `Set W` for any nonempty set `W`. -/
theorem punit_not_exists_nonempty_rel_embedding :
    let _ := punit_instContactRel
    IsDistribContactJoinSemilattice PUnit ∧
      ¬ ∃ (W : Type*) (_ : Nonempty W) (_ : W → W → Prop) (h : PUnit → Set W),
        h ⊥ = ∅ ∧ h ⊤ = Set.univ := by
  refine ⟨punit_isDistribContactJoinSemilattice, ?_⟩
  rintro ⟨W, ⟨w⟩, _, h, hbot, htop⟩
  have hEq : (∅ : Set W) = Set.univ :=
    hbot.symm.trans ((congrArg h rfl).trans htop)
  exact (hEq ▸ Set.mem_univ w : w ∈ (∅ : Set W))

/-- Topological representation theorem of DCJS: every DCJS `B` embeds isomorphically into the
topological contact algebra `TopologicalSpace.RegularCloseds X` (considered as a DCJS) over a
compact, semiregular, $T_0$ topological space `X`. -/
theorem exists_compact_semiregular_t0_dcjs_embedding :
    ∃ (X : Type u) (_ : TopologicalSpace X),
      CompactSpace X ∧ TopologicalSpace.IsSemiregularSpace X ∧ T0Space X ∧
        IsDistribContactJoinSemilattice (TopologicalSpace.RegularCloseds X) ∧
        ∃ h : B → TopologicalSpace.RegularCloseds X,
          Function.Injective h ∧
          h ⊥ = ⊥ ∧
          h ⊤ = ⊤ ∧
          (∀ a b, h (a ⊔ b) = h a ⊔ h b) ∧
          (∀ a b, h a ≤ h b ↔ a ≤ b) ∧
          (∀ a b, ContactRel.contact (h a) (h b) ↔ ContactRel.contact a b) := by
  let _ := ContactRel.rel (AbstractPoint.contactRel (B := B))
  let _ := Set.isContactAlgebra_rel
    (AbstractPoint.contactRel_refl (B := B)) (AbstractPoint.contactRel_symm (B := B))
  obtain ⟨X, tX, hcomp, hsemi, ht0, h₂, h₂_inj, h₂_contact⟩ :=
    IsContactAlgebra.exists_compact_semiregular_t0_embedding (B := Set (AbstractPoint B))
  let h : B → TopologicalSpace.RegularCloseds X := fun a ↦ h₂ (AbstractPoint.setEmbedding B a)
  have hsup : ∀ a b, h (a ⊔ b) = h a ⊔ h b := fun a b ↦ by
    dsimp [h]
    rw [AbstractPoint.setEmbedding_sup, map_sup]
  refine ⟨X, tX, hcomp, hsemi, ht0,
    regularCloseds_instIsDistribContactJoinSemilattice X, h,
    h₂_inj.comp AbstractPoint.setEmbedding_injective, ?_, ?_, hsup, fun a b ↦ ?_,
    fun a b ↦ ?_⟩
  · dsimp [h]
    rw [AbstractPoint.setEmbedding_bot, ← Set.bot_eq_empty, map_bot]
  · dsimp [h]
    rw [AbstractPoint.setEmbedding_top, ← Set.top_eq_univ, map_top]
  · refine ⟨fun hab ↦ ?_, fun hab ↦ ?_⟩
    · have heq : h (a ⊔ b) = h b := by rw [hsup, sup_of_le_right hab]
      exact sup_eq_right.mp (h₂_inj.comp AbstractPoint.setEmbedding_injective heq)
    · have heq : h a ⊔ h b = h b := by rw [← hsup, sup_eq_right.mpr hab]
      exact sup_eq_right.mp heq
  · rw [h₂_contact, AbstractPoint.setEmbedding_contact_iff]

end Representation

end IsDistribContactJoinSemilattice

/-! ### Non-Vacuity Witness on `TopologicalSpace.RegularCloseds ℝ` -/

/-- Intended-domain witness: in `TopologicalSpace.RegularCloseds ℝ`, abstract points form a
nonempty relational model separating `[0, 1]` and `[1, 2]` in order while preserving their boundary
contact. -/
theorem regularCloseds_dcjs_real_embedding_witness :
    let a : TopologicalSpace.RegularCloseds ℝ :=
      ⟨Set.Icc 0 1, TopologicalSpace.isRegularClosed_Icc_zero_one⟩
    let b : TopologicalSpace.RegularCloseds ℝ :=
      ⟨Set.Icc 1 2, TopologicalSpace.isRegularClosed_Icc one_lt_two⟩
    Nonempty (AbstractPoint (TopologicalSpace.RegularCloseds ℝ)) ∧
      @ContactRel.contact (Set (AbstractPoint (TopologicalSpace.RegularCloseds ℝ)))
        (ContactRel.rel AbstractPoint.contactRel)
        (AbstractPoint.setEmbedding (TopologicalSpace.RegularCloseds ℝ) a)
        (AbstractPoint.setEmbedding (TopologicalSpace.RegularCloseds ℝ) b) ∧
      ¬ AbstractPoint.setEmbedding (TopologicalSpace.RegularCloseds ℝ) a ⊆
        AbstractPoint.setEmbedding (TopologicalSpace.RegularCloseds ℝ) b := by
  let a : TopologicalSpace.RegularCloseds ℝ :=
    ⟨Set.Icc 0 1, TopologicalSpace.isRegularClosed_Icc_zero_one⟩
  let b : TopologicalSpace.RegularCloseds ℝ :=
    ⟨Set.Icc 1 2, TopologicalSpace.isRegularClosed_Icc one_lt_two⟩
  refine ⟨AbstractPoint.nonempty_iff_nontrivial.mpr inferInstance, ?_, ?_⟩
  · rw [AbstractPoint.setEmbedding_contact_iff]
    exact TopologicalSpace.RegularCloseds.contact_Icc_zero_one_one_two
  · rw [AbstractPoint.setEmbedding_le_iff]
    intro hle
    have h0 : (0 : ℝ) ∈ (b : Set ℝ) := hle (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    change (0 : ℝ) ∈ Set.Icc (1 : ℝ) 2 at h0
    norm_num at h0

end Papers.arxiv_2012_00148
