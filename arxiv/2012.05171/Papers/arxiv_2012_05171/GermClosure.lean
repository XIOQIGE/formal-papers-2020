module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serge Bouc, "Germs in a poset",
   arXiv:2012.05171 (v1), https://arxiv.org/abs/2012.05171v1. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Hom.Set
public import Papers.arxiv_2012_05171.Extensions

/-!
# The Germ Closure, Bounded Lattice Structure, and Universal Property

This module formalizes the construction, bounded lattice operations, and universal property of the
germ closure $G(U) = \Lambda(U) \sqcup \widehat{G}(U)$ in Section 2 of Serge Bouc,
*"Germs in a poset"* (`arXiv:2012.05171v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_05171.germLambdaSet`, `Papers.arxiv_2012_05171.germHatSet`,
  `Papers.arxiv_2012_05171.germClosureSet`, `Papers.arxiv_2012_05171.GermClosure`: the germ
  closure $G(U) = \Lambda(U) \cup \widehat{G}(U)$ ordered by inclusion in `LowerSet U`.
- `Papers.arxiv_2012_05171.germClosure_disjoint_union`,
  `Papers.arxiv_2012_05171.germClosure_inf_mem`,
  `Papers.arxiv_2012_05171.germClosure_boundedLattice_ops`,
  `Papers.arxiv_2012_05171.germClosure_sup_eq_sInf`: disjoint decomposition and bounded lattice
  structure of $G(U)$.
- `Papers.arxiv_2012_05171.germEmbed`, `Papers.arxiv_2012_05171.germBase`,
  `Papers.arxiv_2012_05171.germEmbedIso`,
  `Papers.arxiv_2012_05171.germEmbed_is_embedding_onto_germBase`: canonical embedding
  $u \mapsto ]\,.\,, u]_U$ onto $\underline{U} \subseteq G(U)$.
- `Papers.arxiv_2012_05171.isGermExtension_germBase`,
  `Papers.arxiv_2012_05171.isGermExtension_germBase_of_subset`,
  `Papers.arxiv_2012_05171.germClosure_and_intermediate_isGermExtension`: proof that $G(U)$ and
  every intermediate full subposet containing $\underline{U}$ are germ extensions of
  $\underline{U}$.
- `Papers.arxiv_2012_05171.germExtensionMap`,
  `Papers.arxiv_2012_05171.germExtensionMap_unique`,
  `Papers.arxiv_2012_05171.germExtensionIso`,
  `Papers.arxiv_2012_05171.germClosure_universal_embedding`,
  `Papers.arxiv_2012_05171.germClosure_universal_subposet`: existence and uniqueness of the full
  poset embedding $S \hookrightarrow G(U)$ for any finite germ extension $S$ of $U$.

## Source correspondence

- `main.tex` (Section 2, lines 516–554, `arXiv:2012.05171v1`):
  - : `Papers.arxiv_2012_05171.germLambdaSet`,
    `Papers.arxiv_2012_05171.germHatSet`, `Papers.arxiv_2012_05171.germClosureSet`,
    `Papers.arxiv_2012_05171.GermClosure`
  - : `Papers.arxiv_2012_05171.germEmbed`,
    `Papers.arxiv_2012_05171.germBase`, `Papers.arxiv_2012_05171.germEmbedIso`,
    `Papers.arxiv_2012_05171.germEmbed_is_embedding_onto_germBase`,
    `Papers.arxiv_2012_05171.isGermExtension_germBase`,
    `Papers.arxiv_2012_05171.isGermExtension_germBase_of_subset`,
    `Papers.arxiv_2012_05171.germClosure_and_intermediate_isGermExtension`,
    `Papers.arxiv_2012_05171.germExtensionMap`,
    `Papers.arxiv_2012_05171.germExtensionMap_unique`,
    `Papers.arxiv_2012_05171.germExtensionIso`,
    `Papers.arxiv_2012_05171.germClosure_universal_embedding`,
    `Papers.arxiv_2012_05171.germClosure_universal_subposet`
  - Unlabelled Proposition (lines 546–554):
    `Papers.arxiv_2012_05171.disjoint_germLambdaSet_germHatSet`,
    `Papers.arxiv_2012_05171.germClosure_disjoint_union`,
    `Papers.arxiv_2012_05171.inf_mem_germClosureSet`,
    `Papers.arxiv_2012_05171.inf_mem_germLambdaSet_of_not_le`,
    `Papers.arxiv_2012_05171.germClosure_inf_mem`,
    `Papers.arxiv_2012_05171.top_mem_germClosureSet`,
    `Papers.arxiv_2012_05171.bot_mem_germClosureSet`,
    `Papers.arxiv_2012_05171.germClosure_boundedLattice_ops`,
    `Papers.arxiv_2012_05171.germClosure_sup_eq_sInf`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_05171

open OrderDual Set

section GermClosureDef

variable (U : Type*) [PartialOrder U]

/-- The family `\Lambda(U)` of lower cones `U_{\le B}` (`B ⊆ U`) in `LowerSet U`. -/
def germLambdaSet : Set (LowerSet U) :=
  {s : LowerSet U | ∃ B : Set U, s = lowerConeIn B}

/-- The family `\widehat{G}(U)` of strict principal lower sets `]., r[_U` (`r ∈ \mathrm{Grm}(U)`)
in `LowerSet U`. -/
def germHatSet : Set (LowerSet U) :=
  {s : LowerSet U | ∃ r : U, IsGerm r ∧ s = LowerSet.Iio r}

/-- The underlying set of the germ closure `G(U) = \Lambda(U) \cup \widehat{G}(U)` in
`LowerSet U`. -/
def germClosureSet : Set (LowerSet U) :=
  germLambdaSet U ∪ germHatSet U

/-- The germ closure `G(U)` of a poset `U`, equipped with the full subposet order inherited from
`LowerSet U`. -/
abbrev GermClosure := ↥(germClosureSet U)

end GermClosureDef

section GermClosureLattice

/-- Definitional unfolding of `germLambdaSet`. -/
theorem germLambdaSet_def (U : Type*) [PartialOrder U] :
    germLambdaSet U = {s : LowerSet U | ∃ B : Set U, s = lowerConeIn B} := by rfl

/-- Definitional unfolding of `germHatSet`. -/
theorem germHatSet_def (U : Type*) [PartialOrder U] :
    germHatSet U = {s : LowerSet U | ∃ r : U, IsGerm r ∧ s = LowerSet.Iio r} := by rfl

/-- Definitional unfolding of `germClosureSet`. -/
theorem germClosureSet_def (U : Type*) [PartialOrder U] :
    germClosureSet U = germLambdaSet U ∪ germHatSet U := by rfl

/-- The families `\Lambda(U)` and `\widehat{G}(U)` are disjoint. -/
theorem disjoint_germLambdaSet_germHatSet (U : Type*) [PartialOrder U] :
    Disjoint (germLambdaSet U) (germHatSet U) := by
  rw [Set.disjoint_left, germLambdaSet_def, germHatSet_def]
  rintro _ ⟨B, rfl⟩ ⟨r, hr, hEq⟩
  exact not_lowerConeIn_eq_strictLowerSet B hr hEq

/-- Disjoint decomposition of `G(U)` into `\Lambda(U)` and `\widehat{G}(U)`. -/
theorem germClosure_disjoint_union (U : Type*) [PartialOrder U] :
    Disjoint (germLambdaSet U) (germHatSet U) ∧
      germClosureSet U = germLambdaSet U ∪ germHatSet U :=
  ⟨disjoint_germLambdaSet_germHatSet U, germClosureSet_def U⟩

variable {U : Type*} [PartialOrder U]

@[simp, grind =]
lemma mem_germLambdaSet_iff {s : LowerSet U} :
    s ∈ germLambdaSet U ↔ ∃ B : Set U, s = lowerConeIn B := by rfl

@[simp, grind =]
lemma mem_germHatSet_iff {s : LowerSet U} :
    s ∈ germHatSet U ↔ ∃ r : U, IsGerm r ∧ s = LowerSet.Iio r := by rfl

@[simp, grind =]
lemma mem_germClosureSet_iff {s : LowerSet U} :
    s ∈ germClosureSet U ↔ s ∈ germLambdaSet U ∨ s ∈ germHatSet U := by rfl

lemma lowerConeIn_mem_germClosureSet (B : Set U) :
    lowerConeIn B ∈ germClosureSet U :=
  mem_germClosureSet_iff.mpr (Or.inl (mem_germLambdaSet_iff.mpr ⟨B, rfl⟩))

lemma Iic_mem_germClosureSet (u : U) :
    LowerSet.Iic u ∈ germClosureSet U := by
  rw [← lowerConeIn_singleton]
  exact lowerConeIn_mem_germClosureSet {u}

lemma Iio_mem_germClosureSet {r : U} (hr : IsGerm r) :
    LowerSet.Iio r ∈ germClosureSet U :=
  mem_germClosureSet_iff.mpr (Or.inr (mem_germHatSet_iff.mpr ⟨r, hr, rfl⟩))

private lemma lowerConeIn_inf_Iio_of_notMem {A : Set U} {r : U} (hrMem : r ∉ lowerConeIn A) :
    lowerConeIn A ⊓ LowerSet.Iio r = lowerConeIn (A ∪ {r}) := by
  refine SetLike.ext fun u ↦ ?_
  simp only [LowerSet.mem_inf_iff, mem_lowerConeIn_iff, LowerSet.mem_Iio_iff, Set.mem_union,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨hA, hur⟩ x hx ↦ hx.elim (hA x) fun hxr ↦ hxr ▸ hur.le, fun h ↦ ?_⟩
  refine ⟨fun a ha ↦ h a (Or.inl ha), lt_of_le_of_ne (h r (Or.inr rfl)) ?_⟩
  rintro rfl
  exact hrMem (mem_lowerConeIn_iff.mpr fun a ha ↦ h a (Or.inl ha))

private lemma Iio_inf_Iio_of_incomp {r r' : U} (h1 : ¬r ≤ r') (h2 : ¬r' ≤ r) :
    LowerSet.Iio r ⊓ LowerSet.Iio r' = lowerConeIn {r, r'} := by
  refine SetLike.ext fun u ↦ ?_
  simp only [LowerSet.mem_inf_iff, LowerSet.mem_Iio_iff, mem_lowerConeIn_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨h, h'⟩ x hx ↦ hx.elim (fun h1' ↦ h1' ▸ h.le) (fun h2' ↦ h2' ▸ h'.le),
    fun h ↦ ⟨lt_of_le_of_ne (h r (Or.inl rfl)) ?_,
      lt_of_le_of_ne (h r' (Or.inr rfl)) ?_⟩⟩
  · rintro rfl
    exact h1 (h r' (Or.inr rfl))
  · rintro rfl
    exact h2 (h r (Or.inl rfl))

/-- Closure of `G(U)` under binary intersections (`inf`). -/
theorem inf_mem_germClosureSet {s t : LowerSet U}
    (hs : s ∈ germClosureSet U) (ht : t ∈ germClosureSet U) :
    s ⊓ t ∈ germClosureSet U := by
  rw [mem_germClosureSet_iff, mem_germLambdaSet_iff, mem_germHatSet_iff] at hs ht
  rcases hs with ⟨A, rfl⟩ | ⟨r, hr, rfl⟩
  · rcases ht with ⟨B, rfl⟩ | ⟨r', hr', rfl⟩
    · rw [← lowerConeIn_union]
      exact lowerConeIn_mem_germClosureSet (A ∪ B)
    · by_cases hrMem : r' ∈ lowerConeIn A
      · rw [inf_of_le_right fun u hu ↦ (lowerConeIn A).lower hu.le hrMem]
        exact Iio_mem_germClosureSet hr'
      · rw [lowerConeIn_inf_Iio_of_notMem hrMem]
        exact lowerConeIn_mem_germClosureSet (A ∪ {r'})
  · rcases ht with ⟨B, rfl⟩ | ⟨r', hr', rfl⟩
    · by_cases hrMem : r ∈ lowerConeIn B
      · rw [inf_of_le_left fun u hu ↦ (lowerConeIn B).lower hu.le hrMem]
        exact Iio_mem_germClosureSet hr
      · rw [inf_comm, lowerConeIn_inf_Iio_of_notMem hrMem]
        exact lowerConeIn_mem_germClosureSet (B ∪ {r})
    · by_cases h1 : r ≤ r'
      · rw [inf_of_le_left fun u hu ↦ hu.trans_le h1]
        exact Iio_mem_germClosureSet hr
      · by_cases h2 : r' ≤ r
        · rw [inf_of_le_right fun u hu ↦ hu.trans_le h2]
          exact Iio_mem_germClosureSet hr'
        · rw [Iio_inf_Iio_of_incomp h1 h2]
          exact lowerConeIn_mem_germClosureSet {r, r'}

/-- If `s, t ∈ G(U)` are incomparable (`¬ s ≤ t` and `¬ t ≤ s`), then `s ⊓ t ∈ \Lambda(U)`. -/
theorem inf_mem_germLambdaSet_of_not_le {s t : LowerSet U}
    (hs : s ∈ germClosureSet U) (ht : t ∈ germClosureSet U)
    (hst : ¬s ≤ t) (hts : ¬t ≤ s) :
    s ⊓ t ∈ germLambdaSet U := by
  rw [mem_germClosureSet_iff, mem_germLambdaSet_iff, mem_germHatSet_iff] at hs ht
  rw [mem_germLambdaSet_iff]
  rcases hs with ⟨A, rfl⟩ | ⟨r, _, rfl⟩
  · rcases ht with ⟨B, rfl⟩ | ⟨r', _, rfl⟩
    · exact ⟨A ∪ B, (lowerConeIn_union A B).symm⟩
    · have hrMem : r' ∉ lowerConeIn A := fun h ↦
        hts fun u hu ↦ (lowerConeIn A).lower hu.le h
      exact ⟨A ∪ {r'}, lowerConeIn_inf_Iio_of_notMem hrMem⟩
  · rcases ht with ⟨B, rfl⟩ | ⟨r', _, rfl⟩
    · have hrMem : r ∉ lowerConeIn B := fun h ↦
        hst fun u hu ↦ (lowerConeIn B).lower hu.le h
      rw [inf_comm]
      exact ⟨B ∪ {r}, lowerConeIn_inf_Iio_of_notMem hrMem⟩
    · have h1 : ¬r ≤ r' := fun h ↦ hst fun u hu ↦ hu.trans_le h
      have h2 : ¬r' ≤ r := fun h ↦ hts fun u hu ↦ hu.trans_le h
      exact ⟨{r, r'}, Iio_inf_Iio_of_incomp h1 h2⟩

/-- Combined intersection property of `G(U)`: `s ⊓ t ∈ G(U)` for all `s, t ∈ G(U)`, and
`s ⊓ t ∈ \Lambda(U)` whenever `¬ s ≤ t` and `¬ t ≤ s`. -/
theorem germClosure_inf_mem {s t : LowerSet U}
    (hs : s ∈ germClosureSet U) (ht : t ∈ germClosureSet U) :
    s ⊓ t ∈ germClosureSet U ∧ (¬ s ≤ t → ¬ t ≤ s → s ⊓ t ∈ germLambdaSet U) :=
  ⟨inf_mem_germClosureSet hs ht, fun hst hts ↦ inf_mem_germLambdaSet_of_not_le hs ht hst hts⟩

/-- The top lower set `⊤` (`U` itself) belongs to `G(U)`. -/
theorem top_mem_germClosureSet : (⊤ : LowerSet U) ∈ germClosureSet U := by
  rw [← lowerConeIn_empty]
  exact lowerConeIn_mem_germClosureSet ∅

/-- When `U` is finite, the bottom lower set `⊥` (`∅`) belongs to `G(U)`. -/
theorem bot_mem_germClosureSet [Finite U] : (⊥ : LowerSet U) ∈ germClosureSet U := by
  by_cases hMin : ∃ u₀ : U, ∀ y : U, u₀ ≤ y
  · obtain ⟨u₀, hu₀⟩ := hMin
    let A : Set U := {x : U | (∀ y : U, y ≤ x ∨ x < y) ∧ IsChain (· ≤ ·) (Set.Iic x)}
    have hu₀A : u₀ ∈ A := by
      refine ⟨fun y ↦ (eq_or_lt_of_le (hu₀ y)).elim (fun h ↦ Or.inl h.ge) Or.inr,
        fun a ha b hb _ ↦ ?_⟩
      rw [le_antisymm ha (hu₀ a), le_antisymm hb (hu₀ b)]
      exact Or.inl le_rfl
    have hAChain : IsChain (· ≤ ·) A := fun x hx y _ _ ↦
      (hx.1 y).elim (fun hyx ↦ Or.inr hyx) (fun hxy ↦ Or.inl hxy.le)
    obtain ⟨v, hvA, hvMax⟩ := wellFounded_gt.has_min A ⟨u₀, hu₀A⟩
    have hvGreatest : ∀ x ∈ A, x ≤ v :=
      fun x hx ↦ hAChain.le_of_not_gt hvA hx (fun hvx ↦ hvMax x hx hvx)
    have hu₀Pair : IsGermPair u₀ v := by
      rw [isGermPair_iff]
      refine ⟨hu₀ v, ⟨fun x hx ↦ absurd (hu₀ x) (not_le_of_gt hx), fun w _ ↦ hu₀ w⟩,
        ⟨fun x hx ↦ hx.le, fun w hw ↦ ?_⟩, fun w _ ↦ hvA.1 w,
        fun w _ ↦ Or.inr (hu₀ w),
        fun a ha b hb hab ↦ hvA.2 ha.2 hb.2 hab⟩
      by_contra hwv
      have hvw : v < w := (hvA.1 w).resolve_left hwv
      have hwA : w ∈ A := by
        refine ⟨fun y ↦ ?_, fun a ha b hb _ ↦ ?_⟩
        · rcases hvA.1 y with hyv | hvy
          · exact Or.inl (hyv.trans hvw.le)
          · exact (eq_or_lt_of_le (hw hvy)).elim (fun h ↦ Or.inl h.ge) Or.inr
        · by_cases hav : a ≤ v <;> by_cases hbv : b ≤ v
          · by_cases hab : a = b
            · exact Or.inl hab.le
            · exact hvA.2 hav hbv hab
          · exact Or.inl (hav.trans ((hvA.1 b).resolve_left hbv).le)
          · exact Or.inr (hbv.trans ((hvA.1 a).resolve_left hav).le)
          · have hwa : w ≤ a := hw ((hvA.1 a).resolve_left hav)
            have hwb : w ≤ b := hw ((hvA.1 b).resolve_left hbv)
            rw [le_antisymm ha hwa, le_antisymm hb hwb]
            exact Or.inl le_rfl
      exact hwv (hvGreatest w hwA)
    have hBot : (⊥ : LowerSet U) = LowerSet.Iio u₀ := by
      refine SetLike.ext fun x ↦ ?_
      simp only [LowerSet.notMem_bot, LowerSet.mem_Iio_iff, false_iff]
      exact not_lt_of_ge (hu₀ x)
    rw [hBot]
    exact Iio_mem_germClosureSet (isGerm_iff.mpr ⟨v, hu₀Pair⟩)
  · push Not at hMin
    have hBot : (⊥ : LowerSet U) = lowerConeIn Set.univ := by
      refine SetLike.ext fun u ↦ ?_
      simp only [LowerSet.notMem_bot, mem_lowerConeIn_iff, Set.mem_univ, forall_true_left,
        false_iff]
      exact not_forall.mpr (hMin u)
    rw [hBot]
    exact lowerConeIn_mem_germClosureSet Set.univ

/-- Top element `U` of the germ closure `G(U)`. -/
scoped instance instTopGermClosure : Top (GermClosure U) where
  top := ⟨⊤, top_mem_germClosureSet⟩

@[simp]
lemma coe_top_germClosure : ((⊤ : GermClosure U).1 : Set U) = Set.univ := by rfl

/-- Binary meet (`∩`) on the germ closure `G(U)`. -/
scoped instance instMinGermClosure : Min (GermClosure U) where
  min s t := ⟨s.1 ⊓ t.1, inf_mem_germClosureSet s.2 t.2⟩

@[simp]
lemma coe_inf_germClosure (s t : GermClosure U) :
    ((s ⊓ t : GermClosure U).1 : Set U) = (s.1 : Set U) ∩ (t.1 : Set U) := by rfl

lemma finset_inf_mem_germClosureSet (F : Finset (LowerSet U)) (hNe : F.Nonempty)
    (hF : ∀ x ∈ F, x ∈ germClosureSet U) :
    F.inf id ∈ germClosureSet U := by
  induction hNe using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hF a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    rw [Finset.inf_cons]
    exact inf_mem_germClosureSet (hF a (Finset.mem_cons_self a s))
      (ih fun x hx ↦ hF x (Finset.mem_cons_of_mem hx))

private lemma mem_finset_inf_iff (F : Finset (LowerSet U)) (hNe : F.Nonempty) (u : U) :
    u ∈ F.inf id ↔ ∀ x ∈ F, u ∈ x := by
  induction hNe using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs ih =>
    rw [Finset.inf_cons, LowerSet.mem_inf_iff, ih]
    exact ⟨fun ⟨ha', hs'⟩ x hx ↦ (Finset.mem_cons.mp hx).elim (fun h ↦ h ▸ ha') (hs' x),
      fun h ↦ ⟨h a (Finset.mem_cons_self a s), fun x hx ↦ h x (Finset.mem_cons_of_mem hx)⟩⟩

section FiniteLattice

variable [Finite U]

/-- Finiteness of `LowerSet U` for a finite poset `U`. -/
scoped instance instFiniteLowerSet : Finite (LowerSet U) :=
  Finite.of_injective (SetLike.coe : LowerSet U → Set U) SetLike.coe_injective

/-- Bottom element `∅` of the germ closure `G(U)` of a finite poset `U`. -/
scoped instance instBotGermClosure : Bot (GermClosure U) where
  bot := ⟨⊥, bot_mem_germClosureSet⟩

@[simp]
lemma coe_bot_germClosure : ((⊥ : GermClosure U).1 : Set U) = ∅ := by rfl

/-- Bounded order structure on `G(U)` for a finite poset `U`. -/
scoped instance instBoundedOrderGermClosure : BoundedOrder (GermClosure U) where
  le_top s := le_top (a := s.1)
  bot_le s := bot_le (a := s.1)

/-- The finite set of elements of `G(U)` above both `s` and `t`. -/
noncomputable def germClosureUpper (s t : GermClosure U) : Finset (LowerSet U) :=
  (Set.toFinite {x : LowerSet U | x ∈ germClosureSet U ∧ s.1 ≤ x ∧ t.1 ≤ x}).toFinset

@[simp]
lemma mem_germClosureUpper {s t : GermClosure U} {x : LowerSet U} :
    x ∈ germClosureUpper s t ↔ x ∈ germClosureSet U ∧ s.1 ≤ x ∧ t.1 ≤ x := by
  exact Set.Finite.mem_toFinset _

lemma germClosureUpper_nonempty (s t : GermClosure U) :
    (germClosureUpper s t).Nonempty :=
  ⟨⊤, mem_germClosureUpper.mpr ⟨top_mem_germClosureSet, le_top, le_top⟩⟩

/-- Supremum in `G(U)` defined as the intersection of all elements of `G(U)` above both `s`
and `t`. -/
noncomputable def germClosureSup (s t : GermClosure U) : GermClosure U :=
  ⟨(germClosureUpper s t).inf id,
    finset_inf_mem_germClosureSet (germClosureUpper s t) (germClosureUpper_nonempty s t)
      fun _ hx ↦ (mem_germClosureUpper.mp hx).1⟩

lemma le_germClosureSup_left (s t : GermClosure U) : s ≤ germClosureSup s t := by
  exact Finset.le_inf fun _ hx ↦ (mem_germClosureUpper.mp hx).2.1

lemma le_germClosureSup_right (s t : GermClosure U) : t ≤ germClosureSup s t := by
  exact Finset.le_inf fun _ hx ↦ (mem_germClosureUpper.mp hx).2.2

lemma germClosureSup_le (s t c : GermClosure U) (hsc : s ≤ c) (htc : t ≤ c) :
    germClosureSup s t ≤ c := by
  exact Finset.inf_le (f := id) (mem_germClosureUpper.mpr ⟨c.2, hsc, htc⟩)

/-- Lattice structure on the germ closure `G(U)` of a finite poset `U`. -/
noncomputable scoped instance instLatticeGermClosure : Lattice (GermClosure U) where
  inf := (· ⊓ ·)
  inf_le_left s t := inf_le_left (a := s.1) (b := t.1)
  inf_le_right s t := inf_le_right (a := s.1) (b := t.1)
  le_inf _ _ _ hca hcb := _root_.le_inf (α := LowerSet U) hca hcb
  sup := germClosureSup
  le_sup_left := le_germClosureSup_left
  le_sup_right := le_germClosureSup_right
  sup_le := germClosureSup_le

lemma mem_sup_germClosure_iff (s t : GermClosure U) (u : U) :
    u ∈ (s ⊔ t).1 ↔ ∀ x : GermClosure U, s ≤ x → t ≤ x → u ∈ x.1 := by
  change u ∈ ((germClosureUpper s t).inf id : LowerSet U) ↔ _
  rw [mem_finset_inf_iff (germClosureUpper s t) (germClosureUpper_nonempty s t) u]
  simp only [mem_germClosureUpper, and_imp]
  exact ⟨fun h x hsx htx ↦ h x.1 x.2 hsx htx,
    fun h x hx hsx htx ↦ h ⟨x, hx⟩ hsx htx⟩

/-- Supremum in `G(U)` expressed as the infimum in `LowerSet U` of all `x ∈ G(U)` above both
`s` and `t`. -/
theorem germClosure_sup_eq_sInf (s t : GermClosure U) :
    (s ⊔ t : GermClosure U).1 =
      sInf {x : LowerSet U | x ∈ germClosureSet U ∧ s.1 ≤ x ∧ t.1 ≤ x} := by
  ext u
  rw [SetLike.mem_coe, mem_sup_germClosure_iff, SetLike.mem_coe, LowerSet.mem_sInf_iff]
  exact ⟨fun h x ⟨hx, hsx, htx⟩ ↦ h ⟨x, hx⟩ hsx htx, fun h x hsx htx ↦ h x.1 ⟨x.2, hsx, htx⟩⟩

end FiniteLattice

end GermClosureLattice

/-- Bounded lattice operations of `G(U)`: `⊥` (`∅`) and `⊤` (`U`) belong to `G(U)`, the meet
`s ⊓ t` in `G(U)` has underlying set `(s : Set U) ∩ (t : Set U)`, and the join `s ⊔ t` in `G(U)`
has underlying set the intersection of all `x ∈ G(U)` with `(s : Set U) ∪ (t : Set U) ⊆ x`. -/
theorem germClosure_boundedLattice_ops (U : Type*) [PartialOrder U] [Finite U] :
    (⊥ : LowerSet U) ∈ germClosureSet U ∧
      (⊤ : LowerSet U) ∈ germClosureSet U ∧
      (∀ s t : GermClosure U,
        ((s ⊓ t : GermClosure U).1 : Set U) = (s.1 : Set U) ∩ (t.1 : Set U)) ∧
      (∀ s t : GermClosure U,
        ((s ⊔ t : GermClosure U).1 : Set U) =
          ⋂ (x : GermClosure U) (_ : (s.1 : Set U) ∪ (t.1 : Set U) ⊆ (x.1 : Set U)),
            (x.1 : Set U)) := by
  refine ⟨bot_mem_germClosureSet, top_mem_germClosureSet,
    fun s t ↦ coe_inf_germClosure s t, fun s t ↦ ?_⟩
  ext u
  rw [SetLike.mem_coe, mem_sup_germClosure_iff, Set.mem_iInter₂]
  refine forall_congr' fun x ↦ ?_
  have hSub : ((s.1 : Set U) ∪ (t.1 : Set U) ⊆ (x.1 : Set U)) ↔ (s ≤ x ∧ t ≤ x) := by
    rw [Set.union_subset_iff]
    rfl
  rw [hSub, and_imp]
  simp only [SetLike.mem_coe]

section UniversalProperty

/-- The canonical order embedding `u ↦ ]., u]_U` from a poset `U` into its germ closure `G(U)`. -/
def germEmbed (U : Type*) [PartialOrder U] : U ↪o GermClosure U where
  toFun u := ⟨LowerSet.Iic u, Iic_mem_germClosureSet u⟩
  inj' _ _ h := LowerSet.Iic_injective (congrArg Subtype.val h)
  map_rel_iff' := LowerSet.Iic_le.trans LowerSet.mem_Iic_iff

@[simp]
lemma coe_germEmbed {U : Type*} [PartialOrder U] (u : U) :
    (germEmbed U u).1 = LowerSet.Iic u := by rfl

@[simp]
lemma germEmbed_le_iff {U : Type*} [PartialOrder U] {u : U} {s : GermClosure U} :
    germEmbed U u ≤ s ↔ u ∈ s.1 := by
  change LowerSet.Iic u ≤ s.1 ↔ u ∈ s.1
  exact LowerSet.Iic_le

/-- The canonical copy `\underline{U}` of `U` inside `G(U)`. -/
def germBase (U : Type*) [PartialOrder U] : Set (GermClosure U) :=
  Set.range (germEmbed U)

/-- Definitional unfolding of `germBase`. -/
theorem germBase_def (U : Type*) [PartialOrder U] :
    germBase U = Set.range (germEmbed U) := by rfl

@[simp, grind =]
lemma mem_germBase_iff {U : Type*} [PartialOrder U] {s : GermClosure U} :
    s ∈ germBase U ↔ ∃ u : U, germEmbed U u = s := by rfl

/-- Canonical order isomorphism between `U` and its embedded copy `\underline{U} ⊆ G(U)`. -/
noncomputable def germEmbedIso (U : Type*) [PartialOrder U] : U ≃o germBase U :=
  OrderIso.ofSurjective
    { toFun := fun u ↦ ⟨germEmbed U u, mem_germBase_iff.mpr ⟨u, rfl⟩⟩
      inj' := fun _ _ h ↦ (germEmbed U).injective (Subtype.mk.inj h)
      map_rel_iff' := (germEmbed U).le_iff_le }
    fun ⟨_, hy⟩ ↦ by
      obtain ⟨u, rfl⟩ := mem_germBase_iff.mp hy
      exact ⟨u, rfl⟩

@[simp]
lemma coe_germEmbedIso_apply {U : Type*} [PartialOrder U] (u : U) :
    (germEmbedIso U u : GermClosure U) = germEmbed U u := by rfl

@[simp]
lemma germEmbed_symm_apply {U : Type*} [PartialOrder U] (y : germBase U) :
    germEmbed U ((germEmbedIso U).symm y) = y.1 := by
  exact congrArg Subtype.val ((germEmbedIso U).apply_symm_apply y)

/-- The canonical map `u ↦ ]., u]_U` embeds `U` order-isomorphically onto the full subposet
`\underline{U}` of `G(U)`. -/
theorem germEmbed_is_embedding_onto_germBase (U : Type*) [PartialOrder U] :
    (∀ u : U, (germEmbed U u : LowerSet U) = LowerSet.Iic u) ∧
      Function.Bijective
        (fun u : U ↦ (⟨germEmbed U u, mem_germBase_iff.mpr ⟨u, rfl⟩⟩ : germBase U)) :=
  ⟨fun u ↦ coe_germEmbed u, (germEmbedIso U).bijective⟩

/-- The germ closure `G(U)` of a finite poset `U` is a germ extension of `\underline{U}`. -/
theorem isGermExtension_germBase (U : Type*) [PartialOrder U] [Finite U] :
    IsGermExtension (germBase U) := by
  have hDet : Detects (germBase U) := by
    rw [detects_iff]
    intro s t
    refine ⟨fun hst ↦ principalLowerIn_mono hst, fun hSub u hu ↦ ?_⟩
    have hMem : germEmbedIso U u ∈ (principalLowerIn (germBase U) s : Set (germBase U)) := by
      rw [SetLike.mem_coe, mem_principalLowerIn_iff, coe_germEmbedIso_apply, germEmbed_le_iff]
      exact hu
    have hMemT := mem_principalLowerIn_iff.mp (SetLike.mem_coe.mp (hSub hMem))
    rwa [coe_germEmbedIso_apply, germEmbed_le_iff] at hMemT
  refine isGermExtension_of_detects_of_lowerSet hDet fun s ↦ ?_
  have hs := s.2
  rw [mem_germClosureSet_iff, mem_germLambdaSet_iff, mem_germHatSet_iff] at hs
  rcases hs with ⟨B, hCone⟩ | ⟨r, hrGerm, hStrict⟩
  · refine Or.inl ⟨germEmbed U '' B, ?_, SetLike.ext fun x ↦ ?_⟩
    · rintro _ ⟨b, _, rfl⟩
      exact mem_germBase_iff.mpr ⟨b, rfl⟩
    · obtain ⟨u, hu⟩ := mem_germBase_iff.mp x.2
      have hxEq : (x : GermClosure U) = germEmbed U u := hu.symm
      rw [mem_principalLowerIn_iff, mem_lowerCone_iff, hxEq, germEmbed_le_iff]
      simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        (germEmbed U).le_iff_le]
      rw [hCone, mem_lowerConeIn_iff]
  · refine Or.inr ⟨germEmbedIso U r, (isGerm_orderIso_iff (germEmbedIso U)).mpr hrGerm,
      SetLike.ext fun x ↦ ?_⟩
    obtain ⟨u, hu⟩ := mem_germBase_iff.mp x.2
    have hxEq : x = germEmbedIso U u := Subtype.ext hu.symm
    rw [hxEq, mem_principalLowerIn_iff, coe_germEmbedIso_apply, germEmbed_le_iff,
      LowerSet.mem_Iio_iff, (germEmbedIso U).lt_iff_lt, hStrict, LowerSet.mem_Iio_iff]

/-- Every intermediate full subposet `S` between `\underline{U}` and `G(U)` is a germ extension
of `\underline{U}`. -/
theorem isGermExtension_germBase_of_subset {U : Type*} [PartialOrder U] [Finite U]
    {S : Set (GermClosure U)} (hSub : germBase U ⊆ S) :
    IsGermExtension {x : S | (x : GermClosure U) ∈ germBase U} :=
  (isGermExtension_germBase U).mono_subset hSub

/-- Combined germ-extension property of `G(U)` and all intermediate full subposets containing
`\underline{U}`. -/
theorem germClosure_and_intermediate_isGermExtension (U : Type*) [PartialOrder U] [Finite U] :
    IsGermExtension (germBase U) ∧
      ∀ S : Set (GermClosure U), germBase U ⊆ S →
        IsGermExtension {x : S | (x : GermClosure U) ∈ germBase U} :=
  ⟨isGermExtension_germBase U, fun _ hSub ↦ isGermExtension_germBase_of_subset hSub⟩

section UniversalMap

variable {U : Type*} [PartialOrder U] [Finite U] {S : Type*} [PartialOrder S] [Finite S]

/-- Given an order embedding `f : U ↪o S` making `S` a germ extension of `Set.range f`,
`germExtensionMap f hExt` is the canonical full poset embedding `S ↪o G(U)` extending
`u ↦ \underline{u}`. -/
def germExtensionMap (f : U ↪o S) (hExt : IsGermExtension (Set.range f)) :
    S ↪o GermClosure U where
  toFun s :=
    ⟨⟨{u : U | f u ≤ s}, fun _ _ hba ha ↦ le_trans (f.monotone hba) ha⟩, by
      rw [mem_germClosureSet_iff, mem_germLambdaSet_iff, mem_germHatSet_iff]
      rcases exists_lowerCone_or_strictLowerSet_of_isGermExtension hExt s with
        ⟨B, hBU, hCone⟩ | ⟨r, hrGerm, hStrict⟩
      · refine Or.inl ⟨f ⁻¹' B, SetLike.ext fun u ↦ ?_⟩
        have hu : (⟨f u, u, rfl⟩ : Set.range f) ∈ principalLowerIn (Set.range f) s ↔
            (⟨f u, u, rfl⟩ : Set.range f) ∈ lowerCone (Set.range f) B := by
          rw [hCone]
        simp only [mem_principalLowerIn_iff, mem_lowerCone_iff] at hu
        change f u ≤ s ↔ u ∈ lowerConeIn (f ⁻¹' B)
        rw [mem_lowerConeIn_iff, hu]
        refine ⟨fun h b hb ↦ (f.le_iff_le).mp (h (f b) hb), fun h b hb ↦ ?_⟩
        obtain ⟨b', rfl⟩ := hBU hb
        exact (f.le_iff_le).mpr (h b' hb)
      · let e : U ≃o Set.range f := f.orderIso
        refine Or.inr ⟨e.symm r, (isGerm_orderIso_iff e.symm).mpr hrGerm, SetLike.ext fun u ↦ ?_⟩
        have hu : e u ∈ principalLowerIn (Set.range f) s ↔ e u ∈ LowerSet.Iio r := by
          rw [hStrict]
        simp only [mem_principalLowerIn_iff, LowerSet.mem_Iio_iff] at hu
        change f u ≤ s ↔ u < e.symm r
        exact hu.trans (OrderIso.lt_symm_apply e).symm⟩
  inj' s t hEq := by
    refine hExt.detects.ext ?_
    refine SetLike.ext fun ⟨_, u, rfl⟩ ↦ ?_
    rw [mem_principalLowerIn_iff, mem_principalLowerIn_iff]
    have hu : (⟨{v : U | f v ≤ s}, fun _ _ hba ha ↦ le_trans (f.monotone hba) ha⟩ : LowerSet U) =
        ⟨{v : U | f v ≤ t}, fun _ _ hba ha ↦ le_trans (f.monotone hba) ha⟩ :=
      congrArg Subtype.val hEq
    exact Set.ext_iff.mp (congrArg LowerSet.carrier hu) u
  map_rel_iff' {s t} :=
    ⟨fun hst ↦ hExt.detects.le_iff.mpr fun ⟨_, u, rfl⟩ hu ↦
      SetLike.mem_coe.mpr (mem_principalLowerIn_iff.mpr
        (hst (mem_principalLowerIn_iff.mp (SetLike.mem_coe.mp hu)))),
      fun hst _ hu ↦ le_trans hu hst⟩

omit [Finite U] in
@[simp]
lemma coe_germExtensionMap_apply (f : U ↪o S) (hExt : IsGermExtension (Set.range f))
    (s : S) :
    ((germExtensionMap f hExt s).1 : Set U) = {u : U | f u ≤ s} := by rfl

omit [Finite U] in
@[simp]
lemma germExtensionMap_apply_eq (f : U ↪o S) (hExt : IsGermExtension (Set.range f))
    (u : U) :
    germExtensionMap f hExt (f u) = germEmbed U u := by
  refine Subtype.ext (SetLike.ext fun v ↦ ?_)
  change v ∈ ((germExtensionMap f hExt (f u)).1 : Set U) ↔ v ∈ (germEmbed U u).1
  rw [coe_germExtensionMap_apply, coe_germEmbed, Set.mem_ofPred_eq, LowerSet.mem_Iic_iff]
  exact f.le_iff_le

/-- Uniqueness in the universal property of `G(U)`: any full poset embedding `j : S ↪o G(U)`
satisfying `j (f u) = \underline{u}` for all `u ∈ U` equals `germExtensionMap f hExt`. -/
theorem germExtensionMap_unique (f : U ↪o S) (hExt : IsGermExtension (Set.range f))
    (j : S ↪o GermClosure U) (hj : ∀ u : U, j (f u) = germEmbed U u) :
    j = germExtensionMap f hExt := by
  refine RelEmbedding.ext fun s ↦ (isGermExtension_germBase U).detects.ext ?_
  refine SetLike.ext fun x ↦ ?_
  obtain ⟨u, hu⟩ := mem_germBase_iff.mp x.2
  have hxEq : (x : GermClosure U) = germEmbed U u := hu.symm
  rw [mem_principalLowerIn_iff, mem_principalLowerIn_iff, hxEq]
  nth_rw 1 [← hj u]
  rw [j.le_iff_le, germEmbed_le_iff]
  change f u ≤ s ↔ u ∈ ((germExtensionMap f hExt s).1 : Set U)
  rw [coe_germExtensionMap_apply, Set.mem_ofPred_eq]

/-- Canonical order isomorphism from `S` onto its image `Set.range (germExtensionMap f hExt)` in
`G(U)`. -/
noncomputable def germExtensionIso (f : U ↪o S) (hExt : IsGermExtension (Set.range f)) :
    S ≃o Set.range (germExtensionMap f hExt) :=
  (germExtensionMap f hExt).orderIso

/-- Universal property of the germ closure (order-embedding form): if `S` is a finite poset with
an order embedding `f : U ↪o S` making `S` a germ extension of `Set.range f`, then there exists a
unique full subposet `S' ⊆ G(U)` and order isomorphism `j : S ≃o S'` such that
`j (f u) = \underline{u}` for all `u : U`. -/
theorem germClosure_universal_embedding (f : U ↪o S)
    (hExt : IsGermExtension (Set.range f)) :
    ∃! p : Σ S' : Set (GermClosure U), S ≃o S',
      ∀ u : U, (p.2 (f u) : GermClosure U) = germEmbed U u := by
  let j₀ : S ↪o GermClosure U := germExtensionMap f hExt
  refine ⟨⟨Set.range j₀, germExtensionIso f hExt⟩, fun u ↦ ?_, ?_⟩
  · change j₀ (f u) = germEmbed U u
    exact germExtensionMap_apply_eq f hExt u
  · rintro ⟨S', j'⟩ hj'
    let e' : S ↪o GermClosure U := j'.toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ S'))
    have he' : e' = j₀ := germExtensionMap_unique f hExt e' fun u ↦ hj' u
    have hS' : S' = Set.range j₀ := by
      ext x
      refine ⟨fun hx ↦ ?_, ?_⟩
      · obtain ⟨s, hs⟩ := j'.surjective ⟨x, hx⟩
        refine ⟨s, ?_⟩
        calc
          j₀ s = e' s := (DFunLike.congr_fun he' s).symm
          _ = (j' s : GermClosure U) := rfl
          _ = x := congrArg Subtype.val hs
      · rintro ⟨s, rfl⟩
        have hMem : j₀ s = (j' s : GermClosure U) := (DFunLike.congr_fun he' s).symm
        exact hMem ▸ (j' s).2
    subst hS'
    congr 1
    apply RelIso.ext
    intro s
    apply Subtype.ext
    exact DFunLike.congr_fun he' s

end UniversalMap

/-- Universal property of the germ closure (full-subposet form): if `S` is a finite poset
containing `U` as a full subposet such that `S` is a germ extension of `U`, then there exists a
unique full subposet `S' ⊆ G(U)` and order isomorphism `j : S ≃o S'` such that
`j u = \underline{u}` for all `u : U`. -/
theorem germClosure_universal_subposet {S : Type*} [PartialOrder S] [Finite S]
    (U : Set S) (hExt : IsGermExtension U) :
    ∃! p : Σ S' : Set (GermClosure U), S ≃o S',
      ∀ u : U, (p.2 (u : S) : GermClosure U) = germEmbed U u := by
  let f : U ↪o S := OrderEmbedding.subtype (· ∈ U)
  have hExtRange : IsGermExtension (Set.range f) := by
    change IsGermExtension (Set.range (Subtype.val : U → S))
    rw [Subtype.range_coe]
    exact hExt
  exact germClosure_universal_embedding f hExtRange

end UniversalProperty

end Papers.arxiv_2012_05171
