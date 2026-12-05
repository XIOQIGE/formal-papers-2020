module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "Intersection of a partitional
   and a general infinite matroid", arXiv:2009.07205 (Discrete Mathematics 344 (2021), 112514,
   https://doi.org/10.1016/j.disc.2021.112514), https://arxiv.org/abs/2009.07205. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.InfiniteUniform

/-!
# Preliminaries: Infinite Matroids, Uniform Matroids, and the Intersection Conjecture

This module formalizes the mathematical content of Sections 1 and 2 of Attila Joó,
*Intersection of a partitional and a general infinite matroid* (`arXiv:2009.07205`,
*Discrete Mathematics* **344** (2021), 112514; `main.tex`, lines 105–384), building on `Mathlib`'s
B-matroid hierarchy (`Matroid α`) and `PaperLib.Combinatorics.Matroid.InfiniteUniform`:

1. **B-matroid independence axioms, finitary circuits, finite-base equicardinality, and `span_M`**:
   the 4-axiom Bruhn–Diestel–Kriesell–Pendavingh–Wollan independence characterization
   `Papers.arxiv_2009_07205.IsBMatroidIndep` and its unique matroid realization
   `Papers.arxiv_2009_07205.existsUnique_matroid_of_isBMatroidIndep`, the circuit properties of
   finitary matroids `Papers.arxiv_2009_07205.finitary_isCircuit_axioms`, finite-base
   equicardinality `Papers.arxiv_2009_07205.isBase_finite_and_ncard_eq_of_finite` and
   `Papers.arxiv_2009_07205.isBase_cardinalMk_eq_of_finite`, and the contraction-dependence formula
   `Papers.arxiv_2009_07205.closure_eq_union_contract_dep` identifying `Matroid.closure` with
   `span_M`.
2. **Mod-finite power-set poset `𝒫(α) / fin` and the Bowler–Geschke equivalence**:
   the symmetric-difference-finite quotient poset `Papers.arxiv_2009_07205.ModFin α` ordered by
   almost-inclusion `[X] ⊆* [Y] ↔ (X \ Y).Finite`, line-dense families
   `Papers.arxiv_2009_07205.ModFin.IsLineDense`, nontrivial line-dense antichains
   `Papers.arxiv_2009_07205.ModFin.IsNontrivialLineDenseAntichain`, the open set-theoretic
   existence statement `Papers.arxiv_2009_07205.ExistsNontrivialLineDenseModFinAntichain`, and the
   unconditional equivalence (under standard Lean axioms)
   `Papers.arxiv_2009_07205.exists_isUniform_not_finitary_not_cofinitary_iff` (and its arbitrary
   ground-set form
   `Papers.arxiv_2009_07205.exists_isUniform_ground_eq_not_finitary_not_cofinitary_iff`) between the
   existence of a uniform matroid that is neither finitary nor cofinitary and the existence of a
   nontrivial line-dense antichain in `𝒫(E) / fin`.
3. **Countable partitional matroid intersection question**:
   the statement (under standard Lean axioms)
   `Papers.arxiv_2009_07205.CountablePartitionalIntersectionQuestion` (and carrier-indexed
   `Papers.arxiv_2009_07205.CountablePartitionalIntersectionQuestionFor`), its deduction from
   Nash-Williams's Matroid Intersection Conjecture, and its universe-polymorphic reduction to
   `Matroid ℕ` (`Papers.arxiv_2009_07205.countablePartitionalIntersectionQuestion_iff_nat`).

## Main declarations

- `Papers.arxiv_2009_07205.IsBMatroidIndep`, `Papers.arxiv_2009_07205.isBMatroidIndep_indep`,
  `Papers.arxiv_2009_07205.existsUnique_matroid_of_isBMatroidIndep`,
  `Papers.arxiv_2009_07205.isBMatroidIndep_iff_exists_matroid`:
  the 4-axiom B-matroid independence predicate and canonical equivalence with `Matroid α`.
- `Papers.arxiv_2009_07205.finitary_isCircuit_axioms`,
  `Papers.arxiv_2009_07205.isBase_finite_and_ncard_eq_of_finite`,
  `Papers.arxiv_2009_07205.isBase_cardinalMk_eq_of_finite`,
  `Papers.arxiv_2009_07205.closure_eq_union_contract_dep`: finitary circuits, finite-base
  equicardinality, and `span_M` contraction-dependence characterization.
- `Papers.arxiv_2009_07205.modFinSetoid`, `Papers.arxiv_2009_07205.ModFin`,
  `Papers.arxiv_2009_07205.ModFin.IsLineDense`,
  `Papers.arxiv_2009_07205.ModFin.IsNontrivialLineDenseAntichain`,
  `Papers.arxiv_2009_07205.ExistsNontrivialLineDenseModFinAntichain`,
  `Papers.arxiv_2009_07205.exists_isUniform_not_finitary_not_cofinitary_iff`,
  `Papers.arxiv_2009_07205.exists_isUniform_ground_eq_not_finitary_not_cofinitary_iff`:
  `𝒫(α) / fin` under `⊆*` and the unconditional standard-Lean-axioms Bowler–Geschke uniform
  matroid equivalence.
- `Papers.arxiv_2009_07205.CountablePartitionalIntersectionQuestionFor`,
  `Papers.arxiv_2009_07205.CountablePartitionalIntersectionQuestion`,
  `Papers.arxiv_2009_07205.countablePartitional_of_matroidIntersectionConjectureFor`,
  `Papers.arxiv_2009_07205.countablePartitional_of_matroidIntersectionConjecture`,
  `Papers.arxiv_2009_07205.countablePartitionalIntersectionQuestion_iff_nat`: the countable
  partitional intersection question and its reduction to `Matroid ℕ`.

## Source correspondence

In `main.tex` (Sections 1–2, lines 105–384):
- Section 1.1 circuits & Section 2.1 circuits (lines 111–117, 293–294):
  `Papers.arxiv_2009_07205.finitary_isCircuit_axioms`.
- Section 1.1 Conjecture 1.1 (lines 125–132): `Matroid.HasIntersectionProperty`,
  `Matroid.MatroidIntersectionConjectureFor`, `Matroid.MatroidIntersectionConjecture`,
  `Matroid.FinitaryMatroidIntersectionConjectureFor`,
  `Matroid.FinitaryMatroidIntersectionConjecture` (from `InfiniteUniform`).
- Section 1.1 B-matroid axioms (i)–(iv) (lines 166–180, 282–283):
  `Papers.arxiv_2009_07205.IsBMatroidIndep`, `Papers.arxiv_2009_07205.isBMatroidIndep_indep`,
  `Papers.arxiv_2009_07205.existsUnique_matroid_of_isBMatroidIndep`,
  `Papers.arxiv_2009_07205.isBMatroidIndep_iff_exists_matroid`.
- Section 1.2 non-matroid obstruction & Definition 1.2 (lines 194–209):
  `Matroid.not_maximal_subset_card_le`, `Matroid.not_exists_matroid_indep_iff_card_le`,
  `Matroid.IsUniform`, `Matroid.Cofinitary`, `Matroid.isUniform_unifOn`, `Matroid.unifOn_finitary`,
  `Matroid.unifOn_dual_cofinitary` (from `InfiniteUniform`).
- Section 1.2 Question 1.3 (lines 226–248): `Papers.arxiv_2009_07205.modFinSetoid`,
  `Papers.arxiv_2009_07205.ModFin`, `Papers.arxiv_2009_07205.ModFin.IsLineDense`,
  `Papers.arxiv_2009_07205.ModFin.IsNontrivialLineDenseAntichain`,
  `Papers.arxiv_2009_07205.ExistsNontrivialLineDenseModFinAntichain`,
  `Papers.arxiv_2009_07205.not_existsNontrivialLineDenseModFinAntichain_of_finite`,
  `Papers.arxiv_2009_07205.exists_isUniform_not_finitary_not_cofinitary_iff`,
  `Papers.arxiv_2009_07205.exists_isUniform_ground_eq_not_finitary_not_cofinitary_iff`.
- Section 1.3 partitional matroids & Question 1.5 (lines 251–271, 312–318): `Matroid.disjointSigma`,
  `Matroid.IsPartitional`, `Matroid.IsUniform.hasIntersectionProperty_right` (from
  `InfiniteUniform`), `Papers.arxiv_2009_07205.CountablePartitionalIntersectionQuestionFor`,
  `Papers.arxiv_2009_07205.CountablePartitionalIntersectionQuestion`,
  `Papers.arxiv_2009_07205.countablePartitional_of_matroidIntersectionConjectureFor`,
  `Papers.arxiv_2009_07205.countablePartitional_of_matroidIntersectionConjecture`,
  `Papers.arxiv_2009_07205.countablePartitionalIntersectionQuestion_iff_nat`.
- Section 2.1 Fact 2.1 (lines 288–292) & `span_M` (lines 305–307):
  `Papers.arxiv_2009_07205.isBase_finite_and_ncard_eq_of_finite`,
  `Papers.arxiv_2009_07205.isBase_cardinalMk_eq_of_finite`,
  `Papers.arxiv_2009_07205.closure_eq_union_contract_dep`.
- Section 2.2 Propositions 2.2, 2.5, 2.6 & Corollaries 2.3, 2.4:
  `Matroid.isUniform_iff_indep_or_spanning`, `Matroid.IsUniform.dual`,
  `Matroid.IsUniform.of_isMinor`, `Matroid.IsUniform.exists_isBase_indep_or_isBase_indep`,
  `Matroid.IsUniform.eq_freeOn_or_exists_eq_unifOn`, `Matroid.isUniform_and_finitary_iff`,
  `Matroid.isUniform_and_cofinitary_iff`, `Matroid.IsUniform.isBase_of_mem_closure`
  (from `InfiniteUniform`).
-/

public section

open Set Function Matroid

universe u

namespace Papers.arxiv_2009_07205

/-! ### 1. B-Matroid Independence Axioms, Finitary Circuits, Finite Bases, and `span_M` -/

section GeneralPreliminaries
variable {α : Type*}

/-- The Bruhn–Diestel–Kriesell–Pendavingh–Wollan independence axioms for a B-matroid `(E, ℐ)`:
`ℐ ⊆ 𝒫(E)`, `(i)` `∅ ∈ ℐ`, `(ii)` `ℐ` is downward closed under `⊆`, `(iii)` every non-maximal
member `I ∈ ℐ` can be augmented by an element of any `⊆`-maximal member `J ∈ ℐ`, and `(iv)` every
`I ∈ ℐ` with `I ⊆ X ⊆ E` extends to a `⊆`-maximal element of `{K ∈ ℐ | K ⊆ X}`. -/
@[expose]
def IsBMatroidIndep (E : Set α) (ℐ : Set (Set α)) : Prop :=
  (∀ ⦃I⦄, I ∈ ℐ → I ⊆ E) ∧ ∅ ∈ ℐ ∧ (∀ ⦃I J⦄, J ∈ ℐ → I ⊆ J → I ∈ ℐ) ∧
    (∀ ⦃I J⦄, I ∈ ℐ → Maximal (· ∈ ℐ) J → ¬ Maximal (· ∈ ℐ) I → ∃ e ∈ J \ I, insert e I ∈ ℐ) ∧
    (∀ ⦃X⦄, X ⊆ E → ∀ ⦃I⦄, I ∈ ℐ → I ⊆ X → ∃ B, I ⊆ B ∧ Maximal (fun K ↦ K ∈ ℐ ∧ K ⊆ X) B)

/-- Unfolded definition of `IsBMatroidIndep`. -/
lemma isBMatroidIndep_def {E : Set α} {ℐ : Set (Set α)} :
    IsBMatroidIndep E ℐ ↔
      (∀ ⦃I⦄, I ∈ ℐ → I ⊆ E) ∧ ∅ ∈ ℐ ∧ (∀ ⦃I J⦄, J ∈ ℐ → I ⊆ J → I ∈ ℐ) ∧
        (∀ ⦃I J⦄, I ∈ ℐ → Maximal (· ∈ ℐ) J → ¬ Maximal (· ∈ ℐ) I →
          ∃ e ∈ J \ I, insert e I ∈ ℐ) ∧
        (∀ ⦃X⦄, X ⊆ E → ∀ ⦃I⦄, I ∈ ℐ → I ⊆ X →
          ∃ B, I ⊆ B ∧ Maximal (fun K ↦ K ∈ ℐ ∧ K ⊆ X) B) := Iff.rfl

/-- Logical characterization of `IsBMatroidIndep`. -/
theorem isBMatroidIndep_iff {E : Set α} {ℐ : Set (Set α)} :
    IsBMatroidIndep E ℐ ↔
      (∀ ⦃I⦄, I ∈ ℐ → I ⊆ E) ∧ ∅ ∈ ℐ ∧ (∀ ⦃I J⦄, J ∈ ℐ → I ⊆ J → I ∈ ℐ) ∧
        (∀ ⦃I J⦄, I ∈ ℐ → Maximal (· ∈ ℐ) J → ¬ Maximal (· ∈ ℐ) I →
          ∃ e ∈ J \ I, insert e I ∈ ℐ) ∧
        (∀ ⦃X⦄, X ⊆ E → ∀ ⦃I⦄, I ∈ ℐ → I ⊆ X →
          ∃ B, I ⊆ B ∧ Maximal (fun K ↦ K ∈ ℐ ∧ K ⊆ X) B) := Iff.rfl

/-- The family of independent sets `Set.ofPred M.Indep` of every `M : Matroid α` satisfies the
B-matroid independence axioms on `M.E`. -/
theorem isBMatroidIndep_indep (M : Matroid α) : IsBMatroidIndep M.E (Set.ofPred M.Indep) := by
  refine ⟨fun _ hI ↦ hI.subset_ground, M.empty_indep, fun _ _ hJ hIJ ↦ hJ.subset hIJ,
    fun I J hI hJ hnotI ↦ ?_, fun X hXE I hI hIX ↦ M.maximality X hXE I hI hIX⟩
  exact hI.exists_insert_of_not_isBase (fun hIb ↦ hnotI (isBase_iff_maximal_indep.mp hIb))
    (isBase_iff_maximal_indep.mpr hJ)

/-- Every family `ℐ` satisfying `IsBMatroidIndep E ℐ` is the independent-set family of a unique
matroid `M : Matroid α` with ground set `E`. -/
theorem existsUnique_matroid_of_isBMatroidIndep {E : Set α} {ℐ : Set (Set α)}
    (h : IsBMatroidIndep E ℐ) :
    ∃! M : Matroid α, M.E = E ∧ Set.ofPred M.Indep = ℐ := by
  obtain ⟨hsub, hemp, hdown, haug, hmax⟩ := h
  let M₀ : Matroid α :=
    (IndepMatroid.mk E (· ∈ ℐ) hemp (fun _ _ hJ hIJ ↦ hdown hJ hIJ)
      (fun _ _ hI hnotI hB ↦ haug hI hB hnotI) (fun X hXE I hI hIX ↦ hmax hXE hI hIX)
      (fun _ hI ↦ hsub hI)).matroid
  refine ⟨M₀, ⟨rfl, rfl⟩, fun M' ⟨hM'E, hM'I⟩ ↦ ext_indep hM'E fun I _ ↦ ?_⟩
  change I ∈ Set.ofPred M'.Indep ↔ I ∈ ℐ
  rw [hM'I]

/-- A set family `ℐ` satisfies `IsBMatroidIndep E ℐ` if and only if it is the independent-set
family of a matroid `M : Matroid α` on ground set `E`. -/
theorem isBMatroidIndep_iff_exists_matroid {E : Set α} {ℐ : Set (Set α)} :
    IsBMatroidIndep E ℐ ↔ ∃ M : Matroid α, M.E = E ∧ Set.ofPred M.Indep = ℐ :=
  ⟨fun h ↦ (existsUnique_matroid_of_isBMatroidIndep h).exists,
    fun ⟨M, hME, hMI⟩ ↦ hME ▸ hMI ▸ isBMatroidIndep_indep M⟩

/-- In a finitary matroid `M`, every dependent set contains a circuit, and the circuits form a
family of finite nonempty pairwise `⊆`-incomparable subsets of `M.E` satisfying circuit
elimination. -/
theorem finitary_isCircuit_axioms (M : Matroid α) [M.Finitary] :
    (∀ ⦃D⦄, M.Dep D → ∃ C ⊆ D, M.IsCircuit C) ∧
      (∀ ⦃C⦄, M.IsCircuit C → C ⊆ M.E ∧ C.Finite ∧ C.Nonempty) ∧
      IsAntichain (· ⊆ ·) (Set.ofPred M.IsCircuit) ∧
      ∀ ⦃C₀ C₁ e⦄, M.IsCircuit C₀ → M.IsCircuit C₁ → C₀ ≠ C₁ → e ∈ C₀ ∩ C₁ →
        ∃ C₂, M.IsCircuit C₂ ∧ C₂ ⊆ (C₀ ∪ C₁) \ {e} := by
  refine ⟨fun _ hD ↦ hD.exists_isCircuit_subset,
    fun _ hC ↦ ⟨hC.subset_ground, hC.finite, hC.nonempty⟩, isCircuit_antichain,
    fun C₀ C₁ e hC₀ hC₁ hne _ ↦ ?_⟩
  obtain ⟨C₂, hC₂sub, hC₂⟩ := hC₀.elimination hC₁ hne e
  exact ⟨C₂, hC₂, hC₂sub⟩

/-- If a matroid `M` admits a finite base `B`, then every base `B'` of `M` is finite and has the
same `Set.ncard` as `B`. -/
theorem isBase_finite_and_ncard_eq_of_finite {M : Matroid α} {B B' : Set α}
    (hB : M.IsBase B) (hBfin : B.Finite) (hB' : M.IsBase B') :
    B'.Finite ∧ B'.ncard = B.ncard := by
  have henc : B'.encard = B.encard := hB'.encard_eq_encard_of_isBase hB
  exact ⟨(finite_iff_finite_of_encard_eq_encard henc).mpr hBfin,
    by rw [ncard_def, henc, ← ncard_def]⟩

/-- If a matroid `M` admits a finite base `B`, then every base `B'` of `M` has the same cardinal
`Cardinal.mk B' = Cardinal.mk B`. -/
theorem isBase_cardinalMk_eq_of_finite {M : Matroid α} {B B' : Set α}
    (hB : M.IsBase B) (hBfin : B.Finite) (hB' : M.IsBase B') :
    Cardinal.mk B' = Cardinal.mk B := by
  obtain ⟨hB'fin, hncard⟩ := isBase_finite_and_ncard_eq_of_finite hB hBfin hB'
  rw [← Set.cast_ncard hB'fin, ← Set.cast_ncard hBfin, hncard]

/-- For every subset `X ⊆ M.E`, the closure `M.closure X` (`span_M(X)`) equals the union of `X`
with those elements `e ∈ M.E \ X` whose singleton `{e}` is dependent in the contraction `M ／ X`. -/
theorem closure_eq_union_contract_dep {M : Matroid α} {X : Set α} (hX : X ⊆ M.E) :
    M.closure X = X ∪ {e ∈ M.E \ X | (M ／ X).Dep {e}} := by
  ext e
  simp only [mem_union, mem_ofPred_eq, mem_sdiff, singleton_dep, contract_isLoop_iff_mem_closure]
  refine ⟨fun he ↦ (em (e ∈ X)).elim Or.inl fun heX ↦
    Or.inr ⟨⟨M.closure_subset_ground X he, heX⟩, he, heX⟩,
    fun h ↦ h.elim (fun heX ↦ M.subset_closure X hX heX) fun h' ↦ h'.2.1⟩

end GeneralPreliminaries

/-! ### 2. The Poset `𝒫(α) / fin` (`ModFin`) and Nontrivial Line-Dense Antichains -/

/-- The equivalence relation on `Set α` identifying sets `X` and `Y` whose symmetric difference
`symmDiff X Y` is finite. -/
@[expose]
def modFinSetoid (α : Type u) : Setoid (Set α) where
  r X Y := (symmDiff X Y).Finite
  iseqv :=
    { refl := fun X ↦ by simp
      symm := fun h ↦ by rwa [symmDiff_comm]
      trans := fun {X Y Z} hXY hYZ ↦
        (hXY.union hYZ).subset fun a ha ↦ by
          simp only [Set.mem_symmDiff, mem_union] at ha ⊢
          rcases ha with ⟨haX, haZ⟩ | ⟨haZ, haX⟩
          · exact (em (a ∈ Y)).elim (fun haY ↦ Or.inr (Or.inl ⟨haY, haZ⟩))
              (fun haY ↦ Or.inl (Or.inl ⟨haX, haY⟩))
          · exact (em (a ∈ Y)).elim (fun haY ↦ Or.inl (Or.inr ⟨haY, haX⟩))
              (fun haY ↦ Or.inr (Or.inr ⟨haZ, haY⟩)) }

/-- Unfolded relation of `modFinSetoid`. -/
lemma modFinSetoid_def (α : Type u) :
    (modFinSetoid α).r = fun X Y : Set α ↦ (symmDiff X Y).Finite := rfl

/-- Two sets are related by `modFinSetoid α` iff their symmetric difference is finite. -/
@[simp, grind =]
theorem modFinSetoid_rel_iff {α : Type u} {X Y : Set α} :
    modFinSetoid α X Y ↔ (symmDiff X Y).Finite := Iff.rfl

/-- The quotient `𝒫(α) / fin` of `Set α` by finite symmetric difference (`modFinSetoid α`). -/
@[expose]
def ModFin (α : Type u) : Type u := Quotient (modFinSetoid α)

namespace ModFin

/-- Equivalence class `[X] ∈ 𝒫(α) / fin` of a subset `X : Set α` modulo finite sets. -/
@[expose]
def mk {α : Type u} (X : Set α) : ModFin α := Quotient.mk (modFinSetoid α) X

/-- Unfolded definition of `ModFin.mk`. -/
lemma mk_def {α : Type u} (X : Set α) : mk X = Quotient.mk (modFinSetoid α) X := rfl

/-- Two mod-finite classes coincide iff the symmetric difference of their representatives is
finite. -/
@[simp, grind =]
theorem mk_eq_mk_iff {α : Type u} {X Y : Set α} :
    mk X = mk Y ↔ (symmDiff X Y).Finite := Quotient.eq (r := modFinSetoid α)

/-- Quotient induction principle for `ModFin α`. -/
theorem ind {α : Type u} {motive : ModFin α → Prop}
    (h : ∀ X : Set α, motive (mk X)) (x : ModFin α) : motive x := Quotient.ind h x

/-- Argument-first quotient induction principle for `ModFin α`. -/
theorem inductionOn {α : Type u} {motive : ModFin α → Prop}
    (x : ModFin α) (h : ∀ X : Set α, motive (mk X)) : motive x := Quotient.inductionOn x h

/-- Partial order on `ModFin α` given by almost-inclusion `[X] ≤ [Y] ↔ (X \ Y).Finite`. -/
instance instPartialOrder {α : Type u} : PartialOrder (ModFin α) where
  le := Quotient.lift₂ (fun X Y : Set α ↦ (X \ Y).Finite) fun X₁ Y₁ X₂ Y₂ hX hY ↦
    let hX' : (symmDiff X₁ X₂).Finite := hX
    let hY' : (symmDiff Y₁ Y₂).Finite := hY
    propext ⟨fun h ↦ ((hX'.union h).union hY').subset fun a ⟨haX₂, haY₂⟩ ↦
      (em (a ∈ X₁)).elim
        (fun haX₁ ↦ (em (a ∈ Y₁)).elim (fun haY₁ ↦ Or.inr (Or.inl ⟨haY₁, haY₂⟩))
          (fun haY₁ ↦ Or.inl (Or.inr ⟨haX₁, haY₁⟩)))
        (fun haX₁ ↦ Or.inl (Or.inl (Or.inr ⟨haX₂, haX₁⟩))),
      fun h ↦ ((hX'.union h).union hY').subset fun a ⟨haX₁, haY₁⟩ ↦
        (em (a ∈ X₂)).elim
          (fun haX₂ ↦ (em (a ∈ Y₂)).elim (fun haY₂ ↦ Or.inr (Or.inr ⟨haY₂, haY₁⟩))
            (fun haY₂ ↦ Or.inl (Or.inr ⟨haX₂, haY₂⟩)))
          (fun haX₂ ↦ Or.inl (Or.inl (Or.inl ⟨haX₁, haX₂⟩)))⟩
  le_refl := Quotient.ind fun X ↦ by change (X \ X).Finite; simp
  le_trans x y z := Quotient.inductionOn₃ x y z fun X Y Z hXY hYZ ↦
    (hXY.union hYZ).subset fun a ⟨haX, haZ⟩ ↦
      (em (a ∈ Y)).elim (fun haY ↦ Or.inr ⟨haY, haZ⟩) (fun haY ↦ Or.inl ⟨haX, haY⟩)
  le_antisymm x y := Quotient.inductionOn₂ x y fun X Y hXY hYX ↦
    Quotient.sound (by change (symmDiff X Y).Finite; rw [Set.symmDiff_def]; exact hXY.union hYX)

/-- Almost-inclusion characterization on `ModFin`: `mk X ≤ mk Y` iff `X \ Y` is finite. -/
@[simp, grind =]
theorem mk_le_mk_iff {α : Type u} {X Y : Set α} : mk X ≤ mk Y ↔ (X \ Y).Finite := Iff.rfl

/-- Strict almost-inclusion on `ModFin`: `mk X < mk Y` iff `X \ Y` is finite and `Y \ X` is
infinite. -/
theorem mk_lt_mk_iff {α : Type u} {X Y : Set α} :
    mk X < mk Y ↔ (X \ Y).Finite ∧ (Y \ X).Infinite := lt_iff_le_not_ge

/-- Bottom element `⊥ = [∅]` of `ModFin α`. -/
instance instOrderBot {α : Type u} : OrderBot (ModFin α) where
  bot := mk ∅
  bot_le := Quotient.ind fun X ↦ by change (∅ \ X).Finite; simp

/-- Top element `⊤ = [univ]` of `ModFin α`. -/
instance instOrderTop {α : Type u} : OrderTop (ModFin α) where
  top := mk univ
  le_top := Quotient.ind fun X ↦ by change (X \ univ).Finite; simp

/-- Bounded order structure on `ModFin α`. -/
instance instBoundedOrder {α : Type u} : BoundedOrder (ModFin α) where

/-- The equivalence class of `∅` is `⊥` in `ModFin α`. -/
@[simp] theorem mk_empty {α : Type u} : mk (∅ : Set α) = ⊥ := rfl

/-- The equivalence class of `univ` is `⊤` in `ModFin α`. -/
@[simp] theorem mk_univ {α : Type u} : mk (univ : Set α) = ⊤ := rfl

/-- A class `mk X` equals `⊥` in `ModFin α` iff `X` is finite. -/
@[simp, grind =]
theorem mk_eq_bot_iff {α : Type u} {X : Set α} : mk X = ⊥ ↔ X.Finite := by
  change mk X = mk ∅ ↔ X.Finite
  rw [mk_eq_mk_iff, Set.symmDiff_def]; simp

/-- A class `mk X` equals `⊤` in `ModFin α` iff `univ \ X` is finite. -/
@[simp, grind =]
theorem mk_eq_top_iff {α : Type u} {X : Set α} : mk X = ⊤ ↔ (univ \ X).Finite := by
  change mk X = mk univ ↔ (univ \ X).Finite
  rw [mk_eq_mk_iff, Set.symmDiff_def]; simp

/-- In `ModFin α`, `⊥ = ⊤` holds if and only if `α` is finite. -/
theorem bot_eq_top_iff_finite {α : Type u} : (⊥ : ModFin α) = ⊤ ↔ Finite α := by
  change mk (∅ : Set α) = ⊤ ↔ Finite α
  rw [mk_eq_top_iff, sdiff_empty, finite_univ_iff]

/-- Whenever `α` is infinite, `ModFin α` is nontrivial (`⊥ ≠ ⊤`). -/
@[expose]
instance instNontrivial {α : Type u} [Infinite α] : Nontrivial (ModFin α) :=
  ⟨⟨⊥, ⊤, fun h ↦ @_root_.not_finite α ‹Infinite α› (bot_eq_top_iff_finite.mp h)⟩⟩

/-- A family `𝒜 ⊆ 𝒫(α) / fin` is *line-dense* if for every comparable pair `x ≤ y` in
`ModFin α`, there exists `a ∈ 𝒜` with `a ≤ x`, `x ≤ a ≤ y`, or `y ≤ a`. -/
@[expose]
def IsLineDense {α : Type u} (𝒜 : Set (ModFin α)) : Prop :=
  ∀ x y : ModFin α, x ≤ y → ∃ a ∈ 𝒜, a ≤ x ∨ (x ≤ a ∧ a ≤ y) ∨ y ≤ a

/-- Unfolded definition of `ModFin.IsLineDense`. -/
lemma isLineDense_def {α : Type u} {𝒜 : Set (ModFin α)} :
    IsLineDense 𝒜 ↔ ∀ x y : ModFin α, x ≤ y → ∃ a ∈ 𝒜, a ≤ x ∨ (x ≤ a ∧ a ≤ y) ∨ y ≤ a :=
  Iff.rfl

/-- Logical characterization of `ModFin.IsLineDense`. -/
theorem isLineDense_iff {α : Type u} {𝒜 : Set (ModFin α)} :
    IsLineDense 𝒜 ↔ ∀ x y : ModFin α, x ≤ y → ∃ a ∈ 𝒜, a ≤ x ∨ (x ≤ a ∧ a ≤ y) ∨ y ≤ a :=
  Iff.rfl

/-- Every line-dense family in `ModFin α` is nonempty. -/
theorem IsLineDense.nonempty {α : Type u} {𝒜 : Set (ModFin α)} (h : IsLineDense 𝒜) :
    𝒜.Nonempty := by
  obtain ⟨a, ha, -⟩ := h ⊥ ⊥ le_rfl; exact ⟨a, ha⟩

/-- A family `𝒜 ⊆ 𝒫(α) / fin` is a *nontrivial line-dense antichain* if `(1)` `𝒜` is an antichain
under `≤`, `(2)` `𝒜` is line-dense in `ModFin α`, and `(3)` `𝒜 ≠ {⊥}` and `𝒜 ≠ {⊤}`. -/
@[expose]
def IsNontrivialLineDenseAntichain {α : Type u} (𝒜 : Set (ModFin α)) : Prop :=
  IsAntichain (· ≤ ·) 𝒜 ∧ IsLineDense 𝒜 ∧ 𝒜 ≠ {⊥} ∧ 𝒜 ≠ {⊤}

/-- Unfolded definition of `ModFin.IsNontrivialLineDenseAntichain`. -/
lemma isNontrivialLineDenseAntichain_def {α : Type u} {𝒜 : Set (ModFin α)} :
    IsNontrivialLineDenseAntichain 𝒜 ↔
      IsAntichain (· ≤ ·) 𝒜 ∧ IsLineDense 𝒜 ∧ 𝒜 ≠ {⊥} ∧ 𝒜 ≠ {⊤} := Iff.rfl

/-- Logical characterization of `ModFin.IsNontrivialLineDenseAntichain`. -/
theorem isNontrivialLineDenseAntichain_iff {α : Type u} {𝒜 : Set (ModFin α)} :
    IsNontrivialLineDenseAntichain 𝒜 ↔
      IsAntichain (· ≤ ·) 𝒜 ∧ IsLineDense 𝒜 ∧ 𝒜 ≠ {⊥} ∧ 𝒜 ≠ {⊤} := Iff.rfl

end ModFin

/-- Existence of a nontrivial line-dense antichain in `𝒫(α) / fin` (`ModFin α`). -/
@[expose]
def ExistsNontrivialLineDenseModFinAntichain (α : Type u) : Prop :=
  ∃ 𝒜 : Set (ModFin α), ModFin.IsNontrivialLineDenseAntichain 𝒜

/-- Unfolded definition of `ExistsNontrivialLineDenseModFinAntichain`. -/
lemma existsNontrivialLineDenseModFinAntichain_def (α : Type u) :
    ExistsNontrivialLineDenseModFinAntichain α ↔
      ∃ 𝒜 : Set (ModFin α), ModFin.IsNontrivialLineDenseAntichain 𝒜 := Iff.rfl

/-- Logical characterization of `ExistsNontrivialLineDenseModFinAntichain`. -/
theorem existsNontrivialLineDenseModFinAntichain_iff (α : Type u) :
    ExistsNontrivialLineDenseModFinAntichain α ↔
      ∃ 𝒜 : Set (ModFin α), ModFin.IsNontrivialLineDenseAntichain 𝒜 := Iff.rfl

/-- On any finite type `α`, `𝒫(α) / fin` collapses to a singleton and hence admits no nontrivial
line-dense antichain. -/
theorem not_existsNontrivialLineDenseModFinAntichain_of_finite {α : Type u} [Finite α] :
    ¬ ExistsNontrivialLineDenseModFinAntichain α := by
  rintro ⟨𝒜, -, hdense, hbot, -⟩
  obtain ⟨a₀, ha₀⟩ := hdense.nonempty
  have hall : ∀ x : ModFin α, x = ⊥ := ModFin.ind fun X ↦ ModFin.mk_eq_bot_iff.mpr (toFinite X)
  refine hbot (Subset.antisymm (fun x _ ↦ mem_singleton_iff.mpr (hall x)) ?_)
  rw [singleton_subset_iff, ← hall a₀]; exact ha₀

/-! ### 3. Proof (under standard Lean axioms) of the Bowler–Geschke Uniform Matroid Equivalence -/

section BowlerGeschke

private noncomputable def bgBaseFamily {α : Type u} (𝒜 : Set (ModFin α)) : Set (Set α) :=
  {B : Set α | ∃ c ∈ 𝒜, ModFin.mk B = c ∧ (B \ c.out).ncard = (c.out \ B).ncard}

private noncomputable def bgIndepFamily {α : Type u} (𝒜 : Set (ModFin α)) : Set (Set α) :=
  {I : Set α | ∃ B ∈ bgBaseFamily 𝒜, I ⊆ B}

private lemma mk_out_eq {α : Type u} (c : ModFin α) : ModFin.mk c.out = c :=
  Quotient.out_eq c

private lemma finite_sdiff_out_of_mk_eq {α : Type u} {X : Set α} {c : ModFin α}
    (hX : ModFin.mk X = c) : (X \ c.out).Finite ∧ (c.out \ X).Finite := by
  rwa [← mk_out_eq c, ModFin.mk_eq_mk_iff, Set.symmDiff_def, finite_union] at hX

private lemma out_mem_bgBaseFamily {α : Type u} {𝒜 : Set (ModFin α)} {c : ModFin α}
    (hc : c ∈ 𝒜) : c.out ∈ bgBaseFamily 𝒜 := ⟨c, hc, mk_out_eq c, rfl⟩

private lemma mem_bgIndepFamily_iff {α : Type u} {𝒜 : Set (ModFin α)} {I : Set α} :
    I ∈ bgIndepFamily 𝒜 ↔
      ∃ c ∈ 𝒜, ModFin.mk I < c ∨
        (ModFin.mk I = c ∧ (I \ c.out).ncard ≤ (c.out \ I).ncard) := by
  constructor
  · rintro ⟨B, ⟨c, hc, hBc, hBcard⟩, hIB⟩
    have hIc_le : ModFin.mk I ≤ c := by
      rw [← hBc, ModFin.mk_le_mk_iff, sdiff_eq_empty.mpr hIB]; exact finite_empty
    rcases lt_or_eq_of_le hIc_le with hlt | heq
    · exact ⟨c, hc, Or.inl hlt⟩
    · obtain ⟨hB_fin, -⟩ := finite_sdiff_out_of_mk_eq hBc
      obtain ⟨-, hI_fin⟩ := finite_sdiff_out_of_mk_eq heq
      refine ⟨c, hc, Or.inr ⟨heq, ?_⟩⟩
      calc (I \ c.out).ncard ≤ (B \ c.out).ncard :=
            ncard_le_ncard (sdiff_subset_sdiff_left hIB) hB_fin
        _ = (c.out \ B).ncard := hBcard
        _ ≤ (c.out \ I).ncard := ncard_le_ncard (sdiff_subset_sdiff_right hIB) hI_fin
  · rintro ⟨c, hc, hlt | ⟨heq, hle⟩⟩
    · rw [← mk_out_eq c, ModFin.mk_lt_mk_iff] at hlt
      obtain ⟨hI_fin, hrep_inf⟩ := hlt
      set m := (I \ c.out).ncard
      have hm_le : (m : ℕ∞) ≤ (c.out \ I).encard := by rw [hrep_inf.encard_eq]; exact le_top
      obtain ⟨S, hS_sub, hS_enc⟩ := exists_subset_encard_eq hm_le
      have hS_fin : S.Finite := finite_of_encard_eq_coe hS_enc
      have hS_ncard : S.ncard = m := by rw [ncard_def, hS_enc, ENat.toNat_natCast]
      set B := I ∪ ((c.out \ I) \ S)
      have hB_minus : B \ c.out = I \ c.out := by
        ext x; simp only [B, mem_sdiff, mem_union]
        exact ⟨fun ⟨hx, hnot⟩ ↦ ⟨hx.resolve_right fun h ↦ hnot h.1.1, hnot⟩,
          fun ⟨hxI, hnot⟩ ↦ ⟨Or.inl hxI, hnot⟩⟩
      have hrep_minus : c.out \ B = S := by
        ext x; simp only [B, mem_sdiff, mem_union]
        refine ⟨fun ⟨hxc, hnot⟩ ↦ by_contra fun hxS ↦
          hnot (Or.inr ⟨⟨hxc, fun hxI ↦ hnot (Or.inl hxI)⟩, hxS⟩),
          fun hxS ↦ ⟨(hS_sub hxS).1, fun h ↦
            h.elim (fun hxI ↦ (hS_sub hxS).2 hxI) fun hx ↦ hx.2 hxS⟩⟩
      have hBc : ModFin.mk B = c := by
        rw [← mk_out_eq c, ModFin.mk_eq_mk_iff, Set.symmDiff_def, hB_minus, hrep_minus]
        exact hI_fin.union hS_fin
      exact ⟨B, ⟨c, hc, hBc, by rw [hB_minus, hrep_minus, hS_ncard]⟩, subset_union_left⟩
    · obtain ⟨hI_fin, hrep_fin⟩ := finite_sdiff_out_of_mk_eq heq
      set m := (I \ c.out).ncard
      set r := (c.out \ I).ncard
      have hrm_le : ((r - m : ℕ) : ℕ∞) ≤ (c.out \ I).encard := by
        rw [← hrep_fin.cast_ncard_eq]; exact Nat.cast_le.mpr (Nat.sub_le r m)
      obtain ⟨T, hT_sub, hT_enc⟩ := exists_subset_encard_eq hrm_le
      have hT_fin : T.Finite := finite_of_encard_eq_coe hT_enc
      have hT_ncard : T.ncard = r - m := by rw [ncard_def, hT_enc, ENat.toNat_natCast]
      set B := I ∪ T
      have hB_minus : B \ c.out = I \ c.out := by
        ext x; simp only [B, mem_sdiff, mem_union]
        exact ⟨fun ⟨hx, hnot⟩ ↦ ⟨hx.resolve_right fun hxT ↦ hnot (hT_sub hxT).1, hnot⟩,
          fun ⟨hxI, hnot⟩ ↦ ⟨Or.inl hxI, hnot⟩⟩
      have hrep_minus : c.out \ B = (c.out \ I) \ T := by
        ext x; simp only [B, mem_sdiff, mem_union, not_or, and_assoc]
      have hBc : ModFin.mk B = c := by
        rw [← mk_out_eq c, ModFin.mk_eq_mk_iff, Set.symmDiff_def, hB_minus, hrep_minus]
        exact hI_fin.union hrep_fin.sdiff
      have hBcard : (B \ c.out).ncard = (c.out \ B).ncard := by
        rw [hB_minus, hrep_minus, ncard_sdiff hT_sub hT_fin, hT_ncard]
        change m = r - (r - m); omega
      exact ⟨B, ⟨c, hc, hBc, hBcard⟩, subset_union_left⟩

private lemma maximal_bgIndepFamily_iff {α : Type u} {𝒜 : Set (ModFin α)}
    (hanti : IsAntichain (· ≤ ·) 𝒜) {B : Set α} :
    Maximal (· ∈ bgIndepFamily 𝒜) B ↔ B ∈ bgBaseFamily 𝒜 := by
  constructor
  · intro hmax
    obtain ⟨B', hB', hBB'⟩ := hmax.prop
    exact (hmax.eq_of_subset ⟨B', hB', Subset.rfl⟩ hBB') ▸ hB'
  · intro hB
    refine ⟨⟨B, hB, Subset.rfl⟩, fun J hJ hBJ ↦ ?_⟩
    obtain ⟨c, hc, hBc, hBcard⟩ := hB
    obtain ⟨B', ⟨c', hc', hB'c', hB'card⟩, hJB'⟩ := hJ
    have hBB' : B ⊆ B' := hBJ.trans hJB'
    have hcc'_le : c ≤ c' := by
      rw [← hBc, ← hB'c', ModFin.mk_le_mk_iff, sdiff_eq_empty.mpr hBB']; exact finite_empty
    obtain rfl : c = c' := hanti.eq hc hc' hcc'_le
    obtain ⟨hB'_fin1, -⟩ := finite_sdiff_out_of_mk_eq hB'c'
    obtain ⟨-, hB_fin2⟩ := finite_sdiff_out_of_mk_eq hBc
    have hle1 := ncard_le_ncard (sdiff_subset_sdiff_left hBB') hB'_fin1
    have hle2 := ncard_le_ncard (sdiff_subset_sdiff_right hBB') hB_fin2
    have heq1 := eq_of_subset_of_ncard_le (sdiff_subset_sdiff_left hBB') (by omega) hB'_fin1
    have heq2 := eq_of_subset_of_ncard_le (sdiff_subset_sdiff_right hBB') (by omega) hB_fin2
    refine hJB'.trans fun x hxB' ↦ ?_
    by_cases hxc : x ∈ c.out
    · exact by_contra fun hxB ↦ (heq2.symm ▸ (⟨hxc, hxB⟩ : x ∈ c.out \ B) : x ∈ c.out \ B').2 hxB'
    · exact (heq1.symm ▸ (⟨hxB', hxc⟩ : x ∈ B' \ c.out) : x ∈ B \ c.out).1

private lemma mk_insert_eq_mk {α : Type u} (e : α) (I : Set α) :
    ModFin.mk (insert e I) = ModFin.mk I := by
  rw [ModFin.mk_eq_mk_iff]
  refine (finite_singleton e).subset fun x hx ↦ ?_
  simp only [Set.mem_symmDiff, mem_insert_iff, mem_singleton_iff] at hx ⊢
  rcases hx with ⟨rfl | hxI, hnotI⟩ | ⟨hxI, hnot⟩
  · rfl
  · exact (hnotI hxI).elim
  · exact (hnot (Or.inr hxI)).elim

private lemma insert_mem_bgIndepFamily_of_not_base {α : Type u} {𝒜 : Set (ModFin α)}
    {I : Set α} (hI : I ∈ bgIndepFamily 𝒜) (hnotB : I ∉ bgBaseFamily 𝒜) (e : α) :
    insert e I ∈ bgIndepFamily 𝒜 := by
  by_cases heI : e ∈ I
  · rwa [insert_eq_of_mem heI]
  rw [mem_bgIndepFamily_iff] at hI ⊢
  obtain ⟨c, hc, hlt | ⟨heq, hle⟩⟩ := hI
  · exact ⟨c, hc, Or.inl ((mk_insert_eq_mk e I).trans_lt hlt)⟩
  · have hlt_card : (I \ c.out).ncard < (c.out \ I).ncard :=
      hle.lt_of_ne fun heq_card ↦ hnotB ⟨c, hc, heq, heq_card⟩
    obtain ⟨hI_fin, hrep_fin⟩ := finite_sdiff_out_of_mk_eq heq
    refine ⟨c, hc, Or.inr ⟨(mk_insert_eq_mk e I).trans heq, ?_⟩⟩
    by_cases hec : e ∈ c.out
    · have h1 : insert e I \ c.out = I \ c.out := by
        ext x; simp only [mem_sdiff, mem_insert_iff]
        exact ⟨fun ⟨hx, hnot⟩ ↦ ⟨hx.resolve_left fun hxe ↦ hnot (hxe ▸ hec), hnot⟩,
          fun ⟨hxI, hnot⟩ ↦ ⟨Or.inr hxI, hnot⟩⟩
      have h2 : c.out \ insert e I = (c.out \ I) \ {e} := by
        ext x; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or, and_comm, and_assoc]
      have h3 : ((c.out \ I) \ {e}).ncard + 1 = (c.out \ I).ncard :=
        ncard_sdiff_singleton_add_one ⟨hec, heI⟩ hrep_fin
      rw [h1, h2]; omega
    · have h1 : insert e I \ c.out = insert e (I \ c.out) := by
        ext x; simp only [mem_sdiff, mem_insert_iff]
        refine ⟨fun ⟨hx, hnot⟩ ↦ hx.elim Or.inl fun hxI ↦ Or.inr ⟨hxI, hnot⟩, fun hx ↦ ?_⟩
        rcases hx with rfl | ⟨hxI, hnot⟩
        · exact ⟨Or.inl rfl, hec⟩
        · exact ⟨Or.inr hxI, hnot⟩
      have h2 : c.out \ insert e I = c.out \ I := by
        ext x; simp only [mem_sdiff, mem_insert_iff, not_or]
        exact ⟨fun ⟨hxc, _, hxI⟩ ↦ ⟨hxc, hxI⟩,
          fun ⟨hxc, hxI⟩ ↦ ⟨hxc, fun hxe ↦ hec (hxe ▸ hxc), hxI⟩⟩
      rw [h1, h2, ncard_insert_of_notMem (fun h : e ∈ I \ c.out ↦ heI h.1) hI_fin]; omega

private lemma exists_bgBase_between {α : Type u} {𝒜 : Set (ModFin α)} {X I : Set α}
    {c₀ : ModFin α} (hc₀ : c₀ ∈ 𝒜) (hX : X ∉ bgIndepFamily 𝒜) (hIX : I ⊆ X)
    (hc₀X : c₀ ≤ ModFin.mk X)
    (hc₀I : ModFin.mk I < c₀ ∨
      (ModFin.mk I = c₀ ∧ (I \ c₀.out).ncard ≤ (c₀.out \ I).ncard)) :
    ∃ B ∈ bgBaseFamily 𝒜, I ⊆ B ∧ B ⊆ X := by
  set R := c₀.out
  have hRX_fin : (R \ X).Finite := by rwa [← mk_out_eq c₀, ModFin.mk_le_mk_iff] at hc₀X
  have hIR_fin : (I \ R).Finite := ModFin.mk_le_mk_iff.mp
    ((mk_out_eq c₀).symm ▸ hc₀I.elim le_of_lt fun h ↦ le_of_eq h.1)
  set r := (R \ X).ncard
  set m := (I \ R).ncard
  set P := (X ∩ R) \ I
  have hRI_eq : R \ I = (R \ X) ∪ P := by
    ext x; simp only [P, mem_sdiff, mem_union, mem_inter_iff]
    exact ⟨fun ⟨hxR, hxI⟩ ↦ (em (x ∈ X)).elim (fun hxX ↦ Or.inr ⟨⟨hxX, hxR⟩, hxI⟩)
      (fun hxX ↦ Or.inl ⟨hxR, hxX⟩),
      fun hx ↦ hx.elim (fun ⟨hxR, hxX⟩ ↦ ⟨hxR, fun hxI ↦ hxX (hIX hxI)⟩)
        fun ⟨⟨_, hxR⟩, hxI⟩ ↦ ⟨hxR, hxI⟩⟩
  have hRI_disj : Disjoint (R \ X) P := disjoint_left.mpr fun _ hxRX hxP ↦ hxRX.2 hxP.1.1
  by_cases hrm : r ≤ m
  · have hmr_le : ((m - r : ℕ) : ℕ∞) ≤ P.encard := by
      rcases hc₀I with hlt | ⟨heq, hle_card⟩
      · rw [← mk_out_eq c₀, ModFin.mk_lt_mk_iff] at hlt
        rw [Set.Infinite.encard_eq fun hP_fin ↦ hlt.2 (hRI_eq ▸ hRX_fin.union hP_fin)]
        exact le_top
      · obtain ⟨-, hRI_fin⟩ := finite_sdiff_out_of_mk_eq heq
        have hP_fin : P.Finite := hRI_fin.subset (hRI_eq ▸ subset_union_right)
        have hsum : (R \ I).ncard = r + P.ncard := by
          rw [hRI_eq, ncard_union_eq hRI_disj hRX_fin hP_fin]
        rw [← hP_fin.cast_ncard_eq]; exact Nat.cast_le.mpr (by omega)
    obtain ⟨S, hS_sub, hS_enc⟩ := exists_subset_encard_eq hmr_le
    have hS_fin : S.Finite := finite_of_encard_eq_coe hS_enc
    have hS_ncard : S.ncard = m - r := by rw [ncard_def, hS_enc, ENat.toNat_natCast]
    set B := I ∪ (P \ S)
    have hBX : B ⊆ X := union_subset hIX (sdiff_subset.trans (sdiff_subset.trans inter_subset_left))
    have hBR_eq : B \ R = I \ R := by
      ext x; simp only [B, P, mem_sdiff, mem_union, mem_inter_iff]
      exact ⟨fun ⟨hx, hnotR⟩ ↦ ⟨hx.resolve_right fun h ↦ hnotR h.1.1.2, hnotR⟩,
        fun ⟨hxI, hnotR⟩ ↦ ⟨Or.inl hxI, hnotR⟩⟩
    have hRB_eq : R \ B = (R \ X) ∪ S := by
      ext x; simp only [B, P, mem_sdiff, mem_union, mem_inter_iff]
      refine ⟨fun ⟨hxR, hnot⟩ ↦ (em (x ∈ X)).elim
        (fun hxX ↦ Or.inr (by_contra fun hxS ↦
          hnot (Or.inr ⟨⟨⟨hxX, hxR⟩, fun hxI ↦ hnot (Or.inl hxI)⟩, hxS⟩)))
        (fun hxX ↦ Or.inl ⟨hxR, hxX⟩), fun hx ↦ ?_⟩
      rcases hx with ⟨hxR, hxX⟩ | hxS
      · exact ⟨hxR, fun hB ↦ hxX (hBX hB)⟩
      · exact ⟨(hS_sub hxS).1.2, fun hB ↦
          hB.elim (fun hxI ↦ (hS_sub hxS).2 hxI) fun hPS ↦ hPS.2 hxS⟩
    have hBc₀ : ModFin.mk B = c₀ := by
      rw [← mk_out_eq c₀, ModFin.mk_eq_mk_iff, Set.symmDiff_def, hBR_eq, hRB_eq]
      exact hIR_fin.union (hRX_fin.union hS_fin)
    have hBcard : (B \ R).ncard = (R \ B).ncard := by
      rw [hBR_eq, hRB_eq, ncard_union_eq (hRI_disj.mono_right hS_sub) hRX_fin hS_fin, hS_ncard]
      change m = r + (m - r); omega
    exact ⟨B, ⟨c₀, hc₀, hBc₀, hBcard⟩, subset_union_left, hBX⟩
  · set Q := (X \ R) \ I
    have hXR_eq : X \ R = (I \ R) ∪ Q := by
      ext x; simp only [Q, mem_sdiff, mem_union]
      exact ⟨fun ⟨hxX, hxR⟩ ↦ (em (x ∈ I)).elim (fun hxI ↦ Or.inl ⟨hxI, hxR⟩)
        (fun hxI ↦ Or.inr ⟨⟨hxX, hxR⟩, hxI⟩),
        fun hx ↦ hx.elim (fun ⟨hxI, hxR⟩ ↦ ⟨hIX hxI, hxR⟩) fun ⟨hxXR, _⟩ ↦ hxXR⟩
    have hXR_disj : Disjoint (I \ R) Q := disjoint_left.mpr fun _ hxIR hxQ ↦ hxQ.2 hxIR.1
    have hrm_le_Q : ((r - m : ℕ) : ℕ∞) ≤ Q.encard := by
      by_contra hlt_Q; push Not at hlt_Q
      have hQ_fin : Q.Finite := finite_of_encard_le_coe hlt_Q.le
      have hQ_lt : Q.ncard < r - m := by
        rw [← hQ_fin.cast_ncard_eq, Nat.cast_lt] at hlt_Q; exact hlt_Q
      have hXR_fin : (X \ R).Finite := hXR_eq ▸ hIR_fin.union hQ_fin
      have hXc₀ : ModFin.mk X = c₀ := by
        rw [← mk_out_eq c₀, ModFin.mk_eq_mk_iff, Set.symmDiff_def]; exact hXR_fin.union hRX_fin
      have hX_card : (X \ R).ncard ≤ r := by
        rw [hXR_eq, ncard_union_eq hXR_disj hIR_fin hQ_fin]; change m + Q.ncard ≤ r; omega
      exact hX (mem_bgIndepFamily_iff.mpr ⟨c₀, hc₀, Or.inr ⟨hXc₀, hX_card⟩⟩)
    obtain ⟨T, hT_sub, hT_enc⟩ := exists_subset_encard_eq hrm_le_Q
    have hT_fin : T.Finite := finite_of_encard_eq_coe hT_enc
    have hT_ncard : T.ncard = r - m := by rw [ncard_def, hT_enc, ENat.toNat_natCast]
    set B := (I ∪ (X ∩ R)) ∪ T
    have hBX : B ⊆ X := union_subset (union_subset hIX inter_subset_left)
      (hT_sub.trans (sdiff_subset.trans sdiff_subset))
    have hBR_eq : B \ R = (I \ R) ∪ T := by
      ext x; simp only [B, mem_sdiff, mem_union, mem_inter_iff]
      refine ⟨fun ⟨hx, hnotR⟩ ↦ ?_, fun hx ↦ hx.elim
        (fun ⟨hxI, hnotR⟩ ↦ ⟨Or.inl (Or.inl hxI), hnotR⟩)
        fun hxT ↦ ⟨Or.inr hxT, (hT_sub hxT).1.2⟩⟩
      rcases hx with (hxI | ⟨_, hxR⟩) | hxT
      · exact Or.inl ⟨hxI, hnotR⟩
      · exact (hnotR hxR).elim
      · exact Or.inr hxT
    have hRB_eq : R \ B = R \ X := by
      ext x; simp only [B, mem_sdiff, mem_union, mem_inter_iff]
      exact ⟨fun ⟨hxR, hnotB⟩ ↦ ⟨hxR, fun hxX ↦ hnotB (Or.inl (Or.inr ⟨hxX, hxR⟩))⟩,
        fun ⟨hxR, hxX⟩ ↦ ⟨hxR, fun hxB ↦ hxX (hBX hxB)⟩⟩
    have hBc₀ : ModFin.mk B = c₀ := by
      rw [← mk_out_eq c₀, ModFin.mk_eq_mk_iff, Set.symmDiff_def, hBR_eq, hRB_eq]
      exact (hIR_fin.union hT_fin).union hRX_fin
    have hBcard : (B \ R).ncard = (R \ B).ncard := by
      rw [hBR_eq, hRB_eq, ncard_union_eq (hXR_disj.mono_right hT_sub) hIR_fin hT_fin, hT_ncard]
      change m + (r - m) = r; omega
    exact ⟨B, ⟨c₀, hc₀, hBc₀, hBcard⟩, subset_union_left.trans subset_union_left, hBX⟩

private lemma bgIndepFamily_maximality {α : Type u} {𝒜 : Set (ModFin α)}
    (hanti : IsAntichain (· ≤ ·) 𝒜) (hdense : ModFin.IsLineDense 𝒜)
    {X I : Set α} (hI : I ∈ bgIndepFamily 𝒜) (hIX : I ⊆ X) :
    ∃ B, I ⊆ B ∧ Maximal (fun K ↦ K ∈ bgIndepFamily 𝒜 ∧ K ⊆ X) B := by
  by_cases hX : X ∈ bgIndepFamily 𝒜
  · exact ⟨X, hIX, ⟨hX, Subset.rfl⟩, fun K hK _ ↦ hK.2⟩
  have hIX_le : ModFin.mk I ≤ ModFin.mk X := by
    rw [ModFin.mk_le_mk_iff, sdiff_eq_empty.mpr hIX]; exact finite_empty
  obtain ⟨c₁, hc₁, hc₁_cond⟩ := mem_bgIndepFamily_iff.mp hI
  have hIc₁_le : ModFin.mk I ≤ c₁ := hc₁_cond.elim le_of_lt fun h ↦ le_of_eq h.1
  obtain ⟨c₀, hc₀, hc₀_dense⟩ := hdense (ModFin.mk I) (ModFin.mk X) hIX_le
  have hmid : ModFin.mk I ≤ c₀ ∧ c₀ ≤ ModFin.mk X := by
    rcases hc₀_dense with hleI | hmid | hXle
    · obtain rfl : c₀ = c₁ := hanti.eq hc₀ hc₁ (hleI.trans hIc₁_le)
      exact ⟨hIc₁_le, hleI.trans hIX_le⟩
    · exact hmid
    · rcases lt_or_eq_of_le hXle with hXlt | hXeq
      · exact (hX (mem_bgIndepFamily_iff.mpr ⟨c₀, hc₀, Or.inl hXlt⟩)).elim
      · exact ⟨hIX_le.trans_eq hXeq, le_of_eq hXeq.symm⟩
  have hc₀I : ModFin.mk I < c₀ ∨
      (ModFin.mk I = c₀ ∧ (I \ c₀.out).ncard ≤ (c₀.out \ I).ncard) := by
    rcases lt_or_eq_of_le hmid.1 with hlt | heq
    · exact Or.inl hlt
    · obtain rfl : c₀ = c₁ := hanti.eq hc₀ hc₁ (heq.symm.trans_le hIc₁_le)
      exact Or.inr ⟨heq, (hc₁_cond.resolve_left fun hlt ↦ absurd heq (ne_of_lt hlt)).2⟩
  obtain ⟨B, hB, hIB, hBX⟩ := exists_bgBase_between hc₀ hX hIX hmid.2 hc₀I
  have hB_max := (maximal_bgIndepFamily_iff hanti).mpr hB
  exact ⟨B, hIB, ⟨hB_max.prop, hBX⟩, fun K hK hBK ↦ hB_max.2 hK.1 hBK⟩

private lemma antichain_eq_singleton_bot_of_mem {α : Type u} {𝒜 : Set (ModFin α)}
    (hanti : IsAntichain (· ≤ ·) 𝒜) (hmem : (⊥ : ModFin α) ∈ 𝒜) : 𝒜 = {⊥} :=
  Subset.antisymm (fun _ hx ↦ mem_singleton_iff.mpr (hanti.eq hmem hx bot_le).symm)
    (singleton_subset_iff.mpr hmem)

private lemma antichain_eq_singleton_top_of_mem {α : Type u} {𝒜 : Set (ModFin α)}
    (hanti : IsAntichain (· ≤ ·) 𝒜) (hmem : (⊤ : ModFin α) ∈ 𝒜) : 𝒜 = {⊤} :=
  Subset.antisymm (fun _ hx ↦ mem_singleton_iff.mpr (hanti.eq hx hmem le_top))
    (singleton_subset_iff.mpr hmem)

private lemma exists_nontrivialLineDenseAntichain_of_uniform {α : Type u} {U : Matroid α}
    (hUE : U.E = univ) (hU : U.IsUniform) (hnotFin : ¬ U.Finitary) (hnotCofin : ¬ U.Cofinitary) :
    ExistsNontrivialLineDenseModFinAntichain α := by
  let 𝒜 : Set (ModFin α) := {x | ∃ B, U.IsBase B ∧ ModFin.mk B = x}
  have hanti : IsAntichain (· ≤ ·) 𝒜 := by
    rintro _ ⟨B₁, hB₁, rfl⟩ _ ⟨B₂, hB₂, rfl⟩ hne hle
    rw [ModFin.mk_le_mk_iff] at hle
    exact hne (ModFin.mk_eq_mk_iff.mpr
      (by rw [Set.symmDiff_def]; exact hle.union ((hB₁.finite_sdiff_iff hB₂).mp hle)))
  have hdense : ModFin.IsLineDense 𝒜 := by
    intro x y
    induction x using ModFin.ind with
    | _ X =>
      induction y using ModFin.ind with
      | _ Y =>
        intro hXY
        rw [ModFin.mk_le_mk_iff] at hXY
        set Y' := X ∪ Y
        have hY'_eq : ModFin.mk Y' = ModFin.mk Y := by
          rw [ModFin.mk_eq_mk_iff, Set.symmDiff_def]
          refine hXY.subset fun a ha ↦ ?_
          simp only [Y', mem_union, mem_sdiff] at ha ⊢
          rcases ha with ⟨haX | haY, hnotY⟩ | ⟨haY, hnot⟩
          · exact ⟨haX, hnotY⟩
          · exact (hnotY haY).elim
          · exact (hnot (Or.inr haY)).elim
        by_cases hspanX : U.Spanning X
        · obtain ⟨B, hB, hBX⟩ := hspanX.exists_isBase_subset
          refine ⟨ModFin.mk B, ⟨B, hB, rfl⟩, Or.inl ?_⟩
          rw [ModFin.mk_le_mk_iff, sdiff_eq_empty.mpr hBX]; exact finite_empty
        · by_cases hindY' : U.Indep Y'
          · obtain ⟨B, hB, hY'B⟩ := hindY'.exists_isBase_superset
            refine ⟨ModFin.mk B, ⟨B, hB, rfl⟩, Or.inr (Or.inr ?_)⟩
            rw [← hY'_eq, ModFin.mk_le_mk_iff, sdiff_eq_empty.mpr hY'B]; exact finite_empty
          · have hindX : U.Indep X :=
              (hU.indep_or_spanning (hUE ▸ subset_univ X)).resolve_right hspanX
            have hspanY' : U.Spanning Y' :=
              (hU.indep_or_spanning (hUE ▸ subset_univ Y')).resolve_left hindY'
            obtain ⟨B, hBY', hXB⟩ :=
              hindX.subset_isBasis_of_subset subset_union_left (hUE ▸ subset_univ Y')
            have hB : U.IsBase B := hBY'.indep.isBase_of_spanning
              ((spanning_iff_closure_eq hBY'.indep.subset_ground).mpr
                (hBY'.closure_eq_closure.trans hspanY'.closure_eq))
            refine ⟨ModFin.mk B, ⟨B, hB, rfl⟩, Or.inr (Or.inl ⟨?_, ?_⟩)⟩
            · rw [ModFin.mk_le_mk_iff, sdiff_eq_empty.mpr hXB]; exact finite_empty
            · rw [← hY'_eq, ModFin.mk_le_mk_iff, sdiff_eq_empty.mpr hBY'.subset]
              exact finite_empty
  obtain ⟨B₀, hB₀⟩ := U.exists_isBase
  have hnot_bot : 𝒜 ≠ {⊥} := fun hEq ↦ by
    have hB₀_mem : ModFin.mk B₀ ∈ 𝒜 := ⟨B₀, hB₀, rfl⟩
    rw [hEq, mem_singleton_iff, ModFin.mk_eq_bot_iff] at hB₀_mem
    have hRF : U.RankFinite := hB₀.rankFinite_of_finite hB₀_mem
    exact hnotFin inferInstance
  have hnot_top : 𝒜 ≠ {⊤} := fun hEq ↦ by
    have hB₀_mem : ModFin.mk B₀ ∈ 𝒜 := ⟨B₀, hB₀, rfl⟩
    rw [hEq, mem_singleton_iff, ModFin.mk_eq_top_iff, ← hUE] at hB₀_mem
    have hRF : U✶.RankFinite := hB₀.compl_isBase_dual.rankFinite_of_finite hB₀_mem
    exact hnotCofin (dual_finitary_iff.mp inferInstance)
  exact ⟨𝒜, hanti, hdense, hnot_bot, hnot_top⟩

private lemma exists_uniform_of_nontrivialLineDenseAntichain {α : Type u}
    (h : ExistsNontrivialLineDenseModFinAntichain α) :
    ∃ U : Matroid α, U.E = univ ∧ U.IsUniform ∧ ¬ U.Finitary ∧ ¬ U.Cofinitary := by
  obtain ⟨𝒜, hanti, hdense, hbot, htop⟩ := h
  obtain ⟨c₀, hc₀⟩ := hdense.nonempty
  have hBMat : IsBMatroidIndep (univ : Set α) (bgIndepFamily 𝒜) := by
    refine ⟨fun _ _ ↦ subset_univ _, ⟨c₀.out, out_mem_bgBaseFamily hc₀, empty_subset _⟩,
      fun _ _ ⟨B, hB, hJB⟩ hIJ ↦ ⟨B, hB, hIJ.trans hJB⟩, fun I J hI hJmax hInot ↦ ?_,
      fun _ _ _ hI hIX ↦ bgIndepFamily_maximality hanti hdense hI hIX⟩
    have hInotB : I ∉ bgBaseFamily 𝒜 :=
      fun hIB ↦ hInot ((maximal_bgIndepFamily_iff hanti).mpr hIB)
    obtain ⟨e, he⟩ : (J \ I).Nonempty := by
      rw [nonempty_iff_ne_empty, ne_eq, sdiff_eq_empty]
      exact fun hJI ↦ hInot ((hJmax.eq_of_subset hI hJI) ▸ hJmax)
    exact ⟨e, he, insert_mem_bgIndepFamily_of_not_base hI hInotB e⟩
  obtain ⟨U, ⟨hUE, hUI⟩, -⟩ := existsUnique_matroid_of_isBMatroidIndep hBMat
  have hU_indep : ∀ S : Set α, U.Indep S ↔ S ∈ bgIndepFamily 𝒜 := fun S ↦ by
    change S ∈ Set.ofPred U.Indep ↔ S ∈ bgIndepFamily 𝒜; rw [hUI]
  have hU_base : ∀ B : Set α, U.IsBase B ↔ B ∈ bgBaseFamily 𝒜 := fun B ↦ by
    rw [isBase_iff_maximal_indep,
      (funext fun S ↦ propext (hU_indep S) : U.Indep = (· ∈ bgIndepFamily 𝒜))]
    exact maximal_bgIndepFamily_iff hanti
  have hU_unif : U.IsUniform := by
    rw [isUniform_def]
    intro I e f hI he _
    have hI_mem : I ∈ bgIndepFamily 𝒜 := (hU_indep I).mp hI
    obtain ⟨B, hB, hIB⟩ := (hU_indep I).mp hI
    have hIe_notB : I \ {e} ∉ bgBaseFamily 𝒜 := fun hB' ↦
      (((maximal_bgIndepFamily_iff hanti).mpr hB').eq_of_subset hI_mem sdiff_subset ▸ he).2 rfl
    exact (hU_indep _).mpr
      (insert_mem_bgIndepFamily_of_not_base ⟨B, hB, sdiff_subset.trans hIB⟩ hIe_notB f)
  have hnotFin : ¬ U.Finitary := fun hFin ↦ by
    rcases isUniform_and_finitary_iff.mp ⟨hU_unif, hFin⟩ with hfree | ⟨n, hunif⟩
    · have hBase_univ : U.IsBase univ := by rw [← hUE]; nth_rw 1 [hfree]; simp
      obtain ⟨c, hc, hmk, -⟩ := (hU_base univ).mp hBase_univ
      rw [← hmk, ModFin.mk_univ] at hc
      exact htop (antichain_eq_singleton_top_of_mem hanti hc)
    · obtain ⟨B, hB⟩ := U.exists_isBase
      have hB_fin : B.Finite := ((hunif ▸ hB : (unifOn U.E n).IsBase B)).finite
      obtain ⟨c, hc, hmk, -⟩ := (hU_base B).mp hB
      rw [← hmk, ModFin.mk_eq_bot_iff.mpr hB_fin] at hc
      exact hbot (antichain_eq_singleton_bot_of_mem hanti hc)
  have hnotCofin : ¬ U.Cofinitary := fun hCofin ↦ by
    rcases isUniform_and_cofinitary_iff.mp ⟨hU_unif, hCofin⟩ with hloop | ⟨n, hco⟩
    · have hBase_empty : U.IsBase ∅ := by nth_rw 1 [hloop]; simp
      obtain ⟨c, hc, hmk, -⟩ := (hU_base ∅).mp hBase_empty
      rw [← hmk, ModFin.mk_empty] at hc
      exact hbot (antichain_eq_singleton_bot_of_mem hanti hc)
    · obtain ⟨B, hB⟩ := U.exists_isBase
      have hcompl_fin : (univ \ B).Finite := by
        rw [← hUE]
        have hEq : U✶ = unifOn U.E n := by nth_rw 1 [hco]; rw [dual_dual]
        exact (hEq ▸ hB.compl_isBase_dual).finite
      obtain ⟨c, hc, hmk, -⟩ := (hU_base B).mp hB
      rw [← hmk, ModFin.mk_eq_top_iff.mpr hcompl_fin] at hc
      exact htop (antichain_eq_singleton_top_of_mem hanti hc)
  exact ⟨U, hUE, hU_unif, hnotFin, hnotCofin⟩

/-- **Bowler–Geschke uniform matroid equivalence**: on any carrier type `α`, there exists a
uniform matroid `U : Matroid α` on `univ` that is neither finitary nor cofinitary if and only if
`𝒫(α) / fin` (`ModFin α`) admits a nontrivial line-dense antichain. -/
theorem exists_isUniform_not_finitary_not_cofinitary_iff (α : Type u) :
    (∃ U : Matroid α, U.E = univ ∧ U.IsUniform ∧ ¬ U.Finitary ∧ ¬ U.Cofinitary) ↔
      ExistsNontrivialLineDenseModFinAntichain α :=
  ⟨fun ⟨_, hUE, hU, hFin, hCofin⟩ ↦
    exists_nontrivialLineDenseAntichain_of_uniform hUE hU hFin hCofin,
    exists_uniform_of_nontrivialLineDenseAntichain⟩

private noncomputable def isoRestrictSubtype {α : Type*} (M : Matroid α) {E : Set α}
    (hME : M.E = E) : M.Iso (M.restrictSubtype E) :=
  let f : M.E ≃ (M.restrictSubtype E).E :=
    { toFun := fun z ↦ ⟨⟨z.1, hME ▸ z.2⟩, restrictSubtype_ground (M := M) (X := E) ▸ mem_univ _⟩
      invFun := fun z ↦ ⟨z.1.1, hME.symm ▸ z.1.2⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  Iso.ofForallIndep f fun I ↦ by
    rw [restrictSubtype_indep_iff]
    have himg : (@Subtype.val α (· ∈ E)) ''
        ((@Subtype.val E (· ∈ (M.restrictSubtype E).E)) '' (f '' I)) =
        (@Subtype.val α (· ∈ M.E)) '' I := by
      ext x; simp only [f, mem_image, Equiv.coe_fn_mk]
      exact ⟨by rintro ⟨_, ⟨_, ⟨z, hzI, rfl⟩, rfl⟩, rfl⟩; exact ⟨z, hzI, rfl⟩,
        by rintro ⟨z, hzI, rfl⟩; exact ⟨⟨z.1, hME ▸ z.2⟩, ⟨_, ⟨z, hzI, rfl⟩, rfl⟩, rfl⟩⟩
    rw [himg]

/-- **Bowler–Geschke equivalence on an arbitrary ground set `E`**: there exists a uniform matroid
`U : Matroid α` with ground set `U.E = E` that is neither finitary nor cofinitary if and only if
`𝒫(E) / fin` (`ModFin E`) admits a nontrivial line-dense antichain. -/
theorem exists_isUniform_ground_eq_not_finitary_not_cofinitary_iff {α : Type u} (E : Set α) :
    (∃ U : Matroid α, U.E = E ∧ U.IsUniform ∧ ¬ U.Finitary ∧ ¬ U.Cofinitary) ↔
      ExistsNontrivialLineDenseModFinAntichain E := by
  rw [← exists_isUniform_not_finitary_not_cofinitary_iff E]
  constructor
  · rintro ⟨U, hUE, hU, hnotFin, hnotCofin⟩
    set V := U.restrictSubtype E
    have eUV : U.Iso V := isoRestrictSubtype U hUE
    have hmap : V.map (↑) Subtype.val_injective.injOn = U := by
      change (U.restrictSubtype E).map (↑) Subtype.val_injective.injOn = U
      rw [← hUE]; exact map_val_restrictSubtype_ground_eq U
    refine ⟨V, restrictSubtype_ground, eUV.isUniform_iff.mp hU,
      fun hVfin ↦ hnotFin (by have hUF : U.Finitary := hmap ▸ inferInstance; exact hUF),
      fun hVcofin ↦ ?_⟩
    rw [← dual_finitary_iff, restrictSubtype_dual' hUE] at hVcofin
    have hmap_dual : (U✶.restrictSubtype E).map (↑) Subtype.val_injective.injOn = U✶ := by
      rw [← dual_ground.trans hUE]; exact map_val_restrictSubtype_ground_eq U✶
    have hUstarF : U✶.Finitary := hmap_dual ▸ inferInstance
    exact hnotCofin (dual_finitary_iff.mp hUstarF)
  · rintro ⟨V, hVE, hV, hnotFin, hnotCofin⟩
    set U := V.mapEmbedding (Function.Embedding.subtype (· ∈ E))
    have hUE : U.E = E := by rw [mapEmbedding_ground_eq, hVE, image_univ]; exact Subtype.range_coe
    have hUV : U.restrictSubtype E = V := by
      have hres : U ↾ E = U := by rw [← hUE, restrict_ground_eq_self]
      change (U ↾ E).comap (↑) = V
      rw [hres]; exact comap_map Subtype.val_injective
    have eUV : U.Iso V := hUV ▸ isoRestrictSubtype U hUE
    refine ⟨U, hUE, eUV.isUniform_iff.mpr hV,
      fun hUfin ↦ hnotFin (by have hVF : V.Finitary := hUV ▸ inferInstance; exact hVF),
      fun hUcofin ↦ ?_⟩
    rw [← dual_finitary_iff] at hUcofin
    have hVdual : V✶ = U✶.restrictSubtype E := by rw [← hUV, restrictSubtype_dual' hUE]
    have hVstarF : V✶.Finitary := hVdual ▸ inferInstance
    exact hnotCofin (dual_finitary_iff.mp hVstarF)

end BowlerGeschke

/-! ### 4. Countable Partitional Matroid Intersection Question -/

section CountablePartitionalQuestion

/-- Carrier-indexed form of the countable partitional intersection question: every pair of
partitional matroids `M, N : Matroid α` on a common countable ground set `M.E = N.E` satisfies
the Bowler–Carmesin Intersection property `M.HasIntersectionProperty N`. -/
@[expose]
def CountablePartitionalIntersectionQuestionFor (α : Type u) : Prop :=
  ∀ M N : Matroid α, M.E = N.E → M.E.Countable →
    M.IsPartitional → N.IsPartitional → M.HasIntersectionProperty N

/-- Unfolded definition of `CountablePartitionalIntersectionQuestionFor`. -/
lemma countablePartitionalIntersectionQuestionFor_def (α : Type u) :
    CountablePartitionalIntersectionQuestionFor α ↔
      ∀ M N : Matroid α, M.E = N.E → M.E.Countable →
        M.IsPartitional → N.IsPartitional → M.HasIntersectionProperty N := Iff.rfl

/-- Logical characterization of `CountablePartitionalIntersectionQuestionFor`. -/
theorem countablePartitionalIntersectionQuestionFor_iff (α : Type u) :
    CountablePartitionalIntersectionQuestionFor α ↔
      ∀ M N : Matroid α, M.E = N.E → M.E.Countable →
        M.IsPartitional → N.IsPartitional → M.HasIntersectionProperty N := Iff.rfl

/-- Global universe-polymorphic form of the countable partitional intersection question: every pair
of partitional matroids on a common countable ground set in `Type u` has the Intersection
property. -/
@[expose]
def CountablePartitionalIntersectionQuestion : Prop :=
  ∀ α : Type u, CountablePartitionalIntersectionQuestionFor α

/-- Unfolded definition of `CountablePartitionalIntersectionQuestion`. -/
lemma countablePartitionalIntersectionQuestion_def :
    CountablePartitionalIntersectionQuestion.{u} ↔
      ∀ α : Type u, CountablePartitionalIntersectionQuestionFor α := Iff.rfl

/-- Logical characterization of `CountablePartitionalIntersectionQuestion`. -/
theorem countablePartitionalIntersectionQuestion_iff :
    CountablePartitionalIntersectionQuestion.{u} ↔
      ∀ (α : Type u) (M N : Matroid α), M.E = N.E → M.E.Countable →
        M.IsPartitional → N.IsPartitional → M.HasIntersectionProperty N := Iff.rfl

/-- Nash-Williams's Matroid Intersection Conjecture on carrier `α` implies the countable
partitional intersection property on `α`. -/
theorem countablePartitional_of_matroidIntersectionConjectureFor {α : Type u}
    (h : MatroidIntersectionConjectureFor α) : CountablePartitionalIntersectionQuestionFor α := by
  rw [matroidIntersectionConjectureFor_iff] at h; exact fun M N hMN _ _ _ ↦ h M N hMN

/-- Global Nash-Williams Matroid Intersection Conjecture implies the global countable partitional
intersection question in the same universe. -/
theorem countablePartitional_of_matroidIntersectionConjecture
    (h : MatroidIntersectionConjecture.{u}) : CountablePartitionalIntersectionQuestion.{u} := by
  rw [matroidIntersectionConjecture_iff] at h; exact fun α M N hMN _ _ _ ↦ h α M N hMN

private noncomputable def isoMapEmbeddingRestrictSubtype {α β : Type*} (K : Matroid α) {E : Set α}
    (hKE : K.E = E) (emb : E ↪ β) : K.Iso ((K.restrictSubtype E).mapEmbedding emb) :=
  let K₀ := (K.restrictSubtype E).mapEmbedding emb
  have hK₀E : range emb = K₀.E := by
    simp only [K₀, mapEmbedding_ground_eq, restrictSubtype_ground, image_univ]
  let eKE : K.E ≃ E := ⟨fun z ↦ ⟨z.1, hKE ▸ z.2⟩, fun z ↦ ⟨z.1, hKE.symm ▸ z.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
  let erange : range emb ≃ K₀.E := ⟨fun z ↦ ⟨z.1, hK₀E ▸ z.2⟩, fun z ↦ ⟨z.1, hK₀E.symm ▸ z.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
  let φ : K.E ≃ K₀.E := (eKE.trans (Equiv.ofInjective emb emb.injective)).trans erange
  Iso.ofForallIndep φ fun I ↦ by
    change K.Indep ((↑) '' I) ↔ ((K.restrictSubtype E).mapEmbedding emb).Indep ((↑) '' (φ '' I))
    rw [mapEmbedding_indep_iff, restrictSubtype_indep_iff]
    have hsub : (@Subtype.val β (· ∈ K₀.E)) '' (φ '' I) ⊆ range emb := by
      rintro y ⟨⟨_, hy⟩, _, rfl⟩; exact hK₀E.symm ▸ hy
    have hpre : (@Subtype.val α (· ∈ E)) '' (emb ⁻¹' ((@Subtype.val β (· ∈ K₀.E)) '' (φ '' I))) =
        (@Subtype.val α (· ∈ K.E)) '' I := by
      ext x; simp only [mem_preimage, mem_image]
      exact ⟨by rintro ⟨a, ⟨_, ⟨z, hzI, rfl⟩, hval⟩, rfl⟩
                exact ⟨z, hzI, congr_arg Subtype.val (emb.injective hval)⟩,
        by rintro ⟨z, hzI, rfl⟩; exact ⟨⟨z.1, hKE ▸ z.2⟩, ⟨φ z, ⟨z, hzI, rfl⟩, rfl⟩, rfl⟩⟩
    rw [and_iff_left hsub, hpre]

private lemma isoMapEmbeddingRestrictSubtype_image {α β : Type*} (K : Matroid α) {E : Set α}
    (hKE : K.E = E) (emb : E ↪ β) (X : Set α) :
    (isoMapEmbeddingRestrictSubtype K hKE emb).image X =
      {b : β | ∃ a ∈ X, ∃ ha : a ∈ E, emb ⟨a, ha⟩ = b} := by
  ext b; rw [Iso.image_def]
  simp only [isoMapEmbeddingRestrictSubtype, Iso.ofForallIndep_toEquiv, mem_image, mem_preimage,
    mem_ofPred_eq]
  exact ⟨by rintro ⟨_, ⟨z, hzX, rfl⟩, rfl⟩; exact ⟨z.1, hzX, hKE ▸ z.2, rfl⟩,
    by rintro ⟨a, haX, haE, rfl⟩; exact ⟨_, ⟨⟨a, hKE.symm ▸ haE⟩, haX, rfl⟩, rfl⟩⟩

/-- `CountablePartitionalIntersectionQuestion` in any universe `u` holds if and only if every pair
of partitional matroids `M, N : Matroid ℕ` sharing a ground set has the Intersection property. -/
theorem countablePartitionalIntersectionQuestion_iff_nat :
    CountablePartitionalIntersectionQuestion.{u} ↔ ∀ M N : Matroid ℕ, M.E = N.E →
      M.IsPartitional → N.IsPartitional → M.HasIntersectionProperty N := by
  rw [countablePartitionalIntersectionQuestion_iff]; constructor
  · intro h M N hMN hM hN
    let f : ℕ ≃ ULift.{u} ℕ := Equiv.ulift.symm
    exact (mapEquiv_hasIntersectionProperty_iff f).mp (h (ULift.{u} ℕ) _ _ (by simp [hMN])
      ((Set.to_countable M.E).image f) ((Iso.ofEquiv (M := M) (f := f) rfl).isPartitional_iff.mp hM)
      ((Iso.ofEquiv (M := N) (f := f) rfl).isPartitional_iff.mp hN))
  · intro hnat α M N hMN hcnt hM hN
    have hcntSub : Countable M.E := hcnt.to_subtype
    obtain ⟨g, hg⟩ := exists_injective_nat M.E
    let emb : M.E ↪ ℕ := ⟨g, hg⟩
    set M₀ := (M.restrictSubtype M.E).mapEmbedding emb
    set N₀ := (N.restrictSubtype M.E).mapEmbedding emb
    let eM : M.Iso M₀ := isoMapEmbeddingRestrictSubtype M rfl emb
    let eN : N.Iso N₀ := isoMapEmbeddingRestrictSubtype N hMN.symm emb
    have himg : ∀ ⦃X : Set α⦄, X ⊆ M.E → eM.image X = eN.image X := fun X _ ↦ by
      rw [isoMapEmbeddingRestrictSubtype_image M rfl emb X,
        isoMapEmbeddingRestrictSubtype_image N hMN.symm emb X]
    exact (Iso.hasIntersectionProperty_iff hMN eM eN himg).mpr
      (hnat M₀ N₀ (by simp [M₀, N₀]) (eM.isPartitional_iff.mp hM) (eN.isPartitional_iff.mp hN))

end CountablePartitionalQuestion

end Papers.arxiv_2009_07205
