module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George M. Bergman, "A type of algebraic
   structure related to sets of intervals", arXiv:2011.07399 (v1),
   https://arxiv.org/abs/2011.07399, DOI: https://doi.org/10.1007/s11083-021-09577-0. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2011_07399.CohortStructure

import Mathlib.Data.Set.Card
import Mathlib.Order.Extension.Linear
import Mathlib.Tactic.Linarith

/-!
# Convexity Criteria for Finite and Arbitrary Patchworks

This module formalizes Theorem 14 of Section 4 (lines 674–739) and Section 5 (lines 771–839) of
George M. Bergman, *A type of algebraic structure related to sets of intervals*
(`arXiv:2011.07399v1`), characterizing when a finite or arbitrary patchwork on any type `Ω` admits a
linear order making all its members order-convex, and constructing the contrasting infinite
real-line patchworks `\mathcal{P}_1` and `\mathcal{P}_2`. All results are proved under standard Lean
axioms.

## Main declarations

- `IsPatchworkAdjacent.mono`, `NoThreePairwiseAdjacent`, `noThreePairwiseAdjacent_iff`,
  `NoThreePairwiseAdjacent.mono`, `noThreePairwiseAdjacent_of_admitsConvexLinearOrder`: absence of
  three nonempty pairwise-adjacent members, downward monotonicity, and necessity for convexity.
- `tfae_convex_finite_patchwork`, `admitsConvexLinearOrder_iff_noThreePairwiseAdjacent_of_finite`,
  `noThreePairwiseAdjacent_iff_forall_autonomous_path_or_edgeless`,
  `admitsConvexLinearOrder_iff_forall_autonomous_path_or_edgeless`: three-way convexity criterion
  for finite patchworks on an arbitrary type `Ω`.
- `admitsConvexLinearOrder_iff_noThreePairwiseAdjacent`: two-way convexity criterion for arbitrary
  patchworks on any type `Ω`.
- `realHalfOpenPatchwork`, `isPatchwork_realHalfOpenPatchwork`,
  `isPatchworkAutonomous_realHalfOpenPatchwork_iff`,
  `admitsConvexLinearOrder_realHalfOpenPatchwork`, `realFiniteUnionHalfOpenPatchwork`,
  `isPatchwork_realFiniteUnionHalfOpenPatchwork`,
  `isPatchworkAutonomous_realFiniteUnionHalfOpenPatchwork_iff`,
  `isPatchworkAdjacent_realFiniteUnionHalfOpenPatchwork_of_disjoint`,
  `not_noThreePairwiseAdjacent_realFiniteUnionHalfOpenPatchwork`,
  `not_admitsConvexLinearOrder_realFiniteUnionHalfOpenPatchwork`: contrasting infinite real-line
  patchworks having `Set.univ` as their sole autonomous set.

## Source correspondence

- `main.tex` (`arXiv:2011.07399v1`), Section 4, Theorem 14 (lines 676–739), and Section 5,
  Theorem 15 and examples `\mathcal{P}_1`, `\mathcal{P}_2` (lines 776–825).
-/

public section

namespace Papers.arxiv_2011_07399

open Set SimpleGraph

section NoThreePairwiseAdjacent

variable {Ω : Type*}

/-- Patchwork adjacency is upward monotone with respect to inclusion of set families. -/
theorem IsPatchworkAdjacent.mono {P' P : Set (Set Ω)} (hsub : P' ⊆ P) {A B : Set Ω}
    (hadj : IsPatchworkAdjacent P' A B) : IsPatchworkAdjacent P A B := by
  rw [isPatchworkAdjacent_iff] at hadj ⊢
  exact ⟨hsub hadj.1, hsub hadj.2.1, hadj.2.2.1, hsub hadj.2.2.2⟩

/-- Condition (b) of the convexity criterion: no three nonempty members of `P` are pairwise
adjacent in `P`. -/
def NoThreePairwiseAdjacent (P : Set (Set Ω)) : Prop :=
  ¬ ∃ A₁ ∈ P, ∃ A₂ ∈ P, ∃ A₃ ∈ P, A₁.Nonempty ∧ A₂.Nonempty ∧ A₃.Nonempty ∧
    IsPatchworkAdjacent P A₁ A₂ ∧ IsPatchworkAdjacent P A₂ A₃ ∧ IsPatchworkAdjacent P A₁ A₃

theorem noThreePairwiseAdjacent_def (P : Set (Set Ω)) :
    NoThreePairwiseAdjacent P =
      (¬ ∃ A₁ ∈ P, ∃ A₂ ∈ P, ∃ A₃ ∈ P, A₁.Nonempty ∧ A₂.Nonempty ∧ A₃.Nonempty ∧
        IsPatchworkAdjacent P A₁ A₂ ∧ IsPatchworkAdjacent P A₂ A₃ ∧
        IsPatchworkAdjacent P A₁ A₃) := propext Iff.rfl

theorem noThreePairwiseAdjacent_iff_not_exists {P : Set (Set Ω)} :
    NoThreePairwiseAdjacent P ↔
      ¬ ∃ A₁ ∈ P, ∃ A₂ ∈ P, ∃ A₃ ∈ P, A₁.Nonempty ∧ A₂.Nonempty ∧ A₃.Nonempty ∧
        IsPatchworkAdjacent P A₁ A₂ ∧ IsPatchworkAdjacent P A₂ A₃ ∧
        IsPatchworkAdjacent P A₁ A₃ := Iff.rfl

@[simp, grind =] theorem noThreePairwiseAdjacent_iff {P : Set (Set Ω)} :
    NoThreePairwiseAdjacent P ↔
      ∀ ⦃A₁ : Set Ω⦄, A₁ ∈ P → ∀ ⦃A₂ : Set Ω⦄, A₂ ∈ P → ∀ ⦃A₃ : Set Ω⦄, A₃ ∈ P →
        A₁.Nonempty → A₂.Nonempty → A₃.Nonempty →
        IsPatchworkAdjacent P A₁ A₂ → IsPatchworkAdjacent P A₂ A₃ →
        ¬ IsPatchworkAdjacent P A₁ A₃ := by
  rw [noThreePairwiseAdjacent_iff_not_exists]
  exact ⟨fun h A₁ h₁ A₂ h₂ A₃ h₃ hne₁ hne₂ hne₃ h12 h23 h13 ↦
    h ⟨A₁, h₁, A₂, h₂, A₃, h₃, hne₁, hne₂, hne₃, h12, h23, h13⟩,
    fun h ⟨A₁, h₁, A₂, h₂, A₃, h₃, hne₁, hne₂, hne₃, h12, h23, h13⟩ ↦
      h h₁ h₂ h₃ hne₁ hne₂ hne₃ h12 h23 h13⟩

/-- `NoThreePairwiseAdjacent` is downward monotone under inclusion of set families. -/
theorem NoThreePairwiseAdjacent.mono {P' P : Set (Set Ω)} (hsub : P' ⊆ P)
    (h : NoThreePairwiseAdjacent P) : NoThreePairwiseAdjacent P' := by
  rw [noThreePairwiseAdjacent_iff] at h ⊢
  intro A₁ h₁ A₂ h₂ A₃ h₃ hne₁ hne₂ hne₃ h12 h23 h13
  exact h (hsub h₁) (hsub h₂) (hsub h₃) hne₁ hne₂ hne₃
    (h12.mono hsub) (h23.mono hsub) (h13.mono hsub)

/-- If a set family `P : Set (Set Ω)` admits a linear order making all its members order-convex,
then no three nonempty members of `P` are pairwise adjacent in `P`. -/
theorem noThreePairwiseAdjacent_of_admitsConvexLinearOrder {P : Set (Set Ω)}
    (h : AdmitsConvexLinearOrder P) : NoThreePairwiseAdjacent P := by
  obtain ⟨l, hl⟩ := admitsConvexLinearOrder_iff.mp h
  let _ : LinearOrder Ω := l
  rw [noThreePairwiseAdjacent_iff]
  intro A₁ _ A₂ _ A₃ _ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ⟨x₃, hx₃⟩ hadj12 hadj23 hadj13
  have h12 := (ordConnected_iff_forall_mem_of_le (A := A₁ ∪ A₂)).mp (hl _ hadj12.union_mem)
  have h23 := (ordConnected_iff_forall_mem_of_le (A := A₂ ∪ A₃)).mp (hl _ hadj23.union_mem)
  have h13 := (ordConnected_iff_forall_mem_of_le (A := A₁ ∪ A₃)).mp (hl _ hadj13.union_mem)
  have hn1 : x₁ ∉ A₂ ∪ A₃ := fun hx ↦ hx.elim
    (Set.disjoint_left.mp hadj12.disjoint hx₁) (Set.disjoint_left.mp hadj13.disjoint hx₁)
  have hn2 : x₂ ∉ A₁ ∪ A₃ := fun hx ↦ hx.elim
    (Set.disjoint_right.mp hadj12.disjoint hx₂) (Set.disjoint_left.mp hadj23.disjoint hx₂)
  have hn3 : x₃ ∉ A₁ ∪ A₂ := fun hx ↦ hx.elim
    (Set.disjoint_right.mp hadj13.disjoint hx₃) (Set.disjoint_right.mp hadj23.disjoint hx₃)
  rcases le_total x₁ x₂ with hle12 | hle21 <;> rcases le_total x₂ x₃ with hle23 | hle32
  · exact hn2 (h13 hle12 hle23 (Or.inl hx₁) (Or.inr hx₃))
  · rcases le_total x₁ x₃ with hle13 | hle31
    · exact hn3 (h12 hle13 hle32 (Or.inl hx₁) (Or.inr hx₂))
    · exact hn1 (h23 hle31 hle12 (Or.inr hx₃) (Or.inl hx₂))
  · rcases le_total x₁ x₃ with hle13 | hle31
    · exact hn1 (h23 hle21 hle13 (Or.inl hx₂) (Or.inr hx₃))
    · exact hn3 (h12 hle23 hle31 (Or.inr hx₂) (Or.inl hx₁))
  · exact hn2 (h13 hle32 hle21 (Or.inr hx₃) (Or.inl hx₁))

end NoThreePairwiseAdjacent

section FiniteConvexityCriterion

variable {Ω : Type*}

private lemma nonempty_linearOrder (α : Type*) : Nonempty (LinearOrder α) := by
  classical
  have hr : IsPartialOrder α (@Eq α) :=
    { refl := Eq.refl, trans := fun _ _ _ ↦ Eq.trans, antisymm := fun _ _ h _ ↦ h }
  obtain ⟨s, hs, _⟩ := extend_partialOrder (@Eq α)
  exact ⟨{ le := s, le_refl := hs.refl, le_trans := hs.trans, le_antisymm := hs.antisymm,
           le_total := hs.total, toDecidableLE := Classical.decRel s }⟩

private lemma exists_lexBlockLinearOrder {B : Set Ω} (ι : Type*) (li : LinearOrder ι)
    (S : ι → Set Ω) (hDisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hCover : ∀ x ∈ B, ∃ i : ι, x ∈ S i) (lS : ∀ i : ι, LinearOrder (S i)) :
    ∃ lB : LinearOrder B,
      (∀ i : ι, ∀ D : Set Ω, D ⊆ S i →
        @Set.OrdConnected (S i) (lS i).toPreorder {z : S i | z.1 ∈ D} →
        @Set.OrdConnected B lB.toPreorder {x : B | x.1 ∈ D}) ∧
      (∀ I : Set ι, @Set.OrdConnected ι li.toPreorder I →
        @Set.OrdConnected B lB.toPreorder {x : B | x.1 ∈ ⋃ i ∈ I, S i}) := by
  classical
  let _ : LinearOrder ι := li
  choose idx hMem using fun x : B ↦ hCover x.1 x.2
  have hUnique : ∀ {w : Ω} {i j : ι}, w ∈ S i → w ∈ S j → i = j := fun {w i j} hi hj ↦
    by_contra fun hne ↦ Set.disjoint_left.mp (hDisj hne) hi hj
  have hIdxEq : ∀ {x : B} {i : ι}, x.1 ∈ S i → idx x = i := fun hx ↦ hUnique (hMem _) hx
  let leB : B → B → Prop := fun x y ↦
    idx x < idx y ∨
      ∃ (i : ι) (hx : x.1 ∈ S i) (hy : y.1 ∈ S i),
        @LE.le (S i) (lS i).toLE ⟨x.1, hx⟩ ⟨y.1, hy⟩
  have hIdxLe : ∀ {x y : B}, leB x y → idx x ≤ idx y := by
    rintro x y (hlt | ⟨i, hx, hy, -⟩)
    · exact hlt.le
    · rw [hIdxEq hx, hIdxEq hy]
  have hRefl : ∀ x : B, leB x x :=
    fun x ↦ Or.inr ⟨idx x, hMem x, hMem x, (lS (idx x)).le_refl _⟩
  have hTrans : ∀ x y z : B, leB x y → leB y z → leB x z := by
    rintro x y z (hlt1 | ⟨i₁, hx, hy₁, hle1⟩) (hlt2 | ⟨i₂, hy₂, hz, hle2⟩)
    · exact Or.inl (lt_trans hlt1 hlt2)
    · exact Or.inl (by rwa [hIdxEq hy₂, ← hIdxEq hz] at hlt1)
    · exact Or.inl (by rwa [hIdxEq hy₁, ← hIdxEq hx] at hlt2)
    · obtain rfl : i₁ = i₂ := hUnique hy₁ hy₂
      exact Or.inr ⟨i₁, hx, hz, (lS i₁).le_trans ⟨x.1, hx⟩ ⟨y.1, hy₁⟩ ⟨z.1, hz⟩ hle1 hle2⟩
  have hAntisymm : ∀ x y : B, leB x y → leB y x → x = y := by
    rintro x y (hlt1 | ⟨i₁, hx₁, hy₁, hle1⟩) (hlt2 | ⟨i₂, hy₂, hx₂, hle2⟩)
    · exact (lt_asymm hlt1 hlt2).elim
    · exact (lt_irrefl _ (by rwa [hIdxEq hy₂, hIdxEq hx₂] at hlt1)).elim
    · exact (lt_irrefl _ (by rwa [hIdxEq hx₁, hIdxEq hy₁] at hlt2)).elim
    · obtain rfl : i₁ = i₂ := hUnique hy₁ hy₂
      exact Subtype.ext (congrArg (Subtype.val : S i₁ → Ω) ((lS i₁).le_antisymm _ _ hle1 hle2))
  have hTotal : ∀ x y : B, leB x y ∨ leB y x := fun x y ↦ by
    rcases lt_trichotomy (idx x) (idx y) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · have hyi : y.1 ∈ S (idx x) := heq ▸ hMem y
      rcases (lS (idx x)).le_total ⟨x.1, hMem x⟩ ⟨y.1, hyi⟩ with hle | hge
      exacts [Or.inl (Or.inr ⟨idx x, hMem x, hyi, hle⟩), Or.inr (Or.inr ⟨idx x, hyi, hMem x, hge⟩)]
    · exact Or.inr (Or.inl hgt)
  let lB : LinearOrder B :=
    { le := leB, le_refl := hRefl, le_trans := hTrans, le_antisymm := hAntisymm,
      le_total := hTotal, toDecidableLE := Classical.decRel leB }
  refine ⟨lB, fun i D hDS hOrd ↦ ?_, fun I hI ↦ ?_⟩
  · let _ : LinearOrder B := lB; let _ : LinearOrder (S i) := lS i
    rw [ordConnected_iff_forall_mem_of_le]; intro x z y hxz hzy hxD hyD
    have hxi : idx x = i := hIdxEq (hDS hxD); have hyi : idx y = i := hIdxEq (hDS hyD)
    have hzi : idx z = i := le_antisymm (hyi ▸ hIdxLe hzy) (hxi ▸ hIdxLe hxz)
    rcases hxz with hlt | ⟨j, hxj, hzj, hle1⟩
    · exact (lt_irrefl i (by rwa [hxi, hzi] at hlt)).elim
    · rcases hzy with hlt | ⟨k, hzk, hyk, hle2⟩
      · exact (lt_irrefl i (by rwa [hzi, hyi] at hlt)).elim
      · cases hUnique hxj (hDS hxD); cases hUnique hyk (hDS hyD)
        exact (ordConnected_iff_forall_mem_of_le (A := {w : S i | w.1 ∈ D})).mp hOrd
          hle1 hle2 hxD hyD
  · let _ : LinearOrder B := lB; rw [ordConnected_iff_forall_mem_of_le]
    intro x z y hxz hzy hx hy
    obtain ⟨ix, hixI, hxS⟩ := mem_iUnion₂.mp hx; obtain ⟨iy, hiyI, hyS⟩ := mem_iUnion₂.mp hy
    exact mem_iUnion₂.mpr ⟨idx z, (ordConnected_iff_forall_mem_of_le (A := I)).mp hI
      (hIdxEq hxS ▸ hIdxLe hxz) (hIdxEq hyS ▸ hIdxLe hzy) hixI hiyI, hMem z⟩

private lemma mem_of_step_walk_fin {n : ℕ} {I : Set (Fin n)} {i j : Fin n} (hi : i ∈ I)
    (hw : Relation.ReflTransGen
      (fun a b : Fin n ↦ a ∈ I ∧ b ∈ I ∧ |(a : ℤ) - (b : ℤ)| = 1) i j)
    {k : Fin n} (hk : (i ≤ k ∧ k ≤ j) ∨ (j ≤ k ∧ k ≤ i)) : k ∈ I := by
  induction hw with
  | refl => rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact le_antisymm h2 h1 ▸ hi
  | @tail b c _ hbc ih =>
    by_cases hkc : k = c
    · exact hkc ▸ hbc.2.1
    · have hkne : k.val ≠ c.val := fun h ↦ hkc (Fin.ext h)
      have hstep : b.val + 1 = c.val ∨ c.val + 1 = b.val := by
        rcases le_total (b : ℤ) (c : ℤ) with hle | hge
        · have := hbc.2.2; rw [abs_of_nonpos (by omega)] at this; omega
        · have := hbc.2.2; rw [abs_of_nonneg (by omega)] at this; omega
      exact ih (by simp only [Fin.le_def] at hk ⊢; omega)

private lemma exists_linearOrder_autonomous_of_path_or_edgeless {P : Set (Set Ω)}
    (hP : IsPatchwork P) (hPfin : P.Finite)
    (hc : ∀ B : Set Ω, IsPatchworkAutonomous P B → IsPathCohort P B ∨ IsEdgelessCohort P B) :
    ∀ {B : Set Ω}, IsPatchworkAutonomous P B →
      ∃ l : LinearOrder B,
        ∀ D ∈ P, D ⊆ B → @Set.OrdConnected B l.toPreorder {x : B | x.1 ∈ D} := by
  classical
  suffices hInd : ∀ k : ℕ, ∀ {B : Set Ω}, IsPatchworkAutonomous P B →
      {X : Set Ω | IsPatchworkAutonomous P X ∧ X ⊆ B}.ncard = k →
      ∃ l : LinearOrder B,
        ∀ D ∈ P, D ⊆ B → @Set.OrdConnected B l.toPreorder {x : B | x.1 ∈ D} from
    fun {B} hB ↦ hInd _ hB rfl
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro B hB hk
    have hSubFin : {X : Set Ω | IsPatchworkAutonomous P X ∧ X ⊆ B}.Finite :=
      hPfin.subset fun X hX ↦ hX.1.mem
    have hIH : ∀ C : patchworkCohort P B, ∃ l : LinearOrder C.1,
        ∀ D ∈ P, D ⊆ C.1 → @Set.OrdConnected C.1 l.toPreorder {z : C.1 | z.1 ∈ D} := fun ⟨C, hC⟩ ↦
      let hCB := ssubset_of_mem_patchworkCohort hC
      ih _ (hk ▸ ncard_lt_ncard ⟨fun X ⟨hX, hXC⟩ ↦ ⟨hX, hXC.trans hCB.subset⟩,
        fun hsub ↦ hCB.not_ge (hsub ⟨hB, Subset.rfl⟩).2⟩ hSubFin)
        (isPatchworkAutonomous_of_mem_patchworkCohort hC) rfl
    choose lC hlC using hIH
    have hProperSub : ∀ {D : Set Ω}, D ∈ P → D.Nonempty → D ⊂ B →
        (∃ C ∈ patchworkCohort P B, D ⊆ C) ∨ leastAutonomousSuperset P D = B := by
      intro D _ hDne hDB
      have hDuniv : D ≠ Set.univ := fun hEq ↦ (hEq ▸ hDB).not_ge (subset_univ _)
      obtain ⟨hLAut, hDL, hLMin⟩ := leastAutonomousSuperset_spec hP hPfin hDne hDuniv
      rcases eq_or_ssubset_of_subset (hLMin hB hDB) with hEq | hLss
      · exact Or.inr hEq
      · obtain ⟨C, hLC, hCMax⟩ := (hPfin.subset (t := {X | IsPatchworkAutonomous P X ∧ X ⊂ B})
          fun X hX ↦ hX.1.mem).exists_le_maximal ⟨hLAut, hLss⟩
        exact Or.inl ⟨C, mem_patchworkCohort_iff.mpr hCMax, hDL.subset.trans hLC⟩
    rcases hc B hB with hp | he
    · obtain ⟨_, ⟨n, _, A, hInj, hRange, hAdj⟩, hUB⟩ := isPathCohort_iff.mp hp
      have hACoh : ∀ i : Fin n, A i ∈ patchworkCohort P B := fun i ↦ hRange ▸ mem_range_self i
      have hDisj : Pairwise fun i j : Fin n ↦ Disjoint (A i) (A j) := fun i j hij ↦
        pairwiseDisjoint_patchworkCohort P B (hACoh i) (hACoh j) (hInj.ne hij)
      have hCover : ∀ x ∈ B, ∃ i : Fin n, x ∈ A i := fun x hx ↦ by
        obtain ⟨C, hCCoh, hxC⟩ := mem_sUnion.mp (hUB ▸ hx)
        obtain ⟨i, rfl⟩ := hRange.symm ▸ hCCoh; exact ⟨i, hxC⟩
      obtain ⟨lB, hBlock, hBiUnion⟩ := exists_lexBlockLinearOrder (Fin n) inferInstance A
        hDisj hCover fun i ↦ lC ⟨A i, hACoh i⟩
      refine ⟨lB, fun D hDP hDB ↦ ?_⟩; let _ : LinearOrder B := lB
      rcases D.eq_empty_or_nonempty with rfl | hDne
      · simpa using (ordConnected_empty : (∅ : Set B).OrdConnected)
      · rcases eq_or_ssubset_of_subset hDB with hEq | hDss
        · rw [hEq, show {x : B | x.1 ∈ B} = Set.univ from eq_univ_of_forall Subtype.prop]
          exact ordConnected_univ
        · rcases hProperSub hDP hDne hDss with ⟨C, hCCoh, hDC⟩ | hLB
          · obtain ⟨i, rfl⟩ := hRange.symm ▸ hCCoh
            exact hBlock i D hDC (hlC ⟨A i, hACoh i⟩ D hDP hDC)
          · have hDuniv : D ≠ Set.univ := fun hEq ↦ (hEq ▸ hDss).not_ge (subset_univ _)
            let K := maxAutonomousSubsets P D
            have hKU : ⋃₀ K = D := (eq_sUnion_maxAutonomousSubsets hP hPfin hDP).2
            have hKCoh : K ⊆ patchworkCohort P B :=
              hLB ▸ maxAutonomousSubsets_subset_patchworkCohort hP hPfin hDP hDne hDuniv
            have hKConn := connected_maxAutonomousSubsets hP hPfin hDP hDne
            let I : Set (Fin n) := {i : Fin n | A i ∈ K}
            have hDEq : D = ⋃ i ∈ I, A i := by
              rw [← hKU]; ext x; simp only [mem_sUnion, mem_iUnion]
              refine ⟨fun ⟨M, hMK, hxM⟩ ↦ ?_, fun ⟨i, hiI, hxi⟩ ↦ ⟨A i, hiI, hxi⟩⟩
              obtain ⟨i, rfl⟩ := hRange.symm ▸ hKCoh hMK; exact ⟨i, hMK, hxM⟩
            have hIOrd : I.OrdConnected := by
              rw [ordConnected_iff_forall_mem_of_le]; intro i k j hik hkj hiI hjI
              have hReach := (SimpleGraph.reachable_iff_reflTransGen _ _).mp
                (hKConn.preconnected ⟨A i, hiI⟩ ⟨A j, hjI⟩)
              have hStep : ∀ u v : K,
                  Relation.ReflTransGen (patchworkAdjacencyGraph P K).Adj u v →
                  ∀ ia iv : Fin n, A ia = u.1 → A iv = v.1 →
                  Relation.ReflTransGen
                    (fun a b : Fin n ↦ a ∈ I ∧ b ∈ I ∧ |(a : ℤ) - (b : ℤ)| = 1) ia iv := by
                intro u v huv; induction huv with
                | refl => intro ia iv hia hiv; cases hInj (hia.trans hiv.symm); exact .refl
                | @tail w z _ hadjwz ihw =>
                  intro ia iz hia hiz
                  obtain ⟨iw, hiw⟩ := hRange.symm ▸ hKCoh w.2
                  have hwI : iw ∈ I := by dsimp [I]; rw [hiw]; exact w.2
                  have hzI : iz ∈ I := by dsimp [I]; rw [hiz]; exact z.2
                  have hadjP := (patchworkAdjacencyGraph_adj.mp hadjwz).2
                  rw [← hiw, ← hiz] at hadjP
                  exact (ihw ia iw hia hiw).tail ⟨hwI, hzI, (hAdj iw iz).mp hadjP⟩
              exact mem_of_step_walk_fin hiI (hStep _ _ hReach i j rfl rfl) (Or.inl ⟨hik, hkj⟩)
            rw [hDEq]; exact hBiUnion I hIOrd
    · let ι := Option (patchworkCohort P B)
      let li : LinearOrder ι := (nonempty_linearOrder ι).some
      let lNon : LinearOrder (patchworkNonCohort P B) :=
        (nonempty_linearOrder (patchworkNonCohort P B)).some
      let S : ι → Set Ω := fun o ↦ Option.elim o (patchworkNonCohort P B) Subtype.val
      have hDisj : Pairwise fun i j : ι ↦ Disjoint (S i) (S j) := by
        rintro (_ | ⟨C₁, hC₁⟩) (_ | ⟨C₂, hC₂⟩) hne
        · exact (hne rfl).elim
        · exact disjoint_left.mpr fun x hxN hxC ↦ (mem_patchworkNonCohort_iff.mp hxN).2 C₂ hC₂ hxC
        · exact disjoint_left.mpr fun x hxC hxN ↦ (mem_patchworkNonCohort_iff.mp hxN).2 C₁ hC₁ hxC
        · exact pairwiseDisjoint_patchworkCohort P B hC₁ hC₂ fun hEq ↦
            hne (congrArg some (Subtype.ext hEq))
      have hCover : ∀ x ∈ B, ∃ i : ι, x ∈ S i := fun x hxB ↦ by
        by_cases hxU : x ∈ ⋃₀ patchworkCohort P B
        · obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp hxU; exact ⟨some ⟨C, hC⟩, hxC⟩
        · exact ⟨none, mem_patchworkNonCohort_iff.mpr
            ⟨hxB, fun C hC hxC ↦ hxU (mem_sUnion.mpr ⟨C, hC, hxC⟩)⟩⟩
      let lS : ∀ i : ι, LinearOrder (S i) := fun o ↦
        match o with | none => lNon | some C => lC C
      obtain ⟨lB, hBlock, -⟩ := exists_lexBlockLinearOrder ι li S hDisj hCover lS
      refine ⟨lB, fun D hDP hDB ↦ ?_⟩; let _ : LinearOrder B := lB
      rcases D.eq_empty_or_nonempty with rfl | hDne
      · simpa using (ordConnected_empty : (∅ : Set B).OrdConnected)
      · rcases eq_or_ssubset_of_subset hDB with hEq | hDss
        · rw [hEq, show {x : B | x.1 ∈ B} = Set.univ from eq_univ_of_forall Subtype.prop]
          exact ordConnected_univ
        · rcases hProperSub hDP hDne hDss with ⟨C, hCCoh, hDC⟩ | hLB
          · exact hBlock (some ⟨C, hCCoh⟩) D hDC (hlC ⟨C, hCCoh⟩ D hDP hDC)
          · have hDuniv : D ≠ Set.univ := fun hEq ↦ (hEq ▸ hDss).not_ge (subset_univ _)
            let K := maxAutonomousSubsets P D
            have hKU : ⋃₀ K = D := (eq_sUnion_maxAutonomousSubsets hP hPfin hDP).2
            have hKCoh : K ⊆ patchworkCohort P B :=
              hLB ▸ maxAutonomousSubsets_subset_patchworkCohort hP hPfin hDP hDne hDuniv
            have hKConn := connected_maxAutonomousSubsets hP hPfin hDP hDne
            obtain ⟨⟨C₀, hC₀K⟩⟩ := hKConn.nonempty
            have hKEq : K = {C₀} := Subset.antisymm
              (fun M hMK ↦ by
                have hReach := (SimpleGraph.reachable_iff_reflTransGen _ _).mp
                  (hKConn.preconnected ⟨M, hMK⟩ ⟨C₀, hC₀K⟩)
                cases hReach with
                | refl => rfl
                | @tail w _ _ hadj =>
                  exact ((isEdgelessCohort_iff.mp he) (hKCoh w.2) (hKCoh hC₀K)
                    (patchworkAdjacencyGraph_adj.mp hadj).2).elim)
              (singleton_subset_iff.mpr hC₀K)
            have hDC₀ : D = C₀ := by rw [← hKU, hKEq, sUnion_singleton]
            rw [hDC₀]
            exact hBlock (some ⟨C₀, hKCoh hC₀K⟩) C₀ Subset.rfl
              (hlC ⟨C₀, hKCoh hC₀K⟩ C₀ (mem_of_mem_patchworkCohort (hKCoh hC₀K)) Subset.rfl)

private lemma admitsConvexLinearOrder_of_forall_autonomous_path_or_edgeless {P : Set (Set Ω)}
    (hP : IsPatchwork P) (hPfin : P.Finite)
    (hc : ∀ B : Set Ω, IsPatchworkAutonomous P B → IsPathCohort P B ∨ IsEdgelessCohort P B) :
    AdmitsConvexLinearOrder P := by
  by_cases hUnivNe : (Set.univ : Set Ω).Nonempty
  · obtain ⟨lU, hlU⟩ := exists_linearOrder_autonomous_of_path_or_edgeless hP hPfin hc
      (hP.isPatchworkAutonomous_univ_iff.mpr hUnivNe)
    let e : Ω ≃ (Set.univ : Set Ω) :=
      ⟨fun x ↦ ⟨x, trivial⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let lΩ : LinearOrder Ω :=
      { le := fun x y ↦ @LE.le _ lU.toLE (e x) (e y)
        le_refl := fun x ↦ lU.le_refl (e x)
        le_trans := fun x y z ↦ lU.le_trans (e x) (e y) (e z)
        le_antisymm := fun x y hxy hyx ↦ e.injective (lU.le_antisymm (e x) (e y) hxy hyx)
        le_total := fun x y ↦ lU.le_total (e x) (e y)
        toDecidableLE := Classical.decRel _ }
    refine AdmitsConvexLinearOrder.of_linearOrder lΩ fun D hDP ↦ ?_
    let _ : LinearOrder Ω := lΩ; let _ : LinearOrder (Set.univ : Set Ω) := lU
    rw [ordConnected_iff_forall_mem_of_le]
    intro x z y hxz hzy hxD hyD
    exact (ordConnected_iff_forall_mem_of_le (A := {u : (Set.univ : Set Ω) | u.1 ∈ D})).mp
      (hlU D hDP (subset_univ D)) hxz hzy hxD hyD
  · obtain ⟨lΩ⟩ := nonempty_linearOrder Ω
    refine AdmitsConvexLinearOrder.of_linearOrder lΩ fun D _ ↦ ?_
    let _ : LinearOrder Ω := lΩ
    rw [ordConnected_iff_forall_mem_of_le]
    exact fun x _ _ _ _ _ _ ↦ (hUnivNe ⟨x, trivial⟩).elim

/-- Three-way equivalence characterizing when a finite patchwork `P` on an arbitrary type `Ω` admits
a linear order making all members of `P` order-convex. -/
theorem tfae_convex_finite_patchwork {P : Set (Set Ω)} (hP : IsPatchwork P) (hPfin : P.Finite) :
    List.TFAE [AdmitsConvexLinearOrder P, NoThreePairwiseAdjacent P,
      ∀ B : Set Ω, IsPatchworkAutonomous P B → IsPathCohort P B ∨ IsEdgelessCohort P B] := by
  tfae_have 1 → 2 := noThreePairwiseAdjacent_of_admitsConvexLinearOrder
  tfae_have 2 → 3 := fun hNo3 B hB ↦ by
    rcases isCompleteCohort_or_isPathCohort_or_isEdgelessCohort hP hPfin hB with hComp | hp | he
    · exfalso
      obtain ⟨hCard3, hClique, -⟩ := isCompleteCohort_iff.mp hComp
      have hCFin : (patchworkCohort P B).Finite :=
        hPfin.subset fun X hX ↦ mem_of_mem_patchworkCohort hX
      obtain ⟨A₁, hA₁⟩ := (Set.ncard_pos hCFin).mp (by omega)
      have hRemFin : (patchworkCohort P B \ {A₁}).Finite := hCFin.subset sdiff_subset
      have hRemCard : 1 < (patchworkCohort P B \ {A₁}).ncard := by
        have hIns : insert A₁ (patchworkCohort P B \ {A₁}) = patchworkCohort P B :=
          insert_sdiff_singleton.trans (insert_eq_of_mem hA₁)
        have hEq := congrArg Set.ncard hIns
        have hNotMem : A₁ ∉ patchworkCohort P B \ {A₁} := fun h ↦ h.2 rfl
        rw [ncard_insert_of_notMem hNotMem hRemFin] at hEq; omega
      obtain ⟨A₂, A₃, ⟨hA₂, hne21⟩, ⟨hA₃, hne31⟩, hne23⟩ :=
        (Set.one_lt_ncard_iff hRemFin).mp hRemCard
      exact (noThreePairwiseAdjacent_iff.mp hNo3)
        (mem_of_mem_patchworkCohort hA₁) (mem_of_mem_patchworkCohort hA₂)
        (mem_of_mem_patchworkCohort hA₃) (nonempty_of_mem_patchworkCohort hA₁)
        (nonempty_of_mem_patchworkCohort hA₂) (nonempty_of_mem_patchworkCohort hA₃)
        (hClique hA₁ hA₂ (Ne.symm (mem_singleton_iff.not.mp hne21)))
        (hClique hA₂ hA₃ hne23)
        (hClique hA₁ hA₃ (Ne.symm (mem_singleton_iff.not.mp hne31)))
    · exact Or.inl hp
    · exact Or.inr he
  tfae_have 3 → 1 := admitsConvexLinearOrder_of_forall_autonomous_path_or_edgeless hP hPfin
  tfae_finish

/-- A finite patchwork `P` on `Ω` admits a convex linear order if and only if no three nonempty
members of `P` are pairwise adjacent. -/
theorem admitsConvexLinearOrder_iff_noThreePairwiseAdjacent_of_finite {P : Set (Set Ω)}
    (hP : IsPatchwork P) (hPfin : P.Finite) :
    AdmitsConvexLinearOrder P ↔ NoThreePairwiseAdjacent P :=
  (tfae_convex_finite_patchwork hP hPfin).out 1 2

/-- In a finite patchwork `P`, no three nonempty members are pairwise adjacent if and only if every
autonomous set falls under `IsPathCohort` or `IsEdgelessCohort`. -/
theorem noThreePairwiseAdjacent_iff_forall_autonomous_path_or_edgeless {P : Set (Set Ω)}
    (hP : IsPatchwork P) (hPfin : P.Finite) :
    NoThreePairwiseAdjacent P ↔
      ∀ B : Set Ω, IsPatchworkAutonomous P B → IsPathCohort P B ∨ IsEdgelessCohort P B :=
  (tfae_convex_finite_patchwork hP hPfin).out 2 3

/-- A finite patchwork `P` on `Ω` admits a convex linear order if and only if every autonomous set
in `P` falls under `IsPathCohort` or `IsEdgelessCohort`. -/
theorem admitsConvexLinearOrder_iff_forall_autonomous_path_or_edgeless {P : Set (Set Ω)}
    (hP : IsPatchwork P) (hPfin : P.Finite) :
    AdmitsConvexLinearOrder P ↔
      ∀ B : Set Ω, IsPatchworkAutonomous P B → IsPathCohort P B ∨ IsEdgelessCohort P B :=
  (tfae_convex_finite_patchwork hP hPfin).out 1 3

end FiniteConvexityCriterion

section ArbitraryConvexityCriterion

/-- An arbitrary (not necessarily finite) patchwork `P` of subsets of `Ω` admits a linear order
under which all members of `P` are order-convex if and only if no three nonempty members of `P` are
pairwise adjacent in `P`. -/
theorem admitsConvexLinearOrder_iff_noThreePairwiseAdjacent {Ω : Type*} {P : Set (Set Ω)}
    (hP : IsPatchwork P) :
    AdmitsConvexLinearOrder P ↔ NoThreePairwiseAdjacent P := by
  refine ⟨noThreePairwiseAdjacent_of_admitsConvexLinearOrder, fun hNo3 ↦ ?_⟩
  rw [admitsConvexLinearOrder_iff_forall_finite]
  intro C' hC'P hC'fin
  exact ((admitsConvexLinearOrder_iff_noThreePairwiseAdjacent_of_finite
    (isPatchwork_patchworkClosure C') (finite_patchworkClosure hC'fin)).mpr
    (hNo3.mono (patchworkClosure_minimal hC'P hP))).mono (subset_patchworkClosure C')

end ArbitraryConvexityCriterion

section RealLinePatchworks

/-- The infinite patchwork `\mathcal{P}_1` on `ℝ` consisting of `∅`, `Set.univ`, and all bounded
nonempty half-open intervals `[a, b)` (`a < b`). -/
def realHalfOpenPatchwork : Set (Set ℝ) :=
  {∅, Set.univ} ∪ {S : Set ℝ | ∃ a b : ℝ, a < b ∧ S = Set.Ico a b}

theorem realHalfOpenPatchwork_def :
    realHalfOpenPatchwork =
      ({∅, Set.univ} ∪ {S : Set ℝ | ∃ a b : ℝ, a < b ∧ S = Set.Ico a b}) :=
  Subset.antisymm (fun _ h ↦ h) (fun _ h ↦ h)

@[simp, grind =] theorem mem_realHalfOpenPatchwork_iff {S : Set ℝ} :
    S ∈ realHalfOpenPatchwork ↔
      S = ∅ ∨ S = Set.univ ∨ ∃ a b : ℝ, a < b ∧ S = Set.Ico a b := by
  simp [realHalfOpenPatchwork, or_assoc]

/-- `realHalfOpenPatchwork` (`\mathcal{P}_1`) is a patchwork on `ℝ`. -/
theorem isPatchwork_realHalfOpenPatchwork : IsPatchwork realHalfOpenPatchwork := by
  rw [isPatchwork_iff]
  refine ⟨by simp, by simp, fun A hA B hB hov ↦ ?_⟩
  rcases mem_realHalfOpenPatchwork_iff.mp hA with rfl | rfl | ⟨a, b, hab, rfl⟩
  · exact (not_overlaps_empty_left B hov).elim
  · exact (not_overlaps_univ_left B hov).elim
  · rcases mem_realHalfOpenPatchwork_iff.mp hB with rfl | rfl | ⟨c, d, hcd, rfl⟩
    · exact (not_overlaps_empty_right _ hov).elim
    · exact (not_overlaps_univ_right _ hov).elim
    · obtain ⟨⟨x₀, hxAB, hxCD⟩, hnAB, hnBA⟩ := overlaps_iff.mp hov
      rw [mem_Ico] at hxAB hxCD
      have had : a < d := lt_of_le_of_lt hxAB.1 hxCD.2
      have hcb : c < b := lt_of_le_of_lt hxCD.1 hxAB.2
      have hInterLt : max a c < min b d := lt_min (max_lt hab hcb) (max_lt had hcd)
      have hInter : Set.Ico a b ∩ Set.Ico c d ∈ realHalfOpenPatchwork := by
        rw [Set.Ico_inter_Ico, mem_realHalfOpenPatchwork_iff]
        exact Or.inr (Or.inr ⟨max a c, min b d, hInterLt, rfl⟩)
      have hUnionEq : Set.Ico a b ∪ Set.Ico c d = Set.Ico (min a c) (max b d) := by
        ext z; simp only [mem_union, mem_Ico, min_le_iff, lt_max_iff]
        refine ⟨?_, ?_⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [⟨Or.inl h1, Or.inl h2⟩, ⟨Or.inr h1, Or.inr h2⟩]
        · rintro ⟨hmin, hmax⟩; by_cases hzb : z < b
          · exact if haz : a ≤ z then Or.inl ⟨haz, hzb⟩
              else Or.inr ⟨by rcases hmin with h | h <;> linarith, by linarith⟩
          · exact Or.inr ⟨by linarith, by rcases hmax with h | h <;> linarith⟩
      have hUnion : Set.Ico a b ∪ Set.Ico c d ∈ realHalfOpenPatchwork := by
        rw [hUnionEq, mem_realHalfOpenPatchwork_iff]
        exact Or.inr (Or.inr ⟨min a c, max b d,
          lt_of_le_of_lt (min_le_left a c) (lt_of_lt_of_le hab (le_max_left b d)), rfl⟩)
      have hNotSubAB : ¬ (c ≤ a ∧ b ≤ d) := fun ⟨h1, h2⟩ ↦
        hnAB fun z hz ↦ ⟨le_trans h1 hz.1, lt_of_lt_of_le hz.2 h2⟩
      have hNotSubBA : ¬ (a ≤ c ∧ d ≤ b) := fun ⟨h1, h2⟩ ↦
        hnBA fun z hz ↦ ⟨le_trans h1 hz.1, lt_of_lt_of_le hz.2 h2⟩
      have hDiff : Set.Ico a b \ Set.Ico c d ∈ realHalfOpenPatchwork := by
        by_cases hac : a < c
        · have hbd : b < d := by_contra fun h ↦ hNotSubBA ⟨hac.le, le_of_not_gt h⟩
          have hEq : Set.Ico a b \ Set.Ico c d = Set.Ico a c := by
            ext z; simp only [mem_sdiff, mem_Ico, not_and]
            exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, by_contra fun hcz ↦
              not_lt_of_ge (le_of_not_gt (h3 (le_of_not_gt hcz))) (lt_trans h2 hbd)⟩,
              fun ⟨h1, h2⟩ ↦ ⟨⟨h1, lt_trans h2 hcb⟩, fun hcz _ ↦ absurd hcz (not_le_of_gt h2)⟩⟩
          rw [hEq, mem_realHalfOpenPatchwork_iff]; exact Or.inr (Or.inr ⟨a, c, hac, rfl⟩)
        · have hca : c ≤ a := le_of_not_gt hac
          have hdb : d < b := by_contra fun h ↦ hNotSubAB ⟨hca, le_of_not_gt h⟩
          have hEq : Set.Ico a b \ Set.Ico c d = Set.Ico d b := by
            ext z; simp only [mem_sdiff, mem_Ico, not_and]
            exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨le_of_not_gt (h3 (le_trans hca h1)), h2⟩,
              fun ⟨h1, h2⟩ ↦ ⟨⟨le_trans had.le h1, h2⟩, fun _ hzd ↦ absurd hzd (not_lt_of_ge h1)⟩⟩
          rw [hEq, mem_realHalfOpenPatchwork_iff]; exact Or.inr (Or.inr ⟨d, b, hdb, rfl⟩)
      exact ⟨hInter, hUnion, hDiff⟩

/-- Every member of `realHalfOpenPatchwork` (`\mathcal{P}_1`) is convex under the standard linear
order on `ℝ`. -/
theorem admitsConvexLinearOrder_realHalfOpenPatchwork :
    AdmitsConvexLinearOrder realHalfOpenPatchwork := by
  refine AdmitsConvexLinearOrder.of_linearOrder inferInstance fun S hS ↦ ?_
  rcases mem_realHalfOpenPatchwork_iff.mp hS with rfl | rfl | ⟨a, b, -, rfl⟩
  exacts [ordConnected_empty, ordConnected_univ, Set.ordConnected_Ico]

/-- The only autonomous set in `realHalfOpenPatchwork` (`\mathcal{P}_1`) is `Set.univ`. -/
theorem isPatchworkAutonomous_realHalfOpenPatchwork_iff {A : Set ℝ} :
    IsPatchworkAutonomous realHalfOpenPatchwork A ↔ A = Set.univ := by
  refine ⟨fun hA ↦ ?_, fun hEq ↦ hEq ▸
    isPatchwork_realHalfOpenPatchwork.isPatchworkAutonomous_univ_iff.mpr ⟨0, trivial⟩⟩
  rcases mem_realHalfOpenPatchwork_iff.mp hA.mem with rfl | rfl | ⟨a, b, hab, rfl⟩
  · exact (not_isPatchworkAutonomous_empty _ hA).elim
  · rfl
  · exfalso
    let B := Set.Ico ((a + b) / 2) (b + 1)
    have hBMem : B ∈ realHalfOpenPatchwork :=
      mem_realHalfOpenPatchwork_iff.mpr (Or.inr (Or.inr ⟨(a + b) / 2, b + 1, by linarith, rfl⟩))
    refine hA.not_overlaps hBMem (overlaps_iff.mpr ⟨⟨(a + b) / 2, ?_, ?_⟩, ?_, ?_⟩)
    · rw [mem_Ico]; constructor <;> linarith
    · rw [mem_Ico]; constructor <;> linarith
    · intro hsub; have haB := mem_Ico.mp (hsub (a := a) ⟨le_rfl, hab⟩); linarith
    · intro hsub; have hbA := mem_Ico.mp (hsub (a := b) ⟨by linarith, by linarith⟩); linarith

/-- The infinite patchwork `\mathcal{P}_2` on `ℝ` consisting of all finite unions of members of
`realHalfOpenPatchwork` (`\mathcal{P}_1`). -/
def realFiniteUnionHalfOpenPatchwork : Set (Set ℝ) :=
  {S : Set ℝ | ∃ 𝓕 : Set (Set ℝ), 𝓕.Finite ∧ 𝓕 ⊆ realHalfOpenPatchwork ∧ S = ⋃₀ 𝓕}

theorem realFiniteUnionHalfOpenPatchwork_def :
    realFiniteUnionHalfOpenPatchwork =
      {S : Set ℝ | ∃ 𝓕 : Set (Set ℝ), 𝓕.Finite ∧ 𝓕 ⊆ realHalfOpenPatchwork ∧ S = ⋃₀ 𝓕} :=
  Subset.antisymm (fun _ h ↦ h) (fun _ h ↦ h)

@[grind =] theorem mem_realFiniteUnionHalfOpenPatchwork_iff {S : Set ℝ} :
    S ∈ realFiniteUnionHalfOpenPatchwork ↔
      ∃ 𝓕 : Set (Set ℝ), 𝓕.Finite ∧ 𝓕 ⊆ realHalfOpenPatchwork ∧ S = ⋃₀ 𝓕 := Iff.rfl

private def isFinUnionBoundedIco (S : Set ℝ) : Prop :=
  ∃ F : Finset (ℝ × ℝ), (∀ p ∈ F, p.1 < p.2) ∧ S = ⋃ p ∈ F, Set.Ico p.1 p.2

private lemma isFinUnionBoundedIco_empty : isFinUnionBoundedIco ∅ := ⟨∅, by simp, by simp⟩

private lemma isFinUnionBoundedIco_Ico (a b : ℝ) : isFinUnionBoundedIco (Set.Ico a b) :=
  if hab : a < b then ⟨{(a, b)}, by simp [hab], by simp⟩
  else Set.Ico_eq_empty hab ▸ isFinUnionBoundedIco_empty

private lemma isFinUnionBoundedIco_union {S₁ S₂ : Set ℝ} (h₁ : isFinUnionBoundedIco S₁)
    (h₂ : isFinUnionBoundedIco S₂) : isFinUnionBoundedIco (S₁ ∪ S₂) := by
  classical
  obtain ⟨F₁, hF₁, rfl⟩ := h₁; obtain ⟨F₂, hF₂, rfl⟩ := h₂
  refine ⟨F₁ ∪ F₂, fun p hp ↦ (Finset.mem_union.mp hp).elim (hF₁ p) (hF₂ p), ?_⟩
  ext x; simp only [mem_union, mem_iUnion, Finset.mem_union]
  exact ⟨fun h ↦ h.elim (fun ⟨p, hp, hx⟩ ↦ ⟨p, Or.inl hp, hx⟩)
    (fun ⟨p, hp, hx⟩ ↦ ⟨p, Or.inr hp, hx⟩),
    fun ⟨p, hp, hx⟩ ↦ hp.elim (fun hp1 ↦ Or.inl ⟨p, hp1, hx⟩) (fun hp2 ↦ Or.inr ⟨p, hp2, hx⟩)⟩

private lemma isFinUnionBoundedIco_biUnion {α : Type*} (s : Finset α) {f : α → Set ℝ}
    (hf : ∀ a ∈ s, isFinUnionBoundedIco (f a)) : isFinUnionBoundedIco (⋃ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isFinUnionBoundedIco_empty
  | insert a s _ ih =>
    rw [show (⋃ x ∈ insert a s, f x) = f a ∪ ⋃ x ∈ s, f x by ext; simp]
    exact isFinUnionBoundedIco_union (hf a (Finset.mem_insert_self a s))
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma isFinUnionBoundedIco_inter {S₁ S₂ : Set ℝ} (h₁ : isFinUnionBoundedIco S₁)
    (h₂ : isFinUnionBoundedIco S₂) : isFinUnionBoundedIco (S₁ ∩ S₂) := by
  obtain ⟨F₁, -, rfl⟩ := h₁; obtain ⟨F₂, -, rfl⟩ := h₂
  have hEq : (⋃ p ∈ F₁, Set.Ico p.1 p.2) ∩ (⋃ q ∈ F₂, Set.Ico q.1 q.2) =
      ⋃ p ∈ F₁, ⋃ q ∈ F₂, Set.Ico (max p.1 q.1) (min p.2 q.2) := by
    ext x; simp only [mem_inter_iff, mem_iUnion, ← Set.Ico_inter_Ico]
    exact ⟨fun ⟨⟨p, hp, hxp⟩, ⟨q, hq, hxq⟩⟩ ↦ ⟨p, hp, q, hq, hxp, hxq⟩,
      fun ⟨p, hp, q, hq, hxp, hxq⟩ ↦ ⟨⟨p, hp, hxp⟩, ⟨q, hq, hxq⟩⟩⟩
  rw [hEq]; exact isFinUnionBoundedIco_biUnion F₁ fun _ _ ↦
    isFinUnionBoundedIco_biUnion F₂ fun _ _ ↦ isFinUnionBoundedIco_Ico _ _

private lemma Ico_sdiff_Ico (a b c d : ℝ) :
    Set.Ico a b \ Set.Ico c d = Set.Ico a (min b c) ∪ Set.Ico (max a d) b := by
  ext x; simp only [mem_sdiff, mem_Ico, mem_union, lt_min_iff, max_le_iff, not_and]
  refine ⟨fun ⟨⟨ha, hb⟩, hncd⟩ ↦ if hxc : x < c then Or.inl ⟨ha, hb, hxc⟩
    else Or.inr ⟨⟨ha, le_of_not_gt (hncd (le_of_not_gt hxc))⟩, hb⟩, ?_⟩
  rintro (⟨ha, hb, hxc⟩ | ⟨⟨ha, hdx⟩, hb⟩)
  exacts [⟨⟨ha, hb⟩, fun hcx _ ↦ absurd hcx (not_le_of_gt hxc)⟩,
    ⟨⟨ha, hb⟩, fun _ hxd ↦ absurd hxd (not_lt_of_ge hdx)⟩]

private lemma isFinUnionBoundedIco_sdiff_finset (a b : ℝ) (F₂ : Finset (ℝ × ℝ)) :
    isFinUnionBoundedIco (Set.Ico a b \ ⋃ q ∈ F₂, Set.Ico q.1 q.2) := by
  classical
  induction F₂ using Finset.induction_on with
  | empty => simpa using isFinUnionBoundedIco_Ico a b
  | insert q F₂ _ ih =>
    have hEq : Set.Ico a b \ (⋃ r ∈ insert q F₂, Set.Ico r.1 r.2) =
        (Set.Ico a b \ ⋃ r ∈ F₂, Set.Ico r.1 r.2) ∩ (Set.Ico a b \ Set.Ico q.1 q.2) := by
      ext x; simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, mem_sdiff, mem_union,
        mem_inter_iff]; tauto
    rw [hEq, Ico_sdiff_Ico]; exact isFinUnionBoundedIco_inter ih
      (isFinUnionBoundedIco_union (isFinUnionBoundedIco_Ico _ _) (isFinUnionBoundedIco_Ico _ _))

private lemma isFinUnionBoundedIco_sdiff {S₁ S₂ : Set ℝ} (h₁ : isFinUnionBoundedIco S₁)
    (h₂ : isFinUnionBoundedIco S₂) : isFinUnionBoundedIco (S₁ \ S₂) := by
  obtain ⟨F₁, -, rfl⟩ := h₁; obtain ⟨F₂, -, rfl⟩ := h₂
  have hUnionDiff : (⋃ p ∈ F₁, Set.Ico p.1 p.2) \ (⋃ q ∈ F₂, Set.Ico q.1 q.2) =
      ⋃ p ∈ F₁, (Set.Ico p.1 p.2 \ ⋃ q ∈ F₂, Set.Ico q.1 q.2) := by
    ext x; simp only [mem_sdiff, mem_iUnion]
    exact ⟨fun ⟨⟨p, hp, hxp⟩, hn⟩ ↦ ⟨p, hp, hxp, hn⟩, fun ⟨p, hp, hxp, hn⟩ ↦ ⟨⟨p, hp, hxp⟩, hn⟩⟩
  rw [hUnionDiff]
  exact isFinUnionBoundedIco_biUnion F₁ fun p _ ↦ isFinUnionBoundedIco_sdiff_finset p.1 p.2 F₂

private lemma isFinUnionBoundedIco_subset_Ico {S : Set ℝ} (hS : isFinUnionBoundedIco S) :
    ∃ L R : ℝ, L < R ∧ S ⊆ Set.Ico L R := by
  classical
  obtain ⟨F, hF, rfl⟩ := hS; induction F using Finset.induction_on with
  | empty => exact ⟨0, 1, by norm_num, by simp⟩
  | insert p F _ ih =>
    obtain ⟨L, R, hLR, hSub⟩ := ih fun q hq ↦ hF q (Finset.mem_insert_of_mem hq)
    refine ⟨min p.1 L, max p.2 R,
      lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le hLR (le_max_right _ _)), fun x hx ↦ ?_⟩
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, mem_union] at hx; rw [mem_Ico]
    rcases hx with hxp | hxF
    · exact ⟨le_trans (min_le_left _ _) (mem_Ico.mp hxp).1,
        lt_of_lt_of_le (mem_Ico.mp hxp).2 (le_max_left _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mem_Ico.mp (hSub hxF)).1,
        lt_of_lt_of_le (mem_Ico.mp (hSub hxF)).2 (le_max_right _ _)⟩

/-- Explicit characterization of `realFiniteUnionHalfOpenPatchwork` (`\mathcal{P}_2`) as `Set.univ`
together with all `Finset` unions of nonempty bounded half-open intervals `[a, b)`. -/
theorem mem_realFiniteUnionHalfOpenPatchwork_iff_univ_or_finset {S : Set ℝ} :
    S ∈ realFiniteUnionHalfOpenPatchwork ↔
      S = Set.univ ∨ ∃ F : Finset (ℝ × ℝ), (∀ p ∈ F, p.1 < p.2) ∧ S = ⋃ p ∈ F, Set.Ico p.1 p.2 := by
  classical
  rw [mem_realFiniteUnionHalfOpenPatchwork_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨𝓕, hFin, hSub, rfl⟩; by_cases hU : Set.univ ∈ 𝓕
    · exact Or.inl (eq_univ_of_forall fun x ↦ mem_sUnion.mpr ⟨Set.univ, hU, trivial⟩)
    · right
      have hEach : ∀ T ∈ hFin.toFinset, isFinUnionBoundedIco T := fun T hT ↦ by
        have hTF := hFin.mem_toFinset.mp hT
        rcases mem_realHalfOpenPatchwork_iff.mp (hSub hTF) with rfl | rfl | ⟨a, b, -, rfl⟩
        exacts [isFinUnionBoundedIco_empty, (hU hTF).elim, isFinUnionBoundedIco_Ico a b]
      rw [show ⋃₀ 𝓕 = ⋃ T ∈ hFin.toFinset, T by ext x; simp]
      exact isFinUnionBoundedIco_biUnion hFin.toFinset hEach
  · rintro (rfl | ⟨F, hF, rfl⟩)
    · exact ⟨{Set.univ}, finite_singleton _,
        singleton_subset_iff.mpr (by simp), (Set.sUnion_singleton _).symm⟩
    · refine ⟨(fun p : ℝ × ℝ ↦ Set.Ico p.1 p.2) '' (F : Set (ℝ × ℝ)),
        F.finite_toSet.image _, ?_, by ext x; simp⟩
      rintro _ ⟨p, hp, rfl⟩
      exact mem_realHalfOpenPatchwork_iff.mpr (Or.inr (Or.inr ⟨p.1, p.2, hF p hp, rfl⟩))

/-- `realHalfOpenPatchwork` (`\mathcal{P}_1`) is contained in `realFiniteUnionHalfOpenPatchwork`
(`\mathcal{P}_2`). -/
theorem realHalfOpenPatchwork_subset_realFiniteUnionHalfOpenPatchwork :
    realHalfOpenPatchwork ⊆ realFiniteUnionHalfOpenPatchwork :=
  fun S hS ↦ ⟨{S}, finite_singleton S, singleton_subset_iff.mpr hS, (Set.sUnion_singleton S).symm⟩

/-- `realFiniteUnionHalfOpenPatchwork` (`\mathcal{P}_2`) is closed under pairwise unions. -/
theorem union_mem_realFiniteUnionHalfOpenPatchwork {A B : Set ℝ}
    (hA : A ∈ realFiniteUnionHalfOpenPatchwork) (hB : B ∈ realFiniteUnionHalfOpenPatchwork) :
    A ∪ B ∈ realFiniteUnionHalfOpenPatchwork := by
  rw [mem_realFiniteUnionHalfOpenPatchwork_iff_univ_or_finset] at hA hB ⊢
  rcases hA with rfl | hA'
  · exact Or.inl (univ_union B)
  · rcases hB with rfl | hB'
    exacts [Or.inl (union_univ A), Or.inr (isFinUnionBoundedIco_union hA' hB')]

/-- `realFiniteUnionHalfOpenPatchwork` (`\mathcal{P}_2`) is a patchwork on `ℝ`. -/
theorem isPatchwork_realFiniteUnionHalfOpenPatchwork :
    IsPatchwork realFiniteUnionHalfOpenPatchwork := by
  rw [isPatchwork_iff]
  refine ⟨realHalfOpenPatchwork_subset_realFiniteUnionHalfOpenPatchwork (by simp),
    realHalfOpenPatchwork_subset_realFiniteUnionHalfOpenPatchwork (by simp),
    fun A hA B hB hov ↦ ?_⟩
  rcases mem_realFiniteUnionHalfOpenPatchwork_iff_univ_or_finset.mp hA with rfl | hA'
  · exact (not_overlaps_univ_left B hov).elim
  · rcases mem_realFiniteUnionHalfOpenPatchwork_iff_univ_or_finset.mp hB with rfl | hB'
    · exact (not_overlaps_univ_right A hov).elim
    · exact ⟨mem_realFiniteUnionHalfOpenPatchwork_iff_univ_or_finset.mpr
          (Or.inr (isFinUnionBoundedIco_inter hA' hB')),
        mem_realFiniteUnionHalfOpenPatchwork_iff_univ_or_finset.mpr
          (Or.inr (isFinUnionBoundedIco_union hA' hB')),
        mem_realFiniteUnionHalfOpenPatchwork_iff_univ_or_finset.mpr
          (Or.inr (isFinUnionBoundedIco_sdiff hA' hB'))⟩

/-- The only autonomous set in `realFiniteUnionHalfOpenPatchwork` (`\mathcal{P}_2`) is
`Set.univ`. -/
theorem isPatchworkAutonomous_realFiniteUnionHalfOpenPatchwork_iff {A : Set ℝ} :
    IsPatchworkAutonomous realFiniteUnionHalfOpenPatchwork A ↔ A = Set.univ := by
  refine ⟨fun hA ↦ ?_, fun hEq ↦ hEq ▸
    isPatchwork_realFiniteUnionHalfOpenPatchwork.isPatchworkAutonomous_univ_iff.mpr ⟨0, trivial⟩⟩
  rcases mem_realFiniteUnionHalfOpenPatchwork_iff_univ_or_finset.mp hA.mem with rfl | hFinU
  · rfl
  · exfalso
    obtain ⟨L, R, _, hSubLR⟩ := isFinUnionBoundedIco_subset_Ico hFinU
    obtain ⟨F, hF, hAEq⟩ := hFinU; obtain ⟨x₀, hx₀A⟩ := hA.nonempty
    obtain ⟨p, hpF, hx₀p⟩ := mem_iUnion₂.mp (hAEq ▸ hx₀A)
    have hpLt := hF p hpF; rw [mem_Ico] at hx₀p
    have hmA : (x₀ + p.2) / 2 ∈ A :=
      hAEq ▸ mem_iUnion₂.mpr ⟨p, hpF, by rw [mem_Ico]; constructor <;> linarith⟩
    have hmR : (x₀ + p.2) / 2 < R := (mem_Ico.mp (hSubLR hmA)).2
    let B := Set.Ico ((x₀ + p.2) / 2) (R + 1)
    have hBMem : B ∈ realFiniteUnionHalfOpenPatchwork :=
      realHalfOpenPatchwork_subset_realFiniteUnionHalfOpenPatchwork
        (mem_realHalfOpenPatchwork_iff.mpr
          (Or.inr (Or.inr ⟨(x₀ + p.2) / 2, R + 1, by linarith, rfl⟩)))
    refine hA.not_overlaps hBMem (overlaps_iff.mpr ⟨⟨(x₀ + p.2) / 2, hmA, ?_⟩, ?_, ?_⟩)
    · rw [mem_Ico]; constructor <;> linarith
    · intro hsub; have hx₀B := mem_Ico.mp (hsub hx₀A); linarith
    · intro hsub
      have hRLR := mem_Ico.mp (hSubLR (hsub (a := R) ⟨by linarith, by linarith⟩)); linarith

/-- Every two disjoint members of `realFiniteUnionHalfOpenPatchwork` (`\mathcal{P}_2`) are adjacent
in `realFiniteUnionHalfOpenPatchwork`. -/
theorem isPatchworkAdjacent_realFiniteUnionHalfOpenPatchwork_of_disjoint {A B : Set ℝ}
    (hA : A ∈ realFiniteUnionHalfOpenPatchwork) (hB : B ∈ realFiniteUnionHalfOpenPatchwork)
    (hDisj : Disjoint A B) :
    IsPatchworkAdjacent realFiniteUnionHalfOpenPatchwork A B :=
  isPatchworkAdjacent_iff.mpr ⟨hA, hB, hDisj, union_mem_realFiniteUnionHalfOpenPatchwork hA hB⟩

/-- `realFiniteUnionHalfOpenPatchwork` (`\mathcal{P}_2`) contains three nonempty pairwise-adjacent
members (for example `[0, 1)`, `[2, 3)`, and `[4, 5)`). -/
theorem not_noThreePairwiseAdjacent_realFiniteUnionHalfOpenPatchwork :
    ¬ NoThreePairwiseAdjacent realFiniteUnionHalfOpenPatchwork := by
  intro hNo3
  have hMem : ∀ a b : ℝ, a < b → Set.Ico a b ∈ realFiniteUnionHalfOpenPatchwork := fun a b h ↦
    realHalfOpenPatchwork_subset_realFiniteUnionHalfOpenPatchwork
      (mem_realHalfOpenPatchwork_iff.mpr (Or.inr (Or.inr ⟨a, b, h, rfl⟩)))
  have h1 := hMem 0 1 (by norm_num); have h2 := hMem 2 3 (by norm_num)
  have h3 := hMem 4 5 (by norm_num)
  have hd12 : Disjoint (Set.Ico (0 : ℝ) 1) (Set.Ico 2 3) :=
    Set.disjoint_left.mpr fun x hx hy ↦ by rw [mem_Ico] at hx hy; linarith
  have hd23 : Disjoint (Set.Ico (2 : ℝ) 3) (Set.Ico 4 5) :=
    Set.disjoint_left.mpr fun x hx hy ↦ by rw [mem_Ico] at hx hy; linarith
  have hd13 : Disjoint (Set.Ico (0 : ℝ) 1) (Set.Ico 4 5) :=
    Set.disjoint_left.mpr fun x hx hy ↦ by rw [mem_Ico] at hx hy; linarith
  exact (noThreePairwiseAdjacent_iff.mp hNo3) h1 h2 h3
    ⟨0, by norm_num⟩ ⟨2, by norm_num⟩ ⟨4, by norm_num⟩
    (isPatchworkAdjacent_realFiniteUnionHalfOpenPatchwork_of_disjoint h1 h2 hd12)
    (isPatchworkAdjacent_realFiniteUnionHalfOpenPatchwork_of_disjoint h2 h3 hd23)
    (isPatchworkAdjacent_realFiniteUnionHalfOpenPatchwork_of_disjoint h1 h3 hd13)

/-- `realFiniteUnionHalfOpenPatchwork` (`\mathcal{P}_2`) admits no linear order on `ℝ` making all
of its members order-convex. -/
theorem not_admitsConvexLinearOrder_realFiniteUnionHalfOpenPatchwork :
    ¬ AdmitsConvexLinearOrder realFiniteUnionHalfOpenPatchwork :=
  fun hAdm ↦ not_noThreePairwiseAdjacent_realFiniteUnionHalfOpenPatchwork
    (noThreePairwiseAdjacent_of_admitsConvexLinearOrder hAdm)

end RealLinePatchworks

end Papers.arxiv_2011_07399
