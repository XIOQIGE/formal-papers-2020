module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro Mattarei, "Constituents of graded
   Lie algebras of maximal class and chain lengths of thin Lie algebras", arXiv:2011.04110 (v1),
   https://arxiv.org/abs/2011.04110v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Graded
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Graded Lie Algebras of Maximal Class and Thin Lie Algebras

Foundational definitions and structural lemmas for infinite-dimensional positively graded Lie
algebras of maximal class and thin Lie algebras, formalized from `arXiv:2011.04110v1`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_04110.IsGradedLieAlgebraOfMaximalClass` and
  `Papers.arxiv_2011_04110.isGradedLieAlgebraOfMaximalClass_def`: graded Lie algebras of maximal
  class.
* `Papers.arxiv_2011_04110.IsDiamond` and `Papers.arxiv_2011_04110.isDiamond_def`:
  two-dimensional homogeneous components (diamonds).
* `Papers.arxiv_2011_04110.IsThinLieAlgebra` and
  `Papers.arxiv_2011_04110.isThinLieAlgebra_def`: thin Lie algebras generated in degree 1 with
  the covering property.
* `Papers.arxiv_2011_04110.secondDiamondDegree` and
  `Papers.arxiv_2011_04110.secondDiamondDegree_def`: earliest degree past 1 containing a diamond.
* `Papers.arxiv_2011_04110.IsMetabelian`, `Papers.arxiv_2011_04110.isMetabelian_def`,
  `Papers.arxiv_2011_04110.IsQuotientLCSMetabelian`,
  `Papers.arxiv_2011_04110.isQuotientLCSMetabelian_def`,
  `Papers.arxiv_2011_04110.isMetabelian_iff_abelian_derivedSeries_one`, and
  `Papers.arxiv_2011_04110.isQuotientLCSMetabelian_iff_quotient`: metabelian Lie algebras and
  metabelian quotients by lower central series ideals.
* `Papers.arxiv_2011_04110.bracket_span_eq_succ_of_lieSpan_eq_top`,
  `Papers.arxiv_2011_04110.lieSpan_eq_top_of_bracket_span`,
  `Papers.arxiv_2011_04110.lowerCentralSeries_le_iSup_graded`,
  `Papers.arxiv_2011_04110.lowerCentralSeries_eq_iSup_graded`, and
  `Papers.arxiv_2011_04110.graded_disjoint_lowerCentralSeries`: lower central series and
  degree-1 generation in positively graded Lie algebras.
* `Papers.arxiv_2011_04110.finiteDimensional_graded_of_bracket_span`,
  `Papers.arxiv_2011_04110.finrank_graded_pos_of_bracket_span`,
  `Papers.arxiv_2011_04110.exists_ne_zero_mem_graded_of_bracket_span`,
  `Papers.arxiv_2011_04110.finrank_graded_eq_one_of_maximalClass`,
  `Papers.arxiv_2011_04110.finrank_graded_le_two_of_covering`,
  `Papers.arxiv_2011_04110.finrank_graded_two_eq_one`,
  `Papers.arxiv_2011_04110.isThinLieAlgebra_iff_exists_diamond`, and
  `Papers.arxiv_2011_04110.secondDiamondDegree_spec`: dimension properties of maximal-class and
  thin Lie algebras.
* `Papers.arxiv_2011_04110.exists_graded_basis_elem`,
  `Papers.arxiv_2011_04110.exists_twoStepCentralizer_basis`, and
  `Papers.arxiv_2011_04110.exists_centralizer_compl_in_deg_one`: homogeneous basis elements and
  two-step centralizer generators in degree 1.

## Source correspondence

* Section 1 (, `Chain_lengths.tex`):
  `IsGradedLieAlgebraOfMaximalClass`, `IsDiamond`, `IsThinLieAlgebra`, `secondDiamondDegree`,
  `finrank_graded_eq_one_of_maximalClass`, `finrank_graded_le_two_of_covering`,
  `isThinLieAlgebra_iff_exists_diamond`, `secondDiamondDegree_spec`.
* Section 3 (, `Chain_lengths.tex`):
  `IsMetabelian`, `isMetabelian_iff_abelian_derivedSeries_one`,
  `exists_centralizer_compl_in_deg_one`.
* Section 4 (, `Chain_lengths.tex`):
  `IsQuotientLCSMetabelian`, `isQuotientLCSMetabelian_iff_quotient`,
  `finrank_graded_two_eq_one`, `exists_twoStepCentralizer_basis`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_04110

/-! ### Core definitions -/

/-- An infinite-dimensional positively graded Lie algebra $L = \bigoplus_{i=1}^\infty L_i$
is of maximal class if $\dim L_1 = 2$, $\dim L_i \le 1$ for $i > 1$, and $[L_i, L_1] = L_{i+1}$
for all $i \ge 1$. -/
@[expose]
def IsGradedLieAlgebraOfMaximalClass (F : Type*) {L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] (ℒ : ℕ → Submodule F L) : Prop :=
  ℒ 0 = ⊥ ∧ ¬ FiniteDimensional F L ∧ Module.finrank F (ℒ 1) = 2 ∧
    (∀ i : ℕ, 1 < i → Module.finrank F (ℒ i) ≤ 1) ∧
    (∀ i : ℕ, 1 ≤ i → Submodule.span F { ⁅u, w⁆ | (u ∈ ℒ i) (w ∈ ℒ 1) } = ℒ (i + 1))

/-- Unfolding lemma for `IsGradedLieAlgebraOfMaximalClass`. -/
theorem isGradedLieAlgebraOfMaximalClass_def (F : Type*) {L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] (ℒ : ℕ → Submodule F L) :
    IsGradedLieAlgebraOfMaximalClass F ℒ ↔
      ℒ 0 = ⊥ ∧ ¬ FiniteDimensional F L ∧ Module.finrank F (ℒ 1) = 2 ∧
        (∀ i : ℕ, 1 < i → Module.finrank F (ℒ i) ≤ 1) ∧
        (∀ i : ℕ, 1 ≤ i → Submodule.span F { ⁅u, w⁆ | (u ∈ ℒ i) (w ∈ ℒ 1) } = ℒ (i + 1)) :=
  Iff.rfl

/-- A homogeneous component $L_i$ of a graded Lie algebra is a diamond if $\dim L_i = 2$. -/
@[expose]
def IsDiamond {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
    (ℒ : ℕ → Submodule F L) (i : ℕ) : Prop :=
  Module.finrank F (ℒ i) = 2

/-- Unfolding lemma for `IsDiamond`. -/
theorem isDiamond_def {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
    (ℒ : ℕ → Submodule F L) (i : ℕ) :
    IsDiamond ℒ i ↔ Module.finrank F (ℒ i) = 2 :=
  Iff.rfl

/-- An infinite-dimensional positively graded Lie algebra $L = \bigoplus_{i=1}^\infty L_i$
generated by $L_1$ is thin if $\dim L_1 = 2$, it satisfies the covering property
$[z, L_1] = L_{i+1}$ for every $i \ge 1$ and nonzero $z \in L_i$, and it is not of maximal
class. -/
@[expose]
def IsThinLieAlgebra (F : Type*) {L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) : Prop :=
  ℒ 0 = ⊥ ∧ ¬ FiniteDimensional F L ∧ LieSubalgebra.lieSpan F L (ℒ 1 : Set L) = ⊤ ∧
    Module.finrank F (ℒ 1) = 2 ∧
    (∀ i : ℕ, 1 ≤ i → ∀ z ∈ ℒ i, z ≠ 0 →
      Submodule.map (LieAlgebra.ad F L z) (ℒ 1) = ℒ (i + 1)) ∧
    ¬ IsGradedLieAlgebraOfMaximalClass F ℒ

/-- Unfolding lemma for `IsThinLieAlgebra`. -/
theorem isThinLieAlgebra_def (F : Type*) {L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) :
    IsThinLieAlgebra F ℒ ↔
      ℒ 0 = ⊥ ∧ ¬ FiniteDimensional F L ∧ LieSubalgebra.lieSpan F L (ℒ 1 : Set L) = ⊤ ∧
        Module.finrank F (ℒ 1) = 2 ∧
        (∀ i : ℕ, 1 ≤ i → ∀ z ∈ ℒ i, z ≠ 0 →
          Submodule.map (LieAlgebra.ad F L z) (ℒ 1) = ℒ (i + 1)) ∧
        ¬ IsGradedLieAlgebraOfMaximalClass F ℒ :=
  Iff.rfl

/-- The degree $k > 1$ of the second diamond (the earliest diamond past $L_1$) of a graded Lie
algebra. -/
@[expose]
noncomputable def secondDiamondDegree (F : Type*) {L : Type*} [Field F] [AddCommGroup L]
    [Module F L] (ℒ : ℕ → Submodule F L) : ℕ :=
  sInf { k : ℕ | 1 < k ∧ IsDiamond ℒ k }

/-- Unfolding lemma for `secondDiamondDegree`. -/
theorem secondDiamondDegree_def (F : Type*) {L : Type*} [Field F] [AddCommGroup L]
    [Module F L] (ℒ : ℕ → Submodule F L) :
    secondDiamondDegree F ℒ = sInf { k : ℕ | 1 < k ∧ IsDiamond ℒ k } :=
  rfl

/-- A Lie algebra $L$ is metabelian if its second derived ideal $(L^2)^2 = [[L,L],[L,L]]$
vanishes. -/
@[expose]
def IsMetabelian (F : Type*) (L : Type*) [Field F] [LieRing L] [LieAlgebra F L] : Prop :=
  LieAlgebra.derivedSeries F L 2 = ⊥

/-- Unfolding lemma for `IsMetabelian`. -/
theorem isMetabelian_def (F : Type*) (L : Type*) [Field F] [LieRing L] [LieAlgebra F L] :
    IsMetabelian F L ↔ LieAlgebra.derivedSeries F L 2 = ⊥ :=
  Iff.rfl

/-- The quotient $L / L^k$ by the $k$-th lower central series ideal $L^k$ (where $L^1 = L$ and
$L^{i+1} = [L^i, L]$) is metabelian, i.e., $(L^2)^2 \subseteq L^k$. -/
@[expose]
def IsQuotientLCSMetabelian (F : Type*) (L : Type*) [Field F] [LieRing L] [LieAlgebra F L]
    (k : ℕ) : Prop :=
  LieAlgebra.derivedSeries F L 2 ≤ LieModule.lowerCentralSeries F L L (k - 1)

/-- Unfolding lemma for `IsQuotientLCSMetabelian`. -/
theorem isQuotientLCSMetabelian_def (F : Type*) (L : Type*) [Field F] [LieRing L] [LieAlgebra F L]
    (k : ℕ) :
    IsQuotientLCSMetabelian F L k ↔
      LieAlgebra.derivedSeries F L 2 ≤ LieModule.lowerCentralSeries F L L (k - 1) :=
  Iff.rfl

/-- A Lie algebra is metabelian if and only if its derived ideal $L^2 = [L, L]$ is abelian. -/
theorem isMetabelian_iff_abelian_derivedSeries_one {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] :
    IsMetabelian F L ↔ IsLieAbelian (LieAlgebra.derivedSeries F L 1) :=
  (LieAlgebra.abelian_iff_derived_succ_eq_bot (⊤ : LieIdeal F L) 1).symm

/-- For $k \ge 1$, the condition `IsQuotientLCSMetabelian F L k` holds if and only if the quotient
$L / L^k$ is metabelian. -/
theorem isQuotientLCSMetabelian_iff_quotient {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {k : ℕ} (hk : 1 ≤ k) :
    IsQuotientLCSMetabelian F L k ↔
      IsMetabelian F (L ⧸ LieModule.lowerCentralSeries F L L (k - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let I : LieIdeal F L := LieModule.lowerCentralSeries F L L (m + 1 - 1)
  rw [isQuotientLCSMetabelian_def, isMetabelian_def,
    ← LieIdeal.derivedSeries_map_eq 2 I.surjective_mkQ, LieIdeal.map_eq_bot_iff, I.mkQ_ker]

/-! ### Degree-1 generation and the lower central series -/

section DegreeOneGeneration

private noncomputable def degOneSubmodule {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) : ℕ → Submodule F L
  | 0 => ⊥
  | 1 => ℒ 1
  | n + 2 => Submodule.span F { ⁅u, w⁆ | (u ∈ degOneSubmodule ℒ (n + 1)) (w ∈ ℒ 1) }

private theorem degOneSubmodule_zero {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) : degOneSubmodule ℒ 0 = ⊥ :=
  rfl

private theorem degOneSubmodule_one {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) : degOneSubmodule ℒ 1 = ℒ 1 :=
  rfl

private theorem degOneSubmodule_succ_succ {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) (n : ℕ) :
    degOneSubmodule ℒ (n + 2) =
      Submodule.span F { ⁅u, w⁆ | (u ∈ degOneSubmodule ℒ (n + 1)) (w ∈ ℒ 1) } :=
  rfl

private theorem degOneSubmodule_le {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ] :
    ∀ n : ℕ, degOneSubmodule ℒ n ≤ ℒ n
  | 0 => bot_le
  | 1 => le_rfl
  | n + 2 => by
      rw [degOneSubmodule_succ_succ]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨u, hu, w, hw, rfl⟩
      have huL : u ∈ ℒ (n + 1) := degOneSubmodule_le ℒ (n + 1) hu
      exact SetLike.GradedBracket.bracket_mem huL hw

private theorem bracket_degOneSubmodule_one_mem {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] (ℒ : ℕ → Submodule F L) :
    ∀ n : ℕ, ∀ u ∈ degOneSubmodule ℒ n, ∀ w ∈ degOneSubmodule ℒ 1,
      ⁅u, w⁆ ∈ degOneSubmodule ℒ (n + 1)
  | 0, u, hu, w, _ => by
      rw [degOneSubmodule_zero, Submodule.mem_bot] at hu
      rw [hu, zero_lie]
      exact Submodule.zero_mem _
  | k + 1, u, hu, w, hw => by
      rw [degOneSubmodule_one] at hw
      rw [degOneSubmodule_succ_succ]
      exact Submodule.subset_span ⟨u, hu, w, hw, rfl⟩

private theorem bracket_degOneSubmodule_mem {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) :
    ∀ m n : ℕ, ∀ u ∈ degOneSubmodule ℒ n, ∀ w ∈ degOneSubmodule ℒ m,
      ⁅u, w⁆ ∈ degOneSubmodule ℒ (n + m)
  | 0, n, u, _, w, hw => by
      rw [degOneSubmodule_zero, Submodule.mem_bot] at hw
      rw [hw, lie_zero]
      exact Submodule.zero_mem _
  | m + 1, n, u, hu, w, hw => by
      cases m with
      | zero => exact bracket_degOneSubmodule_one_mem ℒ n u hu w hw
      | succ k =>
          rw [degOneSubmodule_succ_succ] at hw
          refine Submodule.span_induction (p := fun y _ ↦ ⁅u, y⁆ ∈ degOneSubmodule ℒ (n + (k + 2)))
            ?_ ?_ ?_ ?_ hw
          · rintro _ ⟨a, ha, b, hb, rfl⟩
            have h1 : ⁅u, a⁆ ∈ degOneSubmodule ℒ (n + (k + 1)) :=
              bracket_degOneSubmodule_mem ℒ (k + 1) n u hu a ha
            have h2 : ⁅⁅u, a⁆, b⁆ ∈ degOneSubmodule ℒ (n + (k + 2)) := by
              simpa [Nat.add_assoc] using
                bracket_degOneSubmodule_one_mem ℒ (n + (k + 1)) ⁅u, a⁆ h1 b hb
            have h3 : ⁅u, b⁆ ∈ degOneSubmodule ℒ (n + 1) :=
              bracket_degOneSubmodule_one_mem ℒ n u hu b hb
            have h4 : ⁅⁅u, b⁆, a⁆ ∈ degOneSubmodule ℒ (n + (k + 2)) := by
              have h4' := bracket_degOneSubmodule_mem ℒ (k + 1) (n + 1) ⁅u, b⁆ h3 a ha
              rwa [show n + 1 + (k + 1) = n + (k + 2) by omega] at h4'
            rw [leibniz_lie, ← lie_skew a ⁅u, b⁆]
            exact Submodule.add_mem _ h2 (Submodule.neg_mem _ h4)
          · rw [lie_zero]
            exact Submodule.zero_mem _
          · intro y z _ _ hy hz
            rw [lie_add]
            exact Submodule.add_mem _ hy hz
          · intro c y _ hy
            rw [lie_smul]
            exact Submodule.smul_mem _ c hy

private theorem decompose_mem_degOneSubmodule_of_mem_iSup {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ] {x : L}
    (hx : x ∈ ⨆ m : ℕ, degOneSubmodule ℒ m) (n : ℕ) :
    (DirectSum.decompose ℒ x n : L) ∈ degOneSubmodule ℒ n := by
  refine Submodule.iSup_induction (motive := fun z ↦
      (DirectSum.decompose ℒ z n : L) ∈ degOneSubmodule ℒ n)
    (degOneSubmodule ℒ) hx (fun m y hy ↦ ?_) ?_ ?_
  · have hyL : y ∈ ℒ m := degOneSubmodule_le ℒ m hy
    by_cases hmn : m = n
    · subst hmn
      rwa [DirectSum.decompose_of_mem_same ℒ hyL]
    · rw [DirectSum.decompose_of_mem_ne ℒ hyL hmn]
      exact Submodule.zero_mem _
  · simp
  · intro y z hy hz
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
    exact Submodule.add_mem _ hy hz

/-- In a graded Lie algebra generated by $L_1$, every higher homogeneous component is given
inductively by $[L_i, L_1] = L_{i+1}$ for $i \ge 1$. -/
theorem bracket_span_eq_succ_of_lieSpan_eq_top {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hgen : LieSubalgebra.lieSpan F L (ℒ 1 : Set L) = ⊤) :
    ∀ i : ℕ, 1 ≤ i → Submodule.span F { ⁅u, w⁆ | (u ∈ ℒ i) (w ∈ ℒ 1) } = ℒ (i + 1) := by
  let Ksub : Submodule F L := ⨆ n : ℕ, degOneSubmodule ℒ n
  let K : LieSubalgebra F L :=
    { Ksub with
      lie_mem' := by
        intro x y hx hy
        refine Submodule.iSup_induction (motive := fun z ↦ ⁅z, y⁆ ∈ Ksub)
          (degOneSubmodule ℒ) hx (fun n u hu ↦ ?_) ?_ ?_
        · refine Submodule.iSup_induction (motive := fun w ↦ ⁅u, w⁆ ∈ Ksub)
            (degOneSubmodule ℒ) hy (fun m w hw ↦ ?_) ?_ ?_
          · exact Submodule.mem_iSup_of_mem (n + m)
              (bracket_degOneSubmodule_mem ℒ m n u hu w hw)
          · rw [lie_zero]
            exact Submodule.zero_mem _
          · intro a b ha hb
            rw [lie_add]
            exact Submodule.add_mem _ ha hb
        · rw [zero_lie]
          exact Submodule.zero_mem _
        · intro a b ha hb
          rw [add_lie]
          exact Submodule.add_mem _ ha hb }
  have h1K : (ℒ 1 : Set L) ⊆ K := by
    intro w hw
    exact Submodule.mem_iSup_of_mem 1 (by rwa [degOneSubmodule_one])
  have hKtop : K = ⊤ := top_unique (hgen ▸ LieSubalgebra.lieSpan_le.mpr h1K)
  have hsup_top : Ksub = ⊤ := by
    rw [← LieSubalgebra.toSubmodule_inj, LieSubalgebra.top_toSubmodule] at hKtop
    exact hKtop
  have hdeg_eq : ∀ n : ℕ, degOneSubmodule ℒ n = ℒ n := by
    intro n
    apply le_antisymm (degOneSubmodule_le ℒ n)
    intro x hx
    have hmem : x ∈ Ksub := hsup_top ▸ Submodule.mem_top
    have hdec := decompose_mem_degOneSubmodule_of_mem_iSup hmem n
    rwa [DirectSum.decompose_of_mem_same ℒ hx] at hdec
  intro i hi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  change Submodule.span F { ⁅u, w⁆ | (u ∈ ℒ (k + 1)) (w ∈ ℒ 1) } = ℒ (k + 2)
  rw [← hdeg_eq (k + 1), ← hdeg_eq (k + 2), degOneSubmodule_succ_succ]

/-- If $L = \bigoplus_{i=1}^\infty L_i$ is positively graded and satisfies $[L_i, L_1] = L_{i+1}$
for all $i \ge 1$, then $L_1$ generates $L$ as a Lie algebra. -/
theorem lieSpan_eq_top_of_bracket_span {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ] (h0 : ℒ 0 = ⊥)
    (hspan : ∀ i : ℕ, 1 ≤ i → Submodule.span F { ⁅u, w⁆ | (u ∈ ℒ i) (w ∈ ℒ 1) } = ℒ (i + 1)) :
    LieSubalgebra.lieSpan F L (ℒ 1 : Set L) = ⊤ := by
  let S := LieSubalgebra.lieSpan F L (ℒ 1 : Set L)
  have hcomp : ∀ i : ℕ, ℒ i ≤ S.toSubmodule := by
    intro i
    induction i with
    | zero =>
        rw [h0]
        exact bot_le
    | succ n ih =>
        cases n with
        | zero => exact fun _ h ↦ LieSubalgebra.subset_lieSpan h
        | succ m =>
            rw [← hspan (m + 1) (Nat.le_add_left 1 m), Submodule.span_le]
            rintro _ ⟨u, hu, w, hw, rfl⟩
            exact S.lie_mem (ih hu) (LieSubalgebra.subset_lieSpan hw)
  rw [eq_top_iff, ← LieSubalgebra.toSubmodule_le_toSubmodule, LieSubalgebra.top_toSubmodule,
    top_le_iff]
  ext x
  refine ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ ?_⟩
  refine DirectSum.Decomposition.inductionOn ℒ (Submodule.zero_mem _) ?_ ?_ x
  · intro i m
    exact hcomp i m.2
  · intro y z hy hz
    exact Submodule.add_mem _ hy hz

/-- In a positively graded Lie algebra (`ℒ 0 = ⊥`), the $k$-th term `lowerCentralSeries F L L k`
is contained in the direct sum of homogeneous components of degree at least $k + 1$. -/
theorem lowerCentralSeries_le_iSup_graded {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ] (h0 : ℒ 0 = ⊥) (k : ℕ) :
    (LieModule.lowerCentralSeries F L L k).toSubmodule ≤ ⨆ i ∈ Set.Ici (k + 1), ℒ i := by
  induction k with
  | zero =>
      rw [LieModule.lowerCentralSeries_zero, LieSubmodule.top_toSubmodule]
      intro x _
      refine DirectSum.Decomposition.inductionOn ℒ (Submodule.zero_mem _) ?_ ?_ x
      · intro i m
        cases i with
        | zero =>
            have hm0 : (m : L) = 0 := by
              have hm' : (m : L) ∈ (⊥ : Submodule F L) := h0 ▸ m.2
              rwa [Submodule.mem_bot] at hm'
            rw [hm0]
            exact Submodule.zero_mem _
        | succ n =>
            exact Submodule.mem_iSup_of_mem (n + 1)
              (Submodule.mem_iSup_of_mem (Nat.le_add_left 1 n) m.2)
      · intro y z hy hz
        exact Submodule.add_mem _ hy hz
  | succ k ih =>
      rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span']
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨u, -, v, hv, rfl⟩
      have hv' : v ∈ ⨆ j : Set.Ici (k + 1), ℒ j.1 := by
        simpa only [iSup_subtype] using ih hv
      refine DirectSum.Decomposition.inductionOn ℒ (by simp) ?_ ?_ u
      · intro i m
        cases i with
        | zero =>
            have hm0 : (m : L) = 0 := by
              have hm' : (m : L) ∈ (⊥ : Submodule F L) := h0 ▸ m.2
              rwa [Submodule.mem_bot] at hm'
            rw [hm0, zero_lie]
            exact Submodule.zero_mem _
        | succ n =>
            refine Submodule.iSup_induction (motive := fun z ↦
                ⁅(m : L), z⁆ ∈ ⨆ i ∈ Set.Ici (k + 1 + 1), ℒ i)
              (fun j : Set.Ici (k + 1) ↦ ℒ j.1) hv' (fun j y hy ↦ ?_) (by simp)
              (fun a b ha hb ↦ by rw [lie_add]; exact add_mem ha hb)
            have hmem : ⁅(m : L), y⁆ ∈ ℒ ((n + 1) + j.1) :=
              SetLike.GradedBracket.bracket_mem m.2 hy
            have hj : k + 1 + 1 ≤ (n + 1) + j.1 := by
              have := j.2
              simp only [Set.mem_Ici] at this
              omega
            exact Submodule.mem_iSup_of_mem ((n + 1) + j.1)
              (Submodule.mem_iSup_of_mem hj hmem)
      · intro a b ha hb
        rw [add_lie]
        exact Submodule.add_mem _ ha hb

/-- In a positively graded Lie algebra generated by $L_1$, the lower central series ideal
$L^{k+1}$ coincides with $\bigoplus_{i \ge k + 1} L_i$. -/
theorem lowerCentralSeries_eq_iSup_graded {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (h0 : ℒ 0 = ⊥) (hgen : LieSubalgebra.lieSpan F L (ℒ 1 : Set L) = ⊤) (k : ℕ) :
    (LieModule.lowerCentralSeries F L L k).toSubmodule = ⨆ i ∈ Set.Ici (k + 1), ℒ i := by
  refine le_antisymm (lowerCentralSeries_le_iSup_graded h0 k) ?_
  have hspan := bracket_span_eq_succ_of_lieSpan_eq_top hgen
  have hsucc : ∀ m : ℕ, ℒ (m + 1) ≤ (LieModule.lowerCentralSeries F L L m).toSubmodule := by
    intro m
    induction m with
    | zero =>
        rw [LieModule.lowerCentralSeries_zero, LieSubmodule.top_toSubmodule]
        exact le_top
    | succ m ih =>
        rw [← hspan (m + 1) (Nat.le_add_left 1 m), Submodule.span_le]
        rintro _ ⟨u, hu, w, hw, rfl⟩
        rw [← lie_skew]
        refine Submodule.neg_mem _ ?_
        rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top w) (ih hu)
  refine iSup₂_le fun i hi ↦ ?_
  have hi1 : 1 ≤ i := by
    simp only [Set.mem_Ici] at hi
    omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi1
  have hm : k ≤ m := by
    simp only [Set.mem_Ici] at hi
    omega
  exact (hsucc m).trans (LieModule.antitone_lowerCentralSeries F L L hm)

/-- Any element of degree $j$ lying in $L^k$ with $j < k$ is zero. -/
theorem graded_disjoint_lowerCentralSeries {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ] (h0 : ℒ 0 = ⊥)
    {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) {x : L} (hxL : x ∈ ℒ j)
    (hxLCS : x ∈ LieModule.lowerCentralSeries F L L (k - 1)) : x = 0 := by
  have hk1 : (k - 1) + 1 = k := Nat.sub_add_cancel (lt_of_le_of_lt hj hjk).le
  have hxsup : x ∈ ⨆ i : Set.Ici k, ℒ i.1 := by
    have h := lowerCentralSeries_le_iSup_graded h0 (k - 1) hxLCS
    rw [hk1] at h
    simpa only [iSup_subtype] using h
  have hzero : (DirectSum.decompose ℒ x j : L) = 0 := by
    refine Submodule.iSup_induction (motive := fun y ↦ (DirectSum.decompose ℒ y j : L) = 0)
      (fun i : Set.Ici k ↦ ℒ i.1) hxsup ?_ (by simp) ?_
    · intro i y hy
      have hij : i.1 ≠ j := by
        have hi := i.2
        simp only [Set.mem_Ici] at hi
        omega
      exact DirectSum.decompose_of_mem_ne ℒ hy hij
    · intro a b ha hb
      rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, ha, hb, add_zero]
  rwa [DirectSum.decompose_of_mem_same ℒ hxL] at hzero

/-! ### Dimension bounds, diamonds, and bases -/

private theorem span_bracket_finiteDimensional {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (A B : Submodule F L) [FiniteDimensional F A] [FiniteDimensional F B] :
    FiniteDimensional F (Submodule.span F { ⁅u, w⁆ | (u ∈ A) (w ∈ B) }) := by
  classical
  let bA := Module.finBasis F A
  let bB := Module.finBasis F B
  let s : Finset L := Finset.image
    (fun p : Fin (Module.finrank F A) × Fin (Module.finrank F B) ↦
      ⁅(bA p.1 : L), (bB p.2 : L)⁆)
    Finset.univ
  have hle : Submodule.span F { ⁅u, w⁆ | (u ∈ A) (w ∈ B) } ≤ Submodule.span F (s : Set L) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, hu, w, hw, rfl⟩
    have hu_eq : u = ∑ i, bA.repr ⟨u, hu⟩ i • (bA i : L) := by
      have hsum := congrArg Subtype.val (bA.sum_repr ⟨u, hu⟩)
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using hsum.symm
    have hw_eq : w = ∑ j, bB.repr ⟨w, hw⟩ j • (bB j : L) := by
      have hsum := congrArg Subtype.val (bB.sum_repr ⟨w, hw⟩)
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using hsum.symm
    rw [hu_eq, hw_eq, sum_lie_sum]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
    rw [smul_lie, lie_smul]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))
  exact Submodule.finiteDimensional_of_le hle

/-- If $L_0 = 0$, $L_1$ is finite-dimensional, and $[L_i, L_1] = L_{i+1}$ for all $i \ge 1$,
then every homogeneous component $L_i$ is finite-dimensional. -/
theorem finiteDimensional_graded_of_bracket_span {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (h0 : ℒ 0 = ⊥) (hfin1 : FiniteDimensional F (ℒ 1))
    (hspan : ∀ i : ℕ, 1 ≤ i → Submodule.span F { ⁅u, w⁆ | (u ∈ ℒ i) (w ∈ ℒ 1) } = ℒ (i + 1)) :
    ∀ i : ℕ, FiniteDimensional F (ℒ i)
  | 0 => by
      rw [h0]
      infer_instance
  | 1 => hfin1
  | n + 2 => by
      have hn1 : FiniteDimensional F (ℒ (n + 1)) :=
        finiteDimensional_graded_of_bracket_span h0 hfin1 hspan (n + 1)
      rw [← hspan (n + 1) (Nat.le_add_left 1 n)]
      exact span_bracket_finiteDimensional (ℒ (n + 1)) (ℒ 1)

/-- If an infinite-dimensional positively graded Lie algebra has finite-dimensional degree-1
component and satisfies $[L_i, L_1] = L_{i+1}$ for all $i \ge 1$, then every homogeneous
component $L_i$ for $i \ge 1$ has strictly positive dimension. -/
theorem finrank_graded_pos_of_bracket_span {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (h0 : ℒ 0 = ⊥) (hinf : ¬ FiniteDimensional F L) (hfin1 : FiniteDimensional F (ℒ 1))
    (hspan : ∀ i : ℕ, 1 ≤ i → Submodule.span F { ⁅u, w⁆ | (u ∈ ℒ i) (w ∈ ℒ 1) } = ℒ (i + 1)) :
    ∀ i : ℕ, 1 ≤ i → 0 < Module.finrank F (ℒ i) := by
  have hfin := finiteDimensional_graded_of_bracket_span h0 hfin1 hspan
  intro i hi
  by_contra hnpos
  have hzero : Module.finrank F (ℒ i) = 0 := Nat.eq_zero_of_not_pos hnpos
  have hsub : Subsingleton (ℒ i) := Module.finrank_zero_iff.mp hzero
  have hbot : ℒ i = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx ↦
    congrArg Subtype.val (Subsingleton.elim ⟨x, hx⟩ (0 : ℒ i))
  have htail : ∀ d : ℕ, ℒ (i + d) = ⊥ := by
    intro d
    induction d with
    | zero => simpa using hbot
    | succ d ih =>
        rw [← Nat.add_assoc, ← hspan (i + d) (by omega), ih]
        refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
        have hle : Submodule.span F { ⁅u, w⁆ | (u ∈ (⊥ : Submodule F L)) (w ∈ ℒ 1) } ≤ ⊥ := by
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨u, hu, w, _, rfl⟩
          rw [Submodule.mem_bot] at hu
          rw [hu, zero_lie]
          exact Submodule.zero_mem _
        exact hle hx
  have htop : (⊤ : Submodule F L) = ⨆ m : Fin i, ℒ m.1 := by
    refine le_antisymm ?_ le_top
    intro x _
    refine DirectSum.Decomposition.inductionOn ℒ (Submodule.zero_mem _) ?_ ?_ x
    · intro m v
      by_cases hm : m < i
      · exact Submodule.mem_iSup_of_mem ⟨m, hm⟩ v.2
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hm)
        have hv0 : (v : L) = 0 := by
          have hv' : (v : L) ∈ (⊥ : Submodule F L) := htail d ▸ v.2
          rwa [Submodule.mem_bot] at hv'
        rw [hv0]
        exact Submodule.zero_mem _
    · intro y z hy hz
      exact Submodule.add_mem _ hy hz
  have hfin_i : ∀ m : Fin i, FiniteDimensional F (ℒ m.1) := fun m ↦ hfin m.1
  have hfin_sup : FiniteDimensional F (⨆ m : Fin i, ℒ m.1 : Submodule F L) :=
    Submodule.finiteDimensional_iSup _
  rw [← htop] at hfin_sup
  exact hinf (LinearEquiv.finiteDimensional (Submodule.topEquiv : (⊤ : Submodule F L) ≃ₗ[F] L))

/-- Every component $L_i$ ($i \ge 1$) of an infinite-dimensional positively graded Lie algebra
satisfying $\dim L_1 < \infty$ and $[L_i, L_1] = L_{i+1}$ contains a nonzero element. -/
theorem exists_ne_zero_mem_graded_of_bracket_span {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (h0 : ℒ 0 = ⊥) (hinf : ¬ FiniteDimensional F L) (hfin1 : FiniteDimensional F (ℒ 1))
    (hspan : ∀ i : ℕ, 1 ≤ i → Submodule.span F { ⁅u, w⁆ | (u ∈ ℒ i) (w ∈ ℒ 1) } = ℒ (i + 1))
    {i : ℕ} (hi : 1 ≤ i) :
    ∃ z ∈ ℒ i, z ≠ 0 := by
  have hpos := finrank_graded_pos_of_bracket_span h0 hinf hfin1 hspan i hi
  have hne : ℒ i ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hpos
    omega
  exact Submodule.exists_mem_ne_zero_of_ne_bot hne

/-- In a graded Lie algebra of maximal class, $\dim L_i = 1$ for every $i > 1$. -/
theorem finrank_graded_eq_one_of_maximalClass {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (h : IsGradedLieAlgebraOfMaximalClass F ℒ) :
    ∀ i : ℕ, 1 < i → Module.finrank F (ℒ i) = 1 := by
  rcases (isGradedLieAlgebraOfMaximalClass_def F ℒ).mp h with ⟨h0, hinf, h1, hle, hspan⟩
  have hfin1 : FiniteDimensional F (ℒ 1) := FiniteDimensional.of_finrank_pos (by omega)
  intro i hi
  have hpos := finrank_graded_pos_of_bracket_span h0 hinf hfin1 hspan i (Nat.le_of_lt hi)
  have hlei := hle i hi
  omega

/-- Under degree-1 generation and the covering property from a 2-dimensional degree-1 component,
every homogeneous component of degree $i \ge 1$ has dimension at most $2$. -/
theorem finrank_graded_le_two_of_covering {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hgen : LieSubalgebra.lieSpan F L (ℒ 1 : Set L) = ⊤)
    (h1 : Module.finrank F (ℒ 1) = 2)
    (hcov : ∀ i : ℕ, 1 ≤ i → ∀ z ∈ ℒ i, z ≠ 0 →
      Submodule.map (LieAlgebra.ad F L z) (ℒ 1) = ℒ (i + 1)) :
    ∀ i : ℕ, 1 ≤ i → Module.finrank F (ℒ i) ≤ 2 := by
  have hspan := bracket_span_eq_succ_of_lieSpan_eq_top hgen
  have hfin1 : FiniteDimensional F (ℒ 1) := FiniteDimensional.of_finrank_pos (by omega)
  intro i hi
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
  cases n with
  | zero => exact h1.le
  | succ m =>
      by_cases hne : ∃ z ∈ ℒ (m + 1), z ≠ 0
      · obtain ⟨z, hz, hzne⟩ := hne
        have hmap := hcov (m + 1) (Nat.le_add_left 1 m) z hz hzne
        have hle := LinearMap.finrank_range_add_finrank_ker
          ((LieAlgebra.ad F L z).domRestrict (ℒ 1))
        have hrange :
            LinearMap.range ((LieAlgebra.ad F L z).domRestrict (ℒ 1)) = ℒ (m + 1 + 1) := by
          rw [LinearMap.range_domRestrict, hmap]
        rw [hrange, h1] at hle
        omega
      · push Not at hne
        have hbot : ℒ (m + 1) = ⊥ := (Submodule.eq_bot_iff _).mpr hne
        have hnext : ℒ (m + 1 + 1) = ⊥ := by
          rw [← hspan (m + 1) (Nat.le_add_left 1 m), hbot]
          refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
          have hmem : x ∈ (⊥ : Submodule F L) := by
            refine (Submodule.span_le.mpr ?_) hx
            rintro _ ⟨u, hu, w, _, rfl⟩
            rw [Submodule.mem_bot] at hu
            rw [hu, zero_lie]
            exact Submodule.zero_mem _
          rwa [Submodule.mem_bot] at hmem
        rw [hnext, finrank_bot]
        omega

/-- In an infinite-dimensional positively graded Lie algebra with $\dim L_1 = 2$ and
$[L_1, L_1] = L_2$, the second homogeneous component has dimension $\dim L_2 = 1$. -/
theorem finrank_graded_two_eq_one {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (h0 : ℒ 0 = ⊥) (hinf : ¬ FiniteDimensional F L) (h1 : Module.finrank F (ℒ 1) = 2)
    (hspan : ∀ i : ℕ, 1 ≤ i → Submodule.span F { ⁅u, w⁆ | (u ∈ ℒ i) (w ∈ ℒ 1) } = ℒ (i + 1)) :
    Module.finrank F (ℒ 2) = 1 := by
  have hfin1 : FiniteDimensional F (ℒ 1) := FiniteDimensional.of_finrank_pos (by omega)
  let b := Module.finBasisOfFinrankEq F (ℒ 1) h1
  let e0 : L := (b 0 : L)
  let e1 : L := (b 1 : L)
  have hle : ℒ 2 ≤ Submodule.span F {⁅e0, e1⁆} := by
    rw [← hspan 1 le_rfl, Submodule.span_le]
    rintro _ ⟨u, hu, w, hw, rfl⟩
    have hu_repr := congrArg Subtype.val (b.sum_repr ⟨u, hu⟩)
    have hw_repr := congrArg Subtype.val (b.sum_repr ⟨w, hw⟩)
    simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul] at hu_repr hw_repr
    set u0 := b.repr ⟨u, hu⟩ 0
    set u1 := b.repr ⟨u, hu⟩ 1
    set w0 := b.repr ⟨w, hw⟩ 0
    set w1 := b.repr ⟨w, hw⟩ 1
    have hcalc : ⁅u, w⁆ = (u0 * w1 - u1 * w0) • ⁅e0, e1⁆ := by
      rw [← hu_repr, ← hw_repr]
      simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, zero_add, add_zero]
      change w0 • u1 • ⁅e1, e0⁆ + w1 • u0 • ⁅e0, e1⁆ = (u0 * w1 - u1 * w0) • ⁅e0, e1⁆
      rw [smul_smul, smul_smul, ← lie_skew e1 e0, smul_neg, ← neg_smul, add_comm, ← add_smul,
        ← sub_eq_add_neg, mul_comm w1 u0, mul_comm w0 u1]
    rw [hcalc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hle1 : Module.finrank F (ℒ 2) ≤ 1 := by
    by_cases h0' : ⁅e0, e1⁆ = 0
    · have hbot : Submodule.span F ({⁅e0, e1⁆} : Set L) = ⊥ := by simp [h0']
      have hL2 : ℒ 2 = ⊥ := eq_bot_iff.mpr (hle.trans hbot.le)
      rw [hL2, finrank_bot]
      omega
    · have hfin_span : FiniteDimensional F (Submodule.span F ({⁅e0, e1⁆} : Set L)) :=
        FiniteDimensional.span_singleton F _
      exact (Submodule.finrank_mono hle).trans (finrank_span_singleton h0').le
  have hpos := finrank_graded_pos_of_bracket_span h0 hinf hfin1 hspan 2 (by omega)
  omega

/-- Under the positive grading, infinite-dimensionality, degree-1 generation, two-dimensional
degree-1 component, and covering hypotheses, $L$ fails to be of maximal class if and only if
$L$ has a diamond in some degree $k > 1$. -/
theorem isThinLieAlgebra_iff_exists_diamond {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (h0 : ℒ 0 = ⊥) (hinf : ¬ FiniteDimensional F L)
    (hgen : LieSubalgebra.lieSpan F L (ℒ 1 : Set L) = ⊤)
    (h1 : Module.finrank F (ℒ 1) = 2)
    (hcov : ∀ i : ℕ, 1 ≤ i → ∀ z ∈ ℒ i, z ≠ 0 →
      Submodule.map (LieAlgebra.ad F L z) (ℒ 1) = ℒ (i + 1)) :
    ¬ IsGradedLieAlgebraOfMaximalClass F ℒ ↔ ∃ k : ℕ, 1 < k ∧ IsDiamond ℒ k := by
  constructor
  · intro hnmax
    by_contra hnodia
    push Not at hnodia
    apply hnmax
    refine (isGradedLieAlgebraOfMaximalClass_def F ℒ).mpr ⟨h0, hinf, h1, ?_, ?_⟩
    · intro i hi
      have hle2 := finrank_graded_le_two_of_covering hgen h1 hcov i (Nat.le_of_lt hi)
      have hne2 : Module.finrank F (ℒ i) ≠ 2 := by
        have := hnodia i hi
        rwa [isDiamond_def] at this
      omega
    · exact bracket_span_eq_succ_of_lieSpan_eq_top hgen
  · rintro ⟨k, hk, hdia⟩ hmax
    have hle := ((isGradedLieAlgebraOfMaximalClass_def F ℒ).mp hmax).2.2.2.1 k hk
    rw [isDiamond_def] at hdia
    omega

/-- Specification of the second diamond degree $k = \mathrm{secondDiamondDegree}\; F\; \mathcal{L}$
of a thin Lie algebra: $k \ge 3$, $L_k$ is a diamond, and $\dim L_j = 1$ for all $1 < j < k$. -/
theorem secondDiamondDegree_spec {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ] (h : IsThinLieAlgebra F ℒ) :
    3 ≤ secondDiamondDegree F ℒ ∧ IsDiamond ℒ (secondDiamondDegree F ℒ) ∧
      ∀ j : ℕ, 1 < j → j < secondDiamondDegree F ℒ → Module.finrank F (ℒ j) = 1 := by
  rcases (isThinLieAlgebra_def F ℒ).mp h with ⟨h0, hinf, hgen, h1, hcov, hnmax⟩
  have hne : { k : ℕ | 1 < k ∧ IsDiamond ℒ k }.Nonempty :=
    (isThinLieAlgebra_iff_exists_diamond h0 hinf hgen h1 hcov).mp hnmax
  have hmem := Nat.sInf_mem hne
  change 1 < secondDiamondDegree F ℒ ∧ IsDiamond ℒ (secondDiamondDegree F ℒ) at hmem
  have hspan := bracket_span_eq_succ_of_lieSpan_eq_top hgen
  have h2 : Module.finrank F (ℒ 2) = 1 := finrank_graded_two_eq_one h0 hinf h1 hspan
  have hne2 : secondDiamondDegree F ℒ ≠ 2 := by
    intro heq
    have hdia2 : IsDiamond ℒ 2 := heq ▸ hmem.2
    rw [isDiamond_def] at hdia2
    omega
  refine ⟨by omega, hmem.2, fun j hj1 hjlt ↦ ?_⟩
  have hnotmem : ¬ (1 < j ∧ IsDiamond ℒ j) := fun hjmem ↦
    Nat.not_lt_of_ge (Nat.sInf_le hjmem) hjlt
  have hne2j : Module.finrank F (ℒ j) ≠ 2 := by
    intro heq2
    exact hnotmem ⟨hj1, (isDiamond_def ℒ j).mpr heq2⟩
  have hfin1 : FiniteDimensional F (ℒ 1) := FiniteDimensional.of_finrank_pos (by omega)
  have hpos := finrank_graded_pos_of_bracket_span h0 hinf hfin1 hspan j (Nat.le_of_lt hj1)
  have hle2 := finrank_graded_le_two_of_covering hgen h1 hcov j (Nat.le_of_lt hj1)
  omega

/-- Any one-dimensional homogeneous component $L_i$ has a nonzero spanning vector. -/
theorem exists_graded_basis_elem {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
    {ℒ : ℕ → Submodule F L} {i : ℕ} (h : Module.finrank F (ℒ i) = 1) :
    ∃ e ∈ ℒ i, e ≠ 0 ∧ Submodule.span F {e} = ℒ i := by
  have hne : ℒ i ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at h
    omega
  obtain ⟨e, he, hne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨e, he, hne0, (_root_.eq_span_singleton_of_mem_of_finrank_eq_one h he hne0).symm⟩

private theorem span_pair_eq_of_indep {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
    {V : Submodule F L} (hV : Module.finrank F V = 2) {x y : L} (hx : x ∈ V) (hy : y ∈ V)
    (hind : ∀ a b : F, a • x + b • y = 0 → a = 0 ∧ b = 0) :
    Submodule.span F {x, y} = V := by
  have hfinV : FiniteDimensional F V := FiniteDimensional.of_finrank_pos (by omega)
  have hli : LinearIndependent F ![x, y] := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    rw [Fin.sum_univ_two] at hc
    obtain ⟨hc0, hc1⟩ := hind (c 0) (c 1) hc
    fin_cases i
    · exact hc0
    · exact hc1
  have hrange : Set.range ![x, y] = {x, y} := by
    ext z
    simp [or_comm]
  have hfin_span : Module.finrank F (Submodule.span F ({x, y} : Set L)) = 2 := by
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  have hle : Submodule.span F ({x, y} : Set L) ≤ V := by
    refine Submodule.span_le.mpr ?_
    intro z hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hfin_span, hV])

private theorem exists_ker_ad_elem {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ] {m : ℕ}
    (h1 : Module.finrank F (ℒ 1) = 2) (hm1 : Module.finrank F (ℒ (m + 1)) = 1)
    {em : L} (hem : em ∈ ℒ m) (hspan_em : Submodule.span F {em} = ℒ m)
    (hactive : ∃ w ∈ ℒ 1, ⁅em, w⁆ ≠ 0) :
    ∃ z : L, z ∈ ℒ 1 ∧ z ≠ 0 ∧ ∀ u ∈ ℒ m, ⁅u, z⁆ = 0 := by
  have hfin1 : FiniteDimensional F (ℒ 1) := FiniteDimensional.of_finrank_pos (by omega)
  have hfinm1 : FiniteDimensional F (ℒ (m + 1)) := FiniteDimensional.of_finrank_pos (by omega)
  let φ : ℒ 1 →ₗ[F] ℒ (m + 1) :=
    { toFun := fun w ↦ ⟨⁅em, (w : L)⁆, SetLike.GradedBracket.bracket_mem hem w.2⟩
      map_add' := fun w1 w2 ↦ by ext; simp
      map_smul' := fun c w ↦ by ext; simp }
  obtain ⟨w0, hw0, hne0⟩ := hactive
  have hrange_ne : LinearMap.range φ ≠ ⊥ := by
    intro hbot
    have hmem : φ ⟨w0, hw0⟩ ∈ (⊥ : Submodule F (ℒ (m + 1))) :=
      hbot ▸ LinearMap.mem_range_self φ _
    rw [Submodule.mem_bot, Subtype.ext_iff] at hmem
    exact hne0 hmem
  have hrange_pos : 0 < Module.finrank F (LinearMap.range φ) :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hrange_ne)
  have hrange_le : Module.finrank F (LinearMap.range φ) ≤ 1 := by
    simpa [hm1] using (LinearMap.range φ).finrank_le
  have hrank := LinearMap.finrank_range_add_finrank_ker φ
  rw [h1] at hrank
  have hker_dim : Module.finrank F (LinearMap.ker φ) = 1 := by omega
  have hker_ne : LinearMap.ker φ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_dim
    omega
  obtain ⟨z0, hz0_ker, hz0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨(z0 : L), z0.2, ?_, fun u hu ↦ ?_⟩
  · simpa using Subtype.coe_ne_coe.mpr hz0_ne
  · rw [← hspan_em, Submodule.mem_span_singleton] at hu
    obtain ⟨c, rfl⟩ := hu
    have hemz : ⁅em, (z0 : L)⁆ = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hz0_ker)
    rw [smul_lie, hemz, smul_zero]

/-- When $\dim L_1 = 2$, $\dim L_2 = 1$, $\dim L_3 = 1$, and $[L_2, L_1] = L_3$, there exists a
basis $\{x, y\}$ of $L_1$ such that $[L_2, y] = 0$. -/
theorem exists_twoStepCentralizer_basis {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (h1 : Module.finrank F (ℒ 1) = 2) (h2 : Module.finrank F (ℒ 2) = 1)
    (h3 : Module.finrank F (ℒ 3) = 1)
    (hspan2 : Submodule.span F { ⁅u, w⁆ | (u ∈ ℒ 2) (w ∈ ℒ 1) } = ℒ 3) :
    ∃ x y : L, x ∈ ℒ 1 ∧ y ∈ ℒ 1 ∧ y ≠ 0 ∧ (∀ u ∈ ℒ 2, ⁅u, y⁆ = 0) ∧
      Submodule.span F {x, y} = ℒ 1 ∧ (∀ a b : F, a • x + b • y = 0 → a = 0 ∧ b = 0) := by
  obtain ⟨e2, he2, _, hspan_e2⟩ := exists_graded_basis_elem h2
  have hactive : ∃ w ∈ ℒ 1, ⁅e2, w⁆ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hL3_bot : ℒ 3 = ⊥ := by
      rw [← hspan2]
      refine (Submodule.eq_bot_iff _).mpr fun z hz ↦ ?_
      have hmem : z ∈ (⊥ : Submodule F L) := by
        refine (Submodule.span_le.mpr ?_) hz
        rintro _ ⟨u, hu, w, hw, rfl⟩
        rw [← hspan_e2, Submodule.mem_span_singleton] at hu
        obtain ⟨c, rfl⟩ := hu
        rw [smul_lie, hnone w hw, smul_zero]
        exact Submodule.zero_mem _
      rwa [Submodule.mem_bot] at hmem
    rw [hL3_bot, finrank_bot] at h3
    omega
  obtain ⟨y, hy_mem, hy_ne, hy_cent⟩ := exists_ker_ad_elem h1 h3 he2 hspan_e2 hactive
  have hspan_y_lt : Submodule.span F ({y} : Set L) < ℒ 1 := by
    have hle : Submodule.span F ({y} : Set L) ≤ ℒ 1 :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy_mem)
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hdim : Module.finrank F (Submodule.span F ({y} : Set L)) = 1 :=
      finrank_span_singleton hy_ne
    rw [heq, h1] at hdim
    omega
  obtain ⟨x, hx_mem, hx_nmem⟩ := IsConcreteLE.exists_of_lt hspan_y_lt
  have hind : ∀ a b : F, a • x + b • y = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    by_cases ha : a = 0
    · refine ⟨ha, ?_⟩
      rw [ha, zero_smul, zero_add, smul_eq_zero] at hab
      exact hab.resolve_right hy_ne
    · exfalso
      apply hx_nmem
      have hx_eq : x = (-a⁻¹ * b) • y := by
        have hax : a • x = -(b • y) := eq_neg_of_add_eq_zero_left hab
        calc
          x = a⁻¹ • (a • x) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
          _ = a⁻¹ • (-(b • y)) := by rw [hax]
          _ = (-a⁻¹ * b) • y := by rw [smul_neg, smul_smul, ← neg_smul, ← neg_mul]
      rw [hx_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton y))
  exact ⟨x, y, hx_mem, hy_mem, hy_ne, hy_cent, span_pair_eq_of_indep h1 hx_mem hy_mem hind, hind⟩

/-- Given $\dim L_1 = 2$, $\dim L_m = \dim L_{m+1} = 1$, and $y \in L_1$ not centralizing $L_m$,
there exists $x \in L_1$ spanning $C_{L_1}(L_m)$ such that $\{x, y\}$ is a basis of $L_1$. -/
theorem exists_centralizer_compl_in_deg_one {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ] {m : ℕ}
    (h1 : Module.finrank F (ℒ 1) = 2) (hm : Module.finrank F (ℒ m) = 1)
    (hm1 : Module.finrank F (ℒ (m + 1)) = 1)
    {y : L} (hy : y ∈ ℒ 1) (hny : ∃ u ∈ ℒ m, ⁅u, y⁆ ≠ 0) :
    ∃ x : L, x ∈ ℒ 1 ∧ x ≠ 0 ∧ (∀ u ∈ ℒ m, ⁅u, x⁆ = 0) ∧
      Submodule.span F {x, y} = ℒ 1 ∧ (∀ a b : F, a • x + b • y = 0 → a = 0 ∧ b = 0) := by
  obtain ⟨em, hem, _, hspan_em⟩ := exists_graded_basis_elem hm
  have hem_y : ⁅em, y⁆ ≠ 0 := by
    intro h0
    obtain ⟨u, hu, huy⟩ := hny
    rw [← hspan_em, Submodule.mem_span_singleton] at hu
    obtain ⟨c, rfl⟩ := hu
    apply huy
    rw [smul_lie, h0, smul_zero]
  obtain ⟨x, hx_mem, hx_ne, hx_cent⟩ :=
    exists_ker_ad_elem h1 hm1 hem hspan_em ⟨y, hy, hem_y⟩
  have hind : ∀ a b : F, a • x + b • y = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hbr : ⁅em, a • x + b • y⁆ = 0 := by rw [hab, lie_zero]
    rw [lie_add, lie_smul, lie_smul, hx_cent em hem, smul_zero, zero_add, smul_eq_zero] at hbr
    have hb : b = 0 := hbr.resolve_right hem_y
    rw [hb, zero_smul, add_zero, smul_eq_zero] at hab
    exact ⟨hab.resolve_right hx_ne, hb⟩
  exact ⟨x, hx_mem, hx_ne, hx_cent, span_pair_eq_of_indep h1 hx_mem hy hind, hind⟩

end DegreeOneGeneration

end Papers.arxiv_2011_04110
