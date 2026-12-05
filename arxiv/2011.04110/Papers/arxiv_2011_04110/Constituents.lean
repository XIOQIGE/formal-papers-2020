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

public import Papers.arxiv_2011_04110.GradedDefinitions
public import Papers.arxiv_2011_04110.Preliminaries

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Find

/-!
# Constituents of Graded Lie Algebras of Maximal Class

Formalization of Section 3 of
`Chain_lengths.tex` (`arXiv:2011.04110v1`) under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2011_04110.firstConstituentLength` and
  `Papers.arxiv_2011_04110.firstConstituentLength_def`: length $\ell$ of the first constituent.
* `Papers.arxiv_2011_04110.IsStandardMaxClassBasis` and
  `Papers.arxiv_2011_04110.isStandardMaxClassBasis_def`: standard degree-$1$ basis $\{x, y\}$
  adapted to the first two two-step centralizers $C_{L_1}(L_2) = F y$ and $C_{L_1}(L_\ell) = F x$.
* `Papers.arxiv_2011_04110.exists_not_commute_y_of_not_metabelian` and
  `Papers.arxiv_2011_04110.exists_standardMaxClassBasis`: existence of a standard basis in any
  non-metabelian graded Lie algebra of maximal class.
* `Papers.arxiv_2011_04110.constituentPair`,
  `Papers.arxiv_2011_04110.constituentLength`, and
  `Papers.arxiv_2011_04110.constituentElem`: recursive sequence of constituent lengths $\ell_r$
  and constituent elements $v_r$ ($r \ge 1$).
* `Papers.arxiv_2011_04110.even_firstConstituentLength` and
  `Papers.arxiv_2011_04110.constituentLength_two_lt`: parity of $\ell_1$ and $\ell_2 < \ell_1$.
* `Papers.arxiv_2011_04110.constituentLength_ge_half` (`Lemma~\ref{lemma:constituent_bound}`):
  lower bound $\ell_r \ge \ell / 2$ for every constituent length.
* `Papers.arxiv_2011_04110.first_constituent_length` and
  `Papers.arxiv_2011_04110.exists_first_constituent_length`
  (`Theorem~\ref{thm:first_constituent}`): $\ell_1 = 2 p^e$ ($e \ge 1$) in prime characteristic
  $p > 0$, and $\ell_2 = p^e$ when $p \ne 2$.
* `Papers.arxiv_2011_04110.any_constituent_length` (`Theorem~\ref{thm:any_constituent}`):
  every constituent length $\ell_r$ equals $2 p^e$ or $2 p^e - p^s$ with $s \le e$.

## Source correspondence

* Section 3 (, `Chain_lengths.tex` lines 395–484):
  `firstConstituentLength`, `IsStandardMaxClassBasis`, `exists_not_commute_y_of_not_metabelian`,
  `exists_standardMaxClassBasis`, `constituentPair`, `constituentLength`, `constituentElem`,
  `iterBracket_y_x_bracket_y_eq_zero`, `iterBracket_y_x_firstConstituentLength_eq_zero`,
  `even_firstConstituentLength`, `iterBracket_v1_y_x_eq_zero`, `constituentLength_two_lt`,
  `two_le_constituentLength`, `constituentLength_le_firstConstituentLength`,
  `constituentElem_ne_zero`, `constituentElem_bracket_y_ne_zero`,
  `constituentElem_bracket_y_bracket_y_eq_zero`,
  `iterBracket_constituentElem_bracket_y_x_bracket_y_eq_zero`.
* `Lemma~\ref{lemma:constituent_bound}` (lines 487–524): `constituentLength_ge_half`.
* `Theorem~\ref{thm:first_constituent}` (lines 531–558): `first_constituent_length`,
  `exists_first_constituent_length`.
* `Theorem~\ref{thm:any_constituent}` (lines 571–612): `any_constituent_length`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_04110

/-! ### Standard two-step centralizer bases -/

/-- The length $\ell \ge 2$ of the first constituent with respect to degree-$1$ generators $x, y$,
defined as the least $m \ge 2$ such that $[y x^{m-1}, y] \ne 0$. -/
@[expose] noncomputable def firstConstituentLength (F : Type*) {L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] (x y : L) : ℕ :=
  sInf { m : ℕ | 2 ≤ m ∧ ⁅iterBracket F y x (m - 1), y⁆ ≠ 0 }

/-- Unfolding lemma for `firstConstituentLength`. -/
theorem firstConstituentLength_def (F : Type*) {L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] (x y : L) :
    firstConstituentLength F x y = sInf { m : ℕ | 2 ≤ m ∧ ⁅iterBracket F y x (m - 1), y⁆ ≠ 0 } :=
  rfl

/-- A pair $(x, y)$ of elements in $L_1$ is a standard two-step centralizer basis of a graded Lie
algebra of maximal class if $\{x, y\}$ is linearly independent (hence a basis of $L_1$),
$[L_2, y] = 0$, and $[L_\ell, x] = 0$ where $\ell$ is the first constituent length. -/
@[expose] def IsStandardMaxClassBasis (F : Type*) {L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] (ℒ : ℕ → Submodule F L) (x y : L) : Prop :=
  x ∈ ℒ 1 ∧ y ∈ ℒ 1 ∧ (∀ a b : F, a • x + b • y = 0 → a = 0 ∧ b = 0) ∧
    (∀ u ∈ ℒ 2, ⁅u, y⁆ = 0) ∧ (∀ u ∈ ℒ (firstConstituentLength F x y), ⁅u, x⁆ = 0)

/-- Unfolding lemma for `IsStandardMaxClassBasis`. -/
theorem isStandardMaxClassBasis_def (F : Type*) {L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] (ℒ : ℕ → Submodule F L) (x y : L) :
    IsStandardMaxClassBasis F ℒ x y ↔
      x ∈ ℒ 1 ∧ y ∈ ℒ 1 ∧ (∀ a b : F, a • x + b • y = 0 → a = 0 ∧ b = 0) ∧
        (∀ u ∈ ℒ 2, ⁅u, y⁆ = 0) ∧ (∀ u ∈ ℒ (firstConstituentLength F x y), ⁅u, x⁆ = 0) :=
  Iff.rfl

private theorem span_pair_eq_deg_one {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
    {ℒ : ℕ → Submodule F L} (h1 : Module.finrank F (ℒ 1) = 2)
    {x y : L} (hx : x ∈ ℒ 1) (hy : y ∈ ℒ 1)
    (hind : ∀ a b : F, a • x + b • y = 0 → a = 0 ∧ b = 0) :
    Submodule.span F {x, y} = ℒ 1 := by
  have hfin1 : FiniteDimensional F (ℒ 1) := FiniteDimensional.of_finrank_pos (by omega)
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
  have hle : Submodule.span F ({x, y} : Set L) ≤ ℒ 1 := by
    refine Submodule.span_le.mpr ?_
    rintro z (rfl | rfl)
    · exact hx
    · exact hy
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hfin_span, h1])

private theorem mem_span_pair_iff {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
    (x y w : L) :
    w ∈ Submodule.span F ({x, y} : Set L) ↔ ∃ a b : F, w = a • x + b • y := by
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨a, b, rfl⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨a, b, rfl⟩

private theorem iterBracket_ne_zero_and_span_graded {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hmax : IsGradedLieAlgebraOfMaximalClass F ℒ)
    {x y v : L} (hx : x ∈ ℒ 1) (hy : y ∈ ℒ 1)
    (hind : ∀ a b : F, a • x + b • y = 0 → a = 0 ∧ b = 0)
    {d : ℕ} (hd : 2 ≤ d) (hv : v ∈ ℒ d) (hv0 : v ≠ 0)
    {m : ℕ} (hcomm : ∀ j : ℕ, j < m → ⁅iterBracket F v x j, y⁆ = 0) :
    ∀ j : ℕ, j ≤ m →
      iterBracket F v x j ≠ 0 ∧ Submodule.span F {iterBracket F v x j} = ℒ (d + j) := by
  rcases (isGradedLieAlgebraOfMaximalClass_def F ℒ).mp hmax with ⟨_, _, h1, _, hspan⟩
  have hspan1 : Submodule.span F {x, y} = ℒ 1 := span_pair_eq_deg_one h1 hx hy hind
  have hdim : ∀ k : ℕ, 1 < k → Module.finrank F (ℒ k) = 1 :=
    finrank_graded_eq_one_of_maximalClass hmax
  intro j
  induction j with
  | zero =>
      intro _
      rw [iterBracket_zero, Nat.add_zero]
      exact ⟨hv0,
        (_root_.eq_span_singleton_of_mem_of_finrank_eq_one (hdim d (by omega)) hv hv0).symm⟩
  | succ j ih =>
      intro hjm
      obtain ⟨ih_ne, ih_span⟩ := ih (by omega)
      have hcomm_j : ⁅iterBracket F v x j, y⁆ = 0 := hcomm j (by omega)
      have hmem_succ : iterBracket F v x (j + 1) ∈ ℒ (d + (j + 1)) := by
        simpa [Nat.add_assoc] using iterBracket_mem_graded hv hx (n := j + 1)
      have hle : ℒ (d + (j + 1)) ≤ Submodule.span F {iterBracket F v x (j + 1)} := by
        rw [show d + (j + 1) = (d + j) + 1 by omega, ← hspan (d + j) (by omega), Submodule.span_le]
        rintro _ ⟨u, hu, w, hw, rfl⟩
        rw [← ih_span, Submodule.mem_span_singleton] at hu
        rw [← hspan1, mem_span_pair_iff] at hw
        obtain ⟨c, rfl⟩ := hu
        obtain ⟨a, b, rfl⟩ := hw
        rw [smul_lie, lie_add, lie_smul, lie_smul, hcomm_j, smul_zero, add_zero, smul_smul,
          ← iterBracket_succ]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      have hne_succ : iterBracket F v x (j + 1) ≠ 0 := by
        intro h0
        have hbot : ℒ (d + (j + 1)) = ⊥ := eq_bot_iff.mpr (hle.trans (by rw [h0]; simp))
        have hd1 := hdim (d + (j + 1)) (by omega)
        rw [hbot, finrank_bot] at hd1
        omega
      exact ⟨hne_succ,
        (_root_.eq_span_singleton_of_mem_of_finrank_eq_one
          (hdim (d + (j + 1)) (by omega)) hmem_succ hne_succ).symm⟩

/-- In a non-metabelian graded Lie algebra of maximal class, if $\{x, y\}$ is a basis of $L_1$,
then there exists $m \ge 2$ such that $[y x^{m-1}, y] \ne 0$. -/
theorem exists_not_commute_y_of_not_metabelian {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hmax : IsGradedLieAlgebraOfMaximalClass F ℒ) (hnmet : ¬ IsMetabelian F L)
    {x y : L} (hx : x ∈ ℒ 1) (hy : y ∈ ℒ 1)
    (hind : ∀ a b : F, a • x + b • y = 0 → a = 0 ∧ b = 0) :
    ∃ m : ℕ, 2 ≤ m ∧ ⁅iterBracket F y x (m - 1), y⁆ ≠ 0 := by
  by_contra hnone
  push Not at hnone
  rcases (isGradedLieAlgebraOfMaximalClass_def F ℒ).mp hmax with ⟨h0, hinf, h1, _, hspan⟩
  have hspan1 : Submodule.span F {x, y} = ℒ 1 := span_pair_eq_deg_one h1 hx hy hind
  have hyx_mem : iterBracket F y x 1 ∈ ℒ 2 := by
    simpa using iterBracket_mem_graded hy hx (n := 1)
  have hL2_le : ℒ 2 ≤ Submodule.span F {iterBracket F y x 1} := by
    rw [← hspan 1 le_rfl, Submodule.span_le]
    rintro _ ⟨u, hu, w, hw, rfl⟩
    rw [← hspan1, mem_span_pair_iff] at hu hw
    obtain ⟨a, b, rfl⟩ := hu
    obtain ⟨c, d, rfl⟩ := hw
    have hcalc : ⁅a • x + b • y, c • x + d • y⁆ = (b * c - a * d) • iterBracket F y x 1 := by
      simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, zero_add, add_zero]
      rw [iterBracket_one, ← lie_skew x y, smul_neg, ← neg_smul, smul_smul, smul_smul,
        ← add_smul]
      congr 1
      ring
    rw [hcalc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hyx_ne : iterBracket F y x 1 ≠ 0 := by
    intro h0'
    have hbot : ℒ 2 = ⊥ := eq_bot_iff.mpr (hL2_le.trans (by rw [h0']; simp))
    have hdim2 := finrank_graded_eq_one_of_maximalClass hmax 2 (by omega)
    rw [hbot, finrank_bot] at hdim2
    omega
  have hcomm_iter : ∀ j : ℕ, ⁅iterBracket F (iterBracket F y x 1) x j, y⁆ = 0 := by
    intro j
    rw [← iterBracket_add, show 1 + j = (j + 2) - 1 by omega]
    exact hnone (j + 2) (by omega)
  have hspan_all : ∀ i : ℕ, 1 ≤ i → ℒ (i + 1) ≤ Submodule.span F {iterBracket F y x i} := by
    intro i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have hsp := (iterBracket_ne_zero_and_span_graded hmax hx hy hind (by omega : 2 ≤ 2) hyx_mem
      hyx_ne (fun k _ ↦ hcomm_iter k) j le_rfl).2
    rw [← iterBracket_add, show 1 + j = j + 1 by omega, show 2 + j = j + 1 + 1 by omega] at hsp
    rw [hsp]
  have hbr_zero : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      ⁅iterBracket F y x a, iterBracket F y x b⁆ = 0 := by
    intro a b ha hb
    rw [generalized_jacobi]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← iterBracket_add, show a + i = (a + i + 1) - 1 by omega,
      hnone (a + i + 1) (by omega), iterBracket_zero_left, smul_zero]
  apply hnmet
  rw [isMetabelian_iff_abelian_derivedSeries_one]
  refine ⟨fun z₁ z₂ ↦ Subtype.ext ?_⟩
  have hgen : LieSubalgebra.lieSpan F L (ℒ 1 : Set L) = ⊤ :=
    lieSpan_eq_top_of_bracket_span h0 hspan
  have hder1 : LieAlgebra.derivedSeries F L 1 = LieModule.lowerCentralSeries F L L 1 := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieModule.lowerCentralSeries_succ,
      LieModule.lowerCentralSeries_zero]
  have hz1 : (z₁ : L) ∈ ⨆ i ∈ Set.Ici 2, ℒ i := by
    have h := lowerCentralSeries_eq_iSup_graded h0 hgen 1
    rw [← hder1] at h
    exact h ▸ z₁.2
  have hz2 : (z₂ : L) ∈ ⨆ i ∈ Set.Ici 2, ℒ i := by
    have h := lowerCentralSeries_eq_iSup_graded h0 hgen 1
    rw [← hder1] at h
    exact h ▸ z₂.2
  change ⁅(z₁ : L), (z₂ : L)⁆ = 0
  have hz1' : (z₁ : L) ∈ ⨆ i : Set.Ici 2, ℒ i.1 := by simpa only [iSup_subtype] using hz1
  have hz2' : (z₂ : L) ∈ ⨆ i : Set.Ici 2, ℒ i.1 := by simpa only [iSup_subtype] using hz2
  refine Submodule.iSup_induction (motive := fun u ↦ ⁅u, (z₂ : L)⁆ = 0)
    (fun i : Set.Ici 2 ↦ ℒ i.1) hz1' (fun i u hu ↦ ?_) (by simp)
    (fun a b ha hb ↦ by rw [add_lie, ha, hb, add_zero])
  refine Submodule.iSup_induction (motive := fun w ↦ ⁅u, w⁆ = 0)
    (fun j : Set.Ici 2 ↦ ℒ j.1) hz2' (fun j w hw ↦ ?_) (by simp)
    (fun a b ha hb ↦ by rw [lie_add, ha, hb, add_zero])
  have hi2 : 2 ≤ i.1 := i.2
  have hj2 : 2 ≤ j.1 := j.2
  have hu' : u ∈ Submodule.span F {iterBracket F y x (i.1 - 1)} := by
    have h := hspan_all (i.1 - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i.1)] at h
    exact h hu
  have hw' : w ∈ Submodule.span F {iterBracket F y x (j.1 - 1)} := by
    have h := hspan_all (j.1 - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j.1)] at h
    exact h hw
  rw [Submodule.mem_span_singleton] at hu' hw'
  obtain ⟨c₁, rfl⟩ := hu'
  obtain ⟨c₂, rfl⟩ := hw'
  rw [smul_lie, lie_smul, hbr_zero (i.1 - 1) (j.1 - 1) (by omega) (by omega), smul_zero, smul_zero]

/-- Every non-metabelian graded Lie algebra of maximal class admits a standard two-step
centralizer basis $\{x, y\}$ of $L_1$. -/
theorem exists_standardMaxClassBasis {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hmax : IsGradedLieAlgebraOfMaximalClass F ℒ) (hnmet : ¬ IsMetabelian F L) :
    ∃ x y : L, IsStandardMaxClassBasis F ℒ x y := by
  rcases (isGradedLieAlgebraOfMaximalClass_def F ℒ).mp hmax with ⟨_, _, h1, _, hspan⟩
  have hdim := finrank_graded_eq_one_of_maximalClass hmax
  obtain ⟨x₀, y, hx₀, hy, hy_ne, hy2, hspan1, hind₀⟩ :=
    exists_twoStepCentralizer_basis h1 (hdim 2 (by omega)) (hdim 3 (by omega)) (hspan 2 (by omega))
  set S₀ : Set ℕ := { m : ℕ | 2 ≤ m ∧ ⁅iterBracket F y x₀ (m - 1), y⁆ ≠ 0 }
  have hS₀ : S₀.Nonempty := exists_not_commute_y_of_not_metabelian hmax hnmet hx₀ hy hind₀
  set ℓ₀ : ℕ := sInf S₀
  obtain ⟨hℓ₀_ge, hℓ₀_ne⟩ : 2 ≤ ℓ₀ ∧ ⁅iterBracket F y x₀ (ℓ₀ - 1), y⁆ ≠ 0 := Nat.sInf_mem hS₀
  have hmem_ℓ₀ : iterBracket F y x₀ (ℓ₀ - 1) ∈ ℒ ℓ₀ := by
    simpa [Nat.add_sub_cancel' (by omega : 1 ≤ ℓ₀)] using
      iterBracket_mem_graded hy hx₀ (n := ℓ₀ - 1)
  obtain ⟨x, hx, _, hx_cent, _, hind⟩ :=
    exists_centralizer_compl_in_deg_one h1 (hdim ℓ₀ (by omega)) (hdim (ℓ₀ + 1) (by omega)) hy
      ⟨iterBracket F y x₀ (ℓ₀ - 1), hmem_ℓ₀, hℓ₀_ne⟩
  have hx₀_span : x₀ ∈ Submodule.span F {x, y} := by
    rw [span_pair_eq_deg_one h1 hx hy hind]
    exact hx₀
  rw [mem_span_pair_iff] at hx₀_span
  obtain ⟨c, d, rfl⟩ := hx₀_span
  have hc_ne : c ≠ 0 := by
    intro hc0
    have h10 := (hind₀ 1 (-d) (by
      rw [hc0, zero_smul, zero_add, one_smul, neg_smul, add_neg_cancel])).1
    exact one_ne_zero h10
  have hscale : ∀ i : ℕ, 1 ≤ i → i ≤ ℓ₀ - 1 →
      iterBracket F y (c • x + d • y) i = c ^ i • iterBracket F y x i := by
    suffices H : ∀ k : ℕ, k + 1 ≤ ℓ₀ - 1 →
        iterBracket F y (c • x + d • y) (k + 1) = c ^ (k + 1) • iterBracket F y x (k + 1) by
      intro i hi1 hile
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi1
      exact H k (by omega)
    intro k
    induction k with
    | zero =>
        intro _
        simp [lie_add, lie_smul, lie_self]
    | succ k ih =>
        intro hile
        have hk_mem : k + 2 ∉ S₀ := fun hmem ↦
          Nat.not_lt_of_ge (Nat.sInf_le hmem) (by omega : k + 2 < ℓ₀)
        have hcomm0 : ⁅iterBracket F y (c • x + d • y) (k + 1), y⁆ = 0 := by
          by_contra hne
          exact hk_mem ⟨by omega, hne⟩
        have ih' := ih (by omega)
        rw [ih', smul_lie, smul_eq_zero] at hcomm0
        have hcomm_x : ⁅iterBracket F y x (k + 1), y⁆ = 0 :=
          hcomm0.resolve_left (pow_ne_zero (k + 1) hc_ne)
        rw [iterBracket_succ, ih', smul_lie, lie_add, lie_smul, lie_smul, hcomm_x, smul_zero,
          add_zero, smul_smul, ← iterBracket_succ]
        congr 1
        ring
  have hx_ℓ₀ : ⁅iterBracket F y x (ℓ₀ - 1), y⁆ ≠ 0 := by
    intro h0
    have h := hscale (ℓ₀ - 1) (by omega) le_rfl
    rw [h, smul_lie, h0, smul_zero] at hℓ₀_ne
    exact hℓ₀_ne rfl
  have hℓ_eq : firstConstituentLength F x y = ℓ₀ := by
    rw [firstConstituentLength_def]
    refine le_antisymm (Nat.sInf_le ⟨hℓ₀_ge, hx_ℓ₀⟩) (le_csInf ⟨ℓ₀, hℓ₀_ge, hx_ℓ₀⟩ ?_)
    · rintro m ⟨hm2, hm_ne⟩
      by_contra hlt
      have hm_nmem : m ∉ S₀ := fun hmem ↦ Nat.not_lt_of_ge (Nat.sInf_le hmem) (by omega)
      have h0 : ⁅iterBracket F y (c • x + d • y) (m - 1), y⁆ = 0 := by
        by_contra hne
        exact hm_nmem ⟨hm2, hne⟩
      rw [hscale (m - 1) (by omega) (by omega), smul_lie, smul_eq_zero] at h0
      exact hm_ne (h0.resolve_left (pow_ne_zero (m - 1) hc_ne))
  refine ⟨x, y, (isStandardMaxClassBasis_def F ℒ x y).mpr ⟨hx, hy, hind, hy2, ?_⟩⟩
  rwa [hℓ_eq]

/-! ### Constituent lengths and constituent elements -/

/-- Recursive sequence of pairs $(\ell_r, v_r)$ ($r = n + 1 \ge 1$) of constituent lengths and
constituent elements in a graded Lie algebra of maximal class. -/
@[expose] noncomputable def constituentPair (F : Type*) {L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] (x y : L) : ℕ → ℕ × L
  | 0 => (firstConstituentLength F x y, iterBracket F y x (firstConstituentLength F x y - 1))
  | n + 1 =>
    let v := (constituentPair F x y n).2
    let l := sInf { m : ℕ | 1 ≤ m ∧ ⁅iterBracket F ⁅v, y⁆ x (m - 1), y⁆ ≠ 0 }
    (l, iterBracket F ⁅v, y⁆ x (l - 1))

/-- The $r$-th constituent length $\ell_r$ ($r \ge 1$) of a graded Lie algebra of maximal class. -/
@[expose] noncomputable def constituentLength (F : Type*) {L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] (x y : L) (r : ℕ) : ℕ :=
  (constituentPair F x y (r - 1)).1

/-- Unfolding lemma for `constituentLength`. -/
theorem constituentLength_def (F : Type*) {L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (x y : L) (r : ℕ) :
    constituentLength F x y r = (constituentPair F x y (r - 1)).1 :=
  rfl

/-- The $r$-th constituent element $v_r$ ($r \ge 1$) of a graded Lie algebra of maximal class. -/
@[expose] noncomputable def constituentElem (F : Type*) {L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] (x y : L) (r : ℕ) : L :=
  (constituentPair F x y (r - 1)).2

/-- Unfolding lemma for `constituentElem`. -/
theorem constituentElem_def (F : Type*) {L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (x y : L) (r : ℕ) :
    constituentElem F x y r = (constituentPair F x y (r - 1)).2 :=
  rfl

/-- The first constituent length $\ell_1$ coincides with `firstConstituentLength`. -/
@[simp]
theorem constituentLength_one (F : Type*) {L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (x y : L) :
    constituentLength F x y 1 = firstConstituentLength F x y :=
  rfl

/-- The first constituent element is $v_1 = [y x^{\ell_1 - 1}]$. -/
@[simp]
theorem constituentElem_one (F : Type*) {L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (x y : L) :
    constituentElem F x y 1 = iterBracket F y x (firstConstituentLength F x y - 1) :=
  rfl

/-- Recurrence formula for $\ell_{r+1}$ ($r \ge 1$). -/
theorem constituentLength_succ (F : Type*) {L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (x y : L) {r : ℕ} (hr : 1 ≤ r) :
    constituentLength F x y (r + 1) =
      sInf { m : ℕ | 1 ≤ m ∧ ⁅iterBracket F ⁅constituentElem F x y r, y⁆ x (m - 1), y⁆ ≠ 0 } := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rfl

/-- Recurrence formula for $v_{r+1} = [v_r y x^{\ell_{r+1} - 1}]$ ($r \ge 1$). -/
theorem constituentElem_succ (F : Type*) {L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (x y : L) {r : ℕ} (hr : 1 ≤ r) :
    constituentElem F x y (r + 1) =
      iterBracket F ⁅constituentElem F x y r, y⁆ x (constituentLength F x y (r + 1) - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rfl

/-- Basic defining properties of the first constituent length $\ell = \ell_1$:
$\ell \ge 2$ and $[y x^{\ell - 1}, y] \ne 0$. -/
theorem firstConstituentLength_spec {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hmax : IsGradedLieAlgebraOfMaximalClass F ℒ) (hnmet : ¬ IsMetabelian F L)
    {x y : L} (hbasis : IsStandardMaxClassBasis F ℒ x y) :
    2 ≤ firstConstituentLength F x y ∧
      ⁅iterBracket F y x (firstConstituentLength F x y - 1), y⁆ ≠ 0 := by
  rcases (isStandardMaxClassBasis_def F ℒ x y).mp hbasis with ⟨hx, hy, hind, _, _⟩
  have hne : { m : ℕ | 2 ≤ m ∧ ⁅iterBracket F y x (m - 1), y⁆ ≠ 0 }.Nonempty :=
    exists_not_commute_y_of_not_metabelian hmax hnmet hx hy hind
  exact Nat.sInf_mem hne

/-- For $0 \le i < \ell - 1$, $[y x^i, y] = 0$. -/
theorem iterBracket_y_x_bracket_y_eq_zero {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hmax : IsGradedLieAlgebraOfMaximalClass F ℒ) (hnmet : ¬ IsMetabelian F L)
    {x y : L} (hbasis : IsStandardMaxClassBasis F ℒ x y)
    {i : ℕ} (hi : i < firstConstituentLength F x y - 1) :
    ⁅iterBracket F y x i, y⁆ = 0 := by
  cases i with
  | zero => simp [lie_self]
  | succ k =>
      have hge := (firstConstituentLength_spec hmax hnmet hbasis).1
      rw [firstConstituentLength_def] at hi
      by_contra hne
      have hmem : k + 2 ∈ { m : ℕ | 2 ≤ m ∧ ⁅iterBracket F y x (m - 1), y⁆ ≠ 0 } :=
        ⟨by omega, by simpa using hne⟩
      exact Nat.not_lt_of_ge (Nat.sInf_le hmem) (by omega)

/-- At the end of the first constituent, $[y x^\ell] = 0$. -/
theorem iterBracket_y_x_firstConstituentLength_eq_zero {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hmax : IsGradedLieAlgebraOfMaximalClass F ℒ) (hnmet : ¬ IsMetabelian F L)
    {x y : L} (hbasis : IsStandardMaxClassBasis F ℒ x y) :
    iterBracket F y x (firstConstituentLength F x y) = 0 := by
  have hge := (firstConstituentLength_spec hmax hnmet hbasis).1
  rcases (isStandardMaxClassBasis_def F ℒ x y).mp hbasis with ⟨hx, hy, _, _, hx_cent⟩
  have hmem : iterBracket F y x (firstConstituentLength F x y - 1) ∈
      ℒ (firstConstituentLength F x y) := by
    simpa [Nat.add_sub_cancel' (by omega : 1 ≤ firstConstituentLength F x y)] using
      iterBracket_mem_graded hy hx (n := firstConstituentLength F x y - 1)
  rw [← Nat.sub_add_cancel (by omega : 1 ≤ firstConstituentLength F x y), iterBracket_succ]
  exact hx_cent _ hmem

/-- The first constituent length $\ell_1$ is always even. -/
theorem even_firstConstituentLength {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hmax : IsGradedLieAlgebraOfMaximalClass F ℒ) (hnmet : ¬ IsMetabelian F L)
    {x y : L} (hbasis : IsStandardMaxClassBasis F ℒ x y) :
    Even (firstConstituentLength F x y) := by
  obtain ⟨hge, hne⟩ := firstConstituentLength_spec hmax hnmet hbasis
  by_contra hnot_even
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hnot_even
  have hself : ⁅iterBracket F y x k, iterBracket F y x k⁆ = 0 := lie_self _
  rw [generalized_jacobi, Finset.sum_eq_single k] at hself
  · rw [← iterBracket_add, Nat.sub_self, iterBracket_zero,
      show k + k = firstConstituentLength F x y - 1 by omega,
      Nat.choose_self, Nat.cast_one, mul_one, smul_eq_zero] at hself
    exact hne (hself.resolve_left (pow_ne_zero k (neg_ne_zero.mpr one_ne_zero)))
  · intro i hi hne_k
    rw [Finset.mem_range] at hi
    rw [← iterBracket_add,
      iterBracket_y_x_bracket_y_eq_zero hmax hnmet hbasis (by omega),
      iterBracket_zero_left, smul_zero]
  · intro hnot_mem
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hnot_mem

/-- The identity $[v_1 y x^{\ell_1 - 1}] = [y x^{\ell_1 - 1} [y x^{\ell_1 - 1}]] = 0$. -/
theorem iterBracket_v1_y_x_eq_zero {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hmax : IsGradedLieAlgebraOfMaximalClass F ℒ) (hnmet : ¬ IsMetabelian F L)
    {x y : L} (hbasis : IsStandardMaxClassBasis F ℒ x y) :
    iterBracket F ⁅constituentElem F x y 1, y⁆ x (firstConstituentLength F x y - 1) = 0 := by
  set k := firstConstituentLength F x y - 1
  have hge := (firstConstituentLength_spec hmax hnmet hbasis).1
  have hself : ⁅iterBracket F y x k, iterBracket F y x k⁆ = 0 := lie_self _
  rw [generalized_jacobi, Finset.sum_eq_single 0] at hself
  · simpa [constituentElem_one, k] using hself
  · intro i hi hne0
    rw [Finset.mem_range] at hi
    have hzero := iterBracket_eq_zero_of_le
      (iterBracket_y_x_firstConstituentLength_eq_zero hmax hnmet hbasis)
      (by omega : firstConstituentLength F x y ≤ k + i)
    rw [← iterBracket_add, hzero, zero_lie, iterBracket_zero_left, smul_zero]
  · intro hnot_mem
    exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) hnot_mem

private theorem bracket_bracket_y_y_eq_zero_of_bracket_y_eq_zero {F L : Type*} [Field F]
    [LieRing L] [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    {x y u : L} (hbasis : IsStandardMaxClassBasis F ℒ x y) (huy : ⁅u, y⁆ = 0) :
    ⁅⁅⁅u, x⁆, y⁆, y⁆ = 0 := by
  rcases (isStandardMaxClassBasis_def F ℒ x y).mp hbasis with ⟨hx, hy, _, hy2, _⟩
  have hxy_mem : ⁅x, y⁆ ∈ ℒ 2 := by
    simpa using SetLike.GradedBracket.bracket_mem hx hy
  have hxyy : ⁅⁅x, y⁆, y⁆ = 0 := hy2 _ hxy_mem
  have h1 : ⁅u, ⁅x, y⁆⁆ = ⁅⁅u, x⁆, y⁆ := by
    rw [leibniz_lie, huy, lie_zero, add_zero]
  have h2 : ⁅u, ⁅⁅x, y⁆, y⁆⁆ = ⁅⁅u, ⁅x, y⁆⁆, y⁆ := by
    rw [leibniz_lie, huy, lie_zero, add_zero]
  rw [← h1, ← h2, hxyy, lie_zero]

private theorem constituent_inductive_props {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hmax : IsGradedLieAlgebraOfMaximalClass F ℒ) (hnmet : ¬ IsMetabelian F L)
    {x y : L} (hbasis : IsStandardMaxClassBasis F ℒ x y) :
    ∀ r : ℕ, 1 ≤ r →
      2 ≤ constituentLength F x y r ∧
        constituentLength F x y r ≤ firstConstituentLength F x y ∧
        constituentElem F x y r ≠ 0 ∧
        ⁅constituentElem F x y r, y⁆ ≠ 0 ∧
        ⁅⁅constituentElem F x y r, y⁆, y⁆ = 0 ∧
        ∃ d : ℕ, 2 ≤ d ∧ constituentElem F x y r ∈ ℒ d := by
  rcases (isStandardMaxClassBasis_def F ℒ x y).mp hbasis with ⟨hx, hy, hind, _, _⟩
  intro r hr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction k with
  | zero =>
      obtain ⟨hge, hne⟩ := firstConstituentLength_spec hmax hnmet hbasis
      have hv1_ne : constituentElem F x y 1 ≠ 0 := fun h0 ↦ by
        apply hne
        rw [← constituentElem_one F x y, h0, zero_lie]
      have hu_y : ⁅iterBracket F y x (firstConstituentLength F x y - 2), y⁆ = 0 :=
        iterBracket_y_x_bracket_y_eq_zero hmax hnmet hbasis (by omega)
      have hv1_eq : constituentElem F x y 1 =
          ⁅iterBracket F y x (firstConstituentLength F x y - 2), x⁆ := by
        rw [constituentElem_one, ← iterBracket_succ,
          show firstConstituentLength F x y - 2 + 1 = firstConstituentLength F x y - 1 by omega]
      have hv1_yy : ⁅⁅constituentElem F x y 1, y⁆, y⁆ = 0 := by
        rw [hv1_eq]
        exact bracket_bracket_y_y_eq_zero_of_bracket_y_eq_zero hbasis hu_y
      have hv1_mem : constituentElem F x y 1 ∈ ℒ (firstConstituentLength F x y) := by
        rw [constituentElem_one]
        simpa [Nat.add_sub_cancel' (by omega : 1 ≤ firstConstituentLength F x y)] using
          iterBracket_mem_graded hy hx (n := firstConstituentLength F x y - 1)
      exact ⟨hge, le_rfl, hv1_ne, hne, hv1_yy,
        ⟨firstConstituentLength F x y, hge, hv1_mem⟩⟩
  | succ k ih =>
      obtain ⟨_, _, _, hvy_ne, hvyy, d, hd2, hv_mem⟩ := ih (by omega)
      set r' := k + 1
      have hr' : 1 ≤ r' := by omega
      set v := constituentElem F x y r'
      set ℓ := firstConstituentLength F x y
      set S := { m : ℕ | 1 ≤ m ∧ ⁅iterBracket F ⁅v, y⁆ x (m - 1), y⁆ ≠ 0 }
      have hvy_mem : ⁅v, y⁆ ∈ ℒ (d + 1) := by
        simpa [vadd_eq_add] using SetLike.GradedBracket.bracket_mem hv_mem hy
      have hS : S.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have hcomm_all : ∀ j : ℕ, ⁅iterBracket F ⁅v, y⁆ x j, y⁆ = 0 := by
          intro j
          by_contra hne
          have hmem : j + 1 ∈ S := ⟨by omega, by simpa using hne⟩
          rw [hempty] at hmem
          exact hmem
        have hspan_all := iterBracket_ne_zero_and_span_graded hmax hx hy hind
          (by omega : 2 ≤ d + 1) hvy_mem hvy_ne (m := ℓ) (fun j _ ↦ hcomm_all j)
        have hv_ℓ_ne : iterBracket F ⁅v, y⁆ x ℓ ≠ 0 := (hspan_all ℓ le_rfl).1
        have h0 : ⁅v, iterBracket F y x ℓ⁆ = 0 := by
          rw [iterBracket_y_x_firstConstituentLength_eq_zero hmax hnmet hbasis, lie_zero]
        rw [generalized_jacobi, Finset.sum_eq_single 0] at h0
        · simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_smul,
            iterBracket_zero, Nat.sub_zero] at h0
          exact hv_ℓ_ne h0
        · intro i hi hne0
          rw [Finset.mem_range] at hi
          have hmem_i : iterBracket F v x i ∈ ℒ (d + 1 + (i - 1)) := by
            simpa [show d + 1 + (i - 1) = d + i by omega] using
              iterBracket_mem_graded hv_mem hx (n := i)
          rw [← (hspan_all (i - 1) (by omega)).2, Submodule.mem_span_singleton] at hmem_i
          obtain ⟨c, hc⟩ := hmem_i
          rw [← hc, smul_lie, hcomm_all (i - 1), smul_zero, iterBracket_zero_left, smul_zero]
        · intro hnot_mem
          exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ ℓ)) hnot_mem
      obtain ⟨hℓ_ge1, hℓ_ne⟩ := Nat.sInf_mem hS
      have hℓ_eq : constituentLength F x y (r' + 1) = sInf S := constituentLength_succ F x y hr'
      have hv_succ_eq : constituentElem F x y (r' + 1) =
          iterBracket F ⁅v, y⁆ x (constituentLength F x y (r' + 1) - 1) :=
        constituentElem_succ F x y hr'
      have hℓ_ge2 : 2 ≤ constituentLength F x y (r' + 1) := by
        have hne1 : sInf S ≠ 1 := by
          intro h1
          have h1' := h1 ▸ hℓ_ne
          simp only [Nat.sub_self, iterBracket_zero] at h1'
          exact h1' hvyy
        omega
      have hcomm_lt : ∀ j : ℕ, j < constituentLength F x y (r' + 1) - 1 →
          ⁅iterBracket F ⁅v, y⁆ x j, y⁆ = 0 := by
        intro j hj
        by_contra hne
        have hmem : j + 1 ∈ S := ⟨by omega, by simpa using hne⟩
        exact Nat.not_lt_of_ge (Nat.sInf_le hmem) (by omega)
      have hℓ_le : constituentLength F x y (r' + 1) ≤ ℓ := by
        by_contra hgt
        have hcomm_ℓ : ∀ j : ℕ, j < ℓ → ⁅iterBracket F ⁅v, y⁆ x j, y⁆ = 0 :=
          fun j hj ↦ hcomm_lt j (by omega)
        have hspan_ℓ := iterBracket_ne_zero_and_span_graded hmax hx hy hind
          (by omega : 2 ≤ d + 1) hvy_mem hvy_ne hcomm_ℓ
        have hv_ℓ_ne : iterBracket F ⁅v, y⁆ x ℓ ≠ 0 := (hspan_ℓ ℓ le_rfl).1
        have h0 : ⁅v, iterBracket F y x ℓ⁆ = 0 := by
          rw [iterBracket_y_x_firstConstituentLength_eq_zero hmax hnmet hbasis, lie_zero]
        rw [generalized_jacobi, Finset.sum_eq_single 0] at h0
        · simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_smul,
            iterBracket_zero, Nat.sub_zero] at h0
          exact hv_ℓ_ne h0
        · intro i hi hne0
          rw [Finset.mem_range] at hi
          have hmem_i : iterBracket F v x i ∈ ℒ (d + 1 + (i - 1)) := by
            simpa [show d + 1 + (i - 1) = d + i by omega] using
              iterBracket_mem_graded hv_mem hx (n := i)
          rw [← (hspan_ℓ (i - 1) (by omega)).2, Submodule.mem_span_singleton] at hmem_i
          obtain ⟨c, hc⟩ := hmem_i
          rw [← hc, smul_lie, hcomm_ℓ (i - 1) (by omega), smul_zero, iterBracket_zero_left,
            smul_zero]
        · intro hnot_mem
          exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ ℓ)) hnot_mem
      have hvy_succ_ne : ⁅constituentElem F x y (r' + 1), y⁆ ≠ 0 := by
        rw [hv_succ_eq, hℓ_eq]
        exact hℓ_ne
      have hv_succ_ne : constituentElem F x y (r' + 1) ≠ 0 := fun h0 ↦ by
        apply hvy_succ_ne
        rw [h0, zero_lie]
      have hv_succ_yy : ⁅⁅constituentElem F x y (r' + 1), y⁆, y⁆ = 0 := by
        rw [hv_succ_eq,
          show constituentLength F x y (r' + 1) - 1 =
            (constituentLength F x y (r' + 1) - 2) + 1 by omega,
          iterBracket_succ]
        exact bracket_bracket_y_y_eq_zero_of_bracket_y_eq_zero hbasis
          (hcomm_lt (constituentLength F x y (r' + 1) - 2) (by omega))
      have hv_succ_mem :
          constituentElem F x y (r' + 1) ∈ ℒ (d + constituentLength F x y (r' + 1)) := by
        rw [hv_succ_eq]
        simpa [show d + 1 + (constituentLength F x y (r' + 1) - 1) =
            d + constituentLength F x y (r' + 1) by omega] using
          iterBracket_mem_graded hvy_mem hx (n := constituentLength F x y (r' + 1) - 1)
      exact ⟨hℓ_ge2, hℓ_le, hv_succ_ne, hvy_succ_ne, hv_succ_yy,
        ⟨d + constituentLength F x y (r' + 1), by omega, hv_succ_mem⟩⟩

/-- Every constituent length satisfies $\ell_r \ge 2$ for $r \ge 1$. -/
theorem two_le_constituentLength {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hmax : IsGradedLieAlgebraOfMaximalClass F ℒ) (hnmet : ¬ IsMetabelian F L)
    {x y : L} (hbasis : IsStandardMaxClassBasis F ℒ x y)
    {r : ℕ} (hr : 1 ≤ r) :
    2 ≤ constituentLength F x y r :=
  (constituent_inductive_props hmax hnmet hbasis r hr).1

/-- No constituent length exceeds the first: $\ell_r \le \ell_1$ for all $r \ge 1$. -/
theorem constituentLength_le_firstConstituentLength {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hmax : IsGradedLieAlgebraOfMaximalClass F ℒ) (hnmet : ¬ IsMetabelian F L)
    {x y : L} (hbasis : IsStandardMaxClassBasis F ℒ x y)
    {r : ℕ} (hr : 1 ≤ r) :
    constituentLength F x y r ≤ firstConstituentLength F x y :=
  (constituent_inductive_props hmax hnmet hbasis r hr).2.1

/-- Every constituent element $v_r$ ($r \ge 1$) is nonzero. -/
theorem constituentElem_ne_zero {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hmax : IsGradedLieAlgebraOfMaximalClass F ℒ) (hnmet : ¬ IsMetabelian F L)
    {x y : L} (hbasis : IsStandardMaxClassBasis F ℒ x y)
    {r : ℕ} (hr : 1 ≤ r) :
    constituentElem F x y r ≠ 0 :=
  (constituent_inductive_props hmax hnmet hbasis r hr).2.2.1

/-- Every constituent element $v_r$ ($r \ge 1$) satisfies $[v_r, y] \ne 0$. -/
theorem constituentElem_bracket_y_ne_zero {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hmax : IsGradedLieAlgebraOfMaximalClass F ℒ) (hnmet : ¬ IsMetabelian F L)
    {x y : L} (hbasis : IsStandardMaxClassBasis F ℒ x y)
    {r : ℕ} (hr : 1 ≤ r) :
    ⁅constituentElem F x y r, y⁆ ≠ 0 :=
  (constituent_inductive_props hmax hnmet hbasis r hr).2.2.2.1

/-- Every constituent element $v_r$ ($r \ge 1$) satisfies $[v_r y y] = 0$. -/
theorem constituentElem_bracket_y_bracket_y_eq_zero {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hmax : IsGradedLieAlgebraOfMaximalClass F ℒ) (hnmet : ¬ IsMetabelian F L)
    {x y : L} (hbasis : IsStandardMaxClassBasis F ℒ x y)
    {r : ℕ} (hr : 1 ≤ r) :
    ⁅⁅constituentElem F x y r, y⁆, y⁆ = 0 :=
  (constituent_inductive_props hmax hnmet hbasis r hr).2.2.2.2.1

/-- Every constituent element $v_r$ ($r \ge 1$) is homogeneous of some degree $d \ge 2$. -/
theorem constituentElem_mem_graded {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hmax : IsGradedLieAlgebraOfMaximalClass F ℒ) (hnmet : ¬ IsMetabelian F L)
    {x y : L} (hbasis : IsStandardMaxClassBasis F ℒ x y)
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ d : ℕ, 2 ≤ d ∧ constituentElem F x y r ∈ ℒ d :=
  (constituent_inductive_props hmax hnmet hbasis r hr).2.2.2.2.2

/-- For $r \ge 1$ and $0 \le i < \ell_{r+1} - 1$, $[v_r y x^i, y] = 0$. -/
theorem iterBracket_constituentElem_bracket_y_x_bracket_y_eq_zero {F L : Type*} [Field F]
    [LieRing L] [LieAlgebra F L]
    {x y : L} {r i : ℕ} (hr : 1 ≤ r) (hi : i < constituentLength F x y (r + 1) - 1) :
    ⁅iterBracket F ⁅constituentElem F x y r, y⁆ x i, y⁆ = 0 := by
  by_contra hne
  have hmem : i + 1 ∈
      { m : ℕ | 1 ≤ m ∧ ⁅iterBracket F ⁅constituentElem F x y r, y⁆ x (m - 1), y⁆ ≠ 0 } :=
    ⟨by omega, by simpa using hne⟩
  have hle := Nat.sInf_le hmem
  rw [← constituentLength_succ F x y hr] at hle
  omega

/-- The second constituent length is strictly smaller than the first: $\ell_2 < \ell_1$. -/
theorem constituentLength_two_lt {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hmax : IsGradedLieAlgebraOfMaximalClass F ℒ) (hnmet : ¬ IsMetabelian F L)
    {x y : L} (hbasis : IsStandardMaxClassBasis F ℒ x y) :
    constituentLength F x y 2 < firstConstituentLength F x y := by
  have h2 := two_le_constituentLength hmax hnmet hbasis (by omega : 1 ≤ 2)
  have hv2_y := constituentElem_bracket_y_ne_zero hmax hnmet hbasis (by omega : 1 ≤ 2)
  rw [constituentElem_succ F x y (by omega : 1 ≤ 1)] at hv2_y
  by_contra hge
  have hzero := iterBracket_eq_zero_of_le (iterBracket_v1_y_x_eq_zero hmax hnmet hbasis)
    (by omega : firstConstituentLength F x y - 1 ≤ constituentLength F x y 2 - 1)
  rw [hzero, zero_lie] at hv2_y
  exact hv2_y rfl

/-! ### Main theorems on constituent lengths -/

private noncomputable def constituentPrevElem (F : Type*) {L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] (x y : L) (r : ℕ) : L :=
  if r = 1 then y else ⁅constituentElem F x y (r - 1), y⁆

private theorem constituentElem_eq_iterBracket_prev (F : Type*) {L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] (x y : L) {r : ℕ} (hr : 1 ≤ r) :
    constituentElem F x y r =
      iterBracket F (constituentPrevElem F x y r) x (constituentLength F x y r - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  cases k with
  | zero => simp [constituentPrevElem]
  | succ m =>
      have hne1 : m + 1 + 1 ≠ 1 := by omega
      simp only [constituentPrevElem, hne1, ite_false, Nat.add_sub_cancel]
      exact constituentElem_succ F x y (by omega : 1 ≤ m + 1)

private theorem iterBracket_prev_bracket_y_eq_zero {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hmax : IsGradedLieAlgebraOfMaximalClass F ℒ) (hnmet : ¬ IsMetabelian F L)
    {x y : L} (hbasis : IsStandardMaxClassBasis F ℒ x y)
    {r i : ℕ} (hr : 1 ≤ r) (hi : i < constituentLength F x y r - 1) :
    ⁅iterBracket F (constituentPrevElem F x y r) x i, y⁆ = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  cases k with
  | zero =>
      simp only [constituentPrevElem, ite_true]
      exact iterBracket_y_x_bracket_y_eq_zero hmax hnmet hbasis hi
  | succ m =>
      have hne1 : m + 1 + 1 ≠ 1 := by omega
      simp only [constituentPrevElem, hne1, ite_false, Nat.add_sub_cancel]
      exact iterBracket_constituentElem_bracket_y_x_bracket_y_eq_zero (by omega : 1 ≤ m + 1) hi

private theorem bracket_prev_iterBracket_y_eq_zero {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {w y x : L} {ℓr j : ℕ}
    (hcomm : ∀ i : ℕ, i < ℓr - 1 → ⁅iterBracket F w x i, y⁆ = 0)
    (hj0 : 0 < j) (hjlt : j < ℓr) :
    ⁅iterBracket F w x (ℓr - j - 1), iterBracket F y x (j - 1)⁆ = 0 := by
  rw [generalized_jacobi]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [← iterBracket_add, hcomm (ℓr - j - 1 + k) (by omega), iterBracket_zero_left, smul_zero]

private theorem bracket_prev_iterBracket_y_eq_smul {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {w y x : L} {ℓr j : ℕ}
    (hcomm : ∀ i : ℕ, i < ℓr - 1 → ⁅iterBracket F w x i, y⁆ = 0)
    (hjlt : j < ℓr) :
    ⁅iterBracket F w x (ℓr - j - 1), iterBracket F y x j⁆ =
      (-1 : F) ^ j • ⁅iterBracket F w x (ℓr - 1), y⁆ := by
  rw [generalized_jacobi, Finset.sum_eq_single j]
  · rw [← iterBracket_add, show ℓr - j - 1 + j = ℓr - 1 by omega, Nat.sub_self, iterBracket_zero,
      Nat.choose_self, Nat.cast_one, mul_one]
  · intro k hk hne
    rw [Finset.mem_range] at hk
    rw [← iterBracket_add, hcomm (ℓr - j - 1 + k) (by omega), iterBracket_zero_left, smul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self j)) hnot

/-- Every constituent length $\ell_r$ ($r \ge 1$) satisfies $\ell_1 \le 2 \ell_r$, i.e.,
$\ell_r \ge \ell_1 / 2$. -/
theorem constituentLength_ge_half {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hmax : IsGradedLieAlgebraOfMaximalClass F ℒ) (hnmet : ¬ IsMetabelian F L)
    {x y : L} (hbasis : IsStandardMaxClassBasis F ℒ x y)
    {r : ℕ} (hr : 1 ≤ r) :
    firstConstituentLength F x y ≤ 2 * constituentLength F x y r := by
  set ℓ := firstConstituentLength F x y
  have hdiag : ∀ j : ℕ, 0 < j → 2 * j < ℓ →
      ⁅iterBracket F y x j, iterBracket F y x (j - 1)⁆ = 0 := by
    intro j hj0 hjlt
    rw [generalized_jacobi]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [← iterBracket_add, iterBracket_y_x_bracket_y_eq_zero hmax hnmet hbasis (by omega),
      iterBracket_zero_left, smul_zero]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction k with
  | zero =>
      rw [constituentLength_one]
      omega
  | succ k ih =>
      have hih : ℓ ≤ 2 * constituentLength F x y (k + 1) := ih (by omega)
      set r' := k + 1
      have hr' : 1 ≤ r' := by omega
      have hcomm : ∀ i : ℕ, i < constituentLength F x y r' - 1 →
          ⁅iterBracket F (constituentPrevElem F x y r') x i, y⁆ = 0 :=
        fun i hi ↦ iterBracket_prev_bracket_y_eq_zero hmax hnmet hbasis hr' hi
      have hperp : ∀ j : ℕ, 0 < j → 2 * j < ℓ →
          ⁅⁅constituentElem F x y r', y⁆, iterBracket F y x (j - 1)⁆ = 0 := by
        intro j hj0 hjlt
        have hj_lt : j < constituentLength F x y r' := by omega
        have h0 : ⁅iterBracket F (constituentPrevElem F x y r') x
            (constituentLength F x y r' - j - 1),
            ⁅iterBracket F y x j, iterBracket F y x (j - 1)⁆⁆ = 0 := by
          rw [hdiag j hj0 hjlt, lie_zero]
        rw [leibniz_lie, bracket_prev_iterBracket_y_eq_zero hcomm hj0 hj_lt, lie_zero, add_zero,
          bracket_prev_iterBracket_y_eq_smul hcomm hj_lt,
          ← constituentElem_eq_iterBracket_prev F x y hr', smul_lie, smul_eq_zero] at h0
        exact h0.resolve_left (pow_ne_zero j (neg_ne_zero.mpr one_ne_zero))
      have hℓ_next_ge := two_le_constituentLength hmax hnmet hbasis (by omega : 1 ≤ r' + 1)
      have hcomm_next : ∀ i : ℕ, i < constituentLength F x y (r' + 1) - 1 →
          ⁅iterBracket F ⁅constituentElem F x y r', y⁆ x i, y⁆ = 0 :=
        fun i hi ↦ iterBracket_constituentElem_bracket_y_x_bracket_y_eq_zero hr' hi
      have hne_next :
          ⁅⁅constituentElem F x y r', y⁆,
            iterBracket F y x (constituentLength F x y (r' + 1) - 1)⁆ ≠ 0 := by
        have heq := bracket_prev_iterBracket_y_eq_smul hcomm_next
          (by omega : constituentLength F x y (r' + 1) - 1 < constituentLength F x y (r' + 1))
        rw [show constituentLength F x y (r' + 1) -
            (constituentLength F x y (r' + 1) - 1) - 1 = 0 by omega,
          iterBracket_zero, ← constituentElem_succ F x y hr'] at heq
        rw [heq]
        exact smul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
          (constituentElem_bracket_y_ne_zero hmax hnmet hbasis (by omega : 1 ≤ r' + 1))
      by_contra hlt
      exact hne_next (hperp (constituentLength F x y (r' + 1)) (by omega) (by omega))

/-- In characteristic $p$, the first constituent length of a non-metabelian graded Lie algebra
of maximal class equals $2 p^e$ for some $e \ge 1$ (so $p > 0$ is prime), and if $p \ne 2$ then
the second constituent length equals $p^e$. -/
theorem first_constituent_length {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hmax : IsGradedLieAlgebraOfMaximalClass F ℒ) (hnmet : ¬ IsMetabelian F L)
    {x y : L} (hbasis : IsStandardMaxClassBasis F ℒ x y)
    {p : ℕ} [CharP F p] :
    ∃ e : ℕ, 1 ≤ e ∧ firstConstituentLength F x y = 2 * p ^ e ∧
      (p ≠ 2 → constituentLength F x y 2 = p ^ e) := by
  set ℓ := firstConstituentLength F x y
  obtain ⟨n, hn_two⟩ := even_firstConstituentLength hmax hnmet hbasis
  have hn_eq : ℓ = 2 * n := by
    rw [← two_mul] at hn_two
    exact hn_two
  have hℓ2_lt : constituentLength F x y 2 < ℓ := constituentLength_two_lt hmax hnmet hbasis
  have hℓ2_ge : 2 ≤ constituentLength F x y 2 :=
    two_le_constituentLength hmax hnmet hbasis (by omega : 1 ≤ 2)
  have hℓ2_half : ℓ ≤ 2 * constituentLength F x y 2 :=
    constituentLength_ge_half hmax hnmet hbasis (by omega : 1 ≤ 2)
  have hn_ge2 : 2 ≤ n := by omega
  have hchoose_F : ∀ j : ℕ, 0 < j → j < constituentLength F x y 2 → (ℓ.choose j : F) = 0 := by
    intro j hj0 hjlt
    have h0 : ⁅iterBracket F y x (j - 1), iterBracket F y x ℓ⁆ = 0 := by
      rw [iterBracket_y_x_firstConstituentLength_eq_zero hmax hnmet hbasis, lie_zero]
    rw [generalized_jacobi, Finset.sum_eq_single (ℓ - j)] at h0
    · rw [← iterBracket_add, show j - 1 + (ℓ - j) = ℓ - 1 by omega,
        Nat.sub_sub_self (by omega : j ≤ ℓ),
        Nat.choose_symm (by omega : j ≤ ℓ), ← constituentElem_one F x y, smul_eq_zero] at h0
      have hv1_ne : iterBracket F ⁅constituentElem F x y 1, y⁆ x j ≠ 0 := by
        intro hzero
        have hv2_0 := iterBracket_eq_zero_of_le hzero (by omega : j ≤ constituentLength F x y 2 - 1)
        rw [← constituentElem_succ F x y (by omega : 1 ≤ 1)] at hv2_0
        exact constituentElem_ne_zero hmax hnmet hbasis (by omega : 1 ≤ 2) hv2_0
      exact (mul_eq_zero.mp (h0.resolve_right hv1_ne)).resolve_left
        (pow_ne_zero (ℓ - j) (neg_ne_zero.mpr one_ne_zero))
    · intro i hi hne
      rw [Finset.mem_range] at hi
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [← iterBracket_add,
          iterBracket_y_x_bracket_y_eq_zero hmax hnmet hbasis (by omega),
          iterBracket_zero_left, smul_zero]
      · have hzero := iterBracket_eq_zero_of_le
          (iterBracket_y_x_firstConstituentLength_eq_zero hmax hnmet hbasis)
          (by omega : ℓ ≤ j - 1 + i)
        rw [← iterBracket_add, hzero, zero_lie, iterBracket_zero_left, smul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega : ℓ - j < ℓ + 1)) hnot
  have hp_ne0 : p ≠ 0 := by
    intro hp0
    have h1 := hchoose_F 1 (by omega) (by omega)
    rw [Nat.choose_one_right, hn_eq] at h1
    have hdvd : p ∣ 2 * n := (CharP.cast_eq_zero_iff F p (2 * n)).mp h1
    rw [hp0, zero_dvd_iff] at hdvd
    omega
  have hp : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right hp_ne0
  have hchoose_zmod : ∀ j : ℕ, 0 < j → j < n → ((2 * n).choose j : ZMod p) = 0 := by
    intro j hj0 hjn
    rw [← hn_eq]
    exact (ZMod.natCast_eq_zero_iff _ p).mpr
      ((CharP.cast_eq_zero_iff F p _).mp (hchoose_F j hj0 (by omega)))
  obtain ⟨⟨e, he⟩, hmid⟩ := isPrimePow_of_choose_two_mul_eq_zero hp (by omega : 0 < n) hchoose_zmod
  have he1 : 1 ≤ e := by
    by_contra he0
    have hez : e = 0 := by omega
    rw [hez, pow_zero] at he
    omega
  refine ⟨e, he1, by rw [hn_eq, he], fun hp2 ↦ ?_⟩
  have hmid_ne : ((2 * n).choose n : ZMod p) ≠ 0 := by
    rw [hmid]
    intro h0
    have h2z : ((2 : ℕ) : ZMod p) = 0 :=
      by simpa using ((isUnit_one.neg).pow (n + 1)).mul_right_eq_zero.mp h0
    have hdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with h1 | h2
    · exact hp.ne_one h1
    · exact hp2 h2
  have hmid_F : (ℓ.choose n : F) ≠ 0 := by
    rw [hn_eq]
    intro h0
    exact hmid_ne ((ZMod.natCast_eq_zero_iff _ p).mpr ((CharP.cast_eq_zero_iff F p _).mp h0))
  have hn_nlt : ¬ n < constituentLength F x y 2 := fun hlt ↦
    hmid_F (hchoose_F n (by omega) hlt)
  omega

/-- Basis-free existential form of `first_constituent_length`. -/
theorem exists_first_constituent_length {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hmax : IsGradedLieAlgebraOfMaximalClass F ℒ) (hnmet : ¬ IsMetabelian F L)
    {p : ℕ} [CharP F p] :
    ∃ x y : L, IsStandardMaxClassBasis F ℒ x y ∧
      ∃ e : ℕ, 1 ≤ e ∧ firstConstituentLength F x y = 2 * p ^ e ∧
        (p ≠ 2 → constituentLength F x y 2 = p ^ e) := by
  obtain ⟨x, y, hbasis⟩ := exists_standardMaxClassBasis hmax hnmet
  exact ⟨x, y, hbasis, first_constituent_length hmax hnmet hbasis⟩

/-- Every constituent length $\ell_r$ ($r \ge 1$) of a non-metabelian graded Lie algebra of
maximal class with first constituent length $2 p^e$ equals $2 p^e$ or $2 p^e - p^s$ for some
$s \le e$. -/
theorem any_constituent_length {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hmax : IsGradedLieAlgebraOfMaximalClass F ℒ) (hnmet : ¬ IsMetabelian F L)
    {x y : L} (hbasis : IsStandardMaxClassBasis F ℒ x y)
    {p e : ℕ} [CharP F p] (he1 : 1 ≤ e) (hell : firstConstituentLength F x y = 2 * p ^ e)
    {r : ℕ} (hr : 1 ≤ r) :
    constituentLength F x y r = 2 * p ^ e ∨
      ∃ s : ℕ, s ≤ e ∧ constituentLength F x y r = 2 * p ^ e - p ^ s := by
  set q := p ^ e
  set ℓr := constituentLength F x y r
  have hℓ_ge := (firstConstituentLength_spec hmax hnmet hbasis).1
  have hp_ne0 : p ≠ 0 := by
    intro hp0
    have hell' : firstConstituentLength F x y = 2 * p ^ e := hell
    rw [hp0, zero_pow (by omega : e ≠ 0), mul_zero] at hell'
    omega
  have hp : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right hp_ne0
  have hq_pos : 1 ≤ q := pow_pos hp.pos e
  have hℓr_ge_q : q ≤ ℓr := by
    have h := constituentLength_ge_half hmax hnmet hbasis hr
    rw [hell] at h
    omega
  have hℓr_le_2q : ℓr ≤ 2 * q := by
    have h := constituentLength_le_firstConstituentLength hmax hnmet hbasis hr
    rwa [hell] at h
  rcases eq_or_lt_of_le hℓr_le_2q with heq2q | hlt2q
  · exact Or.inl heq2q
  rcases eq_or_lt_of_le (Nat.le_pred_of_lt hlt2q) with heq2q1 | hlt2q1
  · exact Or.inr ⟨0, Nat.zero_le e, by simpa using heq2q1⟩
  rcases eq_or_lt_of_le hℓr_ge_q with heqq | hgtq
  · exact Or.inr ⟨e, le_rfl, by omega⟩
  have hr_ne1 : r ≠ 1 := by
    intro hr1
    have h1 : ℓr = 2 * q := by
      dsimp only [ℓr]
      rw [hr1, constituentLength_one, hell]
    omega
  set r' := r - 1
  have hr' : 1 ≤ r' := by omega
  have hr_eq : r = r' + 1 := by omega
  have hℓ_prev_ge_q : q ≤ constituentLength F x y r' := by
    have h := constituentLength_ge_half hmax hnmet hbasis hr'
    rw [hell] at h
    omega
  have hchoose_j : ∀ j : ℕ, ℓr ≤ j → j < 2 * q - 1 →
      ((j.choose (j - ℓr + 1) : ℕ) : ZMod p) = 0 := by
    intro j hlj hj2q1
    set m := j - ℓr + 1
    have hm1 : 1 ≤ m := by omega
    have hm_lt_q : m < q := by omega
    let w_prev := constituentPrevElem F x y r'
    let ℓ_prev := constituentLength F x y r'
    let u := iterBracket F w_prev x (ℓ_prev - 1 - m)
    have hu_iter : iterBracket F u x m = constituentElem F x y r' := by
      dsimp only [u, ℓ_prev, w_prev]
      rw [← iterBracket_add, show constituentLength F x y r' - 1 - m + m =
        constituentLength F x y r' - 1 by omega, ← constituentElem_eq_iterBracket_prev F x y hr']
    have huy : ⁅u, y⁆ = 0 :=
      iterBracket_prev_bracket_y_eq_zero hmax hnmet hbasis hr' (by omega)
    have hj_lt_ℓ : j < firstConstituentLength F x y - 1 := by omega
    have h0 : ⁅⁅u, iterBracket F y x j⁆, y⁆ = 0 := by
      have h1 : ⁅u, ⁅iterBracket F y x j, y⁆⁆ = 0 := by
        rw [iterBracket_y_x_bracket_y_eq_zero hmax hnmet hbasis hj_lt_ℓ, lie_zero]
      rwa [leibniz_lie, huy, lie_zero, add_zero] at h1
    rw [generalized_jacobi, Finset.sum_eq_single m] at h0
    · have hlj' : constituentLength F x y (r' + 1) ≤ j := hr_eq ▸ hlj
      have hjm : j - m = constituentLength F x y (r' + 1) - 1 := by
        dsimp only [ℓr, m]
        rw [hr_eq]
        omega
      rw [hu_iter, hjm, ← constituentElem_succ F x y hr', ← hr_eq, smul_lie, smul_eq_zero] at h0
      have hc_F : (j.choose m : F) = 0 :=
        ((mul_eq_zero.mp (h0.resolve_right
          (constituentElem_bracket_y_ne_zero hmax hnmet hbasis hr)))).resolve_left
          (pow_ne_zero m (neg_ne_zero.mpr one_ne_zero))
      exact (ZMod.natCast_eq_zero_iff _ p).mpr ((CharP.cast_eq_zero_iff F p _).mp hc_F)
    · intro i hi hne
      rw [Finset.mem_range] at hi
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hzero : ⁅iterBracket F u x i, y⁆ = 0 := by
          dsimp only [u, ℓ_prev, w_prev]
          rw [← iterBracket_add]
          exact iterBracket_prev_bracket_y_eq_zero hmax hnmet hbasis hr' (by omega)
        rw [hzero, iterBracket_zero_left, smul_zero]
      · have hsub_ge : 1 ≤ i - m := by omega
        have hsub_le : i - m ≤ constituentLength F x y (r' + 1) - 1 := by
          dsimp only [ℓr, m] at hgt ⊢
          rw [hr_eq] at hgt ⊢
          omega
        have hcomm_sub : ⁅iterBracket F (constituentElem F x y r') x (i - m), y⁆ = 0 := by
          obtain ⟨d, hd2, hv_mem⟩ := constituentElem_mem_graded hmax hnmet hbasis hr'
          have hmem_deg : iterBracket F (constituentElem F x y r') x (i - m) ∈
              ℒ (d + 1 + (i - m - 1)) := by
            rw [show d + 1 + (i - m - 1) = d + (i - m) by omega]
            exact iterBracket_mem_graded hv_mem
              ((isStandardMaxClassBasis_def F ℒ x y).mp hbasis).1 (n := i - m)
          rcases (isStandardMaxClassBasis_def F ℒ x y).mp hbasis with ⟨hx, hy, hind, _, _⟩
          have hvy_mem : ⁅constituentElem F x y r', y⁆ ∈ ℒ (d + 1) := by
            simpa [vadd_eq_add] using SetLike.GradedBracket.bracket_mem hv_mem hy
          have hsp := (iterBracket_ne_zero_and_span_graded hmax hx hy hind
            (by omega : 2 ≤ d + 1) hvy_mem
            (constituentElem_bracket_y_ne_zero hmax hnmet hbasis hr')
            (fun k hk ↦ iterBracket_constituentElem_bracket_y_x_bracket_y_eq_zero hr' hk)
            (i - m - 1) (by omega)).2
          rw [← hsp, Submodule.mem_span_singleton] at hmem_deg
          obtain ⟨c, hc⟩ := hmem_deg
          rw [← hc, smul_lie,
            iterBracket_constituentElem_bracket_y_x_bracket_y_eq_zero hr' (by omega),
            smul_zero]
        have hi_eq : iterBracket F u x i =
            iterBracket F (constituentElem F x y r') x (i - m) := by
          dsimp only [u, ℓ_prev, w_prev]
          rw [← iterBracket_add,
            show constituentLength F x y r' - 1 - m + i =
              constituentLength F x y r' - 1 + (i - m) by omega,
            iterBracket_add, ← constituentElem_eq_iterBracket_prev F x y hr']
        rw [hi_eq, hcomm_sub, iterBracket_zero_left, smul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega : m < j + 1)) hnot
  set n := 2 * q - ℓr
  have hn_pos : 0 < n := by omega
  have hn_lt_q : n < q := by omega
  have hchoose_n : ∀ i : ℕ, 0 < i → i < n → ((n.choose i : ℕ) : ZMod p) = 0 := by
    intro i hi0 hin
    set j := 2 * q - 1 - i
    have h1 := hchoose_j j (by omega) (by omega)
    rw [show j = (j - q) + q by omega,
      choose_add_prime_pow_zmod hp (by omega : (j - q) + q - ℓr + 1 < p ^ e),
      ← Nat.choose_symm (by omega : (j - q) + q - ℓr + 1 ≤ j - q),
      show j - q - ((j - q) + q - ℓr + 1) = ℓr - q - 1 by omega] at h1
    have hsymm := signed_choose_symm_prime_pow hp
      (by omega : ℓr - q - 1 ≤ j - q) (by omega : j - q < p ^ e)
    rw [h1, mul_zero,
      show p ^ e - 1 - (ℓr - q - 1) = n by omega,
      show p ^ e - 1 - (j - q) = i by omega] at hsymm
    exact ((isUnit_one.neg).pow (ℓr - q - 1)).mul_right_eq_zero.mp hsymm.symm
  have hpoly : (Polynomial.X + 1 : Polynomial (ZMod p)) ^ n = Polynomial.X ^ n + 1 := by
    ext k
    rw [Polynomial.coeff_X_add_one_pow, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_one]
    by_cases hk0 : k = 0
    · rw [hk0, Nat.choose_zero_right, Nat.cast_one, ite_eq_right (by omega), ite_eq_left rfl,
        zero_add]
    · by_cases hkn : k = n
      · rw [hkn, Nat.choose_self, Nat.cast_one, ite_eq_left rfl, ite_eq_right (by omega),
          add_zero]
      · rw [ite_eq_right hkn, ite_eq_right hk0, add_zero]
        by_cases hklt : k < n
        · exact hchoose_n k (by omega) hklt
        · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  obtain ⟨s, hs⟩ := isPrimePow_of_X_add_one_pow_eq hp hn_pos hpoly
  have hslt : s < e := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (by rw [← hs]; exact hn_lt_q)
  exact Or.inr ⟨s, hslt.le, by omega⟩

end Papers.arxiv_2011_04110
