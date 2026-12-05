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
public import Mathlib.Order.WithBot

import Mathlib.Algebra.CharP.Defs
import Mathlib.Order.Lattice.Nat

/-!
# Degree of the Second Diamond in a Thin Lie Algebra

Formalization of Section 4 (, lines 615–808) of
`Chain_lengths.tex` (`arXiv:2011.04110v1`) under standard Lean
axioms, classifying the degree $k$ of the second diamond $L_k$ of an infinite-dimensional thin
Lie algebra $L$ with metabelian quotient $L / L^k$.

## Main declarations

* `Papers.arxiv_2011_04110.IsStandardThinBasis`,
  `Papers.arxiv_2011_04110.isStandardThinBasis_def`, and
  `Papers.arxiv_2011_04110.exists_standardThinBasis`: degree-1 bases $\{x, y\}$ with
  $[L_2, y] = 0$.
* `Papers.arxiv_2011_04110.secondDiamondPredElem`,
  `Papers.arxiv_2011_04110.iterBracket_y_x_bracket_y_eq_zero_of_thin`,
  `Papers.arxiv_2011_04110.odd_secondDiamondDegree`,
  `Papers.arxiv_2011_04110.bracket_bracket_secondDiamondPredElem_y_y`,
  `Papers.arxiv_2011_04110.finrank_graded_succ_secondDiamondDegree_eq_one`,
  `Papers.arxiv_2011_04110.bracket_bracket_secondDiamondPredElem_x_y`,
  `Papers.arxiv_2011_04110.secondDiamondHalf_ne_zero`, and
  `Papers.arxiv_2011_04110.exists_standardThinBasis_bracket_v_xx_eq_zero`: structure of the
  second diamond $L_k = \mathrm{span}\{[v, x], [v, y]\}$ for $v = [y x^{k-2}]$ and $k > 3$.
* `Papers.arxiv_2011_04110.secondDiamondChainLength`,
  `Papers.arxiv_2011_04110.half_pred_secondDiamondDegree_le_chainLength`,
  `Papers.arxiv_2011_04110.secondDiamond_choose_rec`, and
  `Papers.arxiv_2011_04110.secondDiamondChainLength_le_succ`: the chain length $h$, its lower
  and upper bounds $(k - 1)/2 \le h \le k + 1$, and its binomial recurrence.
* `Papers.arxiv_2011_04110.second_diamond_degree_cases` and
  `Papers.arxiv_2011_04110.second_diamond_degree_char_two`: classification of the second diamond
  degree $k \in \{3, 5, p^e, 2p^e - 1\}$ (and $k \in \{3, 2^e - 1\}$ in characteristic $2$).

## Source correspondence

Formalizes Section 4 (, lines 615–808) of
`Chain_lengths.tex` (`arXiv:2011.04110v1`):

* Equations `\eqref{eq:yx..y}` and `\eqref{eq:yx..}`: `IsStandardThinBasis`,
  `exists_standardThinBasis`, `iterBracket_y_x_bracket_y_eq_zero_of_thin`, `secondDiamondPredElem`,
  `odd_secondDiamondDegree`.
* Equations `\eqref{eq:diamond_vyy}`, `\eqref{eq:diamond}`, and `\eqref{eq:vxx}`:
  `bracket_bracket_secondDiamondPredElem_y_y`, `finrank_graded_succ_secondDiamondDegree_eq_one`,
  `bracket_bracket_secondDiamondPredElem_x_y`, `secondDiamondHalf_ne_zero`,
  `exists_standardThinBasis_bracket_v_xx_eq_zero`.
* Equations `\eqref{eq:vyx^iy}`, `\eqref{eq:vyx..y}`, and `\eqref{eq:binom_k}`:
  `secondDiamondChainLength`, `half_pred_secondDiamondDegree_le_chainLength`,
  `secondDiamond_choose_rec`, `secondDiamondChainLength_le_succ`.
* `Theorem~\ref{thm:first_chain}`: `second_diamond_degree_cases`, `second_diamond_degree_char_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_04110

/-! ### Standard thin bases and setup for $k > 3$ -/

/-- A standard basis $\{x, y\}$ of $L_1$ for a thin Lie algebra with $k > 3$: $x, y \in L_1$ are
linearly independent and $y$ centralizes $L_2$. -/
@[expose] def IsStandardThinBasis (F : Type*) {L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] (ℒ : ℕ → Submodule F L) (x y : L) : Prop :=
  x ∈ ℒ 1 ∧ y ∈ ℒ 1 ∧ (∀ a b : F, a • x + b • y = 0 → a = 0 ∧ b = 0) ∧
    (∀ u ∈ ℒ 2, ⁅u, y⁆ = 0)

/-- Unfolding lemma for `IsStandardThinBasis`. -/
theorem isStandardThinBasis_def (F : Type*) {L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] (ℒ : ℕ → Submodule F L) (x y : L) :
    IsStandardThinBasis F ℒ x y ↔
      x ∈ ℒ 1 ∧ y ∈ ℒ 1 ∧ (∀ a b : F, a • x + b • y = 0 → a = 0 ∧ b = 0) ∧
        (∀ u ∈ ℒ 2, ⁅u, y⁆ = 0) :=
  Iff.rfl

private theorem finrank_span_singleton_le_one {F L : Type*} [Field F] [AddCommGroup L]
    [Module F L] (z : L) : Module.finrank F (Submodule.span F ({z} : Set L)) ≤ 1 := by
  by_cases hz : z = 0
  · subst hz; rw [Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]; exact zero_le_one
  · rw [finrank_span_singleton hz]

private theorem prime_cast_ne_zero {F : Type*} [Field F] {p q : ℕ} [CharP F p]
    (hq : q.Prime) (hpq : p ≠ q) : (q : F) ≠ 0 := by
  intro h0
  have hdvd : p ∣ q := (CharP.cast_eq_zero_iff F p q).mp h0
  rcases CharP.char_is_prime_or_zero F p with hp | rfl
  · rcases (Nat.dvd_prime hq).mp hdvd with rfl | rfl
    · exact hp.ne_one rfl
    · exact hpq rfl
  · exact absurd hdvd (by omega)

private theorem image_ad_pair_zero {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {z x y : L} (hzy : ⁅z, y⁆ = 0) :
    (LieAlgebra.ad F L z) '' ({x, y} : Set L) = {⁅z, x⁆, 0} := by
  ext w
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, LieAlgebra.ad_apply]
  constructor
  · rintro ⟨u, rfl | rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr hzy
  · rintro (rfl | rfl)
    · exact ⟨x, Or.inl rfl, rfl⟩
    · exact ⟨y, Or.inr rfl, hzy⟩

namespace IsStandardThinBasis

theorem x_mem {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} {x y : L} (h : IsStandardThinBasis F ℒ x y) : x ∈ ℒ 1 := h.1

theorem y_mem {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} {x y : L} (h : IsStandardThinBasis F ℒ x y) : y ∈ ℒ 1 := h.2.1

theorem linearIndependent_pair {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} {x y : L} (h : IsStandardThinBasis F ℒ x y) :
    ∀ a b : F, a • x + b • y = 0 → a = 0 ∧ b = 0 := h.2.2.1

theorem centralizes_two {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} {x y : L} (h : IsStandardThinBasis F ℒ x y) :
    ∀ u ∈ ℒ 2, ⁅u, y⁆ = 0 := h.2.2.2

theorem x_ne_zero {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} {x y : L} (h : IsStandardThinBasis F ℒ x y) : x ≠ 0 := fun hx0 ↦
  one_ne_zero (h.linearIndependent_pair 1 0 (by simp [hx0])).1

theorem y_ne_zero {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} {x y : L} (h : IsStandardThinBasis F ℒ x y) : y ≠ 0 := fun hy0 ↦
  one_ne_zero (h.linearIndependent_pair 0 1 (by simp [hy0])).2

theorem span_eq_graded_one {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} {x y : L} (h : IsStandardThinBasis F ℒ x y)
    (h1 : Module.finrank F (ℒ 1) = 2) : Submodule.span F ({x, y} : Set L) = ℒ 1 := by
  have hfin1 : FiniteDimensional F (ℒ 1) := FiniteDimensional.of_finrank_pos (by omega)
  have hli : LinearIndependent F ![x, y] := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    rw [Fin.sum_univ_two] at hc
    obtain ⟨hc0, hc1⟩ := h.linearIndependent_pair (c 0) (c 1) hc
    fin_cases i <;> assumption
  have hrange : Set.range ![x, y] = {x, y} := by ext z; simp [or_comm]
  have hfin_span : Module.finrank F (Submodule.span F ({x, y} : Set L)) = 2 := by
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  have hle : Submodule.span F ({x, y} : Set L) ≤ ℒ 1 := Submodule.span_le.mpr fun z hz ↦ by
    rcases hz with rfl | rfl
    · exact h.x_mem
    · exact h.y_mem
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hfin_span, h1])

theorem add_smul_right {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} {x y : L} (h : IsStandardThinBasis F ℒ x y) (α : F) :
    IsStandardThinBasis F ℒ (x + α • y) y := by
  refine ⟨Submodule.add_mem _ h.x_mem (Submodule.smul_mem _ α h.y_mem), h.y_mem, ?_,
    h.centralizes_two⟩
  intro a b hab
  have hab' : a • x + (a * α + b) • y = 0 := by
    calc a • x + (a * α + b) • y
        = a • (x + α • y) + b • y := by rw [smul_add, smul_smul, add_smul, add_assoc]
      _ = 0 := hab
  obtain ⟨ha, hb'⟩ := h.linearIndependent_pair a (a * α + b) hab'
  refine ⟨ha, ?_⟩
  rw [ha, zero_mul, zero_add] at hb'
  exact hb'

end IsStandardThinBasis

/-- Every thin Lie algebra with second diamond degree $k > 3$ admits a standard thin basis
$\{x, y\}$ of $L_1$ with $[L_2, y] = 0$. -/
theorem exists_standardThinBasis {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hthin : IsThinLieAlgebra F ℒ) (hk3 : 3 < secondDiamondDegree F ℒ) :
    ∃ x y : L, IsStandardThinBasis F ℒ x y := by
  rcases (isThinLieAlgebra_def F ℒ).mp hthin with ⟨h0, hinf, hgen, h1, _, _⟩
  have hspan := bracket_span_eq_succ_of_lieSpan_eq_top hgen
  have h2 : Module.finrank F (ℒ 2) = 1 := finrank_graded_two_eq_one h0 hinf h1 hspan
  have h3 : Module.finrank F (ℒ 3) = 1 := (secondDiamondDegree_spec hthin).2.2 3 (by omega) hk3
  obtain ⟨x, y, hx, hy, _, hcent, _, hind⟩ :=
    exists_twoStepCentralizer_basis h1 h2 h3 (hspan 2 (by omega))
  exact ⟨x, y, hx, hy, hind, hcent⟩

private theorem iterBracket_y_x_mem_derivedSeries_one {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] (x y : L) (n : ℕ) :
    iterBracket F y x (n + 1) ∈ LieAlgebra.derivedSeries F L 1 := by
  induction n with
  | zero =>
    rw [iterBracket_one]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) (LieSubmodule.mem_top x)
  | succ n ih =>
    rw [iterBracket_succ, ← lie_skew]
    exact Submodule.neg_mem _ ((LieAlgebra.derivedSeries F L 1).lie_mem ih)

/-- Vanishing of initial right brackets with $y$ in a thin Lie algebra with $L / L^k$ metabelian:
$[y x^i y] = 0$ for all $i < k - 2$. -/
theorem iterBracket_y_x_bracket_y_eq_zero_of_thin {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hthin : IsThinLieAlgebra F ℒ)
    (hmet : IsQuotientLCSMetabelian F L (secondDiamondDegree F ℒ))
    {x y : L} (hbasis : IsStandardThinBasis F ℒ x y) :
    ∀ i < secondDiamondDegree F ℒ - 2, ⁅iterBracket F y x i, y⁆ = 0 := by
  have h0 : ℒ 0 = ⊥ := ((isThinLieAlgebra_def F ℒ).mp hthin).1
  have hlcs : LieAlgebra.derivedSeries F L 2 ≤
      LieModule.lowerCentralSeries F L L (secondDiamondDegree F ℒ - 1) :=
    (isQuotientLCSMetabelian_def F L (secondDiamondDegree F ℒ)).mp hmet
  intro i
  induction i with
  | zero => intro _; rw [iterBracket_zero, lie_self]
  | succ m ih =>
    cases m with
    | zero =>
      intro _; rw [iterBracket_one]
      refine hbasis.centralizes_two ⁅y, x⁆ ?_
      simpa using SetLike.GradedBracket.bracket_mem hbasis.y_mem hbasis.x_mem
    | succ r =>
      intro hlt
      let w := iterBracket F y x (r + 1)
      have hjac : ⁅⁅w, x⁆, y⁆ = ⁅w, ⁅x, y⁆⁆ + ⁅⁅w, y⁆, x⁆ := by
        calc ⁅⁅w, x⁆, y⁆
            = ⁅w, ⁅x, y⁆⁆ - ⁅x, ⁅w, y⁆⁆ := eq_sub_of_add_eq (leibniz_lie w x y).symm
          _ = ⁅w, ⁅x, y⁆⁆ + ⁅⁅w, y⁆, x⁆ := by rw [← lie_skew x ⁅w, y⁆, sub_neg_eq_add]
      have hwy0 : ⁅w, y⁆ = 0 := ih (by omega)
      have hbr_der2 : ⁅w, ⁅x, y⁆⁆ ∈ LieAlgebra.derivedSeries F L 2 :=
        LieSubmodule.lie_mem_lie (iterBracket_y_x_mem_derivedSeries_one x y r)
          (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y))
      have hbr_deg : ⁅w, ⁅x, y⁆⁆ ∈ ℒ (r + 4) := by
        have hw_deg : w ∈ ℒ (r + 2) := by
          have hm := iterBracket_mem_graded hbasis.y_mem hbasis.x_mem (n := r + 1)
          rwa [show 1 + (r + 1) = r + 2 by omega] at hm
        have hxy_deg : ⁅x, y⁆ ∈ ℒ 2 := by
          simpa using SetLike.GradedBracket.bracket_mem hbasis.x_mem hbasis.y_mem
        simpa [Nat.add_assoc] using SetLike.GradedBracket.bracket_mem hw_deg hxy_deg
      have hbr0 : ⁅w, ⁅x, y⁆⁆ = 0 :=
        graded_disjoint_lowerCentralSeries h0 (by omega : 1 ≤ r + 4)
          (by omega : r + 4 < secondDiamondDegree F ℒ) hbr_deg (hlcs hbr_der2)
      rw [iterBracket_succ]; change ⁅⁅w, x⁆, y⁆ = 0; rw [hjac, hbr0, hwy0, zero_lie, add_zero]

/-- The homogeneous element $v = [y x^{k-2}] \in L_{k-1}$ immediately preceding the second
diamond $L_k$. -/
@[expose] noncomputable def secondDiamondPredElem (F : Type*) {L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] (ℒ : ℕ → Submodule F L) (x y : L) : L :=
  iterBracket F y x (secondDiamondDegree F ℒ - 2)

/-- Unfolding lemma for `secondDiamondPredElem`. -/
theorem secondDiamondPredElem_def (F : Type*) {L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] (ℒ : ℕ → Submodule F L) (x y : L) :
    secondDiamondPredElem F ℒ x y = iterBracket F y x (secondDiamondDegree F ℒ - 2) := rfl

/-- The element $v = [y x^{k-2}]$ lies in $L_{k-1}$. -/
theorem secondDiamondPredElem_mem_graded {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hthin : IsThinLieAlgebra F ℒ) {x y : L} (hbasis : IsStandardThinBasis F ℒ x y) :
    secondDiamondPredElem F ℒ x y ∈ ℒ (secondDiamondDegree F ℒ - 1) := by
  have hk3 : 3 ≤ secondDiamondDegree F ℒ := (secondDiamondDegree_spec hthin).1
  have hmem := iterBracket_mem_graded hbasis.y_mem hbasis.x_mem (n := secondDiamondDegree F ℒ - 2)
  rwa [show 1 + (secondDiamondDegree F ℒ - 2) = secondDiamondDegree F ℒ - 1 by omega] at hmem

private theorem bracket_secondDiamondPredElem_x_mem {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hthin : IsThinLieAlgebra F ℒ) {x y : L} (hbasis : IsStandardThinBasis F ℒ x y) :
    ⁅secondDiamondPredElem F ℒ x y, x⁆ ∈ ℒ (secondDiamondDegree F ℒ) := by
  have hk3 : 3 ≤ secondDiamondDegree F ℒ := (secondDiamondDegree_spec hthin).1
  simpa [show secondDiamondDegree F ℒ - 1 + 1 = secondDiamondDegree F ℒ by omega] using
    SetLike.GradedBracket.bracket_mem (secondDiamondPredElem_mem_graded hthin hbasis) hbasis.x_mem

private theorem bracket_secondDiamondPredElem_y_mem {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hthin : IsThinLieAlgebra F ℒ) {x y : L} (hbasis : IsStandardThinBasis F ℒ x y) :
    ⁅secondDiamondPredElem F ℒ x y, y⁆ ∈ ℒ (secondDiamondDegree F ℒ) := by
  have hk3 : 3 ≤ secondDiamondDegree F ℒ := (secondDiamondDegree_spec hthin).1
  simpa [show secondDiamondDegree F ℒ - 1 + 1 = secondDiamondDegree F ℒ by omega] using
    SetLike.GradedBracket.bracket_mem (secondDiamondPredElem_mem_graded hthin hbasis) hbasis.y_mem

private theorem iterBracket_y_x_ne_zero_of_le {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hthin : IsThinLieAlgebra F ℒ)
    (hmet : IsQuotientLCSMetabelian F L (secondDiamondDegree F ℒ))
    {x y : L} (hbasis : IsStandardThinBasis F ℒ x y) :
    ∀ d ≤ secondDiamondDegree F ℒ - 2, iterBracket F y x d ≠ 0 := by
  rcases (isThinLieAlgebra_def F ℒ).mp hthin with ⟨h0, hinf, hgen, h1, hcov, _⟩
  have hspan1 := hbasis.span_eq_graded_one h1
  have hspan_all := bracket_span_eq_succ_of_lieSpan_eq_top hgen
  have hfin1 : FiniteDimensional F (ℒ 1) := FiniteDimensional.of_finrank_pos (by omega)
  intro d
  induction d with
  | zero => intro _; rw [iterBracket_zero]; exact hbasis.y_ne_zero
  | succ m ih =>
    intro hle
    have hm_ne := ih (by omega)
    have hm_lt : m < secondDiamondDegree F ℒ - 2 := by omega
    have hm_mem : iterBracket F y x m ∈ ℒ (m + 1) := by
      simpa [Nat.add_comm] using iterBracket_mem_graded hbasis.y_mem hbasis.x_mem (n := m)
    have hmap := hcov (m + 1) (by omega) (iterBracket F y x m) hm_mem hm_ne
    have hmy0 := iterBracket_y_x_bracket_y_eq_zero_of_thin hthin hmet hbasis m hm_lt
    rw [← hspan1, Submodule.map_span, image_ad_pair_zero hmy0, ← iterBracket_succ,
      Set.pair_comm, Submodule.span_insert_zero] at hmap
    have hpos_next : 0 < Module.finrank F (ℒ (m + 2)) :=
      finrank_graded_pos_of_bracket_span h0 hinf hfin1 hspan_all (m + 2) (by omega)
    intro h0_next
    rw [h0_next, Submodule.span_singleton_eq_bot.mpr rfl] at hmap
    rw [← hmap, finrank_bot] at hpos_next; omega

/-- For $k > 3$, the element $v = [y x^{k-2}]$ is nonzero. -/
theorem secondDiamondPredElem_ne_zero {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hthin : IsThinLieAlgebra F ℒ)
    (hmet : IsQuotientLCSMetabelian F L (secondDiamondDegree F ℒ))
    {x y : L} (hbasis : IsStandardThinBasis F ℒ x y) :
    secondDiamondPredElem F ℒ x y ≠ 0 :=
  iterBracket_y_x_ne_zero_of_le hthin hmet hbasis (secondDiamondDegree F ℒ - 2) le_rfl

/-- For $k > 3$, the brackets $[v, x]$ and $[v, y]$ span the second diamond $L_k$. -/
theorem span_bracket_secondDiamondPredElem_eq {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hthin : IsThinLieAlgebra F ℒ)
    (hmet : IsQuotientLCSMetabelian F L (secondDiamondDegree F ℒ))
    (hk3 : 3 < secondDiamondDegree F ℒ) {x y : L} (hbasis : IsStandardThinBasis F ℒ x y) :
    Submodule.span F
        ({⁅secondDiamondPredElem F ℒ x y, x⁆, ⁅secondDiamondPredElem F ℒ x y, y⁆} : Set L) =
      ℒ (secondDiamondDegree F ℒ) := by
  rcases (isThinLieAlgebra_def F ℒ).mp hthin with ⟨_, _, _, h1, hcov, _⟩
  let v := secondDiamondPredElem F ℒ x y
  have hmap := hcov (secondDiamondDegree F ℒ - 1) (by omega) v
    (secondDiamondPredElem_mem_graded hthin hbasis)
    (secondDiamondPredElem_ne_zero hthin hmet hbasis)
  rw [show secondDiamondDegree F ℒ - 1 + 1 = secondDiamondDegree F ℒ by omega,
    ← hbasis.span_eq_graded_one h1, Submodule.map_span] at hmap
  have himg : (LieAlgebra.ad F L v) '' ({x, y} : Set L) = {⁅v, x⁆, ⁅v, y⁆} := by
    ext z; simp [LieAlgebra.ad_apply]
  rwa [himg] at hmap

/-- For $k > 3$, the brackets $[v, x]$ and $[v, y]$ are linearly independent in $L_k$. -/
theorem linearIndependent_bracket_secondDiamondPredElem {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hthin : IsThinLieAlgebra F ℒ)
    (hmet : IsQuotientLCSMetabelian F L (secondDiamondDegree F ℒ))
    (hk3 : 3 < secondDiamondDegree F ℒ) {x y : L} (hbasis : IsStandardThinBasis F ℒ x y) :
    ∀ a b : F,
      a • ⁅secondDiamondPredElem F ℒ x y, x⁆ + b • ⁅secondDiamondPredElem F ℒ x y, y⁆ = 0 →
        a = 0 ∧ b = 0 := by
  let v := secondDiamondPredElem F ℒ x y
  have hspan := span_bracket_secondDiamondPredElem_eq hthin hmet hk3 hbasis
  have hdia : Module.finrank F (ℒ (secondDiamondDegree F ℒ)) = 2 :=
    (isDiamond_def ℒ (secondDiamondDegree F ℒ)).mp (secondDiamondDegree_spec hthin).2.1
  intro a b hab
  by_cases ha : a = 0
  · refine ⟨ha, ?_⟩
    rw [ha, zero_smul, zero_add] at hab
    by_contra hb
    have hvy0 : ⁅v, y⁆ = 0 := (smul_eq_zero.mp hab).resolve_left hb
    rw [hvy0, Set.pair_comm, Submodule.span_insert_zero] at hspan
    have hle1 : Module.finrank F (ℒ (secondDiamondDegree F ℒ)) ≤ 1 := by
      rw [← hspan]; exact finrank_span_singleton_le_one _
    omega
  · exfalso
    have hvx_eq : ⁅v, x⁆ = (-a⁻¹ * b) • ⁅v, y⁆ := by
      have hax : a • ⁅v, x⁆ = -(b • ⁅v, y⁆) := eq_neg_of_add_eq_zero_left hab
      calc ⁅v, x⁆ = a⁻¹ • (a • ⁅v, x⁆) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
        _ = a⁻¹ • (-(b • ⁅v, y⁆)) := by rw [hax]
        _ = (-a⁻¹ * b) • ⁅v, y⁆ := by rw [smul_neg, smul_smul, ← neg_smul, ← neg_mul]
    have hsub : Submodule.span F ({⁅v, x⁆, ⁅v, y⁆} : Set L) ≤
        Submodule.span F ({⁅v, y⁆} : Set L) := Submodule.span_le.mpr fun z hz ↦ by
      rcases hz with rfl | rfl
      · rw [hvx_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      · exact Submodule.subset_span (Set.mem_singleton _)
    rw [hspan] at hsub
    have hle1 : Module.finrank F (ℒ (secondDiamondDegree F ℒ)) ≤ 1 :=
      (Submodule.finrank_mono hsub).trans (finrank_span_singleton_le_one _)
    omega

/-- For $k > 3$, $[v, y] \neq 0$. -/
theorem bracket_secondDiamondPredElem_y_ne_zero {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hthin : IsThinLieAlgebra F ℒ)
    (hmet : IsQuotientLCSMetabelian F L (secondDiamondDegree F ℒ))
    (hk3 : 3 < secondDiamondDegree F ℒ) {x y : L} (hbasis : IsStandardThinBasis F ℒ x y) :
    ⁅secondDiamondPredElem F ℒ x y, y⁆ ≠ 0 := fun h0 ↦
  one_ne_zero
    (linearIndependent_bracket_secondDiamondPredElem hthin hmet hk3 hbasis 0 1 (by simp [h0])).2

/-- For $k > 3$, $[v, x] \neq 0$. -/
theorem bracket_secondDiamondPredElem_x_ne_zero {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hthin : IsThinLieAlgebra F ℒ)
    (hmet : IsQuotientLCSMetabelian F L (secondDiamondDegree F ℒ))
    (hk3 : 3 < secondDiamondDegree F ℒ) {x y : L} (hbasis : IsStandardThinBasis F ℒ x y) :
    ⁅secondDiamondPredElem F ℒ x y, x⁆ ≠ 0 := fun h0 ↦
  one_ne_zero
    (linearIndependent_bracket_secondDiamondPredElem hthin hmet hk3 hbasis 1 0 (by simp [h0])).1

/-- The degree $k$ of the second diamond of a thin Lie algebra with $L / L^k$ metabelian is odd. -/
theorem odd_secondDiamondDegree {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hthin : IsThinLieAlgebra F ℒ)
    (hmet : IsQuotientLCSMetabelian F L (secondDiamondDegree F ℒ)) :
    Odd (secondDiamondDegree F ℒ) := by
  by_contra hnotodd
  rw [Nat.not_odd_iff_even] at hnotodd
  obtain ⟨n, hn⟩ := hnotodd
  have hk3 : 3 ≤ secondDiamondDegree F ℒ := (secondDiamondDegree_spec hthin).1
  have hk_gt3 : 3 < secondDiamondDegree F ℒ := by omega
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨x, y, hbasis⟩ := exists_standardThinBasis hthin hk_gt3
  let u := iterBracket F y x m
  have hself : ⁅u, iterBracket F y x m⁆ = 0 := lie_self u
  rw [generalized_jacobi u y x m, Finset.sum_range_succ] at hself
  have hprev : ∑ i ∈ Finset.range m,
      ((-1 : F) ^ i * (m.choose i : F)) • iterBracket F ⁅iterBracket F u x i, y⁆ x (m - i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [← iterBracket_add,
      iterBracket_y_x_bracket_y_eq_zero_of_thin hthin hmet hbasis (m + i) (by omega),
      iterBracket_zero_left, smul_zero]
  rw [hprev, zero_add, Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self,
    iterBracket_zero] at hself
  have hlast : iterBracket F u x m = secondDiamondPredElem F ℒ x y := by
    rw [secondDiamondPredElem_def, ← iterBracket_add,
      show m + m = secondDiamondDegree F ℒ - 2 by omega]
  rw [hlast] at hself
  have hm_ne : ((-1 : F) ^ m) ≠ 0 := pow_ne_zero m (neg_ne_zero.mpr one_ne_zero)
  have hvy0 : ⁅secondDiamondPredElem F ℒ x y, y⁆ = 0 :=
    (smul_eq_zero.mp hself).resolve_left hm_ne
  exact bracket_secondDiamondPredElem_y_ne_zero hthin hmet hk_gt3 hbasis hvy0

/-- For $k > 3$, $[v, y, y] = 0$. -/
theorem bracket_bracket_secondDiamondPredElem_y_y {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hthin : IsThinLieAlgebra F ℒ)
    (hmet : IsQuotientLCSMetabelian F L (secondDiamondDegree F ℒ))
    (hk3 : 3 < secondDiamondDegree F ℒ) {x y : L} (hbasis : IsStandardThinBasis F ℒ x y) :
    ⁅⁅secondDiamondPredElem F ℒ x y, y⁆, y⁆ = 0 := by
  let u := iterBracket F y x (secondDiamondDegree F ℒ - 3)
  have hu_x : ⁅u, x⁆ = secondDiamondPredElem F ℒ x y := by
    rw [secondDiamondPredElem_def,
      show secondDiamondDegree F ℒ - 2 = (secondDiamondDegree F ℒ - 3) + 1 by omega,
      iterBracket_succ (R := F)]
  have hu_y : ⁅u, y⁆ = 0 :=
    iterBracket_y_x_bracket_y_eq_zero_of_thin hthin hmet hbasis
      (secondDiamondDegree F ℒ - 3) (by omega)
  have hxyy : iterBracket F x y 2 = 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iterBracket_succ, iterBracket_one]
    have hxy_mem : ⁅x, y⁆ ∈ ℒ 2 :=
      SetLike.GradedBracket.bracket_mem hbasis.x_mem hbasis.y_mem
    exact ((isStandardThinBasis_def F ℒ x y).mp hbasis).2.2.2 ⁅x, y⁆ hxy_mem
  have hjac := generalized_jacobi (R := F) u x y 2
  rw [hxyy, lie_zero, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero] at hjac
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_smul, iterBracket_zero,
    hu_x, iterBracket_succ, hu_y, zero_lie, iterBracket_zero_left, smul_zero, add_zero,
    zero_add] at hjac
  exact hjac.symm

/-- For $k > 3$, $\dim L_{k+1} = 1$, spanned by $[v, y, x] \neq 0$. -/
theorem finrank_graded_succ_secondDiamondDegree_eq_one {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hthin : IsThinLieAlgebra F ℒ)
    (hmet : IsQuotientLCSMetabelian F L (secondDiamondDegree F ℒ))
    (hk3 : 3 < secondDiamondDegree F ℒ) :
    Module.finrank F (ℒ (secondDiamondDegree F ℒ + 1)) = 1 := by
  obtain ⟨x, y, hbasis⟩ := exists_standardThinBasis hthin hk3
  rcases (isThinLieAlgebra_def F ℒ).mp hthin with ⟨h0, hinf, hgen, h1, hcov, _⟩
  let v := secondDiamondPredElem F ℒ x y
  have hmap := hcov (secondDiamondDegree F ℒ) (by omega) ⁅v, y⁆
    (bracket_secondDiamondPredElem_y_mem hthin hbasis)
    (bracket_secondDiamondPredElem_y_ne_zero hthin hmet hk3 hbasis)
  have hvyy := bracket_bracket_secondDiamondPredElem_y_y hthin hmet hk3 hbasis
  rw [← hbasis.span_eq_graded_one h1, Submodule.map_span, image_ad_pair_zero hvyy,
    Set.pair_comm, Submodule.span_insert_zero] at hmap
  have hle1 : Module.finrank F (ℒ (secondDiamondDegree F ℒ + 1)) ≤ 1 := by
    rw [← hmap]; exact finrank_span_singleton_le_one _
  have hfin1 : FiniteDimensional F (ℒ 1) := FiniteDimensional.of_finrank_pos (by omega)
  have hpos := finrank_graded_pos_of_bracket_span h0 hinf hfin1
    (bracket_span_eq_succ_of_lieSpan_eq_top hgen) (secondDiamondDegree F ℒ + 1) (by omega)
  omega

/-- For $k > 3$, $[v, y, x] \neq 0$ and $\mathrm{span}\{[v, y, x]\} = L_{k+1}$. -/
theorem span_bracket_bracket_secondDiamondPredElem_y_x_eq {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hthin : IsThinLieAlgebra F ℒ)
    (hmet : IsQuotientLCSMetabelian F L (secondDiamondDegree F ℒ))
    (hk3 : 3 < secondDiamondDegree F ℒ) {x y : L} (hbasis : IsStandardThinBasis F ℒ x y) :
    ⁅⁅secondDiamondPredElem F ℒ x y, y⁆, x⁆ ≠ 0 ∧
      Submodule.span F ({⁅⁅secondDiamondPredElem F ℒ x y, y⁆, x⁆} : Set L) =
        ℒ (secondDiamondDegree F ℒ + 1) := by
  let v := secondDiamondPredElem F ℒ x y
  have hdim := finrank_graded_succ_secondDiamondDegree_eq_one hthin hmet hk3
  have hmem : ⁅⁅v, y⁆, x⁆ ∈ ℒ (secondDiamondDegree F ℒ + 1) :=
    SetLike.GradedBracket.bracket_mem
      (bracket_secondDiamondPredElem_y_mem hthin hbasis) hbasis.x_mem
  have hne : ⁅⁅v, y⁆, x⁆ ≠ 0 := by
    rcases (isThinLieAlgebra_def F ℒ).mp hthin with ⟨_, _, _, h1, hcov, _⟩
    have hmap := hcov (secondDiamondDegree F ℒ) (by omega) ⁅v, y⁆
      (bracket_secondDiamondPredElem_y_mem hthin hbasis)
      (bracket_secondDiamondPredElem_y_ne_zero hthin hmet hk3 hbasis)
    have hvyy := bracket_bracket_secondDiamondPredElem_y_y hthin hmet hk3 hbasis
    rw [← hbasis.span_eq_graded_one h1, Submodule.map_span, image_ad_pair_zero hvyy,
      Set.pair_comm, Submodule.span_insert_zero] at hmap
    intro h0
    rw [h0, Submodule.span_singleton_eq_bot.mpr rfl] at hmap
    rw [← hmap, finrank_bot] at hdim; omega
  exact ⟨hne, (_root_.eq_span_singleton_of_mem_of_finrank_eq_one hdim hmem hne).symm⟩

/-- For $k > 3$, $[v, x, x]$ is a scalar multiple of $[v, y, x]$. -/
theorem bracket_bracket_secondDiamondPredElem_x_x_mem_span {F L : Type*} [Field F]
    [LieRing L] [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hthin : IsThinLieAlgebra F ℒ)
    (hmet : IsQuotientLCSMetabelian F L (secondDiamondDegree F ℒ))
    (hk3 : 3 < secondDiamondDegree F ℒ) {x y : L} (hbasis : IsStandardThinBasis F ℒ x y) :
    ∃ c : F, ⁅⁅secondDiamondPredElem F ℒ x y, x⁆, x⁆ =
      c • ⁅⁅secondDiamondPredElem F ℒ x y, y⁆, x⁆ := by
  have hspan_k1 := (span_bracket_bracket_secondDiamondPredElem_y_x_eq hthin hmet hk3 hbasis).2
  have hvxx_mem : ⁅⁅secondDiamondPredElem F ℒ x y, x⁆, x⁆ ∈
      ℒ (secondDiamondDegree F ℒ + 1) :=
    SetLike.GradedBracket.bracket_mem
      (bracket_secondDiamondPredElem_x_mem hthin hbasis) hbasis.x_mem
  rw [← hspan_k1, Submodule.mem_span_singleton] at hvxx_mem
  obtain ⟨c, hc⟩ := hvxx_mem
  exact ⟨c, hc.symm⟩

/-- Relation at the second diamond: $[v, x, y] = \frac{k - 1}{2} [v, y, x]$. -/
theorem bracket_bracket_secondDiamondPredElem_x_y {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hthin : IsThinLieAlgebra F ℒ)
    (hmet : IsQuotientLCSMetabelian F L (secondDiamondDegree F ℒ))
    (hk3 : 3 < secondDiamondDegree F ℒ) {x y : L} (hbasis : IsStandardThinBasis F ℒ x y) :
    ⁅⁅secondDiamondPredElem F ℒ x y, x⁆, y⁆ =
      (((secondDiamondDegree F ℒ - 1) / 2 : ℕ) : F) •
        ⁅⁅secondDiamondPredElem F ℒ x y, y⁆, x⁆ := by
  obtain ⟨m, hm⟩ := odd_secondDiamondDegree hthin hmet
  have hm_eq : (secondDiamondDegree F ℒ - 1) / 2 = m := by omega
  rw [hm_eq]
  let u := iterBracket F y x m
  have hself : ⁅u, iterBracket F y x m⁆ = 0 := lie_self u
  rw [generalized_jacobi u y x m,
    show m + 1 = (m - 1) + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ] at hself
  have hprev : ∑ i ∈ Finset.range (m - 1),
      ((-1 : F) ^ i * (m.choose i : F)) • iterBracket F ⁅iterBracket F u x i, y⁆ x (m - i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [← iterBracket_add,
      iterBracket_y_x_bracket_y_eq_zero_of_thin hthin hmet hbasis (m + i) (by omega),
      iterBracket_zero_left, smul_zero]
  rw [hprev, zero_add] at hself
  have h1 : iterBracket F u x (m - 1) = secondDiamondPredElem F ℒ x y := by
    rw [secondDiamondPredElem_def, ← iterBracket_add,
      show m + (m - 1) = secondDiamondDegree F ℒ - 2 by omega]
  have h2 : iterBracket F u x (m - 1 + 1) = ⁅secondDiamondPredElem F ℒ x y, x⁆ := by
    rw [show m - 1 + 1 = (m - 1) + 1 from rfl, iterBracket_succ, h1]
  have hsub1 : m - (m - 1) = 1 := by omega
  have hsub2 : m - (m - 1 + 1) = 0 := by omega
  have hchoose1 : m.choose (m - 1) = m := by
    rw [← Nat.choose_symm (by omega : m - 1 ≤ m), hsub1, Nat.choose_one_right]
  have hchoose2 : m.choose (m - 1 + 1) = 1 := by
    rw [show m - 1 + 1 = m by omega, Nat.choose_self]
  rw [h1, h2, hsub1, hsub2, hchoose1, hchoose2, iterBracket_one, iterBracket_zero,
    Nat.cast_one, mul_one] at hself
  have hpow : (-1 : F) ^ (m - 1 + 1) = -((-1 : F) ^ (m - 1)) := by rw [pow_succ', neg_one_mul]
  rw [hpow, neg_smul, ← sub_eq_add_neg, sub_eq_zero, mul_smul] at hself
  exact ((isUnit_one.neg).pow _).smul_left_cancel.mp hself.symm

/-- The scalar $(k - 1) / 2$ is nonzero in the base field $F$. -/
theorem secondDiamondHalf_ne_zero {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hthin : IsThinLieAlgebra F ℒ)
    (hmet : IsQuotientLCSMetabelian F L (secondDiamondDegree F ℒ))
    (hk3 : 3 < secondDiamondDegree F ℒ) :
    (((secondDiamondDegree F ℒ - 1) / 2 : ℕ) : F) ≠ 0 := by
  intro hzero
  obtain ⟨x, y, hbasis⟩ := exists_standardThinBasis hthin hk3
  let v := secondDiamondPredElem F ℒ x y
  have hvxy : ⁅⁅v, x⁆, y⁆ = 0 := by
    rw [bracket_bracket_secondDiamondPredElem_x_y hthin hmet hk3 hbasis, hzero, zero_smul]
  have hvyy := bracket_bracket_secondDiamondPredElem_y_y hthin hmet hk3 hbasis
  obtain ⟨c, hc⟩ := bracket_bracket_secondDiamondPredElem_x_x_mem_span hthin hmet hk3 hbasis
  let z : L := ⁅v, x⁆ - c • ⁅v, y⁆
  have hz_mem : z ∈ ℒ (secondDiamondDegree F ℒ) :=
    Submodule.sub_mem _ (bracket_secondDiamondPredElem_x_mem hthin hbasis)
      (Submodule.smul_mem _ c (bracket_secondDiamondPredElem_y_mem hthin hbasis))
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hcomb : (1 : F) • ⁅v, x⁆ + (-c) • ⁅v, y⁆ = 0 := by
      rw [one_smul, neg_smul, ← sub_eq_add_neg]; exact hz0
    exact one_ne_zero
      (linearIndependent_bracket_secondDiamondPredElem hthin hmet hk3 hbasis 1 (-c) hcomb).1
  have hzx : ⁅z, x⁆ = 0 := by dsimp only [z, v]; rw [sub_lie, smul_lie, hc, sub_self]
  have hzy : ⁅z, y⁆ = 0 := by
    dsimp only [z, v]; rw [sub_lie, smul_lie, hvxy, hvyy, smul_zero, sub_zero]
  rcases (isThinLieAlgebra_def F ℒ).mp hthin with ⟨_, _, _, h1, hcov, _⟩
  have hmap := hcov (secondDiamondDegree F ℒ) (by omega) z hz_mem hz_ne
  rw [← hbasis.span_eq_graded_one h1, Submodule.map_span, image_ad_pair_zero hzy] at hmap
  have himg0 : ({⁅z, x⁆, 0} : Set L) = {0} := by simp [hzx]
  rw [himg0, Submodule.span_singleton_eq_bot.mpr rfl] at hmap
  have hdim := finrank_graded_succ_secondDiamondDegree_eq_one hthin hmet hk3
  rw [← hmap, finrank_bot] at hdim; omega

private theorem secondDiamondPredElem_add_smul_right {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hthin : IsThinLieAlgebra F ℒ)
    (hmet : IsQuotientLCSMetabelian F L (secondDiamondDegree F ℒ))
    {x y : L} (hbasis : IsStandardThinBasis F ℒ x y) (α : F) :
    secondDiamondPredElem F ℒ (x + α • y) y = secondDiamondPredElem F ℒ x y := by
  suffices H : ∀ i ≤ secondDiamondDegree F ℒ - 2,
      iterBracket F y (x + α • y) i = iterBracket F y x i from
    H (secondDiamondDegree F ℒ - 2) le_rfl
  intro i
  induction i with
  | zero => intro _; simp
  | succ m ih =>
    intro hle
    rw [iterBracket_succ, ih (by omega), lie_add, lie_smul,
      iterBracket_y_x_bracket_y_eq_zero_of_thin hthin hmet hbasis m (by omega), smul_zero, add_zero,
      iterBracket_succ]

/-- Whenever $(k + 1) / 2 \neq 0$ in $F$, we can adjust $x$ to $x' = x + \alpha y$ so that
$[v, x', x'] = 0$. -/
theorem exists_standardThinBasis_bracket_v_xx_eq_zero {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hthin : IsThinLieAlgebra F ℒ)
    (hmet : IsQuotientLCSMetabelian F L (secondDiamondDegree F ℒ))
    (hk3 : 3 < secondDiamondDegree F ℒ)
    (hhalf_succ : (((secondDiamondDegree F ℒ + 1) / 2 : ℕ) : F) ≠ 0) :
    ∃ x' y : L, IsStandardThinBasis F ℒ x' y ∧
      ⁅⁅secondDiamondPredElem F ℒ x' y, x'⁆, x'⁆ = 0 := by
  obtain ⟨x, y, hbasis⟩ := exists_standardThinBasis hthin hk3
  let v := secondDiamondPredElem F ℒ x y
  obtain ⟨c, hc⟩ := bracket_bracket_secondDiamondPredElem_x_x_mem_span hthin hmet hk3 hbasis
  let s : F := (((secondDiamondDegree F ℒ + 1) / 2 : ℕ) : F)
  let α : F := -c * s⁻¹
  refine ⟨x + α • y, y, hbasis.add_smul_right α, ?_⟩
  rw [secondDiamondPredElem_add_smul_right hthin hmet hbasis α]
  change ⁅⁅v, x + α • y⁆, x + α • y⁆ = 0
  have hvxy := bracket_bracket_secondDiamondPredElem_x_y hthin hmet hk3 hbasis
  have hvyy := bracket_bracket_secondDiamondPredElem_y_y hthin hmet hk3 hbasis
  have hs_eq : (((secondDiamondDegree F ℒ - 1) / 2 : ℕ) : F) + 1 = s := by
    obtain ⟨m, hm⟩ := odd_secondDiamondDegree hthin hmet
    have h1 : (secondDiamondDegree F ℒ - 1) / 2 = m := by omega
    have h2 : (secondDiamondDegree F ℒ + 1) / 2 = m + 1 := by omega
    simp only [s, h1, h2, Nat.cast_add, Nat.cast_one]
  calc ⁅⁅v, x + α • y⁆, x + α • y⁆
      = ⁅⁅v, x⁆, x⁆ + α • ⁅⁅v, x⁆, y⁆ + α • ⁅⁅v, y⁆, x⁆ + α • (α • ⁅⁅v, y⁆, y⁆) := by
        simp only [lie_add, add_lie, lie_smul, smul_lie, smul_add, add_assoc, add_left_comm]
    _ = (c + α * s) • ⁅⁅v, y⁆, x⁆ := by
        dsimp only [v]
        rw [hc, hvxy, hvyy, smul_zero, smul_zero, add_zero, ← smul_assoc, smul_eq_mul,
          add_assoc, ← add_smul, ← add_smul]
        exact congrArg (· • ⁅⁅secondDiamondPredElem F ℒ x y, y⁆, x⁆) (by rw [← hs_eq]; ring)
    _ = 0 := by
        have hzero : c + α * s = 0 := by
          simp only [α]
          calc c + -c * s⁻¹ * s = c + -c * (s⁻¹ * s) := by ring
            _ = c + -c * 1 := by rw [inv_mul_cancel₀ hhalf_succ]
            _ = 0 := by ring
        rw [hzero, zero_smul]

/-! ### The chain length $h$ and classification of $k$ -/

/-- The chain length $h \in \mathbb{N} \cup \{\infty\}$ measuring the first homogeneous component
$L_{k+h-1}$ past $L_k$ not centralized by $y$: the least $h \ge 2$ such that
$[v y x^{h-1} y] \neq 0$, or $\top$ if $[v y x^i y] = 0$ for all $i > 0$. -/
@[expose] noncomputable def secondDiamondChainLength (F : Type*) {L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] (v x y : L) : WithTop ℕ := by
  classical
  exact if ∃ i : ℕ, 0 < i ∧ ⁅iterBracket F ⁅v, y⁆ x i, y⁆ ≠ 0 then
    ((sInf { m : ℕ | 2 ≤ m ∧ ⁅iterBracket F ⁅v, y⁆ x (m - 1), y⁆ ≠ 0 } : ℕ) : WithTop ℕ)
  else
    ⊤

/-- Unfolding lemma for `secondDiamondChainLength`. -/
theorem secondDiamondChainLength_def (F : Type*) {L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] (v x y : L) :
    secondDiamondChainLength F v x y =
      @ite _ (∃ i : ℕ, 0 < i ∧ ⁅iterBracket F ⁅v, y⁆ x i, y⁆ ≠ 0)
        (Classical.propDecidable _)
        ((sInf { m : ℕ | 2 ≤ m ∧ ⁅iterBracket F ⁅v, y⁆ x (m - 1), y⁆ ≠ 0 } : ℕ) : WithTop ℕ)
        ⊤ := by
  classical
  rfl

/-- Characterization of when `secondDiamondChainLength F v x y = ⊤`. -/
theorem secondDiamondChainLength_eq_top_iff {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {v x y : L} :
    secondDiamondChainLength F v x y = ⊤ ↔
      ∀ i : ℕ, 0 < i → ⁅iterBracket F ⁅v, y⁆ x i, y⁆ = 0 := by
  rw [secondDiamondChainLength_def]
  split_ifs with hex
  · constructor
    · intro htop
      exact absurd htop WithTop.coe_ne_top
    · intro hall
      obtain ⟨i, hi, hne⟩ := hex
      exact absurd (hall i hi) hne
  · push Not at hex
    exact ⟨fun _ ↦ hex, fun _ ↦ rfl⟩

/-- Characterization of when `secondDiamondChainLength F v x y = (h : WithTop ℕ)`. -/
theorem secondDiamondChainLength_eq_coe_iff {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {v x y : L} {h : ℕ} :
    secondDiamondChainLength F v x y = (h : WithTop ℕ) ↔
      2 ≤ h ∧ (∀ i : ℕ, 0 < i → i < h - 1 → ⁅iterBracket F ⁅v, y⁆ x i, y⁆ = 0) ∧
        ⁅iterBracket F ⁅v, y⁆ x (h - 1), y⁆ ≠ 0 := by
  rw [secondDiamondChainLength_def]
  let S : Set ℕ := { m : ℕ | 2 ≤ m ∧ ⁅iterBracket F ⁅v, y⁆ x (m - 1), y⁆ ≠ 0 }
  split_ifs with hex
  · rw [Nat.cast_inj]
    constructor
    · rintro rfl
      obtain ⟨i, hi, hne⟩ := hex
      have hmem : sInf S ∈ S := Nat.sInf_mem ⟨i + 1, by omega, by simpa using hne⟩
      refine ⟨hmem.1, fun j hj0 hjlt ↦ ?_, hmem.2⟩
      by_contra hne_j
      have hle : sInf S ≤ j + 1 := Nat.sInf_le ⟨by omega, by simpa using hne_j⟩
      dsimp only [S] at hle
      omega
    · rintro ⟨hh2, hvan, hne⟩
      have hh_mem : h ∈ S := ⟨hh2, hne⟩
      refine le_antisymm (Nat.sInf_le hh_mem) (le_csInf ⟨h, hh_mem⟩ fun m hm ↦ ?_)
      have hm1 : 2 ≤ m := hm.1
      by_contra hlt
      exact hm.2 (hvan (m - 1) (by omega) (by omega))
  · constructor
    · intro htop
      exact absurd htop WithTop.top_ne_coe
    · rintro ⟨_, _, hne⟩
      exact False.elim (hex ⟨h - 1, by omega, hne⟩)

/-- For any $i > 0$ with $i + 1 < h$, $[v y x^i y] = 0$. -/
theorem bracket_iterBracket_vy_x_y_eq_zero_of_lt {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {v x y : L} {i : ℕ} (hi : 0 < i)
    (hlt : ((i + 1 : ℕ) : WithTop ℕ) < secondDiamondChainLength F v x y) :
    ⁅iterBracket F ⁅v, y⁆ x i, y⁆ = 0 := by
  by_cases htop : secondDiamondChainLength F v x y = ⊤
  · exact (secondDiamondChainLength_eq_top_iff.mp htop) i hi
  · obtain ⟨h, hh⟩ := WithTop.ne_top_iff_exists.mp htop
    rw [← hh] at hlt
    have hlt_nat : i + 1 < h := WithTop.coe_lt_coe.mp hlt
    exact (secondDiamondChainLength_eq_coe_iff.mp hh.symm).2.1 i hi (by omega)

/-- For any $i < h$, $[v y x^i] \neq 0$. -/
theorem iterBracket_vy_x_ne_zero_of_lt {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hthin : IsThinLieAlgebra F ℒ)
    (hmet : IsQuotientLCSMetabelian F L (secondDiamondDegree F ℒ))
    (hk3 : 3 < secondDiamondDegree F ℒ) {x y v : L} (hbasis : IsStandardThinBasis F ℒ x y)
    {i : ℕ} (hlt : (i : WithTop ℕ) < secondDiamondChainLength F v x y)
    (hv : v = secondDiamondPredElem F ℒ x y) :
    iterBracket F ⁅v, y⁆ x i ≠ 0 := by
  subst hv
  intro h0
  have hall_van : ∀ m : ℕ, 0 < m →
      ⁅iterBracket F ⁅secondDiamondPredElem F ℒ x y, y⁆ x m, y⁆ = 0 := fun m hm ↦ by
    by_cases hmi : m < i
    · exact bracket_iterBracket_vy_x_y_eq_zero_of_lt hm
        (lt_of_le_of_lt (WithTop.coe_le_coe.mpr (show m + 1 ≤ i by omega)) hlt)
    · rw [iterBracket_eq_zero_of_le h0 (by omega : i ≤ m), zero_lie]
  rcases (isThinLieAlgebra_def F ℒ).mp hthin with ⟨h0', hinf, hgen, h1, hcov, _⟩
  let w := ⁅secondDiamondPredElem F ℒ x y, y⁆
  have hw_mem := bracket_secondDiamondPredElem_y_mem hthin hbasis
  have hw_ne := bracket_secondDiamondPredElem_y_ne_zero hthin hmet hk3 hbasis
  have hvan0 : ∀ m : ℕ, ⁅iterBracket F w x m, y⁆ = 0 := fun m ↦ by
    cases m with
    | zero =>
      rw [iterBracket_zero]
      exact bracket_bracket_secondDiamondPredElem_y_y hthin hmet hk3 hbasis
    | succ r => exact hall_van (r + 1) (by omega)
  have hiter_ne : ∀ m : ℕ, iterBracket F w x m ≠ 0 := by
    intro m
    induction m with
    | zero => simpa using hw_ne
    | succ r ihr =>
      have hr_mem : iterBracket F w x r ∈ ℒ (secondDiamondDegree F ℒ + r) :=
        iterBracket_mem_graded hw_mem hbasis.x_mem
      have hmap := hcov (secondDiamondDegree F ℒ + r) (by omega) (iterBracket F w x r) hr_mem ihr
      rw [← hbasis.span_eq_graded_one h1, Submodule.map_span, image_ad_pair_zero (hvan0 r),
        ← iterBracket_succ, Set.pair_comm, Submodule.span_insert_zero] at hmap
      have hfin1 : FiniteDimensional F (ℒ 1) := FiniteDimensional.of_finrank_pos (by omega)
      have hpos := finrank_graded_pos_of_bracket_span h0' hinf hfin1
        (bracket_span_eq_succ_of_lieSpan_eq_top hgen)
        (secondDiamondDegree F ℒ + r + 1) (by omega)
      intro h0_succ
      rw [h0_succ, Submodule.span_singleton_eq_bot.mpr rfl] at hmap
      rw [← hmap, finrank_bot] at hpos; omega
  exact hiter_ne i h0

private theorem iterBracket_y_x_comm_of_sum_le {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hthin : IsThinLieAlgebra F ℒ)
    (hmet : IsQuotientLCSMetabelian F L (secondDiamondDegree F ℒ))
    {x y : L} (hbasis : IsStandardThinBasis F ℒ x y)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a + b ≤ secondDiamondDegree F ℒ - 1) :
    ⁅iterBracket F y x (a - 1), iterBracket F y x (b - 1)⁆ = 0 := by
  rw [generalized_jacobi (iterBracket F y x (a - 1)) y x (b - 1)]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [← iterBracket_add,
    iterBracket_y_x_bracket_y_eq_zero_of_thin hthin hmet hbasis (a - 1 + i)
      (show a - 1 + i < secondDiamondDegree F ℒ - 2 by omega),
    iterBracket_zero_left, smul_zero]

/-- Lower bound on the chain length: $h \ge (k - 1) / 2$. -/
theorem half_pred_secondDiamondDegree_le_chainLength {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hthin : IsThinLieAlgebra F ℒ)
    (hmet : IsQuotientLCSMetabelian F L (secondDiamondDegree F ℒ))
    (hk3 : 3 < secondDiamondDegree F ℒ) {x y : L} (hbasis : IsStandardThinBasis F ℒ x y) :
    (((secondDiamondDegree F ℒ - 1) / 2 : ℕ) : WithTop ℕ) ≤
      secondDiamondChainLength F (secondDiamondPredElem F ℒ x y) x y := by
  have hodd := odd_secondDiamondDegree hthin hmet
  let k := secondDiamondDegree F ℒ
  let v := secondDiamondPredElem F ℒ x y
  have hvan_j : ∀ j : ℕ, 0 < j → j < (k - 1) / 2 →
      ⁅iterBracket F ⁅v, y⁆ x (j - 1), y⁆ = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj0 hjlt
      obtain ⟨m, hm⟩ := hodd
      have hdiag : ⁅iterBracket F y x j, iterBracket F y x (j - 1)⁆ = 0 := by
        simpa [Nat.add_sub_cancel] using
          iterBracket_y_x_comm_of_sum_le hthin hmet hbasis (a := j + 1) (b := j)
            (by omega) hj0 (by omega)
      let w := iterBracket F y x (k - j - 2)
      have hw_j1 : ⁅w, iterBracket F y x (j - 1)⁆ = 0 := by
        rw [generalized_jacobi w y x (j - 1)]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        rw [← iterBracket_add,
          iterBracket_y_x_bracket_y_eq_zero_of_thin hthin hmet hbasis (k - j - 2 + i) (by omega),
          iterBracket_zero_left, smul_zero]
      have hw_j : ⁅w, iterBracket F y x j⁆ = (-1 : F) ^ j • ⁅v, y⁆ := by
        rw [generalized_jacobi w y x j, Finset.sum_range_succ]
        have hprev : ∑ i ∈ Finset.range j,
            ((-1 : F) ^ i * (j.choose i : F)) •
              iterBracket F ⁅iterBracket F w x i, y⁆ x (j - i) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          rw [← iterBracket_add,
            iterBracket_y_x_bracket_y_eq_zero_of_thin hthin hmet hbasis (k - j - 2 + i) (by omega),
            iterBracket_zero_left, smul_zero]
        rw [hprev, zero_add, Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self,
          iterBracket_zero, ← iterBracket_add,
          show k - j - 2 + j = secondDiamondDegree F ℒ - 2 by omega]
        rfl
      have hjac0 : ⁅w, ⁅iterBracket F y x j, iterBracket F y x (j - 1)⁆⁆ = 0 := by
        rw [hdiag, lie_zero]
      rw [leibniz_lie, hw_j, hw_j1, lie_zero, add_zero, smul_lie] at hjac0
      have hvy_j1 : ⁅⁅v, y⁆, iterBracket F y x (j - 1)⁆ = 0 :=
        (smul_eq_zero.mp hjac0).resolve_left (pow_ne_zero j (neg_ne_zero.mpr one_ne_zero))
      rw [generalized_jacobi ⁅v, y⁆ y x (j - 1),
        show j - 1 + 1 = (j - 1) + 1 from rfl, Finset.sum_range_succ] at hvy_j1
      have hprev2 : ∑ i ∈ Finset.range (j - 1),
          ((-1 : F) ^ i * ((j - 1).choose i : F)) •
            iterBracket F ⁅iterBracket F ⁅v, y⁆ x i, y⁆ x (j - 1 - i) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        cases i with
        | zero =>
          rw [iterBracket_zero, bracket_bracket_secondDiamondPredElem_y_y hthin hmet hk3 hbasis,
            iterBracket_zero_left, smul_zero]
        | succ r =>
          have hvan_r := ih (r + 2) (by omega) (by omega) (by omega)
          rw [show r + 2 - 1 = r + 1 by omega] at hvan_r
          rw [hvan_r, iterBracket_zero_left, smul_zero]
      rw [hprev2, zero_add, Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self,
        iterBracket_zero] at hvy_j1
      exact (smul_eq_zero.mp hvy_j1).resolve_left
        (pow_ne_zero (j - 1) (neg_ne_zero.mpr one_ne_zero))
  by_cases htop : secondDiamondChainLength F v x y = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨h, hh⟩ := WithTop.ne_top_iff_exists.mp htop
    rw [← hh]
    refine WithTop.coe_le_coe.mpr ?_
    obtain ⟨hh2, _, hne⟩ := secondDiamondChainLength_eq_coe_iff.mp hh.symm
    dsimp only [k] at hvan_j
    by_contra hlt
    exact hne (hvan_j h (by omega) (Nat.lt_of_not_ge hlt))

private theorem secondDiamond_choose_rec_of_le {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hthin : IsThinLieAlgebra F ℒ)
    (hmet : IsQuotientLCSMetabelian F L (secondDiamondDegree F ℒ))
    (hk3 : 3 < secondDiamondDegree F ℒ) {x y : L} (hbasis : IsStandardThinBasis F ℒ x y)
    {j : ℕ} (hj0 : 0 < j) (hjk : j ≤ secondDiamondDegree F ℒ)
    (hlt : ((j + 1 : ℕ) : WithTop ℕ) <
      secondDiamondChainLength F (secondDiamondPredElem F ℒ x y) x y) :
    ((secondDiamondDegree F ℒ).choose (j + 1) : F) =
      (((secondDiamondDegree F ℒ - 1) / 2 : ℕ) : F) *
        ((secondDiamondDegree F ℒ).choose j : F) := by
  let k := secondDiamondDegree F ℒ
  let v := secondDiamondPredElem F ℒ x y
  obtain ⟨c, hc⟩ := bracket_bracket_secondDiamondPredElem_x_x_mem_span hthin hmet hk3 hbasis
  have hvxx_eq : iterBracket F y x k = ⁅⁅v, x⁆, x⁆ := by
    rw [show k = (k - 2) + 2 by omega, iterBracket_succ, iterBracket_succ]; rfl
  have hcomm1 : ⁅iterBracket F y x k, iterBracket F y x (j - 1)⁆ = 0 := by
    rw [hvxx_eq, generalized_jacobi ⁅⁅v, x⁆, x⁆ y x (j - 1)]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    dsimp only [v]
    rw [hc, iterBracket_smul_left,
      show iterBracket F ⁅⁅secondDiamondPredElem F ℒ x y, y⁆, x⁆ x i =
        iterBracket F ⁅secondDiamondPredElem F ℒ x y, y⁆ x (i + 1) by
        rw [show i + 1 = 1 + i by omega, iterBracket_add, iterBracket_one],
      smul_lie,
      bracket_iterBracket_vy_x_y_eq_zero_of_lt (by omega : 0 < i + 1)
        (lt_of_le_of_lt (WithTop.coe_le_coe.mpr (show i + 1 + 1 ≤ j + 1 by omega)) hlt),
      smul_zero, iterBracket_zero_left, smul_zero]
  have hcomm2 : ⁅iterBracket F y x (j - 1), iterBracket F y x k⁆ = 0 := by
    rw [← lie_skew, hcomm1, neg_zero]
  rw [generalized_jacobi (iterBracket F y x (j - 1)) y x k] at hcomm2
  have hhi : ∑ i ∈ Finset.Ico (k - j + 1) (k + 1),
      ((-1 : F) ^ i * (k.choose i : F)) •
        iterBracket F ⁅iterBracket F (iterBracket F y x (j - 1)) x i, y⁆ x (k - i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    have hidx : j - 1 + i = (k - 2) + (2 + (j + i - k - 1)) := by omega
    have hstep : iterBracket F y x (j - 1 + i) =
        iterBracket F ⁅⁅secondDiamondPredElem F ℒ x y, x⁆, x⁆ x (j + i - k - 1) := by
      rw [hidx, iterBracket_add, iterBracket_add, iterBracket_succ, iterBracket_succ,
        iterBracket_zero]
      rfl
    rw [← iterBracket_add, hstep]
    rw [hc, iterBracket_smul_left,
      show iterBracket F ⁅⁅secondDiamondPredElem F ℒ x y, y⁆, x⁆ x (j + i - k - 1) =
        iterBracket F ⁅secondDiamondPredElem F ℒ x y, y⁆ x (j + i - k) by
        symm
        rw [show j + i - k = 1 + (j + i - k - 1) by omega, iterBracket_add, iterBracket_one]
        exact congrArg (iterBracket F ⁅⁅secondDiamondPredElem F ℒ x y, y⁆, x⁆ x) (by omega),
      smul_lie,
      bracket_iterBracket_vy_x_y_eq_zero_of_lt (by omega : 0 < j + i - k)
        (lt_of_le_of_lt (WithTop.coe_le_coe.mpr (show j + i - k + 1 ≤ j + 1 by omega)) hlt),
      smul_zero, iterBracket_zero_left, smul_zero]
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : k - j + 1 ≤ k + 1), hhi, add_zero] at hcomm2
  have hlo : ∑ i ∈ Finset.range (k - j - 1),
      ((-1 : F) ^ i * (k.choose i : F)) •
        iterBracket F ⁅iterBracket F (iterBracket F y x (j - 1)) x i, y⁆ x (k - i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [← iterBracket_add,
      iterBracket_y_x_bracket_y_eq_zero_of_thin hthin hmet hbasis (j - 1 + i) (by omega),
      iterBracket_zero_left, smul_zero]
  by_cases hjk_eq : j = k
  · subst hjk_eq
    simp only [Nat.sub_self, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.choose_zero_right, Nat.cast_one, mul_one, iterBracket_zero, Nat.sub_zero,
      one_smul] at hcomm2
    have hvx_eq : iterBracket F y x (secondDiamondDegree F ℒ - 1) = ⁅v, x⁆ := by
      rw [show secondDiamondDegree F ℒ - 1 = (secondDiamondDegree F ℒ - 2) + 1 by omega,
        iterBracket_succ]; rfl
    rw [hvx_eq, bracket_bracket_secondDiamondPredElem_x_y hthin hmet hk3 hbasis,
      iterBracket_smul_left,
      show iterBracket F ⁅⁅v, y⁆, x⁆ x (secondDiamondDegree F ℒ) =
        iterBracket F ⁅v, y⁆ x (secondDiamondDegree F ℒ + 1) by
        rw [show secondDiamondDegree F ℒ + 1 = 1 + secondDiamondDegree F ℒ by omega,
          iterBracket_add, iterBracket_one]] at hcomm2
    have hvy_ne := iterBracket_vy_x_ne_zero_of_lt hthin hmet hk3 hbasis hlt rfl
    have hhalf0 : (((secondDiamondDegree F ℒ - 1) / 2 : ℕ) : F) = 0 :=
      (smul_eq_zero.mp hcomm2).resolve_right hvy_ne
    rw [Nat.choose_succ_self, Nat.cast_zero, hhalf0, zero_mul]
  · have hj_lt_k : j < k := lt_of_le_of_ne hjk hjk_eq
    rw [show k - j + 1 = (k - j - 1) + 2 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, hlo, zero_add] at hcomm2
    have hterm1 : iterBracket F (iterBracket F y x (j - 1)) x (k - j - 1) = v := by
      rw [← iterBracket_add, show j - 1 + (k - j - 1) = k - 2 by omega]; rfl
    have hterm2 : iterBracket F (iterBracket F y x (j - 1)) x (k - j - 1 + 1) = ⁅v, x⁆ := by
      rw [show k - j - 1 + 1 = (k - j - 1) + 1 from rfl, iterBracket_succ, hterm1]
    have hsub1 : k - (k - j - 1) = j + 1 := by omega
    have hsub2 : k - (k - j - 1 + 1) = j := by omega
    have hch1 : k.choose (k - j - 1) = k.choose (j + 1) := by
      rw [← Nat.choose_symm (by omega : k - j - 1 ≤ k), hsub1]
    have hch2 : k.choose (k - j - 1 + 1) = k.choose j := by
      rw [← Nat.choose_symm (by omega : k - j - 1 + 1 ≤ k), hsub2]
    rw [hterm1, hterm2, hsub1, hsub2, hch1, hch2,
      bracket_bracket_secondDiamondPredElem_x_y hthin hmet hk3 hbasis,
      iterBracket_smul_left] at hcomm2
    have hshift1 : iterBracket F ⁅v, y⁆ x (j + 1) = iterBracket F ⁅⁅v, y⁆, x⁆ x j := by
      rw [show j + 1 = 1 + j by omega, iterBracket_add, iterBracket_one]
    rw [← hshift1] at hcomm2
    have hpow : (-1 : F) ^ (k - j - 1 + 1) = -((-1 : F) ^ (k - j - 1)) := by
      rw [pow_succ', neg_one_mul]
    rw [hpow, ← smul_assoc, smul_eq_mul, ← add_smul] at hcomm2
    have hvy_ne := iterBracket_vy_x_ne_zero_of_lt hthin hmet hk3 hbasis hlt rfl
    have hcoeff0 := (smul_eq_zero.mp hcomm2).resolve_right hvy_ne
    dsimp only [k] at hcoeff0
    have hpow_ne : (-1 : F) ^ (secondDiamondDegree F ℒ - j - 1) ≠ 0 :=
      pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    have hdiff : ((secondDiamondDegree F ℒ).choose (j + 1) : F) -
        (((secondDiamondDegree F ℒ - 1) / 2 : ℕ) : F) *
          ((secondDiamondDegree F ℒ).choose j : F) = 0 := by
      apply mul_left_cancel₀ hpow_ne
      calc (-1 : F) ^ (secondDiamondDegree F ℒ - j - 1) *
              (((secondDiamondDegree F ℒ).choose (j + 1) : F) -
                (((secondDiamondDegree F ℒ - 1) / 2 : ℕ) : F) *
                  ((secondDiamondDegree F ℒ).choose j : F))
          = (-1 : F) ^ (secondDiamondDegree F ℒ - j - 1) *
              ((secondDiamondDegree F ℒ).choose (j + 1) : F) +
              -(((-1 : F) ^ (secondDiamondDegree F ℒ - j - 1))) *
                ((secondDiamondDegree F ℒ).choose j : F) *
                (((secondDiamondDegree F ℒ - 1) / 2 : ℕ) : F) := by ring
        _ = 0 := hcoeff0
        _ = (-1 : F) ^ (secondDiamondDegree F ℒ - j - 1) * 0 := by rw [mul_zero]
    exact sub_eq_zero.mp hdiff

/-- Upper bound and finiteness of the chain length: $h \le k + 1$. -/
theorem secondDiamondChainLength_le_succ {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hthin : IsThinLieAlgebra F ℒ)
    (hmet : IsQuotientLCSMetabelian F L (secondDiamondDegree F ℒ))
    (hk3 : 3 < secondDiamondDegree F ℒ) {x y : L} (hbasis : IsStandardThinBasis F ℒ x y) :
    secondDiamondChainLength F (secondDiamondPredElem F ℒ x y) x y ≤
      ((secondDiamondDegree F ℒ + 1 : ℕ) : WithTop ℕ) := by
  let k := secondDiamondDegree F ℒ
  by_contra hnotle
  push Not at hnotle
  have hrec1 := secondDiamond_choose_rec_of_le hthin hmet hk3 hbasis
    (j := k - 1) (by omega) (by omega)
    (by
      rw [show k - 1 + 1 = k by omega]
      exact lt_trans (WithTop.coe_lt_coe.mpr (show k < k + 1 by omega)) hnotle)
  have hrec2 := secondDiamond_choose_rec_of_le hthin hmet hk3 hbasis
    (j := k) (by omega) le_rfl hnotle
  rw [show k - 1 + 1 = k by omega, Nat.choose_self, Nat.cast_one] at hrec1
  rw [Nat.choose_succ_self, Nat.cast_zero, Nat.choose_self, Nat.cast_one, mul_one] at hrec2
  rw [← hrec2, zero_mul] at hrec1
  exact one_ne_zero hrec1

/-- Finiteness of the chain length: $h \neq \top$. -/
theorem secondDiamondChainLength_ne_top {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hthin : IsThinLieAlgebra F ℒ)
    (hmet : IsQuotientLCSMetabelian F L (secondDiamondDegree F ℒ))
    (hk3 : 3 < secondDiamondDegree F ℒ) {x y : L} (hbasis : IsStandardThinBasis F ℒ x y) :
    secondDiamondChainLength F (secondDiamondPredElem F ℒ x y) x y ≠ ⊤ := by
  intro htop
  have hle := secondDiamondChainLength_le_succ hthin hmet hk3 hbasis
  rw [htop, WithTop.top_le_iff] at hle
  exact WithTop.coe_ne_top hle

/-- Binomial recurrence for the second diamond degree:
$\binom{k}{j + 1} = \frac{k - 1}{2} \binom{k}{j}$ in $F$ for $0 < j$ with $j + 1 < h$. -/
theorem secondDiamond_choose_rec {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hthin : IsThinLieAlgebra F ℒ)
    (hmet : IsQuotientLCSMetabelian F L (secondDiamondDegree F ℒ))
    (hk3 : 3 < secondDiamondDegree F ℒ) {x y : L} (hbasis : IsStandardThinBasis F ℒ x y)
    {j : ℕ} (hj0 : 0 < j)
    (hlt : ((j + 1 : ℕ) : WithTop ℕ) <
      secondDiamondChainLength F (secondDiamondPredElem F ℒ x y) x y) :
    ((secondDiamondDegree F ℒ).choose (j + 1) : F) =
      (((secondDiamondDegree F ℒ - 1) / 2 : ℕ) : F) *
        ((secondDiamondDegree F ℒ).choose j : F) := by
  have hle := secondDiamondChainLength_le_succ hthin hmet hk3 hbasis
  have hj_lt : j + 1 < secondDiamondDegree F ℒ + 1 :=
    WithTop.coe_lt_coe.mp (lt_of_lt_of_le hlt hle)
  exact secondDiamond_choose_rec_of_le hthin hmet hk3 hbasis hj0 (by omega) hlt

private theorem secondDiamondDegree_ne_seven_of_ne_two_seven {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hthin : IsThinLieAlgebra F ℒ)
    (hmet : IsQuotientLCSMetabelian F L (secondDiamondDegree F ℒ))
    {p : ℕ} [CharP F p] (hp2 : p ≠ 2) (hp7 : p ≠ 7) :
    secondDiamondDegree F ℒ ≠ 7 := by
  intro hk7
  have h2_ne : (2 : F) ≠ 0 := prime_cast_ne_zero Nat.prime_two hp2
  have h7_ne : (7 : F) ≠ 0 := prime_cast_ne_zero (by decide) hp7
  have h4_ne : (((secondDiamondDegree F ℒ + 1) / 2 : ℕ) : F) ≠ 0 := by
    rw [hk7, show (7 + 1) / 2 = 4 by omega, show (4 : ℕ) = 2 * 2 by omega, Nat.cast_mul]
    exact mul_ne_zero h2_ne h2_ne
  obtain ⟨x, y, hbasis, hvxx0⟩ :=
    exists_standardThinBasis_bracket_v_xx_eq_zero hthin hmet (by omega) h4_ne
  let v := secondDiamondPredElem F ℒ x y
  have h3_ne : (3 : F) ≠ 0 := by
    have hhalf := secondDiamondHalf_ne_zero hthin hmet (by omega)
    rwa [hk7, show (7 - 1) / 2 = 3 by omega] at hhalf
  have hlow : (3 : WithTop ℕ) ≤ secondDiamondChainLength F v x y := by
    have hl := half_pred_secondDiamondDegree_le_chainLength hthin hmet (by omega) hbasis
    rwa [hk7, show (7 - 1) / 2 = 3 by omega] at hl
  have hnot_gt3 : ¬ ((3 : WithTop ℕ) < secondDiamondChainLength F v x y) := by
    intro hgt3
    have hrec := secondDiamond_choose_rec hthin hmet (by omega) hbasis (j := 2) (by omega) hgt3
    rw [hk7, show (7 - 1) / 2 = 3 by omega, show (7 : ℕ).choose 3 = 35 by decide,
      show (7 : ℕ).choose 2 = 21 by decide] at hrec
    have h28 : (28 : F) = 0 := by
      calc (28 : F) = ((3 : ℕ) : F) * ((21 : ℕ) : F) - ((35 : ℕ) : F) := by norm_num
        _ = ((35 : ℕ) : F) - ((35 : ℕ) : F) := by rw [← hrec]
        _ = 0 := sub_self _
    have h28' : (2 : F) * ((2 : F) * (7 : F)) = 0 := by
      calc (2 : F) * ((2 : F) * (7 : F)) = (28 : F) := by norm_num
        _ = 0 := h28
    exact mul_ne_zero h2_ne (mul_ne_zero h2_ne h7_ne) h28'
  have hh3 : secondDiamondChainLength F v x y = (3 : WithTop ℕ) :=
    le_antisymm (le_of_not_gt hnot_gt3) hlow
  obtain ⟨_, hvyxy0, hvyxxy_ne⟩ := secondDiamondChainLength_eq_coe_iff.mp hh3
  have hvyxy0' : ⁅⁅⁅v, y⁆, x⁆, y⁆ = 0 := by
    have h1 := hvyxy0 1 Nat.zero_lt_one (by decide)
    rwa [iterBracket_one] at h1
  have hvyxxy_ne' : ⁅⁅⁅⁅v, y⁆, x⁆, x⁆, y⁆ ≠ 0 := by
    rw [show 3 - 1 = 1 + 1 by omega, iterBracket_succ, iterBracket_one] at hvyxxy_ne
    exact hvyxxy_ne
  have hvxy_eq : ⁅⁅v, x⁆, y⁆ = (3 : F) • ⁅⁅v, y⁆, x⁆ := by
    have hd := bracket_bracket_secondDiamondPredElem_x_y hthin hmet (by omega) hbasis
    rwa [hk7, show (7 - 1) / 2 = 3 by omega] at hd
  have hvxyy0 : ⁅⁅⁅v, x⁆, y⁆, y⁆ = 0 := by rw [hvxy_eq, smul_lie, hvyxy0', smul_zero]
  have hvxyxy_ne : ⁅⁅⁅⁅v, x⁆, y⁆, x⁆, y⁆ ≠ 0 := by
    rw [hvxy_eq, smul_lie, smul_lie]; exact smul_ne_zero h3_ne hvyxxy_ne'
  have hxyy : iterBracket F x y 2 = 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iterBracket_succ, iterBracket_one]
    have hxy_mem : ⁅x, y⁆ ∈ ℒ 2 :=
      SetLike.GradedBracket.bracket_mem hbasis.x_mem hbasis.y_mem
    exact ((isStandardThinBasis_def F ℒ x y).mp hbasis).2.2.2 ⁅x, y⁆ hxy_mem
  have hjac := generalized_jacobi (R := F) ⁅v, x⁆ x y 2
  rw [hxyy, lie_zero, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hjac
  have ht0 : iterBracket F ⁅iterBracket F ⁅v, x⁆ y 0, x⁆ y (2 - 0) = 0 := by
    dsimp only [v]; simp [hvxx0]
  have ht1 : iterBracket F ⁅iterBracket F ⁅v, x⁆ y 1, x⁆ y (2 - 1) =
      ⁅⁅⁅⁅v, x⁆, y⁆, x⁆, y⁆ := by
    simp
  have ht2 : iterBracket F ⁅iterBracket F ⁅v, x⁆ y 2, x⁆ y (2 - 2) = 0 := by
    rw [Nat.sub_self, iterBracket_zero, show (2 : ℕ) = 1 + 1 from rfl,
      iterBracket_succ, iterBracket_one, hvxyy0, zero_lie]
  rw [ht0, ht1, ht2] at hjac
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, smul_zero, pow_one,
    Nat.choose_one_right, Nat.cast_ofNat, zero_add, add_zero] at hjac
  have h2_term : (2 : F) • ⁅⁅⁅⁅v, x⁆, y⁆, x⁆, y⁆ = 0 := by
    rw [neg_one_mul, neg_smul, zero_eq_neg] at hjac
    exact hjac
  exact smul_ne_zero h2_ne hvxyxy_ne h2_term

/-- Classification of the second diamond degree $k$ of an infinite-dimensional thin Lie algebra
over a field $F$ of characteristic $p \ge 0$ with $L / L^k$ metabelian:
$k \in \{3, 5\}$, or $p > 0$ and $k \in \{p^e, 2p^e - 1\}$ for some $e \ge 1$. -/
theorem second_diamond_degree_cases {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hthin : IsThinLieAlgebra F ℒ)
    (hmet : IsQuotientLCSMetabelian F L (secondDiamondDegree F ℒ))
    {p : ℕ} [CharP F p] :
    secondDiamondDegree F ℒ = 3 ∨ secondDiamondDegree F ℒ = 5 ∨
      (0 < p ∧ ∃ e : ℕ, 1 ≤ e ∧
        (secondDiamondDegree F ℒ = p ^ e ∨ secondDiamondDegree F ℒ = 2 * p ^ e - 1)) := by
  let k := secondDiamondDegree F ℒ
  have hk3 : 3 ≤ k := (secondDiamondDegree_spec hthin).1
  by_cases hkeq3 : k = 3
  · exact Or.inl hkeq3
  have hk_gt3 : 3 < k := by omega
  obtain ⟨n, hn⟩ := odd_secondDiamondDegree hthin hmet
  have hn_pos : 0 < n := by omega
  have hhalf_eq : (k - 1) / 2 = n := by omega
  obtain ⟨x, y, hbasis⟩ := exists_standardThinBasis hthin hk_gt3
  have hlow := half_pred_secondDiamondDegree_le_chainLength hthin hmet hk_gt3 hbasis
  rw [hhalf_eq] at hlow
  have hcongr : ∀ j : ℕ, 0 < j → j < n - 1 →
      ((2 * n + 1).choose (j + 1) : ℤ) ≡ (n : ℤ) * ((2 * n + 1).choose j : ℤ) [ZMOD p] := by
    intro j hj0 hjlt
    have hj_lt_h : ((j + 1 : ℕ) : WithTop ℕ) <
        secondDiamondChainLength F (secondDiamondPredElem F ℒ x y) x y :=
      lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (show j + 1 < n by omega)) hlow
    have hrec := secondDiamond_choose_rec hthin hmet hk_gt3 hbasis hj0 hj_lt_h
    rw [hn, show (2 * n + 1 - 1) / 2 = n by omega] at hrec
    refine (CharP.intCast_eq_intCast F p).mp ?_
    push_cast; exact hrec
  rcases first_chain_odd_cases (CharP.char_is_prime_or_zero F p).symm hn_pos hcongr with
    h3 | h5 | h7 | ⟨hp_pos, e, he_cases⟩
  · omega
  · exact Or.inr (Or.inl (by omega))
  · by_cases hp2 : p = 2
    · have hp_pos2 : 0 < p := by omega
      subst p; right; right; exact ⟨hp_pos2, 2, by omega, Or.inr (by omega)⟩
    · by_cases hp7 : p = 7
      · have hp_pos7 : 0 < p := by omega
        subst p; right; right; exact ⟨hp_pos7, 1, by omega, Or.inl (by omega)⟩
      · exact absurd (by omega : k = 7)
          (secondDiamondDegree_ne_seven_of_ne_two_seven hthin hmet hp2 hp7)
  · right; right
    have he1 : 1 ≤ e := by
      by_contra he0
      have he_eq : e = 0 := by omega
      subst he_eq; simp only [pow_zero] at he_cases; dsimp only [k] at hk_gt3; omega
    refine ⟨hp_pos, e, he1, ?_⟩
    rcases he_cases with hpe | h2pe1 | h2pe_add1
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
    · exfalso
      have hhalf0 : (((k - 1) / 2 : ℕ) : F) = 0 := by
        rw [show (k - 1) / 2 = p ^ e by omega, Nat.cast_pow, CharP.cast_eq_zero F p,
          zero_pow (by omega : e ≠ 0)]
      exact secondDiamondHalf_ne_zero hthin hmet hk_gt3 hhalf0

/-- Classification of the second diamond degree $k$ in characteristic $2$:
$k = 3$ or $k = 2^e - 1$ for some $e \ge 2$. -/
theorem second_diamond_degree_char_two {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    (hthin : IsThinLieAlgebra F ℒ)
    (hmet : IsQuotientLCSMetabelian F L (secondDiamondDegree F ℒ))
    {p : ℕ} [CharP F p] (hp2 : p = 2) :
    secondDiamondDegree F ℒ = 3 ∨
      ∃ e : ℕ, 2 ≤ e ∧ secondDiamondDegree F ℒ = 2 ^ e - 1 := by
  subst p
  rcases second_diamond_degree_cases (p := 2) hthin hmet with h3 | h5 | ⟨_, e, he1, hk_pow | hk_sub⟩
  · exact Or.inl h3
  · exfalso
    have hhalf0 : (((secondDiamondDegree F ℒ - 1) / 2 : ℕ) : F) = 0 := by
      rw [h5, show (5 - 1) / 2 = 2 by omega, Nat.cast_ofNat, CharP.ofNat_eq_zero F 2]
    exact secondDiamondHalf_ne_zero hthin hmet (by omega) hhalf0
  · exfalso
    have hodd := odd_secondDiamondDegree hthin hmet
    rw [hk_pow] at hodd
    exact Nat.not_even_iff_odd.mpr hodd (Even.pow_of_ne_zero even_two (Nat.pos_iff_ne_zero.mp he1))
  · exact Or.inr ⟨e + 1, Nat.succ_le_succ he1, by rw [hk_sub, pow_succ']⟩

end Papers.arxiv_2011_04110
