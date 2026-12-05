module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ananth Goyal, "Constructing Segmented
   Differentiable Quadratics to Determine Algorithmic Run Times and Model Non-Polynomial
   Functions", arXiv:2012.01420 (v1), https://arxiv.org/abs/2012.01420v1. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_01420.LagrangeAndSecant
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Piecewise Quadratic Interpolation, Continuity, and Knot Non-Differentiability

This module formalizes the piecewise quadratic spline constructions, global continuity,
segmentwise smoothness, Fundamental Theorem of Calculus identity, and interior-knot
differentiability characterizations from Ananth Goyal, *"Constructing Segmented Differentiable
Quadratics to Determine Algorithmic Run Times and Model Non-Polynomial Functions"*
(`arXiv:2012.01420v1`), under standard Lean axioms.

## Main declarations

- **Sliding `(n - 1)`-segment Lagrange-secant average piecewise quadratic**:
  - `Papers.arxiv_2012_01420.slidingSegPoly`,
    `Papers.arxiv_2012_01420.slidingSegIdx`,
    `Papers.arxiv_2012_01420.slidingSegmentedQuadratic`,
    `Papers.arxiv_2012_01420.slidingSegmentedQuadraticDeriv`
  - `Papers.arxiv_2012_01420.slidingSegmentedQuadratic_eqOn_Icc`,
    `Papers.arxiv_2012_01420.slidingSegmentedQuadratic_eqOn_Iic_first`,
    `Papers.arxiv_2012_01420.slidingSegmentedQuadratic_eqOn_Ici_last`,
    `Papers.arxiv_2012_01420.slidingSegmentedQuadratic_at_node`
  - `Papers.arxiv_2012_01420.continuousOn_slidingSegmentedQuadratic`,
    `Papers.arxiv_2012_01420.theorem_2_3_sliding_continuous`,
    `Papers.arxiv_2012_01420.tendsto_slidingSegmentedQuadratic_nhdsWithin_lt`,
    `Papers.arxiv_2012_01420.tendsto_slidingSegmentedQuadratic_nhdsWithin_gt`
  - `Papers.arxiv_2012_01420.theorem_2_3_sliding_smooth_on_segments`,
    `Papers.arxiv_2012_01420.differentiableOn_slidingSegmentedQuadratic_Ioo`,
    `Papers.arxiv_2012_01420.hasDerivAt_slidingSegmentedQuadratic_Ioo`,
    `Papers.arxiv_2012_01420.hasDerivWithinAt_slidingSegmentedQuadratic_right`,
    `Papers.arxiv_2012_01420.hasDerivWithinAt_slidingSegmentedQuadratic_left`
  - `Papers.arxiv_2012_01420.slidingSegmentedQuadratic_ftc`,
    `Papers.arxiv_2012_01420.differentiableAt_sliding_knot_iff`,
    `Papers.arxiv_2012_01420.exists_non_differentiable_sliding_knot`
- **Non-overlapping `m`-segment 3-point quadratic Lagrange piecewise function**:
  - `Papers.arxiv_2012_01420.macroSegPoly`,
    `Papers.arxiv_2012_01420.macroSegIdx`,
    `Papers.arxiv_2012_01420.macroSegmentedQuadratic`
  - `Papers.arxiv_2012_01420.macroSegmentedQuadratic_eqOn_Icc`,
    `Papers.arxiv_2012_01420.macroSegmentedQuadratic_eqOn_Iic_first`,
    `Papers.arxiv_2012_01420.macroSegmentedQuadratic_eqOn_Ici_last`,
    `Papers.arxiv_2012_01420.macroSegmentedQuadratic_at_node`
  - `Papers.arxiv_2012_01420.continuousOn_macroSegmentedQuadratic`,
    `Papers.arxiv_2012_01420.theorem_2_3_macro_continuous`,
    `Papers.arxiv_2012_01420.theorem_2_3_macro_smooth_on_segments`
  - `Papers.arxiv_2012_01420.differentiableAt_macro_knot_iff`,
    `Papers.arxiv_2012_01420.exists_non_differentiable_macro_knot`

## Source correspondence

- `Template.tex` (`arXiv:2012.01420v1`):
  - Section 2, unnumbered FTC display (lines 103–105): `slidingSegmentedQuadratic_ftc`.
  - Section 2.2, Eqs. (2.8)–(2.10) (lines 145–158): `slidingSegPoly`, `slidingSegIdx`,
    `slidingSegmentedQuadratic`, `slidingSegmentedQuadraticDeriv`,
    `slidingSegmentedQuadratic_eqOn_Icc`, `slidingSegmentedQuadratic_at_node`.
  - Section 2.3.1, Eq. (2.22) (lines 218–219) and Section 2.4, Theorem 2.3 and
    Eqs. (2.40)–(2.41) (lines 303–327): `continuousOn_slidingSegmentedQuadratic`,
    `theorem_2_3_sliding_continuous`, `tendsto_slidingSegmentedQuadratic_nhdsWithin_lt`,
    `tendsto_slidingSegmentedQuadratic_nhdsWithin_gt`, `theorem_2_3_sliding_smooth_on_segments`,
    `differentiableAt_sliding_knot_iff`, `exists_non_differentiable_sliding_knot`,
    `macroSegPoly`, `macroSegIdx`, `macroSegmentedQuadratic`, `macroSegmentedQuadratic_eqOn_Icc`,
    `macroSegmentedQuadratic_at_node`, `theorem_2_3_macro_continuous`,
    `theorem_2_3_macro_smooth_on_segments`, `differentiableAt_macro_knot_iff`,
    `exists_non_differentiable_macro_knot`.

## Formalization Notes

- Theorem 2.3 (`Template.tex` line 304) and Eq. (2.40) (line 314) state `n / 2` segments and
  `x_{n-2} ≤ x ≤ x_n` on the final branch; see `README.md#formalization-notes`,
  `errata_theorem_2_3_segment_count`, and `errata_eq_2_40_last_interval_overlap`.
-/

@[expose] public section

namespace Papers.arxiv_2012_01420

open scoped Polynomial

noncomputable section

section Helpers

private lemma filter_antitone_mem_of_lt {M : ℕ} {P : Fin M → Prop} [DecidablePred P]
    (hP : ∀ i j : Fin M, i ≤ j → P j → P i) {k : Fin M}
    (hk : k.1 < (Finset.univ.filter P).card) : P k := by
  by_contra hPk
  have hlt : ∀ j ∈ Finset.univ.filter P, j.1 < k.1 := fun j hj ↦
    lt_of_not_ge fun hkj ↦ hPk (hP k j hkj (Finset.mem_filter.mp hj).2)
  have hcard : (Finset.univ.filter P).card ≤ (Finset.range k.1).card :=
    Finset.card_le_card_of_injOn Fin.val
      (fun j hj ↦ Finset.mem_range.mpr (hlt j hj)) (fun _ _ _ _ h ↦ Fin.ext h)
  rw [Finset.card_range] at hcard; omega

private lemma filter_antitone_not_mem_of_le {M : ℕ} {P : Fin M → Prop} [DecidablePred P]
    (hP : ∀ i j : Fin M, i ≤ j → P j → P i) {k : Fin M}
    (hk : (Finset.univ.filter P).card ≤ k.1) : ¬ P k := by
  intro hPk
  let g : Fin (k.1 + 1) → Fin M := fun i ↦ ⟨i.1, by omega⟩
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin (k.1 + 1))), g i ∈ Finset.univ.filter P :=
    fun i _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hP (g i) k (Fin.mk_le_mk.mpr (by omega)) hPk⟩
  have hcard := Finset.card_le_card_of_injOn g hmem (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
  rw [Finset.card_fin] at hcard; omega

private lemma segIdx_eq {M : ℕ} (knot : Fin M → ℝ) (hmono : Monotone knot) (t : ℝ)
    {c : ℕ} (hc : c ≤ M) (hlo : ∀ _ : 0 < c, knot ⟨c - 1, by omega⟩ ≤ t)
    (hhi : ∀ h : c < M, t < knot ⟨c, h⟩) :
    ((Finset.univ : Finset (Fin M)).filter fun j ↦ knot j ≤ t).card = c := by
  have hP : ∀ i j : Fin M, i ≤ j → knot j ≤ t → knot i ≤ t :=
    fun _ _ hij hj ↦ (hmono hij).trans hj
  have hle : (Finset.univ.filter fun j ↦ knot j ≤ t).card ≤ c := by
    have hlt : ∀ j ∈ Finset.univ.filter (fun j ↦ knot j ≤ t), j.1 < c := fun j hj ↦
      lt_of_not_ge fun hcj ↦
        have hcM : c < M := lt_of_le_of_lt hcj j.2
        not_le_of_gt (hhi hcM) (hP ⟨c, hcM⟩ j hcj (Finset.mem_filter.mp hj).2)
    have hcard := Finset.card_le_card_of_injOn Fin.val
      (fun j hj ↦ Finset.mem_range.mpr (hlt j hj)) (fun _ _ _ _ h ↦ Fin.ext h)
    rwa [Finset.card_range] at hcard
  have hge : c ≤ (Finset.univ.filter fun j ↦ knot j ≤ t).card := by
    let g : Fin c → Fin M := fun i ↦ ⟨i.1, by omega⟩
    have hmem : ∀ i ∈ (Finset.univ : Finset (Fin c)),
        g i ∈ Finset.univ.filter (fun j ↦ knot j ≤ t) := by
      intro i _; have hc0 : 0 < c := Nat.zero_lt_of_lt i.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hP (g i) ⟨c - 1, by omega⟩ (Fin.mk_le_mk.mpr (by omega)) (hlo hc0)⟩
    have hcard := Finset.card_le_card_of_injOn g hmem (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    rwa [Finset.card_fin] at hcard
  exact le_antisymm hle hge

private lemma segIdx_mem_Icc {M : ℕ} (knot : Fin M → ℝ) (hmono : Monotone knot)
    (lo hi : Fin (M + 1) → ℝ)
    (hlo_eq : ∀ j : Fin M, lo ⟨j.1 + 1, by omega⟩ = knot j)
    (hhi_eq : ∀ j : Fin M, hi ⟨j.1, by omega⟩ = knot j)
    {t : ℝ} (ht : t ∈ Set.Icc (lo ⟨0, Nat.zero_lt_succ M⟩) (hi ⟨M, Nat.lt_succ_self M⟩)) :
    let idx : Fin (M + 1) :=
      ⟨((Finset.univ : Finset (Fin M)).filter fun j ↦ knot j ≤ t).card,
        Nat.lt_of_le_of_lt (Finset.card_filter_le _ _) (by rw [Finset.card_fin]; omega)⟩
    t ∈ Set.Icc (lo idx) (hi idx) := by
  intro idx
  have hP : ∀ i j : Fin M, i ≤ j → knot j ≤ t → knot i ≤ t :=
    fun _ _ hij hj ↦ (hmono hij).trans hj
  have hc_le : idx.1 ≤ M := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin M)
  constructor
  · by_cases hc0 : idx.1 = 0
    · exact (Fin.ext hc0 : idx = ⟨0, Nat.zero_lt_succ M⟩) ▸ ht.1
    · have hc_pos : 0 < idx.1 := Nat.pos_of_ne_zero hc0
      have hsub_lt : idx.1 - 1 < M := (Nat.sub_lt hc_pos zero_lt_one).trans_le hc_le
      have hidx : idx = ⟨(⟨idx.1 - 1, hsub_lt⟩ : Fin M).1 + 1, by omega⟩ :=
        Fin.ext (Nat.sub_add_cancel hc_pos).symm
      rw [hidx, hlo_eq]; exact filter_antitone_mem_of_lt hP (Nat.sub_lt hc_pos zero_lt_one)
  · by_cases hcM : idx.1 = M
    · exact (Fin.ext hcM : idx = ⟨M, Nat.lt_succ_self M⟩) ▸ ht.2
    · have hlt : idx.1 < M := lt_of_le_of_ne hc_le hcM
      have hidx : idx = ⟨(⟨idx.1, hlt⟩ : Fin M).1, by omega⟩ := Fin.ext rfl
      rw [hidx, hhi_eq]; exact (lt_of_not_ge (filter_antitone_not_mem_of_le hP le_rfl)).le

private lemma piecewise_eval_eq_of_bounds {M : ℕ} (knot : Fin M → ℝ) (hknot : StrictMono knot)
    (poly : Fin (M + 1) → ℝ[X])
    (hmatch : ∀ j : Fin M, (poly ⟨j.1 + 1, by omega⟩).eval (knot j) =
      (poly ⟨j.1, by omega⟩).eval (knot j))
    (k : Fin (M + 1)) {t : ℝ}
    (hlo : ∀ _ : 0 < k.1, knot ⟨k.1 - 1, by omega⟩ ≤ t)
    (hhi : ∀ h : k.1 < M, t ≤ knot ⟨k.1, h⟩) :
    let idx : Fin (M + 1) :=
      ⟨((Finset.univ : Finset (Fin M)).filter fun j ↦ knot j ≤ t).card,
        Nat.lt_of_le_of_lt (Finset.card_filter_le _ _) (by rw [Finset.card_fin]; omega)⟩
    (poly idx).eval t = (poly k).eval t := by
  intro idx
  by_cases hlt : ∀ h : k.1 < M, t < knot ⟨k.1, h⟩
  · exact congrArg (fun i ↦ (poly i).eval t)
      (Fin.ext (segIdx_eq knot hknot.monotone t (by omega) hlo hlt))
  · push Not at hlt; obtain ⟨hkM, hle⟩ := hlt
    have heq : t = knot ⟨k.1, hkM⟩ := le_antisymm (hhi hkM) hle
    have hidx : idx = ⟨k.1 + 1, by omega⟩ := by
      refine Fin.ext (segIdx_eq knot hknot.monotone t (by omega) ?_ ?_)
      · intro _; exact (rfl :
          (⟨(⟨k.1 + 1, by omega⟩ : Fin (M + 1)).1 - 1, by omega⟩ : Fin M) = ⟨k.1, hkM⟩) ▸ hle
      · intro hk1; rw [heq]; exact hknot (Fin.mk_lt_mk.mpr (by dsimp; omega))
    rw [hidx, heq]; exact hmatch ⟨k.1, hkM⟩

private lemma continuousOn_iUnion_Icc {N : ℕ} {f : ℝ → ℝ} {a b : Fin N → ℝ}
    (hf : ∀ k : Fin N, ContinuousOn f (Set.Icc (a k) (b k))) :
    ContinuousOn f (⋃ k : Fin N, Set.Icc (a k) (b k)) := by
  have hpref : ∀ m : ℕ, m ≤ N →
      IsClosed {t : ℝ | ∃ k : Fin N, k.1 < m ∧ t ∈ Set.Icc (a k) (b k)} ∧
        ContinuousOn f {t : ℝ | ∃ k : Fin N, k.1 < m ∧ t ∈ Set.Icc (a k) (b k)} := by
    intro m; induction m with
    | zero =>
      intro _
      rw [show {t : ℝ | ∃ k : Fin N, k.1 < 0 ∧ t ∈ Set.Icc (a k) (b k)} = ∅ by ext; simp]
      exact ⟨isClosed_empty, continuousOn_empty f⟩
    | succ m ih =>
      intro hm; obtain ⟨ih_closed, ih_cont⟩ := ih (Nat.le_of_succ_le hm)
      let km : Fin N := ⟨m, hm⟩
      rw [show {t : ℝ | ∃ k : Fin N, k.1 < m + 1 ∧ t ∈ Set.Icc (a k) (b k)} =
          {t : ℝ | ∃ k : Fin N, k.1 < m ∧ t ∈ Set.Icc (a k) (b k)} ∪ Set.Icc (a km) (b km) by
        ext t; simp only [Set.mem_ofPred_eq, Set.mem_union]; refine ⟨?_, ?_⟩
        · rintro ⟨k, hk, ht⟩; rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
          · exact Or.inl ⟨k, hlt, ht⟩
          · exact Or.inr ((Fin.ext heq : k = km) ▸ ht)
        · rintro (⟨k, hk, ht⟩ | ht); exacts [⟨k, Nat.lt_succ_of_lt hk, ht⟩,
            ⟨km, Nat.lt_succ_self m, ht⟩]]
      exact ⟨ih_closed.union isClosed_Icc,
        ih_cont.union_of_isClosed (hf km) ih_closed isClosed_Icc⟩
  rw [show (⋃ k : Fin N, Set.Icc (a k) (b k)) =
      {t : ℝ | ∃ k : Fin N, k.1 < N ∧ t ∈ Set.Icc (a k) (b k)} by
    ext t; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨k, ht⟩ ↦ ⟨k, k.2, ht⟩, fun ⟨k, _, ht⟩ ↦ ⟨k, ht⟩⟩]
  exact (hpref N le_rfl).2

private lemma continuous_of_Iic_Icc_Ici {f : ℝ → ℝ} {a b c d : ℝ}
    (h1 : ContinuousOn f (Set.Iic b)) (h2 : ContinuousOn f (Set.Icc a d))
    (h3 : ContinuousOn f (Set.Ici c)) (hab : a ≤ b) (hcd : c ≤ d) : Continuous f := by
  have hunion := h1.union_of_isClosed (h2.union_of_isClosed h3 isClosed_Icc isClosed_Ici)
    isClosed_Iic (isClosed_Icc.union isClosed_Ici)
  rw [show Set.Iic b ∪ (Set.Icc a d ∪ Set.Ici c) = Set.univ by
    ext t; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici, Set.mem_univ, iff_true]
    rcases le_total t b with hb | hb
    · exact Or.inl hb
    · right; rcases le_total t d with hd | hd
      exacts [Or.inl ⟨hab.trans hb, hd⟩, Or.inr (hcd.trans hd)], continuousOn_univ] at hunion
  exact hunion

private lemma hasDerivWithinAt_poly_right {f : ℝ → ℝ} {p : ℝ[X]} {a b : ℝ} (hab : a < b)
    (heqOn : Set.EqOn f p.eval (Set.Icc a b)) :
    HasDerivWithinAt f (p.derivative.eval a) (Set.Ici a) a :=
  (p.hasDerivAt a).hasDerivWithinAt.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Ico_mem_nhdsGE hab)
      (fun _u hu ↦ heqOn (Set.Ico_subset_Icc_self hu))) (heqOn (Set.left_mem_Icc.mpr hab.le))

private lemma hasDerivWithinAt_poly_left {f : ℝ → ℝ} {p : ℝ[X]} {a b : ℝ} (hab : a < b)
    (heqOn : Set.EqOn f p.eval (Set.Icc a b)) :
    HasDerivWithinAt f (p.derivative.eval b) (Set.Iic b) b :=
  (p.hasDerivAt b).hasDerivWithinAt.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Ioc_mem_nhdsLE hab)
      (fun _u hu ↦ heqOn (Set.Ioc_subset_Icc_self hu))) (heqOn (Set.right_mem_Icc.mpr hab.le))

private lemma differentiableAt_iff_of_hasDerivWithinAt {f : ℝ → ℝ} {t₀ d₁ d₂ : ℝ}
    (h₁ : HasDerivWithinAt f d₁ (Set.Iic t₀) t₀)
    (h₂ : HasDerivWithinAt f d₂ (Set.Ici t₀) t₀) :
    DifferentiableAt ℝ f t₀ ↔ d₁ = d₂ := by
  constructor
  · intro hdiff
    have hd := hdiff.hasDerivAt
    exact ((uniqueDiffWithinAt_Iic t₀).eq_deriv (Set.Iic t₀) h₁ hd.hasDerivWithinAt).trans
      ((uniqueDiffWithinAt_Ici t₀).eq_deriv (Set.Ici t₀) h₂ hd.hasDerivWithinAt).symm
  · rintro rfl
    have hunion : HasDerivWithinAt f d₁ (Set.Iic t₀ ∪ Set.Ici t₀) t₀ := h₁.union h₂
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion; exact hunion.differentiableAt

end Helpers

section SlidingPiecewiseQuadratic

/-- Quadratic polynomial on the `k`-th sliding segment `[x_{k+1}, x_{k+2}]`, formed by averaging
the three-point quadratic Lagrange interpolant on `(x_k, y_k), (x_{k+1}, y_{k+1}), (x_{k+2},
y_{k+2})` with the secant line through `(x_{k+1}, y_{k+1})` and `(x_{k+2}, y_{k+2})`. -/
def slidingSegPoly {n : ℕ} (x y : Fin (n + 1) → ℝ) (k : Fin (n - 1)) : ℝ[X] :=
  segmentQuadPoly (x ⟨k.1, by omega⟩) (y ⟨k.1, by omega⟩)
    (x ⟨k.1 + 1, by omega⟩) (y ⟨k.1 + 1, by omega⟩)
    (x ⟨k.1 + 2, by omega⟩) (y ⟨k.1 + 2, by omega⟩)

/-- Definitional unfolding of `slidingSegPoly`. -/
theorem slidingSegPoly_def {n : ℕ} (x y : Fin (n + 1) → ℝ) (k : Fin (n - 1)) :
    slidingSegPoly x y k = segmentQuadPoly (x ⟨k.1, by omega⟩) (y ⟨k.1, by omega⟩)
      (x ⟨k.1 + 1, by omega⟩) (y ⟨k.1 + 1, by omega⟩)
      (x ⟨k.1 + 2, by omega⟩) (y ⟨k.1 + 2, by omega⟩) := rfl

/-- Pointwise evaluation of `slidingSegPoly x y k` at `t`. -/
@[simp, grind =]
theorem slidingSegPoly_eval {n : ℕ} (x y : Fin (n + 1) → ℝ) (k : Fin (n - 1)) (t : ℝ) :
    (slidingSegPoly x y k).eval t =
      (segmentQuadPoly (x ⟨k.1, by omega⟩) (y ⟨k.1, by omega⟩)
        (x ⟨k.1 + 1, by omega⟩) (y ⟨k.1 + 1, by omega⟩)
        (x ⟨k.1 + 2, by omega⟩) (y ⟨k.1 + 2, by omega⟩)).eval t := rfl

/-- Active sliding segment index in `Fin (n - 1)` assigned to `t : ℝ` relative to nodes
`x : Fin (n + 1) → ℝ` (`2 ≤ n`). -/
def slidingSegIdx {n : ℕ} (hn : 2 ≤ n) (x : Fin (n + 1) → ℝ) (t : ℝ) : Fin (n - 1) :=
  ⟨((Finset.univ : Finset (Fin (n - 2))).filter fun j ↦ x ⟨j.1 + 2, by omega⟩ ≤ t).card,
    Nat.lt_of_le_of_lt (Finset.card_filter_le _ _) (by rw [Finset.card_fin]; omega)⟩

/-- Definitional unfolding of `slidingSegIdx`. -/
theorem slidingSegIdx_def {n : ℕ} (hn : 2 ≤ n) (x : Fin (n + 1) → ℝ) (t : ℝ) :
    slidingSegIdx hn x t =
      ⟨((Finset.univ : Finset (Fin (n - 2))).filter fun j ↦ x ⟨j.1 + 2, by omega⟩ ≤ t).card,
        Nat.lt_of_le_of_lt (Finset.card_filter_le _ _) (by rw [Finset.card_fin]; omega)⟩ := rfl

/-- Underlying natural-number index of `slidingSegIdx hn x t`. -/
@[simp, grind =]
theorem slidingSegIdx_val {n : ℕ} (hn : 2 ≤ n) (x : Fin (n + 1) → ℝ) (t : ℝ) :
    (slidingSegIdx hn x t).1 =
      ((Finset.univ : Finset (Fin (n - 2))).filter fun j ↦ x ⟨j.1 + 2, by omega⟩ ≤ t).card := rfl

/-- Piecewise quadratic function built from the `(n - 1)` sliding Lagrange-secant average
segments on `n + 1` nodes `x, y : Fin (n + 1) → ℝ` (`2 ≤ n`). -/
def slidingSegmentedQuadratic {n : ℕ} (hn : 2 ≤ n) (x y : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  (slidingSegPoly x y (slidingSegIdx hn x t)).eval t

/-- Definitional unfolding of `slidingSegmentedQuadratic`. -/
theorem slidingSegmentedQuadratic_def {n : ℕ} (hn : 2 ≤ n) (x y : Fin (n + 1) → ℝ) (t : ℝ) :
    slidingSegmentedQuadratic hn x y t = (slidingSegPoly x y (slidingSegIdx hn x t)).eval t := rfl

/-- Pointwise evaluation of `slidingSegmentedQuadratic hn x y` at `t`. -/
@[simp, grind =]
theorem slidingSegmentedQuadratic_apply {n : ℕ} (hn : 2 ≤ n) (x y : Fin (n + 1) → ℝ) (t : ℝ) :
    slidingSegmentedQuadratic hn x y t = (slidingSegPoly x y (slidingSegIdx hn x t)).eval t := rfl

/-- Segmentwise derivative of `slidingSegmentedQuadratic hn x y`, given at each `t : ℝ` by
evaluating the formal derivative of the active segment polynomial `slidingSegPoly` at `t`. -/
def slidingSegmentedQuadraticDeriv {n : ℕ} (hn : 2 ≤ n) (x y : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  (slidingSegPoly x y (slidingSegIdx hn x t)).derivative.eval t

/-- Definitional unfolding of `slidingSegmentedQuadraticDeriv`. -/
theorem slidingSegmentedQuadraticDeriv_def {n : ℕ} (hn : 2 ≤ n) (x y : Fin (n + 1) → ℝ) (t : ℝ) :
    slidingSegmentedQuadraticDeriv hn x y t =
      (slidingSegPoly x y (slidingSegIdx hn x t)).derivative.eval t := rfl

/-- Pointwise evaluation of `slidingSegmentedQuadraticDeriv hn x y` at `t`. -/
@[simp, grind =]
theorem slidingSegmentedQuadraticDeriv_apply {n : ℕ} (hn : 2 ≤ n) (x y : Fin (n + 1) → ℝ) (t : ℝ) :
    slidingSegmentedQuadraticDeriv hn x y t =
      (slidingSegPoly x y (slidingSegIdx hn x t)).derivative.eval t := rfl

/-- Left-endpoint interpolation on the `k`-th sliding segment: `slidingSegPoly x y k` evaluates
to `y ⟨k.1 + 1, _⟩` at `x ⟨k.1 + 1, _⟩` when `x` is strictly increasing. -/
theorem slidingSegPoly_eval_left {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (n + 1) → ℝ) (k : Fin (n - 1)) :
    (slidingSegPoly x y k).eval (x ⟨k.1 + 1, by omega⟩) = y ⟨k.1 + 1, by omega⟩ :=
  segmentQuadPoly_eval_left _ _ _ _ _ _
    (hx.injective.ne (by simp)) (hx.injective.ne (by simp)) (hx.injective.ne (by simp))

/-- Right-endpoint interpolation on the `k`-th sliding segment: `slidingSegPoly x y k` evaluates
to `y ⟨k.1 + 2, _⟩` at `x ⟨k.1 + 2, _⟩` when `x` is strictly increasing. -/
theorem slidingSegPoly_eval_right {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (n + 1) → ℝ) (k : Fin (n - 1)) :
    (slidingSegPoly x y k).eval (x ⟨k.1 + 2, by omega⟩) = y ⟨k.1 + 2, by omega⟩ :=
  segmentQuadPoly_eval_right _ _ _ _ _ _
    (hx.injective.ne (by simp)) (hx.injective.ne (by simp)) (hx.injective.ne (by simp))

/-- Pointwise differentiability of the `k`-th sliding segment polynomial at any `t : ℝ`. -/
theorem hasDerivAt_slidingSegPoly {n : ℕ} (x y : Fin (n + 1) → ℝ) (k : Fin (n - 1)) (t : ℝ) :
    HasDerivAt (fun u ↦ (slidingSegPoly x y k).eval u)
      ((slidingSegPoly x y k).derivative.eval t) t := by
  simpa [slidingSegPoly_def] using
    hasDerivAt_segmentQuadPoly (x ⟨k.1, by omega⟩) (y ⟨k.1, by omega⟩)
      (x ⟨k.1 + 1, by omega⟩) (y ⟨k.1 + 1, by omega⟩)
      (x ⟨k.1 + 2, by omega⟩) (y ⟨k.1 + 2, by omega⟩) t

private lemma slidingSegmentedQuadratic_eq_of_bounds {n : ℕ} (hn : 2 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (y : Fin (n + 1) → ℝ)
    (k : Fin (n - 1)) {t : ℝ}
    (hlo : ∀ _ : 0 < k.1, x ⟨k.1 + 1, by omega⟩ ≤ t)
    (hhi : ∀ _ : k.1 < n - 2, t ≤ x ⟨k.1 + 2, by omega⟩) :
    slidingSegmentedQuadratic hn x y t = (slidingSegPoly x y k).eval t := by
  let knot : Fin (n - 2) → ℝ := fun j ↦ x ⟨j.1 + 2, by omega⟩
  let poly : Fin (n - 2 + 1) → ℝ[X] := fun i ↦ slidingSegPoly x y ⟨i.1, by omega⟩
  have hmatch : ∀ j : Fin (n - 2),
      (poly ⟨j.1 + 1, by omega⟩).eval (knot j) = (poly ⟨j.1, by omega⟩).eval (knot j) :=
    fun j ↦ (slidingSegPoly_eval_left hx y ⟨j.1 + 1, by omega⟩).trans
      (slidingSegPoly_eval_right hx y ⟨j.1, by omega⟩).symm
  have hk_lt : k.1 < n - 2 + 1 := by omega
  have h := piecewise_eval_eq_of_bounds knot (fun _ _ hij ↦ hx (Fin.mk_lt_mk.mpr (by omega)))
    poly hmatch ⟨k.1, hk_lt⟩
    (fun hk0 ↦ by dsimp at hk0; convert hlo hk0 using 2; exact Fin.ext (by dsimp; omega))
    (fun hkM ↦ hhi hkM)
  have hidx_eq : slidingSegIdx hn x t =
      ⟨((Finset.univ : Finset (Fin (n - 2))).filter fun j ↦ knot j ≤ t).card,
        Nat.lt_of_le_of_lt (Finset.card_filter_le _ _) (by rw [Finset.card_fin]; omega)⟩ :=
    Fin.ext rfl
  rw [slidingSegmentedQuadratic_apply, hidx_eq, h]

private lemma slidingSegIdx_mem_Icc {n : ℕ} (hn : 2 ≤ n) {x : Fin (n + 1) → ℝ}
    (hx : StrictMono x) {t : ℝ}
    (ht : t ∈ Set.Icc (x ⟨1, by omega⟩) (x ⟨n, by omega⟩)) :
    t ∈ Set.Icc (x ⟨(slidingSegIdx hn x t).1 + 1, by omega⟩)
      (x ⟨(slidingSegIdx hn x t).1 + 2, by omega⟩) := by
  let lo : Fin (n - 2 + 1) → ℝ := fun k ↦ x ⟨k.1 + 1, by omega⟩
  let hi : Fin (n - 2 + 1) → ℝ := fun k ↦ x ⟨k.1 + 2, by omega⟩
  have hhi_eq : hi ⟨n - 2, Nat.lt_succ_self _⟩ = x ⟨n, by omega⟩ :=
    congrArg x (Fin.ext (by dsimp [hi]; omega))
  exact segIdx_mem_Icc (fun j : Fin (n - 2) ↦ x ⟨j.1 + 2, by omega⟩)
    (fun _ _ hij ↦ hx.monotone (Fin.mk_le_mk.mpr (by omega))) lo hi
    (fun _ ↦ rfl) (fun _ ↦ rfl) ⟨ht.1, ht.2.trans_eq hhi_eq.symm⟩

/-- On each segment `[x_{k+1}, x_{k+2}]`, `slidingSegmentedQuadratic hn x y` coincides with the
`k`-th segment polynomial `(slidingSegPoly x y k).eval`. -/
theorem slidingSegmentedQuadratic_eqOn_Icc {n : ℕ} (hn : 2 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (y : Fin (n + 1) → ℝ)
    (k : Fin (n - 1)) {t : ℝ}
    (ht : t ∈ Set.Icc (x ⟨k.1 + 1, by omega⟩) (x ⟨k.1 + 2, by omega⟩)) :
    slidingSegmentedQuadratic hn x y t = (slidingSegPoly x y k).eval t :=
  slidingSegmentedQuadratic_eq_of_bounds hn hx y k (fun _ ↦ ht.1) (fun _ ↦ ht.2)

/-- On `(-∞, x_2]`, `slidingSegmentedQuadratic hn x y` agrees with the first segment
polynomial `(slidingSegPoly x y ⟨0, _⟩).eval`. -/
theorem slidingSegmentedQuadratic_eqOn_Iic_first {n : ℕ} (hn : 2 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (y : Fin (n + 1) → ℝ)
    {t : ℝ} (ht : t ≤ x ⟨2, by omega⟩) :
    slidingSegmentedQuadratic hn x y t = (slidingSegPoly x y ⟨0, by omega⟩).eval t :=
  slidingSegmentedQuadratic_eq_of_bounds hn hx y ⟨0, by omega⟩
    (fun h ↦ False.elim (Nat.not_lt_zero _ h)) (fun _ ↦ ht)

/-- On `[x_{n-1}, ∞)`, `slidingSegmentedQuadratic hn x y` agrees with the last segment
polynomial `(slidingSegPoly x y ⟨n - 2, _⟩).eval`. -/
theorem slidingSegmentedQuadratic_eqOn_Ici_last {n : ℕ} (hn : 2 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (y : Fin (n + 1) → ℝ)
    {t : ℝ} (ht : x ⟨n - 1, by omega⟩ ≤ t) :
    slidingSegmentedQuadratic hn x y t = (slidingSegPoly x y ⟨n - 2, by omega⟩).eval t :=
  slidingSegmentedQuadratic_eq_of_bounds hn hx y ⟨n - 2, by omega⟩
    (fun _ ↦ by convert ht using 2; exact Fin.ext (by dsimp; omega))
    (fun h ↦ False.elim (lt_irrefl _ h))

/-- At every node `x j` with `1 ≤ j.1`, `slidingSegmentedQuadratic hn x y (x j) = y j`. -/
theorem slidingSegmentedQuadratic_at_node {n : ℕ} (hn : 2 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (y : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) (hj : 1 ≤ j.1) :
    slidingSegmentedQuadratic hn x y (x j) = y j := by
  by_cases hjn : j.1 < n
  · let k : Fin (n - 1) := ⟨j.1 - 1, by omega⟩
    rw [(Fin.ext (by dsimp [k]; omega) : j = ⟨k.1 + 1, by omega⟩),
      slidingSegmentedQuadratic_eqOn_Icc hn hx y k
        ⟨le_rfl, (hx (Fin.mk_lt_mk.mpr (by omega))).le⟩]
    exact slidingSegPoly_eval_left hx y k
  · let k : Fin (n - 1) := ⟨n - 2, by omega⟩
    rw [(Fin.ext (by dsimp [k]; omega) : j = ⟨k.1 + 2, by omega⟩),
      slidingSegmentedQuadratic_eqOn_Icc hn hx y k
        ⟨(hx (Fin.mk_lt_mk.mpr (by omega))).le, le_rfl⟩]
    exact slidingSegPoly_eval_right hx y k

/-- Continuity of `slidingSegmentedQuadratic hn x y` on `[x_1, x_n]`. -/
theorem continuousOn_slidingSegmentedQuadratic {n : ℕ} (hn : 2 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (y : Fin (n + 1) → ℝ) :
    ContinuousOn (slidingSegmentedQuadratic hn x y)
      (Set.Icc (x ⟨1, by omega⟩) (x ⟨n, by omega⟩)) :=
  (continuousOn_iUnion_Icc fun k : Fin (n - 1) ↦
    (slidingSegPoly x y k).continuous.continuousOn.congr
      (fun _t ht ↦ slidingSegmentedQuadratic_eqOn_Icc hn hx y k ht)).mono
    (fun t ht ↦ Set.mem_iUnion.mpr ⟨slidingSegIdx hn x t, slidingSegIdx_mem_Icc hn hx ht⟩)

/-- Global continuity on `ℝ` of the sliding segmented quadratic `slidingSegmentedQuadratic hn x y`
for strictly increasing nodes `x`. -/
theorem theorem_2_3_sliding_continuous {n : ℕ} (hn : 2 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (y : Fin (n + 1) → ℝ) :
    Continuous (slidingSegmentedQuadratic hn x y) :=
  continuous_of_Iic_Icc_Ici
    ((slidingSegPoly x y ⟨0, by omega⟩).continuous.continuousOn.congr
      (fun _t ht ↦ slidingSegmentedQuadratic_eqOn_Iic_first hn hx y ht))
    (continuousOn_slidingSegmentedQuadratic hn hx y)
    ((slidingSegPoly x y ⟨n - 2, by omega⟩).continuous.continuousOn.congr
      (fun _t ht ↦ slidingSegmentedQuadratic_eqOn_Ici_last hn hx y ht))
    (hx.monotone (Fin.mk_le_mk.mpr (by omega))) (hx.monotone (Fin.mk_le_mk.mpr (by omega)))

/-- Left-hand limit of `slidingSegmentedQuadratic hn x y` at any `t₀ : ℝ` equals
`slidingSegmentedQuadratic hn x y t₀`. -/
theorem tendsto_slidingSegmentedQuadratic_nhdsWithin_lt {n : ℕ} (hn : 2 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (y : Fin (n + 1) → ℝ) (t₀ : ℝ) :
    Filter.Tendsto (slidingSegmentedQuadratic hn x y) (nhdsWithin t₀ (Set.Iio t₀))
      (nhds (slidingSegmentedQuadratic hn x y t₀)) :=
  (theorem_2_3_sliding_continuous hn hx y).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Right-hand limit of `slidingSegmentedQuadratic hn x y` at any `t₀ : ℝ` equals
`slidingSegmentedQuadratic hn x y t₀`. -/
theorem tendsto_slidingSegmentedQuadratic_nhdsWithin_gt {n : ℕ} (hn : 2 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (y : Fin (n + 1) → ℝ) (t₀ : ℝ) :
    Filter.Tendsto (slidingSegmentedQuadratic hn x y) (nhdsWithin t₀ (Set.Ioi t₀))
      (nhds (slidingSegmentedQuadratic hn x y t₀)) :=
  (theorem_2_3_sliding_continuous hn hx y).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- On each open segment `(x_{k+1}, x_{k+2})`, `slidingSegmentedQuadratic hn x y` is smooth of
order `⊤`. -/
theorem theorem_2_3_sliding_smooth_on_segments {n : ℕ} (hn : 2 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (y : Fin (n + 1) → ℝ)
    (k : Fin (n - 1)) :
    ContDiffOn ℝ ⊤ (slidingSegmentedQuadratic hn x y)
      (Set.Ioo (x ⟨k.1 + 1, by omega⟩) (x ⟨k.1 + 2, by omega⟩)) := by
  have hpoly : ContDiff ℝ ⊤ (fun t ↦ (slidingSegPoly x y k).eval t) := by
    simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) (slidingSegPoly x y k) ⊤
  exact hpoly.contDiffOn.congr
    (fun _t ht ↦ slidingSegmentedQuadratic_eqOn_Icc hn hx y k (Set.Ioo_subset_Icc_self ht))

/-- On each open segment `(x_{k+1}, x_{k+2})`, `slidingSegmentedQuadratic hn x y` is
differentiable. -/
theorem differentiableOn_slidingSegmentedQuadratic_Ioo {n : ℕ} (hn : 2 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (y : Fin (n + 1) → ℝ)
    (k : Fin (n - 1)) :
    DifferentiableOn ℝ (slidingSegmentedQuadratic hn x y)
      (Set.Ioo (x ⟨k.1 + 1, by omega⟩) (x ⟨k.1 + 2, by omega⟩)) :=
  (theorem_2_3_sliding_smooth_on_segments hn hx y k).differentiableOn (by simp)

/-- Pointwise derivative of `slidingSegmentedQuadratic hn x y` on the open segment
`(x_{k+1}, x_{k+2})`. -/
theorem hasDerivAt_slidingSegmentedQuadratic_Ioo {n : ℕ} (hn : 2 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (y : Fin (n + 1) → ℝ)
    (k : Fin (n - 1)) {t : ℝ}
    (ht : t ∈ Set.Ioo (x ⟨k.1 + 1, by omega⟩) (x ⟨k.1 + 2, by omega⟩)) :
    HasDerivAt (slidingSegmentedQuadratic hn x y)
      ((slidingSegPoly x y k).derivative.eval t) t :=
  (hasDerivAt_slidingSegPoly x y k t).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)
      (fun _u hu ↦ slidingSegmentedQuadratic_eqOn_Icc hn hx y k (Set.Ioo_subset_Icc_self hu)))

/-- Right-hand derivative of `slidingSegmentedQuadratic hn x y` at the left endpoint `x_{k+1}`
of the `k`-th segment within `[x_{k+1}, ∞)`. -/
theorem hasDerivWithinAt_slidingSegmentedQuadratic_right {n : ℕ} (hn : 2 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (y : Fin (n + 1) → ℝ)
    (k : Fin (n - 1)) :
    HasDerivWithinAt (slidingSegmentedQuadratic hn x y)
      ((slidingSegPoly x y k).derivative.eval (x ⟨k.1 + 1, by omega⟩))
      (Set.Ici (x ⟨k.1 + 1, by omega⟩)) (x ⟨k.1 + 1, by omega⟩) :=
  hasDerivWithinAt_poly_right (hx (Fin.mk_lt_mk.mpr (by omega)))
    (fun _u hu ↦ slidingSegmentedQuadratic_eqOn_Icc hn hx y k hu)

/-- Left-hand derivative of `slidingSegmentedQuadratic hn x y` at the right endpoint `x_{k+2}`
of the `k`-th segment within `(-∞, x_{k+2}]`. -/
theorem hasDerivWithinAt_slidingSegmentedQuadratic_left {n : ℕ} (hn : 2 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (y : Fin (n + 1) → ℝ)
    (k : Fin (n - 1)) :
    HasDerivWithinAt (slidingSegmentedQuadratic hn x y)
      ((slidingSegPoly x y k).derivative.eval (x ⟨k.1 + 2, by omega⟩))
      (Set.Iic (x ⟨k.1 + 2, by omega⟩)) (x ⟨k.1 + 2, by omega⟩) :=
  hasDerivWithinAt_poly_left (hx (Fin.mk_lt_mk.mpr (by omega)))
    (fun _u hu ↦ slidingSegmentedQuadratic_eqOn_Icc hn hx y k hu)

private lemma hasDerivWithinAt_slidingSegmentedQuadratic_Ioi {n : ℕ} (hn : 2 ≤ n)
    (x y : Fin (n + 1) → ℝ) (t : ℝ) :
    HasDerivWithinAt (slidingSegmentedQuadratic hn x y)
      (slidingSegmentedQuadraticDeriv hn x y t) (Set.Ioi t) t := by
  let F := (Finset.univ : Finset (Fin (n - 2))).filter fun j ↦ t < x ⟨j.1 + 2, by omega⟩
  have hS_mem : (Set.Ioi t ∩ ⋂ j ∈ F, Set.Iio (x ⟨j.1 + 2, by omega⟩)) ∈
      nhdsWithin t (Set.Ioi t) :=
    Filter.inter_mem self_mem_nhdsWithin ((Filter.biInter_finset_mem F).mpr fun j hj ↦
      nhdsWithin_le_nhds (Iio_mem_nhds (Finset.mem_filter.mp hj).2))
  have hidx_eq : ∀ u ∈ Set.Ioi t ∩ ⋂ j ∈ F, Set.Iio (x ⟨j.1 + 2, by omega⟩),
      slidingSegIdx hn x u = slidingSegIdx hn x t := by
    intro u hu; ext; simp only [slidingSegIdx_val]; congr 1
    refine Finset.filter_congr fun j _ ↦ ⟨fun hju ↦ ?_, fun hjt ↦ hjt.trans hu.1.le⟩
    by_contra hjt; have huI := hu.2; simp only [Set.mem_iInter] at huI
    exact (hju.trans_lt (huI j (Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, lt_of_not_ge hjt⟩))).false
  have hderiv : HasDerivWithinAt (fun u ↦ (slidingSegPoly x y (slidingSegIdx hn x t)).eval u)
      (slidingSegmentedQuadraticDeriv hn x y t) (Set.Ioi t) t :=
    (hasDerivAt_slidingSegPoly x y (slidingSegIdx hn x t) t).hasDerivWithinAt
  exact hderiv.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hS_mem fun u hu ↦ by
    rw [slidingSegmentedQuadratic_apply, hidx_eq u hu]) rfl

private lemma intervalIntegrable_slidingSegmentedQuadraticDeriv {n : ℕ} (hn : 2 ≤ n)
    (x y : Fin (n + 1) → ℝ) (a b : ℝ) :
    IntervalIntegrable (slidingSegmentedQuadraticDeriv hn x y) MeasureTheory.volume a b := by
  have hidx_meas : Measurable (fun t : ℝ ↦ (slidingSegIdx hn x t).1) := by
    rw [show (fun t : ℝ ↦ (slidingSegIdx hn x t).1) = fun t : ℝ ↦ ∑ j : Fin (n - 2),
        if x ⟨j.1 + 2, by omega⟩ ≤ t then (1 : ℕ) else 0 by
      ext t; rw [slidingSegIdx_val, Finset.card_filter]]
    exact Finset.measurable_sum Finset.univ fun _ _ ↦
      Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hmeas : Measurable (slidingSegmentedQuadraticDeriv hn x y) := by
    rw [show slidingSegmentedQuadraticDeriv hn x y = fun t : ℝ ↦ ∑ k : Fin (n - 1),
        if slidingSegIdx hn x t = k then (slidingSegPoly x y k).derivative.eval t else 0 by
      ext t; simp [slidingSegmentedQuadraticDeriv_apply]]
    refine Finset.measurable_sum Finset.univ fun k _ ↦ Measurable.ite ?_
      (slidingSegPoly x y k).derivative.continuous.measurable measurable_const
    rw [show {t : ℝ | slidingSegIdx hn x t = k} = {t : ℝ | (slidingSegIdx hn x t).1 = k.1} by
      ext t; exact Fin.ext_iff]
    exact hidx_meas (MeasurableSet.singleton k.1)
  have hcont : Continuous (fun t : ℝ ↦
      ∑ k : Fin (n - 1), ‖(slidingSegPoly x y k).derivative.eval t‖) := by
    rw [show (fun t : ℝ ↦ ∑ k : Fin (n - 1), ‖(slidingSegPoly x y k).derivative.eval t‖) =
        ∑ k : Fin (n - 1), fun t : ℝ ↦ ‖(slidingSegPoly x y k).derivative.eval t‖ by ext t; simp]
    exact Finset.sum_induction _ (fun g : ℝ → ℝ ↦ Continuous g)
      (fun _ _ ha hb ↦ ha.add hb) continuous_const
      fun k _ ↦ (slidingSegPoly x y k).derivative.continuous.norm
  refine (hcont.intervalIntegrable a b).mono_fun' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [slidingSegmentedQuadraticDeriv_apply]
  exact Finset.single_le_sum
    (f := fun k : Fin (n - 1) ↦ ‖(slidingSegPoly x y k).derivative.eval t‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (slidingSegIdx hn x t))

/-- Fundamental Theorem of Calculus on `[x_1, x_n]` for `slidingSegmentedQuadratic hn x y` and
its segmentwise derivative `slidingSegmentedQuadraticDeriv hn x y`. -/
theorem slidingSegmentedQuadratic_ftc {n : ℕ} (hn : 2 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (y : Fin (n + 1) → ℝ)
    {a b : ℝ}
    (ha : a ∈ Set.Icc (x ⟨1, by omega⟩) (x ⟨n, by omega⟩))
    (hb : b ∈ Set.Icc (x ⟨1, by omega⟩) (x ⟨n, by omega⟩)) :
    slidingSegmentedQuadratic hn x y b - slidingSegmentedQuadratic hn x y a =
      ∫ t in a..b, slidingSegmentedQuadraticDeriv hn x y t :=
  (intervalIntegral.integral_eq_sub_of_hasDeriv_right
    ((continuousOn_slidingSegmentedQuadratic hn hx y).mono (Set.uIcc_subset_Icc ha hb))
    (fun t _ ↦ hasDerivWithinAt_slidingSegmentedQuadratic_Ioi hn x y t)
    (intervalIntegrable_slidingSegmentedQuadraticDeriv hn x y a b)).symm

/-- Differentiability of `slidingSegmentedQuadratic hn x y` at an interior knot `x_{k+2}` (`k :
Fin (n - 2)`) holds if and only if the left and right segment derivatives agree at `x_{k+2}`. -/
theorem differentiableAt_sliding_knot_iff {n : ℕ} (hn : 2 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (y : Fin (n + 1) → ℝ) (k : Fin (n - 2)) :
    DifferentiableAt ℝ (slidingSegmentedQuadratic hn x y) (x ⟨k.1 + 2, by omega⟩) ↔
      (slidingSegPoly x y ⟨k.1, by omega⟩).derivative.eval (x ⟨k.1 + 2, by omega⟩) =
        (slidingSegPoly x y ⟨k.1 + 1, by omega⟩).derivative.eval (x ⟨k.1 + 2, by omega⟩) :=
  differentiableAt_iff_of_hasDerivWithinAt
    (hasDerivWithinAt_slidingSegmentedQuadratic_left hn hx y ⟨k.1, by omega⟩)
    (hasDerivWithinAt_slidingSegmentedQuadratic_right hn hx y ⟨k.1 + 1, by omega⟩)

/-- Explicit witness (`n = 3`, `x = ![0, 1, 2, 3]`, `y = ![0, 1, 8, 27]`) showing that
`slidingSegmentedQuadratic` is continuous on `ℝ` yet fails to be differentiable at the interior
knot `x 2 = 2`. -/
theorem exists_non_differentiable_sliding_knot :
    ∃ (n : ℕ) (hn : 2 ≤ n) (x y : Fin (n + 1) → ℝ) (k : Fin (n - 2)),
      StrictMono x ∧ Continuous (slidingSegmentedQuadratic hn x y) ∧
        ¬ DifferentiableAt ℝ (slidingSegmentedQuadratic hn x y) (x ⟨k.1 + 2, by omega⟩) := by
  let x : Fin 4 → ℝ := ![0, 1, 2, 3]
  let y : Fin 4 → ℝ := ![0, 1, 8, 27]
  have hx : StrictMono x := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp at hab <;> norm_num [x]
  refine ⟨3, (by decide : 2 ≤ 3), x, y, ⟨0, by decide⟩, hx,
    theorem_2_3_sliding_continuous (by decide) hx y, ?_⟩
  rw [differentiableAt_sliding_knot_iff (by decide) hx y ⟨0, by decide⟩]
  have h0 : (slidingSegPoly x y ⟨0, by decide⟩).derivative.eval (x ⟨0 + 2, by decide⟩) =
      (17 / 2 : ℝ) := by
    rw [slidingSegPoly_def, segmentQuadPoly_derivative_eval,
      segmentQuadPoly_coeff_two _ _ _ _ _ _ (by norm_num [x]) (by norm_num [x]) (by norm_num [x]),
      segmentQuadPoly_coeff_one _ _ _ _ _ _ (by norm_num [x]) (by norm_num [x]) (by norm_num [x])]
    simp [x, y]; norm_num
  have h1 : (slidingSegPoly x y ⟨0 + 1, by decide⟩).derivative.eval (x ⟨0 + 2, by decide⟩) =
      (16 : ℝ) := by
    rw [slidingSegPoly_def, segmentQuadPoly_derivative_eval,
      segmentQuadPoly_coeff_two _ _ _ _ _ _ (by norm_num [x]) (by norm_num [x]) (by norm_num [x]),
      segmentQuadPoly_coeff_one _ _ _ _ _ _ (by norm_num [x]) (by norm_num [x]) (by norm_num [x])]
    simp [x, y]; norm_num
  rw [h0, h1]; norm_num

end SlidingPiecewiseQuadratic

section MacroPiecewiseQuadratic

/-- Quadratic Lagrange interpolating polynomial on the `j`-th macro-segment `[x_{2j}, x_{2j+2}]`
passing through `(x_{2j}, y_{2j})`, `(x_{2j+1}, y_{2j+1})`, and `(x_{2j+2}, y_{2j+2})`. -/
def macroSegPoly {m : ℕ} (x y : Fin (2 * m + 1) → ℝ) (j : Fin m) : ℝ[X] :=
  quadLagrangePoly (x ⟨2 * j.1, by omega⟩) (y ⟨2 * j.1, by omega⟩)
    (x ⟨2 * j.1 + 1, by omega⟩) (y ⟨2 * j.1 + 1, by omega⟩)
    (x ⟨2 * j.1 + 2, by omega⟩) (y ⟨2 * j.1 + 2, by omega⟩)

/-- Definitional unfolding of `macroSegPoly`. -/
theorem macroSegPoly_def {m : ℕ} (x y : Fin (2 * m + 1) → ℝ) (j : Fin m) :
    macroSegPoly x y j =
      quadLagrangePoly (x ⟨2 * j.1, by omega⟩) (y ⟨2 * j.1, by omega⟩)
        (x ⟨2 * j.1 + 1, by omega⟩) (y ⟨2 * j.1 + 1, by omega⟩)
        (x ⟨2 * j.1 + 2, by omega⟩) (y ⟨2 * j.1 + 2, by omega⟩) := rfl

/-- Pointwise evaluation of `macroSegPoly x y j` at `t`. -/
@[simp, grind =]
theorem macroSegPoly_eval {m : ℕ} (x y : Fin (2 * m + 1) → ℝ) (j : Fin m) (t : ℝ) :
    (macroSegPoly x y j).eval t =
      (quadLagrangePoly (x ⟨2 * j.1, by omega⟩) (y ⟨2 * j.1, by omega⟩)
        (x ⟨2 * j.1 + 1, by omega⟩) (y ⟨2 * j.1 + 1, by omega⟩)
        (x ⟨2 * j.1 + 2, by omega⟩) (y ⟨2 * j.1 + 2, by omega⟩)).eval t := rfl

/-- Active non-overlapping macro-segment index in `Fin m` assigned to `t : ℝ` relative to nodes
`x : Fin (2 * m + 1) → ℝ` (`1 ≤ m`). -/
def macroSegIdx {m : ℕ} (hm : 1 ≤ m) (x : Fin (2 * m + 1) → ℝ) (t : ℝ) : Fin m :=
  ⟨((Finset.univ : Finset (Fin (m - 1))).filter
      fun j ↦ x ⟨2 * (j.1 + 1), by omega⟩ ≤ t).card,
    Nat.lt_of_le_of_lt (Finset.card_filter_le _ _) (by rw [Finset.card_fin]; omega)⟩

/-- Definitional unfolding of `macroSegIdx`. -/
theorem macroSegIdx_def {m : ℕ} (hm : 1 ≤ m) (x : Fin (2 * m + 1) → ℝ) (t : ℝ) :
    macroSegIdx hm x t =
      ⟨((Finset.univ : Finset (Fin (m - 1))).filter
          fun j ↦ x ⟨2 * (j.1 + 1), by omega⟩ ≤ t).card,
        Nat.lt_of_le_of_lt (Finset.card_filter_le _ _) (by rw [Finset.card_fin]; omega)⟩ := rfl

/-- Underlying natural-number index of `macroSegIdx hm x t`. -/
@[simp, grind =]
theorem macroSegIdx_val {m : ℕ} (hm : 1 ≤ m) (x : Fin (2 * m + 1) → ℝ) (t : ℝ) :
    (macroSegIdx hm x t).1 =
      ((Finset.univ : Finset (Fin (m - 1))).filter
        fun j ↦ x ⟨2 * (j.1 + 1), by omega⟩ ≤ t).card := rfl

/-- Piecewise quadratic function built from `m` non-overlapping three-point quadratic Lagrange
segments on `2 * m + 1` nodes `x, y : Fin (2 * m + 1) → ℝ` (`1 ≤ m`). -/
def macroSegmentedQuadratic {m : ℕ} (hm : 1 ≤ m) (x y : Fin (2 * m + 1) → ℝ) (t : ℝ) : ℝ :=
  (macroSegPoly x y (macroSegIdx hm x t)).eval t

/-- Definitional unfolding of `macroSegmentedQuadratic`. -/
theorem macroSegmentedQuadratic_def {m : ℕ} (hm : 1 ≤ m)
    (x y : Fin (2 * m + 1) → ℝ) (t : ℝ) :
    macroSegmentedQuadratic hm x y t = (macroSegPoly x y (macroSegIdx hm x t)).eval t := rfl

/-- Pointwise evaluation of `macroSegmentedQuadratic hm x y` at `t`. -/
@[simp, grind =]
theorem macroSegmentedQuadratic_apply {m : ℕ} (hm : 1 ≤ m)
    (x y : Fin (2 * m + 1) → ℝ) (t : ℝ) :
    macroSegmentedQuadratic hm x y t = (macroSegPoly x y (macroSegIdx hm x t)).eval t := rfl

/-- Left-endpoint interpolation on the `j`-th macro-segment: `macroSegPoly x y j` evaluates to
`y ⟨2 * j.1, _⟩` at `x ⟨2 * j.1, _⟩` when `x` is strictly increasing. -/
theorem macroSegPoly_eval_zero {m : ℕ} {x : Fin (2 * m + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (2 * m + 1) → ℝ) (j : Fin m) :
    (macroSegPoly x y j).eval (x ⟨2 * j.1, by omega⟩) = y ⟨2 * j.1, by omega⟩ :=
  quadLagrangePoly_eval_zero _ _ _ _ _ _
    (hx.injective.ne (by simp)) (hx.injective.ne (by simp)) (hx.injective.ne (by simp))

/-- Midpoint interpolation on the `j`-th macro-segment: `macroSegPoly x y j` evaluates to
`y ⟨2 * j.1 + 1, _⟩` at `x ⟨2 * j.1 + 1, _⟩` when `x` is strictly increasing. -/
theorem macroSegPoly_eval_one {m : ℕ} {x : Fin (2 * m + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (2 * m + 1) → ℝ) (j : Fin m) :
    (macroSegPoly x y j).eval (x ⟨2 * j.1 + 1, by omega⟩) = y ⟨2 * j.1 + 1, by omega⟩ :=
  quadLagrangePoly_eval_one _ _ _ _ _ _
    (hx.injective.ne (by simp)) (hx.injective.ne (by simp)) (hx.injective.ne (by simp))

/-- Right-endpoint interpolation on the `j`-th macro-segment: `macroSegPoly x y j` evaluates to
`y ⟨2 * j.1 + 2, _⟩` at `x ⟨2 * j.1 + 2, _⟩` when `x` is strictly increasing. -/
theorem macroSegPoly_eval_two {m : ℕ} {x : Fin (2 * m + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (2 * m + 1) → ℝ) (j : Fin m) :
    (macroSegPoly x y j).eval (x ⟨2 * j.1 + 2, by omega⟩) = y ⟨2 * j.1 + 2, by omega⟩ :=
  quadLagrangePoly_eval_two _ _ _ _ _ _
    (hx.injective.ne (by simp)) (hx.injective.ne (by simp)) (hx.injective.ne (by simp))

private lemma macroSegmentedQuadratic_eq_of_bounds {m : ℕ} (hm : 1 ≤ m)
    {x : Fin (2 * m + 1) → ℝ} (hx : StrictMono x) (y : Fin (2 * m + 1) → ℝ)
    (j : Fin m) {t : ℝ}
    (hlo : ∀ _ : 0 < j.1, x ⟨2 * j.1, by omega⟩ ≤ t)
    (hhi : ∀ _ : j.1 < m - 1, t ≤ x ⟨2 * j.1 + 2, by omega⟩) :
    macroSegmentedQuadratic hm x y t = (macroSegPoly x y j).eval t := by
  let knot : Fin (m - 1) → ℝ := fun i ↦ x ⟨2 * (i.1 + 1), by omega⟩
  let poly : Fin (m - 1 + 1) → ℝ[X] := fun i ↦ macroSegPoly x y ⟨i.1, by omega⟩
  have hmatch : ∀ i : Fin (m - 1),
      (poly ⟨i.1 + 1, by omega⟩).eval (knot i) = (poly ⟨i.1, by omega⟩).eval (knot i) :=
    fun i ↦ (macroSegPoly_eval_zero hx y ⟨i.1 + 1, by omega⟩).trans
      (macroSegPoly_eval_two hx y ⟨i.1, by omega⟩).symm
  have hj_lt : j.1 < m - 1 + 1 := by omega
  have h := piecewise_eval_eq_of_bounds knot (fun _ _ hij ↦ hx (Fin.mk_lt_mk.mpr (by omega)))
    poly hmatch ⟨j.1, hj_lt⟩
    (fun hj0 ↦ by dsimp at hj0; convert hlo hj0 using 2; exact Fin.ext (by dsimp; omega))
    (fun hjM ↦ hhi hjM)
  have hidx_eq : macroSegIdx hm x t =
      ⟨((Finset.univ : Finset (Fin (m - 1))).filter fun i ↦ knot i ≤ t).card,
        Nat.lt_of_le_of_lt (Finset.card_filter_le _ _) (by rw [Finset.card_fin]; omega)⟩ :=
    Fin.ext rfl
  rw [macroSegmentedQuadratic_apply, hidx_eq, h]

private lemma macroSegIdx_mem_Icc {m : ℕ} (hm : 1 ≤ m) {x : Fin (2 * m + 1) → ℝ}
    (hx : StrictMono x) {t : ℝ}
    (ht : t ∈ Set.Icc (x ⟨0, by omega⟩) (x ⟨2 * m, by omega⟩)) :
    t ∈ Set.Icc (x ⟨2 * (macroSegIdx hm x t).1, by omega⟩)
      (x ⟨2 * (macroSegIdx hm x t).1 + 2, by omega⟩) := by
  let lo : Fin (m - 1 + 1) → ℝ := fun k ↦ x ⟨2 * k.1, by omega⟩
  let hi : Fin (m - 1 + 1) → ℝ := fun k ↦ x ⟨2 * k.1 + 2, by omega⟩
  have hhi_eq : hi ⟨m - 1, Nat.lt_succ_self _⟩ = x ⟨2 * m, by omega⟩ :=
    congrArg x (Fin.ext (by dsimp [hi]; omega))
  exact segIdx_mem_Icc (fun j : Fin (m - 1) ↦ x ⟨2 * (j.1 + 1), by omega⟩)
    (fun _ _ hij ↦ hx.monotone (Fin.mk_le_mk.mpr (by omega))) lo hi
    (fun _ ↦ rfl) (fun _ ↦ rfl) ⟨ht.1, ht.2.trans_eq hhi_eq.symm⟩

/-- On each macro-segment `[x_{2j}, x_{2j+2}]`, `macroSegmentedQuadratic hm x y` coincides with
the `j`-th Lagrange quadratic `(macroSegPoly x y j).eval`. -/
theorem macroSegmentedQuadratic_eqOn_Icc {m : ℕ} (hm : 1 ≤ m)
    {x : Fin (2 * m + 1) → ℝ} (hx : StrictMono x) (y : Fin (2 * m + 1) → ℝ)
    (j : Fin m) {t : ℝ}
    (ht : t ∈ Set.Icc (x ⟨2 * j.1, by omega⟩) (x ⟨2 * j.1 + 2, by omega⟩)) :
    macroSegmentedQuadratic hm x y t = (macroSegPoly x y j).eval t :=
  macroSegmentedQuadratic_eq_of_bounds hm hx y j (fun _ ↦ ht.1) (fun _ ↦ ht.2)

/-- On `(-∞, x_2]`, `macroSegmentedQuadratic hm x y` agrees with the first macro-segment
polynomial `(macroSegPoly x y ⟨0, _⟩).eval`. -/
theorem macroSegmentedQuadratic_eqOn_Iic_first {m : ℕ} (hm : 1 ≤ m)
    {x : Fin (2 * m + 1) → ℝ} (hx : StrictMono x) (y : Fin (2 * m + 1) → ℝ)
    {t : ℝ} (ht : t ≤ x ⟨2, by omega⟩) :
    macroSegmentedQuadratic hm x y t = (macroSegPoly x y ⟨0, by omega⟩).eval t :=
  macroSegmentedQuadratic_eq_of_bounds hm hx y ⟨0, by omega⟩
    (fun h ↦ False.elim (Nat.not_lt_zero _ h)) (fun _ ↦ ht)

/-- On `[x_{2(m-1)}, ∞)`, `macroSegmentedQuadratic hm x y` agrees with the last macro-segment
polynomial `(macroSegPoly x y ⟨m - 1, _⟩).eval`. -/
theorem macroSegmentedQuadratic_eqOn_Ici_last {m : ℕ} (hm : 1 ≤ m)
    {x : Fin (2 * m + 1) → ℝ} (hx : StrictMono x) (y : Fin (2 * m + 1) → ℝ)
    {t : ℝ} (ht : x ⟨2 * (m - 1), by omega⟩ ≤ t) :
    macroSegmentedQuadratic hm x y t = (macroSegPoly x y ⟨m - 1, by omega⟩).eval t :=
  macroSegmentedQuadratic_eq_of_bounds hm hx y ⟨m - 1, by omega⟩
    (fun _ ↦ ht) (fun h ↦ False.elim (lt_irrefl _ h))

/-- Interpolation at all `2 * m + 1` nodes: `macroSegmentedQuadratic hm x y (x r) = y r` for
every `r : Fin (2 * m + 1)`. -/
theorem macroSegmentedQuadratic_at_node {m : ℕ} (hm : 1 ≤ m)
    {x : Fin (2 * m + 1) → ℝ} (hx : StrictMono x) (y : Fin (2 * m + 1) → ℝ)
    (r : Fin (2 * m + 1)) :
    macroSegmentedQuadratic hm x y (x r) = y r := by
  by_cases hr_last : r.1 = 2 * m
  · let j : Fin m := ⟨m - 1, by omega⟩
    rw [(Fin.ext (by dsimp [j]; omega) : r = ⟨2 * j.1 + 2, by omega⟩),
      macroSegmentedQuadratic_eqOn_Icc hm hx y j
        ⟨(hx (Fin.mk_lt_mk.mpr (by omega))).le, le_rfl⟩]
    exact macroSegPoly_eval_two hx y j
  · let j : Fin m := ⟨r.1 / 2, by omega⟩
    rw [macroSegmentedQuadratic_eqOn_Icc hm hx y j ⟨hx.monotone (Fin.mk_le_mk.mpr
      (by dsimp [j]; omega)), hx.monotone (Fin.mk_le_mk.mpr (by dsimp [j]; omega))⟩]
    rcases Nat.even_or_odd r.1 with ⟨q, hq⟩ | ⟨q, hq⟩
    · rw [(Fin.ext (by dsimp [j]; omega) : r = ⟨2 * j.1, by omega⟩)]
      exact macroSegPoly_eval_zero hx y j
    · rw [(Fin.ext (by dsimp [j]; omega) : r = ⟨2 * j.1 + 1, by omega⟩)]
      exact macroSegPoly_eval_one hx y j

/-- Continuity of `macroSegmentedQuadratic hm x y` on `[x_0, x_{2m}]`. -/
theorem continuousOn_macroSegmentedQuadratic {m : ℕ} (hm : 1 ≤ m)
    {x : Fin (2 * m + 1) → ℝ} (hx : StrictMono x) (y : Fin (2 * m + 1) → ℝ) :
    ContinuousOn (macroSegmentedQuadratic hm x y)
      (Set.Icc (x ⟨0, by omega⟩) (x ⟨2 * m, by omega⟩)) :=
  (continuousOn_iUnion_Icc fun j : Fin m ↦
    (macroSegPoly x y j).continuous.continuousOn.congr
      (fun _t ht ↦ macroSegmentedQuadratic_eqOn_Icc hm hx y j ht)).mono
    (fun t ht ↦ Set.mem_iUnion.mpr ⟨macroSegIdx hm x t, macroSegIdx_mem_Icc hm hx ht⟩)

/-- Global continuity on `ℝ` of the non-overlapping `m`-segment quadratic Lagrange spline
`macroSegmentedQuadratic hm x y` for strictly increasing nodes `x`. -/
theorem theorem_2_3_macro_continuous {m : ℕ} (hm : 1 ≤ m)
    {x : Fin (2 * m + 1) → ℝ} (hx : StrictMono x) (y : Fin (2 * m + 1) → ℝ) :
    Continuous (macroSegmentedQuadratic hm x y) :=
  continuous_of_Iic_Icc_Ici
    ((macroSegPoly x y ⟨0, by omega⟩).continuous.continuousOn.congr
      (fun _t ht ↦ macroSegmentedQuadratic_eqOn_Iic_first hm hx y ht))
    (continuousOn_macroSegmentedQuadratic hm hx y)
    ((macroSegPoly x y ⟨m - 1, by omega⟩).continuous.continuousOn.congr
      (fun _t ht ↦ macroSegmentedQuadratic_eqOn_Ici_last hm hx y ht))
    (hx.monotone (Fin.mk_le_mk.mpr (by omega))) (hx.monotone (Fin.mk_le_mk.mpr (by omega)))

/-- Differentiability of `macroSegmentedQuadratic hm x y` on each open macro-segment
`(x_{2j}, x_{2j+2})`. -/
theorem theorem_2_3_macro_smooth_on_segments {m : ℕ} (hm : 1 ≤ m)
    {x : Fin (2 * m + 1) → ℝ} (hx : StrictMono x) (y : Fin (2 * m + 1) → ℝ)
    (j : Fin m) :
    DifferentiableOn ℝ (macroSegmentedQuadratic hm x y)
      (Set.Ioo (x ⟨2 * j.1, by omega⟩) (x ⟨2 * j.1 + 2, by omega⟩)) :=
  (macroSegPoly x y j).differentiable.differentiableOn.congr
    (fun _t ht ↦ macroSegmentedQuadratic_eqOn_Icc hm hx y j (Set.Ioo_subset_Icc_self ht))

/-- Differentiability of `macroSegmentedQuadratic hm x y` at an interior macro-knot
`x_{2(j+1)}` (`j : Fin (m - 1)`) holds if and only if the left and right segment derivatives
agree at `x_{2(j+1)}`. -/
theorem differentiableAt_macro_knot_iff {m : ℕ} (hm : 1 ≤ m)
    {x : Fin (2 * m + 1) → ℝ} (hx : StrictMono x) (y : Fin (2 * m + 1) → ℝ)
    (j : Fin (m - 1)) :
    DifferentiableAt ℝ (macroSegmentedQuadratic hm x y) (x ⟨2 * (j.1 + 1), by omega⟩) ↔
      (macroSegPoly x y ⟨j.1, by omega⟩).derivative.eval (x ⟨2 * (j.1 + 1), by omega⟩) =
        (macroSegPoly x y ⟨j.1 + 1, by omega⟩).derivative.eval
          (x ⟨2 * (j.1 + 1), by omega⟩) := by
  let j₀ : Fin m := ⟨j.1, by omega⟩
  let j₁ : Fin m := ⟨j.1 + 1, by omega⟩
  exact differentiableAt_iff_of_hasDerivWithinAt
    (hasDerivWithinAt_poly_left (hx (Fin.mk_lt_mk.mpr (by dsimp [j₀]; omega)))
      (fun _u hu ↦ macroSegmentedQuadratic_eqOn_Icc hm hx y j₀ hu))
    (hasDerivWithinAt_poly_right (hx (Fin.mk_lt_mk.mpr (by dsimp [j₁]; omega)))
      (fun _u hu ↦ macroSegmentedQuadratic_eqOn_Icc hm hx y j₁ hu))

/-- Explicit witness (`m = 2`, `x = ![0, 1, 2, 3, 4]`, `y = ![0, 0, 1, 0, 0]`) showing that
`macroSegmentedQuadratic` is continuous on `ℝ` yet fails to be differentiable at the interior
knot `x 2 = 2`. -/
theorem exists_non_differentiable_macro_knot :
    ∃ (m : ℕ) (hm : 1 ≤ m) (x y : Fin (2 * m + 1) → ℝ) (j : Fin (m - 1)),
      StrictMono x ∧ Continuous (macroSegmentedQuadratic hm x y) ∧
        ¬ DifferentiableAt ℝ (macroSegmentedQuadratic hm x y) (x ⟨2 * (j.1 + 1), by omega⟩) := by
  let x : Fin (2 * 2 + 1) → ℝ := ![0, 1, 2, 3, 4]
  let y : Fin (2 * 2 + 1) → ℝ := ![0, 0, 1, 0, 0]
  have hx : StrictMono x := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp at hab <;> norm_num [x]
  refine ⟨2, (by decide : 1 ≤ 2), x, y, ⟨0, by decide⟩, hx,
    theorem_2_3_macro_continuous (by decide) hx y, ?_⟩
  rw [differentiableAt_macro_knot_iff (by decide) hx y ⟨0, by decide⟩]
  have h0 : (macroSegPoly x y ⟨0, by decide⟩).derivative.eval (x ⟨2 * (0 + 1), by decide⟩) =
      (3 / 2 : ℝ) := by
    rw [macroSegPoly_def, quadLagrangePoly_eq_explicit _ _ _ _ _ _ (by norm_num [x])
      (by norm_num [x]) (by norm_num [x])]
    simp [x, y]; norm_num
  have h1 : (macroSegPoly x y ⟨0 + 1, by decide⟩).derivative.eval (x ⟨2 * (0 + 1), by decide⟩) =
      (-3 / 2 : ℝ) := by
    rw [macroSegPoly_def, quadLagrangePoly_eq_explicit _ _ _ _ _ _ (by norm_num [x])
      (by norm_num [x]) (by norm_num [x])]
    simp [x, y]; norm_num
  rw [h0, h1]; norm_num

end MacroPiecewiseQuadratic

end

end Papers.arxiv_2012_01420
