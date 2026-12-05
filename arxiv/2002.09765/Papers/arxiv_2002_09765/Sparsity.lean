module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Nava-Tudela, "Predictive refinement
   methodology for compressed sensing imaging", arXiv:2002.09765 (v1),
   https://arxiv.org/abs/2002.09765. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2002_09765.WeakLp

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Sparsity of Order `p`, Strict Sparsity Order, Convexity, and Sparsity Functional `s`

This module formalizes Subsection 2.2 of Alfredo Nava-Tudela,
*"Predictive refinement methodology for compressed sensing imaging"*, `arXiv:2002.09765v1`,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

It defines sparsity of order `p` (`sparsityOrderP`), the equal-energy strict sparsity partial
order (`SparsityLt`), the maximizing-index set (`iStarSet`), convexity and strict convexity of
`p ↦ sparsityOrderP p x` on `(0, 1]`, the infimal sparsity functional (`sparsity`) and its bounds
and closed-form evaluations, and the separation of equal-`ℓ⁰`-support benchmark vectors in `ℝ⁵`.
-/

@[expose] public section

noncomputable section

open Finset Filter Set Topology

namespace Papers.arxiv_2002_09765

/-! ### Sparsity of order `p` and the strict sparsity relation -/

/-- Sparsity of order `p`, defined by `s_p(x) = ‖x‖_{wℓᵖ}^p` for `x : EuclideanSpace ℝ (Fin n)`. -/
def sparsityOrderP {n : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  weakLpNorm p x ^ p

/-- Definitional unfolding of `sparsityOrderP`. -/
theorem sparsityOrderP_def {n : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sparsityOrderP p x = weakLpNorm p x ^ p := rfl

/-- Rearrangement invariance of `sparsityOrderP`: `s_p(Ω(x)) = s_p(x)`. -/
@[simp] theorem sparsityOrderP_ordering {n : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sparsityOrderP p (ordering x) = sparsityOrderP p x := by
  simp [sparsityOrderP_def]

/-- Nonnegativity of `sparsityOrderP p x` for every `p : ℝ`. -/
theorem sparsityOrderP_nonneg {n : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ sparsityOrderP p x :=
  Real.rpow_nonneg (weakLpNorm_nonneg p x) p

/-- At the zero vector, `sparsityOrderP p 0 = 0` for every `0 < p`. -/
@[simp] theorem sparsityOrderP_zero {n : ℕ} {p : ℝ} (hp : 0 < p) :
    sparsityOrderP p (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  rw [sparsityOrderP_def, weakLpNorm_zero hp, Real.zero_rpow hp.ne']

/-- Binary sparsity relation `x₁ <_{s_p} x₂` comparing equal-energy vectors by their weak-`ℓᵖ`
quasi-norms: `‖x₁‖ = ‖x₂‖ ∧ ‖x₁‖_{wℓᵖ} < ‖x₂‖_{wℓᵖ}`. -/
def SparsityLt {n : ℕ} (p : ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin n)) : Prop :=
  ‖x₁‖ = ‖x₂‖ ∧ weakLpNorm p x₁ < weakLpNorm p x₂

/-- Definitional equivalence unfolding of `SparsityLt`. -/
@[simp] theorem sparsityLt_iff {n : ℕ} {p : ℝ} {x₁ x₂ : EuclideanSpace ℝ (Fin n)} :
    SparsityLt p x₁ x₂ ↔ ‖x₁‖ = ‖x₂‖ ∧ weakLpNorm p x₁ < weakLpNorm p x₂ := Iff.rfl

/-- For `0 < p`, `SparsityLt p x₁ x₂` is equivalent to `‖x₁‖ = ‖x₂‖ ∧ s_p(x₁) < s_p(x₂)`. -/
theorem sparsityLt_iff_sparsityOrderP {n : ℕ} {p : ℝ} (hp : 0 < p)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} :
    SparsityLt p x₁ x₂ ↔ ‖x₁‖ = ‖x₂‖ ∧ sparsityOrderP p x₁ < sparsityOrderP p x₂ := by
  rw [sparsityLt_iff, sparsityOrderP_def, sparsityOrderP_def,
    Real.rpow_lt_rpow_iff (weakLpNorm_nonneg p x₁) (weakLpNorm_nonneg p x₂) hp]

/-- For every `p : ℝ`, `SparsityLt p` is a strict partial order (`IsStrictOrder`) on
`EuclideanSpace ℝ (Fin n)`. -/
theorem isStrictOrder_sparsityLt {n : ℕ} (p : ℝ) :
    IsStrictOrder (EuclideanSpace ℝ (Fin n)) (SparsityLt p) where
  irrefl _ h := lt_irrefl _ h.2
  trans _ _ _ h₁₂ h₂₃ := ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩

/-- For `p ∈ (0, 1]`, `SparsityLt p` forms a strict partial order on `EuclideanSpace ℝ (Fin n)`
via the equivalent `sparsityOrderP p` comparison. -/
theorem isStrictOrder_sparsityLt_of_mem_Ioc {n : ℕ} {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    IsStrictOrder (EuclideanSpace ℝ (Fin n)) (SparsityLt p) where
  irrefl _ h := lt_irrefl _ ((sparsityLt_iff_sparsityOrderP hp.1).1 h).2
  trans _ _ _ h₁₂ h₂₃ := (sparsityLt_iff_sparsityOrderP hp.1).2
    ⟨h₁₂.1.trans h₂₃.1,
      ((sparsityLt_iff_sparsityOrderP hp.1).1 h₁₂).2.trans
        ((sparsityLt_iff_sparsityOrderP hp.1).1 h₂₃).2⟩

/-! ### Convexity and strict convexity of `p ↦ s_p(x)` on `(0, 1]` -/

/-- Set `ℐ_⋆(x) = {i_⋆(x, p) : p ∈ (0, 1]}` of minimal maximizing indices across `p ∈ (0, 1]`. -/
def iStarSet {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) [NeZero n] : Set (Fin n) :=
  (fun p : ℝ ↦ iStar x p) '' Set.Ioc 0 1

/-- Definitional unfolding of `iStarSet`. -/
theorem iStarSet_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) [NeZero n] :
    iStarSet x = (fun p : ℝ ↦ iStar x p) '' Set.Ioc 0 1 := rfl

/-- Membership characterization for `iStarSet x`. -/
@[simp] theorem mem_iStarSet_iff {n : ℕ} [NeZero n] {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ iStarSet x ↔ ∃ p ∈ Set.Ioc (0 : ℝ) 1, iStar x p = i := Iff.rfl

private lemma rpow_combo_le {y p₁ p₂ a b : ℝ} (hy : 0 ≤ y) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    y ^ (a * p₁ + b * p₂) ≤ a * y ^ p₁ + b * y ^ p₂ := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · have hp_pos : 0 < a * p₁ + b * p₂ := by
      have hmin : 0 < min p₁ p₂ := lt_min hp₁ hp₂
      calc 0 < (a + b) * min p₁ p₂ := by rw [hab, one_mul]; exact hmin
        _ = a * min p₁ p₂ + b * min p₁ p₂ := add_mul a b _
        _ ≤ a * p₁ + b * p₂ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
    simp [Real.zero_rpow hp_pos.ne', Real.zero_rpow hp₁.ne', Real.zero_rpow hp₂.ne']
  · rw [Real.rpow_def_of_pos hy_pos, Real.rpow_def_of_pos hy_pos, Real.rpow_def_of_pos hy_pos]
    have hlin : Real.log y * (a * p₁ + b * p₂) =
        a • (Real.log y * p₁) + b • (Real.log y * p₂) := by simp [ smul_eq_mul]; ring
    rw [hlin]
    exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

private lemma rpow_combo_lt {y p₁ p₂ a b : ℝ} (hy_pos : 0 < y) (hy_ne_one : y ≠ 1)
    (hp₁₂ : p₁ ≠ p₂) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    y ^ (a * p₁ + b * p₂) < a * y ^ p₁ + b * y ^ p₂ := by
  rw [Real.rpow_def_of_pos hy_pos, Real.rpow_def_of_pos hy_pos, Real.rpow_def_of_pos hy_pos]
  have hlog_ne : Real.log y ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hy_pos hy_ne_one
  have hne : Real.log y * p₁ ≠ Real.log y * p₂ :=
    fun h ↦ hp₁₂ (mul_left_cancel₀ hlog_ne h)
  have hlin : Real.log y * (a * p₁ + b * p₂) =
      a • (Real.log y * p₁) + b • (Real.log y * p₂) := by simp [smul_eq_mul]; ring
  rw [hlin]
  exact strictConvexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hne ha hb hab

/-- For every `x : EuclideanSpace ℝ (Fin n)`, `p ↦ sparsityOrderP p x` is convex on `(0, 1]`. -/
theorem convexOn_sparsityOrderP {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ (Set.Ioc 0 1) (fun p ↦ sparsityOrderP p x) := by
  refine ⟨convex_Ioc 0 1, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  have hp_mem : a • p₁ + b • p₂ ∈ Set.Ioc (0 : ℝ) 1 := (convex_Ioc 0 1) hp₁ hp₂ ha hb hab
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · dsimp only
    rw [Subsingleton.elim x 0, sparsityOrderP_zero hp_mem.1, sparsityOrderP_zero hp₁.1,
      sparsityOrderP_zero hp₂.1]
    simp
  · have : NeZero n := ⟨hn.ne'⟩
    set p := a * p₁ + b * p₂
    have hp_pos : 0 < p := hp_mem.1
    let k := iStar x p
    calc sparsityOrderP p x
        = (tailGeCount (ordering x) k : ℝ) * ordering x k ^ p :=
            (iStar_spec x hp_pos).symm
      _ ≤ (tailGeCount (ordering x) k : ℝ) *
            (a * ordering x k ^ p₁ + b * ordering x k ^ p₂) :=
          mul_le_mul_of_nonneg_left
            (rpow_combo_le (ordering_apply_nonneg x k) hp₁.1 hp₂.1 ha hb hab) (Nat.cast_nonneg _)
      _ = a * ((tailGeCount (ordering x) k : ℝ) * ordering x k ^ p₁) +
            b * ((tailGeCount (ordering x) k : ℝ) * ordering x k ^ p₂) := by ring
      _ ≤ a * sparsityOrderP p₁ x + b * sparsityOrderP p₂ x :=
          add_le_add
            (mul_le_mul_of_nonneg_left
              ((mul_rpow_le_iStar x p₁ k).trans_eq (iStar_spec x hp₁.1)) ha)
            (mul_le_mul_of_nonneg_left
              ((mul_rpow_le_iStar x p₂ k).trans_eq (iStar_spec x hp₂.1)) hb)

/-- If `{y_i : i ∈ iStarSet x}` is disjoint from `{0, 1}` where `y = ordering x`, then
`p ↦ sparsityOrderP p x` is strictly convex on `(0, 1]`. -/
theorem strictConvexOn_sparsityOrderP {n : ℕ} [NeZero n] {x : EuclideanSpace ℝ (Fin n)}
    (h : Disjoint ((fun i ↦ ordering x i) '' iStarSet x) ({0, 1} : Set ℝ)) :
    StrictConvexOn ℝ (Set.Ioc 0 1) (fun p ↦ sparsityOrderP p x) := by
  refine ⟨convex_Ioc 0 1, fun p₁ hp₁ p₂ hp₂ hp₁₂ a b ha hb hab ↦ ?_⟩
  have hp_mem : a * p₁ + b * p₂ ∈ Set.Ioc (0 : ℝ) 1 :=
    (convex_Ioc 0 1) hp₁ hp₂ ha.le hb.le hab
  set p := a * p₁ + b * p₂
  let k := iStar x p
  have hk_mem : ordering x k ∈ (fun i ↦ ordering x i) '' iStarSet x :=
    Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hp_mem)
  have hk_not : ordering x k ∉ ({0, 1} : Set ℝ) := Set.disjoint_left.1 h hk_mem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hk_not
  have hy_pos : 0 < ordering x k :=
    lt_of_le_of_ne (ordering_apply_nonneg x k) (Ne.symm hk_not.1)
  have htail_pos : 0 < (tailGeCount (ordering x) k : ℝ) := by
    rw [tailGeCount_ordering_iStar]
    exact Nat.cast_pos.2 (Nat.sub_pos_of_lt k.2)
  calc sparsityOrderP p x
      = (tailGeCount (ordering x) k : ℝ) * ordering x k ^ p :=
          (iStar_spec x hp_mem.1).symm
    _ < (tailGeCount (ordering x) k : ℝ) *
          (a * ordering x k ^ p₁ + b * ordering x k ^ p₂) :=
        mul_lt_mul_of_pos_left (rpow_combo_lt hy_pos hk_not.2 hp₁₂ ha hb hab) htail_pos
    _ = a * ((tailGeCount (ordering x) k : ℝ) * ordering x k ^ p₁) +
          b * ((tailGeCount (ordering x) k : ℝ) * ordering x k ^ p₂) := by ring
    _ ≤ a * sparsityOrderP p₁ x + b * sparsityOrderP p₂ x :=
        add_le_add
          (mul_le_mul_of_nonneg_left
            ((mul_rpow_le_iStar x p₁ k).trans_eq (iStar_spec x hp₁.1)) ha.le)
          (mul_le_mul_of_nonneg_left
            ((mul_rpow_le_iStar x p₂ k).trans_eq (iStar_spec x hp₂.1)) hb.le)

/-! ### The sparsity functional `s(x) = inf_{p ∈ (0, 1]} s_p(x)` and its properties -/

/-- Sparsity functional `s(x) = inf_{p ∈ (0, 1]} s_p(x)` on `EuclideanSpace ℝ (Fin n)`. -/
def sparsity {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf ((fun p : ℝ ↦ sparsityOrderP p x) '' Set.Ioc 0 1)

/-- Definitional unfolding of `sparsity`. -/
theorem sparsity_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    sparsity x = sInf ((fun p : ℝ ↦ sparsityOrderP p x) '' Set.Ioc 0 1) := rfl

/-- Rearrangement invariance of `sparsity`: `s(Ω(x)) = s(x)`. -/
@[simp] theorem sparsity_ordering {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    sparsity (ordering x) = sparsity x := by
  simp [sparsity_def]

/-- The image `{s_p(x) : p ∈ (0, 1]}` is bounded below by `0`. -/
theorem bddBelow_sparsityOrderP_Ioc {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    BddBelow ((fun p : ℝ ↦ sparsityOrderP p x) '' Set.Ioc 0 1) :=
  ⟨0, by rintro _ ⟨p, _, rfl⟩; exact sparsityOrderP_nonneg p x⟩

/-- For every `p ∈ (0, 1]`, `sparsity x ≤ sparsityOrderP p x`. -/
theorem sparsity_le_sparsityOrderP {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {p : ℝ}
    (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    sparsity x ≤ sparsityOrderP p x :=
  csInf_le (bddBelow_sparsityOrderP_Ioc x) (Set.mem_image_of_mem _ hp)

/-- Lower-bound characterization: `c ≤ sparsity x ↔ ∀ p ∈ (0, 1], c ≤ sparsityOrderP p x`. -/
theorem le_sparsity_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {c : ℝ} :
    c ≤ sparsity x ↔ ∀ p ∈ Set.Ioc (0 : ℝ) 1, c ≤ sparsityOrderP p x := by
  rw [sparsity_def,
    le_csInf_iff (bddBelow_sparsityOrderP_Ioc x) ((Set.nonempty_Ioc.2 zero_lt_one).image _),
    Set.forall_mem_image]

/-- Upper bound `sparsityOrderP p x ≤ ∑_i |x_i|^p` for `0 < p`. -/
theorem sparsityOrderP_le_sum_abs_rpow {n : ℕ} {p : ℝ} (hp : 0 < p)
    (x : EuclideanSpace ℝ (Fin n)) :
    sparsityOrderP p x ≤ ∑ i : Fin n, |x i| ^ p :=
  weakLpNorm_rpow_le_sum_abs_rpow hp x

/-- The image `{s_p(x) : p ∈ (0, 1]}` is bounded above. -/
theorem bddAbove_sparsityOrderP_Ioc {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    BddAbove ((fun p : ℝ ↦ sparsityOrderP p x) '' Set.Ioc 0 1) := by
  refine ⟨∑ i : Fin n, max 1 |x i|, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  refine (sparsityOrderP_le_sum_abs_rpow hp.1 x).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rcases le_or_gt |x i| 1 with hle | hgt
  · exact (Real.rpow_le_one (abs_nonneg _) hle hp.1.le).trans (le_max_left 1 |x i|)
  · exact ((Real.rpow_le_rpow_of_exponent_le hgt.le hp.2).trans_eq
      (Real.rpow_one _)).trans (le_max_right 1 |x i|)

/-- Nonnegativity of `sparsity x` for every `x : EuclideanSpace ℝ (Fin n)`. -/
theorem sparsity_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ sparsity x :=
  le_sparsity_iff.2 fun p _ ↦ sparsityOrderP_nonneg p x

/-- At the zero vector, `sparsity 0 = 0`. -/
@[simp] theorem sparsity_zero {n : ℕ} : sparsity (0 : EuclideanSpace ℝ (Fin n)) = 0 :=
  le_antisymm ((sparsity_le_sparsityOrderP 0 ⟨zero_lt_one, le_rfl⟩).trans_eq
    (sparsityOrderP_zero zero_lt_one)) (sparsity_nonneg 0)

/-- Upper bound `sparsity x ≤ l0Count x` comparing `s(x)` with the support count `‖x‖₀`. -/
theorem sparsity_le_l0Count {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    sparsity x ≤ (l0Count x : ℝ) := by
  have hseq : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1))
      Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Filter.Eventually.of_forall fun k ↦ Set.mem_Ioi.2 (by positivity)⟩
  refine ge_of_tendsto ((tendsto_weakLpNorm_rpow_zero x).comp hseq)
    (Filter.Eventually.of_forall fun k ↦ sparsity_le_sparsityOrderP x ⟨by positivity, ?_⟩)
  exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)

/-- Closed-form evaluation of `sparsity x` when `ordering x` has constant coordinate `c`:
`sparsity x = n` if `1 ≤ c`, and `sparsity x = c * n` if `c < 1`. -/
theorem sparsity_of_ordering_eq_const {n : ℕ} [NeZero n] {x : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (hy : ∀ i : Fin n, ordering x i = c) :
    sparsity x = if 1 ≤ c then (n : ℝ) else c * (n : ℝ) := by
  have hc_nonneg : 0 ≤ c := hy 0 ▸ ordering_apply_nonneg x 0
  have hsp : ∀ p : ℝ, 0 < p → sparsityOrderP p x = c ^ p * (n : ℝ) := fun p hp ↦ by
    rw [sparsityOrderP_def, weakLpNorm_rpow_eq_max hp x]
    have hconst : ∀ i : Fin n,
        (tailGeCount (ordering x) i : ℝ) * ordering x i ^ p = c ^ p * (n : ℝ) := fun i ↦ by
      have htail : tailGeCount (ordering x) i = n := by
        rw [tailGeCount_def, Finset.filter_true_of_mem fun j _ ↦ by rw [hy i, hy j],
          Finset.card_univ, Fintype.card_fin]
      rw [htail, hy i, mul_comm]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ (hconst i).le) ?_
    exact (hconst 0).symm.le.trans (Finset.le_sup'
      (fun i : Fin n ↦ (tailGeCount (ordering x) i : ℝ) * ordering x i ^ p) (Finset.mem_univ 0))
  split_ifs with hc1
  · refine le_antisymm ?_ (le_sparsity_iff.2 fun p hp ↦ ?_)
    · have hl0 : l0Count x ≤ n := (Finset.card_filter_le _ _).trans_eq (by simp)
      exact (sparsity_le_l0Count x).trans (Nat.cast_le.2 hl0)
    · rw [hsp p hp.1]
      simpa using mul_le_mul_of_nonneg_right (Real.one_le_rpow hc1 hp.1.le) (Nat.cast_nonneg n)
  · push Not at hc1
    refine le_antisymm ?_ (le_sparsity_iff.2 fun p hp ↦ ?_)
    · exact (sparsity_le_sparsityOrderP x ⟨zero_lt_one, le_rfl⟩).trans_eq
        (by rw [hsp 1 zero_lt_one, Real.rpow_one])
    · rw [hsp p hp.1]
      rcases eq_or_lt_of_le hc_nonneg with rfl | hc_pos
      · simp [Real.zero_rpow hp.1.ne']
      · exact mul_le_mul_of_nonneg_right
          (by simpa using Real.rpow_le_rpow_of_exponent_ge hc_pos hc1.le hp.2)
          (Nat.cast_nonneg n)

/-- If the smallest magnitude `ordering x 0` is at least `1`, then `sparsity x = n`. -/
theorem sparsity_eq_dim_of_one_le_ordering_zero {n : ℕ} [NeZero n] {x : EuclideanSpace ℝ (Fin n)}
    (hy : 1 ≤ ordering x 0) :
    sparsity x = (n : ℝ) := by
  refine le_antisymm ?_ (le_sparsity_iff.2 fun p hp ↦ ?_)
  · have hl0 : l0Count x ≤ n := (Finset.card_filter_le _ _).trans_eq (by simp)
    exact (sparsity_le_l0Count x).trans (Nat.cast_le.2 hl0)
  · rw [sparsityOrderP_def, weakLpNorm_rpow_eq_max hp.1 x]
    have htail0 : tailGeCount (ordering x) 0 = n := by
      rw [tailGeCount_def, Finset.filter_true_of_mem fun j _ ↦
        monotone_ordering x (Fin.zero_le j), Finset.card_univ, Fintype.card_fin]
    have h1 : (n : ℝ) ≤ (tailGeCount (ordering x) 0 : ℝ) * ordering x 0 ^ p := by
      rw [htail0]
      simpa using mul_le_mul_of_nonneg_left (Real.one_le_rpow hy hp.1.le) (Nat.cast_nonneg n)
    exact h1.trans (Finset.le_sup'
      (fun i : Fin n ↦ (tailGeCount (ordering x) i : ℝ) * ordering x i ^ p) (Finset.mem_univ 0))

/-! ### Separating vectors of identical `ℓ⁰` count via `sparsity` -/

/-- First benchmark vector `(1, 1, 1, 1, 0) ∈ ℝ⁵` with four unit entries and one zero entry. -/
def exampleVec1 : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![1, 1, 1, 1, 0]

/-- Definitional unfolding of `exampleVec1`. -/
theorem exampleVec1_def : exampleVec1 = WithLp.toLp 2 ![1, 1, 1, 1, 0] := rfl

/-- Second benchmark vector `(2, 10⁻¹⁶, 10⁻¹⁶, 10⁻¹⁶, 0) ∈ ℝ⁵` concentrating energy in one
coordinate while sharing `l0Count = 4` with `exampleVec1`. -/
def exampleVec2 : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![2, (10 : ℝ) ^ (-16 : ℤ), (10 : ℝ) ^ (-16 : ℤ), (10 : ℝ) ^ (-16 : ℤ), 0]

/-- Definitional unfolding of `exampleVec2`. -/
theorem exampleVec2_def :
    exampleVec2 =
      WithLp.toLp 2
        ![2, (10 : ℝ) ^ (-16 : ℤ), (10 : ℝ) ^ (-16 : ℤ), (10 : ℝ) ^ (-16 : ℤ), 0] := rfl

/-- `exampleVec1` has `ℓ⁰` support count `4`. -/
theorem l0Count_exampleVec1 : l0Count exampleVec1 = 4 := by
  have hf : Finset.univ.filter (fun j : Fin 5 ↦ exampleVec1 j ≠ 0) = {0, 1, 2, 3} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases j <;> norm_num [exampleVec1]
  rw [l0Count_def, hf]; decide

/-- `exampleVec2` also has `ℓ⁰` support count `4`. -/
theorem l0Count_exampleVec2 : l0Count exampleVec2 = 4 := by
  have hf : Finset.univ.filter (fun j : Fin 5 ↦ exampleVec2 j ≠ 0) = {0, 1, 2, 3} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases j <;> norm_num [exampleVec2]
  rw [l0Count_def, hf]; decide

/-- Explicit nondecreasing rearrangement `ordering exampleVec1 = (0, 1, 1, 1, 1)`. -/
theorem ordering_exampleVec1 :
    ordering exampleVec1 = WithLp.toLp 2 ![0, 1, 1, 1, 1] :=
  (eq_ordering_iff_exists_perm_and_monotone.2
    ⟨⟨Equiv.swap 0 4, fun i ↦ by fin_cases i <;> norm_num [exampleVec1, Equiv.swap_apply_def]⟩,
      fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num⟩).symm

/-- Constant evaluation `s_p(exampleVec1) = 4` for every `0 < p`. -/
theorem sparsityOrderP_exampleVec1 {p : ℝ} (hp : 0 < p) :
    sparsityOrderP p exampleVec1 = 4 := by
  rw [sparsityOrderP_def, weakLpNorm_rpow_eq_max_sub hp exampleVec1, ordering_exampleVec1]
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_) ?_
  · fin_cases i <;> dsimp only <;> norm_num [Real.zero_rpow hp.ne']
  · have h1 : ((5 - (1 : Fin 5).1 : ℕ) : ℝ) *
        (WithLp.toLp 2 ![0, 1, 1, 1, 1] : EuclideanSpace ℝ (Fin 5)) 1 ^ p = 4 := by norm_num
    exact h1 ▸ Finset.le_sup'
      (fun i : Fin 5 ↦ ((5 - i.1 : ℕ) : ℝ) *
        (WithLp.toLp 2 ![0, 1, 1, 1, 1] : EuclideanSpace ℝ (Fin 5)) i ^ p) (Finset.mem_univ 1)

/-- `sparsity exampleVec1 = 4`, matching `l0Count exampleVec1`. -/
theorem sparsity_exampleVec1 : sparsity exampleVec1 = 4 :=
  le_antisymm
    ((sparsity_le_sparsityOrderP exampleVec1 ⟨zero_lt_one, le_rfl⟩).trans_eq
      (sparsityOrderP_exampleVec1 zero_lt_one))
    (le_sparsity_iff.2 fun _ hp ↦ (sparsityOrderP_exampleVec1 hp.1).ge)

/-- Explicit nondecreasing rearrangement
`ordering exampleVec2 = (0, 10⁻¹⁶, 10⁻¹⁶, 10⁻¹⁶, 2)`. -/
theorem ordering_exampleVec2 :
    ordering exampleVec2 =
      WithLp.toLp 2 ![0, (10 : ℝ) ^ (-16 : ℤ), (10 : ℝ) ^ (-16 : ℤ), (10 : ℝ) ^ (-16 : ℤ), 2] :=
  (eq_ordering_iff_exists_perm_and_monotone.2
    ⟨⟨Equiv.swap 0 4, fun i ↦ by fin_cases i <;> norm_num [exampleVec2, Equiv.swap_apply_def]⟩,
      fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num⟩).symm

/-- Exact piecewise formula `s_p(exampleVec2) = max (4 * 10^(-16 * p)) (2^p)` for `0 < p`. -/
theorem sparsityOrderP_exampleVec2 {p : ℝ} (hp : 0 < p) :
    sparsityOrderP p exampleVec2 = max (4 * (10 : ℝ) ^ (-16 * p)) ((2 : ℝ) ^ p) := by
  rw [sparsityOrderP_def, weakLpNorm_rpow_eq_max_sub hp exampleVec2, ordering_exampleVec2]
  have h10 : ((10 : ℝ) ^ (-16 : ℤ)) ^ p = (10 : ℝ) ^ (-16 * p) := by
    rw [← Real.rpow_intCast 10 (-16), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]; norm_num
  have h10_pos : 0 < (10 : ℝ) ^ (-16 * p) := Real.rpow_pos_of_pos (by norm_num) _
  set w : EuclideanSpace ℝ (Fin 5) :=
    WithLp.toLp 2 ![0, (10 : ℝ) ^ (-16 : ℤ), (10 : ℝ) ^ (-16 : ℤ), (10 : ℝ) ^ (-16 : ℤ), 2]
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_) (max_le ?_ ?_)
  · fin_cases i
    · change ((5 - 0 : ℕ) : ℝ) * (0 : ℝ) ^ p ≤ max (4 * (10 : ℝ) ^ (-16 * p)) ((2 : ℝ) ^ p)
      rw [Real.zero_rpow hp.ne', mul_zero]
      exact le_max_of_le_right (Real.rpow_nonneg two_pos.le p)
    · change ((5 - 1 : ℕ) : ℝ) * ((10 : ℝ) ^ (-16 : ℤ)) ^ p ≤
        max (4 * (10 : ℝ) ^ (-16 * p)) ((2 : ℝ) ^ p)
      rw [h10]; norm_num
    · change ((5 - 2 : ℕ) : ℝ) * ((10 : ℝ) ^ (-16 : ℤ)) ^ p ≤
        max (4 * (10 : ℝ) ^ (-16 * p)) ((2 : ℝ) ^ p)
      rw [h10]
      exact le_max_of_le_left (mul_le_mul_of_nonneg_right (by norm_num) h10_pos.le)
    · change ((5 - 3 : ℕ) : ℝ) * ((10 : ℝ) ^ (-16 : ℤ)) ^ p ≤
        max (4 * (10 : ℝ) ^ (-16 * p)) ((2 : ℝ) ^ p)
      rw [h10]
      exact le_max_of_le_left (mul_le_mul_of_nonneg_right (by norm_num) h10_pos.le)
    · change ((5 - 4 : ℕ) : ℝ) * (2 : ℝ) ^ p ≤ max (4 * (10 : ℝ) ^ (-16 * p)) ((2 : ℝ) ^ p)
      norm_num
  · have hw1 : ((5 - (1 : Fin 5).1 : ℕ) : ℝ) * w 1 ^ p = 4 * (10 : ℝ) ^ (-16 * p) := by
      change ((5 - 1 : ℕ) : ℝ) * ((10 : ℝ) ^ (-16 : ℤ)) ^ p = 4 * (10 : ℝ) ^ (-16 * p)
      rw [h10]; norm_num
    exact hw1 ▸ Finset.le_sup' (fun i : Fin 5 ↦ ((5 - i.1 : ℕ) : ℝ) * w i ^ p) (Finset.mem_univ 1)
  · have hw4 : ((5 - (4 : Fin 5).1 : ℕ) : ℝ) * w 4 ^ p = (2 : ℝ) ^ p := by
      change ((5 - 4 : ℕ) : ℝ) * (2 : ℝ) ^ p = (2 : ℝ) ^ p
      norm_num
    exact hw4 ▸ Finset.le_sup' (fun i : Fin 5 ↦ ((5 - i.1 : ℕ) : ℝ) * w i ^ p) (Finset.mem_univ 4)

/-- Crossover exponent `p₀ = ln(4) / (ln(2) + 16 ln(10))` minimizing `s_p(exampleVec2)`. -/
def exampleP0 : ℝ :=
  Real.log 4 / (Real.log 2 + 16 * Real.log 10)

/-- Definitional unfolding of `exampleP0`. -/
theorem exampleP0_def : exampleP0 = Real.log 4 / (Real.log 2 + 16 * Real.log 10) := rfl

/-- `exampleP0` lies strictly inside `(0, 1)`. -/
theorem exampleP0_mem_Ioo : exampleP0 ∈ Set.Ioo (0 : ℝ) 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlog4_eq : Real.log 4 = Real.log 2 + Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]
  have h2_lt_10 : Real.log 2 < Real.log 10 := Real.log_lt_log two_pos (by norm_num)
  rw [exampleP0_def]
  exact ⟨div_pos hlog4 (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

/-- Exact minimizer evaluation `sparsity exampleVec2 = 2 ^ exampleP0`. -/
theorem sparsity_exampleVec2 : sparsity exampleVec2 = (2 : ℝ) ^ exampleP0 := by
  have hp0 := exampleP0_mem_Ioo
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hcross : 4 * (10 : ℝ) ^ (-16 * exampleP0) = (2 : ℝ) ^ exampleP0 := by
    have hlhs_pos : 0 < 4 * (10 : ℝ) ^ (-16 * exampleP0) :=
      mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
    have hrhs_pos : 0 < (2 : ℝ) ^ exampleP0 := Real.rpow_pos_of_pos two_pos _
    rw [← Real.exp_log hlhs_pos, ← Real.exp_log hrhs_pos]
    congr 1
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _).ne',
      Real.log_rpow (by norm_num : (0 : ℝ) < 10), Real.log_rpow two_pos]
    have hmul : exampleP0 * (Real.log 2 + 16 * Real.log 10) = Real.log 4 :=
      div_mul_cancel₀ _ (by linarith)
    linarith
  refine le_antisymm ?_ (le_sparsity_iff.2 fun p hp ↦ ?_)
  · refine (sparsity_le_sparsityOrderP exampleVec2 ⟨hp0.1, hp0.2.le⟩).trans_eq ?_
    rw [sparsityOrderP_exampleVec2 hp0.1, hcross, max_self]
  · rw [sparsityOrderP_exampleVec2 hp.1]
    rcases le_or_gt exampleP0 p with hle | hlt
    · exact (Real.rpow_le_rpow_of_exponent_le one_lt_two.le hle).trans (le_max_right _ _)
    · have h10_le : (10 : ℝ) ^ (-16 * exampleP0) ≤ (10 : ℝ) ^ (-16 * p) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      exact (hcross ▸ mul_le_mul_of_nonneg_left h10_le (by norm_num)).trans (le_max_left _ _)

/-- Intended-domain strict-convexity witness: `{ordering exampleVec2 i : i ∈ iStarSet exampleVec2}`
is disjoint from `{0, 1}`. -/
theorem disjoint_ordering_iStarSet_exampleVec2 :
    Disjoint ((fun i ↦ ordering exampleVec2 i) '' iStarSet exampleVec2) ({0, 1} : Set ℝ) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  have hi0 : iStar exampleVec2 p ≠ 0 := fun h0 ↦ by
    have hspec := iStar_spec exampleVec2 hp.1
    rw [h0, ordering_exampleVec2] at hspec
    have hy0 : (WithLp.toLp 2 ![0, (10 : ℝ) ^ (-16 : ℤ), (10 : ℝ) ^ (-16 : ℤ),
        (10 : ℝ) ^ (-16 : ℤ), 2] : EuclideanSpace ℝ (Fin 5)) 0 = 0 := rfl
    rw [hy0, Real.zero_rpow hp.1.ne', mul_zero] at hspec
    have hpos : 0 < weakLpNorm p exampleVec2 ^ p := by
      rw [← sparsityOrderP_def, sparsityOrderP_exampleVec2 hp.1]
      exact (Real.rpow_pos_of_pos two_pos p).trans_le (le_max_right _ _)
    exact hpos.ne hspec
  suffices ∀ k : Fin 5, k ≠ 0 → ordering exampleVec2 k ∉ ({0, 1} : Set ℝ) from
    this (iStar exampleVec2 p) hi0
  intro k hk0
  rw [ordering_exampleVec2]
  fin_cases k
  · exact (hk0 rfl).elim
  · norm_num
  · norm_num
  · norm_num
  · norm_num

/-- Strict convexity of `p ↦ sparsityOrderP p exampleVec2` on `(0, 1]`. -/
theorem strictConvexOn_sparsityOrderP_exampleVec2 :
    StrictConvexOn ℝ (Set.Ioc 0 1) (fun p ↦ sparsityOrderP p exampleVec2) :=
  strictConvexOn_sparsityOrderP disjoint_ordering_iStarSet_exampleVec2

/-- Numerical separation `1 < sparsity exampleVec2 < 2` (contrasting with
`sparsity exampleVec1 = 4`). -/
theorem sparsity_exampleVec2_bounds :
    sparsity exampleVec2 < 2 ∧ 1 < sparsity exampleVec2 := by
  have hp0 := exampleP0_mem_Ioo
  rw [sparsity_exampleVec2]
  refine ⟨?_, ?_⟩
  · simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp0.2
  · have h := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp0.1
    rwa [Real.rpow_zero] at h

end Papers.arxiv_2002_09765
