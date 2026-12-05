/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Barron, "An L^4 Maximal Estimate for
   Quadratic Weyl Sums", arXiv:2011.09885v4, https://arxiv.org/abs/2011.09885, DOI:
   https://doi.org/10.1093/imrn/rnab182. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.PeriodicSchrodinger.Basic
public import PaperLib.NumberTheory.GaussSum.GeneralQuadratic

import PaperLib.Analysis.HarmonicAnalysis.PeriodicSchrodinger.BourgainDispersive

/-!
# Definitions, Geometry, and Locally Constant Lemmas for Barron's $L^4$ Weyl Maximal Estimate

Paper-specific definitions and foundational lemmas for Alex Barron,
*An $L^4$ maximal estimate for quadratic Weyl sums* (`arXiv:2011.09885v4`), reusing
`PaperLib.Analysis.HarmonicAnalysis.PeriodicSchrodinger` and
`PaperLib.NumberTheory.GaussSum.GeneralQuadratic`.

## Main declarations

* Maximal functions: `Papers.arxiv_2011_09885.quadWeylMax`,
  `Papers.arxiv_2011_09885.quadWeylMaxCircle`,
  `Papers.arxiv_2011_09885.quadWeylMax_def`, `Papers.arxiv_2011_09885.quadWeylMax_eq_sSup_Ioo`,
  `Papers.arxiv_2011_09885.quadWeylMax_eq_sSup_Icc`,
  `Papers.arxiv_2011_09885.quadWeylMax_eq_sSup_univ`,
  `Papers.arxiv_2011_09885.quadWeylMax_nonneg`, `Papers.arxiv_2011_09885.quadWeylMax_le`,
  `Papers.arxiv_2011_09885.quadWeylMax_zero`, `Papers.arxiv_2011_09885.quadWeylMax_one`,
  `Papers.arxiv_2011_09885.quadWeylMax_zero_point`,
  `Papers.arxiv_2011_09885.quadWeylMax_add_int`, `Papers.arxiv_2011_09885.quadWeylMax_periodic`,
  `Papers.arxiv_2011_09885.continuous_quadWeylMax`,
  `Papers.arxiv_2011_09885.norm_quadWeylSum_le_quadWeylMax`,
  `Papers.arxiv_2011_09885.exists_mem_Icc_norm_quadWeylSum_eq_quadWeylMax`,
  `Papers.arxiv_2011_09885.quadWeylMaxCircle_def`,
  `Papers.arxiv_2011_09885.quadWeylMaxCircle_coe`,
  `Papers.arxiv_2011_09885.quadWeylMaxCircle_nonneg`,
  `Papers.arxiv_2011_09885.continuous_quadWeylMaxCircle`,
  `Papers.arxiv_2011_09885.integral_quadWeylMaxCircle_rpow_eq_intervalIntegral`.
* Rectangles & 1D collections: `Papers.arxiv_2011_09885.IsAxisParallelRect`,
  `Papers.arxiv_2011_09885.IsOneDimRectCollectionOn`,
  `Papers.arxiv_2011_09885.IsOneDimRectCollection`,
  `Papers.arxiv_2011_09885.isAxisParallelRect_def`,
  `Papers.arxiv_2011_09885.isOneDimRectCollectionOn_def`,
  `Papers.arxiv_2011_09885.isOneDimRectCollection_def`,
  `Papers.arxiv_2011_09885.IsAxisParallelRect.measurableSet`,
  `Papers.arxiv_2011_09885.IsAxisParallelRect.fst_image`,
  `Papers.arxiv_2011_09885.IsAxisParallelRect.snd_image`,
  `Papers.arxiv_2011_09885.IsAxisParallelRect.volume_eq`,
  `Papers.arxiv_2011_09885.IsOneDimRectCollectionOn.subset`,
  `Papers.arxiv_2011_09885.sum_setIntegral_le_two_mul_integral_sup`,
  `Papers.arxiv_2011_09885.isOneDimRectCollection_of_grid`.
* Locally constant lemma: `Papers.arxiv_2011_09885.norm_quadWeylSum_locally_const_of_radius`,
  `Papers.arxiv_2011_09885.norm_quadWeylSum_locally_const_upper`,
  `Papers.arxiv_2011_09885.norm_quadWeylSum_locally_const_asymp`.
* Level/divergence sets & completion sums: `Papers.arxiv_2011_09885.weylLargeSet`,
  `Papers.arxiv_2011_09885.weylSuperlevelSet`,
  `Papers.arxiv_2011_09885.weylMaxDivergenceSet`,
  `Papers.arxiv_2011_09885.weylMaxDivergenceSetReal`,
  `Papers.arxiv_2011_09885.weylSpaceTimeDivergenceSet`,
  `Papers.arxiv_2011_09885.barronCompletionSum`,
  `Papers.arxiv_2011_09885.cyclicCompletionSum`,
  `Papers.arxiv_2011_09885.weylMaxDivergenceSet_eq_iInter_iUnion`,
  `Papers.arxiv_2011_09885.measurableSet_weylLargeSet`,
  `Papers.arxiv_2011_09885.measurableSet_weylMaxDivergenceSet`,
  `Papers.arxiv_2011_09885.weylMaxDivergenceSet_anti`,
  `Papers.arxiv_2011_09885.zero_mem_weylMaxDivergenceSet`,
  `Papers.arxiv_2011_09885.weylMaxDivergenceSet_eq_coe_image`.
* Witnesses: `Papers.arxiv_2011_09885.isOneDimRectCollection_grid_three`,
  `Papers.arxiv_2011_09885.not_isOneDimRectCollection_stacked_three`,
  `Papers.arxiv_2011_09885.zero_mem_weylLargeSet_one_one_three`,
  `Papers.arxiv_2011_09885.quarter_notMem_weylLargeSet_one_one_three`,
  `Papers.arxiv_2011_09885.quarter_notMem_weylMaxDivergenceSet_one`.

## Source correspondence

`main.tex`:
* Section 2: `IsAxisParallelRect`, `IsOneDimRectCollectionOn`, `IsOneDimRectCollection`,
  `sum_setIntegral_le_two_mul_integral_sup`, `isOneDimRectCollection_of_grid`.
* Lemma 2.1: `norm_quadWeylSum_locally_const_of_radius`,
  `norm_quadWeylSum_locally_const_upper`, `norm_quadWeylSum_locally_const_asymp`.
* Section 1.1, Corollary 3.1, and display (4.1): `weylLargeSet`,
  `weylSuperlevelSet`, `weylMaxDivergenceSet`, `weylMaxDivergenceSetReal`,
  `weylSpaceTimeDivergenceSet`, `weylMaxDivergenceSet_eq_iInter_iUnion`.
* Section 4 and Lemma 4.1: `barronCompletionSum`, `cyclicCompletionSum`.

## Formalization notes

In `main.tex` (Section 4, Lemma 4.1), the literal sum
$S_M(x, t) = \sum_{h=1}^M h^{-1} |w_M(x + h / M, t)|$
(`Papers.arxiv_2011_09885.barronCompletionSum`)
fails $|w_N(x, t)| \lesssim S_M(x, t)$ (at $N = M$, $x = t = 0$, $|w_M(0, 0)| = M$ while
$S_M(0, 0) = 1$) because the $h = 0$ mode and symmetric cyclic weights $\min(h, M - h)^{-1}$ are
omitted. Both `Papers.arxiv_2011_09885.barronCompletionSum` and the repaired
`Papers.arxiv_2011_09885.cyclicCompletionSum` are defined here.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology GaussSum
open scoped ENNReal Real

namespace Papers.arxiv_2011_09885

/-! ### Part 1: Maximal Quadratic Weyl Function -/

/-- Unit-time maximal function $\sup_{0 < t < 1} \|W_N(x, t)\|$ on $\mathbb{R}$. -/
def quadWeylMax (N : ℕ) (x : ℝ) : ℝ :=
  AddCircle.periodicSchrodingerMax (fun _ ↦ 1) (Finset.Icc (1 : ℤ) (N : ℤ)) x

/-- Unit-time maximal function of the scale-$N$ quadratic Weyl sum on `UnitAddCircle`. -/
def quadWeylMaxCircle (N : ℕ) (x : UnitAddCircle) : ℝ :=
  AddCircle.periodicSchrodingerMaxCircle (fun _ ↦ 1) (Finset.Icc (1 : ℤ) (N : ℤ)) (Set.Ioo 0 1) x

theorem quadWeylMax_def (N : ℕ) (x : ℝ) :
    quadWeylMax N x =
      AddCircle.periodicSchrodingerMax (fun _ ↦ 1) (Finset.Icc (1 : ℤ) (N : ℤ)) x := rfl

theorem quadWeylMaxCircle_def (N : ℕ) (x : UnitAddCircle) :
    quadWeylMaxCircle N x =
      AddCircle.periodicSchrodingerMaxCircle (fun _ ↦ 1) (Finset.Icc (1 : ℤ) (N : ℤ))
        (Set.Ioo 0 1) x := rfl

/-- `quadWeylMax N x` equals the supremum of `‖quadWeylSum N x t‖` over `Set.Ioo 0 1`. -/
theorem quadWeylMax_eq_sSup_Ioo (N : ℕ) (x : ℝ) :
    quadWeylMax N x = sSup ((fun t : ℝ ↦ ‖quadWeylSum N x t‖) '' Set.Ioo 0 1) := by
  rw [quadWeylMax_def, AddCircle.periodicSchrodingerMax_def, AddCircle.periodicSchrodingerMaxOn_def]
  simp_rw [quadWeylSum_eq_periodicSchrodingerSum]

/-- `quadWeylMax N x` equals the supremum of `‖quadWeylSum N x t‖` over `Set.Icc 0 1`. -/
theorem quadWeylMax_eq_sSup_Icc (N : ℕ) (x : ℝ) :
    quadWeylMax N x = sSup ((fun t : ℝ ↦ ‖quadWeylSum N x t‖) '' Set.Icc 0 1) := by
  rw [quadWeylMax_def, AddCircle.periodicSchrodingerMax_eq_Icc,
    AddCircle.periodicSchrodingerMaxOn_def]
  simp_rw [quadWeylSum_eq_periodicSchrodingerSum]

/-- `quadWeylMax N x` equals the supremum of `‖quadWeylSum N x t‖` over `Set.univ`. -/
theorem quadWeylMax_eq_sSup_univ (N : ℕ) (x : ℝ) :
    quadWeylMax N x = sSup ((fun t : ℝ ↦ ‖quadWeylSum N x t‖) '' Set.univ) := by
  rw [quadWeylMax_def, AddCircle.periodicSchrodingerMax_eq_univ,
    AddCircle.periodicSchrodingerMaxOn_def]
  simp_rw [quadWeylSum_eq_periodicSchrodingerSum]

/-- Nonnegativity of `Papers.arxiv_2011_09885.quadWeylMax`. -/
theorem quadWeylMax_nonneg (N : ℕ) (x : ℝ) : 0 ≤ quadWeylMax N x := by
  rw [quadWeylMax_def, AddCircle.periodicSchrodingerMax_def]
  exact AddCircle.periodicSchrodingerMaxOn_nonneg _ _ _ x

/-- Trivial upper bound `Papers.arxiv_2011_09885.quadWeylMax N x ≤ N`. -/
theorem quadWeylMax_le (N : ℕ) (x : ℝ) : quadWeylMax N x ≤ (N : ℝ) := by
  rw [quadWeylMax_def, AddCircle.periodicSchrodingerMax_def]
  refine (AddCircle.periodicSchrodingerMaxOn_le_sum_norm _ _ _ x).trans_eq ?_
  have hcard : (Finset.Icc (1 : ℤ) (N : ℤ)).card = N := by rw [Int.card_Icc]; omega
  simp [hcard]

/-- Pointwise dominance `‖GaussSum.quadWeylSum N x t‖ ≤ Papers.arxiv_2011_09885.quadWeylMax N
x`. -/
theorem norm_quadWeylSum_le_quadWeylMax (N : ℕ) (x t : ℝ) :
    ‖quadWeylSum N x t‖ ≤ quadWeylMax N x := by
  rw [quadWeylSum_eq_periodicSchrodingerSum, quadWeylMax_def]
  exact AddCircle.norm_periodicSchrodingerSum_le_max _ _ x t

@[simp, grind =] theorem quadWeylMax_zero (x : ℝ) : quadWeylMax 0 x = 0 :=
  le_antisymm (by simpa using quadWeylMax_le 0 x) (quadWeylMax_nonneg 0 x)

@[simp, grind =] theorem quadWeylMax_one (x : ℝ) : quadWeylMax 1 x = 1 := by
  rw [quadWeylMax_def, Nat.cast_one, Finset.Icc_self, AddCircle.periodicSchrodingerMax_singleton,
    norm_one]

@[simp, grind =] theorem quadWeylMax_zero_point (N : ℕ) : quadWeylMax N 0 = (N : ℝ) :=
  le_antisymm (quadWeylMax_le N 0) <| by
    have h := norm_quadWeylSum_le_quadWeylMax N 0 0
    rwa [quadWeylSum_zero_zero, Complex.norm_natCast] at h

@[simp, grind =] theorem quadWeylMax_add_int (N : ℕ) (x : ℝ) (k : ℤ) :
    quadWeylMax N (x + (k : ℝ)) = quadWeylMax N x := by
  rw [quadWeylMax_eq_sSup_Ioo, quadWeylMax_eq_sSup_Ioo]
  exact congrArg sSup <| Set.image_congr fun t _ ↦ by rw [quadWeylSum_add_int_left]

/-- `Papers.arxiv_2011_09885.quadWeylMax N` is $1$-periodic on $\mathbb{R}$. -/
theorem quadWeylMax_periodic (N : ℕ) : Function.Periodic (quadWeylMax N) 1 := fun x ↦ by
  simpa using quadWeylMax_add_int N x 1

/-- Continuity of `Papers.arxiv_2011_09885.quadWeylMax N` on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_quadWeylMax (N : ℕ) : Continuous (quadWeylMax N) := by
  rw [show quadWeylMax N = AddCircle.periodicSchrodingerMax (fun _ ↦ 1)
      (Finset.Icc (1 : ℤ) (N : ℤ)) from funext (quadWeylMax_def N)]
  exact AddCircle.continuous_periodicSchrodingerMax _ _

/-- Compactness attainment: there exists `t ∈ Set.Icc 0 1` with
`‖GaussSum.quadWeylSum N x t‖ = Papers.arxiv_2011_09885.quadWeylMax N x`. -/
theorem exists_mem_Icc_norm_quadWeylSum_eq_quadWeylMax (N : ℕ) (x : ℝ) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, ‖quadWeylSum N x t‖ = quadWeylMax N x := by
  have hcont : Continuous (fun t : ℝ ↦ ‖quadWeylSum N x t‖) :=
    ((continuous_quadWeylSum N).comp (continuous_const.prodMk continuous_id)).norm
  obtain ⟨t, ht, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 zero_le_one) hcont.continuousOn
  refine ⟨t, ht, le_antisymm (norm_quadWeylSum_le_quadWeylMax N x t) ?_⟩
  rw [quadWeylMax_eq_sSup_Icc]
  exact csSup_le ((Set.nonempty_Icc.2 zero_le_one).image _) fun _ ⟨_, hs, h⟩ ↦ h ▸ hmax hs

@[simp, grind =] theorem quadWeylMaxCircle_coe (N : ℕ) (x : ℝ) :
    quadWeylMaxCircle N (x : UnitAddCircle) = quadWeylMax N x := by
  rw [quadWeylMaxCircle_def, AddCircle.periodicSchrodingerMaxCircle_coe, quadWeylMax_def,
    AddCircle.periodicSchrodingerMax_def]

/-- Nonnegativity of `Papers.arxiv_2011_09885.quadWeylMaxCircle`. -/
theorem quadWeylMaxCircle_nonneg (N : ℕ) (x : UnitAddCircle) : 0 ≤ quadWeylMaxCircle N x := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [quadWeylMaxCircle_coe]; exact quadWeylMax_nonneg N y

/-- Continuity of `Papers.arxiv_2011_09885.quadWeylMaxCircle N` on `UnitAddCircle`. -/
@[fun_prop] theorem continuous_quadWeylMaxCircle (N : ℕ) : Continuous (quadWeylMaxCircle N) := by
  rw [show quadWeylMaxCircle N = AddCircle.periodicSchrodingerMaxCircle (fun _ ↦ 1)
      (Finset.Icc (1 : ℤ) (N : ℤ)) (Set.Icc 0 1) from funext fun x ↦ by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [quadWeylMaxCircle_coe, AddCircle.periodicSchrodingerMaxCircle_coe, quadWeylMax_def,
      AddCircle.periodicSchrodingerMax_eq_Icc]]
  exact AddCircle.continuous_periodicSchrodingerMaxCircle_Icc _ _ 0 1

/-- Normalized Haar integral of `(quadWeylMaxCircle N x) ^ p` on `UnitAddCircle` equals the
interval integral of `(quadWeylMax N x) ^ p` over `[0, 1]`. -/
theorem integral_quadWeylMaxCircle_rpow_eq_intervalIntegral (N : ℕ) (p : ℝ) :
    ∫ x : UnitAddCircle, (quadWeylMaxCircle N x) ^ p ∂AddCircle.haarAddCircle =
      ∫ x in (0 : ℝ)..1, (quadWeylMax N x) ^ p := by
  rw [AddCircle.integral_haarAddCircle_eq_intervalIntegral]; simp_rw [quadWeylMaxCircle_coe]

/-! ### Part 2: Axis-Parallel Rectangles and One-Dimensional Collections -/

/-- `Q ⊆ ℝ × ℝ` is a closed axis-parallel rectangle of side lengths `dx` and `dt`. -/
def IsAxisParallelRect (Q : Set (ℝ × ℝ)) (dx dt : ℝ) : Prop :=
  ∃ x₀ t₀, Q = Set.Icc x₀ (x₀ + dx) ×ˢ Set.Icc t₀ (t₀ + dt)

/-- A finite collection `𝒬` of subsets of `ℝ × ℝ` is one-dimensional on `X ⊆ ℝ` if every
`x₀ ∈ X` belongs to `Prod.fst '' Q` for at most two sets `Q ∈ 𝒬`. -/
def IsOneDimRectCollectionOn (𝒬 : Finset (Set (ℝ × ℝ))) (X : Set ℝ) : Prop :=
  ∀ x₀ ∈ X, (@Finset.filter _ (fun Q ↦ x₀ ∈ Prod.fst '' Q) (Classical.decPred _) 𝒬).card ≤ 2

/-- A finite collection `𝒬` of subsets of `ℝ × ℝ` is one-dimensional (on `[0, 1]`). -/
def IsOneDimRectCollection (𝒬 : Finset (Set (ℝ × ℝ))) : Prop :=
  IsOneDimRectCollectionOn 𝒬 (Set.Icc 0 1)

theorem isAxisParallelRect_def (Q : Set (ℝ × ℝ)) (dx dt : ℝ) :
    IsAxisParallelRect Q dx dt =
      ∃ x₀ t₀, Q = Set.Icc x₀ (x₀ + dx) ×ˢ Set.Icc t₀ (t₀ + dt) := rfl

@[simp, grind =] theorem isAxisParallelRect_iff (Q : Set (ℝ × ℝ)) (dx dt : ℝ) :
    IsAxisParallelRect Q dx dt ↔
      ∃ x₀ t₀, Q = Set.Icc x₀ (x₀ + dx) ×ˢ Set.Icc t₀ (t₀ + dt) := Iff.rfl

theorem isOneDimRectCollectionOn_def (𝒬 : Finset (Set (ℝ × ℝ))) (X : Set ℝ) :
    IsOneDimRectCollectionOn 𝒬 X =
      ∀ x₀ ∈ X,
        (@Finset.filter _ (fun Q ↦ x₀ ∈ Prod.fst '' Q) (Classical.decPred _) 𝒬).card ≤ 2 := rfl

theorem isOneDimRectCollection_def (𝒬 : Finset (Set (ℝ × ℝ))) :
    IsOneDimRectCollection 𝒬 = IsOneDimRectCollectionOn 𝒬 (Set.Icc 0 1) := rfl

@[simp, grind =] theorem isOneDimRectCollection_iff (𝒬 : Finset (Set (ℝ × ℝ))) :
    IsOneDimRectCollection 𝒬 ↔ IsOneDimRectCollectionOn 𝒬 (Set.Icc 0 1) := Iff.rfl

/-- Every closed axis-parallel rectangle is measurable. -/
theorem IsAxisParallelRect.measurableSet {Q : Set (ℝ × ℝ)} {dx dt : ℝ}
    (hQ : IsAxisParallelRect Q dx dt) : MeasurableSet Q := by
  rcases hQ with ⟨_, _, rfl⟩; exact measurableSet_Icc.prod measurableSet_Icc

/-- When `0 ≤ dt`, the `x`-projection of an axis-parallel rectangle is `[x₀, x₀ + dx]`. -/
theorem IsAxisParallelRect.fst_image {Q : Set (ℝ × ℝ)} {dx dt : ℝ}
    (hQ : IsAxisParallelRect Q dx dt) (hdt : 0 ≤ dt) :
    ∃ x₀ : ℝ, Prod.fst '' Q = Set.Icc x₀ (x₀ + dx) := by
  rcases hQ with ⟨x₀, _, rfl⟩; exact ⟨x₀, Set.fst_image_prod _ (Set.nonempty_Icc.2 (by linarith))⟩

/-- When `0 ≤ dx`, the `t`-projection of an axis-parallel rectangle is `[t₀, t₀ + dt]`. -/
theorem IsAxisParallelRect.snd_image {Q : Set (ℝ × ℝ)} {dx dt : ℝ}
    (hQ : IsAxisParallelRect Q dx dt) (hdx : 0 ≤ dx) :
    ∃ t₀ : ℝ, Prod.snd '' Q = Set.Icc t₀ (t₀ + dt) := by
  rcases hQ with ⟨_, t₀, rfl⟩; exact ⟨t₀, Set.snd_image_prod (Set.nonempty_Icc.2 (by linarith)) _⟩

/-- Two-dimensional Lebesgue measure of an axis-parallel rectangle of side lengths `dx × dt`. -/
theorem IsAxisParallelRect.volume_eq {Q : Set (ℝ × ℝ)} {dx dt : ℝ}
    (hQ : IsAxisParallelRect Q dx dt) : volume Q = ENNReal.ofReal dx * ENNReal.ofReal dt := by
  rcases hQ with ⟨_, _, rfl⟩
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    add_sub_cancel_left, add_sub_cancel_left]

/-- Any subcollection of a one-dimensional collection on `X` is again one-dimensional on `X`. -/
theorem IsOneDimRectCollectionOn.subset {𝒬₁ 𝒬₂ : Finset (Set (ℝ × ℝ))} {X : Set ℝ}
    (h₂ : IsOneDimRectCollectionOn 𝒬₂ X) (hsub : 𝒬₁ ⊆ 𝒬₂) : IsOneDimRectCollectionOn 𝒬₁ X :=
  fun x₀ hx₀ ↦
    (Finset.card_le_card (@Finset.filter_subset_filter _ _ (Classical.decPred _) _ _ hsub)).trans
      (h₂ x₀ hx₀)

/-- Integral domination on a one-dimensional collection of axis-parallel rectangles in `[0, 1] × ℝ`:
if each `Q ∈ 𝒬` has vertical side `0 ≤ dt ≤ L_t` and `x`-projection inside `[0, 1]`, and continuous
`f` satisfies `f p.1 p.2 ≤ g p.1` on each `Q ∈ 𝒬` for continuous `g` nonnegative on `[0, 1]`, then
`∑ Q ∈ 𝒬, ∫ p in Q, f p.1 p.2 ≤ 2 * L_t * ∫ x in (0 : ℝ)..1, g x`. -/
theorem sum_setIntegral_le_two_mul_integral_sup {𝒬 : Finset (Set (ℝ × ℝ))} {L_t : ℝ}
    (hLt : 0 ≤ L_t) (h𝒬 : IsOneDimRectCollection 𝒬)
    (hrect : ∀ Q ∈ 𝒬, ∃ x₀ t₀ dx dt, 0 ≤ dx ∧ 0 ≤ dt ∧ dt ≤ L_t ∧
      Q = Set.Icc x₀ (x₀ + dx) ×ˢ Set.Icc t₀ (t₀ + dt) ∧ Set.Icc x₀ (x₀ + dx) ⊆ Set.Icc 0 1)
    {f : ℝ → ℝ → ℝ} (hf_cont : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g x)
    (hfg : ∀ Q ∈ 𝒬, ∀ p ∈ Q, f p.1 p.2 ≤ g p.1) :
    ∑ Q ∈ 𝒬, ∫ p in Q, f p.1 p.2 ≤ 2 * L_t * ∫ x in (0 : ℝ)..1, g x := by
  classical
  have hg_int : IntegrableOn g (Set.Icc (0 : ℝ) 1) volume :=
    hg_cont.continuousOn.integrableOn_compact isCompact_Icc
  have hQ_bound : ∀ Q ∈ 𝒬,
      ∫ p in Q, f p.1 p.2 ≤ L_t * ∫ x in Set.Icc (0 : ℝ) 1, (Prod.fst '' Q).indicator g x := by
    intro Q hQ
    rcases hrect Q hQ with ⟨x₀, t₀, dx, dt, -, hdt0, hdtL, hQeq, hIsub⟩
    let I := Set.Icc x₀ (x₀ + dx); let J := Set.Icc t₀ (t₀ + dt)
    have hfst : Prod.fst '' Q = I := by
      rw [hQeq, Set.fst_image_prod I (Set.nonempty_Icc.2 (by linarith))]
    have hcomp : IsCompact Q := by rw [hQeq]; exact isCompact_Icc.prod isCompact_Icc
    have hle1 : ∫ p in Q, f p.1 p.2 ≤ ∫ p in Q, g p.1 :=
      setIntegral_mono_on (hf_cont.continuousOn.integrableOn_compact hcomp)
        ((hg_cont.comp continuous_fst).continuousOn.integrableOn_compact hcomp)
        (by rw [hQeq]; exact measurableSet_Icc.prod measurableSet_Icc) (hfg Q hQ)
    have hprod : ∫ p in Q, g p.1 = dt * ∫ x in I, g x := by
      rw [hQeq, Measure.volume_eq_prod]
      have hmul := setIntegral_prod_mul (μ := volume) (ν := volume) g (fun _ ↦ (1 : ℝ)) I J
      simp only [mul_one, setIntegral_const, smul_eq_mul] at hmul
      rw [hmul, mul_comm, Measure.real, Real.volume_Icc, add_sub_cancel_left,
        ENNReal.toReal_ofReal hdt0]
    calc ∫ p in Q, f p.1 p.2 ≤ dt * ∫ x in I, g x := hle1.trans_eq hprod
      _ ≤ L_t * ∫ x in I, g x := mul_le_mul_of_nonneg_right hdtL
          (setIntegral_nonneg measurableSet_Icc fun x hx ↦ hg_nn x (hIsub hx))
      _ = L_t * ∫ x in Set.Icc (0 : ℝ) 1, (Prod.fst '' Q).indicator g x := by
          rw [hfst, setIntegral_indicator measurableSet_Icc,
            Set.inter_eq_self_of_subset_right hIsub]
  have hind_int : ∀ Q ∈ 𝒬,
      IntegrableOn ((Prod.fst '' Q).indicator g) (Set.Icc (0 : ℝ) 1) volume := fun Q hQ ↦ by
    rcases hrect Q hQ with ⟨_, _, _, dt, -, hdt0, -, hQeq, -⟩
    exact hg_int.indicator <| by
      rw [hQeq, Set.fst_image_prod _ (Set.nonempty_Icc.2 (by linarith))]; exact measurableSet_Icc
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∑ Q ∈ 𝒬, (Prod.fst '' Q).indicator g x ≤ 2 * g x := by
    intro x hx
    have hsum : ∑ Q ∈ 𝒬, (Prod.fst '' Q).indicator g x =
        ((@Finset.filter _ (fun Q ↦ x ∈ Prod.fst '' Q) (Classical.decPred _) 𝒬).card : ℝ) *
          g x := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun Q _ ↦ by by_cases h : x ∈ Prod.fst '' Q <;> simp [h]
    rw [hsum]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h𝒬 x hx) (hg_nn x hx)
  have hint_sum : ∫ x in Set.Icc (0 : ℝ) 1, ∑ Q ∈ 𝒬, (Prod.fst '' Q).indicator g x ≤
      2 * ∫ x in (0 : ℝ)..1, g x := by
    have h1 := setIntegral_mono_on (integrable_finsetSum 𝒬 hind_int) (hg_int.const_mul 2)
      measurableSet_Icc hpt
    rw [integral_const_mul] at h1
    conv_rhs at h1 =>
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact h1
  calc ∑ Q ∈ 𝒬, ∫ p in Q, f p.1 p.2
      ≤ L_t * ∑ Q ∈ 𝒬, ∫ x in Set.Icc (0 : ℝ) 1, (Prod.fst '' Q).indicator g x := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hQ_bound
    _ = L_t * ∫ x in Set.Icc (0 : ℝ) 1, ∑ Q ∈ 𝒬, (Prod.fst '' Q).indicator g x := by
        rw [integral_finsetSum 𝒬 hind_int]
    _ ≤ L_t * (2 * ∫ x in (0 : ℝ)..1, g x) := mul_le_mul_of_nonneg_left hint_sum hLt
    _ = 2 * L_t * ∫ x in (0 : ℝ)..1, g x := by ring

/-- Any finite collection `𝒬` of sets whose `x`-projections are distinct grid intervals
`[k / M, (k + 1) / M]` (`M ≥ 1`) is a one-dimensional collection. -/
theorem isOneDimRectCollection_of_grid {M : ℕ} (hM : 1 ≤ M) {𝒬 : Finset (Set (ℝ × ℝ))}
    (hgrid : ∀ Q ∈ 𝒬, ∃ k : ℕ, Prod.fst '' Q = Set.Icc ((k : ℝ) / M) (((k : ℝ) + 1) / M))
    (hinj : Set.InjOn (fun Q : Set (ℝ × ℝ) ↦ Prod.fst '' Q) (𝒬 : Set (Set (ℝ × ℝ)))) :
    IsOneDimRectCollection 𝒬 := by
  classical
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  intro x₀ _
  let F := @Finset.filter _ (fun Q ↦ x₀ ∈ Prod.fst '' Q) (Classical.decPred _) 𝒬
  let m : ℤ := ⌊(M : ℝ) * x₀⌋
  let idx : Set (ℝ × ℝ) → ℤ := fun Q ↦
    if h : Q ∈ 𝒬 then ((Classical.choose (hgrid Q h) : ℕ) : ℤ) else 0
  have hidx_inj : Set.InjOn idx (F : Set (Set (ℝ × ℝ))) := by
    intro Q₁ hQ₁ Q₂ hQ₂ heq
    have h1 := (Finset.mem_filter.mp hQ₁).1; have h2 := (Finset.mem_filter.mp hQ₂).1
    have hk : Classical.choose (hgrid Q₁ h1) = Classical.choose (hgrid Q₂ h2) := by
      exact_mod_cast (by simpa only [idx, dite_eq_left h1, dite_eq_left h2] using heq :
        ((Classical.choose (hgrid Q₁ h1) : ℕ) : ℤ) = ((Classical.choose (hgrid Q₂ h2) : ℕ) : ℤ))
    exact hinj h1 h2 ((Classical.choose_spec (hgrid Q₁ h1)).trans
      (by rw [hk]; exact (Classical.choose_spec (hgrid Q₂ h2)).symm))
  have hidx_mem : F.image idx ⊆ ({m - 1, m} : Finset ℤ) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨Q, hQF, rfl⟩
    rcases Finset.mem_filter.mp hQF with ⟨hQ, hxQ⟩
    set k : ℕ := Classical.choose (hgrid Q hQ)
    rw [Classical.choose_spec (hgrid Q hQ), Set.mem_Icc] at hxQ
    have hlo : (k : ℝ) ≤ (M : ℝ) * x₀ := by
      have := mul_le_mul_of_nonneg_left hxQ.1 hM_pos.le
      rwa [mul_div_cancel₀ _ hM_pos.ne'] at this
    have hhi : (M : ℝ) * x₀ ≤ (k : ℝ) + 1 := by
      have := mul_le_mul_of_nonneg_left hxQ.2 hM_pos.le
      rwa [mul_div_cancel₀ _ hM_pos.ne'] at this
    have hkm : (k : ℤ) ≤ m := Int.le_floor.mpr (by exact_mod_cast hlo)
    have hmk : m ≤ (k : ℤ) + 1 := by
      exact_mod_cast (show (m : ℝ) ≤ ((k : ℤ) + 1 : ℤ) by
        push_cast; exact (Int.floor_le _).trans hhi)
    simp only [idx, dite_eq_left hQ, Finset.mem_insert, Finset.mem_singleton]; omega
  calc F.card = (F.image idx).card := (Finset.card_image_of_injOn hidx_inj).symm
    _ ≤ ({m - 1, m} : Finset ℤ).card := Finset.card_le_card hidx_mem
    _ ≤ 2 := Finset.card_le_two

/-! ### Part 3: Locally Constant Perturbation Lemma -/

private lemma norm_quadWeylSum_sub_le_of_radius {N : ℕ} (hN : 1 ≤ N) {r β x₀ t₀ x t : ℝ}
    (hx : |x - x₀| ≤ r * (N : ℝ) ^ (-2 + β)) (ht : |t - t₀| ≤ r * (N : ℝ) ^ (-3 + β)) :
    ‖quadWeylSum N x t - quadWeylSum N x₀ t₀‖ ≤ 4 * Real.pi * r * (N : ℝ) ^ β := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h2 : (N : ℝ) ^ 2 * (N : ℝ) ^ (-2 + β) = (N : ℝ) ^ β := by
    rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hN_pos]; congr 1; push_cast; ring
  have h3 : (N : ℝ) ^ 3 * (N : ℝ) ^ (-3 + β) = (N : ℝ) ^ β := by
    rw [← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_add hN_pos]; congr 1; push_cast; ring
  calc ‖quadWeylSum N x t - quadWeylSum N x₀ t₀‖
      ≤ 2 * Real.pi * (N : ℝ) ^ 2 * |x - x₀| + 2 * Real.pi * (N : ℝ) ^ 3 * |t - t₀| :=
        norm_quadWeylSum_sub_le N x t x₀ t₀
    _ ≤ 2 * Real.pi * (N : ℝ) ^ 2 * (r * (N : ℝ) ^ (-2 + β)) +
          2 * Real.pi * (N : ℝ) ^ 3 * (r * (N : ℝ) ^ (-3 + β)) :=
        add_le_add (mul_le_mul_of_nonneg_left hx (by positivity))
          (mul_le_mul_of_nonneg_left ht (by positivity))
    _ = 4 * Real.pi * r * (N : ℝ) ^ β := by
        rw [show 2 * Real.pi * (N : ℝ) ^ 2 * (r * (N : ℝ) ^ (-2 + β)) =
              2 * Real.pi * r * ((N : ℝ) ^ 2 * (N : ℝ) ^ (-2 + β)) by ring,
          show 2 * Real.pi * (N : ℝ) ^ 3 * (r * (N : ℝ) ^ (-3 + β)) =
              2 * Real.pi * r * ((N : ℝ) ^ 3 * (N : ℝ) ^ (-3 + β)) by ring, h2, h3]; ring

/-- Explicit radius form of the locally constant lemma for `GaussSum.quadWeylSum`:
if `c N^α ≤ ‖W_N(x₀, t₀)‖ ≤ C N^α` (`N ≥ 1`, `0 ≤ c`) and
`|x - x₀| ≤ (c / (16 π)) N^{-2 + α}`, `|t - t₀| ≤ (c / (16 π)) N^{-3 + α}`, then
`(c / 2) N^α ≤ ‖W_N(x, t)‖ ≤ (C + c / 2) N^α`. -/
theorem norm_quadWeylSum_locally_const_of_radius {N : ℕ} (hN : 1 ≤ N) {α c C x₀ t₀ x t : ℝ}
    (hc : 0 ≤ c) (hlo : c * (N : ℝ) ^ α ≤ ‖quadWeylSum N x₀ t₀‖)
    (hhi : ‖quadWeylSum N x₀ t₀‖ ≤ C * (N : ℝ) ^ α)
    (hx : |x - x₀| ≤ (c / (16 * Real.pi)) * (N : ℝ) ^ (-2 + α))
    (ht : |t - t₀| ≤ (c / (16 * Real.pi)) * (N : ℝ) ^ (-3 + α)) :
    (c / 2) * (N : ℝ) ^ α ≤ ‖quadWeylSum N x t‖ ∧
      ‖quadWeylSum N x t‖ ≤ (C + c / 2) * (N : ℝ) ^ α := by
  have hdiff : ‖quadWeylSum N x t - quadWeylSum N x₀ t₀‖ ≤ (c / 2) * (N : ℝ) ^ α := by
    refine (norm_quadWeylSum_sub_le_of_radius hN hx ht).trans ?_
    rw [show 4 * Real.pi * (c / (16 * Real.pi)) = c / 4 by field_simp [Real.pi_ne_zero]; ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg N) α)
  have h1 := norm_sub_norm_le (quadWeylSum N x₀ t₀) (quadWeylSum N x t); rw [norm_sub_rev] at h1
  exact ⟨by linarith, by linarith [norm_sub_norm_le (quadWeylSum N x t) (quadWeylSum N x₀ t₀)]⟩

/-- Upper locally constant bound on an axis-parallel rectangle of dimensions
`N^{-2 + α - η} × N^{-3 + α - η}` (`N ≥ 1`, `0 ≤ η`): `‖W_N(p)‖ ≤ (C + 4 π) N^α`. -/
theorem norm_quadWeylSum_locally_const_upper {N : ℕ} (hN : 1 ≤ N) {α η C x₀ t₀ : ℝ}
    (hη : 0 ≤ η) {Q : Set (ℝ × ℝ)} (hhi : ‖quadWeylSum N x₀ t₀‖ ≤ C * (N : ℝ) ^ α)
    (hQ : IsAxisParallelRect Q ((N : ℝ) ^ (-2 + α - η)) ((N : ℝ) ^ (-3 + α - η)))
    (hp₀ : (x₀, t₀) ∈ Q) {p : ℝ × ℝ} (hp : p ∈ Q) :
    ‖quadWeylSum N p.1 p.2‖ ≤ (C + 4 * Real.pi) * (N : ℝ) ^ α := by
  rcases hQ with ⟨a, b, rfl⟩; rcases hp₀ with ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
  rcases hp with ⟨⟨hp1a, hp1b⟩, ⟨hp2a, hp2b⟩⟩
  have hx : |p.1 - x₀| ≤ 1 * (N : ℝ) ^ (-2 + (α - η)) := by
    rw [one_mul, show -2 + (α - η) = -2 + α - η by ring]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have ht : |p.2 - t₀| ≤ 1 * (N : ℝ) ^ (-3 + (α - η)) := by
    rw [one_mul, show -3 + (α - η) = -3 + α - η by ring]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiff : ‖quadWeylSum N p.1 p.2 - quadWeylSum N x₀ t₀‖ ≤ 4 * Real.pi * (N : ℝ) ^ α := by
    refine (norm_quadWeylSum_sub_le_of_radius hN hx ht).trans ?_
    rw [mul_one]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)) (by positivity)
  linarith [norm_sub_norm_le (quadWeylSum N p.1 p.2) (quadWeylSum N x₀ t₀)]

/-- Asymptotic two-sided locally constant lemma on axis-parallel rectangles of dimensions
`N^{-2 + α - η} × N^{-3 + α - η}` (`0 < η`, `0 < c`). -/
theorem norm_quadWeylSum_locally_const_asymp (α : ℝ) {η c : ℝ} (hη : 0 < η) (hc : 0 < c)
    (C : ℝ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ x₀ t₀ Q,
      IsAxisParallelRect Q ((N : ℝ) ^ (-2 + α - η)) ((N : ℝ) ^ (-3 + α - η)) →
      (x₀, t₀) ∈ Q → c * (N : ℝ) ^ α ≤ ‖quadWeylSum N x₀ t₀‖ →
      ‖quadWeylSum N x₀ t₀‖ ≤ C * (N : ℝ) ^ α → ∀ p ∈ Q,
        (c / 2) * (N : ℝ) ^ α ≤ ‖quadWeylSum N p.1 p.2‖ ∧
          ‖quadWeylSum N p.1 p.2‖ ≤ (C + c / 2) * (N : ℝ) ^ α := by
  let R : ℝ := 16 * Real.pi / c; have hR_pos : 0 < R := by dsimp [R]; positivity
  refine ⟨max 1 (Nat.ceil (R ^ (1 / η))), le_max_left _ _,
    fun N hN x₀ t₀ Q hQ hp₀ hlo hhi p hp ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ge : R ^ (1 / η) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 1 _).trans hN))
  have hR_le : R ≤ (N : ℝ) ^ η := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hR_pos.le _) hN_ge hη.le
    rwa [← Real.rpow_mul hR_pos.le, one_div_mul_cancel hη.ne', Real.rpow_one] at h
  have hN_neg : (N : ℝ) ^ (-η) ≤ c / (16 * Real.pi) := by
    rw [Real.rpow_neg hN_pos.le, ← one_div]
    have hinv := one_div_le_one_div_of_le hR_pos hR_le
    rwa [show 1 / R = c / (16 * Real.pi) by dsimp [R]; field_simp [hc.ne', Real.pi_ne_zero]] at hinv
  rcases hQ with ⟨a, b, rfl⟩; rcases hp₀ with ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
  rcases hp with ⟨⟨hp1a, hp1b⟩, ⟨hp2a, hp2b⟩⟩
  have hx : |p.1 - x₀| ≤ (c / (16 * Real.pi)) * (N : ℝ) ^ (-2 + α) := by
    refine (abs_le.mpr ⟨by linarith, by linarith⟩ :
        |p.1 - x₀| ≤ (N : ℝ) ^ (-2 + α - η)).trans ?_
    rw [show -2 + α - η = -η + (-2 + α) by ring, Real.rpow_add hN_pos]
    exact mul_le_mul_of_nonneg_right hN_neg (Real.rpow_nonneg hN_pos.le _)
  have ht : |p.2 - t₀| ≤ (c / (16 * Real.pi)) * (N : ℝ) ^ (-3 + α) := by
    refine (abs_le.mpr ⟨by linarith, by linarith⟩ :
        |p.2 - t₀| ≤ (N : ℝ) ^ (-3 + α - η)).trans ?_
    rw [show -3 + α - η = -η + (-3 + α) by ring, Real.rpow_add hN_pos]
    exact mul_le_mul_of_nonneg_right hN_neg (Real.rpow_nonneg hN_pos.le _)
  exact norm_quadWeylSum_locally_const_of_radius hN1 hc.le hlo hhi hx ht

/-! ### Part 4: Level Sets, Divergence Sets, and Completion Sums -/

/-- Large-value set `{x ∈ 𝕋 | c N^α ≤ quadWeylMaxCircle N x}` on `UnitAddCircle`. -/
def weylLargeSet (α c : ℝ) (N : ℕ) : Set UnitAddCircle :=
  {x | c * (N : ℝ) ^ α ≤ quadWeylMaxCircle N x}

/-- Unit-constant superlevel set `{x ∈ 𝕋 | N^α ≤ quadWeylMaxCircle N x}` on `UnitAddCircle`. -/
def weylSuperlevelSet (α : ℝ) (N : ℕ) : Set UnitAddCircle := weylLargeSet α 1 N

/-- Maximal divergence set `{x ∈ 𝕋 | ∃ᶠ N, N^α ≤ quadWeylMaxCircle N x}` on `UnitAddCircle`. -/
def weylMaxDivergenceSet (α : ℝ) : Set UnitAddCircle :=
  {x | ∃ᶠ (N : ℕ) in Filter.atTop, (N : ℝ) ^ α ≤ quadWeylMaxCircle N x}

/-- Maximal divergence set `{x ∈ [0, 1] | ∃ᶠ N, N^α ≤ quadWeylMax N x}` on `[0, 1]`. -/
def weylMaxDivergenceSetReal (α : ℝ) : Set ℝ :=
  {x ∈ Set.Icc (0 : ℝ) 1 | ∃ᶠ (N : ℕ) in Filter.atTop, (N : ℝ) ^ α ≤ quadWeylMax N x}

/-- Space-time divergence set `{(x, t) ∈ 𝕋 × 𝕋 | ∃ᶠ N, N^α ≤ ‖W_N(x, t)‖}`, via
`AddCircle.periodicSchrodingerCircle` lifted in time by `AddCircle.liftIco`. -/
def weylSpaceTimeDivergenceSet (α : ℝ) : Set (UnitAddCircle × UnitAddCircle) :=
  {p | ∃ᶠ (N : ℕ) in Filter.atTop,
    (N : ℝ) ^ α ≤ ‖AddCircle.liftIco (1 : ℝ) 0
      (AddCircle.periodicSchrodingerCircle (fun _ ↦ 1) (Finset.Icc (1 : ℤ) (N : ℤ)) p.1) p.2‖}

/-- Literal completion sum `∑_{h=1}^M h^{-1} ‖W_M(x + h / M, t)‖` from the source paper. -/
def barronCompletionSum (M : ℕ) (x t : ℝ) : ℝ :=
  ∑ h ∈ Finset.Icc 1 M, (1 / (h : ℝ)) * ‖quadWeylSum M (x + (h : ℝ) / (M : ℝ)) t‖

/-- Repaired cyclic completion sum
`‖W_M(x, t)‖ + (1 / 2) ∑_{h=1}^{M-1} min(h, M - h)^{-1} ‖W_M(x + h / M, t)‖`. -/
def cyclicCompletionSum (M : ℕ) (x t : ℝ) : ℝ :=
  ‖quadWeylSum M x t‖ + (1 / 2 : ℝ) * ∑ h ∈ Finset.Icc 1 (M - 1),
    (1 / (min h (M - h) : ℝ)) * ‖quadWeylSum M (x + (h : ℝ) / (M : ℝ)) t‖

theorem weylLargeSet_def (α c : ℝ) (N : ℕ) :
    weylLargeSet α c N = {x | c * (N : ℝ) ^ α ≤ quadWeylMaxCircle N x} := rfl

@[simp, grind =] theorem mem_weylLargeSet (α c : ℝ) (N : ℕ) (x : UnitAddCircle) :
    x ∈ weylLargeSet α c N ↔ c * (N : ℝ) ^ α ≤ quadWeylMaxCircle N x := Iff.rfl

theorem weylSuperlevelSet_def (α : ℝ) (N : ℕ) :
    weylSuperlevelSet α N = weylLargeSet α 1 N := rfl

@[simp, grind =] theorem mem_weylSuperlevelSet (α : ℝ) (N : ℕ) (x : UnitAddCircle) :
    x ∈ weylSuperlevelSet α N ↔ (N : ℝ) ^ α ≤ quadWeylMaxCircle N x := by
  simp [weylSuperlevelSet_def]

theorem weylMaxDivergenceSet_def (α : ℝ) :
    weylMaxDivergenceSet α =
      {x | ∃ᶠ (N : ℕ) in Filter.atTop, (N : ℝ) ^ α ≤ quadWeylMaxCircle N x} := rfl

@[simp, grind =] theorem mem_weylMaxDivergenceSet (α : ℝ) (x : UnitAddCircle) :
    x ∈ weylMaxDivergenceSet α ↔
      ∃ᶠ (N : ℕ) in Filter.atTop, (N : ℝ) ^ α ≤ quadWeylMaxCircle N x := Iff.rfl

theorem weylMaxDivergenceSetReal_def (α : ℝ) :
    weylMaxDivergenceSetReal α =
      {x ∈ Set.Icc (0 : ℝ) 1 | ∃ᶠ (N : ℕ) in Filter.atTop, (N : ℝ) ^ α ≤ quadWeylMax N x} := rfl

@[simp, grind =] theorem mem_weylMaxDivergenceSetReal (α x : ℝ) :
    x ∈ weylMaxDivergenceSetReal α ↔
      x ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ᶠ (N : ℕ) in Filter.atTop, (N : ℝ) ^ α ≤ quadWeylMax N x := Iff.rfl

theorem weylSpaceTimeDivergenceSet_def (α : ℝ) :
    weylSpaceTimeDivergenceSet α =
      {p | ∃ᶠ (N : ℕ) in Filter.atTop,
        (N : ℝ) ^ α ≤ ‖AddCircle.liftIco (1 : ℝ) 0
          (AddCircle.periodicSchrodingerCircle (fun _ ↦ 1)
            (Finset.Icc (1 : ℤ) (N : ℤ)) p.1) p.2‖} := rfl

@[simp, grind =] theorem mem_weylSpaceTimeDivergenceSet_coe (α x t : ℝ) :
    ((x : UnitAddCircle), (t : UnitAddCircle)) ∈ weylSpaceTimeDivergenceSet α ↔
      ∃ᶠ (N : ℕ) in Filter.atTop, (N : ℝ) ^ α ≤ ‖quadWeylSum N x t‖ := by
  have heval (N : ℕ) :
      AddCircle.liftIco (1 : ℝ) 0
        (AddCircle.periodicSchrodingerCircle (fun _ ↦ 1) (Finset.Icc (1 : ℤ) (N : ℤ))
          (x : UnitAddCircle)) (t : UnitAddCircle) = quadWeylSum N x t := by
    let t₀ : ℝ := (AddCircle.equivIco (1 : ℝ) 0 (t : UnitAddCircle) : ℝ)
    have hdiff : t - t₀ ∈ AddSubgroup.zmultiples (1 : ℝ) := by
      simpa [sub_eq_neg_add] using
        QuotientAddGroup.eq.mp (AddCircle.coe_equivIco (y := (t : UnitAddCircle)))
    rcases AddSubgroup.mem_zmultiples_iff.mp hdiff with ⟨k, hk⟩
    have ht_eq : t = t₀ + (k : ℝ) := by rw [zsmul_eq_mul, mul_one] at hk; linarith
    change AddCircle.periodicSchrodingerCircle (fun _ ↦ 1) (Finset.Icc (1 : ℤ) (N : ℤ))
      (x : UnitAddCircle) t₀ = quadWeylSum N x t
    rw [AddCircle.periodicSchrodingerCircle_coe, ← quadWeylSum_eq_periodicSchrodingerSum,
      ht_eq, quadWeylSum_add_int_right]
  simp [weylSpaceTimeDivergenceSet_def, heval]

theorem barronCompletionSum_def (M : ℕ) (x t : ℝ) :
    barronCompletionSum M x t =
      ∑ h ∈ Finset.Icc 1 M, (1 / (h : ℝ)) * ‖quadWeylSum M (x + (h : ℝ) / (M : ℝ)) t‖ := rfl

/-- Nonnegativity of `Papers.arxiv_2011_09885.barronCompletionSum`. -/
theorem barronCompletionSum_nonneg (M : ℕ) (x t : ℝ) : 0 ≤ barronCompletionSum M x t :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (norm_nonneg _)

theorem cyclicCompletionSum_def (M : ℕ) (x t : ℝ) :
    cyclicCompletionSum M x t =
      ‖quadWeylSum M x t‖ + (1 / 2 : ℝ) * ∑ h ∈ Finset.Icc 1 (M - 1),
        (1 / (min h (M - h) : ℝ)) * ‖quadWeylSum M (x + (h : ℝ) / (M : ℝ)) t‖ := rfl

/-- Nonnegativity of `Papers.arxiv_2011_09885.cyclicCompletionSum`. -/
theorem cyclicCompletionSum_nonneg (M : ℕ) (x t : ℝ) : 0 ≤ cyclicCompletionSum M x t :=
  add_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun h hh ↦
    mul_nonneg (one_div_nonneg.mpr (le_min (Nat.cast_nonneg h)
      (sub_nonneg.mpr (by exact_mod_cast (by rw [Finset.mem_Icc] at hh; omega : h ≤ M)))))
      (norm_nonneg _)))

/-- Countable `limsup` representation
`weylMaxDivergenceSet α = ⋂ M, ⋃ N ≥ M, weylSuperlevelSet α N`. -/
theorem weylMaxDivergenceSet_eq_iInter_iUnion (α : ℝ) :
    weylMaxDivergenceSet α = ⋂ M : ℕ, ⋃ N ≥ M, weylSuperlevelSet α N := by
  ext x; simp [Filter.frequently_atTop]

/-- Every large-value set `Papers.arxiv_2011_09885.weylLargeSet α c N` is measurable. -/
theorem measurableSet_weylLargeSet (α c : ℝ) (N : ℕ) : MeasurableSet (weylLargeSet α c N) :=
  (isClosed_le continuous_const (continuous_quadWeylMaxCircle N)).measurableSet

/-- The maximal divergence set `Papers.arxiv_2011_09885.weylMaxDivergenceSet α` is measurable. -/
theorem measurableSet_weylMaxDivergenceSet (α : ℝ) : MeasurableSet (weylMaxDivergenceSet α) := by
  rw [weylMaxDivergenceSet_eq_iInter_iUnion]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iUnion fun _ ↦ measurableSet_weylLargeSet _ _ _

/-- `Papers.arxiv_2011_09885.weylMaxDivergenceSet` is antitone in the exponent `α : ℝ`. -/
theorem weylMaxDivergenceSet_anti : Antitone weylMaxDivergenceSet := fun _ _ hα _ hx ↦ by
  rw [mem_weylMaxDivergenceSet] at hx ⊢
  exact (hx.and_eventually (Filter.eventually_ge_atTop 1)).mono fun _ ⟨hNα, hN1⟩ ↦
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) hα).trans hNα

/-- For every `α ≤ 1`, `(0 : UnitAddCircle)` lies in
`Papers.arxiv_2011_09885.weylMaxDivergenceSet α`. -/
theorem zero_mem_weylMaxDivergenceSet {α : ℝ} (hα : α ≤ 1) :
    (0 : UnitAddCircle) ∈ weylMaxDivergenceSet α := by
  rw [mem_weylMaxDivergenceSet, Filter.frequently_atTop]
  intro M; refine ⟨max M 1, le_max_left _ _, ?_⟩
  change ((max M 1 : ℕ) : ℝ) ^ α ≤ quadWeylMaxCircle (max M 1) ((0 : ℝ) : UnitAddCircle)
  rw [quadWeylMaxCircle_coe, quadWeylMax_zero_point]
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast le_max_right M 1) hα).trans_eq
    (Real.rpow_one _)

/-- Quotient-map correspondence between `weylMaxDivergenceSetReal α` on `[0, 1]` and
`weylMaxDivergenceSet α` on `UnitAddCircle`. -/
theorem weylMaxDivergenceSet_eq_coe_image (α : ℝ) :
    ((↑) : ℝ → UnitAddCircle) '' weylMaxDivergenceSetReal α = weylMaxDivergenceSet α := by
  ext x
  constructor
  · rintro ⟨_, ⟨-, hy⟩, rfl⟩; simpa [mem_weylMaxDivergenceSet] using hy
  · intro hx
    let y : ℝ := (AddCircle.equivIco (1 : ℝ) 0 x : ℝ)
    have hIco := (AddCircle.equivIco (1 : ℝ) 0 x).2
    have hy_coe : (y : UnitAddCircle) = x := AddCircle.coe_equivIco
    refine ⟨y, ⟨⟨hIco.1, by linarith [hIco.2]⟩, ?_⟩, hy_coe⟩
    rw [mem_weylMaxDivergenceSet, ← hy_coe] at hx; simpa only [quadWeylMaxCircle_coe] using hx

/-! ### Part 5: Nontrivial Positive and Negative Witnesses -/

/-- Positive witness on `ℝ × ℝ`: three distinct grid rectangles on `[0, 1]` form a
one-dimensional collection (`card = 3 > 2`). -/
theorem isOneDimRectCollection_grid_three :
    IsOneDimRectCollection
      ({Set.Icc (0 : ℝ) (1 / 3) ×ˢ Set.Icc (0 : ℝ) 1,
        Set.Icc (1 / 3 : ℝ) (2 / 3) ×ˢ Set.Icc (0 : ℝ) 1,
        Set.Icc (2 / 3 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1} : Finset (Set (ℝ × ℝ))) := by
  refine isOneDimRectCollection_of_grid (M := 3) (by decide)
    (fun Q hQ ↦ ?_) (fun Q₁ h₁ Q₂ h₂ heq ↦ ?_)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl | rfl
    · exact ⟨0, by rw [Set.fst_image_prod _ (Set.nonempty_Icc.2 zero_le_one)]; norm_num⟩
    · exact ⟨1, by rw [Set.fst_image_prod _ (Set.nonempty_Icc.2 zero_le_one)]; norm_num⟩
    · exact ⟨2, by rw [Set.fst_image_prod _ (Set.nonempty_Icc.2 zero_le_one)]; norm_num⟩
  · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
      simp only [Set.fst_image_prod _ (Set.nonempty_Icc.2 zero_le_one)] at heq
    all_goals first | rfl | (rw [Set.Icc_eq_Icc_iff (by norm_num)] at heq; norm_num at heq)

/-- Negative witness on `ℝ × ℝ`: three vertically stacked rectangles sharing `[0, 1]` as their
`x`-projection fail `Papers.arxiv_2011_09885.IsOneDimRectCollection`. -/
theorem not_isOneDimRectCollection_stacked_three :
    ¬ IsOneDimRectCollection
      ({Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2,
        Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (2 : ℝ) 3} : Finset (Set (ℝ × ℝ))) := by
  classical
  let R₀ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  let R₁ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2
  let R₂ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (2 : ℝ) 3
  have h01 : R₀ ≠ R₁ := fun h ↦ by
    have : ((0 : ℝ), (0 : ℝ)) ∈ R₁ := h ▸ ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
    norm_num [R₁] at this
  have h02 : R₀ ≠ R₂ := fun h ↦ by
    have : ((0 : ℝ), (0 : ℝ)) ∈ R₂ := h ▸ ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
    norm_num [R₂] at this
  have h12 : R₁ ≠ R₂ := fun h ↦ by
    have : ((0 : ℝ), (1 : ℝ)) ∈ R₂ := h ▸ ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, by norm_num⟩⟩
    norm_num [R₂] at this
  intro hcol
  have hcard := hcol 0 ⟨le_rfl, zero_le_one⟩
  have hfilt : (@Finset.filter _ (fun Q : Set (ℝ × ℝ) ↦ (0 : ℝ) ∈ Prod.fst '' Q)
      (Classical.decPred _) {R₀, R₁, R₂}) = {R₀, R₁, R₂} :=
    Finset.filter_true_of_mem fun Q hQ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
      rcases hQ with rfl | rfl | rfl
      · exact ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩
      · exact ⟨(0, 1), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, by norm_num⟩⟩, rfl⟩
      · exact ⟨(0, 2), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, by norm_num⟩⟩, rfl⟩
  rw [hfilt, Finset.card_insert_of_notMem (by simp [h01, h02]),
    Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton] at hcard; omega

private lemma norm_exp_phase_eq_one (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma exists_int_eq_sub_of_two_le_norm_exp_add {α β : ℝ}
    (h : 2 ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) +
      Complex.exp (2 * Real.pi * Complex.I * (β : ℂ))‖) : ∃ k : ℤ, (k : ℝ) = β - α := by
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((β - α : ℝ) : ℂ))
  have hz : ‖z‖ = 1 := norm_exp_phase_eq_one (β - α)
  have hfac : Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) +
      Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) * (z + 1) := by
    dsimp [z]; rw [mul_add, mul_one, ← Complex.exp_add, add_comm]; congr 2; push_cast; ring
  rw [hfac, norm_mul, norm_exp_phase_eq_one, one_mul] at h
  have hpar : ‖z - 1‖ ^ 2 + ‖z + 1‖ ^ 2 = 2 * (‖z‖ ^ 2 + 1) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.add_re,
      Complex.sub_im, Complex.add_im, Complex.one_re, Complex.one_im]; ring
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp
    (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (z - 1)])))
  refine ⟨k, Complex.ofReal_injective (mul_left_cancel₀ (a := 2 * (Real.pi : ℂ) * Complex.I)
    (by simp [Real.pi_ne_zero, Complex.I_ne_zero]) ?_)⟩
  linear_combination -hk

private lemma quadWeylMax_quarter_lt {N : ℕ} (hN : 3 ≤ N) : quadWeylMax N (1 / 4) < (N : ℝ) := by
  obtain ⟨t, -, ht⟩ := exists_mem_Icc_norm_quadWeylSum_eq_quadWeylMax N (1 / 4)
  rw [← ht]
  have h3 : ‖quadWeylSum 3 (1 / 4) t‖ < 3 := by
    by_contra hge; push Not at hge
    let z : ℕ → ℂ := fun n ↦
      Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * (1 / 4) + (n : ℝ) ^ 2 * t : ℝ) : ℂ))
    have hsum : quadWeylSum 3 (1 / 4) t = z 1 + z 2 + z 3 := by
      rw [quadWeylSum_def, show Finset.Icc 1 3 = {1, 2, 3} by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        add_assoc]
      dsimp [z]; congr 1
      · congr 1; congr 1; push_cast; ring
      · congr 1 <;> (congr 1; congr 1; push_cast; ring)
    rw [hsum] at hge
    have h12 : 2 ≤ ‖z 1 + z 2‖ := by
      linarith [(norm_add_le (z 1 + z 2) (z 3)).trans_eq (by rw [norm_exp_phase_eq_one])]
    have h23 : 2 ≤ ‖z 2 + z 3‖ := by
      rw [add_assoc] at hge
      linarith [(norm_add_le (z 1) (z 2 + z 3)).trans_eq (by rw [norm_exp_phase_eq_one])]
    obtain ⟨k₁, hk₁⟩ := exists_int_eq_sub_of_two_le_norm_exp_add h12
    obtain ⟨k₂, hk₂⟩ := exists_int_eq_sub_of_two_le_norm_exp_add h23
    have hint : 2 * (5 * k₁ - 3 * k₂) = 1 := by
      exact_mod_cast (show ((2 * (5 * k₁ - 3 * k₂) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) by
        push_cast at hk₁ hk₂ ⊢; linarith)
    omega
  have hsplit : quadWeylSum N (1 / 4) t = quadWeylSum 3 (1 / 4) t + ∑ n ∈ Finset.Icc 4 N,
      Complex.exp (2 * Real.pi * Complex.I *
        ((n : ℂ) * ((1 / 4 : ℝ) : ℂ) + (n : ℂ) ^ 2 * (t : ℂ))) := by
    rw [quadWeylSum_def, quadWeylSum_def, ← Finset.sum_union (by
      rw [Finset.disjoint_left]; intro n hn1 hn2; rw [Finset.mem_Icc] at hn1 hn2; omega)]
    exact Finset.sum_congr (by ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega)
      fun _ _ ↦ rfl
  have htail : ‖∑ n ∈ Finset.Icc 4 N, Complex.exp (2 * Real.pi * Complex.I *
      ((n : ℂ) * ((1 / 4 : ℝ) : ℂ) + (n : ℂ) ^ 2 * (t : ℂ)))‖ ≤ (N : ℝ) - 3 := by
    refine (norm_sum_le _ _).trans_eq ?_
    have hterm (n : ℕ) : ‖Complex.exp (2 * Real.pi * Complex.I *
        ((n : ℂ) * ((1 / 4 : ℝ) : ℂ) + (n : ℂ) ^ 2 * (t : ℂ)))‖ = 1 := by
      rw [show (n : ℂ) * ((1 / 4 : ℝ) : ℂ) + (n : ℂ) ^ 2 * (t : ℂ) =
          (((n : ℝ) * (1 / 4) + (n : ℝ) ^ 2 * t : ℝ) : ℂ) by push_cast; ring]
      exact norm_exp_phase_eq_one _
    rw [Finset.sum_congr rfl fun n _ ↦ hterm n, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
      mul_one, show N + 1 - 4 = N - 3 by omega, Nat.cast_sub hN]; norm_num
  rw [hsplit]; exact (norm_add_le _ _).trans_lt (by linarith)

/-- Positive witness on `UnitAddCircle`: `(0 : UnitAddCircle)` lies in `weylLargeSet 1 1 3`. -/
theorem zero_mem_weylLargeSet_one_one_three : (0 : UnitAddCircle) ∈ weylLargeSet 1 1 3 := by
  change (1 : ℝ) * (3 : ℝ) ^ (1 : ℝ) ≤ quadWeylMaxCircle 3 ((0 : ℝ) : UnitAddCircle)
  rw [quadWeylMaxCircle_coe, quadWeylMax_zero_point]; norm_num

/-- Negative witness on `UnitAddCircle`: `(1 / 4 : ℝ)` does not lie in `weylLargeSet 1 1 3`. -/
theorem quarter_notMem_weylLargeSet_one_one_three :
    ((1 / 4 : ℝ) : UnitAddCircle) ∉ weylLargeSet 1 1 3 := by
  rw [mem_weylLargeSet, quadWeylMaxCircle_coe, one_mul, Real.rpow_one, not_le]
  exact quadWeylMax_quarter_lt le_rfl

/-- Negative witness on `UnitAddCircle`: `(1 / 4 : ℝ)` does not lie in `weylMaxDivergenceSet 1`
(while `(0 : UnitAddCircle) ∈ weylMaxDivergenceSet 1` by `zero_mem_weylMaxDivergenceSet`). -/
theorem quarter_notMem_weylMaxDivergenceSet_one :
    ((1 / 4 : ℝ) : UnitAddCircle) ∉ weylMaxDivergenceSet 1 := by
  rw [mem_weylMaxDivergenceSet, Filter.not_frequently]
  refine Filter.eventually_atTop.mpr ⟨3, fun N hN ↦ ?_⟩
  rw [quadWeylMaxCircle_coe, Real.rpow_one, not_le]; exact quadWeylMax_quarter_lt hN

end Papers.arxiv_2011_09885
end
end
