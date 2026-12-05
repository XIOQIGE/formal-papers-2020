module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huu-Quang Nguyen, Ya-Chi Chu, Ruey-Lin
   Sheu, "On Separation of level sets for a pair of quadratic functions", arXiv:2012.10308,
   https://arxiv.org/abs/2012.10308. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10308.Defs

import Mathlib.Tactic.FinCases

/-!
# Concrete Separation Figures and Examples

Formalization of the concrete planar and one-dimensional quadratic level-set separation
examples and figures from Section 1 of H.-Q. Nguyen, Y.-C. Chu, and R.-L. Sheu, "On Separation of
level sets for a pair of quadratic functions" (`arXiv:2012.10308`), proved on `Matrix.inhomogQuad`
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_10308.fig1F`, `Papers.arxiv_2012_10308.fig1G`,
  `Papers.arxiv_2012_10308.fig1_separates_lt`,
  `Papers.arxiv_2012_10308.fig1_isPreconnected_eq`,
  `Papers.arxiv_2012_10308.fig1_not_separates_eq`: line `{2x - y = 0}` separates the sublevel
  set `{-x^2 + 4y^2 < 0}` but does not separate the connected level set `{-x^2 + 4y^2 = 0}`.
- `Papers.arxiv_2012_10308.fig2F`, `Papers.arxiv_2012_10308.fig2G`,
  `Papers.arxiv_2012_10308.fig2_separates_eq`,
  `Papers.arxiv_2012_10308.fig2_zeroSet_subset_lt`,
  `Papers.arxiv_2012_10308.fig2_not_separates_lt`: line `{x - 5y = 0}` lies inside
  `{-x^2 + 4y^2 - 1 < 0}` and separates the level set `{-x^2 + 4y^2 - 1 = 0}` without separating
  the sublevel set.
- `Papers.arxiv_2012_10308.example1F`, `Papers.arxiv_2012_10308.example1G`,
  `Papers.arxiv_2012_10308.example1G_mat_ne_zero`,
  `Papers.arxiv_2012_10308.example1_zeroSet_f`,
  `Papers.arxiv_2012_10308.example1_separates_eq`: non-affine quadratic `{x^2 - 2x = 0}`
  separates `{x^2 - 1 = 0}`.
- `Papers.arxiv_2012_10308.example2F`, `Papers.arxiv_2012_10308.example2G`,
  `Papers.arxiv_2012_10308.example2_separates_fg`,
  `Papers.arxiv_2012_10308.example2_separates_gf`,
  `Papers.arxiv_2012_10308.example2_mutual_separation`: mutual separation between the two
  hyperbolas `{-x^2 + y^2 + 1 = 0}` and `{-x^2 + y^2 + 2x + 1 = 0}`.

## Source correspondence

- `Sep-level_20210105.tex` (`arXiv:2012.10308`):
  - Figure 1 (, lines 107, 144–169): `fig1F`, `fig1G`,
    `fig1_separates_lt`, `fig1_isPreconnected_eq`, `fig1_not_separates_eq`.
  - Figure 2 (, lines 107, 171–198): `fig2F`, `fig2G`,
    `fig2_separates_eq`, `fig2_zeroSet_subset_lt`, `fig2_not_separates_lt`.
  - Example 1.2 (unlabeled, lines 204–205): `example1F`, `example1G`, `example1G_mat_ne_zero`,
    `example1G_eq_shift`, `example1_zeroSet_f`, `example1_separates_eq`.
  - Example 1.3 (, , lines 211–289):
    `example2F`, `example2G`, `example2_zeroSet_disjoint`, `example2_separates_fg`,
    `example2_separates_gf`, `example2_mutual_separation`.

## Formalization Notes

None.
-/

public section

open Set
open scoped Matrix

namespace Papers.arxiv_2012_10308

section EvaluationHelpers

private lemma isSymm_fin2_diag (a b : ℝ) : (Matrix.of ![![a, 0], ![0, b]]).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma mat_fin2_ne_zero_of_entry00 {a b c d : ℝ} (ha : a ≠ 0) :
    Matrix.of ![![a, b], ![c, d]] ≠ 0 := by
  intro h
  have h00 : a = 0 := by simpa using congrFun (congrFun h 0) 0
  exact ha h00

private lemma inhomogQuad_fin2_diag (a d b₀ b₁ c₀ : ℝ) (p : Fin 2 → ℝ) :
    Matrix.inhomogQuad (Matrix.of ![![a, 0], ![0, d]]) ![b₀, b₁] c₀ p =
      a * (p 0) ^ 2 + d * (p 1) ^ 2 + 2 * b₀ * p 0 + 2 * b₁ * p 1 + c₀ := by
  simp only [Matrix.inhomogQuad_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma inhomogQuad_fin2_diag_zero (a d c₀ : ℝ) (p : Fin 2 → ℝ) :
    Matrix.inhomogQuad (Matrix.of ![![a, 0], ![0, d]]) 0 c₀ p =
      a * (p 0) ^ 2 + d * (p 1) ^ 2 + c₀ := by
  simp only [Matrix.inhomogQuad_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Pi.zero_apply]
  ring

private lemma inhomogQuad_fin2_zero (b₀ b₁ c₀ : ℝ) (p : Fin 2 → ℝ) :
    Matrix.inhomogQuad (0 : Matrix (Fin 2) (Fin 2) ℝ) ![b₀, b₁] c₀ p =
      2 * b₀ * p 0 + 2 * b₁ * p 1 + c₀ := by
  simp only [Matrix.inhomogQuad_apply, Matrix.zero_mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply]
  ring

private lemma isSymm_fin1 (a : ℝ) : (Matrix.of ![![a]]).IsSymm := by
  ext i j; fin_cases i; fin_cases j; rfl

private lemma mat_fin1_ne_zero {a : ℝ} (ha : a ≠ 0) : Matrix.of ![![a]] ≠ 0 := by
  intro h
  have h00 : a = 0 := by simpa using congrFun (congrFun h 0) 0
  exact ha h00

private lemma inhomogQuad_fin1 (a b c₀ : ℝ) (p : Fin 1 → ℝ) :
    Matrix.inhomogQuad (Matrix.of ![![a]]) ![b] c₀ p =
      a * (p 0) ^ 2 + 2 * b * p 0 + c₀ := by
  simp only [Matrix.inhomogQuad_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.of_apply, Matrix.cons_val_fin_one]
  ring

private lemma inhomogQuad_fin1_zero (a c₀ : ℝ) (p : Fin 1 → ℝ) :
    Matrix.inhomogQuad (Matrix.of ![![a]]) 0 c₀ p = a * (p 0) ^ 2 + c₀ := by
  simp only [Matrix.inhomogQuad_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.of_apply, Matrix.cons_val_fin_one, Pi.zero_apply]
  ring

private lemma continuous_line_fin2 (a b : ℝ) : Continuous (fun t : ℝ ↦ ![a * t, b * t]) := by
  refine continuous_pi_iff.mpr fun i ↦ ?_
  fin_cases i
  · change Continuous fun t : ℝ ↦ a * t; fun_prop
  · change Continuous fun t : ℝ ↦ b * t; fun_prop

end EvaluationHelpers

/-! ### Figure 1: Separation of `{f < 0}` Without Separation of `{f = 0}` -/

section Figure1

/-- Quadratic matrix of `f(x, y) = -x^2 + 4 y^2` on `Fin 2 → ℝ`. -/
def fig1FMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 0], ![0, 4]]

/-- Definitional expansion of `fig1FMat`. -/
lemma fig1FMat_def : fig1FMat = Matrix.of ![![-1, 0], ![0, 4]] := by rfl

/-- Entry evaluation for `fig1FMat`. -/
@[simp, grind =]
lemma fig1FMat_apply (i j : Fin 2) : fig1FMat i j = ![![-1, 0], ![0, 4]] i j := by rfl

/-- Symmetry of the quadratic matrix `fig1FMat`. -/
theorem fig1F_isSymm : fig1FMat.IsSymm := by
  rw [fig1FMat_def]; exact isSymm_fin2_diag (-1) 4

/-- Quadratic function `f(x, y) = -x^2 + 4 y^2` on `Fin 2 → ℝ`. -/
def fig1F (p : Fin 2 → ℝ) : ℝ := Matrix.inhomogQuad fig1FMat 0 0 p

/-- Definitional expansion of `fig1F` as an inhomogeneous quadratic form. -/
lemma fig1F_def : fig1F = Matrix.inhomogQuad fig1FMat 0 0 := by rfl

/-- Evaluation formula for `fig1F`. -/
@[simp, grind =]
lemma fig1F_apply (p : Fin 2 → ℝ) : fig1F p = -(p 0) ^ 2 + 4 * (p 1) ^ 2 := by
  rw [fig1F_def, fig1FMat_def, inhomogQuad_fin2_diag_zero]; ring

/-- Affine function `g(x, y) = 2x - y` on `Fin 2 → ℝ` expressed as `Matrix.inhomogQuad`. -/
noncomputable def fig1G (p : Fin 2 → ℝ) : ℝ := Matrix.inhomogQuad 0 ![1, -1 / 2] 0 p

/-- Definitional expansion of `fig1G` as an inhomogeneous quadratic form. -/
lemma fig1G_def : fig1G = Matrix.inhomogQuad 0 ![1, -1 / 2] 0 := by rfl

/-- Evaluation formula for `fig1G`. -/
@[simp, grind =]
lemma fig1G_apply (p : Fin 2 → ℝ) : fig1G p = 2 * p 0 - p 1 := by
  rw [fig1G_def, inhomogQuad_fin2_zero]; ring

/-- Continuity of `fig1G` on `Fin 2 → ℝ`. -/
theorem fig1G_continuous : Continuous fig1G := by
  rw [fig1G_def]; exact continuous_inhomogQuad _ _ _

/-- The line `{2x - y = 0}` separates the strict sublevel set `{-x^2 + 4 y^2 < 0}`. -/
theorem fig1_separates_lt : Separates {p | fig1F p < 0} fig1G := by
  rw [separates_iff]
  refine ⟨{p | fig1F p < 0 ∧ p 0 < 0}, {p | fig1F p < 0 ∧ 0 < p 0}, ?_, ?_, ?_, ?_⟩
  · refine ⟨![-1, 0], ?_, by norm_num⟩
    simp only [fig1F_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · refine ⟨![1, 0], ?_, by norm_num⟩
    simp only [fig1F_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · ext p
    simp only [mem_ofPred_eq, mem_union, fig1F_apply]
    constructor
    · intro hp
      have hne : p 0 ≠ 0 := fun h0 ↦ by rw [h0] at hp; nlinarith [sq_nonneg (p 1)]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr ⟨hp, hgt⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  · intro u hu v hv
    simp only [mem_ofPred_eq, fig1F_apply] at hu hv
    simp only [fig1G_apply]
    have hgu : 2 * u 0 - u 1 < 0 := by
      by_contra! hnonneg
      have hsum : 2 * u 0 + u 1 ≤ 0 := by linarith [hu.2]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hnonneg hsum]
    have hgv : 0 < 2 * v 0 - v 1 := by
      by_contra! hnonpos
      have hsum : 0 ≤ 2 * v 0 + v 1 := by linarith [hv.2]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hnonpos hsum]
    exact mul_neg_of_neg_of_pos hgu hgv

/-- The zero-level set `{-x^2 + 4 y^2 = 0}` is the union of two intersecting lines through `(0, 0)`
and is therefore preconnected. -/
theorem fig1_isPreconnected_eq : IsPreconnected {p | fig1F p = 0} := by
  let γ₁ : ℝ → Fin 2 → ℝ := fun t ↦ ![2 * t, 1 * t]
  let γ₂ : ℝ → Fin 2 → ℝ := fun t ↦ ![-2 * t, 1 * t]
  have hc₁ : IsPreconnected (range γ₁) := by
    rw [← image_univ]; exact isPreconnected_univ.image γ₁ (continuous_line_fin2 2 1).continuousOn
  have hc₂ : IsPreconnected (range γ₂) := by
    rw [← image_univ]; exact isPreconnected_univ.image γ₂ (continuous_line_fin2 (-2) 1).continuousOn
  have h0₁ : (0 : Fin 2 → ℝ) ∈ range γ₁ := ⟨0, by ext i; fin_cases i <;> simp [γ₁]⟩
  have h0₂ : (0 : Fin 2 → ℝ) ∈ range γ₂ := ⟨0, by ext i; fin_cases i <;> simp [γ₂]⟩
  have hunion : IsPreconnected (range γ₁ ∪ range γ₂) := hc₁.union 0 h0₁ h0₂ hc₂
  have hset : {p | fig1F p = 0} = range γ₁ ∪ range γ₂ := by
    ext p
    simp only [mem_ofPred_eq, fig1F_apply, mem_union, mem_range]
    constructor
    · intro hp
      have hfac : (p 0 - 2 * p 1) * (p 0 + 2 * p 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · refine Or.inl ⟨p 1, ?_⟩; ext i; fin_cases i <;> simp [γ₁]; linarith
      · refine Or.inr ⟨p 1, ?_⟩; ext i; fin_cases i <;> simp [γ₂]; linarith
    · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · simp [γ₁]; ring
      · simp [γ₂]; ring
  rwa [hset]

/-- The line `{2x - y = 0}` does not separate the connected level set `{-x^2 + 4 y^2 = 0}`. -/
theorem fig1_not_separates_eq : ¬ Separates {p | fig1F p = 0} fig1G :=
  fun h ↦ h.not_isPreconnected fig1G_continuous.continuousOn fig1_isPreconnected_eq

end Figure1

/-! ### Figure 2: Separation of `{f = 0}` Without Separation of `{f < 0}` -/

section Figure2

/-- Quadratic matrix of `f(x, y) = -x^2 + 4 y^2 - 1` on `Fin 2 → ℝ`. -/
def fig2FMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 0], ![0, 4]]

/-- Definitional expansion of `fig2FMat`. -/
lemma fig2FMat_def : fig2FMat = Matrix.of ![![-1, 0], ![0, 4]] := by rfl

/-- Entry evaluation for `fig2FMat`. -/
@[simp, grind =]
lemma fig2FMat_apply (i j : Fin 2) : fig2FMat i j = ![![-1, 0], ![0, 4]] i j := by rfl

/-- Symmetry of the quadratic matrix `fig2FMat`. -/
theorem fig2F_isSymm : fig2FMat.IsSymm := by
  rw [fig2FMat_def]; exact isSymm_fin2_diag (-1) 4

/-- Quadratic function `f(x, y) = -x^2 + 4 y^2 - 1` on `Fin 2 → ℝ`. -/
def fig2F (p : Fin 2 → ℝ) : ℝ := Matrix.inhomogQuad fig2FMat 0 (-1) p

/-- Definitional expansion of `fig2F` as an inhomogeneous quadratic form. -/
lemma fig2F_def : fig2F = Matrix.inhomogQuad fig2FMat 0 (-1) := by rfl

/-- Evaluation formula for `fig2F`. -/
@[simp, grind =]
lemma fig2F_apply (p : Fin 2 → ℝ) : fig2F p = -(p 0) ^ 2 + 4 * (p 1) ^ 2 - 1 := by
  rw [fig2F_def, fig2FMat_def, inhomogQuad_fin2_diag_zero]; ring

/-- Affine function `g(x, y) = x - 5y` on `Fin 2 → ℝ` expressed as `Matrix.inhomogQuad`. -/
noncomputable def fig2G (p : Fin 2 → ℝ) : ℝ := Matrix.inhomogQuad 0 ![1 / 2, -5 / 2] 0 p

/-- Definitional expansion of `fig2G` as an inhomogeneous quadratic form. -/
lemma fig2G_def : fig2G = Matrix.inhomogQuad 0 ![1 / 2, -5 / 2] 0 := by rfl

/-- Evaluation formula for `fig2G`. -/
@[simp, grind =]
lemma fig2G_apply (p : Fin 2 → ℝ) : fig2G p = p 0 - 5 * p 1 := by
  rw [fig2G_def, inhomogQuad_fin2_zero]; ring

/-- The zero-level line `{x - 5y = 0}` lies strictly inside the sublevel set
`{-x^2 + 4 y^2 - 1 < 0}`. -/
theorem fig2_zeroSet_subset_lt : {p | fig2G p = 0} ⊆ {p | fig2F p < 0} := by
  intro p hp
  simp only [mem_ofPred_eq, fig2G_apply] at hp
  simp only [mem_ofPred_eq, fig2F_apply]
  have hp0 : p 0 = 5 * p 1 := by linarith
  rw [hp0]
  nlinarith [sq_nonneg (p 1)]

/-- Because `{x - 5y = 0} ⊆ {-x^2 + 4 y^2 - 1 < 0}`, the line does not separate the sublevel set. -/
theorem fig2_not_separates_lt : ¬ Separates {p | fig2F p < 0} fig2G := by
  intro h
  have h0_mem : (0 : Fin 2 → ℝ) ∈ {p | fig2G p = 0} := by simp [fig2G_apply]
  exact h.zeroSet_subset_compl h0_mem (fig2_zeroSet_subset_lt h0_mem)

/-- The line `{x - 5y = 0}` separates the zero-level set `{-x^2 + 4 y^2 - 1 = 0}`. -/
theorem fig2_separates_eq : Separates {p | fig2F p = 0} fig2G := by
  rw [separates_zeroSet_iff]
  refine ⟨?_, ![0, -1 / 2], ?_, ![0, 1 / 2], ?_, ?_⟩
  · ext p
    simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hf hg
    have hlt : fig2F p < 0 := fig2_zeroSet_subset_lt hg
    linarith
  · simp only [mem_ofPred_eq, fig2F_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · simp only [mem_ofPred_eq, fig2F_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · simp only [fig2G_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

end Figure2

/-! ### Non-Affine Quadratic Separation in One Variable -/

section Example1

/-- Quadratic matrix of `f(x) = x^2 - 1` on `Fin 1 → ℝ`. -/
def example1FMat : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]

/-- Definitional expansion of `example1FMat`. -/
lemma example1FMat_def : example1FMat = Matrix.of ![![1]] := by rfl

/-- Entry evaluation for `example1FMat`. -/
@[simp, grind =]
lemma example1FMat_apply (i j : Fin 1) : example1FMat i j = 1 := by
  rw [example1FMat_def]; simp

/-- Symmetry of `example1FMat`. -/
theorem example1F_isSymm : example1FMat.IsSymm := by
  rw [example1FMat_def]; exact isSymm_fin1 1

/-- Quadratic function `f(x) = x^2 - 1` on `Fin 1 → ℝ`. -/
def example1F (p : Fin 1 → ℝ) : ℝ := Matrix.inhomogQuad example1FMat 0 (-1) p

/-- Definitional expansion of `example1F` as an inhomogeneous quadratic form. -/
lemma example1F_def : example1F = Matrix.inhomogQuad example1FMat 0 (-1) := by rfl

/-- Evaluation formula for `example1F`. -/
@[simp, grind =]
lemma example1F_apply (p : Fin 1 → ℝ) : example1F p = (p 0) ^ 2 - 1 := by
  rw [example1F_def, example1FMat_def, inhomogQuad_fin1_zero]; ring

/-- Quadratic matrix of `g(x) = x^2 - 2x` on `Fin 1 → ℝ`. -/
def example1GMat : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]

/-- Definitional expansion of `example1GMat`. -/
lemma example1GMat_def : example1GMat = Matrix.of ![![1]] := by rfl

/-- Entry evaluation for `example1GMat`. -/
@[simp, grind =]
lemma example1GMat_apply (i j : Fin 1) : example1GMat i j = 1 := by
  rw [example1GMat_def]; simp

/-- Symmetry of `example1GMat`. -/
theorem example1G_isSymm : example1GMat.IsSymm := by
  rw [example1GMat_def]; exact isSymm_fin1 1

/-- Non-vanishing of `example1GMat`, confirming `g` is genuinely non-affine quadratic. -/
theorem example1G_mat_ne_zero : example1GMat ≠ 0 := by
  rw [example1GMat_def]; exact mat_fin1_ne_zero one_ne_zero

/-- Quadratic function `g(x) = f(x - 1) = x^2 - 2x` on `Fin 1 → ℝ`. -/
def example1G (p : Fin 1 → ℝ) : ℝ := Matrix.inhomogQuad example1GMat ![-1] 0 p

/-- Definitional expansion of `example1G` as an inhomogeneous quadratic form. -/
lemma example1G_def : example1G = Matrix.inhomogQuad example1GMat ![-1] 0 := by rfl

/-- Evaluation formula for `example1G`. -/
@[simp, grind =]
lemma example1G_apply (p : Fin 1 → ℝ) : example1G p = (p 0) ^ 2 - 2 * p 0 := by
  rw [example1G_def, example1GMat_def, inhomogQuad_fin1]; ring

/-- Identity `g(x) = f(x - 1)` on `Fin 1 → ℝ`. -/
theorem example1G_eq_shift (p : Fin 1 → ℝ) : example1G p = example1F (fun i ↦ p i - 1) := by
  simp only [example1G_apply, example1F_apply]; ring

/-- The zero-level set of `f(x) = x^2 - 1` is `{-1, 1}`. -/
theorem example1_zeroSet_f : {p | example1F p = 0} = {![-1], ![1]} := by
  ext p
  simp only [mem_ofPred_eq, example1F_apply, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hp
    have hfac : (p 0 + 1) * (p 0 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · refine Or.inl ?_; ext i; fin_cases i; simp; linarith
    · refine Or.inr ?_; ext i; fin_cases i; simp; linarith
  · rintro (rfl | rfl) <;> norm_num

/-- The non-affine quadratic level set `{x^2 - 2x = 0}` separates `{x^2 - 1 = 0}`. -/
theorem example1_separates_eq : Separates {p | example1F p = 0} example1G := by
  rw [separates_iff]
  refine ⟨{![-1]}, {![1]}, singleton_nonempty _, singleton_nonempty _, ?_, ?_⟩
  · rw [example1_zeroSet_f, insert_eq, union_comm]
  · rintro u hu v hv
    rw [mem_singleton_iff] at hu hv
    subst hu hv
    simp only [example1G_apply, Matrix.cons_val_zero]
    norm_num

end Example1

/-! ### Mutual Separation of Two Hyperbolas -/

section Example2

/-- Quadratic matrix of `f(x, y) = -x^2 + y^2 + 1` on `Fin 2 → ℝ`. -/
def example2FMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 0], ![0, 1]]

/-- Definitional expansion of `example2FMat`. -/
lemma example2FMat_def : example2FMat = Matrix.of ![![-1, 0], ![0, 1]] := by rfl

/-- Entry evaluation for `example2FMat`. -/
@[simp, grind =]
lemma example2FMat_apply (i j : Fin 2) : example2FMat i j = ![![-1, 0], ![0, 1]] i j := by rfl

/-- Symmetry of `example2FMat`. -/
theorem example2F_isSymm : example2FMat.IsSymm := by
  rw [example2FMat_def]; exact isSymm_fin2_diag (-1) 1

/-- Non-vanishing of `example2FMat`. -/
theorem example2F_mat_ne_zero : example2FMat ≠ 0 := by
  rw [example2FMat_def]; exact mat_fin2_ne_zero_of_entry00 (by norm_num)

/-- Quadratic function `f(x, y) = -x^2 + y^2 + 1` on `Fin 2 → ℝ`. -/
def example2F (p : Fin 2 → ℝ) : ℝ := Matrix.inhomogQuad example2FMat 0 1 p

/-- Definitional expansion of `example2F` as an inhomogeneous quadratic form. -/
lemma example2F_def : example2F = Matrix.inhomogQuad example2FMat 0 1 := by rfl

/-- Evaluation formula for `example2F`. -/
@[simp, grind =]
lemma example2F_apply (p : Fin 2 → ℝ) : example2F p = -(p 0) ^ 2 + (p 1) ^ 2 + 1 := by
  rw [example2F_def, example2FMat_def, inhomogQuad_fin2_diag_zero]; ring

/-- Quadratic matrix of `g(x, y) = -x^2 + y^2 + 2x + 1` on `Fin 2 → ℝ`. -/
def example2GMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 0], ![0, 1]]

/-- Definitional expansion of `example2GMat`. -/
lemma example2GMat_def : example2GMat = Matrix.of ![![-1, 0], ![0, 1]] := by rfl

/-- Entry evaluation for `example2GMat`. -/
@[simp, grind =]
lemma example2GMat_apply (i j : Fin 2) : example2GMat i j = ![![-1, 0], ![0, 1]] i j := by rfl

/-- Symmetry of `example2GMat`. -/
theorem example2G_isSymm : example2GMat.IsSymm := by
  rw [example2GMat_def]; exact isSymm_fin2_diag (-1) 1

/-- Non-vanishing of `example2GMat`. -/
theorem example2G_mat_ne_zero : example2GMat ≠ 0 := by
  rw [example2GMat_def]; exact mat_fin2_ne_zero_of_entry00 (by norm_num)

/-- Quadratic function `g(x, y) = -x^2 + y^2 + 2x + 1` on `Fin 2 → ℝ`. -/
def example2G (p : Fin 2 → ℝ) : ℝ := Matrix.inhomogQuad example2GMat ![1, 0] 1 p

/-- Definitional expansion of `example2G` as an inhomogeneous quadratic form. -/
lemma example2G_def : example2G = Matrix.inhomogQuad example2GMat ![1, 0] 1 := by rfl

/-- Evaluation formula for `example2G`. -/
@[simp, grind =]
lemma example2G_apply (p : Fin 2 → ℝ) :
    example2G p = -(p 0) ^ 2 + (p 1) ^ 2 + 2 * p 0 + 1 := by
  rw [example2G_def, example2GMat_def, inhomogQuad_fin2_diag]; ring

/-- The two hyperbolas `{-x^2 + y^2 + 1 = 0}` and `{-x^2 + y^2 + 2x + 1 = 0}` are disjoint. -/
theorem example2_zeroSet_disjoint :
    {p | example2F p = 0} ∩ {p | example2G p = 0} = ∅ := by
  ext p
  simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and,
    example2F_apply, example2G_apply]
  intro hf hg
  have hp0 : p 0 = 0 := by linarith
  rw [hp0] at hf
  nlinarith [sq_nonneg (p 1)]

/-- The hyperbola `{-x^2 + y^2 + 2x + 1 = 0}` separates `{-x^2 + y^2 + 1 = 0}`. -/
theorem example2_separates_fg : Separates {p | example2F p = 0} example2G := by
  rw [separates_zeroSet_iff]
  refine ⟨example2_zeroSet_disjoint, ![-1, 0], ?_, ![1, 0], ?_, ?_⟩
  · simp only [mem_ofPred_eq, example2F_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · simp only [mem_ofPred_eq, example2F_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · simp only [example2G_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

/-- The hyperbola `{-x^2 + y^2 + 1 = 0}` separates `{-x^2 + y^2 + 2x + 1 = 0}`. -/
theorem example2_separates_gf : Separates {p | example2G p = 0} example2F := by
  rw [separates_zeroSet_iff]
  have hdisj : {p | example2G p = 0} ∩ {p | example2F p = 0} = ∅ := by
    rw [inter_comm]; exact example2_zeroSet_disjoint
  have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨hdisj, ![1 + Real.sqrt 2, 0], ?_, ![1 - Real.sqrt 2, 0], ?_, ?_⟩
  · simp only [mem_ofPred_eq, example2G_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [show (1 + Real.sqrt 2) ^ 2 = 3 + 2 * Real.sqrt 2 by linarith [hsqrt]]
  · simp only [mem_ofPred_eq, example2G_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [show (1 - Real.sqrt 2) ^ 2 = 3 - 2 * Real.sqrt 2 by linarith [hsqrt]]
  · simp only [example2F_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hprod :
        (-(1 + Real.sqrt 2) ^ 2 + 0 ^ 2 + 1) * (-(1 - Real.sqrt 2) ^ 2 + 0 ^ 2 + 1) = -4 := by
      have h1 : (1 + Real.sqrt 2) ^ 2 = 3 + 2 * Real.sqrt 2 := by linarith [hsqrt]
      have h2 : (1 - Real.sqrt 2) ^ 2 = 3 - 2 * Real.sqrt 2 := by linarith [hsqrt]
      rw [h1, h2]; linarith [hsqrt]
    rw [hprod]; norm_num

/-- Mutual separation of the two hyperbolas `{-x^2 + y^2 + 1 = 0}` and
`{-x^2 + y^2 + 2x + 1 = 0}`. -/
theorem example2_mutual_separation :
    Separates {p | example2F p = 0} example2G ∧
      Separates {p | example2G p = 0} example2F :=
  ⟨example2_separates_fg, example2_separates_gf⟩

end Example2

end Papers.arxiv_2012_10308
