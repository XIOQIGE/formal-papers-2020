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

public import PaperLib.LinearAlgebra.QuadraticForm.Signature
public import PaperLib.Optimization.Conic.YakubovichSLemma
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Topology.ConnectedComponents

import Mathlib.Analysis.Normed.Module.Connected

/-!
# Foundations and Basic Separation Criteria for Quadratic Level Sets

Foundational definitions, canonical quadratic forms, and elementary separation properties from
Section 1 (and Proposition 2.2 from Section 2) of H.-Q. Nguyen, Y.-C. Chu, and R.-L. Sheu,
"On Separation of level sets for a pair of quadratic functions" (`arXiv:2012.10308`).

## Main declarations

- `Papers.arxiv_2012_10308.Separates`: level-set separation `{g = 0}` separates `S`.
- `Papers.arxiv_2012_10308.IsNonConstantQuad`: non-constancy of `Matrix.inhomogQuad A a a₀`.
- `Papers.arxiv_2012_10308.Separates.disjoint_zeroSet`,
  `Papers.arxiv_2012_10308.Separates.twoSidedSlater`,
  `Papers.arxiv_2012_10308.Separates.not_isPreconnected`,
  `Papers.arxiv_2012_10308.Separates.sign_components`: direct properties of separation.
- `Papers.arxiv_2012_10308.separates_linear_comb`: preservation of zero-level separation
  under linear combinations.
- `Papers.arxiv_2012_10308.ivt_sign_of_isPreconnected`: constant-sign intermediate value
  lemma on connected sets avoiding a level set.
- `Papers.arxiv_2012_10308.separates_zeroSet_iff`: necessary and sufficient sign-change
  criterion for zero-level separation.
- `Papers.arxiv_2012_10308.canonicalForm1` through
  `Papers.arxiv_2012_10308.canonicalForm5`: the five canonical quadratic forms.

## Source correspondence

- `Sep-level_20210105.tex` (`arXiv:2012.10308`):
  - Definition:
    `Separates`.
  - Section 1 properties: `Separates.disjoint_zeroSet`,
    `Separates.zeroSet_subset_compl`, `Separates.twoSidedSlater`, `Separates.not_isPreconnected`,
    `Separates.sign_components`.
  - Proposition: `separates_linear_comb`.
  - Canonical forms `(1.4)–(1.8)` (–):
    `canonicalForm1`–`canonicalForm5`.
  - Lemma: `ivt_sign_of_isPreconnected`.
  - Proposition:
    `separates_zeroSet_iff`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Matrix

namespace Papers.arxiv_2012_10308

section QuadraticHelpers

/-- Non-constancy condition on the quadratic and linear coefficients `(A, a)` of a real
symmetric inhomogeneous quadratic function `Matrix.inhomogQuad A a a₀`. -/
def IsNonConstantQuad {n : Type*} (A : Matrix n n ℝ) (a : n → ℝ) : Prop :=
  A ≠ 0 ∨ a ≠ 0

/-- Definitional expansion of `IsNonConstantQuad`. -/
lemma isNonConstantQuad_def {n : Type*} (A : Matrix n n ℝ) (a : n → ℝ) :
    IsNonConstantQuad A a = (A ≠ 0 ∨ a ≠ 0) := by
  rfl

/-- Characterization of `IsNonConstantQuad`. -/
@[simp, grind =]
lemma isNonConstantQuad_iff {n : Type*} (A : Matrix n n ℝ) (a : n → ℝ) :
    IsNonConstantQuad A a ↔ A ≠ 0 ∨ a ≠ 0 := by
  rfl

private lemma dotProduct_mulVec_comm_symm {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) (x y : n → ℝ) : x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]

private lemma exists_dotProduct_mulVec_ne_zero {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) (hAne : A ≠ 0) : ∃ v : n → ℝ, v ⬝ᵥ A *ᵥ v ≠ 0 := by
  classical
  by_contra! hzero
  apply hAne
  ext i j
  have hii : (Pi.single i (1 : ℝ)) ⬝ᵥ A *ᵥ (Pi.single i 1) = 0 := hzero _
  have hjj : (Pi.single j (1 : ℝ)) ⬝ᵥ A *ᵥ (Pi.single j 1) = 0 := hzero _
  have hij : (Pi.single i (1 : ℝ) + Pi.single j 1) ⬝ᵥ
      A *ᵥ (Pi.single i (1 : ℝ) + Pi.single j 1) = 0 := hzero _
  have hcross : (Pi.single i (1 : ℝ)) ⬝ᵥ A *ᵥ (Pi.single j 1) = A i j := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hsym : (Pi.single j (1 : ℝ)) ⬝ᵥ A *ᵥ (Pi.single i 1) = A i j := by
    rw [dotProduct_mulVec_comm_symm hA, hcross]
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, hcross, hsym, hii, hjj] at hij
  simp only [Matrix.zero_apply]
  linarith

private lemma exists_inhomogQuad_ne_zero_of_matrix_ne_zero {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (hAne : A ≠ 0) (a : n → ℝ) (a₀ : ℝ) :
    ∃ x y : n → ℝ, Matrix.inhomogQuad A a a₀ x ≠ Matrix.inhomogQuad A a a₀ y := by
  obtain ⟨v, hv⟩ := exists_dotProduct_mulVec_ne_zero hA hAne
  by_cases h1 : Matrix.inhomogQuad A a a₀ v = Matrix.inhomogQuad A a a₀ 0
  · refine ⟨-v, 0, fun h2 ↦ hv ?_⟩
    rw [Matrix.inhomogQuad_zero, Matrix.inhomogQuad_apply] at h1 h2
    simp only [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg] at h2
    linarith
  · exact ⟨v, 0, h1⟩

/-- A symmetric inhomogeneous quadratic function `Matrix.inhomogQuad A a a₀` is non-constant on
`n → ℝ` if and only if `IsNonConstantQuad A a`. -/
theorem isNonConstantQuad_iff_exists_ne {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) (a : n → ℝ) (a₀ : ℝ) :
    IsNonConstantQuad A a ↔
      ∃ x y : n → ℝ, Matrix.inhomogQuad A a a₀ x ≠ Matrix.inhomogQuad A a a₀ y := by
  classical
  constructor
  · rintro (hAne | hane)
    · exact exists_inhomogQuad_ne_zero_of_matrix_ne_zero hA hAne a a₀
    · by_cases hA0 : A = 0
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp hane
        have hi' : a i ≠ 0 := hi
        refine ⟨Pi.single i 1, 0, ?_⟩
        simp only [Matrix.inhomogQuad_apply, hA0, Matrix.zero_mulVec, dotProduct_zero, zero_add,
          dotProduct_single, mul_one, mul_zero]
        intro h
        apply hi'
        linarith
      · exact exists_inhomogQuad_ne_zero_of_matrix_ne_zero hA hA0 a a₀
  · rintro ⟨x, y, hne⟩
    by_contra hcon
    simp only [isNonConstantQuad_iff, not_or, not_ne_iff] at hcon
    apply hne
    simp [Matrix.inhomogQuad_apply, hcon.1, hcon.2]

/-- Continuity of `Matrix.inhomogQuad A a a₀` on `n → ℝ`. -/
theorem continuous_inhomogQuad {n : Type*} [Fintype n] (A : Matrix n n ℝ) (a : n → ℝ) (a₀ : ℝ) :
    Continuous (Matrix.inhomogQuad A a a₀) := by
  simp only [Matrix.inhomogQuad_def, dotProduct, Matrix.mulVec]
  fun_prop

/-- Evaluation of `Matrix.inhomogQuad 0 ((1 / 2 : ℝ) • c) c₀` as an affine function
`c ⬝ᵥ x + c₀`. -/
lemma inhomogQuad_zero_affine {n : Type*} [Fintype n] (c : n → ℝ) (c₀ : ℝ) (x : n → ℝ) :
    Matrix.inhomogQuad (0 : Matrix n n ℝ) ((1 / 2 : ℝ) • c) c₀ x =
      c ⬝ᵥ x + c₀ := by
  simp only [Matrix.inhomogQuad_apply, Matrix.zero_mulVec, dotProduct_zero, zero_add,
    smul_dotProduct, smul_eq_mul]
  ring

end QuadraticHelpers

section SeparationDefs

/-- The level set `{x | g x = 0}` separates a set `S : Set X` if there exist nonempty subsets
`L⁻, L⁺ ⊆ S` whose union is `S` and such that `g u * g v < 0` for all `u ∈ L⁻` and `v ∈ L⁺`. -/
def Separates {X : Type*} (S : Set X) (g : X → ℝ) : Prop :=
  ∃ L₁ L₂ : Set X, L₁.Nonempty ∧ L₂.Nonempty ∧ S = L₁ ∪ L₂ ∧
    ∀ u ∈ L₁, ∀ v ∈ L₂, g u * g v < 0

/-- Definitional expansion of `Separates`. -/
lemma separates_def {X : Type*} (S : Set X) (g : X → ℝ) :
    Separates S g =
      (∃ L₁ L₂ : Set X, L₁.Nonempty ∧ L₂.Nonempty ∧ S = L₁ ∪ L₂ ∧
        ∀ u ∈ L₁, ∀ v ∈ L₂, g u * g v < 0) := by
  rfl

/-- Characterization of `Separates`. -/
@[simp, grind =]
lemma separates_iff {X : Type*} (S : Set X) (g : X → ℝ) :
    Separates S g ↔
      ∃ L₁ L₂ : Set X, L₁.Nonempty ∧ L₂.Nonempty ∧ S = L₁ ∪ L₂ ∧
        ∀ u ∈ L₁, ∀ v ∈ L₂, g u * g v < 0 := by
  rfl

/-- If `{g = 0}` separates `S`, then `S` and `{g = 0}` are disjoint (`S ∩ {g = 0} = ∅`). -/
theorem Separates.disjoint_zeroSet {X : Type*} {S : Set X} {g : X → ℝ} (h : Separates S g) :
    S ∩ {x | g x = 0} = ∅ := by
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro hxS hgx
  obtain ⟨L₁, L₂, ⟨u, hu⟩, ⟨v, hv⟩, rfl, hneg⟩ := h
  rcases hxS with hx1 | hx2
  · have hlt := hneg x hx1 v hv
    rw [hgx, zero_mul] at hlt
    exact lt_irrefl 0 hlt
  · have hlt := hneg u hu x hx2
    rw [hgx, mul_zero] at hlt
    exact lt_irrefl 0 hlt

/-- Equivalently, if `{g = 0}` separates `S`, then `{g = 0} ⊆ Sᶜ`. -/
theorem Separates.zeroSet_subset_compl {X : Type*} {S : Set X} {g : X → ℝ} (h : Separates S g) :
    {x | g x = 0} ⊆ Sᶜ := by
  intro x hgx hxS
  have hmem : x ∈ S ∩ {y | g y = 0} := ⟨hxS, hgx⟩
  rw [h.disjoint_zeroSet] at hmem
  exact hmem

/-- If `{g = 0}` separates `S`, then `g` satisfies the two-sided Slater condition on `S`: there
exist points in `S` where `g` is strictly positive and where `g` is strictly negative. -/
theorem Separates.twoSidedSlater {X : Type*} {S : Set X} {g : X → ℝ} (h : Separates S g) :
    (∃ x ∈ S, 0 < g x) ∧ (∃ y ∈ S, g y < 0) := by
  obtain ⟨L₁, L₂, ⟨u, hu⟩, ⟨v, hv⟩, rfl, hneg⟩ := h
  have hlt := hneg u hu v hv
  rcases mul_neg_iff.mp hlt with ⟨hupos, hvneg⟩ | ⟨huneg, hvpos⟩
  · exact ⟨⟨u, Or.inl hu, hupos⟩, ⟨v, Or.inr hv, hvneg⟩⟩
  · exact ⟨⟨v, Or.inr hv, hvpos⟩, ⟨u, Or.inl hu, huneg⟩⟩

/-- Intermediate-value constant-sign lemma: if `C` is preconnected, `h` is continuous on `C`,
and `C ∩ {x | h x = α₀} = ∅`, then `(h x - α₀) * (h y - α₀) > 0` for all `x, y ∈ C`. -/
theorem ivt_sign_of_isPreconnected {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC : IsPreconnected C) {h : X → ℝ} (hh : ContinuousOn h C) (α₀ : ℝ)
    (hdisj : C ∩ {x | h x = α₀} = ∅) :
    ∀ x ∈ C, ∀ y ∈ C, 0 < (h x - α₀) * (h y - α₀) := by
  intro x hx y hy
  have hne : ∀ z ∈ C, h z ≠ α₀ := fun z hz hhz ↦ by
    have hmem : z ∈ C ∩ {w | h w = α₀} := ⟨hz, hhz⟩
    rw [hdisj] at hmem
    exact hmem
  have hnot : ∀ a ∈ C, ∀ b ∈ C, ¬ (h a < α₀ ∧ α₀ < h b) := fun a ha b hb ⟨halt, hbgt⟩ ↦ by
    have hmem : α₀ ∈ Icc (h a) (h b) := ⟨halt.le, hbgt.le⟩
    obtain ⟨c, hcC, hceq⟩ := hC.intermediate_value ha hb hh hmem
    exact hne c hcC hceq
  rcases lt_or_gt_of_ne (hne x hx) with hxlt | hxgt <;>
    rcases lt_or_gt_of_ne (hne y hy) with hylt | hygt
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr hxlt) (sub_neg.mpr hylt)
  · exact (hnot x hx y hy ⟨hxlt, hygt⟩).elim
  · exact (hnot y hy x hx ⟨hylt, hxgt⟩).elim
  · exact mul_pos (sub_pos.mpr hxgt) (sub_pos.mpr hygt)

/-- If `{g = 0}` separates `S` and `g` is continuous on `S`, then `S` is disconnected. -/
theorem Separates.not_isPreconnected {X : Type*} [TopologicalSpace X] {S : Set X} {g : X → ℝ}
    (h : Separates S g) (hg : ContinuousOn g S) : ¬ IsPreconnected S := by
  intro hS
  obtain ⟨⟨x, hxS, hgxpos⟩, ⟨y, hyS, hgyneg⟩⟩ := h.twoSidedSlater
  have hpos := ivt_sign_of_isPreconnected hS hg 0 h.disjoint_zeroSet x hxS y hyS
  simp only [sub_zero] at hpos
  linarith [mul_neg_of_pos_of_neg hgxpos hgyneg]

/-- When `S` is the disjoint union of two nonempty connected sets `C₁, C₂` and `{g = 0}`
separates `S` with `g` continuous on `S`, `g` has constant strict opposite signs on `C₁` and `C₂`
(and the separating partition coincides with `{C₁, C₂}`). -/
theorem Separates.sign_components {X : Type*} [TopologicalSpace X] {S C₁ C₂ : Set X} {g : X → ℝ}
    (h : Separates S g) (hg : ContinuousOn g S) (hC₁ : IsConnected C₁) (hC₂ : IsConnected C₂)
    (hS : S = C₁ ∪ C₂) :
    ((∀ x ∈ C₁, g x < 0) ∧ (∀ y ∈ C₂, 0 < g y)) ∨
      ((∀ x ∈ C₁, 0 < g x) ∧ (∀ y ∈ C₂, g y < 0)) := by
  have hC₁S : C₁ ⊆ S := hS ▸ subset_union_left
  have hC₂S : C₂ ⊆ S := hS ▸ subset_union_right
  have hdisj₁ : C₁ ∩ {x | g x = 0} = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hx hgx
    have hmem : x ∈ S ∩ {y | g y = 0} := ⟨hC₁S hx, hgx⟩
    rw [h.disjoint_zeroSet] at hmem
    exact hmem
  have hdisj₂ : C₂ ∩ {x | g x = 0} = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hx hgx
    have hmem : x ∈ S ∩ {y | g y = 0} := ⟨hC₂S hx, hgx⟩
    rw [h.disjoint_zeroSet] at hmem
    exact hmem
  have hsign₁ := ivt_sign_of_isPreconnected hC₁.isPreconnected (hg.mono hC₁S) 0 hdisj₁
  have hsign₂ := ivt_sign_of_isPreconnected hC₂.isPreconnected (hg.mono hC₂S) 0 hdisj₂
  obtain ⟨c₁, hc₁⟩ := hC₁.nonempty
  obtain ⟨c₂, hc₂⟩ := hC₂.nonempty
  have hne₁ : g c₁ ≠ 0 := fun hz ↦ by
    have hmem : c₁ ∈ C₁ ∩ {x | g x = 0} := ⟨hc₁, hz⟩
    rw [hdisj₁] at hmem
    exact hmem
  have hne₂ : g c₂ ≠ 0 := fun hz ↦ by
    have hmem : c₂ ∈ C₂ ∩ {x | g x = 0} := ⟨hc₂, hz⟩
    rw [hdisj₂] at hmem
    exact hmem
  have h1all_neg (hc : g c₁ < 0) : ∀ x ∈ C₁, g x < 0 := fun x hx ↦ by
    have hp := hsign₁ x hx c₁ hc₁
    simp only [sub_zero] at hp
    exact neg_of_mul_pos_left hp hc.le
  have h1all_pos (hc : 0 < g c₁) : ∀ x ∈ C₁, 0 < g x := fun x hx ↦ by
    have hp := hsign₁ x hx c₁ hc₁
    simp only [sub_zero] at hp
    exact pos_of_mul_pos_left hp hc.le
  have h2all_neg (hc : g c₂ < 0) : ∀ y ∈ C₂, g y < 0 := fun y hy ↦ by
    have hp := hsign₂ y hy c₂ hc₂
    simp only [sub_zero] at hp
    exact neg_of_mul_pos_left hp hc.le
  have h2all_pos (hc : 0 < g c₂) : ∀ y ∈ C₂, 0 < g y := fun y hy ↦ by
    have hp := hsign₂ y hy c₂ hc₂
    simp only [sub_zero] at hp
    exact pos_of_mul_pos_left hp hc.le
  obtain ⟨⟨p, hpS, hppos⟩, ⟨m, hmS, hmneg⟩⟩ := h.twoSidedSlater
  rcases lt_or_gt_of_ne hne₁ with hc₁lt | hc₁gt <;>
    rcases lt_or_gt_of_ne hne₂ with hc₂lt | hc₂gt
  · exfalso
    have h1 := h1all_neg hc₁lt
    have h2 := h2all_neg hc₂lt
    rw [hS] at hpS
    rcases hpS with hp1 | hp2
    · exact absurd (h1 p hp1) (not_lt_of_gt hppos)
    · exact absurd (h2 p hp2) (not_lt_of_gt hppos)
  · exact Or.inl ⟨h1all_neg hc₁lt, h2all_pos hc₂gt⟩
  · exact Or.inr ⟨h1all_pos hc₁gt, h2all_neg hc₂lt⟩
  · exfalso
    have h1 := h1all_pos hc₁gt
    have h2 := h2all_pos hc₂gt
    rw [hS] at hmS
    rcases hmS with hm1 | hm2
    · exact absurd (h1 m hm1) (not_lt_of_gt hmneg)
    · exact absurd (h2 m hm2) (not_lt_of_gt hmneg)

/-- If `{g = 0}` separates `{f = 0}`, then `{α f + β g = 0}` separates `{γ f = 0}` for all
`α, β, γ ∈ ℝ` with `β ≠ 0` and `γ ≠ 0`. -/
theorem separates_linear_comb {X : Type*} {f g : X → ℝ} (hsep : Separates {x | f x = 0} g)
    {α β γ : ℝ} (hβ : β ≠ 0) (hγ : γ ≠ 0) :
    Separates {x | γ * f x = 0} (fun x ↦ α * f x + β * g x) := by
  obtain ⟨L₁, L₂, hL₁, hL₂, hEq, hneg⟩ := hsep
  refine ⟨L₁, L₂, hL₁, hL₂, ?_, fun u hu v hv ↦ ?_⟩
  · ext x
    simp only [mem_ofPred_eq, mul_eq_zero, hγ, false_or]
    exact congrArg (x ∈ ·) hEq |>.to_iff
  · have huS : f u = 0 := by
      have : u ∈ {x | f x = 0} := hEq ▸ Or.inl hu
      exact this
    have hvS : f v = 0 := by
      have : v ∈ {x | f x = 0} := hEq ▸ Or.inr hv
      exact this
    have hguv : g u * g v < 0 := hneg u hu v hv
    have hprod : (α * f u + β * g u) * (α * f v + β * g v) = β ^ 2 * (g u * g v) := by
      rw [huS, hvS]
      ring
    rw [hprod]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hβ) hguv

/-- Alternative criterion for zero-level separation: `{g = 0}` separates `{f = 0}` if and only
if `{f = 0} ∩ {g = 0} = ∅` and there exist `u, v ∈ {f = 0}` with `g u * g v < 0`. -/
theorem separates_zeroSet_iff {X : Type*} (f g : X → ℝ) :
    Separates {x | f x = 0} g ↔
      {x | f x = 0} ∩ {x | g x = 0} = ∅ ∧
        ∃ u ∈ {x | f x = 0}, ∃ v ∈ {x | f x = 0}, g u * g v < 0 := by
  constructor
  · intro h
    refine ⟨h.disjoint_zeroSet, ?_⟩
    obtain ⟨⟨u, hu, hupos⟩, ⟨v, hv, hvneg⟩⟩ := h.twoSidedSlater
    exact ⟨u, hu, v, hv, mul_neg_of_pos_of_neg hupos hvneg⟩
  · rintro ⟨hdisj, u, hu, v, hv, huv⟩
    let Lpos : Set X := {x | f x = 0 ∧ 0 < g x}
    let Lneg : Set X := {x | f x = 0 ∧ g x < 0}
    have hne : ∀ x ∈ {y | f y = 0}, g x ≠ 0 := fun x hx hgx ↦ by
      have hmem : x ∈ {y | f y = 0} ∩ {y | g y = 0} := ⟨hx, hgx⟩
      rw [hdisj] at hmem
      exact hmem
    have hLpos : Lpos.Nonempty := by
      rcases mul_neg_iff.mp huv with ⟨hupos, _⟩ | ⟨_, hvpos⟩
      · exact ⟨u, hu, hupos⟩
      · exact ⟨v, hv, hvpos⟩
    have hLneg : Lneg.Nonempty := by
      rcases mul_neg_iff.mp huv with ⟨_, hvneg⟩ | ⟨huneg, _⟩
      · exact ⟨v, hv, hvneg⟩
      · exact ⟨u, hu, huneg⟩
    refine ⟨Lneg, Lpos, hLneg, hLpos, ?_, fun a ha b hb ↦ mul_neg_of_neg_of_pos ha.2 hb.2⟩
    ext x
    simp only [Lneg, Lpos, mem_union, mem_ofPred_eq]
    constructor
    · intro hx
      rcases lt_or_gt_of_ne (hne x hx) with hlt | hgt
      · exact Or.inl ⟨hx, hlt⟩
      · exact Or.inr ⟨hx, hgt⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx

end SeparationDefs

section CanonicalForms

/-- Indefinite/semidefinite quadratic canonical form with nonnegative constant offset:
`-∑_{i < k} x_i^2 + δ * ∑_{k ≤ i < m} x_i^2 + θ`, where `δ, θ ∈ {0, 1}`. -/
def canonicalForm1 (n k m : ℕ) (δ θ : ℝ) (x : Fin n → ℝ) : ℝ :=
  -(∑ i : Fin n, if (i : ℕ) < k then x i ^ 2 else 0) +
    δ * (∑ i : Fin n, if k ≤ (i : ℕ) ∧ (i : ℕ) < m then x i ^ 2 else 0) + θ

/-- Definitional expansion of `canonicalForm1`. -/
lemma canonicalForm1_def (n k m : ℕ) (δ θ : ℝ) :
    canonicalForm1 n k m δ θ = fun x : Fin n → ℝ ↦
      -(∑ i : Fin n, if (i : ℕ) < k then x i ^ 2 else 0) +
        δ * (∑ i : Fin n, if k ≤ (i : ℕ) ∧ (i : ℕ) < m then x i ^ 2 else 0) + θ := by
  rfl

/-- Evaluation formula for `canonicalForm1`. -/
@[simp, grind =]
lemma canonicalForm1_apply (n k m : ℕ) (δ θ : ℝ) (x : Fin n → ℝ) :
    canonicalForm1 n k m δ θ x =
      -(∑ i : Fin n, if (i : ℕ) < k then x i ^ 2 else 0) +
        δ * (∑ i : Fin n, if k ≤ (i : ℕ) ∧ (i : ℕ) < m then x i ^ 2 else 0) + θ := by
  rfl

/-- Indefinite/semidefinite quadratic canonical form with negative unit constant offset:
`-∑_{i < k} x_i^2 + δ * ∑_{k ≤ i < m} x_i^2 - 1`. -/
def canonicalForm2 (n k m : ℕ) (δ : ℝ) (x : Fin n → ℝ) : ℝ :=
  -(∑ i : Fin n, if (i : ℕ) < k then x i ^ 2 else 0) +
    δ * (∑ i : Fin n, if k ≤ (i : ℕ) ∧ (i : ℕ) < m then x i ^ 2 else 0) - 1

/-- Definitional expansion of `canonicalForm2`. -/
lemma canonicalForm2_def (n k m : ℕ) (δ : ℝ) :
    canonicalForm2 n k m δ = fun x : Fin n → ℝ ↦
      -(∑ i : Fin n, if (i : ℕ) < k then x i ^ 2 else 0) +
        δ * (∑ i : Fin n, if k ≤ (i : ℕ) ∧ (i : ℕ) < m then x i ^ 2 else 0) - 1 := by
  rfl

/-- Evaluation formula for `canonicalForm2`. -/
@[simp, grind =]
lemma canonicalForm2_apply (n k m : ℕ) (δ : ℝ) (x : Fin n → ℝ) :
    canonicalForm2 n k m δ x =
      -(∑ i : Fin n, if (i : ℕ) < k then x i ^ 2 else 0) +
        δ * (∑ i : Fin n, if k ≤ (i : ℕ) ∧ (i : ℕ) < m then x i ^ 2 else 0) - 1 := by
  rfl

/-- Indefinite quadratic canonical form with an uncoupled linear coordinate:
`-∑_{i < k} x_i^2 + δ * ∑_{k ≤ i < m} x_i^2 + x_m` (when `m < n`, reading the `(m+1)`-th
coordinate at 0-based index `m`). -/
def canonicalForm3 (n k m : ℕ) (δ : ℝ) (x : Fin n → ℝ) : ℝ :=
  -(∑ i : Fin n, if (i : ℕ) < k then x i ^ 2 else 0) +
    δ * (∑ i : Fin n, if k ≤ (i : ℕ) ∧ (i : ℕ) < m then x i ^ 2 else 0) +
    if h : m < n then x ⟨m, h⟩ else 0

/-- Definitional expansion of `canonicalForm3`. -/
lemma canonicalForm3_def (n k m : ℕ) (δ : ℝ) :
    canonicalForm3 n k m δ = fun x : Fin n → ℝ ↦
      -(∑ i : Fin n, if (i : ℕ) < k then x i ^ 2 else 0) +
        δ * (∑ i : Fin n, if k ≤ (i : ℕ) ∧ (i : ℕ) < m then x i ^ 2 else 0) +
        if h : m < n then x ⟨m, h⟩ else 0 := by
  rfl

/-- Evaluation formula for `canonicalForm3`. -/
@[simp, grind =]
lemma canonicalForm3_apply (n k m : ℕ) (δ : ℝ) (x : Fin n → ℝ) :
    canonicalForm3 n k m δ x =
      -(∑ i : Fin n, if (i : ℕ) < k then x i ^ 2 else 0) +
        δ * (∑ i : Fin n, if k ≤ (i : ℕ) ∧ (i : ℕ) < m then x i ^ 2 else 0) +
        if h : m < n then x ⟨m, h⟩ else 0 := by
  rfl

/-- Positive-semidefinite quadratic canonical form:
`∑_{i < m} x_i^2 + δ * x_m + c'`. -/
def canonicalForm4 (n m : ℕ) (δ c' : ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, if (i : ℕ) < m then x i ^ 2 else 0) +
    δ * (if h : m < n then x ⟨m, h⟩ else 0) + c'

/-- Definitional expansion of `canonicalForm4`. -/
lemma canonicalForm4_def (n m : ℕ) (δ c' : ℝ) :
    canonicalForm4 n m δ c' = fun x : Fin n → ℝ ↦
      (∑ i : Fin n, if (i : ℕ) < m then x i ^ 2 else 0) +
        δ * (if h : m < n then x ⟨m, h⟩ else 0) + c' := by
  rfl

/-- Evaluation formula for `canonicalForm4`. -/
@[simp, grind =]
lemma canonicalForm4_apply (n m : ℕ) (δ c' : ℝ) (x : Fin n → ℝ) :
    canonicalForm4 n m δ c' x =
      (∑ i : Fin n, if (i : ℕ) < m then x i ^ 2 else 0) +
        δ * (if h : m < n then x ⟨m, h⟩ else 0) + c' := by
  rfl

/-- Affine canonical form: `δ * x_0 + c'`. -/
def canonicalForm5 (n : ℕ) (δ c' : ℝ) (x : Fin n → ℝ) : ℝ :=
  δ * (if h : 0 < n then x ⟨0, h⟩ else 0) + c'

/-- Definitional expansion of `canonicalForm5`. -/
lemma canonicalForm5_def (n : ℕ) (δ c' : ℝ) :
    canonicalForm5 n δ c' = fun x : Fin n → ℝ ↦
      δ * (if h : 0 < n then x ⟨0, h⟩ else 0) + c' := by
  rfl

/-- Evaluation formula for `canonicalForm5`. -/
@[simp, grind =]
lemma canonicalForm5_apply (n : ℕ) (δ c' : ℝ) (x : Fin n → ℝ) :
    canonicalForm5 n δ c' x =
      δ * (if h : 0 < n then x ⟨0, h⟩ else 0) + c' := by
  rfl

private lemma continuous_sum_ite_sq (n : ℕ) (p : Fin n → Prop) [DecidablePred p] :
    Continuous (fun x : Fin n → ℝ ↦ ∑ i : Fin n, if p i then x i ^ 2 else 0) := by
  have heq : (fun x : Fin n → ℝ ↦ ∑ i : Fin n, if p i then x i ^ 2 else 0) =
      fun x : Fin n → ℝ ↦ ∑ i : Fin n, (if p i then (1 : ℝ) else 0) * x i ^ 2 := by
    ext x
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : p i <;> simp [h]
  rw [heq]
  fun_prop

/-- Continuity of `canonicalForm1`. -/
theorem continuous_canonicalForm1 (n k m : ℕ) (δ θ : ℝ) :
    Continuous (canonicalForm1 n k m δ θ) := by
  classical
  simp only [canonicalForm1_def]
  exact ((continuous_sum_ite_sq n fun i ↦ (i : ℕ) < k).neg.add
    (continuous_const.mul (continuous_sum_ite_sq n fun i ↦ k ≤ (i : ℕ) ∧ (i : ℕ) < m))).add
    continuous_const

/-- Continuity of `canonicalForm2`. -/
theorem continuous_canonicalForm2 (n k m : ℕ) (δ : ℝ) :
    Continuous (canonicalForm2 n k m δ) := by
  classical
  simp only [canonicalForm2_def]
  exact ((continuous_sum_ite_sq n fun i ↦ (i : ℕ) < k).neg.add
    (continuous_const.mul (continuous_sum_ite_sq n fun i ↦ k ≤ (i : ℕ) ∧ (i : ℕ) < m))).sub
    continuous_const

/-- Continuity of `canonicalForm3`. -/
theorem continuous_canonicalForm3 (n k m : ℕ) (δ : ℝ) :
    Continuous (canonicalForm3 n k m δ) := by
  classical
  simp only [canonicalForm3_def]
  refine ((continuous_sum_ite_sq n fun i ↦ (i : ℕ) < k).neg.add
    (continuous_const.mul (continuous_sum_ite_sq n fun i ↦ k ≤ (i : ℕ) ∧ (i : ℕ) < m))).add ?_
  by_cases h : m < n
  · simp only [h, ↓reduceDIte]
    fun_prop
  · simp only [h, ↓reduceDIte]
    exact continuous_const

/-- Continuity of `canonicalForm4`. -/
theorem continuous_canonicalForm4 (n m : ℕ) (δ c' : ℝ) :
    Continuous (canonicalForm4 n m δ c') := by
  classical
  simp only [canonicalForm4_def]
  refine ((continuous_sum_ite_sq n fun i ↦ (i : ℕ) < m).add ?_).add continuous_const
  by_cases h : m < n
  · simp only [h, ↓reduceDIte]
    fun_prop
  · simp only [h, ↓reduceDIte]
    exact continuous_const

/-- Continuity of `canonicalForm5`. -/
theorem continuous_canonicalForm5 (n : ℕ) (δ c' : ℝ) :
    Continuous (canonicalForm5 n δ c') := by
  simp only [canonicalForm5_def]
  by_cases h : 0 < n
  · simp only [h, ↓reduceDIte]
    fun_prop
  · simp only [h, ↓reduceDIte]
    fun_prop

end CanonicalForms

end Papers.arxiv_2012_10308
