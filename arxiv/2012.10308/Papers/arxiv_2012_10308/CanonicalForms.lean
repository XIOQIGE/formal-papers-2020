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
import Mathlib.LinearAlgebra.QuadraticForm.Real
import TauCeti.LinearAlgebra.QuadraticForm.Radical

/-!
# Canonical Quadratic Forms, Inertia Diagonalization, and Topological Transfer

Affine and positive-scalar equivalence (`HasAffineScaledForm`), symmetric matrix inertia
bounds (`sigPos_add_sigNeg_eq_rank_of_isSymm`, `sigPos_add_sigNeg_le_of_isSymm`) and
diagonalization (`exists_linearEquiv_diagonal_of_isSymm`), canonical forms `(1.4)`–`(1.8)`,
critical-point invariants, and negation bridges from Sections 1–2 of `Sep-level_20210105.tex`
(`arXiv:2012.10308`), proved under standard Lean axioms.

## Source correspondence
- `(1.4)`–`(1.8)` (–): `exists_canonicalForm_of_isNonConstantQuad`.
- : `sigNeg_eq_and_sigPos_eq_of_hasAffineScaledForm_canonicalForm1`,
  `not_both_hasAffineScaledForm_canonicalForm1_one`.
- : `HasAffineScaledForm.neg_canonicalForm1_of_canonicalForm2`,
  `.neg_canonicalForm1_of_canonicalForm4_neg`, `.canonicalForm1_of_canonicalForm4_pos`,
  `.canonicalForm1_of_canonicalForm4_zero`, `.canonicalForm2_of_canonicalForm4_neg`.
-/

public section

open Filter Set Topology
open scoped Matrix

namespace Papers.arxiv_2012_10308

section AffineScaledForm

/-- Affine change of coordinates and positive scalar equivalence: `f (T y) = α * g y` (`α > 0`). -/
def HasAffineScaledForm {n : ℕ} (f g : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ (α : ℝ) (T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)), 0 < α ∧ ∀ y, f (T y) = α * g y

/-- Definitional expansion of `HasAffineScaledForm`. -/
lemma hasAffineScaledForm_def {n : ℕ} (f g : (Fin n → ℝ) → ℝ) : HasAffineScaledForm f g =
    ∃ (α : ℝ) (T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)), 0 < α ∧ ∀ y, f (T y) = α * g y := by rfl
/-- Characterization of `HasAffineScaledForm`. -/
@[simp, grind =]
lemma hasAffineScaledForm_iff {n : ℕ} (f g : (Fin n → ℝ) → ℝ) : HasAffineScaledForm f g ↔
    ∃ (α : ℝ) (T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)), 0 < α ∧ ∀ y, f (T y) = α * g y := by rfl
/-- Reflexivity of `HasAffineScaledForm`. -/
theorem HasAffineScaledForm.refl {n : ℕ} (f : (Fin n → ℝ) → ℝ) : HasAffineScaledForm f f :=
  ⟨1, AffineEquiv.refl ℝ (Fin n → ℝ), one_pos, fun y ↦ by simp⟩
/-- Symmetry of `HasAffineScaledForm`. -/
theorem HasAffineScaledForm.symm {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (h : HasAffineScaledForm f g) :
    HasAffineScaledForm g f := by
  obtain ⟨α, T, hα, hT⟩ := h; refine ⟨α⁻¹, T.symm, inv_pos.mpr hα, fun x ↦ ?_⟩
  have hfx := hT (T.symm x); rw [T.apply_symm_apply] at hfx; rw [hfx, inv_mul_cancel_left₀ hα.ne']
/-- Transitivity of `HasAffineScaledForm`. -/
theorem HasAffineScaledForm.trans {n : ℕ} {f g h : (Fin n → ℝ) → ℝ}
    (h₁ : HasAffineScaledForm f g) (h₂ : HasAffineScaledForm g h) : HasAffineScaledForm f h := by
  obtain ⟨α₁, T₁, hα₁, hT₁⟩ := h₁; obtain ⟨α₂, T₂, hα₂, hT₂⟩ := h₂
  exact ⟨α₁ * α₂, T₂.trans T₁, mul_pos hα₁ hα₂, fun y ↦ by simp [hT₁, hT₂, mul_assoc]⟩
/-- Negation preserves `HasAffineScaledForm`. -/
theorem HasAffineScaledForm.neg {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (h : HasAffineScaledForm f g) :
    HasAffineScaledForm (-f) (-g) := by
  obtain ⟨α, T, hα, hT⟩ := h; exact ⟨α, T, hα, fun y ↦ by simp [hT y]⟩

private lemma pos_mul_lt {α r : ℝ} (hα : 0 < α) : α * r < 0 ↔ r < 0 :=
  ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hα h⟩
private lemma pos_mul_le {α r : ℝ} (hα : 0 < α) : α * r ≤ 0 ↔ r ≤ 0 :=
  ⟨fun h ↦ by nlinarith, fun h ↦ mul_nonpos_of_nonneg_of_nonpos hα.le h⟩
private lemma image_levelSet_affine {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {α : ℝ}
    (T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (hT : ∀ y, f (T y) = α * g y)
    (P : ℝ → Prop) (hP : ∀ r, P (α * r) ↔ P r) :
    ((T.toContinuousAffineEquiv).toHomeomorph) '' {y | P (g y)} = {x | P (f x)} := by
  ext x; simp only [mem_image, mem_ofPred_eq]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨T.symm x, ?_, T.apply_symm_apply x⟩⟩
  · have hxy : T y = x := hyx; rwa [← hxy, hT y, hP]
  · have hfx := hT (T.symm x); rw [T.apply_symm_apply] at hfx; rwa [← hP (g _), ← hfx]
private lemma isPreconnected_level_iff {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (h : HasAffineScaledForm f g)
    (P : ℝ → Prop) (hP : ∀ α : ℝ, 0 < α → ∀ r, P (α * r) ↔ P r) :
    IsPreconnected {x | P (f x)} ↔ IsPreconnected {y | P (g y)} := by
  obtain ⟨α, T, hα, hT⟩ := h; rw [← image_levelSet_affine T hT P (hP α hα)]
  exact ((T.toContinuousAffineEquiv).toHomeomorph).isPreconnected_image
private lemma natCard_cc_level {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (h : HasAffineScaledForm f g)
    (P : ℝ → Prop) (hP : ∀ α : ℝ, 0 < α → ∀ r, P (α * r) ↔ P r) :
    Nat.card (ConnectedComponents {x | P (f x)}) =
      Nat.card (ConnectedComponents {y | P (g y)}) := by
  obtain ⟨α, T, hα, hT⟩ := h; let e := (T.toContinuousAffineEquiv).toHomeomorph
  have him : e '' {y | P (g y)} = {x | P (f x)} := image_levelSet_affine T hT P (hP α hα)
  have hinv (x : {x | P (f x)}) : e.symm x.1 ∈ {y | P (g y)} := by
    obtain ⟨y, hy, hyx⟩ := show x.1 ∈ e '' {y | P (g y)} from him.symm ▸ x.2; simpa [← hyx] using hy
  let eST : {y | P (g y)} ≃ₜ {x | P (f x)} :=
    ⟨⟨fun y ↦ ⟨e y.1, him ▸ ⟨y.1, y.2, rfl⟩⟩, fun x ↦ ⟨e.symm x.1, hinv x⟩,
      fun _ ↦ Subtype.ext (e.symm_apply_apply _), fun _ ↦ Subtype.ext (e.apply_symm_apply _)⟩,
      (e.continuous.comp continuous_subtype_val).subtype_mk _,
      (e.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  exact (Nat.card_congr (⟨eST.continuous.connectedComponentsMap,
    eST.symm.continuous.connectedComponentsMap,
    fun c ↦ by obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c; simp,
    fun c ↦ by obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c; simp⟩ :
    ConnectedComponents {y | P (g y)} ≃ ConnectedComponents {x | P (f x)})).symm

/-- Preconnectedness of `{f < 0}` is invariant under `HasAffineScaledForm`. -/
theorem HasAffineScaledForm.isPreconnected_lt_iff {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (h : HasAffineScaledForm f g) : IsPreconnected {x | f x < 0} ↔ IsPreconnected {y | g y < 0} :=
  isPreconnected_level_iff h (· < 0) fun _ hα _ ↦ pos_mul_lt hα
/-- Preconnectedness of `{f ≤ 0}` is invariant under `HasAffineScaledForm`. -/
theorem HasAffineScaledForm.isPreconnected_le_iff {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (h : HasAffineScaledForm f g) : IsPreconnected {x | f x ≤ 0} ↔ IsPreconnected {y | g y ≤ 0} :=
  isPreconnected_level_iff h (· ≤ 0) fun _ hα _ ↦ pos_mul_le hα
/-- Preconnectedness of `{f = 0}` is invariant under `HasAffineScaledForm`. -/
theorem HasAffineScaledForm.isPreconnected_eq_iff {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (h : HasAffineScaledForm f g) : IsPreconnected {x | f x = 0} ↔ IsPreconnected {y | g y = 0} :=
  isPreconnected_level_iff h (· = 0) fun _ hα _ ↦ mul_eq_zero_iff_left hα.ne'

/-- Connected-component count of `{f < 0}` is invariant under `HasAffineScaledForm`. -/
theorem HasAffineScaledForm.natCard_connectedComponents_lt {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (h : HasAffineScaledForm f g) :
    Nat.card (ConnectedComponents {x | f x < 0}) = Nat.card (ConnectedComponents {y | g y < 0}) :=
  natCard_cc_level h (· < 0) fun _ hα _ ↦ pos_mul_lt hα
/-- Connected-component count of `{f ≤ 0}` is invariant under `HasAffineScaledForm`. -/
theorem HasAffineScaledForm.natCard_connectedComponents_le {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (h : HasAffineScaledForm f g) :
    Nat.card (ConnectedComponents {x | f x ≤ 0}) = Nat.card (ConnectedComponents {y | g y ≤ 0}) :=
  natCard_cc_level h (· ≤ 0) fun _ hα _ ↦ pos_mul_le hα
/-- Connected-component count of `{f = 0}` is invariant under `HasAffineScaledForm`. -/
theorem HasAffineScaledForm.natCard_connectedComponents_eq {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (h : HasAffineScaledForm f g) :
    Nat.card (ConnectedComponents {x | f x = 0}) = Nat.card (ConnectedComponents {y | g y = 0}) :=
  natCard_cc_level h (· = 0) fun _ hα _ ↦ mul_eq_zero_iff_left hα.ne'

private lemma separates_level_iff {n : ℕ} {f g h : (Fin n → ℝ) → ℝ} {α : ℝ}
    (T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (hT : ∀ y, f (T y) = α * g y)
    (P : ℝ → Prop) (hP : ∀ r, P (α * r) ↔ P r) :
    Separates {x | P (f x)} h ↔ Separates {y | P (g y)} (fun y ↦ h (T y)) := by
  have him : T '' {y | P (g y)} = {x | P (f x)} := image_levelSet_affine T hT P hP
  rw [separates_iff, separates_iff]
  refine ⟨fun ⟨L₁, L₂, ⟨u, hu⟩, ⟨v, hv⟩, hEq, hneg⟩ ↦ ⟨T.symm '' L₁, T.symm '' L₂,
      ⟨T.symm u, u, hu, rfl⟩, ⟨T.symm v, v, hv, rfl⟩,
      by rw [← image_union, ← hEq, ← him]; ext; simp [mem_image],
      fun _ ⟨x₁, hx₁, hax⟩ _ ⟨x₂, hx₂, hbx⟩ ↦ by subst hax hbx; simpa using hneg x₁ hx₁ x₂ hx₂⟩,
    fun ⟨L₁, L₂, ⟨u, hu⟩, ⟨v, hv⟩, hEq, hneg⟩ ↦ ⟨T '' L₁, T '' L₂, ⟨T u, u, hu, rfl⟩,
      ⟨T v, v, hv, rfl⟩, by rw [← image_union, ← hEq, him],
      fun _ ⟨x₁, hx₁, hax⟩ _ ⟨x₂, hx₂, hbx⟩ ↦ by subst hax hbx; exact hneg x₁ hx₁ x₂ hx₂⟩⟩

/-- Separation of zero-level sets transfers along `HasAffineScaledForm`. -/
theorem HasAffineScaledForm.separates_eq_iff {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {α : ℝ}
    {T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)} (hα : 0 < α) (hT : ∀ y, f (T y) = α * g y)
    {h : (Fin n → ℝ) → ℝ} : Separates {x | f x = 0} h ↔ Separates {y | g y = 0} (fun y ↦ h (T y)) :=
  separates_level_iff T hT (· = 0) fun _ ↦ mul_eq_zero_iff_left hα.ne'
/-- Separation of nonpositive sublevel sets transfers along `HasAffineScaledForm`. -/
theorem HasAffineScaledForm.separates_le_iff {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {α : ℝ}
    {T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)} (hα : 0 < α) (hT : ∀ y, f (T y) = α * g y)
    {h : (Fin n → ℝ) → ℝ} : Separates {x | f x ≤ 0} h ↔ Separates {y | g y ≤ 0} (fun y ↦ h (T y)) :=
  separates_level_iff T hT (· ≤ 0) fun _ ↦ pos_mul_le hα
/-- Separation of strict sublevel sets transfers along `HasAffineScaledForm`. -/
theorem HasAffineScaledForm.separates_lt_iff {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {α : ℝ}
    {T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)} (hα : 0 < α) (hT : ∀ y, f (T y) = α * g y)
    {h : (Fin n → ℝ) → ℝ} : Separates {x | f x < 0} h ↔ Separates {y | g y < 0} (fun y ↦ h (T y)) :=
  separates_level_iff T hT (· < 0) fun _ ↦ pos_mul_lt hα

end AffineScaledForm

section MatrixInertiaDiagonal

private lemma dotProduct_mulVec_comm_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (x y : Fin n → ℝ) : x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]
private lemma radical_toQuadraticForm'_eq_ker_mulVecLin {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) : A.toQuadraticForm'.radical = LinearMap.ker A.mulVecLin := by
  change (Matrix.toBilin' A).toQuadraticMap.radical = LinearMap.ker A.mulVecLin
  rw [LinearMap.BilinForm.radical_toQuadraticMap _ (Matrix.isSymm_toBilin'_of_isSymm hA)]; ext x
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply,
    Matrix.toBilin'_apply', Matrix.mulVecLin_apply]
  exact ⟨fun h ↦ funext fun i ↦ by simpa [single_dotProduct] using
      (dotProduct_mulVec_comm_symm hA (Pi.single i 1) x).trans (h (Pi.single i 1)),
    fun h y ↦ by rw [dotProduct_mulVec_comm_symm hA, h, dotProduct_zero]⟩

/-- For a real symmetric matrix `A`, `_root_.sigPos + _root_.sigNeg` equals `A.rank`. -/
theorem sigPos_add_sigNeg_eq_rank_of_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) :
    _root_.sigPos A.toQuadraticForm' + _root_.sigNeg A.toQuadraticForm' = A.rank := by
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := A.toQuadraticForm')
  rw [radical_toQuadraticForm'_eq_ker_mulVecLin hA] at hsum
  have hr := A.mulVecLin.finrank_range_add_finrank_ker; change A.rank + _ = _ at hr; omega

/-- For a real symmetric `n × n` matrix `A`, `_root_.sigPos + _root_.sigNeg ≤ n`. -/
theorem sigPos_add_sigNeg_le_of_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    _root_.sigPos A.toQuadraticForm' + _root_.sigNeg A.toQuadraticForm' ≤ n := by
  rw [sigPos_add_sigNeg_eq_rank_of_isSymm hA]; exact A.rank_le_width

private def diagWeight {n : ℕ} (k m : ℕ) (δ : ℝ) (i : Fin n) : ℝ :=
  if (i : ℕ) < k then -1 else if k ≤ (i : ℕ) ∧ (i : ℕ) < m then δ else 0
private lemma diagWeight_dot_mulVec {n : ℕ} (k m : ℕ) (δ : ℝ) (x y : Fin n → ℝ) :
    x ⬝ᵥ (Matrix.diagonal (diagWeight k m δ)) *ᵥ y =
      -(∑ i : Fin n, if (i : ℕ) < k then x i * y i else 0) +
        δ * (∑ i : Fin n, if k ≤ (i : ℕ) ∧ (i : ℕ) < m then x i * y i else 0) := by
  simp only [dotProduct, Matrix.mulVec_diagonal, diagWeight, ← Finset.sum_neg_distrib,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    by_cases h1 : (i : ℕ) < k <;> [simp [h1, not_le_of_gt h1];
      (by_cases h2 : k ≤ (i : ℕ) ∧ (i : ℕ) < m <;> simp [h1, h2]; ring)]
private lemma card_fin_Ico (n a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n) :
    Fintype.card {i : Fin n // a ≤ (i : ℕ) ∧ (i : ℕ) < b} = b - a := by
  let e : {i : Fin n // a ≤ (i : ℕ) ∧ (i : ℕ) < b} ≃ Fin (b - a) :=
    ⟨fun i ↦ ⟨i.1.1 - a, by have := i.2.2; omega⟩, fun j ↦ ⟨⟨a + j.1, by have := j.2; omega⟩,
      ⟨Nat.le_add_right _ _, by change a + j.1 < b; have := j.2; omega⟩⟩,
      fun i ↦ by ext; have := i.2.1; dsimp; omega, fun _ ↦ by ext; simp⟩
  rw [Fintype.card_congr e, Fintype.card_fin]
private lemma ncard_fin_Ico (n a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n) :
    ({i : Fin n | a ≤ (i : ℕ) ∧ (i : ℕ) < b}).ncard = b - a := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]; exact card_fin_Ico n a b hab hbn
private lemma fcard_eq_of_ncard {n c : ℕ} {P : Fin n → Prop} [DecidablePred P]
    (h : c = {i : Fin n | P i}.ncard) : Fintype.card {i : Fin n // P i} = c := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at h; exact h.symm
private def threeWayEquiv {α : Type*} (P Q R : α → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ a, P a → ¬ Q a) (hPR : ∀ a, P a → ¬ R a)
    (hQR : ∀ a, Q a → ¬ R a) (hcov : ∀ a, P a ∨ Q a ∨ R a) :
    α ≃ {a // P a} ⊕ ({a // Q a} ⊕ {a // R a}) where
  toFun a := if hp : P a then .inl ⟨a, hp⟩ else if hq : Q a then .inr (.inl ⟨a, hq⟩)
    else .inr (.inr ⟨a, ((hcov a).resolve_left hp).resolve_left hq⟩)
  invFun | .inl a => a.1 | .inr (.inl a) => a.1 | .inr (.inr a) => a.1
  left_inv a := by by_cases hp : P a <;> [simp [hp]; by_cases hq : Q a <;> simp [hp, hq]]
  right_inv
    | .inl a => by simp [a.2]
    | .inr (.inl a) => by simp [show ¬ P a.1 from fun hp ↦ hPQ _ hp a.2, a.2]
    | .inr (.inr a) => by
      simp [show ¬ P a.1 from fun hp ↦ hPR _ hp a.2, show ¬ Q a.1 from fun hq ↦ hQR _ hq a.2]

/-- Sylvester diagonalization of symmetric `A` into `k = sigNeg` negative and `p = sigPos`
positive squares. -/
theorem exists_linearEquiv_diagonal_of_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) :
    let k := _root_.sigNeg A.toQuadraticForm'
    let m := k + _root_.sigPos A.toQuadraticForm'
    ∃ L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ),
      ∀ y : Fin n → ℝ, L y ⬝ᵥ A *ᵥ L y =
        -(∑ i : Fin n, if (i : ℕ) < k then y i ^ 2 else 0) +
          (∑ i : Fin n, if k ≤ (i : ℕ) ∧ (i : ℕ) < m then y i ^ 2 else 0) := by
  classical
  dsimp only; set k := _root_.sigNeg A.toQuadraticForm'; set p := _root_.sigPos A.toQuadraticForm'
  set m := k + p; have hkm : k ≤ m := Nat.le_add_right k p
  have hmn : m ≤ n := by have h := sigPos_add_sigNeg_le_of_isSymm hA; change p + k ≤ n at h; omega
  obtain ⟨w₀, hw₀, ⟨iso₀⟩⟩ := A.toQuadraticForm'.equivalent_one_zero_neg_one_weighted_sum_squared
  let d : Fin (Module.finrank ℝ (Fin n → ℝ)) ≃ Fin n := finCongr (Module.finrank_fin_fun ℝ)
  let w : Fin n → ℝ := w₀ ∘ d.symm; have hw (i) : w i = -1 ∨ w i = 0 ∨ w i = 1 := hw₀ (d.symm i)
  have hw_neg {i} (hi : w i < 0) : w i = -1 := by rcases hw i with h | h | h <;> linarith
  have hw_pos {i} (hi : 0 < w i) : w i = 1 := by rcases hw i with h | h | h <;> linarith
  let iso : A.toQuadraticForm'.IsometryEquiv (QuadraticMap.weightedSumSquares ℝ w) :=
    ⟨iso₀.toLinearEquiv.trans (LinearEquiv.funCongrLeft ℝ ℝ d.symm), fun x ↦ by
      change QuadraticMap.weightedSumSquares ℝ w _ = A.toQuadraticForm' x
      rw [← iso₀.map_app x]; simp only [QuadraticMap.weightedSumSquares_apply, w,
        Function.comp_apply, smul_eq_mul]; exact Fintype.sum_equiv d.symm _ _ fun _ ↦ rfl⟩
  let eW := threeWayEquiv (fun i : Fin n ↦ w i < 0) (fun i ↦ 0 < w i) (fun i ↦ w i = 0)
    (fun _ h1 h2 ↦ absurd h1 (not_lt_of_gt h2)) (fun _ h1 h2 ↦ absurd h2 h1.ne)
    (fun _ h1 h2 ↦ absurd h2 h1.ne') (fun i ↦ by rcases hw i with h | h | h <;> simp [h])
  let eFin := threeWayEquiv (fun j : Fin n ↦ 0 ≤ (j : ℕ) ∧ (j : ℕ) < k)
    (fun j ↦ k ≤ (j : ℕ) ∧ (j : ℕ) < m) (fun j ↦ m ≤ (j : ℕ) ∧ (j : ℕ) < n)
    (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega) fun j ↦
      if h1 : (j : ℕ) < k then .inl ⟨Nat.zero_le _, h1⟩ else if h2 : (j : ℕ) < m then
        .inr (.inl ⟨Nat.le_of_not_lt h1, h2⟩) else .inr (.inr ⟨Nat.le_of_not_lt h2, j.2⟩)
  have hk_card := fcard_eq_of_ncard (QuadraticForm.sigNeg_of_equiv_weightedSumSquares ⟨iso⟩)
  have hp_card := fcard_eq_of_ncard (QuadraticForm.sigPos_of_equiv_weightedSumSquares ⟨iso⟩)
  have hz_card : Fintype.card {i : Fin n // w i = 0} = n - m := by
    have h := Fintype.card_congr eW; simp [hk_card, hp_card] at h; omega
  let e1 : {j : Fin n // 0 ≤ (j : ℕ) ∧ (j : ℕ) < k} ≃ {i : Fin n // w i < 0} :=
    Fintype.equivOfCardEq (by rw [card_fin_Ico n 0 k (by omega) (by omega), hk_card]; omega)
  let e2 : {j : Fin n // k ≤ (j : ℕ) ∧ (j : ℕ) < m} ≃ {i : Fin n // 0 < w i} :=
    Fintype.equivOfCardEq (by rw [card_fin_Ico n k m hkm hmn, hp_card]; omega)
  let e3 : {j : Fin n // m ≤ (j : ℕ) ∧ (j : ℕ) < n} ≃ {i : Fin n // w i = 0} :=
    Fintype.equivOfCardEq (by rw [card_fin_Ico n m n hmn le_rfl, hz_card])
  let σ : Fin n ≃ Fin n := eFin.trans ((e1.sumCongr (e2.sumCongr e3)).trans eW.symm)
  have hσ_eq (j : Fin n) : w (σ j) = diagWeight k m 1 j := by
    by_cases h1 : (j : ℕ) < k
    · have hlt : w (σ j) < 0 := by
        simpa [σ, eFin, eW, threeWayEquiv, h1] using (e1 ⟨j, Nat.zero_le _, h1⟩).2
      simp [diagWeight, h1, hw_neg hlt]
    · by_cases h2 : (j : ℕ) < m
      · have hgt : 0 < w (σ j) := by
          simpa [σ, eFin, eW, threeWayEquiv, h1, h2, Nat.le_of_not_lt h1] using
            (e2 ⟨j, Nat.le_of_not_lt h1, h2⟩).2
        simp [diagWeight, h1, h2, Nat.le_of_not_lt h1, hw_pos hgt]
      · have hz : w (σ j) = 0 := by
          simpa [σ, eFin, eW, threeWayEquiv, h1, h2] using (e3 ⟨j, Nat.le_of_not_lt h2, j.2⟩).2
        simp [diagWeight, h1, h2, hz]
  refine ⟨(LinearEquiv.funCongrLeft ℝ ℝ σ.symm).trans iso.toLinearEquiv.symm, fun y ↦ ?_⟩
  let yσ := LinearEquiv.funCongrLeft ℝ ℝ σ.symm y
  have hQ : A.toQuadraticForm' (iso.toLinearEquiv.symm yσ) =
      QuadraticMap.weightedSumSquares ℝ w yσ := iso.symm.map_app yσ
  rw [LinearEquiv.trans_apply, ← Matrix.toQuadraticForm'_apply, hQ]
  simp only [QuadraticMap.weightedSumSquares_apply, yσ, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply, smul_eq_mul]
  rw [← Fintype.sum_equiv σ (fun j ↦ w (σ j) * (y j * y j))
    (fun i ↦ w i * (y (σ.symm i) * y (σ.symm i))) fun _ ↦ by simp]
  simpa [hσ_eq, dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm] using
    diagWeight_dot_mulVec k m 1 y y

end MatrixInertiaDiagonal

section CanonicalReduction

private lemma quad_polar_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsSymm) (L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (hL : ∀ y : Fin n → ℝ, L y ⬝ᵥ A *ᵥ L y = y ⬝ᵥ D *ᵥ y) (u v : Fin n → ℝ) :
    L u ⬝ᵥ A *ᵥ L v = u ⬝ᵥ D *ᵥ v := by
  have h1 := hL (u + v); have h2 := hL (u - v)
  simp only [map_add, map_sub, Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, add_dotProduct,
    dotProduct_sub, sub_dotProduct, dotProduct_mulVec_comm_symm hA (L v) (L u),
    dotProduct_mulVec_comm_symm hD v u] at h1 h2; linarith
private lemma sum_ite_mul_sq {n : ℕ} (p : Fin n → Prop) [DecidablePred p] (c : ℝ) (y : Fin n → ℝ) :
    (∑ i : Fin n, if p i then (c * y i) ^ 2 else 0) =
      c ^ 2 * ∑ i : Fin n, if p i then y i ^ 2 else 0 := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
private noncomputable def smulAffineEquiv (n : ℕ) {c : ℝ} (hc : c ≠ 0) :
    (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ) := LinearEquiv.toAffineEquiv
  { toFun := (c • ·), map_add' := smul_add c, map_smul' := fun r y ↦ smul_comm c r y
    invFun := (c⁻¹ • ·), left_inv := inv_smul_smul₀ hc, right_inv := smul_inv_smul₀ hc }
private lemma smulAffineEquiv_apply (n : ℕ) {c : ℝ} (hc : c ≠ 0) (y : Fin n → ℝ) :
    smulAffineEquiv n hc y = c • y := by rfl
private lemma sum_erase_ite {n : ℕ} (j₀ : Fin n) (d z : Fin n → ℝ) (v : ℝ) :
    (∑ j ∈ Finset.univ.erase j₀, d j * (if j = j₀ then v else z j)) =
      ∑ j ∈ Finset.univ.erase j₀, d j * z j :=
  Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
private noncomputable def coordElimLinearEquiv {n : ℕ} (j₀ : Fin n) (d : Fin n → ℝ)
    (hd : d j₀ ≠ 0) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun z i := if i = j₀ then (z j₀ - ∑ j ∈ Finset.univ.erase j₀, d j * z j) / d j₀ else z i
  invFun y i := if i = j₀ then d j₀ * y j₀ + ∑ j ∈ Finset.univ.erase j₀, d j * y j else y i
  map_add' x y := by
    ext i; by_cases hi : i = j₀ <;>
      [simp only [hi, ↓reduceIte, Pi.add_apply, mul_add, Finset.sum_add_distrib]; simp [hi]]; ring
  map_smul' r x := by
    ext i; by_cases hi : i = j₀ <;> [skip; simp [hi]]
    have hs : (∑ j ∈ Finset.univ.erase j₀, d j * (r * x j)) =
        r * ∑ j ∈ Finset.univ.erase j₀, d j * x j := by simp only [mul_left_comm, ← Finset.mul_sum]
    simp only [hi, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hs]; ring
  left_inv z := by
    ext i; by_cases hi : i = j₀ <;> [skip; simp [hi]]
    dsimp only; rw [sum_erase_ite]; simp only [hi, ↓reduceIte]; field_simp [hd]; ring
  right_inv y := by
    ext i; by_cases hi : i = j₀ <;> [skip; simp [hi]]
    dsimp only; rw [sum_erase_ite]; simp only [hi, ↓reduceIte]; field_simp [hd]; ring
private lemma coordElimLinearEquiv_apply {n : ℕ} (j₀ : Fin n) (d : Fin n → ℝ)
    (hd : d j₀ ≠ 0) (z : Fin n → ℝ) (i : Fin n) : coordElimLinearEquiv j₀ d hd z i =
      if i = j₀ then (z j₀ - ∑ j ∈ Finset.univ.erase j₀, d j * z j) / d j₀ else z i := by rfl
private lemma quad_diag_shift {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (a : Fin n → ℝ) (a₀ : ℝ) : let k := _root_.sigNeg A.toQuadraticForm'
    let m := k + _root_.sigPos A.toQuadraticForm'
    ∃ (T₁ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (b : Fin n → ℝ) (c₀ : ℝ),
      (a ∈ Set.range A.mulVec ↔ ∀ j : Fin n, m ≤ (j : ℕ) → b j = 0) ∧
      ∀ y : Fin n → ℝ, Matrix.inhomogQuad A a a₀ (T₁ y) =
        -(∑ i : Fin n, if (i : ℕ) < k then y i ^ 2 else 0) +
          (∑ i : Fin n, if k ≤ (i : ℕ) ∧ (i : ℕ) < m then y i ^ 2 else 0) +
          (∑ i : Fin n, (if m ≤ (i : ℕ) then 2 * b i else 0) * y i) + c₀ := by
  classical
  dsimp only; set k := _root_.sigNeg A.toQuadraticForm'; set p := _root_.sigPos A.toQuadraticForm'
  set m := k + p; obtain ⟨L, hL⟩ := exists_linearEquiv_diagonal_of_isSymm hA
  let D := Matrix.diagonal (diagWeight (n := n) k m 1)
  have hD : D.IsSymm := Matrix.isSymm_diagonal _
  have hLD (y : Fin n → ℝ) : L y ⬝ᵥ A *ᵥ L y = y ⬝ᵥ D *ᵥ y := by
    rw [diagWeight_dot_mulVec]; simpa [sq] using hL y
  let b : Fin n → ℝ := fun j ↦ a ⬝ᵥ L (Pi.single j 1)
  have hb_dot (y : Fin n → ℝ) : a ⬝ᵥ L y = b ⬝ᵥ y := by
    rw [show y = ∑ j : Fin n, y j • Pi.single j (1 : ℝ) by
        ext i; simp [Finset.sum_apply, Pi.single_apply], map_sum]
    simp only [map_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [b, mul_comm]
  let cTrans : Fin n → ℝ := fun j ↦ if (j : ℕ) < k then b j else if (j : ℕ) < m then -b j else 0
  let c₀ : ℝ := a₀ + cTrans ⬝ᵥ D *ᵥ cTrans + 2 * (b ⬝ᵥ cTrans)
  refine ⟨(AffineEquiv.vaddConst ℝ cTrans).trans L.toAffineEquiv, b, c₀, ⟨?_, ?_⟩, fun y ↦ ?_⟩
  · rintro ⟨x₀, rfl⟩ j hj
    have hdw : diagWeight k m 1 j = 0 := by dsimp [diagWeight]; split_ifs <;> first | omega | rfl
    have hpol := quad_polar_symm hA D hD L hLD (L.symm x₀) (Pi.single j 1)
    rw [L.apply_symm_apply, dotProduct_mulVec_comm_symm hA x₀, show D *ᵥ Pi.single j (1 : ℝ) = 0 by
      ext i; by_cases hij : i = j <;> simp [D, Matrix.mulVec_diagonal, hij, hdw],
      dotProduct_zero, dotProduct_comm] at hpol; exact hpol
  · intro hb0
    have hDc : D *ᵥ (-cTrans) = b := by
      ext j; simp only [D, Matrix.mulVec_diagonal, Pi.neg_apply, diagWeight, cTrans]
      by_cases h1 : (j : ℕ) < k <;> [simp [h1];
        (by_cases h2 : (j : ℕ) < m <;> simp [h1, h2, Nat.le_of_not_lt, hb0])]
    refine ⟨L (-cTrans), funext fun i ↦ ?_⟩
    have hpol := quad_polar_symm hA D hD L hLD (-cTrans) (L.symm (Pi.single i 1))
    rw [L.apply_symm_apply, dotProduct_mulVec_comm_symm hA (L (-cTrans)),
      dotProduct_mulVec_comm_symm hD (-cTrans), hDc, dotProduct_comm _ b, ← hb_dot,
      L.apply_symm_apply, single_dotProduct, dotProduct_single] at hpol; simpa using hpol
  · have hDc_add : D *ᵥ cTrans + b = fun i : Fin n ↦ if m ≤ (i : ℕ) then b i else 0 := by
      ext i; simp only [Pi.add_apply, D, Matrix.mulVec_diagonal, diagWeight, cTrans]
      by_cases h1 : (i : ℕ) < k <;> [simp [h1, show ¬ m ≤ (i : ℕ) by omega];
        (by_cases h2 : (i : ℕ) < m <;> [simp [h1, Nat.le_of_not_lt h1, h2,
          show ¬ m ≤ (i : ℕ) by omega]; simp [h1, h2, Nat.le_of_not_lt h2]])]
    simp only [Matrix.inhomogQuad_apply, AffineEquiv.trans_apply, AffineEquiv.vaddConst_apply,
      vadd_eq_add, LinearEquiv.coe_toAffineEquiv]
    rw [hLD (y + cTrans), hb_dot (y + cTrans), show (y + cTrans) ⬝ᵥ D *ᵥ (y + cTrans) +
        2 * (b ⬝ᵥ (y + cTrans)) + a₀ = y ⬝ᵥ D *ᵥ y + 2 * ((D *ᵥ cTrans + b) ⬝ᵥ y) + c₀ by
      simp only [c₀, Matrix.mulVec_add, dotProduct_add, add_dotProduct,
        dotProduct_mulVec_comm_symm hD cTrans y, dotProduct_comm (D *ᵥ cTrans) y]; ring,
      hDc_add, diagWeight_dot_mulVec]
    simp only [dotProduct, one_mul, ← sq, Finset.mul_sum]
    congr 2; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
private lemma elim_linear_tail {n k m : ℕ} (hkm : k ≤ m) {f : (Fin n → ℝ) → ℝ}
    {T₁ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)} {b : Fin n → ℝ} {c₀ : ℝ} (hfT₁ : ∀ y : Fin n → ℝ,
      f (T₁ y) = -(∑ i : Fin n, if (i : ℕ) < k then y i ^ 2 else 0) +
        (∑ i : Fin n, if k ≤ (i : ℕ) ∧ (i : ℕ) < m then y i ^ 2 else 0) +
        (∑ i : Fin n, (if m ≤ (i : ℕ) then 2 * b i else 0) * y i) + c₀)
    {j₀ : Fin n} (hj₀_ge : m ≤ (j₀ : ℕ)) (hj₀_ne : b j₀ ≠ 0) :
    ∃ S : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ), ∀ y : Fin n → ℝ, f (T₁ (S y)) =
      -(∑ i : Fin n, if (i : ℕ) < k then y i ^ 2 else 0) +
        (∑ i : Fin n, if k ≤ (i : ℕ) ∧ (i : ℕ) < m then y i ^ 2 else 0) +
        y ⟨m, lt_of_le_of_lt hj₀_ge j₀.2⟩ := by
  classical
  let mfin : Fin n := ⟨m, lt_of_le_of_lt hj₀_ge j₀.2⟩; let τ := Equiv.swap mfin j₀
  let d : Fin n → ℝ := fun i ↦ if m ≤ (i : ℕ) then 2 * b i else 0
  have hd : d j₀ ≠ 0 := by simpa [d, hj₀_ge] using mul_ne_zero two_ne_zero hj₀_ne
  let v₀ : Fin n → ℝ := fun i ↦ if i = j₀ then -c₀ else 0; let E := coordElimLinearEquiv j₀ d hd
  let S := ((LinearEquiv.funCongrLeft ℝ ℝ τ).toAffineEquiv.trans
    (AffineEquiv.vaddConst ℝ v₀)).trans E.toAffineEquiv
  have hS (y : Fin n → ℝ) (i : Fin n) (hi : (i : ℕ) < m) : S y i = y i := by
    have him : i ≠ mfin := fun h ↦ by have := congrArg Fin.val h; simp [mfin] at this; omega
    have hij₀ : i ≠ j₀ := fun h ↦ by subst h; omega
    simp [S, E, coordElimLinearEquiv_apply, v₀, τ, Equiv.swap_apply_of_ne_of_ne him hij₀,
      hij₀, LinearMap.funLeft_apply]
  refine ⟨S, fun y ↦ ?_⟩
  have hs (P : Fin n → Prop) [DecidablePred P] (hP : ∀ i, P i → (i : ℕ) < m) :
      (∑ i : Fin n, if P i then S y i ^ 2 else 0) = ∑ i : Fin n, if P i then y i ^ 2 else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by split_ifs with hi <;> [rw [hS y i (hP i hi)]; rfl]
  have hsum : (∑ i : Fin n, d i * S y i) + c₀ = y mfin := by
    let w := (LinearEquiv.funCongrLeft ℝ ℝ τ) y + v₀
    change (∑ i : Fin n, d i * E w i) + c₀ = y mfin
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    have h0 : d j₀ * E w j₀ = w j₀ - ∑ j ∈ Finset.univ.erase j₀, d j * w j := by
      rw [coordElimLinearEquiv_apply]; simp only [↓reduceIte]; field_simp [hd]
    have hr : (∑ j ∈ Finset.univ.erase j₀, d j * E w j) =
        ∑ j ∈ Finset.univ.erase j₀, d j * w j := Finset.sum_congr rfl fun j hj ↦ by
      rw [coordElimLinearEquiv_apply]; simp [(Finset.mem_erase.mp hj).1]
    rw [h0, hr]; simp [w, v₀, τ, LinearMap.funLeft_apply]
  rw [hfT₁, hs _ (fun _ h ↦ by omega), hs _ fun _ h ↦ h.2]; dsimp only [d] at hsum; linarith

/-- Every non-constant real symmetric inhomogeneous quadratic function admits an affine change of
coordinates and positive scaling (`HasAffineScaledForm`) to one of `canonicalForm1`–`5`. -/
theorem exists_canonicalForm_of_isNonConstantQuad {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {a : Fin n → ℝ} (hne : IsNonConstantQuad A a) (a₀ : ℝ) :
    let f := Matrix.inhomogQuad A a a₀
    let k := _root_.sigNeg A.toQuadraticForm'; let p := _root_.sigPos A.toQuadraticForm'
    let m := k + p; let δ : ℝ := if k < m then 1 else 0
    (0 < k ∧ a ∈ Set.range A.mulVec ∧ (HasAffineScaledForm f (canonicalForm1 n k m δ 0) ∨
      HasAffineScaledForm f (canonicalForm1 n k m δ 1) ∨
      HasAffineScaledForm f (canonicalForm2 n k m δ))) ∨
    (0 < k ∧ a ∉ Set.range A.mulVec ∧ m < n ∧ HasAffineScaledForm f (canonicalForm3 n k m δ)) ∨
    (k = 0 ∧ 0 < m ∧
      ((a ∈ Set.range A.mulVec ∧ ∃ c', HasAffineScaledForm f (canonicalForm4 n m 0 c')) ∨
       (a ∉ Set.range A.mulVec ∧ m < n ∧
         ∃ c', HasAffineScaledForm f (canonicalForm4 n m 1 c')))) ∨
    (k = 0 ∧ m = 0 ∧ A = 0 ∧ a ≠ 0 ∧ 0 < n ∧
      ∃ c', HasAffineScaledForm f (canonicalForm5 n 1 c')) := by
  classical
  dsimp only; obtain ⟨T₁, b, c₀, hrange_iff, hfT₁⟩ := quad_diag_shift hA a a₀
  set f := Matrix.inhomogQuad A a a₀; set k := _root_.sigNeg A.toQuadraticForm'
  set p := _root_.sigPos A.toQuadraticForm'; set m := k + p; set δ : ℝ := if k < m then 1 else 0
  have hδ_mul (y : Fin n → ℝ) : (∑ i : Fin n, if k ≤ (i : ℕ) ∧ (i : ℕ) < m then y i ^ 2 else 0) =
      δ * ∑ i : Fin n, if k ≤ (i : ℕ) ∧ (i : ℕ) < m then y i ^ 2 else 0 := by
    by_cases hkm : k < m
    · simp only [δ, hkm, ↓reduceIte, one_mul]
    · simp only [δ, hkm, ↓reduceIte, zero_mul]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [show ¬(k ≤ (i : ℕ) ∧ (i : ℕ) < m) by omega]
  have hlin0_eq (ha : a ∈ Set.range A.mulVec) (y : Fin n → ℝ) :
      (∑ i : Fin n, (if m ≤ (i : ℕ) then 2 * b i else 0) * y i) = 0 := Finset.sum_eq_zero fun i _ ↦
    by by_cases hm' : m ≤ (i : ℕ) <;> [simp [hm', hrange_iff.mp ha i hm']; simp [hm']]
  have hex_b (ha : a ∉ Set.range A.mulVec) : ∃ j₀ : Fin n, m ≤ (j₀ : ℕ) ∧ b j₀ ≠ 0 := by
    by_contra! hzero; exact ha (hrange_iff.mpr hzero)
  by_cases hk0 : 0 < k
  · by_cases ha : a ∈ Set.range A.mulVec
    · have hfT₁' (y : Fin n → ℝ) : f (T₁ y) = -(∑ i : Fin n, if (i : ℕ) < k then y i ^ 2 else 0) +
          δ * (∑ i : Fin n, if k ≤ (i : ℕ) ∧ (i : ℕ) < m then y i ^ 2 else 0) + c₀ := by
        rw [hfT₁ y, hlin0_eq ha y, add_zero, ← hδ_mul y]
      have hsc {c : ℝ} (hc : 0 < c) (y : Fin n → ℝ) :
          f (T₁ ((smulAffineEquiv n (Real.sqrt_pos.mpr hc).ne') y)) =
            c * (-(∑ i : Fin n, if (i : ℕ) < k then y i ^ 2 else 0) +
              δ * ∑ i : Fin n, if k ≤ (i : ℕ) ∧ (i : ℕ) < m then y i ^ 2 else 0) + c₀ := by
        simp [smulAffineEquiv_apply, hfT₁', sum_ite_mul_sq, Real.sq_sqrt hc.le]; ring
      refine .inl ⟨hk0, ha, ?_⟩; rcases lt_trichotomy c₀ 0 with hc | rfl | hc
      · have hp := neg_pos.mpr hc
        exact .inr (.inr ⟨-c₀, (smulAffineEquiv n (Real.sqrt_pos.mpr hp).ne').trans T₁, hp,
          fun y ↦ by simp [hsc hp, canonicalForm2_apply]; ring⟩)
      · exact .inl ⟨1, T₁, one_pos, fun y ↦ by rw [hfT₁' y, canonicalForm1_apply]; ring⟩
      · exact .inr (.inl ⟨c₀, (smulAffineEquiv n (Real.sqrt_pos.mpr hc).ne').trans T₁, hc,
          fun y ↦ by simp [hsc hc, canonicalForm1_apply]; ring⟩)
    · obtain ⟨j₀, hj₀_ge, hj₀_ne⟩ := hex_b ha; have hmn : m < n := lt_of_le_of_lt hj₀_ge j₀.2
      obtain ⟨S, hS⟩ := elim_linear_tail (by omega : k ≤ m) hfT₁ hj₀_ge hj₀_ne
      exact .inr (.inl ⟨hk0, ha, hmn, 1, S.trans T₁, one_pos, fun y ↦ by
        simp only [AffineEquiv.coe_trans, Function.comp_apply, hS, one_mul, canonicalForm3_apply,
          hmn, ↓reduceDIte]; rw [← hδ_mul y]⟩)
  · have hkeq : k = 0 := by omega
    by_cases hm0 : 0 < m
    · refine .inr (.inr (.inl ⟨hkeq, hm0, ?_⟩))
      by_cases ha : a ∈ Set.range A.mulVec
      · exact .inl ⟨ha, c₀, 1, T₁, one_pos, fun y ↦ by
          rw [hfT₁ y, one_mul, canonicalForm4_apply, hlin0_eq ha y]; simp [hkeq]⟩
      · obtain ⟨j₀, hj₀_ge, hj₀_ne⟩ := hex_b ha
        have hmn : m < n := lt_of_le_of_lt hj₀_ge j₀.2
        obtain ⟨S, hS⟩ := elim_linear_tail (by omega : k ≤ m) hfT₁ hj₀_ge hj₀_ne
        exact .inr ⟨ha, hmn, 0, 1, S.trans T₁, one_pos, fun y ↦ by
          simp [hS, canonicalForm4_apply, hkeq, hmn]⟩
    · have hmeq : m = 0 := by omega
      have hA0 : A = 0 := by
        have hr : A.rank = 0 := by
          rw [← sigPos_add_sigNeg_eq_rank_of_isSymm hA]; change p + k = 0; omega
        ext i j; have hj : A.mulVecLin (Pi.single j 1) = 0 :=
          (Submodule.eq_bot_iff _).mp (Submodule.finrank_eq_zero.mp hr) _ ⟨Pi.single j 1, rfl⟩
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using congrFun hj i
      have ha0 : a ≠ 0 := (isNonConstantQuad_iff A a).mp hne |>.resolve_left (not_not.mpr hA0)
      obtain ⟨j₀, hj₀_ge, hj₀_ne⟩ := hex_b fun ⟨x, hx⟩ ↦ ha0 (by simpa [hA0] using hx.symm)
      obtain ⟨S, hS⟩ := elim_linear_tail (by omega : k ≤ m) hfT₁ hj₀_ge hj₀_ne
      exact .inr (.inr (.inr ⟨hkeq, hmeq, hA0, ha0, j₀.pos, 0, 1, S.trans T₁, one_pos, fun y ↦ by
        simp [hS, canonicalForm5_apply, hkeq, hmeq, j₀.pos]⟩))

private lemma canonicalForm1_eq_inhomogQuad (n k m : ℕ) (δ θ : ℝ) :
    canonicalForm1 n k m δ θ = Matrix.inhomogQuad (Matrix.diagonal (diagWeight k m δ)) 0 θ := by
  ext x; simp [canonicalForm1_apply, Matrix.inhomogQuad_apply, diagWeight_dot_mulVec, sq]
private lemma exists_inhomogQuad_of_hasAffineScaledForm_canonicalForm1 {n k m : ℕ} {δ θ : ℝ}
    {f : (Fin n → ℝ) → ℝ} (h : HasAffineScaledForm f (canonicalForm1 n k m δ θ)) :
    ∃ (A : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (a₀ : ℝ),
      A.IsSymm ∧ f = Matrix.inhomogQuad A a a₀ := by
  obtain ⟨α, T, _, hT⟩ := h; let D := Matrix.diagonal (diagWeight (n := n) k m δ)
  have hD : D.IsSymm := Matrix.isSymm_diagonal _; let v := T.symm 0
  let M : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' T.symm.linear
  have hTsymm (x : Fin n → ℝ) : T.symm x = M *ᵥ x + v := by
    simpa [M, LinearMap.toMatrix'_mulVec] using T.symm.map_vadd 0 x
  refine ⟨α • (Mᵀ * D * M), α • (Mᵀ *ᵥ (D *ᵥ v)), α * (v ⬝ᵥ D *ᵥ v + θ), ?_, funext fun x ↦ ?_⟩
  · rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hD.eq, Matrix.mul_assoc]
  · have hfx := hT (T.symm x); rw [T.apply_symm_apply, canonicalForm1_eq_inhomogQuad, hTsymm,
      Matrix.inhomogQuad_apply] at hfx
    rw [hfx, Matrix.inhomogQuad_apply]; simp only [Matrix.smul_mulVec, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, zero_dotProduct, mul_zero, add_zero]
    rw [show x ⬝ᵥ (Mᵀ * D * M) *ᵥ x = (M *ᵥ x) ⬝ᵥ D *ᵥ (M *ᵥ x) by rw [Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose], show (Mᵀ *ᵥ (D *ᵥ v)) ⬝ᵥ x = (M *ᵥ x) ⬝ᵥ D *ᵥ v by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]]
    change α * ((M *ᵥ x + v) ⬝ᵥ D *ᵥ (M *ᵥ x + v) + θ) = _
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct,
      dotProduct_mulVec_comm_symm hD v (M *ᵥ x)]; ring
private lemma quad_critical_invariant {n k m : ℕ} {δ θ a₀ : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ} (hA : A.IsSymm)
    (h : HasAffineScaledForm (Matrix.inhomogQuad A a a₀) (canonicalForm1 n k m δ θ)) :
    ∃ (α : ℝ) (L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)),
      0 < α ∧ a ∈ Set.range A.mulVec ∧
      (∀ x : Fin n → ℝ, A *ᵥ x + a = 0 → Matrix.inhomogQuad A a a₀ x = α * θ) ∧
      (∀ y : Fin n → ℝ, L y ⬝ᵥ A *ᵥ L y =
        α * (-(∑ i : Fin n, if (i : ℕ) < k then y i ^ 2 else 0) +
          δ * (∑ i : Fin n, if k ≤ (i : ℕ) ∧ (i : ℕ) < m then y i ^ 2 else 0))) := by
  obtain ⟨α, T, hα, hT⟩ := h; let L := T.linear; let x₀ : Fin n → ℝ := T 0
  have hTy (y : Fin n → ℝ) : T y = L y + x₀ := by simpa using T.map_vadd 0 y
  have hexp (y : Fin n → ℝ) : Matrix.inhomogQuad A a a₀ (L y + x₀) =
      L y ⬝ᵥ A *ᵥ L y + 2 * ((A *ᵥ x₀ + a) ⬝ᵥ L y) + Matrix.inhomogQuad A a a₀ x₀ := by
    simp only [Matrix.inhomogQuad_apply, Matrix.mulVec_add, dotProduct_add, add_dotProduct,
      dotProduct_mulVec_comm_symm hA x₀ (L y), dotProduct_comm (A *ᵥ x₀) (L y),
      dotProduct_comm a (L y)]; ring
  have h0 : Matrix.inhomogQuad A a a₀ x₀ = α * θ := by simpa [x₀, canonicalForm1_apply] using hT 0
  have hgrad0 : A *ᵥ x₀ + a = 0 := by
    ext i; have hy := hT (L.symm (Pi.single i 1)); have hny := hT (-L.symm (Pi.single i 1))
    rw [hTy, hexp] at hy; rw [hTy, hexp, map_neg, Matrix.mulVec_neg, dotProduct_neg,
      dotProduct_neg, neg_dotProduct, neg_neg] at hny
    simp only [canonicalForm1_apply, Pi.neg_apply, neg_sq, L.apply_symm_apply] at hy hny
    simpa [dotProduct_single] using show (A *ᵥ x₀ + a) ⬝ᵥ Pi.single i 1 = 0 by linarith
  refine ⟨α, L, hα, ⟨-x₀, by simp [Matrix.mulVec_neg, eq_neg_of_add_eq_zero_right hgrad0]⟩,
    fun x hx ↦ ?_, fun y ↦ ?_⟩
  · have hAx := eq_neg_of_add_eq_zero_left hx; have hAx₀ := eq_neg_of_add_eq_zero_left hgrad0
    rw [← h0, Matrix.inhomogQuad_apply, Matrix.inhomogQuad_apply, hAx, hAx₀, dotProduct_neg,
      dotProduct_neg, dotProduct_comm x a, dotProduct_comm x₀ a, show a ⬝ᵥ x = a ⬝ᵥ x₀ by
        rw [← neg_neg (a ⬝ᵥ x), ← neg_dotProduct, ← hAx₀, dotProduct_comm,
          dotProduct_mulVec_comm_symm hA, hAx, dotProduct_neg, neg_neg, dotProduct_comm]]
  · have hy := hT y; rw [hTy y, hexp y, hgrad0, zero_dotProduct, mul_zero, add_zero, h0,
      canonicalForm1_apply] at hy; linarith

/-- Invariance of inertia indices, `a ∈ range A.mulVec`, and critical-point value under
`canonicalForm1`. -/
theorem sigNeg_eq_and_sigPos_eq_of_hasAffineScaledForm_canonicalForm1
    {n k m : ℕ} {δ θ a₀ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ}
    (hA : A.IsSymm) (hkm : k ≤ m) (hmn : m ≤ n) (hδ : δ = 0 ∨ δ = 1)
    (h : HasAffineScaledForm (Matrix.inhomogQuad A a a₀) (canonicalForm1 n k m δ θ)) :
    _root_.sigNeg A.toQuadraticForm' = k ∧
      _root_.sigPos A.toQuadraticForm' = (if δ = 1 then m - k else 0) ∧
      a ∈ Set.range A.mulVec ∧
      ∃ α : ℝ, 0 < α ∧ ∀ x : Fin n → ℝ, A *ᵥ x + a = 0 →
        Matrix.inhomogQuad A a a₀ x = α * θ := by
  obtain ⟨α, L, hα, ha_range, hcrit, hquad⟩ := quad_critical_invariant hA h
  let w : Fin n → ℝ := fun i ↦ α * diagWeight k m δ i
  have heqv : A.toQuadraticForm'.Equivalent (QuadraticMap.weightedSumSquares ℝ w) := by
    refine ⟨{ toLinearEquiv := L.symm, map_app' := fun x ↦ ?_ }⟩
    change QuadraticMap.weightedSumSquares ℝ w (L.symm x) = A.toQuadraticForm' x
    have hq := hquad (L.symm x); rw [L.apply_symm_apply] at hq; simp only [sq] at hq
    rw [← diagWeight_dot_mulVec k m δ (L.symm x) (L.symm x)] at hq
    rw [Matrix.toQuadraticForm'_apply, hq, QuadraticMap.weightedSumSquares_apply]
    simp only [w, smul_eq_mul, dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨?_, ?_, ha_range, α, hα, hcrit⟩
  · rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares heqv, ← Nat.sub_zero k,
      ← ncard_fin_Ico n 0 k (Nat.zero_le _) (le_trans hkm hmn)]
    congr 1; ext i; simp only [mem_ofPred_eq, Nat.zero_le, true_and, w, diagWeight]
    split_ifs with h1 h2 <;>
      [simp [h1, hα]; (rcases hδ with rfl | rfl <;> simp [h1, hα.not_gt]); simp [h1]]
  · rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares heqv]; rcases hδ with rfl | rfl
    · simp [show {i : Fin n | 0 < w i} = ∅ by
        ext i; simp [w, diagWeight]; by_cases h1 : (i : ℕ) < k <;> simp [h1, hα.le]]
    · rw [← ncard_fin_Ico n k m hkm hmn]; simp only [↓reduceIte]; congr 1; ext i
      simp only [mem_ofPred_eq, w, diagWeight]; by_cases h1 : (i : ℕ) < k
      · simp [h1, show ¬ (k ≤ (i : ℕ) ∧ (i : ℕ) < m) by omega, hα.le]
      · by_cases h2 : k ≤ (i : ℕ) ∧ (i : ℕ) < m <;> simp [h1, h2, hα]

/-- No function satisfies `HasAffineScaledForm ... (canonicalForm1 ... 1)` for both `f` and `-f`. -/
theorem not_both_hasAffineScaledForm_canonicalForm1_one {n k₁ m₁ k₂ m₂ : ℕ}
    {δ₁ δ₂ : ℝ} {f : (Fin n → ℝ) → ℝ} :
    ¬ (HasAffineScaledForm f (canonicalForm1 n k₁ m₁ δ₁ 1) ∧
       HasAffineScaledForm (-f) (canonicalForm1 n k₂ m₂ δ₂ 1)) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨A, a, a₀, hA, rfl⟩ := exists_inhomogQuad_of_hasAffineScaledForm_canonicalForm1 h₁
  rw [show -Matrix.inhomogQuad A a a₀ = Matrix.inhomogQuad (-A) (-a) (-a₀) from
    funext fun x ↦ (Matrix.inhomogQuad_neg A a a₀ x).symm] at h₂
  obtain ⟨_, _, _, ⟨x₀, hx₀⟩, hcrit₁, _⟩ := quad_critical_invariant hA h₁
  obtain ⟨_, _, _, _, hcrit₂, _⟩ := quad_critical_invariant hA.neg h₂
  have hv₁ := hcrit₁ (-x₀) (by rw [Matrix.mulVec_neg, hx₀, neg_add_cancel])
  have hv₂ := hcrit₂ (-x₀)
    (by rw [Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg, hx₀, add_neg_cancel])
  rw [Matrix.inhomogQuad_neg] at hv₂; linarith

/-- Negation bridge from `canonicalForm2 n k (k + 1) 1` (`k + 1 ≤ n`) to `canonicalForm1`. -/
theorem HasAffineScaledForm.neg_canonicalForm1_of_canonicalForm2 {n k : ℕ}
    {f : (Fin n → ℝ) → ℝ} (hk : k + 1 ≤ n)
    (h : HasAffineScaledForm f (canonicalForm2 n k (k + 1) 1)) :
    HasAffineScaledForm (-f) (canonicalForm1 n 1 (k + 1) (if k = 0 then 0 else 1) 1) := by
  let i0 : Fin n := ⟨0, by omega⟩; let ik : Fin n := ⟨k, hk⟩; let σ := Equiv.swap i0 ik
  refine h.neg.trans ⟨1, (LinearEquiv.funCongrLeft ℝ ℝ σ.symm).toAffineEquiv, one_pos, fun y ↦ ?_⟩
  simp only [Pi.neg_apply, one_mul, canonicalForm2_apply, canonicalForm1_apply,
    LinearEquiv.coe_toAffineEquiv, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  rw [← Fintype.sum_equiv σ (fun j ↦ if (σ j : ℕ) < k then y j ^ 2 else 0)
      (fun i ↦ if (i : ℕ) < k then y (σ.symm i) ^ 2 else 0) fun _ ↦ by simp,
    ← Fintype.sum_equiv σ (fun j ↦ if k ≤ (σ j : ℕ) ∧ (σ j : ℕ) < k + 1 then y j ^ 2 else 0)
      (fun i ↦ if k ≤ (i : ℕ) ∧ (i : ℕ) < k + 1 then y (σ.symm i) ^ 2 else 0) fun _ ↦ by simp]
  by_cases hk0 : k = 0; · subst hk0; simp [σ, i0, ik]; ring
  · simp only [hk0, ↓reduceIte, one_mul]
    have hsum : (∑ j : Fin n, (-(if k ≤ (σ j : ℕ) ∧ (σ j : ℕ) < k + 1 then y j ^ 2 else 0) +
          if (σ j : ℕ) < k then y j ^ 2 else 0)) = ∑ j : Fin n, (-(if (j : ℕ) < 1 then
          y j ^ 2 else 0) + if 1 ≤ (j : ℕ) ∧ (j : ℕ) < k + 1 then y j ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj0 : j = i0; · subst hj0; simp [σ, i0, ik]
      · by_cases hjk : j = ik
        · subst hjk; simp [σ, i0, ik, show 1 ≤ k ∧ k < k + 1 by omega, show 0 < k by omega]
        · rw [Equiv.swap_apply_of_ne_of_ne hj0 hjk]
          have hne : (j : ℕ) ≠ 0 ∧ (j : ℕ) ≠ k :=
            ⟨fun h ↦ hj0 (Fin.ext h), fun h ↦ hjk (Fin.ext h)⟩
          simp only [Nat.lt_succ_iff]; simp [show ¬ (k ≤ (j : ℕ) ∧ (j : ℕ) ≤ k) by omega,
            show (j : ℕ) < k ↔ 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ k by omega, hne.1]
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum; linarith
private lemma canonicalForm4_smul {n m : ℕ} {c : ℝ} (hc : 0 < c) (c' : ℝ) (y : Fin n → ℝ) :
    canonicalForm4 n m 0 c' (smulAffineEquiv n (Real.sqrt_pos.mpr hc).ne' y) =
      c * (∑ i : Fin n, if (i : ℕ) < m then y i ^ 2 else 0) + c' := by
  simp only [smulAffineEquiv_apply, canonicalForm4_apply, zero_mul, add_zero, Pi.smul_apply,
    smul_eq_mul, sum_ite_mul_sq, Real.sq_sqrt hc.le]
/-- Negation bridge from `canonicalForm4 n 1 0 c'` (`c' < 0`) to `canonicalForm1 n 1 1 0 1`. -/
theorem HasAffineScaledForm.neg_canonicalForm1_of_canonicalForm4_neg {n : ℕ} {c' : ℝ}
    {f : (Fin n → ℝ) → ℝ} (hc : c' < 0) (h : HasAffineScaledForm f (canonicalForm4 n 1 0 c')) :
    HasAffineScaledForm (-f) (canonicalForm1 n 1 1 0 1) :=
  h.neg.trans ⟨-c', smulAffineEquiv n (Real.sqrt_pos.mpr (neg_pos.mpr hc)).ne', neg_pos.mpr hc,
    fun y ↦ by rw [Pi.neg_apply, canonicalForm4_smul (neg_pos.mpr hc)]; simp; ring⟩
/-- Normalization bridge from `canonicalForm4 n m 0 c'` (`0 < c'`) to `canonicalForm1 n 0 m 1 1`. -/
theorem HasAffineScaledForm.canonicalForm1_of_canonicalForm4_pos {n m : ℕ} {c' : ℝ}
    {f : (Fin n → ℝ) → ℝ} (hc : 0 < c') (h : HasAffineScaledForm f (canonicalForm4 n m 0 c')) :
    HasAffineScaledForm f (canonicalForm1 n 0 m 1 1) :=
  h.trans ⟨c', smulAffineEquiv n (Real.sqrt_pos.mpr hc).ne', hc,
    fun y ↦ by rw [canonicalForm4_smul hc]; simp [canonicalForm1_apply]; ring⟩
/-- Normalization bridge from `canonicalForm4 n m 0 0` to `canonicalForm1 n 0 m 1 0`. -/
theorem HasAffineScaledForm.canonicalForm1_of_canonicalForm4_zero {n m : ℕ}
    {f : (Fin n → ℝ) → ℝ} (h : HasAffineScaledForm f (canonicalForm4 n m 0 0)) :
    HasAffineScaledForm f (canonicalForm1 n 0 m 1 0) :=
  h.trans ⟨1, AffineEquiv.refl ℝ (Fin n → ℝ), one_pos,
    fun y ↦ by simp [canonicalForm4_apply, canonicalForm1_apply]⟩
/-- Normalization bridge from `canonicalForm4 n m 0 c'` (`c' < 0`) to `canonicalForm2 n 0 m 1`. -/
theorem HasAffineScaledForm.canonicalForm2_of_canonicalForm4_neg {n m : ℕ} {c' : ℝ}
    {f : (Fin n → ℝ) → ℝ} (hc : c' < 0) (h : HasAffineScaledForm f (canonicalForm4 n m 0 c')) :
    HasAffineScaledForm f (canonicalForm2 n 0 m 1) :=
  h.trans ⟨-c', smulAffineEquiv n (Real.sqrt_pos.mpr (neg_pos.mpr hc)).ne', neg_pos.mpr hc,
    fun y ↦ by rw [canonicalForm4_smul (neg_pos.mpr hc)]; simp [canonicalForm2_apply]; ring⟩

end CanonicalReduction

end Papers.arxiv_2012_10308
