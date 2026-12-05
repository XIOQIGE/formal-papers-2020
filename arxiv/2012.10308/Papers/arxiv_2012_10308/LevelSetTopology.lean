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

public import Papers.arxiv_2012_10308.CanonicalForms
public import Papers.arxiv_2012_10308.CanonicalLevelSets

/-!
# Connectedness and Disconnectedness of Quadratic Level and Sublevel Sets

Synthesizes the affine/scaling reduction (`CanonicalForms`) with the canonical-form topology
(`CanonicalLevelSets`) to establish Lemmas  and
 and Remark  of `Sep-level_20210105.tex`
(`arXiv:2012.10308`) for general non-constant symmetric inhomogeneous quadratic functions
`Matrix.inhomogQuad A a a₀` on `Fin n → ℝ`.

## Main declarations

- `Papers.arxiv_2012_10308.natCard_connectedComponents_lt_le_two`,
  `Papers.arxiv_2012_10308.not_isPreconnected_lt_iff_canonicalForm1`,
  `Papers.arxiv_2012_10308.natCard_connectedComponents_lt_eq_two_iff`,
  `Papers.arxiv_2012_10308.exists_two_components_lt_of_not_isPreconnected`:
  Lemma (i) for `{f < 0}`.
- `Papers.arxiv_2012_10308.natCard_connectedComponents_le_le_two`,
  `Papers.arxiv_2012_10308.not_isPreconnected_le_iff_canonicalForm1`,
  `Papers.arxiv_2012_10308.natCard_connectedComponents_le_eq_two_iff`,
  `Papers.arxiv_2012_10308.exists_two_components_le_of_not_isPreconnected`:
  Lemma (ii) for `{f ≤ 0}`.
- `Papers.arxiv_2012_10308.isPreconnected_neg_le_of_not_isPreconnected_le`,
  `Papers.arxiv_2012_10308.isPreconnected_le_of_not_isPreconnected_ge`,
  `Papers.arxiv_2012_10308.not_both_not_isPreconnected_le_ge`:
  Remark .
- `Papers.arxiv_2012_10308.natCard_connectedComponents_eq_le_two`,
  `Papers.arxiv_2012_10308.not_isPreconnected_eq_iff_le_or_ge`,
  `Papers.arxiv_2012_10308.not_isPreconnected_eq_iff_canonicalForm1`,
  `Papers.arxiv_2012_10308.natCard_connectedComponents_eq_eq_two_iff`,
  `Papers.arxiv_2012_10308.exists_two_components_eq_of_not_isPreconnected`:
  Lemma .
- `Papers.arxiv_2012_10308.Separates.isNonConstantQuad_of_zeroSet`,
  `Papers.arxiv_2012_10308.Separates.natCard_connectedComponents_eq_two_of_zeroSet`,
  `Papers.arxiv_2012_10308.Separates.sign_on_connectedComponents_of_zeroSet`:
  Section 1 component-count and constant-sign consequences for `{g = 0}` separating `{f = 0}`.

## Source correspondence

- `Sep-level_20210105.tex` (`arXiv:2012.10308`):
  - Section 1 properties (lines 124–138): `Separates.natCard_connectedComponents_eq_two_of_zeroSet`,
    `Separates.sign_on_connectedComponents_of_zeroSet`.
  - Lemma (i) &  (lines 319–328):
    `natCard_connectedComponents_lt_le_two`, `not_isPreconnected_lt_iff_canonicalForm1`,
    `natCard_connectedComponents_lt_eq_two_iff`, `exists_two_components_lt_of_not_isPreconnected`.
  - Lemma (ii) (lines 329–331):
    `natCard_connectedComponents_le_le_two`, `not_isPreconnected_le_iff_canonicalForm1`,
    `natCard_connectedComponents_le_eq_two_iff`, `exists_two_components_le_of_not_isPreconnected`.
  - Remark  (lines 333–335):
    `isPreconnected_neg_le_of_not_isPreconnected_le`,
    `isPreconnected_le_of_not_isPreconnected_ge`, `not_both_not_isPreconnected_le_ge`.
  - Lemma  (lines 342–415):
    `natCard_connectedComponents_eq_le_two`, `not_isPreconnected_eq_iff_le_or_ge`,
    `not_isPreconnected_eq_iff_canonicalForm1`, `natCard_connectedComponents_eq_eq_two_iff`,
    `exists_two_components_eq_of_not_isPreconnected`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Matrix

namespace Papers.arxiv_2012_10308

section TransferHelpers

private lemma natCard_connectedComponents_le_one_of_isPreconnected {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsPreconnected S) : Nat.card (ConnectedComponents S) ≤ 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · have : IsEmpty (ConnectedComponents (∅ : Set X)) :=
      ⟨fun c ↦ by obtain ⟨x, _⟩ := ConnectedComponents.surjective_coe c; exact x.2⟩
    simp
  · have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
    have : Nonempty S := hne.to_subtype
    have : Unique (ConnectedComponents S) :=
      uniqueOfSubsingleton (ConnectedComponents.mk (Classical.arbitrary S))
    simp

private lemma isNonConstantQuad_pos_dim {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ}
    (hne : IsNonConstantQuad A a) : 0 < n := by
  by_contra! hn0
  have hn : n = 0 := by omega
  subst hn
  rcases (isNonConstantQuad_iff A a).mp hne with hA | ha
  · exact hA (Subsingleton.elim _ _)
  · exact ha (Subsingleton.elim _ _)

private lemma neg_inhomogQuad_fun {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (a₀ : ℝ) :
    -Matrix.inhomogQuad A a a₀ = Matrix.inhomogQuad (-A) (-a) (-a₀) :=
  funext fun x ↦ (Matrix.inhomogQuad_neg A a a₀ x).symm

private lemma isNonConstantQuad_neg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ}
    (hne : IsNonConstantQuad A a) : IsNonConstantQuad (-A) (-a) := by
  rw [isNonConstantQuad_iff]
  rcases (isNonConstantQuad_iff A a).mp hne with hA | ha
  · exact Or.inl (neg_ne_zero.mpr hA)
  · exact Or.inr (neg_ne_zero.mpr ha)

private lemma setOf_ge_eq_setOf_neg_le {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    {x : Fin n → ℝ | 0 ≤ f x} = {x : Fin n → ℝ | (-f) x ≤ 0} := by
  ext x
  simp only [mem_ofPred_eq, Pi.neg_apply, neg_nonpos]

private lemma setOf_neg_eq_eq_setOf_eq {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    {x : Fin n → ℝ | (-f) x = 0} = {x : Fin n → ℝ | f x = 0} := by
  ext x
  simp only [mem_ofPred_eq, Pi.neg_apply, neg_eq_zero]

private lemma image_level_pred_affine {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {α : ℝ}
    (T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (hT : ∀ y, f (T y) = α * g y)
    (P : ℝ → Prop) (hP : ∀ r, P (α * r) ↔ P r) (Q : (Fin n → ℝ) → Prop) :
    (T.toContinuousAffineEquiv).toHomeomorph '' {y : Fin n → ℝ | P (g y) ∧ Q y} =
      {x : Fin n → ℝ | P (f x) ∧ Q (T.symm x)} := by
  ext x
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨y, ⟨hgy, hQy⟩, rfl⟩
    change P (f (T y)) ∧ Q (T.symm (T y))
    rw [hT y, hP, T.symm_apply_apply]
    exact ⟨hgy, hQy⟩
  · rintro ⟨hfx, hQx⟩
    refine ⟨T.symm x, ⟨?_, hQx⟩, T.apply_symm_apply x⟩
    have heq := hT (T.symm x)
    rw [T.apply_symm_apply] at heq
    rwa [← hP, ← heq]

private lemma mem_preimage_homeomorph_of_mem_image {n : ℕ}
    {T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)} {B C : Set (Fin n → ℝ)}
    (heq : (T.toContinuousAffineEquiv).toHomeomorph '' B = C) {x : Fin n → ℝ} (hx : x ∈ C) :
    T.symm x ∈ B := by
  rw [← heq] at hx
  obtain ⟨y, hy, hyx⟩ := hx
  have hty : T y = x := hyx
  simpa [← hty] using hy

private lemma transfer_connectedComponentIn {n : ℕ} {T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)}
    {Sg Sf B C : Set (Fin n → ℝ)} (heS : (T.toContinuousAffineEquiv).toHomeomorph '' Sg = Sf)
    (heB : (T.toContinuousAffineEquiv).toHomeomorph '' B = C) {x : Fin n → ℝ}
    (hxS : T.symm x ∈ Sg) (hcc : connectedComponentIn Sg (T.symm x) = B) :
    connectedComponentIn Sf x = C := by
  let e := (T.toContinuousAffineEquiv).toHomeomorph
  have him := e.image_connectedComponentIn (s := Sg) (x := T.symm x) hxS
  have hex : e (T.symm x) = x := T.apply_symm_apply x
  rw [heS, hex, hcc, heB] at him
  exact him.symm

private lemma transfer_two_components_gen {n : ℕ} {α : ℝ} {f g : (Fin n → ℝ) → ℝ}
    (T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (hn : 0 < n)
    (P : ℝ → Prop) (hP : ∀ r, P (α * r) ↔ P r) (hT : ∀ y, f (T y) = α * g y)
    (hB₁ : IsConnected {y : Fin n → ℝ | P (g y) ∧ y ⟨0, hn⟩ < 0})
    (hB₂ : IsConnected {y : Fin n → ℝ | P (g y) ∧ 0 < y ⟨0, hn⟩})
    (hunionB : {y : Fin n → ℝ | P (g y) ∧ y ⟨0, hn⟩ < 0} ∪
      {y : Fin n → ℝ | P (g y) ∧ 0 < y ⟨0, hn⟩} = {y : Fin n → ℝ | P (g y)})
    (hcard : Nat.card (ConnectedComponents {x : Fin n → ℝ | P (f x)}) = 2)
    (hcc₁ : ∀ y ∈ {y : Fin n → ℝ | P (g y) ∧ y ⟨0, hn⟩ < 0},
      connectedComponentIn {y : Fin n → ℝ | P (g y)} y =
        {y : Fin n → ℝ | P (g y) ∧ y ⟨0, hn⟩ < 0})
    (hcc₂ : ∀ y ∈ {y : Fin n → ℝ | P (g y) ∧ 0 < y ⟨0, hn⟩},
      connectedComponentIn {y : Fin n → ℝ | P (g y)} y =
        {y : Fin n → ℝ | P (g y) ∧ 0 < y ⟨0, hn⟩}) :
    let S := {x : Fin n → ℝ | P (f x)}
    let C₁ := {x : Fin n → ℝ | P (f x) ∧ T.symm x ⟨0, hn⟩ < 0}
    let C₂ := {x : Fin n → ℝ | P (f x) ∧ 0 < T.symm x ⟨0, hn⟩}
    IsConnected C₁ ∧ IsConnected C₂ ∧ Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = S ∧
      Nat.card (ConnectedComponents S) = 2 ∧
      (∀ x ∈ C₁, connectedComponentIn S x = C₁) ∧
      (∀ x ∈ C₂, connectedComponentIn S x = C₂) := by
  dsimp only
  let e := (T.toContinuousAffineEquiv).toHomeomorph
  have heB₁ : e '' {y : Fin n → ℝ | P (g y) ∧ y ⟨0, hn⟩ < 0} =
      {x : Fin n → ℝ | P (f x) ∧ T.symm x ⟨0, hn⟩ < 0} :=
    image_level_pred_affine T hT P hP (· ⟨0, hn⟩ < 0)
  have heB₂ : e '' {y : Fin n → ℝ | P (g y) ∧ 0 < y ⟨0, hn⟩} =
      {x : Fin n → ℝ | P (f x) ∧ 0 < T.symm x ⟨0, hn⟩} :=
    image_level_pred_affine T hT P hP (0 < · ⟨0, hn⟩)
  have heS : e '' {y : Fin n → ℝ | P (g y)} = {x : Fin n → ℝ | P (f x)} := by
    ext x
    simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      change P (f (T y))
      rw [hT y, hP]
      exact hy
    · intro hx
      refine ⟨T.symm x, ?_, T.apply_symm_apply x⟩
      have heq := hT (T.symm x)
      rw [T.apply_symm_apply] at heq
      change P (g (T.symm x))
      rwa [← hP, ← heq]
  have hC₁ : IsConnected {x : Fin n → ℝ | P (f x) ∧ T.symm x ⟨0, hn⟩ < 0} :=
    heB₁ ▸ hB₁.image e e.continuous.continuousOn
  have hC₂ : IsConnected {x : Fin n → ℝ | P (f x) ∧ 0 < T.symm x ⟨0, hn⟩} :=
    heB₂ ▸ hB₂.image e e.continuous.continuousOn
  have hdisj : Disjoint {x : Fin n → ℝ | P (f x) ∧ T.symm x ⟨0, hn⟩ < 0}
      {x : Fin n → ℝ | P (f x) ∧ 0 < T.symm x ⟨0, hn⟩} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2 h2.2
  have hunion : {x : Fin n → ℝ | P (f x) ∧ T.symm x ⟨0, hn⟩ < 0} ∪
      {x : Fin n → ℝ | P (f x) ∧ 0 < T.symm x ⟨0, hn⟩} = {x : Fin n → ℝ | P (f x)} := by
    rw [← heB₁, ← heB₂, ← image_union, hunionB, heS]
  refine ⟨hC₁, hC₂, hdisj, hunion, hcard, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx' := mem_preimage_homeomorph_of_mem_image heB₁ hx
    exact transfer_connectedComponentIn heS heB₁ hx'.1 (hcc₁ _ hx')
  · have hx' := mem_preimage_homeomorph_of_mem_image heB₂ hx
    exact transfer_connectedComponentIn heS heB₂ hx'.1 (hcc₂ _ hx')

private lemma transfer_two_components_lt {n m : ℕ} {δ θ α : ℝ} {f : (Fin n → ℝ) → ℝ}
    (T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (hn : 0 < n) (hα : 0 < α)
    (hδ : δ = 0 ∨ δ = 1) (hθ : θ = 0 ∨ θ = 1)
    (hT : ∀ y, f (T y) = α * canonicalForm1 n 1 m δ θ y) :
    let S := {x : Fin n → ℝ | f x < 0}
    let C₁ := {x : Fin n → ℝ | f x < 0 ∧ T.symm x ⟨0, hn⟩ < 0}
    let C₂ := {x : Fin n → ℝ | f x < 0 ∧ 0 < T.symm x ⟨0, hn⟩}
    IsConnected C₁ ∧ IsConnected C₂ ∧ Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = S ∧
      Nat.card (ConnectedComponents S) = 2 ∧
      (∀ x ∈ C₁, connectedComponentIn S x = C₁) ∧
      (∀ x ∈ C₂, connectedComponentIn S x = C₂) :=
  transfer_two_components_gen T hn (· < 0)
    (fun _ ↦ ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hα h⟩) hT
    (isConnected_canonicalForm1_lt_neg n m δ θ hn hδ hθ)
    (isConnected_canonicalForm1_lt_pos n m δ θ hn hδ hθ)
    (union_canonicalForm1_lt_neg_pos n m δ θ hn hδ hθ)
    (by
      rw [HasAffineScaledForm.natCard_connectedComponents_lt
        ((hasAffineScaledForm_iff f (canonicalForm1 n 1 m δ θ)).mpr ⟨α, T, hα, hT⟩)]
      exact natCard_connectedComponents_canonicalForm1_lt n m δ θ hn hδ hθ)
    (fun _ hx ↦ connectedComponentIn_canonicalForm1_lt_of_neg n m δ θ hn hδ hθ hx)
    (fun _ hx ↦ connectedComponentIn_canonicalForm1_lt_of_pos n m δ θ hn hδ hθ hx)

private lemma transfer_two_components_le {n m : ℕ} {δ α : ℝ} {f : (Fin n → ℝ) → ℝ}
    (T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (hn : 0 < n) (hα : 0 < α) (hδ : δ = 0 ∨ δ = 1)
    (hT : ∀ y, f (T y) = α * canonicalForm1 n 1 m δ 1 y) :
    let S := {x : Fin n → ℝ | f x ≤ 0}
    let C₁ := {x : Fin n → ℝ | f x ≤ 0 ∧ T.symm x ⟨0, hn⟩ < 0}
    let C₂ := {x : Fin n → ℝ | f x ≤ 0 ∧ 0 < T.symm x ⟨0, hn⟩}
    IsConnected C₁ ∧ IsConnected C₂ ∧ Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = S ∧
      Nat.card (ConnectedComponents S) = 2 ∧
      (∀ x ∈ C₁, connectedComponentIn S x = C₁) ∧
      (∀ x ∈ C₂, connectedComponentIn S x = C₂) :=
  transfer_two_components_gen T hn (· ≤ 0)
    (fun _ ↦ ⟨fun h ↦ by nlinarith, fun h ↦ mul_nonpos_of_nonneg_of_nonpos hα.le h⟩) hT
    (isConnected_canonicalForm1_le_neg n m δ hn hδ)
    (isConnected_canonicalForm1_le_pos n m δ hn hδ)
    (union_canonicalForm1_le_neg_pos n m δ hn hδ)
    (by
      rw [HasAffineScaledForm.natCard_connectedComponents_le
        ((hasAffineScaledForm_iff f (canonicalForm1 n 1 m δ 1)).mpr ⟨α, T, hα, hT⟩)]
      exact natCard_connectedComponents_canonicalForm1_le n m δ hn hδ)
    (fun _ hx ↦ connectedComponentIn_canonicalForm1_le_of_neg n m δ hn hδ hx)
    (fun _ hx ↦ connectedComponentIn_canonicalForm1_le_of_pos n m δ hn hδ hx)

private lemma transfer_two_components_eq {n m : ℕ} {δ α : ℝ} {f : (Fin n → ℝ) → ℝ}
    (T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (hn : 0 < n) (hα : 0 < α) (hδ : δ = 0 ∨ δ = 1)
    (hT : ∀ y, f (T y) = α * canonicalForm1 n 1 m δ 1 y) :
    let S := {x : Fin n → ℝ | f x = 0}
    let C₁ := {x : Fin n → ℝ | f x = 0 ∧ T.symm x ⟨0, hn⟩ < 0}
    let C₂ := {x : Fin n → ℝ | f x = 0 ∧ 0 < T.symm x ⟨0, hn⟩}
    IsConnected C₁ ∧ IsConnected C₂ ∧ Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = S ∧
      Nat.card (ConnectedComponents S) = 2 ∧
      (∀ x ∈ C₁, connectedComponentIn S x = C₁) ∧
      (∀ x ∈ C₂, connectedComponentIn S x = C₂) :=
  transfer_two_components_gen T hn (· = 0)
    (fun _ ↦ mul_eq_zero_iff_left hα.ne') hT
    (isConnected_canonicalForm1_eq_neg n m δ hn hδ)
    (isConnected_canonicalForm1_eq_pos n m δ hn hδ)
    (union_canonicalForm1_eq_neg_pos n m δ hn hδ)
    (by
      rw [HasAffineScaledForm.natCard_connectedComponents_eq
        ((hasAffineScaledForm_iff f (canonicalForm1 n 1 m δ 1)).mpr ⟨α, T, hα, hT⟩)]
      exact natCard_connectedComponents_canonicalForm1_eq n m δ hn hδ)
    (fun _ hx ↦ connectedComponentIn_canonicalForm1_eq_of_neg n m δ hn hδ hx)
    (fun _ hx ↦ connectedComponentIn_canonicalForm1_eq_of_pos n m δ hn hδ hx)

private lemma exists_canonicalForm_bounds {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {a : Fin n → ℝ} (hne : IsNonConstantQuad A a) (a₀ : ℝ) :
    0 < n ∧ ∃ (k m : ℕ) (δ : ℝ), k ≤ m ∧ m ≤ n ∧ (δ = 0 ∨ δ = 1) ∧ (δ = 0 → m = k) ∧
      ((0 < k ∧
        (HasAffineScaledForm (Matrix.inhomogQuad A a a₀) (canonicalForm1 n k m δ 0) ∨
         HasAffineScaledForm (Matrix.inhomogQuad A a a₀) (canonicalForm1 n k m δ 1) ∨
         HasAffineScaledForm (Matrix.inhomogQuad A a a₀) (canonicalForm2 n k m δ))) ∨
       (m < n ∧ HasAffineScaledForm (Matrix.inhomogQuad A a a₀) (canonicalForm3 n k m δ)) ∨
       (0 < m ∧ ∃ c', HasAffineScaledForm (Matrix.inhomogQuad A a a₀) (canonicalForm4 n m 0 c')) ∨
       (m < n ∧ ∃ c', HasAffineScaledForm (Matrix.inhomogQuad A a a₀) (canonicalForm4 n m 1 c')) ∨
       (∃ c', HasAffineScaledForm (Matrix.inhomogQuad A a a₀) (canonicalForm5 n 1 c'))) := by
  have hn : 0 < n := isNonConstantQuad_pos_dim hne
  set k := _root_.sigNeg A.toQuadraticForm'
  set p := _root_.sigPos A.toQuadraticForm'
  set m := k + p
  set δ : ℝ := if k < m then 1 else 0
  have hkm : k ≤ m := Nat.le_add_right k p
  have hmn : m ≤ n := by
    have h := sigPos_add_sigNeg_le_of_isSymm hA
    change p + k ≤ n at h
    omega
  have hδ : δ = 0 ∨ δ = 1 := by by_cases hlt : k < m <;> simp [δ, hlt]
  have hδ0 : δ = 0 → m = k := fun h ↦ by
    by_cases hlt : k < m
    · simp [δ, hlt] at h
    · omega
  refine ⟨hn, k, m, δ, hkm, hmn, hδ, hδ0, ?_⟩
  rcases exists_canonicalForm_of_isNonConstantQuad hA hne a₀ with
      ⟨hk0, _, hf⟩ | ⟨_, _, hmn', hf3⟩ |
        ⟨_, hm0, ⟨_, c', hf40⟩ | ⟨_, hmn', c', hf41⟩⟩ | ⟨_, _, _, _, _, c', hf5⟩
  · exact Or.inl ⟨hk0, hf⟩
  · exact Or.inr (Or.inl ⟨hmn', hf3⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hm0, c', hf40⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hmn', c', hf41⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c', hf5⟩)))

end TransferHelpers

/-! ### Disconnectedness of `{f < 0}` and `{f ≤ 0}` -/

section SublevelTopology

/-- Canonical characterization of disconnected strict sublevel sets: for a non-constant real
symmetric quadratic function `f = Matrix.inhomogQuad A a a₀`, `{f < 0}` is disconnected if and only
if `f` reduces to `canonicalForm1 n 1 m δ θ` with `1 ≤ m ≤ n`, `δ, θ ∈ {0, 1}`, and
`δ = 0 → m = 1`. -/
theorem not_isPreconnected_lt_iff_canonicalForm1 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {a : Fin n → ℝ} (hne : IsNonConstantQuad A a) (a₀ : ℝ) :
    ¬ IsPreconnected {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x < 0} ↔
      ∃ m : ℕ, ∃ δ θ : ℝ, 0 < n ∧ 1 ≤ m ∧ m ≤ n ∧ (δ = 0 ∨ δ = 1) ∧ (δ = 0 → m = 1) ∧
        (θ = 0 ∨ θ = 1) ∧ HasAffineScaledForm (Matrix.inhomogQuad A a a₀)
          (canonicalForm1 n 1 m δ θ) := by
  constructor
  · intro hdis
    obtain ⟨hn, k, m, δ, hkm, hmn, hδ, hδ0, hcase⟩ := exists_canonicalForm_bounds hA hne a₀
    rcases hcase with
        ⟨hk0, hf10 | hf11 | hf2⟩ | ⟨hmn', hf3⟩ | ⟨_, c', hf40⟩ | ⟨hmn', c', hf41⟩ | ⟨c', hf5⟩
    · by_cases hk1 : k = 1
      · refine ⟨m, δ, 0, hn, by omega, hmn, hδ, fun h ↦ hk1 ▸ hδ0 h, Or.inl rfl, ?_⟩
        rwa [← hk1]
      · exact (hdis ((HasAffineScaledForm.isPreconnected_lt_iff hf10).mpr
          (isPreconnected_canonicalForm1_lt_of_ne_one n k m δ 0 hkm hmn hδ (Or.inl rfl) hk1))).elim
    · by_cases hk1 : k = 1
      · refine ⟨m, δ, 1, hn, by omega, hmn, hδ, fun h ↦ hk1 ▸ hδ0 h, Or.inr rfl, ?_⟩
        rwa [← hk1]
      · exact (hdis ((HasAffineScaledForm.isPreconnected_lt_iff hf11).mpr
          (isPreconnected_canonicalForm1_lt_of_ne_one n k m δ 1 hkm hmn hδ (Or.inr rfl) hk1))).elim
    · exact (hdis ((HasAffineScaledForm.isPreconnected_lt_iff hf2).mpr
        (isPreconnected_canonicalForm2_lt n k m δ))).elim
    · exact (hdis ((HasAffineScaledForm.isPreconnected_lt_iff hf3).mpr
        (isPreconnected_canonicalForm3_lt n k m δ hkm hmn'))).elim
    · exact (hdis ((HasAffineScaledForm.isPreconnected_lt_iff hf40).mpr
        (isPreconnected_canonicalForm4_lt n m 0 c'))).elim
    · exact (hdis ((HasAffineScaledForm.isPreconnected_lt_iff hf41).mpr
        (isPreconnected_canonicalForm4_lt n m 1 c'))).elim
    · exact (hdis ((HasAffineScaledForm.isPreconnected_lt_iff hf5).mpr
        (isPreconnected_canonicalForm5_lt n 1 c'))).elim
  · rintro ⟨m, δ, θ, hn', _, _, hδ, _, hθ, hf⟩
    rw [HasAffineScaledForm.isPreconnected_lt_iff hf]
    exact not_isPreconnected_canonicalForm1_lt n m δ θ hn' hδ hθ

/-- Two-component decomposition of a disconnected strict sublevel set: whenever `{f < 0}` is
disconnected, there is an affine coordinate chart `T` such that `{f < 0}` splits into two
connected components `C⁻` and `C⁺` determined by the sign of `(T.symm x) 0`, and
`Nat.card (ConnectedComponents {x | f x < 0}) = 2`. -/
theorem exists_two_components_lt_of_not_isPreconnected {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {a : Fin n → ℝ} (hne : IsNonConstantQuad A a) (a₀ : ℝ)
    (hdis : ¬ IsPreconnected {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x < 0}) :
    ∃ (m : ℕ) (δ θ α : ℝ) (T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (hn : 0 < n),
      1 ≤ m ∧ m ≤ n ∧ (δ = 0 ∨ δ = 1) ∧ (δ = 0 → m = 1) ∧ (θ = 0 ∨ θ = 1) ∧ 0 < α ∧
      (∀ y, Matrix.inhomogQuad A a a₀ (T y) = α * canonicalForm1 n 1 m δ θ y) ∧
      let S := {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x < 0}
      let C₁ := {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x < 0 ∧ T.symm x ⟨0, hn⟩ < 0}
      let C₂ := {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x < 0 ∧ 0 < T.symm x ⟨0, hn⟩}
      IsConnected C₁ ∧ IsConnected C₂ ∧ Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = S ∧
        Nat.card (ConnectedComponents S) = 2 ∧
        (∀ x ∈ C₁, connectedComponentIn S x = C₁) ∧
        (∀ x ∈ C₂, connectedComponentIn S x = C₂) := by
  obtain ⟨m, δ, θ, hn, hm1, hmn, hδ, hδ0, hθ, hf⟩ :=
    (not_isPreconnected_lt_iff_canonicalForm1 hA hne a₀).mp hdis
  rw [hasAffineScaledForm_iff] at hf
  obtain ⟨α, T, hα, hT⟩ := hf
  exact ⟨m, δ, θ, α, T, hn, hm1, hmn, hδ, hδ0, hθ, hα, hT,
    transfer_two_components_lt T hn hα hδ hθ hT⟩

/-- Component-count upper bound for strict sublevel sets: `{f < 0}` has at most two connected
components for any non-constant symmetric quadratic function `f`. -/
theorem natCard_connectedComponents_lt_le_two {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {a : Fin n → ℝ} (hne : IsNonConstantQuad A a) (a₀ : ℝ) :
    Nat.card (ConnectedComponents {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x < 0}) ≤ 2 := by
  by_cases hconn : IsPreconnected {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x < 0}
  · exact (natCard_connectedComponents_le_one_of_isPreconnected hconn).trans (by norm_num)
  · obtain ⟨m, δ, θ, α, T, hn, _, _, _, _, _, _, _, _, _, _, _, hcard, _⟩ :=
      exists_two_components_lt_of_not_isPreconnected hA hne a₀ hconn
    exact hcard.le

/-- Exact two-component equivalence for strict sublevel sets: `{f < 0}` has exactly two
connected components if and only if `{f < 0}` is disconnected. -/
theorem natCard_connectedComponents_lt_eq_two_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {a : Fin n → ℝ} (hne : IsNonConstantQuad A a) (a₀ : ℝ) :
    Nat.card (ConnectedComponents {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x < 0}) = 2 ↔
      ¬ IsPreconnected {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x < 0} := by
  constructor
  · intro hcard hconn
    have hle := natCard_connectedComponents_le_one_of_isPreconnected hconn
    omega
  · intro hdis
    obtain ⟨m, δ, θ, α, T, hn, _, _, _, _, _, _, _, _, _, _, _, hcard, _⟩ :=
      exists_two_components_lt_of_not_isPreconnected hA hne a₀ hdis
    exact hcard

/-- Canonical characterization of disconnected non-positive sublevel sets: for a non-constant
real symmetric quadratic function `f = Matrix.inhomogQuad A a a₀`, `{f ≤ 0}` is disconnected if
and only if `f` reduces to `canonicalForm1 n 1 m δ 1` with `1 ≤ m ≤ n`, `δ ∈ {0, 1}`, and
`δ = 0 → m = 1`. -/
theorem not_isPreconnected_le_iff_canonicalForm1 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {a : Fin n → ℝ} (hne : IsNonConstantQuad A a) (a₀ : ℝ) :
    ¬ IsPreconnected {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x ≤ 0} ↔
      ∃ m : ℕ, ∃ δ : ℝ, 0 < n ∧ 1 ≤ m ∧ m ≤ n ∧ (δ = 0 ∨ δ = 1) ∧ (δ = 0 → m = 1) ∧
        HasAffineScaledForm (Matrix.inhomogQuad A a a₀) (canonicalForm1 n 1 m δ 1) := by
  constructor
  · intro hdis
    obtain ⟨hn, k, m, δ, hkm, hmn, hδ, hδ0, hcase⟩ := exists_canonicalForm_bounds hA hne a₀
    rcases hcase with
        ⟨hk0, hf10 | hf11 | hf2⟩ | ⟨_, hf3⟩ | ⟨_, c', hf40⟩ | ⟨_, c', hf41⟩ | ⟨c', hf5⟩
    · exact (hdis ((HasAffineScaledForm.isPreconnected_le_iff hf10).mpr
        (isPreconnected_canonicalForm1_le_of_not n k m δ 0 hkm hmn hδ (Or.inl rfl)
          (fun h ↦ by norm_num at h)))).elim
    · by_cases hk1 : k = 1
      · refine ⟨m, δ, hn, by omega, hmn, hδ, fun h ↦ hk1 ▸ hδ0 h, ?_⟩
        rwa [← hk1]
      · exact (hdis ((HasAffineScaledForm.isPreconnected_le_iff hf11).mpr
          (isPreconnected_canonicalForm1_le_of_not n k m δ 1 hkm hmn hδ (Or.inr rfl)
            (fun h ↦ hk1 h.1)))).elim
    · exact (hdis ((HasAffineScaledForm.isPreconnected_le_iff hf2).mpr
        (isPreconnected_canonicalForm2_le n k m δ))).elim
    · exact (hdis ((HasAffineScaledForm.isPreconnected_le_iff hf3).mpr
        (isPreconnected_canonicalForm3_le n k m δ hkm))).elim
    · exact (hdis ((HasAffineScaledForm.isPreconnected_le_iff hf40).mpr
        (isPreconnected_canonicalForm4_le n m 0 c'))).elim
    · exact (hdis ((HasAffineScaledForm.isPreconnected_le_iff hf41).mpr
        (isPreconnected_canonicalForm4_le n m 1 c'))).elim
    · exact (hdis ((HasAffineScaledForm.isPreconnected_le_iff hf5).mpr
        (isPreconnected_canonicalForm5_le n 1 c'))).elim
  · rintro ⟨m, δ, hn', _, _, hδ, _, hf⟩
    rw [HasAffineScaledForm.isPreconnected_le_iff hf]
    exact not_isPreconnected_canonicalForm1_le n m δ hn' hδ

/-- Two-component decomposition of a disconnected non-positive sublevel set: whenever `{f ≤ 0}`
is disconnected, there is an affine coordinate chart `T` splitting `{f ≤ 0}` into two connected
components with `Nat.card (ConnectedComponents {x | f x ≤ 0}) = 2`. -/
theorem exists_two_components_le_of_not_isPreconnected {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {a : Fin n → ℝ} (hne : IsNonConstantQuad A a) (a₀ : ℝ)
    (hdis : ¬ IsPreconnected {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x ≤ 0}) :
    ∃ (m : ℕ) (δ α : ℝ) (T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (hn : 0 < n),
      1 ≤ m ∧ m ≤ n ∧ (δ = 0 ∨ δ = 1) ∧ (δ = 0 → m = 1) ∧ 0 < α ∧
      (∀ y, Matrix.inhomogQuad A a a₀ (T y) = α * canonicalForm1 n 1 m δ 1 y) ∧
      let S := {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x ≤ 0}
      let C₁ := {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x ≤ 0 ∧ T.symm x ⟨0, hn⟩ < 0}
      let C₂ := {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x ≤ 0 ∧ 0 < T.symm x ⟨0, hn⟩}
      IsConnected C₁ ∧ IsConnected C₂ ∧ Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = S ∧
        Nat.card (ConnectedComponents S) = 2 ∧
        (∀ x ∈ C₁, connectedComponentIn S x = C₁) ∧
        (∀ x ∈ C₂, connectedComponentIn S x = C₂) := by
  obtain ⟨m, δ, hn, hm1, hmn, hδ, hδ0, hf⟩ :=
    (not_isPreconnected_le_iff_canonicalForm1 hA hne a₀).mp hdis
  rw [hasAffineScaledForm_iff] at hf
  obtain ⟨α, T, hα, hT⟩ := hf
  exact ⟨m, δ, α, T, hn, hm1, hmn, hδ, hδ0, hα, hT,
    transfer_two_components_le T hn hα hδ hT⟩

/-- Component-count upper bound for non-positive sublevel sets: `{f ≤ 0}` has at most two
connected components for any non-constant symmetric quadratic function `f`. -/
theorem natCard_connectedComponents_le_le_two {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {a : Fin n → ℝ} (hne : IsNonConstantQuad A a) (a₀ : ℝ) :
    Nat.card (ConnectedComponents {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x ≤ 0}) ≤ 2 := by
  by_cases hconn : IsPreconnected {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x ≤ 0}
  · exact (natCard_connectedComponents_le_one_of_isPreconnected hconn).trans (by norm_num)
  · obtain ⟨m, δ, α, T, hn, _, _, _, _, _, _, _, _, _, _, hcard, _⟩ :=
      exists_two_components_le_of_not_isPreconnected hA hne a₀ hconn
    exact hcard.le

/-- Exact two-component equivalence for non-positive sublevel sets: `{f ≤ 0}` has exactly two
connected components if and only if `{f ≤ 0}` is disconnected. -/
theorem natCard_connectedComponents_le_eq_two_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {a : Fin n → ℝ} (hne : IsNonConstantQuad A a) (a₀ : ℝ) :
    Nat.card (ConnectedComponents {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x ≤ 0}) = 2 ↔
      ¬ IsPreconnected {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x ≤ 0} := by
  constructor
  · intro hcard hconn
    have hle := natCard_connectedComponents_le_one_of_isPreconnected hconn
    omega
  · intro hdis
    obtain ⟨m, δ, α, T, hn, _, _, _, _, _, _, _, _, _, _, hcard, _⟩ :=
      exists_two_components_le_of_not_isPreconnected hA hne a₀ hdis
    exact hcard

end SublevelTopology

/-! ### Disconnectedness of `{f = 0}` -/

section ZeroLevelTopology

/-- Sublevel/superlevel connectedness duality: when `{f ≤ 0}` is disconnected, `{-f ≤ 0} = {f ≥ 0}`
must be connected. -/
theorem isPreconnected_neg_le_of_not_isPreconnected_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {a : Fin n → ℝ} (hne : IsNonConstantQuad A a) (a₀ : ℝ)
    (hdis : ¬ IsPreconnected {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x ≤ 0}) :
    IsPreconnected {x : Fin n → ℝ | 0 ≤ Matrix.inhomogQuad A a a₀ x} := by
  by_contra hdis_neg
  obtain ⟨_, _, _, _, _, _, _, hf⟩ :=
    (not_isPreconnected_le_iff_canonicalForm1 hA hne a₀).mp hdis
  rw [setOf_ge_eq_setOf_neg_le, neg_inhomogQuad_fun] at hdis_neg
  obtain ⟨_, _, _, _, _, _, _, hnf⟩ :=
    (not_isPreconnected_le_iff_canonicalForm1 hA.neg (isNonConstantQuad_neg hne) (-a₀)).mp hdis_neg
  rw [← neg_inhomogQuad_fun] at hnf
  exact not_both_hasAffineScaledForm_canonicalForm1_one ⟨hf, hnf⟩

/-- Symmetric sublevel/superlevel connectedness duality: when `{0 ≤ f}` is disconnected,
`{f ≤ 0}` must be connected. -/
theorem isPreconnected_le_of_not_isPreconnected_ge {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {a : Fin n → ℝ} (hne : IsNonConstantQuad A a) (a₀ : ℝ)
    (hdis : ¬ IsPreconnected {x : Fin n → ℝ | 0 ≤ Matrix.inhomogQuad A a a₀ x}) :
    IsPreconnected {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x ≤ 0} := by
  rw [setOf_ge_eq_setOf_neg_le, neg_inhomogQuad_fun] at hdis
  have h := isPreconnected_neg_le_of_not_isPreconnected_le hA.neg (isNonConstantQuad_neg hne) (-a₀)
    hdis
  have heq : {x : Fin n → ℝ | 0 ≤ Matrix.inhomogQuad (-A) (-a) (-a₀) x} =
      {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x ≤ 0} := by
    ext x
    simp only [mem_ofPred_eq, ← neg_inhomogQuad_fun, Pi.neg_apply, neg_nonneg]
  rwa [heq] at h

/-- Sublevel/superlevel incompatibility: `{f ≤ 0}` and `{0 ≤ f}` cannot both be disconnected. -/
theorem not_both_not_isPreconnected_le_ge {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {a : Fin n → ℝ} (hne : IsNonConstantQuad A a) (a₀ : ℝ) :
    ¬ (¬ IsPreconnected {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x ≤ 0} ∧
      ¬ IsPreconnected {x : Fin n → ℝ | 0 ≤ Matrix.inhomogQuad A a a₀ x}) :=
  fun ⟨h1, h2⟩ ↦ h2 (isPreconnected_neg_le_of_not_isPreconnected_le hA hne a₀ h1)

/-- Canonical characterization of disconnected zero-level sets: for a non-constant real
symmetric quadratic function `f = Matrix.inhomogQuad A a a₀`, `{f = 0}` is disconnected if and
only if either `f` or `-f` reduces to `canonicalForm1 n 1 m δ 1` with `1 ≤ m ≤ n`,
`δ ∈ {0, 1}`, and `δ = 0 → m = 1`. -/
theorem not_isPreconnected_eq_iff_canonicalForm1 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {a : Fin n → ℝ} (hne : IsNonConstantQuad A a) (a₀ : ℝ) :
    ¬ IsPreconnected {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x = 0} ↔
      ∃ m : ℕ, ∃ δ : ℝ, 0 < n ∧ 1 ≤ m ∧ m ≤ n ∧ (δ = 0 ∨ δ = 1) ∧ (δ = 0 → m = 1) ∧
        (HasAffineScaledForm (Matrix.inhomogQuad A a a₀) (canonicalForm1 n 1 m δ 1) ∨
          HasAffineScaledForm (-Matrix.inhomogQuad A a a₀) (canonicalForm1 n 1 m δ 1)) := by
  constructor
  · intro hdis
    obtain ⟨hn, k, m, δ, hkm, hmn, hδ, hδ0, hcase⟩ := exists_canonicalForm_bounds hA hne a₀
    rcases hcase with
        ⟨hk0, hf10 | hf11 | hf2⟩ | ⟨_, hf3⟩ | ⟨hm0, c', hf40⟩ | ⟨hmn', c', hf41⟩ | ⟨c', hf5⟩
    · exact (hdis ((HasAffineScaledForm.isPreconnected_eq_iff hf10).mpr
        (isPreconnected_canonicalForm1_eq_of_not n k m δ 0 hkm hmn hδ (Or.inl rfl)
          (fun h ↦ by norm_num at h)))).elim
    · by_cases hk1 : k = 1
      · refine ⟨m, δ, hn, by omega, hmn, hδ, fun h ↦ hk1 ▸ hδ0 h, Or.inl ?_⟩
        rwa [← hk1]
      · exact (hdis ((HasAffineScaledForm.isPreconnected_eq_iff hf11).mpr
          (isPreconnected_canonicalForm1_eq_of_not n k m δ 1 hkm hmn hδ (Or.inr rfl)
            (fun h ↦ hk1 h.1)))).elim
    · by_cases hneg : δ = 1 ∧ m = k + 1
      · have hk1n : k + 1 ≤ n := hneg.2 ▸ hmn
        let δ' : ℝ := if k = 0 then 0 else 1
        refine ⟨k + 1, δ', hn, by omega, hk1n,
          by by_cases hk0' : k = 0 <;> simp [δ', hk0'],
          fun h ↦ by by_cases hk0' : k = 0 <;> simp [δ', hk0'] at h ⊢, Or.inr ?_⟩
        have hf2' : HasAffineScaledForm (Matrix.inhomogQuad A a a₀)
            (canonicalForm2 n k (k + 1) 1) := by
          have h1 := hneg.1; have h2 := hneg.2
          subst h2
          simpa [h1] using hf2
        exact hf2'.neg_canonicalForm1_of_canonicalForm2 hk1n
      · have hne' : δ = 0 ∨ m ≠ k + 1 := not_and_or.mp hneg |>.imp
          (fun h ↦ hδ.resolve_right h) id
        exact (hdis ((HasAffineScaledForm.isPreconnected_eq_iff hf2).mpr
          (isPreconnected_canonicalForm2_eq_of_ne n k m δ hkm hmn hδ hne'))).elim
    · exact (hdis ((HasAffineScaledForm.isPreconnected_eq_iff hf3).mpr
        (isPreconnected_canonicalForm3_eq n k m δ hkm))).elim
    · by_cases hneg : c' < 0 ∧ m = 1
      · have h1n : 1 ≤ n := hneg.2 ▸ hmn
        refine ⟨1, 0, hn, le_rfl, h1n, Or.inl rfl, fun _ ↦ rfl, Or.inr ?_⟩
        have hf40' : HasAffineScaledForm (Matrix.inhomogQuad A a a₀)
            (canonicalForm4 n 1 0 c') := by
          have hm1 : m = 1 := hneg.2
          rwa [← hm1]
        exact hf40'.neg_canonicalForm1_of_canonicalForm4_neg hneg.1
      · rcases not_and_or.mp hneg with hc' | hm1
        · exact (hdis ((HasAffineScaledForm.isPreconnected_eq_iff hf40).mpr
            (isPreconnected_canonicalForm4_eq_of_ne n m 0 c' hmn (Or.inl rfl)
              (fun h ↦ by norm_num at h) (Or.inr (Or.inl (not_lt.mp hc')))))).elim
        · exact (hdis ((HasAffineScaledForm.isPreconnected_eq_iff hf40).mpr
            (isPreconnected_canonicalForm4_eq_of_ne n m 0 c' hmn (Or.inl rfl)
              (fun h ↦ by norm_num at h) (Or.inr (by omega))))).elim
    · exact (hdis ((HasAffineScaledForm.isPreconnected_eq_iff hf41).mpr
        (isPreconnected_canonicalForm4_eq_of_ne n m 1 c' hmn (Or.inr rfl)
          (fun _ ↦ hmn') (Or.inl rfl)))).elim
    · exact (hdis ((HasAffineScaledForm.isPreconnected_eq_iff hf5).mpr
        (isPreconnected_canonicalForm5_eq n 1 c'))).elim
  · rintro ⟨m, δ, hn', _, _, hδ, _, hf | hnf⟩
    · rw [HasAffineScaledForm.isPreconnected_eq_iff hf]
      exact not_isPreconnected_canonicalForm1_eq n m δ hn' hδ
    · rw [← setOf_neg_eq_eq_setOf_eq (Matrix.inhomogQuad A a a₀),
        HasAffineScaledForm.isPreconnected_eq_iff hnf]
      exact not_isPreconnected_canonicalForm1_eq n m δ hn' hδ

/-- Equivalence between zero-level disconnectedness and sublevel/superlevel disconnectedness:
for a non-constant real symmetric quadratic function `f`, `{f = 0}` is disconnected if and only if
either `{f ≤ 0}` or `{0 ≤ f}` (`{-f ≤ 0}`) is disconnected. -/
theorem not_isPreconnected_eq_iff_le_or_ge {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {a : Fin n → ℝ} (hne : IsNonConstantQuad A a) (a₀ : ℝ) :
    ¬ IsPreconnected {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x = 0} ↔
      ¬ IsPreconnected {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x ≤ 0} ∨
        ¬ IsPreconnected {x : Fin n → ℝ | 0 ≤ Matrix.inhomogQuad A a a₀ x} := by
  rw [not_isPreconnected_eq_iff_canonicalForm1 hA hne a₀,
    not_isPreconnected_le_iff_canonicalForm1 hA hne a₀,
    setOf_ge_eq_setOf_neg_le, neg_inhomogQuad_fun,
    not_isPreconnected_le_iff_canonicalForm1 hA.neg (isNonConstantQuad_neg hne) (-a₀),
    ← neg_inhomogQuad_fun]
  constructor
  · rintro ⟨m, δ, hn, hm1, hmn, hδ, hδ0, hf | hnf⟩
    · exact Or.inl ⟨m, δ, hn, hm1, hmn, hδ, hδ0, hf⟩
    · exact Or.inr ⟨m, δ, hn, hm1, hmn, hδ, hδ0, hnf⟩
  · rintro (⟨m, δ, hn, hm1, hmn, hδ, hδ0, hf⟩ | ⟨m, δ, hn, hm1, hmn, hδ, hδ0, hnf⟩)
    · exact ⟨m, δ, hn, hm1, hmn, hδ, hδ0, Or.inl hf⟩
    · exact ⟨m, δ, hn, hm1, hmn, hδ, hδ0, Or.inr hnf⟩

/-- Two-component decomposition of a disconnected zero-level set: whenever `{f = 0}` is
disconnected, there exist sign `s ∈ {1, -1}`, `α > 0`, and an affine coordinate chart `T` putting
`s * f` into `canonicalForm1 n 1 m δ 1`, such that `{f = 0}` splits into two connected components
`C₁, C₂` with `Nat.card (ConnectedComponents {x | f x = 0}) = 2`. -/
theorem exists_two_components_eq_of_not_isPreconnected {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {a : Fin n → ℝ} (hne : IsNonConstantQuad A a) (a₀ : ℝ)
    (hdis : ¬ IsPreconnected {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x = 0}) :
    ∃ (m : ℕ) (δ α s : ℝ) (T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (hn : 0 < n),
      1 ≤ m ∧ m ≤ n ∧ (δ = 0 ∨ δ = 1) ∧ (δ = 0 → m = 1) ∧ 0 < α ∧ (s = 1 ∨ s = -1) ∧
      (∀ y, s * Matrix.inhomogQuad A a a₀ (T y) = α * canonicalForm1 n 1 m δ 1 y) ∧
      let S := {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x = 0}
      let C₁ := {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x = 0 ∧ T.symm x ⟨0, hn⟩ < 0}
      let C₂ := {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x = 0 ∧ 0 < T.symm x ⟨0, hn⟩}
      IsConnected C₁ ∧ IsConnected C₂ ∧ Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = S ∧
        Nat.card (ConnectedComponents S) = 2 ∧
        (∀ x ∈ C₁, connectedComponentIn S x = C₁) ∧
        (∀ x ∈ C₂, connectedComponentIn S x = C₂) := by
  obtain ⟨m, δ, hn, hm1, hmn, hδ, hδ0, hform⟩ :=
    (not_isPreconnected_eq_iff_canonicalForm1 hA hne a₀).mp hdis
  rcases hform with hf | hnf
  · rw [hasAffineScaledForm_iff] at hf
    obtain ⟨α, T, hα, hT⟩ := hf
    refine ⟨m, δ, α, 1, T, hn, hm1, hmn, hδ, hδ0, hα, Or.inl rfl,
      fun y ↦ by rw [one_mul]; exact hT y, ?_⟩
    exact transfer_two_components_eq T hn hα hδ hT
  · rw [hasAffineScaledForm_iff] at hnf
    obtain ⟨α, T, hα, hT⟩ := hnf
    have htr := transfer_two_components_eq T hn hα hδ hT
    have heqS : {x : Fin n → ℝ | (-Matrix.inhomogQuad A a a₀) x = 0} =
        {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x = 0} := setOf_neg_eq_eq_setOf_eq _
    have heqC₁ : {x : Fin n → ℝ | (-Matrix.inhomogQuad A a a₀) x = 0 ∧ T.symm x ⟨0, hn⟩ < 0} =
        {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x = 0 ∧ T.symm x ⟨0, hn⟩ < 0} := by
      ext x; simp only [mem_ofPred_eq, Pi.neg_apply, neg_eq_zero]
    have heqC₂ : {x : Fin n → ℝ | (-Matrix.inhomogQuad A a a₀) x = 0 ∧ 0 < T.symm x ⟨0, hn⟩} =
        {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x = 0 ∧ 0 < T.symm x ⟨0, hn⟩} := by
      ext x; simp only [mem_ofPred_eq, Pi.neg_apply, neg_eq_zero]
    rw [heqS, heqC₁, heqC₂] at htr
    exact ⟨m, δ, α, -1, T, hn, hm1, hmn, hδ, hδ0, hα, Or.inr rfl,
      fun y ↦ by rw [neg_one_mul]; exact hT y, htr⟩

/-- Component-count upper bound for zero-level sets: `{f = 0}` has at most two connected
components for any non-constant symmetric quadratic function `f`. -/
theorem natCard_connectedComponents_eq_le_two {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {a : Fin n → ℝ} (hne : IsNonConstantQuad A a) (a₀ : ℝ) :
    Nat.card (ConnectedComponents {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x = 0}) ≤ 2 := by
  by_cases hconn : IsPreconnected {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x = 0}
  · exact (natCard_connectedComponents_le_one_of_isPreconnected hconn).trans (by norm_num)
  · obtain ⟨m, δ, α, s, T, hn, _, _, _, _, _, _, _, _, _, _, _, hcard, _⟩ :=
      exists_two_components_eq_of_not_isPreconnected hA hne a₀ hconn
    exact hcard.le

/-- Exact two-component equivalence for zero-level sets: `{f = 0}` has exactly two connected
components if and only if `{f = 0}` is disconnected. -/
theorem natCard_connectedComponents_eq_eq_two_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {a : Fin n → ℝ} (hne : IsNonConstantQuad A a) (a₀ : ℝ) :
    Nat.card (ConnectedComponents {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x = 0}) = 2 ↔
      ¬ IsPreconnected {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x = 0} := by
  constructor
  · intro hcard hconn
    have hle := natCard_connectedComponents_le_one_of_isPreconnected hconn
    omega
  · intro hdis
    obtain ⟨m, δ, α, s, T, hn, _, _, _, _, _, _, _, _, _, _, _, hcard, _⟩ :=
      exists_two_components_eq_of_not_isPreconnected hA hne a₀ hdis
    exact hcard

end ZeroLevelTopology

/-! ### Section 1 Consequences for Separation of Quadratic Zero-Level Sets -/

section SeparationConsequences

/-- If `{g = 0}` (for continuous `g`) separates the zero-level set of a quadratic function
`Matrix.inhomogQuad A a a₀`, then `(A, a)` is automatically non-constant. -/
theorem Separates.isNonConstantQuad_of_zeroSet {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {a : Fin n → ℝ} {a₀ : ℝ} {g : (Fin n → ℝ) → ℝ} (hg : Continuous g)
    (hsep : Separates {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x = 0} g) :
    IsNonConstantQuad A a := by
  by_contra hcon
  simp only [isNonConstantQuad_iff, not_or, not_ne_iff] at hcon
  have hpre : IsPreconnected {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x = 0} := by
    have hset : {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x = 0} =
        {x : Fin n → ℝ | a₀ = 0} := by
      ext x
      simp [Matrix.inhomogQuad_apply, hcon.1, hcon.2]
    rw [hset]
    by_cases ha₀ : a₀ = 0
    · simp only [ha₀, ofPred_true]
      exact isPreconnected_univ
    · simp only [ha₀, ofPred_false]
      exact isPreconnected_empty
  exact hsep.not_isPreconnected hg.continuousOn hpre

/-- Two-component count for quadratic zero-level separation: if `{g = 0}` (with continuous
`g`) separates `{f = 0}` for a symmetric quadratic `f`, then `{f = 0}` has exactly two connected
components. -/
theorem Separates.natCard_connectedComponents_eq_two_of_zeroSet {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {a : Fin n → ℝ} {a₀ : ℝ}
    {g : (Fin n → ℝ) → ℝ} (hg : Continuous g)
    (hsep : Separates {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x = 0} g) :
    Nat.card (ConnectedComponents {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x = 0}) = 2 :=
  (natCard_connectedComponents_eq_eq_two_iff hA
    (hsep.isNonConstantQuad_of_zeroSet hg) a₀).mpr (hsep.not_isPreconnected hg.continuousOn)

/-- Opposite constant signs on zero-level components: if `{g = 0}` (with continuous `g`)
separates `{f = 0}` for a symmetric quadratic `f`, then `{f = 0}` splits into two connected
components `C₁, C₂` on which `g` has constant strict opposite signs. -/
theorem Separates.sign_on_connectedComponents_of_zeroSet {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {a : Fin n → ℝ} {a₀ : ℝ}
    {g : (Fin n → ℝ) → ℝ} (hg : Continuous g)
    (hsep : Separates {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x = 0} g) :
    ∃ (C₁ C₂ : Set (Fin n → ℝ)), IsConnected C₁ ∧ IsConnected C₂ ∧ Disjoint C₁ C₂ ∧
      C₁ ∪ C₂ = {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x = 0} ∧
      (((∀ x ∈ C₁, g x < 0) ∧ (∀ y ∈ C₂, 0 < g y)) ∨
        ((∀ x ∈ C₁, 0 < g x) ∧ (∀ y ∈ C₂, g y < 0))) := by
  have hne := hsep.isNonConstantQuad_of_zeroSet hg
  have hdis := hsep.not_isPreconnected hg.continuousOn
  obtain ⟨m, δ, α, s, T, hn, _, _, _, _, _, _, _, hC₁, hC₂, hdisj, hunion, _⟩ :=
    exists_two_components_eq_of_not_isPreconnected hA hne a₀ hdis
  exact ⟨_, _, hC₁, hC₂, hdisj, hunion,
    hsep.sign_components hg.continuousOn hC₁ hC₂ hunion.symm⟩

end SeparationConsequences

end Papers.arxiv_2012_10308
