module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Frédéric Champagnat and Cédric Herzet, "Translation-invariant interpolation of parametric
dictionaries", arXiv:2011.14452 (v1), https://arxiv.org/abs/2011.14452. Original paper copyright
(c) 2020 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Parametric Dictionaries and Raised-Cosine Kernels

Foundational definitions and basic structural properties for translation-invariant interpolation of
parametric dictionaries in real inner product spaces:

1. **Parametric dictionaries**: unit-norm maps (`Papers.arxiv_2011_14452.IsUnitNormOn`),
   translation-invariant inner products (`Papers.arxiv_2011_14452.IsTranslationInvariantOn`), and
   continuous unit-norm translation-invariant dictionaries
   (`Papers.arxiv_2011_14452.IsParametricDictionary`).
2. **Low-rank approximations and interpolation**: finite linear combinations
   (`Papers.arxiv_2011_14452.lowRankAtom`) and exact node interpolation
   (`Papers.arxiv_2011_14452.InterpolatesOn`).
3. **Raised-cosine kernels and Gram matrices**: raised-cosine kernels
   (`Papers.arxiv_2011_14452.raisedCosineKernel`), raised-cosine inner-product structure
   (`Papers.arxiv_2011_14452.HasRaisedCosineInnerOn`), rank-parity zero-frequency weights
   (`Papers.arxiv_2011_14452.IsConsistentDCWeight`), Gram matrices
   (`Papers.arxiv_2011_14452.gramMatrix`), and positive semidefiniteness of inner-product and
   raised-cosine kernels.

## Main declarations

* `Papers.arxiv_2011_14452.IsUnitNormOn`, `Papers.arxiv_2011_14452.isUnitNormOn_def`,
  `Papers.arxiv_2011_14452.isUnitNormOn_iff`
* `Papers.arxiv_2011_14452.IsTranslationInvariantOn`,
  `Papers.arxiv_2011_14452.isTranslationInvariantOn_def`,
  `Papers.arxiv_2011_14452.isTranslationInvariantOn_iff`
* `Papers.arxiv_2011_14452.IsParametricDictionary`,
  `Papers.arxiv_2011_14452.isParametricDictionary_def`,
  `Papers.arxiv_2011_14452.isParametricDictionary_iff`,
  `Papers.arxiv_2011_14452.IsParametricDictionary.continuousOn`,
  `Papers.arxiv_2011_14452.IsParametricDictionary.isUnitNormOn`,
  `Papers.arxiv_2011_14452.IsParametricDictionary.isTranslationInvariantOn`
* `Papers.arxiv_2011_14452.lowRankAtom`, `Papers.arxiv_2011_14452.lowRankAtom_def`,
  `Papers.arxiv_2011_14452.lowRankAtom_apply`
* `Papers.arxiv_2011_14452.InterpolatesOn`, `Papers.arxiv_2011_14452.interpolatesOn_def`,
  `Papers.arxiv_2011_14452.interpolatesOn_iff`
* `Papers.arxiv_2011_14452.raisedCosineKernel`, `Papers.arxiv_2011_14452.raisedCosineKernel_def`,
  `Papers.arxiv_2011_14452.raisedCosineKernel_apply`,
  `Papers.arxiv_2011_14452.raisedCosineKernel_symm`,
  `Papers.arxiv_2011_14452.raisedCosineKernel_sub_shift`,
  `Papers.arxiv_2011_14452.raisedCosineKernel_self`,
  `Papers.arxiv_2011_14452.continuous_raisedCosineKernel_left`,
  `Papers.arxiv_2011_14452.continuous_raisedCosineKernel_right`
* `Papers.arxiv_2011_14452.HasRaisedCosineInnerOn`,
  `Papers.arxiv_2011_14452.hasRaisedCosineInnerOn_def`,
  `Papers.arxiv_2011_14452.hasRaisedCosineInnerOn_iff`
* `Papers.arxiv_2011_14452.IsConsistentDCWeight`,
  `Papers.arxiv_2011_14452.isConsistentDCWeight_def`,
  `Papers.arxiv_2011_14452.isConsistentDCWeight_even`,
  `Papers.arxiv_2011_14452.isConsistentDCWeight_odd`
* `Papers.arxiv_2011_14452.gramMatrix`, `Papers.arxiv_2011_14452.gramMatrix_def`,
  `Papers.arxiv_2011_14452.gramMatrix_apply`, `Papers.arxiv_2011_14452.gramMatrix_isSymm`,
  `Papers.arxiv_2011_14452.gramMatrix_transpose`, `Papers.arxiv_2011_14452.gramMatrix_posSemidef`,
  `Papers.arxiv_2011_14452.gramMatrix_posDef_of_linearIndependent`,
  `Papers.arxiv_2011_14452.gramMatrix_isUnit_of_linearIndependent`,
  `Papers.arxiv_2011_14452.gramMatrix_det_ne_zero_of_linearIndependent`
* `Papers.arxiv_2011_14452.isTranslationInvariantOn_of_diff_kernel`,
  `Papers.arxiv_2011_14452.isTranslationInvariantOn_of_hasRaisedCosineInnerOn`
* `Papers.arxiv_2011_14452.posSemidef_inner_kernel`,
  `Papers.arxiv_2011_14452.posSemidef_raisedCosineKernel_of_hasRaisedCosineInnerOn`,
  `Papers.arxiv_2011_14452.posSemidef_raisedCosineKernel_of_nonneg`

## Source correspondence

Corresponds to `arXiv:2011.14452v1` (`itwist20iti.tex`):
* Section I, Eq. (1): `Papers.arxiv_2011_14452.IsUnitNormOn`,
  `Papers.arxiv_2011_14452.IsParametricDictionary`
* Section I, Eq. (2): `Papers.arxiv_2011_14452.IsTranslationInvariantOn`,
  `Papers.arxiv_2011_14452.isTranslationInvariantOn_of_diff_kernel`
* Section I, Eq. (4): `Papers.arxiv_2011_14452.lowRankAtom`
* Section II, Eq. (5): `Papers.arxiv_2011_14452.InterpolatesOn`
* Section II, Eq. (6) and Remarks: `Papers.arxiv_2011_14452.raisedCosineKernel`,
  `Papers.arxiv_2011_14452.HasRaisedCosineInnerOn`,
  `Papers.arxiv_2011_14452.isTranslationInvariantOn_of_hasRaisedCosineInnerOn`,
  `Papers.arxiv_2011_14452.posSemidef_inner_kernel`,
  `Papers.arxiv_2011_14452.posSemidef_raisedCosineKernel_of_hasRaisedCosineInnerOn`,
  `Papers.arxiv_2011_14452.posSemidef_raisedCosineKernel_of_nonneg`
* Section II, Eqs. (7)–(8) and rank-parity DC condition:
  `Papers.arxiv_2011_14452.IsConsistentDCWeight`
* Section II, Eq. (9): `Papers.arxiv_2011_14452.gramMatrix`
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2011_14452

/-- A map `a : EuclideanSpace ℝ (Fin d) → H` has unit norm on `Θ` if `‖a θ‖ = 1` for all
`θ ∈ Θ`. -/
def IsUnitNormOn {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (a : EuclideanSpace ℝ (Fin d) → H) : Prop :=
  ∀ θ ∈ Θ, ‖a θ‖ = 1

/-- Definitional equality for `Papers.arxiv_2011_14452.IsUnitNormOn`. -/
theorem isUnitNormOn_def {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (a : EuclideanSpace ℝ (Fin d) → H) :
    IsUnitNormOn Θ a = (∀ θ ∈ Θ, ‖a θ‖ = 1) :=
  rfl

/-- Characterization of `Papers.arxiv_2011_14452.IsUnitNormOn`. -/
@[simp, grind =]
theorem isUnitNormOn_iff {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {a : EuclideanSpace ℝ (Fin d) → H} :
    IsUnitNormOn Θ a ↔ ∀ θ ∈ Θ, ‖a θ‖ = 1 :=
  Iff.rfl

/-- A map `a : EuclideanSpace ℝ (Fin d) → H` into a real pre-inner product space is
translation-invariant on `Θ` if `⟪a θ, a θ'⟫_ℝ = ⟪a (θ - τ), a (θ' - τ)⟫_ℝ` whenever
`θ, θ', θ - τ, θ' - τ ∈ Θ`. -/
def IsTranslationInvariantOn {d : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → H) : Prop :=
  ∀ ⦃θ θ' τ : EuclideanSpace ℝ (Fin d)⦄,
    θ ∈ Θ → θ' ∈ Θ → θ - τ ∈ Θ → θ' - τ ∈ Θ →
      ⟪a θ, a θ'⟫_ℝ = ⟪a (θ - τ), a (θ' - τ)⟫_ℝ

/-- Definitional equality for `Papers.arxiv_2011_14452.IsTranslationInvariantOn`. -/
theorem isTranslationInvariantOn_def {d : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → H) :
    IsTranslationInvariantOn Θ a =
      (∀ ⦃θ θ' τ : EuclideanSpace ℝ (Fin d)⦄,
        θ ∈ Θ → θ' ∈ Θ → θ - τ ∈ Θ → θ' - τ ∈ Θ →
          ⟪a θ, a θ'⟫_ℝ = ⟪a (θ - τ), a (θ' - τ)⟫_ℝ) :=
  rfl

/-- Characterization of `Papers.arxiv_2011_14452.IsTranslationInvariantOn`. -/
@[simp, grind =]
theorem isTranslationInvariantOn_iff {d : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → H} :
    IsTranslationInvariantOn Θ a ↔
      ∀ ⦃θ θ' τ : EuclideanSpace ℝ (Fin d)⦄,
        θ ∈ Θ → θ' ∈ Θ → θ - τ ∈ Θ → θ' - τ ∈ Θ →
          ⟪a θ, a θ'⟫_ℝ = ⟪a (θ - τ), a (θ' - τ)⟫_ℝ :=
  Iff.rfl

/-- A parametric dictionary on `Θ ⊆ EuclideanSpace ℝ (Fin d)` in a real inner product space `H`
is a map `a : EuclideanSpace ℝ (Fin d) → H` that is continuous on `Θ`, has unit norm on `Θ`, and
is translation-invariant on `Θ`. -/
def IsParametricDictionary {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → H) : Prop :=
  ContinuousOn a Θ ∧ IsUnitNormOn Θ a ∧ IsTranslationInvariantOn Θ a

/-- Definitional equality for `Papers.arxiv_2011_14452.IsParametricDictionary`. -/
theorem isParametricDictionary_def {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → H) :
    IsParametricDictionary Θ a =
      (ContinuousOn a Θ ∧ IsUnitNormOn Θ a ∧ IsTranslationInvariantOn Θ a) :=
  rfl

/-- Characterization of `Papers.arxiv_2011_14452.IsParametricDictionary`. -/
@[simp, grind =]
theorem isParametricDictionary_iff {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → H} :
    IsParametricDictionary Θ a ↔
      ContinuousOn a Θ ∧ IsUnitNormOn Θ a ∧ IsTranslationInvariantOn Θ a :=
  Iff.rfl

/-- A parametric dictionary `a` on `Θ` is continuous on `Θ`. -/
theorem IsParametricDictionary.continuousOn {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → H} (ha : IsParametricDictionary Θ a) :
    ContinuousOn a Θ :=
  ha.1

/-- A parametric dictionary `a` on `Θ` has unit norm on `Θ`. -/
theorem IsParametricDictionary.isUnitNormOn {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → H} (ha : IsParametricDictionary Θ a) :
    IsUnitNormOn Θ a :=
  ha.2.1

/-- A parametric dictionary `a` on `Θ` is translation-invariant on `Θ`. -/
theorem IsParametricDictionary.isTranslationInvariantOn {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → H} (ha : IsParametricDictionary Θ a) :
    IsTranslationInvariantOn Θ a :=
  ha.2.2

/-- Rank-`K` dictionary atom approximation `∑ k : Fin K, c k θ • v k` built from vectors
`v : Fin K → H` and scalar coefficient functions `c : Fin K → EuclideanSpace ℝ (Fin d) → ℝ`. -/
def lowRankAtom {d K : ℕ} {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (v : Fin K → H) (c : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : H :=
  ∑ k : Fin K, c k θ • v k

/-- Definitional function equality for `Papers.arxiv_2011_14452.lowRankAtom`. -/
theorem lowRankAtom_def {d K : ℕ} {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (v : Fin K → H) (c : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) :
    lowRankAtom v c = fun θ ↦ ∑ k : Fin K, c k θ • v k :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2011_14452.lowRankAtom`. -/
@[simp, grind =]
theorem lowRankAtom_apply {d K : ℕ} {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (v : Fin K → H) (c : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    lowRankAtom v c θ = ∑ k : Fin K, c k θ • v k :=
  rfl

/-- A map `aHat : EuclideanSpace ℝ (Fin d) → H` interpolates `a` at the `J` parameter nodes
`θNode : Fin J → EuclideanSpace ℝ (Fin d)` if `aHat (θNode j) = a (θNode j)` for all `j`. -/
def InterpolatesOn {d J : ℕ} {H : Type*} (a : EuclideanSpace ℝ (Fin d) → H)
    (θNode : Fin J → EuclideanSpace ℝ (Fin d))
    (aHat : EuclideanSpace ℝ (Fin d) → H) : Prop :=
  ∀ j : Fin J, aHat (θNode j) = a (θNode j)

/-- Definitional equality for `Papers.arxiv_2011_14452.InterpolatesOn`. -/
theorem interpolatesOn_def {d J : ℕ} {H : Type*} (a : EuclideanSpace ℝ (Fin d) → H)
    (θNode : Fin J → EuclideanSpace ℝ (Fin d))
    (aHat : EuclideanSpace ℝ (Fin d) → H) :
    InterpolatesOn a θNode aHat = (∀ j : Fin J, aHat (θNode j) = a (θNode j)) :=
  rfl

/-- Characterization of `Papers.arxiv_2011_14452.InterpolatesOn`. -/
@[simp, grind =]
theorem interpolatesOn_iff {d J : ℕ} {H : Type*} {a : EuclideanSpace ℝ (Fin d) → H}
    {θNode : Fin J → EuclideanSpace ℝ (Fin d)}
    {aHat : EuclideanSpace ℝ (Fin d) → H} :
    InterpolatesOn a θNode aHat ↔ ∀ j : Fin J, aHat (θNode j) = a (θNode j) :=
  Iff.rfl

/-- Raised-cosine kernel `lam₀ + ∑ ℓ : Fin L, lam ℓ * Real.cos ⟪ω ℓ, θ - θ'⟫_ℝ` with constant
weight `lam₀`, harmonic weights `lam : Fin L → ℝ`, and frequency vectors
`ω : Fin L → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def raisedCosineKernel {d L : ℕ} (lam₀ : ℝ) (lam : Fin L → ℝ)
    (ω : Fin L → EuclideanSpace ℝ (Fin d)) (θ θ' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  lam₀ + ∑ ℓ : Fin L, lam ℓ * Real.cos ⟪ω ℓ, θ - θ'⟫_ℝ

/-- Definitional function equality for `Papers.arxiv_2011_14452.raisedCosineKernel`. -/
theorem raisedCosineKernel_def {d L : ℕ} (lam₀ : ℝ) (lam : Fin L → ℝ)
    (ω : Fin L → EuclideanSpace ℝ (Fin d)) :
    raisedCosineKernel lam₀ lam ω =
      fun θ θ' ↦ lam₀ + ∑ ℓ : Fin L, lam ℓ * Real.cos ⟪ω ℓ, θ - θ'⟫_ℝ :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2011_14452.raisedCosineKernel`. -/
@[simp, grind =]
theorem raisedCosineKernel_apply {d L : ℕ} (lam₀ : ℝ) (lam : Fin L → ℝ)
    (ω : Fin L → EuclideanSpace ℝ (Fin d)) (θ θ' : EuclideanSpace ℝ (Fin d)) :
    raisedCosineKernel lam₀ lam ω θ θ' =
      lam₀ + ∑ ℓ : Fin L, lam ℓ * Real.cos ⟪ω ℓ, θ - θ'⟫_ℝ :=
  rfl

/-- Symmetry of `Papers.arxiv_2011_14452.raisedCosineKernel` in its two parameter arguments. -/
theorem raisedCosineKernel_symm {d L : ℕ} (lam₀ : ℝ) (lam : Fin L → ℝ)
    (ω : Fin L → EuclideanSpace ℝ (Fin d)) (θ θ' : EuclideanSpace ℝ (Fin d)) :
    raisedCosineKernel lam₀ lam ω θ θ' = raisedCosineKernel lam₀ lam ω θ' θ := by
  simp only [raisedCosineKernel_apply]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [← neg_sub θ' θ, inner_neg_right, Real.cos_neg]

/-- Translation invariance of `Papers.arxiv_2011_14452.raisedCosineKernel` under simultaneous
shifts. -/
theorem raisedCosineKernel_sub_shift {d L : ℕ} (lam₀ : ℝ) (lam : Fin L → ℝ)
    (ω : Fin L → EuclideanSpace ℝ (Fin d)) (θ θ' τ : EuclideanSpace ℝ (Fin d)) :
    raisedCosineKernel lam₀ lam ω (θ - τ) (θ' - τ) = raisedCosineKernel lam₀ lam ω θ θ' := by
  simp only [raisedCosineKernel_apply, sub_sub_sub_cancel_right]

/-- Diagonal evaluation of `Papers.arxiv_2011_14452.raisedCosineKernel`. -/
theorem raisedCosineKernel_self {d L : ℕ} (lam₀ : ℝ) (lam : Fin L → ℝ)
    (ω : Fin L → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) :
    raisedCosineKernel lam₀ lam ω θ θ = lam₀ + ∑ ℓ : Fin L, lam ℓ := by
  simp

/-- Continuity of `Papers.arxiv_2011_14452.raisedCosineKernel` in its first parameter argument. -/
theorem continuous_raisedCosineKernel_left {d L : ℕ} (lam₀ : ℝ) (lam : Fin L → ℝ)
    (ω : Fin L → EuclideanSpace ℝ (Fin d)) (θ' : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun θ ↦ raisedCosineKernel lam₀ lam ω θ θ') := by
  simp only [raisedCosineKernel_apply]
  fun_prop

/-- Continuity of `Papers.arxiv_2011_14452.raisedCosineKernel` in its second parameter argument. -/
theorem continuous_raisedCosineKernel_right {d L : ℕ} (lam₀ : ℝ) (lam : Fin L → ℝ)
    (ω : Fin L → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun θ' ↦ raisedCosineKernel lam₀ lam ω θ θ') := by
  simp only [raisedCosineKernel_apply]
  fun_prop

/-- A map `aHat : EuclideanSpace ℝ (Fin d) → H` has a raised-cosine inner product on `Θ` with
parameters `(lam₀, lam, ω)` if `⟪aHat θ, aHat θ'⟫_ℝ = raisedCosineKernel lam₀ lam ω θ θ'` for all
`θ, θ' ∈ Θ`. -/
def HasRaisedCosineInnerOn {d L : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (aHat : EuclideanSpace ℝ (Fin d) → H) (lam₀ : ℝ) (lam : Fin L → ℝ)
    (ω : Fin L → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ ⦃θ θ' : EuclideanSpace ℝ (Fin d)⦄,
    θ ∈ Θ → θ' ∈ Θ → ⟪aHat θ, aHat θ'⟫_ℝ = raisedCosineKernel lam₀ lam ω θ θ'

/-- Definitional equality for `Papers.arxiv_2011_14452.HasRaisedCosineInnerOn`. -/
theorem hasRaisedCosineInnerOn_def {d L : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (aHat : EuclideanSpace ℝ (Fin d) → H) (lam₀ : ℝ) (lam : Fin L → ℝ)
    (ω : Fin L → EuclideanSpace ℝ (Fin d)) :
    HasRaisedCosineInnerOn Θ aHat lam₀ lam ω =
      (∀ ⦃θ θ' : EuclideanSpace ℝ (Fin d)⦄,
        θ ∈ Θ → θ' ∈ Θ → ⟪aHat θ, aHat θ'⟫_ℝ = raisedCosineKernel lam₀ lam ω θ θ') :=
  rfl

/-- Characterization of `Papers.arxiv_2011_14452.HasRaisedCosineInnerOn`. -/
@[simp, grind =]
theorem hasRaisedCosineInnerOn_iff {d L : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {aHat : EuclideanSpace ℝ (Fin d) → H} {lam₀ : ℝ} {lam : Fin L → ℝ}
    {ω : Fin L → EuclideanSpace ℝ (Fin d)} :
    HasRaisedCosineInnerOn Θ aHat lam₀ lam ω ↔
      ∀ ⦃θ θ' : EuclideanSpace ℝ (Fin d)⦄,
        θ ∈ Θ → θ' ∈ Θ → ⟪aHat θ, aHat θ'⟫_ℝ = raisedCosineKernel lam₀ lam ω θ θ' :=
  Iff.rfl

/-- Parity consistency condition on the constant weight `lam₀` for approximation rank `K`:
`lam₀ = 0` when `K` is even, and `0 < lam₀` when `K` is odd. -/
def IsConsistentDCWeight (K : ℕ) (lam₀ : ℝ) : Prop :=
  if Even K then lam₀ = 0 else 0 < lam₀

/-- Definitional equality for `Papers.arxiv_2011_14452.IsConsistentDCWeight`. -/
theorem isConsistentDCWeight_def (K : ℕ) (lam₀ : ℝ) :
    IsConsistentDCWeight K lam₀ = (if Even K then lam₀ = 0 else 0 < lam₀) :=
  rfl

/-- When `K` is even, `Papers.arxiv_2011_14452.IsConsistentDCWeight K lam₀` holds if and only if
`lam₀ = 0`. -/
theorem isConsistentDCWeight_even {K : ℕ} {lam₀ : ℝ} (hK : Even K) :
    IsConsistentDCWeight K lam₀ ↔ lam₀ = 0 := by
  simp [isConsistentDCWeight_def, hK]

/-- When `K` is odd, `Papers.arxiv_2011_14452.IsConsistentDCWeight K lam₀` holds if and only if
`0 < lam₀`. -/
theorem isConsistentDCWeight_odd {K : ℕ} {lam₀ : ℝ} (hK : Odd K) :
    IsConsistentDCWeight K lam₀ ↔ 0 < lam₀ := by
  simp [isConsistentDCWeight_def, Nat.not_even_iff_odd.mpr hK]

/-- Gram matrix `[⟪a (θNode i), a (θNode j)⟫_ℝ]_{i, j}` of the atoms at `K` parameter nodes
`θNode : Fin K → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def gramMatrix {d K : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a : EuclideanSpace ℝ (Fin d) → H)
    (θNode : Fin K → EuclideanSpace ℝ (Fin d)) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.gram ℝ (fun j : Fin K ↦ a (θNode j))

/-- Definitional equality for `Papers.arxiv_2011_14452.gramMatrix`. -/
theorem gramMatrix_def {d K : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a : EuclideanSpace ℝ (Fin d) → H)
    (θNode : Fin K → EuclideanSpace ℝ (Fin d)) :
    gramMatrix a θNode = Matrix.gram ℝ (fun j : Fin K ↦ a (θNode j)) :=
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2011_14452.gramMatrix`. -/
@[simp, grind =]
theorem gramMatrix_apply {d K : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a : EuclideanSpace ℝ (Fin d) → H)
    (θNode : Fin K → EuclideanSpace ℝ (Fin d)) (i j : Fin K) :
    gramMatrix a θNode i j = ⟪a (θNode i), a (θNode j)⟫_ℝ :=
  rfl

/-- Symmetry of `Papers.arxiv_2011_14452.gramMatrix`. -/
theorem gramMatrix_isSymm {d K : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a : EuclideanSpace ℝ (Fin d) → H)
    (θNode : Fin K → EuclideanSpace ℝ (Fin d)) :
    (gramMatrix a θNode).IsSymm :=
  Matrix.ext fun i j ↦ real_inner_comm (a (θNode i)) (a (θNode j))

/-- Transpose invariance of `Papers.arxiv_2011_14452.gramMatrix`. -/
theorem gramMatrix_transpose {d K : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a : EuclideanSpace ℝ (Fin d) → H)
    (θNode : Fin K → EuclideanSpace ℝ (Fin d)) :
    (gramMatrix a θNode)ᵀ = gramMatrix a θNode :=
  (gramMatrix_isSymm a θNode).eq

/-- Positive semidefiniteness of `Papers.arxiv_2011_14452.gramMatrix`. -/
theorem gramMatrix_posSemidef {d K : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a : EuclideanSpace ℝ (Fin d) → H)
    (θNode : Fin K → EuclideanSpace ℝ (Fin d)) :
    (gramMatrix a θNode).PosSemidef :=
  Matrix.posSemidef_gram ℝ (fun j : Fin K ↦ a (θNode j))

/-- Positive definiteness of `Papers.arxiv_2011_14452.gramMatrix` when the sampled atoms
`fun j ↦ a (θNode j)` are linearly independent in a normed inner product space. -/
theorem gramMatrix_posDef_of_linearIndependent {d K : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a : EuclideanSpace ℝ (Fin d) → H) (θNode : Fin K → EuclideanSpace ℝ (Fin d))
    (hli : LinearIndependent ℝ (fun j : Fin K ↦ a (θNode j))) :
    (gramMatrix a θNode).PosDef :=
  Matrix.posDef_gram_of_linearIndependent hli

/-- Invertibility (`IsUnit`) of `Papers.arxiv_2011_14452.gramMatrix` when the sampled atoms
`fun j ↦ a (θNode j)` are linearly independent in a normed inner product space. -/
theorem gramMatrix_isUnit_of_linearIndependent {d K : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a : EuclideanSpace ℝ (Fin d) → H) (θNode : Fin K → EuclideanSpace ℝ (Fin d))
    (hli : LinearIndependent ℝ (fun j : Fin K ↦ a (θNode j))) :
    IsUnit (gramMatrix a θNode) :=
  (gramMatrix_posDef_of_linearIndependent a θNode hli).isUnit

/-- Nonvanishing of the determinant of `Papers.arxiv_2011_14452.gramMatrix` when the sampled atoms
`fun j ↦ a (θNode j)` are linearly independent in a normed inner product space. -/
theorem gramMatrix_det_ne_zero_of_linearIndependent {d K : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a : EuclideanSpace ℝ (Fin d) → H) (θNode : Fin K → EuclideanSpace ℝ (Fin d))
    (hli : LinearIndependent ℝ (fun j : Fin K ↦ a (θNode j))) :
    (gramMatrix a θNode).det ≠ 0 :=
  (gramMatrix_posDef_of_linearIndependent a θNode hli).det_pos.ne'

/-- If the inner product `⟪a θ, a θ'⟫_ℝ` depends only on the difference `θ - θ'` for all
`θ, θ' ∈ Θ`, then `a` is translation-invariant on `Θ`. -/
theorem isTranslationInvariantOn_of_diff_kernel {d : ℕ} {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {a : EuclideanSpace ℝ (Fin d) → H}
    (κ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hκ : ∀ ⦃θ θ' : EuclideanSpace ℝ (Fin d)⦄,
      θ ∈ Θ → θ' ∈ Θ → ⟪a θ, a θ'⟫_ℝ = κ (θ - θ')) :
    IsTranslationInvariantOn Θ a := by
  intro θ θ' τ hθ hθ' hθτ hθ'τ
  rw [hκ hθ hθ', hκ hθτ hθ'τ, sub_sub_sub_cancel_right]

/-- Any family of atoms whose inner product on `Θ` matches a raised-cosine kernel is
translation-invariant on `Θ`. -/
theorem isTranslationInvariantOn_of_hasRaisedCosineInnerOn {d L : ℕ} {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {aHat : EuclideanSpace ℝ (Fin d) → H}
    {lam₀ : ℝ} {lam : Fin L → ℝ} {ω : Fin L → EuclideanSpace ℝ (Fin d)}
    (ha : HasRaisedCosineInnerOn Θ aHat lam₀ lam ω) :
    IsTranslationInvariantOn Θ aHat :=
  isTranslationInvariantOn_of_diff_kernel
    (fun δ ↦ lam₀ + ∑ ℓ : Fin L, lam ℓ * Real.cos ⟪ω ℓ, δ⟫_ℝ) ha

/-- The inner-product kernel `(x, y) ↦ ⟪a x, a y⟫_ℝ` of any family `a : X → H` in a real
pre-inner product space is positive semidefinite. -/
theorem posSemidef_inner_kernel {X H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a : X → H) :
    (Matrix.of fun x y : X ↦ ⟪a x, a y⟫_ℝ).PosSemidef := by
  refine ⟨Matrix.ext fun x y ↦ real_inner_comm (a x) (a y), fun c ↦ ?_⟩
  have hgram := (Matrix.posSemidef_gram ℝ (fun x : c.support ↦ a x)).dotProduct_mulVec_nonneg
    (fun x : c.support ↦ c x)
  have hsum :
      (c.sum fun x cx ↦ c.sum fun y cy ↦ star cx * ⟪a x, a y⟫_ℝ * cy) =
        dotProduct (star fun x : c.support ↦ c x)
          (Matrix.mulVec (Matrix.gram ℝ fun x : c.support ↦ a x) fun x : c.support ↦ c x) := by
    simp only [Finsupp.sum, dotProduct, Matrix.mulVec, Matrix.gram_apply, Pi.star_apply,
      star_trivial, Finset.mul_sum]
    rw [← Finset.sum_coe_sort c.support]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_coe_sort c.support]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  simpa only [Matrix.of_apply, hsum] using hgram

/-- A raised-cosine kernel realized by inner products of a family `aHat` on `Θ` is positive
semidefinite on `Θ`. -/
theorem posSemidef_raisedCosineKernel_of_hasRaisedCosineInnerOn {d L : ℕ} {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {aHat : EuclideanSpace ℝ (Fin d) → H}
    {lam₀ : ℝ} {lam : Fin L → ℝ} {ω : Fin L → EuclideanSpace ℝ (Fin d)}
    (ha : HasRaisedCosineInnerOn Θ aHat lam₀ lam ω) :
    (Matrix.of fun θ θ' : Θ ↦ raisedCosineKernel lam₀ lam ω θ θ').PosSemidef := by
  have heq : (Matrix.of fun θ θ' : Θ ↦ raisedCosineKernel lam₀ lam ω θ θ') =
      Matrix.of fun θ θ' : Θ ↦ ⟪aHat θ, aHat θ'⟫_ℝ :=
    Matrix.ext fun θ θ' ↦ (ha θ.2 θ'.2).symm
  rw [heq]
  exact posSemidef_inner_kernel (fun θ : Θ ↦ aHat θ)

/-- A raised-cosine kernel with nonnegative constant weight `0 ≤ lam₀` and nonnegative harmonic
weights `∀ ℓ, 0 ≤ lam ℓ` is positive semidefinite on `EuclideanSpace ℝ (Fin d)`. -/
theorem posSemidef_raisedCosineKernel_of_nonneg {d L : ℕ} (lam₀ : ℝ) (lam : Fin L → ℝ)
    (ω : Fin L → EuclideanSpace ℝ (Fin d)) (hlam₀ : 0 ≤ lam₀)
    (hlam : ∀ ℓ : Fin L, 0 ≤ lam ℓ) :
    (Matrix.of (raisedCosineKernel lam₀ lam ω)).PosSemidef := by
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Unit ⊕ Fin L ⊕ Fin L) := fun θ ↦
    WithLp.toLp 2 <| Sum.elim (fun _ ↦ Real.sqrt lam₀)
      (Sum.elim (fun ℓ ↦ Real.sqrt (lam ℓ) * Real.cos ⟪ω ℓ, θ⟫_ℝ)
        (fun ℓ ↦ Real.sqrt (lam ℓ) * Real.sin ⟪ω ℓ, θ⟫_ℝ))
  have hinner : ∀ θ θ' : EuclideanSpace ℝ (Fin d),
      ⟪φ θ, φ θ'⟫_ℝ = raisedCosineKernel lam₀ lam ω θ θ' := by
    intro θ θ'
    rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [φ, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, RCLike.inner_apply,
      conj_trivial, raisedCosineKernel_apply]
    rw [Real.mul_self_sqrt hlam₀, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hmul :
        (Real.sqrt (lam ℓ) * Real.cos ⟪ω ℓ, θ'⟫_ℝ) *
            (Real.sqrt (lam ℓ) * Real.cos ⟪ω ℓ, θ⟫_ℝ) +
          (Real.sqrt (lam ℓ) * Real.sin ⟪ω ℓ, θ'⟫_ℝ) *
            (Real.sqrt (lam ℓ) * Real.sin ⟪ω ℓ, θ⟫_ℝ) =
          (Real.sqrt (lam ℓ) * Real.sqrt (lam ℓ)) *
            (Real.cos ⟪ω ℓ, θ⟫_ℝ * Real.cos ⟪ω ℓ, θ'⟫_ℝ +
              Real.sin ⟪ω ℓ, θ⟫_ℝ * Real.sin ⟪ω ℓ, θ'⟫_ℝ) := by
      ring
    rw [hmul, Real.mul_self_sqrt (hlam ℓ), ← Real.cos_sub, ← inner_sub_right]
  have heq : Matrix.of (raisedCosineKernel lam₀ lam ω) =
      Matrix.of fun θ θ' ↦ ⟪φ θ, φ θ'⟫_ℝ :=
    Matrix.ext fun θ θ' ↦ (hinner θ θ').symm
  rw [heq]
  exact posSemidef_inner_kernel φ

end Papers.arxiv_2011_14452
