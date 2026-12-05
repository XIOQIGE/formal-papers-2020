module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Felipe Prieto-Martínez, "A solution to
   two old problems by Menger concerning angle spaces", arXiv:2011.12152 (v3),
   https://arxiv.org/abs/2011.12152v3. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.AngleSpace
public import PaperLib.Geometry.Metric.EuclideanEmbedding
public import Papers.arxiv_2011_12152.Basic
public import Papers.arxiv_2011_12152.Trigon
public import Papers.arxiv_2011_12152.TetragonDegenerate
public import Papers.arxiv_2011_12152.TetragonMetrizability
public import Papers.arxiv_2011_12152.EuclideanCompatibility
public import Papers.arxiv_2011_12152.ConformalEmbedding
public import Papers.arxiv_2011_12152.ThreeAndFourPointCharacterization
public import Papers.arxiv_2011_12152.FourPointCharacterization
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Sections 3–5 (`v3`): Proposition `(c)`, Planar Conformal Embedding, and Conjecture 10

Formalization of the remaining `arXiv:2011.12152v3` (`manuscript.tex`) theorems from Luis Felipe
Prieto-Martínez, *A solution to two old problems by Menger concerning angle spaces* under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Arbitrary-cardinality Proposition `(c)` (`manuscript.tex:627-644`)**:
   `exists_euclideanCompatible_metric_iff_ec1_ec3_ec4_of_noCollinear` extends Proposition `(c)` to
   non-trivial angle spaces of arbitrary cardinality with no collinear triples.
2. **Adjacent Angles Property and `3 × 3` determinant (,
   `manuscript.tex:829-849`)**:
   `AdjacentAnglesProperty` and `det_angleCosMatrix_fin3_eq_zero_iff_adjacentAnglesProperty`
   characterize vanishing of the `3 × 3` angle-cosine determinant in terms of the Adjacent Angles
   Property.
3. **Counterexamples to literal `v3` Theorem  (`manuscript.tex:829-835`)**:
   - `theo_en_v3_omitted_5pt_counterexample`: non-trivial 5-point space omitting `(n + 3)`-point
     vanishing.
   - `theo_en_v3_trivial_lexReal_counterexample`: trivial uncountable space `lexRealAngleSpace`
     satisfying every four-point subspace and Adjacent Angles hypothesis without conformal
     embeddability.
   - `theo_en_v3_trigon_vacuous_counterexample`: non-trivial 3-point non-Euclidean space satisfying
     `SatisfiesTheoEnV3Hypothesis` vacuously.
4. **Repaired Theorem  and `\mathbb E^n` four-point-subspace characterization
   (`manuscript.tex:829-849, 891`)**:
   `exists_conformalEmbedding_euclideanTwo_iff_of_isNonTrivial`,
   `exists_conformalEmbedding_euclideanTwo_iff_of_card_le_four`, and
   `exists_conformalEmbedding_euclideanSpace_iff_of_fourPointSubspaces`.
5. **Section 5 Conjecture 10 topological corollary (`manuscript.tex:885-887`)**:
   `inscribedSquare_of_homeomorphic_conformal_jordanCurve`.
-/

public section

namespace Papers.arxiv_2011_12152

open Metric

/-! ### Private Helpers -/

section Helpers

private lemma fin3_inj {X : Type*} {a b c : X} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Function.Injective ![a, b, c] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | rfl | exact absurd hij hab | exact absurd hij hab.symm
    | exact absurd hij hac | exact absurd hij hac.symm
    | exact absurd hij hbc | exact absurd hij hbc.symm

private lemma fin4_inj_planar {X : Type*} {a b c d : X}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Function.Injective ![a, b, c, d] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | rfl | exact absurd hij hab | exact absurd hij hab.symm
    | exact absurd hij hac | exact absurd hij hac.symm
    | exact absurd hij had | exact absurd hij had.symm
    | exact absurd hij hbc | exact absurd hij hbc.symm
    | exact absurd hij hbd | exact absurd hij hbd.symm
    | exact absurd hij hcd | exact absurd hij hcd.symm

private lemma isEuclideanCompatibleMetric_of_isConformalEmbedding_planar {X : Type*}
    {S : Metric.AngleSpace X} {n : ℕ} {f : X → EuclideanSpace ℝ (Fin n)}
    (hf : S.IsConformalEmbedding (AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin n))) f) :
    S.IsEuclideanCompatibleMetric
      (MetricSpace.induced f (AngleSpace.isConformalEmbedding_iff.mp hf).1 inferInstance) := by
  let E := EuclideanSpace ℝ (Fin n)
  let SE := AngleSpace.ofInnerProductSpace E
  have hmE : SE.IsEuclideanCompatibleMetric inferInstance :=
    isEuclideanCompatibleMetric_ofInnerProductSpace E
  have hinj : Function.Injective f := (AngleSpace.isConformalEmbedding_iff.mp hf).1
  rw [AngleSpace.isEuclideanCompatibleMetric_iff]
  intro b a c hba hca
  have hcos := (AngleSpace.isEuclideanCompatibleMetric_iff.mp hmE) (hinj.ne hba) (hinj.ne hca)
  have hang := (AngleSpace.isConformalEmbedding_iff.mp hf).2.2 b a c hba hca
  rwa [hang] at hcos

private lemma det_angleCosMatrix_k1_nonneg {X : Type*} (S : Metric.AngleSpace X)
    {x : Fin 2 → X} (hx : Function.Injective x) :
    0 ≤ (angleCosMatrix S (x 0) (fun i : Fin 1 ↦ x i.succ)).det := by
  have h10 : x (Fin.succ 0) ≠ x 0 := hx.ne (Fin.succ_ne_zero 0)
  rw [Matrix.det_fin_one, angleCosMatrix_apply,
    (S.isAngleFunction.eq_zero_iff h10 h10).mpr (Or.inl rfl), Real.cos_zero]
  exact zero_le_one

private lemma det_angleCosMatrix_k2_nonneg {X : Type*} (S : Metric.AngleSpace X)
    {x : Fin 3 → X} (hx : Function.Injective x) :
    0 ≤ (angleCosMatrix S (x 0) (fun i : Fin 2 ↦ x i.succ)).det := by
  have h10 : x (Fin.succ 0) ≠ x 0 := hx.ne (Fin.succ_ne_zero 0)
  have h20 : x (Fin.succ 1) ≠ x 0 := hx.ne (Fin.succ_ne_zero 1)
  rw [Matrix.det_fin_two]
  simp only [angleCosMatrix_apply, Fin.isValue]
  rw [(S.isAngleFunction.eq_zero_iff h10 h10).mpr (Or.inl rfl),
    (S.isAngleFunction.eq_zero_iff h20 h20).mpr (Or.inl rfl), Real.cos_zero,
    S.isAngleFunction.comm h20 h10]
  have hsq : 1 * 1 - Real.cos (S.angle (x (Fin.succ 0)) (x 0) (x (Fin.succ 1))) *
      Real.cos (S.angle (x (Fin.succ 0)) (x 0) (x (Fin.succ 1))) =
      Real.sin (S.angle (x (Fin.succ 0)) (x 0) (x (Fin.succ 1))) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (S.angle (x (Fin.succ 0)) (x 0) (x (Fin.succ 1)))]
  rw [hsq]
  exact sq_nonneg _

end Helpers

/-! ### Arbitrary-Cardinality Proposition `(c)` (`manuscript.tex:627-644`) -/

section PropositionCArbitrary

/-- **Arbitrary-cardinality Proposition `(c)` (`manuscript.tex:627-644`)**: a non-trivial angle
space `S` with no collinear triples admits a Euclidean-compatible metric if and only if `(EC1)`
(`S.IsEuclidean`), `(EC3)` (`SatisfiesTetragonMetrizability S`), and `(EC4)`
(`SatisfiesTetragonEC4 S`) hold. -/
theorem exists_euclideanCompatible_metric_iff_ec1_ec3_ec4_of_noCollinear
    {X : Type*} {S : Metric.AngleSpace X} (hnt : S.IsNonTrivial)
    (hnocol : ∀ a b c : X, a ≠ b → b ≠ c → a ≠ c → ¬ S.Collinear a b c) :
    (∃ m : MetricSpace X, S.IsEuclideanCompatibleMetric m) ↔
      S.IsEuclidean ∧ SatisfiesTetragonMetrizability S ∧ SatisfiesTetragonEC4 S := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨isEuclidean_of_isEuclideanCompatible hm,
      satisfiesTetragonMetrizability_of_isEuclideanCompatible hm,
      satisfiesTetragonEC4_of_isEuclideanCompatible hm⟩
  · rintro ⟨heuc, hmet, hec4⟩
    by_cases h4 : ∃ y : Fin 4 → X, Function.Injective y
    · refine (exists_euclideanCompatible_metric_iff_of_fin4Pullbacks hnt h4).1.mpr fun z hz ↦ ?_
      have hnd4 : ∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
          ¬ (S.pullback z hz).Collinear i j k :=
        fun i j k hij hjk hik hcol ↦
          hnocol (z i) (z j) (z k) (hz.ne hij) (hz.ne hjk) (hz.ne hik)
            ((AngleSpace.pullback_collinear_iff hz).mp hcol)
      exact (exists_euclideanCompatible_metric_tetragon_iff_ec1_ec3_ec4
        (Fintype.card_fin 4) (S.pullback z hz) hnd4).mpr
        ⟨AngleSpace.isEuclidean_pullback heuc z hz,
         satisfiesTetragonMetrizability_pullback hmet z hz,
         satisfiesTetragonEC4_pullback hec4 z hz⟩
    · obtain ⟨a, b, c, hab, hbc, hac, _⟩ := (AngleSpace.isNonTrivial_def S).mp hnt
      have hmem : ∀ x : X, x = a ∨ x = b ∨ x = c := by
        intro x
        by_contra hx
        push Not at hx
        exact h4 ⟨![a, b, c, x],
          fin4_inj_planar hab hac hx.1.symm hbc hx.2.1.symm hx.2.2.symm⟩
      let f : Fin 3 → X := ![a, b, c]
      have hf_inj : Function.Injective f := fin3_inj hab hbc hac
      have hf_surj : Function.Surjective f := fun x ↦ by
        rcases hmem x with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      let e : Fin 3 ≃ X := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
      let S3 : Metric.AngleSpace (Fin 3) := S.pullback e e.injective
      have hnt3 : S3.IsNonTrivial := by
        rw [AngleSpace.isNonTrivial_def]
        refine ⟨0, 1, 2, by decide, by decide, by decide, fun hcol ↦ ?_⟩
        exact hnocol (e 0) (e 1) (e 2) (e.injective.ne (by decide))
          (e.injective.ne (by decide)) (e.injective.ne (by decide))
          ((AngleSpace.pullback_collinear_iff e.injective).mp hcol)
      obtain ⟨m3, hm3⟩ := (exists_euclideanCompatible_metric_trigon_iff
        (Fintype.card_fin 3) S3 hnt3).mpr (AngleSpace.isEuclidean_pullback heuc e e.injective)
      refine ⟨MetricSpace.induced e.symm e.symm.injective m3, ?_⟩
      rw [AngleSpace.isEuclideanCompatibleMetric_iff]
      intro u v w huv hwv
      have hcompat := (AngleSpace.isEuclideanCompatibleMetric_iff.mp hm3)
        (e.symm.injective.ne huv) (e.symm.injective.ne hwv)
      change @dist (Fin 3) m3.toDist (e.symm u) (e.symm w) ^ 2 =
        @dist (Fin 3) m3.toDist (e.symm v) (e.symm u) ^ 2 +
          @dist (Fin 3) m3.toDist (e.symm v) (e.symm w) ^ 2 -
        2 * @dist (Fin 3) m3.toDist (e.symm v) (e.symm u) *
          @dist (Fin 3) m3.toDist (e.symm v) (e.symm w) *
          Real.cos (S.angle u v w)
      simpa only [S3, AngleSpace.pullback_angle, Equiv.apply_symm_apply] using hcompat

end PropositionCArbitrary

/-! ### Adjacent Angles Property (, `manuscript.tex:829-849`) -/

section AdjacentAngles

/-- **Adjacent Angles Property (, `manuscript.tex:831`)**: among the three
angles `∠(x₁, x₀, x₂)`, `∠(x₁, x₀, x₃)`, and `∠(x₂, x₀, x₃)` at basepoint `x₀`, one equals the
sum of the other two or `2 * π` minus that sum. -/
def AdjacentAnglesProperty {X : Type*} (S : Metric.AngleSpace X) (x₀ x₁ x₂ x₃ : X) : Prop :=
  let α := S.angle x₁ x₀ x₂
  let β := S.angle x₁ x₀ x₃
  let γ := S.angle x₂ x₀ x₃
  (α = β + γ ∨ α = 2 * Real.pi - (β + γ)) ∨
  (β = α + γ ∨ β = 2 * Real.pi - (α + γ)) ∨
  (γ = α + β ∨ γ = 2 * Real.pi - (α + β))

/-- Unfolding characterization of `AdjacentAnglesProperty`. -/
theorem adjacentAnglesProperty_def {X : Type*} (S : Metric.AngleSpace X) (x₀ x₁ x₂ x₃ : X) :
    AdjacentAnglesProperty S x₀ x₁ x₂ x₃ ↔
      (S.angle x₁ x₀ x₂ = S.angle x₁ x₀ x₃ + S.angle x₂ x₀ x₃ ∨
        S.angle x₁ x₀ x₂ = 2 * Real.pi - (S.angle x₁ x₀ x₃ + S.angle x₂ x₀ x₃)) ∨
      (S.angle x₁ x₀ x₃ = S.angle x₁ x₀ x₂ + S.angle x₂ x₀ x₃ ∨
        S.angle x₁ x₀ x₃ = 2 * Real.pi - (S.angle x₁ x₀ x₂ + S.angle x₂ x₀ x₃)) ∨
      (S.angle x₂ x₀ x₃ = S.angle x₁ x₀ x₂ + S.angle x₁ x₀ x₃ ∨
        S.angle x₂ x₀ x₃ = 2 * Real.pi - (S.angle x₁ x₀ x₂ + S.angle x₁ x₀ x₃)) :=
  Iff.rfl

/-- Simplification equivalence for `AdjacentAnglesProperty`. -/
@[simp, grind =]
theorem adjacentAnglesProperty_iff {X : Type*} {S : Metric.AngleSpace X} {x₀ x₁ x₂ x₃ : X} :
    AdjacentAnglesProperty S x₀ x₁ x₂ x₃ ↔
      (S.angle x₁ x₀ x₂ = S.angle x₁ x₀ x₃ + S.angle x₂ x₀ x₃ ∨
        S.angle x₁ x₀ x₂ = 2 * Real.pi - (S.angle x₁ x₀ x₃ + S.angle x₂ x₀ x₃)) ∨
      (S.angle x₁ x₀ x₃ = S.angle x₁ x₀ x₂ + S.angle x₂ x₀ x₃ ∨
        S.angle x₁ x₀ x₃ = 2 * Real.pi - (S.angle x₁ x₀ x₂ + S.angle x₂ x₀ x₃)) ∨
      (S.angle x₂ x₀ x₃ = S.angle x₁ x₀ x₂ + S.angle x₁ x₀ x₃ ∨
        S.angle x₂ x₀ x₃ = 2 * Real.pi - (S.angle x₁ x₀ x₂ + S.angle x₁ x₀ x₃)) :=
  Iff.rfl

/-- Pulling back an angle space along an injection preserves `AdjacentAnglesProperty`. -/
theorem adjacentAnglesProperty_pullback_iff {V W : Type*} {S : Metric.AngleSpace W}
    (ι : V → W) (hι : Function.Injective ι) (x₀ x₁ x₂ x₃ : V) :
    AdjacentAnglesProperty (S.pullback ι hι) x₀ x₁ x₂ x₃ ↔
      AdjacentAnglesProperty S (ι x₀) (ι x₁) (ι x₂) (ι x₃) := by
  simp only [adjacentAnglesProperty_iff, AngleSpace.pullback_angle]

private lemma det_angleCosMatrix_fin3_eq_factor {X : Type*} (S : Metric.AngleSpace X)
    {x₀ x₁ x₂ x₃ : X} (h1 : x₁ ≠ x₀) (h2 : x₂ ≠ x₀) (h3 : x₃ ≠ x₀) :
    (angleCosMatrix S x₀ ![x₁, x₂, x₃]).det =
      -(Real.cos (S.angle x₁ x₀ x₂ + S.angle x₂ x₀ x₃) - Real.cos (S.angle x₁ x₀ x₃)) *
        (Real.cos (S.angle x₁ x₀ x₂ - S.angle x₂ x₀ x₃) - Real.cos (S.angle x₁ x₀ x₃)) := by
  set α := S.angle x₁ x₀ x₂
  set β := S.angle x₁ x₀ x₃
  set γ := S.angle x₂ x₀ x₃
  have hf := S.isAngleFunction
  have h11 : S.angle x₁ x₀ x₁ = 0 := (hf.eq_zero_iff h1 h1).mpr (Or.inl rfl)
  have h22 : S.angle x₂ x₀ x₂ = 0 := (hf.eq_zero_iff h2 h2).mpr (Or.inl rfl)
  have h33 : S.angle x₃ x₀ x₃ = 0 := (hf.eq_zero_iff h3 h3).mpr (Or.inl rfl)
  have h21 : S.angle x₂ x₀ x₁ = α := hf.comm h2 h1
  have h31 : S.angle x₃ x₀ x₁ = β := hf.comm h3 h1
  have h32 : S.angle x₃ x₀ x₂ = γ := hf.comm h3 h2
  have v0 : (![x₁, x₂, x₃] : Fin 3 → X) 0 = x₁ := rfl
  have v1 : (![x₁, x₂, x₃] : Fin 3 → X) 1 = x₂ := rfl
  have v2 : (![x₁, x₂, x₃] : Fin 3 → X) 2 = x₃ := rfl
  rw [Matrix.det_fin_three]
  simp only [angleCosMatrix_apply, v0, v1, v2, h11, h22, h33, Real.cos_zero, h21, h31, h32]
  rw [Real.cos_add, Real.cos_sub]
  have hscα : Real.sin α ^ 2 = 1 - Real.cos α ^ 2 := by linarith [Real.sin_sq_add_cos_sq α]
  have hscγ : Real.sin γ ^ 2 = 1 - Real.cos γ ^ 2 := by linarith [Real.sin_sq_add_cos_sq γ]
  have hfac : -(Real.cos α * Real.cos γ - Real.sin α * Real.sin γ - Real.cos β) *
      (Real.cos α * Real.cos γ + Real.sin α * Real.sin γ - Real.cos β) =
      -(Real.cos α * Real.cos γ - Real.cos β) ^ 2 + Real.sin α ^ 2 * Real.sin γ ^ 2 := by ring
  rw [hfac, hscα, hscγ]
  ring

/-- **Determinant-to-Adjacent-Angles Equivalence (, `manuscript.tex:837-849`)**:
for any three points `x₁, x₂, x₃` distinct from `x₀`, the `3 × 3` angle-cosine matrix determinant
at `x₀` vanishes if and only if `AdjacentAnglesProperty S x₀ x₁ x₂ x₃` holds. -/
theorem det_angleCosMatrix_fin3_eq_zero_iff_adjacentAnglesProperty {X : Type*}
    (S : Metric.AngleSpace X) {x₀ x₁ x₂ x₃ : X}
    (h1 : x₁ ≠ x₀) (h2 : x₂ ≠ x₀) (h3 : x₃ ≠ x₀) :
    (angleCosMatrix S x₀ ![x₁, x₂, x₃]).det = 0 ↔ AdjacentAnglesProperty S x₀ x₁ x₂ x₃ := by
  rw [det_angleCosMatrix_fin3_eq_factor S h1 h2 h3, neg_mul, neg_eq_zero, mul_eq_zero,
    sub_eq_zero, sub_eq_zero, adjacentAnglesProperty_iff]
  set α := S.angle x₁ x₀ x₂
  set β := S.angle x₁ x₀ x₃
  set γ := S.angle x₂ x₀ x₃
  have hf := S.isAngleFunction
  have hα0 : 0 ≤ α := hf.nonneg h1 h2
  have hαpi : α ≤ Real.pi := hf.le_pi h1 h2
  have hβ0 : 0 ≤ β := hf.nonneg h1 h3
  have hβpi : β ≤ Real.pi := hf.le_pi h1 h3
  have hγ0 : 0 ≤ γ := hf.nonneg h2 h3
  have hγpi : γ ≤ Real.pi := hf.le_pi h2 h3
  constructor
  · rintro (hadd | hsub)
    · rcases le_or_gt (α + γ) Real.pi with hle | hgt
      · have h := Real.injOn_cos ⟨by linarith, hle⟩ ⟨hβ0, hβpi⟩ hadd
        exact Or.inr (Or.inl (Or.inl h.symm))
      · have hcos : Real.cos (2 * Real.pi - (α + γ)) = Real.cos β := by
          rw [Real.cos_two_pi_sub]; exact hadd
        have h := Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨hβ0, hβpi⟩ hcos
        exact Or.inr (Or.inl (Or.inr h.symm))
    · rcases le_total γ α with hγα | hαγ
      · have h := Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨hβ0, hβpi⟩ hsub
        exact Or.inl (Or.inl (by linarith))
      · have hcos : Real.cos (γ - α) = Real.cos β := by
          rw [show γ - α = -(α - γ) by ring, Real.cos_neg]; exact hsub
        have h := Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨hβ0, hβpi⟩ hcos
        exact Or.inr (Or.inr (Or.inl (by linarith)))
  · rintro ((h | h) | (h | h) | (h | h))
    · exact Or.inr (by rw [show α - γ = β by linarith])
    · exact Or.inl (by rw [show α + γ = 2 * Real.pi - β by linarith, Real.cos_two_pi_sub])
    · exact Or.inl (by rw [h])
    · exact Or.inl (by rw [show α + γ = 2 * Real.pi - β by linarith, Real.cos_two_pi_sub])
    · exact Or.inr (by rw [show α - γ = -β by linarith, Real.cos_neg])
    · exact Or.inl (by rw [show α + γ = 2 * Real.pi - β by linarith, Real.cos_two_pi_sub])

end AdjacentAngles

/-! ### Counterexamples to Literal `v3` Theorem  (`manuscript.tex:829-835`) -/

section TheoEnV3Counterexamples

/-- The literal `v3` hypothesis of Theorem  (`manuscript.tex:829-831`): every
four-point subspace `S.subtype T` admits a Euclidean-compatible metric, and every injective
quadruple satisfies `AdjacentAnglesProperty`. -/
def SatisfiesTheoEnV3Hypothesis {X : Type*} (S : Metric.AngleSpace X) : Prop :=
  (∀ T : Set X, T.ncard = 4 →
    ∃ mT : MetricSpace T, (S.subtype T).IsEuclideanCompatibleMetric mT) ∧
  (∀ x : Fin 4 → X, Function.Injective x → AdjacentAnglesProperty S (x 0) (x 1) (x 2) (x 3))

/-- Unfolding characterization of `SatisfiesTheoEnV3Hypothesis`. -/
theorem satisfiesTheoEnV3Hypothesis_def {X : Type*} (S : Metric.AngleSpace X) :
    SatisfiesTheoEnV3Hypothesis S ↔
      (∀ T : Set X, T.ncard = 4 →
        ∃ mT : MetricSpace T, (S.subtype T).IsEuclideanCompatibleMetric mT) ∧
      (∀ x : Fin 4 → X, Function.Injective x →
        AdjacentAnglesProperty S (x 0) (x 1) (x 2) (x 3)) :=
  Iff.rfl

/-- Simplification equivalence for `SatisfiesTheoEnV3Hypothesis`. -/
@[simp, grind =]
theorem satisfiesTheoEnV3Hypothesis_iff {X : Type*} {S : Metric.AngleSpace X} :
    SatisfiesTheoEnV3Hypothesis S ↔
      (∀ T : Set X, T.ncard = 4 →
        ∃ mT : MetricSpace T, (S.subtype T).IsEuclideanCompatibleMetric mT) ∧
      (∀ x : Fin 4 → X, Function.Injective x →
        AdjacentAnglesProperty S (x 0) (x 1) (x 2) (x 3)) :=
  Iff.rfl

/-- **Counterexample 1 to literal `v3`  (`manuscript.tex:829-835`)**:
`m5AngleSpace` on `Fin 5` is non-trivial and satisfies `SatisfiesTheoEnV3Hypothesis`, yet admits no
conformal embedding into `EuclideanSpace ℝ (Fin 2)` because its `5`-point angle-cosine determinant
does not vanish. -/
theorem theo_en_v3_omitted_5pt_counterexample :
    ∃ S : Metric.AngleSpace (Fin 5),
      S.IsNonTrivial ∧
      SatisfiesTheoEnV3Hypothesis S ∧
      ¬ ∃ f : Fin 5 → EuclideanSpace ℝ (Fin 2),
        S.IsConformalEmbedding (AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))) f := by
  obtain ⟨S, hnt, _, _, _, _, ⟨m, hm⟩, _, hdet3, hnotconf⟩ := theo_en_omitted_n3_counterexample
  refine ⟨S, hnt, ?_, hnotconf⟩
  rw [satisfiesTheoEnV3Hypothesis_iff]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · exact (exists_euclideanCompatible_fourPointSubtypes_iff_fin4Pullbacks S).mpr fun z hz ↦
      ⟨MetricSpace.induced z hz m, AngleSpace.isEuclideanCompatibleMetric_pullback hm z hz⟩
  · have h0 := hdet3 x hx
    have hfun : (fun i : Fin 3 ↦ x i.succ) = ![x 1, x 2, x 3] := by
      ext i; fin_cases i <;> rfl
    rw [hfun] at h0
    exact (det_angleCosMatrix_fin3_eq_zero_iff_adjacentAnglesProperty S
      (hx.ne (by decide)) (hx.ne (by decide)) (hx.ne (by decide))).mp h0

private lemma lexReal_fin4_compatible (z : Fin 4 → ℝ ×ₗ ℝ) (hz : Function.Injective z) :
    ∃ m4 : MetricSpace (Fin 4),
      (lexRealAngleSpace.pullback z hz).IsEuclideanCompatibleMetric m4 := by
  classical
  let φ : Fin 4 → ℝ := fun i ↦ ((Finset.univ.filter (fun j : Fin 4 ↦ z j < z i)).card : ℝ)
  have hmono : ∀ {i k : Fin 4}, z i < z k → φ i < φ k := by
    intro i k hik
    have hsub : Finset.univ.filter (fun j : Fin 4 ↦ z j < z i) ⊆
        Finset.univ.filter (fun j : Fin 4 ↦ z j < z k) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨hj.1, hj.2.trans hik⟩
    have hiA : i ∉ Finset.univ.filter (fun j : Fin 4 ↦ z j < z i) := by
      rw [Finset.mem_filter]; exact fun h ↦ lt_irrefl _ h.2
    have hiB : i ∈ Finset.univ.filter (fun j : Fin 4 ↦ z j < z k) := by
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ i, hik⟩
    have hlt := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hiA (h ▸ hiB)⟩)
    exact Nat.cast_lt.mpr hlt
  have hφ_inj : Function.Injective φ := by
    intro i k hik
    by_contra hne
    rcases lt_or_gt_of_ne (hz.ne hne) with h | h
    · exact (hmono h).ne hik
    · exact (hmono h).ne' hik
  let m4 : MetricSpace (Fin 4) := MetricSpace.induced φ hφ_inj inferInstance
  refine ⟨m4, AngleSpace.isEuclideanCompatibleMetric_iff.mpr fun b a c hba hca ↦ ?_⟩
  simp only [AngleSpace.pullback_angle]
  change dist (φ b) (φ c) ^ 2 = dist (φ a) (φ b) ^ 2 + dist (φ a) (φ c) ^ 2 -
    2 * dist (φ a) (φ b) * dist (φ a) (φ c) *
      Real.cos (lexRealAngleSpace.angle (z b) (z a) (z c))
  by_cases hbc : b = c
  · subst hbc
    rw [(lexRealAngleSpace.isAngleFunction.eq_zero_iff (hz.ne hba) (hz.ne hba)).mpr (Or.inl rfl),
      Real.cos_zero, dist_self]
    ring
  · have hpi_of : lexRealAngleSpace.between (z b) (z a) (z c) →
        lexRealAngleSpace.angle (z b) (z a) (z c) = Real.pi :=
      (lexRealAngleSpace.isAngleFunction.eq_pi_iff (hz.ne hba) (hz.ne hca)).mpr
    have hzero_left : lexRealAngleSpace.between (z a) (z b) (z c) →
        lexRealAngleSpace.angle (z b) (z a) (z c) = 0 := fun h ↦
      (lexRealAngleSpace.isAngleFunction.eq_zero_iff (hz.ne hba) (hz.ne hca)).mpr
        (Or.inr (Or.inl h))
    have hzero_right : lexRealAngleSpace.between (z a) (z c) (z b) →
        lexRealAngleSpace.angle (z b) (z a) (z c) = 0 := fun h ↦
      (lexRealAngleSpace.isAngleFunction.eq_zero_iff (hz.ne hba) (hz.ne hca)).mpr
        (Or.inr (Or.inr h))
    rcases lt_or_gt_of_ne (hz.ne hba) with hba_lt | hab_lt <;>
      rcases lt_or_gt_of_ne (hz.ne hca) with hca_lt | hac_lt <;>
      rcases lt_or_gt_of_ne (hz.ne hbc) with hbc_lt | hcb_lt
    · have ha := hzero_right (lexRealAngleSpace_between _ _ _ |>.mpr (Or.inr ⟨hbc_lt, hca_lt⟩))
      have h1 := hmono hbc_lt; have h2 := hmono hba_lt; have h3 := hmono hca_lt
      rw [ha, Real.cos_zero, Real.dist_eq, Real.dist_eq, Real.dist_eq,
        abs_of_neg (sub_neg.mpr h1), abs_of_pos (sub_pos.mpr h2), abs_of_pos (sub_pos.mpr h3)]
      ring
    · have ha := hzero_left (lexRealAngleSpace_between _ _ _ |>.mpr (Or.inr ⟨hcb_lt, hba_lt⟩))
      have h1 := hmono hcb_lt; have h2 := hmono hba_lt; have h3 := hmono hca_lt
      rw [ha, Real.cos_zero, Real.dist_eq, Real.dist_eq, Real.dist_eq,
        abs_of_pos (sub_pos.mpr h1), abs_of_pos (sub_pos.mpr h2), abs_of_pos (sub_pos.mpr h3)]
      ring
    · have ha := hpi_of (lexRealAngleSpace_between _ _ _ |>.mpr (Or.inl ⟨hba_lt, hac_lt⟩))
      have h1 := hmono hbc_lt; have h2 := hmono hba_lt; have h3 := hmono hac_lt
      rw [ha, Real.cos_pi, Real.dist_eq, Real.dist_eq, Real.dist_eq,
        abs_of_neg (sub_neg.mpr h1), abs_of_pos (sub_pos.mpr h2), abs_of_neg (sub_neg.mpr h3)]
      ring
    · exact absurd (hba_lt.trans (hac_lt.trans hcb_lt)) (lt_irrefl _)
    · exact absurd (hca_lt.trans (hab_lt.trans hbc_lt)) (lt_irrefl _)
    · have ha := hpi_of (lexRealAngleSpace_between _ _ _ |>.mpr (Or.inr ⟨hca_lt, hab_lt⟩))
      have h1 := hmono hcb_lt; have h2 := hmono hab_lt; have h3 := hmono hca_lt
      rw [ha, Real.cos_pi, Real.dist_eq, Real.dist_eq, Real.dist_eq,
        abs_of_pos (sub_pos.mpr h1), abs_of_neg (sub_neg.mpr h2), abs_of_pos (sub_pos.mpr h3)]
      ring
    · have ha := hzero_left (lexRealAngleSpace_between _ _ _ |>.mpr (Or.inl ⟨hab_lt, hbc_lt⟩))
      have h1 := hmono hbc_lt; have h2 := hmono hab_lt; have h3 := hmono hac_lt
      rw [ha, Real.cos_zero, Real.dist_eq, Real.dist_eq, Real.dist_eq,
        abs_of_neg (sub_neg.mpr h1), abs_of_neg (sub_neg.mpr h2), abs_of_neg (sub_neg.mpr h3)]
      ring
    · have ha := hzero_right (lexRealAngleSpace_between _ _ _ |>.mpr (Or.inl ⟨hac_lt, hcb_lt⟩))
      have h1 := hmono hcb_lt; have h2 := hmono hab_lt; have h3 := hmono hac_lt
      rw [ha, Real.cos_zero, Real.dist_eq, Real.dist_eq, Real.dist_eq,
        abs_of_pos (sub_pos.mpr h1), abs_of_neg (sub_neg.mpr h2), abs_of_neg (sub_neg.mpr h3)]
      ring

/-- **Counterexample 2 to literal `v3`  (`manuscript.tex:829`)**:
`lexRealAngleSpace` on `ℝ ×ₗ ℝ` is a trivial angle space satisfying `SatisfiesTheoEnV3Hypothesis`
(every four-point subspace embeds in `ℝ` and every injective quadruple satisfies
`AdjacentAnglesProperty`), yet admits no conformal embedding into `EuclideanSpace ℝ (Fin 2)`. -/
theorem theo_en_v3_trivial_lexReal_counterexample :
    lexRealAngleSpace.IsTrivial ∧
    SatisfiesTheoEnV3Hypothesis lexRealAngleSpace ∧
    ¬ ∃ f : ℝ ×ₗ ℝ → EuclideanSpace ℝ (Fin 2),
      lexRealAngleSpace.IsConformalEmbedding
        (AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))) f := by
  obtain ⟨htriv, _, _, _, _, _, hdet3, _, hnotconf⟩ :=
    lexReal_satisfies_AD_and_cosDet_not_conformal 2 (by decide)
  refine ⟨htriv, ?_, hnotconf⟩
  rw [satisfiesTheoEnV3Hypothesis_iff]
  refine ⟨(exists_euclideanCompatible_fourPointSubtypes_iff_fin4Pullbacks lexRealAngleSpace).mpr
    lexReal_fin4_compatible, fun x hx ↦ ?_⟩
  have h0 := hdet3 x hx
  have hfun : (fun i : Fin 3 ↦ x i.succ) = ![x 1, x 2, x 3] := by
    ext i; fin_cases i <;> rfl
  rw [hfun] at h0
  exact (det_angleCosMatrix_fin3_eq_zero_iff_adjacentAnglesProperty lexRealAngleSpace
    (hx.ne (by decide)) (hx.ne (by decide)) (hx.ne (by decide))).mp h0

/-- **Counterexample 3 to literal `v3`  (`manuscript.tex:829`)**:
there exists a non-trivial three-point angle space on `Fin 3` satisfying
`SatisfiesTheoEnV3Hypothesis` vacuously (as `Fin 3` has neither 4-element subsets nor injective
maps `Fin 4 → Fin 3`), yet admitting no conformal embedding into `EuclideanSpace ℝ (Fin 2)`. -/
theorem theo_en_v3_trigon_vacuous_counterexample :
    ∃ S : Metric.AngleSpace (Fin 3),
      S.IsNonTrivial ∧
      SatisfiesTheoEnV3Hypothesis S ∧
      ¬ ∃ f : Fin 3 → EuclideanSpace ℝ (Fin 2),
        S.IsConformalEmbedding (AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))) f := by
  obtain ⟨S, _, hnt, _, _, _, hnom'⟩ := lemm_nec_lawOfSines_without_ec1_counterexample
  refine ⟨S, hnt, ?_, ?_⟩
  · rw [satisfiesTheoEnV3Hypothesis_iff]
    refine ⟨fun T hT ↦ ?_, fun x hx ↦ ?_⟩
    · have hle : T.ncard ≤ (Set.univ : Set (Fin 3)).ncard :=
        Set.ncard_le_ncard (Set.subset_univ T) Set.finite_univ
      rw [Set.ncard_univ, Nat.card_fin] at hle
      omega
    · have hle := Fintype.card_le_of_injective x hx
      simp only [Fintype.card_fin] at hle
      omega
  · rintro ⟨f, hf⟩
    exact hnom' ⟨_, isEuclideanCompatibleMetric_of_isConformalEmbedding_planar hf⟩

end TheoEnV3Counterexamples

/-! ### Repaired Theorem  (`v3`, `manuscript.tex:829-849, 891`) -/

section RepairedTheoEn

/-- **Four-point-subspace conformal embeddability in `\mathbb E^n` (`manuscript.tex:891`)**:
a non-trivial angle space `S` on a type `X` with at least four distinct points admits a conformal
embedding into `EuclideanSpace ℝ (Fin n)` if and only if every four-element subspace admits a
Euclidean-compatible metric and the angle-cosine determinant conditions hold for `1 ≤ k ≤ n`,
`n + 2`, and `n + 3`. -/
theorem exists_conformalEmbedding_euclideanSpace_iff_of_fourPointSubspaces
    {X : Type*} {S : Metric.AngleSpace X} (hnt : S.IsNonTrivial)
    (h4card : ∃ a b c d : X, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) (n : ℕ) :
    (∃ f : X → EuclideanSpace ℝ (Fin n),
      S.IsConformalEmbedding (AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin n))) f) ↔
      (∀ T : Set X, T.ncard = 4 →
        ∃ mT : MetricSpace T, (S.subtype T).IsEuclideanCompatibleMetric mT) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ n →
        ∀ x : Fin (k + 1) → X, Function.Injective x →
          0 ≤ (angleCosMatrix S (x 0) (fun i : Fin k ↦ x i.succ)).det) ∧
      (∀ x : Fin (n + 2) → X, Function.Injective x →
        (angleCosMatrix S (x 0) (fun i : Fin (n + 1) ↦ x i.succ)).det = 0) ∧
      (∀ x : Fin (n + 3) → X, Function.Injective x →
        (angleCosMatrix S (x 0) (fun i : Fin (n + 2) ↦ x i.succ)).det = 0) := by
  rw [exists_conformalEmbedding_euclideanSpace_iff_of_isNonTrivial hnt n]
  have h1 := (exists_euclideanCompatible_metric_iff_of_isNonTrivial hnt).1
  have h2 := (exists_euclideanCompatible_metric_iff_of_fourPointSubspaces hnt h4card).1
  rw [← h1, h2]

/-- **Repaired planar conformal embedding theorem (, `manuscript.tex:829-849`)**:
a non-trivial angle space `S` on a type `X` with at least four distinct points admits a conformal
embedding into `EuclideanSpace ℝ (Fin 2)` if and only if every four-element subspace admits a
Euclidean-compatible metric, every injective quadruple satisfies `AdjacentAnglesProperty`, and every
injective quintuple has vanishing `4 × 4` angle-cosine determinant. -/
theorem exists_conformalEmbedding_euclideanTwo_iff_of_isNonTrivial
    {X : Type*} {S : Metric.AngleSpace X} (hnt : S.IsNonTrivial)
    (h4card : ∃ a b c d : X, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    (∃ f : X → EuclideanSpace ℝ (Fin 2),
      S.IsConformalEmbedding (AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))) f) ↔
      (∀ T : Set X, T.ncard = 4 →
        ∃ mT : MetricSpace T, (S.subtype T).IsEuclideanCompatibleMetric mT) ∧
      (∀ x : Fin 4 → X, Function.Injective x →
        AdjacentAnglesProperty S (x 0) (x 1) (x 2) (x 3)) ∧
      (∀ x : Fin 5 → X, Function.Injective x →
        (angleCosMatrix S (x 0) (fun i : Fin 4 ↦ x i.succ)).det = 0) := by
  rw [exists_conformalEmbedding_euclideanSpace_iff_of_fourPointSubspaces hnt h4card 2]
  constructor
  · rintro ⟨h4, _, h3, h5⟩
    refine ⟨h4, fun x hx ↦ ?_, h5⟩
    have hdet := h3 x hx
    have hfun : (fun i : Fin 3 ↦ x i.succ) = ![x 1, x 2, x 3] := by
      ext i; fin_cases i <;> rfl
    rw [hfun] at hdet
    exact (det_angleCosMatrix_fin3_eq_zero_iff_adjacentAnglesProperty S
      (hx.ne (by decide)) (hx.ne (by decide)) (hx.ne (by decide))).mp hdet
  · rintro ⟨h4, hadj, h5⟩
    refine ⟨h4, fun k hk1 hk2 x hx ↦ ?_, fun x hx ↦ ?_, h5⟩
    · have hk : k = 1 ∨ k = 2 := by omega
      rcases hk with rfl | rfl
      · exact det_angleCosMatrix_k1_nonneg S hx
      · exact det_angleCosMatrix_k2_nonneg S hx
    · have hfun : (fun i : Fin 3 ↦ x i.succ) = ![x 1, x 2, x 3] := by
        ext i; fin_cases i <;> rfl
      rw [hfun]
      exact (det_angleCosMatrix_fin3_eq_zero_iff_adjacentAnglesProperty S
        (hx.ne (by decide)) (hx.ne (by decide)) (hx.ne (by decide))).mpr (hadj x hx)

/-- **Finite `|X| ≤ 4` planar conformal embedding theorem (,
`manuscript.tex:829-849`)**: for a non-trivial Euclidean angle space `S` on a finite type `X` with
`Fintype.card X ≤ 4`, `S` admits a conformal embedding into `EuclideanSpace ℝ (Fin 2)` if and only
if every four-element subspace admits a Euclidean-compatible metric and every injective quadruple
satisfies `AdjacentAnglesProperty`. -/
theorem exists_conformalEmbedding_euclideanTwo_iff_of_card_le_four
    {X : Type*} [Fintype X] {S : Metric.AngleSpace X}
    (hnt : S.IsNonTrivial) (heuc : S.IsEuclidean) (hcard : Fintype.card X ≤ 4) :
    (∃ f : X → EuclideanSpace ℝ (Fin 2),
      S.IsConformalEmbedding (AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))) f) ↔
      (∀ T : Set X, T.ncard = 4 →
        ∃ mT : MetricSpace T, (S.subtype T).IsEuclideanCompatibleMetric mT) ∧
      (∀ x : Fin 4 → X, Function.Injective x →
        AdjacentAnglesProperty S (x 0) (x 1) (x 2) (x 3)) := by
  classical
  obtain ⟨a, b, c, hab, hbc, hac, _⟩ := (AngleSpace.isNonTrivial_def S).mp hnt
  have hcard_ge3 : 3 ≤ Fintype.card X := by
    have hsub : ({a, b, c} : Finset X).card ≤ Fintype.card X := Finset.card_le_univ _
    have h3 : ({a, b, c} : Finset X).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp [hab, hac, hbc]
    omega
  have hcases : Fintype.card X = 3 ∨ Fintype.card X = 4 := by omega
  rcases hcases with h3 | h4
  · constructor
    · intro _
      refine ⟨fun T hT ↦ ?_, fun x hx ↦ ?_⟩
      · have hle : T.ncard ≤ (Set.univ : Set X).ncard :=
          Set.ncard_le_ncard (Set.subset_univ T) Set.finite_univ
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, h3] at hle
        omega
      · have hle := Fintype.card_le_of_injective x hx
        simp only [Fintype.card_fin] at hle
        omega
    · intro _
      exact exists_conformalEmbedding_trigon_euclideanTwo h3 S heuc
  · let e : Fin 4 ≃ X := (Fintype.equivFinOfCardEq h4).symm
    have h4card : ∃ a b c d : X, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d :=
      ⟨e 0, e 1, e 2, e 3, e.injective.ne (by decide), e.injective.ne (by decide),
        e.injective.ne (by decide), e.injective.ne (by decide), e.injective.ne (by decide),
        e.injective.ne (by decide)⟩
    rw [exists_conformalEmbedding_euclideanTwo_iff_of_isNonTrivial hnt h4card]
    refine ⟨fun ⟨ha, hb, _⟩ ↦ ⟨ha, hb⟩, fun ⟨ha, hb⟩ ↦ ⟨ha, hb, fun x hx ↦ ?_⟩⟩
    have hle := Fintype.card_le_of_injective x hx
    simp only [Fintype.card_fin] at hle
    omega

/-- Non-vacuity joint-hypothesis witness for the repaired planar conformal embedding theorem on
the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
theorem planarConformalEmbedding_witness_euclideanTwo :
    let S := Metric.AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))
    S.IsNonTrivial ∧
    (∃ a b c d : EuclideanSpace ℝ (Fin 2),
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
    SatisfiesTheoEnV3Hypothesis S ∧
    (∀ x : Fin 5 → EuclideanSpace ℝ (Fin 2), Function.Injective x →
      (angleCosMatrix S (x 0) (fun i : Fin 4 ↦ x i.succ)).det = 0) ∧
    (∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      S.IsConformalEmbedding S f) := by
  intro S
  obtain ⟨hnt, h4card, _, _⟩ := fourPointCharacterization_witness_euclideanTwo
  have hconf : ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      S.IsConformalEmbedding S f := ⟨id, AngleSpace.IsConformalEmbedding.refl S⟩
  obtain ⟨h4, hadj, h5⟩ :=
    (exists_conformalEmbedding_euclideanTwo_iff_of_isNonTrivial hnt h4card).mp hconf
  exact ⟨hnt, h4card, satisfiesTheoEnV3Hypothesis_iff.mpr ⟨h4, hadj⟩, h5, hconf⟩

end RepairedTheoEn

/-! ### Section 5: Topological Conjecture 10 Corollary (`manuscript.tex:885-887`) -/

section Conjecture10

/-- **Conjecture 10 topological corollary (`manuscript.tex:885-887`)**: any topological angle space
`S : AngleSpace V` homeomorphic and conformally equivalent to a planar Jordan curve `γ : S¹ ↪ ℝ²`
admits a non-degenerate inscribed square `![a, b, c, d]` with right corner angles `π / 2` and
diagonal angles `∠bac = ∠cad = π / 4` under `Metric.InscribedSquareAngleConjecture`. -/
theorem inscribedSquare_of_homeomorphic_conformal_jordanCurve.{u}
    {V : Type u} [TopologicalSpace V] (S : Metric.AngleSpace V)
    (hconj : Metric.InscribedSquareAngleConjecture.{u})
    (γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2))
    (hγ : Topology.IsEmbedding γ)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ V)
    (hf : ((AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))).pullback
      γ hγ.injective).IsConformalMap S f) :
    ∃ a b c d : V,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      S.IsNonDegeneratePolygon (![a, b, c, d] : Fin 4 → V) ∧
      S.angle a b c = Real.pi / 2 ∧
      S.angle b c d = Real.pi / 2 ∧
      S.angle c d a = Real.pi / 2 ∧
      S.angle d a b = Real.pi / 2 ∧
      S.angle b a c = Real.pi / 4 ∧
      S.angle c a d = Real.pi / 4 := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hpoly,
      habc, hbcd, hcda, hdab, _, _, _, _, hcab, hcad, _, _⟩ :=
    inscribedSquare_of_conformal_jordanCurve.{u} S hconj γ hγ f hf
  exact ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hpoly,
    habc, hbcd, hcda, hdab, (S.isAngleFunction.comm hab.symm hac.symm).trans hcab, hcad⟩

end Conjecture10

end Papers.arxiv_2011_12152

end
