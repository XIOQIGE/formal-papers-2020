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
public import Papers.arxiv_2011_12152.PentagonHexagon
public import Papers.arxiv_2011_12152.EuclideanCompatibility
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Sections 4 and 5: Conformal Embeddability in $\mathbb E^n$ and the Inscribed Square Link

Formalization of Section 4 (, `manuscript.tex:793-852`) and Section 5
(, `manuscript.tex:868-892`) of Prieto-Martínez (`arXiv:2011.12152v3`)
under standard Lean axioms:

1. **Morgan's Theorem (, `manuscript.tex:800–808`) and angle-cosine Gram
   factorization (, `manuscript.tex:811–812`)**:
   `exists_isometry_euclideanSpace_iff`, `angleCosMatrix`, `basepointGramMatrix_eq_angleCosMatrix`,
   and `det_basepointGramMatrix_eq_prod_sq_mul_angleCosMatrix`.
2. **Euclidean conformal embeddability in $\mathbb E^n$ (`manuscript.tex:891`)**:
   `exists_conformalEmbedding_euclideanSpace_iff_of_isEuclideanCompatible` and
   `exists_conformalEmbedding_euclideanSpace_iff_of_isNonTrivial` characterize conformal
   embeddability into `EuclideanSpace ℝ (Fin n)` via nonnegativity of angle-cosine determinants for
   `1 ≤ k ≤ n` and vanishing on both `(n + 2)`-point and `(n + 3)`-point injective
   configurations (with finite specialization
   `exists_conformalEmbedding_euclideanSpace_iff_of_card_le` when `Fintype.card X ≤ n + 2`; see
   `PlanarConformalEmbedding` for the `v3` `n = 2` `AdjacentAnglesProperty` formulation of
   ).
3. **Counterexamples for omitted `(n + 3)`-point and non-triviality conditions (,
   `manuscript.tex:829-835, 891`)**:
   - `theo_en_omitted_n3_counterexample`: a non-trivial 5-point Euclidean angle space
     (`m5AngleSpace`) satisfying compatibility, `(1)` for `k = 1, 2`, and `(2)` on all
     `(n + 2) = 4`-point subsets for `n = 2`, yet admitting no conformal embedding into
     `EuclideanSpace ℝ (Fin 2)`.
   - `lexReal_satisfies_AD_and_cosDet_not_conformal`: for every `n ≥ 1`, `lexRealAngleSpace` on
     `ℝ ×ₗ ℝ` is trivial, satisfies compatibility and all angle-cosine determinant conditions
     `(1)–(2)` (including `(n + 3)`-tuples), yet admits no conformal embedding into
     `EuclideanSpace ℝ (Fin n)`.
4. **Section 5 (, `manuscript.tex:883-887`)**: connects the unit circle
   Jordan curve pullback angle space and `Metric.unitCircleAngleSpace` to
   `Metric.InscribedSquareAngleConjecture` via `inscribedSquare_unitCircle_verified` and
   `inscribedSquare_of_conformal_jordanCurve`.
-/

public section

namespace Papers.arxiv_2011_12152

open Metric
open scoped RealInnerProductSpace Matrix

/-! ### Angle-Cosine Matrix and Basepoint Gram Factorization (,
  `manuscript.tex:812`) -/

section AngleCosMatrix

/-- The $k \times k$ angle-cosine matrix $(\cos \angle(x_i, x_0, x_j))_{i,j}$ at basepoint $x_0$
in an angle space `S` (, `manuscript.tex:812`). -/
@[expose] noncomputable def angleCosMatrix {X : Type*} (S : Metric.AngleSpace X) {k : ℕ}
    (x₀ : X) (x : Fin k → X) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ Real.cos (S.angle (x i) x₀ (x j))

/-- Definitional unfolding of `angleCosMatrix`. -/
theorem angleCosMatrix_def {X : Type*} (S : Metric.AngleSpace X) {k : ℕ}
    (x₀ : X) (x : Fin k → X) :
    angleCosMatrix S x₀ x = Matrix.of fun i j ↦ Real.cos (S.angle (x i) x₀ (x j)) := rfl

/-- Entrywise evaluation of `angleCosMatrix`. -/
@[simp]
theorem angleCosMatrix_apply {X : Type*} (S : Metric.AngleSpace X) {k : ℕ}
    (x₀ : X) (x : Fin k → X) (i j : Fin k) :
    angleCosMatrix S x₀ x i j = Real.cos (S.angle (x i) x₀ (x j)) := rfl

/-- In any Euclidean-compatible metric `m`, the basepoint Gram matrix at `x₀` factors as
`D * angleCosMatrix S x₀ x * D`, where `D = diagonal (fun i ↦ d(x₀, x i))`. -/
theorem basepointGramMatrix_eq_angleCosMatrix {X : Type*} {S : Metric.AngleSpace X}
    {m : MetricSpace X} (hm : S.IsEuclideanCompatibleMetric m)
    {k : ℕ} {x₀ : X} {x : Fin k → X} (hx : ∀ i : Fin k, x i ≠ x₀) :
    @Metric.basepointGramMatrix X m.toPseudoMetricSpace k x₀ x =
      Matrix.diagonal (fun i : Fin k ↦ @dist X m.toDist x₀ (x i)) *
        angleCosMatrix S x₀ x *
        Matrix.diagonal (fun i : Fin k ↦ @dist X m.toDist x₀ (x i)) := by
  ext i j
  simp only [Metric.basepointGramMatrix_apply, Metric.basepointGramEntry_def,
    Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    angleCosMatrix_apply]
  have hcos := (AngleSpace.isEuclideanCompatibleMetric_iff.mp hm) (hx i) (hx j)
  rw [hcos, @dist_comm X m.toPseudoMetricSpace (x i) x₀,
    @dist_comm X m.toPseudoMetricSpace (x j) x₀]
  ring

/-- **Determinant bridge (, `manuscript.tex:812`)**: for any `k`-tuple
avoiding `x₀` in a Euclidean-compatible metric `m`, the basepoint Gram determinant equals
`(∏ i, d(x₀, x i) ^ 2) * det (angleCosMatrix S x₀ x)`. -/
theorem det_basepointGramMatrix_eq_prod_sq_mul_angleCosMatrix {X : Type*}
    {S : Metric.AngleSpace X} {m : MetricSpace X} (hm : S.IsEuclideanCompatibleMetric m)
    {k : ℕ} {x₀ : X} {x : Fin k → X} (hx : ∀ i : Fin k, x i ≠ x₀) :
    (@Metric.basepointGramMatrix X m.toPseudoMetricSpace k x₀ x).det =
      (∏ i : Fin k, @dist X m.toDist x₀ (x i) ^ 2) * (angleCosMatrix S x₀ x).det := by
  rw [basepointGramMatrix_eq_angleCosMatrix hm hx, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal]
  have hprod :
      (∏ i : Fin k, @dist X m.toDist x₀ (x i)) * (angleCosMatrix S x₀ x).det *
        (∏ i : Fin k, @dist X m.toDist x₀ (x i)) =
      ((∏ i : Fin k, @dist X m.toDist x₀ (x i)) *
        (∏ i : Fin k, @dist X m.toDist x₀ (x i))) * (angleCosMatrix S x₀ x).det := by ring
  rw [hprod, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  ring

private lemma prod_dist_sq_pos {X : Type*} {m : MetricSpace X} {k : ℕ} {x₀ : X} {x : Fin k → X}
    (hx : ∀ i : Fin k, x i ≠ x₀) :
    0 < ∏ i : Fin k, @dist X m.toDist x₀ (x i) ^ 2 :=
  Finset.prod_pos fun i _ ↦ sq_pos_of_pos ((@dist_pos X m).mpr (hx i).symm)

end AngleCosMatrix

/-! ### Conformal Embeddability in Euclidean Space (, `manuscript.tex:891`) -/

section ConformalEmbeddingCharacterization

private lemma isConformalEmbedding_of_isometry {X : Type*} {S : Metric.AngleSpace X}
    {m : MetricSpace X} (hm : S.IsEuclideanCompatibleMetric m) {n : ℕ}
    {f : X → EuclideanSpace ℝ (Fin n)}
    (hf : @Isometry X (EuclideanSpace ℝ (Fin n)) m.toPseudoEMetricSpace inferInstance f) :
    S.IsConformalEmbedding (AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin n))) f := by
  let E := EuclideanSpace ℝ (Fin n)
  let SE := AngleSpace.ofInnerProductSpace E
  have hmE : SE.IsEuclideanCompatibleMetric inferInstance :=
    isEuclideanCompatibleMetric_ofInnerProductSpace E
  rw [AngleSpace.isConformalEmbedding_iff]
  refine ⟨hf.injective, fun a b c ↦ ?_, fun a b c hab hcb ↦ ?_⟩
  · have hbm := between_iff_strictBetween_of_isEuclideanCompatible hm a b c
    rw [hbm, AngleSpace.ofInnerProductSpace_between,
      @Metric.strictBetween_iff X m.toDist a b c,
      @Metric.strictBetween_iff E inferInstance (f a) (f b) (f c),
      hf.injective.ne_iff, hf.injective.ne_iff, hf.injective.ne_iff,
      hf.dist_eq a b, hf.dist_eq b c, hf.dist_eq a c]
  · have h1 := (AngleSpace.isEuclideanCompatibleMetric_iff.mp hm) hab hcb
    have h2 := (AngleSpace.isEuclideanCompatibleMetric_iff.mp hmE)
      (hf.injective.ne hab) (hf.injective.ne hcb)
    rw [hf.dist_eq a c, hf.dist_eq b a, hf.dist_eq b c] at h2
    have hba_pos : 0 < @dist X m.toDist b a := (@dist_pos X m).mpr hab.symm
    have hbc_pos : 0 < @dist X m.toDist b c := (@dist_pos X m).mpr hcb.symm
    have hcos_eq : Real.cos (S.angle a b c) = Real.cos (SE.angle (f a) (f b) (f c)) := by
      have hmul : (2 * @dist X m.toDist b a * @dist X m.toDist b c) *
          (Real.cos (S.angle a b c) - Real.cos (SE.angle (f a) (f b) (f c))) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (by positivity))
    exact (Real.injOn_cos
      ⟨S.isAngleFunction.nonneg hab hcb, S.isAngleFunction.le_pi hab hcb⟩
      ⟨SE.isAngleFunction.nonneg (hf.injective.ne hab) (hf.injective.ne hcb),
        SE.isAngleFunction.le_pi (hf.injective.ne hab) (hf.injective.ne hcb)⟩
      hcos_eq).symm

private lemma isEuclideanCompatibleMetric_of_isConformalEmbedding {X : Type*}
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
  rw [hang] at hcos
  exact hcos

private lemma conformalEmbedding_implies_angleCosDet {X : Type*} {S : Metric.AngleSpace X}
    {n : ℕ} {f : X → EuclideanSpace ℝ (Fin n)}
    (hf : S.IsConformalEmbedding (AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin n))) f) :
    (∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∀ x : Fin (k + 1) → X, Function.Injective x →
        0 ≤ (angleCosMatrix S (x 0) (fun i : Fin k ↦ x i.succ)).det) ∧
    (∀ x : Fin (n + 2) → X, Function.Injective x →
      (angleCosMatrix S (x 0) (fun i : Fin (n + 1) ↦ x i.succ)).det = 0) ∧
    (∀ x : Fin (n + 3) → X, Function.Injective x →
      (angleCosMatrix S (x 0) (fun i : Fin (n + 2) ↦ x i.succ)).det = 0) := by
  let mf : MetricSpace X :=
    MetricSpace.induced f (AngleSpace.isConformalEmbedding_iff.mp hf).1 inferInstance
  have hmf : S.IsEuclideanCompatibleMetric mf :=
    isEuclideanCompatibleMetric_of_isConformalEmbedding hf
  have hiso : @Isometry X (EuclideanSpace ℝ (Fin n)) mf.toPseudoEMetricSpace inferInstance f :=
    @Isometry.of_dist_eq X (EuclideanSpace ℝ (Fin n)) mf.toPseudoMetricSpace inferInstance f
      fun _ _ ↦ rfl
  obtain ⟨hflat, hdim₁, hdim₂⟩ :=
    (@Metric.exists_isometry_euclideanSpace_iff X mf n).mp ⟨f, hiso⟩
  refine ⟨fun k hk1 hkn x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hne : ∀ i : Fin k, x i.succ ≠ x 0 := fun i ↦ hx.ne (Fin.succ_ne_zero i)
    have h0 := (@Metric.isKFlat_iff X mf k).mp (hflat k hk1 hkn) x
    rw [det_basepointGramMatrix_eq_prod_sq_mul_angleCosMatrix hmf hne] at h0
    exact nonneg_of_mul_nonneg_right h0 (@prod_dist_sq_pos X mf k (x 0) _ hne)
  · have hne : ∀ i : Fin (n + 1), x i.succ ≠ x 0 := fun i ↦ hx.ne (Fin.succ_ne_zero i)
    have h0 := (@Metric.hasEuclideanDimensionAtMost_iff X mf n).mp hdim₁ x
    rw [det_basepointGramMatrix_eq_prod_sq_mul_angleCosMatrix hmf hne] at h0
    exact (mul_eq_zero.mp h0).resolve_left (@prod_dist_sq_pos X mf (n + 1) (x 0) _ hne).ne'
  · have hne : ∀ i : Fin (n + 2), x i.succ ≠ x 0 := fun i ↦ hx.ne (Fin.succ_ne_zero i)
    have h0 := (@Metric.hasEuclideanDimensionAtMost_iff X mf (n + 1)).mp hdim₂ x
    rw [det_basepointGramMatrix_eq_prod_sq_mul_angleCosMatrix hmf hne] at h0
    exact (mul_eq_zero.mp h0).resolve_left (@prod_dist_sq_pos X mf (n + 2) (x 0) _ hne).ne'

/-- **Morgan's Theorem (Theorem 8, , `manuscript.tex:800–808`)**: a metric
space `X` admits an isometric embedding into `EuclideanSpace ℝ (Fin n)` if and only if it is
`k`-flat for all `1 ≤ k ≤ n` (`Metric.IsKFlat`) and has Euclidean dimension at most `n`
(`Metric.HasEuclideanDimensionAtMost`). -/
theorem exists_isometry_euclideanSpace_iff {X : Type*} [MetricSpace X] (n : ℕ) :
    (∃ f : X → EuclideanSpace ℝ (Fin n), Isometry f) ↔
      (∀ k : ℕ, 1 ≤ k → k ≤ n → Metric.IsKFlat X k) ∧
        Metric.HasEuclideanDimensionAtMost X n ∧
        Metric.HasEuclideanDimensionAtMost X (n + 1) :=
  Metric.exists_isometry_euclideanSpace_iff n

/-- **Conformal embeddability criterion given a compatible metric (,
`manuscript.tex:891`)**: an angle space `S` admitting a Euclidean-compatible metric `m` embeds
conformally into `EuclideanSpace ℝ (Fin n)` if and only if all injective `(k + 1)`-point
angle-cosine matrices (`1 ≤ k ≤ n`) have nonnegative determinant and all injective `(n + 2)`-point
and `(n + 3)`-point angle-cosine matrices have vanishing determinant. -/
theorem exists_conformalEmbedding_euclideanSpace_iff_of_isEuclideanCompatible {X : Type*}
    {S : Metric.AngleSpace X} {m : MetricSpace X} (hm : S.IsEuclideanCompatibleMetric m)
    (n : ℕ) :
    (∃ f : X → EuclideanSpace ℝ (Fin n),
      S.IsConformalEmbedding (AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin n))) f) ↔
      (∀ k : ℕ, 1 ≤ k → k ≤ n →
        ∀ x : Fin (k + 1) → X, Function.Injective x →
          0 ≤ (angleCosMatrix S (x 0) (fun i : Fin k ↦ x i.succ)).det) ∧
      (∀ x : Fin (n + 2) → X, Function.Injective x →
        (angleCosMatrix S (x 0) (fun i : Fin (n + 1) ↦ x i.succ)).det = 0) ∧
      (∀ x : Fin (n + 3) → X, Function.Injective x →
        (angleCosMatrix S (x 0) (fun i : Fin (n + 2) ↦ x i.succ)).det = 0) := by
  constructor
  · rintro ⟨f, hf⟩
    exact conformalEmbedding_implies_angleCosDet hf
  · rintro ⟨h1, h2a, h2b⟩
    have hflat : ∀ k : ℕ, 1 ≤ k → k ≤ n → @Metric.IsKFlat X m k := by
      intro k hk1 hkn
      refine @Metric.isKFlat_of_injective X m k fun x hx ↦ ?_
      have hne : ∀ i : Fin k, x i.succ ≠ x 0 := fun i ↦ hx.ne (Fin.succ_ne_zero i)
      rw [det_basepointGramMatrix_eq_prod_sq_mul_angleCosMatrix hm hne]
      exact mul_nonneg (@prod_dist_sq_pos X m k (x 0) _ hne).le (h1 k hk1 hkn x hx)
    have hdim₁ : @Metric.HasEuclideanDimensionAtMost X m n := by
      refine @Metric.hasEuclideanDimensionAtMost_of_injective X m n fun x hx ↦ ?_
      have hne : ∀ i : Fin (n + 1), x i.succ ≠ x 0 := fun i ↦ hx.ne (Fin.succ_ne_zero i)
      rw [det_basepointGramMatrix_eq_prod_sq_mul_angleCosMatrix hm hne, h2a x hx, mul_zero]
    have hdim₂ : @Metric.HasEuclideanDimensionAtMost X m (n + 1) := by
      refine @Metric.hasEuclideanDimensionAtMost_of_injective X m (n + 1) fun x hx ↦ ?_
      have hne : ∀ i : Fin (n + 2), x i.succ ≠ x 0 := fun i ↦ hx.ne (Fin.succ_ne_zero i)
      rw [det_basepointGramMatrix_eq_prod_sq_mul_angleCosMatrix hm hne, h2b x hx, mul_zero]
    obtain ⟨f, hf⟩ :=
      (@Metric.exists_isometry_euclideanSpace_iff X m n).mpr ⟨hflat, hdim₁, hdim₂⟩
    exact ⟨f, isConformalEmbedding_of_isometry hm hf⟩

/-- **Finite specialization (`|X| ≤ n + 2`)**: when `Fintype.card X ≤ n + 2`, no injective
`(n + 3)`-tuples exist in `X`, so the `(n + 2)`-tuple determinant condition alone suffices. -/
theorem exists_conformalEmbedding_euclideanSpace_iff_of_card_le {X : Type*} [Fintype X]
    {S : Metric.AngleSpace X} {m : MetricSpace X} (hm : S.IsEuclideanCompatibleMetric m)
    {n : ℕ} (hcard : Fintype.card X ≤ n + 2) :
    (∃ f : X → EuclideanSpace ℝ (Fin n),
      S.IsConformalEmbedding (AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin n))) f) ↔
      (∀ k : ℕ, 1 ≤ k → k ≤ n →
        ∀ x : Fin (k + 1) → X, Function.Injective x →
          0 ≤ (angleCosMatrix S (x 0) (fun i : Fin k ↦ x i.succ)).det) ∧
      (∀ x : Fin (n + 2) → X, Function.Injective x →
        (angleCosMatrix S (x 0) (fun i : Fin (n + 1) ↦ x i.succ)).det = 0) := by
  rw [exists_conformalEmbedding_euclideanSpace_iff_of_isEuclideanCompatible hm n]
  refine ⟨fun ⟨h1, h2a, _⟩ ↦ ⟨h1, h2a⟩, fun ⟨h1, h2a⟩ ↦ ⟨h1, h2a, fun x hx ↦ ?_⟩⟩
  have hle := Fintype.card_le_of_injective x hx
  simp only [Fintype.card_fin] at hle
  omega

/-- **Solution to Problem  (`n = 2`) and `\mathbb E^n` generalization
(, `manuscript.tex:829, 891`, repaired)**: a **non-trivial** angle space `S` admits
a conformal embedding into `EuclideanSpace ℝ (Fin n)` if and only if it satisfies compatibility
together with the angle-cosine determinant conditions `(1)` and `(2)` (for both `(n + 2)`-point
and `(n + 3)`-point subsets). -/
theorem exists_conformalEmbedding_euclideanSpace_iff_of_isNonTrivial {X : Type*}
    {S : Metric.AngleSpace X} (hnt : S.IsNonTrivial) (n : ℕ) :
    (∃ f : X → EuclideanSpace ℝ (Fin n),
      S.IsConformalEmbedding (AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin n))) f) ↔
      (S.IsEuclidean ∧
       SatisfiesSecondAxiomOfCollinearity S ∧
       SatisfiesTetragonMetrizability S ∧
       SatisfiesGlobalCompatibility S) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ n →
        ∀ x : Fin (k + 1) → X, Function.Injective x →
          0 ≤ (angleCosMatrix S (x 0) (fun i : Fin k ↦ x i.succ)).det) ∧
      (∀ x : Fin (n + 2) → X, Function.Injective x →
        (angleCosMatrix S (x 0) (fun i : Fin (n + 1) ↦ x i.succ)).det = 0) ∧
      (∀ x : Fin (n + 3) → X, Function.Injective x →
        (angleCosMatrix S (x 0) (fun i : Fin (n + 2) ↦ x i.succ)).det = 0) := by
  constructor
  · rintro ⟨f, hf⟩
    have hmf := isEuclideanCompatibleMetric_of_isConformalEmbedding hf
    have hAD := ((exists_euclideanCompatible_metric_iff_of_isNonTrivial hnt).1).mp ⟨_, hmf⟩
    exact ⟨hAD, conformalEmbedding_implies_angleCosDet hf⟩
  · rintro ⟨hAD, hdet⟩
    obtain ⟨m, hm⟩ := ((exists_euclideanCompatible_metric_iff_of_isNonTrivial hnt).1).mpr hAD
    exact (exists_conformalEmbedding_euclideanSpace_iff_of_isEuclideanCompatible hm n).mpr hdet

end ConformalEmbeddingCharacterization

/-! ### Counterexamples for Omitted `(n + 3)`-Point and Non-Triviality Conditions -/

section Counterexamples

private noncomputable def m5Dist (i j : Fin 5) : ℝ :=
  if i = j then 0
  else if 2 ≤ i.val ∧ 2 ≤ j.val then Real.sqrt 3
  else 1

private lemma m5Dist_nonneg (i j : Fin 5) : 0 ≤ m5Dist i j := by
  dsimp only [m5Dist]
  split_ifs <;> positivity

private lemma m5Dist_ge_one {i j : Fin 5} (hij : i ≠ j) : 1 ≤ m5Dist i j := by
  dsimp only [m5Dist]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hij)]
  split_ifs
  · exact Real.one_le_sqrt.mpr (by norm_num)
  · exact le_rfl

private lemma m5Dist_le_sqrt3 (i j : Fin 5) : m5Dist i j ≤ Real.sqrt 3 := by
  dsimp only [m5Dist]
  split_ifs
  · positivity
  · exact le_rfl
  · exact Real.one_le_sqrt.mpr (by norm_num)

private lemma m5Dist_comm (i j : Fin 5) : m5Dist i j = m5Dist j i := by
  dsimp only [m5Dist]
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hij),
      ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hij))]
    by_cases h2 : 2 ≤ i.val ∧ 2 ≤ j.val
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2),
        ite_eq_left_of_eq_true _ _ (eq_true ⟨h2.2, h2.1⟩)]
    · have h2' : ¬ (2 ≤ j.val ∧ 2 ≤ i.val) := fun h ↦ h2 ⟨h.2, h.1⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false h2),
        ite_eq_right_of_eq_false _ _ (eq_false h2')]

@[instance_reducible] private noncomputable def m5Metric : MetricSpace (Fin 5) where
  dist := m5Dist
  dist_self i := by simp [m5Dist]
  dist_comm := m5Dist_comm
  dist_triangle x y z := by
    by_cases hxy : x = y
    · subst hxy; simp [m5Dist]
    by_cases hyz : y = z
    · subst hyz; simp [m5Dist]
    by_cases hxz : x = z
    · subst hxz; simp only [m5Dist, ↓reduceIte]
      exact add_nonneg (m5Dist_nonneg _ _) (m5Dist_nonneg _ _)
    have h1 := m5Dist_ge_one hxy
    have h2 := m5Dist_ge_one hyz
    have h3 := m5Dist_le_sqrt3 x z
    have hlt : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  eq_of_dist_eq_zero {x y} h := by
    by_contra hxy
    have h1 := m5Dist_ge_one hxy
    change m5Dist x y = 0 at h
    linarith

private lemma not_strictBetween_m5Metric (x y z : Fin 5) :
    ¬ @Metric.StrictBetween (Fin 5) m5Metric.toDist x y z := by
  intro h
  rw [@Metric.strictBetween_iff (Fin 5) m5Metric.toDist] at h
  rcases h with ⟨hxy, hyz, _, hd⟩
  have h1 := m5Dist_ge_one hxy
  have h2 := m5Dist_ge_one hyz
  have h3 := m5Dist_le_sqrt3 x z
  have hlt : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  change m5Dist x y + m5Dist y z = m5Dist x z at hd
  linarith

private noncomputable def m5AngleSpace : Metric.AngleSpace (Fin 5) :=
  @AngleSpace.ofMetricSpace (Fin 5) m5Metric
    (fun _ b c d _ hbcd ↦ absurd hbcd (not_strictBetween_m5Metric b c d))

private noncomputable def m5SubEmb (w i : Fin 5) : EuclideanSpace ℝ (Fin 2) :=
  ![ ![e2Pt 0 0, e2Pt 0 0, e2Pt 1 0, e2Pt (-1 / 2) (Real.sqrt 3 / 2),
        e2Pt (-1 / 2) (-Real.sqrt 3 / 2)],
     ![e2Pt 0 0, e2Pt 0 0, e2Pt 1 0, e2Pt (-1 / 2) (Real.sqrt 3 / 2),
        e2Pt (-1 / 2) (-Real.sqrt 3 / 2)],
     ![e2Pt 0 (-1 / 2), e2Pt 0 (1 / 2), e2Pt 0 0, e2Pt (Real.sqrt 3 / 2) 0,
        e2Pt (-Real.sqrt 3 / 2) 0],
     ![e2Pt 0 (-1 / 2), e2Pt 0 (1 / 2), e2Pt (Real.sqrt 3 / 2) 0, e2Pt 0 0,
        e2Pt (-Real.sqrt 3 / 2) 0],
     ![e2Pt 0 (-1 / 2), e2Pt 0 (1 / 2), e2Pt (Real.sqrt 3 / 2) 0, e2Pt (-Real.sqrt 3 / 2) 0,
        e2Pt 0 0] ] w i

private lemma e2Pt_dist_zero_one : dist (e2Pt 0 0) (e2Pt 1 0) = 1 := by
  rw [e2Pt_dist]; norm_num

private lemma e2Pt_dist_zero_w3 (s : ℝ) (hs : s = 1 ∨ s = -1) :
    dist (e2Pt 0 0) (e2Pt (-1 / 2) (s * (Real.sqrt 3 / 2))) = 1 := by
  rw [e2Pt_dist]
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsq : (0 - (-1 / 2 : ℝ)) ^ 2 + (0 - s * (Real.sqrt 3 / 2)) ^ 2 = 1 := by
    calc (0 - (-1 / 2 : ℝ)) ^ 2 + (0 - s * (Real.sqrt 3 / 2)) ^ 2
        = 1 / 4 + s ^ 2 * (Real.sqrt 3 ^ 2 / 4) := by ring
      _ = 1 := by rw [hs2, Real.sq_sqrt (by norm_num)]; norm_num
  rw [hsq, Real.sqrt_one]

private lemma e2Pt_dist_one_w3 (s : ℝ) (hs : s = 1 ∨ s = -1) :
    dist (e2Pt 1 0) (e2Pt (-1 / 2) (s * (Real.sqrt 3 / 2))) = Real.sqrt 3 := by
  rw [e2Pt_dist]
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsq : (1 - (-1 / 2 : ℝ)) ^ 2 + (0 - s * (Real.sqrt 3 / 2)) ^ 2 = 3 := by
    calc (1 - (-1 / 2 : ℝ)) ^ 2 + (0 - s * (Real.sqrt 3 / 2)) ^ 2
        = 9 / 4 + s ^ 2 * (Real.sqrt 3 ^ 2 / 4) := by ring
      _ = 3 := by rw [hs2, Real.sq_sqrt (by norm_num)]; norm_num
  rw [hsq]

private lemma e2Pt_dist_w3_w4 :
    dist (e2Pt (-1 / 2) (Real.sqrt 3 / 2)) (e2Pt (-1 / 2) (-Real.sqrt 3 / 2)) = Real.sqrt 3 := by
  rw [e2Pt_dist]
  have hsq : (-1 / 2 - (-1 / 2 : ℝ)) ^ 2 + (Real.sqrt 3 / 2 - -Real.sqrt 3 / 2) ^ 2 =
      Real.sqrt 3 ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by positivity)]

private lemma e2Pt_dist_y_half : dist (e2Pt 0 (-1 / 2)) (e2Pt 0 (1 / 2)) = 1 := by
  rw [e2Pt_dist]; norm_num

private lemma e2Pt_dist_y_half_x_sqrt3 (s t : ℝ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    dist (e2Pt 0 (s * (1 / 2))) (e2Pt (t * (Real.sqrt 3 / 2)) 0) = 1 := by
  rw [e2Pt_dist]
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have ht2 : t ^ 2 = 1 := by rcases ht with rfl | rfl <;> norm_num
  have hsq : (0 - t * (Real.sqrt 3 / 2)) ^ 2 + (s * (1 / 2) - 0) ^ 2 = 1 := by
    calc (0 - t * (Real.sqrt 3 / 2)) ^ 2 + (s * (1 / 2) - 0) ^ 2
        = t ^ 2 * (Real.sqrt 3 ^ 2 / 4) + s ^ 2 * (1 / 4) := by ring
      _ = 1 := by rw [ht2, hs2, Real.sq_sqrt (by norm_num)]; norm_num
  rw [hsq, Real.sqrt_one]

private lemma e2Pt_dist_x_sqrt3_symm :
    dist (e2Pt (Real.sqrt 3 / 2) 0) (e2Pt (-Real.sqrt 3 / 2) 0) = Real.sqrt 3 := by
  rw [e2Pt_dist]
  have hsq : (Real.sqrt 3 / 2 - -Real.sqrt 3 / 2) ^ 2 + (0 - 0 : ℝ) ^ 2 = Real.sqrt 3 ^ 2 := by
    ring
  rw [hsq, Real.sqrt_sq (by positivity)]

private lemma e2Pt_dist_zero_w3_pos :
    dist (e2Pt 0 0) (e2Pt (-1 / 2) (Real.sqrt 3 / 2)) = 1 := by
  simpa using e2Pt_dist_zero_w3 1 (Or.inl rfl)

private lemma e2Pt_dist_zero_w3_neg :
    dist (e2Pt 0 0) (e2Pt (-1 / 2) (-Real.sqrt 3 / 2)) = 1 := by
  simpa [neg_div] using e2Pt_dist_zero_w3 (-1) (Or.inr rfl)

private lemma e2Pt_dist_one_w3_pos :
    dist (e2Pt 1 0) (e2Pt (-1 / 2) (Real.sqrt 3 / 2)) = Real.sqrt 3 := by
  simpa using e2Pt_dist_one_w3 1 (Or.inl rfl)

private lemma e2Pt_dist_one_w3_neg :
    dist (e2Pt 1 0) (e2Pt (-1 / 2) (-Real.sqrt 3 / 2)) = Real.sqrt 3 := by
  simpa [neg_div] using e2Pt_dist_one_w3 (-1) (Or.inr rfl)

private lemma e2Pt_dist_y_pos_x_pos :
    dist (e2Pt 0 (1 / 2)) (e2Pt (Real.sqrt 3 / 2) 0) = 1 := by
  simpa using e2Pt_dist_y_half_x_sqrt3 1 1 (Or.inl rfl) (Or.inl rfl)

private lemma e2Pt_dist_y_pos_x_neg :
    dist (e2Pt 0 (1 / 2)) (e2Pt (-Real.sqrt 3 / 2) 0) = 1 := by
  simpa [neg_div] using e2Pt_dist_y_half_x_sqrt3 1 (-1) (Or.inl rfl) (Or.inr rfl)

private lemma e2Pt_dist_y_neg_x_pos :
    dist (e2Pt 0 (-1 / 2)) (e2Pt (Real.sqrt 3 / 2) 0) = 1 := by
  simpa [neg_div] using e2Pt_dist_y_half_x_sqrt3 (-1) 1 (Or.inr rfl) (Or.inl rfl)

private lemma e2Pt_dist_y_neg_x_neg :
    dist (e2Pt 0 (-1 / 2)) (e2Pt (-Real.sqrt 3 / 2) 0) = 1 := by
  simpa [neg_div] using e2Pt_dist_y_half_x_sqrt3 (-1) (-1) (Or.inr rfl) (Or.inr rfl)

private lemma m5Dist_eq_one_of_lt {a b : Fin 5} (hab : a < b) (ha : a.val < 2) :
    m5Dist a b = 1 := by
  dsimp only [m5Dist]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hab.ne),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

private lemma m5Dist_eq_sqrt3_of_lt {a b : Fin 5} (hab : a < b) (ha : 2 ≤ a.val) :
    m5Dist a b = Real.sqrt 3 := by
  dsimp only [m5Dist]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hab.ne),
    ite_eq_left_of_eq_true _ _ (eq_true ⟨ha, by omega⟩)]

private lemma m5SubEmb_dist_lt {w a b : Fin 5} (haw : a ≠ w) (hbw : b ≠ w) (hab : a < b) :
    dist (m5SubEmb w a) (m5SubEmb w b) = m5Dist a b := by
  fin_cases w <;> fin_cases a <;> fin_cases b <;>
    (dsimp only;
     first
     | exact absurd rfl haw
     | exact absurd rfl hbw
     | exact absurd hab (by decide)
     | ((first
         | rw [m5Dist_eq_one_of_lt hab (by decide)]
         | rw [m5Dist_eq_sqrt3_of_lt hab (by decide)]);
        first
        | exact e2Pt_dist_zero_one
        | exact e2Pt_dist_zero_w3_pos
        | exact e2Pt_dist_zero_w3_neg
        | exact e2Pt_dist_one_w3_pos
        | exact e2Pt_dist_one_w3_neg
        | exact e2Pt_dist_w3_w4
        | exact e2Pt_dist_y_half
        | exact e2Pt_dist_y_pos_x_pos
        | exact e2Pt_dist_y_pos_x_neg
        | exact e2Pt_dist_y_neg_x_pos
        | exact e2Pt_dist_y_neg_x_neg
        | exact e2Pt_dist_x_sqrt3_symm))

private lemma m5SubEmb_dist_eq (w a b : Fin 5) (haw : a ≠ w) (hbw : b ≠ w) :
    dist (m5SubEmb w a) (m5SubEmb w b) = @dist (Fin 5) m5Metric.toDist a b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact m5SubEmb_dist_lt haw hbw hab
  · simp only [dist_self]
  · rw [dist_comm, @dist_comm (Fin 5) m5Metric.toPseudoMetricSpace a b]
    exact m5SubEmb_dist_lt hbw haw hba

/-- **Counterexample (omission of 5-point / `(n + 3)`-point subsets in ,
`manuscript.tex:829-835, 891`)**: for `n = 2`, the non-trivial 5-point Euclidean angle space
`m5AngleSpace` satisfies compatibility, `(1)` for `1 ≤ k ≤ 2`, and `(2)` for all 4-point subsets,
yet admits no conformal embedding into `EuclideanSpace ℝ (Fin 2)`. -/
theorem theo_en_omitted_n3_counterexample :
    ∃ S : Metric.AngleSpace (Fin 5),
      S.IsNonTrivial ∧
      S.IsEuclidean ∧
      SatisfiesSecondAxiomOfCollinearity S ∧
      SatisfiesTetragonMetrizability S ∧
      SatisfiesGlobalCompatibility S ∧
      (∃ m : MetricSpace (Fin 5), S.IsEuclideanCompatibleMetric m) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 2 →
        ∀ x : Fin (k + 1) → Fin 5, Function.Injective x →
          0 ≤ (angleCosMatrix S (x 0) (fun i : Fin k ↦ x i.succ)).det) ∧
      (∀ x : Fin 4 → Fin 5, Function.Injective x →
        (angleCosMatrix S (x 0) (fun i : Fin 3 ↦ x i.succ)).det = 0) ∧
      ¬ ∃ f : Fin 5 → EuclideanSpace ℝ (Fin 2),
        S.IsConformalEmbedding (AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))) f := by
  have hm5_compat : m5AngleSpace.IsEuclideanCompatibleMetric m5Metric :=
    @isEuclideanCompatibleMetric_ofMetricSpace (Fin 5) m5Metric
      (fun _ b c d _ hbcd ↦ absurd hbcd (not_strictBetween_m5Metric b c d))
  have hm5_nontriv : m5AngleSpace.IsNonTrivial := by
    rw [AngleSpace.isNonTrivial_def]
    refine ⟨0, 1, 2, by decide, by decide, by decide, fun hc ↦ ?_⟩
    rw [AngleSpace.collinear_iff] at hc
    simp only [m5AngleSpace, AngleSpace.ofMetricSpace_between] at hc
    rcases hc with h | h | h <;> exact not_strictBetween_m5Metric _ _ _ h
  have sub_gram_eq : ∀ {r : ℕ} (hr : r ≤ 3) (x : Fin (r + 1) → Fin 5),
      ∃ w : Fin 5,
        @Metric.basepointGramMatrix (Fin 5) m5Metric.toPseudoMetricSpace r (x 0)
          (fun i ↦ x i.succ) =
        Matrix.gram ℝ (fun i : Fin r ↦ m5SubEmb w (x i.succ) - m5SubEmb w (x 0)) := by
    intro r hr x
    have hex_w : ∃ w : Fin 5, ∀ t : Fin (r + 1), x t ≠ w := by
      by_contra h
      push Not at h
      have hsurj : Function.Surjective x := fun w ↦ h w
      have hle := Fintype.card_le_of_surjective x hsurj
      simp only [Fintype.card_fin] at hle
      omega
    obtain ⟨w, hw⟩ := hex_w
    refine ⟨w, ?_⟩
    ext i j
    simp only [Metric.basepointGramMatrix_apply, Metric.basepointGramEntry_def,
      Matrix.gram_apply]
    have d0i : @dist (Fin 5) m5Metric.toDist (x i.succ) (x 0) =
        dist (m5SubEmb w (x i.succ)) (m5SubEmb w (x 0)) :=
      (m5SubEmb_dist_eq w (x i.succ) (x 0) (hw i.succ) (hw 0)).symm
    have d0j : @dist (Fin 5) m5Metric.toDist (x j.succ) (x 0) =
        dist (m5SubEmb w (x j.succ)) (m5SubEmb w (x 0)) :=
      (m5SubEmb_dist_eq w (x j.succ) (x 0) (hw j.succ) (hw 0)).symm
    have dij : @dist (Fin 5) m5Metric.toDist (x i.succ) (x j.succ) =
        dist (m5SubEmb w (x i.succ)) (m5SubEmb w (x j.succ)) :=
      (m5SubEmb_dist_eq w (x i.succ) (x j.succ) (hw i.succ) (hw j.succ)).symm
    rw [d0i, d0j, dij, dist_eq_norm, dist_eq_norm, dist_eq_norm,
      (show m5SubEmb w (x i.succ) - m5SubEmb w (x j.succ) =
        (m5SubEmb w (x i.succ) - m5SubEmb w (x 0)) -
          (m5SubEmb w (x j.succ) - m5SubEmb w (x 0)) by abel),
      norm_sub_sq_real (m5SubEmb w (x i.succ) - m5SubEmb w (x 0))
        (m5SubEmb w (x j.succ) - m5SubEmb w (x 0))]
    ring
  refine ⟨m5AngleSpace, hm5_nontriv,
    isEuclidean_of_isEuclideanCompatible hm5_compat,
    satisfiesSecondAxiomOfCollinearity_of_isEuclideanCompatible hm5_compat,
    satisfiesTetragonMetrizability_of_isEuclideanCompatible hm5_compat,
    satisfiesGlobalCompatibilityII_of_isEuclideanCompatible hm5_compat,
    ⟨m5Metric, hm5_compat⟩, ?_, ?_, ?_⟩
  · intro k hk1 hk2 x hx
    obtain ⟨w, hgram⟩ := sub_gram_eq (by omega) x
    have hdet : 0 ≤
        (@Metric.basepointGramMatrix (Fin 5) m5Metric.toPseudoMetricSpace k (x 0)
          (fun i ↦ x i.succ)).det := by
      rw [hgram]
      exact Matrix.PosSemidef.det_nonneg (Matrix.posSemidef_gram ℝ _)
    have hne : ∀ i : Fin k, x i.succ ≠ x 0 := fun i ↦ hx.ne (Fin.succ_ne_zero i)
    rw [det_basepointGramMatrix_eq_prod_sq_mul_angleCosMatrix hm5_compat hne] at hdet
    exact nonneg_of_mul_nonneg_right hdet (@prod_dist_sq_pos (Fin 5) m5Metric k (x 0) _ hne)
  · intro x hx
    obtain ⟨w, hgram⟩ := sub_gram_eq le_rfl x
    have hdet :
        (@Metric.basepointGramMatrix (Fin 5) m5Metric.toPseudoMetricSpace 3 (x 0)
          (fun i ↦ x i.succ)).det = 0 := by
      rw [hgram]
      by_contra hne0
      have hli := Matrix.det_gram_ne_zero_iff_linearIndependent.mp hne0
      have hcard := hli.fintype_card_le_finrank
      simp only [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard
      omega
    have hne : ∀ i : Fin 3, x i.succ ≠ x 0 := fun i ↦ hx.ne (Fin.succ_ne_zero i)
    rw [det_basepointGramMatrix_eq_prod_sq_mul_angleCosMatrix hm5_compat hne] at hdet
    exact (mul_eq_zero.mp hdet).resolve_left (@prod_dist_sq_pos (Fin 5) m5Metric 3 (x 0) _ hne).ne'
  · rintro ⟨f, hf⟩
    let mf : MetricSpace (Fin 5) :=
      MetricSpace.induced f (AngleSpace.isConformalEmbedding_iff.mp hf).1 inferInstance
    have hmf : m5AngleSpace.IsEuclideanCompatibleMetric mf :=
      isEuclideanCompatibleMetric_of_isConformalEmbedding hf
    obtain ⟨c, hc_pos, hscale⟩ :=
      (exists_euclideanCompatible_metric_iff_of_isNonTrivial hm5_nontriv).2 m5Metric mf
        hm5_compat hmf
    let g : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun i ↦ c⁻¹ • (f i - f 0)
    have hg_dist : ∀ i j : Fin 5, dist (g i) (g j) = m5Dist i j := fun i j ↦ by
      rw [dist_eq_norm,
        (show g i - g j = c⁻¹ • (f i - f j) by simp only [g, ← smul_sub, sub_sub_sub_cancel_right]),
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), ← dist_eq_norm]
      have h := hscale i j
      change dist (f i) (f j) = c * m5Dist i j at h
      rw [h, inv_mul_cancel_left₀ hc_pos.ne']
    have hg0 : g 0 = 0 := by simp [g]
    have hg_norm_sq : ∀ i : Fin 5, i ≠ 0 → ‖g i‖ ^ 2 = 1 := fun i hi ↦ by
      have h := hg_dist i 0
      rw [hg0, dist_zero_right] at h
      have hm_val : m5Dist i 0 = 1 := by fin_cases i <;> simp_all [m5Dist]
      rw [h, hm_val, one_pow]
    have hg_inner : ∀ i j : Fin 5, 2 ≤ i.val → 2 ≤ j.val → i ≠ j → ⟪g i, g j⟫ = -1 / 2 := by
      intro i j hi hj hij
      have hdist := hg_dist i j
      have hm_val : m5Dist i j = Real.sqrt 3 := by
        dsimp only [m5Dist]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hij),
          ite_eq_left_of_eq_true _ _ (eq_true ⟨hi, hj⟩)]
      rw [dist_eq_norm, hm_val] at hdist
      have hsq : ‖g i - g j‖ ^ 2 = 3 := by rw [hdist, Real.sq_sqrt (by norm_num)]
      rw [norm_sub_sq_real, hg_norm_sq i (by omega), hg_norm_sq j (by omega)] at hsq
      linarith
    have hg_sum_zero : g 2 + g 3 + g 4 = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right,
        real_inner_self_eq_norm_sq (g 2), real_inner_self_eq_norm_sq (g 3),
        real_inner_self_eq_norm_sq (g 4),
        hg_norm_sq 2 (by decide), hg_norm_sq 3 (by decide), hg_norm_sq 4 (by decide),
        hg_inner 2 3 (by decide) (by decide) (by decide),
        hg_inner 3 2 (by decide) (by decide) (by decide),
        hg_inner 2 4 (by decide) (by decide) (by decide),
        hg_inner 4 2 (by decide) (by decide) (by decide),
        hg_inner 3 4 (by decide) (by decide) (by decide),
        hg_inner 4 3 (by decide) (by decide) (by decide)]
      norm_num
    have hg_inner1 : ∀ i : Fin 5, 2 ≤ i.val → ⟪g i, g 1⟫ = 1 / 2 := by
      intro i hi
      have hdist := hg_dist i 1
      have hm_val : m5Dist i 1 = 1 := by
        dsimp only [m5Dist]
        have hi1 : i ≠ 1 := by omega
        have hnot : ¬ (2 ≤ i.val ∧ 2 ≤ (1 : Fin 5).val) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hi1),
          ite_eq_right_of_eq_false _ _ (eq_false hnot)]
      rw [dist_eq_norm, hm_val] at hdist
      have hsq : ‖g i - g 1‖ ^ 2 = 1 := by rw [hdist, one_pow]
      rw [norm_sub_sq_real, hg_norm_sq i (by omega), hg_norm_sq 1 (by decide)] at hsq
      linarith
    have hcontra : ⟪g 2 + g 3 + g 4, g 1⟫ = 3 / 2 := by
      simp only [inner_add_left,
        hg_inner1 2 (by decide), hg_inner1 3 (by decide), hg_inner1 4 (by decide)]
      norm_num
    rw [hg_sum_zero, inner_zero_left] at hcontra
    norm_num at hcontra

/-- **Counterexample (omission of `S.IsNonTrivial` in , `manuscript.tex:829`)**:
for every `n ≥ 1`, `lexRealAngleSpace` on `ℝ ×ₗ ℝ` is a trivial angle space satisfying
compatibility and every angle-cosine determinant condition `(1)–(2)` (including `(n + 3)`-tuples),
yet admits no conformal embedding into `EuclideanSpace ℝ (Fin n)`. -/
theorem lexReal_satisfies_AD_and_cosDet_not_conformal (n : ℕ) (hn : 1 ≤ n) :
    lexRealAngleSpace.IsTrivial ∧
    lexRealAngleSpace.IsEuclidean ∧
    SatisfiesSecondAxiomOfCollinearity lexRealAngleSpace ∧
    SatisfiesTetragonMetrizability lexRealAngleSpace ∧
    SatisfiesGlobalCompatibility lexRealAngleSpace ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∀ x : Fin (k + 1) → ℝ ×ₗ ℝ, Function.Injective x →
        0 ≤ (angleCosMatrix lexRealAngleSpace (x 0) (fun i : Fin k ↦ x i.succ)).det) ∧
    (∀ x : Fin (n + 2) → ℝ ×ₗ ℝ, Function.Injective x →
      (angleCosMatrix lexRealAngleSpace (x 0)
        (fun i : Fin (n + 1) ↦ x i.succ)).det = 0) ∧
    (∀ x : Fin (n + 3) → ℝ ×ₗ ℝ, Function.Injective x →
      (angleCosMatrix lexRealAngleSpace (x 0)
        (fun i : Fin (n + 2) ↦ x i.succ)).det = 0) ∧
    ¬ ∃ f : ℝ ×ₗ ℝ → EuclideanSpace ℝ (Fin n),
      lexRealAngleSpace.IsConformalEmbedding
        (AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin n))) f := by
  have lex_det_eq_zero : ∀ {r : ℕ}, 2 ≤ r →
      ∀ x : Fin (r + 1) → ℝ ×ₗ ℝ, Function.Injective x →
        (angleCosMatrix lexRealAngleSpace (x 0) (fun i : Fin r ↦ x i.succ)).det = 0 := by
    intro r hr x hx
    let s : Fin r → ℝ := fun i ↦ if x i.succ < x 0 then -1 else 1
    let M : Matrix (Fin r) (Fin r) ℝ :=
      angleCosMatrix lexRealAngleSpace (x 0) (fun i : Fin r ↦ x i.succ)
    have hM_entry : ∀ i j : Fin r, M i j = s i * s j := by
      intro i j
      have hi : x i.succ ≠ x 0 := hx.ne (Fin.succ_ne_zero i)
      have hj : x j.succ ≠ x 0 := hx.ne (Fin.succ_ne_zero j)
      simp only [M, angleCosMatrix_apply]
      rcases lt_or_gt_of_ne hi with hi_lt | hi_gt <;>
        rcases lt_or_gt_of_ne hj with hj_lt | hj_gt
      · have h0 : lexRealAngleSpace.angle (x i.succ) (x 0) (x j.succ) = 0 := by
          rw [lexRealAngleSpace.isAngleFunction.eq_zero_iff hi hj]
          rcases lt_trichotomy (x i.succ) (x j.succ) with hij | hij | hji
          · exact Or.inr (Or.inr (by rw [lexRealAngleSpace_between]; exact Or.inr ⟨hij, hj_lt⟩))
          · exact Or.inl hij
          · exact Or.inr (Or.inl (by rw [lexRealAngleSpace_between]; exact Or.inr ⟨hji, hi_lt⟩))
        simp [s, hi_lt, hj_lt, h0]
      · have hpi : lexRealAngleSpace.angle (x i.succ) (x 0) (x j.succ) = Real.pi := by
          rw [lexRealAngleSpace.isAngleFunction.eq_pi_iff hi hj, lexRealAngleSpace_between]
          exact Or.inl ⟨hi_lt, hj_gt⟩
        simp [s, hi_lt, not_lt_of_gt hj_gt, hpi]
      · have hpi : lexRealAngleSpace.angle (x i.succ) (x 0) (x j.succ) = Real.pi := by
          rw [lexRealAngleSpace.isAngleFunction.eq_pi_iff hi hj, lexRealAngleSpace_between]
          exact Or.inr ⟨hj_lt, hi_gt⟩
        simp [s, not_lt_of_gt hi_gt, hj_lt, hpi]
      · have h0 : lexRealAngleSpace.angle (x i.succ) (x 0) (x j.succ) = 0 := by
          rw [lexRealAngleSpace.isAngleFunction.eq_zero_iff hi hj]
          rcases lt_trichotomy (x i.succ) (x j.succ) with hij | hij | hji
          · exact Or.inr (Or.inl (by rw [lexRealAngleSpace_between]; exact Or.inl ⟨hi_gt, hij⟩))
          · exact Or.inl hij
          · exact Or.inr (Or.inr (by rw [lexRealAngleSpace_between]; exact Or.inl ⟨hj_gt, hji⟩))
        simp [s, not_lt_of_gt hi_gt, not_lt_of_gt hj_gt, h0]
    let i0 : Fin r := ⟨0, by omega⟩
    let i1 : Fin r := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    let v : Fin r → ℝ := fun j ↦ if j = i0 then s i1 else if j = i1 then -s i0 else 0
    have hv_ne : v ≠ 0 := by
      intro h0
      have hv0 := congrFun h0 i0
      dsimp only [v] at hv0
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hv0
      dsimp only [s] at hv0
      split_ifs at hv0 <;> norm_num at hv0
    have hMv : M *ᵥ v = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      have hsub1 : i1 ∈ Finset.univ.erase i0 :=
        Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ _ hsub1]
      have hrest : ∑ x ∈ (Finset.univ.erase i0).erase i1, M i x * v x = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
        have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [v, hj0, hj1]
      rw [hrest, add_zero]
      simp only [v, ↓reduceIte, ite_eq_left_of_eq_true _ _ (eq_true rfl),
        ite_eq_right_of_eq_false _ _ (eq_false hi01.symm), hM_entry]
      ring
    by_contra hdet
    have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
    have hinv := congrArg (M⁻¹ *ᵥ ·) hMv
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
    exact hv_ne hinv
  have hAD := lexRealAngleSpace_satisfies_AD
  refine ⟨hAD.1, hAD.2.1, hAD.2.2.1, hAD.2.2.2.1, hAD.2.2.2.2, ?_,
    lex_det_eq_zero (by omega), lex_det_eq_zero (by omega), ?_⟩
  · intro k hk1 _ x hx
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · rw [Matrix.det_fin_one, angleCosMatrix_apply]
      have hne : x (Fin.succ 0) ≠ x 0 := hx.ne (Fin.succ_ne_zero 0)
      have h0 : lexRealAngleSpace.angle (x (Fin.succ 0)) (x 0) (x (Fin.succ 0)) = 0 :=
        (lexRealAngleSpace.isAngleFunction.eq_zero_iff hne hne).mpr (Or.inl rfl)
      rw [h0, Real.cos_zero]
      exact zero_le_one
    · rw [lex_det_eq_zero hk2 x hx]
  · rintro ⟨f, hf⟩
    exact not_exists_euclideanCompatible_metric_lexReal
      ⟨_, isEuclideanCompatibleMetric_of_isConformalEmbedding hf⟩

end Counterexamples

/-! ### Section 5: Final Comments and the Inscribed Square Link (`manuscript.tex:883-887`) -/

section FinalComments

/-- Verification of the canonical unit-circle realization in `Metric.unitCircleAngleSpace` for
Section 5 (`manuscript.tex:883-887`). -/
theorem inscribedSquare_unitCircle_verified :
    ∃ a b c d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      Metric.unitCircleAngleSpace.IsNonDegeneratePolygon (![a, b, c, d] : Fin 4 → _) ∧
      Metric.unitCircleAngleSpace.angle a b c = Real.pi / 2 ∧
      Metric.unitCircleAngleSpace.angle b c d = Real.pi / 2 ∧
      Metric.unitCircleAngleSpace.angle c d a = Real.pi / 2 ∧
      Metric.unitCircleAngleSpace.angle d a b = Real.pi / 2 ∧
      Metric.unitCircleAngleSpace.angle a c b = Real.pi / 4 ∧
      Metric.unitCircleAngleSpace.angle a c d = Real.pi / 4 ∧
      Metric.unitCircleAngleSpace.angle b d a = Real.pi / 4 ∧
      Metric.unitCircleAngleSpace.angle b d c = Real.pi / 4 ∧
      Metric.unitCircleAngleSpace.angle c a b = Real.pi / 4 ∧
      Metric.unitCircleAngleSpace.angle c a d = Real.pi / 4 ∧
      Metric.unitCircleAngleSpace.angle d b a = Real.pi / 4 ∧
      Metric.unitCircleAngleSpace.angle d b c = Real.pi / 4 :=
  Metric.inscribedSquare_unitCircleAngleSpace

/-- **Section 5 link to `Metric.InscribedSquareAngleConjecture` (`manuscript.tex:883-887`)**:
every angle space `S` conformal to a planar Jordan curve `γ : S¹ ↪ ℝ²` satisfies the
inscribed-square conclusion under `Metric.InscribedSquareAngleConjecture`. -/
theorem inscribedSquare_of_conformal_jordanCurve.{u} {V : Type u} (S : Metric.AngleSpace V)
    (hconj : Metric.InscribedSquareAngleConjecture.{u})
    (γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2))
    (hγ : Topology.IsEmbedding γ)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → V)
    (hf : ((AngleSpace.ofInnerProductSpace (EuclideanSpace ℝ (Fin 2))).pullback
      γ hγ.injective).IsConformalMap S f) :
    ∃ a b c d : V,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      S.IsNonDegeneratePolygon (![a, b, c, d] : Fin 4 → V) ∧
      S.angle a b c = Real.pi / 2 ∧
      S.angle b c d = Real.pi / 2 ∧
      S.angle c d a = Real.pi / 2 ∧
      S.angle d a b = Real.pi / 2 ∧
      S.angle a c b = Real.pi / 4 ∧
      S.angle a c d = Real.pi / 4 ∧
      S.angle b d a = Real.pi / 4 ∧
      S.angle b d c = Real.pi / 4 ∧
      S.angle c a b = Real.pi / 4 ∧
      S.angle c a d = Real.pi / 4 ∧
      S.angle d b a = Real.pi / 4 ∧
      S.angle d b c = Real.pi / 4 :=
  (Metric.inscribedSquareAngleConjecture_def.{u}.mp hconj) S γ hγ ⟨f, hf⟩

end FinalComments

end Papers.arxiv_2011_12152

end
