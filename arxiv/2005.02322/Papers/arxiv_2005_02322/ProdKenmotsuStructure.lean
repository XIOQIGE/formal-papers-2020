module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dibakar Dey, "Almost Kenmotsu metric as
   Ricci-Yamabe soliton", arXiv:2005.02322, https://arxiv.org/abs/2005.02322. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_02322.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Connection
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
import TauCeti.Geometry.Manifold.Riemannian.Scaling
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorField.Prod

/-!
# Canonical `(-2, -2)'`-Almost Kenmotsu Structure on `ℍ^{n+1}(-4) × ℝ^n` (`arXiv:2005.02322`)

Constructs the canonical smooth `(-2, -2)'`-almost Kenmotsu structure `prodKenmotsuStructure` on
`ℍ^{n+1}(-4) × ℝ^n` (`HypNegFourProdEuclideanModel n`) and proves `h' ≠ 0` (for `n ≥ 1`),
supporting Section 3 of Dibakar Dey, *"Almost Kenmotsu metric as Ricci-Yamabe soliton"*
(`arXiv:2005.02322`), under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2005.02322».prodKenmotsuStructure`: canonical `(-2, -2)'`-almost Kenmotsu
  structure on `ℍ^{n+1}(-4) × ℝ^n`.
- `Papers.«arxiv-2005.02322».isAlmostKenmotsu_prodKenmotsuStructure`,
  `prodKenmotsuStructure_hPrime_ne_zero`,
  `isKappaMuPrimeAlmostKenmotsu_prodKenmotsuStructure`.
-/

public section

open Bundle CovariantDerivative FiberBundle InnerProductSpace Manifold Set VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti

noncomputable section

namespace Papers.arxiv_2005_02322

section ProductModelStructure

/-- Upper-half-space height coordinate `t > 0` on `HypNegFourModel n`. -/
def uhsHeight {n : ℕ} (x₁ : HypNegFourModel n) : ℝ :=
  UpperHalfSpace.height x₁.ofWithMetric

/-- Unfolding formula for `uhsHeight`. -/
theorem uhsHeight_def {n : ℕ} (x₁ : HypNegFourModel n) :
    uhsHeight x₁ = UpperHalfSpace.height x₁.ofWithMetric := by
  rw [uhsHeight]

private lemma uhsHeight_pos {n : ℕ} (x₁ : HypNegFourModel n) : 0 < uhsHeight x₁ :=
  UpperHalfSpace.height_pos x₁.ofWithMetric

private lemma uhsHeight_ne_zero {n : ℕ} (x₁ : HypNegFourModel n) : uhsHeight x₁ ≠ 0 :=
  (uhsHeight_pos x₁).ne'

private lemma contMDiff_uhsHeight (n : ℕ) :
    ContMDiff (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) 𝓘(ℝ) ∞
      (fun q : HypNegFourProdEuclideanModel n ↦ uhsHeight q.1) := by
  have heq : (fun q : HypNegFourProdEuclideanModel n ↦ uhsHeight q.1) =
      (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ) ∘
        (UpperHalfSpace.coe ∘ (WithMetric.ofWithMetric ∘ Prod.fst)) :=
    funext fun q ↦ (UpperHalfSpace.snd_coe q.1.ofWithMetric).symm
  rw [heq]
  exact (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).contDiff.contMDiff.comp
    (((UpperHalfSpace.contMDiff_coe.comp (WithMetric.contMDiff_ofWithMetric (k := ω))).of_le
      le_top).comp contMDiff_fst)

/-- Horizontal hyperbolic coordinate projection `T_q (ℍ^{n+1}(-4) × ℝ^n) → ℝ^n`. -/
def prodVecX {n : ℕ} (q : HypNegFourProdEuclideanModel n) :
    TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n) where
  toFun u :=
    (tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) q.1 (tangentSpaceProdEquiv q u).1).fst
  map_add' _ _ := by rw [map_add, Prod.fst_add, map_add]; rfl
  map_smul' _ _ := by rw [map_smul, Prod.smul_fst, map_smul]; rfl

/-- Vertical hyperbolic coordinate projection `T_q (ℍ^{n+1}(-4) × ℝ^n) → ℝ`. -/
def prodVecT {n : ℕ} (q : HypNegFourProdEuclideanModel n) :
    TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q →ₗ[ℝ] ℝ where
  toFun u :=
    (tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) q.1 (tangentSpaceProdEquiv q u).1).snd
  map_add' _ _ := by rw [map_add, Prod.fst_add, map_add]; rfl
  map_smul' _ _ := by rw [map_smul, Prod.smul_fst, map_smul]; rfl

/-- Euclidean factor projection `T_q (ℍ^{n+1}(-4) × ℝ^n) → ℝ^n`. -/
def prodVecY {n : ℕ} (q : HypNegFourProdEuclideanModel n) :
    TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n) where
  toFun u := tangentSpaceCastModel (𝓡 n) q.2 (tangentSpaceProdEquiv q u).2
  map_add' _ _ := by rw [map_add, Prod.snd_add, map_add]
  map_smul' _ _ := by rw [map_smul, Prod.smul_snd, map_smul, RingHom.id_apply]

/-- Constructor for tangent vectors on `HypNegFourProdEuclideanModel n` from `((v_x, v_t), v_y)`. -/
def mkProdVec {n : ℕ} (q : HypNegFourProdEuclideanModel n)
    (vx : EuclideanSpace ℝ (Fin n)) (vt : ℝ) (vy : EuclideanSpace ℝ (Fin n)) :
    TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q :=
  (tangentSpaceProdEquiv q).symm
    ((tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) q.1).symm (WithLp.toLp 2 (vx, vt)),
      (tangentSpaceCastModel (𝓡 n) q.2).symm vy)

/-- Action of `tangentSpaceProdEquiv` on `mkProdVec`. -/
theorem tangentSpaceProdEquiv_mkProdVec {n : ℕ} (q : HypNegFourProdEuclideanModel n)
    (vx : EuclideanSpace ℝ (Fin n)) (vt : ℝ) (vy : EuclideanSpace ℝ (Fin n)) :
    tangentSpaceProdEquiv q (mkProdVec q vx vt vy) =
      ((tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) q.1).symm (WithLp.toLp 2 (vx, vt)),
        (tangentSpaceCastModel (𝓡 n) q.2).symm vy) :=
  (tangentSpaceProdEquiv q).apply_symm_apply _

/-- First horizontal component of `mkProdVec`. -/
@[simp] theorem prodVecX_mkProdVec {n : ℕ} (q : HypNegFourProdEuclideanModel n)
    (vx : EuclideanSpace ℝ (Fin n)) (vt : ℝ) (vy : EuclideanSpace ℝ (Fin n)) :
    prodVecX q (mkProdVec q vx vt vy) = vx := by
  simp [prodVecX, mkProdVec]

/-- Vertical hyperbolic component of `mkProdVec`. -/
@[simp] theorem prodVecT_mkProdVec {n : ℕ} (q : HypNegFourProdEuclideanModel n)
    (vx : EuclideanSpace ℝ (Fin n)) (vt : ℝ) (vy : EuclideanSpace ℝ (Fin n)) :
    prodVecT q (mkProdVec q vx vt vy) = vt := by
  simp [prodVecT, mkProdVec]

/-- Euclidean component of `mkProdVec`. -/
@[simp] theorem prodVecY_mkProdVec {n : ℕ} (q : HypNegFourProdEuclideanModel n)
    (vx : EuclideanSpace ℝ (Fin n)) (vt : ℝ) (vy : EuclideanSpace ℝ (Fin n)) :
    prodVecY q (mkProdVec q vx vt vy) = vy := by
  simp [prodVecY, mkProdVec]

private lemma ext_prodVec {n : ℕ} (q : HypNegFourProdEuclideanModel n)
    {u v : TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q}
    (hx : prodVecX q u = prodVecX q v) (ht : prodVecT q u = prodVecT q v)
    (hy : prodVecY q u = prodVecY q v) : u = v := by
  apply (tangentSpaceProdEquiv q).injective
  apply Prod.ext
  · apply (tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) q.1).injective
    exact (WithLp.ext_iff 2).2 (Prod.ext hx ht)
  · exact (tangentSpaceCastModel (𝓡 n) q.2).injective hy

/-- Zero vector in `mkProdVec` coordinates. -/
@[simp] theorem mkProdVec_zero {n : ℕ} (q : HypNegFourProdEuclideanModel n) :
    mkProdVec q 0 0 0 = 0 :=
  ext_prodVec q (by simp) (by simp) (by simp)

private lemma mkProdVec_add {n : ℕ} (q : HypNegFourProdEuclideanModel n)
    (vx₁ vx₂ : EuclideanSpace ℝ (Fin n)) (vt₁ vt₂ : ℝ) (vy₁ vy₂ : EuclideanSpace ℝ (Fin n)) :
    mkProdVec q (vx₁ + vx₂) (vt₁ + vt₂) (vy₁ + vy₂) =
      mkProdVec q vx₁ vt₁ vy₁ + mkProdVec q vx₂ vt₂ vy₂ :=
  ext_prodVec q (by simp [prodVecX_mkProdVec]) (by simp [prodVecT_mkProdVec])
    (by simp [prodVecY_mkProdVec])

private lemma mkProdVec_smul {n : ℕ} (q : HypNegFourProdEuclideanModel n) (c : ℝ)
    (vx : EuclideanSpace ℝ (Fin n)) (vt : ℝ) (vy : EuclideanSpace ℝ (Fin n)) :
    mkProdVec q (c • vx) (c * vt) (c • vy) = c • mkProdVec q vx vt vy :=
  ext_prodVec q (by simp [prodVecX_mkProdVec]) (by simp [prodVecT_mkProdVec])
    (by simp [prodVecY_mkProdVec])

private lemma inner_prodModel_eq {n : ℕ} (q : HypNegFourProdEuclideanModel n)
    (u v : TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q) :
    inner ℝ u v =
      (inner ℝ (prodVecX q u) (prodVecX q v) + prodVecT q u * prodVecT q v) /
          (4 * uhsHeight q.1 ^ 2) +
        inner ℝ (prodVecY q u) (prodVecY q v) := by
  rw [inner_tangentSpace_prod, WithMetric.inner_def]
  have hg_inner (x : UpperHalfSpace (EuclideanSpace ℝ (Fin n)))
      (a b : TangentSpace 𝓘(ℝ, HypNegFourModelVec n) x) :
      (hyperbolicModelMetric n (by norm_num : (-4 : ℝ) < 0)).inner x a b =
        (-(-4 : ℝ))⁻¹ * (UpperHalfSpace.riemannianMetric.inner x a b) := by
    rw [hyperbolicModelMetric_def, ContMDiffRiemannianMetric.rescale_inner,
      ContMDiffRiemannianMetric.ofLE_inner]
  rw [hg_inner, UpperHalfSpace.riemannianMetric_inner]
  have hm_cast (w : TangentSpace 𝓘(ℝ, HypNegFourModelVec n) q.1) :
      tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) q.1.ofWithMetric
          (mfderiv 𝓘(ℝ, HypNegFourModelVec n) 𝓘(ℝ, HypNegFourModelVec n)
            WithMetric.ofWithMetric q.1 w) =
        tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) q.1 w := by
    rw [WithMetric.mfderiv_ofWithMetric_apply]
    rfl
  rw [hm_cast, hm_cast, WithLp.prod_inner_apply]
  have h1 : inner ℝ (tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) q.1
        (tangentSpaceProdEquiv q u).1).ofLp.1
      (tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) q.1
        (tangentSpaceProdEquiv q v).1).ofLp.1 =
      inner ℝ (prodVecX q u) (prodVecX q v) := rfl
  have h2 : inner ℝ (tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) q.1
        (tangentSpaceProdEquiv q u).1).ofLp.2
      (tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) q.1
        (tangentSpaceProdEquiv q v).1).ofLp.2 =
      prodVecT q u * prodVecT q v := by
    simp only [RCLike.inner_apply, conj_trivial]
    change prodVecT q v * prodVecT q u = prodVecT q u * prodVecT q v
    ring
  have h3 : inner ℝ (tangentSpaceProdEquiv q u).2 (tangentSpaceProdEquiv q v).2 =
      inner ℝ (prodVecY q u) (prodVecY q v) := by
    rw [TauCeti.Manifold.inner_tangentSpace_vectorSpace]; rfl
  rw [h1, h2, h3]
  change (-(-4 : ℝ))⁻¹ * ((inner ℝ (prodVecX q u) (prodVecX q v) +
      prodVecT q u * prodVecT q v) / uhsHeight q.1 ^ 2) +
    inner ℝ (prodVecY q u) (prodVecY q v) = _
  ring

private def hnfConst {n : ℕ} (v : HypNegFourModelVec n) (x₁ : HypNegFourModel n) :
    TangentSpace 𝓘(ℝ, HypNegFourModelVec n) x₁ :=
  (tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) x₁).symm v

private def eucConst {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n)) :
    TangentSpace (𝓡 n) y :=
  (tangentSpaceCastModel (𝓡 n) y).symm v

private lemma hnfConst_eq_mpullback {n : ℕ} (v : HypNegFourModelVec n) :
    hnfConst v = VectorField.mpullback 𝓘(ℝ, HypNegFourModelVec n) 𝓘(ℝ, HypNegFourModelVec n)
      WithMetric.ofWithMetric (UpperHalfSpace.constantField v) := by
  funext x₁
  rw [VectorField.mpullback_apply]
  have hinv : (mfderiv 𝓘(ℝ, HypNegFourModelVec n) 𝓘(ℝ, HypNegFourModelVec n)
      (WithMetric.ofWithMetric : HypNegFourModel n →
        UpperHalfSpace (EuclideanSpace ℝ (Fin n))) x₁).IsInvertible := by
    rw [WithMetric.mfderiv_ofWithMetric]
    exact ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ _)
  refine (hinv.inverse_apply_eq.2 ?_).symm
  rw [WithMetric.mfderiv_ofWithMetric_apply, UpperHalfSpace.constantField_apply]
  rfl

private lemma contMDiff_hnfConst {n : ℕ} (v : HypNegFourModelVec n) :
    ContMDiff 𝓘(ℝ, HypNegFourModelVec n) 𝓘(ℝ, HypNegFourModelVec n).tangent ∞
      (T% (hnfConst v)) := by
  rw [hnfConst_eq_mpullback]
  have hinv (x : HypNegFourModel n) :
      (mfderiv 𝓘(ℝ, HypNegFourModelVec n) 𝓘(ℝ, HypNegFourModelVec n)
        (WithMetric.ofWithMetric : HypNegFourModel n →
          UpperHalfSpace (EuclideanSpace ℝ (Fin n))) x).IsInvertible := by
    rw [WithMetric.mfderiv_ofWithMetric]
    exact ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ _)
  exact (UpperHalfSpace.contMDiff_constantField v).mpullback_vectorField
    (WithMetric.contMDiff_ofWithMetric (k := ω)) hinv (by simp)

private lemma contMDiff_eucConst {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (T% (eucConst v)) :=
  (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const

private lemma mkProdVec_const_eq_prodVectorField {n : ℕ} (vx : EuclideanSpace ℝ (Fin n)) (vt : ℝ)
    (vy : EuclideanSpace ℝ (Fin n)) :
    (fun q : HypNegFourProdEuclideanModel n ↦ mkProdVec q vx vt vy) =
      prodVectorField (hnfConst (WithLp.toLp 2 (vx, vt))) (eucConst vy) := by
  funext q
  apply (tangentSpaceProdEquiv q).injective
  rw [tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_mkProdVec]
  rfl

private lemma contMDiff_mkProdVec_const {n : ℕ} (vx : EuclideanSpace ℝ (Fin n)) (vt : ℝ)
    (vy : EuclideanSpace ℝ (Fin n)) :
    ContMDiff (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
      (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)).tangent ∞
      (T% fun q : HypNegFourProdEuclideanModel n ↦ mkProdVec q vx vt vy) := by
  have heq : (T% (fun q : HypNegFourProdEuclideanModel n ↦ mkProdVec q vx vt vy)) =
      T% (prodVectorField (hnfConst (WithLp.toLp 2 (vx, vt))) (eucConst vy)) :=
    funext fun q ↦ congrArg (TotalSpace.mk q)
      (congrFun (mkProdVec_const_eq_prodVectorField vx vt vy) q)
  rw [heq]
  exact contMDiff_prodVectorField (contMDiff_hnfConst _) (contMDiff_eucConst _)

private lemma contMDiff_prodVecX_coord {n : ℕ}
    {X : Π q : HypNegFourProdEuclideanModel n,
      TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q}
    (hX : ContMDiff (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
      (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)).tangent ∞ (T% X))
    (i : Fin n) :
    ContMDiff (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) 𝓘(ℝ) ∞
      (fun q ↦ (prodVecX q (X q)).ofLp i) := by
  have hB := contMDiff_mkProdVec_const (EuclideanSpace.single i (1 : ℝ)) 0 0
  have hin : ContMDiff (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) 𝓘(ℝ) ∞
      (fun q ↦ inner ℝ (X q) (mkProdVec q (EuclideanSpace.single i (1 : ℝ)) 0 0)) :=
    ContMDiff.inner_bundle (IB := 𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
      (F := HypNegFourModelVec n × EuclideanSpace ℝ (Fin n))
      (E := fun q ↦ TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q) hX hB
  have hmul : ContMDiff (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) 𝓘(ℝ) ∞
      (fun q : HypNegFourProdEuclideanModel n ↦ (4 * uhsHeight q.1 ^ 2) *
        inner ℝ (X q) (mkProdVec q (EuclideanSpace.single i (1 : ℝ)) 0 0)) :=
    (contMDiff_const.mul ((contMDiff_uhsHeight n).pow 2)).mul hin
  refine hmul.congr fun q ↦ ?_
  rw [inner_prodModel_eq, prodVecX_mkProdVec, prodVecT_mkProdVec, prodVecY_mkProdVec,
    EuclideanSpace.inner_single_right, inner_zero_right, mul_zero, add_zero, add_zero, one_mul]
  dsimp only
  rw [conj_trivial]
  have h4 : (4 * uhsHeight q.1 ^ 2) ≠ 0 := by positivity [uhsHeight_pos q.1]
  field_simp [h4, uhsHeight_ne_zero q.1]

private lemma contMDiff_prodVecT_apply {n : ℕ}
    {X : Π q : HypNegFourProdEuclideanModel n,
      TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q}
    (hX : ContMDiff (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
      (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)).tangent ∞ (T% X)) :
    ContMDiff (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) 𝓘(ℝ) ∞
      (fun q ↦ prodVecT q (X q)) := by
  have hB := contMDiff_mkProdVec_const (0 : EuclideanSpace ℝ (Fin n)) 1 0
  have hin : ContMDiff (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) 𝓘(ℝ) ∞
      (fun q ↦ inner ℝ (X q) (mkProdVec q 0 1 0)) :=
    ContMDiff.inner_bundle (IB := 𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
      (F := HypNegFourModelVec n × EuclideanSpace ℝ (Fin n))
      (E := fun q ↦ TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q) hX hB
  have hmul : ContMDiff (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) 𝓘(ℝ) ∞
      (fun q : HypNegFourProdEuclideanModel n ↦ (4 * uhsHeight q.1 ^ 2) *
        inner ℝ (X q) (mkProdVec q 0 1 0)) :=
    (contMDiff_const.mul ((contMDiff_uhsHeight n).pow 2)).mul hin
  refine hmul.congr fun q ↦ ?_
  rw [inner_prodModel_eq, prodVecX_mkProdVec, prodVecT_mkProdVec, prodVecY_mkProdVec,
    inner_zero_right, inner_zero_right, zero_add, add_zero, mul_one]
  have h4 : (4 * uhsHeight q.1 ^ 2) ≠ 0 := by positivity [uhsHeight_pos q.1]
  field_simp [h4, uhsHeight_ne_zero q.1]

private lemma contMDiff_prodVecY_coord {n : ℕ}
    {X : Π q : HypNegFourProdEuclideanModel n,
      TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q}
    (hX : ContMDiff (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
      (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)).tangent ∞ (T% X))
    (i : Fin n) :
    ContMDiff (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) 𝓘(ℝ) ∞
      (fun q ↦ (prodVecY q (X q)).ofLp i) := by
  have hB := contMDiff_mkProdVec_const (0 : EuclideanSpace ℝ (Fin n)) 0
    (EuclideanSpace.single i (1 : ℝ))
  have hin : ContMDiff (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) 𝓘(ℝ) ∞
      (fun q ↦ inner ℝ (X q) (mkProdVec q 0 0 (EuclideanSpace.single i (1 : ℝ)))) :=
    ContMDiff.inner_bundle (IB := 𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
      (F := HypNegFourModelVec n × EuclideanSpace ℝ (Fin n))
      (E := fun q ↦ TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q) hX hB
  refine hin.congr fun q ↦ ?_
  rw [inner_prodModel_eq, prodVecX_mkProdVec, prodVecT_mkProdVec, prodVecY_mkProdVec,
    inner_zero_right, mul_zero, add_zero, zero_div, zero_add,
    EuclideanSpace.inner_single_right, one_mul]
  dsimp only
  rw [conj_trivial]

private lemma contMDiff_mkProdVec {n : ℕ}
    {vx vy : HypNegFourProdEuclideanModel n → EuclideanSpace ℝ (Fin n)}
    {vt : HypNegFourProdEuclideanModel n → ℝ}
    (hvx : ∀ i, ContMDiff (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) 𝓘(ℝ) ∞
      (fun q ↦ (vx q).ofLp i))
    (hvt : ContMDiff (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) 𝓘(ℝ) ∞ vt)
    (hvy : ∀ i, ContMDiff (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) 𝓘(ℝ) ∞
      (fun q ↦ (vy q).ofLp i)) :
    ContMDiff (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
      (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)).tangent ∞
      (T% fun q ↦ mkProdVec q (vx q) (vt q) (vy q)) := by
  let Sx : Π q : HypNegFourProdEuclideanModel n,
      TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q := fun q ↦
    ∑ i : Fin n, (vx q).ofLp i • mkProdVec q (EuclideanSpace.single i 1) 0 0
  let St : Π q : HypNegFourProdEuclideanModel n,
      TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q := fun q ↦
    vt q • mkProdVec q 0 1 0
  let Sy : Π q : HypNegFourProdEuclideanModel n,
      TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q := fun q ↦
    ∑ i : Fin n, (vy q).ofLp i • mkProdVec q 0 0 (EuclideanSpace.single i 1)
  have heq : (fun q ↦ mkProdVec q (vx q) (vt q) (vy q)) = Sx + St + Sy := by
    funext q
    refine ext_prodVec q ?_ ?_ ?_
    · simp only [Sx, St, Sy, Pi.add_apply, map_add, map_sum, map_smul, prodVecX_mkProdVec,
        smul_zero, Finset.sum_const_zero, add_zero]
      have hs := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (vx q)
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using hs.symm
    · simp [Sx, St, Sy, prodVecT_mkProdVec]
    · simp only [Sx, St, Sy, Pi.add_apply, map_add, map_sum, map_smul, prodVecY_mkProdVec,
        smul_zero, Finset.sum_const_zero, zero_add]
      have hs := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (vy q)
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using hs.symm
  have heq' : (T% fun q ↦ mkProdVec q (vx q) (vt q) (vy q)) = T% (Sx + St + Sy) :=
    funext fun q ↦ congrArg (TotalSpace.mk q) (congrFun heq q)
  rw [heq']
  intro q
  have hSx : ContMDiffAt (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
      (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)).tangent ∞ (T% Sx) q :=
    ContMDiffAt.sum_section (s := Finset.univ) fun i _ ↦
      (hvx i q).smul_section ((contMDiff_mkProdVec_const (EuclideanSpace.single i 1) 0 0) q)
  have hSt : ContMDiffAt (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
      (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)).tangent ∞ (T% St) q :=
    (hvt q).smul_section ((contMDiff_mkProdVec_const 0 1 0) q)
  have hSy : ContMDiffAt (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
      (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)).tangent ∞ (T% Sy) q :=
    ContMDiffAt.sum_section (s := Finset.univ) fun i _ ↦
      (hvy i q).smul_section ((contMDiff_mkProdVec_const 0 0 (EuclideanSpace.single i 1)) q)
  exact ((hSx.add_section hSt).add_section hSy).contMDiffWithinAt

private lemma leviCivitaConnection_congr_rb
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    (inst₁ inst₂ : RiemannianBundle (fun x : M ↦ TangentSpace I x))
    (h₁ : let _ := inst₁; IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x))
    (h₂ : let _ := inst₂; IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x))
    (heq : inst₁.g = inst₂.g) (Y : Π x : M, TangentSpace I x) (x : M) :
    (let _ := inst₁; let _ := h₁; leviCivitaConnection I M Y x) =
      (let _ := inst₂; let _ := h₂; leviCivitaConnection I M Y x) := by
  cases inst₁; cases inst₂; dsimp only at heq; subst heq
  congr 1

private lemma leviCivitaConnection_hnfConst (n : ℕ) (v u : HypNegFourModelVec n)
    (x₁ : HypNegFourModel n) :
    tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) x₁
        (leviCivitaConnection 𝓘(ℝ, HypNegFourModelVec n) (HypNegFourModel n) (hnfConst v)
          x₁ ((tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) x₁).symm u)) =
      (uhsHeight x₁)⁻¹ • (inner ℝ u v • WithLp.toLp 2 (0, 1) - u.snd • v - v.snd • u) := by
  let g0 := UpperHalfSpace.riemannianMetric (E := EuclideanSpace ℝ (Fin n))
  let g0' := g0.ofLE (m := ∞) le_top
  let gH := hyperbolicModelMetric n (by norm_num : (-4 : ℝ) < 0)
  let _ : T2Space (HypNegFourModel n) :=
    (WithMetric.homeomorph gH).isEmbedding.t2Space
  have hm :
      leviCivitaConnection 𝓘(ℝ, HypNegFourModelVec n) (HypNegFourModel n) (hnfConst v)
          x₁ ((tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) x₁).symm u) =
        (let _ : RiemannianBundle (fun y : UpperHalfSpace (EuclideanSpace ℝ (Fin n)) ↦
            TangentSpace 𝓘(ℝ, HypNegFourModelVec n) y) :=
            ⟨(g0'.rescale (fun _ ↦ (-(-4 : ℝ))⁻¹) contMDiff_const (fun _ ↦
              inv_pos.mpr (neg_pos.mpr (by norm_num : (-4 : ℝ) < 0)))).toRiemannianMetric⟩
         let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, HypNegFourModelVec n) 1
            (HypNegFourModelVec n) (fun y : UpperHalfSpace (EuclideanSpace ℝ (Fin n)) ↦
              TangentSpace 𝓘(ℝ, HypNegFourModelVec n) y) :=
           IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
         leviCivitaConnection 𝓘(ℝ, HypNegFourModelVec n)
           (UpperHalfSpace (EuclideanSpace ℝ (Fin n))) (UpperHalfSpace.constantField v)
           x₁.ofWithMetric
           ((tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) x₁.ofWithMetric).symm u)) := by
    let _ : RiemannianBundle (fun y : UpperHalfSpace (EuclideanSpace ℝ (Fin n)) ↦
        TangentSpace 𝓘(ℝ, HypNegFourModelVec n) y) := ⟨gH.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, HypNegFourModelVec n) ∞ (HypNegFourModelVec n)
        (fun y : UpperHalfSpace (EuclideanSpace ℝ (Fin n)) ↦
          TangentSpace 𝓘(ℝ, HypNegFourModelVec n) y) :=
      Bundle.instIsContMDiffRiemannianBundle gH
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, HypNegFourModelVec n) 1 (HypNegFourModelVec n)
        (fun y : UpperHalfSpace (EuclideanSpace ℝ (Fin n)) ↦
          TangentSpace 𝓘(ℝ, HypNegFourModelVec n) y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    let Φ : RiemannianIsometry 𝓘(ℝ, HypNegFourModelVec n) 𝓘(ℝ, HypNegFourModelVec n)
        (HypNegFourModel n) (UpperHalfSpace (EuclideanSpace ℝ (Fin n))) :=
      { toDiffeomorph := WithMetric.diffeomorph gH ∞
        inner_mfderiv' := fun x a b ↦ by
          rw [show ⇑(WithMetric.diffeomorph gH ∞) = WithMetric.ofWithMetric from
            WithMetric.coe_diffeomorph ∞, WithMetric.inner_def]
          rfl }
    have hΦcoe : ⇑Φ = (WithMetric.ofWithMetric : HypNegFourModel n →
        UpperHalfSpace (EuclideanSpace ℝ (Fin n))) := WithMetric.coe_diffeomorph ∞
    have hY_d : MDifferentiableAt 𝓘(ℝ, HypNegFourModelVec n)
        𝓘(ℝ, HypNegFourModelVec n).tangent (T% (UpperHalfSpace.constantField v))
        x₁.ofWithMetric :=
      (UpperHalfSpace.contMDiff_constantField v x₁.ofWithMetric).mdifferentiableAt (by simp)
    have hiso : IsLocalRiemannianIsometry 𝓘(ℝ, HypNegFourModelVec n)
        𝓘(ℝ, HypNegFourModelVec n)
        (WithMetric.ofWithMetric : HypNegFourModel n →
          UpperHalfSpace (EuclideanSpace ℝ (Fin n))) :=
      hΦcoe ▸ Φ.isLocalRiemannianIsometry
    have hpull := hiso.mfderiv_leviCivitaConnection_mpullback
      hY_d ((tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) x₁).symm u)
    rw [← hnfConst_eq_mpullback, WithMetric.mfderiv_ofWithMetric_apply,
      WithMetric.mfderiv_ofWithMetric_apply] at hpull
    exact hpull
  have hsc := Bundle.ContMDiffRiemannianMetric.leviCivitaConnection_rescale_const_apply g0'
    (by simp) (inv_pos.mpr (neg_pos.mpr (by norm_num : (-4 : ℝ) < 0)))
    ((UpperHalfSpace.contMDiff_constantField v x₁.ofWithMetric).mdifferentiableAt (by simp))
  have hsc_u := DFunLike.congr_fun hsc
    ((tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) x₁.ofWithMetric).symm u)
  let inst₀ : RiemannianBundle (fun y : UpperHalfSpace (EuclideanSpace ℝ (Fin n)) ↦
      TangentSpace 𝓘(ℝ, HypNegFourModelVec n) y) := inferInstance
  let h₀ : let _ := inst₀; IsContMDiffRiemannianBundle 𝓘(ℝ, HypNegFourModelVec n) 1
      (HypNegFourModelVec n) (fun y : UpperHalfSpace (EuclideanSpace ℝ (Fin n)) ↦
        TangentSpace 𝓘(ℝ, HypNegFourModelVec n) y) := inferInstance
  have hinst_eq :
      (⟨g0'.toRiemannianMetric⟩ :
        RiemannianBundle (fun y : UpperHalfSpace (EuclideanSpace ℝ (Fin n)) ↦
        TangentSpace 𝓘(ℝ, HypNegFourModelVec n) y)).g = inst₀.g := by
    dsimp only [g0']
    rw [ContMDiffRiemannianMetric.toRiemannianMetric_ofLE, ← UpperHalfSpace.riemannianBundle_g]
  have hcongr :
      (let _ : RiemannianBundle (fun y : UpperHalfSpace (EuclideanSpace ℝ (Fin n)) ↦
          TangentSpace 𝓘(ℝ, HypNegFourModelVec n) y) := ⟨g0'.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, HypNegFourModelVec n) 1
          (HypNegFourModelVec n) (fun y : UpperHalfSpace (EuclideanSpace ℝ (Fin n)) ↦
            TangentSpace 𝓘(ℝ, HypNegFourModelVec n) y) :=
         let _ := Bundle.instIsContMDiffRiemannianBundle g0'
         IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
       leviCivitaConnection 𝓘(ℝ, HypNegFourModelVec n)
         (UpperHalfSpace (EuclideanSpace ℝ (Fin n))) (UpperHalfSpace.constantField v)
         x₁.ofWithMetric
         ((tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) x₁.ofWithMetric).symm u)) =
      leviCivitaConnection 𝓘(ℝ, HypNegFourModelVec n)
        (UpperHalfSpace (EuclideanSpace ℝ (Fin n))) (UpperHalfSpace.constantField v)
        x₁.ofWithMetric
        ((tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) x₁.ofWithMetric).symm u) := by
    let inst₁ : RiemannianBundle (fun y : UpperHalfSpace (EuclideanSpace ℝ (Fin n)) ↦
        TangentSpace 𝓘(ℝ, HypNegFourModelVec n) y) := ⟨g0'.toRiemannianMetric⟩
    let h₁ : let _ := inst₁; IsContMDiffRiemannianBundle 𝓘(ℝ, HypNegFourModelVec n) 1
        (HypNegFourModelVec n) (fun y : UpperHalfSpace (EuclideanSpace ℝ (Fin n)) ↦
          TangentSpace 𝓘(ℝ, HypNegFourModelVec n) y) :=
      let _ := inst₁
      let _ := Bundle.instIsContMDiffRiemannianBundle g0'
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    exact congrArg (fun L : TangentSpace 𝓘(ℝ, HypNegFourModelVec n) x₁.ofWithMetric →L[ℝ]
        TangentSpace 𝓘(ℝ, HypNegFourModelVec n) x₁.ofWithMetric ↦
        L ((tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) x₁.ofWithMetric).symm u))
      (leviCivitaConnection_congr_rb inst₁ inst₀ h₁ h₀ hinst_eq
        (UpperHalfSpace.constantField v) x₁.ofWithMetric)
  have hm' : leviCivitaConnection 𝓘(ℝ, HypNegFourModelVec n) (HypNegFourModel n) (hnfConst v)
      x₁ ((tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) x₁).symm u) =
      leviCivitaConnection 𝓘(ℝ, HypNegFourModelVec n) (UpperHalfSpace (EuclideanSpace ℝ (Fin n)))
        (UpperHalfSpace.constantField v) x₁.ofWithMetric
        ((tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) x₁.ofWithMetric).symm u) :=
    hm.trans (hsc_u.trans hcongr)
  rw [show tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) x₁
      (leviCivitaConnection 𝓘(ℝ, HypNegFourModelVec n) (HypNegFourModel n) (hnfConst v)
        x₁ ((tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) x₁).symm u)) =
      tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) x₁.ofWithMetric
        (leviCivitaConnection 𝓘(ℝ, HypNegFourModelVec n) (HypNegFourModel n) (hnfConst v)
          x₁ ((tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) x₁).symm u)) from rfl, hm']
  exact UpperHalfSpace.leviCivitaConnection_const_apply x₁.ofWithMetric u v

private lemma leviCivitaConnection_mkProdVec_const {n : ℕ}
    (vx : EuclideanSpace ℝ (Fin n)) (vt : ℝ) (vy : EuclideanSpace ℝ (Fin n))
    (q : HypNegFourProdEuclideanModel n)
    (u : TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q) :
    leviCivitaConnection (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
        (HypNegFourProdEuclideanModel n) (fun z ↦ mkProdVec z vx vt vy) q u =
      mkProdVec q
        ((uhsHeight q.1)⁻¹ • (-(prodVecT q u) • vx - vt • prodVecX q u))
        ((uhsHeight q.1)⁻¹ * (inner ℝ (prodVecX q u) vx - prodVecT q u * vt)) 0 := by
  rw [mkProdVec_const_eq_prodVectorField]
  have h1 : MDifferentiableAt 𝓘(ℝ, HypNegFourModelVec n) 𝓘(ℝ, HypNegFourModelVec n).tangent
      (T% (hnfConst (WithLp.toLp 2 (vx, vt)))) q.1 :=
    (contMDiff_hnfConst _ q.1).mdifferentiableAt (by simp)
  have h2 : MDiffAt (T% (eucConst vy)) q.2 :=
    (contMDiff_eucConst _ q.2).mdifferentiableAt (by simp)
  apply (tangentSpaceProdEquiv q).injective
  rw [tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField h1 h2,
    tangentSpaceProdEquiv_mkProdVec]
  apply Prod.ext
  · dsimp only
    apply (tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) q.1).injective
    have hu1 : (tangentSpaceProdEquiv q u).1 =
        (tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) q.1).symm
          (WithLp.toLp 2 (prodVecX q u, prodVecT q u)) := by
      apply (tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) q.1).injective
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact (WithLp.ext_iff 2).2 (Prod.ext rfl rfl)
    rw [hu1, leviCivitaConnection_hnfConst]
    apply (WithLp.ext_iff 2).2
    refine Prod.ext ?_ ?_
    · simp [smul_sub]
    · simp only [ContinuousLinearEquiv.apply_symm_apply, WithLp.ofLp_smul, WithLp.ofLp_sub,
        WithLp.toLp_snd, WithLp.prod_inner_apply, Prod.smul_snd, Prod.snd_sub,
        RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_one]
      ring
  · dsimp only
    have hpar : leviCivitaConnection (𝓡 n) (EuclideanSpace ℝ (Fin n)) (eucConst vy) q.2
        (tangentSpaceProdEquiv q u).2 = 0 := by
      change leviCivitaConnection (𝓡 n) (EuclideanSpace ℝ (Fin n)) (fun _ ↦ vy) q.2 _ = 0
      rw [leviCivitaConnection_const_model_space, zero_apply]
    rw [hpar]
    simp

private lemma mvfderiv_uhsHeight {n : ℕ} (q : HypNegFourProdEuclideanModel n)
    (u : TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q) :
    mvfderiv (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) (fun z ↦ uhsHeight z.1) q u =
      prodVecT q u := by
  have hcomp : (fun z : HypNegFourProdEuclideanModel n ↦ uhsHeight z.1) =
      (UpperHalfSpace.height ∘ WithMetric.ofWithMetric) ∘ Prod.fst :=
    funext fun z ↦ uhsHeight_def z.1
  have hht : (UpperHalfSpace.height : UpperHalfSpace (EuclideanSpace ℝ (Fin n)) → ℝ) =
      (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ) ∘
        extChartAt 𝓘(ℝ, HypNegFourModelVec n) q.1.ofWithMetric := by
    funext y
    change UpperHalfSpace.height y =
      (extChartAt 𝓘(ℝ, HypNegFourModelVec n) q.1.ofWithMetric y).snd
    rw [extChartAt_coe, Function.comp_apply, modelWithCornersSelf_coe, id_eq,
      UpperHalfSpace.chartAt_apply, UpperHalfSpace.snd_coe]
  have hh_md : MDifferentiableAt 𝓘(ℝ, HypNegFourModelVec n) 𝓘(ℝ)
      (UpperHalfSpace.height : UpperHalfSpace (EuclideanSpace ℝ (Fin n)) → ℝ)
      q.1.ofWithMetric := by
    rw [hht]
    exact ((WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).differentiableAt.mdifferentiableAt).comp
      q.1.ofWithMetric (TauCeti.hasMFDerivAt_extChartAt_self q.1.ofWithMetric).mdifferentiableAt
  have hh_deriv (w : TangentSpace 𝓘(ℝ, HypNegFourModelVec n) q.1.ofWithMetric) :
      mvfderiv 𝓘(ℝ, HypNegFourModelVec n) UpperHalfSpace.height q.1.ofWithMetric w =
        (tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) q.1.ofWithMetric w).snd := by
    have hmf := ((WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ).hasFDerivAt.hasMFDerivAt).comp
      q.1.ofWithMetric
      (TauCeti.hasMFDerivAt_extChartAt_self (I := 𝓘(ℝ, HypNegFourModelVec n)) q.1.ofWithMetric)
    rw [← hht] at hmf
    have hmf_eq := DFunLike.congr_fun hmf.mfderiv w
    change (NormedSpace.fromTangentSpace (UpperHalfSpace.height q.1.ofWithMetric))
        (mfderiv 𝓘(ℝ, HypNegFourModelVec n) 𝓘(ℝ) UpperHalfSpace.height q.1.ofWithMetric w) = _
    rw [hmf_eq]
    rfl
  have hderiv (v : TangentSpace 𝓘(ℝ, HypNegFourModelVec n) q.1) :
      mvfderiv 𝓘(ℝ, HypNegFourModelVec n)
          (UpperHalfSpace.height ∘ WithMetric.ofWithMetric) q.1 v =
        (tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) q.1 v).snd := by
    rw [mvfderiv_comp_apply q.1 hh_md
        ((WithMetric.contMDiff_ofWithMetric (k := ∞) q.1).mdifferentiableAt (by simp)),
      hh_deriv, WithMetric.mfderiv_ofWithMetric_apply]
    rfl
  rw [hcomp, TauCeti.mvfderiv_comp_fst_apply]
  refine (hderiv u.1).trans ?_
  exact congrArg (fun x ↦ (tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) q.1 x).snd)
    (congrArg (Prod.fst : TangentSpace 𝓘(ℝ, HypNegFourModelVec n) q.1 ×
      TangentSpace (𝓡 n) q.2 → _) (tangentSpaceProdEquiv_apply q u)).symm

private def prodPhi {n : ℕ} (q : HypNegFourProdEuclideanModel n) :
    TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q →ₗ[ℝ]
      TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q where
  toFun u := mkProdVec q ((-2 * uhsHeight q.1) • prodVecY q u) 0
    ((2 * uhsHeight q.1)⁻¹ • prodVecX q u)
  map_add' u v := by
    simp only [map_add, smul_add]
    simpa only [add_zero] using mkProdVec_add q _ _ 0 0 _ _
  map_smul' c u := by
    simp only [map_smul, RingHom.id_apply, smul_comm _ c]
    simpa only [mul_zero] using mkProdVec_smul q c _ 0 _

private def prodEta {n : ℕ} (q : HypNegFourProdEuclideanModel n) :
    Module.Dual ℝ (TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q) where
  toFun u := -(prodVecT q u) / (2 * uhsHeight q.1)
  map_add' _ _ := by simp [map_add]; ring
  map_smul' _ _ := by simp [map_smul]; ring

private lemma prodPhi_apply_phi {n : ℕ} (q : HypNegFourProdEuclideanModel n)
    (u : TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q) :
    prodPhi q (prodPhi q u) =
      -u + prodEta q u • mkProdVec q 0 (-2 * uhsHeight q.1) 0 := by
  have ht : uhsHeight q.1 ≠ 0 := uhsHeight_ne_zero q.1
  refine ext_prodVec q ?_ ?_ ?_
  · simp only [prodPhi, LinearMap.coe_mk, AddHom.coe_mk, prodVecX_mkProdVec, map_add, map_neg,
      map_smul, prodVecY_mkProdVec, smul_smul]
    have hcoeff : (-2 * uhsHeight q.1) * (2 * uhsHeight q.1)⁻¹ = -1 := by field_simp [ht]
    rw [hcoeff]; simp
  · simp only [prodPhi, prodEta, LinearMap.coe_mk, AddHom.coe_mk, prodVecT_mkProdVec, map_add,
      map_neg, map_smul, smul_eq_mul]
    field_simp [ht]; ring
  · simp only [prodPhi, LinearMap.coe_mk, AddHom.coe_mk, prodVecY_mkProdVec, map_add, map_neg,
      map_smul, prodVecX_mkProdVec, smul_zero, add_zero, smul_smul]
    have hcoeff : (2 * uhsHeight q.1)⁻¹ * (-2 * uhsHeight q.1) = -1 := by field_simp [ht]
    rw [hcoeff]; simp

private lemma inner_prodPhi_prodPhi {n : ℕ} (q : HypNegFourProdEuclideanModel n)
    (u v : TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q) :
    inner ℝ (prodPhi q u) (prodPhi q v) = inner ℝ u v - prodEta q u * prodEta q v := by
  have ht : uhsHeight q.1 ≠ 0 := uhsHeight_ne_zero q.1
  rw [inner_prodModel_eq, inner_prodModel_eq]
  simp only [prodPhi, prodEta, LinearMap.coe_mk, AddHom.coe_mk, prodVecX_mkProdVec,
    prodVecT_mkProdVec, prodVecY_mkProdVec, real_inner_smul_left, real_inner_smul_right,
    mul_zero]
  field_simp [ht]; ring

private lemma contMDiff_prodPhi_apply {n : ℕ}
    {X : Π q : HypNegFourProdEuclideanModel n,
      TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q}
    (hX : ContMDiff (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
      (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)).tangent ∞ (T% X)) :
    ContMDiff (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
      (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)).tangent ∞
      (T% fun q ↦ prodPhi q (X q)) := by
  refine contMDiff_mkProdVec (fun i ↦ ?_) contMDiff_const (fun i ↦ ?_)
  · refine ((contMDiff_const (c := (-2 : ℝ)).mul (contMDiff_uhsHeight n)).mul
      (contMDiff_prodVecY_coord hX i)).congr fun q ↦ ?_
    simp [PiLp.smul_apply, smul_eq_mul]
  · refine (((contMDiff_const (c := (2 : ℝ)).mul (contMDiff_uhsHeight n)).inv₀
      (fun q ↦ mul_ne_zero two_ne_zero (uhsHeight_ne_zero q.1))).mul
      (contMDiff_prodVecX_coord hX i)).congr fun q ↦ ?_
    simp [PiLp.smul_apply, smul_eq_mul]

/-- Canonical `(-2, -2)'`-almost Kenmotsu structure on `ℍ^{n+1}(-4) × ℝ^n` (`main.tex` Sec. 3):
at `(x₁, y)` with upper-half-space height `t > 0`, `ξ = (0, -2t, 0)`, `η((v_x, v_t), w_y) =
-v_t / (2t)`, and `φ((v_x, v_t), w_y) = ((-2t • w_y, 0), (2t)⁻¹ • v_x)`. -/
def prodKenmotsuStructure (n : ℕ) :
    AlmostContactMetricStructure (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
      (HypNegFourProdEuclideanModel n) where
  toAlmostContact q :=
    { φ := prodPhi q
      ξ := mkProdVec q 0 (-2 * uhsHeight q.1) 0
      η := prodEta q
      φ_apply_φ := prodPhi_apply_phi q
      η_ξ := by
        simp only [prodEta, LinearMap.coe_mk, AddHom.coe_mk, prodVecT_mkProdVec]
        have ht : uhsHeight q.1 ≠ 0 := uhsHeight_ne_zero q.1
        field_simp [ht] }
  contMDiff_ξ := by
    refine contMDiff_mkProdVec (fun _ ↦ contMDiff_const) ?_ (fun _ ↦ contMDiff_const)
    exact contMDiff_const.mul (contMDiff_uhsHeight n)
  contMDiff_φ_apply _ hX := contMDiff_prodPhi_apply hX
  inner_φ_φ := inner_prodPhi_prodPhi

/-- Evaluation of `(prodKenmotsuStructure n).ξ` at `q`. -/
@[simp] theorem prodKenmotsuStructure_ξ_eq (n : ℕ) (q : HypNegFourProdEuclideanModel n) :
    (prodKenmotsuStructure n).ξ q = mkProdVec q 0 (-2 * uhsHeight q.1) 0 := by
  rw [AlmostContactMetricStructure.ξ_def]
  rfl

/-- Evaluation of `(prodKenmotsuStructure n).η` at `q`. -/
@[simp] theorem prodKenmotsuStructure_η_eq (n : ℕ) (q : HypNegFourProdEuclideanModel n)
    (u : TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q) :
    (prodKenmotsuStructure n).η q u = -(prodVecT q u) / (2 * uhsHeight q.1) := by
  rw [AlmostContactMetricStructure.η_def]
  rfl

/-- Evaluation of `(prodKenmotsuStructure n).φ` at `q`. -/
@[simp] theorem prodKenmotsuStructure_φ_eq (n : ℕ) (q : HypNegFourProdEuclideanModel n)
    (u : TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q) :
    (prodKenmotsuStructure n).φ q u =
      mkProdVec q ((-2 * uhsHeight q.1) • prodVecY q u) 0
        ((2 * uhsHeight q.1)⁻¹ • prodVecX q u) := by
  rw [AlmostContactMetricStructure.φ_def]
  rfl

private lemma leviCivitaConnection_prodKenmotsuStructure_ξ (n : ℕ)
    (q : HypNegFourProdEuclideanModel n)
    (u : TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q) :
    leviCivitaConnection (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
        (HypNegFourProdEuclideanModel n) (prodKenmotsuStructure n).ξ q u =
      mkProdVec q ((2 : ℝ) • prodVecX q u) 0 0 := by
  have hξ_eq : (prodKenmotsuStructure n).ξ =
      (fun z : HypNegFourProdEuclideanModel n ↦ -2 * uhsHeight z.1) •
        (fun z : HypNegFourProdEuclideanModel n ↦ mkProdVec z 0 1 0) := by
    funext z
    change (prodKenmotsuStructure n).ξ z = (-2 * uhsHeight z.1) • mkProdVec z 0 1 0
    rw [prodKenmotsuStructure_ξ_eq, ← mkProdVec_smul]
    simp
  have hcov := (leviCivitaConnection (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
    (HypNegFourProdEuclideanModel n)).isCovariantDerivativeOnUniv
  have hf : MDifferentiableAt (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) 𝓘(ℝ)
      (fun z : HypNegFourProdEuclideanModel n ↦ -2 * uhsHeight z.1) q :=
    ((contMDiff_const.mul (contMDiff_uhsHeight n)) q).mdifferentiableAt (by simp)
  have hB : MDifferentiableAt (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
      (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)).tangent
      (T% fun z : HypNegFourProdEuclideanModel n ↦ mkProdVec z 0 1 0) q :=
    (contMDiff_mkProdVec_const 0 1 0 q).mdifferentiableAt (by simp)
  have hlw := congrArg (fun L : TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q →L[ℝ]
      TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q ↦ L u)
    (hcov.leibniz hB hf (mem_univ q))
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at hlw
  rw [hξ_eq, hlw, leviCivitaConnection_mkProdVec_const]
  have hdf : mvfderiv (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
      (fun z : HypNegFourProdEuclideanModel n ↦ (-2 : ℝ) * uhsHeight z.1) q u =
      -2 * prodVecT q u := by
    have hm := congrArg (fun L : TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q →L[ℝ] ℝ ↦
        L u)
      (mvfderiv_mul (mdifferentiableAt_const (c := (-2 : ℝ)))
        ((contMDiff_uhsHeight n q).mdifferentiableAt (by simp)))
    simp only [add_apply, smul_apply, smul_eq_mul, mvfderiv_const, zero_apply, mul_zero,
      add_zero] at hm
    rw [show (fun z : HypNegFourProdEuclideanModel n ↦ (-2 : ℝ) * uhsHeight z.1) =
        (fun _ ↦ (-2 : ℝ)) * (fun z ↦ uhsHeight z.1) from rfl, hm, mvfderiv_uhsHeight]
  rw [hdf]
  refine ext_prodVec q ?_ ?_ ?_
  · simp only [map_add, map_smul, prodVecX_mkProdVec, smul_zero, zero_sub, add_zero, one_smul]
    have ht : uhsHeight q.1 ≠ 0 := uhsHeight_ne_zero q.1
    simp only [smul_neg, ← mul_smul]
    rw [← neg_smul, show -(-2 * uhsHeight q.1 * (uhsHeight q.1)⁻¹) = (2 : ℝ) by
      field_simp [ht]]
  · simp only [map_add, map_smul, prodVecT_mkProdVec, inner_zero_right, zero_sub, smul_eq_mul,
      mul_one]
    have ht : uhsHeight q.1 ≠ 0 := uhsHeight_ne_zero q.1
    field_simp [ht]
    ring
  · simp [prodVecY_mkProdVec]

private lemma covDerivPhi_mkProdVec_const (n : ℕ)
    {X : Π q : HypNegFourProdEuclideanModel n,
      TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q}
    (vx : EuclideanSpace ℝ (Fin n)) (vt : ℝ) (vy : EuclideanSpace ℝ (Fin n))
    (q : HypNegFourProdEuclideanModel n) :
    (prodKenmotsuStructure n).covDerivPhi X (fun z ↦ mkProdVec z vx vt vy) q =
      mkProdVec q 0 (-2 * inner ℝ (prodVecX q (X q)) vy)
        (((2 * uhsHeight q.1 ^ 2)⁻¹ * vt) • prodVecX q (X q)) := by
  let S := prodKenmotsuStructure n
  let J := 𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)
  let N := HypNegFourProdEuclideanModel n
  let _ : T2Space (HypNegFourModel n) :=
    (WithMetric.homeomorph (hyperbolicModelMetric n (by norm_num : (-4 : ℝ) < 0))).isEmbedding
      |>.t2Space
  have hcov := (leviCivitaConnection J N).isCovariantDerivativeOnUniv
  let f₁ : N → ℝ := fun z ↦ -2 * uhsHeight z.1
  let f₂ : N → ℝ := fun z ↦ (2 * uhsHeight z.1)⁻¹
  let B₁ : Π z : N, TangentSpace J z := fun z ↦ mkProdVec z vy 0 0
  let B₂ : Π z : N, TangentSpace J z := fun z ↦ mkProdVec z 0 0 vx
  have hφeq : (fun z ↦ S.φ z (mkProdVec z vx vt vy)) = f₁ • B₁ + f₂ • B₂ := by
    funext z
    simp only [Pi.add_apply, S, prodKenmotsuStructure_φ_eq, B₁, B₂]
    refine ext_prodVec z ?_ ?_ ?_ <;> simp [f₁, f₂, prodVecX_mkProdVec, prodVecT_mkProdVec,
      prodVecY_mkProdVec]
  have hf₁ : MDifferentiableAt J 𝓘(ℝ) f₁ q :=
    ((contMDiff_const.mul (contMDiff_uhsHeight n)) q).mdifferentiableAt (by simp)
  have hf₂ : MDifferentiableAt J 𝓘(ℝ) f₂ q :=
    (((contMDiff_const.mul (contMDiff_uhsHeight n)).inv₀
      (fun z ↦ mul_ne_zero two_ne_zero (uhsHeight_ne_zero z.1))) q).mdifferentiableAt (by simp)
  have hB₁ : MDifferentiableAt J J.tangent (T% B₁) q :=
    (contMDiff_mkProdVec_const vy 0 0 q).mdifferentiableAt (by simp)
  have hB₂ : MDifferentiableAt J J.tangent (T% B₂) q :=
    (contMDiff_mkProdVec_const 0 0 vx q).mdifferentiableAt (by simp)
  have hsum := congrArg (fun L : TangentSpace J q →L[ℝ] TangentSpace J q ↦ L (X q))
    (hcov.add (hf₁.smul_section hB₁) (hf₂.smul_section hB₂) (mem_univ q))
  have hl₁ := congrArg (fun L : TangentSpace J q →L[ℝ] TangentSpace J q ↦ L (X q))
    (hcov.leibniz hB₁ hf₁ (mem_univ q))
  have hl₂ := congrArg (fun L : TangentSpace J q →L[ℝ] TangentSpace J q ↦ L (X q))
    (hcov.leibniz hB₂ hf₂ (mem_univ q))
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at hsum hl₁ hl₂
  have hdf₁ : mvfderiv J f₁ q (X q) = -2 * prodVecT q (X q) := by
    have hm := congrArg (fun L : TangentSpace J q →L[ℝ] ℝ ↦ L (X q))
      (mvfderiv_mul (mdifferentiableAt_const (c := (-2 : ℝ)))
        ((contMDiff_uhsHeight n q).mdifferentiableAt (by simp)))
    simp only [add_apply, smul_apply, smul_eq_mul, mvfderiv_const, zero_apply, mul_zero,
      add_zero] at hm
    rw [show f₁ = (fun _ : N ↦ (-2 : ℝ)) * (fun z ↦ uhsHeight z.1) from rfl,
      hm, mvfderiv_uhsHeight]
  have hdf₂ : mvfderiv J f₂ q (X q) = -(2 * uhsHeight q.1 ^ 2)⁻¹ * prodVecT q (X q) := by
    have ht : uhsHeight q.1 ≠ 0 := uhsHeight_ne_zero q.1
    have hinv_d : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-((2 * uhsHeight q.1) ^ 2)⁻¹)
        (2 * uhsHeight q.1) :=
      hasDerivAt_inv (mul_ne_zero two_ne_zero ht)
    have h2 : MDifferentiableAt J 𝓘(ℝ) (fun z : N ↦ (2 : ℝ) * uhsHeight z.1) q :=
      ((contMDiff_const.mul (contMDiff_uhsHeight n)) q).mdifferentiableAt (by simp)
    have hcomp : mvfderiv J (fun z : N ↦ ((2 : ℝ) * uhsHeight z.1)⁻¹) q (X q) =
        mvfderiv 𝓘(ℝ) Inv.inv (2 * uhsHeight q.1)
          (mfderiv J 𝓘(ℝ) (fun z : N ↦ (2 : ℝ) * uhsHeight z.1) q (X q)) :=
      mvfderiv_comp_apply q hinv_d.hasFDerivAt.differentiableAt.mdifferentiableAt h2 (X q)
    have hm := congrArg (fun L : TangentSpace J q →L[ℝ] ℝ ↦ L (X q))
      (mvfderiv_mul (mdifferentiableAt_const (c := (2 : ℝ)))
        ((contMDiff_uhsHeight n q).mdifferentiableAt (by simp)))
    simp only [add_apply, smul_apply, smul_eq_mul, mvfderiv_const, zero_apply, mul_zero,
      add_zero] at hm
    rw [show f₂ = fun z : N ↦ ((2 : ℝ) * uhsHeight z.1)⁻¹ from rfl,
      hcomp, mvfderiv_eq_fderiv, hinv_d.hasFDerivAt.fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.toSpanSingleton_apply]
    change mvfderiv J (fun z : N ↦ (2 : ℝ) * uhsHeight z.1) q (X q) •
        (-((2 * uhsHeight q.1) ^ 2)⁻¹) = _
    rw [show (fun z : N ↦ (2 : ℝ) * uhsHeight z.1) =
        (fun _ : N ↦ (2 : ℝ)) * (fun z ↦ uhsHeight z.1) from rfl, hm, mvfderiv_uhsHeight,
      smul_eq_mul]
    field_simp [ht]
  rw [AlmostContactMetricStructure.covDerivPhi_def, hφeq, hsum, hl₁, hl₂, hdf₁, hdf₂,
    leviCivitaConnection_mkProdVec_const, leviCivitaConnection_mkProdVec_const,
    leviCivitaConnection_mkProdVec_const]
  have ht : uhsHeight q.1 ≠ 0 := uhsHeight_ne_zero q.1
  refine ext_prodVec q ?_ ?_ ?_
  · simp only [map_add, map_sub, map_smul, prodKenmotsuStructure_φ_eq, prodVecX_mkProdVec,
      prodVecY_mkProdVec, B₁, B₂, f₁, f₂, zero_smul, smul_zero, sub_zero, add_zero]
    have hcoeff : -2 * uhsHeight q.1 * ((uhsHeight q.1)⁻¹ * -prodVecT q (X q)) +
        (-2 * prodVecT q (X q)) = 0 := by
      field_simp [ht]; ring
    simp only [← mul_smul]
    rw [← add_smul, hcoeff, zero_smul]
  · simp only [map_add, map_sub, map_smul, prodKenmotsuStructure_φ_eq, prodVecT_mkProdVec,
      B₁, B₂, f₁, f₂, mul_zero, sub_zero, smul_eq_mul, add_zero, inner_zero_right]
    field_simp [ht]
  · simp only [map_add, map_sub, map_smul, prodKenmotsuStructure_φ_eq, prodVecX_mkProdVec,
      prodVecY_mkProdVec, B₁, B₂, f₁, f₂, smul_zero, zero_smul, add_zero, zero_add]
    have hcoeff1 : -(2 * uhsHeight q.1 ^ 2)⁻¹ * prodVecT q (X q) -
        (2 * uhsHeight q.1)⁻¹ * ((uhsHeight q.1)⁻¹ * -prodVecT q (X q)) = 0 := by
      field_simp [ht]; ring
    have hcoeff2 : (2 * uhsHeight q.1)⁻¹ * ((uhsHeight q.1)⁻¹ * vt) =
        (2 * uhsHeight q.1 ^ 2)⁻¹ * vt := by
      field_simp [ht]
    simp only [smul_sub, ← mul_smul]
    rw [← sub_add, ← sub_smul, hcoeff1, zero_smul, zero_add, hcoeff2]

private lemma covDerivPhi_prodKenmotsuStructure (n : ℕ)
    {X Y : Π q : HypNegFourProdEuclideanModel n,
      TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q}
    (_hX : ContMDiff (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
      (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)).tangent ∞ (T% X))
    (hY : ContMDiff (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
      (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)).tangent ∞ (T% Y))
    (q : HypNegFourProdEuclideanModel n) :
    (prodKenmotsuStructure n).covDerivPhi X Y q =
      mkProdVec q 0 (-2 * inner ℝ (prodVecX q (X q)) (prodVecY q (Y q)))
        (((2 * uhsHeight q.1 ^ 2)⁻¹ * prodVecT q (Y q)) • prodVecX q (X q)) := by
  let S := prodKenmotsuStructure n
  let J := 𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)
  let N := HypNegFourProdEuclideanModel n
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let Yx : Fin n → Π z : N, TangentSpace J z := fun i z ↦
    (prodVecX z (Y z)).ofLp i • mkProdVec z (e i) 0 0
  let Yt : Π z : N, TangentSpace J z := fun z ↦ prodVecT z (Y z) • mkProdVec z 0 1 0
  let Yy : Fin n → Π z : N, TangentSpace J z := fun i z ↦
    (prodVecY z (Y z)).ofLp i • mkProdVec z 0 0 (e i)
  have hYx_sm (i : Fin n) : ContMDiff J J.tangent ∞ (T% (Yx i)) := fun z ↦
    ((contMDiff_prodVecX_coord hY i z).smul_section
      (contMDiff_mkProdVec_const (e i) 0 0 z)).contMDiffWithinAt
  have hYt_sm : ContMDiff J J.tangent ∞ (T% Yt) := fun z ↦
    ((contMDiff_prodVecT_apply hY z).smul_section
      (contMDiff_mkProdVec_const 0 1 0 z)).contMDiffWithinAt
  have hYy_sm (i : Fin n) : ContMDiff J J.tangent ∞ (T% (Yy i)) := fun z ↦
    ((contMDiff_prodVecY_coord hY i z).smul_section
      (contMDiff_mkProdVec_const 0 0 (e i) z)).contMDiffWithinAt
  have hYsum : Y = (∑ i ∈ Finset.univ, Yx i) + Yt + ∑ i ∈ Finset.univ, Yy i := by
    funext z
    refine ext_prodVec z ?_ ?_ ?_
    · simp only [Yx, Yt, Yy, Pi.add_apply, Finset.sum_apply, map_add, map_sum, map_smul,
        prodVecX_mkProdVec, smul_zero, Finset.sum_const_zero, add_zero]
      have hs := e.sum_repr (prodVecX z (Y z))
      simpa only [e, EuclideanSpace.basisFun_repr] using hs.symm
    · simp [Yx, Yt, Yy, prodVecT_mkProdVec]
    · simp only [Yx, Yt, Yy, Pi.add_apply, Finset.sum_apply, map_add, map_sum, map_smul,
        prodVecY_mkProdVec, smul_zero, Finset.sum_const_zero, zero_add]
      have hs := e.sum_repr (prodVecY z (Y z))
      simpa only [e, EuclideanSpace.basisFun_repr] using hs.symm
  have hsum_cov : ∀ {s : Finset (Fin n)} (F : Fin n → Π z : N, TangentSpace J z),
      (∀ i ∈ s, ContMDiff J J.tangent ∞ (T% (F i))) →
      S.covDerivPhi X (∑ i ∈ s, F i) q = ∑ i ∈ s, S.covDerivPhi X (F i) q := by
    intro s F hF
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, AlmostContactMetricStructure.covDerivPhi_def]
      have hz : (fun y ↦ S.φ y ((0 : Π z : N, TangentSpace J z) y)) = 0 :=
        funext fun y ↦ map_zero _
      have hcov := (leviCivitaConnection J N).isCovariantDerivativeOnUniv
      rw [hz, hcov.zero (mem_univ q), zero_apply, map_zero, sub_self]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have ha' := hF a (Finset.mem_insert_self a s)
      have hs' : ContMDiff J J.tangent ∞ (T% (∑ i ∈ s, F i)) := fun z ↦ by
        simpa only [Finset.sum_apply] using ContMDiffAt.sum_section (s := s) fun i hi ↦
          hF i (Finset.mem_insert_of_mem hi) z
      rw [S.covDerivPhi_add_right X ha' hs' q, ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]
  have hS1 : ContMDiff J J.tangent ∞ (T% (∑ i ∈ Finset.univ, Yx i)) := fun z ↦ by
    simpa only [Finset.sum_apply] using ContMDiffAt.sum_section (s := Finset.univ)
      fun i _ ↦ hYx_sm i z
  have hS2 : ContMDiff J J.tangent ∞ (T% (∑ i ∈ Finset.univ, Yy i)) := fun z ↦ by
    simpa only [Finset.sum_apply] using ContMDiffAt.sum_section (s := Finset.univ)
      fun i _ ↦ hYy_sm i z
  conv_lhs => rw [hYsum]
  rw [S.covDerivPhi_add_right X (hS1.add_section hYt_sm) hS2 q,
    S.covDerivPhi_add_right X hS1 hYt_sm q,
    hsum_cov Yx (fun i _ ↦ hYx_sm i), hsum_cov Yy (fun i _ ↦ hYy_sm i)]
  have h1 (i : Fin n) : S.covDerivPhi X (Yx i) q = 0 := by
    rw [show Yx i = (fun z ↦ (prodVecX z (Y z)).ofLp i) •
          fun z ↦ mkProdVec z (e i) 0 0 from rfl,
      S.covDerivPhi_smul_right X (contMDiff_prodVecX_coord hY i)
        (contMDiff_mkProdVec_const _ _ _) q,
      covDerivPhi_mkProdVec_const]
    simp
  have h2 : S.covDerivPhi X Yt q =
      mkProdVec q 0 0 (((2 * uhsHeight q.1 ^ 2)⁻¹ * prodVecT q (Y q)) • prodVecX q (X q)) := by
    rw [show Yt = (fun z ↦ prodVecT z (Y z)) • fun z ↦ mkProdVec z 0 1 0 from rfl,
      S.covDerivPhi_smul_right X (contMDiff_prodVecT_apply hY) (contMDiff_mkProdVec_const _ _ _) q,
      covDerivPhi_mkProdVec_const]
    refine ext_prodVec q (by simp [prodVecX_mkProdVec]) (by simp [prodVecT_mkProdVec]) ?_
    simp [prodVecY_mkProdVec, smul_smul, mul_comm]
  have h3 (i : Fin n) : S.covDerivPhi X (Yy i) q =
      mkProdVec q 0 (-2 * (prodVecY q (Y q)).ofLp i * inner ℝ (prodVecX q (X q)) (e i)) 0 := by
    rw [show Yy i = (fun z ↦ (prodVecY z (Y z)).ofLp i) •
          fun z ↦ mkProdVec z 0 0 (e i) from rfl,
      S.covDerivPhi_smul_right X (contMDiff_prodVecY_coord hY i)
        (contMDiff_mkProdVec_const _ _ _) q,
      covDerivPhi_mkProdVec_const]
    refine ext_prodVec q (by simp [prodVecX_mkProdVec]) ?_ (by simp [prodVecY_mkProdVec])
    simp [prodVecT_mkProdVec]; ring
  simp only [h1, Finset.sum_const_zero, zero_add, h2, h3]
  refine ext_prodVec q (by simp [prodVecX_mkProdVec]) ?_ (by simp [prodVecY_mkProdVec])
  simp only [map_add, map_sum, prodVecT_mkProdVec, zero_add]
  have hysum : prodVecY q (Y q) = ∑ i : Fin n, (prodVecY q (Y q)).ofLp i • e i := by
    have hs := e.sum_repr (prodVecY q (Y q))
    simpa only [e, EuclideanSpace.basisFun_repr] using hs.symm
  conv_rhs => rw [hysum, inner_sum]
  simp only [real_inner_smul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The canonical structure `prodKenmotsuStructure n` on `ℍ^{n+1}(-4) × ℝ^n` is almost Kenmotsu
(`dη = 0` and `dΦ = 2 η ∧ Φ`) for every `n : ℕ`. -/
theorem isAlmostKenmotsu_prodKenmotsuStructure (n : ℕ) :
    (prodKenmotsuStructure n).IsAlmostKenmotsu := by
  let S := prodKenmotsuStructure n
  rw [AlmostContactMetricStructure.isAlmostKenmotsu_iff]
  refine ⟨fun X Y hX hY q ↦ ?_, fun X Y Z hX hY hZ q ↦ ?_⟩
  · have hmul : 2 * S.extDerivEta X Y q =
        S.covDerivEta X Y q - S.covDerivEta Y X q := by
      rw [S.two_mul_extDerivEta, S.twoDEta_eq_covDerivEta hX hY q]
    rw [S.covDerivEta_eq_inner_covDeriv_ξ X hY q, S.covDerivEta_eq_inner_covDeriv_ξ Y hX q,
      leviCivitaConnection_prodKenmotsuStructure_ξ, leviCivitaConnection_prodKenmotsuStructure_ξ,
      inner_prodModel_eq, inner_prodModel_eq] at hmul
    simp only [prodVecX_mkProdVec, prodVecT_mkProdVec, prodVecY_mkProdVec, real_inner_smul_left,
      zero_mul, add_zero, inner_zero_left] at hmul
    rw [real_inner_comm (prodVecX q (X q)) (prodVecX q (Y q))] at hmul
    linarith
  · rw [S.extDerivPhi_eq_covDerivPhi hX hY hZ q,
      covDerivPhi_prodKenmotsuStructure n hX hZ q,
      covDerivPhi_prodKenmotsuStructure n hY hX q,
      covDerivPhi_prodKenmotsuStructure n hZ hY q,
      AlmostContactMetricStructure.etaWedgePhi_def]
    simp only [AlmostContactMetricStructure.fundamentalForm_def, prodKenmotsuStructure_η_eq,
      prodKenmotsuStructure_φ_eq]
    rw [inner_prodModel_eq, inner_prodModel_eq, inner_prodModel_eq,
      inner_prodModel_eq, inner_prodModel_eq, inner_prodModel_eq]
    simp only [prodVecX_mkProdVec, prodVecT_mkProdVec, prodVecY_mkProdVec,
      real_inner_smul_right, inner_zero_right, zero_add]
    rw [real_inner_comm (prodVecY q (Y q)) (prodVecX q (Z q)),
      real_inner_comm (prodVecY q (Z q)) (prodVecX q (X q)),
      real_inner_comm (prodVecY q (X q)) (prodVecX q (Y q)),
      real_inner_comm (prodVecX q (Y q)) (prodVecY q (Z q)),
      real_inner_comm (prodVecX q (Z q)) (prodVecY q (X q)),
      real_inner_comm (prodVecX q (X q)) (prodVecY q (Y q))]
    have ht : uhsHeight q.1 ≠ 0 := uhsHeight_ne_zero q.1
    field_simp [ht]
    ring

private lemma prodKenmotsuStructure_hPrime_apply (n : ℕ) (q : HypNegFourProdEuclideanModel n)
    (u : TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q) :
    (prodKenmotsuStructure n).hPrime q u = mkProdVec q (prodVecX q u) 0 (-prodVecY q u) := by
  let _ : T2Space (HypNegFourModel n) :=
    (WithMetric.homeomorph (hyperbolicModelMetric n
      (by norm_num : (-4 : ℝ) < 0))).isEmbedding.t2Space
  have hcov := (isAlmostKenmotsu_prodKenmotsuStructure n).covDeriv_ξ_eq_hPrime q u
  have h1 : (prodKenmotsuStructure n).hPrime q u =
      leviCivitaConnection (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
        (HypNegFourProdEuclideanModel n) (prodKenmotsuStructure n).ξ q u -
        u + (prodKenmotsuStructure n).η q u • (prodKenmotsuStructure n).ξ q := by
    rw [hcov]; abel
  rw [h1, leviCivitaConnection_prodKenmotsuStructure_ξ, prodKenmotsuStructure_η_eq,
    prodKenmotsuStructure_ξ_eq]
  refine ext_prodVec q ?_ ?_ ?_
  · simp [prodVecX_mkProdVec]; module
  · simp only [map_add, map_sub, map_smul, prodVecT_mkProdVec, zero_sub, smul_eq_mul]
    have ht : uhsHeight q.1 ≠ 0 := uhsHeight_ne_zero q.1
    field_simp [ht]
    ring
  · simp [prodVecY_mkProdVec]

/-- On `ℍ^{n+1}(-4) × ℝ^n` with `n ≥ 1`, the tensor `h'` of `prodKenmotsuStructure n` is nowhere
zero. -/
theorem prodKenmotsuStructure_hPrime_ne_zero (n : ℕ) (hn : 1 ≤ n)
    (q : HypNegFourProdEuclideanModel n) :
    (prodKenmotsuStructure n).hPrime q ≠ 0 := by
  intro h0
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he := congrArg (prodVecY q)
    (DFunLike.congr_fun h0 (mkProdVec q 0 0 e₀))
  rw [prodKenmotsuStructure_hPrime_apply, prodVecY_mkProdVec, prodVecY_mkProdVec,
    LinearMap.zero_apply, map_zero, neg_eq_zero] at he
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp ⟨0, hn⟩) he
  simp [e₀] at hcoord

private lemma curvatureTensor_hypNegFourModel (n : ℕ) [T2Space (HypNegFourModel n)]
    (x₁ : HypNegFourModel n) (u v w : TangentSpace 𝓘(ℝ, HypNegFourModelVec n) x₁) :
    (leviCivitaConnection 𝓘(ℝ, HypNegFourModelVec n) (HypNegFourModel n)).curvatureTensor
        x₁ u v w =
      (-4 : ℝ) • (inner ℝ v w • u - inner ℝ u w • v) := by
  let gH := hyperbolicModelMetric n (by norm_num : (-4 : ℝ) < 0)
  let _ : RiemannianBundle (fun y : UpperHalfSpace (EuclideanSpace ℝ (Fin n)) ↦
      TangentSpace 𝓘(ℝ, HypNegFourModelVec n) y) := ⟨gH.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, HypNegFourModelVec n) ∞ (HypNegFourModelVec n)
      (fun y : UpperHalfSpace (EuclideanSpace ℝ (Fin n)) ↦
        TangentSpace 𝓘(ℝ, HypNegFourModelVec n) y) :=
    Bundle.instIsContMDiffRiemannianBundle gH
  let Φ : RiemannianIsometry 𝓘(ℝ, HypNegFourModelVec n) 𝓘(ℝ, HypNegFourModelVec n)
      (HypNegFourModel n) (UpperHalfSpace (EuclideanSpace ℝ (Fin n))) :=
    { toDiffeomorph := WithMetric.diffeomorph gH ∞
      inner_mfderiv' := fun x a b ↦ by
        rw [show ⇑(WithMetric.diffeomorph gH ∞) = WithMetric.ofWithMetric from
          WithMetric.coe_diffeomorph ∞, WithMetric.inner_def]
        rfl }
  have hK : (leviCivitaConnection 𝓘(ℝ, HypNegFourModelVec n)
      (HypNegFourModel n)).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, HypNegFourModelVec n)) (-4) :=
    (Φ.hasConstantSectionalCurvature_iff (-4)).1
      (hasConstantSectionalCurvature_hyperbolicModel n (by norm_num : (-4 : ℝ) < 0))
  exact (hK.hasSectionalCurvatureAt x₁).curvatureTensor_eq_smul_inner_sub
    (torsion_leviCivitaConnection_eq_zero _) u v w

private lemma curvatureTensor_prodModel_ξ (n : ℕ) [T2Space (HypNegFourModel n)]
    (q : HypNegFourProdEuclideanModel n)
    (u v : TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q) :
    (leviCivitaConnection (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n))
        (HypNegFourProdEuclideanModel n)).curvatureTensor
      q u v ((prodKenmotsuStructure n).ξ q) =
      mkProdVec q
        ((-4 : ℝ) • ((prodKenmotsuStructure n).η q v • prodVecX q u -
          (prodKenmotsuStructure n).η q u • prodVecX q v))
        ((-4 : ℝ) * ((prodKenmotsuStructure n).η q v * prodVecT q u -
          (prodKenmotsuStructure n).η q u * prodVecT q v))
        0 := by
  let S := prodKenmotsuStructure n
  have hξ2 : (tangentSpaceProdEquiv q (S.ξ q)).2 = 0 := by
    rw [prodKenmotsuStructure_ξ_eq, tangentSpaceProdEquiv_mkProdVec]
    simp
  have hinner1 (w : TangentSpace (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) q) :
      inner ℝ (tangentSpaceProdEquiv q w).1 (tangentSpaceProdEquiv q (S.ξ q)).1 = S.η q w := by
    rw [← S.inner_ξ_right q w, inner_tangentSpace_prod, hξ2, inner_zero_right, add_zero]
  apply (tangentSpaceProdEquiv q).injective
  rw [tangentSpaceProdEquiv_curvatureTensor_leviCivitaConnection_prod,
    curvatureTensor_hypNegFourModel, hξ2, map_zero, tangentSpaceProdEquiv_mkProdVec]
  rw [hinner1 v, hinner1 u]
  apply Prod.ext
  · dsimp only
    apply (tangentSpaceCastModel 𝓘(ℝ, HypNegFourModelVec n) q.1).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    apply (WithLp.ext_iff 2).2
    refine Prod.ext ?_ ?_
    · simp only [map_sub, map_smul, WithLp.ofLp_smul, WithLp.ofLp_sub, Prod.smul_fst, Prod.fst_sub]
      rfl
    · simp only [map_sub, map_smul, WithLp.ofLp_smul, WithLp.ofLp_sub, Prod.smul_snd, Prod.snd_sub,
        smul_eq_mul]
      rfl
  · simp

/-- `prodKenmotsuStructure n` is a `(-2, -2)'`-almost Kenmotsu manifold for every `n : ℕ`. -/
theorem isKappaMuPrimeAlmostKenmotsu_prodKenmotsuStructure (n : ℕ) :
    let _ : T2Space (HypNegFourModel n) :=
      (WithMetric.homeomorph (hyperbolicModelMetric n
        (by norm_num : (-4 : ℝ) < 0))).isEmbedding.t2Space
    (prodKenmotsuStructure n).IsKappaMuPrimeAlmostKenmotsu (-2) (-2) := by
  let _ : T2Space (HypNegFourModel n) :=
    (WithMetric.homeomorph (hyperbolicModelMetric n
      (by norm_num : (-4 : ℝ) < 0))).isEmbedding.t2Space
  rw [AlmostContactMetricStructure.isKappaMuPrimeAlmostKenmotsu_iff]
  refine ⟨isAlmostKenmotsu_prodKenmotsuStructure n, fun q u v ↦ ?_⟩
  rw [curvatureTensor_prodModel_ξ, prodKenmotsuStructure_hPrime_apply,
    prodKenmotsuStructure_hPrime_apply]
  refine ext_prodVec q ?_ ?_ ?_
  · simp only [map_add, map_sub, map_smul, prodVecX_mkProdVec]
    module
  · simp only [map_add, map_sub, map_smul, prodVecT_mkProdVec, smul_eq_mul,
      prodKenmotsuStructure_η_eq]
    ring
  · simp only [map_add, map_sub, map_smul, prodVecY_mkProdVec]
    module

end ProductModelStructure

end Papers.arxiv_2005_02322

end
