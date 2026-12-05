module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dibakar Dey, Pradip Majhi, "Almost Kenmotsu
   metric as quasi Yamabe soliton", arXiv:2005.01552v1, https://arxiv.org/abs/2005.01552v1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_01552.AlmostKenmotsu

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tensoriality

/-!
# Curvature and Covariant Derivatives of `(k, μ)'`-Almost Kenmotsu Manifolds

This module formalizes the Section 2 structure, spectral, covariant-derivative, and Ricci
curvature identities for `(k, μ)'`-almost Kenmotsu manifolds (`arXiv:2005.01552`,
`(2.7)`–`(2.12)`), including the Dileo–Pastore spectral and covariant-derivative theorems and the
Wang–Liu Ricci operator and scalar curvature formulas:

1. **Covariant derivative of `h'`**: `covDerivHPrime`, tensoriality, and symmetry.
2. **Nullity curvature and Jacobi operator (`\label{2.10}`–`\label{2.12}`)**:
   `IsKappaMuPrimeAlmostKenmotsu.curvatureTensor_ξ`, `curvatureTensor_ξ_left`, `jacobiOp_eq`, and
   `ricciTensor_ξ`.
3. **Quadratic identity `(2.7)` and Dileo–Pastore spectral theory**:
   `IsKappaMuPrimeAlmostKenmotsu.hPrimeOp_sq`, `hOp_sq`, `hOp_eq_zero_iff_hPrimeOp_eq_zero`,
   `k_lt_neg_one`, `hPrimeOp_ne_zero_at`, `ker_hPrimeOp`, `exists_eigenvector_pos`,
   `exists_eigenvector_neg`, and `spectrum_hPrimeOp`.
4. **Parameter rigidity and covariant derivatives of `h'` and `φ`**:
   `IsKappaMuPrimeAlmostKenmotsu.mu_eq_neg_two`, `covDerivHPrime_ξ_right`,
   `covDerivHPrime_ξ_left_eq`, `covDerivHPrime_ξ_left`, `covDerivHPrime_eq`, and `covDerivPhi_eq`.
5. **Wang–Liu Ricci operator (`\label{2.9}`) and scalar curvature**:
   `IsKappaMuPrimeAlmostKenmotsu.ricciOperator_eq`, `ricciTensor_eq`, and `scalarCurvature_eq`.

## Source correspondence

- `main.tex` (`arXiv:2005.01552`, Section 2):
  - `\label{2.7}`: `IsKappaMuPrimeAlmostKenmotsu.hPrimeOp_sq`, `hOp_sq`,
    `hOp_eq_zero_iff_hPrimeOp_eq_zero`.
  - `\label{2.9}` (Wang–Liu): `IsKappaMuPrimeAlmostKenmotsu.ricciOperator_eq`,
    `IsKappaMuPrimeAlmostKenmotsu.ricciTensor_eq`,
    `IsKappaMuPrimeAlmostKenmotsu.scalarCurvature_eq`.
  - `\label{2.10}`: `IsKappaMuPrimeAlmostKenmotsu.curvatureTensor_ξ`,
    `IsKappaMuPrimeAlmostKenmotsu.jacobiOp_eq`.
  - `\label{2.11}`: `IsKappaMuPrimeAlmostKenmotsu.curvatureTensor_ξ_left`.
  - `\label{2.12}`: `IsKappaMuPrimeAlmostKenmotsu.ricciTensor_ξ`.
  - Dileo–Pastore results cited in Section 2: `IsKappaMuPrimeAlmostKenmotsu.k_lt_neg_one`,
    `hPrimeOp_ne_zero_at`, `ker_hPrimeOp`, `exists_eigenvector_pos`, `exists_eigenvector_neg`,
    `spectrum_hPrimeOp`, `mu_eq_neg_two`, `covDerivHPrime_ξ_right`, `covDerivHPrime_ξ_left_eq`,
    `covDerivHPrime_ξ_left`, `covDerivHPrime_eq`, `covDerivPhi_eq`.
-/

public section

open Bundle CovariantDerivative FiberBundle TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace Papers.arxiv_2005_01552

/-! ### 1. Covariant derivative of `h'` -/

section CovDerivHPrime

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The covariant derivative `(∇_X h') Y = ∇_X (h' Y) - h' (∇_X Y)` of the tensor field `h'`. -/
def covDerivHPrime (S : AlmostContactMetricStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  leviCivitaConnection I M (fun y ↦ hPrimeOp S y (Y y)) x (X x) -
    hPrimeOp S x (leviCivitaConnection I M Y x (X x))

/-- Unfolding lemma for `covDerivHPrime`. -/
theorem covDerivHPrime_def (S : AlmostContactMetricStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    covDerivHPrime S X Y x =
      leviCivitaConnection I M (fun y ↦ hPrimeOp S y (Y y)) x (X x) -
        hPrimeOp S x (leviCivitaConnection I M Y x (X x)) := by rfl

/-- Additivity of `covDerivHPrime` in its first vector-field argument. -/
theorem covDerivHPrime_add_left (S : AlmostContactMetricStructure I M)
    (X₁ X₂ Y : Π x : M, TangentSpace I x) (x : M) :
    covDerivHPrime S (X₁ + X₂) Y x = covDerivHPrime S X₁ Y x + covDerivHPrime S X₂ Y x := by
  simp only [covDerivHPrime_def, Pi.add_apply, map_add]; module

/-- Function-scalar linearity of `covDerivHPrime` in its first vector-field argument. -/
theorem covDerivHPrime_smul_left (S : AlmostContactMetricStructure I M) (f : M → ℝ)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    covDerivHPrime S (f • X) Y x = f x • covDerivHPrime S X Y x := by
  simp only [covDerivHPrime_def, Pi.smul_apply', map_smul, smul_sub]

/-- Pointwise congruence of `covDerivHPrime` in its first vector-field argument. -/
theorem covDerivHPrime_congr_left (S : AlmostContactMetricStructure I M)
    {X₁ X₂ : Π x : M, TangentSpace I x} (Y : Π x : M, TangentSpace I x) (x : M)
    (hx : X₁ x = X₂ x) : covDerivHPrime S X₁ Y x = covDerivHPrime S X₂ Y x := by
  simp only [covDerivHPrime_def, hx]

/-- Additivity of `covDerivHPrime` in its second (differentiated) smooth vector-field argument. -/
theorem covDerivHPrime_add_right (S : AlmostContactMetricStructure I M)
    (X : Π x : M, TangentSpace I x) {Y Z : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    covDerivHPrime S X (Y + Z) x = covDerivHPrime S X Y x + covDerivHPrime S X Z x := by
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)
  rw [covDerivHPrime_def, show (fun y ↦ hPrimeOp S y ((Y + Z) y)) =
      (fun y ↦ hPrimeOp S y (Y y)) + fun y ↦ hPrimeOp S y (Z y) from
      funext fun y ↦ by simp [map_add],
    hcov.add ((contMDiff_hPrimeOp_apply S hY).mdifferentiableAt (by simp))
      ((contMDiff_hPrimeOp_apply S hZ).mdifferentiableAt (by simp)) (Set.mem_univ x),
    hcov.add (hY.mdifferentiableAt (by simp)) (hZ.mdifferentiableAt (by simp)) (Set.mem_univ x),
    add_apply, add_apply, map_add, covDerivHPrime_def, covDerivHPrime_def]; module

/-- Function-scalar linearity of `covDerivHPrime` in its second smooth vector-field argument. -/
theorem covDerivHPrime_smul_right (S : AlmostContactMetricStructure I M)
    (X : Π x : M, TangentSpace I x) {f : M → ℝ} {Y : Π x : M, TangentSpace I x}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hY : CMDiff ∞ (T% Y)) (x : M) :
    covDerivHPrime S X (f • Y) x = f x • covDerivHPrime S X Y x := by
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)
  have hfd : MDiffAt f x := hf.contMDiffAt.mdifferentiableAt (by simp)
  rw [covDerivHPrime_def, show (fun y ↦ hPrimeOp S y ((f • Y) y)) =
      f • fun y ↦ hPrimeOp S y (Y y) from funext fun y ↦ by simp [map_smul],
    hcov.leibniz ((contMDiff_hPrimeOp_apply S hY).mdifferentiableAt (by simp)) hfd
      (Set.mem_univ x),
    hcov.leibniz (hY.mdifferentiableAt (by simp)) hfd (Set.mem_univ x), add_apply, add_apply,
    smul_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, map_smul, covDerivHPrime_def,
    smul_sub]; module

/-- Tensoriality of `covDerivHPrime` in its second smooth vector-field argument. -/
theorem covDerivHPrime_congr_right (S : AlmostContactMetricStructure I M)
    (X : Π x : M, TangentSpace I x) {Y₁ Y₂ : Π x : M, TangentSpace I x}
    (hY₁ : CMDiff ∞ (T% Y₁)) (hY₂ : CMDiff ∞ (T% Y₂)) (x : M) (hy : Y₁ x = Y₂ x) :
    covDerivHPrime S X Y₁ x = covDerivHPrime S X Y₂ x :=
  TauCeti.Manifold.eq_of_contMDiff_tensorial (I := I) (G := E) (W := TangentSpace I)
    (fun Z ↦ covDerivHPrime S X Z x) x (fun hU hV ↦ covDerivHPrime_add_right S X hU hV x)
    (fun hf hU ↦ covDerivHPrime_smul_right S X hf hU x) hY₁ hY₂ hy

/-- On an almost Kenmotsu manifold, `∇_X h'` is symmetric with respect to `g`:
`⟪(∇_X h') Y, Z⟫ = ⟪Y, (∇_X h') Z⟫`. -/
theorem IsAlmostKenmotsu.inner_covDerivHPrime_symm {S : AlmostContactMetricStructure I M}
    (hak : IsAlmostKenmotsu S) (X : Π x : M, TangentSpace I x)
    {Y Z : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    inner ℝ (covDerivHPrime S X Y x) (Z x) = inner ℝ (Y x) (covDerivHPrime S X Z x) := by
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have h1 := hmc.mvfderiv_inner_eq X ((contMDiff_hPrimeOp_apply S hY).mdifferentiableAt (by simp))
    (hZ.mdifferentiableAt (by simp)) (x := x)
  have h2 := hmc.mvfderiv_inner_eq X (hY.mdifferentiableAt (by simp))
    ((contMDiff_hPrimeOp_apply S hZ).mdifferentiableAt (by simp)) (x := x)
  rw [show (fun y ↦ inner ℝ (hPrimeOp S y (Y y)) (Z y)) =
      fun y ↦ inner ℝ (Y y) (hPrimeOp S y (Z y)) from
      funext fun y ↦ hak.isSymmetric_hPrimeOp y (Y y) (Z y), h2] at h1
  dsimp only at h1
  rw [← hak.isSymmetric_hPrimeOp x (cov Y x (X x)) (Z x),
    hak.isSymmetric_hPrimeOp x (Y x) (cov Z x (X x))] at h1
  rw [covDerivHPrime_def, covDerivHPrime_def, inner_sub_left, inner_sub_right]; linarith

end CovDerivHPrime

namespace IsKappaMuPrimeAlmostKenmotsu

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {S : AlmostContactMetricStructure I M} {k mu : ℝ}

/-! ### 2. Nullity curvature, Jacobi operator, and Ricci contraction `(2.10)`–`(2.12)` -/

/-- Nullity curvature formula on `ξ` (`\label{2.10}`):
`R(u, v) ξ = k (η(v) u - η(u) v) + μ (η(v) h' u - η(u) h' v)`. -/
theorem curvatureTensor_ξ (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (x : M)
    (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (S.ξ x) =
      k • (S.η x v • u - S.η x u • v) +
        mu • (S.η x v • hPrimeOp S x u - S.η x u • hPrimeOp S x v) := by
  simpa only [S.inner_ξ_right] using
    (mem_kappaMuPrimeNullityDist_iff S k mu x (S.ξ x)).1 (hkm.ξ_mem_nullity x) u v

/-- Dual nullity curvature formula `R(ξ, u) v` (`\label{2.11}`):
`R(ξ, u) v = k (⟪u, v⟫ ξ - η(v) u) + μ (⟪h' u, v⟫ ξ - η(v) h' u)`. -/
theorem curvatureTensor_ξ_left (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (x : M)
    (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x (S.ξ x) u v =
      k • (inner ℝ u v • S.ξ x - S.η x v • u) +
        mu • (inner ℝ (hPrimeOp S x u) v • S.ξ x - S.η x v • hPrimeOp S x u) := by
  apply ext_inner_right ℝ; intro w
  rw [(isMetricCompatible_leviCivitaConnection (I := I) (M := M)).inner_curvatureTensor_swap_pairs
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (M := M) I) x (S.ξ x) u v w,
    hkm.curvatureTensor_ξ x v w]
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, S.inner_ξ_left]
  rw [hkm.isAlmostKenmotsu.isSymmetric_hPrimeOp x v u,
    hkm.isAlmostKenmotsu.isSymmetric_hPrimeOp x w u, real_inner_comm v u, real_inner_comm w u,
    real_inner_comm (hPrimeOp S x u) v, real_inner_comm (hPrimeOp S x u) w]; ring

/-- Jacobi operator formula `l u = -k φ² u + μ h' u` (`\label{2.10}` at `v = ξ`). -/
theorem jacobiOp_eq (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (x : M) (u : TangentSpace I x) :
    jacobiOp S x u = -k • S.φ x (S.φ x u) + mu • hPrimeOp S x u := by
  rw [jacobiOp_def, hkm.curvatureTensor_ξ x u (S.ξ x), S.η_ξ, one_smul, hPrimeOp_ξ, smul_zero,
    sub_zero, S.φ_apply_φ, neg_smul, smul_sub]; module

private theorem trace_hPrimeOp (hak : IsAlmostKenmotsu S) (x : M) :
    LinearMap.trace ℝ (TangentSpace I x) (hPrimeOp S x) = 0 := by
  rw [show hPrimeOp S x = (hOp S x).comp (S.φ x) from LinearMap.ext fun v ↦ hPrimeOp_def S x v,
    hak.trace_hOp_comp_φ_eq_zero x]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem finrank_tangentSpace_eq {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) :
    (Module.finrank ℝ (TangentSpace I x) : ℝ) = 2 * (n : ℝ) + 1 := by
  rw [(tangentSpaceCastModel I x).toLinearEquiv.finrank_eq, hdim]; push_cast; ring

/-- Ricci contraction along `ξ` (`\label{2.12}`):
`Ric(u, ξ) = 2 n k η(u)` when `dim E = 2n + 1`. -/
theorem ricciTensor_ξ (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u (S.ξ x) = (2 * (n : ℝ) * k) * S.η x u := by
  let L : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    (k * S.η x u) • LinearMap.id - (k • S.η x).smulRight u +
      (mu * S.η x u) • hPrimeOp S x - (mu • S.η x).smulRight (hPrimeOp S x u)
  rw [CovariantDerivative.ricciTensor_apply,
    show (((leviCivitaConnection I M).curvatureTensor x).flip u).flip (S.ξ x) = L from by
      ext w
      simp only [LinearMap.flip_apply, hkm.curvatureTensor_ξ x w u, L, LinearMap.sub_apply,
        LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.smulRight_apply]
      module]
  simp only [L, map_sub, map_add, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight,
    LinearMap.smul_apply, smul_eq_mul, trace_hPrimeOp hkm.isAlmostKenmotsu x, mul_zero,
    hkm.isAlmostKenmotsu.η_hPrimeOp x u, finrank_tangentSpace_eq (I := I) hdim x]; ring

/-! ### 3. Quadratic identity `(2.7)` and Dileo–Pastore spectral theory -/

/-- Quadratic identity `h'² u = (k + 1) φ² u` (`\label{2.7}`). -/
theorem hPrimeOp_sq (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (x : M) (u : TangentSpace I x) :
    hPrimeOp S x (hPrimeOp S x u) = (k + 1) • S.φ x (S.φ x u) := by
  have h5 := hkm.isAlmostKenmotsu.φ_jacobiOp_φ_sub_jacobiOp x u
  have hh'sq : hPrimeOp S x (hPrimeOp S x u) = hOp S x (hOp S x u) := by
    nth_rw 1 [hPrimeOp_def]; rw [hkm.isAlmostKenmotsu.φ_hPrimeOp]
  rw [hkm.jacobiOp_eq x (S.φ x u), hkm.jacobiOp_eq x u] at h5
  simp only [map_add, map_neg, map_smul, hkm.isAlmostKenmotsu.hPrimeOp_φ, S.φ_apply_φ, S.φ_ξ,
    smul_zero, add_zero, hkm.isAlmostKenmotsu.η_hPrimeOp, zero_smul, neg_neg] at h5
  have h2 : (2 : ℝ) • hPrimeOp S x (hPrimeOp S x u) = (2 : ℝ) • ((k + 1) • S.φ x (S.φ x u)) := by
    have h6 : (2 : ℝ) • (hOp S x (hOp S x u) - (-u + S.η x u • S.ξ x)) =
        (2 : ℝ) • (k • (-u + S.η x u • S.ξ x)) := by
      rw [two_smul ℝ, two_smul ℝ, ← two_smul ℕ (hOp S x (hOp S x u) - (-u + S.η x u • S.ξ x)),
        ← h5]; module
    rw [hh'sq, S.φ_apply_φ]; rw [smul_sub] at h6
    rw [add_smul, one_smul, smul_add, eq_add_of_sub_eq h6]
  exact smul_right_injective (TangentSpace I x) (by norm_num : (2 : ℝ) ≠ 0) h2

/-- Quadratic identity `h² u = (k + 1) φ² u` (`\label{2.7}`). -/
theorem hOp_sq (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (x : M) (u : TangentSpace I x) :
    hOp S x (hOp S x u) = (k + 1) • S.φ x (S.φ x u) := by
  rw [← hkm.hPrimeOp_sq x u]; nth_rw 1 [hPrimeOp_def]; rw [hkm.isAlmostKenmotsu.φ_hPrimeOp]

/-- Pointwise equivalence `h_x = 0 ↔ h'_x = 0` (`\label{2.7}`). -/
theorem hOp_at_eq_zero_iff_hPrimeOp_at_eq_zero (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu)
    (x : M) : hOp S x = 0 ↔ hPrimeOp S x = 0 :=
  ⟨fun h0 ↦ by ext u; rw [hPrimeOp_def, h0, LinearMap.zero_apply, LinearMap.zero_apply],
    fun h0 ↦ by ext u; rw [← hkm.isAlmostKenmotsu.φ_hPrimeOp x u, h0, LinearMap.zero_apply,
      map_zero]⟩

/-- Global equivalence `h = 0 ↔ h' = 0` (`\label{2.7}`). -/
theorem hOp_eq_zero_iff_hPrimeOp_eq_zero (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) :
    hOp S = 0 ↔ hPrimeOp S = 0 :=
  ⟨fun h0 ↦ funext fun x ↦ (hkm.hOp_at_eq_zero_iff_hPrimeOp_at_eq_zero x).mp (congrFun h0 x),
    fun h0 ↦ funext fun x ↦ (hkm.hOp_at_eq_zero_iff_hPrimeOp_at_eq_zero x).mpr (congrFun h0 x)⟩

private theorem exists_hPrimeOp_ne_zero (hh' : hPrimeOp S ≠ 0) :
    ∃ (x₀ : M) (u₀ : TangentSpace I x₀), hPrimeOp S x₀ u₀ ≠ 0 := by
  by_contra h; push Not at h; exact hh' (funext fun x ↦ LinearMap.ext (h x))

/-- If `h' ≠ 0` on a `(k, μ)'`-almost Kenmotsu manifold, then `k < -1` (Dileo–Pastore). -/
theorem k_lt_neg_one (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0) :
    k < -1 := by
  obtain ⟨x₀, u₀, hu₀⟩ := exists_hPrimeOp_ne_zero hh'
  have hsq : inner ℝ (hPrimeOp S x₀ u₀) (hPrimeOp S x₀ u₀) =
      -(k + 1) * inner ℝ (S.φ x₀ u₀) (S.φ x₀ u₀) := by
    rw [hkm.isAlmostKenmotsu.isSymmetric_hPrimeOp, hkm.hPrimeOp_sq, real_inner_smul_right,
      S.inner_φ_right]; ring
  have hpos : 0 < inner ℝ (hPrimeOp S x₀ u₀) (hPrimeOp S x₀ u₀) := by
    rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hu₀)
  have hnn : 0 ≤ inner ℝ (S.φ x₀ u₀) (S.φ x₀ u₀) := real_inner_self_nonneg
  nlinarith

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem finrank_ker_η (S : AlmostContactMetricStructure I M) (x : M) :
    1 + Module.finrank ℝ (LinearMap.ker (S.η x)) = Module.finrank ℝ E := by
  have hd := LinearMap.finrank_range_add_finrank_ker (S.η x)
  rwa [LinearMap.range_eq_top.mpr (fun c ↦ ⟨c • S.ξ x, by simp⟩), finrank_top, Module.finrank_self,
    (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq] at hd

private theorem two_le_finrank_of_hPrimeOp_ne_zero (_hkm : IsKappaMuPrimeAlmostKenmotsu S k mu)
    (hh' : hPrimeOp S ≠ 0) : 2 ≤ Module.finrank ℝ E := by
  obtain ⟨x₀, u₀, hu₀⟩ := exists_hPrimeOp_ne_zero hh'
  let v₀ : TangentSpace I x₀ := u₀ - S.η x₀ u₀ • S.ξ x₀
  have hvη : v₀ ∈ LinearMap.ker (S.η x₀) := by simp [v₀]
  have hv0 : (⟨v₀, hvη⟩ : LinearMap.ker (S.η x₀)) ≠ 0 := fun hv ↦ hu₀ <| by
    have hv' : v₀ = 0 := congrArg Subtype.val hv
    have hsub : hPrimeOp S x₀ v₀ = hPrimeOp S x₀ u₀ := by simp [v₀, map_sub, map_smul, hPrimeOp_ξ]
    rw [← hsub, hv', map_zero]
  have hker : 0 < Module.finrank ℝ (LinearMap.ker (S.η x₀)) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v₀, hvη⟩, hv0⟩
  have hd := finrank_ker_η S x₀; omega

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem exists_mem_ker_η_ne_zero (S : AlmostContactMetricStructure I M)
    (hdim : 2 ≤ Module.finrank ℝ E) (x : M) :
    ∃ v : TangentSpace I x, v ≠ 0 ∧ S.η x v = 0 := by
  have hd := finrank_ker_η S x
  obtain ⟨⟨v, hv⟩, hv0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega :
    0 < Module.finrank ℝ (LinearMap.ker (S.η x)))
  exact ⟨v, fun h ↦ hv0 (Subtype.ext h), LinearMap.mem_ker.mp hv⟩

/-- If `h' ≠ 0` globally on a `(k, μ)'`-almost Kenmotsu manifold, then `h'_x ≠ 0` everywhere. -/
theorem hPrimeOp_ne_zero_at (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    (x : M) : hPrimeOp S x ≠ 0 := by
  intro h0
  obtain ⟨v, hv0, hvη⟩ :=
    exists_mem_ker_η_ne_zero S (hkm.two_le_finrank_of_hPrimeOp_ne_zero hh') x
  have hsq := hkm.hPrimeOp_sq x v
  rw [h0, LinearMap.zero_apply, S.φ_apply_φ, hvη, zero_smul, add_zero] at hsq
  exact hv0 (neg_eq_zero.mp (smul_right_injective (TangentSpace I x)
    (ne_of_lt (by linarith [hkm.k_lt_neg_one hh'])) (hsq.symm.trans (smul_zero (k + 1)).symm)))

/-- Kernel of `h'_x` when `h' ≠ 0`: `h'_x u = 0 ↔ u = η(u) ξ`. -/
theorem ker_hPrimeOp (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    (x : M) (u : TangentSpace I x) : hPrimeOp S x u = 0 ↔ u = S.η x u • S.ξ x := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ by rw [hu, map_smul, hPrimeOp_ξ, smul_zero]⟩
  have hsq := hkm.hPrimeOp_sq x u; rw [hu, map_zero, S.φ_apply_φ] at hsq
  exact neg_add_eq_zero.mp (smul_right_injective (TangentSpace I x)
    (ne_of_lt (by linarith [hkm.k_lt_neg_one hh'])) (hsq.symm.trans (smul_zero (k + 1)).symm))

private theorem exists_eigenvectors_pos_neg (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu)
    (hh' : hPrimeOp S ≠ 0) (x : M) :
    (∃ u : TangentSpace I x, u ≠ 0 ∧ hPrimeOp S x u = Real.sqrt (-k - 1) • u) ∧
      (∃ v : TangentSpace I x, v ≠ 0 ∧ hPrimeOp S x v = (-Real.sqrt (-k - 1)) • v) := by
  let δ : ℝ := Real.sqrt (-k - 1)
  have hδ_sq : δ ^ 2 = -(k + 1) := by
    rw [Real.sq_sqrt (by linarith [hkm.k_lt_neg_one hh'])]; ring
  obtain ⟨v, hv0, hvη⟩ :=
    exists_mem_ker_η_ne_zero S (hkm.two_le_finrank_of_hPrimeOp_ne_zero hh') x
  have hsq : hPrimeOp S x (hPrimeOp S x v) = (δ ^ 2) • v := by
    rw [hkm.hPrimeOp_sq x v, S.φ_apply_φ, hvη, zero_smul, add_zero, hδ_sq, neg_smul, smul_neg]
  have hφ_ne : ∀ w : TangentSpace I x, w ≠ 0 → S.η x w = 0 → S.φ x w ≠ 0 := by
    intro w hw0 hwη hφw
    have hφ2 := S.φ_apply_φ x w; rw [hφw, map_zero, hwη, zero_smul, add_zero] at hφ2
    exact hw0 (neg_eq_zero.mp hφ2.symm)
  let u := hPrimeOp S x v + δ • v
  by_cases hu0 : u = 0
  · have hv_eig : hPrimeOp S x v = (-δ) • v := by
      simpa [← neg_smul] using eq_neg_of_add_eq_zero_left hu0
    exact ⟨⟨S.φ x v, hφ_ne v hv0 hvη, by
      rw [hkm.isAlmostKenmotsu.hPrimeOp_φ, hv_eig, map_smul, neg_smul, neg_neg]⟩,
      ⟨v, hv0, hv_eig⟩⟩
  · have huη : S.η x u = 0 := by simp [u, map_add, map_smul, hkm.isAlmostKenmotsu.η_hPrimeOp, hvη]
    have hu_eig : hPrimeOp S x u = δ • u := by
      simp only [u, map_add, map_smul, hsq, smul_add, smul_smul]; rw [← sq δ, add_comm]
    exact ⟨⟨u, hu0, hu_eig⟩, ⟨S.φ x u, hφ_ne u hu0 huη, by
      rw [hkm.isAlmostKenmotsu.hPrimeOp_φ, hu_eig, map_smul, neg_smul]⟩⟩

/-- Existence of a nonzero `(+√(-k - 1))`-eigenvector of `h'_x` when `h' ≠ 0`. -/
theorem exists_eigenvector_pos (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    (x : M) : ∃ u : TangentSpace I x, u ≠ 0 ∧ hPrimeOp S x u = Real.sqrt (-k - 1) • u :=
  (hkm.exists_eigenvectors_pos_neg hh' x).1

/-- Existence of a nonzero `(-√(-k - 1))`-eigenvector of `h'_x` when `h' ≠ 0`. -/
theorem exists_eigenvector_neg (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    (x : M) : ∃ v : TangentSpace I x, v ≠ 0 ∧ hPrimeOp S x v = (-Real.sqrt (-k - 1)) • v :=
  (hkm.exists_eigenvectors_pos_neg hh' x).2

/-- Spectrum of `h'_x` on a `(k, μ)'`-almost Kenmotsu manifold with `h' ≠ 0` (Dileo–Pastore):
`Spec(h'_x) = {0, √(-k - 1), -√(-k - 1)}`. -/
theorem spectrum_hPrimeOp (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    (x : M) (c : ℝ) :
    (∃ u : TangentSpace I x, u ≠ 0 ∧ hPrimeOp S x u = c • u) ↔
      c = 0 ∨ c = Real.sqrt (-k - 1) ∨ c = -Real.sqrt (-k - 1) := by
  constructor
  · rintro ⟨u, hu0, hu⟩
    by_cases hc : c = 0
    · exact Or.inl hc
    · have hη0 : S.η x u = 0 := by
        have h := congrArg (S.η x) hu
        rw [hkm.isAlmostKenmotsu.η_hPrimeOp, map_smul, smul_eq_mul] at h
        exact (mul_eq_zero.mp h.symm).resolve_left hc
      have hsq : (c ^ 2) • u = (-(k + 1)) • u := by
        rw [sq, mul_smul, ← hu, ← map_smul, ← hu, hkm.hPrimeOp_sq x u, S.φ_apply_φ, hη0,
          zero_smul, add_zero, smul_neg, neg_smul]
      exact Or.inr <| sq_eq_sq_iff_eq_or_eq_neg.mp <| by
        rw [smul_left_injective ℝ hu0 hsq, Real.sq_sqrt (by linarith [hkm.k_lt_neg_one hh'])]; ring
  · rintro (rfl | rfl | rfl)
    · exact ⟨S.ξ x, fun h0 ↦ by
        have hη := congrArg (S.η x) h0; simp only [S.η_ξ, map_zero] at hη; linarith,
        by simp [hPrimeOp_ξ]⟩
    · exact hkm.exists_eigenvector_pos hh' x
    · exact hkm.exists_eigenvector_neg hh' x

/-! ### 4. Parameter rigidity (`μ = -2`) and covariant derivatives of `h'` and `φ` -/

section CovDerivStructure

omit [T2Space M] in
private theorem cov_const_smul (c : ℝ) {Y : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (x : M) (u : TangentSpace I x) :
    leviCivitaConnection I M (fun y ↦ c • Y y) x u = c • leviCivitaConnection I M Y x u := by
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)
  rw [show (fun y ↦ c • Y y) = (fun _ : M ↦ c) • Y from rfl,
    hcov.leibniz (hY.mdifferentiableAt (by simp)) mdifferentiableAt_const (Set.mem_univ x),
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, mvfderiv_const c, zero_apply,
    zero_smul, add_zero]

private theorem covDerivHPrime_ξ_right_almostKenmotsu (hak : IsAlmostKenmotsu S)
    (X : Π x : M, TangentSpace I x) (x : M) :
    covDerivHPrime S X S.ξ x = -hPrimeOp S x (X x) - hPrimeOp S x (hPrimeOp S x (X x)) := by
  rw [covDerivHPrime_def, show (fun y ↦ hPrimeOp S y (S.ξ y)) = 0 from funext (hPrimeOp_ξ S),
    (leviCivitaConnection I M).zero, Pi.zero_apply, zero_apply, zero_sub,
    hak.leviCivitaConnection_ξ_eq_add_hPrimeOp, map_add, map_sub, map_smul, hPrimeOp_ξ,
    smul_zero, sub_zero]
  module

/-- Covariant derivative `(∇_X h') ξ = (k + 1) (X - η(X) ξ) - h' X` on a `(k, μ)'`-almost
Kenmotsu manifold. -/
theorem covDerivHPrime_ξ_right (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu)
    (X : Π x : M, TangentSpace I x) (x : M) :
    covDerivHPrime S X S.ξ x =
      (k + 1) • (X x - S.η x (X x) • S.ξ x) - hPrimeOp S x (X x) := by
  rw [covDerivHPrime_ξ_right_almostKenmotsu hkm.isAlmostKenmotsu, hkm.hPrimeOp_sq, S.φ_apply_φ]
  module

private theorem covDerivHPrime_sub_swap (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu)
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    covDerivHPrime S X Y x - covDerivHPrime S Y X x =
      (k + 1) • (S.η x (Y x) • X x - S.η x (X x) • Y x) +
        (mu + 1) • (S.η x (Y x) • hPrimeOp S x (X x) -
          S.η x (X x) • hPrimeOp S x (Y x)) := by
  let cov := leviCivitaConnection I M
  have hcov := cov.isCovariantDerivativeOn (s := Set.univ)
  have h1 := hkm.isAlmostKenmotsu.curvatureTensor_ξ_eq_covDeriv hX hY x
  have hrew : ∀ {A : Π y : M, TangentSpace I y} (hA : CMDiff ∞ (T% A))
      (B : Π y : M, TangentSpace I y),
      cov (fun y ↦ S.φ y (hOp S y (A y))) x (B x) - S.φ x (hOp S x (cov A x (B x))) =
        -covDerivHPrime S B A x := fun {A} hA B ↦ by
    rw [show (fun y ↦ S.φ y (hOp S y (A y))) = -fun y ↦ hPrimeOp S y (A y) from
        funext fun y ↦ hkm.isAlmostKenmotsu.φ_hOp y (A y),
      hcov.neg ((contMDiff_hPrimeOp_apply S hA).mdifferentiableAt (by simp)) (Set.mem_univ x),
      neg_apply, hkm.isAlmostKenmotsu.φ_hOp, covDerivHPrime_def]
    module
  rw [hrew hX Y, hrew hY X, hkm.isAlmostKenmotsu.φ_hOp, hkm.isAlmostKenmotsu.φ_hOp,
    hkm.curvatureTensor_ξ x (X x) (Y x)] at h1
  have h2 : covDerivHPrime S X Y x - covDerivHPrime S Y X x =
      k • (S.η x (Y x) • X x - S.η x (X x) • Y x) +
        mu • (S.η x (Y x) • hPrimeOp S x (X x) - S.η x (X x) • hPrimeOp S x (Y x)) -
        S.η x (X x) • (Y x - -hPrimeOp S x (Y x)) +
        S.η x (Y x) • (X x - -hPrimeOp S x (X x)) := by rw [h1]; module
  rw [h2]; module

/-- On any `(k, μ)'`-almost Kenmotsu manifold, `(∇_ξ h') X = -(μ + 2) h' X`. -/
theorem covDerivHPrime_ξ_left_eq (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    covDerivHPrime S S.ξ X x = -(mu + 2) • hPrimeOp S x (X x) := by
  have h := hkm.covDerivHPrime_sub_swap (Y := S.ξ) hX S.contMDiff_ξ x
  simp only [S.η_ξ, hPrimeOp_ξ, smul_zero, sub_zero, one_smul] at h
  rw [show covDerivHPrime S S.ξ X x = covDerivHPrime S X S.ξ x -
      (covDerivHPrime S X S.ξ x - covDerivHPrime S S.ξ X x) by module,
    h, hkm.covDerivHPrime_ξ_right X x]
  module

/-- If `h' ≠ 0` on a `(k, μ)'`-almost Kenmotsu manifold, then `μ = -2` (Dileo–Pastore). -/
theorem mu_eq_neg_two (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0) :
    mu = -2 := by
  let cov := leviCivitaConnection I M
  obtain ⟨x₀, u₀, hu₀⟩ := exists_hPrimeOp_ne_zero hh'
  obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u₀
  let φX : Π y : M, TangentSpace I y := fun y ↦ S.φ y (X y)
  have hφX : CMDiff ∞ (T% φX) := S.contMDiff_φ_apply hX
  have hlhs : cov (fun y ↦ hPrimeOp S y (hPrimeOp S y (X y))) x₀ (S.ξ x₀) =
      -(2 * (mu + 2)) • hPrimeOp S x₀ (hPrimeOp S x₀ u₀) +
        hPrimeOp S x₀ (hPrimeOp S x₀ (cov X x₀ (S.ξ x₀))) := by
    have hcd (Z : Π y : M, TangentSpace I y) :
        cov (fun y ↦ hPrimeOp S y (Z y)) x₀ (S.ξ x₀) =
          covDerivHPrime S S.ξ Z x₀ + hPrimeOp S x₀ (cov Z x₀ (S.ξ x₀)) := by
      rw [covDerivHPrime_def]; module
    rw [hcd (fun y ↦ hPrimeOp S y (X y)), hcd X,
      hkm.covDerivHPrime_ξ_left_eq (contMDiff_hPrimeOp_apply S hX) x₀,
      hkm.covDerivHPrime_ξ_left_eq hX x₀, hXu, map_add, map_smul]; module
  have hrhs : cov (fun y ↦ hPrimeOp S y (hPrimeOp S y (X y))) x₀ (S.ξ x₀) =
      hPrimeOp S x₀ (hPrimeOp S x₀ (cov X x₀ (S.ξ x₀))) := by
    have hφc {Z : Π y : M, TangentSpace I y} (hZ : CMDiff ∞ (T% Z)) :
        cov (fun y ↦ S.φ y (Z y)) x₀ (S.ξ x₀) = S.φ x₀ (cov Z x₀ (S.ξ x₀)) :=
      sub_eq_zero.mp (by
        rw [← AlmostContactMetricStructure.covDerivPhi_def]
        exact hkm.isAlmostKenmotsu.covDerivPhi_ξ hZ x₀)
    have hφ2X : CMDiff ∞ (T% fun y ↦ S.φ y (φX y)) := S.contMDiff_φ_apply hφX
    have hfun : (fun y ↦ hPrimeOp S y (hPrimeOp S y (X y))) =
        fun y ↦ (k + 1) • S.φ y (φX y) := funext fun y ↦ hkm.hPrimeOp_sq y (X y)
    dsimp only [cov]
    rw [hfun, cov_const_smul (k + 1) hφ2X x₀ (S.ξ x₀), hφc hφX, hφc hX, ← hkm.hPrimeOp_sq]
  have hzero : -(2 * (mu + 2)) • hPrimeOp S x₀ (hPrimeOp S x₀ u₀) = 0 :=
    add_right_cancel ((hlhs.symm.trans hrhs).trans (zero_add _).symm)
  have hne : hPrimeOp S x₀ (hPrimeOp S x₀ u₀) ≠ 0 := fun h0 ↦ hu₀ <| inner_self_eq_zero.mp <| by
    rw [← hkm.isAlmostKenmotsu.isSymmetric_hPrimeOp, h0, inner_zero_left]
  linarith [smul_left_injective ℝ hne (hzero.trans (zero_smul ℝ _).symm)]

/-- On a `(k, μ)'`-almost Kenmotsu manifold with `h' ≠ 0`, `(∇_ξ h') X = 0` (Dileo–Pastore). -/
theorem covDerivHPrime_ξ_left (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    covDerivHPrime S S.ξ X x = 0 := by
  rw [hkm.covDerivHPrime_ξ_left_eq hX x, hkm.mu_eq_neg_two hh']; norm_num

section EigenProjectors

private def projEigOp (S : AlmostContactMetricStructure I M) (k sgn : ℝ) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (1 / 2 : ℝ) •
    (LinearMap.id - (S.η x).smulRight (S.ξ x) + (sgn / Real.sqrt (-k - 1)) • hPrimeOp S x)

private theorem projEigOp_apply (S : AlmostContactMetricStructure I M) (k sgn : ℝ) (x : M)
    (u : TangentSpace I x) :
    projEigOp S k sgn x u =
      (1 / 2 : ℝ) • (u - S.η x u • S.ξ x + (sgn / Real.sqrt (-k - 1)) • hPrimeOp S x u) :=
  rfl

private theorem projEigOp_add_neg (S : AlmostContactMetricStructure I M) (k sgn : ℝ) (x : M)
    (u : TangentSpace I x) :
    S.η x u • S.ξ x + projEigOp S k sgn x u + projEigOp S k (-sgn) x u = u := by
  rw [projEigOp_apply, projEigOp_apply, neg_div, neg_smul]; module

private theorem η_projEigOp (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (sgn : ℝ) (x : M)
    (u : TangentSpace I x) : S.η x (projEigOp S k sgn x u) = 0 := by
  rw [projEigOp_apply, map_smul, map_add, map_sub, map_smul, map_smul, S.η_ξ,
    hkm.isAlmostKenmotsu.η_hPrimeOp]; ring

private theorem sqrt_neg_k_sub_one_ne_zero (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu)
    (hh' : hPrimeOp S ≠ 0) : Real.sqrt (-k - 1) ≠ 0 :=
  ne_of_gt (Real.sqrt_pos.mpr (by linarith [hkm.k_lt_neg_one hh']))

private theorem sqrt_neg_k_sub_one_sq (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu)
    (hh' : hPrimeOp S ≠ 0) : Real.sqrt (-k - 1) ^ 2 = -(k + 1) := by
  rw [Real.sq_sqrt (by linarith [hkm.k_lt_neg_one hh'])]; ring

private theorem hPrimeOp_projEigOp (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu)
    (hh' : hPrimeOp S ≠ 0) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) (x : M) (u : TangentSpace I x) :
    hPrimeOp S x (projEigOp S k sgn x u) = (sgn * Real.sqrt (-k - 1)) • projEigOp S k sgn x u := by
  let δ := Real.sqrt (-k - 1)
  have hδ0 := hkm.sqrt_neg_k_sub_one_ne_zero hh'
  have hsq : hPrimeOp S x (hPrimeOp S x u) = (δ ^ 2) • (u - S.η x u • S.ξ x) := by
    rw [hkm.hPrimeOp_sq, S.φ_apply_φ, hkm.sqrt_neg_k_sub_one_sq hh']; module
  rw [projEigOp_apply, map_smul, map_add, map_sub, map_smul, map_smul, hPrimeOp_ξ, smul_zero,
    sub_zero, hsq, smul_smul, show (sgn / δ) * δ ^ 2 = sgn * δ by field_simp [hδ0]]
  simp only [smul_add, smul_smul]
  rw [show (sgn * δ) * ((1 / 2 : ℝ) * (sgn / δ)) = 1 / 2 by
      rw [show (sgn * δ) * ((1 / 2 : ℝ) * (sgn / δ)) = (1 / 2 : ℝ) * sgn ^ 2 * (δ / δ) by ring,
        hsgn, div_self hδ0]; ring,
    mul_comm (sgn * δ) (1 / 2 : ℝ)]; module

private theorem isSymmetric_projEigOp (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (sgn : ℝ)
    (x : M) (u v : TangentSpace I x) :
    inner ℝ (projEigOp S k sgn x u) v = inner ℝ u (projEigOp S k sgn x v) := by
  rw [projEigOp_apply, projEigOp_apply, real_inner_smul_left, real_inner_smul_right]
  congr 1
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, S.inner_ξ_left, S.inner_ξ_right,
    hkm.isAlmostKenmotsu.isSymmetric_hPrimeOp]; ring

private theorem projEigOp_hPrimeOp (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu)
    (hh' : hPrimeOp S ≠ 0) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) (x : M) (u : TangentSpace I x) :
    projEigOp S k sgn x (hPrimeOp S x u) = (sgn * Real.sqrt (-k - 1)) • projEigOp S k sgn x u := by
  apply ext_inner_right ℝ; intro v
  rw [hkm.isSymmetric_projEigOp, hkm.isAlmostKenmotsu.isSymmetric_hPrimeOp,
    hkm.hPrimeOp_projEigOp hh' hsgn, real_inner_smul_right, real_inner_smul_left,
    hkm.isSymmetric_projEigOp]

private theorem projEigOp_eq_self_of_hPrimeOp (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu)
    (hh' : hPrimeOp S ≠ 0) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) {x : M} {u : TangentSpace I x}
    (hu : hPrimeOp S x u = (sgn * Real.sqrt (-k - 1)) • u) :
    projEigOp S k sgn x u = u := by
  let δ := Real.sqrt (-k - 1)
  have hδ0 := hkm.sqrt_neg_k_sub_one_ne_zero hh'
  have hs0 : sgn ≠ 0 := fun h ↦ by simp [h] at hsgn
  have hη : S.η x u = 0 := by
    have h := congrArg (S.η x) hu
    rw [hkm.isAlmostKenmotsu.η_hPrimeOp, map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero hs0 hδ0)
  rw [projEigOp_apply, hη, zero_smul, sub_zero, hu, smul_smul,
    show (sgn / δ) * (sgn * δ) = 1 by
      rw [show (sgn / δ) * (sgn * δ) = sgn ^ 2 * (δ / δ) by ring, hsgn, div_self hδ0, mul_one],
    one_smul]; module

private theorem projEigOp_projEigOp (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu)
    (hh' : hPrimeOp S ≠ 0) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) (x : M) (u : TangentSpace I x) :
    projEigOp S k sgn x (projEigOp S k sgn x u) = projEigOp S k sgn x u :=
  hkm.projEigOp_eq_self_of_hPrimeOp hh' hsgn (hkm.hPrimeOp_projEigOp hh' hsgn x u)

private theorem projEigOp_projEigOp_neg (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu)
    (hh' : hPrimeOp S ≠ 0) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) (x : M) (u : TangentSpace I x) :
    projEigOp S k sgn x (projEigOp S k (-sgn) x u) = 0 := by
  let δ := Real.sqrt (-k - 1)
  have hδ0 := hkm.sqrt_neg_k_sub_one_ne_zero hh'
  rw [projEigOp_apply, hkm.η_projEigOp (-sgn) x u, zero_smul, sub_zero,
    hkm.hPrimeOp_projEigOp hh' (by simpa using hsgn) x u, smul_smul,
    show (sgn / δ) * (-sgn * δ) = -1 by
      rw [show (sgn / δ) * (-sgn * δ) = -(sgn ^ 2 * (δ / δ)) by ring, hsgn, div_self hδ0,
        mul_one],
    neg_one_smul, add_neg_cancel, smul_zero]

private theorem inner_projEigOp_neg (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu)
    (hh' : hPrimeOp S ≠ 0) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) (x : M) (u v : TangentSpace I x) :
    inner ℝ (projEigOp S k sgn x u) (projEigOp S k (-sgn) x v) = 0 := by
  rw [hkm.isSymmetric_projEigOp, hkm.projEigOp_projEigOp_neg hh' hsgn, inner_zero_right]

private theorem φ_projEigOp (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (sgn : ℝ) (x : M)
    (u : TangentSpace I x) :
    S.φ x (projEigOp S k sgn x u) = projEigOp S k (-sgn) x (S.φ x u) := by
  rw [projEigOp_apply, projEigOp_apply, map_smul, map_add, map_sub, map_smul, map_smul,
    S.φ_ξ, smul_zero, sub_zero, S.η_φ, zero_smul, sub_zero, hkm.isAlmostKenmotsu.hPrimeOp_φ,
    neg_div, smul_neg, neg_smul]; module

private theorem contMDiff_projEigOp_apply (S : AlmostContactMetricStructure I M) (k sgn : ℝ)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun x ↦ projEigOp S k sgn x (X x)) :=
  ((contMDiff_const (c := (1 / 2 : ℝ))).smul_section
    ((hX.sub_section ((S.contMDiff_η_apply hX).smul_section S.contMDiff_ξ)).add_section
      ((contMDiff_const (c := sgn / Real.sqrt (-k - 1))).smul_section
        (contMDiff_hPrimeOp_apply S hX)))).congr fun _ ↦ rfl

private theorem exists_contMDiff_projEigOp_eq (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu)
    (hh' : hPrimeOp S ≠ 0) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) {x : M} {v : TangentSpace I x}
    (hv : projEigOp S k sgn x v = v) :
    ∃ V : Π y : M, TangentSpace I y, CMDiff ∞ (T% V) ∧ V x = v ∧
      ∀ y, projEigOp S k sgn y (V y) = V y := by
  obtain ⟨A, hA, hAx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  exact ⟨fun y ↦ projEigOp S k sgn y (A y), contMDiff_projEigOp_apply S k sgn hA,
    by dsimp only; rw [hAx, hv], fun y ↦ hkm.projEigOp_projEigOp hh' hsgn y (A y)⟩

private theorem trace_projEigOp (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (sgn : ℝ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) :
    LinearMap.trace ℝ (TangentSpace I x) (projEigOp S k sgn x) = (n : ℝ) := by
  rw [projEigOp, map_smul, map_add, map_sub, map_smul, LinearMap.trace_id,
    LinearMap.trace_smulRight, trace_hPrimeOp hkm.isAlmostKenmotsu x,
    finrank_tangentSpace_eq (I := I) hdim x, S.η_ξ, smul_eq_mul]; ring

end EigenProjectors

private theorem projEigOp_covDerivHPrime (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu)
    (hh' : hPrimeOp S ≠ 0) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) (X : Π x : M, TangentSpace I x)
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (hVeig : ∀ y, projEigOp S k sgn y (V y) = V y) (x : M) :
    projEigOp S k sgn x (covDerivHPrime S X V x) = 0 := by
  rw [covDerivHPrime_def,
    show (fun y ↦ hPrimeOp S y (V y)) = fun y ↦ (sgn * Real.sqrt (-k - 1)) • V y from
      funext fun y ↦ by rw [← hVeig y, hkm.hPrimeOp_projEigOp hh' hsgn],
    cov_const_smul (sgn * Real.sqrt (-k - 1)) hV x (X x), map_sub, map_smul,
    hkm.projEigOp_hPrimeOp hh' hsgn, sub_self]

private theorem covDerivHPrime_eig_neg (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu)
    (hh' : hPrimeOp S ≠ 0) {sgn : ℝ} (hsgn : sgn ^ 2 = 1)
    {V W : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V)) (hW : CMDiff ∞ (T% W))
    (hVeig : ∀ y, projEigOp S k sgn y (V y) = V y)
    (hWeig : ∀ y, projEigOp S k (-sgn) y (W y) = W y) (x : M) :
    covDerivHPrime S V W x = 0 := by
  have hsgn' : (-sgn) ^ 2 = 1 := by simpa using hsgn
  have hηV : S.η x (V x) = 0 := by rw [← hVeig x, hkm.η_projEigOp]
  have hηW : S.η x (W x) = 0 := by rw [← hWeig x, hkm.η_projEigOp]
  have hswap : covDerivHPrime S V W x = covDerivHPrime S W V x := by
    have h := hkm.covDerivHPrime_sub_swap hV hW x
    simp only [hηV, hηW, zero_smul, sub_self, smul_zero, add_zero] at h; exact sub_eq_zero.mp h
  have hp : projEigOp S k sgn x (covDerivHPrime S V W x) = 0 := by
    rw [hswap]; exact hkm.projEigOp_covDerivHPrime hh' hsgn W hV hVeig x
  have hn : projEigOp S k (-sgn) x (covDerivHPrime S V W x) = 0 :=
    hkm.projEigOp_covDerivHPrime hh' hsgn' V hW hWeig x
  have hη : S.η x (covDerivHPrime S V W x) = 0 := by
    rw [← S.inner_ξ_right,
      hkm.isAlmostKenmotsu.inner_covDerivHPrime_symm V hW (Z := S.ξ) S.contMDiff_ξ x,
      hkm.covDerivHPrime_ξ_right V x, hηV, zero_smul, sub_zero, ← hVeig x,
      hkm.hPrimeOp_projEigOp hh' hsgn, hVeig x, ← sub_smul, real_inner_smul_right, ← hWeig x,
      ← hVeig x, real_inner_comm, hkm.inner_projEigOp_neg hh' hsgn, mul_zero]
  rw [← projEigOp_add_neg S k sgn x (covDerivHPrime S V W x), hη, hp, hn]; module

private theorem covDerivHPrime_eig_eig (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu)
    (hh' : hPrimeOp S ≠ 0) {sgn : ℝ} (hsgn : sgn ^ 2 = 1)
    {V₁ V₂ : Π x : M, TangentSpace I x} (hV₁ : CMDiff ∞ (T% V₁)) (hV₂ : CMDiff ∞ (T% V₂))
    (hV₁eig : ∀ y, projEigOp S k sgn y (V₁ y) = V₁ y)
    (hV₂eig : ∀ y, projEigOp S k sgn y (V₂ y) = V₂ y) (x : M) :
    covDerivHPrime S V₁ V₂ x =
      -inner ℝ (hPrimeOp S x (V₁ x) + hPrimeOp S x (hPrimeOp S x (V₁ x))) (V₂ x) • S.ξ x := by
  have hsgn' : (-sgn) ^ 2 = 1 := by simpa using hsgn
  have hp : projEigOp S k sgn x (covDerivHPrime S V₁ V₂ x) = 0 :=
    hkm.projEigOp_covDerivHPrime hh' hsgn V₁ hV₂ hV₂eig x
  have hn : projEigOp S k (-sgn) x (covDerivHPrime S V₁ V₂ x) = 0 := by
    obtain ⟨W, hW, hWx, hWeig⟩ := hkm.exists_contMDiff_projEigOp_eq hh' hsgn'
      (hkm.projEigOp_projEigOp hh' hsgn' x (covDerivHPrime S V₁ V₂ x))
    exact inner_self_eq_zero.mp <| by
      rw [hkm.isSymmetric_projEigOp, hkm.projEigOp_projEigOp hh' hsgn', ← hWx,
        hkm.isAlmostKenmotsu.inner_covDerivHPrime_symm V₁ hV₂ hW x,
        hkm.covDerivHPrime_eig_neg hh' hsgn hV₁ hW hV₁eig hWeig x, inner_zero_right]
  have hη : S.η x (covDerivHPrime S V₁ V₂ x) =
      -inner ℝ (hPrimeOp S x (V₁ x) + hPrimeOp S x (hPrimeOp S x (V₁ x))) (V₂ x) := by
    rw [← S.inner_ξ_right,
      hkm.isAlmostKenmotsu.inner_covDerivHPrime_symm V₁ hV₂ (Z := S.ξ) S.contMDiff_ξ x,
      covDerivHPrime_ξ_right_almostKenmotsu hkm.isAlmostKenmotsu, real_inner_comm]
    simp only [inner_sub_left, inner_neg_left, inner_add_left]; ring
  rw [← projEigOp_add_neg S k sgn x (covDerivHPrime S V₁ V₂ x), hp, hn, hη]; module

private theorem eq_of_eig_cases (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    (T : (Π y : M, TangentSpace I y) → (Π y : M, TangentSpace I y) → Π y : M, TangentSpace I y)
    (haddL : ∀ X₁ X₂ Y x, T (X₁ + X₂) Y x = T X₁ Y x + T X₂ Y x)
    (hsmulL : ∀ (f : M → ℝ) X Y x, T (f • X) Y x = f x • T X Y x)
    (hcongrL : ∀ {X₁ X₂} Y x, X₁ x = X₂ x → T X₁ Y x = T X₂ Y x)
    (haddR : ∀ X {Y₁ Y₂ : Π y : M, TangentSpace I y},
      CMDiff ∞ (T% Y₁) → CMDiff ∞ (T% Y₂) → ∀ x, T X (Y₁ + Y₂) x = T X Y₁ x + T X Y₂ x)
    (hsmulR : ∀ X {f : M → ℝ} {Y : Π y : M, TangentSpace I y},
      ContMDiff I 𝓘(ℝ) ∞ f → CMDiff ∞ (T% Y) → ∀ x, T X (f • Y) x = f x • T X Y x)
    (Mop : Π x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (hM_ξ : ∀ x, Mop x (S.ξ x) = 0)
    (hM_η : ∀ x u, S.η x (Mop x u) = 0)
    (hξL : ∀ {Y : Π y : M, TangentSpace I y}, CMDiff ∞ (T% Y) → ∀ x, T S.ξ Y x = 0)
    (hξR : ∀ X x, T X S.ξ x = -Mop x (X x))
    (ε : ℝ)
    (hee : ∀ sgn : ℝ, sgn ^ 2 = 1 →
      ∀ {V₁ V₂ : Π y : M, TangentSpace I y}, CMDiff ∞ (T% V₁) → CMDiff ∞ (T% V₂) →
        (∀ y, projEigOp S k sgn y (V₁ y) = V₁ y) →
        (∀ y, projEigOp S k sgn y (V₂ y) = V₂ y) →
        ∀ x, T V₁ V₂ x = (ε * inner ℝ (Mop x (V₁ x)) (V₂ x)) • S.ξ x)
    (hen : ∀ sgn : ℝ, sgn ^ 2 = 1 →
      ∀ {V W : Π y : M, TangentSpace I y}, CMDiff ∞ (T% V) → CMDiff ∞ (T% W) →
        (∀ y, projEigOp S k sgn y (V y) = V y) →
        (∀ y, projEigOp S k (-sgn) y (W y) = W y) →
        ∀ x, T V W x = (ε * inner ℝ (Mop x (V x)) (W x)) • S.ξ x)
    (X : Π x : M, TangentSpace I x) {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y))
    (x : M) :
    T X Y x = (ε * inner ℝ (Mop x (X x)) (Y x)) • S.ξ x - S.η x (Y x) • Mop x (X x) := by
  have hs1 : (1 : ℝ) ^ 2 = 1 := one_pow 2; have hs_1 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  obtain ⟨A, hA, hAx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (X x)
  let Xpos : Π y : M, TangentSpace I y := fun y ↦ projEigOp S k 1 y (A y)
  let Xneg : Π y : M, TangentSpace I y := fun y ↦ projEigOp S k (-1) y (A y)
  let Yη : M → ℝ := fun y ↦ S.η y (Y y)
  let Ypos : Π y : M, TangentSpace I y := fun y ↦ projEigOp S k 1 y (Y y)
  let Yneg : Π y : M, TangentSpace I y := fun y ↦ projEigOp S k (-1) y (Y y)
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  have hXpos := contMDiff_projEigOp_apply S k 1 hA
  have hXneg := contMDiff_projEigOp_apply S k (-1) hA
  have hYη := S.contMDiff_η_apply hY
  have hYpos := contMDiff_projEigOp_apply S k 1 hY
  have hYneg := contMDiff_projEigOp_apply S k (-1) hY
  have hYηξ : CMDiff ∞ (T% (Yη • S.ξ)) := hYη.smul_section hξ
  have hηYp : S.η x (Ypos x) = 0 := hkm.η_projEigOp 1 x (Y x)
  have hηYn : S.η x (Yneg x) = 0 := hkm.η_projEigOp (-1) x (Y x)
  have hXsum : X x = S.η x (X x) • S.ξ x + Xpos x + Xneg x := by
    simp only [Xpos, Xneg, hAx]; exact (projEigOp_add_neg S k 1 x (X x)).symm
  have hYsplit : Y = Yη • S.ξ + Ypos + Yneg :=
    funext fun y ↦ (projEigOp_add_neg S k 1 y (Y y)).symm
  rw [hcongrL Y x (show X x = ((fun _ : M ↦ S.η x (X x)) • S.ξ + Xpos + Xneg) x from hXsum),
    haddL, haddL, hsmulL, hξL hY x, smul_zero, zero_add]
  conv_lhs => rw [hYsplit]
  rw [haddR Xpos (hYηξ.add_section hYpos) hYneg x, haddR Xpos hYηξ hYpos x,
    hsmulR Xpos hYη hξ x, hξR Xpos x,
    hee 1 hs1 hXpos hYpos (fun y ↦ hkm.projEigOp_projEigOp hh' hs1 y _)
      (fun y ↦ hkm.projEigOp_projEigOp hh' hs1 y _) x,
    hen 1 hs1 hXpos hYneg (fun y ↦ hkm.projEigOp_projEigOp hh' hs1 y _)
      (fun y ↦ hkm.projEigOp_projEigOp hh' hs_1 y _) x,
    haddR Xneg (hYηξ.add_section hYpos) hYneg x, haddR Xneg hYηξ hYpos x,
    hsmulR Xneg hYη hξ x, hξR Xneg x,
    hen (-1) hs_1 hXneg hYpos (fun y ↦ hkm.projEigOp_projEigOp hh' hs_1 y _)
      (fun y ↦ by simpa using hkm.projEigOp_projEigOp hh' hs1 y (Y y)) x,
    hee (-1) hs_1 hXneg hYneg (fun y ↦ hkm.projEigOp_projEigOp hh' hs_1 y _)
      (fun y ↦ hkm.projEigOp_projEigOp hh' hs_1 y _) x]
  conv_rhs => rw [hXsum, show Y x = Yη x • S.ξ x + Ypos x + Yneg x from congrFun hYsplit x]
  simp only [Yη, map_add, map_smul, hM_ξ, smul_zero, zero_add, inner_add_left, inner_add_right,
    real_inner_smul_right, S.inner_ξ_right, S.η_ξ, hηYp, hηYn, hM_η, mul_zero, add_zero]
  module

/-- Full covariant derivative formula for `h'` on a `(k, μ)'`-almost Kenmotsu manifold with
`h' ≠ 0` (Dileo–Pastore):
`(∇_X h') Y = -⟪h' X + h'² X, Y⟫ ξ - η(Y) (h' X + h'² X)`. -/
theorem covDerivHPrime_eq (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    (X : Π x : M, TangentSpace I x) {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y))
    (x : M) :
    covDerivHPrime S X Y x =
      -inner ℝ (hPrimeOp S x (X x) + hPrimeOp S x (hPrimeOp S x (X x))) (Y x) • S.ξ x -
        S.η x (Y x) • (hPrimeOp S x (X x) + hPrimeOp S x (hPrimeOp S x (X x))) := by
  let Mop (y : M) : TangentSpace I y →ₗ[ℝ] TangentSpace I y :=
    hPrimeOp S y + (hPrimeOp S y).comp (hPrimeOp S y)
  have hMop (y : M) (u : TangentSpace I y) :
      Mop y u = hPrimeOp S y u + hPrimeOp S y (hPrimeOp S y u) := rfl
  simpa only [hMop, neg_one_mul, neg_smul] using
    hkm.eq_of_eig_cases hh' (covDerivHPrime S) (covDerivHPrime_add_left S)
      (covDerivHPrime_smul_left S) (covDerivHPrime_congr_left S)
      (fun A _ _ h1 h2 y ↦ covDerivHPrime_add_right S A h1 h2 y)
      (fun A _ _ hf h1 y ↦ covDerivHPrime_smul_right S A hf h1 y) Mop
      (fun y ↦ by simp [hMop, hPrimeOp_ξ])
      (fun y u ↦ by simp [hMop, hkm.isAlmostKenmotsu.η_hPrimeOp])
      (fun {_} hA y ↦ hkm.covDerivHPrime_ξ_left hh' hA y)
      (fun A y ↦ by rw [hMop, covDerivHPrime_ξ_right_almostKenmotsu hkm.isAlmostKenmotsu]; module)
      (-1) (fun sgn hsgn {V₁ V₂} hV₁ hV₂ hV₁e hV₂e y ↦ by
        rw [hkm.covDerivHPrime_eig_eig hh' hsgn hV₁ hV₂ hV₁e hV₂e y, hMop, neg_one_mul, neg_smul])
      (fun sgn hsgn {V W} hV hW hVe hWe y ↦ by
        have horth : inner ℝ (Mop y (V y)) (W y) = 0 := by
          rw [hMop, ← hVe y, hkm.hPrimeOp_projEigOp hh' hsgn, map_smul,
            hkm.hPrimeOp_projEigOp hh' hsgn, hVe y, smul_smul, ← add_smul, real_inner_smul_left,
            ← hVe y, ← hWe y, hkm.inner_projEigOp_neg hh' hsgn, mul_zero]
        rw [hkm.covDerivHPrime_eig_neg hh' hsgn hV hW hVe hWe y, horth, mul_zero, zero_smul])
      X hY x

private theorem covDeriv_eig_of_neg_eig (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu)
    (hh' : hPrimeOp S ≠ 0) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) {x : M} {u : TangentSpace I x}
    (hu : projEigOp S k sgn x u = u) {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W))
    (hWeig : ∀ y, projEigOp S k (-sgn) y (W y) = W y) :
    projEigOp S k (-sgn) x (leviCivitaConnection I M W x u) = leviCivitaConnection I M W x u := by
  let δ := Real.sqrt (-k - 1)
  have hsgn' : (-sgn) ^ 2 = 1 := by simpa using hsgn
  obtain ⟨U, _, hUx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have hc := hkm.covDerivHPrime_eq hh' U hW x
  have hu' : hPrimeOp S x u = (sgn * δ) • u := by rw [← hu, hkm.hPrimeOp_projEigOp hh' hsgn, hu]
  have horth : inner ℝ (hPrimeOp S x u + hPrimeOp S x (hPrimeOp S x u)) (W x) = 0 := by
    rw [hu', map_smul, hu', smul_smul, ← add_smul, real_inner_smul_left, ← hu, ← hWeig x,
      hkm.inner_projEigOp_neg hh' hsgn, mul_zero]
  rw [hUx, horth, show S.η x (W x) = 0 by rw [← hWeig x, hkm.η_projEigOp], neg_zero, zero_smul,
    zero_smul, sub_zero, covDerivHPrime_def, hUx,
    show (fun y ↦ hPrimeOp S y (W y)) = fun y ↦ (-sgn * δ) • W y from
      funext fun y ↦ by rw [← hWeig y, hkm.hPrimeOp_projEigOp hh' hsgn'],
    cov_const_smul (-sgn * δ) hW x u] at hc
  exact hkm.projEigOp_eq_self_of_hPrimeOp hh' hsgn' (sub_eq_zero.mp hc).symm

private theorem covDeriv_eig_of_eig (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu)
    (hh' : hPrimeOp S ≠ 0) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) {x : M} {u : TangentSpace I x}
    (hu : projEigOp S k sgn x u = u) {V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V))
    (hVeig : ∀ y, projEigOp S k sgn y (V y) = V y) :
    leviCivitaConnection I M V x u =
      projEigOp S k sgn x (leviCivitaConnection I M V x u) -
        ((1 + sgn * Real.sqrt (-k - 1)) * inner ℝ u (V x)) • S.ξ x := by
  let cov := leviCivitaConnection I M
  have hsgn' : (-sgn) ^ 2 = 1 := by simpa using hsgn
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  obtain ⟨U, _, hUx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have hn : projEigOp S k (-sgn) x (cov V x u) = 0 := by
    obtain ⟨W, hW, hWx, hWeig⟩ := hkm.exists_contMDiff_projEigOp_eq hh' hsgn'
      (hkm.projEigOp_projEigOp hh' hsgn' x (cov V x u))
    have hm := hmc.mvfderiv_inner_eq U (hV.mdifferentiableAt (by simp))
      (hW.mdifferentiableAt (by simp)) (x := x)
    rw [show (fun y ↦ inner ℝ (V y) (W y)) = fun _ ↦ (0 : ℝ) from funext fun y ↦ by
        rw [← hVeig y, ← hWeig y, hkm.inner_projEigOp_neg hh' hsgn],
      mvfderiv_const, zero_apply] at hm
    dsimp only at hm
    rw [hUx, show inner ℝ (V x) (cov W x u) = 0 by
        rw [← hVeig x, ← hkm.covDeriv_eig_of_neg_eig hh' hsgn hu hW hWeig,
          hkm.inner_projEigOp_neg hh' hsgn], add_zero] at hm
    exact inner_self_eq_zero.mp <| by
      dsimp only [cov]
      rw [hkm.isSymmetric_projEigOp, hkm.projEigOp_projEigOp hh' hsgn', ← hWx, ← hm]
  have hη : S.η x (cov V x u) = -(1 + sgn * Real.sqrt (-k - 1)) * inner ℝ u (V x) := by
    have hd := congrArg (fun f : M → ℝ ↦ mvfderiv I f x u)
      (show (fun y ↦ S.η y (V y)) = fun _ ↦ (0 : ℝ) from funext fun y ↦ by
        rw [← hVeig y, hkm.η_projEigOp])
    rw [mvfderiv_const, zero_apply] at hd
    have hce := hkm.isAlmostKenmotsu.covDerivEta_eq U hV x
    rw [AlmostContactMetricStructure.covDerivEta_def, hUx, hd, zero_sub,
      show S.η x u = 0 by rw [← hu, hkm.η_projEigOp],
      show S.η x (V x) = 0 by rw [← hVeig x, hkm.η_projEigOp], zero_mul, sub_zero,
      show hPrimeOp S x u = (sgn * Real.sqrt (-k - 1)) • u by
        rw [← hu, hkm.hPrimeOp_projEigOp hh' hsgn, hu], real_inner_smul_left] at hce
    linarith
  conv_lhs => rw [← projEigOp_add_neg S k sgn x (cov V x u), hn, hη]
  dsimp only [cov]; module

private theorem covDerivPhi_ξ_right_almostKenmotsu (hak : IsAlmostKenmotsu S)
    (X : Π x : M, TangentSpace I x) (x : M) :
    S.covDerivPhi X S.ξ x = -(S.φ x (X x) + hOp S x (X x)) := by
  rw [AlmostContactMetricStructure.covDerivPhi_def,
    show (fun y ↦ S.φ y (S.ξ y)) = 0 from funext S.φ_ξ, (leviCivitaConnection I M).zero,
    Pi.zero_apply, zero_apply, zero_sub, hak.leviCivitaConnection_ξ, map_sub, map_sub, map_smul,
    S.φ_ξ, smul_zero, sub_zero, S.φ_apply_φ, hak.η_hOp, zero_smul, add_zero]; module

private theorem covDerivPhi_eig_eig_mem_neg (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu)
    (hh' : hPrimeOp S ≠ 0) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) (x : M)
    {V₁ V₂ : Π y : M, TangentSpace I y} (hV₂ : CMDiff ∞ (T% V₂))
    (hV₁eig : projEigOp S k sgn x (V₁ x) = V₁ x)
    (hV₂eig : ∀ y, projEigOp S k sgn y (V₂ y) = V₂ y) :
    projEigOp S k (-sgn) x (S.covDerivPhi V₁ V₂ x) = S.covDerivPhi V₁ V₂ x := by
  have hsgn' : (-sgn) ^ 2 = 1 := by simpa using hsgn
  let φV₂ : Π y : M, TangentSpace I y := fun y ↦ S.φ y (V₂ y)
  have hφV₂ : CMDiff ∞ (T% φV₂) := S.contMDiff_φ_apply hV₂
  have h1 := hkm.covDeriv_eig_of_neg_eig hh' hsgn hV₁eig hφV₂ fun y ↦ by
    simp only [φV₂]; rw [← hV₂eig y, hkm.φ_projEigOp, hkm.projEigOp_projEigOp hh' hsgn']
  have hφcov : projEigOp S k (-sgn) x (S.φ x (leviCivitaConnection I M V₂ x (V₁ x))) =
      S.φ x (leviCivitaConnection I M V₂ x (V₁ x)) := by
    have hc := congrArg (S.φ x) (hkm.covDeriv_eig_of_eig hh' hsgn hV₁eig hV₂ hV₂eig)
    simp only [map_sub, map_smul, S.φ_ξ, smul_zero, sub_zero] at hc
    rw [hc, ← hkm.φ_projEigOp, hkm.projEigOp_projEigOp hh' hsgn]
  rw [AlmostContactMetricStructure.covDerivPhi_def]
  change projEigOp S k (-sgn) x (leviCivitaConnection I M φV₂ x (V₁ x) -
      S.φ x (leviCivitaConnection I M V₂ x (V₁ x))) =
    leviCivitaConnection I M φV₂ x (V₁ x) - S.φ x (leviCivitaConnection I M V₂ x (V₁ x))
  rw [map_sub, h1, hφcov]

private theorem covDerivPhi_neg_eig_inner_eig (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu)
    (hh' : hPrimeOp S ≠ 0) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) (x : M)
    {W V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V))
    (hWeig : projEigOp S k (-sgn) x (W x) = W x)
    (hVeig : ∀ y, projEigOp S k sgn y (V y) = V y)
    {z : TangentSpace I x} (hz : projEigOp S k sgn x z = z) :
    inner ℝ (S.covDerivPhi W V x) z = 0 := by
  have hsgn' : (-sgn) ^ 2 = 1 := by simpa using hsgn
  let φV : Π y : M, TangentSpace I y := fun y ↦ S.φ y (V y)
  have hφV : CMDiff ∞ (T% φV) := S.contMDiff_φ_apply hV
  have h1 := hkm.covDeriv_eig_of_eig hh' hsgn' hWeig hφV fun y ↦ by
    simp only [φV]; rw [← hVeig y, hkm.φ_projEigOp, hkm.projEigOp_projEigOp hh' hsgn']
  have h2 := hkm.covDeriv_eig_of_neg_eig hh' hsgn' hWeig hV (by simpa using hVeig)
  rw [AlmostContactMetricStructure.covDerivPhi_def, inner_sub_left]
  change inner ℝ (leviCivitaConnection I M φV x (W x)) z -
      inner ℝ (S.φ x (leviCivitaConnection I M V x (W x))) z = 0
  have ha : inner ℝ (leviCivitaConnection I M φV x (W x)) z = 0 := by
    conv_lhs => rw [h1]
    rw [inner_sub_left, real_inner_smul_left, S.inner_ξ_left, ← hz, hkm.η_projEigOp,
      mul_zero, sub_zero, real_inner_comm, hkm.inner_projEigOp_neg hh' hsgn]
  have hb : inner ℝ (S.φ x (leviCivitaConnection I M V x (W x))) z = 0 := by
    rw [← h2, hkm.φ_projEigOp, ← hz, real_inner_comm]
    simpa using hkm.inner_projEigOp_neg hh' hsgn x z (S.φ x (leviCivitaConnection I M V x (W x)))
  rw [ha, hb, sub_zero]

private theorem covDerivPhi_eig_eig (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu)
    (hh' : hPrimeOp S ≠ 0) {sgn : ℝ} (hsgn : sgn ^ 2 = 1)
    {V₁ V₂ : Π x : M, TangentSpace I x} (hV₁ : CMDiff ∞ (T% V₁)) (hV₂ : CMDiff ∞ (T% V₂))
    (hV₁eig : ∀ y, projEigOp S k sgn y (V₁ y) = V₁ y)
    (hV₂eig : ∀ y, projEigOp S k sgn y (V₂ y) = V₂ y) (x : M) :
    S.covDerivPhi V₁ V₂ x = 0 := by
  have hsgn' : (-sgn) ^ 2 = 1 := by simpa using hsgn
  have hsymm : ∀ {A B C : Π y : M, TangentSpace I y}, CMDiff ∞ (T% A) → CMDiff ∞ (T% B) →
      CMDiff ∞ (T% C) → (∀ y, projEigOp S k sgn y (A y) = A y) →
      (∀ y, projEigOp S k sgn y (B y) = B y) → (∀ y, projEigOp S k sgn y (C y) = C y) →
      inner ℝ (S.covDerivPhi A B x) (S.φ x (C x)) =
        inner ℝ (S.covDerivPhi B A x) (S.φ x (C x)) := fun {A B C} hA hB hC hAe hBe hCe ↦ by
    let φC : Π y : M, TangentSpace I y := fun y ↦ S.φ y (C y)
    have hφC : CMDiff ∞ (T% φC) := S.contMDiff_φ_apply hC
    have h3 := hkm.isAlmostKenmotsu.threeDPhi_eq_two_mul hA hB hφC x
    rw [threeDPhi_eq_sum_covDerivPhi S hA hB hφC x, threeEtaWedgePhi_def,
      show S.η x (A x) = 0 by rw [← hAe x, hkm.η_projEigOp],
      show S.η x (B x) = 0 by rw [← hBe x, hkm.η_projEigOp], S.η_φ,
      zero_mul, zero_mul, zero_mul, add_zero, add_zero, mul_zero,
      real_inner_comm (S.covDerivPhi A φC x) (B x), inner_covDerivPhi_skew S A hφC hB x,
      real_inner_comm (S.covDerivPhi A B x) (φC x),
      real_inner_comm (S.covDerivPhi φC B x) (A x),
      hkm.covDerivPhi_neg_eig_inner_eig hh' hsgn x hB (by
        simp only [φC]; rw [← hCe x, hkm.φ_projEigOp, hkm.projEigOp_projEigOp hh' hsgn'])
        hBe (hAe x),
      add_zero, real_inner_comm (S.covDerivPhi B A x) (φC x)] at h3
    dsimp only [φC] at h3; linarith
  have hskew : ∀ {A B C : Π y : M, TangentSpace I y}, CMDiff ∞ (T% A) → CMDiff ∞ (T% B) →
      CMDiff ∞ (T% C) → (∀ y, projEigOp S k sgn y (A y) = A y) →
      (∀ y, projEigOp S k sgn y (B y) = B y) → (∀ y, projEigOp S k sgn y (C y) = C y) →
      inner ℝ (S.covDerivPhi A B x) (S.φ x (C x)) =
        -inner ℝ (S.covDerivPhi A C x) (S.φ x (B x)) := fun {A B C} _ hB hC _ hBe hCe ↦ by
    let φB : Π y : M, TangentSpace I y := fun y ↦ S.φ y (B y)
    have hφB : CMDiff ∞ (T% φB) := S.contMDiff_φ_apply hB
    have hc := congrArg (fun q ↦ inner ℝ q (C x)) (covDerivPhi_φ_add S A hB x)
    simp only [inner_add_left, real_inner_smul_left,
      show inner ℝ (S.ξ x) (C x) = 0 by rw [S.inner_ξ_left, ← hCe x, hkm.η_projEigOp],
      show S.η x (B x) = 0 by rw [← hBe x, hkm.η_projEigOp], mul_zero, zero_mul, add_zero] at hc
    rw [inner_covDerivPhi_skew S A hφB hC x, real_inner_comm (S.covDerivPhi A C x) (φB x),
      S.inner_φ_left x (S.covDerivPhi A B x) (C x)] at hc; linarith
  have hmem := hkm.covDerivPhi_eig_eig_mem_neg hh' hsgn x hV₂ (hV₁eig x) hV₂eig
  have hpos : projEigOp S k sgn x (-S.φ x (S.covDerivPhi V₁ V₂ x)) =
      -S.φ x (S.covDerivPhi V₁ V₂ x) := by
    rw [map_neg, ← hmem, hkm.φ_projEigOp, neg_neg, hkm.projEigOp_projEigOp hh' hsgn,
      ← neg_neg sgn, ← hkm.φ_projEigOp]
  obtain ⟨V₃, hV₃, hV₃x, hV₃eig⟩ := hkm.exists_contMDiff_projEigOp_eq hh' hsgn hpos
  have hn : inner ℝ (S.covDerivPhi V₁ V₂ x) (S.φ x (V₃ x)) = 0 := by
    linarith [hsymm hV₁ hV₂ hV₃ hV₁eig hV₂eig hV₃eig, hskew hV₂ hV₁ hV₃ hV₂eig hV₁eig hV₃eig,
      hsymm hV₂ hV₃ hV₁ hV₂eig hV₃eig hV₁eig, hskew hV₃ hV₂ hV₁ hV₃eig hV₂eig hV₁eig,
      hsymm hV₃ hV₁ hV₂ hV₃eig hV₁eig hV₂eig, hskew hV₁ hV₃ hV₂ hV₁eig hV₃eig hV₂eig]
  rw [hV₃x, map_neg, S.φ_apply_φ, show S.η x (S.covDerivPhi V₁ V₂ x) = 0 by
    rw [← hmem, hkm.η_projEigOp], zero_smul, add_zero, neg_neg] at hn
  exact inner_self_eq_zero.mp hn

private theorem covDerivPhi_eig_neg (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu)
    (hh' : hPrimeOp S ≠ 0) {sgn : ℝ} (hsgn : sgn ^ 2 = 1)
    {V W : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V)) (hW : CMDiff ∞ (T% W))
    (hVeig : ∀ y, projEigOp S k sgn y (V y) = V y)
    (hWeig : ∀ y, projEigOp S k (-sgn) y (W y) = W y) (x : M) :
    S.covDerivPhi V W x = inner ℝ (S.φ x (V x) + hOp S x (V x)) (W x) • S.ξ x := by
  let V₂ : Π y : M, TangentSpace I y := fun y ↦ -S.φ y (W y)
  have hV₂ : CMDiff ∞ (T% V₂) := (S.contMDiff_φ_apply hW).neg_section
  have hV₂eig : ∀ y, projEigOp S k sgn y (V₂ y) = V₂ y := fun y ↦ by
    simp only [V₂]; rw [map_neg, ← hWeig y, hkm.φ_projEigOp, neg_neg,
      hkm.projEigOp_projEigOp hh' hsgn]
  have hadd := covDerivPhi_φ_add S V hV₂ x
  rw [show (fun y ↦ S.φ y (V₂ y)) = W from funext fun y ↦ by
      simp only [V₂, map_neg, S.φ_apply_φ, show S.η y (W y) = 0 by rw [← hWeig y, hkm.η_projEigOp],
        zero_smul, add_zero, neg_neg],
    hkm.covDerivPhi_eig_eig hh' hsgn hV hV₂ hVeig hV₂eig x, map_zero, add_zero,
    show S.η x (V₂ x) = 0 by rw [← hV₂eig x, hkm.η_projEigOp], zero_smul, add_zero,
    hkm.isAlmostKenmotsu.covDerivEta_eq V hV₂ x,
    show S.η x (V x) = 0 by rw [← hVeig x, hkm.η_projEigOp], zero_mul, sub_zero] at hadd
  rw [hadd]; congr 1
  simp only [V₂, inner_neg_right, S.inner_φ_right, hkm.isAlmostKenmotsu.φ_hPrimeOp, inner_add_left]
  ring

/-- Full covariant derivative formula for `φ` on a `(k, μ)'`-almost Kenmotsu manifold with `h' ≠ 0`
(Dileo–Pastore):
`(∇_X φ) Y = ⟪φ X + h X, Y⟫ ξ - η(Y) (φ X + h X)`. -/
theorem covDerivPhi_eq (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    (X : Π x : M, TangentSpace I x) {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y))
    (x : M) :
    S.covDerivPhi X Y x =
      inner ℝ (S.φ x (X x) + hOp S x (X x)) (Y x) • S.ξ x -
        S.η x (Y x) • (S.φ x (X x) + hOp S x (X x)) := by
  let Mop (y : M) : TangentSpace I y →ₗ[ℝ] TangentSpace I y := S.φ y + hOp S y
  have hMop (y : M) (u : TangentSpace I y) : Mop y u = S.φ y u + hOp S y u := rfl
  simpa only [hMop, one_mul] using
    hkm.eq_of_eig_cases hh' S.covDerivPhi
      (fun X₁ X₂ Y y ↦ by
        simp only [AlmostContactMetricStructure.covDerivPhi_def, Pi.add_apply, map_add]; module)
      (fun f X Y y ↦ by
        simp only [AlmostContactMetricStructure.covDerivPhi_def, Pi.smul_apply', map_smul,
          smul_sub])
      (fun {X₁ X₂} Y y hx ↦ by simp only [AlmostContactMetricStructure.covDerivPhi_def, hx])
      (fun A _ _ h1 h2 y ↦ S.covDerivPhi_add_right A h1 h2 y)
      (fun A _ _ hf h1 y ↦ S.covDerivPhi_smul_right A hf h1 y) Mop
      (fun y ↦ by simp [hMop, S.φ_ξ, hOp_ξ])
      (fun y u ↦ by simp [hMop, S.η_φ, hkm.isAlmostKenmotsu.η_hOp])
      (fun {_} hA y ↦ hkm.isAlmostKenmotsu.covDerivPhi_ξ hA y)
      (fun A y ↦ covDerivPhi_ξ_right_almostKenmotsu hkm.isAlmostKenmotsu A y) 1
      (fun sgn hsgn {V₁ V₂} hV₁ hV₂ hV₁e hV₂e y ↦ by
        have horth : inner ℝ (Mop y (V₁ y)) (V₂ y) = 0 := by
          rw [hMop, ← hkm.isAlmostKenmotsu.φ_hPrimeOp, ← hV₁e y, hkm.hPrimeOp_projEigOp hh' hsgn,
            hV₁e y, map_smul, inner_add_left, real_inner_smul_left, ← hV₁e y, hkm.φ_projEigOp,
            ← hV₂e y, real_inner_comm, hkm.inner_projEigOp_neg hh' hsgn, mul_zero, add_zero]
        rw [hkm.covDerivPhi_eig_eig hh' hsgn hV₁ hV₂ hV₁e hV₂e y, horth, mul_zero, zero_smul])
      (fun sgn hsgn {V W} hV hW hVe hWe y ↦ by
        simpa only [hMop, one_mul] using hkm.covDerivPhi_eig_neg hh' hsgn hV hW hVe hWe y)
      X hY x

end CovDerivStructure

/-! ### 5. Wang–Liu Ricci operator and scalar curvature (`\label{2.9}`) -/

section RicciCurvature

omit [T2Space M] in
private theorem contMDiff_leviCivita_apply {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    CMDiff ∞ (T% fun y ↦ leviCivitaConnection I M Y y (X y)) :=
  (contMDiffOn_univ.mp (ContMDiffCovariantDerivative.contMDiff.contMDiff
    (cov := leviCivitaConnection I M) hY.contMDiffOn)).clm_bundle_apply hX

private theorem projEigOp_mlieBracket (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu)
    (hh' : hPrimeOp S ≠ 0) {sgn : ℝ} (hsgn : sgn ^ 2 = 1)
    {V₁ V₂ : Π x : M, TangentSpace I x} (hV₁ : CMDiff ∞ (T% V₁)) (hV₂ : CMDiff ∞ (T% V₂))
    (hV₁eig : ∀ y, projEigOp S k sgn y (V₁ y) = V₁ y)
    (hV₂eig : ∀ y, projEigOp S k sgn y (V₂ y) = V₂ y) (x : M) :
    projEigOp S k sgn x (mlieBracket I V₁ V₂ x) = mlieBracket I V₁ V₂ x := by
  let cov := leviCivitaConnection I M
  have ht : cov.IsTorsionFree := (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).2
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (M := M) I)
  rw [((isTorsionFree_iff cov).1 ht (hV₁.mdifferentiableAt (by simp))
    (hV₂.mdifferentiableAt (by simp))).symm]; dsimp only [cov]
  rw [hkm.covDeriv_eig_of_eig hh' hsgn (hV₁eig x) hV₂ hV₂eig,
    hkm.covDeriv_eig_of_eig hh' hsgn (hV₂eig x) hV₁ hV₁eig, real_inner_comm (V₂ x) (V₁ x),
    sub_sub_sub_cancel_right, map_sub, hkm.projEigOp_projEigOp hh' hsgn,
    hkm.projEigOp_projEigOp hh' hsgn]

private theorem inner_covDeriv_eig_eig_neg (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu)
    (hh' : hPrimeOp S ≠ 0) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) {x : M} {u w : TangentSpace I x}
    (hu : projEigOp S k sgn x u = u) {V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V))
    (hVeig : ∀ y, projEigOp S k sgn y (V y) = V y) (hw : projEigOp S k (-sgn) x w = w) :
    inner ℝ (leviCivitaConnection I M V x u) w = 0 := by
  rw [hkm.covDeriv_eig_of_eig hh' hsgn hu hV hVeig, inner_sub_left, real_inner_smul_left,
    S.inner_ξ_left, ← hw, hkm.η_projEigOp, mul_zero, sub_zero, hkm.inner_projEigOp_neg hh' hsgn]

private theorem inner_covDeriv_neg_eig_neg (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu)
    (hh' : hPrimeOp S ≠ 0) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) {x : M} {u w : TangentSpace I x}
    (hu : projEigOp S k (-sgn) x u = u) {V : Π y : M, TangentSpace I y}
    (hV : CMDiff ∞ (T% V)) (hVeig : ∀ y, projEigOp S k sgn y (V y) = V y)
    (hw : projEigOp S k (-sgn) x w = w) :
    inner ℝ (leviCivitaConnection I M V x u) w = 0 := by
  have hsgn' : (-sgn) ^ 2 = 1 := by simpa using hsgn
  have hmem : projEigOp S k sgn x (leviCivitaConnection I M V x u) =
      leviCivitaConnection I M V x u := by
    simpa only [neg_neg] using hkm.covDeriv_eig_of_neg_eig hh' hsgn' hu hV (by simpa using hVeig)
  rw [← hmem, ← hw, hkm.inner_projEigOp_neg hh' hsgn]

private theorem curvature_eig_neg_eig_inner_neg (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu)
    (hh' : hPrimeOp S ≠ 0) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) {x : M}
    {v₁ v₂ w₁ w₂ : TangentSpace I x} (hv₁ : projEigOp S k sgn x v₁ = v₁)
    (hv₂ : projEigOp S k sgn x v₂ = v₂) (hw₁ : projEigOp S k (-sgn) x w₁ = w₁)
    (hw₂ : projEigOp S k (-sgn) x w₂ = w₂) :
    inner ℝ ((leviCivitaConnection I M).curvatureTensor x v₁ w₁ v₂) w₂ =
      (k + 2) * inner ℝ v₁ v₂ * inner ℝ w₁ w₂ := by
  let cov := leviCivitaConnection I M
  have hcov := cov.isCovariantDerivativeOn (s := Set.univ)
  have ht : cov.IsTorsionFree := (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).2
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (M := M) I)
  have hsgn' : (-sgn) ^ 2 = 1 := by simpa using hsgn
  obtain ⟨V₁, hV₁, hV₁x, hV₁eig⟩ := hkm.exists_contMDiff_projEigOp_eq hh' hsgn hv₁
  obtain ⟨V₂, hV₂, hV₂x, hV₂eig⟩ := hkm.exists_contMDiff_projEigOp_eq hh' hsgn hv₂
  obtain ⟨W₁, hW₁, hW₁x, hW₁eig⟩ := hkm.exists_contMDiff_projEigOp_eq hh' hsgn' hw₁
  let Z₁ : Π y : M, TangentSpace I y := fun y ↦ cov V₂ y (W₁ y)
  have ht1 : inner ℝ (cov Z₁ x (V₁ x)) w₂ = 0 :=
    hkm.inner_covDeriv_eig_eig_neg hh' hsgn (hV₁eig x) (contMDiff_leviCivita_apply hW₁ hV₂)
      (fun y ↦ by simpa only [neg_neg] using
        hkm.covDeriv_eig_of_neg_eig hh' hsgn' (hW₁eig y) hV₂ (by simpa using hV₂eig)) hw₂
  let P : Π y : M, TangentSpace I y := fun y ↦ projEigOp S k sgn y (cov V₂ y (V₁ y))
  let f : M → ℝ := fun y ↦ (1 + sgn * Real.sqrt (-k - 1)) * inner ℝ (V₁ y) (V₂ y)
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  have hP : CMDiff ∞ (T% P) :=
    contMDiff_projEigOp_apply S k sgn (contMDiff_leviCivita_apply hV₁ hV₂)
  have hf : ContMDiff I 𝓘(ℝ) ∞ f :=
    contMDiff_const.mul (ContMDiff.inner_bundle (E := TangentSpace I) hV₁ hV₂)
  have hξw : cov S.ξ x (W₁ x) = (1 - sgn * Real.sqrt (-k - 1)) • W₁ x := by
    rw [hkm.isAlmostKenmotsu.leviCivitaConnection_ξ_eq_add_hPrimeOp, ← hW₁eig x, hkm.η_projEigOp,
      zero_smul, sub_zero, hkm.hPrimeOp_projEigOp hh' hsgn', hW₁eig x]; module
  have hsq : (1 + sgn * Real.sqrt (-k - 1)) * (1 - sgn * Real.sqrt (-k - 1)) = k + 2 := by
    rw [show (1 + sgn * Real.sqrt (-k - 1)) * (1 - sgn * Real.sqrt (-k - 1)) =
        1 - sgn ^ 2 * Real.sqrt (-k - 1) ^ 2 by ring, hsgn, hkm.sqrt_neg_k_sub_one_sq hh']
    ring
  have ht2 : inner ℝ (cov (fun y ↦ cov V₂ y (V₁ y)) x (W₁ x)) w₂ =
      -((k + 2) * inner ℝ v₁ v₂ * inner ℝ w₁ w₂) := by
    rw [show (fun y ↦ cov V₂ y (V₁ y)) = P - f • S.ξ from funext fun y ↦
        hkm.covDeriv_eig_of_eig hh' hsgn (hV₁eig y) hV₂ hV₂eig,
      hcov.sub (hP.mdifferentiableAt (by simp))
        ((hf.smul_section hξ).mdifferentiableAt (by simp)) (Set.mem_univ x),
      sub_apply, hcov.leibniz (S.mdifferentiableAt_ξ x)
        (hf.contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ x),
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, inner_sub_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left,
      hkm.inner_covDeriv_neg_eig_neg hh' hsgn (hW₁eig x) hP
        (fun y ↦ hkm.projEigOp_projEigOp hh' hsgn y _) hw₂,
      S.inner_ξ_left, show S.η x w₂ = 0 by rw [← hw₂, hkm.η_projEigOp],
      mul_zero, add_zero, zero_sub, hξw, real_inner_smul_left]
    simp only [f, hV₁x, hV₂x, hW₁x]; linear_combination -inner ℝ v₁ v₂ * inner ℝ w₁ w₂ * hsq
  have ht3 : inner ℝ (cov V₂ x (mlieBracket I V₁ W₁ x)) w₂ = 0 := by
    have h2 : projEigOp S k sgn x (cov V₁ x (W₁ x)) = cov V₁ x (W₁ x) := by
      simpa only [neg_neg] using
        hkm.covDeriv_eig_of_neg_eig hh' hsgn' (hW₁eig x) hV₁ (by simpa using hV₁eig)
    rw [((isTorsionFree_iff cov).1 ht (hV₁.mdifferentiableAt (by simp))
        (hW₁.mdifferentiableAt (by simp))).symm, map_sub, inner_sub_left,
      hkm.inner_covDeriv_neg_eig_neg hh' hsgn
        (hkm.covDeriv_eig_of_neg_eig hh' hsgn (hV₁eig x) hW₁ hW₁eig) hV₂ hV₂eig hw₂,
      hkm.inner_covDeriv_eig_eig_neg hh' hsgn h2 hV₂ hV₂eig hw₂, sub_zero]
  conv_lhs =>
    rw [← hV₁x, ← hV₂x, ← hW₁x, cov.curvatureTensor_apply x hV₁ hW₁ hV₂, curvatureOperator_apply]
  rw [inner_sub_left, inner_sub_left, ht1, ht2, ht3, sub_zero, zero_sub, neg_neg]

private theorem curvature_eig_eig_neg (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu)
    (hh' : hPrimeOp S ≠ 0) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) {x : M}
    {v₁ v₂ w : TangentSpace I x} (hv₁ : projEigOp S k sgn x v₁ = v₁)
    (hv₂ : projEigOp S k sgn x v₂ = v₂) (hw : projEigOp S k (-sgn) x w = w) :
    (leviCivitaConnection I M).curvatureTensor x v₁ v₂ w = 0 := by
  let cov := leviCivitaConnection I M
  have hsgn' : (-sgn) ^ 2 = 1 := by simpa using hsgn
  obtain ⟨V₁, hV₁, hV₁x, hV₁eig⟩ := hkm.exists_contMDiff_projEigOp_eq hh' hsgn hv₁
  obtain ⟨V₂, hV₂, hV₂x, hV₂eig⟩ := hkm.exists_contMDiff_projEigOp_eq hh' hsgn hv₂
  obtain ⟨W, hW, hWx, hWeig⟩ := hkm.exists_contMDiff_projEigOp_eq hh' hsgn' hw
  have hmem : projEigOp S k (-sgn) x (cov.curvatureTensor x v₁ v₂ w) =
      cov.curvatureTensor x v₁ v₂ w := by
    rw [← hV₁x, ← hV₂x, ← hWx, cov.curvatureTensor_apply x hV₁ hV₂ hW, curvatureOperator_apply,
      map_sub, map_sub, hkm.covDeriv_eig_of_neg_eig hh' hsgn (hV₁eig x)
        (contMDiff_leviCivita_apply hV₂ hW)
        (fun y ↦ hkm.covDeriv_eig_of_neg_eig hh' hsgn (hV₂eig y) hW hWeig),
      hkm.covDeriv_eig_of_neg_eig hh' hsgn (hV₂eig x) (contMDiff_leviCivita_apply hV₁ hW)
        (fun y ↦ hkm.covDeriv_eig_of_neg_eig hh' hsgn (hV₁eig y) hW hWeig),
      hkm.covDeriv_eig_of_neg_eig hh' hsgn
        (hkm.projEigOp_mlieBracket hh' hsgn hV₁ hV₂ hV₁eig hV₂eig x) hW hWeig]
  have hbi := congrArg (fun q ↦ inner ℝ q (cov.curvatureTensor x v₁ v₂ w))
    (cov.curvatureTensor_cyclic_eq_zero
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (M := M) I) x v₁ v₂ w)
  rw [inner_add_left, inner_add_left, inner_zero_left, cov.curvatureTensor_antisymm x w v₁,
    LinearMap.neg_apply, inner_neg_left,
    hkm.curvature_eig_neg_eig_inner_neg hh' hsgn hv₂ hv₁ hw hmem,
    hkm.curvature_eig_neg_eig_inner_neg hh' hsgn hv₁ hv₂ hw hmem, real_inner_comm v₂ v₁,
    add_neg_cancel_right] at hbi
  exact inner_self_eq_zero.mp hbi

private theorem curvature_eig_eig_eig (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu)
    (hh' : hPrimeOp S ≠ 0) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) {x : M}
    {v₁ v₂ v₃ : TangentSpace I x} (hv₁ : projEigOp S k sgn x v₁ = v₁)
    (hv₂ : projEigOp S k sgn x v₂ = v₂) (hv₃ : projEigOp S k sgn x v₃ = v₃) :
    (leviCivitaConnection I M).curvatureTensor x v₁ v₂ v₃ =
      (k - 2 * sgn * Real.sqrt (-k - 1)) • (inner ℝ v₂ v₃ • v₁ - inner ℝ v₁ v₃ • v₂) := by
  let cov := leviCivitaConnection I M
  let δ := Real.sqrt (-k - 1)
  have hsgn' : (-sgn) ^ 2 = 1 := by simpa using hsgn
  obtain ⟨V₁, hV₁, hV₁x, hV₁eig⟩ := hkm.exists_contMDiff_projEigOp_eq hh' hsgn hv₁
  obtain ⟨V₂, hV₂, hV₂x, hV₂eig⟩ := hkm.exists_contMDiff_projEigOp_eq hh' hsgn hv₂
  obtain ⟨V₃, hV₃, hV₃x, hV₃eig⟩ := hkm.exists_contMDiff_projEigOp_eq hh' hsgn hv₃
  let φV₃ : Π y : M, TangentSpace I y := fun y ↦ S.φ y (V₃ y)
  have hφV₃ : CMDiff ∞ (T% φV₃) := S.contMDiff_φ_apply hV₃
  have hφV₃eig : ∀ y, projEigOp S k (-sgn) y (φV₃ y) = φV₃ y := fun y ↦ by
    simp only [φV₃]; rw [← hV₃eig y, hkm.φ_projEigOp, hkm.projEigOp_projEigOp hh' hsgn']
  have hφ_cov (A : Π y : M, TangentSpace I y) (y : M) (hAy : projEigOp S k sgn y (A y) = A y) :
      cov φV₃ y (A y) = S.φ y (cov V₃ y (A y)) := sub_eq_zero.mp <| by
    rw [← AlmostContactMetricStructure.covDerivPhi_def, hkm.covDerivPhi_eq hh' A hV₃ y, ← hAy,
      ← hkm.isAlmostKenmotsu.φ_hPrimeOp, hkm.hPrimeOp_projEigOp hh' hsgn, hAy, map_smul,
      inner_add_left, real_inner_smul_left, ← hAy, hkm.φ_projEigOp, ← hV₃eig y, real_inner_comm,
      hkm.inner_projEigOp_neg hh' hsgn, mul_zero, add_zero, zero_smul, hkm.η_projEigOp, zero_smul,
      sub_zero]
  have hstep (A B : Π y : M, TangentSpace I y) (hB : CMDiff ∞ (T% B))
      (hAeig : ∀ y, projEigOp S k sgn y (A y) = A y)
      (hBeig : ∀ y, projEigOp S k sgn y (B y) = B y) :
      cov (fun y ↦ S.φ y (cov V₃ y (B y))) x (A x) =
        S.φ x (cov (fun y ↦ cov V₃ y (B y)) x (A x)) +
          ((1 + sgn * δ) ^ 2 * inner ℝ (B x) (V₃ x)) • S.φ x (A x) := by
    let Z : Π y : M, TangentSpace I y := fun y ↦ cov V₃ y (B y)
    have hZsp := hkm.covDeriv_eig_of_eig hh' hsgn (hBeig x) hV₃ hV₃eig
    have hZ_orth : inner ℝ (S.φ x (A x)) (Z x) = 0 := by
      dsimp only [Z]; rw [hZsp, inner_sub_right, real_inner_smul_right, S.inner_ξ_right, S.η_φ,
        mul_zero, sub_zero, ← hAeig x, hkm.φ_projEigOp, real_inner_comm,
        hkm.inner_projEigOp_neg hh' hsgn]
    have hZ_η : S.η x (Z x) = -(1 + sgn * δ) * inner ℝ (B x) (V₃ x) := by
      dsimp only [Z]; rw [hZsp, map_sub, map_smul, hkm.η_projEigOp, S.η_ξ, smul_eq_mul]
      simp only [δ]; ring
    have hcd : S.covDerivPhi A Z x = ((1 + sgn * δ) ^ 2 * inner ℝ (B x) (V₃ x)) • S.φ x (A x) := by
      rw [hkm.covDerivPhi_eq hh' A (contMDiff_leviCivita_apply hB hV₃) x,
        show S.φ x (A x) + hOp S x (A x) = (1 + sgn * δ) • S.φ x (A x) by
          rw [← hkm.isAlmostKenmotsu.φ_hPrimeOp, ← hAeig x, hkm.hPrimeOp_projEigOp hh' hsgn,
            hAeig x, map_smul]; dsimp only [δ]; module,
        real_inner_smul_left, hZ_orth, mul_zero, zero_smul, zero_sub, hZ_η, smul_smul]
      simp only [neg_mul, neg_smul, neg_neg]; rw [← smul_smul, sq]; module
    rw [← hcd, AlmostContactMetricStructure.covDerivPhi_def]; module
  have hR_eq : 0 = S.φ x (cov.curvatureTensor x v₁ v₂ v₃) +
      (1 + sgn * δ) ^ 2 • (inner ℝ v₂ v₃ • S.φ x v₁ - inner ℝ v₁ v₃ • S.φ x v₂) := by
    rw [← hkm.curvature_eig_eig_neg hh' hsgn hv₁ hv₂ (hφV₃eig x), ← hV₁x, ← hV₂x,
      cov.curvatureTensor_apply x hV₁ hV₂ hφV₃, curvatureOperator_apply, ← hV₃x,
      cov.curvatureTensor_apply x hV₁ hV₂ hV₃, curvatureOperator_apply,
      show (fun y ↦ cov φV₃ y (V₂ y)) = fun y ↦ S.φ y (cov V₃ y (V₂ y)) from
        funext fun y ↦ hφ_cov V₂ y (hV₂eig y),
      show (fun y ↦ cov φV₃ y (V₁ y)) = fun y ↦ S.φ y (cov V₃ y (V₁ y)) from
        funext fun y ↦ hφ_cov V₁ y (hV₁eig y),
      hstep V₁ V₂ hV₂ hV₁eig hV₂eig, hstep V₂ V₁ hV₁ hV₂eig hV₁eig,
      hφ_cov (mlieBracket I V₁ V₂) x
        (hkm.projEigOp_mlieBracket hh' hsgn hV₁ hV₂ hV₁eig hV₂eig x), map_sub, map_sub]; module
  have hηR : S.η x (cov.curvatureTensor x v₁ v₂ v₃) = 0 := by
    rw [← S.inner_ξ_right,
      (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).inner_curvatureTensor_eq_neg
        x v₁ v₂ v₃ (S.ξ x),
      hkm.curvatureTensor_ξ x v₁ v₂, ← hv₁, ← hv₂, hkm.η_projEigOp, hkm.η_projEigOp]; simp
  have hφR := congrArg (fun q ↦ -S.φ x q) hR_eq
  simp only [map_zero, neg_zero, map_add, map_smul, map_sub, S.φ_apply_φ, hηR,
    show S.η x v₁ = 0 by rw [← hv₁, hkm.η_projEigOp],
    show S.η x v₂ = 0 by rw [← hv₂, hkm.η_projEigOp], zero_smul, add_zero] at hφR
  have hc : -(1 + sgn * δ) ^ 2 = k - 2 * sgn * δ := by
    rw [show -(1 + sgn * δ) ^ 2 = -(1 + 2 * sgn * δ + sgn ^ 2 * δ ^ 2) by ring, hsgn,
      hkm.sqrt_neg_k_sub_one_sq hh']; ring
  have hfin : cov.curvatureTensor x v₁ v₂ v₃ +
      (1 + sgn * δ) ^ 2 • (inner ℝ v₂ v₃ • v₁ - inner ℝ v₁ v₃ • v₂) = 0 :=
    (by module : _ = -(-cov.curvatureTensor x v₁ v₂ v₃ +
      (1 + sgn * δ) ^ 2 • (inner ℝ v₂ v₃ • -v₁ - inner ℝ v₁ v₃ • -v₂))).trans hφR.symm
  rw [eq_neg_of_add_eq_zero_left hfin, ← neg_smul, hc]

private theorem trace_split_eig (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu)
    (hh' : hPrimeOp S ≠ 0) {sgn : ℝ} (hsgn : sgn ^ 2 = 1)
    (x : M) (L : TangentSpace I x →ₗ[ℝ] TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x) L =
      inner ℝ (L (S.ξ x)) (S.ξ x) +
        LinearMap.trace ℝ (TangentSpace I x)
          ((projEigOp S k sgn x).comp (L.comp (projEigOp S k sgn x))) +
        LinearMap.trace ℝ (TangentSpace I x)
          ((projEigOp S k (-sgn) x).comp (L.comp (projEigOp S k (-sgn) x))) := by
  let Qξ : TangentSpace I x →ₗ[ℝ] TangentSpace I x := (S.η x).smulRight (S.ξ x)
  let Pp := projEigOp S k sgn x; let Pn := projEigOp S k (-sgn) x
  have hL : L = Qξ.comp L + Pp.comp L + Pn.comp L := by
    rw [← LinearMap.add_comp, ← LinearMap.add_comp,
      show Qξ + Pp + Pn = LinearMap.id from LinearMap.ext fun u ↦ projEigOp_add_neg S k sgn x u,
      LinearMap.id_comp]
  have h1 : LinearMap.trace ℝ (TangentSpace I x) (Qξ.comp L) = inner ℝ (L (S.ξ x)) (S.ξ x) := by
    rw [show Qξ.comp L = ((S.η x).comp L).smulRight (S.ξ x) from by ext u; simp [Qξ],
      LinearMap.trace_smulRight, LinearMap.comp_apply, S.inner_ξ_right]
  have htr (s : ℝ) (hs : s ^ 2 = 1) :
      LinearMap.trace ℝ (TangentSpace I x) ((projEigOp S k s x).comp L) =
        LinearMap.trace ℝ (TangentSpace I x)
          ((projEigOp S k s x).comp (L.comp (projEigOp S k s x))) := by
    have hpp : (projEigOp S k s x).comp L = projEigOp S k s x * (projEigOp S k s x * L) := by
      ext u; exact (hkm.projEigOp_projEigOp hh' hs x (L u)).symm
    rw [hpp, LinearMap.trace_mul_comm]; rfl
  conv_lhs => rw [hL]
  rw [map_add, map_add, h1, htr sgn hsgn, htr (-sgn) (by simpa using hsgn)]

private theorem ricciTensor_eig_eig (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu)
    (hh' : hPrimeOp S ≠ 0) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) {u v : TangentSpace I x}
    (hu : projEigOp S k sgn x u = u) (hv : projEigOp S k sgn x v = v) :
    (leviCivitaConnection I M).ricciTensor x u v =
      (-2 * (n : ℝ) - 2 * (n : ℝ) * sgn * Real.sqrt (-k - 1)) * inner ℝ u v := by
  let L := (((leviCivitaConnection I M).curvatureTensor x).flip u).flip v
  have hsgn' : (-sgn) ^ 2 = 1 := by simpa using hsgn
  have hξ : inner ℝ (L (S.ξ x)) (S.ξ x) = (k - 2 * sgn * Real.sqrt (-k - 1)) * inner ℝ u v := by
    simp only [L, LinearMap.flip_apply, hkm.curvatureTensor_ξ_left x u v, hkm.mu_eq_neg_two hh',
      show S.η x v = 0 by rw [← hv, hkm.η_projEigOp], zero_smul, sub_zero,
      show hPrimeOp S x u = (sgn * Real.sqrt (-k - 1)) • u by
        rw [← hu, hkm.hPrimeOp_projEigOp hh' hsgn, hu],
      real_inner_smul_left, inner_add_left, S.inner_ξ_left, S.η_ξ, mul_one]; ring
  have hp : (projEigOp S k sgn x).comp (L.comp (projEigOp S k sgn x)) =
      (k - 2 * sgn * Real.sqrt (-k - 1)) •
        (inner ℝ u v • projEigOp S k sgn x - (innerₗ (TangentSpace I x) v).smulRight u) := by
    ext w
    simp only [L, LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.smulRight_apply]
    change projEigOp S k sgn x
        ((leviCivitaConnection I M).curvatureTensor x (projEigOp S k sgn x w) u v) =
      (k - 2 * sgn * Real.sqrt (-k - 1)) • (inner ℝ u v • projEigOp S k sgn x w - inner ℝ v w • u)
    rw [hkm.curvature_eig_eig_eig hh' hsgn (hkm.projEigOp_projEigOp hh' hsgn x w) hu hv,
      map_smul, map_sub, map_smul, map_smul, hkm.projEigOp_projEigOp hh' hsgn, hu,
      hkm.isSymmetric_projEigOp, hv, real_inner_comm v w]
  have hn : (projEigOp S k (-sgn) x).comp (L.comp (projEigOp S k (-sgn) x)) =
      (-(k + 2) * inner ℝ u v) • projEigOp S k (-sgn) x := by
    ext w; apply ext_inner_right ℝ; intro z
    simp only [L, LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.smul_apply]
    rw [hkm.isSymmetric_projEigOp,
      (leviCivitaConnection I M).curvatureTensor_antisymm x (projEigOp S k (-sgn) x w) u,
      LinearMap.neg_apply, inner_neg_left, hkm.curvature_eig_neg_eig_inner_neg hh' hsgn hu hv
        (hkm.projEigOp_projEigOp hh' hsgn' x w) (hkm.projEigOp_projEigOp hh' hsgn' x z),
      real_inner_smul_left]
    conv_lhs =>
      rhs; rhs
      rw [hkm.isSymmetric_projEigOp, hkm.projEigOp_projEigOp hh' hsgn',
        ← hkm.isSymmetric_projEigOp]
    ring
  rw [CovariantDerivative.ricciTensor_apply, hkm.trace_split_eig hh' hsgn x L, hξ, hp, hn]
  simp only [map_smul, map_sub, LinearMap.trace_smulRight, hkm.trace_projEigOp sgn hdim x,
    hkm.trace_projEigOp (-sgn) hdim x, smul_eq_mul]
  change _ + _ * (_ - inner ℝ v u) + _ = _; rw [real_inner_comm v u]; ring

private theorem ricciTensor_eig_neg (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu)
    (hh' : hPrimeOp S ≠ 0) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) (x : M) {u v : TangentSpace I x}
    (hu : projEigOp S k sgn x u = u) (hv : projEigOp S k (-sgn) x v = v) :
    (leviCivitaConnection I M).ricciTensor x u v = 0 := by
  let L := (((leviCivitaConnection I M).curvatureTensor x).flip u).flip v
  have hsgn' : (-sgn) ^ 2 = 1 := by simpa using hsgn
  have hξ : inner ℝ (L (S.ξ x)) (S.ξ x) = 0 := by
    simp [L, LinearMap.flip_apply, hkm.curvatureTensor_ξ_left x u v,
      show S.η x v = 0 by rw [← hv, hkm.η_projEigOp],
      show hPrimeOp S x u = (sgn * Real.sqrt (-k - 1)) • u by
        rw [← hu, hkm.hPrimeOp_projEigOp hh' hsgn, hu],
      show inner ℝ u v = 0 by rw [← hu, ← hv, hkm.inner_projEigOp_neg hh' hsgn],
      real_inner_smul_left]
  have hp : (projEigOp S k sgn x).comp (L.comp (projEigOp S k sgn x)) = 0 := by
    ext w
    simp [L, hkm.curvature_eig_eig_neg hh' hsgn (hkm.projEigOp_projEigOp hh' hsgn x w) hu hv]
  have hn : (projEigOp S k (-sgn) x).comp (L.comp (projEigOp S k (-sgn) x)) = 0 := by
    ext w; apply ext_inner_right ℝ; intro z
    simp only [L, LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.zero_apply, inner_zero_left]
    rw [hkm.isSymmetric_projEigOp,
      (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).inner_curvatureTensor_swap_pairs
        (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (M := M) I) x
        (projEigOp S k (-sgn) x w) u v (projEigOp S k (-sgn) x z),
      (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).inner_curvatureTensor_eq_neg
        x v (projEigOp S k (-sgn) x z) (projEigOp S k (-sgn) x w) u,
      hkm.curvature_eig_eig_neg hh' hsgn' hv (hkm.projEigOp_projEigOp hh' hsgn' x z)
        (by simpa using hu), inner_zero_right, neg_zero]
  rw [CovariantDerivative.ricciTensor_apply, hkm.trace_split_eig hh' hsgn x L, hξ, hp, hn]; simp

/-- Full Ricci tensor formula on a `(k, μ)'`-almost Kenmotsu manifold with `h' ≠ 0`
(Wang–Liu, `\label{2.9}`):
`Ric(u, v) = -2 n ⟪u, v⟫ + 2 n (k + 1) η(u) η(v) - 2 n ⟪h' u, v⟫`. -/
theorem ricciTensor_eq (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u v =
      (-2 * (n : ℝ)) * inner ℝ u v + 2 * (n : ℝ) * (k + 1) * (S.η x u * S.η x v) -
        2 * (n : ℝ) * inner ℝ (hPrimeOp S x u) v := by
  have hs1 : (1 : ℝ) ^ 2 = 1 := one_pow 2; have hs_1 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  let u₁ := projEigOp S k 1 x u; let u₂ := projEigOp S k (-1) x u
  let v₁ := projEigOp S k 1 x v; let v₂ := projEigOp S k (-1) x v
  have hu₁ : projEigOp S k 1 x u₁ = u₁ := hkm.projEigOp_projEigOp hh' hs1 x u
  have hu₂ : projEigOp S k (-1) x u₂ = u₂ := hkm.projEigOp_projEigOp hh' hs_1 x u
  have hv₁ : projEigOp S k 1 x v₁ = v₁ := hkm.projEigOp_projEigOp hh' hs1 x v
  have hv₂ : projEigOp S k (-1) x v₂ = v₂ := hkm.projEigOp_projEigOp hh' hs_1 x v
  have hξ : ∀ w, (leviCivitaConnection I M).ricciTensor x (S.ξ x) w =
      (2 * (n : ℝ) * k) * S.η x w := fun w ↦ by
    rw [(isMetricCompatible_leviCivitaConnection (I := I) (M := M)).ricciTensor_comm _
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (M := M) I) x (S.ξ x) w,
      hkm.ricciTensor_ξ hdim x w]
  have ho₂₁ : inner ℝ (projEigOp S k (-1) x u) (projEigOp S k 1 x v) = 0 := by
    rw [real_inner_comm]; exact hkm.inner_projEigOp_neg hh' hs1 x v u
  have hu : u = S.η x u • S.ξ x + u₁ + u₂ := (projEigOp_add_neg S k 1 x u).symm
  have hv : v = S.η x v • S.ξ x + v₁ + v₂ := (projEigOp_add_neg S k 1 x v).symm
  conv_lhs =>
    rw [hu, hv]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hkm.ricciTensor_ξ hdim x, hξ, hkm.ricciTensor_eig_eig hh' hs1 hdim x hu₁ hv₁,
      hkm.ricciTensor_eig_eig hh' hs_1 hdim x hu₂ hv₂,
      hkm.ricciTensor_eig_neg hh' hs1 x hu₁ hv₂,
      hkm.ricciTensor_eig_neg hh' hs_1 x hu₂ (by simpa using hv₁), S.η_ξ]
  conv_rhs => rw [hu, hv]
  dsimp only [u₁, u₂, v₁, v₂]
  simp only [map_add, map_smul, map_zero, hPrimeOp_ξ, hkm.hPrimeOp_projEigOp hh' hs1 x u,
    hkm.hPrimeOp_projEigOp hh' hs_1 x u, hkm.η_projEigOp, inner_add_left, inner_add_right,
    inner_zero_left, real_inner_smul_left, real_inner_smul_right, S.inner_ξ_left, S.inner_ξ_right,
    S.η_ξ, hkm.inner_projEigOp_neg hh' hs1 x u v, ho₂₁]
  ring

/-- Ricci operator formula on a `(k, μ)'`-almost Kenmotsu manifold with `h' ≠ 0`
(Wang–Liu, `\label{2.9}`):
`Q u = -2 n u + 2 n (k + 1) η(u) ξ - 2 n h' u`. -/
theorem ricciOperator_eq (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) (u : TangentSpace I x) :
    ricciOperator I x u =
      (-2 * (n : ℝ)) • u + (2 * (n : ℝ) * (k + 1) * S.η x u) • S.ξ x -
        (2 * (n : ℝ)) • hPrimeOp S x u := by
  apply ext_inner_right ℝ; intro v
  rw [inner_ricciOperator, hkm.ricciTensor_eq hh' hdim x u v]
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, S.inner_ξ_left]; ring

/-- Scalar curvature formula on a `(k, μ)'`-almost Kenmotsu manifold with `h' ≠ 0`
(Wang–Liu): `r = 2 n (k - 2 n)` when `dim E = 2n + 1`. -/
theorem scalarCurvature_eq (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) :
    (leviCivitaConnection I M).scalarCurvature x = 2 * (n : ℝ) * (k - 2 * (n : ℝ)) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [CovariantDerivative.scalarCurvature_eq_sum _ x b,
    show (∑ j, (leviCivitaConnection I M).ricciTensor x (b j) (b j)) =
        LinearMap.trace ℝ (TangentSpace I x) (ricciOperator I x) by
      rw [LinearMap.trace_eq_sum_inner _ b]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm, inner_ricciOperator],
    show ricciOperator I x = (-2 * (n : ℝ)) • LinearMap.id +
        (2 * (n : ℝ) * (k + 1)) • (S.η x).smulRight (S.ξ x) - (2 * (n : ℝ)) • hPrimeOp S x from by
      ext u
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
        LinearMap.smulRight_apply, hkm.ricciOperator_eq hh' hdim x u, smul_smul]]
  simp only [map_sub, map_add, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight,
    trace_hPrimeOp hkm.isAlmostKenmotsu x, S.η_ξ, finrank_tangentSpace_eq (I := I) hdim x,
    smul_eq_mul]; ring

end RicciCurvature

end IsKappaMuPrimeAlmostKenmotsu

end Papers.arxiv_2005_01552
