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

public import Papers.arxiv_2005_01552.Example5D

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# 5-Dimensional `(k, μ)'`-Almost Kenmotsu Example: Curvature and Quasi-Yamabe Soliton Analysis

This module completes the verification of Section 4 of Dibakar Dey and Pradip Majhi, *Almost
Kenmotsu metric as quasi Yamabe soliton* (`arXiv:2005.01552`), on the explicit `5`-dimensional
almost Kenmotsu manifold `(M₅, g₅, S₅)` constructed in `Papers.arxiv_2005_01552.Example5D`:

1. **Structure operators `h` and `h'`**: explicit frame formulas `hOp_frame5D`, `hPrimeOp_frame5D`,
   and nontriviality `hPrimeOp_S₅_ne_zero : hPrimeOp S₅ ≠ 0`.
2. **Riemann curvature and `(k, μ)'`-nullity**: exact frame curvature `curvatureTensor_frame5D` and
   verification of `IsKappaMuPrimeAlmostKenmotsu S₅ (-2) (-2)`.
3. **Ricci and scalar curvature**: `ricciTensor_frame5D`, `scalarCurvature_eq_neg_24`, and
   `scalarCurvature_ne_neg_80` (correcting the printed `r = -80` slip in Section 4).
4. **Metric Lie derivative and soliton refutations**: `lieDerivMetric_ξ_frame5D`,
   `not_isQuasiYamabeSoliton_const_smul_xi`, `not_isQuasiYamabeSoliton_xi`, and
   `not_isQuasiYamabeSoliton_xi_paper_constants`.
5. **True Section 4 identities and Theorem 3.2 non-vacuity witness**:
   `isStrictInfinitesimalContactTransformation_ξ`, `lieDerivEta_ξ_frame5D`,
   `lieDerivHPrime_ξ_frame5D`, `lieDerivHPrime_ξ_eq_zero`, and `isQuasiYamabeSoliton_zero_neg_24`.

## Source correspondence

- `main.tex` (`arXiv:2005.01552`, Section 4):
  - `h'` on `{ξ, e₂, e₃, e₄, e₅}`: `hOp_frame5D`, `hPrimeOp_frame5D`, `hPrimeOp_S₅_ne_zero`.
  - `(k, μ)'`-almost Kenmotsu (`k = -2`, `μ = -2`): `curvatureTensor_frame5D`,
    `isKappaMuPrimeAlmostKenmotsu_S₅`.
  - Ricci and scalar curvature (`r = -24 ≠ -80`): `ricciTensor_frame5D`,
    `scalarCurvature_eq_neg_24`, `scalarCurvature_ne_neg_80`.
  - Metric Lie derivative and refutation of the Section 4 quasi-Yamabe soliton claim:
    `lieDerivMetric_ξ_frame5D`, `not_isQuasiYamabeSoliton_const_smul_xi`,
    `not_isQuasiYamabeSoliton_xi`, `not_isQuasiYamabeSoliton_xi_paper_constants`.
  - `(𝓛_ξ η) X = 0`, `(𝓛_ξ h') X = 0`, and non-vacuity witness for `\label{t3.2}`:
    `isStrictInfinitesimalContactTransformation_ξ`, `lieDerivEta_ξ_frame5D`,
    `lieDerivHPrime_ξ_frame5D`, `lieDerivHPrime_ξ_eq_zero`, `isQuasiYamabeSoliton_zero_neg_24`.
-/

public section

open Bundle CovariantDerivative FiberBundle RiemannianGeometry TauCeti TauCeti.Manifold
  VectorField
open scoped ContDiff InnerProductSpace Manifold Papers.arxiv_2005_01552

noncomputable section

namespace Papers.arxiv_2005_01552

/-! ### 1. Structure operators `h` and `h'` on `M₅` -/

/-- Explicit action of `hPrimeOp S₅` on the orthonormal frame `frame5D`:
`h' ξ = 0`, `h' e₂ = e₂`, `h' e₃ = e₃`, `h' e₄ = -e₄`, `h' e₅ = -e₅`. -/
@[simp]
theorem hPrimeOp_frame5D (i : Fin 5) (x : M₅) :
    hPrimeOp S₅ x (frame5D i x) =
      match i with
      | 0 => 0
      | 1 => frame5D 1 x
      | 2 => frame5D 2 x
      | 3 => -frame5D 3 x
      | 4 => -frame5D 4 x := by
  have hle := isAlmostKenmotsu_S₅.leviCivitaConnection_ξ_eq_add_hPrimeOp x (frame5D i x)
  rw [leviCivitaConnection_ξ_eq, exampleStructure5D_η_eq_inner, exampleStructure5D_ξ] at hle
  have hsub : hPrimeOp S₅ x (frame5D i x) =
      (2 : ℝ) • (inner ℝ (frame5D i x) (frame5D 1 x) • frame5D 1 x +
          inner ℝ (frame5D i x) (frame5D 2 x) • frame5D 2 x) -
        (frame5D i x - inner ℝ (frame5D i x) (frame5D 0 x) • frame5D 0 x) := by
    rw [hle]
    module
  rw [hsub]
  fin_cases i <;>
    simp only [Fin.reduceFinMk, inner_frame5D, Fin.reduceEq, ↓reduceIte, zero_smul, one_smul,
      add_zero, zero_add, sub_zero, sub_self, smul_zero] <;>
    module

/-- Explicit action of `hOp S₅` on the orthonormal frame `frame5D`:
`h ξ = 0`, `h e₂ = e₄`, `h e₃ = e₅`, `h e₄ = e₂`, `h e₅ = e₃`. -/
@[simp]
theorem hOp_frame5D (i : Fin 5) (x : M₅) :
    hOp S₅ x (frame5D i x) =
      match i with
      | 0 => 0
      | 1 => frame5D 3 x
      | 2 => frame5D 4 x
      | 3 => frame5D 1 x
      | 4 => frame5D 2 x := by
  rw [← isAlmostKenmotsu_S₅.φ_hPrimeOp x (frame5D i x), hPrimeOp_frame5D]
  fin_cases i <;>
    simp only [map_zero, map_neg, exampleStructure5D_φ_frame5D, neg_neg]

/-- On `(M₅, S₅)`, the operator `h'` does not vanish identically. -/
theorem hPrimeOp_S₅_ne_zero : hPrimeOp S₅ ≠ 0 := by
  intro h0
  let x₀ : M₅ := WithMetric.toWithMetric exampleMetric5D (0 : E₅)
  have h1 := congrArg (fun T ↦ inner ℝ (T x₀ (frame5D 1 x₀)) (frame5D 1 x₀)) h0
  simp only [Pi.zero_apply, LinearMap.zero_apply, inner_zero_left, hPrimeOp_frame5D,
    inner_frame5D] at h1
  norm_num at h1

/-! ### 2. Riemann curvature tensor and `(k, μ)'`-nullity (`k = -2`, `μ = -2`) -/

private def lcCoeff' (i j m : Fin 5) : ℤ :=
  match i, j with
  | 1, 0 => if m = 1 then 2 else 0
  | 2, 0 => if m = 2 then 2 else 0
  | 1, 1 => if m = 0 then -2 else 0
  | 2, 2 => if m = 0 then -2 else 0
  | _, _ => 0

private def brCoeff' (i j m : Fin 5) : ℤ :=
  match i, j with
  | 0, 1 => if m = 1 then -2 else 0
  | 1, 0 => if m = 1 then 2 else 0
  | 0, 2 => if m = 2 then -2 else 0
  | 2, 0 => if m = 2 then 2 else 0
  | _, _ => 0

private def curvCoeff (i j k p : Fin 5) : ℤ :=
  match i, j, k with
  | 0, 1, 0 => if p = 1 then 4 else 0
  | 1, 0, 0 => if p = 1 then -4 else 0
  | 0, 1, 1 => if p = 0 then -4 else 0
  | 1, 0, 1 => if p = 0 then 4 else 0
  | 0, 2, 0 => if p = 2 then 4 else 0
  | 2, 0, 0 => if p = 2 then -4 else 0
  | 0, 2, 2 => if p = 0 then -4 else 0
  | 2, 0, 2 => if p = 0 then 4 else 0
  | 1, 2, 1 => if p = 2 then 4 else 0
  | 2, 1, 1 => if p = 2 then -4 else 0
  | 1, 2, 2 => if p = 1 then -4 else 0
  | 2, 1, 2 => if p = 1 then 4 else 0
  | _, _, _ => 0

private def curvFrame5D (i j k : Fin 5) (x : M₅) : TangentSpace 𝓘(ℝ, E₅) x :=
  match i, j, k with
  | 0, 1, 0 => (4 : ℝ) • frame5D 1 x
  | 1, 0, 0 => (-4 : ℝ) • frame5D 1 x
  | 0, 1, 1 => (-4 : ℝ) • frame5D 0 x
  | 1, 0, 1 => (4 : ℝ) • frame5D 0 x
  | 0, 2, 0 => (4 : ℝ) • frame5D 2 x
  | 2, 0, 0 => (-4 : ℝ) • frame5D 2 x
  | 0, 2, 2 => (-4 : ℝ) • frame5D 0 x
  | 2, 0, 2 => (4 : ℝ) • frame5D 0 x
  | 1, 2, 1 => (4 : ℝ) • frame5D 2 x
  | 2, 1, 1 => (-4 : ℝ) • frame5D 2 x
  | 1, 2, 2 => (-4 : ℝ) • frame5D 1 x
  | 2, 1, 2 => (4 : ℝ) • frame5D 1 x
  | _, _, _ => 0

private theorem leviCivita_frame5D_eq_sum (i j : Fin 5) (x : M₅) :
    leviCivitaConnection 𝓘(ℝ, E₅) M₅ (frame5D j) x (frame5D i x) =
      ∑ m : Fin 5, (lcCoeff' i j m : ℝ) • frame5D m x := by
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.reduceFinMk, leviCivitaConnection_frame5D, Fin.sum_univ_five, lcCoeff',
      Fin.reduceEq, ↓reduceIte, Int.cast_zero, Int.cast_ofNat, Int.cast_neg, zero_smul, add_zero,
      zero_add]

private theorem mlieBracket_frame5D_eq_sum (i j : Fin 5) (x : M₅) :
    mlieBracket 𝓘(ℝ, E₅) (frame5D i) (frame5D j) x =
      ∑ m : Fin 5, (brCoeff' i j m : ℝ) • frame5D m x := by
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.reduceFinMk, mlieBracket_frame5D, Fin.sum_univ_five, brCoeff',
      Fin.reduceEq, ↓reduceIte, Int.cast_zero, Int.cast_ofNat, Int.cast_neg, zero_smul, add_zero,
      zero_add]

private theorem inner_leviCivita_frame5D (a b p : Fin 5) (x : M₅) :
    inner ℝ (leviCivitaConnection 𝓘(ℝ, E₅) M₅ (frame5D b) x (frame5D a x)) (frame5D p x) =
      (lcCoeff' a b p : ℝ) := by
  rw [leviCivita_frame5D_eq_sum, sum_inner]
  simp only [real_inner_smul_left, inner_frame5D, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem curvFrame5D_eq_sum (i j k : Fin 5) (x : M₅) :
    curvFrame5D i j k x = ∑ p : Fin 5, (curvCoeff i j k p : ℝ) • frame5D p x := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [Fin.reduceFinMk, curvFrame5D, curvCoeff, Fin.sum_univ_five, Fin.reduceEq,
      ↓reduceIte, Int.cast_zero, Int.cast_ofNat, Int.cast_neg, zero_smul, add_zero, zero_add]

private theorem inner_curvFrame5D (i j k p : Fin 5) (x : M₅) :
    inner ℝ (curvFrame5D i j k x) (frame5D p x) = (curvCoeff i j k p : ℝ) := by
  rw [curvFrame5D_eq_sum, sum_inner]
  simp only [real_inner_smul_left, inner_frame5D, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem cov_const_smul_frame5D (c : ℝ) (m : Fin 5) (x : M₅)
    (u : TangentSpace 𝓘(ℝ, E₅) x) :
    leviCivitaConnection 𝓘(ℝ, E₅) M₅ (fun y ↦ c • frame5D m y) x u =
      c • leviCivitaConnection 𝓘(ℝ, E₅) M₅ (frame5D m) x u := by
  let cov := leviCivitaConnection 𝓘(ℝ, E₅) M₅
  have hleib := cov.isCovariantDerivativeOnUniv.leibniz
    ((contMDiff_frame5D m).mdifferentiableAt (x := x) (by simp))
    ((contMDiff_const (I := 𝓘(ℝ, E₅)) (I' := 𝓘(ℝ)) (n := ∞) (c := c)).mdifferentiableAt
      (x := x) (by simp))
  have hu := congrArg (fun L ↦ L u) hleib
  change cov ((fun _ : M₅ ↦ c) • frame5D m) x u = _
  rw [hu]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, mvfderiv_const,
    zero_apply, zero_smul, add_zero]
  rfl

private theorem cov_sum_univ_five (a : Fin 5 → ℝ) (x : M₅)
    (u : TangentSpace 𝓘(ℝ, E₅) x) :
    leviCivitaConnection 𝓘(ℝ, E₅) M₅ (fun y ↦ ∑ m : Fin 5, a m • frame5D m y) x u =
      ∑ m : Fin 5, a m • leviCivitaConnection 𝓘(ℝ, E₅) M₅ (frame5D m) x u := by
  let cov := leviCivitaConnection 𝓘(ℝ, E₅) M₅
  have hsec (m : Fin 5) :
      ContMDiff 𝓘(ℝ, E₅) 𝓘(ℝ, E₅).tangent ∞ (T% fun y ↦ a m • frame5D m y) :=
    (contMDiff_const (I := 𝓘(ℝ, E₅)) (I' := 𝓘(ℝ)) (n := ∞) (c := a m)).smul_section
      (contMDiff_frame5D m)
  have hmd (m : Fin 5) : MDifferentiableAt 𝓘(ℝ, E₅) 𝓘(ℝ, E₅).tangent
      (T% fun y ↦ a m • frame5D m y) x :=
    (hsec m).mdifferentiableAt (by simp)
  have hfun : (fun y ↦ ∑ m : Fin 5, a m • frame5D m y) =
      (fun y ↦ a 0 • frame5D 0 y) + ((fun y ↦ a 1 • frame5D 1 y) +
        ((fun y ↦ a 2 • frame5D 2 y) +
          ((fun y ↦ a 3 • frame5D 3 y) + (fun y ↦ a 4 • frame5D 4 y)))) := by
    funext y
    simp only [Fin.sum_univ_five, Pi.add_apply, add_assoc]
  change cov (fun y ↦ ∑ m : Fin 5, a m • frame5D m y) x u = _
  rw [hfun,
    cov.isCovariantDerivativeOnUniv.add (hmd 0)
      (((hsec 1).add_section
        ((hsec 2).add_section ((hsec 3).add_section (hsec 4)))).mdifferentiableAt (by simp))
      (Set.mem_univ x),
    add_apply,
    cov.isCovariantDerivativeOnUniv.add (hmd 1)
      (((hsec 2).add_section ((hsec 3).add_section (hsec 4))).mdifferentiableAt (by simp))
      (Set.mem_univ x),
    add_apply,
    cov.isCovariantDerivativeOnUniv.add (hmd 2)
      (((hsec 3).add_section (hsec 4)).mdifferentiableAt (by simp)) (Set.mem_univ x),
    add_apply,
    cov.isCovariantDerivativeOnUniv.add (hmd 3) (hmd 4) (Set.mem_univ x),
    add_apply, cov_const_smul_frame5D, cov_const_smul_frame5D, cov_const_smul_frame5D,
    cov_const_smul_frame5D, cov_const_smul_frame5D, Fin.sum_univ_five]
  module

/-- Explicit Riemann curvature tensor `R(frame5D i, frame5D j) (frame5D k)` on `M₅`. -/
@[simp]
theorem curvatureTensor_frame5D (i j k : Fin 5) (x : M₅) :
    (leviCivitaConnection 𝓘(ℝ, E₅) M₅).curvatureTensor x
        (frame5D i x) (frame5D j x) (frame5D k x) =
      match i, j, k with
      | 0, 1, 0 => (4 : ℝ) • frame5D 1 x
      | 1, 0, 0 => (-4 : ℝ) • frame5D 1 x
      | 0, 1, 1 => (-4 : ℝ) • frame5D 0 x
      | 1, 0, 1 => (4 : ℝ) • frame5D 0 x
      | 0, 2, 0 => (4 : ℝ) • frame5D 2 x
      | 2, 0, 0 => (-4 : ℝ) • frame5D 2 x
      | 0, 2, 2 => (-4 : ℝ) • frame5D 0 x
      | 2, 0, 2 => (4 : ℝ) • frame5D 0 x
      | 1, 2, 1 => (4 : ℝ) • frame5D 2 x
      | 2, 1, 1 => (-4 : ℝ) • frame5D 2 x
      | 1, 2, 2 => (-4 : ℝ) • frame5D 1 x
      | 2, 1, 2 => (4 : ℝ) • frame5D 1 x
      | _, _, _ => 0 := by
  let cov := leviCivitaConnection 𝓘(ℝ, E₅) M₅
  change cov.curvatureTensor x (frame5D i x) (frame5D j x) (frame5D k x) = curvFrame5D i j k x
  apply frame5D_ext
  intro p
  rw [cov.curvatureTensor_apply x (contMDiff_frame5D i) (contMDiff_frame5D j)
      (contMDiff_frame5D k),
    curvatureOperator_apply]
  have h1 : cov (fun y ↦ cov (frame5D k) y (frame5D j y)) x (frame5D i x) =
      ∑ m : Fin 5, (lcCoeff' j k m : ℝ) • cov (frame5D m) x (frame5D i x) := by
    have hfun : (fun y ↦ cov (frame5D k) y (frame5D j y)) =
        fun y ↦ ∑ m : Fin 5, (lcCoeff' j k m : ℝ) • frame5D m y :=
      funext fun y ↦ leviCivita_frame5D_eq_sum j k y
    rw [hfun]
    exact cov_sum_univ_five (fun m ↦ (lcCoeff' j k m : ℝ)) x (frame5D i x)
  have h2 : cov (fun y ↦ cov (frame5D k) y (frame5D i y)) x (frame5D j x) =
      ∑ m : Fin 5, (lcCoeff' i k m : ℝ) • cov (frame5D m) x (frame5D j x) := by
    have hfun : (fun y ↦ cov (frame5D k) y (frame5D i y)) =
        fun y ↦ ∑ m : Fin 5, (lcCoeff' i k m : ℝ) • frame5D m y :=
      funext fun y ↦ leviCivita_frame5D_eq_sum i k y
    rw [hfun]
    exact cov_sum_univ_five (fun m ↦ (lcCoeff' i k m : ℝ)) x (frame5D j x)
  have h3 : cov (frame5D k) x (mlieBracket 𝓘(ℝ, E₅) (frame5D i) (frame5D j) x) =
      ∑ m : Fin 5, (brCoeff' i j m : ℝ) • cov (frame5D k) x (frame5D m x) := by
    rw [mlieBracket_frame5D_eq_sum i j x, map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ map_smul _ _ _
  rw [h1, h2, h3, inner_sub_left, inner_sub_left, sum_inner, sum_inner, sum_inner,
    inner_curvFrame5D]
  dsimp only [cov]
  simp only [real_inner_smul_left, inner_leviCivita_frame5D, ← Finset.sum_sub_distrib]
  have hdec : ∀ a b c q : Fin 5,
      (∑ m : Fin 5,
        (lcCoeff' b c m * lcCoeff' a m q - lcCoeff' a c m * lcCoeff' b m q -
          brCoeff' a b m * lcCoeff' m c q)) =
        curvCoeff a b c q := by
    decide
  have hreal := congrArg (Int.cast (R := ℝ)) (hdec i j k p)
  push_cast at hreal
  exact hreal

private theorem curvatureTensor_frame5D_ξ (x : M₅) (u v : TangentSpace 𝓘(ℝ, E₅) x) :
    (leviCivitaConnection 𝓘(ℝ, E₅) M₅).curvatureTensor x u v (frame5D 0 x) =
      (4 * (inner ℝ u (frame5D 0 x) * inner ℝ v (frame5D 1 x) -
          inner ℝ u (frame5D 1 x) * inner ℝ v (frame5D 0 x))) • frame5D 1 x +
        (4 * (inner ℝ u (frame5D 0 x) * inner ℝ v (frame5D 2 x) -
          inner ℝ u (frame5D 2 x) * inner ℝ v (frame5D 0 x))) • frame5D 2 x := by
  nth_rw 1 [eq_sum_inner_frame5D x u]
  nth_rw 1 [eq_sum_inner_frame5D x v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  simp only [Fin.sum_univ_five, curvatureTensor_frame5D, smul_zero, add_zero, zero_add]
  module

private theorem hPrimeOp_S₅_eq (x : M₅) (u : TangentSpace 𝓘(ℝ, E₅) x) :
    hPrimeOp S₅ x u =
      inner ℝ u (frame5D 1 x) • frame5D 1 x + inner ℝ u (frame5D 2 x) • frame5D 2 x -
        inner ℝ u (frame5D 3 x) • frame5D 3 x - inner ℝ u (frame5D 4 x) • frame5D 4 x := by
  conv_lhs => rw [eq_sum_inner_frame5D x u, map_sum]
  simp only [map_smul, Fin.sum_univ_five, hPrimeOp_frame5D, smul_zero, zero_add]
  module

/-- `(M₅, g₅, S₅)` is a `(-2, -2)'`-almost Kenmotsu manifold. -/
theorem isKappaMuPrimeAlmostKenmotsu_S₅ : IsKappaMuPrimeAlmostKenmotsu S₅ (-2) (-2) where
  isAlmostKenmotsu := isAlmostKenmotsu_S₅
  ξ_mem_nullity x := by
    rw [mem_kappaMuPrimeNullityDist_iff]
    intro u v
    rw [exampleStructure5D_ξ, curvatureTensor_frame5D_ξ]
    apply frame5D_ext
    intro k
    conv_rhs => rw [eq_sum_inner_frame5D x u, eq_sum_inner_frame5D x v, hPrimeOp_S₅_eq,
      hPrimeOp_S₅_eq]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, inner_frame5D,
      Fin.sum_univ_five]
    fin_cases k <;>
      simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero,
        zero_add, sub_zero] <;>
      ring

/-! ### 3. Ricci curvature and scalar curvature (`r = -24 ≠ -80`) -/

/-- Explicit Ricci tensor `Ric(frame5D i, frame5D j)` on `M₅`:
`Ric(ξ, ξ) = Ric(e₂, e₂) = Ric(e₃, e₃) = -8`, `Ric(e₄, e₄) = Ric(e₅, e₅) = 0`, and all
off-diagonal entries vanish. -/
theorem ricciTensor_frame5D (i j : Fin 5) (x : M₅) :
    (leviCivitaConnection 𝓘(ℝ, E₅) M₅).ricciTensor x (frame5D i x) (frame5D j x) =
      match i, j with
      | 0, 0 => -8
      | 1, 1 => -8
      | 2, 2 => -8
      | _, _ => 0 := by
  rw [CovariantDerivative.ricciTensor_eq_sum_inner _ x (frameBasis5D x)]
  simp only [frameBasis5D_apply, Fin.sum_univ_five, curvatureTensor_frame5D]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.reduceFinMk, inner_zero_right, real_inner_smul_right, inner_frame5D,
      Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] <;>
    norm_num

/-- The scalar curvature of `(M₅, g₅)` is identically `-24`. -/
@[simp]
theorem scalarCurvature_eq_neg_24 (x : M₅) :
    (leviCivitaConnection 𝓘(ℝ, E₅) M₅).scalarCurvature x = -24 := by
  rw [CovariantDerivative.scalarCurvature_eq_sum _ x (frameBasis5D x)]
  simp only [frameBasis5D_apply, Fin.sum_univ_five, ricciTensor_frame5D]
  norm_num

/-- Refutation of the printed value `r = -80` in Section 4 (`main.tex:282`): `r = -24 ≠ -80`. -/
theorem scalarCurvature_ne_neg_80 (x : M₅) :
    (leviCivitaConnection 𝓘(ℝ, E₅) M₅).scalarCurvature x ≠ -80 := by
  rw [scalarCurvature_eq_neg_24]
  norm_num

/-! ### 4. Metric Lie derivative along `ξ` and soliton refutations -/

/-- Metric Lie derivative `(𝓛_ξ g₅)(frame5D i, frame5D j)` on `M₅`:
`(𝓛_ξ g₅)(e₂, e₂) = (𝓛_ξ g₅)(e₃, e₃) = 4` and all other frame pairings vanish. -/
theorem lieDerivMetric_ξ_frame5D (i j : Fin 5) (x : M₅) :
    lieDerivMetric 𝓘(ℝ, E₅) S₅.ξ x (frame5D i x) (frame5D j x) =
      match i, j with
      | 1, 1 => 4
      | 2, 2 => 4
      | _, _ => 0 := by
  rw [lieDerivMetric_apply, show S₅.ξ = frame5D 0 from funext exampleStructure5D_ξ]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.reduceFinMk, leviCivitaConnection_frame5D, inner_zero_left, inner_zero_right,
      real_inner_smul_left, real_inner_smul_right, inner_frame5D, Fin.reduceEq, ↓reduceIte,
      mul_one, mul_zero, add_zero] <;>
    norm_num

/-- Refutation of the Section 4 quasi-Yamabe soliton claim (`main.tex:285`): no nonzero
constant multiple `V = b ξ` (`b ≠ 0`) can satisfy `IsQuasiYamabeSoliton` on `(M₅, g₅)` for any
constant `λ : ℝ` and weight `α : M₅ → ℝ`. -/
theorem not_isQuasiYamabeSoliton_const_smul_xi {b : ℝ} (hb : b ≠ 0) (lam : ℝ) (alpha : M₅ → ℝ) :
    ¬ IsQuasiYamabeSoliton 𝓘(ℝ, E₅) (fun x ↦ b • S₅.ξ x) lam alpha := by
  intro hsol
  let x₀ : M₅ := WithMetric.toWithMetric exampleMetric5D (0 : E₅)
  have hsmul (i : Fin 5) :
      lieDerivMetric 𝓘(ℝ, E₅) (fun x ↦ b • S₅.ξ x) x₀ (frame5D i x₀) (frame5D i x₀) =
        b * lieDerivMetric 𝓘(ℝ, E₅) S₅.ξ x₀ (frame5D i x₀) (frame5D i x₀) := by
    change lieDerivMetric 𝓘(ℝ, E₅) ((fun _ : M₅ ↦ b) • S₅.ξ) x₀ (frame5D i x₀) (frame5D i x₀) = _
    rw [lieDerivMetric_smul (fun _ : M₅ ↦ b) contMDiff_const S₅.ξ S₅.contMDiff_ξ x₀
      (frame5D i x₀) (frame5D i x₀), mvfderiv_const, zero_apply]
    simp
  have h1 := hsol.soliton_eq x₀ (frame5D 1 x₀) (frame5D 1 x₀)
  have h3 := hsol.soliton_eq x₀ (frame5D 3 x₀) (frame5D 3 x₀)
  rw [hsmul 1, lieDerivMetric_ξ_frame5D, scalarCurvature_eq_neg_24, inner_frame5D,
    exampleStructure5D_ξ, real_inner_smul_left, inner_frame5D] at h1
  rw [hsmul 3, lieDerivMetric_ξ_frame5D, scalarCurvature_eq_neg_24, inner_frame5D,
    exampleStructure5D_ξ, real_inner_smul_left, inner_frame5D] at h3
  simp only [Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero] at h1 h3
  apply hb
  linarith

/-- Refutation of the Section 4 soliton claim for `V = ξ` (`main.tex:285`): `(M₅, g₅, ξ, λ, α)` is
not a quasi-Yamabe soliton for any `λ : ℝ` and `α : M₅ → ℝ`. -/
theorem not_isQuasiYamabeSoliton_xi (lam : ℝ) (alpha : M₅ → ℝ) :
    ¬ IsQuasiYamabeSoliton 𝓘(ℝ, E₅) S₅.ξ lam alpha := by
  intro hsol
  have hcongr : S₅.ξ = fun x ↦ (1 : ℝ) • S₅.ξ x := by
    funext x
    rw [one_smul]
  rw [hcongr] at hsol
  exact not_isQuasiYamabeSoliton_const_smul_xi one_ne_zero lam alpha hsol

/-- Explicit refutation of the two printed Section 4 tuples `(g₅, ξ, -41, 121)` and
`(g₅, ξ, -49, 121)` (`main.tex:285`). -/
theorem not_isQuasiYamabeSoliton_xi_paper_constants :
    ¬ IsQuasiYamabeSoliton 𝓘(ℝ, E₅) S₅.ξ (-41) (fun _ ↦ 121) ∧
      ¬ IsQuasiYamabeSoliton 𝓘(ℝ, E₅) S₅.ξ (-49) (fun _ ↦ 121) :=
  ⟨not_isQuasiYamabeSoliton_xi (-41) (fun _ ↦ 121),
    not_isQuasiYamabeSoliton_xi (-49) (fun _ ↦ 121)⟩

/-! ### 5. True Section 4 identities and Theorem 3.2 non-vacuity witness -/

/-- `ξ` is a strict infinitesimal contact transformation on `(M₅, S₅)` (`(𝓛_ξ η) X = 0`,
`main.tex:286`). -/
theorem isStrictInfinitesimalContactTransformation_ξ :
    IsStrictInfinitesimalContactTransformation S₅ S₅.ξ := by
  rw [isStrictInfinitesimalContactTransformation_iff]
  refine ⟨S₅.contMDiff_ξ, fun X hX x ↦ ?_⟩
  have hL := lieDerivEta_eq_lieDerivEtaOp S₅ S₅.contMDiff_ξ hX x
  change lieDerivEta S₅ S₅.ξ X x = lieDerivEtaOp S₅ S₅.ξ x (X x) at hL
  rw [hL, lieDerivEtaOp_apply, mlieBracket_self, Pi.zero_apply, inner_zero_right, add_zero,
    lieDerivMetric_apply, isAlmostKenmotsu_S₅.leviCivitaConnection_ξ_ξ, inner_zero_right,
    add_zero]
  exact inner_leviCivitaConnection_self_eq_zero_of_inner_eq_one S₅.contMDiff_ξ
    (fun y ↦ by
      change inner ℝ (S₅.ξ y) (S₅.ξ y) = 1
      rw [exampleStructure5D_ξ, inner_frame5D]; simp)
    x (X x)

/-- Specialization of `(𝓛_ξ η) X = 0` to each orthonormal frame field (`main.tex:286`). -/
@[simp]
theorem lieDerivEta_ξ_frame5D (i : Fin 5) (x : M₅) :
    lieDerivEta S₅ S₅.ξ (frame5D i) x = 0 :=
  ((isStrictInfinitesimalContactTransformation_iff S₅ S₅.ξ).1
    isStrictInfinitesimalContactTransformation_ξ).2 (contMDiff_frame5D i) x

/-- Frame specialization `(𝓛_ξ h')(frame5D i) = 0` for all `i : Fin 5` (`main.tex:286`). -/
@[simp]
theorem lieDerivHPrime_ξ_frame5D (i : Fin 5) (x : M₅) :
    lieDerivHPrime S₅ S₅.ξ (frame5D i) x = 0 := by
  rw [lieDerivHPrime_def, show S₅.ξ = frame5D 0 from funext exampleStructure5D_ξ]
  fin_cases i <;> dsimp only <;> simp only [Fin.reduceFinMk]
  · rw [show (fun y ↦ hPrimeOp S₅ y (frame5D 0 y)) = 0 from funext fun y ↦ hPrimeOp_frame5D 0 y,
      mlieBracket_zero_right, mlieBracket_self, Pi.zero_apply, map_zero, sub_self]
  · rw [show (fun y ↦ hPrimeOp S₅ y (frame5D 1 y)) = frame5D 1 from
        funext fun y ↦ hPrimeOp_frame5D 1 y,
      mlieBracket_frame5D]
    simp only [map_smul, hPrimeOp_frame5D, sub_self]
  · rw [show (fun y ↦ hPrimeOp S₅ y (frame5D 2 y)) = frame5D 2 from
        funext fun y ↦ hPrimeOp_frame5D 2 y,
      mlieBracket_frame5D]
    simp only [map_smul, hPrimeOp_frame5D, sub_self]
  · rw [show (fun y ↦ hPrimeOp S₅ y (frame5D 3 y)) = -frame5D 3 from
        funext fun y ↦ hPrimeOp_frame5D 3 y,
      mlieBracket_neg_right, mlieBracket_frame5D]
    simp only [neg_zero, map_zero, sub_self]
  · rw [show (fun y ↦ hPrimeOp S₅ y (frame5D 4 y)) = -frame5D 4 from
        funext fun y ↦ hPrimeOp_frame5D 4 y,
      mlieBracket_neg_right, mlieBracket_frame5D]
    simp only [neg_zero, map_zero, sub_self]

/-- On `(M₅, S₅)`, `(𝓛_ξ h') X = 0` identically for every smooth vector field `X`. -/
theorem lieDerivHPrime_ξ_eq_zero {X : Π x : M₅, TangentSpace 𝓘(ℝ, E₅) x}
    (hX : ContMDiff 𝓘(ℝ, E₅) 𝓘(ℝ, E₅).tangent ∞ (T% X)) (x : M₅) :
    lieDerivHPrime S₅ S₅.ξ X x = 0 := by
  rw [lieDerivHPrime_eq_lieDerivHPrimeOp S₅ hX x]
  conv_lhs => rw [eq_sum_inner_frame5D x (X x), map_sum]
  simp only [map_smul, ← lieDerivHPrime_eq_lieDerivHPrimeOp S₅ (contMDiff_frame5D _) x,
    lieDerivHPrime_ξ_frame5D, smul_zero, Finset.sum_const_zero]

/-- **Non-vacuity witness for Theorem 3.2 (`\label{t3.2}`)**: `(M₅, g₅, S₅)` is a
`5`-dimensional (`n = 2`) `(-2, -2)'`-almost Kenmotsu manifold with `h' ≠ 0`, constant scalar
curvature `r = -24`, strict infinitesimal contact transformation `V = 0` (`b = 0`), `𝓛_ξ h' = 0`,
and shrinking quasi-Yamabe soliton `(g₅, 0, -24, α)` for any smooth weight `α : M₅ → ℝ`. -/
theorem isQuasiYamabeSoliton_zero_neg_24 (alpha : M₅ → ℝ)
    (ha : ContMDiff 𝓘(ℝ, E₅) 𝓘(ℝ) ∞ alpha) :
    IsQuasiYamabeSoliton 𝓘(ℝ, E₅) (0 : Π x : M₅, TangentSpace 𝓘(ℝ, E₅) x) (-24) alpha := by
  have hdim : 0 < Module.finrank ℝ E₅ := by
    change 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 5))
    simp
  rw [isQuasiYamabeSoliton_zero_iff hdim]
  exact ⟨ha, scalarCurvature_eq_neg_24⟩

end Papers.arxiv_2005_01552
