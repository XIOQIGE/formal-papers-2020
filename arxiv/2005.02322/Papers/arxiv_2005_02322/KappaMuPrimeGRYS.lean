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

public import Papers.arxiv_2005_02322.KappaMuPrimeRYS

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# `(k, μ)'`-Almost Kenmotsu Manifolds Admitting a Gradient Ricci–Yamabe Soliton (`arXiv:2005.02322`)

Formalizes Section 3.2 (`main.tex` lines 328–444) of Dibakar Dey, *"Almost Kenmotsu metric as
Ricci-Yamabe soliton"* (`arXiv:2005.02322`), under standard Lean axioms:

- Equations `(3.23)–(3.28)`: `∇_X (grad f) = (λ - (1/2) β r) X - α Q X`,
  `R(X, Y)(grad f) = α [(∇_Y Q) X - (∇_X Q) Y] = 2nα(k + 2)(η(X) h' Y - η(Y) h' X)`.
- Equations `(3.29)–(3.32)`: `⟪R(ξ, Y)(grad f), X⟫`, `k (grad f - (ξ f) ξ) - 2 h'(grad f) = 0`,
  and `(k + 2)^2 (grad f - (ξ f) ξ) = 0`.
- **Theorem 3.5** (`kappaMuPrime_grys_isLocallyIsometric_or_collinear`):
  on a `(2n + 1)`-dimensional `(k, μ)'`-almost Kenmotsu manifold with `h' ≠ 0`, any gradient
  Ricci–Yamabe soliton forces `M` to be locally isometric to `ℍ^{n+1}(-4) × ℝ^n` (`k = -2`) or
  `grad f` to be pointwise collinear with `ξ`.
- Equations `(3.33)–(3.37)` and **Corollary 3.7** (`corollary_3_7_of_kappaMuPrime_grys`):
  when `k ≠ -2`, `(1)` `grad f` is a constant multiple of `ξ`, `(2)` `grad f` is a strict
  infinitesimal contact transformation, and `(3)` `grad f` leaves `h'` invariant
  (`𝓛_{grad f} h' = 0`).

## Main declarations
- `Papers.«arxiv-2005.02322».covDeriv_mgradient_eq_kappaMuPrime_grys`: equation `(3.23)`.
- `Papers.«arxiv-2005.02322».curvatureTensor_mgradient_eq_covDerivEndo_ricciOperator`:
  equation `(3.27)`.
- `Papers.«arxiv-2005.02322».curvatureTensor_mgradient_eq_kappaMuPrime_grys`: equation `(3.28)`.
- `Papers.«arxiv-2005.02322».hPrime_mgradient_eq_and_sq_eq_zero`: equation `(3.32)`.
- `Papers.«arxiv-2005.02322».kappaMuPrime_grys_isLocallyIsometric_or_collinear`:
  Theorem 3.5 (`main.tex` lines 333–335).
- `Papers.«arxiv-2005.02322».corollary_3_7_of_kappaMuPrime_grys`: Corollary 3.7 (`(1)–(3)`).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Module TopologicalSpace VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

noncomputable section

namespace Papers.arxiv_2005_02322

section Section32GRYS

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] in
private lemma contMDiff_mgradient_inf {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    CMDiff ∞ (T% (mgradient I f)) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hf1 : ContMDiff I 𝓘(ℝ) (∞ + 1) f := by simpa using hf
  exact contMDiff_mgradient hf1

private lemma contMDiff_ricciOperator_apply
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun x ↦ ricciOperator I x (X x)) := by
  have hfun (x : M) : ricciOperator I x (X x) =
      ((fun _ : M ↦ -(2 * (n : ℝ))) • X +
        ((fun _ : M ↦ 2 * (n : ℝ) * (k + 1)) * fun y ↦ S.η y (X y)) • S.ξ -
        (fun _ : M ↦ 2 * (n : ℝ)) • fun y ↦ S.hPrime y (X y)) x := by
    rw [Pi.sub_apply, Pi.add_apply, ricciOperator_eq hKM hdim hne]
    change _ = -(2 * (n : ℝ)) • X x + (2 * (n : ℝ) * (k + 1) * S.η x (X x)) • S.ξ x -
      (2 * (n : ℝ)) • S.hPrime x (X x)
    rw [neg_smul, smul_smul]
  simp_rw [hfun]
  have h1 : CMDiff ∞ (T% ((fun _ : M ↦ -(2 * (n : ℝ))) • X)) :=
    contMDiff_const.smul_section hX
  have h2 :
      CMDiff ∞ (T% (((fun _ : M ↦ 2 * (n : ℝ) * (k + 1)) * fun x ↦ S.η x (X x)) • S.ξ)) :=
    (contMDiff_const.mul (S.contMDiff_η_apply hX)).smul_section
      (by simpa only [S.ξ_def] using S.contMDiff_ξ)
  have h3 : CMDiff ∞ (T% ((fun _ : M ↦ 2 * (n : ℝ)) • fun x ↦ S.hPrime x (X x))) :=
    contMDiff_const.smul_section (S.contMDiff_hPrime_apply hX)
  exact (h1.add_section h2).sub_section h3

private lemma inner_covDerivEndo_ricciOperator
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    (x : M) (v u w : TangentSpace I x) :
    inner ℝ (covDerivEndo (ricciOperator I) x v u) w =
      (leviCivitaConnection I M).derivRicciTensor x u w v := by
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, _, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hUd : MDiffAt (T% U) x := hU.contMDiffAt.mdifferentiableAt (by simp)
  have hWd : MDiffAt (T% W) x := hW.contMDiffAt.mdifferentiableAt (by simp)
  have hQUd : MDiffAt (T% fun y ↦ ricciOperator I y (U y)) x :=
    (contMDiff_ricciOperator_apply hKM hdim hne hU).contMDiffAt.mdifferentiableAt (by simp)
  have hfun : (fun y ↦ inner ℝ (ricciOperator I y (U y)) (W y)) =
      fun y ↦ cov.ricciTensor y (U y) (W y) :=
    funext fun y ↦ inner_ricciOperator I y (U y) (W y)
  have hm := hmc.mvfderiv_inner_eq V hQUd hWd
  rw [hfun] at hm
  rw [covDerivEndo_apply (fun ⦃Y⦄ hY ↦ contMDiff_ricciOperator_apply hKM hdim hne hY) hUd (V x),
    inner_sub_left, cov.derivRicciTensor_apply hUd hWd (V x), hm]
  dsimp only
  rw [inner_ricciOperator, inner_ricciOperator]
  ring

/-- **Equation (3.23)** (`main.tex` line 339): on a `(2n + 1)`-dimensional `(k, μ)'`-almost
Kenmotsu manifold with `h' ≠ 0` admitting a GRYS `(g, f, λ, α, β)`,
`∇_u (grad f) = (λ - (1/2) β r) u - α Q u` where `r = 2n(k - 2n)`. -/
theorem covDeriv_mgradient_eq_kappaMuPrime_grys
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {f : M → ℝ} (hsol : IsGradientRicciYamabeSoliton I f lam alpha beta)
    (x : M) (u : TangentSpace I x) :
    leviCivitaConnection I M (mgradient I f) x u =
      (lam - (1 / 2 : ℝ) * beta * (2 * (n : ℝ) * (k - 2 * (n : ℝ)))) • u -
        alpha • ricciOperator I x u := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [hsol.inner_leviCivitaConnection_mgradient x u v, scalarCurvature_eq hKM hdim hne x,
    inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_ricciOperator]

/-- **Equations (3.24)–(3.25)** (`main.tex` lines 343, 347): covariant derivative of `(3.23)` along
a smooth vector field `X`. -/
theorem covDeriv_covDeriv_mgradient_eq_kappaMuPrime_grys
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {f : M → ℝ} (hsol : IsGradientRicciYamabeSoliton I f lam alpha beta)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M)
    (u : TangentSpace I x) :
    leviCivitaConnection I M (fun y ↦ leviCivitaConnection I M (mgradient I f) y (X y)) x u =
      (lam - (1 / 2 : ℝ) * beta * (2 * (n : ℝ) * (k - 2 * (n : ℝ)))) •
          leviCivitaConnection I M X x u -
        alpha • leviCivitaConnection I M (fun y ↦ ricciOperator I y (X y)) x u := by
  let c : ℝ := lam - (1 / 2 : ℝ) * beta * (2 * (n : ℝ) * (k - 2 * (n : ℝ)))
  have hfun : (fun y ↦ leviCivitaConnection I M (mgradient I f) y (X y)) =
      (fun _ : M ↦ c) • X - (fun _ : M ↦ alpha) • fun y ↦ ricciOperator I y (X y) := by
    funext y
    exact covDeriv_mgradient_eq_kappaMuPrime_grys hKM hdim hne hsol y (X y)
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOnUniv
  have hXd : MDiffAt (T% X) x := hX.contMDiffAt.mdifferentiableAt (by simp)
  have hQXd : MDiffAt (T% fun y ↦ ricciOperator I y (X y)) x :=
    (contMDiff_ricciOperator_apply hKM hdim hne hX).contMDiffAt.mdifferentiableAt (by simp)
  have h1d : MDiffAt (T% ((fun _ : M ↦ c) • X)) x := mdifferentiableAt_const.smul_section hXd
  have h2d : MDiffAt (T% ((fun _ : M ↦ alpha) • fun y ↦ ricciOperator I y (X y))) x :=
    mdifferentiableAt_const.smul_section hQXd
  rw [hfun, hcov.sub h1d h2d (Set.mem_univ x), sub_apply,
    hcov.leibniz hXd mdifferentiableAt_const (Set.mem_univ x),
    hcov.leibniz hQXd mdifferentiableAt_const (Set.mem_univ x)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, mvfderiv_const,
    zero_apply, zero_smul, add_zero]
  rfl

/-- **Equation (3.26)** (`main.tex` line 351): `∇_{[X, Y]} (grad f)` expansion. -/
theorem covDeriv_mlieBracket_mgradient_eq_kappaMuPrime_grys
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {f : M → ℝ} (hsol : IsGradientRicciYamabeSoliton I f lam alpha beta)
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    leviCivitaConnection I M (mgradient I f) x (mlieBracket I X Y x) =
      (lam - (1 / 2 : ℝ) * beta * (2 * (n : ℝ) * (k - 2 * (n : ℝ)))) •
          (leviCivitaConnection I M Y x (X x) - leviCivitaConnection I M X x (Y x)) -
        alpha • ricciOperator I x
          (leviCivitaConnection I M Y x (X x) - leviCivitaConnection I M X x (Y x)) := by
  have hXd : MDiffAt (T% X) x := hX.contMDiffAt.mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) x := hY.contMDiffAt.mdifferentiableAt (by simp)
  have htf := ((leviCivitaConnection I M).torsion_eq_zero_iff.mp
    (torsion_leviCivitaConnection_eq_zero (M := M) I)) hXd hYd
  rw [covDeriv_mgradient_eq_kappaMuPrime_grys hKM hdim hne hsol x (mlieBracket I X Y x), htf]

/-- **Equation (3.27)** (`main.tex` line 359):
`R(u, v)(grad f) = α ((∇_v Q) u - (∇_u Q) v)`. -/
theorem curvatureTensor_mgradient_eq_covDerivEndo_ricciOperator
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {f : M → ℝ} (hsol : IsGradientRicciYamabeSoliton I f lam alpha beta)
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (mgradient I f x) =
      alpha • (covDerivEndo (ricciOperator I) x v u - covDerivEndo (ricciOperator I) x u v) := by
  have hscal : (leviCivitaConnection I M).scalarCurvature =
      fun _ : M ↦ 2 * (n : ℝ) * (k - 2 * (n : ℝ)) :=
    funext fun y ↦ scalarCurvature_eq hKM hdim hne y
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [hsol.inner_curvatureTensor_mgradient_of_const_scalarCurvature hscal x u v w,
    inner_smul_left, inner_sub_left,
    inner_covDerivEndo_ricciOperator hKM hdim hne x v u w,
    inner_covDerivEndo_ricciOperator hKM hdim hne x u v w]
  rfl

/-- **Equation (3.28)** (`main.tex` line 367):
`R(u, v)(grad f) = 2 n α (k + 2) (η(u) h' v - η(v) h' u)`. -/
theorem curvatureTensor_mgradient_eq_kappaMuPrime_grys
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {f : M → ℝ} (hsol : IsGradientRicciYamabeSoliton I f lam alpha beta)
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (mgradient I f x) =
      (2 * (n : ℝ) * alpha * (k + 2)) • (S.η x u • S.hPrime x v - S.η x v • S.hPrime x u) := by
  have hscal : (leviCivitaConnection I M).scalarCurvature =
      fun _ : M ↦ 2 * (n : ℝ) * (k - 2 * (n : ℝ)) :=
    funext fun y ↦ scalarCurvature_eq hKM hdim hne y
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [hsol.inner_curvatureTensor_mgradient_of_const_scalarCurvature hscal x u v w,
    derivRicciTensor_eq hKM hdim hne x u w v, derivRicciTensor_eq hKM hdim hne x v w u,
    hKM.isAlmostKenmotsu.inner_hPrime_left x v u, real_inner_comm (S.hPrime x u) v,
    real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  ring

/-- **Equation (3.29)** (`main.tex` line 371):
`⟪R(ξ, v)(grad f), w⟫ = 2 n α (k + 2) ⟪h' v, w⟫`. -/
theorem inner_curvatureTensor_ξ_mgradient_eq
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {f : M → ℝ} (hsol : IsGradientRicciYamabeSoliton I f lam alpha beta)
    (x : M) (v w : TangentSpace I x) :
    inner ℝ ((leviCivitaConnection I M).curvatureTensor x (S.ξ x) v (mgradient I f x)) w =
      2 * (n : ℝ) * alpha * (k + 2) * inner ℝ (S.hPrime x v) w := by
  rw [curvatureTensor_mgradient_eq_kappaMuPrime_grys hKM hdim hne hsol x (S.ξ x) v,
    S.η_ξ, one_smul, S.hPrime_ξ, smul_zero, sub_zero, real_inner_smul_left]

/-- **Equation (3.30)** (`main.tex` line 375):
`⟪R(ξ, v)(grad f), w⟫ = -k ⟪v, w⟫ (ξ f) + k η(w) (v f) + 2 ⟪h' w, v⟫ (ξ f) - 2 η(w) ((h' v) f)`. -/
theorem inner_curvatureTensor_ξ_mgradient_eq_nullity
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    (f : M → ℝ) (x : M) (v w : TangentSpace I x) :
    inner ℝ ((leviCivitaConnection I M).curvatureTensor x (S.ξ x) v (mgradient I f x)) w =
      -k * inner ℝ v w * mvfderiv I f x (S.ξ x) + k * S.η x w * mvfderiv I f x v +
        2 * inner ℝ (S.hPrime x w) v * mvfderiv I f x (S.ξ x) -
        2 * S.η x w * mvfderiv I f x (S.hPrime x v) := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  rw [hmc.inner_curvatureTensor_eq_neg, curvatureTensor_ξ_left_eq_neg_two hKM hne x v w]
  simp only [inner_mgradient (f := f), map_sub, map_smul, smul_eq_mul]
  rw [hKM.isAlmostKenmotsu.inner_hPrime_left x v w, real_inner_comm (S.hPrime x w) v]
  ring

/-- **Equation (3.31)** (`main.tex` line 387):
`k (grad f - (ξ f) ξ) - 2 h'(grad f) = 0`. -/
theorem kappa_smul_mgradient_sub_eq
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {f : M → ℝ} (hsol : IsGradientRicciYamabeSoliton I f lam alpha beta) (x : M) :
    k • (mgradient I f x - mvfderiv I f x (S.ξ x) • S.ξ x) -
        (2 : ℝ) • S.hPrime x (mgradient I f x) = 0 := by
  have hanti (v w : TangentSpace I x) :
      k * S.η x w * mvfderiv I f x v - k * S.η x v * mvfderiv I f x w -
        2 * S.η x w * mvfderiv I f x (S.hPrime x v) +
        2 * S.η x v * mvfderiv I f x (S.hPrime x w) = 0 := by
    have h1 := (inner_curvatureTensor_ξ_mgradient_eq hKM hdim hne hsol x v w).symm.trans
      (inner_curvatureTensor_ξ_mgradient_eq_nullity hKM hne f x v w)
    have h2 := (inner_curvatureTensor_ξ_mgradient_eq hKM hdim hne hsol x w v).symm.trans
      (inner_curvatureTensor_ξ_mgradient_eq_nullity hKM hne f x w v)
    rw [hKM.isAlmostKenmotsu.inner_hPrime_left x v w,
      real_inner_comm (S.hPrime x w) v] at h1 h2
    rw [real_inner_comm v w] at h2
    linarith
  refine ext_inner_right ℝ fun v ↦ ?_
  have hs := hanti v (S.ξ x)
  rw [S.η_ξ, S.hPrime_ξ, map_zero, mul_one, mul_zero, add_zero] at hs
  rw [inner_zero_left, inner_sub_left, real_inner_smul_left, inner_sub_left,
    real_inner_smul_left, S.inner_ξ_left, real_inner_smul_left,
    hKM.isAlmostKenmotsu.inner_hPrime_left, inner_mgradient (f := f) (x := x) v,
    inner_mgradient (f := f) (x := x) (S.hPrime x v)]
  linarith

/-- **Equation (3.32)** (`main.tex` lines 391, 395):
`h'(grad f) = -(2 (k + 1) / k) (grad f - (ξ f) ξ)` and `(k + 2)^2 (grad f - (ξ f) ξ) = 0`. -/
theorem hPrime_mgradient_eq_and_sq_eq_zero
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {f : M → ℝ} (hsol : IsGradientRicciYamabeSoliton I f lam alpha beta) (x : M) :
    S.hPrime x (mgradient I f x) =
        (-(2 * (k + 1) / k)) • (mgradient I f x - mvfderiv I f x (S.ξ x) • S.ξ x) ∧
      ((k + 2) ^ 2) • (mgradient I f x - mvfderiv I f x (S.ξ x) • S.ξ x) = 0 := by
  have hk_lt : k < -1 := kappa_lt_neg_one_of_hPrime_ne_zero hKM hne
  have hk_ne : k ≠ 0 := by linarith
  let w : TangentSpace I x := mgradient I f x - mvfderiv I f x (S.ξ x) • S.ξ x
  have h331 : k • w - (2 : ℝ) • S.hPrime x (mgradient I f x) = 0 :=
    kappa_smul_mgradient_sub_eq hKM hdim hne hsol x
  have h2h : (2 : ℝ) • S.hPrime x (mgradient I f x) = k • w :=
    (sub_eq_zero.mp h331).symm
  have hwη : S.η x w = 0 := by
    rw [map_sub, map_smul, S.η_ξ, smul_eq_mul, mul_one, ← S.inner_ξ_right,
      inner_mgradient (f := f) (x := x) (S.ξ x), sub_self]
  have hhw : S.hPrime x w = S.hPrime x (mgradient I f x) := by
    rw [map_sub, map_smul, S.hPrime_ξ, smul_zero, sub_zero]
  have hh2w : S.hPrime x (S.hPrime x w) = (-(k + 1)) • w := by
    rw [hKM.hPrime_sq_eq, S.φ_apply_φ, hwη, zero_smul, add_zero, smul_neg, neg_smul]
  have happ := congrArg (S.hPrime x) h2h
  rw [map_smul, ← hhw, hh2w, map_smul, hhw] at happ
  have h332 : S.hPrime x (mgradient I f x) = (-(2 * (k + 1) / k)) • w := by
    have hs := congrArg (k⁻¹ • ·) happ
    simp only [smul_smul] at hs
    rw [inv_mul_cancel₀ hk_ne, one_smul] at hs
    rw [← hs]
    congr 1
    field_simp [hk_ne]
  refine ⟨h332, ?_⟩
  rw [h332, smul_smul, ← sub_smul] at h331
  have hc : k - 2 * -(2 * (k + 1) / k) = (k + 2) ^ 2 / k := by
    field_simp [hk_ne]
    ring
  rw [hc] at h331
  have hs2 := congrArg (k • ·) h331
  rw [smul_smul, mul_div_cancel₀ _ hk_ne, smul_zero] at hs2
  exact hs2

/-- **Theorem 3.5** (`main.tex` lines 333–335): if `(g, f, λ, α, β)` is a gradient Ricci–Yamabe
soliton on a `(2n + 1)`-dimensional `(k, μ)'`-almost Kenmotsu manifold with `h' ≠ 0`, then either
`M` is locally isometric to `ℍ^{n+1}(-4) × ℝ^n` or `grad f` is pointwise collinear with `ξ`. -/
theorem kappaMuPrime_grys_isLocallyIsometric_or_collinear
    [I.Boundaryless] {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {f : M → ℝ} (hsol : IsGradientRicciYamabeSoliton I f lam alpha beta) :
    IsLocallyIsometricToHypNegFourProdEuclidean n I M ∨
      IsPointwiseCollinear (mgradient I f) S.ξ := by
  by_cases hk : k = -2
  · exact Or.inl (isLocallyIsometricToHypNegFourProdEuclidean_of_kappa_eq_neg_two hKM hk hdim hne)
  · refine Or.inr ((isPointwiseCollinear_iff (mgradient I f) S.ξ).mpr fun x ↦
      ⟨mvfderiv I f x (S.ξ x), ?_⟩)
    have hsq := (hPrime_mgradient_eq_and_sq_eq_zero hKM hdim hne hsol x).2
    have hk2 : (k + 2) ^ 2 ≠ 0 := pow_ne_zero 2 fun h0 ↦ hk (by linarith)
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsq).resolve_left hk2)

/-- **Equation (3.33)** (`main.tex` line 419): for any smooth function `b : M → ℝ` on an almost
Kenmotsu manifold,
`(𝓛_{b ξ} g)(u, v) = (u b) η(v) + (v b) η(u) + 2 b (⟪u, v⟫ - η(u) η(v) - ⟪φ h u, v⟫)`. -/
theorem lieDerivMetric_smul_ξ_eq
    {S : AlmostContactMetricStructure I M} (hAK : S.IsAlmostKenmotsu)
    {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ) ∞ b) (x : M) (u v : TangentSpace I x) :
    lieDerivMetric I (b • S.ξ) x u v =
      mvfderiv I b x u * S.η x v + mvfderiv I b x v * S.η x u +
        2 * b x * (inner ℝ u v - S.η x u * S.η x v - inner ℝ (S.φ x (S.hOp x u)) v) := by
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOnUniv
  have hbd : MDiffAt b x := hb.contMDiffAt.mdifferentiableAt (by simp)
  have hleib : ∀ w : TangentSpace I x,
      leviCivitaConnection I M (b • S.ξ) x w =
        b x • leviCivitaConnection I M S.ξ x w + mvfderiv I b x w • S.ξ x := fun w ↦ by
    have h := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L w)
      (hcov.leibniz (S.mdifferentiableAt_ξ x) hbd (Set.mem_univ x))
    simpa only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] using h
  rw [lieDerivMetric_apply, hleib u, hleib v, hAK.covDeriv_ξ_eq_hPrime,
    hAK.covDeriv_ξ_eq_hPrime]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_sub_right, S.inner_ξ_left, S.inner_ξ_right]
  rw [hAK.inner_hPrime_right x u v, hAK.hPrime_eq_neg_φ_hOp x u, inner_neg_left]
  ring

/-- **Equations (3.34)–(3.37) and Corollary 3.7 (part 1)** (`main.tex` lines 411, 423–436):
for a GRYS `(g, f, λ, α, β)` on a `(2n + 1)`-dimensional `(k, μ)'`-almost Kenmotsu manifold with
`h' ≠ 0` and `k ≠ -2`, `grad f` is a constant multiple of `ξ` and `2λ - β r = 4nkα`. -/
theorem mgradient_eq_const_smul_ξ_of_kappaMuPrime_grys
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    (hk : k ≠ -2) {f : M → ℝ} (hsol : IsGradientRicciYamabeSoliton I f lam alpha beta) :
    ∃ c : ℝ, (∀ x : M, mgradient I f x = c • S.ξ x) ∧
      2 * lam - beta * (2 * (n : ℝ) * (k - 2 * (n : ℝ))) = 4 * (n : ℝ) * k * alpha := by
  let b : M → ℝ := fun x ↦ mvfderiv I f x (S.ξ x)
  have hgrad_b : ∀ x : M, mgradient I f x = b x • S.ξ x := fun x ↦ by
    have hsq := (hPrime_mgradient_eq_and_sq_eq_zero hKM hdim hne hsol x).2
    have hk2 : (k + 2) ^ 2 ≠ 0 := pow_ne_zero 2 fun h0 ↦ hk (by linarith)
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsq).resolve_left hk2)
  have hgrad_sm : CMDiff ∞ (T% (mgradient I f)) := contMDiff_mgradient_inf hsol.contMDiff
  have hb_eq_η : b = fun x ↦ S.η x (mgradient I f x) := funext fun x ↦ by
    rw [hgrad_b x, map_smul, S.η_ξ, smul_eq_mul, mul_one]
  have hb_sm : ContMDiff I 𝓘(ℝ) ∞ b := by
    rw [hb_eq_η]
    exact S.contMDiff_η_apply hgrad_sm
  have hrys : IsRicciYamabeSoliton I (b • S.ξ) lam alpha beta := by
    have hr := (grys_iff_rys_mgradient hsol.contMDiff).mp hsol
    have hfun : mgradient I f = b • S.ξ := funext hgrad_b
    rwa [hfun] at hr
  let r : ℝ := 2 * (n : ℝ) * (k - 2 * (n : ℝ))
  have h334 (x : M) (u v : TangentSpace I x) :
      mvfderiv I b x u * S.η x v + mvfderiv I b x v * S.η x u +
          2 * b x * (inner ℝ u v - S.η x u * S.η x v - inner ℝ (S.φ x (S.hOp x u)) v) =
        (2 * lam - beta * r) * inner ℝ u v -
          2 * alpha * (leviCivitaConnection I M).ricciTensor x u v := by
    have h := (isRicciYamabeSoliton_iff.mp hrys).2 x u v
    rw [lieDerivMetric_smul_ξ_eq hKM.isAlmostKenmotsu hb_sm,
      scalarCurvature_eq hKM hdim hne x] at h
    linarith
  have h335 (x : M) :
      2 * mvfderiv I b x (S.ξ x) = 2 * lam - beta * r - 4 * (n : ℝ) * k * alpha := by
    have h := h334 x (S.ξ x) (S.ξ x)
    rw [S.η_ξ, S.inner_ξ_ξ, hKM.isAlmostKenmotsu.hOp_ξ, map_zero, inner_zero_left,
      ricciTensor_ξ_right hKM hdim hne, S.η_ξ] at h
    linarith
  have h336 (x : M) :
      2 * mvfderiv I b x (S.ξ x) =
        (2 * lam - beta * r) * (2 * (n : ℝ) + 1) - 2 * alpha * r - 4 * (n : ℝ) * b x := by
    let e := stdOrthonormalBasis ℝ (TangentSpace I x)
    have hsum : ∑ i, (mvfderiv I b x (e i) * S.η x (e i) +
          mvfderiv I b x (e i) * S.η x (e i) +
          2 * b x * (inner ℝ (e i) (e i) - S.η x (e i) * S.η x (e i) -
            inner ℝ (S.φ x (S.hOp x (e i))) (e i))) =
        ∑ i, ((2 * lam - beta * r) * inner ℝ (e i) (e i) -
          2 * alpha * (leviCivitaConnection I M).ricciTensor x (e i) (e i)) :=
      Finset.sum_congr rfl fun i _ ↦ h334 x (e i) (e i)
    have hp_b : ∑ i, mvfderiv I b x (e i) * S.η x (e i) = mvfderiv I b x (S.ξ x) := by
      have hp := e.sum_inner_mul_inner (mgradient I b x) (S.ξ x)
      simp_rw [inner_mgradient (f := b), S.inner_ξ_right] at hp
      exact hp
    have hp_η : ∑ i, S.η x (e i) * S.η x (e i) = 1 := by
      have hp := e.sum_inner_mul_inner (S.ξ x) (S.ξ x)
      simp only [S.inner_ξ_left, S.inner_ξ_right, S.η_ξ] at hp
      exact hp
    have hdim_t : Module.finrank ℝ (TangentSpace I x) = 2 * n + 1 := by
      rw [TauCeti.finrank_tangentSpace, hdim]
    have hp_one : ∑ i, inner ℝ (e i) (e i) = 2 * (n : ℝ) + 1 := by
      simp only [e.inner_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hdim_t]
      push_cast; ring
    have hp_φh : ∑ i, inner ℝ (S.φ x (S.hOp x (e i))) (e i) = 0 := by
      have htr := hKM.isAlmostKenmotsu.trace_hPrime x
      have htr_eq : LinearMap.trace ℝ (TangentSpace I x) (S.hPrime x) =
          ∑ i, inner ℝ (e i) (S.hPrime x (e i)) := by
        rw [LinearMap.trace_eq_matrix_trace (b := e.toBasis), Matrix.trace]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, e.coe_toBasis,
          e.coe_toBasis_repr_apply]
        change (e.repr (S.hPrime x (e i))) i = _
        rw [e.repr_apply_apply]
      rw [htr_eq] at htr
      calc ∑ i, inner ℝ (S.φ x (S.hOp x (e i))) (e i)
          = -(∑ i, inner ℝ (e i) (S.hPrime x (e i))) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hKM.isAlmostKenmotsu.hPrime_eq_neg_φ_hOp, inner_neg_right, neg_neg,
              real_inner_comm]
        _ = 0 := by rw [htr, neg_zero]
    have hp_ric : ∑ i, (leviCivitaConnection I M).ricciTensor x (e i) (e i) = r := by
      rw [← (leviCivitaConnection I M).scalarCurvature_eq_sum x e, scalarCurvature_eq hKM hdim hne]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hp_b, hp_one, hp_η, hp_φh, hp_ric] at hsum
    linarith
  have hn_pos : 0 < n := finrank_pos_of_hPrime_ne_zero hKM hdim hne
  have hn_ne : (4 * (n : ℝ)) ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hn_pos.ne')
  let c₀ : ℝ :=
    ((2 * lam - beta * r) * (2 * (n : ℝ)) - 2 * alpha * r + 4 * (n : ℝ) * k * alpha) /
      (4 * (n : ℝ))
  have hb_const : ∀ x : M, b x = c₀ := fun x ↦ by
    have h4nb : 4 * (n : ℝ) * b x =
        (2 * lam - beta * r) * (2 * (n : ℝ)) - 2 * alpha * r + 4 * (n : ℝ) * k * alpha := by
      linarith [h335 x, h336 x]
    dsimp only [c₀]
    rw [eq_div_iff hn_ne]
    linarith
  have hc_rel : 2 * lam - beta * r = 4 * (n : ℝ) * k * alpha := by
    by_cases hM : Nonempty M
    · obtain ⟨x⟩ := hM
      have hbf : b = fun _ : M ↦ c₀ := funext hb_const
      have h35 := h335 x
      rw [hbf, mvfderiv_const, zero_apply, mul_zero] at h35
      linarith
    · rw [not_nonempty_iff] at hM
      obtain ⟨x₀, _⟩ := hne
      exact False.elim (hM.false x₀)
  exact ⟨c₀, fun x ↦ by rw [hgrad_b x, hb_const x], hc_rel⟩

/-- **Corollary 3.7** (`main.tex` lines 408–440): if `(g, f, λ, α, β)` is a GRYS on a
`(2n + 1)`-dimensional `(k, μ)'`-almost Kenmotsu manifold with `h' ≠ 0` and `k ≠ -2`, then:
1. `grad f` is a constant multiple of `ξ`;
2. `grad f` is a strict infinitesimal contact transformation (`𝓛_{grad f} η = 0`);
3. `grad f` leaves `h'` invariant (`𝓛_{grad f} h' = 0`). -/
theorem corollary_3_7_of_kappaMuPrime_grys
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    (hk : k ≠ -2) {f : M → ℝ} (hsol : IsGradientRicciYamabeSoliton I f lam alpha beta) :
    (∃ c : ℝ, ∀ x : M, mgradient I f x = c • S.ξ x) ∧
      IsStrictInfinitesimalContactTransformation S (mgradient I f) ∧
      ∀ (x : M) (u : TangentSpace I x), lieDerivEndo (mgradient I f) S.hPrime x u = 0 := by
  obtain ⟨c, hc_grad, hc_rel⟩ :=
    mgradient_eq_const_smul_ξ_of_kappaMuPrime_grys hKM hdim hne hk hsol
  have hgrad_sm : CMDiff ∞ (T% (mgradient I f)) := contMDiff_mgradient_inf hsol.contMDiff
  have hsol_rys : IsRicciYamabeSoliton I (mgradient I f) lam alpha beta :=
    (grys_iff_rys_mgradient hsol.contMDiff).mp hsol
  have hbr_ξ : ∀ x : M, mlieBracket I (mgradient I f) S.ξ x = 0 := fun x ↦ by
    have hfun : mgradient I f = c • S.ξ := funext hc_grad
    rw [hfun, mlieBracket_const_smul_left (S.mdifferentiableAt_ξ x), mlieBracket_self,
      Pi.zero_apply, smul_zero]
  refine ⟨⟨c, hc_grad⟩, ?_, ?_⟩
  · rw [isStrictInfinitesimalContactTransformation_iff]
    refine ⟨hgrad_sm, fun X hX x ↦ ?_⟩
    have h := lieDerivOneForm_η_sub_inner_mlieBracket_ξ_eq_kappaMuPrime_rys
      hKM hdim hne hsol_rys hX x
    rw [hbr_ξ x, inner_zero_right, sub_zero, hc_rel, sub_self, zero_mul] at h
    exact h
  · intro x u
    refine ext_inner_right ℝ fun v ↦ ?_
    have h := kappaMuPrime_rys_curvature_eq hKM hdim hne hsol_rys x u v
    dsimp only at h
    simp only [hc_rel, sub_self, hbr_ξ x, map_zero, inner_zero_left, inner_zero_right, mul_zero,
      zero_mul, sub_zero, zero_sub] at h
    rw [inner_zero_left]
    linarith

end Section32GRYS

end Papers.arxiv_2005_02322

end
