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

public import Papers.arxiv_2005_02322.KappaMuPrimeProduct

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# `(k, μ)'`-Almost Kenmotsu Manifolds Admitting a Ricci–Yamabe Soliton (`arXiv:2005.02322`)

Formalizes Section 3.1 (`main.tex` lines 226–323) of Dibakar Dey, *"Almost Kenmotsu metric as
Ricci-Yamabe soliton"* (`arXiv:2005.02322`), under standard Lean axioms:

- Equations `(3.7)`, `(3.10)`, and `(3.11)–(3.14)`: Yano's connection Lie-derivative tensor
  `(𝓛_V ∇)(u, v) = -4nα(k + 2) ⟪h' u, v⟫ ξ`, its covariant derivative `(∇_v 𝓛_V ∇)(u, ξ)`,
  and the curvature Lie derivative `(𝓛_V R)(X, ξ) ξ = 0`.
- Equations `(3.15)–(3.20)`: `(𝓛_V g)(u, ξ)`, `(𝓛_V η)(X) - ⟪X, [V, ξ]⟫`,
  `η([V, ξ]) = -(1/2)(2λ - βr - 4nkα)`, and the full soliton identity `(3.20)` plus `(3.21)`.
- **Trace obstruction (`two_mul_lam_sub_beta_scalarCurvature_eq_of_kappaMuPrime_rys`)**:
  tracing `(3.20)` using `tr(𝓛_V h') = 0` forces `2λ - βr = 4nkα` whenever `h' ≠ 0` and `n ≥ 1`,
  demonstrating that the hypothesis `2λ - βr ≠ 4nkα` in Theorem 3.3 is vacuous when `h' ≠ 0`
  (while without `h' ≠ 0` it is refuted by `WarpedSphereCounterexample`, and on `2λ - βr = 4nkα`
  even with `h' ≠ 0` it is refuted by `DileoPastoreCounterexample`).
- **Remark 3.4**: explicit `λ = nβ(k - 2n) + 2nkα` sign classification (`expanding` when `α, β > 0`,
  `shrinking` when `α, β < 0`, and `steady` iff `nβ(k - 2n) + 2nkα = 0`, noting the algebraic typo
  in `main.tex` line 322).

## Main declarations
- `Papers.«arxiv-2005.02322».lieDerivConnTensor_eq_kappaMuPrime_rys`: equation `(3.11)`.
- `Papers.«arxiv-2005.02322».covDerivLieDerivConn_ξ_eq_kappaMuPrime_rys`,
  `lieDerivCurvature_ξ_ξ_eq_zero_of_kappaMuPrime_rys`: equations `(3.13)` and `(3.14)`.
- `Papers.«arxiv-2005.02322».lieDerivMetric_ξ_eq_kappaMuPrime_rys`,
  `lieDerivOneForm_η_sub_inner_mlieBracket_ξ_eq_kappaMuPrime_rys`,
  `eta_mlieBracket_ξ_eq_kappaMuPrime_rys`: equations `(3.15)–(3.17)`.
- `Papers.«arxiv-2005.02322».kappaMuPrime_rys_curvature_eq`: equation `(3.20)`.
- `Papers.«arxiv-2005.02322».two_mul_lam_sub_beta_scalarCurvature_eq_of_kappaMuPrime_rys`:
  forced identity `2λ - βr = 4nkα` when `h' ≠ 0`.
- `Papers.«arxiv-2005.02322».isLocallyIsometricToHypNegFourProdEuclidean_of_kappaMuPrime_rys`:
  Theorem 3.3 under `h' ≠ 0` and `2λ - βr ≠ 4nkα`.
- `Papers.«arxiv-2005.02322».isExpandingRYS_of_kappaMuPrime_rys`,
  `isShrinkingRYS_of_kappaMuPrime_rys`, `isSteadyRYS_iff_of_kappaMuPrime_rys`:
  Remark 3.4 soliton-regime classification.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Module TopologicalSpace VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

noncomputable section

namespace Papers.arxiv_2005_02322

section Section31RYS

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma mvfderiv_scalarCurvature_eq_zero_of_kappaMuPrime
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0) (x : M) :
    mvfderiv I (leviCivitaConnection I M).scalarCurvature x = 0 := by
  have hscal : (leviCivitaConnection I M).scalarCurvature =
      fun _ : M ↦ 2 * (n : ℝ) * (k - 2 * (n : ℝ)) :=
    funext fun y ↦ scalarCurvature_eq hKM hdim hne y
  rw [hscal]
  ext v
  simp [mvfderiv_const]

/-- **Equation (3.7)** (`main.tex` line 235): on a `(2n + 1)`-dimensional `(k, μ)'`-almost
Kenmotsu manifold with `h' ≠ 0` admitting an RYS `(g, V, λ, α, β)`,
`(∇_w (𝓛_V g))(u, v) = -2α (∇_w S)(u, v)`. -/
theorem derivBilinearTensor_lieDerivMetric_eq_kappaMuPrime_rys
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {V : Π x : M, TangentSpace I x} (hsol : IsRicciYamabeSoliton I V lam alpha beta)
    (x : M) (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).derivBilinearTensor (lieDerivMetric I V) x u v w =
      -2 * alpha * (leviCivitaConnection I M).derivRicciTensor x u v w :=
  hsol.derivBilinearTensor_lieDerivMetric_of_mvfderiv_scalarCurvature_eq_zero
    (mvfderiv_scalarCurvature_eq_zero_of_kappaMuPrime hKM hdim hne x) u v w

/-- **Equation (3.10)** (`main.tex` line 251):
`⟪(𝓛_V ∇)(u, v), w⟫ = α ((∇_w S)(u, v) - (∇_u S)(v, w) - (∇_v S)(u, w))`. -/
theorem inner_lieDerivConnTensor_eq_kappaMuPrime_rys
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {V : Π x : M, TangentSpace I x} (hsol : IsRicciYamabeSoliton I V lam alpha beta)
    (x : M) (u v w : TangentSpace I x) :
    inner ℝ (lieDerivConnTensor I V x u v) w =
      alpha * ((leviCivitaConnection I M).derivRicciTensor x u v w -
        (leviCivitaConnection I M).derivRicciTensor x v w u -
        (leviCivitaConnection I M).derivRicciTensor x u w v) := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero (M := M) I
  have hcomm : (leviCivitaConnection I M).derivRicciTensor x w u v =
      (leviCivitaConnection I M).derivRicciTensor x u w v :=
    congrArg (· v) (hmc.derivRicciTensor_comm ht x w u)
  rw [hsol.inner_lieDerivConnTensor_of_mvfderiv_scalarCurvature_eq_zero
      (mvfderiv_scalarCurvature_eq_zero_of_kappaMuPrime hKM hdim hne x) u v w, hcomm]

/-- **Equation (3.11)** (`main.tex` line 259): on a `(2n + 1)`-dimensional `(k, μ)'`-almost
Kenmotsu manifold with `h' ≠ 0` admitting an RYS `(g, V, λ, α, β)`,
`(𝓛_V ∇)(u, v) = -4nα(k + 2) ⟪h' u, v⟫ ξ`. -/
theorem lieDerivConnTensor_eq_kappaMuPrime_rys
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {V : Π x : M, TangentSpace I x} (hsol : IsRicciYamabeSoliton I V lam alpha beta)
    (x : M) (u v : TangentSpace I x) :
    lieDerivConnTensor I V x u v =
      (-4 * (n : ℝ) * alpha * (k + 2) * inner ℝ (S.hPrime x u) v) • S.ξ x := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_lieDerivConnTensor_eq_kappaMuPrime_rys hKM hdim hne hsol x u v w,
    derivRicciTensor_alternating_eq hKM hdim hne x u v w, real_inner_smul_left,
    S.inner_ξ_left]
  ring

/-- Consequence of `(3.11)`: `(𝓛_V ∇)(u, ξ) = 0` (`main.tex` line 261). -/
theorem lieDerivConnTensor_ξ_right_eq_zero_of_kappaMuPrime_rys
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {V : Π x : M, TangentSpace I x} (hsol : IsRicciYamabeSoliton I V lam alpha beta)
    (x : M) (u : TangentSpace I x) :
    lieDerivConnTensor I V x u (S.ξ x) = 0 := by
  rw [lieDerivConnTensor_eq_kappaMuPrime_rys hKM hdim hne hsol,
    hKM.isAlmostKenmotsu.inner_hPrime_left, S.hPrime_ξ, inner_zero_right, mul_zero, zero_smul]

/-- **Equation (3.13)** (`main.tex` line 267): for smooth vector fields `X, Y`,
`(∇_Y (𝓛_V ∇))(X, ξ) = 4nα(k + 2)(⟪h' X, Y⟫ + ⟪(h')² X, Y⟫) ξ`. -/
theorem covDerivLieDerivConn_ξ_eq_kappaMuPrime_rys
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {V : Π x : M, TangentSpace I x} (hsol : IsRicciYamabeSoliton I V lam alpha beta)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    covDerivLieDerivConn I V Y X S.ξ x =
      (4 * (n : ℝ) * alpha * (k + 2) *
          (inner ℝ (S.hPrime x (X x)) (Y x) + inner ℝ (S.hPrime x (S.hPrime x (X x))) (Y x))) •
        S.ξ x := by
  have hzero : (fun y ↦ lieDerivConnTensor I V y (X y) (S.ξ y)) = 0 := funext fun y ↦
    lieDerivConnTensor_ξ_right_eq_zero_of_kappaMuPrime_rys hKM hdim hne hsol y (X y)
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOnUniv
  rw [covDerivLieDerivConn_def, hzero, hcov.zero (Set.mem_univ x), zero_apply,
    lieDerivConnTensor_ξ_right_eq_zero_of_kappaMuPrime_rys hKM hdim hne hsol,
    sub_zero, zero_sub, hKM.isAlmostKenmotsu.covDeriv_ξ_eq_hPrime,
    lieDerivConnTensor_eq_kappaMuPrime_rys hKM hdim hne hsol,
    inner_add_right, inner_sub_right, real_inner_smul_right,
    S.inner_ξ_right x (S.hPrime x (X x)), hKM.isAlmostKenmotsu.η_hPrime,
    mul_zero, sub_zero, hKM.isAlmostKenmotsu.inner_hPrime_right x (S.hPrime x (X x)) (Y x),
    ← neg_smul]
  congr 1
  ring

/-- **Equation (3.14)** (`main.tex` line 275): `(𝓛_V R)(X, ξ) ξ = 0` for any smooth vector field
`X`. -/
theorem lieDerivCurvature_ξ_ξ_eq_zero_of_kappaMuPrime_rys
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {V X : Π x : M, TangentSpace I x} (hsol : IsRicciYamabeSoliton I V lam alpha beta)
    (hX : CMDiff ∞ (T% X)) (x : M) :
    lieDerivCurvature I V X S.ξ S.ξ x = 0 := by
  have hξ_cmd : CMDiff ∞ (T% S.ξ) := by simpa only [S.ξ_def] using S.contMDiff_ξ
  rw [lieDerivCurvature_eq_sub_covDerivLieDerivConn hsol.contMDiff hX hξ_cmd hξ_cmd x,
    covDerivLieDerivConn_ξ_eq_kappaMuPrime_rys hKM hdim hne hsol S.ξ X x,
    covDerivLieDerivConn_ξ_eq_kappaMuPrime_rys hKM hdim hne hsol X S.ξ x]
  simp only [S.hPrime_ξ, map_zero, inner_zero_left, hKM.isAlmostKenmotsu.inner_hPrime_left,
    inner_zero_right, add_zero, mul_zero, zero_smul, sub_self]

/-- **Equation (3.15)** (`main.tex` line 279):
`(𝓛_V g)(u, ξ) = (2λ - β r - 4nkα) η(u)` where `r = 2n(k - 2n)`. -/
theorem lieDerivMetric_ξ_eq_kappaMuPrime_rys
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {V : Π x : M, TangentSpace I x} (hsol : IsRicciYamabeSoliton I V lam alpha beta)
    (x : M) (u : TangentSpace I x) :
    lieDerivMetric I V x u (S.ξ x) =
      (2 * lam - beta * (2 * (n : ℝ) * (k - 2 * (n : ℝ))) - 4 * (n : ℝ) * k * alpha) *
        S.η x u := by
  have h := (isRicciYamabeSoliton_iff.mp hsol).2 x u (S.ξ x)
  rw [ricciTensor_ξ_right hKM hdim hne, scalarCurvature_eq hKM hdim hne, S.inner_ξ_right] at h
  linarith

/-- **Equation (3.16)** (`main.tex` line 283):
`(𝓛_V η)(X) - ⟪X, [V, ξ]⟫ = (2λ - β r - 4nkα) η(X)`. -/
theorem lieDerivOneForm_η_sub_inner_mlieBracket_ξ_eq_kappaMuPrime_rys
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {V X : Π x : M, TangentSpace I x} (hsol : IsRicciYamabeSoliton I V lam alpha beta)
    (hX : CMDiff ∞ (T% X)) (x : M) :
    lieDerivOneForm V S.η X x - inner ℝ (X x) (mlieBracket I V S.ξ x) =
      (2 * lam - beta * (2 * (n : ℝ) * (k - 2 * (n : ℝ))) - 4 * (n : ℝ) * k * alpha) *
        S.η x (X x) := by
  rw [lieDerivOneForm_η_sub_inner_mlieBracket_ξ S hsol.contMDiff hX x,
    lieDerivMetric_ξ_eq_kappaMuPrime_rys hKM hdim hne hsol]

/-- **Equation (3.17)** (`main.tex` line 286):
`η([V, ξ]) = -(1/2) (2λ - β r - 4nkα)`. -/
theorem eta_mlieBracket_ξ_eq_kappaMuPrime_rys
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {V : Π x : M, TangentSpace I x} (hsol : IsRicciYamabeSoliton I V lam alpha beta)
    (x : M) :
    S.η x (mlieBracket I V S.ξ x) =
      -(1 / 2 : ℝ) *
        (2 * lam - beta * (2 * (n : ℝ) * (k - 2 * (n : ℝ))) - 4 * (n : ℝ) * k * alpha) := by
  have h316 := lieDerivOneForm_η_sub_inner_mlieBracket_ξ_eq_kappaMuPrime_rys
    hKM hdim hne hsol S.contMDiff_ξ x
  have hηξ : (fun y : M ↦ S.η y (S.ξ y)) = fun _ ↦ (1 : ℝ) := funext fun y ↦ S.η_ξ y
  change mvfderiv I (fun y ↦ S.η y (S.ξ y)) x (V x) - S.η x (mlieBracket I V S.ξ x) -
      inner ℝ (S.ξ x) (mlieBracket I V S.ξ x) =
    (2 * lam - beta * (2 * (n : ℝ) * (k - 2 * (n : ℝ))) - 4 * (n : ℝ) * k * alpha) *
      S.η x (S.ξ x) at h316
  rw [hηξ, mvfderiv_const, zero_apply, zero_sub, S.inner_ξ_left, S.η_ξ, mul_one] at h316
  linarith

/-- **Equation (3.18)** (`main.tex` line 290):
`R(u, ξ) ξ = k (u - η(u) ξ) - 2 h' u`. -/
theorem curvatureTensor_ξ_ξ_eq_kappaMuPrime
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u (S.ξ x) (S.ξ x) =
      k • (u - S.η x u • S.ξ x) - (2 : ℝ) • S.hPrime x u := by
  rw [curvatureTensor_ξ_eq_neg_two hKM hne, S.η_ξ, one_smul, one_smul, S.hPrime_ξ, smul_zero,
    sub_zero]

/-- **Equation (3.19)** (`main.tex` line 294):
direct expansion of `(𝓛_V R)(X, ξ) ξ` from the curvature and soliton identities. -/
theorem lieDerivCurvature_ξ_ξ_expansion_eq
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {V X : Π x : M, TangentSpace I x} (hsol : IsRicciYamabeSoliton I V lam alpha beta)
    (hX : CMDiff ∞ (T% X)) (x : M) :
    let c := 2 * lam - beta * (2 * (n : ℝ) * (k - 2 * (n : ℝ))) - 4 * (n : ℝ) * k * alpha
    lieDerivCurvature I V X S.ξ S.ξ x =
      (k * c) • (X x - S.η x (X x) • S.ξ x) -
        (2 : ℝ) • lieDerivEndo V S.hPrime x (X x) -
        (2 * c) • S.hPrime x (X x) -
        ((2 : ℝ) * S.η x (X x)) • S.hPrime x (mlieBracket I V S.ξ x) -
        (2 * inner ℝ (S.hPrime x (X x)) (mlieBracket I V S.ξ x)) • S.ξ x := by
  intro c
  have h316 : S.η x (mlieBracket I V X x) =
      mvfderiv I (fun y ↦ S.η y (X y)) x (V x) - inner ℝ (X x) (mlieBracket I V S.ξ x) -
        c * S.η x (X x) := by
    have h := lieDerivOneForm_η_sub_inner_mlieBracket_ξ_eq_kappaMuPrime_rys hKM hdim hne hsol hX x
    rw [lieDerivOneForm_def] at h
    linarith
  have h317 : S.η x (mlieBracket I V S.ξ x) = -(1 / 2 : ℝ) * c :=
    eta_mlieBracket_ξ_eq_kappaMuPrime_rys hKM hdim hne hsol x
  have hfunR : (fun y ↦ (leviCivitaConnection I M).curvatureTensor y (X y) (S.ξ y) (S.ξ y)) =
      (fun _ : M ↦ k) • X - (fun y ↦ k * S.η y (X y)) • S.ξ -
        (fun _ : M ↦ (2 : ℝ)) • fun y ↦ S.hPrime y (X y) := by
    funext y
    simp only [Pi.sub_apply, curvatureTensor_ξ_ξ_eq_kappaMuPrime hKM hne, smul_sub, smul_smul]
    rfl
  have hVd : MDiffAt (T% V) x := hsol.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hXd : MDiffAt (T% X) x := hX.contMDiffAt.mdifferentiableAt (by simp)
  have hξd : MDiffAt (T% S.ξ) x := S.mdifferentiableAt_ξ x
  have hhXd : MDiffAt (T% fun y ↦ S.hPrime y (X y)) x :=
    (S.contMDiff_hPrime_apply hX).contMDiffAt.mdifferentiableAt (by simp)
  have hηXd : MDiffAt (fun y ↦ S.η y (X y)) x :=
    (S.contMDiff_η_apply hX).contMDiffAt.mdifferentiableAt (by simp)
  have hkX : MDiffAt (T% ((fun _ : M ↦ k) • X)) x := mdifferentiableAt_const.smul_section hXd
  have hkηX : MDiffAt (T% ((fun y ↦ k * S.η y (X y)) • S.ξ)) x :=
    (mdifferentiableAt_const.mul hηXd).smul_section hξd
  have h2hX : MDiffAt (T% ((fun _ : M ↦ (2 : ℝ)) • fun y ↦ S.hPrime y (X y))) x :=
    mdifferentiableAt_const.smul_section hhXd
  have hbr1 : mlieBracket I V ((fun _ : M ↦ k) • X) x = k • mlieBracket I V X x := by
    rw [mlieBracket_smul_right mdifferentiableAt_const hXd, mvfderiv_const,
      zero_apply, zero_smul, zero_add]
  have hbr2 : mlieBracket I V ((fun y ↦ k * S.η y (X y)) • S.ξ) x =
      (k * mvfderiv I (fun y ↦ S.η y (X y)) x (V x)) • S.ξ x +
        (k * S.η x (X x)) • mlieBracket I V S.ξ x := by
    have hm := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (V x))
      (mvfderiv_mul (mdifferentiableAt_const (c := k)) hηXd)
    simp only [add_apply, smul_apply, smul_eq_mul, mvfderiv_const, zero_apply, mul_zero,
      add_zero] at hm
    change mlieBracket I V (((fun _ : M ↦ k) * fun y ↦ S.η y (X y)) • S.ξ) x = _
    rw [mlieBracket_smul_right (mdifferentiableAt_const.mul hηXd) hξd, hm]
    rfl
  have hbr3 : mlieBracket I V ((fun _ : M ↦ (2 : ℝ)) • fun y ↦ S.hPrime y (X y)) x =
      (2 : ℝ) • mlieBracket I V (fun y ↦ S.hPrime y (X y)) x := by
    rw [mlieBracket_smul_right mdifferentiableAt_const hhXd, mvfderiv_const,
      zero_apply, zero_smul, zero_add]
  have hlieH : mlieBracket I V (fun y ↦ S.hPrime y (X y)) x =
      lieDerivEndo V S.hPrime x (X x) + S.hPrime x (mlieBracket I V X x) := by
    rw [lieDerivEndo_eq_mlieBracket (fun ⦃Y⦄ hY ↦ S.contMDiff_hPrime_apply hY)
      hsol.contMDiff hX x]
    abel
  have hR_ξ_mid : (leviCivitaConnection I M).curvatureTensor x (X x)
      (mlieBracket I V S.ξ x) (S.ξ x) =
      k • (S.η x (mlieBracket I V S.ξ x) • X x - S.η x (X x) • mlieBracket I V S.ξ x) -
        (2 : ℝ) • (S.η x (mlieBracket I V S.ξ x) • S.hPrime x (X x) -
          S.η x (X x) • S.hPrime x (mlieBracket I V S.ξ x)) :=
    curvatureTensor_ξ_eq_neg_two hKM hne x (X x) (mlieBracket I V S.ξ x)
  have hR_ξ_right : (leviCivitaConnection I M).curvatureTensor x (X x) (S.ξ x)
      (mlieBracket I V S.ξ x) =
      -(k • (inner ℝ (X x) (mlieBracket I V S.ξ x) • S.ξ x -
          S.η x (mlieBracket I V S.ξ x) • X x) -
        (2 : ℝ) • (inner ℝ (S.hPrime x (X x)) (mlieBracket I V S.ξ x) • S.ξ x -
          S.η x (mlieBracket I V S.ξ x) • S.hPrime x (X x))) := by
    rw [(leviCivitaConnection I M).curvatureTensor_antisymm x (X x) (S.ξ x),
      LinearMap.neg_apply, curvatureTensor_ξ_left_eq_neg_two hKM hne]
  have hsub1 : mlieBracket I V
      ((fun _ : M ↦ k) • X - (fun y ↦ k * S.η y (X y)) • S.ξ -
        (fun _ : M ↦ (2 : ℝ)) • fun y ↦ S.hPrime y (X y)) x =
      mlieBracket I V ((fun _ : M ↦ k) • X - (fun y ↦ k * S.η y (X y)) • S.ξ) x -
        mlieBracket I V ((fun _ : M ↦ (2 : ℝ)) • fun y ↦ S.hPrime y (X y)) x := by
    rw [sub_eq_add_neg,
      mlieBracket_add_right (mdifferentiableAt_sub_section hkX hkηX)
        (mdifferentiableAt_neg_section h2hX),
      mlieBracket_neg_right, ← sub_eq_add_neg]
  have hsub2 : mlieBracket I V ((fun _ : M ↦ k) • X - (fun y ↦ k * S.η y (X y)) • S.ξ) x =
      mlieBracket I V ((fun _ : M ↦ k) • X) x -
        mlieBracket I V ((fun y ↦ k * S.η y (X y)) • S.ξ) x := by
    rw [sub_eq_add_neg, mlieBracket_add_right hkX (mdifferentiableAt_neg_section hkηX),
      mlieBracket_neg_right, sub_eq_add_neg]
  rw [lieDerivCurvature_def, hfunR, hsub1, hsub2, hbr1, hbr2, hbr3, hlieH,
    curvatureTensor_ξ_ξ_eq_kappaMuPrime hKM hne, hR_ξ_mid, hR_ξ_right, h316, h317]
  simp only [smul_add, smul_sub, smul_smul]
  module

/-- **Equation (3.20)** (`main.tex` line 298): for any `(2n + 1)`-dimensional `(k, μ)'`-almost
Kenmotsu manifold with `h' ≠ 0` admitting an RYS `(g, V, λ, α, β)`,
`kc(⟪u, v⟫ - η(u) η(v)) - 2 ⟪(𝓛_V h') u, v⟫ - 2c ⟪h' u, v⟫ - 2 η(u) ⟪h'([V, ξ]), v⟫ -
2 ⟪h' u, [V, ξ]⟫ η(v) = 0`, where `c = 2λ - βr - 4nkα`. -/
theorem kappaMuPrime_rys_curvature_eq
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {V : Π x : M, TangentSpace I x} (hsol : IsRicciYamabeSoliton I V lam alpha beta)
    (x : M) (u v : TangentSpace I x) :
    let c := 2 * lam - beta * (2 * (n : ℝ) * (k - 2 * (n : ℝ))) - 4 * (n : ℝ) * k * alpha
    k * c * (inner ℝ u v - S.η x u * S.η x v) -
        2 * inner ℝ (lieDerivEndo V S.hPrime x u) v -
        2 * c * inner ℝ (S.hPrime x u) v -
        2 * S.η x u * inner ℝ (S.hPrime x (mlieBracket I V S.ξ x)) v -
        2 * inner ℝ (S.hPrime x u) (mlieBracket I V S.ξ x) * S.η x v = 0 := by
  intro c
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have h0 := lieDerivCurvature_ξ_ξ_eq_zero_of_kappaMuPrime_rys hKM hdim hne hsol hX x
  rw [lieDerivCurvature_ξ_ξ_expansion_eq hKM hdim hne hsol hX x] at h0
  have hinn := congrArg (fun w : TangentSpace I x ↦ inner ℝ w v) h0
  simp only [inner_zero_left, inner_sub_left, real_inner_smul_left, S.inner_ξ_left] at hinn
  linarith

/-- **Equation (3.21)** (`main.tex` line 302): specialization of `(3.20)` with `u ↦ φ u`. -/
theorem kappaMuPrime_rys_curvature_φ_eq
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {V : Π x : M, TangentSpace I x} (hsol : IsRicciYamabeSoliton I V lam alpha beta)
    (x : M) (u v : TangentSpace I x) :
    let c := 2 * lam - beta * (2 * (n : ℝ) * (k - 2 * (n : ℝ))) - 4 * (n : ℝ) * k * alpha
    k * c * inner ℝ (S.φ x u) v -
        2 * inner ℝ (lieDerivEndo V S.hPrime x (S.φ x u)) v -
        2 * c * inner ℝ (S.hPrime x (S.φ x u)) v -
        2 * inner ℝ (S.hPrime x (S.φ x u)) (mlieBracket I V S.ξ x) * S.η x v = 0 := by
  have h := kappaMuPrime_rys_curvature_eq hKM hdim hne hsol x (S.φ x u) v
  simp only [S.η_φ, zero_mul, mul_zero, sub_zero] at h
  exact h

private lemma lieDerivEndo_hPrime_linearMap_trace_eq_zero
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    (V : Π x : M, TangentSpace I x) (x : M) :
    let L : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
      { toFun := lieDerivEndo V S.hPrime x
        map_add' := lieDerivEndo_add V S.hPrime x
        map_smul' := lieDerivEndo_smul V S.hPrime x }
    LinearMap.trace ℝ (TangentSpace I x) L = 0 := by
  intro L
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let N : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    (leviCivitaConnection I M V x).toLinearMap
  have hL : ∀ u : TangentSpace I x,
      L u = covDerivEndo S.hPrime x (V x) u - N (S.hPrime x u) + S.hPrime x (N u) :=
    fun u ↦ lieDerivEndo_def V S.hPrime x u
  have htr_eq : ∀ T : TangentSpace I x →ₗ[ℝ] TangentSpace I x,
      LinearMap.trace ℝ (TangentSpace I x) T = ∑ i, inner ℝ (b i) (T (b i)) := fun T ↦ by
    rw [LinearMap.trace_eq_matrix_trace (b := b.toBasis), Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, b.coe_toBasis,
      b.coe_toBasis_repr_apply]
    change (b.repr (T (b i))) i = _
    rw [b.repr_apply_apply]
  rw [htr_eq L]
  have hterm (i : _) :
      inner ℝ (b i) (L (b i)) =
        inner ℝ (b i) (covDerivEndo S.hPrime x (V x) (b i)) -
          inner ℝ (b i) (N (S.hPrime x (b i))) + inner ℝ (b i) (S.hPrime x (N (b i))) := by
    rw [hL (b i), inner_add_right, inner_sub_right]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hcov_sum : ∑ i, inner ℝ (b i) (covDerivEndo S.hPrime x (V x) (b i)) = 0 := by
    have hcov_i (i : _) :
        inner ℝ (b i) (covDerivEndo S.hPrime x (V x) (b i)) =
          2 * inner ℝ ((k + 1) • V x - S.hPrime x (V x)) (b i) * S.η x (b i) -
            2 * (k + 1) * S.η x (V x) * (S.η x (b i) * S.η x (b i)) := by
      rw [covDerivEndo_hPrime_eq hKM hne x (V x) (b i), inner_add_right, real_inner_smul_right,
        real_inner_smul_right, S.inner_ξ_right, real_inner_comm (b i)]
      simp only [inner_sub_right, real_inner_smul_right, S.inner_ξ_right]
      ring
    simp_rw [hcov_i, Finset.sum_sub_distrib]
    have hp1 : ∑ i, inner ℝ ((k + 1) • V x - S.hPrime x (V x)) (b i) * S.η x (b i) =
        (k + 1) * S.η x (V x) := by
      have hp := b.sum_inner_mul_inner ((k + 1) • V x - S.hPrime x (V x)) (S.ξ x)
      simp_rw [S.inner_ξ_right] at hp
      rw [hp, map_sub, map_smul, hKM.isAlmostKenmotsu.η_hPrime, sub_zero, smul_eq_mul]
    have hp2 : ∑ i, S.η x (b i) * S.η x (b i) = 1 := by
      have hp := b.sum_inner_mul_inner (S.ξ x) (S.ξ x)
      simp_rw [S.inner_ξ_left, S.inner_ξ_right] at hp
      rw [hp, S.η_ξ]
    have hs1 : ∑ i, 2 * inner ℝ ((k + 1) • V x - S.hPrime x (V x)) (b i) * S.η x (b i) =
        2 * ((k + 1) * S.η x (V x)) := by
      rw [← hp1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hs2 : ∑ i, 2 * (k + 1) * S.η x (V x) * (S.η x (b i) * S.η x (b i)) =
        2 * ((k + 1) * S.η x (V x)) := by
      rw [← Finset.mul_sum, hp2]
      ring
    rw [hs1, hs2, sub_self]
  have hcomm_sum : ∑ i, inner ℝ (b i) (N (S.hPrime x (b i))) =
      ∑ i, inner ℝ (b i) (S.hPrime x (N (b i))) := by
    have htr := LinearMap.trace_comp_comm' (S.hPrime x) N
    rw [htr_eq (N.comp (S.hPrime x)), htr_eq ((S.hPrime x).comp N)] at htr
    exact htr
  linarith [hcov_sum, hcomm_sum]

/-- **Trace obstruction (Theorem 3.3)**: on any `(2n + 1)`-dimensional `(k, μ)'`-almost Kenmotsu
manifold with `h' ≠ 0` admitting a Ricci–Yamabe soliton `(g, V, λ, α, β)`, tracing `(3.20)`
forces `2λ - β r = 4 n k α`. -/
theorem two_mul_lam_sub_beta_scalarCurvature_eq_of_kappaMuPrime_rys
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {V : Π x : M, TangentSpace I x} (hsol : IsRicciYamabeSoliton I V lam alpha beta) :
    2 * lam - beta * (2 * (n : ℝ) * (k - 2 * (n : ℝ))) = 4 * (n : ℝ) * k * alpha := by
  have ⟨x, _⟩ := hne
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let c := 2 * lam - beta * (2 * (n : ℝ) * (k - 2 * (n : ℝ))) - 4 * (n : ℝ) * k * alpha
  have hsum : ∑ i,
      (k * c * (inner ℝ (b i) (b i) - S.η x (b i) * S.η x (b i)) -
        2 * inner ℝ (lieDerivEndo V S.hPrime x (b i)) (b i) -
        2 * c * inner ℝ (S.hPrime x (b i)) (b i) -
        2 * S.η x (b i) * inner ℝ (S.hPrime x (mlieBracket I V S.ξ x)) (b i) -
        2 * inner ℝ (S.hPrime x (b i)) (mlieBracket I V S.ξ x) * S.η x (b i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ kappaMuPrime_rys_curvature_eq hKM hdim hne hsol x (b i) (b i)
  simp only [Finset.sum_sub_distrib, b.inner_eq_one] at hsum
  have hparse1 : ∑ i, S.η x (b i) * S.η x (b i) = 1 := by
    have hp := b.sum_inner_mul_inner (S.ξ x) (S.ξ x)
    simp only [S.inner_ξ_left, S.inner_ξ_right] at hp
    simpa [S.η_ξ] using hp
  have hdim_t : Module.finrank ℝ (TangentSpace I x) = 2 * n + 1 := by
    rw [TauCeti.finrank_tangentSpace, hdim]
  have hsum1 : ∑ i, k * c * (1 - S.η x (b i) * S.η x (b i)) = 2 * (n : ℝ) * k * c := by
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, hdim_t, nsmul_eq_mul, hparse1]
    push_cast
    ring
  have htr_eq : ∀ T : TangentSpace I x →ₗ[ℝ] TangentSpace I x,
      LinearMap.trace ℝ (TangentSpace I x) T = ∑ i, inner ℝ (b i) (T (b i)) := fun T ↦ by
    rw [LinearMap.trace_eq_matrix_trace (b := b.toBasis), Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, b.coe_toBasis,
      b.coe_toBasis_repr_apply]
    change (b.repr (T (b i))) i = _
    rw [b.repr_apply_apply]
  have hsum2 : ∑ i, 2 * inner ℝ (lieDerivEndo V S.hPrime x (b i)) (b i) = 0 := by
    let L : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
      { toFun := lieDerivEndo V S.hPrime x
        map_add' := lieDerivEndo_add V S.hPrime x
        map_smul' := lieDerivEndo_smul V S.hPrime x }
    have htr := lieDerivEndo_hPrime_linearMap_trace_eq_zero hKM hne V x
    change LinearMap.trace ℝ (TangentSpace I x) L = 0 at htr
    rw [htr_eq L] at htr
    calc ∑ i, 2 * inner ℝ (lieDerivEndo V S.hPrime x (b i)) (b i)
        = 2 * ∑ i, inner ℝ (b i) (L (b i)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [real_inner_comm]; rfl
      _ = 0 := by rw [htr, mul_zero]
  have hsum3 : ∑ i, 2 * c * inner ℝ (S.hPrime x (b i)) (b i) = 0 := by
    have htr := hKM.isAlmostKenmotsu.trace_hPrime x
    rw [htr_eq (S.hPrime x)] at htr
    calc ∑ i, 2 * c * inner ℝ (S.hPrime x (b i)) (b i)
        = 2 * c * ∑ i, inner ℝ (b i) (S.hPrime x (b i)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [real_inner_comm]
      _ = 0 := by rw [htr, mul_zero]
  have hparse2 : ∑ i, S.η x (b i) * inner ℝ (S.hPrime x (mlieBracket I V S.ξ x)) (b i) = 0 := by
    have hp := b.sum_inner_mul_inner (S.ξ x) (S.hPrime x (mlieBracket I V S.ξ x))
    simp_rw [S.inner_ξ_left] at hp
    rw [hKM.isAlmostKenmotsu.η_hPrime] at hp
    calc ∑ i, S.η x (b i) * inner ℝ (S.hPrime x (mlieBracket I V S.ξ x)) (b i)
        = ∑ i, S.η x (b i) * inner ℝ (b i) (S.hPrime x (mlieBracket I V S.ξ x)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [real_inner_comm]
      _ = 0 := hp
  have hsum4 : ∑ i, 2 * S.η x (b i) * inner ℝ (S.hPrime x (mlieBracket I V S.ξ x)) (b i) = 0 := by
    calc ∑ i, 2 * S.η x (b i) * inner ℝ (S.hPrime x (mlieBracket I V S.ξ x)) (b i)
        = 2 * ∑ i, S.η x (b i) * inner ℝ (S.hPrime x (mlieBracket I V S.ξ x)) (b i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ = 0 := by rw [hparse2, mul_zero]
  have hsum5 : ∑ i, 2 * inner ℝ (S.hPrime x (b i)) (mlieBracket I V S.ξ x) * S.η x (b i) = 0 := by
    calc ∑ i, 2 * inner ℝ (S.hPrime x (b i)) (mlieBracket I V S.ξ x) * S.η x (b i)
        = 2 * ∑ i, S.η x (b i) * inner ℝ (S.hPrime x (mlieBracket I V S.ξ x)) (b i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hKM.isAlmostKenmotsu.inner_hPrime_left, real_inner_comm]; ring
      _ = 0 := by rw [hparse2, mul_zero]
  rw [hsum1, hsum2, hsum3, hsum4, hsum5] at hsum
  have hk_ne : k ≠ 0 := by linarith [kappa_lt_neg_one_of_hPrime_ne_zero hKM hne]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (finrank_pos_of_hPrime_ne_zero hKM hdim hne).ne'
  have hc0 : c = 0 := by
    have hprod : 2 * (n : ℝ) * k * c = 0 := by linarith
    rcases mul_eq_zero.mp hprod with h2nk | hc0
    · rcases mul_eq_zero.mp h2nk with h2n | hk0
      · rcases mul_eq_zero.mp h2n with h2 | hn0
        · norm_num at h2
        · exact absurd hn0 hn_ne
      · exact absurd hk0 hk_ne
    · exact hc0
  dsimp only [c] at hc0
  linarith

/-- **Theorem 3.3 (under `h' ≠ 0`)** (`main.tex` lines 226–228): if `(g, V, λ, α, β)` is a
Ricci–Yamabe soliton on a `(2n + 1)`-dimensional `(k, μ)'`-almost Kenmotsu manifold with `h' ≠ 0`
satisfying `2λ - β r ≠ 4nkα`, then `M` is locally isometric to `ℍ^{n+1}(-4) × ℝ^n` (holds
vacuously via `two_mul_lam_sub_beta_scalarCurvature_eq_of_kappaMuPrime_rys`; when `h' = 0` or
`2λ - β r = 4nkα`, counterexamples exist in `WarpedSphereCounterexample` and
`DileoPastoreCounterexample`). -/
theorem isLocallyIsometricToHypNegFourProdEuclidean_of_kappaMuPrime_rys
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {V : Π x : M, TangentSpace I x} (hsol : IsRicciYamabeSoliton I V lam alpha beta)
    (hne_lam : ∃ x : M,
      2 * lam - beta * (leviCivitaConnection I M).scalarCurvature x ≠ 4 * (n : ℝ) * k * alpha) :
    IsLocallyIsometricToHypNegFourProdEuclidean n I M := by
  obtain ⟨x, hx⟩ := hne_lam
  exfalso
  apply hx
  rw [scalarCurvature_eq hKM hdim hne]
  exact two_mul_lam_sub_beta_scalarCurvature_eq_of_kappaMuPrime_rys hKM hdim hne hsol

/-- **Remark 3.4 (formula for `λ`)** (`main.tex` line 322): under `2λ - β r = 4nkα` and
`r = 2n(k - 2n)`, `λ = nβ(k - 2n) + 2nkα`. -/
theorem lam_eq_of_kappaMuPrime_rys
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {V : Π x : M, TangentSpace I x} (hsol : IsRicciYamabeSoliton I V lam alpha beta) :
    lam = (n : ℝ) * beta * (k - 2 * (n : ℝ)) + 2 * (n : ℝ) * k * alpha := by
  linarith [two_mul_lam_sub_beta_scalarCurvature_eq_of_kappaMuPrime_rys hKM hdim hne hsol]

/-- **Remark 3.4 (expanding case)** (`main.tex` line 322): on a `(2n + 1)`-dimensional
`(k, μ)'`-almost Kenmotsu manifold with `h' ≠ 0`, if `α > 0` and `β > 0`, any RYS is
expanding (`λ < 0`). -/
theorem isExpandingRYS_of_kappaMuPrime_rys
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {V : Π x : M, TangentSpace I x} (hsol : IsRicciYamabeSoliton I V lam alpha beta)
    (hα : 0 < alpha) (hβ : 0 < beta) :
    IsExpandingRYS lam := by
  rw [isExpandingRYS_iff, lam_eq_of_kappaMuPrime_rys hKM hdim hne hsol]
  have hk : k < -1 := kappa_lt_neg_one_of_hPrime_ne_zero hKM hne
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (finrank_pos_of_hPrime_ne_zero hKM hdim hne)
  have h1 : (n : ℝ) * beta * (k - 2 * (n : ℝ)) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hn hβ) (by linarith)
  have h2 : 2 * (n : ℝ) * k * alpha < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith)) hα
  linarith

/-- **Remark 3.4 (shrinking case)** (`main.tex` line 322): on a `(2n + 1)`-dimensional
`(k, μ)'`-almost Kenmotsu manifold with `h' ≠ 0`, if `α < 0` and `β < 0`, any RYS is
shrinking (`0 < λ`). -/
theorem isShrinkingRYS_of_kappaMuPrime_rys
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {V : Π x : M, TangentSpace I x} (hsol : IsRicciYamabeSoliton I V lam alpha beta)
    (hα : alpha < 0) (hβ : beta < 0) :
    IsShrinkingRYS lam := by
  rw [isShrinkingRYS_iff, lam_eq_of_kappaMuPrime_rys hKM hdim hne hsol]
  have hk : k < -1 := kappa_lt_neg_one_of_hPrime_ne_zero hKM hne
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (finrank_pos_of_hPrime_ne_zero hKM hdim hne)
  have h1 : 0 < (n : ℝ) * beta * (k - 2 * (n : ℝ)) :=
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hn hβ) (by linarith)
  have h2 : 0 < 2 * (n : ℝ) * k * alpha :=
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by positivity) (by linarith)) hα
  linarith

/-- **Remark 3.4 (steady characterization)** (`main.tex` line 322, corrected from the typo
`nβ(k - 2n) + 2nkα = -2nkα`): an RYS on a `(k, μ)'`-almost Kenmotsu manifold with `h' ≠ 0` is
steady iff `nβ(k - 2n) + 2nkα = 0`. -/
theorem isSteadyRYS_iff_of_kappaMuPrime_rys
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {V : Π x : M, TangentSpace I x} (hsol : IsRicciYamabeSoliton I V lam alpha beta) :
    IsSteadyRYS lam ↔ (n : ℝ) * beta * (k - 2 * (n : ℝ)) + 2 * (n : ℝ) * k * alpha = 0 := by
  rw [isSteadyRYS_iff, lam_eq_of_kappaMuPrime_rys hKM hdim hne hsol]

end Section31RYS

end Papers.arxiv_2005_02322

end
