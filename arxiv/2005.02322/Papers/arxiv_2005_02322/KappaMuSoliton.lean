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

public import Papers.arxiv_2005_02322.LocalModelIsometry

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# `(k, μ)`-Almost Kenmotsu Manifolds and Proper Ricci–Yamabe Solitons (`arXiv:2005.02322`)

Formalizes Section 4 of Dibakar Dey, *"Almost Kenmotsu metric as Ricci-Yamabe soliton"*
(`arXiv:2005.02322`), under standard Lean axioms:

- Section 4 preliminaries (4.1)–(4.5) on `(k, μ)`-almost Kenmotsu manifolds
  (`h = h' = 0`, `k = -1`).
- Unconditional proofs (without assuming `r = -2n(2n + 1)` from `main.tex` line 467,
  refuted in `WarpedSphereCounterexample.lean`) of **Lemma 4.1** (`η`-Einstein), equations
  (4.7)–(4.11), **Theorem 4.2** (`Q · P = 0` implies locally isometric to `ℍ^{2n+1}(-1)`), and
  **Theorem 4.3** (`Q · R ≠ 0`).
- **General nonexistence result** (`not_exists_rys_xi_of_isKappaMuAlmostKenmotsu`): via the
  contracted second Bianchi identity, no `(2n + 1)`-dimensional `(k, μ)`-almost Kenmotsu manifold
  (`n ≥ 1`) admits a Ricci–Yamabe soliton with potential `V = ξ`, explaining why Theorems 4.2 and
  4.3 hold vacuously while `ℍ^{2n+1}(-1)` (`hyperbolicKenmotsuStructure`) admits proper `V = 0`
  Ricci–Yamabe solitons with `Q · P = 0` and `Q · R ≠ 0`.

## Main declarations
- `Papers.«arxiv-2005.02322».isEtaEinstein_of_isKappaMuAlmostKenmotsu_rys`: **Lemma 4.1**.
- `Papers.«arxiv-2005.02322».ricciTensor_eq_of_kappaMu_rys`,
  `ricciOperator_eq_of_kappaMu_rys`: unconditional equations (4.10)–(4.11).
- `Papers.«arxiv-2005.02322».not_exists_rys_xi_of_isKappaMuAlmostKenmotsu`: nonexistence of
  `(g, ξ, λ, α, β)`-RYS on `(2n + 1)`-dimensional `(k, μ)`-almost Kenmotsu manifolds (`n ≥ 1`).
- `Papers.«arxiv-2005.02322».isLocallyIsometricToHypNegOne_of_kappaMu_rys_Q_P_eq_zero`:
  **Theorem 4.2** (`Q · P = 0` gives local isometry to `ℍ^{2n+1}(-1)`).
- `Papers.«arxiv-2005.02322».not_forall_endoDeriv13_ricciOperator_curvatureTensor_eq_zero_...`:
  **Theorem 4.3** (`Q · R ≠ 0`).
- `Papers.«arxiv-2005.02322».hyperbolicKenmotsuStructure_zero_rys_witness`: explicit proper `V = 0`
  RYS witness on `ℍ^{2m+3}(-1)` with `Q · P = 0` and `Q · R ≠ 0`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Module TopologicalSpace VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

noncomputable section

namespace Papers.arxiv_2005_02322

/-! ### 1. Section 4 Preliminaries `(4.1)–(4.5)` on `(k, μ)`-Almost Kenmotsu Manifolds -/

section Section4Preliminaries

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] in
private lemma one_lt_finrank_of_odd_dim {n : ℕ} (hn : 1 ≤ n)
    (hdim : Module.finrank ℝ E = 2 * n + 1) :
    1 < Module.finrank ℝ E := by
  omega

/-- On a nonempty `(2n + 1)`-dimensional `(k, μ)`-almost Kenmotsu manifold (`1 ≤ n`),
`k = -1` (`main.tex` line 453). -/
theorem kappa_eq_neg_one_of_isKappaMuAlmostKenmotsu [Nonempty M]
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuAlmostKenmotsu k μ) {n : ℕ} (hn : 1 ≤ n)
    (hdim : Module.finrank ℝ E = 2 * n + 1) :
    k = -1 :=
  hKM.kappa_eq_neg_one (one_lt_finrank_of_odd_dim hn hdim)

/-- On a `(k, μ)`-almost Kenmotsu manifold, `h = 0` (`main.tex` line 453). -/
theorem hOp_eq_zero_of_isKappaMuAlmostKenmotsu
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuAlmostKenmotsu k μ) (x : M) :
    S.hOp x = 0 :=
  hKM.hOp_eq_zero x

/-- On a `(k, μ)`-almost Kenmotsu manifold, `h' = 0`. -/
theorem hPrime_eq_zero_of_isKappaMuAlmostKenmotsu
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuAlmostKenmotsu k μ) (x : M) :
    S.hPrime x = 0 :=
  hKM.hPrime_eq_zero x

/-- **Equation (4.2)** (`main.tex` line 455): `R(u, v) ξ = η(u) v - η(v) u`. -/
theorem curvatureTensor_ξ_eq_kappaMu
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuAlmostKenmotsu k μ) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (S.ξ x) =
      S.η x u • v - S.η x v • u := by
  rw [hKM.curvatureTensor_ξ x u v]
  abel

/-- **Equation (4.3)** (`main.tex` line 458): `R(ξ, u) v = -⟪u, v⟫ ξ + η(v) u`. -/
theorem curvatureTensor_ξ_left_eq_kappaMu
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuAlmostKenmotsu k μ) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x (S.ξ x) u v =
      -(inner ℝ u v • S.ξ x) + S.η x v • u := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero (M := M) I
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [hmc.inner_curvatureTensor_swap_pairs ht, curvatureTensor_ξ_eq_kappaMu hKM]
  simp only [inner_add_left, inner_neg_left, inner_sub_left, real_inner_smul_left,
    S.inner_ξ_left, real_inner_comm w u, real_inner_comm v u]
  ring

/-- **Equation (4.4a)** (`main.tex` line 461): on a `(2n + 1)`-dimensional `(k, μ)`-almost
Kenmotsu manifold, `S(u, ξ) = -2n η(u)`. -/
theorem ricciTensor_ξ_eq_kappaMu
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u (S.ξ x) = -2 * (n : ℝ) * S.η x u := by
  rw [hKM.ricciTensor_ξ x u, hdim]
  push_cast
  ring

/-- **Equation (4.4b)** (`main.tex` line 461): `Q ξ = -2n ξ`. -/
theorem ricciOperator_ξ_eq_kappaMu
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) :
    ricciOperator I x (S.ξ x) = -(2 * (n : ℝ)) • S.ξ x := by
  rw [hKM.ricciOperator_ξ x, hdim]
  push_cast
  congr 1
  ring

/-- **Equation (4.5)** (`main.tex` line 465): `∇_u ξ = u - η(u) ξ`. -/
theorem covDeriv_ξ_eq_kappaMu
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuAlmostKenmotsu k μ) (x : M) (u : TangentSpace I x) :
    leviCivitaConnection I M S.ξ x u = u - S.η x u • S.ξ x :=
  hKM.covDeriv_ξ x u

end Section4Preliminaries

/-! ### 2. Lemma 4.1, Equations `(4.6)–(4.11)`, and `V = ξ` Nonexistence -/

section Lemma41AndNonexistence

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Equation (4.7)** (`main.tex` line 483): on a `(k, μ)`-almost Kenmotsu manifold,
`(𝓛_ξ g)(u, v) = 2(⟪u, v⟫ - η(u) η(v))`. -/
theorem lieDerivMetric_ξ_eq_kappaMu
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuAlmostKenmotsu k μ) (x : M) (u v : TangentSpace I x) :
    lieDerivMetric I S.ξ x u v = 2 * (inner ℝ u v - S.η x u * S.η x v) := by
  rw [lieDerivMetric_apply, hKM.covDeriv_ξ x u, hKM.covDeriv_ξ x v,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    S.inner_ξ_left, S.inner_ξ_right]
  ring

/-- **Lemma 4.1** (`main.tex` lines 469–490, unconditional without `r = -2n(2n + 1)`): if
`(g, ξ, λ, α, β)` is a Ricci–Yamabe soliton with `α ≠ 0` (in particular, a proper RYS) on a
`(k, μ)`-almost Kenmotsu manifold, then `M` is `η`-Einstein. -/
theorem isEtaEinstein_of_isKappaMuAlmostKenmotsu_rys
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuAlmostKenmotsu k μ)
    (hsol : IsRicciYamabeSoliton I S.ξ lam alpha beta) (hα : alpha ≠ 0) :
    IsEtaEinstein I (fun x u ↦ S.η x u)
      (fun x ↦ (2 * lam - beta * (leviCivitaConnection I M).scalarCurvature x - 2) / (2 * alpha))
      (fun _ ↦ 1 / alpha) := by
  rw [isEtaEinstein_iff]
  intro x u v
  have h := (isRicciYamabeSoliton_iff.mp hsol).2 x u v
  rw [lieDerivMetric_ξ_eq_kappaMu hKM] at h
  have h2α : 2 * alpha ≠ 0 := mul_ne_zero two_ne_zero hα
  field_simp [hα, h2α]
  linarith

/-- **Equation (4.8)** (`main.tex` line 487): specialization of Lemma 4.1 at any point where
`r = -2n(2n + 1)`. -/
theorem ricciTensor_eq_etaEinstein_of_const_scalarCurvature
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuAlmostKenmotsu k μ)
    (hsol : IsRicciYamabeSoliton I S.ξ lam alpha beta) (hα : alpha ≠ 0)
    {n : ℕ} {x : M}
    (hr : (leviCivitaConnection I M).scalarCurvature x = -2 * (n : ℝ) * (2 * (n : ℝ) + 1))
    (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u v =
      ((lam + (n : ℝ) * beta * (2 * (n : ℝ) + 1) - 1) / alpha) * inner ℝ u v +
        (1 / alpha) * S.η x u * S.η x v := by
  have heta := isEtaEinstein_iff.mp (isEtaEinstein_of_isKappaMuAlmostKenmotsu_rys hKM hsol hα) x u v
  rw [heta, hr]
  field_simp [hα]
  ring

/-- **Generalized Equation (4.9)** (`main.tex` line 497, unconditional): equating `S(ξ, ξ) = -2n`
with the `η`-Einstein formula yields `2λ - β r(x) = -4nα` at every point `x : M`. -/
theorem two_mul_lam_sub_beta_scalarCurvature_eq_of_kappaMu_rys
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1)
    (hsol : IsRicciYamabeSoliton I S.ξ lam alpha beta) (hα : alpha ≠ 0) (x : M) :
    2 * lam - beta * (leviCivitaConnection I M).scalarCurvature x = -4 * (n : ℝ) * alpha := by
  have h1 := ricciTensor_ξ_eq_kappaMu hKM hdim x (S.ξ x)
  have h2 := isEtaEinstein_iff.mp
    (isEtaEinstein_of_isKappaMuAlmostKenmotsu_rys hKM hsol hα) x (S.ξ x) (S.ξ x)
  rw [S.η_ξ] at h1 h2
  rw [S.inner_ξ_ξ] at h2
  rw [h1] at h2
  have h2α : 2 * alpha ≠ 0 := mul_ne_zero two_ne_zero hα
  have h3 := congrArg (· * (2 * alpha)) h2
  field_simp [hα, h2α] at h3
  linarith

/-- **Equation (4.9)** (`main.tex` line 497) at any point where `r = -2n(2n + 1)`:
`λ + n β (2n + 1) = -2nα`. -/
theorem lam_add_beta_eq_neg_two_mul_n_alpha
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1)
    (hsol : IsRicciYamabeSoliton I S.ξ lam alpha beta) (hα : alpha ≠ 0) {x : M}
    (hr : (leviCivitaConnection I M).scalarCurvature x = -2 * (n : ℝ) * (2 * (n : ℝ) + 1)) :
    lam + (n : ℝ) * beta * (2 * (n : ℝ) + 1) = -2 * (n : ℝ) * alpha := by
  have h := two_mul_lam_sub_beta_scalarCurvature_eq_of_kappaMu_rys hKM hdim hsol hα x
  rw [hr] at h
  linarith

/-- **Equation (4.10)** (`main.tex` line 501, unconditional without `r = -2n(2n + 1)`):
`S(u, v) = -((2nα + 1)/α) ⟪u, v⟫ + (1/α) η(u) η(v)`. -/
theorem ricciTensor_eq_of_kappaMu_rys
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1)
    (hsol : IsRicciYamabeSoliton I S.ξ lam alpha beta) (hα : alpha ≠ 0)
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u v =
      -((2 * (n : ℝ) * alpha + 1) / alpha) * inner ℝ u v +
        (1 / alpha) * S.η x u * S.η x v := by
  have heta := isEtaEinstein_iff.mp
    (isEtaEinstein_of_isKappaMuAlmostKenmotsu_rys hKM hsol hα) x u v
  have hlam := two_mul_lam_sub_beta_scalarCurvature_eq_of_kappaMu_rys hKM hdim hsol hα x
  rw [heta, hlam]
  field_simp [hα]
  ring

/-- **Equation (4.11)** (`main.tex` line 505, unconditional):
`Q u = -((2nα + 1)/α) u + (1/α) η(u) ξ`. -/
theorem ricciOperator_eq_of_kappaMu_rys
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1)
    (hsol : IsRicciYamabeSoliton I S.ξ lam alpha beta) (hα : alpha ≠ 0)
    (x : M) (u : TangentSpace I x) :
    ricciOperator I x u =
      -((2 * (n : ℝ) * alpha + 1) / alpha) • u + (1 / alpha) • (S.η x u • S.ξ x) := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_ricciOperator, ricciTensor_eq_of_kappaMu_rys hKM hdim hsol hα x u v,
    inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, S.inner_ξ_left]
  ring

private lemma etaEinstein_const_mul_dim_eq_zero
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) {c₁ c₂ : ℝ}
    (hric : ∀ (y : M) (u v : TangentSpace I y),
      (leviCivitaConnection I M).ricciTensor y u v =
        c₁ * inner ℝ u v + c₂ * S.η y u * S.η y v)
    (x : M) :
    c₂ * (n : ℝ) = 0 := by
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero (M := M) I
  have htx : Module.finrank ℝ (TangentSpace I x) = 2 * n + 1 := by
    rw [TauCeti.finrank_tangentSpace, hdim]
  let b : OrthonormalBasis (Fin (2 * n + 1)) ℝ (TangentSpace I x) :=
    (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr htx)
  have hscal : cov.scalarCurvature = fun _ : M ↦ c₁ * (2 * (n : ℝ) + 1) + c₂ := by
    funext y
    have hty : Module.finrank ℝ (TangentSpace I y) = 2 * n + 1 := by
      rw [TauCeti.finrank_tangentSpace, hdim]
    let by_ : OrthonormalBasis (Fin (2 * n + 1)) ℝ (TangentSpace I y) :=
      (stdOrthonormalBasis ℝ (TangentSpace I y)).reindex (finCongr hty)
    rw [cov.scalarCurvature_eq_sum y by_]
    dsimp only [cov]
    simp only [hric, by_.inner_eq_one, mul_one, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    have hηsum : ∑ i : Fin (2 * n + 1), c₂ * S.η y (by_ i) * S.η y (by_ i) = c₂ := by
      have hparse := by_.sum_inner_mul_inner (S.ξ y) (S.ξ y)
      rw [S.inner_ξ_ξ] at hparse
      simp only [S.inner_ξ_right, S.inner_ξ_left] at hparse
      calc ∑ i : Fin (2 * n + 1), c₂ * S.η y (by_ i) * S.η y (by_ i)
          = c₂ * ∑ i : Fin (2 * n + 1), S.η y (by_ i) * S.η y (by_ i) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
        _ = c₂ * 1 := by rw [hparse]
        _ = c₂ := mul_one c₂
    rw [hηsum]
    push_cast
    ring
  have hder (u v w : TangentSpace I x) :
      cov.derivRicciTensor x u v w =
        c₂ * (inner ℝ (w - S.η x w • S.ξ x) u * S.η x v +
          S.η x u * inner ℝ (w - S.η x w • S.ξ x) v) := by
    obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
    obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
    obtain ⟨W, -, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
    have hUd : MDiffAt (T% U) x := hU.contMDiffAt.mdifferentiableAt (by simp)
    have hVd : MDiffAt (T% V) x := hV.contMDiffAt.mdifferentiableAt (by simp)
    have hξd : MDiffAt (T% S.ξ) x := S.mdifferentiableAt_ξ x
    have hIUV : MDiffAt (fun y ↦ inner ℝ (U y) (V y)) x := mdifferentiableAt_inner hUd hVd
    have hηU : MDiffAt (fun y ↦ S.η y (U y)) x :=
      (S.contMDiff_η_apply hU).contMDiffAt.mdifferentiableAt (by simp)
    have hηV : MDiffAt (fun y ↦ S.η y (V y)) x :=
      (S.contMDiff_η_apply hV).contMDiffAt.mdifferentiableAt (by simp)
    have hη_der : ∀ {Z : Π y : M, TangentSpace I y}, MDiffAt (T% Z) x →
        mvfderiv I (fun y ↦ S.η y (Z y)) x (W x) =
          inner ℝ (W x - S.η x (W x) • S.ξ x) (Z x) + S.η x (cov Z x (W x)) :=
      fun {Z} hZd ↦ by
        have hfun : (fun y ↦ S.η y (Z y)) = fun y ↦ inner ℝ (S.ξ y) (Z y) :=
          funext fun y ↦ (S.inner_ξ_left y (Z y)).symm
        rw [hfun, hmc.mvfderiv_inner_eq W hξd hZd]
        dsimp only
        rw [hKM.covDeriv_ξ, S.inner_ξ_left]
    have hfun_ric : (fun y ↦ cov.ricciTensor y (U y) (V y)) =
        (fun _ ↦ c₁) * (fun y ↦ inner ℝ (U y) (V y)) +
          ((fun _ ↦ c₂) * (fun y ↦ S.η y (U y))) * (fun y ↦ S.η y (V y)) :=
      funext fun y ↦ by simpa [Pi.add_apply, Pi.mul_apply, mul_assoc] using hric y (U y) (V y)
    have h_add := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (W x))
      (mvfderiv_add (mdifferentiableAt_const (c := c₁).mul hIUV)
        ((mdifferentiableAt_const (c := c₂).mul hηU).mul hηV))
    have h_mul1 := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (W x))
      (mvfderiv_mul (mdifferentiableAt_const (c := c₁)) hIUV)
    have h_mul2 := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (W x))
      (mvfderiv_mul (mdifferentiableAt_const (c := c₂).mul hηU) hηV)
    have h_mul2a := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (W x))
      (mvfderiv_mul (mdifferentiableAt_const (c := c₂)) hηU)
    simp only [add_apply, smul_apply, smul_eq_mul, mvfderiv_const, zero_apply, mul_zero,
      add_zero] at h_add h_mul1 h_mul2 h_mul2a
    rw [cov.derivRicciTensor_apply hUd hVd (W x), hfun_ric, h_add, h_mul1, h_mul2, h_mul2a,
      hmc.mvfderiv_inner_eq W hUd hVd, hη_der hUd, hη_der hVd,
      hric x (cov U x (W x)) (V x), hric x (U x) (cov V x (W x))]
    simp only [Pi.mul_apply]
    ring
  have hbi := hmc.two_mul_sum_derivRicciTensor_eq_mvfderiv_scalarCurvature ht x b (S.ξ x)
  rw [hscal, mvfderiv_const, zero_apply] at hbi
  have hsum : ∑ i : Fin (2 * n + 1), cov.derivRicciTensor x (b i) (S.ξ x) (b i) =
      c₂ * (2 * (n : ℝ)) := by
    have hterm : ∀ i : Fin (2 * n + 1),
        cov.derivRicciTensor x (b i) (S.ξ x) (b i) =
          c₂ * (1 - S.η x (b i) * S.η x (b i)) := fun i ↦ by
      rw [hder (b i) (S.ξ x) (b i), S.η_ξ, inner_sub_left, real_inner_smul_left,
        b.inner_eq_one, S.inner_ξ_left, inner_sub_left, real_inner_smul_left,
        S.inner_ξ_right, S.inner_ξ_ξ]
      ring
    have hparse := b.sum_inner_mul_inner (S.ξ x) (S.ξ x)
    rw [S.inner_ξ_ξ] at hparse
    simp only [S.inner_ξ_right, S.inner_ξ_left] at hparse
    simp only [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hparse]
    push_cast
    ring
  rw [hsum] at hbi
  linarith

/-- On a `(2n + 1)`-dimensional `(k, μ)`-almost Kenmotsu manifold (`n ≥ 1`) admitting a proper RYS
`(g, ξ, λ, α, β)` at a point `x : M`, necessarily `2nα + 1 ≠ 0` (contradicting the naive branch
in Theorem 4.2 directly without assuming `r = -2n(2n + 1)`). -/
theorem two_mul_n_mul_alpha_add_one_ne_zero_of_kappaMu_rys
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuAlmostKenmotsu k μ) {n : ℕ} (hn : 1 ≤ n)
    (hdim : Module.finrank ℝ E = 2 * n + 1)
    (hsol : IsRicciYamabeSoliton I S.ξ lam alpha beta) (hα : alpha ≠ 0) (x : M) :
    2 * (n : ℝ) * alpha + 1 ≠ 0 := by
  intro h0
  have h1 : (1 / alpha) * (n : ℝ) = 0 :=
    etaEinstein_const_mul_dim_eq_zero hKM hdim
      (fun y u v ↦ ricciTensor_eq_of_kappaMu_rys hKM hdim hsol hα y u v) x
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases mul_eq_zero.mp h1 with ha | hnz
  · exact one_div_ne_zero hα ha
  · exact hn0 hnz

/-- **General nonexistence theorem (Section 4)**: no nonempty `(2n + 1)`-dimensional `(k, μ)`-almost
Kenmotsu manifold (`n ≥ 1`) admits *any* Ricci–Yamabe soliton `(g, ξ, λ, α, β)` with potential
vector field `V = ξ` (for any `λ, α, β : ℝ`, proper or improper). -/
theorem not_exists_rys_xi_of_isKappaMuAlmostKenmotsu [Nonempty M]
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuAlmostKenmotsu k μ) {n : ℕ} (hn : 1 ≤ n)
    (hdim : Module.finrank ℝ E = 2 * n + 1) :
    ¬ IsRicciYamabeSoliton I S.ξ lam alpha beta := by
  intro hsol
  obtain ⟨x⟩ := ‹Nonempty M›
  by_cases hα : alpha = 0
  · subst hα
    have h := (isRicciYamabeSoliton_iff.mp hsol).2 x
    have hξ := h (S.ξ x) (S.ξ x)
    rw [lieDerivMetric_ξ_eq_kappaMu hKM, S.η_ξ, S.inner_ξ_ξ] at hξ
    have hc : 2 * lam - beta * (leviCivitaConnection I M).scalarCurvature x = 0 := by linarith
    have htx : Module.finrank ℝ (TangentSpace I x) = 2 * n + 1 := by
      rw [TauCeti.finrank_tangentSpace, hdim]
    have hker : 0 < Module.finrank ℝ (LinearMap.ker (S.η x)) := by
      have hsum := LinearMap.finrank_range_add_finrank_ker (S.η x)
      have hr : Module.finrank ℝ (LinearMap.range (S.η x)) ≤ 1 := by
        simpa only [Module.finrank_self] using Submodule.finrank_le (LinearMap.range (S.η x))
      omega
    have : Nontrivial (LinearMap.ker (S.η x)) := Module.finrank_pos_iff.mp hker
    obtain ⟨⟨u, hu⟩, hu0⟩ := exists_ne (0 : LinearMap.ker (S.η x))
    have hu_ne : u ≠ 0 := fun hz ↦ hu0 (Subtype.ext hz)
    have hu_pos : 0 < inner ℝ u u := real_inner_self_pos.mpr hu_ne
    have hη : S.η x u = 0 := LinearMap.mem_ker.mp hu
    have hu_eq := h u u
    rw [lieDerivMetric_ξ_eq_kappaMu hKM, hη, hc] at hu_eq
    linarith
  · have h1 : (1 / alpha) * (n : ℝ) = 0 :=
      etaEinstein_const_mul_dim_eq_zero hKM hdim
        (fun y u v ↦ ricciTensor_eq_of_kappaMu_rys hKM hdim hsol hα y u v) x
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rcases mul_eq_zero.mp h1 with ha | hnz
    · exact one_div_ne_zero hα ha
    · exact hn0 hnz

end Lemma41AndNonexistence

/-! ### 3. Theorem 4.2 (`Q · P = 0` → Locally Isometric to `ℍ^{2n+1}(-1)`) -/

section Theorem42

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Equation (4.13)** (`main.tex` line 524): expansion of `(Q · P)(u, v) w` using (4.11). -/
theorem endoDeriv13_ricciOperator_projectiveCurvature_eq_of_kappaMu_rys
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1)
    (hsol : IsRicciYamabeSoliton I S.ξ lam alpha beta) (hα : alpha ≠ 0)
    (x : M) (u v w : TangentSpace I x) :
    LinearMap.endoDeriv13 (ricciOperator I x)
        ((leviCivitaConnection I M).projectiveCurvature x) u v w =
      (1 / alpha) •
        (S.η x ((leviCivitaConnection I M).projectiveCurvature x u v w) • S.ξ x -
          S.η x u • (leviCivitaConnection I M).projectiveCurvature x (S.ξ x) v w -
          S.η x v • (leviCivitaConnection I M).projectiveCurvature x u (S.ξ x) w -
          S.η x w • (leviCivitaConnection I M).projectiveCurvature x u v (S.ξ x) +
          (2 * (2 * (n : ℝ) * alpha + 1)) •
            (leviCivitaConnection I M).projectiveCurvature x u v w) := by
  let c : ℝ := -((2 * (n : ℝ) * alpha + 1) / alpha)
  let P := (leviCivitaConnection I M).projectiveCurvature x
  have hQ : ∀ z : TangentSpace I x,
      ricciOperator I x z = c • z + (1 / alpha) • (S.η x z • S.ξ x) :=
    ricciOperator_eq_of_kappaMu_rys hKM hdim hsol hα x
  rw [endoDeriv13_ricciOperator_projectiveCurvature_apply]
  change ricciOperator I x (P u v w) - P (ricciOperator I x u) v w -
    P u (ricciOperator I x v) w - P u v (ricciOperator I x w) = _
  rw [hQ (P u v w), hQ u, hQ v, hQ w]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  have hc : -2 * c = (1 / alpha) * (2 * (2 * (n : ℝ) * alpha + 1)) := by
    dsimp only [c]; ring
  rw [← smul_assoc]
  have hsm : (1 / alpha) • (2 * (2 * (n : ℝ) * alpha + 1)) • P u v w = (-2 * c) • P u v w := by
    rw [smul_smul, ← hc]
  rw [smul_add, smul_sub, smul_sub, smul_sub, hsm]
  module

/-- **Equation (4.14)** (`main.tex` line 528): `P(ξ, v) w = -⟪v, w⟫ ξ - (2n)⁻¹ S(v, w) ξ`. -/
theorem projectiveCurvature_ξ_left_eq
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuAlmostKenmotsu k μ) {n : ℕ} (hn : 1 ≤ n)
    (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) (v w : TangentSpace I x) :
    (leviCivitaConnection I M).projectiveCurvature x (S.ξ x) v w =
      (-(inner ℝ v w) - (2 * (n : ℝ))⁻¹ * (leviCivitaConnection I M).ricciTensor x v w) •
        S.ξ x := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [projectiveCurvature_apply_odd_dim hdim, curvatureTensor_ξ_left_eq_kappaMu hKM,
    hKM.ricciTensor_ξ_left, hdim]
  push_cast
  have hc : (2 * (n : ℝ))⁻¹ * ((2 * (n : ℝ) + 1 - 1) * S.η x w) = S.η x w := by
    field_simp [hn0]; ring
  simp only [smul_sub, sub_smul, smul_smul, neg_smul]
  rw [show (2 * (n : ℝ))⁻¹ * (-(2 * (n : ℝ) + 1 - 1) * S.η x w) = -S.η x w by linarith [hc]]
  module

/-- **Equation (4.15)** (`main.tex` line 531): `P(u, ξ) w = ⟪u, w⟫ ξ + (2n)⁻¹ S(u, w) ξ`. -/
theorem projectiveCurvature_ξ_middle_eq
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuAlmostKenmotsu k μ) {n : ℕ} (hn : 1 ≤ n)
    (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) (u w : TangentSpace I x) :
    (leviCivitaConnection I M).projectiveCurvature x u (S.ξ x) w =
      (inner ℝ u w + (2 * (n : ℝ))⁻¹ * (leviCivitaConnection I M).ricciTensor x u w) •
        S.ξ x := by
  rw [(leviCivitaConnection I M).projectiveCurvature_swap x (S.ξ x) u, LinearMap.neg_apply,
    projectiveCurvature_ξ_left_eq hKM hn hdim, ← neg_smul]
  congr 1
  ring

/-- **Equation (4.16)** (`main.tex` line 534): `P(u, v) ξ = 0`. -/
theorem projectiveCurvature_ξ_right_eq
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuAlmostKenmotsu k μ) {n : ℕ} (hn : 1 ≤ n)
    (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).projectiveCurvature x u v (S.ξ x) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [projectiveCurvature_apply_odd_dim hdim, curvatureTensor_ξ_eq_kappaMu hKM,
    ricciTensor_ξ_eq_kappaMu hKM hdim, ricciTensor_ξ_eq_kappaMu hKM hdim]
  simp only [smul_sub, smul_smul]
  have hc : ∀ c : ℝ, (2 * (n : ℝ))⁻¹ * (-2 * (n : ℝ) * c) = -c := fun c ↦ by
    field_simp [hn0]
  rw [hc (S.η x v), hc (S.η x u)]
  module

/-- **Equation (4.17)** (`main.tex` line 537):
`η(P(u, v) w) = η(v)⟪u, w⟫ - η(u)⟪v, w⟫ - (2n)⁻¹(S(v, w) η(u) - S(u, w) η(v))`. -/
theorem η_projectiveCurvature_eq
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) (u v w : TangentSpace I x) :
    S.η x ((leviCivitaConnection I M).projectiveCurvature x u v w) =
      S.η x v * inner ℝ u w - S.η x u * inner ℝ v w -
        (2 * (n : ℝ))⁻¹ *
          ((leviCivitaConnection I M).ricciTensor x v w * S.η x u -
            (leviCivitaConnection I M).ricciTensor x u w * S.η x v) := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  rw [projectiveCurvature_apply_odd_dim hdim, map_sub, map_smul, map_sub, map_smul, map_smul,
    ← S.inner_ξ_right, hmc.inner_curvatureTensor_eq_neg,
    curvatureTensor_ξ_eq_kappaMu hKM, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_comm w u, real_inner_comm w v]
  simp only [smul_eq_mul]
  ring

/-- Consequence of `(4.13)–(4.17)`: under `Q · P = 0`, `2(2nα + 1) P(u, v) w = 0`. -/
theorem two_mul_n_alpha_add_one_smul_projectiveCurvature_eq_zero
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuAlmostKenmotsu k μ) {n : ℕ} (hn : 1 ≤ n)
    (hdim : Module.finrank ℝ E = 2 * n + 1)
    (hsol : IsRicciYamabeSoliton I S.ξ lam alpha beta) (hα : alpha ≠ 0)
    (x : M) (hQP : LinearMap.endoDeriv13 (ricciOperator I x)
      ((leviCivitaConnection I M).projectiveCurvature x) = 0)
    (u v w : TangentSpace I x) :
    (2 * (2 * (n : ℝ) * alpha + 1)) •
      (leviCivitaConnection I M).projectiveCurvature x u v w = 0 := by
  have h := DFunLike.congr_fun
    (DFunLike.congr_fun (DFunLike.congr_fun hQP u) v) w
  rw [endoDeriv13_ricciOperator_projectiveCurvature_eq_of_kappaMu_rys hKM hdim hsol hα,
    LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply,
    η_projectiveCurvature_eq hKM hdim,
    projectiveCurvature_ξ_left_eq hKM hn hdim,
    projectiveCurvature_ξ_middle_eq hKM hn hdim,
    projectiveCurvature_ξ_right_eq hKM hn hdim] at h
  have h0 := (smul_eq_zero.mp h).resolve_left (one_div_ne_zero hα)
  have hcancel :
      (S.η x v * inner ℝ u w - S.η x u * inner ℝ v w -
          (2 * (n : ℝ))⁻¹ *
            ((leviCivitaConnection I M).ricciTensor x v w * S.η x u -
              (leviCivitaConnection I M).ricciTensor x u w * S.η x v)) • S.ξ x -
        S.η x u • ((-(inner ℝ v w) -
          (2 * (n : ℝ))⁻¹ * (leviCivitaConnection I M).ricciTensor x v w) • S.ξ x) -
        S.η x v • ((inner ℝ u w +
          (2 * (n : ℝ))⁻¹ * (leviCivitaConnection I M).ricciTensor x u w) • S.ξ x) -
        S.η x w • (0 : TangentSpace I x) = 0 := by
    simp only [smul_zero, sub_zero, smul_smul]
    rw [← sub_smul, ← sub_smul]
    convert zero_smul ℝ (S.ξ x) using 2
    ring
  rw [hcancel, zero_add] at h0
  exact h0

/-- **Equations (4.18) and (4.19)** (`main.tex` lines 550–554, unconditional without
`r = -2n(2n + 1)`): under `(g, ξ, λ, α, β)`-RYS (`α ≠ 0`) and `Q · P = 0`, `P = 0` and
`S = -2n g`. -/
theorem projectiveCurvature_eq_zero_and_ricciTensor_eq_of_kappaMu_rys
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuAlmostKenmotsu k μ) {n : ℕ} (hn : 1 ≤ n)
    (hdim : Module.finrank ℝ E = 2 * n + 1)
    (hsol : IsRicciYamabeSoliton I S.ξ lam alpha beta) (hα : alpha ≠ 0)
    (hQP : ∀ y : M, LinearMap.endoDeriv13 (ricciOperator I y)
      ((leviCivitaConnection I M).projectiveCurvature y) = 0)
    (x : M) :
    (leviCivitaConnection I M).projectiveCurvature x = 0 ∧
      ∀ u w : TangentSpace I x,
        (leviCivitaConnection I M).ricciTensor x u w = -(2 * (n : ℝ)) * inner ℝ u w := by
  have h2na := two_mul_n_mul_alpha_add_one_ne_zero_of_kappaMu_rys hKM hn hdim hsol hα x
  have hP0 : (leviCivitaConnection I M).projectiveCurvature x = 0 := by
    ext u v w
    exact (smul_eq_zero.mp (two_mul_n_alpha_add_one_smul_projectiveCurvature_eq_zero
      hKM hn hdim hsol hα x (hQP x) u v w)).resolve_left (mul_ne_zero two_ne_zero h2na)
  refine ⟨hP0, fun u w ↦ ?_⟩
  have h418 : (leviCivitaConnection I M).curvatureTensor x u (S.ξ x) w =
      (2 * (n : ℝ))⁻¹ •
        ((leviCivitaConnection I M).ricciTensor x (S.ξ x) w • u -
          (leviCivitaConnection I M).ricciTensor x u w • S.ξ x) := by
    have h0 := DFunLike.congr_fun
      (DFunLike.congr_fun (DFunLike.congr_fun hP0 u) (S.ξ x)) w
    rw [projectiveCurvature_apply_odd_dim hdim, LinearMap.zero_apply,
      LinearMap.zero_apply, LinearMap.zero_apply, sub_eq_zero] at h0
    exact h0
  rw [(leviCivitaConnection I M).curvatureTensor_antisymm x u (S.ξ x), LinearMap.neg_apply,
    curvatureTensor_ξ_left_eq_kappaMu hKM, hKM.ricciTensor_ξ_left, hdim] at h418
  push_cast at h418
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hη := congrArg (S.η x) h418
  simp only [map_neg, map_add, map_sub, map_smul, S.η_ξ, smul_eq_mul, mul_one] at hη
  field_simp [hn0] at hη
  linarith

/-- **Theorem 4.2** (`main.tex` lines 514–516, unconditional without `r = -2n(2n + 1)`):
if `(g, ξ, λ, α, β)` is a proper Ricci–Yamabe soliton on a `(2n + 1)`-dimensional `(k, μ)`-almost
Kenmotsu manifold (`n ≥ 1`) satisfying `Q · P = 0`, then `M` is locally isometric to
`ℍ^{2n+1}(-1)`. -/
theorem isLocallyIsometricToHypNegOne_of_kappaMu_rys_Q_P_eq_zero
    [I.Boundaryless] {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuAlmostKenmotsu k μ) {n : ℕ} (hn : 1 ≤ n)
    (hdim : Module.finrank ℝ E = 2 * n + 1)
    (hsol : IsRicciYamabeSoliton I S.ξ lam alpha beta)
    (hprop : IsProperRicciYamabeSoliton alpha)
    (hQP : ∀ x : M, LinearMap.endoDeriv13 (ricciOperator I x)
      ((leviCivitaConnection I M).projectiveCurvature x) = 0) :
    IsLocallyIsometricToHypNegOne n I M := by
  have hα : alpha ≠ 0 := (isProperRicciYamabeSoliton_iff alpha).mp hprop |>.1
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hR : ∀ (x : M) (u v w : TangentSpace I x),
      (leviCivitaConnection I M).curvatureTensor x u v w =
        (-1 : ℝ) • (inner ℝ v w • u - inner ℝ u w • v) := fun x u v w ↦ by
    obtain ⟨hP0, hric⟩ := projectiveCurvature_eq_zero_and_ricciTensor_eq_of_kappaMu_rys
      hKM hn hdim hsol hα hQP x
    have h0 := DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hP0 u) v) w
    rw [projectiveCurvature_apply_odd_dim hdim, LinearMap.zero_apply, LinearMap.zero_apply,
      LinearMap.zero_apply, sub_eq_zero, hric v w, hric u w] at h0
    rw [h0]
    simp only [smul_sub, smul_smul]
    have hc : (2 * (n : ℝ))⁻¹ * -(2 * (n : ℝ)) = -1 := by field_simp [hn0]
    rw [← mul_assoc, hc, ← mul_assoc, hc]
  have hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (-1) :=
    CovariantDerivative.hasConstantSectionalCurvature_of_curvatureTensor_eq_smul_inner_sub
      (leviCivitaConnection I M) (isMetricCompatible_leviCivitaConnection I) (-1) hR
  exact isLocallyIsometricToHypNegOne_of_hasConstantSectionalCurvature hdim hK

end Theorem42

/-! ### 4. Theorem 4.3 (`Q · R ≠ 0`) and `ℍ^{2n+1}(-1)` Witness -/

section Theorem43AndWitness

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Equation (4.21)** (`main.tex` line 578): expansion of `(Q · R)(u, v) w` using (4.11). -/
theorem endoDeriv13_ricciOperator_curvatureTensor_eq_of_kappaMu_rys
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1)
    (hsol : IsRicciYamabeSoliton I S.ξ lam alpha beta) (hα : alpha ≠ 0)
    (x : M) (u v w : TangentSpace I x) :
    LinearMap.endoDeriv13 (ricciOperator I x)
        ((leviCivitaConnection I M).curvatureTensor x) u v w =
      (1 / alpha) •
        (S.η x ((leviCivitaConnection I M).curvatureTensor x u v w) • S.ξ x -
          S.η x u • (leviCivitaConnection I M).curvatureTensor x (S.ξ x) v w -
          S.η x v • (leviCivitaConnection I M).curvatureTensor x u (S.ξ x) w -
          S.η x w • (leviCivitaConnection I M).curvatureTensor x u v (S.ξ x) +
          (2 * (2 * (n : ℝ) * alpha + 1)) •
            (leviCivitaConnection I M).curvatureTensor x u v w) := by
  let c : ℝ := -((2 * (n : ℝ) * alpha + 1) / alpha)
  let R := (leviCivitaConnection I M).curvatureTensor x
  have hQ : ∀ z : TangentSpace I x,
      ricciOperator I x z = c • z + (1 / alpha) • (S.η x z • S.ξ x) :=
    ricciOperator_eq_of_kappaMu_rys hKM hdim hsol hα x
  rw [endoDeriv13_ricciOperator_curvatureTensor_apply]
  change ricciOperator I x (R u v w) - R (ricciOperator I x u) v w -
    R u (ricciOperator I x v) w - R u v (ricciOperator I x w) = _
  rw [hQ (R u v w), hQ u, hQ v, hQ w]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  have hc : -2 * c = (1 / alpha) * (2 * (2 * (n : ℝ) * alpha + 1)) := by
    dsimp only [c]; ring
  have hsm : (1 / alpha) • (2 * (2 * (n : ℝ) * alpha + 1)) • R u v w = (-2 * c) • R u v w := by
    rw [smul_smul, ← hc]
  rw [smul_add, smul_sub, smul_sub, smul_sub, hsm]
  module

/-- **Equation (4.22)** (`main.tex` line 582): `η(R(u, v) w) = ⟪u, w⟫ η(v) - ⟪v, w⟫ η(u)`. -/
theorem η_curvatureTensor_eq_kappaMu
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuAlmostKenmotsu k μ) (x : M) (u v w : TangentSpace I x) :
    S.η x ((leviCivitaConnection I M).curvatureTensor x u v w) =
      inner ℝ u w * S.η x v - inner ℝ v w * S.η x u := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  rw [← S.inner_ξ_right, hmc.inner_curvatureTensor_eq_neg, curvatureTensor_ξ_eq_kappaMu hKM,
    inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm w u, real_inner_comm w v]
  ring

/-- **Equation (4.23)** (`main.tex` line 590): under `(g, ξ, λ, α, β)`-RYS (`α ≠ 0`) and
`Q · R = 0`, `R(u, v) ξ = (2nα + 1)⁻¹ (η(u) v - η(v) u)` and
`(2nα + 1) R(u, v) w = η(w) (η(u) v - η(v) u)`. -/
theorem two_mul_n_alpha_add_one_smul_curvatureTensor_eq
    {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuAlmostKenmotsu k μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1)
    (hsol : IsRicciYamabeSoliton I S.ξ lam alpha beta) (hα : alpha ≠ 0)
    (x : M) (hQR : LinearMap.endoDeriv13 (ricciOperator I x)
      ((leviCivitaConnection I M).curvatureTensor x) = 0)
    (u v w : TangentSpace I x) :
    (2 * (n : ℝ) * alpha + 1) • (leviCivitaConnection I M).curvatureTensor x u v w =
      S.η x w • (S.η x u • v - S.η x v • u) := by
  have h := DFunLike.congr_fun
    (DFunLike.congr_fun (DFunLike.congr_fun hQR u) v) w
  rw [endoDeriv13_ricciOperator_curvatureTensor_eq_of_kappaMu_rys hKM hdim hsol hα,
    LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply,
    η_curvatureTensor_eq_kappaMu hKM, curvatureTensor_ξ_left_eq_kappaMu hKM,
    (leviCivitaConnection I M).curvatureTensor_antisymm x u (S.ξ x), LinearMap.neg_apply,
    curvatureTensor_ξ_left_eq_kappaMu hKM, curvatureTensor_ξ_eq_kappaMu hKM] at h
  have h0 := (smul_eq_zero.mp h).resolve_left (one_div_ne_zero hα)
  have h2 : (2 : ℝ) •
      ((2 * (n : ℝ) * alpha + 1) • (leviCivitaConnection I M).curvatureTensor x u v w -
        S.η x w • (S.η x u • v - S.η x v • u)) = 0 := by
    rw [← h0]
    simp only [smul_sub, smul_smul]
    module
  exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- **Theorem 4.3** (`main.tex` lines 568–570, unconditional without `r = -2n(2n + 1)`):
a nonempty `(2n + 1)`-dimensional `(k, μ)`-almost Kenmotsu manifold (`n ≥ 1`) admitting a proper
Ricci–Yamabe soliton `(g, ξ, λ, α, β)` cannot satisfy `Q · R = 0`. -/
theorem not_forall_endoDeriv13_ricciOperator_curvatureTensor_eq_zero_of_kappaMu_rys
    [Nonempty M] {S : AlmostContactMetricStructure I M} {k μ lam alpha beta : ℝ}
    (hKM : S.IsKappaMuAlmostKenmotsu k μ) {n : ℕ} (hn : 1 ≤ n)
    (hdim : Module.finrank ℝ E = 2 * n + 1)
    (hsol : IsRicciYamabeSoliton I S.ξ lam alpha beta)
    (hprop : IsProperRicciYamabeSoliton alpha) :
    ¬ ∀ x : M, LinearMap.endoDeriv13 (ricciOperator I x)
      ((leviCivitaConnection I M).curvatureTensor x) = 0 := by
  intro hQR
  have hα : alpha ≠ 0 := (isProperRicciYamabeSoliton_iff alpha).mp hprop |>.1
  obtain ⟨x⟩ := ‹Nonempty M›
  have htx : Module.finrank ℝ (TangentSpace I x) = 2 * n + 1 := by
    rw [TauCeti.finrank_tangentSpace, hdim]
  have hker : 0 < Module.finrank ℝ (LinearMap.ker (S.η x)) := by
    have hsum := LinearMap.finrank_range_add_finrank_ker (S.η x)
    have hr : Module.finrank ℝ (LinearMap.range (S.η x)) ≤ 1 := by
      simpa only [Module.finrank_self] using Submodule.finrank_le (LinearMap.range (S.η x))
    omega
  have : Nontrivial (LinearMap.ker (S.η x)) := Module.finrank_pos_iff.mp hker
  obtain ⟨⟨u, hu⟩, hu0⟩ := exists_ne (0 : LinearMap.ker (S.η x))
  have hu_ne : u ≠ 0 := fun hz ↦ hu0 (Subtype.ext hz)
  have hηu : S.η x u = 0 := LinearMap.mem_ker.mp hu
  have h423 := two_mul_n_alpha_add_one_smul_curvatureTensor_eq
    hKM hdim hsol hα x (hQR x) u (S.ξ x) (S.ξ x)
  rw [curvatureTensor_ξ_eq_kappaMu hKM, hηu, S.η_ξ] at h423
  simp only [zero_smul, one_smul, zero_sub, smul_neg] at h423
  have h423' : (-(2 * (n : ℝ) * alpha + 1) - (-1 : ℝ)) • u = 0 := by
    rw [sub_smul, neg_smul, neg_one_smul]
    exact sub_eq_zero.mpr h423
  have hcoef : -(2 * (n : ℝ) * alpha + 1) - (-1 : ℝ) = 0 :=
    (smul_eq_zero.mp h423').resolve_right hu_ne
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : 2 * (n : ℝ) * alpha = 0 := by linarith
  rcases mul_eq_zero.mp hmul with h2n | ha
  · rcases mul_eq_zero.mp h2n with h2 | hnz
    · norm_num at h2
    · exact hn0 hnz
  · exact hα ha

end Theorem43AndWitness

section HyperbolicWitness

private abbrev HypVec (m : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin (2 * m + 2)) × ℝ)

private abbrev HypSpace (m : ℕ) : Type :=
  UpperHalfSpace (EuclideanSpace ℝ (Fin (2 * m + 2)))

private lemma finrank_hypVec (m : ℕ) :
    Module.finrank ℝ (HypVec m) = 2 * (m + 1) + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (2 * m + 2)) × ℝ)).finrank_eq,
    Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  omega

private lemma hypSpace_ricciTensor (m : ℕ) (x : HypSpace m)
    (u v : TangentSpace 𝓘(ℝ, HypVec m) x) :
    (leviCivitaConnection 𝓘(ℝ, HypVec m) (HypSpace m)).ricciTensor x u v =
      -(2 * ((m : ℝ) + 1)) * inner ℝ u v := by
  have hdimE : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * m + 2))) = 2 * m + 2 :=
    finrank_euclideanSpace_fin
  rw [UpperHalfSpace.ricciTensor_eq, hdimE]
  push_cast
  ring

private lemma hypSpace_scalarCurvature (m : ℕ) (x : HypSpace m) :
    (leviCivitaConnection 𝓘(ℝ, HypVec m) (HypSpace m)).scalarCurvature x =
      -(2 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 3)) := by
  have hric : (leviCivitaConnection 𝓘(ℝ, HypVec m) (HypSpace m)).ricciTensor x =
      (-(2 * ((m : ℝ) + 1))) • innerₗ (TangentSpace 𝓘(ℝ, HypVec m) x) := by
    ext u v
    simpa using hypSpace_ricciTensor m x u v
  rw [(leviCivitaConnection 𝓘(ℝ, HypVec m)
        (HypSpace m)).scalarCurvature_eq_of_ricciTensor_eq_smul_inner
      x (-(2 * ((m : ℝ) + 1))) hric,
    TauCeti.finrank_tangentSpace, finrank_hypVec m]
  push_cast
  ring

private lemma hypSpace_zero_rys (m : ℕ) (alpha beta : ℝ) :
    IsRicciYamabeSoliton 𝓘(ℝ, HypVec m) (0 : Π x : HypSpace m, TangentSpace 𝓘(ℝ, HypVec m) x)
      (-(((m : ℝ) + 1) * (2 * (m : ℝ) + 3) * beta + 2 * ((m : ℝ) + 1) * alpha)) alpha beta := by
  rw [isRicciYamabeSoliton_iff]
  refine ⟨contMDiff_zeroSection ℝ _, fun x u v ↦ ?_⟩
  rw [lieDerivMetric_zero, zero_apply, zero_apply, zero_add,
    hypSpace_ricciTensor m x u v, hypSpace_scalarCurvature m x]
  ring

private lemma hypSpace_ricciOperator (m : ℕ) (x : HypSpace m)
    (u : TangentSpace 𝓘(ℝ, HypVec m) x) :
    ricciOperator 𝓘(ℝ, HypVec m) x u = -(2 * ((m : ℝ) + 1)) • u := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_ricciOperator, hypSpace_ricciTensor m x u v, real_inner_smul_left]

private lemma hypSpace_projectiveCurvature_eq_zero (m : ℕ) (x : HypSpace m) :
    (leviCivitaConnection 𝓘(ℝ, HypVec m) (HypSpace m)).projectiveCurvature x = 0 := by
  ext u v w
  rw [projectiveCurvature_apply_odd_dim (finrank_hypVec m),
    (UpperHalfSpace.hasConstantSectionalCurvature.hasSectionalCurvatureAt
      x).curvatureTensor_eq_smul_inner_sub (torsion_leviCivitaConnection_eq_zero _),
    hypSpace_ricciTensor m x v w, hypSpace_ricciTensor m x u w,
    LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply]
  have hm0 : ((m : ℝ) + 1) ≠ 0 := by positivity
  simp only [Nat.cast_add, Nat.cast_one, smul_sub, smul_smul]
  have hc : (2 * ((m : ℝ) + 1))⁻¹ * -(2 * ((m : ℝ) + 1)) = -1 := by field_simp [hm0]
  rw [← mul_assoc, hc, ← mul_assoc, hc]
  module

private lemma hypSpace_endoDeriv13_curvatureTensor_ne_zero (m : ℕ) (x : HypSpace m) :
    LinearMap.endoDeriv13 (ricciOperator 𝓘(ℝ, HypVec m) x)
      ((leviCivitaConnection 𝓘(ℝ, HypVec m) (HypSpace m)).curvatureTensor x) ≠ 0 := by
  intro h0
  have htx : Module.finrank ℝ (TangentSpace 𝓘(ℝ, HypVec m) x) = 2 * (m + 1) + 1 := by
    rw [TauCeti.finrank_tangentSpace, finrank_hypVec m]
  let b := (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, HypVec m) x)).reindex (finCongr htx)
  let e0 := b 0
  let e1 := b 1
  have h01 : inner ℝ e0 e1 = 0 := by
    simp [e0, e1]
  have h11 : inner ℝ e1 e1 = 1 := b.inner_eq_one 1
  have hev := DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun h0 e0) e1) e1
  rw [endoDeriv13_ricciOperator_curvatureTensor_apply] at hev
  simp_rw [hypSpace_ricciOperator m x] at hev
  simp only [map_smul, LinearMap.smul_apply, LinearMap.zero_apply] at hev
  have hR : (leviCivitaConnection 𝓘(ℝ, HypVec m) (HypSpace m)).curvatureTensor x e0 e1 e1 =
      -e0 := by
    rw [(UpperHalfSpace.hasConstantSectionalCurvature.hasSectionalCurvatureAt
        x).curvatureTensor_eq_smul_inner_sub (torsion_leviCivitaConnection_eq_zero _),
      h11, h01]
    module
  rw [hR] at hev
  have h4 : (4 * ((m : ℝ) + 1)) • e0 = 0 := by
    rw [← neg_zero, ← hev]; module
  have hcoeff : (4 * ((m : ℝ) + 1)) ≠ 0 := by positivity
  exact b.orthonormal.ne_zero 0 ((smul_eq_zero.mp h4).resolve_left hcoeff)

/-- **Concrete `ℍ^{2m+3}(-1)` witness (Section 4)**: on
`(ℍ^{2m+3}(-1), hyperbolicKenmotsuStructure m)`,
which is `(-1, 0)`-almost Kenmotsu of odd dimension `2 * (m + 1) + 1`, the zero vector field `V = 0`
gives a proper `(α, β)`-Ricci–Yamabe soliton for every `α ∉ {0, 1}` and `β : ℝ` with
`λ = -(m + 1) * (2m + 3) * β - 2(m + 1) α`, satisfying `Q · P = 0` and `Q · R ≠ 0` everywhere,
while no `V = ξ` soliton exists (`not_exists_rys_xi_of_isKappaMuAlmostKenmotsu`). -/
theorem hyperbolicKenmotsuStructure_zero_rys_witness (m : ℕ) (alpha beta : ℝ)
    (hprop : IsProperRicciYamabeSoliton alpha) :
    let E := WithLp 2 (EuclideanSpace ℝ (Fin (2 * m + 2)) × ℝ)
    let J := 𝓘(ℝ, E)
    let H := UpperHalfSpace (EuclideanSpace ℝ (Fin (2 * m + 2)))
    let S := hyperbolicKenmotsuStructure m
    let lam : ℝ := -(((m : ℝ) + 1) * (2 * (m : ℝ) + 3) * beta + 2 * ((m : ℝ) + 1) * alpha)
    (S.IsKappaMuAlmostKenmotsu (-1) 0) ∧
      IsProperRicciYamabeSoliton alpha ∧
      IsRicciYamabeSoliton J (0 : Π x : H, TangentSpace J x) lam alpha beta ∧
      (∀ x : H, LinearMap.endoDeriv13 (ricciOperator J x)
        ((leviCivitaConnection J H).projectiveCurvature x) = 0) ∧
      (∀ x : H, LinearMap.endoDeriv13 (ricciOperator J x)
        ((leviCivitaConnection J H).curvatureTensor x) ≠ 0) ∧
      (∀ lam' alpha' beta' : ℝ, ¬ IsRicciYamabeSoliton J S.ξ lam' alpha' beta') := by
  intro E J H S lam
  have hKM : S.IsKappaMuAlmostKenmotsu (-1) 0 :=
    isKappaMuAlmostKenmotsu_hyperbolicKenmotsuStructure m
  refine ⟨hKM, hprop, hypSpace_zero_rys m alpha beta, fun x ↦ ?_,
    fun x ↦ hypSpace_endoDeriv13_curvatureTensor_ne_zero m x,
    fun lam' alpha' beta' ↦
      not_exists_rys_xi_of_isKappaMuAlmostKenmotsu hKM (by omega : 1 ≤ m + 1) (finrank_hypVec m)⟩
  rw [hypSpace_projectiveCurvature_eq_zero m x, LinearMap.endoDeriv13_zero_right]

end HyperbolicWitness

end Papers.arxiv_2005_02322

end
