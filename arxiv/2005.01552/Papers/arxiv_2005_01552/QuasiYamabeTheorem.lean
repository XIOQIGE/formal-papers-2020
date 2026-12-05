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

public import Papers.arxiv_2005_01552.KappaMuPrime

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Quasi-Yamabe Solitons on `(k, μ)'`-Almost Kenmotsu Manifolds (`arXiv:2005.01552`, Section 3)

This module formalizes Theorem 3.2 (`\label{t3.2}`), equations `(3.1)`–`(3.17)`, and strong
rigidity from Section 3 of Dibakar Dey and Pradip Majhi, *Almost Kenmotsu metric as quasi Yamabe
soliton* (`arXiv:2005.01552`). Remarks 3.3–3.4 and the joint non-vacuity witness on
`(M₅, g₅, S₅)` live in `Papers.arxiv_2005_01552.FlowSymmetry` and
`Papers.arxiv_2005_01552.Remarks`.

1. **Collinearity and equations `(3.1)`–`(3.5)`**: `collinear_eq_eta_smul`,
   `contMDiff_eta_of_collinear`, `eq_3_1`–`eq_3_5`, `collinear_factor_eq_const`, and
   `theorem_3_2_part1`.
2. **Yano commutation calculus `(3.6)`–`(3.17)`, Theorem 3.2, and strong rigidity**:
   `eq_3_6`–`eq_3_17`, `theorem_3_2_part2`, `theorem_3_2_part3`, `lieDerivHPrimeOp_eq_zero`,
   `theorem_3_2`, `eq_zero_of_isQuasiYamabeSoliton_collinear` (forcing `V = 0` and
   `λ = 2 n (k - 2 n) < 0`), and `not_isQuasiYamabeSoliton_of_collinear_ne_zero` (refuting the
   `b ≠ 0` assumption).

## Source correspondence

- `main.tex` (`arXiv:2005.01552`, Section 3):
  - Theorem 3.2 (`\label{t3.2}`), `(3.1)`–`(3.17)`: `eq_3_1`–`eq_3_17`, `theorem_3_2_part1`,
    `theorem_3_2_part2`, `theorem_3_2_part3`, `lieDerivHPrimeOp_eq_zero`, `theorem_3_2`.
  - Strong rigidity and refutation of `b ≠ 0` (`main.tex:170`):
    `eq_zero_of_isQuasiYamabeSoliton_collinear`, `not_isQuasiYamabeSoliton_of_collinear_ne_zero`.
-/

public section

open Bundle CovariantDerivative FiberBundle RiemannianGeometry TauCeti TauCeti.Manifold
  VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2005_01552

/-! ### 1. Collinearity and equations `(3.1)`–`(3.5)` -/

section CollinearAndPart1

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Any vector field `V` pointwise collinear with `ξ` satisfies `V = (fun x ↦ η_x(V x)) • ξ`. -/
theorem collinear_eq_eta_smul (S : AlmostContactMetricStructure I M)
    {V : Π x : M, TangentSpace I x} (hcoll : ∀ x : M, ∃ r : ℝ, V x = r • S.ξ x) :
    V = (fun x ↦ S.η x (V x)) • S.ξ := by
  funext x
  obtain ⟨r, hr⟩ := hcoll x
  rw [Pi.smul_apply', hr, map_smul, S.η_ξ, smul_eq_mul, mul_one]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- For any smooth vector field `V`, the scalar factor `x ↦ η_x(V x)` is smooth. -/
theorem contMDiff_eta_of_collinear (S : AlmostContactMetricStructure I M)
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ S.η x (V x)) :=
  S.contMDiff_η_apply hV

omit [FiniteDimensional ℝ E] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem collinear_factor_eq_eta (S : AlmostContactMetricStructure I M)
    {V : Π x : M, TangentSpace I x} {b : M → ℝ} (hV : V = b • S.ξ) :
    b = fun x ↦ S.η x (V x) := by
  funext x
  have hx : V x = b x • S.ξ x := by rw [hV]; rfl
  rw [hx, map_smul, S.η_ξ, smul_eq_mul, mul_one]

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem contMDiff_of_smul_xi (S : AlmostContactMetricStructure I M)
    {V : Π x : M, TangentSpace I x} (hVs : CMDiff ∞ (T% V)) {b : M → ℝ} (hV : V = b • S.ξ) :
    ContMDiff I 𝓘(ℝ) ∞ b := by
  rw [collinear_factor_eq_eta S hV]
  exact contMDiff_eta_of_collinear S hVs

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem finrank_tangentSpace_eq' {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    (x : M) :
    (Module.finrank ℝ (TangentSpace I x) : ℝ) = 2 * (n : ℝ) + 1 := by
  rw [(tangentSpaceCastModel I x).toLinearEquiv.finrank_eq, hdim]
  push_cast
  ring

private theorem pos_of_hPrimeOp_ne_zero {S : AlmostContactMetricStructure I M}
    (hh' : hPrimeOp S ≠ 0) {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) :
    0 < n := by
  have hex : ∃ (x₀ : M) (u₀ : TangentSpace I x₀), hPrimeOp S x₀ u₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hh' (funext fun x ↦ LinearMap.ext (h x))
  obtain ⟨x₀, u₀, hu₀⟩ := hex
  let v₀ : TangentSpace I x₀ := u₀ - S.η x₀ u₀ • S.ξ x₀
  have hvη : v₀ ∈ LinearMap.ker (S.η x₀) := by simp [v₀]
  have hv0 : (⟨v₀, hvη⟩ : LinearMap.ker (S.η x₀)) ≠ 0 := fun hv ↦ hu₀ <| by
    have hv' : v₀ = 0 := congrArg Subtype.val hv
    have hsub : hPrimeOp S x₀ v₀ = hPrimeOp S x₀ u₀ := by
      simp [v₀, map_sub, map_smul, hPrimeOp_ξ]
    rw [← hsub, hv', map_zero]
  have hker : 0 < Module.finrank ℝ (LinearMap.ker (S.η x₀)) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v₀, hvη⟩, hv0⟩
  have hd := LinearMap.finrank_range_add_finrank_ker (S.η x₀)
  rw [LinearMap.range_eq_top.mpr (fun c ↦ ⟨c • S.ξ x₀, by simp⟩), finrank_top,
    Module.finrank_self, (tangentSpaceCastModel I x₀).toLinearEquiv.finrank_eq, hdim] at hd
  omega

/-- Equation `(3.1)`: for a quasi-Yamabe soliton `(g, V, λ, α)` with `V = b • ξ`,
`(1/2)(𝓛_{b ξ} g)(u, v) = (r - λ) ⟪u, v⟫ + α b² η(u) η(v)`. -/
theorem eq_3_1 (S : AlmostContactMetricStructure I M) {V : Π x : M, TangentSpace I x}
    {lam : ℝ} {alpha : M → ℝ} (hsol : IsQuasiYamabeSoliton I V lam alpha)
    {b : M → ℝ} (hV : V = b • S.ξ) (x : M) (u v : TangentSpace I x) :
    (1 / 2 : ℝ) * lieDerivMetric I (b • S.ξ) x u v =
      ((leviCivitaConnection I M).scalarCurvature x - lam) * inner ℝ u v +
        alpha x * (b x) ^ 2 * (S.η x u * S.η x v) := by
  have h := hsol.soliton_eq x u v
  rw [hV] at h
  have hbx : (b • S.ξ) x = b x • S.ξ x := rfl
  rw [hbx, real_inner_smul_left, real_inner_smul_left, S.inner_ξ_left, S.inner_ξ_left] at h
  rw [h]
  ring

/-- Equation `(3.2)`: on an almost Kenmotsu manifold, for smooth `b : M → ℝ`,
`(𝓛_{b ξ} g)(u, v) = db(u) η(v) + db(v) η(u) + 2 b (⟪u, v⟫ - η(u) η(v) - ⟪φ h u, v⟫)`. -/
theorem eq_3_2 {S : AlmostContactMetricStructure I M} (hak : IsAlmostKenmotsu S)
    {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ) ∞ b) (x : M) (u v : TangentSpace I x) :
    lieDerivMetric I (b • S.ξ) x u v =
      mvfderiv I b x u * S.η x v + mvfderiv I b x v * S.η x u +
        2 * b x * (inner ℝ u v - S.η x u * S.η x v - inner ℝ (S.φ x (hOp S x u)) v) := by
  rw [lieDerivMetric_smul b hb S.ξ S.contMDiff_ξ x u v, S.inner_ξ_left, S.inner_ξ_left,
    lieDerivMetric_apply, hak.leviCivitaConnection_ξ x u, hak.leviCivitaConnection_ξ x v]
  have hsym : inner ℝ u (S.φ x (hOp S x v)) = inner ℝ (S.φ x (hOp S x u)) v := by
    rw [hak.φ_hOp x v, hak.φ_hOp x u, inner_neg_right, inner_neg_left,
      hak.isSymmetric_hPrimeOp x u v]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    S.inner_ξ_left, S.inner_ξ_right, hsym]
  ring

/-- Equation `(3.3)`: contracting `(3.1)` and `(3.2)` over an orthonormal basis yields
`ξ(b) = (r - λ)(2n + 1) + α b² - 2 n b`. -/
theorem eq_3_3 {S : AlmostContactMetricStructure I M} (hak : IsAlmostKenmotsu S)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {alpha : M → ℝ}
    (hsol : IsQuasiYamabeSoliton I V lam alpha) {b : M → ℝ} (hV : V = b • S.ξ)
    (hb : ContMDiff I 𝓘(ℝ) ∞ b) (x : M) :
    mvfderiv I b x (S.ξ x) =
      ((leviCivitaConnection I M).scalarCurvature x - lam) * (2 * (n : ℝ) + 1) +
        alpha x * (b x) ^ 2 - 2 * (n : ℝ) * b x := by
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hsum : ∑ i, (1 / 2 : ℝ) * lieDerivMetric I (b • S.ξ) x (e i) (e i) =
      ∑ i, (((leviCivitaConnection I M).scalarCurvature x - lam) * inner ℝ (e i) (e i) +
        alpha x * (b x) ^ 2 * (S.η x (e i) * S.η x (e i))) :=
    Finset.sum_congr rfl fun i _ ↦ eq_3_1 S hsol hV x (e i) (e i)
  have hη_sq : ∑ i, S.η x (e i) * S.η x (e i) = 1 := by
    calc ∑ i, S.η x (e i) * S.η x (e i)
        = ∑ i, inner ℝ (S.ξ x) (inner ℝ (e i) (S.ξ x) • e i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [real_inner_smul_right, S.inner_ξ_right, S.inner_ξ_left]
      _ = inner ℝ (S.ξ x) (∑ i, inner ℝ (e i) (S.ξ x) • e i) := by rw [inner_sum]
      _ = inner ℝ (S.ξ x) (S.ξ x) := by rw [e.sum_repr']
      _ = 1 := S.inner_ξ_ξ x
  have hcard : (∑ i : Fin (Module.finrank ℝ (TangentSpace I x)), inner ℝ (e i) (e i)) =
      2 * (n : ℝ) + 1 := by
    simp [finrank_tangentSpace_eq' hdim x]
  have hderiv : ∑ i, mvfderiv I b x (e i) * S.η x (e i) = mvfderiv I b x (S.ξ x) := by
    calc ∑ i, mvfderiv I b x (e i) * S.η x (e i)
        = ∑ i, mvfderiv I b x (inner ℝ (e i) (S.ξ x) • e i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [map_smul, smul_eq_mul, S.inner_ξ_right, mul_comm]
      _ = mvfderiv I b x (∑ i, inner ℝ (e i) (S.ξ x) • e i) := by rw [map_sum]
      _ = mvfderiv I b x (S.ξ x) := by rw [e.sum_repr']
  have htr : ∑ i, inner ℝ (S.φ x (hOp S x (e i))) (e i) = 0 := by
    have htr' : ∑ i, inner ℝ (hPrimeOp S x (e i)) (e i) = 0 := by
      have h0 := hak.trace_hOp_comp_φ_eq_zero x
      rw [show (hOp S x).comp (S.φ x) = hPrimeOp S x from
          LinearMap.ext fun w ↦ (hPrimeOp_def S x w).symm,
        LinearMap.trace_eq_sum_inner _ e] at h0
      calc ∑ i, inner ℝ (hPrimeOp S x (e i)) (e i)
          = ∑ i, inner ℝ (e i) (hPrimeOp S x (e i)) :=
            Finset.sum_congr rfl fun i _ ↦ real_inner_comm (e i) (hPrimeOp S x (e i))
        _ = 0 := h0
    calc ∑ i, inner ℝ (S.φ x (hOp S x (e i))) (e i)
        = ∑ i, -inner ℝ (hPrimeOp S x (e i)) (e i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hak.φ_hOp, inner_neg_left]
      _ = 0 := by simp [htr']
  have hL : ∑ i, (1 / 2 : ℝ) * lieDerivMetric I (b • S.ξ) x (e i) (e i) =
      mvfderiv I b x (S.ξ x) + 2 * (n : ℝ) * b x := by
    have hcongr : ∑ i, (1 / 2 : ℝ) * lieDerivMetric I (b • S.ξ) x (e i) (e i) =
        ∑ i, (mvfderiv I b x (e i) * S.η x (e i) +
          b x * (inner ℝ (e i) (e i) - S.η x (e i) * S.η x (e i) -
            inner ℝ (S.φ x (hOp S x (e i))) (e i))) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [eq_3_2 hak hb x (e i) (e i)]; ring
    rw [hcongr, Finset.sum_add_distrib, hderiv, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, hcard, hη_sq, htr]
    ring
  rw [hL, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcard, hη_sq] at hsum
  linarith

/-- Equation `(3.4)`: evaluating `(3.1)` and `(3.2)` on `(ξ, ξ)` yields
`ξ(b) = r - λ + α b²`. -/
theorem eq_3_4 (S : AlmostContactMetricStructure I M) {V : Π x : M, TangentSpace I x}
    {lam : ℝ} {alpha : M → ℝ} (hsol : IsQuasiYamabeSoliton I V lam alpha)
    {b : M → ℝ} (hV : V = b • S.ξ) (hb : ContMDiff I 𝓘(ℝ) ∞ b) (x : M) :
    mvfderiv I b x (S.ξ x) =
      (leviCivitaConnection I M).scalarCurvature x - lam + alpha x * (b x) ^ 2 :=
  hsol.mvfderiv_collinear_self hV hb S.contMDiff_ξ S.inner_ξ_ξ x

/-- Equation `(3.5)`: equating `(3.3)` and `(3.4)` gives `b = r - λ` when `h' ≠ 0`. -/
theorem eq_3_5 {S : AlmostContactMetricStructure I M} (hak : IsAlmostKenmotsu S)
    (hh' : hPrimeOp S ≠ 0) {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {alpha : M → ℝ}
    (hsol : IsQuasiYamabeSoliton I V lam alpha) {b : M → ℝ} (hV : V = b • S.ξ)
    (hb : ContMDiff I 𝓘(ℝ) ∞ b) (x : M) :
    b x = (leviCivitaConnection I M).scalarCurvature x - lam := by
  have hn_pos : 0 < n := pos_of_hPrimeOp_ne_zero hh' hdim
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have h33 := eq_3_3 hak hdim hsol hV hb x
  have h34 := eq_3_4 S hsol hV hb x
  have hmul : 2 * (n : ℝ) * b x =
      2 * (n : ℝ) * ((leviCivitaConnection I M).scalarCurvature x - lam) := by
    linarith
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hn_ne) hmul

/-- The collinear factor `b` is constant and equals `2 n (k - 2 n) - λ`. -/
theorem collinear_factor_eq_const {S : AlmostContactMetricStructure I M} {k mu : ℝ}
    (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {alpha : M → ℝ}
    (hsol : IsQuasiYamabeSoliton I V lam alpha) {b : M → ℝ} (hV : V = b • S.ξ)
    (hb : ContMDiff I 𝓘(ℝ) ∞ b) (x : M) :
    b x = 2 * (n : ℝ) * (k - 2 * (n : ℝ)) - lam := by
  rw [eq_3_5 hkm.isAlmostKenmotsu hh' hdim hsol hV hb x, hkm.scalarCurvature_eq hh' hdim x]

/-- **Theorem 3.2 (1)** (`\label{t3.2}`): `V` is a constant multiple of `ξ`. -/
theorem theorem_3_2_part1 {S : AlmostContactMetricStructure I M} {k mu : ℝ}
    (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {alpha : M → ℝ}
    (hsol : IsQuasiYamabeSoliton I V lam alpha)
    (hcoll : ∀ x : M, ∃ r : ℝ, V x = r • S.ξ x) :
    ∃ c : ℝ, ∀ x : M, V x = c • S.ξ x := by
  refine ⟨2 * (n : ℝ) * (k - 2 * (n : ℝ)) - lam, fun x ↦ ?_⟩
  have hV := collinear_eq_eta_smul S hcoll
  have hb := contMDiff_eta_of_collinear S hsol.contMDiff
  rw [← collinear_factor_eq_const hkm hh' hdim hsol hV hb x]
  exact congrFun hV x

end CollinearAndPart1

/-! ### 2. Equations `(3.6)`–`(3.17)`, Theorem 3.2 (2)–(3), and Strong Rigidity -/

section YanoAndTheorem32

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem b_eq_const_fun {S : AlmostContactMetricStructure I M} {k mu : ℝ}
    (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {alpha : M → ℝ}
    (hsol : IsQuasiYamabeSoliton I V lam alpha) {b : M → ℝ} (hV : V = b • S.ξ) :
    b = fun _ ↦ 2 * (n : ℝ) * (k - 2 * (n : ℝ)) - lam :=
  funext fun x ↦ collinear_factor_eq_const hkm hh' hdim hsol hV
    (contMDiff_of_smul_xi S hsol.contMDiff hV) x

/-- Equation `(3.6)`: `α b² = -(r - λ)` everywhere, without assuming `b ≠ 0` or `α` constant. -/
theorem eq_3_6 {S : AlmostContactMetricStructure I M} {k mu : ℝ}
    (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {alpha : M → ℝ}
    (hsol : IsQuasiYamabeSoliton I V lam alpha) {b : M → ℝ} (hV : V = b • S.ξ) (x : M) :
    alpha x * (b x) ^ 2 = -((leviCivitaConnection I M).scalarCurvature x - lam) := by
  have hb := contMDiff_of_smul_xi S hsol.contMDiff hV
  have h34 := eq_3_4 S hsol hV hb x
  have hbc : b = fun _ ↦ 2 * (n : ℝ) * (k - 2 * (n : ℝ)) - lam :=
    b_eq_const_fun hkm hh' hdim hsol hV
  have hdb : mvfderiv I b x (S.ξ x) = 0 := by
    rw [hbc, mvfderiv_const, zero_apply]
  linarith

/-- Constant-value form of `(3.6)`: `α b² = -(2 n (k - 2 n) - λ)`. -/
theorem eq_3_6_const {S : AlmostContactMetricStructure I M} {k mu : ℝ}
    (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {alpha : M → ℝ}
    (hsol : IsQuasiYamabeSoliton I V lam alpha) {b : M → ℝ} (hV : V = b • S.ξ) (x : M) :
    alpha x * (b x) ^ 2 = -(2 * (n : ℝ) * (k - 2 * (n : ℝ)) - lam) := by
  rw [eq_3_6 hkm hh' hdim hsol hV x, hkm.scalarCurvature_eq hh' hdim x]

/-- Equation `(3.7)`: `(1/2)(𝓛_V g)(u, v) = (r - λ) ⟪u, v⟫ + α b² η(u) η(v)`. -/
theorem eq_3_7 (S : AlmostContactMetricStructure I M)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {alpha : M → ℝ}
    (hsol : IsQuasiYamabeSoliton I V lam alpha) {b : M → ℝ} (hV : V = b • S.ξ)
    (x : M) (u v : TangentSpace I x) :
    (1 / 2 : ℝ) * lieDerivMetric I V x u v =
      ((leviCivitaConnection I M).scalarCurvature x - lam) * inner ℝ u v +
        alpha x * (b x) ^ 2 * (S.η x u * S.η x v) := by
  have h := eq_3_1 S hsol hV x u v
  rwa [← hV] at h

/-- Equation `(3.8)`: covariant derivative of `𝓛_V g`,
`(1/2)(∇_Z (𝓛_V g))(X, Y) = α b² (η(Y)(∇_Z η)X + η(X)(∇_Z η)Y)`. -/
theorem eq_3_8 {S : AlmostContactMetricStructure I M} {k mu : ℝ}
    (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {alpha : M → ℝ}
    (hsol : IsQuasiYamabeSoliton I V lam alpha) {b : M → ℝ} (hV : V = b • S.ξ)
    {X Y Z : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    (1 / 2 : ℝ) *
        (leviCivitaConnection I M).derivBilinearTensor (lieDerivMetric I V) x (X x) (Y x) (Z x) =
      alpha x * (b x) ^ 2 * (S.η x (Y x) * S.covDerivEta Z X x +
        S.η x (X x) * S.covDerivEta Z Y x) := by
  let cov := leviCivitaConnection I M
  let c : ℝ := 2 * (n : ℝ) * (k - 2 * (n : ℝ)) - lam
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hL_eq : ∀ (y : M) (u v : TangentSpace I y),
      lieDerivMetric I V y u v = (2 * c) * inner ℝ u v - (2 * c) * (S.η y u * S.η y v) := by
    intro y u v
    have h7 := eq_3_7 S hsol hV y u v
    rw [hkm.scalarCurvature_eq hh' hdim y, eq_3_6_const hkm hh' hdim hsol hV y] at h7
    linarith
  have hdb := cov.derivBilinearTensor_apply
    (fun _ _ hσ hτ ↦ mdifferentiableAt_lieDerivMetric_apply hsol.contMDiff hσ hτ)
    (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp)) (Z x)
  have hfun : (fun y ↦ lieDerivMetric I V y (X y) (Y y)) =
      (fun y ↦ (2 * c) * inner ℝ (X y) (Y y)) -
        fun y ↦ (2 * c) * (S.η y (X y) * S.η y (Y y)) :=
    funext fun y ↦ hL_eq y (X y) (Y y)
  have hXd : MDiffAt (T% X) x := hX.mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) x := hY.mdifferentiableAt (by simp)
  have hηX : MDiffAt (fun y ↦ S.η y (X y)) x := S.mdifferentiableAt_η_apply hX x
  have hηY : MDiffAt (fun y ↦ S.η y (Y y)) x := S.mdifferentiableAt_η_apply hY x
  have hm1 : MDiffAt (fun y ↦ (2 * c) * inner ℝ (X y) (Y y)) x :=
    mdifferentiableAt_const.mul (mdifferentiableAt_inner hXd hYd)
  have hm2 : MDiffAt (fun y ↦ (2 * c) * (S.η y (X y) * S.η y (Y y))) x :=
    mdifferentiableAt_const.mul (hηX.mul hηY)
  have hd_inn := hmc.mvfderiv_inner_eq Z hXd hYd
  dsimp only at hd_inn
  have hmul : (fun y ↦ S.η y (X y) * S.η y (Y y)) =
      (fun y ↦ S.η y (X y)) * fun y ↦ S.η y (Y y) := rfl
  have hd_eta : mvfderiv I (fun y ↦ S.η y (X y) * S.η y (Y y)) x (Z x) =
      S.η x (X x) * mvfderiv I (fun y ↦ S.η y (Y y)) x (Z x) +
        S.η x (Y x) * mvfderiv I (fun y ↦ S.η y (X y)) x (Z x) := by
    rw [hmul, mvfderiv_mul hηX hηY, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  rw [hfun, mvfderiv_sub hm1 hm2, sub_apply,
    show (fun y ↦ (2 * c) * inner ℝ (X y) (Y y)) = (2 * c) • fun y ↦ inner ℝ (X y) (Y y) from
      rfl,
    show (fun y ↦ (2 * c) * (S.η y (X y) * S.η y (Y y))) =
        (2 * c) • fun y ↦ S.η y (X y) * S.η y (Y y) from rfl,
    TauCeti.mvfderiv_const_smul_field, TauCeti.mvfderiv_const_smul_field, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul, hd_inn, hd_eta, hL_eq x (cov X x (Z x)) (Y x),
    hL_eq x (X x) (cov Y x (Z x))] at hdb
  rw [AlmostContactMetricStructure.covDerivEta_def, AlmostContactMetricStructure.covDerivEta_def,
    eq_3_6_const hkm hh' hdim hsol hV x]
  change (1 / 2 : ℝ) * cov.derivBilinearTensor (lieDerivMetric I V) x (X x) (Y x) (Z x) = _
  rw [hdb]
  ring

/-- Equation `(3.9)`: Yano's metric commutation identity for `∇(𝓛_V g)` and `𝓛_V ∇`. -/
theorem eq_3_9 {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V)) (x : M)
    (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).derivBilinearTensor (lieDerivMetric I V) x u v w =
      inner ℝ (lieDerivConnTensor I V x w u) v + inner ℝ u (lieDerivConnTensor I V x w v) :=
  derivBilinearTensor_lieDerivMetric hV x u v w

/-- Equation `(3.10)`: Yano's Koszul inversion formula for `𝓛_V ∇`. -/
theorem eq_3_10 {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V)) (x : M)
    (u v w : TangentSpace I x) :
    2 * inner ℝ (lieDerivConnTensor I V x u v) w =
      (leviCivitaConnection I M).derivBilinearTensor (lieDerivMetric I V) x v w u +
        (leviCivitaConnection I M).derivBilinearTensor (lieDerivMetric I V) x w u v -
        (leviCivitaConnection I M).derivBilinearTensor (lieDerivMetric I V) x u v w :=
  two_mul_inner_lieDerivConnTensor hV x u v w

/-- Equation `(3.11)`:
`(𝓛_V ∇)(u, v) = 2 α b² (⟪u, v⟫ - η(u) η(v) + ⟪h' u, v⟫) ξ`. -/
theorem eq_3_11 {S : AlmostContactMetricStructure I M} {k mu : ℝ}
    (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {alpha : M → ℝ}
    (hsol : IsQuasiYamabeSoliton I V lam alpha) {b : M → ℝ} (hV : V = b • S.ξ)
    (x : M) (u v : TangentSpace I x) :
    lieDerivConnTensor I V x u v =
      (2 * alpha x * (b x) ^ 2) •
        ((inner ℝ u v - S.η x u * S.η x v + inner ℝ (hPrimeOp S x u) v) • S.ξ x) := by
  apply ext_inner_right ℝ
  intro w
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have h10 := eq_3_10 hsol.contMDiff x (X x) (Y x) (Z x)
  have h8a := eq_3_8 hkm hh' hdim hsol hV (Z := X) hY hZ x
  have h8b := eq_3_8 hkm hh' hdim hsol hV (Z := Y) hZ hX x
  have h8c := eq_3_8 hkm hh' hdim hsol hV (Z := Z) hX hY x
  rw [hkm.isAlmostKenmotsu.covDerivEta_eq X hY x, hkm.isAlmostKenmotsu.covDerivEta_eq X hZ x]
    at h8a
  rw [hkm.isAlmostKenmotsu.covDerivEta_eq Y hZ x, hkm.isAlmostKenmotsu.covDerivEta_eq Y hX x]
    at h8b
  rw [hkm.isAlmostKenmotsu.covDerivEta_eq Z hX x, hkm.isAlmostKenmotsu.covDerivEta_eq Z hY x]
    at h8c
  have hsXY := hkm.isAlmostKenmotsu.isSymmetric_hPrimeOp x (X x) (Y x)
  have hsXZ := hkm.isAlmostKenmotsu.isSymmetric_hPrimeOp x (X x) (Z x)
  have hsYZ := hkm.isAlmostKenmotsu.isSymmetric_hPrimeOp x (Y x) (Z x)
  have hsYX : inner ℝ (hPrimeOp S x (Y x)) (X x) = inner ℝ (X x) (hPrimeOp S x (Y x)) :=
    real_inner_comm (X x) (hPrimeOp S x (Y x))
  have hsZX : inner ℝ (hPrimeOp S x (Z x)) (X x) = inner ℝ (X x) (hPrimeOp S x (Z x)) :=
    real_inner_comm (X x) (hPrimeOp S x (Z x))
  have hsZY : inner ℝ (hPrimeOp S x (Z x)) (Y x) = inner ℝ (Y x) (hPrimeOp S x (Z x)) :=
    real_inner_comm (Y x) (hPrimeOp S x (Z x))
  have hiXY : inner ℝ (Y x) (X x) = inner ℝ (X x) (Y x) := real_inner_comm (X x) (Y x)
  have hiXZ : inner ℝ (Z x) (X x) = inner ℝ (X x) (Z x) := real_inner_comm (X x) (Z x)
  have hiYZ : inner ℝ (Z x) (Y x) = inner ℝ (Y x) (Z x) := real_inner_comm (Y x) (Z x)
  have H8a : (leviCivitaConnection I M).derivBilinearTensor (lieDerivMetric I V) x (Y x) (Z x)
      (X x) = 2 * (alpha x * (b x) ^ 2 * (S.η x (Z x) * (inner ℝ (X x) (Y x) -
        S.η x (X x) * S.η x (Y x) + inner ℝ (hPrimeOp S x (X x)) (Y x)) +
      S.η x (Y x) * (inner ℝ (X x) (Z x) - S.η x (X x) * S.η x (Z x) +
        inner ℝ (hPrimeOp S x (X x)) (Z x)))) := by linarith [h8a]
  have H8b : (leviCivitaConnection I M).derivBilinearTensor (lieDerivMetric I V) x (Z x) (X x)
      (Y x) = 2 * (alpha x * (b x) ^ 2 * (S.η x (X x) * (inner ℝ (Y x) (Z x) -
        S.η x (Y x) * S.η x (Z x) + inner ℝ (hPrimeOp S x (Y x)) (Z x)) +
      S.η x (Z x) * (inner ℝ (Y x) (X x) - S.η x (Y x) * S.η x (X x) +
        inner ℝ (hPrimeOp S x (Y x)) (X x)))) := by linarith [h8b]
  have H8c : (leviCivitaConnection I M).derivBilinearTensor (lieDerivMetric I V) x (X x) (Y x)
      (Z x) = 2 * (alpha x * (b x) ^ 2 * (S.η x (Y x) * (inner ℝ (Z x) (X x) -
        S.η x (Z x) * S.η x (X x) + inner ℝ (hPrimeOp S x (Z x)) (X x)) +
      S.η x (X x) * (inner ℝ (Z x) (Y x) - S.η x (Z x) * S.η x (Y x) +
        inner ℝ (hPrimeOp S x (Z x)) (Y x)))) := by linarith [h8c]
  rw [H8a, H8b, H8c, hiXY, hiXZ, hiYZ, hsXY, hsXZ, hsYZ, hsYX, hsZX, hsZY] at h10
  rw [real_inner_smul_left, real_inner_smul_left, S.inner_ξ_left, hsXY]
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [h10]
  ring

/-- Vanishing of `(𝓛_V ∇)(u, ξ) = 0`. -/
theorem lieDerivConnTensor_ξ_right {S : AlmostContactMetricStructure I M} {k mu : ℝ}
    (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {alpha : M → ℝ}
    (hsol : IsQuasiYamabeSoliton I V lam alpha) {b : M → ℝ} (hV : V = b • S.ξ)
    (x : M) (u : TangentSpace I x) :
    lieDerivConnTensor I V x u (S.ξ x) = 0 := by
  rw [eq_3_11 hkm hh' hdim hsol hV x u (S.ξ x), S.inner_ξ_right, S.η_ξ, mul_one, sub_self,
    zero_add, S.inner_ξ_right, hkm.isAlmostKenmotsu.η_hPrimeOp, zero_smul, smul_zero]

/-- Equation `(3.12)`:
`(∇_Y (𝓛_V ∇))(X, ξ) = -2 α b² (⟪X, Y⟫ - η(X) η(Y) + 2 ⟪h' X, Y⟫ + ⟪h'² X, Y⟫) ξ`. -/
theorem eq_3_12 {S : AlmostContactMetricStructure I M} {k mu : ℝ}
    (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {alpha : M → ℝ}
    (hsol : IsQuasiYamabeSoliton I V lam alpha) {b : M → ℝ} (hV : V = b • S.ξ)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    covDerivLieDerivConn I V Y X S.ξ x =
      (-2 * alpha x * (b x) ^ 2) •
        ((inner ℝ (X x) (Y x) - S.η x (X x) * S.η x (Y x) +
          2 * inner ℝ (hPrimeOp S x (X x)) (Y x) +
          inner ℝ (hPrimeOp S x (hPrimeOp S x (X x))) (Y x)) • S.ξ x) := by
  have hzero : (fun y ↦ lieDerivConnTensor I V y (X y) (S.ξ y)) = 0 :=
    funext fun y ↦ lieDerivConnTensor_ξ_right hkm hh' hdim hsol hV y (X y)
  rw [covDerivLieDerivConn_def, hzero, (leviCivitaConnection I M).zero, Pi.zero_apply,
    zero_apply, lieDerivConnTensor_ξ_right hkm hh' hdim hsol hV, sub_self, zero_sub,
    hkm.isAlmostKenmotsu.leviCivitaConnection_ξ_eq_add_hPrimeOp,
    eq_3_11 hkm hh' hdim hsol hV]
  have hs1 := hkm.isAlmostKenmotsu.isSymmetric_hPrimeOp x (X x) (Y x)
  have hs2 := hkm.isAlmostKenmotsu.isSymmetric_hPrimeOp x (hPrimeOp S x (X x)) (Y x)
  simp only [inner_add_right, inner_sub_right, real_inner_smul_right, S.inner_ξ_right,
    map_add, map_sub, map_smul, S.η_ξ, hkm.isAlmostKenmotsu.η_hPrimeOp, smul_eq_mul, mul_one,
    mul_zero, sub_zero, add_zero]
  rw [← hs1, ← hs2, ← neg_smul, smul_smul, smul_smul]
  congr 1
  ring_nf

/-- Equation `(3.13)`: `(𝓛_V R)(X, ξ) ξ = 0` for any smooth vector field `X`. -/
theorem eq_3_13 {S : AlmostContactMetricStructure I M} {k mu : ℝ}
    (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {alpha : M → ℝ}
    (hsol : IsQuasiYamabeSoliton I V lam alpha)
    (hcoll : ∀ x : M, ∃ r : ℝ, V x = r • S.ξ x)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    lieDerivCurvature I V X S.ξ S.ξ x = 0 := by
  have hV := collinear_eq_eta_smul S hcoll
  have hcurv := lieDerivCurvature_eq_sub_covDerivLieDerivConn (V := V) (X := X) (Y := S.ξ)
    (Z := S.ξ) hsol.contMDiff hX S.contMDiff_ξ S.contMDiff_ξ x
  rw [hcurv, eq_3_12 hkm hh' hdim hsol hV S.ξ X x, eq_3_12 hkm hh' hdim hsol hV X S.ξ x]
  simp only [S.inner_ξ_left, S.inner_ξ_right, S.η_ξ, one_mul, mul_one, sub_self,
    hPrimeOp_ξ, map_zero, inner_zero_left, hkm.isAlmostKenmotsu.η_hPrimeOp, mul_zero, add_zero,
    zero_smul, smul_zero]

private theorem lieDerivMetric_ξ_eq_zero {S : AlmostContactMetricStructure I M} {k mu : ℝ}
    (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {alpha : M → ℝ}
    (hsol : IsQuasiYamabeSoliton I V lam alpha)
    (hcoll : ∀ x : M, ∃ r : ℝ, V x = r • S.ξ x)
    (x : M) (u : TangentSpace I x) :
    lieDerivMetric I V x u (S.ξ x) = 0 := by
  have hV := collinear_eq_eta_smul S hcoll
  have h7 := eq_3_7 S hsol hV x u (S.ξ x)
  rw [S.inner_ξ_right, S.η_ξ, mul_one, eq_3_6 hkm hh' hdim hsol hV x] at h7
  linarith

/-- Equation `(3.14)`: `(𝓛_V η)(X) = ⟪X, [V, ξ]⟫` for any smooth vector field `X`. -/
theorem eq_3_14 {S : AlmostContactMetricStructure I M} {k mu : ℝ}
    (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {alpha : M → ℝ}
    (hsol : IsQuasiYamabeSoliton I V lam alpha)
    (hcoll : ∀ x : M, ∃ r : ℝ, V x = r • S.ξ x)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    lieDerivEta S V X x = inner ℝ (X x) (mlieBracket I V S.ξ x) := by
  rw [lieDerivEta_eq_lieDerivEtaOp S hsol.contMDiff hX x, lieDerivEtaOp_apply,
    lieDerivMetric_ξ_eq_zero hkm hh' hdim hsol hcoll x (X x), zero_add]

private theorem mlieBracket_collinear_xi_eq_zero {S : AlmostContactMetricStructure I M} {k mu : ℝ}
    (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {alpha : M → ℝ}
    (hsol : IsQuasiYamabeSoliton I V lam alpha)
    (hcoll : ∀ x : M, ∃ r : ℝ, V x = r • S.ξ x) (x : M) :
    mlieBracket I V S.ξ x = 0 := by
  obtain ⟨c, hc⟩ := theorem_3_2_part1 hkm hh' hdim hsol hcoll
  have hVc : V = (fun _ : M ↦ c) • S.ξ := funext fun y ↦ hc y
  rw [hVc, mlieBracket_smul_left (mdifferentiableAt_const (c := c))
      (S.mdifferentiableAt_ξ x),
    mvfderiv_const, zero_apply, neg_zero, zero_smul, zero_add, mlieBracket_self, Pi.zero_apply,
    smul_zero]

/-- **Theorem 3.2 (2)** (`\label{t3.2}`): `V` is a strict infinitesimal contact transformation. -/
theorem theorem_3_2_part2 {S : AlmostContactMetricStructure I M} {k mu : ℝ}
    (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {alpha : M → ℝ}
    (hsol : IsQuasiYamabeSoliton I V lam alpha)
    (hcoll : ∀ x : M, ∃ r : ℝ, V x = r • S.ξ x) :
    IsStrictInfinitesimalContactTransformation S V := by
  rw [isStrictInfinitesimalContactTransformation_iff]
  refine ⟨hsol.contMDiff, fun X hX x ↦ ?_⟩
  rw [eq_3_14 hkm hh' hdim hsol hcoll hX x,
    mlieBracket_collinear_xi_eq_zero hkm hh' hdim hsol hcoll x, inner_zero_right]

/-- Equation `(3.15)`: `R(u, ξ) ξ = k (u - η(u) ξ) - 2 h' u` when `h' ≠ 0`. -/
theorem eq_3_15 {S : AlmostContactMetricStructure I M} {k mu : ℝ}
    (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u (S.ξ x) (S.ξ x) =
      k • (u - S.η x u • S.ξ x) - (2 : ℝ) • hPrimeOp S x u := by
  rw [hkm.curvatureTensor_ξ x u (S.ξ x), S.η_ξ, one_smul, hPrimeOp_ξ, smul_zero, sub_zero,
    hkm.mu_eq_neg_two hh']
  module

omit [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem mlieBracket_sub_right' {V X Y : Π y : M, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    mlieBracket I V (X - Y) x = mlieBracket I V X x - mlieBracket I V Y x := by
  rw [sub_eq_add_neg, mlieBracket_add_right (hX.mdifferentiableAt (by simp))
    (hY.neg_section.mdifferentiableAt (by simp)), mlieBracket_neg_right, sub_eq_add_neg]

/-- Equation `(3.16)`: `(𝓛_V R)(X, ξ) ξ = -2 (𝓛_V h') X`. -/
theorem eq_3_16 {S : AlmostContactMetricStructure I M} {k mu : ℝ}
    (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {alpha : M → ℝ}
    (hsol : IsQuasiYamabeSoliton I V lam alpha)
    (hcoll : ∀ x : M, ∃ r : ℝ, V x = r • S.ξ x)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    lieDerivCurvature I V X S.ξ S.ξ x = -(2 : ℝ) • lieDerivHPrime S V X x := by
  have hbrξ : mlieBracket I V S.ξ = 0 :=
    funext (mlieBracket_collinear_xi_eq_zero hkm hh' hdim hsol hcoll)
  have hLη : lieDerivEta S V X x = 0 :=
    ((isStrictInfinitesimalContactTransformation_iff S V).1
      (theorem_3_2_part2 hkm hh' hdim hsol hcoll)).2 hX x
  have hdη : mvfderiv I (fun y ↦ S.η y (X y)) x (V x) = S.η x (mlieBracket I V X x) :=
    sub_eq_zero.mp (by rwa [← lieDerivEta_def])
  have hRfun : (fun y ↦ (leviCivitaConnection I M).curvatureTensor y (X y) (S.ξ y) (S.ξ y)) =
      (fun y ↦ k • (X y - S.η y (X y) • S.ξ y)) -
        fun y ↦ (2 : ℝ) • hPrimeOp S y (X y) :=
    funext fun y ↦ eq_3_15 hkm hh' y (X y)
  have hηX : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ S.η y (X y)) := S.contMDiff_η_apply hX
  have hsmul_ξ : CMDiff ∞ (T% ((fun y ↦ S.η y (X y)) • S.ξ)) := hηX.smul_section S.contMDiff_ξ
  have hsubX : CMDiff ∞ (T% (X - (fun y ↦ S.η y (X y)) • S.ξ)) := hX.sub_section hsmul_ξ
  have hterm1 : CMDiff ∞ (T% fun y ↦ k • (X y - S.η y (X y) • S.ξ y)) :=
    (contMDiff_const (c := k)).smul_section hsubX
  have hterm2 : CMDiff ∞ (T% fun y ↦ (2 : ℝ) • hPrimeOp S y (X y)) :=
    (contMDiff_const (c := (2 : ℝ))).smul_section (contMDiff_hPrimeOp_apply S hX)
  have hbr_η : mlieBracket I V ((fun y ↦ S.η y (X y)) • S.ξ) x =
      S.η x (mlieBracket I V X x) • S.ξ x := by
    rw [mlieBracket_smul_right (S.mdifferentiableAt_η_apply hX x) (S.mdifferentiableAt_ξ x),
      hdη, hbrξ, Pi.zero_apply, smul_zero, add_zero]
  have hbr1 : mlieBracket I V (fun y ↦ k • (X y - S.η y (X y) • S.ξ y)) x =
      k • (mlieBracket I V X x - S.η x (mlieBracket I V X x) • S.ξ x) := by
    change mlieBracket I V (k • (X - (fun y ↦ S.η y (X y)) • S.ξ)) x = _
    rw [mlieBracket_const_smul_right (hsubX.mdifferentiableAt (by simp)),
      mlieBracket_sub_right' hX hsmul_ξ x, hbr_η]
  have hbr2 : mlieBracket I V (fun y ↦ (2 : ℝ) • hPrimeOp S y (X y)) x =
      (2 : ℝ) • mlieBracket I V (fun y ↦ hPrimeOp S y (X y)) x := by
    change mlieBracket I V ((2 : ℝ) • fun y ↦ hPrimeOp S y (X y)) x = _
    exact mlieBracket_const_smul_right ((contMDiff_hPrimeOp_apply S hX).mdifferentiableAt (by simp))
  rw [lieDerivCurvature_def, hRfun, mlieBracket_sub_right' hterm1 hterm2 x,
    hbr1, hbr2]
  simp only [hbrξ, Pi.zero_apply, map_zero, LinearMap.zero_apply, sub_zero,
    eq_3_15 hkm hh' x (mlieBracket I V X x), lieDerivHPrime_def]
  module

/-- Equation `(3.17)`: `(𝓛_V h') X = 0` for any smooth vector field `X`. -/
theorem eq_3_17 {S : AlmostContactMetricStructure I M} {k mu : ℝ}
    (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {alpha : M → ℝ}
    (hsol : IsQuasiYamabeSoliton I V lam alpha)
    (hcoll : ∀ x : M, ∃ r : ℝ, V x = r • S.ξ x)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    lieDerivHPrime S V X x = 0 := by
  have h13 := eq_3_13 hkm hh' hdim hsol hcoll hX x
  rw [eq_3_16 hkm hh' hdim hsol hcoll hX x] at h13
  have h13' : (-(2 : ℝ)) • lieDerivHPrime S V X x = (-(2 : ℝ)) • 0 :=
    h13.trans (smul_zero _).symm
  exact smul_right_injective (TangentSpace I x) (by norm_num : -(2 : ℝ) ≠ 0) h13'

/-- **Theorem 3.2 (3)** (`\label{t3.2}`): `(𝓛_V h') X = 0` for any smooth vector field `X`. -/
theorem theorem_3_2_part3 {S : AlmostContactMetricStructure I M} {k mu : ℝ}
    (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {alpha : M → ℝ}
    (hsol : IsQuasiYamabeSoliton I V lam alpha)
    (hcoll : ∀ x : M, ∃ r : ℝ, V x = r • S.ξ x)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    lieDerivHPrime S V X x = 0 :=
  eq_3_17 hkm hh' hdim hsol hcoll hX x

/-- Pointwise operator form of Theorem 3.2 (3): `(𝓛_V h')_x = 0` at every `x : M`. -/
theorem lieDerivHPrimeOp_eq_zero {S : AlmostContactMetricStructure I M} {k mu : ℝ}
    (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {alpha : M → ℝ}
    (hsol : IsQuasiYamabeSoliton I V lam alpha)
    (hcoll : ∀ x : M, ∃ r : ℝ, V x = r • S.ξ x) (x : M) :
    lieDerivHPrimeOp S V x = 0 := by
  ext u
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  rw [← lieDerivHPrime_eq_lieDerivHPrimeOp S hX x,
    theorem_3_2_part3 hkm hh' hdim hsol hcoll hX x, LinearMap.zero_apply]

/-- **Theorem 3.2** (`\label{t3.2}`): on a `(2n + 1)`-dimensional `(k, μ)'`-almost Kenmotsu
manifold with `h' ≠ 0`, if `(g, V, λ, α)` is a quasi-Yamabe soliton with `V` pointwise
collinear with `ξ`, then: (1) `V` is a constant multiple of `ξ`; (2) `V` is a strict
infinitesimal contact transformation; (3) `(𝓛_V h') X = 0` for every smooth vector field `X`. -/
theorem theorem_3_2 {S : AlmostContactMetricStructure I M} {k mu : ℝ}
    (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {alpha : M → ℝ}
    (hsol : IsQuasiYamabeSoliton I V lam alpha)
    (hcoll : ∀ x : M, ∃ r : ℝ, V x = r • S.ξ x) :
    (∃ c : ℝ, ∀ x : M, V x = c • S.ξ x) ∧
      IsStrictInfinitesimalContactTransformation S V ∧
      ∀ ⦃X : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% X) → ∀ x : M,
        lieDerivHPrime S V X x = 0 :=
  ⟨theorem_3_2_part1 hkm hh' hdim hsol hcoll,
    theorem_3_2_part2 hkm hh' hdim hsol hcoll,
    fun _ hX x ↦ theorem_3_2_part3 hkm hh' hdim hsol hcoll hX x⟩

/-- **Strong rigidity**: comparing `(3.2)` with `(3.7)` forces `c ⟪h' u, v⟫ = 0`, hence
`V = 0` everywhere and `λ = 2 n (k - 2 n) < 0`. -/
theorem eq_zero_of_isQuasiYamabeSoliton_collinear {S : AlmostContactMetricStructure I M} {k mu : ℝ}
    (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {alpha : M → ℝ}
    (hsol : IsQuasiYamabeSoliton I V lam alpha)
    (hcoll : ∀ x : M, ∃ r : ℝ, V x = r • S.ξ x) :
    (∀ x : M, V x = 0) ∧ lam = 2 * (n : ℝ) * (k - 2 * (n : ℝ)) ∧ lam < 0 := by
  let c : ℝ := 2 * (n : ℝ) * (k - 2 * (n : ℝ)) - lam
  have hV := collinear_eq_eta_smul S hcoll
  have hbc := b_eq_const_fun hkm hh' hdim hsol hV
  have hVc : V = (fun _ : M ↦ c) • S.ξ := by rw [hV, hbc]
  have hc_h' : ∀ (x : M) (u v : TangentSpace I x), c * inner ℝ (hPrimeOp S x u) v = 0 := by
    intro x u v
    have h2 := eq_3_2 hkm.isAlmostKenmotsu (contMDiff_const (c := c)) x u v
    simp only [mvfderiv_const, zero_apply, zero_mul, add_zero, zero_add,
      hkm.isAlmostKenmotsu.φ_hOp, inner_neg_left, sub_neg_eq_add] at h2
    have h7 := eq_3_7 S hsol hVc x u v
    rw [hkm.scalarCurvature_eq hh' hdim x, eq_3_6_const hkm hh' hdim hsol hVc x, hVc, h2] at h7
    linarith
  have hex : ∃ (x₀ : M) (u₀ : TangentSpace I x₀), hPrimeOp S x₀ u₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hh' (funext fun x ↦ LinearMap.ext (h x))
  obtain ⟨x₀, u₀, hu₀⟩ := hex
  have hpos : 0 < inner ℝ (hPrimeOp S x₀ u₀) (hPrimeOp S x₀ u₀) := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hu₀)
  have hc0 : c = 0 :=
    (mul_eq_zero.mp (hc_h' x₀ u₀ (hPrimeOp S x₀ u₀))).resolve_right hpos.ne'
  have hV0 : ∀ x : M, V x = 0 := fun x ↦ by
    have hx : V x = c • S.ξ x := by rw [hVc]; rfl
    rw [hx, hc0, zero_smul]
  have hlam : lam = 2 * (n : ℝ) * (k - 2 * (n : ℝ)) := by linarith
  have hn_pos : 0 < n := pos_of_hPrimeOp_ne_zero hh' hdim
  have hk := hkm.k_lt_neg_one hh'
  have hneg : k - 2 * (n : ℝ) < 0 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    linarith
  have hn_real : (0 : ℝ) < 2 * (n : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    linarith
  exact ⟨hV0, hlam, hlam.symm ▸ mul_neg_of_pos_of_neg hn_real hneg⟩

/-- **Refutation of the `b ≠ 0` assumption (`main.tex:170`)**: no quasi-Yamabe soliton on
a `(k, μ)'`-almost Kenmotsu manifold with `h' ≠ 0` can have a soliton field `V` pointwise
collinear with `ξ` and nonvanishing at any point. -/
theorem not_isQuasiYamabeSoliton_of_collinear_ne_zero {S : AlmostContactMetricStructure I M}
    {k mu : ℝ} (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} (lam : ℝ) (alpha : M → ℝ)
    (hcoll : ∀ x : M, ∃ r : ℝ, V x = r • S.ξ x) (hne : ∃ x₀ : M, V x₀ ≠ 0) :
    ¬ IsQuasiYamabeSoliton I V lam alpha := by
  intro hsol
  obtain ⟨x₀, hx₀⟩ := hne
  exact hx₀ ((eq_zero_of_isQuasiYamabeSoliton_collinear hkm hh' hdim hsol hcoll).1 x₀)

end YanoAndTheorem32

end Papers.arxiv_2005_01552
