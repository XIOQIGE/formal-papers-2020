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

public import PaperLib.Geometry.Contact.AlmostKenmotsuNullity
public import PaperLib.Geometry.DifferentialGeometry.RicciYamabeSoliton
public import PaperLib.Geometry.Riemannian.Pseudosymmetry
public import PaperLib.Geometry.Riemannian.SpaceForm
public import TauCeti.Geometry.Manifold.Flow.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Definitions, Preliminaries, and Model-Space Bridges for `arXiv:2005.02322`

Formalizes the definitions, soliton regimes, Lie-derivative operators on endomorphism fields and
`1`-forms, eigenspaces of `h'`, local isometry predicates to the hyperbolic model
`ℍ^{2n+1}(-1)` and the Riemannian product `ℍ^{n+1}(-4) × ℝ^n`, and Section 1–2 preliminary
identities from Dibakar Dey, *"Almost Kenmotsu metric as Ricci-Yamabe soliton"*
(`arXiv:2005.02322`), under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2005.02322».IsExpandingRYS`, `IsSteadyRYS`, `IsShrinkingRYS`: expanding (`λ < 0`),
  steady (`λ = 0`), and shrinking (`0 < λ`) soliton regime predicates for the minus-convention
  soliton equation `𝓛_V g + 2α S = (2λ - β r) g` (Section 1, p. 2).
- `Papers.«arxiv-2005.02322».contactDist`, `hPrimeEigenspace`: the horizontal distribution
  `𝓓 = ker η = im φ` and the pointwise `δ`-eigenspace `[δ]' = 𝓓 ∩ ker(h' - δ id)` of `h'`
  (Sections 2–3, pp. 3–4).
- `Papers.«arxiv-2005.02322».lieDerivEndo`, `lieDerivOneForm`: Lie derivatives `(𝓛_V T) X` of a
  `(1, 1)`-tensor field and `(𝓛_V η) X` of a `1`-form along a vector field `V`.
- `Papers.«arxiv-2005.02322».IsInfinitesimalContactTransformation`,
  `IsStrictInfinitesimalContactTransformation`, `IsPointwiseCollinear`, `IsFlowSymmetricEndo`:
  Definition 3.6, pointwise collinearity for Theorem 3.5, and local flow symmetry for Remark 3.8.
- `Papers.«arxiv-2005.02322».HypNegOneModel`, `HypNegFourModel`, `HypNegFourProdEuclideanModel`,
  `IsLocallyIsometricToHypNegOne`, `IsLocallyIsometricToHypNegFourProdEuclidean`: canonical
  model spaces `ℍ^{2n+1}(-1)` and `ℍ^{n+1}(-4) × ℝ^n` and open-neighborhood local Riemannian
  isometry predicates for Theorems 3.3, 3.5, and 4.2.
- Preliminary Section 2 identities (2.1)–(2.10) on canonical `AlmostContactMetricStructure`
  carriers.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TopologicalSpace VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold TauCeti Topology

noncomputable section

namespace Papers.arxiv_2005_02322

/-! ### 1. Section 1 Soliton Regimes and Flow/Soliton Bridges -/

/-- A Ricci–Yamabe soliton `(g, V, λ, α, β)` (in the paper's convention
`𝓛_V g + 2α S = (2λ - β r) g`) is **expanding** if `λ < 0` (`main.tex` lines 97, 126). -/
def IsExpandingRYS (lam : ℝ) : Prop := lam < 0

/-- Unfolding lemma for `IsExpandingRYS`. -/
theorem isExpandingRYS_def (lam : ℝ) : IsExpandingRYS lam ↔ lam < 0 := Iff.rfl

/-- Simp characterization of `IsExpandingRYS`. -/
@[simp] theorem isExpandingRYS_iff (lam : ℝ) : IsExpandingRYS lam ↔ lam < 0 := Iff.rfl

/-- A Ricci–Yamabe soliton `(g, V, λ, α, β)` is **steady** if `λ = 0`
(`main.tex` lines 97, 126). -/
def IsSteadyRYS (lam : ℝ) : Prop := lam = 0

/-- Unfolding lemma for `IsSteadyRYS`. -/
theorem isSteadyRYS_def (lam : ℝ) : IsSteadyRYS lam ↔ lam = 0 := Iff.rfl

/-- Simp characterization of `IsSteadyRYS`. -/
@[simp] theorem isSteadyRYS_iff (lam : ℝ) : IsSteadyRYS lam ↔ lam = 0 := Iff.rfl

/-- A Ricci–Yamabe soliton `(g, V, λ, α, β)` is **shrinking** if `0 < λ`
(`main.tex` lines 97, 126). -/
def IsShrinkingRYS (lam : ℝ) : Prop := 0 < lam

/-- Unfolding lemma for `IsShrinkingRYS`. -/
theorem isShrinkingRYS_def (lam : ℝ) : IsShrinkingRYS lam ↔ 0 < lam := Iff.rfl

/-- Simp characterization of `IsShrinkingRYS`. -/
@[simp] theorem isShrinkingRYS_iff (lam : ℝ) : IsShrinkingRYS lam ↔ 0 < lam := Iff.rfl

section Section1Bridges

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- In dimension `2`, every symmetric Ricci tensor on an Einstein-automatic surface satisfies
`S = (r / 2) g`, so Ricci flow and Yamabe flow coincide (`main.tex` line 93): for any smooth
metric flow family `g` on a manifold whose instantaneous Ricci tensor satisfies
`Ric = (Scal / 2) g`, `IsRicciFlowFamily` and `IsYamabeFlowFamily` are equivalent. -/
theorem isRicciFlowFamily_iff_isYamabeFlowFamily_of_ricci_eq_half_scalar
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} {s : Set ℝ}
    (hsurf : ∀ t ∈ s, ∀ (x : M) (u v : TangentSpace I x),
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
         Bundle.instIsContMDiffRiemannianBundle (g t)
       (leviCivitaConnection I M).ricciTensor x u v) =
        ((g t).scalarCurvature x / 2) * (g t).inner x u v) :
    IsRicciFlowFamily g s ↔ IsYamabeFlowFamily g s := by
  simp only [isRicciFlowFamily_iff, isYamabeFlowFamily_iff]
  refine ⟨fun h t ht x u v ↦ ?_, fun h t ht x u v ↦ ?_⟩
  · have hric := hsurf t ht x u v
    have hgt := h t ht x u v
    convert hgt using 1
    linarith
  · have hric := hsurf t ht x u v
    have hgt := h t ht x u v
    convert hgt using 1
    linarith

variable
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Equation (1.1) ↔ Equation (1.2) (`main.tex` lines 113–124): for any smooth function
`f : M → ℝ`, `(g, ∇f, λ, α, β)` is a Ricci–Yamabe soliton if and only if `(g, f, λ, α, β)` is a
gradient Ricci–Yamabe soliton `∇²f + α S = (λ - (1/2) β r) g`. -/
theorem grys_iff_rys_mgradient {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {lam alpha beta : ℝ} :
    IsGradientRicciYamabeSoliton I f lam alpha beta ↔
      IsRicciYamabeSoliton I (mgradient I f) lam alpha beta :=
  isGradientRicciYamabeSoliton_iff_isRicciYamabeSoliton_mgradient hf

/-- Section 1 classification bullet 1 (`main.tex` line 128): at `(α, β) = (1, 0)`, an
`(α, β)`-Ricci–Yamabe soliton is a Ricci soliton `𝓛_V g + 2 S = 2λ g`. -/
theorem rys_one_zero_iff {V : Π x : M, TangentSpace I x} {lam : ℝ} :
    IsRicciYamabeSoliton I V lam 1 0 ↔ IsRicciSoliton I V lam :=
  isRicciYamabeSoliton_one_zero_iff

/-- Section 1 classification bullet 2 (`main.tex` line 129): at `(α, β) = (0, 1)`, an
`(α, β)`-Ricci–Yamabe soliton is `IsYamabeSoliton` (and at `(α, β) = (0, 2)` matches
`(1/2) 𝓛_V g = (λ - r) g`, `isRicciYamabeSoliton_zero_two_iff`). -/
theorem rys_zero_one_iff {V : Π x : M, TangentSpace I x} {lam : ℝ} :
    IsRicciYamabeSoliton I V lam 0 1 ↔ IsYamabeSoliton I V lam :=
  isRicciYamabeSoliton_zero_one_iff

/-- Section 1 classification bullet 3 (`main.tex` line 130): at `(α, β) = (1, -1)`, an
`(α, β)`-Ricci–Yamabe soliton is an Einstein soliton. -/
theorem rys_one_neg_one_iff {V : Π x : M, TangentSpace I x} {lam : ℝ} :
    IsRicciYamabeSoliton I V lam 1 (-1) ↔ IsEinsteinSoliton I V lam :=
  isRicciYamabeSoliton_one_neg_one_iff

/-- Section 1 classification bullet 4 (`main.tex` line 131): at `(α, β) = (1, -2ρ)`, an
`(α, β)`-Ricci–Yamabe soliton is a `ρ`-Einstein soliton. -/
theorem rys_one_neg_two_rho_iff {V : Π x : M, TangentSpace I x} {lam rho : ℝ} :
    IsRicciYamabeSoliton I V lam 1 (-2 * rho) ↔ IsRhoEinsteinSoliton I V lam rho :=
  isRicciYamabeSoliton_one_neg_two_mul_iff

end Section1Bridges

/-! ### 2. Contact Distribution, `h'`-Eigenspaces, and Section 2 Identities -/

section ContactAndEigenspaces

section BasicDist

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The horizontal contact distribution `𝓓_x = ker(η_x)` orthogonal to `ξ_x`
(`main.tex` line 157). -/
@[expose] def contactDist (S : AlmostContactMetricStructure I M) (x : M) :
    Submodule ℝ (TangentSpace I x) :=
  LinearMap.ker (S.η x)

/-- Unfolding lemma for `contactDist`. -/
theorem contactDist_def (S : AlmostContactMetricStructure I M) (x : M) :
    contactDist S x = LinearMap.ker (S.η x) := rfl

/-- Membership in `contactDist S x` is `S.η x u = 0`. -/
@[simp]
theorem mem_contactDist (S : AlmostContactMetricStructure I M) (x : M) (u : TangentSpace I x) :
    u ∈ contactDist S x ↔ S.η x u = 0 := Iff.rfl

/-- Section 2 identity `𝓓 = ker(η) = im(φ)` (`main.tex` line 157). -/
theorem contactDist_eq_range_φ (S : AlmostContactMetricStructure I M) (x : M) :
    contactDist S x = LinearMap.range (S.φ x) := by
  ext u
  simp only [mem_contactDist, LinearMap.mem_range]
  constructor
  · intro hu
    refine ⟨-S.φ x u, ?_⟩
    rw [map_neg, S.φ_apply_φ, hu, zero_smul, add_zero, neg_neg]
  · rintro ⟨v, rfl⟩
    exact S.η_φ x v

/-- Integrability of `𝓓 = ker η` on an almost Kenmotsu manifold (`main.tex` line 157):
if `X, Y` are smooth sections of `𝓓`, their Lie bracket `[X, Y]` also lies in `𝓓`. -/
theorem mlieBracket_mem_contactDist_of_isAlmostKenmotsu
    {S : AlmostContactMetricStructure I M} (hAK : S.IsAlmostKenmotsu)
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hXD : ∀ x : M, X x ∈ contactDist S x) (hYD : ∀ x : M, Y x ∈ contactDist S x) (x : M) :
    mlieBracket I X Y x ∈ contactDist S x := by
  rw [mem_contactDist]
  have hd : S.extDerivEta X Y x = 0 := hAK.1 hX hY x
  have hηX : (fun y ↦ S.η y (X y)) = fun _ ↦ (0 : ℝ) := funext fun y ↦ hXD y
  have hηY : (fun y ↦ S.η y (Y y)) = fun _ ↦ (0 : ℝ) := funext fun y ↦ hYD y
  rw [AlmostContactMetricStructure.extDerivEta_def, AlmostContactMetricStructure.twoDEta_def,
    hηX, hηY] at hd
  simp only [mvfderiv_const, zero_apply, sub_zero, zero_sub] at hd
  linarith

end BasicDist

section EigenspaceDefs

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The `δ`-eigenspace `[δ]'_x = {u ∈ 𝓓_x | h'_x(u) = δ u}` of `h'` restricted to the horizontal
distribution `𝓓_x = ker(η_x)` (`main.tex` line 189). For `δ ≠ 0` on an almost Kenmotsu manifold,
`h' u = δ u` automatically implies `η(u) = 0`; intersecting with `contactDist` makes `[δ]'`
well-defined inside `𝓓` for all `δ : ℝ`. -/
@[expose] def hPrimeEigenspace (S : AlmostContactMetricStructure I M) (δ : ℝ) (x : M) :
    Submodule ℝ (TangentSpace I x) :=
  contactDist S x ⊓ LinearMap.ker (S.hPrime x - δ • LinearMap.id)

/-- Unfolding lemma for `hPrimeEigenspace`. -/
theorem hPrimeEigenspace_def (S : AlmostContactMetricStructure I M) (δ : ℝ) (x : M) :
    hPrimeEigenspace S δ x =
      contactDist S x ⊓ LinearMap.ker (S.hPrime x - δ • LinearMap.id) := rfl

/-- Membership characterization for `hPrimeEigenspace`: `u ∈ [δ]'_x ↔ η(u) = 0 ∧ h'(u) = δ • u`. -/
@[simp]
theorem mem_hPrimeEigenspace (S : AlmostContactMetricStructure I M) (δ : ℝ) (x : M)
    (u : TangentSpace I x) :
    u ∈ hPrimeEigenspace S δ x ↔ S.η x u = 0 ∧ S.hPrime x u = δ • u := by
  simp only [hPrimeEigenspace_def, Submodule.mem_inf, mem_contactDist, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]

end EigenspaceDefs

section PrelimTheorems

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- On an almost Kenmotsu manifold with `δ ≠ 0`, `u ∈ [δ]'_x` iff `h'(u) = δ • u`. -/
theorem mem_hPrimeEigenspace_iff_of_ne_zero {S : AlmostContactMetricStructure I M}
    (hAK : S.IsAlmostKenmotsu) {δ : ℝ} (hδ : δ ≠ 0) (x : M) (u : TangentSpace I x) :
    u ∈ hPrimeEigenspace S δ x ↔ S.hPrime x u = δ • u := by
  rw [mem_hPrimeEigenspace]
  refine ⟨And.right, fun hu ↦ ⟨?_, hu⟩⟩
  have hη : S.η x (S.hPrime x u) = 0 := hAK.η_hPrime x u
  rw [hu, map_smul, smul_eq_mul, mul_eq_zero] at hη
  exact hη.resolve_left hδ

/-- For `u ∈ [δ]'_x` on an almost Kenmotsu manifold, `φ u ∈ [-δ]'_x` (`main.tex` line 304). -/
theorem φ_mem_hPrimeEigenspace_neg {S : AlmostContactMetricStructure I M}
    (hAK : S.IsAlmostKenmotsu) {δ : ℝ} {x : M} {u : TangentSpace I x}
    (hu : u ∈ hPrimeEigenspace S δ x) :
    S.φ x u ∈ hPrimeEigenspace S (-δ) x := by
  rw [mem_hPrimeEigenspace] at hu ⊢
  refine ⟨S.η_φ x u, ?_⟩
  rw [hAK.hPrime_φ_eq_neg_φ_hPrime, hu.2, map_smul, neg_smul]

/-- Section 2 identity (2.4) (`main.tex` line 160): on an almost Kenmotsu manifold,
`h ξ = 0`, `l ξ = 0`, `tr(h) = 0`, `tr(h') = 0`, and `h φ + φ h = 0`. -/
theorem almostKenmotsu_prelim_2_4 {S : AlmostContactMetricStructure I M}
    (hAK : S.IsAlmostKenmotsu) (x : M) :
    S.hOp x (S.ξ x) = 0 ∧
      S.jacobiOp x (S.ξ x) = 0 ∧
      LinearMap.trace ℝ (TangentSpace I x) (S.hOp x) = 0 ∧
      LinearMap.trace ℝ (TangentSpace I x) (S.hPrime x) = 0 ∧
      ∀ u : TangentSpace I x, S.hOp x (S.φ x u) + S.φ x (S.hOp x u) = 0 :=
  ⟨hAK.hOp_ξ x, S.jacobiOp_ξ x, hAK.trace_hOp x, hAK.trace_hPrime x,
    fun u ↦ by rw [hAK.hOp_φ x u, neg_add_cancel]⟩

/-- Section 2 identity (2.5) (`main.tex` line 163):
`∇_u ξ = u - η(u) ξ - φ(h u)` (`= u - η(u) ξ + h' u`) and `∇_ξ ξ = 0`. -/
theorem almostKenmotsu_prelim_2_5 {S : AlmostContactMetricStructure I M}
    (hAK : S.IsAlmostKenmotsu) (x : M) (u : TangentSpace I x) :
    leviCivitaConnection I M S.ξ x u = u - S.η x u • S.ξ x - S.φ x (S.hOp x u) ∧
      leviCivitaConnection I M S.ξ x (S.ξ x) = 0 :=
  ⟨hAK.covDeriv_ξ_eq x u, hAK.covDeriv_ξ_ξ x⟩

/-- Section 2 identity (2.6) (`main.tex` line 166): `φ(l(φ u)) - l(u) = 2(h²(u) - φ²(u))`. -/
theorem almostKenmotsu_prelim_2_6 {S : AlmostContactMetricStructure I M}
    (hAK : S.IsAlmostKenmotsu) (x : M) (u : TangentSpace I x) :
    S.φ x (S.jacobiOp x (S.φ x u)) - S.jacobiOp x u =
      (2 : ℝ) • (S.hOp x (S.hOp x u) - S.φ x (S.φ x u)) :=
  hAK.φ_jacobiOp_φ_sub_jacobiOp x u

/-- Section 2 identity (2.7) (`main.tex` line 169):
`R(u, v) ξ = η(u)(v - φ h v) - η(v)(u - φ h u) + (∇_v (φ h)) u - (∇_u (φ h)) v`
(and its `h'`-form with `φ h = -h'`). -/
theorem almostKenmotsu_prelim_2_7 {S : AlmostContactMetricStructure I M}
    (hAK : S.IsAlmostKenmotsu) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (S.ξ x) =
      S.η x u • (v + S.hPrime x v) - S.η x v • (u + S.hPrime x u) +
        covDerivEndo S.hPrime x u v - covDerivEndo S.hPrime x v u :=
  hAK.curvatureTensor_ξ_hPrime x u v

/-- Section 2 identity (2.8) (`main.tex` line 173): on a `(k, μ)'`-almost Kenmotsu manifold,
`(h = 0 ↔ h' = 0)` and `(h')² u = (k + 1) φ² u` (equivalently `h² u = (k + 1) φ² u`). -/
theorem almostKenmotsu_prelim_2_8 {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (x : M) :
    (S.hOp x = 0 ↔ S.hPrime x = 0) ∧
      (∀ u : TangentSpace I x, S.hPrime x (S.hPrime x u) = (k + 1) • S.φ x (S.φ x u)) ∧
      (∀ u : TangentSpace I x, S.hOp x (S.hOp x u) = (k + 1) • S.φ x (S.φ x u)) :=
  ⟨hKM.isAlmostKenmotsu.hOp_eq_zero_iff_hPrime_eq_zero x, hKM.hPrime_sq_eq x, hKM.hOp_sq_eq x⟩

end PrelimTheorems

end ContactAndEigenspaces

/-! ### 3. Lie Derivatives of `(1, 1)`-Tensors & `1`-Forms, Contact Transformations, and Flow -/

section LieDerivativesAndContactTransformations

section LieDerivEndoDefs

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Pointwise Lie derivative `(𝓛_V T)_x(u)` of a `(1, 1)`-tensor field `T` along a vector field
`V`, defined intrinsically via the Levi-Civita connection by
`(𝓛_V T) u = (∇_V T) u - (∇_{T u} V) + T(∇_u V)` (which equals `[V, T X] - T[V, X]` on smooth
vector fields `V, X` by torsion-freeness). -/
@[expose] def lieDerivEndo (V : Π x : M, TangentSpace I x)
    (T : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (x : M) (u : TangentSpace I x) : TangentSpace I x :=
  covDerivEndo T x (V x) u - leviCivitaConnection I M V x (T x u) +
    T x (leviCivitaConnection I M V x u)

/-- Unfolding lemma for `lieDerivEndo`. -/
theorem lieDerivEndo_def (V : Π x : M, TangentSpace I x)
    (T : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (x : M) (u : TangentSpace I x) :
    lieDerivEndo V T x u =
      covDerivEndo T x (V x) u - leviCivitaConnection I M V x (T x u) +
        T x (leviCivitaConnection I M V x u) := rfl

/-- Linearity of `lieDerivEndo V T x` in `u`: addition. -/
theorem lieDerivEndo_add (V : Π x : M, TangentSpace I x)
    (T : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (x : M) (u v : TangentSpace I x) :
    lieDerivEndo V T x (u + v) = lieDerivEndo V T x u + lieDerivEndo V T x v := by
  simp only [lieDerivEndo_def, map_add]
  abel

/-- Linearity of `lieDerivEndo V T x` in `u`: scalar multiplication. -/
theorem lieDerivEndo_smul (V : Π x : M, TangentSpace I x)
    (T : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (x : M) (c : ℝ) (u : TangentSpace I x) :
    lieDerivEndo V T x (c • u) = c • lieDerivEndo V T x u := by
  simp only [lieDerivEndo_def, map_smul, smul_sub, smul_add]

/-- `lieDerivEndo V T x 0 = 0`. -/
@[simp]
theorem lieDerivEndo_zero (V : Π x : M, TangentSpace I x)
    (T : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (x : M) :
    lieDerivEndo V T x 0 = 0 := by
  simpa using lieDerivEndo_smul V T x 0 0

/-- Bracket formula `(𝓛_V T)(X x) = [V, T X]_x - T_x([V, X]_x)` on smooth vector fields `V, X`. -/
theorem lieDerivEndo_eq_mlieBracket [T2Space M] {V X : Π x : M, TangentSpace I x}
    {T : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hT : ∀ ⦃Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% Y) → CMDiff ∞ (T% fun x ↦ T x (Y x)))
    (hV : CMDiff ∞ (T% V)) (hX : CMDiff ∞ (T% X)) (x : M) :
    lieDerivEndo V T x (X x) =
      mlieBracket I V (fun y ↦ T y (X y)) x - T x (mlieBracket I V X x) := by
  have hVd : MDiffAt (T% V) x := hV.contMDiffAt.mdifferentiableAt (by simp)
  have hXd : MDiffAt (T% X) x := hX.contMDiffAt.mdifferentiableAt (by simp)
  have hTXd : MDiffAt (T% fun y ↦ T y (X y)) x := (hT hX).contMDiffAt.mdifferentiableAt (by simp)
  have htf1 := ((leviCivitaConnection I M).torsion_eq_zero_iff.mp
    (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).torsion) hVd hTXd
  have htf2 := ((leviCivitaConnection I M).torsion_eq_zero_iff.mp
    (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).torsion) hVd hXd
  rw [lieDerivEndo_def, covDerivEndo_apply hT hXd (V x), ← htf1, ← htf2]
  simp only [map_sub]
  abel

end LieDerivEndoDefs

section OneFormsAndCollinearity

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Lie derivative `(𝓛_V θ)_x(X_x) = V_x(θ(X)) - θ_x([V, X]_x)` of a `1`-form `θ` along `V`
evaluated on a vector field `X`. -/
@[expose] def lieDerivOneForm (V : Π x : M, TangentSpace I x)
    (θ : ∀ x : M, TangentSpace I x →ₗ[ℝ] ℝ)
    (X : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  mvfderiv I (fun y ↦ θ y (X y)) x (V x) - θ x (mlieBracket I V X x)

/-- Unfolding lemma for `lieDerivOneForm`. -/
theorem lieDerivOneForm_def (V : Π x : M, TangentSpace I x)
    (θ : ∀ x : M, TangentSpace I x →ₗ[ℝ] ℝ)
    (X : Π x : M, TangentSpace I x) (x : M) :
    lieDerivOneForm V θ X x =
      mvfderiv I (fun y ↦ θ y (X y)) x (V x) - θ x (mlieBracket I V X x) := rfl

/-- Pointwise collinearity of two vector fields `V` and `W` (`main.tex` lines 334, 399):
at every point `x : M`, `V x` is a scalar multiple of `W x`. -/
def IsPointwiseCollinear (V W : Π x : M, TangentSpace I x) : Prop :=
  ∀ x : M, ∃ b : ℝ, V x = b • W x

/-- Unfolding lemma for `IsPointwiseCollinear`. -/
theorem isPointwiseCollinear_def (V W : Π x : M, TangentSpace I x) :
    IsPointwiseCollinear V W ↔ ∀ x : M, ∃ b : ℝ, V x = b • W x := Iff.rfl

/-- Simp characterization of `IsPointwiseCollinear`. -/
@[simp]
theorem isPointwiseCollinear_iff (V W : Π x : M, TangentSpace I x) :
    IsPointwiseCollinear V W ↔ ∀ x : M, ∃ b : ℝ, V x = b • W x := Iff.rfl

/-- **Remark 3.8 (`main.tex` lines 442–444)**: the local `1`-parameter group of diffeomorphisms
`ψ_t = flowOf V t` generated by `V` is a **symmetric transformation** (intertwines) for a
`(1, 1)`-tensor field `T` if for every `(t, x) ∈ flowDomain V` and every `u ∈ T_x M`,
`d(ψ_t)_x (T_x u) = T_{ψ_t(x)} (d(ψ_t)_x u)`. -/
def IsFlowSymmetricEndo (V : Π x : M, TangentSpace I x)
    (T : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) : Prop :=
  ∀ (t : ℝ) (x : M), (t, x) ∈ flowDomain V → ∀ u : TangentSpace I x,
    mfderiv I I (flowOf V t) x (T x u) = T (flowOf V t x) (mfderiv I I (flowOf V t) x u)

/-- Unfolding lemma for `IsFlowSymmetricEndo`. -/
theorem isFlowSymmetricEndo_def (V : Π x : M, TangentSpace I x)
    (T : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) :
    IsFlowSymmetricEndo V T ↔
      ∀ (t : ℝ) (x : M), (t, x) ∈ flowDomain V → ∀ u : TangentSpace I x,
        mfderiv I I (flowOf V t) x (T x u) = T (flowOf V t x) (mfderiv I I (flowOf V t) x u) :=
  Iff.rfl

section AlmostContactTransformations

variable [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **Definition 3.6 (`main.tex` lines 404–406)**: a smooth vector field `V` on an almost contact
metric manifold `(M, φ, ξ, η, g)` is an **infinitesimal contact transformation** with conformal
factor `ψ : M → ℝ` if `ψ` is smooth and `𝓛_V η = ψ η` on all smooth vector fields. -/
structure IsInfinitesimalContactTransformation (S : AlmostContactMetricStructure I M)
    (V : Π x : M, TangentSpace I x) (ψ : M → ℝ) : Prop where
  contMDiff_V : CMDiff ∞ (T% V)
  contMDiff_ψ : ContMDiff I 𝓘(ℝ) ∞ ψ
  lieDeriv_η_eq : ∀ ⦃X : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% X) → ∀ x : M,
    lieDerivOneForm V S.η X x = ψ x * S.η x (X x)

/-- Unfolding characterization of `IsInfinitesimalContactTransformation`. -/
theorem isInfinitesimalContactTransformation_iff (S : AlmostContactMetricStructure I M)
    (V : Π x : M, TangentSpace I x) (ψ : M → ℝ) :
    IsInfinitesimalContactTransformation S V ψ ↔
      CMDiff ∞ (T% V) ∧ ContMDiff I 𝓘(ℝ) ∞ ψ ∧
        ∀ ⦃X : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% X) → ∀ x : M,
          lieDerivOneForm V S.η X x = ψ x * S.η x (X x) :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- **Definition 3.6 (`main.tex` line 405)**: `V` is a **strict infinitesimal contact
transformation** if `𝓛_V η = 0` (`ψ = 0`). -/
def IsStrictInfinitesimalContactTransformation (S : AlmostContactMetricStructure I M)
    (V : Π x : M, TangentSpace I x) : Prop :=
  IsInfinitesimalContactTransformation S V (fun _ ↦ 0)

/-- Unfolding lemma for `IsStrictInfinitesimalContactTransformation`. -/
theorem isStrictInfinitesimalContactTransformation_def (S : AlmostContactMetricStructure I M)
    (V : Π x : M, TangentSpace I x) :
    IsStrictInfinitesimalContactTransformation S V ↔
      IsInfinitesimalContactTransformation S V (fun _ ↦ 0) := Iff.rfl

/-- Characterization of `IsStrictInfinitesimalContactTransformation` (`𝓛_V η = 0`). -/
@[simp]
theorem isStrictInfinitesimalContactTransformation_iff (S : AlmostContactMetricStructure I M)
    (V : Π x : M, TangentSpace I x) :
    IsStrictInfinitesimalContactTransformation S V ↔
      CMDiff ∞ (T% V) ∧ ∀ ⦃X : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% X) → ∀ x : M,
        lieDerivOneForm V S.η X x = 0 := by
  simp only [isStrictInfinitesimalContactTransformation_def,
    isInfinitesimalContactTransformation_iff, contMDiff_const, true_and, zero_mul]

/-- On an almost contact metric manifold, `V` is pointwise collinear with `ξ` iff
`V x = η(V x) • ξ x` for all `x : M`. -/
theorem isPointwiseCollinear_ξ_iff (S : AlmostContactMetricStructure I M)
    (V : Π x : M, TangentSpace I x) :
    IsPointwiseCollinear V S.ξ ↔ ∀ x : M, V x = S.η x (V x) • S.ξ x := by
  rw [isPointwiseCollinear_iff]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ⟨S.η x (V x), h x⟩⟩
  obtain ⟨b, hb⟩ := h x
  have hη : S.η x (V x) = b := by rw [hb, map_smul, S.η_ξ, smul_eq_mul, mul_one]
  rw [hη, hb]

/-- Fundamental identity `(𝓛_V η)(X) - g(X, 𝓛_V ξ) = (𝓛_V g)(X, ξ)` used in eq. (3.16)
(`main.tex` line 283). -/
theorem lieDerivOneForm_η_sub_inner_mlieBracket_ξ [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M)
    {V X : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V)) (hX : CMDiff ∞ (T% X)) (x : M) :
    lieDerivOneForm V S.η X x - inner ℝ (X x) (mlieBracket I V S.ξ x) =
      lieDerivMetric I V x (X x) (S.ξ x) := by
  have hfun : (fun y ↦ S.η y (X y)) = fun y ↦ inner ℝ (X y) (S.ξ y) :=
    funext fun y ↦ (S.inner_ξ_right y (X y)).symm
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  rw [lieDerivOneForm_def, hfun, ← S.inner_ξ_right x (mlieBracket I V X x),
    lieDerivMetric_eq_mvfderiv_inner hV hX hξ x]

end AlmostContactTransformations

end OneFormsAndCollinearity

end LieDerivativesAndContactTransformations

/-! ### 4. Canonical Model Spaces `ℍ^{2n+1}(-1)` and `ℍ^{n+1}(-4) × ℝ^n` & Local Isometries -/

/-- Model vector space `ℝ^{2n} × ℝ` (with `L²` norm) of the `(2n + 1)`-dimensional hyperbolic
upper half-space `ℍ^{2n+1}(-1)`. -/
abbrev HypNegOneModelVec (n : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin (2 * n)) × ℝ)

/-- Canonical `(2n + 1)`-dimensional hyperbolic space `ℍ^{2n+1}(-1)` of constant sectional
curvature `-1`, realized as `UpperHalfSpace (EuclideanSpace ℝ (Fin (2 * n)))`. -/
abbrev HypNegOneModel (n : ℕ) : Type :=
  UpperHalfSpace (EuclideanSpace ℝ (Fin (2 * n)))

/-- Model vector space `ℝ^n × ℝ` (with `L²` norm) of `ℍ^{n+1}(-4)`. -/
abbrev HypNegFourModelVec (n : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)

/-- Canonical `(n + 1)`-dimensional hyperbolic space `ℍ^{n+1}(-4)` of constant sectional curvature
`-4`, realized via `WithMetric (TauCeti.hyperbolicModelMetric n _)`. -/
abbrev HypNegFourModel (n : ℕ) : Type :=
  WithMetric (TauCeti.hyperbolicModelMetric n (by norm_num : (-4 : ℝ) < 0))

/-- Canonical `(2n + 1)`-dimensional Riemannian product `ℍ^{n+1}(-4) × ℝ^n`. -/
abbrev HypNegFourProdEuclideanModel (n : ℕ) : Type :=
  HypNegFourModel n × EuclideanSpace ℝ (Fin n)

section LocalModelIsometries

open scoped TauCeti

/-- A Riemannian manifold `(M, g)` is **locally isometric to `ℍ^{2n+1}(-1)`** (`main.tex`
Theorem 4.2, line 515) if every point `p : M` admits an open neighborhood `U : Opens M` (`p ∈ U`)
and an open subset `W : Opens (HypNegOneModel n)` together with a smooth `RiemannianIsometry`
between `U` and `W` (carrying the restricted Riemannian metrics). -/
def IsLocallyIsometricToHypNegOne (n : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] : Prop :=
  ∀ p : M, ∃ (U : Opens M) (_ : p ∈ U) (W : Opens (HypNegOneModel n)),
    Nonempty (RiemannianIsometry I 𝓘(ℝ, HypNegOneModelVec n) U W)

/-- Unfolding lemma for `IsLocallyIsometricToHypNegOne`. -/
theorem isLocallyIsometricToHypNegOne_def (n : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] :
    IsLocallyIsometricToHypNegOne n I M ↔
      ∀ p : M, ∃ (U : Opens M) (_ : p ∈ U) (W : Opens (HypNegOneModel n)),
        Nonempty (RiemannianIsometry I 𝓘(ℝ, HypNegOneModelVec n) U W) := Iff.rfl

/-- A Riemannian manifold `(M, g)` is **locally isometric to `ℍ^{n+1}(-4) × ℝ^n`** (`main.tex`
Theorems 3.3 and 3.5, lines 227, 334) if every point `p : M` admits an open neighborhood
`U : Opens M` (`p ∈ U`) and an open subset `W : Opens (HypNegFourProdEuclideanModel n)` together
with a smooth `RiemannianIsometry` between `U` and `W` (carrying the restricted Riemannian
metrics). -/
def IsLocallyIsometricToHypNegFourProdEuclidean (n : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] : Prop :=
  ∀ p : M, ∃ (U : Opens M) (_ : p ∈ U) (W : Opens (HypNegFourProdEuclideanModel n)),
    Nonempty (RiemannianIsometry I (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) U W)

/-- Unfolding lemma for `IsLocallyIsometricToHypNegFourProdEuclidean`. -/
theorem isLocallyIsometricToHypNegFourProdEuclidean_def (n : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] :
    IsLocallyIsometricToHypNegFourProdEuclidean n I M ↔
      ∀ p : M, ∃ (U : Opens M) (_ : p ∈ U) (W : Opens (HypNegFourProdEuclideanModel n)),
        Nonempty (RiemannianIsometry I (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) U W) := Iff.rfl

/-- Reflexivity witness: `ℍ^{2n+1}(-1)` is locally isometric to `ℍ^{2n+1}(-1)`. -/
theorem isLocallyIsometricToHypNegOne_self (n : ℕ) :
    IsLocallyIsometricToHypNegOne n 𝓘(ℝ, HypNegOneModelVec n) (HypNegOneModel n) :=
  fun _ ↦ ⟨⊤, trivial, ⊤, ⟨RiemannianIsometry.refl _ _⟩⟩

/-- Reflexivity witness: `ℍ^{n+1}(-4) × ℝ^n` is locally isometric to `ℍ^{n+1}(-4) × ℝ^n`. -/
theorem isLocallyIsometricToHypNegFourProdEuclidean_self (n : ℕ) :
    IsLocallyIsometricToHypNegFourProdEuclidean n
      (𝓘(ℝ, HypNegFourModelVec n).prod (𝓡 n)) (HypNegFourProdEuclideanModel n) :=
  fun _ ↦ ⟨⊤, trivial, ⊤, ⟨RiemannianIsometry.refl _ _⟩⟩

end LocalModelIsometries

/-! ### 5. Section 4 Projective Curvature & Semi-Symmetry Bridges -/

section ProjectiveAndDerivationBridges

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Equation (4.12) (`main.tex` line 512): on a `(2n + 1)`-dimensional Riemannian manifold, the
canonical Weyl projective curvature tensor `CovariantDerivative.projectiveCurvature` satisfies
`P(X, Y) Z = R(X, Y) Z - (2n)⁻¹ • (S(Y, Z) X - S(X, Z) Y)`. -/
theorem projectiveCurvature_apply_odd_dim {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    (x : M) (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).projectiveCurvature x u v w =
      (leviCivitaConnection I M).curvatureTensor x u v w -
        (2 * (n : ℝ))⁻¹ •
          ((leviCivitaConnection I M).ricciTensor x v w • u -
            (leviCivitaConnection I M).ricciTensor x u w • v) := by
  rw [(leviCivitaConnection I M).projectiveCurvature_apply, hdim]
  push_cast
  rw [add_sub_cancel_right]

/-- Pointwise expansion of `(Q · P)(X, Y) Z = Q(P(X, Y) Z) - P(Q X, Y) Z - P(X, Q Y) Z -
P(X, Y)(Q Z)` (`main.tex` line 520) via `LinearMap.endoDeriv13`. -/
theorem endoDeriv13_ricciOperator_projectiveCurvature_apply
    (x : M) (u v w : TangentSpace I x) :
    LinearMap.endoDeriv13 (ricciOperator I x)
      ((leviCivitaConnection I M).projectiveCurvature x) u v w =
      ricciOperator I x ((leviCivitaConnection I M).projectiveCurvature x u v w) -
        (leviCivitaConnection I M).projectiveCurvature x (ricciOperator I x u) v w -
        (leviCivitaConnection I M).projectiveCurvature x u (ricciOperator I x v) w -
        (leviCivitaConnection I M).projectiveCurvature x u v (ricciOperator I x w) :=
  LinearMap.endoDeriv13_apply _ _ u v w

/-- Pointwise expansion of `(Q · R)(X, Y) Z = Q(R(X, Y) Z) - R(Q X, Y) Z - R(X, Q Y) Z -
R(X, Y)(Q Z)` (`main.tex` eq. (4.20), line 574) via `LinearMap.endoDeriv13`. -/
theorem endoDeriv13_ricciOperator_curvatureTensor_apply
    (x : M) (u v w : TangentSpace I x) :
    LinearMap.endoDeriv13 (ricciOperator I x)
      ((leviCivitaConnection I M).curvatureTensor x) u v w =
      ricciOperator I x ((leviCivitaConnection I M).curvatureTensor x u v w) -
        (leviCivitaConnection I M).curvatureTensor x (ricciOperator I x u) v w -
        (leviCivitaConnection I M).curvatureTensor x u (ricciOperator I x v) w -
        (leviCivitaConnection I M).curvatureTensor x u v (ricciOperator I x w) :=
  LinearMap.endoDeriv13_apply _ _ u v w

end ProjectiveAndDerivationBridges

end Papers.arxiv_2005_02322

end
