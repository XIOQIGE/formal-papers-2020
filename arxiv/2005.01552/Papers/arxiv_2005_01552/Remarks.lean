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

public import Papers.arxiv_2005_01552.Example5DCurvature
public import Papers.arxiv_2005_01552.FlowSymmetry
public import Papers.arxiv_2005_01552.QuasiYamabeTheorem

import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor

/-!
# Soliton Sign Regimes, Jacobi Symmetry, Remarks 3.3–3.4, and Witnesses (`arXiv:2005.01552`)

This module completes the formalization of Dibakar Dey and Pradip Majhi, *Almost Kenmotsu
metric as quasi Yamabe soliton* (`arXiv:2005.01552`):

1. **Shrinking, steady, and expanding Yamabe and quasi-Yamabe solitons** (`Section 1`,
   `main.tex:73, 87`): `IsShrinkingYamabeSoliton`, `IsSteadyYamabeSoliton`,
   `IsExpandingYamabeSoliton`, `IsShrinkingQuasiYamabeSoliton`, `IsSteadyQuasiYamabeSoliton`,
   `IsExpandingQuasiYamabeSoliton`, together with `_def`, `@[simp, grind =] _iff`, and `α = 0`
   reduction lemmas.
2. **Symmetry of the Jacobi operator `l = R(·, ξ) ξ`** (`Section 2`, `main.tex:105`):
   `isSymmetric_jacobiOp`.
3. **Remark 3.3 and strong-rigidity trichotomy** (`Section 3`, `main.tex:263–265`):
   `IsKappaMuPrimeAlmostKenmotsu.scalarCurvature_lt_zero`, `remark_3_3_algebraic`,
   `remark_3_3_trichotomy`, `isShrinkingQuasiYamabeSoliton_of_collinear`,
   `not_isSteadyQuasiYamabeSoliton_of_collinear`, `not_isExpandingQuasiYamabeSoliton_of_collinear`,
   and `remark_3_3_shrinking_counterexample` (showing `λ < 0` occurs at `b = 0`, refuting any
   converse `λ < 0 → b > 0`).
4. **Remark 3.4 integration with Theorem 3.2** (`Section 3`, `main.tex:266–268`):
   `isCompleteVectorField_zero` and `isFlowSymmetric_hPrimeOp_of_theorem_3_2`.
5. **Joint non-vacuity witness and soliton refutations on `(M₅, g₅, S₅)`** (`Section 3`,
   `main.tex:199`; `Section 4`, `main.tex:285–287`): `theorem_3_2_nonvacuity_witness`,
   `not_pos_of_isShrinkingQuasiYamabeSoliton_collinear_5d`,
   `exists_nonconst_alpha_isQuasiYamabeSoliton_5d`, and
   `not_const_alpha_of_isQuasiYamabeSoliton_5d`.

## Source correspondence

- `main.tex` (`arXiv:2005.01552`):
  - Section 1 (`main.tex:73, 87`): `IsShrinkingYamabeSoliton`, `IsSteadyYamabeSoliton`,
    `IsExpandingYamabeSoliton`, `IsShrinkingQuasiYamabeSoliton`, `IsSteadyQuasiYamabeSoliton`,
    `IsExpandingQuasiYamabeSoliton`.
  - Section 2 (`main.tex:105`): `isSymmetric_jacobiOp`.
  - Section 3 (`main.tex:199`, `main.tex:263–268`): `remark_3_3_algebraic`,
    `remark_3_3_trichotomy`, `remark_3_3_shrinking_counterexample`,
    `not_pos_of_isShrinkingQuasiYamabeSoliton_collinear_5d`,
    `isShrinkingQuasiYamabeSoliton_of_collinear`, `not_isSteadyQuasiYamabeSoliton_of_collinear`,
    `not_isExpandingQuasiYamabeSoliton_of_collinear`, `isFlowSymmetric_hPrimeOp_of_theorem_3_2`,
    `exists_nonconst_alpha_isQuasiYamabeSoliton_5d`,
    `not_const_alpha_of_isQuasiYamabeSoliton_5d`.
  - Section 4 (`main.tex:285–287`): `theorem_3_2_nonvacuity_witness`.
-/

public section

open Bundle CovariantDerivative FiberBundle RiemannianGeometry TauCeti TauCeti.Manifold
  VectorField
open scoped ContDiff InnerProductSpace Manifold Papers.arxiv_2005_01552

noncomputable section

namespace Papers.arxiv_2005_01552

/-! ### 1. Shrinking, steady, and expanding Yamabe and quasi-Yamabe solitons -/

section SolitonClassification

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A **shrinking Yamabe soliton** (`main.tex:73`): a Yamabe soliton with `λ < 0`. -/
def IsShrinkingYamabeSoliton (V : Π x : M, TangentSpace I x) (lam : ℝ) : Prop :=
  IsYamabeSoliton I V lam ∧ lam < 0

/-- Definitional unfolding of `IsShrinkingYamabeSoliton`. -/
theorem isShrinkingYamabeSoliton_def (V : Π x : M, TangentSpace I x) (lam : ℝ) :
    IsShrinkingYamabeSoliton I V lam ↔ IsYamabeSoliton I V lam ∧ lam < 0 :=
  Iff.rfl

/-- Characterization of `IsShrinkingYamabeSoliton`. -/
@[simp, grind =]
theorem isShrinkingYamabeSoliton_iff (V : Π x : M, TangentSpace I x) (lam : ℝ) :
    IsShrinkingYamabeSoliton I V lam ↔ IsYamabeSoliton I V lam ∧ lam < 0 :=
  Iff.rfl

/-- A **steady Yamabe soliton** (`main.tex:73`): a Yamabe soliton with `λ = 0`. -/
def IsSteadyYamabeSoliton (V : Π x : M, TangentSpace I x) (lam : ℝ) : Prop :=
  IsYamabeSoliton I V lam ∧ lam = 0

/-- Definitional unfolding of `IsSteadyYamabeSoliton`. -/
theorem isSteadyYamabeSoliton_def (V : Π x : M, TangentSpace I x) (lam : ℝ) :
    IsSteadyYamabeSoliton I V lam ↔ IsYamabeSoliton I V lam ∧ lam = 0 :=
  Iff.rfl

/-- Characterization of `IsSteadyYamabeSoliton`. -/
@[simp, grind =]
theorem isSteadyYamabeSoliton_iff (V : Π x : M, TangentSpace I x) (lam : ℝ) :
    IsSteadyYamabeSoliton I V lam ↔ IsYamabeSoliton I V lam ∧ lam = 0 :=
  Iff.rfl

/-- An **expanding Yamabe soliton** (`main.tex:73`): a Yamabe soliton with `λ > 0`. -/
def IsExpandingYamabeSoliton (V : Π x : M, TangentSpace I x) (lam : ℝ) : Prop :=
  IsYamabeSoliton I V lam ∧ 0 < lam

/-- Definitional unfolding of `IsExpandingYamabeSoliton`. -/
theorem isExpandingYamabeSoliton_def (V : Π x : M, TangentSpace I x) (lam : ℝ) :
    IsExpandingYamabeSoliton I V lam ↔ IsYamabeSoliton I V lam ∧ 0 < lam :=
  Iff.rfl

/-- Characterization of `IsExpandingYamabeSoliton`. -/
@[simp, grind =]
theorem isExpandingYamabeSoliton_iff (V : Π x : M, TangentSpace I x) (lam : ℝ) :
    IsExpandingYamabeSoliton I V lam ↔ IsYamabeSoliton I V lam ∧ 0 < lam :=
  Iff.rfl

/-- A **shrinking quasi-Yamabe soliton** (`main.tex:87`): a quasi-Yamabe soliton with `λ < 0`. -/
def IsShrinkingQuasiYamabeSoliton (V : Π x : M, TangentSpace I x) (lam : ℝ)
    (alpha : M → ℝ) : Prop :=
  IsQuasiYamabeSoliton I V lam alpha ∧ lam < 0

/-- Definitional unfolding of `IsShrinkingQuasiYamabeSoliton`. -/
theorem isShrinkingQuasiYamabeSoliton_def (V : Π x : M, TangentSpace I x) (lam : ℝ)
    (alpha : M → ℝ) :
    IsShrinkingQuasiYamabeSoliton I V lam alpha ↔ IsQuasiYamabeSoliton I V lam alpha ∧ lam < 0 :=
  Iff.rfl

/-- Characterization of `IsShrinkingQuasiYamabeSoliton`. -/
@[simp, grind =]
theorem isShrinkingQuasiYamabeSoliton_iff (V : Π x : M, TangentSpace I x) (lam : ℝ)
    (alpha : M → ℝ) :
    IsShrinkingQuasiYamabeSoliton I V lam alpha ↔ IsQuasiYamabeSoliton I V lam alpha ∧ lam < 0 :=
  Iff.rfl

/-- A **steady quasi-Yamabe soliton** (`main.tex:87`): a quasi-Yamabe soliton with `λ = 0`. -/
def IsSteadyQuasiYamabeSoliton (V : Π x : M, TangentSpace I x) (lam : ℝ)
    (alpha : M → ℝ) : Prop :=
  IsQuasiYamabeSoliton I V lam alpha ∧ lam = 0

/-- Definitional unfolding of `IsSteadyQuasiYamabeSoliton`. -/
theorem isSteadyQuasiYamabeSoliton_def (V : Π x : M, TangentSpace I x) (lam : ℝ)
    (alpha : M → ℝ) :
    IsSteadyQuasiYamabeSoliton I V lam alpha ↔ IsQuasiYamabeSoliton I V lam alpha ∧ lam = 0 :=
  Iff.rfl

/-- Characterization of `IsSteadyQuasiYamabeSoliton`. -/
@[simp, grind =]
theorem isSteadyQuasiYamabeSoliton_iff (V : Π x : M, TangentSpace I x) (lam : ℝ)
    (alpha : M → ℝ) :
    IsSteadyQuasiYamabeSoliton I V lam alpha ↔ IsQuasiYamabeSoliton I V lam alpha ∧ lam = 0 :=
  Iff.rfl

/-- An **expanding quasi-Yamabe soliton** (`main.tex:87`): a quasi-Yamabe soliton with `λ > 0`. -/
def IsExpandingQuasiYamabeSoliton (V : Π x : M, TangentSpace I x) (lam : ℝ)
    (alpha : M → ℝ) : Prop :=
  IsQuasiYamabeSoliton I V lam alpha ∧ 0 < lam

/-- Definitional unfolding of `IsExpandingQuasiYamabeSoliton`. -/
theorem isExpandingQuasiYamabeSoliton_def (V : Π x : M, TangentSpace I x) (lam : ℝ)
    (alpha : M → ℝ) :
    IsExpandingQuasiYamabeSoliton I V lam alpha ↔ IsQuasiYamabeSoliton I V lam alpha ∧ 0 < lam :=
  Iff.rfl

/-- Characterization of `IsExpandingQuasiYamabeSoliton`. -/
@[simp, grind =]
theorem isExpandingQuasiYamabeSoliton_iff (V : Π x : M, TangentSpace I x) (lam : ℝ)
    (alpha : M → ℝ) :
    IsExpandingQuasiYamabeSoliton I V lam alpha ↔ IsQuasiYamabeSoliton I V lam alpha ∧ 0 < lam :=
  Iff.rfl

/-- A shrinking quasi-Yamabe soliton with `α = 0` is a shrinking Yamabe soliton. -/
theorem isShrinkingYamabeSoliton_iff_isShrinkingQuasiYamabeSoliton_zero
    (V : Π x : M, TangentSpace I x) (lam : ℝ) :
    IsShrinkingYamabeSoliton I V lam ↔ IsShrinkingQuasiYamabeSoliton I V lam 0 := by
  rw [isShrinkingYamabeSoliton_def, isShrinkingQuasiYamabeSoliton_def,
    isYamabeSoliton_iff_isQuasiYamabeSoliton_zero]

/-- A steady quasi-Yamabe soliton with `α = 0` is a steady Yamabe soliton. -/
theorem isSteadyYamabeSoliton_iff_isSteadyQuasiYamabeSoliton_zero
    (V : Π x : M, TangentSpace I x) (lam : ℝ) :
    IsSteadyYamabeSoliton I V lam ↔ IsSteadyQuasiYamabeSoliton I V lam 0 := by
  rw [isSteadyYamabeSoliton_def, isSteadyQuasiYamabeSoliton_def,
    isYamabeSoliton_iff_isQuasiYamabeSoliton_zero]

/-- An expanding quasi-Yamabe soliton with `α = 0` is an expanding Yamabe soliton. -/
theorem isExpandingYamabeSoliton_iff_isExpandingQuasiYamabeSoliton_zero
    (V : Π x : M, TangentSpace I x) (lam : ℝ) :
    IsExpandingYamabeSoliton I V lam ↔ IsExpandingQuasiYamabeSoliton I V lam 0 := by
  rw [isExpandingYamabeSoliton_def, isExpandingQuasiYamabeSoliton_def,
    isYamabeSoliton_iff_isQuasiYamabeSoliton_zero]

end SolitonClassification

/-! ### 2. Symmetry of the Jacobi operator `l = R(·, ξ) ξ` -/

section JacobiSymmetry

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Symmetry of the Jacobi operator `l_x = R_x(·, ξ_x) ξ_x` (`main.tex:105`):
`⟪l_x u, v⟫ = ⟪u, l_x v⟫`. -/
theorem isSymmetric_jacobiOp (S : AlmostContactMetricStructure I M) (x : M)
    (u v : TangentSpace I x) :
    inner ℝ (jacobiOp S x u) v = inner ℝ u (jacobiOp S x v) := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := CovariantDerivative.torsion_leviCivitaConnection_eq_zero (M := M) I
  rw [jacobiOp_def, jacobiOp_def,
    hmc.inner_curvatureTensor_swap_pairs ht x u (S.ξ x) (S.ξ x) v,
    hmc.inner_curvatureTensor_eq_neg x (S.ξ x) v u (S.ξ x),
    (leviCivitaConnection I M).curvatureTensor_antisymm x (S.ξ x) v,
    LinearMap.neg_apply, inner_neg_right, neg_neg]

end JacobiSymmetry

/-! ### 3. Remark 3.3 and strong-rigidity soliton regimes -/

section Remark33

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem pos_of_hPrimeOp_ne_zero' {S : AlmostContactMetricStructure I M}
    (hh' : hPrimeOp S ≠ 0) {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) : 0 < n := by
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

private theorem scalarCurvature_const_lt_zero {S : AlmostContactMetricStructure I M} {k mu : ℝ}
    (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) :
    2 * (n : ℝ) * (k - 2 * (n : ℝ)) < 0 := by
  have hn_pos : 0 < n := pos_of_hPrimeOp_ne_zero' hh' hdim
  have hk := hkm.k_lt_neg_one hh'
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hn_real : (0 : ℝ) < 2 * (n : ℝ) := by linarith
  exact mul_neg_of_pos_of_neg hn_real (by linarith)

/-- Negative scalar curvature (`r = 2n(k - 2n) < 0`) on any `(k, μ)'`-almost Kenmotsu manifold
with `h' ≠ 0` (`main.tex:263`). -/
theorem IsKappaMuPrimeAlmostKenmotsu.scalarCurvature_lt_zero
    {S : AlmostContactMetricStructure I M} {k mu : ℝ}
    (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) :
    (leviCivitaConnection I M).scalarCurvature x < 0 := by
  rw [hkm.scalarCurvature_eq hh' hdim x]
  exact scalarCurvature_const_lt_zero hkm hh' hdim

/-- Pure algebraic content of Remark 3.3 (`main.tex:263–265`): for `r < 0` and `λ = r - b`,
`b > 0` forces `λ < 0`, `λ = 0` iff `b = r`, and `λ > 0` iff `b < r`. -/
theorem remark_3_3_algebraic {r b lam : ℝ} (hr : r < 0) (hlam : lam = r - b) :
    (0 < b → lam < 0) ∧ (b = r ↔ lam = 0) ∧ (b < r ↔ 0 < lam) := by
  refine ⟨fun hb ↦ by linarith, ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩

/-- Every quasi-Yamabe soliton on a `(k, μ)'`-almost Kenmotsu manifold with `h' ≠ 0` and `V`
pointwise collinear with `ξ` is automatically shrinking (`λ = 2 n (k - 2 n) < 0`). -/
theorem isShrinkingQuasiYamabeSoliton_of_collinear {S : AlmostContactMetricStructure I M}
    {k mu : ℝ} (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {alpha : M → ℝ}
    (hsol : IsQuasiYamabeSoliton I V lam alpha)
    (hcoll : ∀ x : M, ∃ r : ℝ, V x = r • S.ξ x) :
    IsShrinkingQuasiYamabeSoliton I V lam alpha :=
  ⟨hsol, (eq_zero_of_isQuasiYamabeSoliton_collinear hkm hh' hdim hsol hcoll).2.2⟩

/-- No quasi-Yamabe soliton on a `(k, μ)'`-almost Kenmotsu manifold with `h' ≠ 0` and `V`
pointwise collinear with `ξ` can be steady (`λ = 0`). -/
theorem not_isSteadyQuasiYamabeSoliton_of_collinear {S : AlmostContactMetricStructure I M}
    {k mu : ℝ} (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {alpha : M → ℝ}
    (hcoll : ∀ x : M, ∃ r : ℝ, V x = r • S.ξ x) :
    ¬ IsSteadyQuasiYamabeSoliton I V lam alpha := by
  rintro ⟨hsol, h0⟩
  have hlt := (eq_zero_of_isQuasiYamabeSoliton_collinear hkm hh' hdim hsol hcoll).2.2
  linarith

/-- No quasi-Yamabe soliton on a `(k, μ)'`-almost Kenmotsu manifold with `h' ≠ 0` and `V`
pointwise collinear with `ξ` can be expanding (`λ > 0`). -/
theorem not_isExpandingQuasiYamabeSoliton_of_collinear {S : AlmostContactMetricStructure I M}
    {k mu : ℝ} (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {alpha : M → ℝ}
    (hcoll : ∀ x : M, ∃ r : ℝ, V x = r • S.ξ x) :
    ¬ IsExpandingQuasiYamabeSoliton I V lam alpha := by
  rintro ⟨hsol, hpos⟩
  have hlt := (eq_zero_of_isQuasiYamabeSoliton_collinear hkm hh' hdim hsol hcoll).2.2
  linarith

/-- **Remark 3.3** (`main.tex:263–265`): for a collinear quasi-Yamabe soliton `V = b • ξ` on a
`(k, μ)'`-almost Kenmotsu manifold with `h' ≠ 0`, `0 < b` implies shrinking, `b = 2n(k - 2n)` iff
steady, and `b < 2n(k - 2n)` iff expanding (with both sides of the steady and expanding
equivalences false under strong rigidity `b = 0`). -/
theorem remark_3_3_trichotomy {S : AlmostContactMetricStructure I M} {k mu : ℝ}
    (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {alpha : M → ℝ}
    (hsol : IsQuasiYamabeSoliton I V lam alpha)
    {b : ℝ} (hb : ∀ x : M, V x = b • S.ξ x) :
    (0 < b → IsShrinkingQuasiYamabeSoliton I V lam alpha) ∧
      (b = 2 * (n : ℝ) * (k - 2 * (n : ℝ)) ↔ IsSteadyQuasiYamabeSoliton I V lam alpha) ∧
      (b < 2 * (n : ℝ) * (k - 2 * (n : ℝ)) ↔ IsExpandingQuasiYamabeSoliton I V lam alpha) := by
  have hcoll : ∀ x : M, ∃ r : ℝ, V x = r • S.ξ x := fun x ↦ ⟨b, hb x⟩
  have ⟨hV0, _, hlam_lt⟩ := eq_zero_of_isQuasiYamabeSoliton_collinear hkm hh' hdim hsol hcoll
  have hex : ∃ x₀ : M, hPrimeOp S x₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hh' (funext h)
  obtain ⟨x₀, _⟩ := hex
  have hb0 : b = 0 := by
    have hbx := (hb x₀).symm.trans (hV0 x₀)
    have hη := congrArg (S.η x₀) hbx
    simpa [map_smul, S.η_ξ] using hη
  have hr_neg : 2 * (n : ℝ) * (k - 2 * (n : ℝ)) < 0 :=
    scalarCurvature_const_lt_zero hkm hh' hdim
  refine ⟨fun _ ↦ ⟨hsol, hlam_lt⟩, ?_, ?_⟩
  · constructor <;> intro h
    · exfalso; linarith
    · exfalso; linarith [h.2]
  · constructor <;> intro h
    · exfalso; linarith
    · exfalso; linarith [h.2]

end Remark33

/-! ### 4. Remark 3.4 integration with Theorem 3.2 -/

section Remark34

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The zero vector field is complete on every manifold. -/
theorem isCompleteVectorField_zero :
    IsCompleteVectorField (0 : Π x : M, TangentSpace I x) :=
  TauCeti.isCompleteVectorField_of_forall_exists_isMIntegralCurve fun x ↦
    ⟨fun _ ↦ x, rfl, isMIntegralCurve_const rfl⟩

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Theorem 3.2 (3) + Remark 3.4** (`main.tex:266–268`): for any complete quasi-Yamabe soliton
vector field `V` pointwise collinear with `ξ` on a `(k, μ)'`-almost Kenmotsu manifold with
`h' ≠ 0`, the global 1-parameter diffeomorphism group of `V` consists of symmetric transformations
for `h'`. -/
theorem isFlowSymmetric_hPrimeOp_of_theorem_3_2 {S : AlmostContactMetricStructure I M}
    {k mu : ℝ} (hkm : IsKappaMuPrimeAlmostKenmotsu S k mu) (hh' : hPrimeOp S ≠ 0)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {alpha : M → ℝ}
    (hsol : IsQuasiYamabeSoliton I V lam alpha) (hc : IsCompleteVectorField V)
    (hcoll : ∀ x : M, ∃ r : ℝ, V x = r • S.ξ x) :
    IsFlowSymmetricTensor I V hsol.contMDiff hc
      (fun x ↦ (hPrimeOp S x).toContinuousLinearMap) :=
  (isFlowSymmetric_hPrimeOp_iff S hsol.contMDiff hc).mp fun _ hX x ↦
    theorem_3_2_part3 hkm hh' hdim hsol hcoll hX x

end Remark34

/-! ### 5. Joint non-vacuity witness and soliton refutations on `(M₅, g₅, S₅)` -/

section Witnesses

/-- **Joint non-vacuity witness** (`Section 3` and `Section 4`, `main.tex:285–287`): `(M₅, g₅, S₅)`
jointly satisfies all hypotheses of Theorem 3.2 and Remarks 3.3–3.4 with `n = 2`, `k = -2`,
`μ = -2`, `V = 0`, `λ = -24 < 0`, `α = 0`, strict infinitesimal contact transformation `V`,
`(𝓛_V h') = 0`, and global flow symmetry of `h'`. -/
theorem theorem_3_2_nonvacuity_witness :
    IsKappaMuPrimeAlmostKenmotsu S₅ (-2) (-2) ∧
      hPrimeOp S₅ ≠ 0 ∧
      Module.finrank ℝ E₅ = 2 * 2 + 1 ∧
      IsShrinkingQuasiYamabeSoliton 𝓘(ℝ, E₅)
        (0 : Π x : M₅, TangentSpace 𝓘(ℝ, E₅) x) (-24) 0 ∧
      (∀ x : M₅, ∃ r : ℝ, (0 : Π y : M₅, TangentSpace 𝓘(ℝ, E₅) y) x = r • S₅.ξ x) ∧
      IsStrictInfinitesimalContactTransformation S₅
        (0 : Π x : M₅, TangentSpace 𝓘(ℝ, E₅) x) ∧
      (∀ ⦃X : Π x : M₅, TangentSpace 𝓘(ℝ, E₅) x⦄,
        ContMDiff 𝓘(ℝ, E₅) 𝓘(ℝ, E₅).tangent ∞ (T% X) → ∀ x : M₅,
          lieDerivHPrime S₅ 0 X x = 0) ∧
      ∃ hc : IsCompleteVectorField (0 : Π x : M₅, TangentSpace 𝓘(ℝ, E₅) x),
        IsFlowSymmetricTensor 𝓘(ℝ, E₅) 0 (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, E₅))) hc
          (fun x ↦ (hPrimeOp S₅ x).toContinuousLinearMap) := by
  let V0 : Π x : M₅, TangentSpace 𝓘(ℝ, E₅) x := 0
  have hkm : IsKappaMuPrimeAlmostKenmotsu S₅ (-2) (-2) := isKappaMuPrimeAlmostKenmotsu_S₅
  have hh' : hPrimeOp S₅ ≠ 0 := hPrimeOp_S₅_ne_zero
  have hdim : Module.finrank ℝ E₅ = 2 * 2 + 1 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 5
    simp
  have hsol : IsQuasiYamabeSoliton 𝓘(ℝ, E₅) V0 (-24) 0 :=
    isQuasiYamabeSoliton_zero_neg_24 0 (contMDiff_const (c := (0 : ℝ)))
  have hcoll : ∀ x : M₅, ∃ r : ℝ, V0 x = r • S₅.ξ x := fun x ↦ ⟨0, (zero_smul ℝ _).symm⟩
  have hthm := theorem_3_2 hkm hh' hdim hsol hcoll
  have hc : IsCompleteVectorField V0 := isCompleteVectorField_zero
  refine ⟨hkm, hh', hdim, ⟨hsol, by norm_num⟩, hcoll, hthm.2.1, hthm.2.2, hc, ?_⟩
  exact isFlowSymmetric_hPrimeOp_of_theorem_3_2 hkm hh' hdim hsol hc hcoll

/-- **Refutation of Remark 3.3 converse (`main.tex:264–265`)**: on the `5`-dimensional
`(-2, -2)'`-almost Kenmotsu manifold `(M₅, g₅, S₅)` (`h' ≠ 0`, `r = -24`), `(g₅, 0, -24, 0)`
is a shrinking quasi-Yamabe soliton (`λ = -24 < 0`) with `V = b • ξ` and `b = 0`, refuting
`λ < 0 → 0 < b`. -/
theorem remark_3_3_shrinking_counterexample :
    ∃ b lam : ℝ, ∃ alpha : M₅ → ℝ,
      IsShrinkingQuasiYamabeSoliton 𝓘(ℝ, E₅) (fun x : M₅ ↦ b • S₅.ξ x) lam alpha ∧
        (∀ x : M₅, lam = (leviCivitaConnection 𝓘(ℝ, E₅) M₅).scalarCurvature x - b) ∧
        ¬ 0 < b := by
  refine ⟨0, -24, 0, ?_, ?_, by norm_num⟩
  · have hV : (fun x : M₅ ↦ (0 : ℝ) • S₅.ξ x) = 0 := funext fun x ↦ zero_smul ℝ (S₅.ξ x)
    rw [hV]
    exact ⟨isQuasiYamabeSoliton_zero_neg_24 0 (contMDiff_const (c := (0 : ℝ))), by norm_num⟩
  · intro x
    rw [scalarCurvature_eq_neg_24]
    norm_num

/-- **Refutation of constant `α` (`main.tex:199`)**: on the `5`-dimensional
`(-2, -2)'`-almost Kenmotsu manifold `(M₅, g₅, S₅)` (`h' ≠ 0`), there exists a nonconstant smooth
function `α : M₅ → ℝ` such that `(g₅, 0, -24, α)` is a shrinking quasi-Yamabe soliton with `V = 0`
pointwise collinear with `ξ`. -/
theorem exists_nonconst_alpha_isQuasiYamabeSoliton_5d :
    ∃ alpha : M₅ → ℝ,
      ContMDiff 𝓘(ℝ, E₅) 𝓘(ℝ) ∞ alpha ∧
        IsShrinkingQuasiYamabeSoliton 𝓘(ℝ, E₅)
          (0 : Π x : M₅, TangentSpace 𝓘(ℝ, E₅) x) (-24) alpha ∧
        ∃ x y : M₅, alpha x ≠ alpha y := by
  let alpha : M₅ → ℝ := fun x ↦ x.ofWithMetric 0
  have ha : ContMDiff 𝓘(ℝ, E₅) 𝓘(ℝ) ∞ alpha :=
    (EuclideanSpace.proj (0 : Fin 5)).contDiff.contMDiff.comp WithMetric.contMDiff_ofWithMetric
  refine ⟨alpha, ha, ⟨isQuasiYamabeSoliton_zero_neg_24 alpha ha, by norm_num⟩, ?_⟩
  refine ⟨WithMetric.toWithMetric g₅ 0,
    WithMetric.toWithMetric g₅ (EuclideanSpace.single 0 1), ?_⟩
  simp [alpha]

/-- Direct negation disproof of the Remark 3.3 converse (`main.tex:264–265`): a shrinking
quasi-Yamabe soliton `V = b • ξ` on a `(k, μ)'`-almost Kenmotsu manifold with `h' ≠ 0` need not
satisfy `0 < b`. -/
theorem not_pos_of_isShrinkingQuasiYamabeSoliton_collinear_5d :
    ¬ (∀ (b lam : ℝ) (alpha : M₅ → ℝ),
        IsShrinkingQuasiYamabeSoliton 𝓘(ℝ, E₅) (fun x : M₅ ↦ b • S₅.ξ x) lam alpha →
          0 < b) := by
  intro hall
  obtain ⟨b, lam, alpha, hsol, _, hb⟩ := remark_3_3_shrinking_counterexample
  exact hb (hall b lam alpha hsol)

/-- Direct negation disproof of the constancy claim for `α` (`main.tex:199`): a quasi-Yamabe
soliton on `(M₅, g₅, S₅)` with `V = 0` collinear with `ξ` need not have constant `α`. -/
theorem not_const_alpha_of_isQuasiYamabeSoliton_5d :
    ¬ (∀ alpha : M₅ → ℝ,
        IsQuasiYamabeSoliton 𝓘(ℝ, E₅)
          (0 : Π x : M₅, TangentSpace 𝓘(ℝ, E₅) x) (-24) alpha →
          ∀ x y : M₅, alpha x = alpha y) := by
  intro hall
  obtain ⟨alpha, _, ⟨hsol, _⟩, x, y, hxy⟩ := exists_nonconst_alpha_isQuasiYamabeSoliton_5d
  exact hxy (hall alpha hsol x y)

end Witnesses

end Papers.arxiv_2005_01552
