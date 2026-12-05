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

public import PaperLib.Geometry.Contact.Sasakian
public import PaperLib.Geometry.Contact.TransSasakianCurvature
public import PaperLib.Geometry.DifferentialGeometry.YamabeSoliton

import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tensoriality
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Shared Definitions for Almost Kenmotsu Quasi-Yamabe Solitons (`arXiv:2005.01552`)

This module supplies the shared definitions and `@[simp]` / `_def` API for Sections 2–3 of
Dibakar Dey and Pradip Majhi, *Almost Kenmotsu metric as quasi Yamabe soliton* (`arXiv:2005.01552`),
on smooth almost contact metric manifolds `TauCeti.Manifold.AlmostContactMetricStructure`:

1. **Fundamental 2-form and almost Kenmotsu manifolds** (`Section 2`):
   `threeDPhi`, `threeEtaWedgePhi`, and `IsAlmostKenmotsu` built over
   `TauCeti.Manifold.AlmostContactMetricStructure.fundamentalForm`
   (`PaperLib.Geometry.Contact.Sasakian`).
2. **Structure operators** (`Section 2`):
   `hOp` ($h = \frac{1}{2}\mathcal{L}_\xi \phi$), `hPrimeOp` ($h' = h \circ \phi$), and
   `jacobiOp` ($l = R(\cdot, \xi)\xi$), with Lie-bracket formulas, bridge
   `hOp_eq_half_nijenhuisThree`, and smoothness.
3. **$(k,\mu)'$-nullity distribution and $(k,\mu)'$-almost Kenmotsu manifolds**
   (`Section 2`, `\label{2.8}`): `kappaMuPrimeNullityDist` and `IsKappaMuPrimeAlmostKenmotsu`.
4. **Infinitesimal contact transformations and $\mathcal{L}_V h'$** (`Section 3`):
   `lieDerivEta`, `lieDerivEtaOp`, `lieDerivEta_ξ_eq_nijenhuisFour`,
   `IsInfinitesimalContactTransformation`, `IsStrictInfinitesimalContactTransformation`,
   `lieDerivHPrime`, and `lieDerivHPrimeOp`.

## Source correspondence

- `main.tex` (`arXiv:2005.01552`):
  - Section 2: `threeDPhi`, `threeEtaWedgePhi`, `IsAlmostKenmotsu`, `hOp`, `hPrimeOp`,
    `jacobiOp` (over upstream `AlmostContactMetricStructure.fundamentalForm`).
  - Section 2 (`\label{2.8}`): `kappaMuPrimeNullityDist`, `IsKappaMuPrimeAlmostKenmotsu`.
  - Section 3 (Definition 3.1 and `\label{t3.2}`): `lieDerivEta`, `lieDerivEtaOp`,
    `IsInfinitesimalContactTransformation`, `IsStrictInfinitesimalContactTransformation`,
    `lieDerivHPrime`, `lieDerivHPrimeOp`.
-/

public section

open Bundle CovariantDerivative FiberBundle RiemannianGeometry TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace Papers.arxiv_2005_01552

/-! ### 1. Fundamental 2-form and almost Kenmotsu manifolds -/

section FundamentalForm

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Smoothness of `x ↦ Φ_x(X x, Y x)` for smooth vector fields `X, Y`. -/
theorem contMDiff_fundamentalForm
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M)
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ S.fundamentalForm x (X x) (Y x)) := by
  have hfun : (fun x ↦ S.fundamentalForm x (X x) (Y x)) =
      fun x ↦ inner ℝ (X x) (S.φ x (Y x)) := by
    funext x; exact S.fundamentalForm_def x (X x) (Y x)
  rw [hfun]
  exact ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) hX
    (S.contMDiff_φ_apply hY)

/-- Three times the exterior derivative `3 dΦ(X, Y, Z)` of the fundamental 2-form `Φ`. -/
def threeDPhi (S : AlmostContactMetricStructure I M)
    (X Y Z : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  mvfderiv I (fun y ↦ S.fundamentalForm y (Y y) (Z y)) x (X x) +
    mvfderiv I (fun y ↦ S.fundamentalForm y (Z y) (X y)) x (Y x) +
    mvfderiv I (fun y ↦ S.fundamentalForm y (X y) (Y y)) x (Z x) -
    S.fundamentalForm x (mlieBracket I X Y x) (Z x) -
    S.fundamentalForm x (mlieBracket I Y Z x) (X x) -
    S.fundamentalForm x (mlieBracket I Z X x) (Y x)

/-- Unfolding lemma for `threeDPhi`. -/
theorem threeDPhi_def (S : AlmostContactMetricStructure I M)
    (X Y Z : Π x : M, TangentSpace I x) (x : M) :
    threeDPhi S X Y Z x =
      mvfderiv I (fun y ↦ S.fundamentalForm y (Y y) (Z y)) x (X x) +
        mvfderiv I (fun y ↦ S.fundamentalForm y (Z y) (X y)) x (Y x) +
        mvfderiv I (fun y ↦ S.fundamentalForm y (X y) (Y y)) x (Z x) -
        S.fundamentalForm x (mlieBracket I X Y x) (Z x) -
        S.fundamentalForm x (mlieBracket I Y Z x) (X x) -
        S.fundamentalForm x (mlieBracket I Z X x) (Y x) := by rfl

/-- Three times the wedge product `3 (η ∧ Φ)(X, Y, Z)`. -/
def threeEtaWedgePhi (S : AlmostContactMetricStructure I M) (x : M)
    (u v w : TangentSpace I x) : ℝ :=
  S.η x u * S.fundamentalForm x v w +
    S.η x v * S.fundamentalForm x w u +
    S.η x w * S.fundamentalForm x u v

/-- Unfolding lemma for `threeEtaWedgePhi`. -/
theorem threeEtaWedgePhi_def (S : AlmostContactMetricStructure I M) (x : M)
    (u v w : TangentSpace I x) :
    threeEtaWedgePhi S x u v w =
      S.η x u * S.fundamentalForm x v w +
        S.η x v * S.fundamentalForm x w u +
        S.η x w * S.fundamentalForm x u v := by rfl

/-- An **almost Kenmotsu manifold** (`arXiv:2005.01552`, Section 2): an almost contact metric
manifold `(M, φ, ξ, η, g)` whose contact 1-form `η` is closed (`dη = 0`) and whose fundamental
2-form `Φ` satisfies `dΦ = 2 η ∧ Φ`. -/
structure IsAlmostKenmotsu (S : AlmostContactMetricStructure I M) : Prop where
  /-- Closedness of the contact 1-form: `2 dη(X, Y) = 0` for all smooth vector fields `X, Y`. -/
  twoDEta_eq_zero : ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
    CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, S.twoDEta X Y x = 0
  /-- Exterior differential equation `dΦ = 2 η ∧ Φ`, written `3 dΦ = 2 · 3 (η ∧ Φ)`. -/
  threeDPhi_eq_two_mul : ∀ ⦃X Y Z : Π x : M, TangentSpace I x⦄,
    CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → ∀ x : M,
      threeDPhi S X Y Z x = 2 * threeEtaWedgePhi S x (X x) (Y x) (Z x)

/-- Unpacked characterization of `IsAlmostKenmotsu`. -/
@[simp, grind =]
theorem isAlmostKenmotsu_iff (S : AlmostContactMetricStructure I M) :
    IsAlmostKenmotsu S ↔
      (∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, S.twoDEta X Y x = 0) ∧
      (∀ ⦃X Y Z : Π x : M, TangentSpace I x⦄,
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → ∀ x : M,
          threeDPhi S X Y Z x = 2 * threeEtaWedgePhi S x (X x) (Y x) (Z x)) :=
  ⟨fun h ↦ ⟨h.twoDEta_eq_zero, h.threeDPhi_eq_two_mul⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

end FundamentalForm

/-! ### 2. Structure operators `h`, `h'`, and `l` -/

section Operators

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private def hOpSectionAux (S : AlmostContactMetricStructure I M) (x : M)
    (X : Π y : M, TangentSpace I y) : TangentSpace I x :=
  (1 / 2 : ℝ) •
    (S.covDerivPhi S.ξ X x -
      leviCivitaConnection I M S.ξ x (S.φ x (X x)) +
      S.φ x (leviCivitaConnection I M S.ξ x (X x)))

private theorem hOpSectionAux_add (S : AlmostContactMetricStructure I M) (x : M)
    {X Y : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    hOpSectionAux S x (X + Y) = hOpSectionAux S x X + hOpSectionAux S x Y := by
  simp only [hOpSectionAux, S.covDerivPhi_add_right S.ξ hX hY x, Pi.add_apply, map_add,
    ← smul_add]
  congr 1; module

private theorem hOpSectionAux_smul (S : AlmostContactMetricStructure I M) (x : M)
    {f : M → ℝ} {X : Π y : M, TangentSpace I y} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hX : CMDiff ∞ (T% X)) :
    hOpSectionAux S x (f • X) = f x • hOpSectionAux S x X := by
  rw [hOpSectionAux, hOpSectionAux, S.covDerivPhi_smul_right S.ξ hf hX x, Pi.smul_apply']
  simp only [map_smul]
  rw [← smul_sub, ← smul_add, smul_comm]

private theorem hOpSectionAux_congr [T2Space M] (S : AlmostContactMetricStructure I M) (x : M)
    {X Y : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hxy : X x = Y x) :
    hOpSectionAux S x X = hOpSectionAux S x Y :=
  TauCeti.Manifold.eq_of_contMDiff_tensorial (I := I) (G := E) (W := TangentSpace I)
    (hOpSectionAux S x) x (fun hU hV ↦ hOpSectionAux_add S x hU hV)
    (fun hf hU ↦ hOpSectionAux_smul S x hf hU) hX hY hxy

variable [T2Space M]

/-- The structure operator `h_x = (1 / 2) (𝓛_ξ φ)_x : T_x M →ₗ[ℝ] T_x M`. -/
def hOp (S : AlmostContactMetricStructure I M) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x where
  toFun u := hOpSectionAux S x (Classical.choose (FiberBundle.exists_contMDiff_section_eq I E ∞ u))
  map_add' u v := by
    have hspecU := Classical.choose_spec (FiberBundle.exists_contMDiff_section_eq I E ∞ u)
    have hspecV := Classical.choose_spec (FiberBundle.exists_contMDiff_section_eq I E ∞ v)
    have hspecUV := Classical.choose_spec (FiberBundle.exists_contMDiff_section_eq I E ∞ (u + v))
    have hsum := hspecU.1.add_section hspecV.1
    rw [hOpSectionAux_congr S x hspecUV.1 hsum (by simp [hspecU.2, hspecV.2, hspecUV.2]),
      hOpSectionAux_add S x hspecU.1 hspecV.1]
  map_smul' c u := by
    have hspecU := Classical.choose_spec (FiberBundle.exists_contMDiff_section_eq I E ∞ u)
    have hspecCU := Classical.choose_spec (FiberBundle.exists_contMDiff_section_eq I E ∞ (c • u))
    have hsm := (contMDiff_const (c := c)).smul_section hspecU.1
    change hOpSectionAux S x _ = c • hOpSectionAux S x _
    rw [hOpSectionAux_congr S x hspecCU.1 hsm (by simp [hspecU.2, hspecCU.2]),
      hOpSectionAux_smul S x contMDiff_const hspecU.1]

/-- Covariant derivative unfolding of `hOp` on any smooth vector field `X`. -/
theorem hOp_apply_covDerivPhi (S : AlmostContactMetricStructure I M)
    {X : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (x : M) :
    hOp S x (X x) =
      (1 / 2 : ℝ) •
        (S.covDerivPhi S.ξ X x -
          leviCivitaConnection I M S.ξ x (S.φ x (X x)) +
          S.φ x (leviCivitaConnection I M S.ξ x (X x))) := by
  have hspec := Classical.choose_spec (FiberBundle.exists_contMDiff_section_eq I E ∞ (X x))
  exact hOpSectionAux_congr S x hspec.1 hX hspec.2

/-- Intrinsic Lie-bracket formula `h_x(X x) = (1 / 2) ([ξ, φ X]_x - φ_x([ξ, X]_x))` for any
smooth vector field `X`. -/
theorem hOp_apply_section (S : AlmostContactMetricStructure I M)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    hOp S x (X x) =
      (1 / 2 : ℝ) •
        (mlieBracket I S.ξ (fun y ↦ S.φ y (X y)) x - S.φ x (mlieBracket I S.ξ X x)) := by
  let cov := leviCivitaConnection I M
  have ht : cov.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).2
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (M := M) I)
  have hξd : MDiffAt (T% S.ξ) x := S.mdifferentiableAt_ξ x
  have hXd : MDiffAt (T% X) x := hX.mdifferentiableAt (by simp)
  have hφXd : MDiffAt (T% fun y ↦ S.φ y (X y)) x := S.mdifferentiableAt_φ_apply hX x
  have hbr1 : mlieBracket I S.ξ (fun y ↦ S.φ y (X y)) x =
      cov (fun y ↦ S.φ y (X y)) x (S.ξ x) - cov S.ξ x (S.φ x (X x)) :=
    ((isTorsionFree_iff cov).1 ht hξd hφXd).symm
  have hbr2 : mlieBracket I S.ξ X x = cov X x (S.ξ x) - cov S.ξ x (X x) :=
    ((isTorsionFree_iff cov).1 ht hξd hXd).symm
  rw [hOp_apply_covDerivPhi S hX x, AlmostContactMetricStructure.covDerivPhi_def,
    hbr1, hbr2, map_sub]
  congr 1; module

/-- Bridge between `hOp` and `AlmostContactMetricStructure.nijenhuisThree`:
`h_x(X x) = (1 / 2) • N^(3)_x(X)`. -/
theorem hOp_eq_half_nijenhuisThree (S : AlmostContactMetricStructure I M)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    hOp S x (X x) = (1 / 2 : ℝ) • S.nijenhuisThree X x := by
  rw [hOp_apply_section S hX x, S.nijenhuisThree_def]

/-- Smoothness of `x ↦ h_x(X x)` for any smooth vector field `X`. -/
theorem contMDiff_hOp_apply (S : AlmostContactMetricStructure I M)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun x ↦ hOp S x (X x)) := by
  have h1 : CMDiff ∞ (T% fun x ↦
      (1 / 2 : ℝ) • (mlieBracket I S.ξ (fun y ↦ S.φ y (X y)) x -
        S.φ x (mlieBracket I S.ξ X x))) := by
    have hbr1 := contMDiff_mlieBracket S.contMDiff_ξ (S.contMDiff_φ_apply hX)
    have hbr2 := S.contMDiff_φ_apply (contMDiff_mlieBracket S.contMDiff_ξ hX)
    exact (contMDiff_const (c := (1 / 2 : ℝ))).smul_section (hbr1.sub_section hbr2)
  exact h1.congr fun x ↦ by rw [hOp_apply_section S hX x]

/-- The operator `h'_x = h_x ∘ φ_x : T_x M →ₗ[ℝ] T_x M`. -/
def hPrimeOp (S : AlmostContactMetricStructure I M) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (hOp S x).comp (S.φ x)

/-- Definitional unfolding of `hPrimeOp`. -/
theorem hPrimeOp_def (S : AlmostContactMetricStructure I M) (x : M) (u : TangentSpace I x) :
    hPrimeOp S x u = hOp S x (S.φ x u) := by rfl

/-- Smoothness of `x ↦ h'_x(X x)` for any smooth vector field `X`. -/
theorem contMDiff_hPrimeOp_apply (S : AlmostContactMetricStructure I M)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun x ↦ hPrimeOp S x (X x)) :=
  (contMDiff_hOp_apply S (S.contMDiff_φ_apply hX)).congr fun x ↦ by
    rw [hPrimeOp_def]; rfl

/-- The Jacobi operator `l_x(u) = R_x(u, ξ_x) ξ_x : T_x M →ₗ[ℝ] T_x M`. -/
def jacobiOp (S : AlmostContactMetricStructure I M) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x where
  toFun u := (leviCivitaConnection I M).curvatureTensor x u (S.ξ x) (S.ξ x)
  map_add' u v := by simp only [map_add, LinearMap.add_apply]
  map_smul' c u := by simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]

/-- Definitional unfolding of `jacobiOp`. -/
theorem jacobiOp_def (S : AlmostContactMetricStructure I M) (x : M) (u : TangentSpace I x) :
    jacobiOp S x u = (leviCivitaConnection I M).curvatureTensor x u (S.ξ x) (S.ξ x) := by rfl

end Operators

/-! ### 3. The `(k, μ)'`-nullity distribution and `(k, μ)'`-almost Kenmotsu manifolds -/

section KappaMuPrime

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The **`(k, μ)'`-nullity distribution** `N_x(k, μ)'` (`\label{2.8}`) at `x : M`: vectors `z`
satisfying `R(u, v) z = k (⟪v, z⟫ u - ⟪u, z⟫ v) + μ (⟪v, z⟫ h' u - ⟪u, z⟫ h' v)` for all
`u, v ∈ T_x M`. -/
def kappaMuPrimeNullityDist (S : AlmostContactMetricStructure I M) (k mu : ℝ) (x : M) :
    Submodule ℝ (TangentSpace I x) where
  carrier := {z : TangentSpace I x | ∀ u v : TangentSpace I x,
    (leviCivitaConnection I M).curvatureTensor x u v z =
      k • (inner ℝ v z • u - inner ℝ u z • v) +
        mu • (inner ℝ v z • hPrimeOp S x u - inner ℝ u z • hPrimeOp S x v)}
  zero_mem' u v := by simp
  add_mem' {z₁ z₂} hz₁ hz₂ u v := by
    simp only [map_add, inner_add_right, add_smul]
    rw [hz₁ u v, hz₂ u v]
    module
  smul_mem' c {z} hz u v := by
    simp only [map_smul, real_inner_smul_right, hz u v, smul_add, smul_sub, smul_smul]
    module

/-- Membership characterization for `kappaMuPrimeNullityDist`. -/
@[simp, grind =]
theorem mem_kappaMuPrimeNullityDist_iff (S : AlmostContactMetricStructure I M) (k mu : ℝ)
    (x : M) (z : TangentSpace I x) :
    z ∈ kappaMuPrimeNullityDist S k mu x ↔ ∀ u v : TangentSpace I x,
      (leviCivitaConnection I M).curvatureTensor x u v z =
        k • (inner ℝ v z • u - inner ℝ u z • v) +
          mu • (inner ℝ v z • hPrimeOp S x u - inner ℝ u z • hPrimeOp S x v) :=
  Iff.rfl

/-- A **`(k, μ)'`-almost Kenmotsu manifold** (`arXiv:2005.01552`, Section 2): an almost Kenmotsu
manifold whose characteristic vector field `ξ` lies in `N_x(k, μ)'` at every point `x : M`. -/
structure IsKappaMuPrimeAlmostKenmotsu (S : AlmostContactMetricStructure I M)
    (k mu : ℝ) : Prop where
  /-- Underlying almost Kenmotsu condition (`dη = 0` and `dΦ = 2 η ∧ Φ`). -/
  isAlmostKenmotsu : IsAlmostKenmotsu S
  /-- The Reeb field `ξ` lies in `N_x(k, μ)'` everywhere (`\label{2.10}`). -/
  ξ_mem_nullity : ∀ x : M, S.ξ x ∈ kappaMuPrimeNullityDist S k mu x

/-- Unpacked characterization of `IsKappaMuPrimeAlmostKenmotsu`. -/
@[simp, grind =]
theorem isKappaMuPrimeAlmostKenmotsu_iff (S : AlmostContactMetricStructure I M) (k mu : ℝ) :
    IsKappaMuPrimeAlmostKenmotsu S k mu ↔
      IsAlmostKenmotsu S ∧ ∀ x : M, S.ξ x ∈ kappaMuPrimeNullityDist S k mu x :=
  ⟨fun h ↦ ⟨h.isAlmostKenmotsu, h.ξ_mem_nullity⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

end KappaMuPrime

/-! ### 4. Infinitesimal contact transformations and Lie derivative of `h'` -/

section LieDerivEtaBasic

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The Lie derivative `(𝓛_V η)(X) = V(η(X)) - η([V, X])` of the contact 1-form `η` along a
vector field `V`. -/
def lieDerivEta (S : AlmostContactMetricStructure I M)
    (V X : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  mvfderiv I (fun y ↦ S.η y (X y)) x (V x) - S.η x (mlieBracket I V X x)

/-- Unfolding lemma for `lieDerivEta`. -/
theorem lieDerivEta_def (S : AlmostContactMetricStructure I M)
    (V X : Π x : M, TangentSpace I x) (x : M) :
    lieDerivEta S V X x =
      mvfderiv I (fun y ↦ S.η y (X y)) x (V x) - S.η x (mlieBracket I V X x) := by rfl

/-- Bridge between `lieDerivEta S S.ξ` and `AlmostContactMetricStructure.nijenhuisFour`. -/
theorem lieDerivEta_ξ_eq_nijenhuisFour (S : AlmostContactMetricStructure I M)
    (X : Π x : M, TangentSpace I x) (x : M) :
    lieDerivEta S S.ξ X x = S.nijenhuisFour X x := by
  rfl

/-- **Infinitesimal contact transformation** (`arXiv:2005.01552`, Definition 3.1): a smooth vector
field `V` satisfying `𝓛_V η = f η` for some smooth function `f : M → ℝ`. -/
def IsInfinitesimalContactTransformation (S : AlmostContactMetricStructure I M)
    (V : Π x : M, TangentSpace I x) : Prop :=
  CMDiff ∞ (T% V) ∧ ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧
    ∀ ⦃X : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% X) → ∀ x : M,
      lieDerivEta S V X x = f x * S.η x (X x)

/-- Characterization of `IsInfinitesimalContactTransformation`. -/
@[simp, grind =]
theorem isInfinitesimalContactTransformation_iff (S : AlmostContactMetricStructure I M)
    (V : Π x : M, TangentSpace I x) :
    IsInfinitesimalContactTransformation S V ↔
      CMDiff ∞ (T% V) ∧ ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧
        ∀ ⦃X : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% X) → ∀ x : M,
          lieDerivEta S V X x = f x * S.η x (X x) := by rfl

/-- **Strict infinitesimal contact transformation** (`arXiv:2005.01552`, Definition 3.1): a smooth
vector field `V` satisfying `𝓛_V η = 0`. -/
def IsStrictInfinitesimalContactTransformation (S : AlmostContactMetricStructure I M)
    (V : Π x : M, TangentSpace I x) : Prop :=
  CMDiff ∞ (T% V) ∧ ∀ ⦃X : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% X) → ∀ x : M,
    lieDerivEta S V X x = 0

/-- Characterization of `IsStrictInfinitesimalContactTransformation`. -/
@[simp, grind =]
theorem isStrictInfinitesimalContactTransformation_iff (S : AlmostContactMetricStructure I M)
    (V : Π x : M, TangentSpace I x) :
    IsStrictInfinitesimalContactTransformation S V ↔
      CMDiff ∞ (T% V) ∧ ∀ ⦃X : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% X) → ∀ x : M,
        lieDerivEta S V X x = 0 := by rfl

/-- Every strict infinitesimal contact transformation is an infinitesimal contact transformation
with factor `f = 0`. -/
theorem IsStrictInfinitesimalContactTransformation.isInfinitesimalContactTransformation
    {S : AlmostContactMetricStructure I M} {V : Π x : M, TangentSpace I x}
    (h : IsStrictInfinitesimalContactTransformation S V) :
    IsInfinitesimalContactTransformation S V :=
  ⟨h.1, 0, contMDiff_const (c := (0 : ℝ)), fun _ hX x ↦ by simp [h.2 hX x]⟩

end LieDerivEtaBasic

section LieDerivTensors

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Pointwise tensor `(𝓛_V η)_x : T_x M →ₗ[ℝ] ℝ` associated with `lieDerivEta` for smooth `V`. -/
def lieDerivEtaOp (S : AlmostContactMetricStructure I M)
    (V : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x →ₗ[ℝ] ℝ where
  toFun u := lieDerivMetric I V x u (S.ξ x) + inner ℝ u (mlieBracket I V S.ξ x)
  map_add' u v := by simp only [map_add, add_apply, inner_add_left]; ring
  map_smul' c u := by
    simp only [map_smul, smul_apply, real_inner_smul_left, smul_eq_mul, RingHom.id_apply]
    ring

/-- Definitional unfolding of `lieDerivEtaOp`. -/
theorem lieDerivEtaOp_apply (S : AlmostContactMetricStructure I M)
    (V : Π x : M, TangentSpace I x) (x : M) (u : TangentSpace I x) :
    lieDerivEtaOp S V x u =
      lieDerivMetric I V x u (S.ξ x) + inner ℝ u (mlieBracket I V S.ξ x) := by rfl

/-- Tensorial identity `lieDerivEta S V X x = lieDerivEtaOp S V x (X x)` for smooth `V, X`. -/
theorem lieDerivEta_eq_lieDerivEtaOp (S : AlmostContactMetricStructure I M)
    {V X : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V)) (hX : CMDiff ∞ (T% X)) (x : M) :
    lieDerivEta S V X x = lieDerivEtaOp S V x (X x) := by
  have hL := lieDerivMetric_eq_mvfderiv_inner hV hX S.contMDiff_ξ x
  change lieDerivMetric I V x (X x) (S.ξ x) =
      mvfderiv I (fun y ↦ inner ℝ (X y) (S.ξ y)) x (V x) -
        inner ℝ (mlieBracket I V X x) (S.ξ x) -
        inner ℝ (X x) (mlieBracket I V S.ξ x) at hL
  have hfun : (fun y ↦ inner ℝ (X y) (S.ξ y)) = fun y ↦ S.η y (X y) :=
    funext fun y ↦ S.inner_ξ_right y (X y)
  rw [lieDerivEta_def, lieDerivEtaOp_apply, hL, hfun, S.inner_ξ_right]
  ring

variable [T2Space M]

/-- The Lie derivative `(𝓛_V h')(X) = [V, h' X] - h'([V, X])` of `h'` along `V`. -/
def lieDerivHPrime (S : AlmostContactMetricStructure I M)
    (V X : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  mlieBracket I V (fun y ↦ hPrimeOp S y (X y)) x - hPrimeOp S x (mlieBracket I V X x)

/-- Unfolding lemma for `lieDerivHPrime`. -/
theorem lieDerivHPrime_def (S : AlmostContactMetricStructure I M)
    (V X : Π x : M, TangentSpace I x) (x : M) :
    lieDerivHPrime S V X x =
      mlieBracket I V (fun y ↦ hPrimeOp S y (X y)) x - hPrimeOp S x (mlieBracket I V X x) := by
  rfl

private theorem lieDerivHPrime_add (S : AlmostContactMetricStructure I M)
    {V X Y : Π y : M, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    lieDerivHPrime S V (X + Y) x = lieDerivHPrime S V X x + lieDerivHPrime S V Y x := by
  have hfun : (fun y ↦ hPrimeOp S y ((X + Y) y)) =
      (fun y ↦ hPrimeOp S y (X y)) + fun y ↦ hPrimeOp S y (Y y) := by
    funext y; simp [map_add]
  have hXd : MDiffAt (T% X) x := hX.mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) x := hY.mdifferentiableAt (by simp)
  have hhX : MDiffAt (T% fun y ↦ hPrimeOp S y (X y)) x :=
    (contMDiff_hPrimeOp_apply S hX).mdifferentiableAt (by simp)
  have hhY : MDiffAt (T% fun y ↦ hPrimeOp S y (Y y)) x :=
    (contMDiff_hPrimeOp_apply S hY).mdifferentiableAt (by simp)
  rw [lieDerivHPrime_def, hfun, mlieBracket_add_right hhX hhY,
    mlieBracket_add_right hXd hYd, map_add, lieDerivHPrime_def, lieDerivHPrime_def]
  module

private theorem lieDerivHPrime_smul (S : AlmostContactMetricStructure I M)
    {V X : Π y : M, TangentSpace I y} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hX : CMDiff ∞ (T% X)) (x : M) :
    lieDerivHPrime S V (f • X) x = f x • lieDerivHPrime S V X x := by
  have hfun : (fun y ↦ hPrimeOp S y ((f • X) y)) = f • fun y ↦ hPrimeOp S y (X y) := by
    funext y; simp [map_smul]
  have hfd : MDiffAt f x := hf.contMDiffAt.mdifferentiableAt (by simp)
  have hXd : MDiffAt (T% X) x := hX.mdifferentiableAt (by simp)
  have hhX : MDiffAt (T% fun y ↦ hPrimeOp S y (X y)) x :=
    (contMDiff_hPrimeOp_apply S hX).mdifferentiableAt (by simp)
  rw [lieDerivHPrime_def, hfun, mlieBracket_smul_right hfd hhX,
    mlieBracket_smul_right hfd hXd, map_add, map_smul, map_smul,
    lieDerivHPrime_def, smul_sub]
  module

private theorem lieDerivHPrime_congr (S : AlmostContactMetricStructure I M)
    {V X Y : Π y : M, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) (hxy : X x = Y x) :
    lieDerivHPrime S V X x = lieDerivHPrime S V Y x :=
  TauCeti.Manifold.eq_of_contMDiff_tensorial (I := I) (G := E) (W := TangentSpace I)
    (fun Z ↦ lieDerivHPrime S V Z x) x (fun hU hW ↦ lieDerivHPrime_add S hU hW x)
    (fun hf hU ↦ lieDerivHPrime_smul S hf hU x) hX hY hxy

/-- Pointwise `(1, 1)`-tensor `(𝓛_V h')_x : T_x M →ₗ[ℝ] T_x M` for a smooth field `V`. -/
def lieDerivHPrimeOp (S : AlmostContactMetricStructure I M)
    (V : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x where
  toFun u :=
    lieDerivHPrime S V (Classical.choose (FiberBundle.exists_contMDiff_section_eq I E ∞ u)) x
  map_add' u v := by
    have hU := Classical.choose_spec (FiberBundle.exists_contMDiff_section_eq I E ∞ u)
    have hV' := Classical.choose_spec (FiberBundle.exists_contMDiff_section_eq I E ∞ v)
    have hUV := Classical.choose_spec (FiberBundle.exists_contMDiff_section_eq I E ∞ (u + v))
    rw [lieDerivHPrime_congr S hUV.1 (hU.1.add_section hV'.1) x
      (by simp [hU.2, hV'.2, hUV.2]), lieDerivHPrime_add S hU.1 hV'.1 x]
  map_smul' c u := by
    have hU := Classical.choose_spec (FiberBundle.exists_contMDiff_section_eq I E ∞ u)
    have hCU := Classical.choose_spec (FiberBundle.exists_contMDiff_section_eq I E ∞ (c • u))
    change lieDerivHPrime S V _ x = c • lieDerivHPrime S V _ x
    rw [lieDerivHPrime_congr S hCU.1 ((contMDiff_const (c := c)).smul_section hU.1) x
      (by simp [hU.2, hCU.2]), lieDerivHPrime_smul S contMDiff_const hU.1 x]

/-- Compatibility between `lieDerivHPrime` and the pointwise tensor `lieDerivHPrimeOp`. -/
theorem lieDerivHPrime_eq_lieDerivHPrimeOp (S : AlmostContactMetricStructure I M)
    {V X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    lieDerivHPrime S V X x = lieDerivHPrimeOp S V x (X x) := by
  have hspec := Classical.choose_spec (FiberBundle.exists_contMDiff_section_eq I E ∞ (X x))
  exact lieDerivHPrime_congr S hX hspec.1 x hspec.2.symm

end LieDerivTensors

end Papers.arxiv_2005_01552
