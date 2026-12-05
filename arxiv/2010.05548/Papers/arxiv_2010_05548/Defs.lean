module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Punam Gupta, Sanjay Kumar Singh, "Second
   Order parallel tensor on generalized f.pk-space form and hypersurfaces of generalized
   f.pk-space form", arXiv:2010.05548 (v1), https://arxiv.org/abs/2010.05548. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Contact.AlmostContactMetric
public import PaperLib.Geometry.Contact.FramedMetricStructure
public import PaperLib.Geometry.Contact.Sasakian
public import PaperLib.Geometry.Contact.SasakianSphere
public import PaperLib.Geometry.Riemannian.ParallelBilinearTensor
public import TauCeti.Geometry.Manifold.Riemannian.Nil.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import PaperLib.Geometry.Contact.TransSasakianCurvature
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Killing.Basic
import TauCeti.Geometry.Manifold.Riemannian.Nil.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Definitions, K/S/C-Manifolds, Remarks, and Model Witnesses for `arXiv:2010.05548v1`

Formalizes Sections 2 and 3.1 of Punam Gupta and Sanjay Kumar Singh, *"Second Order parallel tensor
on generalized f.pk-space form and hypersurfaces of generalized f.pk-space form"*
(`arXiv:2010.05548v1`):

- Normality tensor `N = [φ, φ] + 2 ∑ dηⁱ ⊗ ξᵢ`, exterior derivative `3 dΦ` of the fundamental
  `2`-form `Φ(X, Y) = g(X, φ Y)`, and `K`-structures, `S`-structures, and `C`-structures
  (`main.tex:120-162`).
- Blair's Levi-Civita covariant-derivative identity for `∇φ`, the derivation of `∇_u ξᵢ = -φ u`
  on any `S`-manifold, and the `s = 1` equivalences with Sasakian and cosymplectic structures
  (`main.tex:146-162`).
- Generalized `f.pk`-space forms, constant `φ`-sectional curvature
  `c = F₁ + 3 F₂`, `S`-space forms (`Remark 3.2`), generalized Sasakian/Kenmotsu/cosymplectic
  reductions for `s = 1` (`Remark 3.3`), and parallel bilinear tensor commutator `\label{eq-H}`
  (`main.tex:173-219`).
- Pseudo-Ricci-symmetric, Ricci-symmetric, Ricci-semisymmetric, and Ricci-flat predicates
  reusing `PaperLib.Geometry.Riemannian.ParallelBilinearTensor`.
- Smooth domain-authentic generalized `f.pk`-space form witnesses: `S³ × ℝ²` (`s = 3, n = 1`),
  `S⁵` (`s = 1, n = 2`), `S⁵ × ℝ` (`s = 2, n = 2`), and Thurston's `TauCeti.Nil` (`s = 1, n = 1`,
  `F₁ = 0, F₂ = -1/4, F₀₀ = 1/4`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes
None in the definitions or witnesses in this module; see `README.md#formalization-notes` for
the paper's theorem-level discrepancies.
-/

public noncomputable section

namespace Papers.arxiv_2010_05548

open Bundle CovariantDerivative FiberBundle FramedGeometry Metric Module VectorField
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti

/-! ### Section 2: Normality, Exterior Derivatives, and K/S/C-Structures -/

section KSCManifolds

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {s : ℕ}

/-- The Nijenhuis torsion `[φ, φ](X, Y)` of the `(1, 1)`-tensor field `φ` of a metric
`f.pk`-structure. -/
def nijenhuisTorsion (S : MetricFPKStructure I M s)
    (X Y : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  mlieBracket I (fun y ↦ S.φ y (X y)) (fun y ↦ S.φ y (Y y)) x +
    S.φ x (S.φ x (mlieBracket I X Y x)) -
    S.φ x (mlieBracket I (fun y ↦ S.φ y (X y)) Y x) -
    S.φ x (mlieBracket I X (fun y ↦ S.φ y (Y y)) x)

/-- Unfolding lemma for `nijenhuisTorsion`. -/
theorem nijenhuisTorsion_def (S : MetricFPKStructure I M s)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    nijenhuisTorsion S X Y x =
      mlieBracket I (fun y ↦ S.φ y (X y)) (fun y ↦ S.φ y (Y y)) x +
        S.φ x (S.φ x (mlieBracket I X Y x)) -
        S.φ x (mlieBracket I (fun y ↦ S.φ y (X y)) Y x) -
        S.φ x (mlieBracket I X (fun y ↦ S.φ y (Y y)) x) := by rfl

/-- Twice the exterior derivative `2 dηⁱ(X, Y) = X(ηⁱ Y) - Y(ηⁱ X) - ηⁱ([X, Y])`. -/
def twoDEta (S : MetricFPKStructure I M s) (i : Fin s)
    (X Y : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  mvfderiv I (fun y ↦ S.η i y (Y y)) x (X x) -
    mvfderiv I (fun y ↦ S.η i y (X y)) x (Y x) - S.η i x (mlieBracket I X Y x)

/-- Unfolding lemma for `twoDEta`. -/
theorem twoDEta_def (S : MetricFPKStructure I M s) (i : Fin s)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    twoDEta S i X Y x = mvfderiv I (fun y ↦ S.η i y (Y y)) x (X x) -
      mvfderiv I (fun y ↦ S.η i y (X y)) x (Y x) - S.η i x (mlieBracket I X Y x) := by rfl

/-- The normality tensor `N(X, Y) = [φ, φ](X, Y) + ∑ i, 2 dηⁱ(X, Y) • ξᵢ`. -/
def normalityTensor (S : MetricFPKStructure I M s)
    (X Y : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  nijenhuisTorsion S X Y x + ∑ i : Fin s, twoDEta S i X Y x • S.ξ i x

/-- Unfolding lemma for `normalityTensor`. -/
theorem normalityTensor_def (S : MetricFPKStructure I M s)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    normalityTensor S X Y x =
      nijenhuisTorsion S X Y x + ∑ i : Fin s, twoDEta S i X Y x • S.ξ i x := by rfl

/-- A metric `f.pk`-structure is *normal* if `N(X, Y) = 0` for all smooth vector fields. -/
def IsNormal (S : MetricFPKStructure I M s) : Prop :=
  ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
    CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, normalityTensor S X Y x = 0

/-- Unfolding lemma for `IsNormal`. -/
theorem isNormal_def (S : MetricFPKStructure I M s) :
    IsNormal S ↔ ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, normalityTensor S X Y x = 0 := Iff.rfl

/-- Characterization of normality in terms of `nijenhuisTorsion` and `twoDEta`. -/
@[simp, grind =]
theorem isNormal_iff (S : MetricFPKStructure I M s) :
    IsNormal S ↔ ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
        nijenhuisTorsion S X Y x + ∑ i : Fin s, twoDEta S i X Y x • S.ξ i x = 0 := by
  rw [isNormal_def]
  simp_rw [normalityTensor_def]

/-- Three times the exterior derivative `3 dΦ(X, Y, Z)` of the fundamental `2`-form `Φ`. -/
def threeDPhi (S : MetricFPKStructure I M s)
    (X Y Z : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  mvfderiv I (fun y ↦ S.fundamentalForm y (Y y) (Z y)) x (X x) +
    mvfderiv I (fun y ↦ S.fundamentalForm y (Z y) (X y)) x (Y x) +
    mvfderiv I (fun y ↦ S.fundamentalForm y (X y) (Y y)) x (Z x) -
    S.fundamentalForm x (mlieBracket I X Y x) (Z x) -
    S.fundamentalForm x (mlieBracket I Y Z x) (X x) -
    S.fundamentalForm x (mlieBracket I Z X x) (Y x)

/-- Unfolding lemma for `threeDPhi`. -/
theorem threeDPhi_def (S : MetricFPKStructure I M s)
    (X Y Z : Π x : M, TangentSpace I x) (x : M) :
    threeDPhi S X Y Z x =
      mvfderiv I (fun y ↦ S.fundamentalForm y (Y y) (Z y)) x (X x) +
        mvfderiv I (fun y ↦ S.fundamentalForm y (Z y) (X y)) x (Y x) +
        mvfderiv I (fun y ↦ S.fundamentalForm y (X y) (Y y)) x (Z x) -
        S.fundamentalForm x (mlieBracket I X Y x) (Z x) -
        S.fundamentalForm x (mlieBracket I Y Z x) (X x) -
        S.fundamentalForm x (mlieBracket I Z X x) (Y x) := by rfl

/-- A metric `f.pk`-structure is a *`K`-structure* if it is normal and its fundamental `2`-form `Φ`
is closed (`3 dΦ = 0`). -/
def IsKStructure (S : MetricFPKStructure I M s) : Prop :=
  IsNormal S ∧ ∀ ⦃X Y Z : Π x : M, TangentSpace I x⦄,
    CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → ∀ x : M, threeDPhi S X Y Z x = 0

/-- Unfolding lemma for `IsKStructure`. -/
theorem isKStructure_def (S : MetricFPKStructure I M s) :
    IsKStructure S ↔ IsNormal S ∧ ∀ ⦃X Y Z : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → ∀ x : M, threeDPhi S X Y Z x = 0 :=
  Iff.rfl

/-- Characterization of `K`-structures. -/
@[simp, grind =]
theorem isKStructure_iff (S : MetricFPKStructure I M s) :
    IsKStructure S ↔ IsNormal S ∧ ∀ ⦃X Y Z : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → ∀ x : M, threeDPhi S X Y Z x = 0 :=
  Iff.rfl

/-- A `K`-structure is an *`S`-structure* if `dηⁱ = Φ` (equivalently `2 dηⁱ = 2 Φ`) for every
structure `1`-form `ηⁱ`. -/
def IsSStructure (S : MetricFPKStructure I M s) : Prop :=
  IsKStructure S ∧ ∀ (i : Fin s) ⦃X Y : Π x : M, TangentSpace I x⦄,
    CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
      twoDEta S i X Y x = 2 * S.fundamentalForm x (X x) (Y x)

/-- Unfolding lemma for `IsSStructure`. -/
theorem isSStructure_def (S : MetricFPKStructure I M s) :
    IsSStructure S ↔ IsKStructure S ∧ ∀ (i : Fin s) ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
        twoDEta S i X Y x = 2 * S.fundamentalForm x (X x) (Y x) := Iff.rfl

/-- Characterization of `S`-structures. -/
@[simp, grind =]
theorem isSStructure_iff (S : MetricFPKStructure I M s) :
    IsSStructure S ↔ IsKStructure S ∧ ∀ (i : Fin s) ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
        twoDEta S i X Y x = 2 * S.fundamentalForm x (X x) (Y x) := Iff.rfl

/-- A `K`-structure is a *`C`-structure* if `dηⁱ = 0` for every structure `1`-form `ηⁱ`. -/
def IsCStructure (S : MetricFPKStructure I M s) : Prop :=
  IsKStructure S ∧ ∀ (i : Fin s) ⦃X Y : Π x : M, TangentSpace I x⦄,
    CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, twoDEta S i X Y x = 0

/-- Unfolding lemma for `IsCStructure`. -/
theorem isCStructure_def (S : MetricFPKStructure I M s) :
    IsCStructure S ↔ IsKStructure S ∧ ∀ (i : Fin s) ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, twoDEta S i X Y x = 0 := Iff.rfl

/-- Characterization of `C`-structures. -/
@[simp, grind =]
theorem isCStructure_iff (S : MetricFPKStructure I M s) :
    IsCStructure S ↔ IsKStructure S ∧ ∀ (i : Fin s) ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, twoDEta S i X Y x = 0 := Iff.rfl

end KSCManifolds

section AlmostContactNormal

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- For `s = 1`, `MetricFPKStructure.ofAlmostContactMetric S` is normal iff `S.IsNormal`. -/
theorem isNormal_ofAlmostContactMetric_iff
    (S : TauCeti.Manifold.AlmostContactMetricStructure I M) :
    IsNormal (MetricFPKStructure.ofAlmostContactMetric S) ↔ S.IsNormal := by
  rw [isNormal_def, TauCeti.Manifold.AlmostContactMetricStructure.isNormal_def]
  refine forall_congr' fun X ↦ forall_congr' fun Y ↦ forall_congr' fun hX ↦
    forall_congr' fun hY ↦ forall_congr' fun x ↦ ?_
  rw [normalityTensor_def, nijenhuisTorsion_def, Fin.sum_univ_one,
    TauCeti.Manifold.AlmostContactMetricStructure.normalityTensor_def,
    TauCeti.Manifold.AlmostContactMetricStructure.nijenhuisTorsion_def,
    TauCeti.Manifold.AlmostContactMetricStructure.twoDEta_def, twoDEta_def]
  simp only [MetricFPKStructure.ofAlmostContactMetric_φ,
    MetricFPKStructure.ofAlmostContactMetric_ξ, MetricFPKStructure.ofAlmostContactMetric_η]

end AlmostContactNormal

section BlairCovariant

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {s : ℕ}

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem mdifferentiableAt_φ_apply (S : MetricFPKStructure I M s)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    MDiffAt (T% fun y ↦ S.φ y (X y)) x :=
  (S.contMDiff_φ_apply' hX).contMDiffAt.mdifferentiableAt (by simp)

private theorem mdifferentiableAt_inner_bundle
    {U V : Π y : M, TangentSpace I y} (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V)) (x : M) :
    MDiffAt (fun y ↦ inner ℝ (U y) (V y)) x :=
  (ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) hU hV :
    ContMDiff I 𝓘(ℝ) ∞ _).contMDiffAt.mdifferentiableAt (by simp)

private theorem mdifferentiableAt_η_apply (S : MetricFPKStructure I M s) (i : Fin s)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    MDiffAt (fun y ↦ S.η i y (X y)) x :=
  ((S.contMDiff_η_apply i hX).contMDiffAt).mdifferentiableAt (by simp)

section BlairSmooth

variable [FiniteDimensional ℝ E]

/-- The Levi-Civita covariant derivative `(∇_X φ)(Y) = ∇_X(φ Y) - φ(∇_X Y)`. -/
def covDerivPhi (S : MetricFPKStructure I M s)
    (X Y : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  leviCivitaConnection I M (fun y ↦ S.φ y (Y y)) x (X x) -
    S.φ x (leviCivitaConnection I M Y x (X x))

/-- Unfolding lemma for `covDerivPhi`. -/
theorem covDerivPhi_def (S : MetricFPKStructure I M s)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    covDerivPhi S X Y x =
      leviCivitaConnection I M (fun y ↦ S.φ y (Y y)) x (X x) -
        S.φ x (leviCivitaConnection I M Y x (X x)) := by rfl

/-- Section 2 Blair–Koszul identity for `2 ⟪(∇_X φ)Y, Z⟫` on any smooth metric `f.pk`-manifold
(`main.tex:153-159`). -/
theorem two_mul_inner_covDerivPhi_eq (S : MetricFPKStructure I M s)
    {X Y Z : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    2 * inner ℝ (covDerivPhi S X Y x) (Z x) =
      threeDPhi S X (fun y ↦ S.φ y (Y y)) (fun y ↦ S.φ y (Z y)) x - threeDPhi S X Y Z x +
        inner ℝ (normalityTensor S Y Z x) (S.φ x (X x)) +
        ∑ j : Fin s,
          (twoDEta S j (fun y ↦ S.φ y (Y y)) Z x * S.η j x (X x) -
            twoDEta S j (fun y ↦ S.φ y (Z y)) Y x * S.η j x (X x) +
            twoDEta S j (fun y ↦ S.φ y (Y y)) X x * S.η j x (Z x) -
            twoDEta S j (fun y ↦ S.φ y (Z y)) X x * S.η j x (Y x)) := by
  have hmd : ∀ {W : Π y : M, TangentSpace I y}, CMDiff ∞ (T% W) → MDiffAt (T% W) x :=
    fun hW ↦ hW.contMDiffAt.mdifferentiableAt (by simp)
  have hcov_lhs : 2 * inner ℝ (covDerivPhi S X Y x) (Z x) =
      TauCeti.Manifold.koszul I X (fun y ↦ S.φ y (Y y)) Z x +
        TauCeti.Manifold.koszul I X Y (fun y ↦ S.φ y (Z y)) x := by
    rw [covDerivPhi_def, inner_sub_left, S.inner_φ_left, sub_neg_eq_add, mul_add,
      two_inner_leviCivitaConnection_eq_koszul (hmd hX)
        (mdifferentiableAt_φ_apply S hY x) (hmd hZ),
      two_inner_leviCivitaConnection_eq_koszul (hmd hX) (hmd hY)
        (mdifferentiableAt_φ_apply S hZ x)]
  have hΦ_φY_φZ : (fun y ↦ S.fundamentalForm y (S.φ y (Y y)) (S.φ y (Z y))) =
      fun y ↦ S.fundamentalForm y (Y y) (Z y) := by
    funext y
    rw [S.fundamentalForm_def, S.fundamentalForm_def, S.inner_φ_φ]
    simp [S.η_φ]
  have hΦ_φZ_X : (fun y ↦ S.fundamentalForm y (S.φ y (Z y)) (X y)) =
      (fun y ↦ inner ℝ (Z y) (X y)) - fun y ↦ ∑ i : Fin s, S.η i y (Z y) * S.η i y (X y) := by
    funext y
    rw [Pi.sub_apply, S.fundamentalForm_def, S.inner_φ_φ]
  have hΦ_X_φY : (fun y ↦ S.fundamentalForm y (X y) (S.φ y (Y y))) =
      -(fun y ↦ inner ℝ (X y) (Y y)) + fun y ↦ ∑ i : Fin s, S.η i y (X y) * S.η i y (Y y) := by
    funext y
    rw [Pi.add_apply, Pi.neg_apply, S.fundamentalForm_def, S.φ_apply_φ, inner_add_right,
      inner_neg_right, inner_sum]
    simp only [real_inner_smul_right, S.inner_ξ_right]
    refine congrArg (-inner ℝ (X y) (Y y) + ·) (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
  have hηsum_md (U V : Π y : M, TangentSpace I y) (hU : CMDiff ∞ (T% U))
      (hV : CMDiff ∞ (T% V)) (t : Finset (Fin s)) :
      MDiffAt (fun y ↦ ∑ i ∈ t, S.η i y (U y) * S.η i y (V y)) x := by
    classical
    induction t using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact (contMDiff_const :
        ContMDiff I 𝓘(ℝ) ∞ (fun _ : M ↦ (0 : ℝ))).contMDiffAt.mdifferentiableAt (by simp)
    | @insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((mdifferentiableAt_η_apply S a hU x).mul (mdifferentiableAt_η_apply S a hV x)).add ih
  have hηsum_d (U V : Π y : M, TangentSpace I y) (hU : CMDiff ∞ (T% U))
      (hV : CMDiff ∞ (T% V)) (w : TangentSpace I x) :
      mvfderiv I (fun y ↦ ∑ i : Fin s, S.η i y (U y) * S.η i y (V y)) x w =
        ∑ i : Fin s, (S.η i x (U x) * mvfderiv I (fun y ↦ S.η i y (V y)) x w +
          S.η i x (V x) * mvfderiv I (fun y ↦ S.η i y (U y)) x w) := by
    classical
    have hgen : ∀ t : Finset (Fin s),
        mvfderiv I (fun y ↦ ∑ i ∈ t, S.η i y (U y) * S.η i y (V y)) x w =
          ∑ i ∈ t, (S.η i x (U x) * mvfderiv I (fun y ↦ S.η i y (V y)) x w +
            S.η i x (V x) * mvfderiv I (fun y ↦ S.η i y (U y)) x w) := by
      intro t
      induction t using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty, mvfderiv_const, zero_apply]
      | @insert a t ha ih =>
        have ha_md : MDiffAt (fun y ↦ S.η a y (U y) * S.η a y (V y)) x :=
          (mdifferentiableAt_η_apply S a hU x).mul (mdifferentiableAt_η_apply S a hV x)
        have hsum_fn : (fun y ↦ ∑ i ∈ insert a t, S.η i y (U y) * S.η i y (V y)) =
            (fun y ↦ S.η a y (U y) * S.η a y (V y)) +
              fun y ↦ ∑ i ∈ t, S.η i y (U y) * S.η i y (V y) :=
          funext fun y ↦ Finset.sum_insert ha
        have hmul_fn : (fun y ↦ S.η a y (U y) * S.η a y (V y)) =
            (fun y ↦ S.η a y (U y)) * (fun y ↦ S.η a y (V y)) := rfl
        rw [hsum_fn, mvfderiv_add ha_md (hηsum_md U V hU hV t), add_apply, Finset.sum_insert ha,
          ih, hmul_fn,
          mvfderiv_mul (mdifferentiableAt_η_apply S a hU x) (mdifferentiableAt_η_apply S a hV x)]
        simp only [add_apply, smul_apply, smul_eq_mul]
    exact hgen Finset.univ
  have hd_φZ_X : mvfderiv I (fun y ↦ S.fundamentalForm y (S.φ y (Z y)) (X y)) x (S.φ x (Y x)) =
      mvfderiv I (fun y ↦ inner ℝ (Z y) (X y)) x (S.φ x (Y x)) -
        ∑ i : Fin s, (S.η i x (Z x) * mvfderiv I (fun y ↦ S.η i y (X y)) x (S.φ x (Y x)) +
          S.η i x (X x) * mvfderiv I (fun y ↦ S.η i y (Z y)) x (S.φ x (Y x))) := by
    rw [hΦ_φZ_X, mvfderiv_sub (mdifferentiableAt_inner_bundle hZ hX x)
        (hηsum_md Z X hZ hX Finset.univ),
      sub_apply, hηsum_d Z X hZ hX]
  have hd_X_φY : mvfderiv I (fun y ↦ S.fundamentalForm y (X y) (S.φ y (Y y))) x (S.φ x (Z x)) =
      -mvfderiv I (fun y ↦ inner ℝ (X y) (Y y)) x (S.φ x (Z x)) +
        ∑ i : Fin s, (S.η i x (X x) * mvfderiv I (fun y ↦ S.η i y (Y y)) x (S.φ x (Z x)) +
          S.η i x (Y x) * mvfderiv I (fun y ↦ S.η i y (X y)) x (S.φ x (Z x))) := by
    rw [hΦ_X_φY, mvfderiv_add (mdifferentiableAt_inner_bundle hX hY x).neg
        (hηsum_md X Y hX hY Finset.univ),
      add_apply, mvfderiv_neg, neg_apply, hηsum_d X Y hX hY]
  have hK : ∀ (U V : Π y : M, TangentSpace I y),
      (fun y ↦ inner ℝ (S.φ y (U y)) (V y)) = -(fun y ↦ S.fundamentalForm y (U y) (V y)) :=
    fun U V ↦ funext fun y ↦ by rw [Pi.neg_apply, S.fundamentalForm_def, S.inner_φ_left]
  have hdecomp : ∀ w : TangentSpace I x,
      inner ℝ w (X x) = inner ℝ (S.φ x w) (S.φ x (X x)) + ∑ i : Fin s, S.η i x w * S.η i x (X x) :=
    fun w ↦ by rw [S.inner_φ_φ]; ring
  have hN_ξ : inner ℝ (∑ i : Fin s, twoDEta S i Y Z x • S.ξ i x) (S.φ x (X x)) = 0 := by
    simp only [sum_inner, real_inner_smul_left, S.inner_ξ_left, S.η_φ, mul_zero,
      Finset.sum_const_zero]
  rw [hcov_lhs, TauCeti.Manifold.koszul_apply, TauCeti.Manifold.koszul_apply,
    hK Y Z, hK Z X, mvfderiv_neg, mvfderiv_neg, threeDPhi_def, threeDPhi_def,
    hΦ_φY_φZ, hd_φZ_X, hd_X_φY, normalityTensor_def, nijenhuisTorsion_def, inner_add_left,
    hN_ξ, add_zero]
  simp only [twoDEta_def, mvfderiv_const, zero_apply, sub_zero, neg_apply,
    S.fundamentalForm_def, S.φ_apply_φ, inner_add_right, inner_neg_right, inner_sum,
    real_inner_smul_right, inner_add_left, inner_sub_left, sum_inner, real_inner_smul_left,
    S.inner_ξ_right, S.inner_ξ_left, S.η_φ, mul_zero, Finset.sum_const_zero, add_zero,
    hdecomp (mlieBracket I (fun y ↦ S.φ y (Y y)) Z x),
    hdecomp (mlieBracket I Y (fun y ↦ S.φ y (Z y)) x)]
  rw [mlieBracket_swap_apply (V := fun y ↦ S.φ y (Z y)) (W := X),
    mlieBracket_swap_apply (V := Z) (W := X),
    mlieBracket_swap_apply (V := fun y ↦ S.φ y (Y y)) (W := X),
    mlieBracket_swap_apply (V := fun y ↦ S.φ y (Z y)) (W := Y),
    S.inner_φ_right x (mlieBracket I X Z x) (Y x),
    S.inner_φ_right x (-mlieBracket I X Z x) (Y x)]
  simp only [inner_neg_left, inner_neg_right, map_neg, neg_neg, sub_neg_eq_add, add_mul, sub_mul,
    neg_mul, mul_comm (S.η _ x (X x)) _, mul_comm (S.η _ x (Y x)) _,
    mul_comm (S.η _ x (Z x)) _, real_inner_comm (S.φ x (X x)) _,
    real_inner_comm (S.φ x (Z x)) _]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

/-- On any `S`-manifold, the Levi-Civita covariant derivative of each characteristic vector field
satisfies `∇_u ξᵢ = -φ u` (`main.tex:160-161`). -/
theorem IsSStructure.covDeriv_ξ [T2Space M] {S : MetricFPKStructure I M s} (hS : IsSStructure S)
    (i : Fin s) (x : M) (u : TangentSpace I x) :
    leviCivitaConnection I M (S.ξ i) x u = -S.φ x u := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero (I := I) (M := M)
  have hnorm : IsNormal S := hS.1.1
  have hdPhi := hS.1.2
  have hdEta := hS.2
  -- Step 1: `∇_u ξ_i` is orthogonal to every `ξ_j` (`η_j(∇_u ξ_i) = 0`).
  have h_orth : ∀ j : Fin s, S.η j x (leviCivitaConnection I M (S.ξ i) x u) = 0 := by
    intro j
    obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
    have hξi := S.contMDiff_ξ' i
    have hξj := S.contMDiff_ξ' j
    have hbr_orth : ∀ k : Fin s, S.η k x (mlieBracket I (S.ξ j) (S.ξ i) x) = 0 := by
      intro k
      have h2 := hdEta k hξj hξi x
      have hconst1 : (fun y ↦ S.η k y (S.ξ i y)) = fun _ ↦ (if k = i then 1 else 0) :=
        funext fun y ↦ S.η_ξ k i y
      have hconst2 : (fun y ↦ S.η k y (S.ξ j y)) = fun _ ↦ (if k = j then 1 else 0) :=
        funext fun y ↦ S.η_ξ k j y
      simp only [twoDEta_def, hconst1, hconst2, mvfderiv_const, zero_apply, sub_self, zero_sub,
        S.fundamentalForm_def, S.φ_ξ, inner_zero_right, mul_zero] at h2
      linarith
    have hbr_zero : mlieBracket I (S.ξ j) (S.ξ i) x = 0 := by
      have hN := hnorm hξj hξi x
      have h2zero : ∀ k : Fin s, twoDEta S k (S.ξ j) (S.ξ i) x = 0 := by
        intro k
        have hk := hdEta k hξj hξi x
        rw [S.fundamentalForm_def, S.φ_ξ, inner_zero_right, mul_zero] at hk
        exact hk
      have hφ_zero : (fun y ↦ S.φ y (S.ξ i y)) = 0 := funext fun y ↦ S.φ_ξ i y
      have hφ_zero' : (fun y ↦ S.φ y (S.ξ j y)) = 0 := funext fun y ↦ S.φ_ξ j y
      simp only [normalityTensor_def, nijenhuisTorsion_def, h2zero, zero_smul,
        Finset.sum_const_zero, add_zero, hφ_zero, hφ_zero', mlieBracket_zero_left,
        mlieBracket_zero_right, Pi.zero_apply, zero_add, map_zero, sub_zero] at hN
      have hbr_exp := S.φ_apply_φ x (mlieBracket I (S.ξ j) (S.ξ i) x)
      rw [hN] at hbr_exp
      simp only [hbr_orth, zero_smul, Finset.sum_const_zero, add_zero, zero_eq_neg] at hbr_exp
      exact hbr_exp
    have h2_jX := hdEta j hX hξi x
    have hconst_ji : (fun y ↦ S.η j y (S.ξ i y)) = fun _ ↦ (if j = i then 1 else 0) :=
      funext fun y ↦ S.η_ξ j i y
    have hfun_η : (fun y ↦ S.η j y (X y)) = fun y ↦ inner ℝ (X y) (S.ξ j y) :=
      funext fun y ↦ (S.inner_ξ_right y (X y) j).symm
    rw [twoDEta_def, hconst_ji, mvfderiv_const, zero_apply, zero_sub, hfun_η,
      hmc.mvfderiv_inner_eq (S.ξ i) (hX.mdifferentiable (by simp) x)
        (hξj.mdifferentiable (by simp) x),
      S.fundamentalForm_def, S.φ_ξ, inner_zero_right, mul_zero] at h2_jX
    dsimp only at h2_jX
    have htor_ji : leviCivitaConnection I M (S.ξ i) x (S.ξ j x) -
        leviCivitaConnection I M (S.ξ j) x (S.ξ i x) = mlieBracket I (S.ξ j) (S.ξ i) x :=
      ((leviCivitaConnection I M).torsion_eq_zero_iff.mp ht)
        (hξj.mdifferentiable (by simp) x) (hξi.mdifferentiable (by simp) x)
    rw [hbr_zero, sub_eq_zero] at htor_ji
    have hconst_ij : (fun y ↦ inner ℝ (S.ξ i y) (S.ξ j y)) = fun _ ↦ (if i = j then 1 else 0) :=
      funext fun y ↦ S.inner_ξ_ξ y i j
    have hmet_ij := hmc.mvfderiv_inner_eq X (hξi.mdifferentiable (by simp) x)
      (hξj.mdifferentiable (by simp) x)
    dsimp only at hmet_ij
    rw [hconst_ij, mvfderiv_const, zero_apply, hXu] at hmet_ij
    have h1 : inner ℝ (leviCivitaConnection I M (S.ξ i) x u) (S.ξ j x) =
        -inner ℝ (leviCivitaConnection I M (S.ξ j) x u) (S.ξ i x) := by
      have hcomm : inner ℝ (S.ξ i x) (leviCivitaConnection I M (S.ξ j) x u) =
          inner ℝ (leviCivitaConnection I M (S.ξ j) x u) (S.ξ i x) := real_inner_comm _ _
      linarith
    have h2_iX := hdEta i hX hξj x
    have hconst_ij' : (fun y ↦ S.η i y (S.ξ j y)) = fun _ ↦ (if i = j then 1 else 0) :=
      funext fun y ↦ S.η_ξ i j y
    have hfun_ηi : (fun y ↦ S.η i y (X y)) = fun y ↦ inner ℝ (X y) (S.ξ i y) :=
      funext fun y ↦ (S.inner_ξ_right y (X y) i).symm
    rw [twoDEta_def, hconst_ij', mvfderiv_const, zero_apply, zero_sub, hfun_ηi,
      hmc.mvfderiv_inner_eq (S.ξ j) (hX.mdifferentiable (by simp) x)
        (hξi.mdifferentiable (by simp) x),
      S.fundamentalForm_def, S.φ_ξ, inner_zero_right, mul_zero] at h2_iX
    dsimp only at h2_iX
    have htor_Xj : leviCivitaConnection I M (S.ξ j) x (X x) -
        leviCivitaConnection I M X x (S.ξ j x) = mlieBracket I X (S.ξ j) x :=
      ((leviCivitaConnection I M).torsion_eq_zero_iff.mp ht)
        (hX.mdifferentiable (by simp) x) (hξj.mdifferentiable (by simp) x)
    have htor_Xi : leviCivitaConnection I M (S.ξ i) x (X x) -
        leviCivitaConnection I M X x (S.ξ i x) = mlieBracket I X (S.ξ i) x :=
      ((leviCivitaConnection I M).torsion_eq_zero_iff.mp ht)
        (hX.mdifferentiable (by simp) x) (hξi.mdifferentiable (by simp) x)
    have hsym_j : inner ℝ (leviCivitaConnection I M (S.ξ i) x (S.ξ j x)) u =
        -inner ℝ (leviCivitaConnection I M (S.ξ j) x u) (S.ξ i x) := by
      rw [← htor_Xj, ← S.inner_ξ_right x _ i, inner_sub_left, hXu] at h2_iX
      have hcomm : inner ℝ u (leviCivitaConnection I M (S.ξ i) x (S.ξ j x)) =
          inner ℝ (leviCivitaConnection I M (S.ξ i) x (S.ξ j x)) u := real_inner_comm _ _
      linarith
    have hsym_i : -inner ℝ (leviCivitaConnection I M (S.ξ i) x u) (S.ξ j x) =
        inner ℝ (leviCivitaConnection I M (S.ξ i) x (S.ξ j x)) u := by
      rw [← htor_Xi, ← S.inner_ξ_right x _ j, inner_sub_left, ← htor_ji, hXu] at h2_jX
      have hcomm : inner ℝ u (leviCivitaConnection I M (S.ξ i) x (S.ξ j x)) =
          inner ℝ (leviCivitaConnection I M (S.ξ i) x (S.ξ j x)) u := real_inner_comm _ _
      linarith
    rw [← S.inner_ξ_right x _ j]
    linarith
  -- Step 2: By Blair–Koszul at `(X, ξ_i, Z)`, `⟪∇_u ξ_i, φ z⟫ = -⟪φ u, φ z⟫`.
  have h_inner_φ : ∀ z : TangentSpace I x,
      inner ℝ (leviCivitaConnection I M (S.ξ i) x u) (S.φ x z) =
        -inner ℝ (S.φ x u) (S.φ x z) := by
    intro z
    obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
    obtain ⟨Z, hZ, hZz⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ z
    have hφY : (fun y ↦ S.φ y (S.ξ i y)) = 0 := funext fun y ↦ S.φ_ξ i y
    have hφZ : CMDiff ∞ (T% fun y ↦ S.φ y (Z y)) := S.contMDiff_φ_apply' hZ
    have hbk := two_mul_inner_covDerivPhi_eq S hX (S.contMDiff_ξ' i) hZ x
    have h3_1 : threeDPhi S X (fun y ↦ S.φ y (S.ξ i y)) (fun y ↦ S.φ y (Z y)) x = 0 := by
      have h0 : CMDiff ∞ (T% (fun y : M ↦ S.φ y (S.ξ i y))) :=
        S.contMDiff_φ_apply' (S.contMDiff_ξ' i)
      exact hdPhi hX h0 hφZ x
    have h3_2 : threeDPhi S X (S.ξ i) Z x = 0 := hdPhi hX (S.contMDiff_ξ' i) hZ x
    have hN0 : normalityTensor S (S.ξ i) Z x = 0 := hnorm (S.contMDiff_ξ' i) hZ x
    rw [h3_1, h3_2, hN0] at hbk
    simp only [sub_zero, inner_zero_left, add_zero] at hbk
    have hcov_lhs : covDerivPhi S X (S.ξ i) x =
        -S.φ x (leviCivitaConnection I M (S.ξ i) x (X x)) := by
      rw [covDerivPhi_def, hφY,
        ((leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)).zero
          (Set.mem_univ x), zero_apply, zero_sub]
    have hterm1 (j : Fin s) : twoDEta S j (fun y ↦ S.φ y (S.ξ i y)) Z x = 0 := by
      have h0 := hdEta j (S.contMDiff_φ_apply' (S.contMDiff_ξ' i)) hZ x
      rw [S.fundamentalForm_def, S.φ_ξ, inner_zero_left, mul_zero] at h0
      exact h0
    have hterm2 (j : Fin s) : twoDEta S j (fun y ↦ S.φ y (Z y)) (S.ξ i) x = 0 := by
      have h0 := hdEta j hφZ (S.contMDiff_ξ' i) x
      rw [S.fundamentalForm_def, S.φ_ξ, inner_zero_right, mul_zero] at h0
      exact h0
    have hterm3 (j : Fin s) : twoDEta S j (fun y ↦ S.φ y (S.ξ i y)) X x = 0 := by
      have h0 := hdEta j (S.contMDiff_φ_apply' (S.contMDiff_ξ' i)) hX x
      rw [S.fundamentalForm_def, S.φ_ξ, inner_zero_left, mul_zero] at h0
      exact h0
    have hterm4 (j : Fin s) : twoDEta S j (fun y ↦ S.φ y (Z y)) X x =
        2 * S.fundamentalForm x (S.φ x (Z x)) (X x) :=
      hdEta j hφZ hX x
    simp only [hterm1, hterm2, hterm3, hterm4, zero_mul, sub_zero, add_zero, zero_sub,
      S.η_ξ, mul_ite, mul_one, mul_zero, Finset.sum_neg_distrib,
      hcov_lhs, inner_neg_left, S.inner_φ_left, neg_neg,
      S.fundamentalForm_def] at hbk
    rw [hXu, hZz] at hbk
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hbk
    have h_inner_φ_eq : inner ℝ z (S.φ x (S.φ x u)) = -inner ℝ (S.φ x u) (S.φ x z) := by
      rw [S.inner_φ_right, real_inner_comm]
    linarith
  -- Step 3: combine `η_j(∇_u ξ_i) = 0` and `⟪∇_u ξ_i, φ z⟫ = -⟪φ u, φ z⟫`.
  refine ext_inner_right ℝ fun v ↦ ?_
  have hv : v = -S.φ x (S.φ x v) + ∑ j : Fin s, S.η j x v • S.ξ j x := by
    rw [S.φ_apply_φ]; abel
  conv_lhs => rw [hv, inner_add_right, inner_neg_right, inner_sum]
  simp only [real_inner_smul_right, S.inner_ξ_right, h_orth, mul_zero, Finset.sum_const_zero,
    add_zero, h_inner_φ (S.φ x v), neg_neg]
  rw [S.φ_apply_φ, inner_add_right, inner_neg_right, inner_sum]
  simp only [real_inner_smul_right, S.inner_ξ_right, S.η_φ, mul_zero, Finset.sum_const_zero,
    add_zero, inner_neg_left]

/-- Helper expressing `3 dΦ(X, Y, Z)` via `covDerivPhi`:
`3 dΦ(X, Y, Z) = ⟪Y, (∇_X φ) Z⟫ + ⟪Z, (∇_Y φ) X⟫ + ⟪X, (∇_Z φ) Y⟫`. -/
private theorem threeDPhi_eq_covDerivPhi (S : MetricFPKStructure I M s)
    {X Y Z : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    threeDPhi S X Y Z x =
      inner ℝ (Y x) (covDerivPhi S X Z x) +
        inner ℝ (Z x) (covDerivPhi S Y X x) +
        inner ℝ (X x) (covDerivPhi S Z Y x) := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero (I := I) (M := M)
  have hmd : ∀ {W : Π y : M, TangentSpace I y}, CMDiff ∞ (T% W) → MDiffAt (T% W) x :=
    fun hW ↦ hW.contMDiffAt.mdifferentiableAt (by simp)
  have hterm (A B C : Π y : M, TangentSpace I y) (hA : CMDiff ∞ (T% A))
      (hB : CMDiff ∞ (T% B)) (hC : CMDiff ∞ (T% C)) :
      mvfderiv I (fun y ↦ S.fundamentalForm y (B y) (C y)) x (A x) =
        S.fundamentalForm x (leviCivitaConnection I M B x (A x)) (C x) +
          S.fundamentalForm x (B x) (leviCivitaConnection I M C x (A x)) +
          inner ℝ (B x) (covDerivPhi S A C x) := by
    have hΦ : (fun y ↦ S.fundamentalForm y (B y) (C y)) =
        fun y ↦ inner ℝ (B y) (S.φ y (C y)) :=
      funext fun y ↦ S.fundamentalForm_def y (B y) (C y)
    rw [hΦ, hmc.mvfderiv_inner_eq A (hmd hB) (mdifferentiableAt_φ_apply S hC x)]
    dsimp only
    rw [covDerivPhi_def, inner_sub_right, S.fundamentalForm_def, S.fundamentalForm_def]
    ring
  have htor (A B : Π y : M, TangentSpace I y) (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
      mlieBracket I A B x =
        leviCivitaConnection I M B x (A x) - leviCivitaConnection I M A x (B x) :=
    (((leviCivitaConnection I M).torsion_eq_zero_iff.mp ht) (hmd hA) (hmd hB)).symm
  rw [threeDPhi_def, hterm X Y Z hX hY hZ, hterm Y Z X hY hZ hX, hterm Z X Y hZ hX hY,
    htor X Y hX hY, htor Y Z hY hZ, htor Z X hZ hX]
  simp only [S.fundamentalForm_def, inner_sub_left]
  rw [S.inner_φ_right x (leviCivitaConnection I M X x (Y x)) (Z x),
    S.inner_φ_right x (leviCivitaConnection I M Y x (Z x)) (X x),
    S.inner_φ_right x (leviCivitaConnection I M Z x (X x)) (Y x),
    real_inner_comm (S.φ x (leviCivitaConnection I M X x (Y x))) (Z x),
    real_inner_comm (S.φ x (leviCivitaConnection I M Y x (Z x))) (X x),
    real_inner_comm (S.φ x (leviCivitaConnection I M Z x (X x))) (Y x)]
  ring

/-- For `s = 1`, `MetricFPKStructure.ofAlmostContactMetric S` is an `S`-structure iff
`S.IsSasakian` (`main.tex:146-148`). -/
theorem isSStructure_ofAlmostContactMetric_iff [T2Space M]
    (S : TauCeti.Manifold.AlmostContactMetricStructure I M) :
    IsSStructure (MetricFPKStructure.ofAlmostContactMetric S) ↔ S.IsSasakian := by
  rw [isSStructure_iff, isKStructure_iff, isNormal_ofAlmostContactMetric_iff,
    TauCeti.Manifold.AlmostContactMetricStructure.isSasakian_iff,
    TauCeti.Manifold.AlmostContactMetricStructure.isContactMetric_iff_twoDEta]
  constructor
  · rintro ⟨⟨hN, _⟩, hη⟩
    refine ⟨fun X Y hX hY x ↦ ?_, hN⟩
    have h0 := hη 0 hX hY x
    simpa [twoDEta_def, TauCeti.Manifold.AlmostContactMetricStructure.twoDEta_def,
      MetricFPKStructure.fundamentalForm_def,
      TauCeti.Manifold.AlmostContactMetricStructure.fundamentalForm_def] using h0
  · rintro ⟨hc, hN⟩
    refine ⟨⟨hN, fun X Y Z hX hY hZ x ↦ ?_⟩, fun i X Y hX hY x ↦ ?_⟩
    · have hS : S.IsSasakian :=
        ⟨(TauCeti.Manifold.AlmostContactMetricStructure.isContactMetric_iff_twoDEta S).mpr hc, hN⟩
      have hcov : ∀ ⦃A B : Π y : M, TangentSpace I y⦄,
          CMDiff ∞ (T% A) → CMDiff ∞ (T% B) → ∀ y : M,
          covDerivPhi (MetricFPKStructure.ofAlmostContactMetric S) A B y =
            inner ℝ (A y) (B y) • S.ξ y - S.η y (B y) • A y := by
        intro A B hA hB y
        have h1 := hS.covDerivPhi_eq hA hB y
        simpa [covDerivPhi_def, TauCeti.Manifold.AlmostContactMetricStructure.covDerivPhi_def]
          using h1
      rw [threeDPhi_eq_covDerivPhi (MetricFPKStructure.ofAlmostContactMetric S) hX hY hZ x,
        hcov hX hZ x, hcov hY hX x, hcov hZ hY x]
      simp only [inner_sub_right, real_inner_smul_right, S.inner_ξ_right]
      ring
    · have h0 := hc hX hY x
      simpa [twoDEta_def, TauCeti.Manifold.AlmostContactMetricStructure.twoDEta_def,
        MetricFPKStructure.fundamentalForm_def,
        TauCeti.Manifold.AlmostContactMetricStructure.fundamentalForm_def] using h0

/-- For `s = 1`, `MetricFPKStructure.ofAlmostContactMetric S` is a `C`-structure iff
`S.IsCosymplectic` (`main.tex:146-148`). -/
theorem isCStructure_ofAlmostContactMetric_iff [T2Space M]
    (S : TauCeti.Manifold.AlmostContactMetricStructure I M) :
    IsCStructure (MetricFPKStructure.ofAlmostContactMetric S) ↔ S.IsCosymplectic := by
  rw [isCStructure_iff, isKStructure_iff, isNormal_ofAlmostContactMetric_iff,
    TauCeti.Manifold.AlmostContactMetricStructure.isCosymplectic_iff]
  constructor
  · rintro ⟨⟨hN, hdPhi⟩, hη⟩ X Y hX hY x
    refine ext_inner_right ℝ fun z ↦ ?_
    obtain ⟨Z, hZ, hZz⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ z
    have hbk := two_mul_inner_covDerivPhi_eq (MetricFPKStructure.ofAlmostContactMetric S)
      hX hY hZ x
    have hN0 := (isNormal_ofAlmostContactMetric_iff S).mpr hN hY hZ x
    have hφY := (MetricFPKStructure.ofAlmostContactMetric S).contMDiff_φ_apply' hY
    have hφZ := (MetricFPKStructure.ofAlmostContactMetric S).contMDiff_φ_apply' hZ
    have h2_0 : ∀ {A B : Π y : M, TangentSpace I y},
        CMDiff ∞ (T% A) → CMDiff ∞ (T% B) →
        twoDEta (MetricFPKStructure.ofAlmostContactMetric S) 0 A B x = 0 :=
      fun hA hB ↦ hη 0 hA hB x
    rw [hdPhi hX hφY hφZ x, hdPhi hX hY hZ x, hN0,
      Fin.sum_univ_one, h2_0 hφY hZ, h2_0 hφZ hY, h2_0 hφY hX, h2_0 hφZ hX] at hbk
    simp only [sub_self, inner_zero_left, add_zero, zero_mul] at hbk
    rw [inner_zero_left, ← hZz]
    have hbk' : 2 * inner ℝ (S.covDerivPhi X Y x) (Z x) = 0 := by
      simpa [covDerivPhi_def,
        TauCeti.Manifold.AlmostContactMetricStructure.covDerivPhi_def] using hbk
    linarith
  · intro hC
    have hcos : S.IsCosymplectic := S.isCosymplectic_iff.mpr hC
    refine ⟨⟨hcos.isNormal, fun X Y Z hX hY hZ x ↦ ?_⟩, fun i X Y hX hY x ↦ ?_⟩
    · rw [threeDPhi_eq_covDerivPhi (MetricFPKStructure.ofAlmostContactMetric S) hX hY hZ x]
      have hcov : ∀ {A B : Π y : M, TangentSpace I y},
          CMDiff ∞ (T% A) → CMDiff ∞ (T% B) →
          covDerivPhi (MetricFPKStructure.ofAlmostContactMetric S) A B x = 0 := by
        intro A B hA hB
        simpa [covDerivPhi_def, TauCeti.Manifold.AlmostContactMetricStructure.covDerivPhi_def]
          using hC hA hB x
      rw [hcov hX hZ, hcov hY hX, hcov hZ hY]
      simp
    · have h2 : S.twoDEta X Y x = 0 := by
        rw [S.twoDEta_eq_covDerivEta hX hY x, hcos.covDerivEta_eq X hY x,
          hcos.covDerivEta_eq Y hX x]
        simp
      simpa [twoDEta_def, TauCeti.Manifold.AlmostContactMetricStructure.twoDEta_def] using h2

end BlairSmooth

end BlairCovariant

/-! ### Section 3: Generalized f.pk-Space Forms, Remarks, and Parallel Tensor Equation -/

section RemarksAndDefinitions

section PointwiseRemarks

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {s : ℕ}

/-- Pointwise `φ`-sectional curvature of a generalized `f.pk`-space form equals `F₁ + 3 F₂`
(`main.tex:188-190`). -/
theorem phiSectionalCurvature_eq {S : MetricFPKStructure I M s} {F₁ F₂ : M → ℝ}
    {F : Fin s → Fin s → M → ℝ} (h : IsGeneralizedFPKSpaceForm S F₁ F₂ F) (x : M)
    {u : TangentSpace I x} (hu_norm : ‖u‖ = 1) (hu_ker : ∀ i : Fin s, S.η i x u = 0) :
    inner ℝ ((leviCivitaConnection I M).curvatureTensor x u (S.φ x u) (S.φ x u)) u =
      F₁ x + 3 * F₂ x :=
  h.curvatureTensor_φ_section x hu_norm hu_ker

/-- An *`S`-space form* of rank `s` and `φ`-sectional curvature function `c : M → ℝ` is an
`S`-manifold satisfying the generalized `f.pk`-space form curvature tensor identity with
`F₁ = (c + 3 s)/4`, `F₂ = (c - s)/4`, and `F_{ij} = 1`
(`Remark 3.2`, `main.tex:193-199`). -/
def IsSSpaceForm (S : MetricFPKStructure I M s) (c : M → ℝ) : Prop :=
  IsSStructure S ∧
    IsGeneralizedFPKSpaceForm S (fun x ↦ (c x + 3 * (s : ℝ)) / 4)
      (fun x ↦ (c x - (s : ℝ)) / 4) (fun _ _ _ ↦ 1)

/-- Unfolding lemma for `IsSSpaceForm`. -/
theorem isSSpaceForm_def (S : MetricFPKStructure I M s) (c : M → ℝ) :
    IsSSpaceForm S c ↔
      IsSStructure S ∧
        IsGeneralizedFPKSpaceForm S (fun x ↦ (c x + 3 * (s : ℝ)) / 4)
          (fun x ↦ (c x - (s : ℝ)) / 4) (fun _ _ _ ↦ 1) := Iff.rfl

/-- Characterization of `IsSSpaceForm`. -/
@[simp, grind =]
theorem isSSpaceForm_iff (S : MetricFPKStructure I M s) (c : M → ℝ) :
    IsSSpaceForm S c ↔
      IsSStructure S ∧
        IsGeneralizedFPKSpaceForm S (fun x ↦ (c x + 3 * (s : ℝ)) / 4)
          (fun x ↦ (c x - (s : ℝ)) / 4) (fun _ _ _ ↦ 1) := Iff.rfl

/-- `Remark 3.2`: for an `S`-space form with parameters `F₁ = (c + 3s)/4`, `F₂ = (c - s)/4`, and
`F_{ij} = 1`, the `φ`-sectional curvature satisfies `F₁ + 3 F₂ = c`. -/
theorem remark_3_2_phiSectionalCurvature {S : MetricFPKStructure I M s} {c : M → ℝ}
    (h : IsSSpaceForm S c) (x : M) {u : TangentSpace I x} (hu_norm : ‖u‖ = 1)
    (hu_ker : ∀ i : Fin s, S.η i x u = 0) :
    inner ℝ ((leviCivitaConnection I M).curvatureTensor x u (S.φ x u) (S.φ x u)) u = c x := by
  rw [h.2.curvatureTensor_φ_section x hu_norm hu_ker]
  ring

/-- `Remark 3.3` (generalized Sasakian curvature reduction for `s = 1`): in rank `s = 1`, the
generalized `f.pk`-space form curvature formula `eq-fpk` equals the generalized Sasakian-space
form curvature formula with `f₁ = F₁`, `f₂ = F₂`, and `f₃ = F₁ - F₀₀`. -/
theorem remark_3_3_curvatureTensor_eq {S : MetricFPKStructure I M 1} {F₁ F₂ : M → ℝ}
    {F : Fin 1 → Fin 1 → M → ℝ} (h : IsGeneralizedFPKSpaceForm S F₁ F₂ F) (x : M)
    (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v w =
      F₁ x • (inner ℝ v w • u - inner ℝ u w • v) +
        F₂ x • (inner ℝ w (S.φ x v) • S.φ x u - inner ℝ w (S.φ x u) • S.φ x v +
          (2 * inner ℝ u (S.φ x v)) • S.φ x w) +
        (F₁ x - F 0 0 x) •
          ((S.η 0 x u * S.η 0 x w) • v - (S.η 0 x v * S.η 0 x w) • u +
            (inner ℝ u w * S.η 0 x v - inner ℝ v w * S.η 0 x u) • S.ξ 0 x) := by
  rw [h.curvatureTensor_eq]
  simp only [Fin.sum_univ_one, S.inner_φ_φ, S.φ_apply_φ]
  module

/-- `Remark 3.3` (Sasakian case, `s = 1`): for `F₁ = (c + 3)/4`, `F₂ = (c - 1)/4`, `F₀₀ = 1`,
the generalized Sasakian parameters satisfy `f₃ = F₁ - F₀₀ = (c - 1)/4 = f₂` and
`F₁ + 3 F₂ = c`. -/
theorem remark_3_3_sasakian (c : ℝ) :
    ((c + 3) / 4 - 1 = (c - 1) / 4) ∧ ((c + 3) / 4 + 3 * ((c - 1) / 4) = c) := by
  constructor <;> ring

/-- `Remark 3.3` (Kenmotsu case, `s = 1`): for `F₁ = (c - 3)/4`, `F₂ = (c + 1)/4`, `F₀₀ = -1`,
the parameters satisfy `f₃ = F₁ - F₀₀ = (c + 1)/4 = f₂` and `F₁ + 3 F₂ = c`. -/
theorem remark_3_3_kenmotsu (c : ℝ) :
    ((c - 3) / 4 - (-1) = (c + 1) / 4) ∧ ((c - 3) / 4 + 3 * ((c + 1) / 4) = c) := by
  constructor <;> ring

/-- `Remark 3.3` (cosymplectic case, `s = 1`): for `F₁ = c/4`, `F₂ = c/4`, `F₀₀ = 0`, the
parameters satisfy `f₃ = F₁ - F₀₀ = c/4 = f₂` and `F₁ + 3 F₂ = c`. -/
theorem remark_3_3_cosymplectic (c : ℝ) :
    (c / 4 - 0 = c / 4) ∧ (c / 4 + 3 * (c / 4) = c) := by
  constructor <;> ring

end PointwiseRemarks

section ParallelBilinearDef

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A field of continuous `(0, 2)`-tensors `H` on `TM` is *parallel* (`∇H = 0`) if it has
smooth pairings and vanishing covariant derivative `derivBilinearTensor`. -/
def IsParallelBilinear (H : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    Prop :=
  SmoothBilinearPair I E H ∧
    ∀ x : M, (leviCivitaConnection I M).derivBilinearTensor H x = 0

/-- Unfolding lemma for `IsParallelBilinear`. -/
theorem isParallelBilinear_def
    (H : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    IsParallelBilinear (I := I) (M := M) H ↔
      SmoothBilinearPair I E H ∧
        ∀ x : M, (leviCivitaConnection I M).derivBilinearTensor H x = 0 := Iff.rfl

/-- Characterization of `IsParallelBilinear`. -/
@[simp, grind =]
theorem isParallelBilinear_iff
    (H : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    IsParallelBilinear (I := I) (M := M) H ↔
      SmoothBilinearPair I E H ∧
        ∀ x : M, (leviCivitaConnection I M).derivBilinearTensor H x = 0 := Iff.rfl

end ParallelBilinearDef

section ParallelBilinearCurvature

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Equation `\label{eq-H}` (`main.tex:217-219`): any parallel
`(0, 2)`-tensor `H` satisfies `H(R(u, v)w, z) + H(w, R(u, v)z) = 0`. -/
theorem IsParallelBilinear.curvature_eq_zero
    {H : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hH : IsParallelBilinear (I := I) (M := M) H) (x : M) (u v w z : TangentSpace I x) :
    H x ((leviCivitaConnection I M).curvatureTensor x u v w) z +
      H x w ((leviCivitaConnection I M).curvatureTensor x u v z) = 0 :=
  curvatureTensor_bilinear_add_comm_eq_zero hH.1 hH.2 x u v w z

variable (I M) in
/-- The Ricci tensor viewed as a continuous bilinear form at each point. -/
def ricciBilin (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  ((leviCivitaConnection I M).ricciTensor x).toContinuousBilinearMap

/-- Unfolding lemma for `ricciBilin`. -/
theorem ricciBilin_def (x : M) :
    ricciBilin I M x = ((leviCivitaConnection I M).ricciTensor x).toContinuousBilinearMap := by rfl

/-- Pointwise evaluation of `ricciBilin`. -/
@[simp, grind =]
theorem ricciBilin_apply (x : M) (u v : TangentSpace I x) :
    ricciBilin I M x u v = (leviCivitaConnection I M).ricciTensor x u v := by rfl

/-- On a Ricci-symmetric manifold, `ricciBilin` is a parallel bilinear tensor. -/
theorem isParallelBilinear_ricciBilin (h : IsRicciSymmetric I M) :
    IsParallelBilinear (I := I) (M := M) (ricciBilin I M) := by
  refine ⟨smoothBilinearPair_ricciTensor (leviCivitaConnection I M), fun x ↦ ?_⟩
  have hfn : ricciBilin I M =
      fun y ↦ ((leviCivitaConnection I M).ricciTensor y).toContinuousBilinearMap :=
    funext fun y ↦ ricciBilin_def (I := I) (M := M) y
  rw [hfn, ← (leviCivitaConnection I M).derivRicciTensor_def x]
  exact (isRicciSymmetric_def I M).mp h x

end ParallelBilinearCurvature

end RemarksAndDefinitions

/-! ### Smooth Domain-Authentic Witnesses -/

section Witnesses

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- Rank-`1` smooth metric `f.pk`-structure on the odd round unit sphere `S²ⁿ⁺¹`. -/
def stdSphereFPK (n : ℕ) :
    MetricFPKStructure (𝓡 (2 * n + 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1) 1 :=
  MetricFPKStructure.ofAlmostContactMetric (TauCeti.Manifold.stdSphereSasakianStructure n)

/-- Unfolding lemma for `stdSphereFPK`. -/
theorem stdSphereFPK_def (n : ℕ) :
    stdSphereFPK n =
      MetricFPKStructure.ofAlmostContactMetric (TauCeti.Manifold.stdSphereSasakianStructure n) := by
  rfl

/-- `S⁵` (`n = 2`) with its canonical Sasakian structure is a generalized `f.pk`-space form
of rank `s = 1` with `F₁ = 1`, `F₂ = 0`, `F₀₀ = 1`. -/
theorem stdSphere5_isGeneralizedFPKSpaceForm :
    IsGeneralizedFPKSpaceForm (stdSphereFPK 2) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ _ _ ↦ 1) := by
  rw [stdSphereFPK_def]
  exact isGeneralizedFPKSpaceForm_stdSphereSasakianStructure 2

/-- Any almost contact metric structure that is `IsNormal` converts via `ofAlmostContactMetric`
to a rank-`1` normal metric `f.pk`-structure. -/
theorem isNormal_ofAlmostContactMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    (hN : S.IsNormal) : IsNormal (MetricFPKStructure.ofAlmostContactMetric S) :=
  (isNormal_ofAlmostContactMetric_iff S).mpr hN

/-- Rank-`3` smooth metric `f.pk`-structure on `S³ × ℝ²` (`n = 1, s = 3`). -/
def stdSphere3ProdR2FPK :
    MetricFPKStructure ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 2)) 3 :=
  (stdSphereFPK 1).prodEuclidean 2

/-- Unfolding lemma for `stdSphere3ProdR2FPK`. -/
theorem stdSphere3ProdR2FPK_def :
    stdSphere3ProdR2FPK = (stdSphereFPK 1).prodEuclidean 2 := by rfl

/-- `S³ × ℝ²` is a generalized `f.pk`-space form of rank `s = 3` with `F₁ = 1`, `F₂ = 0`,
`F 0 0 = 1`, and remaining `F`-entries `0`. -/
theorem stdSphere3ProdR2_isGeneralizedFPKSpaceForm :
    IsGeneralizedFPKSpaceForm stdSphere3ProdR2FPK (fun _ ↦ 1) (fun _ ↦ 0)
      (padMatrixProd (fun (_ _ : Fin 1) _ ↦ 1) 2) := by
  rw [stdSphere3ProdR2FPK_def, stdSphereFPK_def]
  exact isGeneralizedFPKSpaceForm_stdSphere3_prodEuclidean2

/-- Rank-`2` smooth metric `f.pk`-structure on `S⁵ × ℝ` (`n = 2, s = 2`). -/
def stdSphere5ProdRFPK :
    MetricFPKStructure ((𝓡 5).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 6)) 1 × EuclideanSpace ℝ (Fin 1)) 2 :=
  (stdSphereFPK 2).prodEuclidean 1

/-- Unfolding lemma for `stdSphere5ProdRFPK`. -/
theorem stdSphere5ProdRFPK_def :
    stdSphere5ProdRFPK = (stdSphereFPK 2).prodEuclidean 1 := by rfl

/-- `S⁵ × ℝ` is a generalized `f.pk`-space form of rank `s = 2` with `F₁ = 1`, `F₂ = 0`,
`F 0 0 = 1`, and remaining `F`-entries `0`. -/
theorem stdSphere5ProdR_isGeneralizedFPKSpaceForm :
    IsGeneralizedFPKSpaceForm stdSphere5ProdRFPK (fun _ ↦ 1) (fun _ ↦ 0)
      (padMatrixProd (fun (_ _ : Fin 1) _ ↦ 1) 1) := by
  rw [stdSphere5ProdRFPK_def]
  exact isGeneralizedFPKSpaceForm_prodEuclidean 1 stdSphere5_isGeneralizedFPKSpaceForm

private local instance instIsManifoldInftyNil :
    IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ TauCeti.Nil :=
  IsManifold.of_le (n := ω) (by simp)

private local instance instIsContMDiffRiemannianBundleInftyNil :
    IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ℝ × ℝ × ℝ)
      (fun p : TauCeti.Nil ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :=
  IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)

/-- Rank-`1` smooth metric `f.pk`-structure on Thurston's `3`-dimensional Heisenberg geometry
`TauCeti.Nil`. -/
def nilFPK : MetricFPKStructure 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil 1 :=
  MetricFPKStructure.ofAlmostContactMetric TauCeti.Manifold.nilSasakianStructure

/-- Unfolding lemma for `nilFPK`. -/
theorem nilFPK_def :
    nilFPK = MetricFPKStructure.ofAlmostContactMetric TauCeti.Manifold.nilSasakianStructure := by
  rfl

/-- `TauCeti.Nil` with `nilFPK` is a generalized `f.pk`-space form (`n = 1, s = 1`) with
constant structure functions `F₁ = 0`, `F₂ = -1 / 4`, and `F 0 0 = 1 / 4`. -/
theorem nil_isGeneralizedFPKSpaceForm :
    IsGeneralizedFPKSpaceForm nilFPK (fun _ ↦ 0) (fun _ ↦ -(1 / 4 : ℝ))
      (fun _ _ _ ↦ (1 / 4 : ℝ)) where
  contMDiff_F₁ := contMDiff_const
  contMDiff_F₂ := contMDiff_const
  contMDiff_F _ _ := contMDiff_const
  curvatureTensor_eq p u v w := by
    have hTS : TauCeti.Manifold.nilSasakianStructure.IsTransSasakian (fun _ ↦ (1 / 2 : ℝ)) 0 :=
      TauCeti.Manifold.isTransSasakian_nilSasakianStructure
    have hdim : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by simp [Module.finrank_prod]
    obtain ⟨b, hb2, hφ0, hφ1, hφ2⟩ :=
      TauCeti.Manifold.nilSasakianStructure.exists_phiOrthonormalBasis hdim p
    have hcurv := hTS.curvatureTensor_eq hdim p u v w
    rw [TauCeti.Manifold.scalarCurvature_nil p, mvfderiv_const,
      (by rfl : (0 : TauCeti.Nil → ℝ) = fun _ ↦ 0), mvfderiv_const,
      (by rfl : (fun _ : TauCeti.Nil ↦ (1 / 2 : ℝ)) = fun _ ↦ (1 / 2 : ℝ)),
      TauCeti.Manifold.mgradient_const, TauCeti.Manifold.mgradient_const] at hcurv
    rw [hcurv, nilFPK_def]
    have hη0 : TauCeti.Manifold.nilSasakianStructure.η p (b 0) = 0 := by
      rw [← TauCeti.Manifold.nilSasakianStructure.inner_ξ_right, ← hb2, b.inner_eq_zero (by decide)]
    have hη1 : TauCeti.Manifold.nilSasakianStructure.η p (b 1) = 0 := by
      rw [← TauCeti.Manifold.nilSasakianStructure.inner_ξ_right, ← hb2, b.inner_eq_zero (by decide)]
    have hη2 : TauCeti.Manifold.nilSasakianStructure.η p (b 2) = 1 := by
      rw [hb2, TauCeti.Manifold.nilSasakianStructure.η_ξ]
    have hu : u = inner ℝ (b 0) u • b 0 + inner ℝ (b 1) u • b 1 + inner ℝ (b 2) u • b 2 := by
      have h := (b.sum_repr' u).symm
      rwa [Fin.sum_univ_three] at h
    have hv : v = inner ℝ (b 0) v • b 0 + inner ℝ (b 1) v • b 1 + inner ℝ (b 2) v • b 2 := by
      have h := (b.sum_repr' v).symm
      rwa [Fin.sum_univ_three] at h
    have hw : w = inner ℝ (b 0) w • b 0 + inner ℝ (b 1) w • b 1 + inner ℝ (b 2) w • b 2 := by
      have h := (b.sum_repr' w).symm
      rwa [Fin.sum_univ_three] at h
    set u₀ := inner ℝ (b 0) u; set u₁ := inner ℝ (b 1) u; set u₂ := inner ℝ (b 2) u
    set v₀ := inner ℝ (b 0) v; set v₁ := inner ℝ (b 1) v; set v₂ := inner ℝ (b 2) v
    set w₀ := inner ℝ (b 0) w; set w₁ := inner ℝ (b 1) w; set w₂ := inner ℝ (b 2) w
    rw [hu, hv, hw]
    simp only [Fin.sum_univ_one, MetricFPKStructure.ofAlmostContactMetric_φ,
      MetricFPKStructure.ofAlmostContactMetric_ξ, MetricFPKStructure.ofAlmostContactMetric_η,
      Pi.zero_apply, zero_smul, add_zero, sub_zero, zero_apply, mul_zero, map_zero, map_add,
      map_smul, map_neg, smul_neg, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, inner_zero_left, inner_zero_right, inner_neg_left, inner_neg_right,
      neg_zero, hφ0, hφ1, hφ2, hη0, hη1, hη2, ← hb2, b.inner_eq_one,
      b.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1),
      b.inner_eq_zero (by decide : (0 : Fin 3) ≠ 2),
      b.inner_eq_zero (by decide : (1 : Fin 3) ≠ 0),
      b.inner_eq_zero (by decide : (1 : Fin 3) ≠ 2),
      b.inner_eq_zero (by decide : (2 : Fin 3) ≠ 0),
      b.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1)]
    module

end Witnesses

end Papers.arxiv_2010_05548

end
