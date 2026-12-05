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

public import Papers.arxiv_2005_01552.Defs

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Almost Kenmotsu Manifolds and Structure Identities `(2.3)`–`(2.6)`, `(2.13)`

This module formalizes the foundational almost Kenmotsu identities from Section 2
(`\label{2.3}`–`\label{2.6}` and `\label{2.13}`) of Dibakar Dey and Pradip Majhi,
*Almost Kenmotsu metric as quasi Yamabe soliton* (`arXiv:2005.01552`):

1. **Covariant identities for $\Phi$ and $\nabla \phi$**:
   `threeDPhi_eq_sum_covDerivPhi`, `inner_covDerivPhi_skew`, and `covDerivPhi_φ_add`.
2. **Algebraic properties of $h$, $h'$, and $l$ (`\label{2.3}`)**:
   `hOp_ξ`, `jacobiOp_ξ`, `hPrimeOp_ξ`, `IsAlmostKenmotsu.hOp_anticomm_φ`,
   `IsAlmostKenmotsu.trace_hOp_eq_zero`, `IsAlmostKenmotsu.trace_hOp_comp_φ_eq_zero`,
   `IsAlmostKenmotsu.isSymmetric_hOp`, and `IsAlmostKenmotsu.isSymmetric_hPrimeOp`.
3. **Covariant derivative of $\xi$ and $\eta$ (`\label{2.4}`, `\label{2.13}`)**:
   `IsAlmostKenmotsu.leviCivitaConnection_ξ`,
   `IsAlmostKenmotsu.leviCivitaConnection_ξ_eq_add_hPrimeOp`,
   `IsAlmostKenmotsu.leviCivitaConnection_ξ_ξ`, and `IsAlmostKenmotsu.covDerivEta_eq`.
4. **Curvature and Jacobi identities (`\label{2.5}`, `\label{2.6}`)**:
   `IsAlmostKenmotsu.curvatureTensor_ξ_eq_covDeriv`, `IsAlmostKenmotsu.covDerivPhi_ξ`,
   and `IsAlmostKenmotsu.φ_jacobiOp_φ_sub_jacobiOp`.

## Source correspondence

- `main.tex` (`arXiv:2005.01552`, Section 2):
  - `\label{2.3}`: `hOp_ξ`, `jacobiOp_ξ`, `hPrimeOp_ξ`, `IsAlmostKenmotsu.hOp_anticomm_φ`,
    `IsAlmostKenmotsu.trace_hOp_eq_zero`, `IsAlmostKenmotsu.trace_hOp_comp_φ_eq_zero`,
    `IsAlmostKenmotsu.isSymmetric_hOp`, `IsAlmostKenmotsu.isSymmetric_hPrimeOp`.
  - `\label{2.4}`: `IsAlmostKenmotsu.leviCivitaConnection_ξ`,
    `IsAlmostKenmotsu.leviCivitaConnection_ξ_eq_add_hPrimeOp`,
    `IsAlmostKenmotsu.leviCivitaConnection_ξ_ξ`.
  - `\label{2.5}`: `IsAlmostKenmotsu.φ_jacobiOp_φ_sub_jacobiOp`.
  - `\label{2.6}`: `IsAlmostKenmotsu.curvatureTensor_ξ_eq_covDeriv`.
  - `\label{2.13}`: `IsAlmostKenmotsu.covDerivEta_eq`.
-/

public section

open Bundle CovariantDerivative FiberBundle TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace Papers.arxiv_2005_01552

/-! ### 1. General covariant identities for `Φ` and `∇ φ` -/

section CovariantIdentities

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Skew-symmetry of `∇_X φ`: `⟪(∇_X φ) Y, Z⟫ = -⟪Y, (∇_X φ) Z⟫`. -/
theorem inner_covDerivPhi_skew (S : AlmostContactMetricStructure I M)
    (X : Π x : M, TangentSpace I x) {Y Z : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    inner ℝ (S.covDerivPhi X Y x) (Z x) = -inner ℝ (Y x) (S.covDerivPhi X Z x) := by
  let cov := leviCivitaConnection I M
  have hcov := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hYd : MDiffAt (T% Y) x := hY.mdifferentiableAt (by simp)
  have hZd : MDiffAt (T% Z) x := hZ.mdifferentiableAt (by simp)
  have hφYd : MDiffAt (T% fun y ↦ S.φ y (Y y)) x := S.mdifferentiableAt_φ_apply hY x
  have hφZd : MDiffAt (T% fun y ↦ S.φ y (Z y)) x := S.mdifferentiableAt_φ_apply hZ x
  have h1 := hcov.mvfderiv_inner_eq X hYd hφZd
  have h2 := hcov.mvfderiv_inner_eq X hφYd hZd
  have hfun : (fun y ↦ inner ℝ (Y y) (S.φ y (Z y))) =
      -fun y ↦ inner ℝ (S.φ y (Y y)) (Z y) := by
    funext y; rw [S.inner_φ_right]; rfl
  rw [hfun, mvfderiv_neg, neg_apply, h2] at h1
  dsimp only at h1
  rw [S.inner_φ_left x (Y x), S.inner_φ_right x (cov Y x (X x))] at h1
  rw [AlmostContactMetricStructure.covDerivPhi_def,
    AlmostContactMetricStructure.covDerivPhi_def,
    inner_sub_left, inner_sub_right]
  linarith

/-- Differentiating `φ² Y = -Y + η(Y) ξ` covariantly:
`(∇_X φ)(φ Y) + φ((∇_X φ) Y) = (∇_X η)(Y) ξ + η(Y) ∇_X ξ`. -/
theorem covDerivPhi_φ_add (S : AlmostContactMetricStructure I M)
    (X : Π x : M, TangentSpace I x) {Y : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivPhi X (fun y ↦ S.φ y (Y y)) x + S.φ x (S.covDerivPhi X Y x) =
      S.covDerivEta X Y x • S.ξ x + S.η x (Y x) • leviCivitaConnection I M S.ξ x (X x) := by
  let cov := leviCivitaConnection I M
  have hcov := cov.isCovariantDerivativeOn (s := Set.univ)
  have hYd : MDiffAt (T% Y) x := hY.mdifferentiableAt (by simp)
  have hξc : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  have hξd : MDiffAt (T% S.ξ) x := S.mdifferentiableAt_ξ x
  have hηY : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ S.η y (Y y)) := S.contMDiff_η_apply hY
  have hηYd : MDiffAt (fun y ↦ S.η y (Y y)) x := hηY.contMDiffAt.mdifferentiableAt (by simp)
  have hφ2 : (fun y ↦ S.φ y (S.φ y (Y y))) = -Y + (fun y ↦ S.η y (Y y)) • S.ξ :=
    funext fun y ↦ S.φ_apply_φ y (Y y)
  have hc := congrArg (fun F : Π y : M, TangentSpace I y ↦ cov F x (X x)) hφ2
  rw [hcov.add (hY.neg_section.mdifferentiableAt (by simp))
      ((hηY.smul_section hξc).mdifferentiableAt (by simp)) (Set.mem_univ x),
    add_apply, hcov.neg hYd (Set.mem_univ x), neg_apply,
    hcov.leibniz hξd hηYd (Set.mem_univ x), add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply] at hc
  rw [AlmostContactMetricStructure.covDerivPhi_def,
    AlmostContactMetricStructure.covDerivPhi_def,
    AlmostContactMetricStructure.covDerivEta_def, hc, map_sub, S.φ_apply_φ, sub_smul]
  module

/-- Expression of `3 dΦ(X, Y, Z)` in terms of `∇ φ`:
`3 dΦ(X, Y, Z) = ⟪Y, (∇_X φ) Z⟫ + ⟪Z, (∇_Y φ) X⟫ + ⟪X, (∇_Z φ) Y⟫`. -/
theorem threeDPhi_eq_sum_covDerivPhi (S : AlmostContactMetricStructure I M)
    {X Y Z : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (x : M) :
    threeDPhi S X Y Z x =
      inner ℝ (Y x) (S.covDerivPhi X Z x) +
        inner ℝ (Z x) (S.covDerivPhi Y X x) +
        inner ℝ (X x) (S.covDerivPhi Z Y x) := by
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht : cov.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).2
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (M := M) I)
  have hXd : MDiffAt (T% X) x := hX.mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) x := hY.mdifferentiableAt (by simp)
  have hZd : MDiffAt (T% Z) x := hZ.mdifferentiableAt (by simp)
  have hφXd : MDiffAt (T% fun y ↦ S.φ y (X y)) x := S.mdifferentiableAt_φ_apply hX x
  have hφYd : MDiffAt (T% fun y ↦ S.φ y (Y y)) x := S.mdifferentiableAt_φ_apply hY x
  have hφZd : MDiffAt (T% fun y ↦ S.φ y (Z y)) x := S.mdifferentiableAt_φ_apply hZ x
  have hfun1 : (fun y ↦ S.fundamentalForm y (Y y) (Z y)) =
      fun y ↦ inner ℝ (Y y) (S.φ y (Z y)) := funext fun y ↦ S.fundamentalForm_def y (Y y) (Z y)
  have hfun2 : (fun y ↦ S.fundamentalForm y (Z y) (X y)) =
      fun y ↦ inner ℝ (Z y) (S.φ y (X y)) := funext fun y ↦ S.fundamentalForm_def y (Z y) (X y)
  have hfun3 : (fun y ↦ S.fundamentalForm y (X y) (Y y)) =
      fun y ↦ inner ℝ (X y) (S.φ y (Y y)) := funext fun y ↦ S.fundamentalForm_def y (X y) (Y y)
  have hm1 := hmc.mvfderiv_inner_eq X hYd hφZd
  have hm2 := hmc.mvfderiv_inner_eq Y hZd hφXd
  have hm3 := hmc.mvfderiv_inner_eq Z hXd hφYd
  have hbr1 : mlieBracket I X Y x = cov Y x (X x) - cov X x (Y x) :=
    ((isTorsionFree_iff cov).1 ht hXd hYd).symm
  have hbr2 : mlieBracket I Y Z x = cov Z x (Y x) - cov Y x (Z x) :=
    ((isTorsionFree_iff cov).1 ht hYd hZd).symm
  have hbr3 : mlieBracket I Z X x = cov X x (Z x) - cov Z x (X x) :=
    ((isTorsionFree_iff cov).1 ht hZd hXd).symm
  rw [threeDPhi_def, hfun1, hfun2, hfun3, hm1, hm2, hm3]
  dsimp only
  rw [AlmostContactMetricStructure.fundamentalForm_def,
    AlmostContactMetricStructure.fundamentalForm_def,
    AlmostContactMetricStructure.fundamentalForm_def,
    hbr1, hbr2, hbr3, inner_sub_left, inner_sub_left, inner_sub_left,
    AlmostContactMetricStructure.covDerivPhi_def,
    AlmostContactMetricStructure.covDerivPhi_def,
    AlmostContactMetricStructure.covDerivPhi_def,
    inner_sub_right, inner_sub_right, inner_sub_right,
    S.inner_φ_right x (cov X x (Y x)) (Z x), S.inner_φ_right x (cov Y x (Z x)) (X x),
    S.inner_φ_right x (cov Z x (X x)) (Y x),
    real_inner_comm (S.φ x (cov X x (Y x))) (Z x),
    real_inner_comm (S.φ x (cov Y x (Z x))) (X x),
    real_inner_comm (S.φ x (cov Z x (X x))) (Y x)]
  ring

end CovariantIdentities

/-! ### 2. Almost Kenmotsu preliminaries `(2.3)`–`(2.6)` and `(2.13)` -/

section BasicVanishing

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (S : AlmostContactMetricStructure I M)

/-- `h ξ = 0` (`\label{2.3}`). -/
@[simp, grind =]
theorem hOp_ξ (x : M) : hOp S x (S.ξ x) = 0 := by
  have hξc : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  rw [hOp_apply_section S hξc x]
  have hφξ : (fun y ↦ S.φ y (S.ξ y)) = 0 := funext S.φ_ξ
  rw [hφξ, mlieBracket_zero_right, mlieBracket_self, Pi.zero_apply, map_zero, sub_zero, smul_zero]

/-- `l ξ = R(ξ, ξ) ξ = 0` (`\label{2.3}`). -/
@[simp, grind =]
theorem jacobiOp_ξ (x : M) : jacobiOp S x (S.ξ x) = 0 := by
  rw [jacobiOp_def, (leviCivitaConnection I M).curvatureTensor_self, LinearMap.zero_apply]

/-- `h' ξ = 0` (`\label{2.3}`). -/
@[simp, grind =]
theorem hPrimeOp_ξ (x : M) : hPrimeOp S x (S.ξ x) = 0 := by
  rw [hPrimeOp_def, S.φ_ξ, map_zero]

end BasicVanishing

namespace IsAlmostKenmotsu

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {S : AlmostContactMetricStructure I M}

omit [FiniteDimensional ℝ E] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem η_mlieBracket_ξ_eq (hak : IsAlmostKenmotsu S) (x : M)
    {Z : Π y : M, TangentSpace I y} (hZ : CMDiff ∞ (T% Z)) :
    S.η x (mlieBracket I S.ξ Z x) = mvfderiv I (fun y ↦ S.η y (Z y)) x (S.ξ x) := by
  have hξc : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  have hηξ : (fun y ↦ S.η y (S.ξ y)) = fun _ ↦ (1 : ℝ) := funext S.η_ξ
  have hd := hak.twoDEta_eq_zero hξc hZ x
  rw [AlmostContactMetricStructure.twoDEta_def, hηξ, mvfderiv_const, zero_apply, sub_zero] at hd
  linarith

/-- Anticommutation `h(φ u) + φ(h u) = 0` on an almost Kenmotsu manifold (`\label{2.3}`). -/
theorem hOp_anticomm_φ (hak : IsAlmostKenmotsu S) (x : M) (u : TangentSpace I x) :
    hOp S x (S.φ x u) + S.φ x (hOp S x u) = 0 := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have hξc : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  have hξd : MDiffAt (T% S.ξ) x := S.mdifferentiableAt_ξ x
  have hφX : CMDiff ∞ (T% fun y ↦ S.φ y (X y)) := S.contMDiff_φ_apply hX
  have hηX : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ S.η y (X y)) := S.contMDiff_η_apply hX
  have hφ2 : (fun y ↦ S.φ y (S.φ y (X y))) = -X + (fun y ↦ S.η y (X y)) • S.ξ :=
    funext fun y ↦ S.φ_apply_φ y (X y)
  have hbr_neg : mlieBracket I S.ξ (-X) x = -mlieBracket I S.ξ X x := mlieBracket_neg_right
  have hbr_smul : mlieBracket I S.ξ ((fun y ↦ S.η y (X y)) • S.ξ) x =
      mvfderiv I (fun y ↦ S.η y (X y)) x (S.ξ x) • S.ξ x := by
    rw [mlieBracket_smul_right (hηX.contMDiffAt.mdifferentiableAt (by simp)) hξd]
    simp [mlieBracket_self]
  have hbr_φ2 : mlieBracket I S.ξ (fun y ↦ S.φ y (S.φ y (X y))) x =
      -mlieBracket I S.ξ X x + mvfderiv I (fun y ↦ S.η y (X y)) x (S.ξ x) • S.ξ x := by
    rw [hφ2, mlieBracket_add_right (hX.neg_section.mdifferentiableAt (by simp))
      ((hηX.smul_section hξc).mdifferentiableAt (by simp)), hbr_neg, hbr_smul]
  have hdη := hak.η_mlieBracket_ξ_eq x hX
  rw [hOp_apply_section S hφX x, hOp_apply_section S hX x, map_smul, map_sub, S.φ_apply_φ,
    hbr_φ2, ← smul_add]
  have hvec : -mlieBracket I S.ξ X x + mvfderiv I (fun y ↦ S.η y (X y)) x (S.ξ x) • S.ξ x -
      S.φ x (mlieBracket I S.ξ (fun y ↦ S.φ y (X y)) x) +
      (S.φ x (mlieBracket I S.ξ (fun y ↦ S.φ y (X y)) x) -
        (-mlieBracket I S.ξ X x + S.η x (mlieBracket I S.ξ X x) • S.ξ x)) =
      (mvfderiv I (fun y ↦ S.η y (X y)) x (S.ξ x) - S.η x (mlieBracket I S.ξ X x)) • S.ξ x := by
    module
  rw [hvec, hdη, sub_self, zero_smul, smul_zero]

/-- `h(φ u) = -φ(h u)` (`\label{2.3}`). -/
theorem hOp_φ (hak : IsAlmostKenmotsu S) (x : M) (u : TangentSpace I x) :
    hOp S x (S.φ x u) = -S.φ x (hOp S x u) :=
  eq_neg_of_add_eq_zero_left (hak.hOp_anticomm_φ x u)

/-- `η(h u) = 0` (`\label{2.3}`). -/
theorem η_hOp (hak : IsAlmostKenmotsu S) (x : M) (u : TangentSpace I x) :
    S.η x (hOp S x u) = 0 := by
  have h := congrArg (S.η x) (hak.hOp_anticomm_φ x (S.φ x u))
  simp only [map_add, S.η_φ, add_zero, S.φ_apply_φ, map_neg, map_smul, hOp_ξ, smul_zero,
    map_zero] at h
  linarith

/-- `η(h' u) = 0` (`\label{2.3}`). -/
theorem η_hPrimeOp (hak : IsAlmostKenmotsu S) (x : M) (u : TangentSpace I x) :
    S.η x (hPrimeOp S x u) = 0 := by
  rw [hPrimeOp_def]; exact hak.η_hOp x (S.φ x u)

/-- `h'(φ u) + φ(h' u) = 0` (`\label{2.3}`). -/
theorem hPrimeOp_anticomm_φ (hak : IsAlmostKenmotsu S) (x : M) (u : TangentSpace I x) :
    hPrimeOp S x (S.φ x u) + S.φ x (hPrimeOp S x u) = 0 := by
  rw [hPrimeOp_def, hPrimeOp_def, hak.hOp_φ x (S.φ x u), hak.hOp_φ x u, map_neg, neg_add_cancel]

/-- `h'(φ u) = -φ(h' u)`. -/
theorem hPrimeOp_φ (hak : IsAlmostKenmotsu S) (x : M) (u : TangentSpace I x) :
    hPrimeOp S x (S.φ x u) = -S.φ x (hPrimeOp S x u) :=
  eq_neg_of_add_eq_zero_left (hak.hPrimeOp_anticomm_φ x u)

/-- `φ(h' u) = h u`. -/
theorem φ_hPrimeOp (hak : IsAlmostKenmotsu S) (x : M) (u : TangentSpace I x) :
    S.φ x (hPrimeOp S x u) = hOp S x u := by
  rw [hPrimeOp_def, hak.hOp_φ, map_neg, S.φ_apply_φ, hak.η_hOp, zero_smul, add_zero, neg_neg]

/-- `φ(h u) = -h' u`. -/
theorem φ_hOp (hak : IsAlmostKenmotsu S) (x : M) (u : TangentSpace I x) :
    S.φ x (hOp S x u) = -hPrimeOp S x u := by
  rw [hPrimeOp_def, hak.hOp_φ, neg_neg]

/-- `tr(h) = 0` (`\label{2.3}`). -/
theorem trace_hOp_eq_zero (hak : IsAlmostKenmotsu S) (x : M) :
    LinearMap.trace ℝ (TangentSpace I x) (hOp S x) = 0 := by
  have h1 : ((S.φ x).comp (hOp S x)).comp (S.φ x) = -(S.φ x).comp ((S.φ x).comp (hOp S x)) := by
    ext u; simp only [LinearMap.comp_apply, LinearMap.neg_apply, hak.hOp_φ, map_neg]
  have h2 : (S.φ x).comp ((S.φ x).comp (hOp S x)) = -hOp S x := by
    ext u; simp only [LinearMap.comp_apply, LinearMap.neg_apply, S.φ_apply_φ, hak.η_hOp,
      zero_smul, add_zero]
  have h3 : (hOp S x).comp ((S.φ x).comp (S.φ x)) = -hOp S x := by
    ext u; simp only [LinearMap.comp_apply, LinearMap.neg_apply, S.φ_apply_φ, map_add, map_neg,
      map_smul, hOp_ξ, smul_zero, add_zero]
  have htr : LinearMap.trace ℝ (TangentSpace I x) (((S.φ x).comp (hOp S x)) * S.φ x) =
      LinearMap.trace ℝ (TangentSpace I x) (hOp S x * ((S.φ x).comp (S.φ x))) := by
    rw [LinearMap.trace_mul_comm]
    have hmul : S.φ x * ((S.φ x).comp (hOp S x)) = ((S.φ x).comp (S.φ x)) * hOp S x := rfl
    rw [hmul, LinearMap.trace_mul_comm]
  change LinearMap.trace ℝ (TangentSpace I x) (((S.φ x).comp (hOp S x)).comp (S.φ x)) =
    LinearMap.trace ℝ (TangentSpace I x) ((hOp S x).comp ((S.φ x).comp (S.φ x))) at htr
  rw [h1, h2, neg_neg, h3, map_neg] at htr
  linarith

/-- `tr(h φ) = 0` (`\label{2.3}`). -/
theorem trace_hOp_comp_φ_eq_zero (hak : IsAlmostKenmotsu S) (x : M) :
    LinearMap.trace ℝ (TangentSpace I x) ((hOp S x).comp (S.φ x)) = 0 := by
  have h1 : (hOp S x).comp (S.φ x) = -(S.φ x).comp (hOp S x) := by
    ext u; simp only [LinearMap.comp_apply, LinearMap.neg_apply, hak.hOp_φ]
  have htr : LinearMap.trace ℝ (TangentSpace I x) (hOp S x * S.φ x) =
      LinearMap.trace ℝ (TangentSpace I x) (S.φ x * hOp S x) := by
    rw [LinearMap.trace_mul_comm]
  change LinearMap.trace ℝ (TangentSpace I x) ((hOp S x).comp (S.φ x)) =
    LinearMap.trace ℝ (TangentSpace I x) ((S.φ x).comp (hOp S x)) at htr
  rw [h1, map_neg] at htr
  change LinearMap.trace ℝ (TangentSpace I x) ((hOp S x).comp (S.φ x)) = 0
  rw [h1, map_neg]
  linarith

omit [FiniteDimensional ℝ E] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Pointwise evaluation of `3 dΦ(ξ, X, Y) = 2 Φ(X, Y)` on an almost Kenmotsu manifold. -/
private theorem mvfderiv_inner_φ_sub_mlieBracket (hak : IsAlmostKenmotsu S)
    {X Y : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    mvfderiv I (fun y ↦ inner ℝ (X y) (S.φ y (Y y))) x (S.ξ x) -
      inner ℝ (mlieBracket I S.ξ X x) (S.φ x (Y x)) +
      inner ℝ (mlieBracket I S.ξ Y x) (S.φ x (X x)) =
      2 * inner ℝ (X x) (S.φ x (Y x)) := by
  have hξc : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  have h3 := hak.threeDPhi_eq_two_mul hξc hX hY x
  have hξ1 : (fun y ↦ S.fundamentalForm y (Y y) (S.ξ y)) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ S.fundamentalForm_ξ_right y (Y y)
  have hξ2 : (fun y ↦ S.fundamentalForm y (S.ξ y) (X y)) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ S.fundamentalForm_ξ_left y (X y)
  have hfun : (fun y ↦ S.fundamentalForm y (X y) (Y y)) =
      fun y ↦ inner ℝ (X y) (S.φ y (Y y)) := funext fun y ↦ S.fundamentalForm_def y (X y) (Y y)
  rw [threeDPhi_def, hξ1, hξ2, hfun] at h3
  simp only [mvfderiv_const, zero_apply, add_zero] at h3
  rw [threeEtaWedgePhi_def, S.η_ξ, mlieBracket_swap (V := Y) (W := S.ξ), Pi.neg_apply] at h3
  simp only [AlmostContactMetricStructure.fundamentalForm_def, inner_neg_left, S.φ_ξ,
    inner_zero_right, S.inner_ξ_left, S.η_φ, mul_zero, add_zero, one_mul, sub_zero] at h3
  linarith

/-- `h` is symmetric with respect to `g`: `⟪h_x u, v⟫ = ⟪u, h_x v⟫` (`\label{2.3}`). -/
theorem isSymmetric_hOp (hak : IsAlmostKenmotsu S) (x : M) (u v : TangentSpace I x) :
    inner ℝ (hOp S x u) v = inner ℝ u (hOp S x v) := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hφX : CMDiff ∞ (T% fun y ↦ S.φ y (X y)) := S.contMDiff_φ_apply hX
  have hφY : CMDiff ∞ (T% fun y ↦ S.φ y (Y y)) := S.contMDiff_φ_apply hY
  have h1 := hak.mvfderiv_inner_φ_sub_mlieBracket hX hY x
  have h2 := hak.mvfderiv_inner_φ_sub_mlieBracket hφX hφY x
  have heq_f : (fun y ↦ inner ℝ (S.φ y (X y)) (S.φ y (S.φ y (Y y)))) =
      fun y ↦ inner ℝ (X y) (S.φ y (Y y)) := by
    funext y
    rw [S.inner_φ_φ', S.η_φ, mul_zero, sub_zero]
  rw [heq_f] at h2
  simp only [S.φ_apply_φ, map_add, map_neg, map_smul, S.φ_ξ, smul_zero, add_zero,
    inner_add_right, inner_neg_right, real_inner_smul_right, S.inner_φ_left, S.inner_ξ_right,
    neg_neg] at h2
  have hbr_φX : inner ℝ (mlieBracket I S.ξ (fun y ↦ S.φ y (X y)) x) (Y x) +
      inner ℝ (mlieBracket I S.ξ X x) (S.φ x (Y x)) =
      inner ℝ (mlieBracket I S.ξ (fun y ↦ S.φ y (Y y)) x) (X x) +
        inner ℝ (mlieBracket I S.ξ Y x) (S.φ x (X x)) := by
    have hη1 : S.η x (mlieBracket I S.ξ (fun y ↦ S.φ y (X y)) x) = 0 := by
      rw [hak.η_mlieBracket_ξ_eq x hφX]
      have h0 : (fun y ↦ S.η y (S.φ y (X y))) = fun _ ↦ (0 : ℝ) :=
        funext fun y ↦ S.η_φ y (X y)
      rw [h0, mvfderiv_const, zero_apply]
    have hη2 : S.η x (mlieBracket I S.ξ (fun y ↦ S.φ y (Y y)) x) = 0 := by
      rw [hak.η_mlieBracket_ξ_eq x hφY]
      have h0 : (fun y ↦ S.η y (S.φ y (Y y))) = fun _ ↦ (0 : ℝ) :=
        funext fun y ↦ S.η_φ y (Y y)
      rw [h0, mvfderiv_const, zero_apply]
    rw [hη1, hη2, mul_zero, mul_zero, add_zero, add_zero] at h2
    linarith
  rw [hOp_apply_section S hX x, hOp_apply_section S hY x, real_inner_smul_left,
    real_inner_smul_right, inner_sub_left, inner_sub_right]
  rw [S.inner_φ_left]
  conv_rhs => rw [S.inner_φ_right]
  rw [real_inner_comm (mlieBracket I S.ξ (fun y ↦ S.φ y (Y y)) x) (X x),
    real_inner_comm (mlieBracket I S.ξ Y x) (S.φ x (X x))]
  linarith

/-- `h'` is symmetric with respect to `g`: `⟪h'_x u, v⟫ = ⟪u, h'_x v⟫` (`\label{2.3}`). -/
theorem isSymmetric_hPrimeOp (hak : IsAlmostKenmotsu S) (x : M) (u v : TangentSpace I x) :
    inner ℝ (hPrimeOp S x u) v = inner ℝ u (hPrimeOp S x v) := by
  rw [hPrimeOp_def, hak.isSymmetric_hOp, S.inner_φ_left, ← inner_neg_right, ← hak.hOp_φ,
    ← hPrimeOp_def]

/-- **Covariant derivative of the characteristic vector field `ξ`** (`\label{2.4}`):
`∇_u ξ = u - η(u) ξ - φ(h u)`. -/
theorem leviCivitaConnection_ξ (hak : IsAlmostKenmotsu S) (x : M) (u : TangentSpace I x) :
    leviCivitaConnection I M S.ξ x u = u - S.η x u • S.ξ x - S.φ x (hOp S x u) := by
  let cov := leviCivitaConnection I M
  apply ext_inner_right ℝ
  intro v
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hφY : CMDiff ∞ (T% fun y ↦ S.φ y (Y y)) := S.contMDiff_φ_apply hY
  have hξc : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  have hXd : MDiffAt (T% X) x := hX.mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) x := hY.mdifferentiableAt (by simp)
  have hξd : MDiffAt (T% S.ξ) x := S.mdifferentiableAt_ξ x
  have hkoszul := CovariantDerivative.two_inner_leviCivitaConnection_eq_koszul hXd hξd hYd
  rw [koszul_apply] at hkoszul
  have h1 : (fun y ↦ inner ℝ (S.ξ y) (Y y)) = fun y ↦ S.η y (Y y) :=
    funext fun y ↦ S.inner_ξ_left y (Y y)
  have h2 : (fun y ↦ inner ℝ (X y) (S.ξ y)) = fun y ↦ S.η y (X y) :=
    funext fun y ↦ S.inner_ξ_right y (X y)
  have hYX : (fun y ↦ inner ℝ (Y y) (X y)) = fun y ↦ inner ℝ (X y) (Y y) :=
    funext fun y ↦ real_inner_comm (X y) (Y y)
  have hdη := hak.twoDEta_eq_zero hX hY x
  rw [AlmostContactMetricStructure.twoDEta_def] at hdη
  have h3 := hak.mvfderiv_inner_φ_sub_mlieBracket hX hφY x
  have hφ2Y : (fun y ↦ S.φ y (S.φ y (Y y))) = -Y + (fun y ↦ S.η y (Y y)) • S.ξ :=
    funext fun y ↦ S.φ_apply_φ y (Y y)
  have hηY : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ S.η y (Y y)) := S.contMDiff_η_apply hY
  have hbr_φ2Y : mlieBracket I S.ξ (fun y ↦ S.φ y (S.φ y (Y y))) x =
      -mlieBracket I S.ξ Y x + mvfderiv I (fun y ↦ S.η y (Y y)) x (S.ξ x) • S.ξ x := by
    rw [hφ2Y, mlieBracket_add_right (hY.neg_section.mdifferentiableAt (by simp))
      ((hηY.smul_section hξc).mdifferentiableAt (by simp)),
      mlieBracket_neg_right,
      mlieBracket_smul_right (hηY.contMDiffAt.mdifferentiableAt (by simp)) hξd]
    simp [mlieBracket_self]
  have hdηY := hak.η_mlieBracket_ξ_eq x hY
  have hfun3 : (fun y ↦ inner ℝ (X y) (S.φ y (S.φ y (Y y)))) =
      fun y ↦ -inner ℝ (X y) (Y y) + S.η y (Y y) * S.η y (X y) := by
    funext y
    rw [S.φ_apply_φ, inner_add_right, inner_neg_right, real_inner_smul_right, S.inner_ξ_right]
  rw [hfun3] at h3
  simp only [S.φ_apply_φ, inner_add_right, inner_neg_right, real_inner_smul_right,
    S.inner_ξ_right] at h3
  have hderiv_sum :
      mvfderiv I (fun y ↦ -inner ℝ (X y) (Y y) + S.η y (Y y) * S.η y (X y)) x (S.ξ x) =
      -mvfderiv I (fun y ↦ inner ℝ (X y) (Y y)) x (S.ξ x) +
        S.η x (Y x) * mvfderiv I (fun y ↦ S.η y (X y)) x (S.ξ x) +
        S.η x (X x) * mvfderiv I (fun y ↦ S.η y (Y y)) x (S.ξ x) := by
    have hnegd : MDiffAt (-fun y ↦ inner ℝ (X y) (Y y)) x := (mdifferentiableAt_inner hXd hYd).neg
    have hmuld : MDiffAt (fun y ↦ S.η y (Y y) * S.η y (X y)) x :=
      (S.mdifferentiableAt_η_apply hY x).mul (S.mdifferentiableAt_η_apply hX x)
    have hsplit : (fun y ↦ -inner ℝ (X y) (Y y) + S.η y (Y y) * S.η y (X y)) =
        (-fun y ↦ inner ℝ (X y) (Y y)) + fun y ↦ S.η y (Y y) * S.η y (X y) := rfl
    have hmul : (fun y ↦ S.η y (Y y) * S.η y (X y)) =
        (fun y ↦ S.η y (Y y)) * fun y ↦ S.η y (X y) := rfl
    rw [hsplit, mvfderiv_add hnegd hmuld, add_apply, mvfderiv_neg, neg_apply, hmul,
      mvfderiv_mul (S.mdifferentiableAt_η_apply hY x) (S.mdifferentiableAt_η_apply hX x),
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hdηX := hak.η_mlieBracket_ξ_eq x hX
  rw [hderiv_sum, hdηX, mul_comm (S.η x (Y x)) (S.η x (X x))] at h3
  rw [h1, h2, hYX, mlieBracket_swap (V := X) (W := S.ξ), Pi.neg_apply,
    inner_neg_left, S.inner_ξ_right] at hkoszul
  have hhY : inner ℝ (S.φ x (hOp S x (X x))) (Y x) =
      -(1 / 2 : ℝ) * (-inner ℝ (mlieBracket I S.ξ Y x) (X x) +
        S.η x (X x) * mvfderiv I (fun y ↦ S.η y (Y y)) x (S.ξ x) +
        inner ℝ (mlieBracket I S.ξ (fun y ↦ S.φ y (Y y)) x) (S.φ x (X x))) := by
    rw [S.inner_φ_left, hak.isSymmetric_hOp, hOp_apply_section S hφY x, real_inner_smul_right,
      inner_sub_right, hbr_φ2Y, inner_add_right, inner_neg_right, real_inner_smul_right,
      S.inner_ξ_right, S.inner_φ_right,
      real_inner_comm (mlieBracket I S.ξ Y x) (X x),
      real_inner_comm (mlieBracket I S.ξ (fun y ↦ S.φ y (Y y)) x) (S.φ x (X x))]
    ring
  rw [inner_sub_left, inner_sub_left, real_inner_smul_left, S.inner_ξ_left, hhY]
  linarith

/-- Alternate form of `(2.4)`: `∇_u ξ = u - η(u) ξ + h' u`. -/
theorem leviCivitaConnection_ξ_eq_add_hPrimeOp (hak : IsAlmostKenmotsu S) (x : M)
    (u : TangentSpace I x) :
    leviCivitaConnection I M S.ξ x u = u - S.η x u • S.ξ x + hPrimeOp S x u := by
  rw [hak.leviCivitaConnection_ξ x u, hak.φ_hOp x u, sub_neg_eq_add]

/-- `∇_ξ ξ = 0` (`\label{2.4}`). -/
theorem leviCivitaConnection_ξ_ξ (hak : IsAlmostKenmotsu S) (x : M) :
    leviCivitaConnection I M S.ξ x (S.ξ x) = 0 := by
  rw [hak.leviCivitaConnection_ξ x (S.ξ x), S.η_ξ, one_smul, sub_self, hOp_ξ, map_zero, sub_zero]

/-- **Covariant derivative of `η`** (`\label{2.13}`):
`(∇_u η)(v) = ⟪u, v⟫ - η(u) η(v) + ⟪h' u, v⟫`. -/
theorem covDerivEta_eq (hak : IsAlmostKenmotsu S) (X : Π x : M, TangentSpace I x)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivEta X Y x =
      inner ℝ (X x) (Y x) - S.η x (X x) * S.η x (Y x) + inner ℝ (hPrimeOp S x (X x)) (Y x) := by
  rw [S.covDerivEta_eq_inner_covDeriv_ξ X hY x, hak.leviCivitaConnection_ξ_eq_add_hPrimeOp,
    inner_add_left, inner_sub_left, real_inner_smul_left, S.inner_ξ_left]

/-- **Curvature formula `R(X, Y) ξ` on an almost Kenmotsu manifold** (`\label{2.6}`):
`R(X, Y) ξ = η(X)(Y - φ h Y) - η(Y)(X - φ h X) + (∇_Y φ h) X - (∇_X φ h) Y`. -/
theorem curvatureTensor_ξ_eq_covDeriv (hak : IsAlmostKenmotsu S)
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    (leviCivitaConnection I M).curvatureTensor x (X x) (Y x) (S.ξ x) =
      S.η x (X x) • (Y x - S.φ x (hOp S x (Y x))) -
        S.η x (Y x) • (X x - S.φ x (hOp S x (X x))) +
        (leviCivitaConnection I M (fun y ↦ S.φ y (hOp S y (X y))) x (Y x) -
          S.φ x (hOp S x (leviCivitaConnection I M X x (Y x)))) -
        (leviCivitaConnection I M (fun y ↦ S.φ y (hOp S y (Y y))) x (X x) -
          S.φ x (hOp S x (leviCivitaConnection I M Y x (X x)))) := by
  let cov := leviCivitaConnection I M
  have hcov := cov.isCovariantDerivativeOn (s := Set.univ)
  have ht : cov.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).2
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (M := M) I)
  have hXd : MDiffAt (T% X) x := hX.mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) x := hY.mdifferentiableAt (by simp)
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  have hφhX : CMDiff ∞ (T% fun y ↦ S.φ y (hOp S y (X y))) :=
    S.contMDiff_φ_apply (contMDiff_hOp_apply S hX)
  have hφhY : CMDiff ∞ (T% fun y ↦ S.φ y (hOp S y (Y y))) :=
    S.contMDiff_φ_apply (contMDiff_hOp_apply S hY)
  have hηX : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ S.η y (X y)) := S.contMDiff_η_apply hX
  have hηY : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ S.η y (Y y)) := S.contMDiff_η_apply hY
  have hstep (A : Π y : M, TangentSpace I y) (hA : CMDiff ∞ (T% A))
      (hφhA : CMDiff ∞ (T% fun y ↦ S.φ y (hOp S y (A y))))
      (hηA : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ S.η y (A y)))
      (B : Π y : M, TangentSpace I y) (hB : CMDiff ∞ (T% B)) :
      cov (fun y ↦ cov S.ξ y (A y)) x (B x) =
        cov A x (B x) - mvfderiv I (fun y ↦ S.η y (A y)) x (B x) • S.ξ x -
          S.η x (A x) • (B x - S.η x (B x) • S.ξ x - S.φ x (hOp S x (B x))) -
          cov (fun y ↦ S.φ y (hOp S y (A y))) x (B x) := by
    have hfun : (fun y ↦ cov S.ξ y (A y)) =
        (A - ((fun y ↦ S.η y (A y)) • S.ξ)) - fun y ↦ S.φ y (hOp S y (A y)) :=
      funext fun y ↦ hak.leviCivitaConnection_ξ y (A y)
    have hAd : MDiffAt (T% A) x := hA.mdifferentiableAt (by simp)
    have hφhAd : MDiffAt (T% fun y ↦ S.φ y (hOp S y (A y))) x := hφhA.mdifferentiableAt (by simp)
    have hηAd : MDiffAt (fun y ↦ S.η y (A y)) x := hηA.contMDiffAt.mdifferentiableAt (by simp)
    rw [hfun,
      hcov.sub ((hA.sub_section (hηA.smul_section hξ)).mdifferentiableAt (by simp)) hφhAd
        (Set.mem_univ x),
      sub_apply,
      hcov.sub hAd ((hηA.smul_section hξ).mdifferentiableAt (by simp)) (Set.mem_univ x),
      sub_apply, hcov.leibniz (S.mdifferentiableAt_ξ x) hηAd (Set.mem_univ x)]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    rw [hak.leviCivitaConnection_ξ x (B x)]
    module
  have hdη := hak.twoDEta_eq_zero hX hY x
  rw [AlmostContactMetricStructure.twoDEta_def] at hdη
  have hbr : mlieBracket I X Y x = cov Y x (X x) - cov X x (Y x) :=
    ((isTorsionFree_iff cov).1 ht hXd hYd).symm
  rw [cov.curvatureTensor_apply x hX hY hξ, curvatureOperator_apply,
    hstep Y hY hφhY hηY X hX, hstep X hX hφhX hηX Y hY,
    hak.leviCivitaConnection_ξ x (mlieBracket I X Y x), hbr]
  have hηbr : S.η x (cov Y x (X x) - cov X x (Y x)) =
      mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) - mvfderiv I (fun y ↦ S.η y (X y)) x (Y x) := by
    rw [← hbr]; linarith
  rw [hηbr]
  simp only [map_sub]
  module

/-- On an almost Kenmotsu manifold, `∇_ξ φ = 0`, i.e., `∇_ξ (φ X) = φ (∇_ξ X)`. -/
theorem covDerivPhi_ξ (hak : IsAlmostKenmotsu S)
    {X : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (x : M) :
    S.covDerivPhi S.ξ X x = 0 := by
  let cov := leviCivitaConnection I M
  have ht : cov.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).2
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (M := M) I)
  have hξd : MDiffAt (T% S.ξ) x := S.mdifferentiableAt_ξ x
  have hXd : MDiffAt (T% X) x := hX.mdifferentiableAt (by simp)
  have h1 := hak.leviCivitaConnection_ξ x (S.φ x (X x))
  rw [S.η_φ, zero_smul, sub_zero, hak.hOp_φ, map_neg, S.φ_apply_φ, hak.η_hOp, zero_smul,
    add_zero, neg_neg] at h1
  have h2 := congrArg (S.φ x) (hak.leviCivitaConnection_ξ x (X x))
  rw [map_sub, map_sub, map_smul, S.φ_ξ, smul_zero, sub_zero, S.φ_apply_φ, hak.η_hOp,
    zero_smul, add_zero] at h2
  have hbr1 : mlieBracket I S.ξ (fun y ↦ S.φ y (X y)) x =
      cov (fun y ↦ S.φ y (X y)) x (S.ξ x) - cov S.ξ x (S.φ x (X x)) :=
    ((isTorsionFree_iff cov).1 ht hξd (S.mdifferentiableAt_φ_apply hX x)).symm
  have hbr2 : mlieBracket I S.ξ X x = cov X x (S.ξ x) - cov S.ξ x (X x) :=
    ((isTorsionFree_iff cov).1 ht hξd hXd).symm
  have hhX_eq := hOp_apply_section S hX x
  rw [hbr1, hbr2] at hhX_eq
  rw [AlmostContactMetricStructure.covDerivPhi_def]
  change cov (fun y ↦ S.φ y (X y)) x (S.ξ x) - S.φ x (cov X x (S.ξ x)) = 0
  have hdiff : cov S.ξ x (S.φ x (X x)) - S.φ x (cov S.ξ x (X x)) =
      -((2 : ℝ) • hOp S x (X x)) := by
    rw [h1, h2, two_smul]; module
  have hsub : cov (fun y ↦ S.φ y (X y)) x (S.ξ x) - S.φ x (cov X x (S.ξ x)) -
      (cov S.ξ x (S.φ x (X x)) - S.φ x (cov S.ξ x (X x))) =
      cov (fun y ↦ S.φ y (X y)) x (S.ξ x) - cov S.ξ x (S.φ x (X x)) -
        S.φ x (cov X x (S.ξ x) - cov S.ξ x (X x)) := by
    rw [map_sub]; module
  rw [hdiff, sub_neg_eq_add] at hsub
  have h2eq : (2 : ℝ) • hOp S x (X x) =
      cov (fun y ↦ S.φ y (X y)) x (S.ξ x) - cov S.ξ x (S.φ x (X x)) -
        S.φ x (cov X x (S.ξ x) - cov S.ξ x (X x)) := by
    rw [hhX_eq, smul_smul]; norm_num
  rw [← h2eq] at hsub
  exact add_right_cancel (hsub.trans (zero_add _).symm)

/-- **Jacobi identity `φ l φ - l = 2 (h² - φ²)` on an almost Kenmotsu manifold** (`\label{2.5}`). -/
theorem φ_jacobiOp_φ_sub_jacobiOp (hak : IsAlmostKenmotsu S) (x : M) (u : TangentSpace I x) :
    S.φ x (jacobiOp S x (S.φ x u)) - jacobiOp S x u =
      2 • (hOp S x (hOp S x u) - S.φ x (S.φ x u)) := by
  let cov := leviCivitaConnection I M
  have hcov := cov.isCovariantDerivativeOn (s := Set.univ)
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  have hh'X : CMDiff ∞ (T% fun y ↦ hPrimeOp S y (X y)) := contMDiff_hPrimeOp_apply S hX
  have h_eq : ∀ (A : Π y : M, TangentSpace I y) (hA : CMDiff ∞ (T% A)),
      jacobiOp S x (A x) =
        -(A x - S.η x (A x) • S.ξ x) - (2 : ℝ) • hPrimeOp S x (A x) -
          hPrimeOp S x (hPrimeOp S x (A x)) -
          (cov (fun y ↦ hPrimeOp S y (A y)) x (S.ξ x) -
            hPrimeOp S x (cov A x (S.ξ x))) := by
    intro A hA
    let h'A : Π y : M, TangentSpace I y := fun y ↦ hPrimeOp S y (A y)
    have hφh_neg : (fun y ↦ S.φ y (hOp S y (A y))) = -h'A :=
      funext fun y ↦ hak.φ_hOp y (A y)
    have hcov_neg : cov (fun y ↦ S.φ y (hOp S y (A y))) x (S.ξ x) =
        -cov h'A x (S.ξ x) := by
      rw [hφh_neg, hcov.neg ((contMDiff_hPrimeOp_apply S hA).mdifferentiableAt (by simp))
        (Set.mem_univ x), neg_apply]
    have hφh_ξ : (fun y ↦ S.φ y (hOp S y (S.ξ y))) = 0 :=
      funext fun y ↦ by simp [hOp_ξ]
    rw [jacobiOp_def, hak.curvatureTensor_ξ_eq_covDeriv hA hξ x, S.η_ξ, hOp_ξ, map_zero,
      sub_zero, one_smul, hφh_ξ, cov.zero, Pi.zero_apply, zero_apply,
      zero_sub, hak.leviCivitaConnection_ξ_eq_add_hPrimeOp x (A x), hcov_neg]
    simp only [hak.φ_hOp]
    simp only [map_add, map_sub, map_smul, hPrimeOp_ξ, smul_zero, sub_zero]
    module
  have hcomm : cov (fun y ↦ S.φ y (X y)) x (S.ξ x) = S.φ x (cov X x (S.ξ x)) :=
    sub_eq_zero.mp (hak.covDerivPhi_ξ hX x)
  let φh'X : Π y : M, TangentSpace I y := fun y ↦ S.φ y (hPrimeOp S y (X y))
  have hcomm2 : cov φh'X x (S.ξ x) = S.φ x (cov (fun y ↦ hPrimeOp S y (X y)) x (S.ξ x)) :=
    sub_eq_zero.mp (hak.covDerivPhi_ξ hh'X x)
  have hanti_sec : (fun y ↦ hPrimeOp S y (S.φ y (X y))) = -φh'X :=
    funext fun y ↦ hak.hPrimeOp_φ y (X y)
  have h_cov_φ : cov (fun y ↦ hPrimeOp S y (S.φ y (X y))) x (S.ξ x) -
      hPrimeOp S x (cov (fun y ↦ S.φ y (X y)) x (S.ξ x)) =
      -S.φ x (cov (fun y ↦ hPrimeOp S y (X y)) x (S.ξ x) -
        hPrimeOp S x (cov X x (S.ξ x))) := by
    have hφh'd : MDiffAt (T% φh'X) x := (S.contMDiff_φ_apply hh'X).mdifferentiableAt (by simp)
    rw [hanti_sec, hcov.neg hφh'd (Set.mem_univ x), neg_apply, hcomm2, hcomm, hak.hPrimeOp_φ,
      map_sub]
    module
  have hh'sq : ∀ w : TangentSpace I x, hPrimeOp S x (hPrimeOp S x w) = hOp S x (hOp S x w) := by
    intro w
    nth_rw 1 [hPrimeOp_def]
    rw [hak.φ_hPrimeOp]
  have h1 := h_eq (fun y ↦ S.φ y (X y)) (S.contMDiff_φ_apply hX)
  have h2 := h_eq X hX
  rw [h_cov_φ] at h1
  simp only [S.η_φ, zero_smul, sub_zero, hak.hPrimeOp_φ, map_neg, hh'sq] at h1
  have hφ_h1 := congrArg (S.φ x) h1
  simp only [map_sub, map_neg, map_smul, S.φ_apply_φ, hak.η_hPrimeOp, hak.η_hOp,
    zero_smul, add_zero, neg_neg] at hφ_h1
  have hη_term : S.η x (cov (fun y ↦ hPrimeOp S y (X y)) x (S.ξ x)) = 0 := by
    have h0 : (fun y ↦ S.η y (hPrimeOp S y (X y))) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ hak.η_hPrimeOp y (X y)
    have hd := congrArg (fun f : M → ℝ ↦ mvfderiv I f x (S.ξ x)) h0
    rw [mvfderiv_const, zero_apply] at hd
    have hce := S.covDerivEta_eq_inner_covDeriv_ξ S.ξ hh'X x
    rw [AlmostContactMetricStructure.covDerivEta_def, hd, zero_sub,
      hak.leviCivitaConnection_ξ_ξ, inner_zero_left] at hce
    linarith
  rw [hη_term, zero_smul, add_zero] at hφ_h1
  rw [hh'sq] at h2
  rw [hφ_h1, h2, S.φ_apply_φ, two_smul]
  module

end IsAlmostKenmotsu

end Papers.arxiv_2005_01552
