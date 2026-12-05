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

public import Papers.arxiv_2005_02322.KappaMuPrimeCovDeriv

import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# `(k, μ)'`-Almost Kenmotsu Horizontal Curvature Formulas (`arXiv:2005.02322`)

Formalizes the horizontal Ricci identity on `h'` and Dileo–Pastore's Propositions 4.2–4.3
giving all horizontal components of the Riemann curvature tensor on `[δ]'` and `[-δ]'` for a
`(k, μ)'`-almost Kenmotsu manifold with `h' ≠ 0`, supporting Section 3 of Dibakar Dey, *"Almost
Kenmotsu metric as Ricci-Yamabe soliton"* (`arXiv:2005.02322`), under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2005.02322».ricciIdentity_hPrime_contactDist`: Ricci commutator for `h'` on `𝓓`.
- `Papers.«arxiv-2005.02322».curvatureTensor_hPrimePos_neg_pos`,
  `curvatureTensor_hPrimeNeg_pos_neg`, `curvatureTensor_hPrimeNeg_pos_pos`,
  `curvatureTensor_hPrimePos_neg_neg`, `curvatureTensor_hPrimePos_neg`,
  `curvatureTensor_hPrimeNeg_pos`, `curvatureTensor_hPrimePos`, `curvatureTensor_hPrimeNeg`:
  Dileo–Pastore Propositions 4.2 and 4.3.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TopologicalSpace VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold TauCeti Topology

noncomputable section

namespace Papers.arxiv_2005_02322

section Section3HorizCurvature

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem contMDiff_hPrime_sec (S : AlmostContactMetricStructure I M) :
    ∀ ⦃X : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% fun x ↦ S.hPrime x (X x)) :=
  fun _ hX ↦ S.contMDiff_hPrime_apply hX

omit [FiniteDimensional ℝ E] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem contMDiff_φ_sec (S : AlmostContactMetricStructure I M) :
    ∀ ⦃X : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% fun x ↦ S.φ x (X x)) :=
  fun _ hX ↦ S.contMDiff_φ_apply hX

omit [T2Space M] in
private theorem leviCivita_torsion_free {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    leviCivitaConnection I M Y x (X x) - leviCivitaConnection I M X x (Y x) =
      mlieBracket I X Y x :=
  ((leviCivitaConnection I M).torsion_eq_zero_iff.mp
    (torsion_leviCivitaConnection_eq_zero (M := M) I)) hX hY

private theorem sig_neg (k : ℝ) (s : Bool) :
    -(if s then deltaOf k else -deltaOf k) = if !s then deltaOf k else -deltaOf k := by
  cases s <;> simp

private theorem sig_ne_zero {k : ℝ} (hk : k < -1) (s : Bool) :
    (if s then deltaOf k else -deltaOf k) ≠ 0 := by
  cases s <;> simp [deltaOf_ne_zero hk]

private theorem sig_sq {k : ℝ} (hk : k ≤ -1) (s : Bool) :
    (if s then deltaOf k else -deltaOf k) ^ 2 = -(k + 1) := by
  cases s <;> simp [deltaOf_sq hk]

private theorem inner_eq_zero_of_mem_hPrimeEigenspace_bool
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hk : k < -1) (s : Bool) {x : M}
    {u v : TangentSpace I x}
    (hu : u ∈ hPrimeEigenspace S (if s then deltaOf k else -deltaOf k) x)
    (hv : v ∈ hPrimeEigenspace S (if !s then deltaOf k else -deltaOf k) x) :
    inner ℝ u v = 0 := by
  cases s
  · rw [real_inner_comm]
    exact inner_eq_zero_of_mem_hPrimeEigenspace_pos_neg hKM hk hv hu
  · exact inner_eq_zero_of_mem_hPrimeEigenspace_pos_neg hKM hk hu hv

private theorem φ_mem_hPrimeEigenspace_bool
    {S : AlmostContactMetricStructure I M} (hAK : S.IsAlmostKenmotsu) (k : ℝ) (s : Bool)
    {x : M} {u : TangentSpace I x}
    (hu : u ∈ hPrimeEigenspace S (if s then deltaOf k else -deltaOf k) x) :
    S.φ x u ∈ hPrimeEigenspace S (if !s then deltaOf k else -deltaOf k) x := by
  rw [← sig_neg k s]
  exact φ_mem_hPrimeEigenspace_neg hAK hu

private theorem hPrimeProjBool_mem
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hk : k < -1) (s : Bool) (x : M)
    (z : TangentSpace I x) :
    (if s then hPrimeProjPos S k x z else hPrimeProjNeg S k x z) ∈
      hPrimeEigenspace S (if s then deltaOf k else -deltaOf k) x := by
  cases s
  · exact hPrimeProjNeg_mem_hPrimeEigenspace hKM hk x z
  · exact hPrimeProjPos_mem_hPrimeEigenspace hKM hk x z

omit [T2Space M] in
private theorem eq_smul_ξ_add_hPrimeProjBool
    (S : AlmostContactMetricStructure I M) (k : ℝ) (s : Bool) (x : M) (z : TangentSpace I x) :
    z = S.η x z • S.ξ x + (if s then hPrimeProjPos S k x z else hPrimeProjNeg S k x z) +
      (if !s then hPrimeProjPos S k x z else hPrimeProjNeg S k x z) := by
  have hz := eq_smul_ξ_add_hPrimeProjPos_add_hPrimeProjNeg S k x z
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    conv_lhs => rw [hz]
    abel
  · exact hz

private theorem exists_contMDiff_contactDist_eq
    (S : AlmostContactMetricStructure I M) {x : M} {u : TangentSpace I x}
    (hu : u ∈ contactDist S x) :
    ∃ U : Π y : M, TangentSpace I y,
      CMDiff ∞ (T% U) ∧ U x = u ∧ ∀ y : M, U y ∈ contactDist S y := by
  obtain ⟨U₀, hU₀, hU₀x⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  refine ⟨fun y ↦ U₀ y - S.η y (U₀ y) • S.ξ y,
    hU₀.sub_section ((S.contMDiff_η_apply hU₀).smul_section S.contMDiff_ξ), ?_, fun y ↦ by simp⟩
  simp [hU₀x, (mem_contactDist S x u).mp hu]

private theorem eta_leviCivitaConnection_of_mem_contactDist
    {S : AlmostContactMetricStructure I M} (hAK : S.IsAlmostKenmotsu)
    {Y : Π y : M, TangentSpace I y} {x : M} (hYd : MDiffAt (T% Y) x)
    (hYD : ∀ y : M, Y y ∈ contactDist S y) {u : TangentSpace I x} (hu : u ∈ contactDist S x) :
    S.η x (leviCivitaConnection I M Y x u) = -inner ℝ (u + S.hPrime x u) (Y x) := by
  obtain ⟨U, -, hUx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have h0 := hmc.mvfderiv_inner_eq U hYd (S.mdifferentiableAt_ξ x)
  have hfun : (fun y ↦ inner ℝ (Y y) (S.ξ y)) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ (S.inner_ξ_right y (Y y)).trans ((mem_contactDist S y (Y y)).mp (hYD y))
  rw [hfun, mvfderiv_const, zero_apply] at h0
  dsimp only at h0
  rw [hUx, hAK.covDeriv_ξ_eq_hPrime, (mem_contactDist S x u).mp hu, zero_smul, sub_zero,
    S.inner_ξ_right] at h0
  linarith [real_inner_comm (u + S.hPrime x u) (Y x)]

private theorem covDeriv_ξ_of_mem_contactDist
    {S : AlmostContactMetricStructure I M} (hAK : S.IsAlmostKenmotsu)
    {x : M} {u : TangentSpace I x} (hu : u ∈ contactDist S x) :
    leviCivitaConnection I M S.ξ x u = u + S.hPrime x u := by
  rw [hAK.covDeriv_ξ_eq_hPrime, (mem_contactDist S x u).mp hu, zero_smul, sub_zero]

private theorem inner_covDerivEndo_hOp_eq_zero_of_mem_contactDist
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {x : M} {u v w : TangentSpace I x}
    (hu : u ∈ contactDist S x) (hv : v ∈ contactDist S x) (hw : w ∈ contactDist S x) :
    inner ℝ (covDerivEndo S.hOp x u v) w = 0 := by
  have heq : S.hOp = fun y ↦ (S.φ y).comp (S.hPrime y) := by
    funext y; ext z; exact (hKM.isAlmostKenmotsu.φ_hPrime y z).symm
  rw [heq, covDerivEndo_comp (contMDiff_φ_sec S) (contMDiff_hPrime_sec S) x u v, inner_add_left,
    S.inner_φ_left, inner_covDerivEndo_φ_eq_zero_of_mem_contactDist hKM hne hu
      (hKM.isAlmostKenmotsu.η_hPrime x v) hw]
  have hdz : inner ℝ (covDerivEndo S.hPrime x u v) (S.φ x w) = 0 := by
    have hcp := covDerivEndo_hPrime_eq hKM hne x u v
    rw [(mem_contactDist S x u).mp hu, (mem_contactDist S x v).mp hv] at hcp
    simp only [mul_zero, sub_zero, zero_smul, add_zero] at hcp
    rw [hcp, real_inner_smul_left, S.inner_ξ_left, S.η_φ, mul_zero]
  rw [hdz, neg_zero, add_zero]

private theorem curvatureTensor_comm_endomorphism
    {T : ∀ y : M, TangentSpace I y →ₗ[ℝ] TangentSpace I y}
    (hT : ∀ ⦃W : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% W) → CMDiff ∞ (T% fun y ↦ T y (W y)))
    {X Y Z : Π y : M, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    (leviCivitaConnection I M).curvatureTensor x (X x) (Y x) (T x (Z x)) -
        T x ((leviCivitaConnection I M).curvatureTensor x (X x) (Y x) (Z x)) =
      leviCivitaConnection I M (fun y ↦ covDerivEndo T y (Y y) (Z y)) x (X x) -
        leviCivitaConnection I M (fun y ↦ covDerivEndo T y (X y) (Z y)) x (Y x) +
        covDerivEndo T x (X x) (leviCivitaConnection I M Z x (Y x)) -
        covDerivEndo T x (Y x) (leviCivitaConnection I M Z x (X x)) -
        covDerivEndo T x (mlieBracket I X Y x) (Z x) := by
  let cov := leviCivitaConnection I M
  have hcov := cov.isCovariantDerivativeOn (s := Set.univ)
  have hZd : MDiffAt (T% Z) x := hZ.contMDiffAt.mdifferentiableAt (by simp)
  have hstep : ∀ {W : Π y : M, TangentSpace I y}, CMDiff ∞ (T% W) →
      cov (fun y ↦ cov (fun z ↦ T z (Z z)) y (W y)) x =
        cov (fun y ↦ covDerivEndo T y (W y) (Z y)) x +
          cov (fun y ↦ T y (cov Z y (W y))) x := fun {W} hW ↦ by
    have hfun : (fun y ↦ cov (fun z ↦ T z (Z z)) y (W y)) =
        (fun y ↦ covDerivEndo T y (W y) (Z y)) + (fun y ↦ T y (cov Z y (W y))) := by
      funext y
      simp only [Pi.add_apply, covDerivEndo_apply hT (hZ.contMDiffAt.mdifferentiableAt (by simp))]
      abel
    have hA : MDiffAt (T% fun y ↦ covDerivEndo T y (W y) (Z y)) x :=
      ((contMDiff_covDerivEndo_apply hT hW hZ).contMDiffAt (x := x)).mdifferentiableAt (by simp)
    have hB : MDiffAt (T% fun y ↦ T y (cov Z y (W y))) x :=
      ((hT (cov.contMDiff_apply hW (by simpa using hZ))).contMDiffAt (x := x)).mdifferentiableAt
        (by simp)
    rw [hfun, hcov.add hA hB (Set.mem_univ x)]
  have hXY := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L (X x)) (hstep hY)
  have hYX := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L (Y x)) (hstep hX)
  have hc1 := covDerivEndo_apply hT
    (((cov.contMDiff_apply hY (by simpa using hZ)).contMDiffAt (x := x)).mdifferentiableAt
      (by simp)) (X x)
  have hc2 := covDerivEndo_apply hT
    (((cov.contMDiff_apply hX (by simpa using hZ)).contMDiffAt (x := x)).mdifferentiableAt
      (by simp)) (Y x)
  have hc3 := covDerivEndo_apply hT hZd (mlieBracket I X Y x)
  rw [cov.curvatureTensor_apply x hX hY (hT hZ), cov.curvatureTensor_apply x hX hY hZ,
    cov.curvatureOperator_apply, cov.curvatureOperator_apply, hXY, hYX, add_apply, add_apply,
    map_sub, map_sub, hc1, hc2, hc3]
  abel

omit [T2Space M] in
private theorem covDeriv_inner_smul_ξ
    {S : AlmostContactMetricStructure I M}
    {T : ∀ y : M, TangentSpace I y →ₗ[ℝ] TangentSpace I y}
    {B Z U W : Π y : M, TangentSpace I y}
    (hB : CMDiff ∞ (T% B)) (hZ : CMDiff ∞ (T% Z))
    (hfun : (fun y ↦ covDerivEndo T y (W y) (Z y)) = (fun y ↦ inner ℝ (B y) (Z y)) • S.ξ)
    (x : M) :
    leviCivitaConnection I M (fun y ↦ covDerivEndo T y (W y) (Z y)) x (U x) =
      inner ℝ (B x) (Z x) • leviCivitaConnection I M S.ξ x (U x) +
        (inner ℝ (leviCivitaConnection I M B x (U x)) (Z x) +
          inner ℝ (B x) (leviCivitaConnection I M Z x (U x))) • S.ξ x := by
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hf : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ inner ℝ (B y) (Z y)) :=
    ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id) hB hZ
  rw [hfun, hcov.leibniz (S.mdifferentiableAt_ξ x) (hf.contMDiffAt.mdifferentiableAt (by simp))
    (Set.mem_univ x), add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    hmc.mvfderiv_inner_eq U (hB.contMDiffAt.mdifferentiableAt (by simp))
      (hZ.contMDiffAt.mdifferentiableAt (by simp))]

/-- **Dileo–Pastore Ricci identity on `h'`** for horizontal vectors `u, v, w ∈ contactDist S x`:
`R(u, v)(h' w) - h'(R(u, v) w) = (k + 2)(⟪v, w⟫ h' u - ⟪u, w⟫ h' v - ⟪h' v, w⟫ u + ⟪h' u, w⟫ v)`.
-/
theorem ricciIdentity_hPrime_contactDist
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {x : M} {u v w : TangentSpace I x}
    (hu : u ∈ contactDist S x) (hv : v ∈ contactDist S x) (hw : w ∈ contactDist S x) :
    (leviCivitaConnection I M).curvatureTensor x u v (S.hPrime x w) -
        S.hPrime x ((leviCivitaConnection I M).curvatureTensor x u v w) =
      (k + 2) • (inner ℝ v w • S.hPrime x u - inner ℝ u w • S.hPrime x v -
        inner ℝ (S.hPrime x v) w • u + inner ℝ (S.hPrime x u) w • v) := by
  obtain ⟨X, hX, rfl, hXD⟩ := exists_contMDiff_contactDist_eq S hu
  obtain ⟨Y, hY, rfl, hYD⟩ := exists_contMDiff_contactDist_eq S hv
  obtain ⟨Z, hZ, rfl, hZD⟩ := exists_contMDiff_contactDist_eq S hw
  let cov := leviCivitaConnection I M
  have hcov := cov.isCovariantDerivativeOn (s := Set.univ)
  have hXd : MDiffAt (T% X) x := hX.contMDiffAt.mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) x := hY.contMDiffAt.mdifferentiableAt (by simp)
  have hZd : MDiffAt (T% Z) x := hZ.contMDiffAt.mdifferentiableAt (by simp)
  let A : (Π y : M, TangentSpace I y) → Π y : M, TangentSpace I y :=
    fun W y ↦ (k + 1) • W y - S.hPrime y (W y)
  have hA_sm : ∀ {W : Π y : M, TangentSpace I y},
      CMDiff ∞ (T% W) → CMDiff ∞ (T% fun y ↦ A W y) :=
    fun {W} hW ↦ (contMDiff_const.smul_section hW).sub_section (S.contMDiff_hPrime_apply hW)
  have hA_cov : ∀ {U W : Π y : M, TangentSpace I y}, CMDiff ∞ (T% W) →
      cov (fun y ↦ A W y) x (U x) = (k + 1) • cov W x (U x) -
        covDerivEndo S.hPrime x (U x) (W x) - S.hPrime x (cov W x (U x)) := fun {U W} hW ↦ by
    have hsub : (fun y ↦ A W y) = (fun _ : M ↦ k + 1) • W - fun y ↦ S.hPrime y (W y) := rfl
    have hcde := covDerivEndo_apply (contMDiff_hPrime_sec S)
      (hW.contMDiffAt.mdifferentiableAt (by simp)) (U x)
    rw [hsub, hcov.sub ((contMDiff_const.smul_section hW).contMDiffAt.mdifferentiableAt
        (by simp)) ((S.contMDiff_hPrime_apply hW).contMDiffAt.mdifferentiableAt (by simp))
        (Set.mem_univ x),
      sub_apply, hcov.leibniz (hW.contMDiffAt.mdifferentiableAt (by simp))
        mdifferentiableAt_const (Set.mem_univ x),
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, mvfderiv_const]
    simp only [zero_apply, zero_smul, add_zero]
    rw [hcde]; abel
  have hfun : ∀ {W : Π y : M, TangentSpace I y}, (∀ y, W y ∈ contactDist S y) →
      (fun y ↦ covDerivEndo S.hPrime y (W y) (Z y)) =
        (fun y ↦ inner ℝ (A W y) (Z y)) • S.ξ := fun {W} hWD ↦ by
    funext y
    rw [covDerivEndo_hPrime_eq hKM hne, (mem_contactDist S y (W y)).mp (hWD y),
      (mem_contactDist S y (Z y)).mp (hZD y)]
    simp [A]
  have hcomm := curvatureTensor_comm_endomorphism (contMDiff_hPrime_sec S) hX hY hZ x
  rw [covDeriv_inner_smul_ξ (hA_sm hY) hZ (hfun hYD) x,
    covDeriv_inner_smul_ξ (hA_sm hX) hZ (hfun hXD) x] at hcomm
  have hbr := mlieBracket_mem_contactDist_of_isAlmostKenmotsu hKM.isAlmostKenmotsu hX hY hXD hYD x
  have hbr_eq := covDerivEndo_hPrime_eq hKM hne x (mlieBracket I X Y x) (Z x)
  rw [(mem_contactDist S x _).mp hbr, (mem_contactDist S x _).mp (hZD x)] at hbr_eq
  simp only [sub_zero, zero_smul, add_zero] at hbr_eq
  have hc_XY := covDerivEndo_hPrime_eq hKM hne x (X x) (cov Z x (Y x))
  have hc_YX := covDerivEndo_hPrime_eq hKM hne x (Y x) (cov Z x (X x))
  rw [(mem_contactDist S x _).mp (hXD x)] at hc_XY
  rw [(mem_contactDist S x _).mp (hYD x)] at hc_YX
  simp only [zero_mul, mul_zero, sub_zero, zero_smul] at hc_XY hc_YX
  have hlin : (k + 1) • cov Y x (X x) - covDerivEndo S.hPrime x (X x) (Y x) -
      S.hPrime x (cov Y x (X x)) -
      ((k + 1) • cov X x (Y x) - covDerivEndo S.hPrime x (Y x) (X x) -
        S.hPrime x (cov X x (Y x))) =
      (k + 1) • mlieBracket I X Y x - S.hPrime x (mlieBracket I X Y x) := by
    rw [← leviCivita_torsion_free hXd hYd]
    have hcm := covDerivEndo_hPrime_eq hKM hne x (X x) (Y x)
    have hcm' := covDerivEndo_hPrime_eq hKM hne x (Y x) (X x)
    rw [(mem_contactDist S x _).mp (hXD x), (mem_contactDist S x _).mp (hYD x)] at hcm hcm'
    simp only [mul_zero, sub_zero, zero_smul, add_zero] at hcm hcm'
    have hsym : inner ℝ ((k + 1) • X x - S.hPrime x (X x)) (Y x) =
        inner ℝ ((k + 1) • Y x - S.hPrime x (Y x)) (X x) := by
      simp only [inner_sub_left, real_inner_smul_left]
      rw [real_inner_comm (Y x) (X x), hKM.isAlmostKenmotsu.inner_hPrime_left,
        real_inner_comm (X x) (S.hPrime x (Y x))]
    rw [hcm, hcm', hsym, map_sub]
    module
  have h_sc : inner ℝ (cov (fun y ↦ A Y y) x (X x)) (Z x) =
      inner ℝ (cov (fun y ↦ A X y) x (Y x)) (Z x) +
        inner ℝ ((k + 1) • mlieBracket I X Y x - S.hPrime x (mlieBracket I X Y x)) (Z x) := by
    rw [hA_cov hY, hA_cov hX, ← sub_eq_zero, ← sub_sub, ← inner_sub_left, ← inner_sub_left, hlin,
      sub_self, inner_zero_left]
  rw [hcomm, hbr_eq, hc_XY, hc_YX, covDeriv_ξ_of_mem_contactDist hKM.isAlmostKenmotsu (hXD x),
    covDeriv_ξ_of_mem_contactDist hKM.isAlmostKenmotsu (hYD x),
    eta_leviCivitaConnection_of_mem_contactDist hKM.isAlmostKenmotsu hZd hZD (hXD x),
    eta_leviCivitaConnection_of_mem_contactDist hKM.isAlmostKenmotsu hZd hZD (hYD x), h_sc]
  dsimp only [A]
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
  module

private theorem ricciIdentity_φ_contactDist
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {x : M} {u v w : TangentSpace I x}
    (hu : u ∈ contactDist S x) (hv : v ∈ contactDist S x) (hw : w ∈ contactDist S x) :
    (leviCivitaConnection I M).curvatureTensor x u v (S.φ x w) -
        S.φ x ((leviCivitaConnection I M).curvatureTensor x u v w) =
      inner ℝ (S.φ x v + S.hOp x v) w • (u + S.hPrime x u) -
        inner ℝ (S.φ x u + S.hOp x u) w • (v + S.hPrime x v) +
        inner ℝ (v + S.hPrime x v) w • (S.φ x u + S.hOp x u) -
        inner ℝ (u + S.hPrime x u) w • (S.φ x v + S.hOp x v) := by
  obtain ⟨X, hX, rfl, hXD⟩ := exists_contMDiff_contactDist_eq S hu
  obtain ⟨Y, hY, rfl, hYD⟩ := exists_contMDiff_contactDist_eq S hv
  obtain ⟨Z, hZ, rfl, hZD⟩ := exists_contMDiff_contactDist_eq S hw
  let cov := leviCivitaConnection I M
  have hcov := cov.isCovariantDerivativeOn (s := Set.univ)
  have hXd : MDiffAt (T% X) x := hX.contMDiffAt.mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) x := hY.contMDiffAt.mdifferentiableAt (by simp)
  have hZd : MDiffAt (T% Z) x := hZ.contMDiffAt.mdifferentiableAt (by simp)
  have hh : ∀ ⦃W : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% W) → CMDiff ∞ (T% fun y ↦ S.hOp y (W y)) :=
    fun _ hW ↦ S.contMDiff_hOp_apply hW
  let B : (Π y : M, TangentSpace I y) → Π y : M, TangentSpace I y :=
    fun W y ↦ S.φ y (W y) + S.hOp y (W y)
  have hB_sm : ∀ {W : Π y : M, TangentSpace I y},
      CMDiff ∞ (T% W) → CMDiff ∞ (T% fun y ↦ B W y) :=
    fun {W} hW ↦ (contMDiff_φ_sec S hW).add_section (hh hW)
  have hfun : ∀ {W : Π y : M, TangentSpace I y}, (∀ y, W y ∈ contactDist S y) →
      (fun y ↦ covDerivEndo S.φ y (W y) (Z y)) = (fun y ↦ inner ℝ (B W y) (Z y)) • S.ξ :=
    fun {W} _ ↦ by
      funext y; rw [covDerivEndo_φ_eq hKM hne, (mem_contactDist S y (Z y)).mp (hZD y)]; simp [B]
  have hB_cov : ∀ {U W : Π y : M, TangentSpace I y}, CMDiff ∞ (T% W) →
      cov (fun y ↦ B W y) x (U x) = covDerivEndo S.φ x (U x) (W x) + S.φ x (cov W x (U x)) +
        covDerivEndo S.hOp x (U x) (W x) + S.hOp x (cov W x (U x)) := fun {U W} hW ↦ by
    have hsum : (fun y ↦ B W y) = (fun y ↦ S.φ y (W y)) + fun y ↦ S.hOp y (W y) := rfl
    have hWd := hW.contMDiffAt (x := x) |>.mdifferentiableAt (by simp)
    rw [hsum, hcov.add ((contMDiff_φ_sec S hW).contMDiffAt.mdifferentiableAt (by simp))
      ((hh hW).contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ x), add_apply,
      covDerivEndo_apply (contMDiff_φ_sec S) hWd (U x), covDerivEndo_apply hh hWd (U x)]
    abel
  have hcomm := curvatureTensor_comm_endomorphism (contMDiff_φ_sec S) hX hY hZ x
  rw [covDeriv_inner_smul_ξ (hB_sm hY) hZ (hfun hYD) x,
    covDeriv_inner_smul_ξ (hB_sm hX) hZ (hfun hXD) x] at hcomm
  have hbr_eq := covDerivEndo_φ_eq hKM hne x (mlieBracket I X Y x) (Z x)
  rw [(mem_contactDist S x _).mp (hZD x)] at hbr_eq
  simp only [zero_smul, sub_zero] at hbr_eq
  have h_sc : inner ℝ (cov (fun y ↦ B Y y) x (X x)) (Z x) =
      inner ℝ (cov (fun y ↦ B X y) x (Y x)) (Z x) +
        inner ℝ (S.φ x (mlieBracket I X Y x) + S.hOp x (mlieBracket I X Y x)) (Z x) := by
    have hdiff : cov (fun y ↦ B Y y) x (X x) - cov (fun y ↦ B X y) x (Y x) -
        (S.φ x (mlieBracket I X Y x) + S.hOp x (mlieBracket I X Y x)) =
        (covDerivEndo S.φ x (X x) (Y x) - covDerivEndo S.φ x (Y x) (X x)) +
          (covDerivEndo S.hOp x (X x) (Y x) - covDerivEndo S.hOp x (Y x) (X x)) := by
      rw [hB_cov hY, hB_cov hX, ← leviCivita_torsion_free hXd hYd, map_sub, map_sub]
      module
    have h0 := congrArg (fun v ↦ inner ℝ v (Z x)) hdiff
    simp only [inner_sub_left, inner_add_left] at h0
    rw [inner_covDerivEndo_φ_eq_zero_of_mem_contactDist hKM hne (hXD x) (hYD x) (hZD x),
      inner_covDerivEndo_φ_eq_zero_of_mem_contactDist hKM hne (hYD x) (hXD x) (hZD x),
      inner_covDerivEndo_hOp_eq_zero_of_mem_contactDist hKM hne (hXD x) (hYD x) (hZD x),
      inner_covDerivEndo_hOp_eq_zero_of_mem_contactDist hKM hne (hYD x) (hXD x) (hZD x)] at h0
    rw [inner_add_left]
    linarith
  rw [hcomm, hbr_eq, covDerivEndo_φ_eq hKM hne x (X x) (cov Z x (Y x)),
    covDerivEndo_φ_eq hKM hne x (Y x) (cov Z x (X x)),
    covDeriv_ξ_of_mem_contactDist hKM.isAlmostKenmotsu (hXD x),
    covDeriv_ξ_of_mem_contactDist hKM.isAlmostKenmotsu (hYD x),
    eta_leviCivitaConnection_of_mem_contactDist hKM.isAlmostKenmotsu hZd hZD (hXD x),
    eta_leviCivitaConnection_of_mem_contactDist hKM.isAlmostKenmotsu hZd hZD (hYD x), h_sc]
  dsimp only [B]
  module

private theorem curvatureTensor_mem_contactDist
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {x : M} {u v w : TangentSpace I x}
    (hu : u ∈ contactDist S x) (hv : v ∈ contactDist S x) :
    (leviCivitaConnection I M).curvatureTensor x u v w ∈ contactDist S x := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  rw [mem_contactDist, ← S.inner_ξ_right, hmc.inner_curvatureTensor_eq_neg,
    hKM.curvatureTensor_ξ_eq, (mem_contactDist S x u).mp hu, (mem_contactDist S x v).mp hv]
  simp

private theorem curvatureTensor_mem_hPrimeEigenspace
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {σ : ℝ} (hσ : σ ≠ 0) {x : M} {u v w : TangentSpace I x}
    (hu : u ∈ hPrimeEigenspace S σ x)
    (hv : v ∈ hPrimeEigenspace S σ x)
    (hw : w ∈ hPrimeEigenspace S σ x) :
    (leviCivitaConnection I M).curvatureTensor x u v w ∈ hPrimeEigenspace S σ x := by
  have hu' := (mem_hPrimeEigenspace S σ x u).mp hu
  have hv' := (mem_hPrimeEigenspace S σ x v).mp hv
  have hw' := (mem_hPrimeEigenspace S σ x w).mp hw
  have hric := ricciIdentity_hPrime_contactDist hKM hne hu'.1 hv'.1 hw'.1
  rw [hu'.2, hv'.2, hw'.2, real_inner_smul_left, real_inner_smul_left, map_smul] at hric
  have h0 : σ • (leviCivitaConnection I M).curvatureTensor x u v w -
      S.hPrime x ((leviCivitaConnection I M).curvatureTensor x u v w) = 0 := by
    rw [hric]; module
  exact (mem_hPrimeEigenspace_iff_of_ne_zero hKM.isAlmostKenmotsu hσ x _).mpr
    (sub_eq_zero.mp h0).symm

private theorem curvatureTensor_hPrime_mixed
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    (s : Bool) {x : M} {u v w : TangentSpace I x}
    (hu : u ∈ hPrimeEigenspace S (if s then deltaOf k else -deltaOf k) x)
    (hv : v ∈ hPrimeEigenspace S (if !s then deltaOf k else -deltaOf k) x)
    (hw : w ∈ hPrimeEigenspace S (if s then deltaOf k else -deltaOf k) x) :
    (leviCivitaConnection I M).curvatureTensor x u v w = (k + 2) • inner ℝ u w • v := by
  have hk := kappa_lt_neg_one_of_hPrime_ne_zero hKM hne
  have hσ := sig_ne_zero hk s
  have hu' := (mem_hPrimeEigenspace S _ x u).mp hu
  have hv' := (mem_hPrimeEigenspace S _ x v).mp hv
  have hw' := (mem_hPrimeEigenspace S _ x w).mp hw
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero (M := M) I
  refine ext_inner_right ℝ fun z ↦ ?_
  let zsame := if s then hPrimeProjPos S k x z else hPrimeProjNeg S k x z
  let zopp := if !s then hPrimeProjPos S k x z else hPrimeProjNeg S k x z
  have hzsame : zsame ∈ hPrimeEigenspace S (if s then deltaOf k else -deltaOf k) x :=
    hPrimeProjBool_mem hKM hk s x z
  have hzopp : zopp ∈ hPrimeEigenspace S (if !s then deltaOf k else -deltaOf k) x :=
    hPrimeProjBool_mem hKM hk (!s) x z
  have hzdec : z = S.η x z • S.ξ x + zsame + zopp := eq_smul_ξ_add_hPrimeProjBool S k s x z
  have hξ_l : inner ℝ ((leviCivitaConnection I M).curvatureTensor x u v w) (S.ξ x) = 0 := by
    rw [S.inner_ξ_right]
    exact (mem_contactDist S x _).mp (curvatureTensor_mem_contactDist hKM hu'.1 hv'.1)
  have hsame_l : inner ℝ ((leviCivitaConnection I M).curvatureTensor x u v w) zsame = 0 := by
    rw [hmc.inner_curvatureTensor_swap_pairs ht]
    exact inner_eq_zero_of_mem_hPrimeEigenspace_bool hKM hk s
      (curvatureTensor_mem_hPrimeEigenspace hKM hne hσ hw hzsame hu) hv
  have hsame_r : inner ℝ v zsame = 0 := by
    rw [real_inner_comm]
    exact inner_eq_zero_of_mem_hPrimeEigenspace_bool hKM hk s hzsame hv
  have hopp_l : inner ℝ ((leviCivitaConnection I M).curvatureTensor x u v w) zopp =
      (k + 2) * inner ℝ u w * inner ℝ v zopp := by
    have hric := congrArg (fun q ↦ inner ℝ q zopp)
      (ricciIdentity_hPrime_contactDist hKM hne hu'.1 hv'.1 hw'.1)
    have hzopp' := (mem_hPrimeEigenspace S _ x zopp).mp hzopp
    have hvw0 : inner ℝ v w = 0 := by
      rw [real_inner_comm]; exact inner_eq_zero_of_mem_hPrimeEigenspace_bool hKM hk s hw hv
    have huz0 : inner ℝ u zopp = 0 :=
      inner_eq_zero_of_mem_hPrimeEigenspace_bool hKM hk s hu hzopp
    rw [inner_sub_left, hw'.2, map_smul, hu'.2, hv'.2, hvw0, real_inner_smul_left,
      hKM.isAlmostKenmotsu.inner_hPrime_left, hzopp'.2] at hric
    simp only [smul_add, smul_sub, smul_smul, inner_add_left, inner_sub_left,
      real_inner_smul_left, real_inner_smul_right, huz0, hvw0, mul_zero, zero_mul, sub_zero,
      zero_sub] at hric
    have h2 : (2 * (if s then deltaOf k else -deltaOf k)) *
          inner ℝ ((leviCivitaConnection I M).curvatureTensor x u v w) zopp =
        (2 * (if s then deltaOf k else -deltaOf k)) *
          ((k + 2) * inner ℝ u w * inner ℝ v zopp) := by
      cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false]
        at hric ⊢ <;> linarith
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hσ) h2
  conv_lhs => rw [hzdec]
  conv_rhs => rw [hzdec]
  simp only [inner_add_right, real_inner_smul_right, real_inner_smul_left, map_smul, hξ_l,
    hsame_l, hopp_l, hsame_r, S.inner_ξ_right, hv'.1, mul_zero, add_zero, zero_add]
  ring

/-- **Dileo–Pastore Proposition 4.2 (mixed `(+, -, +)` component)**:
for `u, w ∈ [δ]'_x` and `v ∈ [-δ]'_x`, `R(u, v) w = (k + 2) ⟪u, w⟫ v`. -/
theorem curvatureTensor_hPrimePos_neg_pos
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {x : M} {u v w : TangentSpace I x}
    (hu : u ∈ hPrimeEigenspace S (deltaOf k) x)
    (hv : v ∈ hPrimeEigenspace S (-deltaOf k) x)
    (hw : w ∈ hPrimeEigenspace S (deltaOf k) x) :
    (leviCivitaConnection I M).curvatureTensor x u v w = (k + 2) • inner ℝ u w • v :=
  curvatureTensor_hPrime_mixed hKM hne true hu hv hw

/-- **Dileo–Pastore Proposition 4.2 (mixed `(-, +, -)` component)**:
for `u, w ∈ [-δ]'_x` and `v ∈ [δ]'_x`, `R(u, v) w = (k + 2) ⟪u, w⟫ v`. -/
theorem curvatureTensor_hPrimeNeg_pos_neg
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {x : M} {u v w : TangentSpace I x}
    (hu : u ∈ hPrimeEigenspace S (-deltaOf k) x)
    (hv : v ∈ hPrimeEigenspace S (deltaOf k) x)
    (hw : w ∈ hPrimeEigenspace S (-deltaOf k) x) :
    (leviCivitaConnection I M).curvatureTensor x u v w = (k + 2) • inner ℝ u w • v :=
  curvatureTensor_hPrime_mixed hKM hne false hu hv hw

/-- **Dileo–Pastore Proposition 4.2 (antisymmetric `(-, +, +)` component)**:
for `u ∈ [-δ]'_x` and `v, w ∈ [δ]'_x`, `R(u, v) w = -(k + 2) ⟪v, w⟫ u`. -/
theorem curvatureTensor_hPrimeNeg_pos_pos
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {x : M} {u v w : TangentSpace I x}
    (hu : u ∈ hPrimeEigenspace S (-deltaOf k) x)
    (hv : v ∈ hPrimeEigenspace S (deltaOf k) x)
    (hw : w ∈ hPrimeEigenspace S (deltaOf k) x) :
    (leviCivitaConnection I M).curvatureTensor x u v w = -(k + 2) • inner ℝ v w • u := by
  rw [(leviCivitaConnection I M).curvatureTensor_antisymm x u v, LinearMap.neg_apply,
    curvatureTensor_hPrimePos_neg_pos hKM hne hv hu hw, neg_smul]

/-- **Dileo–Pastore Proposition 4.2 (antisymmetric `(+, -, -)` component)**:
for `u ∈ [δ]'_x` and `v, w ∈ [-δ]'_x`, `R(u, v) w = -(k + 2) ⟪v, w⟫ u`. -/
theorem curvatureTensor_hPrimePos_neg_neg
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {x : M} {u v w : TangentSpace I x}
    (hu : u ∈ hPrimeEigenspace S (deltaOf k) x)
    (hv : v ∈ hPrimeEigenspace S (-deltaOf k) x)
    (hw : w ∈ hPrimeEigenspace S (-deltaOf k) x) :
    (leviCivitaConnection I M).curvatureTensor x u v w = -(k + 2) • inner ℝ v w • u := by
  rw [(leviCivitaConnection I M).curvatureTensor_antisymm x u v, LinearMap.neg_apply,
    curvatureTensor_hPrimeNeg_pos_neg hKM hne hv hu hw, neg_smul]

private theorem curvatureTensor_hPrime_same_same_opp
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    (s : Bool) {x : M} {u v w : TangentSpace I x}
    (hu : u ∈ hPrimeEigenspace S (if s then deltaOf k else -deltaOf k) x)
    (hv : v ∈ hPrimeEigenspace S (if s then deltaOf k else -deltaOf k) x)
    (hw : w ∈ hPrimeEigenspace S (if !s then deltaOf k else -deltaOf k) x) :
    (leviCivitaConnection I M).curvatureTensor x u v w = 0 := by
  have ht := torsion_leviCivitaConnection_eq_zero (M := M) I
  have hcyc := (leviCivitaConnection I M).curvatureTensor_cyclic_eq_zero ht x u v w
  have h1 := curvatureTensor_hPrime_mixed hKM hne s hv hw hu
  have h2 : (leviCivitaConnection I M).curvatureTensor x w u v =
      -((leviCivitaConnection I M).curvatureTensor x u w v) := by
    rw [(leviCivitaConnection I M).curvatureTensor_antisymm x w u, LinearMap.neg_apply]
  rw [curvatureTensor_hPrime_mixed hKM hne s hu hw hv] at h2
  rw [h1, h2, real_inner_comm v u, add_assoc, add_neg_cancel, add_zero] at hcyc
  exact hcyc

/-- **Dileo–Pastore Proposition 4.2 (`(+, +, -)` component)**:
for `u, v ∈ [δ]'_x` and `w ∈ [-δ]'_x`, `R(u, v) w = 0`. -/
theorem curvatureTensor_hPrimePos_neg
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {x : M} {u v w : TangentSpace I x}
    (hu : u ∈ hPrimeEigenspace S (deltaOf k) x)
    (hv : v ∈ hPrimeEigenspace S (deltaOf k) x)
    (hw : w ∈ hPrimeEigenspace S (-deltaOf k) x) :
    (leviCivitaConnection I M).curvatureTensor x u v w = 0 :=
  curvatureTensor_hPrime_same_same_opp hKM hne true hu hv hw

/-- **Dileo–Pastore Proposition 4.2 (`(-, -, +)` component)**:
for `u, v ∈ [-δ]'_x` and `w ∈ [δ]'_x`, `R(u, v) w = 0`. -/
theorem curvatureTensor_hPrimeNeg_pos
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {x : M} {u v w : TangentSpace I x}
    (hu : u ∈ hPrimeEigenspace S (-deltaOf k) x)
    (hv : v ∈ hPrimeEigenspace S (-deltaOf k) x)
    (hw : w ∈ hPrimeEigenspace S (deltaOf k) x) :
    (leviCivitaConnection I M).curvatureTensor x u v w = 0 :=
  curvatureTensor_hPrime_same_same_opp hKM hne false hu hv hw

private theorem curvatureTensor_hPrime_same
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    (s : Bool) {x : M} {u v w : TangentSpace I x}
    (hu : u ∈ hPrimeEigenspace S (if s then deltaOf k else -deltaOf k) x)
    (hv : v ∈ hPrimeEigenspace S (if s then deltaOf k else -deltaOf k) x)
    (hw : w ∈ hPrimeEigenspace S (if s then deltaOf k else -deltaOf k) x) :
    (leviCivitaConnection I M).curvatureTensor x u v w =
      (k - 2 * (if s then deltaOf k else -deltaOf k)) • (inner ℝ v w • u - inner ℝ u w • v) := by
  have hk := kappa_lt_neg_one_of_hPrime_ne_zero hKM hne
  have hσsq := sig_sq hk.le s
  have hu' := (mem_hPrimeEigenspace S _ x u).mp hu
  have hv' := (mem_hPrimeEigenspace S _ x v).mp hv
  have hw' := (mem_hPrimeEigenspace S _ x w).mp hw
  have hric := ricciIdentity_φ_contactDist hKM hne hu'.1 hv'.1 hw'.1
  have hR0 := curvatureTensor_hPrime_same_same_opp hKM hne s hu hv
    (φ_mem_hPrimeEigenspace_bool hKM.isAlmostKenmotsu k s hw)
  have hhu : S.hOp x u = (if s then deltaOf k else -deltaOf k) • S.φ x u := by
    rw [← hKM.isAlmostKenmotsu.φ_hPrime, hu'.2, map_smul]
  have hhv : S.hOp x v = (if s then deltaOf k else -deltaOf k) • S.φ x v := by
    rw [← hKM.isAlmostKenmotsu.φ_hPrime, hv'.2, map_smul]
  have hφuw : inner ℝ (S.φ x u) w = 0 := by
    rw [real_inner_comm]
    exact inner_eq_zero_of_mem_hPrimeEigenspace_bool hKM hk s hw
      (φ_mem_hPrimeEigenspace_bool hKM.isAlmostKenmotsu k s hu)
  have hφvw : inner ℝ (S.φ x v) w = 0 := by
    rw [real_inner_comm]
    exact inner_eq_zero_of_mem_hPrimeEigenspace_bool hKM hk s hw
      (φ_mem_hPrimeEigenspace_bool hKM.isAlmostKenmotsu k s hv)
  rw [hR0, zero_sub, hhu, hhv, hu'.2, hv'.2, inner_add_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, hφuw, hφvw] at hric
  simp only [zero_add, mul_zero, zero_smul, sub_zero] at hric
  have hφapp := congrArg (S.φ x) hric
  have hRmem := curvatureTensor_mem_contactDist hKM hu'.1 hv'.1 (w := w)
  rw [map_neg, S.φ_apply_φ, (mem_contactDist S x _).mp hRmem, zero_smul, add_zero, neg_neg]
    at hφapp
  simp only [map_add, map_sub, map_smul, S.φ_apply_φ, hu'.1, hv'.1, zero_smul, add_zero,
    inner_add_left, real_inner_smul_left] at hφapp
  have hc : -((1 + (if s then deltaOf k else -deltaOf k)) *
      (1 + (if s then deltaOf k else -deltaOf k))) =
      k - 2 * (if s then deltaOf k else -deltaOf k) := by
    have hmul : (if s then deltaOf k else -deltaOf k) *
        (if s then deltaOf k else -deltaOf k) = -(k + 1) := by
      rw [← sq, hσsq]
    linarith
  rw [hφapp, ← hc]
  module

/-- **Dileo–Pastore Proposition 4.3 (`[δ]'` curvature formula)**:
for `u, v, w ∈ [δ]'_x`, `R(u, v) w = (k - 2 δ)(⟪v, w⟫ u - ⟪u, w⟫ v)`. -/
theorem curvatureTensor_hPrimePos
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {x : M} {u v w : TangentSpace I x}
    (hu : u ∈ hPrimeEigenspace S (deltaOf k) x)
    (hv : v ∈ hPrimeEigenspace S (deltaOf k) x)
    (hw : w ∈ hPrimeEigenspace S (deltaOf k) x) :
    (leviCivitaConnection I M).curvatureTensor x u v w =
      (k - 2 * deltaOf k) • (inner ℝ v w • u - inner ℝ u w • v) :=
  curvatureTensor_hPrime_same hKM hne true hu hv hw

/-- **Dileo–Pastore Proposition 4.3 (`[-δ]'` curvature formula)**:
for `u, v, w ∈ [-δ]'_x`, `R(u, v) w = (k + 2 δ)(⟪v, w⟫ u - ⟪u, w⟫ v)`. -/
theorem curvatureTensor_hPrimeNeg
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {x : M} {u v w : TangentSpace I x}
    (hu : u ∈ hPrimeEigenspace S (-deltaOf k) x)
    (hv : v ∈ hPrimeEigenspace S (-deltaOf k) x)
    (hw : w ∈ hPrimeEigenspace S (-deltaOf k) x) :
    (leviCivitaConnection I M).curvatureTensor x u v w =
      (k + 2 * deltaOf k) • (inner ℝ v w • u - inner ℝ u w • v) := by
  rw [curvatureTensor_hPrime_same hKM hne false hu hv hw]
  simp only [Bool.false_eq_true, ↓reduceIte, mul_neg, sub_neg_eq_add]

end Section3HorizCurvature

end Papers.arxiv_2005_02322

end
