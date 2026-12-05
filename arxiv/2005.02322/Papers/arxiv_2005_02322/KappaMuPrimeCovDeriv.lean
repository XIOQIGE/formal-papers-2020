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

public import Papers.arxiv_2005_02322.KappaMuPrimeCurvature

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# `(k, μ)'`-Almost Kenmotsu Covariant Derivatives `∇ h'` and `∇ φ` (`arXiv:2005.02322`)

Formalizes Dileo–Pastore's covariant-derivative formulas Proposition 4.1 (`∇ h'`), the Levi-Civita
connection behavior on the `[δ]'` and `[-δ]'` eigenspaces, and `∇ φ` on a `(k, μ)'`-almost
Kenmotsu manifold with `h' ≠ 0`, supporting Section 3 of Dibakar Dey, *"Almost Kenmotsu metric as
Ricci-Yamabe soliton"* (`arXiv:2005.02322`), under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2005.02322».covDerivEndo_hPrime_eq`: Dileo–Pastore Proposition 4.1 (`∇ h'`).
- `Papers.«arxiv-2005.02322».inner_leviCivitaConnection_hPrimePos_hPrimeNeg_eq_zero`,
  `eta_leviCivitaConnection_hPrimePos`, `leviCivitaConnection_hPrimePos_hPrimeNeg_mem` (and `±δ`
  counterparts): connection properties of smooth sections of `[δ]'` and `[-δ]'`.
- `Papers.«arxiv-2005.02322».inner_covDerivEndo_φ_eq_zero_of_mem_contactDist`,
  `inner_covDerivPhi_eq_zero_of_mem_contactDist`, `covDerivEndo_φ_eq`: covariant derivative `∇ φ`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TopologicalSpace VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold TauCeti Topology

noncomputable section

namespace Papers.arxiv_2005_02322

section Section3CovDeriv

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
private theorem covDerivEndo_add_dir
    (T : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (x : M) (u₁ u₂ v : TangentSpace I x) :
    covDerivEndo T x (u₁ + u₂) v = covDerivEndo T x u₁ v + covDerivEndo T x u₂ v := by
  simp only [covDerivEndo_def, map_add, ContinuousLinearMap.toLinearMap_add, LinearMap.add_apply]

omit [T2Space M] in
private theorem covDerivEndo_smul_dir
    (T : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (x : M) (c : ℝ) (u v : TangentSpace I x) :
    covDerivEndo T x (c • u) v = c • covDerivEndo T x u v := by
  simp only [covDerivEndo_def, map_smul, ContinuousLinearMap.toLinearMap_smul, LinearMap.smul_apply]

omit [FiniteDimensional ℝ E] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem eq_eta_smul_ξ_of_contactDist
    (S : AlmostContactMetricStructure I M) {x : M} {v : TangentSpace I x}
    (hv : ∀ w ∈ contactDist S x, inner ℝ v w = 0) :
    v = S.η x v • S.ξ x := by
  let r := v - S.η x v • S.ξ x
  have hrD : r ∈ contactDist S x := by simp [r]
  have hr0 : inner ℝ r r = 0 := by
    simp only [r, inner_sub_left, real_inner_smul_left, S.inner_ξ_left,
      (mem_contactDist S x r).mp hrD, mul_zero, sub_zero]
    exact hv r hrD
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hr0)

private theorem sig_neg (k : ℝ) (s : Bool) :
    -(if s then deltaOf k else -deltaOf k) = if !s then deltaOf k else -deltaOf k := by
  cases s <;> simp

private theorem sig_ne_zero {k : ℝ} (hk : k < -1) (s : Bool) :
    (if s then deltaOf k else -deltaOf k) ≠ 0 := by
  cases s <;> simp [deltaOf_ne_zero hk]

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

private theorem exists_contMDiff_hPrimeBool_eq
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hk : k < -1) (s : Bool)
    {x : M} {v : TangentSpace I x}
    (hv : v ∈ hPrimeEigenspace S (if s then deltaOf k else -deltaOf k) x) :
    ∃ V : Π y : M, TangentSpace I y, CMDiff ∞ (T% V) ∧ V x = v ∧
      ∀ y : M, V y ∈ hPrimeEigenspace S (if s then deltaOf k else -deltaOf k) y := by
  obtain ⟨V₀, hV₀, hV₀x⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  cases s
  · refine ⟨fun y ↦ hPrimeProjNeg S k y (V₀ y), contMDiff_hPrimeProjNeg_apply S k hV₀, ?_,
      fun y ↦ hPrimeProjNeg_mem_hPrimeEigenspace hKM hk y (V₀ y)⟩
    dsimp only; rw [hV₀x]; exact hPrimeProjNeg_eq_self hk hv
  · refine ⟨fun y ↦ hPrimeProjPos S k y (V₀ y), contMDiff_hPrimeProjPos_apply S k hV₀, ?_,
      fun y ↦ hPrimeProjPos_mem_hPrimeEigenspace hKM hk y (V₀ y)⟩
    dsimp only; rw [hV₀x]; exact hPrimeProjPos_eq_self hk hv

private theorem inner_covDerivEndo_eq_zero_of_eigenspaces
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hk : k < -1)
    (T : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) {x : M}
    (hF : ∀ (s₁ s₂ s₃ : Bool) (a b c : TangentSpace I x),
      a ∈ hPrimeEigenspace S (if s₁ then deltaOf k else -deltaOf k) x →
      b ∈ hPrimeEigenspace S (if s₂ then deltaOf k else -deltaOf k) x →
      c ∈ hPrimeEigenspace S (if s₃ then deltaOf k else -deltaOf k) x →
      inner ℝ (covDerivEndo T x a b) c = 0)
    {u v w : TangentSpace I x}
    (hu : u ∈ contactDist S x) (hv : v ∈ contactDist S x) (hw : w ∈ contactDist S x) :
    inner ℝ (covDerivEndo T x u v) w = 0 := by
  have hp := fun z ↦ hPrimeProjPos_mem_hPrimeEigenspace hKM hk x z
  have hn := fun z ↦ hPrimeProjNeg_mem_hPrimeEigenspace hKM hk x z
  have hsplit : ∀ {z : TangentSpace I x}, z ∈ contactDist S x →
      z = hPrimeProjPos S k x z + hPrimeProjNeg S k x z := fun {z} hz ↦ by
    have hdec := eq_smul_ξ_add_hPrimeProjPos_add_hPrimeProjNeg S k x z
    rw [(mem_contactDist S x z).mp hz, zero_smul, zero_add] at hdec
    exact hdec
  rw [hsplit hu, hsplit hv, hsplit hw]
  simp only [covDerivEndo_add_dir, map_add, inner_add_left, inner_add_right]
  rw [hF true true true _ _ _ (hp u) (hp v) (hp w),
    hF true true false _ _ _ (hp u) (hp v) (hn w),
    hF true false true _ _ _ (hp u) (hn v) (hp w),
    hF true false false _ _ _ (hp u) (hn v) (hn w),
    hF false true true _ _ _ (hn u) (hp v) (hp w),
    hF false true false _ _ _ (hn u) (hp v) (hn w),
    hF false false true _ _ _ (hn u) (hn v) (hp w),
    hF false false false _ _ _ (hn u) (hn v) (hn w)]
  ring

/-! ### 1. Dileo–Pastore Proposition 4.1 (`∇ h'`) -/

private theorem covDerivEndo_hPrime_comm_contactDist
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {x : M} {u v : TangentSpace I x} (hu : u ∈ contactDist S x) (hv : v ∈ contactDist S x) :
    covDerivEndo S.hPrime x u v = covDerivEndo S.hPrime x v u := by
  have h1 := almostKenmotsu_prelim_2_7 hKM.isAlmostKenmotsu x u v
  have h2 := hKM.curvatureTensor_ξ_eq x u v
  rw [mu_eq_neg_two_of_hPrime_ne_zero hKM hne, (mem_contactDist S x u).mp hu,
    (mem_contactDist S x v).mp hv] at h2
  rw [(mem_contactDist S x u).mp hu, (mem_contactDist S x v).mp hv] at h1
  simp only [zero_smul, add_zero, smul_zero, sub_self] at h1 h2
  rw [h2, zero_add] at h1
  exact sub_eq_zero.mp h1.symm

private theorem inner_covDerivEndo_hPrime_symm_snd_trd
    {S : AlmostContactMetricStructure I M} (hAK : S.IsAlmostKenmotsu)
    (x : M) (u v w : TangentSpace I x) :
    inner ℝ (covDerivEndo S.hPrime x u v) w =
      inner ℝ (covDerivEndo S.hPrime x u w) v := by
  rw [inner_covDerivEndo_symm (contMDiff_hPrime_sec S) hAK.inner_hPrime_left x u v w,
    real_inner_comm]

private theorem inner_covDerivEndo_φ_sq_contactDist
    (S : AlmostContactMetricStructure I M) {x : M} (u : TangentSpace I x)
    {v w : TangentSpace I x} (hv : v ∈ contactDist S x) (hw : w ∈ contactDist S x) :
    inner ℝ (covDerivEndo (fun y ↦ (S.φ y).comp (S.φ y)) x u v) w = 0 := by
  obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hVd : MDiffAt (T% V) x := hV.contMDiffAt.mdifferentiableAt (by simp)
  have hcomp : ∀ ⦃Y : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% Y) → CMDiff ∞ (T% fun y ↦ ((S.φ y).comp (S.φ y)) (Y y)) :=
    fun _ hY ↦ S.contMDiff_φ_apply (S.contMDiff_φ_apply hY)
  have hfun : (fun y ↦ ((S.φ y).comp (S.φ y)) (V y)) =
      -V + (fun y ↦ S.η y (V y)) • S.ξ := by
    funext y
    simp only [LinearMap.comp_apply, Pi.add_apply, Pi.neg_apply, S.φ_apply_φ]
    change _ = -(V y) + S.η y (V y) • S.ξ y
    abel
  have hηV : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ S.η y (V y)) := S.contMDiff_η_apply hV
  have hVneg : MDiffAt (T% (-V)) x := hV.neg_section.contMDiffAt.mdifferentiableAt (by simp)
  have hηξd : MDiffAt (T% ((fun y ↦ S.η y (V y)) • S.ξ)) x :=
    (hηV.smul_section S.contMDiff_ξ).contMDiffAt.mdifferentiableAt (by simp)
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)
  rw [covDerivEndo_apply hcomp hVd u, hfun,
    hcov.add hVneg hηξd (Set.mem_univ x),
    add_apply, hcov.neg hVd (Set.mem_univ x), neg_apply,
    hcov.leibniz (S.mdifferentiableAt_ξ x) (hηV.contMDiffAt.mdifferentiableAt (by simp))
      (Set.mem_univ x),
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  simp only [LinearMap.comp_apply, S.φ_apply_φ, (mem_contactDist S x (V x)).mp hv, zero_smul,
    zero_add, inner_add_left, inner_neg_left, inner_sub_left, real_inner_smul_left,
    S.inner_ξ_left, (mem_contactDist S x w).mp hw, mul_zero, add_zero, sub_self]

private theorem inner_covDerivEndo_hPrime_sq_contactDist
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {x : M} (u : TangentSpace I x)
    {v w : TangentSpace I x} (hv : v ∈ contactDist S x) (hw : w ∈ contactDist S x) :
    inner ℝ (covDerivEndo S.hPrime x u (S.hPrime x v)) w +
      inner ℝ (covDerivEndo S.hPrime x u v) (S.hPrime x w) = 0 := by
  have heq : (fun y ↦ (S.hPrime y).comp (S.hPrime y)) =
      fun y ↦ (k + 1) • ((S.φ y).comp (S.φ y)) := by
    funext y; ext z; exact hKM.hPrime_sq_eq y z
  have hcomp := covDerivEndo_comp (contMDiff_hPrime_sec S) (contMDiff_hPrime_sec S) x u v
  have hφ2 : ∀ ⦃Y : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% Y) → CMDiff ∞ (T% fun y ↦ ((S.φ y).comp (S.φ y)) (Y y)) :=
    fun _ hY ↦ S.contMDiff_φ_apply (S.contMDiff_φ_apply hY)
  have hsmul : covDerivEndo (fun y ↦ (k + 1) • ((S.φ y).comp (S.φ y))) x u v =
      (k + 1) • covDerivEndo (fun y ↦ (S.φ y).comp (S.φ y)) x u v := by
    obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
    have hVd : MDiffAt (T% V) x := hV.contMDiffAt.mdifferentiableAt (by simp)
    have hT' : ∀ ⦃Y : Π y : M, TangentSpace I y⦄,
        CMDiff ∞ (T% Y) →
          CMDiff ∞ (T% fun y ↦ ((k + 1) • ((S.φ y).comp (S.φ y))) (Y y)) :=
      fun _ hY ↦ (contMDiff_const.smul_section (hφ2 hY)).congr fun z ↦
        congrArg (TotalSpace.mk' E z) rfl
    have hcov := (leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)
    have hfun : (fun y ↦ ((k + 1) • ((S.φ y).comp (S.φ y))) (V y)) =
        (fun _ : M ↦ k + 1) • fun y ↦ ((S.φ y).comp (S.φ y)) (V y) := rfl
    rw [covDerivEndo_apply hT' hVd u, covDerivEndo_apply hφ2 hVd u, hfun,
      hcov.leibniz ((hφ2 hV).contMDiffAt.mdifferentiableAt (by simp))
        mdifferentiableAt_const (Set.mem_univ x),
      mvfderiv_const]
    simp [smul_sub]
  have h0 : inner ℝ (covDerivEndo (fun y ↦ (S.hPrime y).comp (S.hPrime y)) x u v) w = 0 := by
    rw [heq, hsmul, real_inner_smul_left, inner_covDerivEndo_φ_sq_contactDist S u hv hw, mul_zero]
  rw [hcomp, inner_add_left, hKM.isAlmostKenmotsu.inner_hPrime_left] at h0
  exact h0

private theorem inner_covDerivEndo_hPrime_eq_zero_same_eigenspace
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) {δ₀ : ℝ} (hδ₀ : δ₀ ≠ 0)
    {x : M} (u : TangentSpace I x) {v w : TangentSpace I x}
    (hv : v ∈ hPrimeEigenspace S δ₀ x) (hw : w ∈ hPrimeEigenspace S δ₀ x) :
    inner ℝ (covDerivEndo S.hPrime x u v) w = 0 := by
  have hv' := (mem_hPrimeEigenspace S δ₀ x v).mp hv
  have hw' := (mem_hPrimeEigenspace S δ₀ x w).mp hw
  have h0 := inner_covDerivEndo_hPrime_sq_contactDist hKM u hv'.1 hw'.1
  rw [hv'.2, hw'.2, map_smul, real_inner_smul_left, real_inner_smul_right] at h0
  have h2 : (2 * δ₀) * inner ℝ (covDerivEndo S.hPrime x u v) w = 0 := by linarith
  exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero hδ₀)

private theorem inner_covDerivEndo_hPrime_eq_zero_contactDist
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {x : M} {u v w : TangentSpace I x}
    (hu : u ∈ contactDist S x) (hv : v ∈ contactDist S x) (hw : w ∈ contactDist S x) :
    inner ℝ (covDerivEndo S.hPrime x u v) w = 0 := by
  have hk := kappa_lt_neg_one_of_hPrime_ne_zero hKM hne
  refine inner_covDerivEndo_eq_zero_of_eigenspaces hKM hk S.hPrime ?_ hu hv hw
  intro s₁ s₂ s₃ a b c ha hb hc
  have haD : a ∈ contactDist S x := (mem_hPrimeEigenspace S _ x a).mp ha |>.1
  have hbD : b ∈ contactDist S x := (mem_hPrimeEigenspace S _ x b).mp hb |>.1
  have hcD : c ∈ contactDist S x := (mem_hPrimeEigenspace S _ x c).mp hc |>.1
  by_cases h23 : s₂ = s₃
  · subst h23
    exact inner_covDerivEndo_hPrime_eq_zero_same_eigenspace hKM (sig_ne_zero hk s₂) a hb hc
  · by_cases h13 : s₁ = s₃
    · subst h13
      rw [covDerivEndo_hPrime_comm_contactDist hKM hne haD hbD]
      exact inner_covDerivEndo_hPrime_eq_zero_same_eigenspace hKM (sig_ne_zero hk s₁) b ha hc
    · have h12 : s₁ = s₂ := by revert h23 h13; cases s₁ <;> cases s₂ <;> cases s₃ <;> decide
      subst h12
      rw [inner_covDerivEndo_hPrime_symm_snd_trd hKM.isAlmostKenmotsu,
        covDerivEndo_hPrime_comm_contactDist hKM hne haD hcD]
      exact inner_covDerivEndo_hPrime_eq_zero_same_eigenspace hKM (sig_ne_zero hk s₁) c ha hb

private theorem covDerivEndo_hPrime_ξ_right_eq
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (x : M) (u : TangentSpace I x) :
    covDerivEndo S.hPrime x u (S.ξ x) =
      (k + 1) • (u - S.η x u • S.ξ x) - S.hPrime x u := by
  rw [hKM.isAlmostKenmotsu.covDerivEndo_hPrime_ξ_right x u, hKM.hPrime_sq_eq x u,
    S.φ_apply_φ x u]
  module

/-- **Dileo–Pastore Proposition 4.1**: on a `(k, μ)'`-almost Kenmotsu manifold with `h' ≠ 0`,
`(∇_u h') v = (⟪(k + 1) u - h' u, v⟫ - (k + 1) η(u) η(v)) ξ + η(v) ((k + 1)(u - η(u) ξ) - h' u)`
(`main.tex` line 233). -/
theorem covDerivEndo_hPrime_eq
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    (x : M) (u v : TangentSpace I x) :
    covDerivEndo S.hPrime x u v =
      (inner ℝ ((k + 1) • u - S.hPrime x u) v - (k + 1) * S.η x u * S.η x v) • S.ξ x +
        S.η x v • ((k + 1) • (u - S.η x u • S.ξ x) - S.hPrime x u) := by
  have hμ := mu_eq_neg_two_of_hPrime_ne_zero hKM hne
  let u₀ : TangentSpace I x := u - S.η x u • S.ξ x
  let v₀ : TangentSpace I x := v - S.η x v • S.ξ x
  have hu₀ : u₀ ∈ contactDist S x := by simp [u₀]
  have hv₀ : v₀ ∈ contactDist S x := by simp [v₀]
  have hu_dec : u = S.η x u • S.ξ x + u₀ := by simp [u₀]
  have hv_dec : v = S.η x v • S.ξ x + v₀ := by simp [v₀]
  have hξ_left : ∀ w : TangentSpace I x, covDerivEndo S.hPrime x (S.ξ x) w = 0 := fun w ↦ by
    rw [hKM.covDerivEndo_hPrime_ξ x w, hμ]; simp
  have h0_left : covDerivEndo S.hPrime x u₀ v₀ =
      S.η x (covDerivEndo S.hPrime x u₀ v₀) • S.ξ x :=
    eq_eta_smul_ξ_of_contactDist S fun _ hrD ↦
      inner_covDerivEndo_hPrime_eq_zero_contactDist hKM hne hu₀ hv₀ hrD
  have hη0 : S.η x (covDerivEndo S.hPrime x u₀ v₀) =
      inner ℝ ((k + 1) • u - S.hPrime x u) v - (k + 1) * S.η x u * S.η x v := by
    rw [← S.inner_ξ_right, inner_covDerivEndo_symm (contMDiff_hPrime_sec S)
      hKM.isAlmostKenmotsu.inner_hPrime_left, covDerivEndo_hPrime_ξ_right_eq hKM x u₀,
      real_inner_comm]
    simp only [u₀, v₀, map_sub, map_smul, S.hPrime_ξ, smul_zero, sub_zero,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      S.inner_ξ_right, S.inner_ξ_left, S.η_ξ, hKM.isAlmostKenmotsu.η_hPrime]
    ring
  conv_lhs => rw [hu_dec, hv_dec]
  simp only [covDerivEndo_add_dir, covDerivEndo_smul_dir, map_add, map_smul, hξ_left, smul_zero,
    zero_add]
  rw [h0_left, hη0, covDerivEndo_hPrime_ξ_right_eq hKM x u₀, (mem_contactDist S x u₀).mp hu₀,
    zero_smul, sub_zero]
  simp only [u₀, map_sub, map_smul, S.hPrime_ξ, smul_zero, sub_zero]
  abel

/-! ### 2. Levi-Civita Connection on `[δ]', [-δ]'` and `(∇_X φ) Y ⊥ 𝓓` -/

private theorem hPrime_covDeriv_of_mem_eigenspace
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {Y : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y))
    {lam0 lam1 : ℝ} (hYmem : ∀ y : M, Y y ∈ hPrimeEigenspace S lam1 y)
    {x : M} {u : TangentSpace I x} (hu : u ∈ hPrimeEigenspace S lam0 x) :
    lam1 • leviCivitaConnection I M Y x u - S.hPrime x (leviCivitaConnection I M Y x u) =
      ((k + 1 - lam0) * inner ℝ u (Y x)) • S.ξ x := by
  have hYd : MDiffAt (T% Y) x := hY.contMDiffAt.mdifferentiableAt (by simp)
  have hfun : (fun y ↦ S.hPrime y (Y y)) = (fun _ : M ↦ lam1) • Y := by
    funext y; exact ((mem_hPrimeEigenspace S lam1 y (Y y)).mp (hYmem y)).2
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)
  have hcde := covDerivEndo_apply (contMDiff_hPrime_sec S) hYd u
  rw [hfun, hcov.leibniz hYd mdifferentiableAt_const (Set.mem_univ x), mvfderiv_const] at hcde
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, zero_apply, zero_smul,
    add_zero] at hcde
  rw [← hcde, covDerivEndo_hPrime_eq hKM hne x u (Y x)]
  have hu' := (mem_hPrimeEigenspace S lam0 x u).mp hu
  have hYx := (mem_hPrimeEigenspace S lam1 x (Y x)).mp (hYmem x)
  simp only [hu'.1, hYx.1, hu'.2, mul_zero, sub_zero, zero_smul, add_zero,
    ← sub_smul, real_inner_smul_left]

private theorem inner_leviCivitaConnection_eigenspace_opp_eq_zero
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {Y : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) {σ : ℝ} (hσ : σ ≠ 0)
    (hYmem : ∀ y : M, Y y ∈ hPrimeEigenspace S σ y)
    {x : M} {u w : TangentSpace I x}
    (hu : u ∈ hPrimeEigenspace S σ x) (hw : w ∈ hPrimeEigenspace S (-σ) x) :
    inner ℝ (leviCivitaConnection I M Y x u) w = 0 := by
  have heq := hPrime_covDeriv_of_mem_eigenspace hKM hne hY hYmem hu
  have hw' := (mem_hPrimeEigenspace S (-σ) x w).mp hw
  have hi := congrArg (fun v ↦ inner ℝ v w) heq
  rw [inner_sub_left, real_inner_smul_left, hKM.isAlmostKenmotsu.inner_hPrime_left, hw'.2,
    real_inner_smul_right, real_inner_smul_left, S.inner_ξ_left, hw'.1, mul_zero] at hi
  have h2 : (2 * σ) * inner ℝ (leviCivitaConnection I M Y x u) w = 0 := by linarith
  exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero hσ)

private theorem eta_leviCivitaConnection_same_eigenspace
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {Y : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y))
    {σ : ℝ} (hσ : σ ≠ 0) (hσsq : σ ^ 2 = -(k + 1))
    (hYmem : ∀ y : M, Y y ∈ hPrimeEigenspace S σ y)
    {x : M} {u : TangentSpace I x} (hu : u ∈ hPrimeEigenspace S σ x) :
    S.η x (leviCivitaConnection I M Y x u) = -(1 + σ) * inner ℝ u (Y x) := by
  have hi := congrArg (S.η x) (hPrime_covDeriv_of_mem_eigenspace hKM hne hY hYmem hu)
  rw [map_sub, map_smul, hKM.isAlmostKenmotsu.η_hPrime, sub_zero, map_smul, S.η_ξ, smul_eq_mul,
    smul_eq_mul, mul_one] at hi
  have hk_rel : k + 1 - σ = σ * -(1 + σ) := by
    have : -(k + 1) = σ * σ := by rw [← sq, hσsq]
    linarith
  rw [hk_rel, mul_assoc] at hi
  exact mul_left_cancel₀ hσ hi

private theorem leviCivitaConnection_opp_eigenspace_mem
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {Y : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) {σ τ : ℝ} (hτ : τ ≠ 0)
    (hYmem : ∀ y : M, Y y ∈ hPrimeEigenspace S τ y)
    {x : M} {u : TangentSpace I x} (hu : u ∈ hPrimeEigenspace S σ x)
    (horth : inner ℝ u (Y x) = 0) :
    leviCivitaConnection I M Y x u ∈ hPrimeEigenspace S τ x := by
  have heq := hPrime_covDeriv_of_mem_eigenspace hKM hne hY hYmem hu
  rw [horth, mul_zero, zero_smul, sub_eq_zero] at heq
  exact (mem_hPrimeEigenspace_iff_of_ne_zero hKM.isAlmostKenmotsu hτ x _).mpr heq.symm

/-- For a smooth section `Y` of `[δ]'` and `u ∈ [δ]'_x`, `∇_u Y` is orthogonal to `[-δ]'_x`. -/
theorem inner_leviCivitaConnection_hPrimePos_hPrimeNeg_eq_zero
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {Y : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y))
    (hYmem : ∀ y : M, Y y ∈ hPrimeEigenspace S (deltaOf k) y)
    {x : M} {u w : TangentSpace I x}
    (hu : u ∈ hPrimeEigenspace S (deltaOf k) x)
    (hw : w ∈ hPrimeEigenspace S (-deltaOf k) x) :
    inner ℝ (leviCivitaConnection I M Y x u) w = 0 :=
  inner_leviCivitaConnection_eigenspace_opp_eq_zero hKM hne hY
    (deltaOf_ne_zero (kappa_lt_neg_one_of_hPrime_ne_zero hKM hne)) hYmem hu hw

/-- For a smooth section `Y` of `[δ]'` and `u ∈ [δ]'_x`, `η(∇_u Y) = -(1 + δ) ⟪u, Y x⟫`. -/
theorem eta_leviCivitaConnection_hPrimePos
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {Y : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y))
    (hYmem : ∀ y : M, Y y ∈ hPrimeEigenspace S (deltaOf k) y)
    {x : M} {u : TangentSpace I x} (hu : u ∈ hPrimeEigenspace S (deltaOf k) x) :
    S.η x (leviCivitaConnection I M Y x u) = -(1 + deltaOf k) * inner ℝ u (Y x) :=
  have hk := kappa_lt_neg_one_of_hPrime_ne_zero hKM hne
  eta_leviCivitaConnection_same_eigenspace hKM hne hY (deltaOf_ne_zero hk) (deltaOf_sq hk.le)
    hYmem hu

/-- For a smooth section `Y` of `[-δ]'` and `u ∈ [-δ]'_x`, `∇_u Y` is orthogonal to `[δ]'_x`. -/
theorem inner_leviCivitaConnection_hPrimeNeg_hPrimePos_eq_zero
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {Y : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y))
    (hYmem : ∀ y : M, Y y ∈ hPrimeEigenspace S (-deltaOf k) y)
    {x : M} {u w : TangentSpace I x}
    (hu : u ∈ hPrimeEigenspace S (-deltaOf k) x)
    (hw : w ∈ hPrimeEigenspace S (deltaOf k) x) :
    inner ℝ (leviCivitaConnection I M Y x u) w = 0 :=
  inner_leviCivitaConnection_eigenspace_opp_eq_zero hKM hne hY
    (neg_ne_zero.mpr (deltaOf_ne_zero (kappa_lt_neg_one_of_hPrime_ne_zero hKM hne))) hYmem hu
    (by simpa only [neg_neg] using hw)

/-- For a smooth section `Y` of `[-δ]'` and `u ∈ [-δ]'_x`, `η(∇_u Y) = -(1 - δ) ⟪u, Y x⟫`. -/
theorem eta_leviCivitaConnection_hPrimeNeg
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {Y : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y))
    (hYmem : ∀ y : M, Y y ∈ hPrimeEigenspace S (-deltaOf k) y)
    {x : M} {u : TangentSpace I x} (hu : u ∈ hPrimeEigenspace S (-deltaOf k) x) :
    S.η x (leviCivitaConnection I M Y x u) = -(1 - deltaOf k) * inner ℝ u (Y x) := by
  have hk := kappa_lt_neg_one_of_hPrime_ne_zero hKM hne
  simpa only [sub_eq_add_neg] using eta_leviCivitaConnection_same_eigenspace hKM hne hY
    (neg_ne_zero.mpr (deltaOf_ne_zero hk)) (by rw [neg_sq]; exact deltaOf_sq hk.le) hYmem hu

/-- For a smooth section `Y` of `[-δ]'` and `u ∈ [δ]'_x`, `∇_u Y ∈ [-δ]'_x` (so `η(∇_u Y) = 0`). -/
theorem leviCivitaConnection_hPrimePos_hPrimeNeg_mem
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {Y : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y))
    (hYmem : ∀ y : M, Y y ∈ hPrimeEigenspace S (-deltaOf k) y)
    {x : M} {u : TangentSpace I x} (hu : u ∈ hPrimeEigenspace S (deltaOf k) x) :
    leviCivitaConnection I M Y x u ∈ hPrimeEigenspace S (-deltaOf k) x :=
  have hk := kappa_lt_neg_one_of_hPrime_ne_zero hKM hne
  leviCivitaConnection_opp_eigenspace_mem hKM hne hY (neg_ne_zero.mpr (deltaOf_ne_zero hk))
    hYmem hu (inner_eq_zero_of_mem_hPrimeEigenspace_pos_neg hKM hk hu (hYmem x))

/-- For a smooth section `Y` of `[δ]'` and `u ∈ [-δ]'_x`, `∇_u Y ∈ [δ]'_x` (so `η(∇_u Y) = 0`). -/
theorem leviCivitaConnection_hPrimeNeg_hPrimePos_mem
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {Y : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y))
    (hYmem : ∀ y : M, Y y ∈ hPrimeEigenspace S (deltaOf k) y)
    {x : M} {u : TangentSpace I x} (hu : u ∈ hPrimeEigenspace S (-deltaOf k) x) :
    leviCivitaConnection I M Y x u ∈ hPrimeEigenspace S (deltaOf k) x :=
  have hk := kappa_lt_neg_one_of_hPrime_ne_zero hKM hne
  leviCivitaConnection_opp_eigenspace_mem hKM hne hY (deltaOf_ne_zero hk) hYmem hu
    (by rw [real_inner_comm]
        exact inner_eq_zero_of_mem_hPrimeEigenspace_pos_neg hKM hk (hYmem x) hu)

private theorem inner_covDerivEndo_φ_skew
    (S : AlmostContactMetricStructure I M) (x : M) (u v w : TangentSpace I x) :
    inner ℝ (covDerivEndo S.φ x u v) w = -inner ℝ v (covDerivEndo S.φ x u w) := by
  obtain ⟨U, -, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hVd : MDiffAt (T% V) x := hV.contMDiffAt.mdifferentiableAt (by simp)
  have hWd : MDiffAt (T% W) x := hW.contMDiffAt.mdifferentiableAt (by simp)
  rw [covDerivEndo_apply (contMDiff_φ_sec S) hVd, covDerivEndo_apply (contMDiff_φ_sec S) hWd]
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have h1 := hmc.mvfderiv_inner_eq U (S.mdifferentiableAt_φ_apply hV x) hWd
  have h2 := hmc.mvfderiv_inner_eq U hVd (S.mdifferentiableAt_φ_apply hW x)
  have hfun : (fun y ↦ inner ℝ (S.φ y (V y)) (W y)) =
      -(fun y ↦ inner ℝ (V y) (S.φ y (W y))) :=
    funext fun y ↦ S.inner_φ_left y (V y) (W y)
  rw [hfun, mvfderiv_neg, neg_apply, h2] at h1
  dsimp only at h1
  rw [inner_sub_left, inner_sub_right]
  linarith [h1, S.inner_φ_left x (leviCivitaConnection I M V x (U x)) (W x),
    S.inner_φ_left x (V x) (leviCivitaConnection I M W x (U x))]

private theorem inner_covDerivEndo_φ_add_φ_apply_eq_zero_of_mem_contactDist
    (S : AlmostContactMetricStructure I M) {x : M} (u : TangentSpace I x)
    {v w : TangentSpace I x} (hv : v ∈ contactDist S x) (hw : w ∈ contactDist S x) :
    inner ℝ (covDerivEndo S.φ x u (S.φ x v)) w = inner ℝ (covDerivEndo S.φ x u v) (S.φ x w) := by
  have hi := inner_covDerivEndo_φ_sq_contactDist S u hv hw
  rw [covDerivEndo_comp (contMDiff_φ_sec S) (contMDiff_φ_sec S) x u v, inner_add_left,
    S.inner_φ_left] at hi
  linarith

private theorem covDerivEndo_φ_eq_covDerivPhi
    (S : AlmostContactMetricStructure I M) {X Y : Π y : M, TangentSpace I y}
    (hY : CMDiff ∞ (T% Y)) (x : M) :
    covDerivEndo S.φ x (X x) (Y x) = S.covDerivPhi X Y x := by
  rw [covDerivEndo_apply (contMDiff_φ_sec S) (hY.contMDiffAt.mdifferentiableAt (by simp)) (X x),
    S.covDerivPhi_def]

private theorem covDerivEndo_φ_apply_sec
    (S : AlmostContactMetricStructure I M) (x : M) (u : TangentSpace I x)
    {Y : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) :
    covDerivEndo S.φ x u (Y x) =
      leviCivitaConnection I M (fun y ↦ S.φ y (Y y)) x u -
        S.φ x (leviCivitaConnection I M Y x u) :=
  covDerivEndo_apply (contMDiff_φ_sec S) (hY.contMDiffAt.mdifferentiableAt (by simp)) u

private theorem inner_covDerivEndo_φ_same_same_same
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    (s : Bool) {x : M} {u v w : TangentSpace I x}
    (hu : u ∈ hPrimeEigenspace S (if s then deltaOf k else -deltaOf k) x)
    (hv : v ∈ hPrimeEigenspace S (if s then deltaOf k else -deltaOf k) x)
    (hw : w ∈ hPrimeEigenspace S (if s then deltaOf k else -deltaOf k) x) :
    inner ℝ (covDerivEndo S.φ x u v) w = 0 := by
  have hk := kappa_lt_neg_one_of_hPrime_ne_zero hKM hne
  obtain ⟨V, hV, hVx, hVmem⟩ := exists_contMDiff_hPrimeBool_eq hKM hk s hv
  let φV : Π y : M, TangentSpace I y := fun y ↦ S.φ y (V y)
  have hφV : CMDiff ∞ (T% φV) := S.contMDiff_φ_apply hV
  have hφVmem : ∀ y : M, φV y ∈ hPrimeEigenspace S (if !s then deltaOf k else -deltaOf k) y :=
    fun y ↦ φ_mem_hPrimeEigenspace_bool hKM.isAlmostKenmotsu k s (hVmem y)
  have h1 := leviCivitaConnection_opp_eigenspace_mem hKM hne hφV (sig_ne_zero hk (!s)) hφVmem hu
    (inner_eq_zero_of_mem_hPrimeEigenspace_bool hKM hk s hu (hφVmem x))
  have h2 : inner ℝ (S.φ x (leviCivitaConnection I M V x u)) w = 0 := by
    rw [S.inner_φ_left]
    have hφw' : S.φ x w ∈ hPrimeEigenspace S (-(if s then deltaOf k else -deltaOf k)) x := by
      rw [sig_neg]; exact φ_mem_hPrimeEigenspace_bool hKM.isAlmostKenmotsu k s hw
    rw [inner_leviCivitaConnection_eigenspace_opp_eq_zero hKM hne hV (sig_ne_zero hk s) hVmem hu
      hφw', neg_zero]
  rw [← hVx, covDerivEndo_φ_apply_sec S x u hV, inner_sub_left, h2, sub_zero, real_inner_comm]
  exact inner_eq_zero_of_mem_hPrimeEigenspace_bool hKM hk s hw h1

private theorem inner_covDerivEndo_φ_same_opp_opp
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    (s : Bool) {x : M} {u v w : TangentSpace I x}
    (hu : u ∈ hPrimeEigenspace S (if s then deltaOf k else -deltaOf k) x)
    (hv : v ∈ hPrimeEigenspace S (if !s then deltaOf k else -deltaOf k) x)
    (hw : w ∈ hPrimeEigenspace S (if !s then deltaOf k else -deltaOf k) x) :
    inner ℝ (covDerivEndo S.φ x u v) w = 0 := by
  have hk := kappa_lt_neg_one_of_hPrime_ne_zero hKM hne
  obtain ⟨V, hV, hVx, hVmem⟩ := exists_contMDiff_hPrimeBool_eq hKM hk (!s) hv
  let φV : Π y : M, TangentSpace I y := fun y ↦ S.φ y (V y)
  have hφV : CMDiff ∞ (T% φV) := S.contMDiff_φ_apply hV
  have hφVmem : ∀ y : M, φV y ∈ hPrimeEigenspace S (if s then deltaOf k else -deltaOf k) y :=
    fun y ↦ by simpa only [Bool.not_not] using
      φ_mem_hPrimeEigenspace_bool hKM.isAlmostKenmotsu k (!s) (hVmem y)
  have hw' : w ∈ hPrimeEigenspace S (-(if s then deltaOf k else -deltaOf k)) x := by
    rw [sig_neg]; exact hw
  have h1 := inner_leviCivitaConnection_eigenspace_opp_eq_zero hKM hne hφV (sig_ne_zero hk s)
    hφVmem hu hw'
  have h2 : inner ℝ (S.φ x (leviCivitaConnection I M V x u)) w = 0 := by
    rw [S.inner_φ_left]
    have hφw : S.φ x w ∈ hPrimeEigenspace S (if s then deltaOf k else -deltaOf k) x := by
      simpa only [Bool.not_not] using φ_mem_hPrimeEigenspace_bool hKM.isAlmostKenmotsu k (!s) hw
    have hV_mem := leviCivitaConnection_opp_eigenspace_mem hKM hne hV (sig_ne_zero hk (!s)) hVmem
      hu (inner_eq_zero_of_mem_hPrimeEigenspace_bool hKM hk s hu (hVmem x))
    rw [real_inner_comm]
    simpa only [neg_eq_zero] using inner_eq_zero_of_mem_hPrimeEigenspace_bool hKM hk s hφw hV_mem
  rw [← hVx, covDerivEndo_φ_apply_sec S x u hV, inner_sub_left, h1, h2, sub_zero]

private theorem inner_covDerivEndo_φ_same_same_opp
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    (s : Bool) {x : M} {u v w : TangentSpace I x}
    (hu : u ∈ hPrimeEigenspace S (if s then deltaOf k else -deltaOf k) x)
    (hv : v ∈ hPrimeEigenspace S (if s then deltaOf k else -deltaOf k) x)
    (hw : w ∈ hPrimeEigenspace S (if !s then deltaOf k else -deltaOf k) x) :
    inner ℝ (covDerivEndo S.φ x u v) w = 0 := by
  have hk := kappa_lt_neg_one_of_hPrime_ne_zero hKM hne
  have hsym12 : ∀ a b c : TangentSpace I x,
      a ∈ hPrimeEigenspace S (if s then deltaOf k else -deltaOf k) x →
      b ∈ hPrimeEigenspace S (if s then deltaOf k else -deltaOf k) x →
      c ∈ hPrimeEigenspace S (if s then deltaOf k else -deltaOf k) x →
      inner ℝ (covDerivEndo S.φ x a b) (S.φ x c) =
        inner ℝ (covDerivEndo S.φ x b a) (S.φ x c) := by
    intro a b c ha hb hc
    obtain ⟨A, hA, hAx, _⟩ := exists_contMDiff_hPrimeBool_eq hKM hk s ha
    obtain ⟨B, hB, hBx, _⟩ := exists_contMDiff_hPrimeBool_eq hKM hk s hb
    obtain ⟨C, hC, hCx, _⟩ := exists_contMDiff_hPrimeBool_eq hKM hk s hc
    have hφC := φ_mem_hPrimeEigenspace_bool hKM.isAlmostKenmotsu k s hc
    have hdPhi := hKM.isAlmostKenmotsu.extDerivPhi_eq hA hB (S.contMDiff_φ_apply hC) x
    have hηA : S.η x (A x) = 0 := (mem_hPrimeEigenspace S _ x (A x)).mp (hAx ▸ ha) |>.1
    have hηB : S.η x (B x) = 0 := (mem_hPrimeEigenspace S _ x (B x)).mp (hBx ▸ hb) |>.1
    have hηC : S.η x ((S.toAlmostContact x).φ (C x)) = 0 := S.η_φ x (C x)
    rw [S.extDerivPhi_eq_covDerivPhi hA hB (S.contMDiff_φ_apply hC) x,
      AlmostContactMetricStructure.etaWedgePhi_def, hηA, hηB, hηC] at hdPhi
    simp only [zero_mul, add_zero, mul_zero] at hdPhi
    have h3 : inner ℝ (A x) (S.covDerivPhi (fun y ↦ (S.toAlmostContact y).φ (C y)) B x) = 0 := by
      rw [← covDerivEndo_φ_eq_covDerivPhi S hB x, real_inner_comm]
      exact inner_covDerivEndo_φ_same_opp_opp hKM hne (!s)
        (by simpa only [Bool.not_not] using (hCx ▸ hφC))
        (by simpa only [Bool.not_not] using (hBx ▸ hb))
        (by simpa only [Bool.not_not] using (hAx ▸ ha))
    rw [h3, add_zero] at hdPhi
    have hsum : inner ℝ (B x) (S.covDerivPhi A (fun y ↦ (S.toAlmostContact y).φ (C y)) x) +
        inner ℝ ((S.toAlmostContact x).φ (C x)) (S.covDerivPhi B A x) = 0 :=
      mul_left_cancel₀ (by norm_num : (1 / 3 : ℝ) ≠ 0) (by simpa only [mul_zero] using hdPhi)
    rw [← covDerivEndo_φ_eq_covDerivPhi S (S.contMDiff_φ_apply hC) x,
      ← covDerivEndo_φ_eq_covDerivPhi S hA x] at hsum
    change inner ℝ (B x) (covDerivEndo S.φ x (A x) (S.φ x (C x))) +
      inner ℝ (S.φ x (C x)) (covDerivEndo S.φ x (B x) (A x)) = 0 at hsum
    rw [real_inner_comm (covDerivEndo S.φ x (A x) (S.φ x (C x))), inner_covDerivEndo_φ_skew,
      real_inner_comm (covDerivEndo S.φ x (B x) (A x)), hAx, hBx, hCx,
      real_inner_comm (covDerivEndo S.φ x a b) (S.φ x c)] at hsum
    linarith
  have hskew23 : ∀ a b c : TangentSpace I x, b ∈ contactDist S x → c ∈ contactDist S x →
      inner ℝ (covDerivEndo S.φ x a b) (S.φ x c) =
        -inner ℝ (covDerivEndo S.φ x a c) (S.φ x b) := fun a b c hbD hcD ↦ by
    rw [inner_covDerivEndo_φ_skew, real_inner_comm (covDerivEndo S.φ x a (S.φ x c)),
      inner_covDerivEndo_φ_add_φ_apply_eq_zero_of_mem_contactDist S a hcD hbD]
  have hwD : w ∈ contactDist S x := (mem_hPrimeEigenspace S _ x w).mp hw |>.1
  have hφw : S.φ x w ∈ hPrimeEigenspace S (if s then deltaOf k else -deltaOf k) x := by
    simpa only [Bool.not_not] using φ_mem_hPrimeEigenspace_bool hKM.isAlmostKenmotsu k (!s) hw
  have hc := (hPrimeEigenspace S _ x).neg_mem hφw
  have huD : u ∈ contactDist S x := (mem_hPrimeEigenspace S _ x u).mp hu |>.1
  have hvD : v ∈ contactDist S x := (mem_hPrimeEigenspace S _ x v).mp hv |>.1
  have hcD : -S.φ x w ∈ contactDist S x := (mem_hPrimeEigenspace S _ x _).mp hc |>.1
  have h0 : inner ℝ (covDerivEndo S.φ x u v) (S.φ x (-S.φ x w)) = 0 := by
    linarith [hsym12 u v (-S.φ x w) hu hv hc, hskew23 v u (-S.φ x w) huD hcD,
      hsym12 v (-S.φ x w) u hv hc hu, hskew23 (-S.φ x w) v u hvD huD,
      hsym12 (-S.φ x w) u v hc hu hv, hskew23 u v (-S.φ x w) hvD hcD]
  rw [map_neg, S.φ_apply_φ, (mem_contactDist S x w).mp hwD, zero_smul, add_zero, neg_neg] at h0
  exact h0

/-- On a `(k, μ)'`-almost Kenmotsu manifold with `h' ≠ 0`, `⟪(∇_u φ) v, w⟫ = 0` for all
horizontal vectors `u, v, w ∈ contactDist S x`. -/
theorem inner_covDerivEndo_φ_eq_zero_of_mem_contactDist
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {x : M} {u v w : TangentSpace I x}
    (hu : u ∈ contactDist S x) (hv : v ∈ contactDist S x) (hw : w ∈ contactDist S x) :
    inner ℝ (covDerivEndo S.φ x u v) w = 0 := by
  have hk := kappa_lt_neg_one_of_hPrime_ne_zero hKM hne
  refine inner_covDerivEndo_eq_zero_of_eigenspaces hKM hk S.φ ?_ hu hv hw
  intro s₁ s₂ s₃ a b c ha hb hc
  cases s₁ <;> cases s₂ <;> cases s₃
  · exact inner_covDerivEndo_φ_same_same_same hKM hne false ha hb hc
  · exact inner_covDerivEndo_φ_same_same_opp hKM hne false ha hb hc
  · rw [inner_covDerivEndo_φ_skew, real_inner_comm]
    simpa only [neg_eq_zero] using inner_covDerivEndo_φ_same_same_opp hKM hne false ha hc hb
  · exact inner_covDerivEndo_φ_same_opp_opp hKM hne false ha hb hc
  · exact inner_covDerivEndo_φ_same_opp_opp hKM hne true ha hb hc
  · rw [inner_covDerivEndo_φ_skew, real_inner_comm]
    simpa only [neg_eq_zero] using inner_covDerivEndo_φ_same_same_opp hKM hne true ha hc hb
  · exact inner_covDerivEndo_φ_same_same_opp hKM hne true ha hb hc
  · exact inner_covDerivEndo_φ_same_same_same hKM hne true ha hb hc

/-- For smooth horizontal vector fields `X, Y, Z ∈ contactDist S` on a `(k, μ)'`-almost Kenmotsu
manifold with `h' ≠ 0`, `⟪(∇_X φ) Y, Z⟫ = 0`. -/
theorem inner_covDerivPhi_eq_zero_of_mem_contactDist
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    {X Y Z : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y))
    {x : M} (hX : X x ∈ contactDist S x) (hYx : Y x ∈ contactDist S x)
    (hZ : Z x ∈ contactDist S x) :
    inner ℝ (S.covDerivPhi X Y x) (Z x) = 0 := by
  rw [← covDerivEndo_φ_eq_covDerivPhi S hY x]
  exact inner_covDerivEndo_φ_eq_zero_of_mem_contactDist hKM hne hX hYx hZ

/-- Explicit formula for `∇_u φ` on a `(k, μ)'`-almost Kenmotsu manifold with `h' ≠ 0`:
`(∇_u φ) v = ⟪φ u + h u, v⟫ ξ - η(v) (φ u + h u)`. -/
theorem covDerivEndo_φ_eq
    {S : AlmostContactMetricStructure I M} {k μ : ℝ}
    (hKM : S.IsKappaMuPrimeAlmostKenmotsu k μ) (hne : ∃ x₀ : M, S.hPrime x₀ ≠ 0)
    (x : M) (u v : TangentSpace I x) :
    covDerivEndo S.φ x u v =
      inner ℝ (S.φ x u + S.hOp x u) v • S.ξ x - S.η x v • (S.φ x u + S.hOp x u) := by
  let u₀ : TangentSpace I x := u - S.η x u • S.ξ x
  let v₀ : TangentSpace I x := v - S.η x v • S.ξ x
  have hu₀ : u₀ ∈ contactDist S x := by simp [u₀]
  have hv₀ : v₀ ∈ contactDist S x := by simp [v₀]
  have hu_dec : u = S.η x u • S.ξ x + u₀ := by simp [u₀]
  have hv_dec : v = S.η x v • S.ξ x + v₀ := by simp [v₀]
  have hξ_left : ∀ w : TangentSpace I x, covDerivEndo S.φ x (S.ξ x) w = 0 := fun w ↦ by
    rw [hKM.isAlmostKenmotsu.covDerivEndo_φ_ξ x, LinearMap.zero_apply]
  have hξ_right : covDerivEndo S.φ x u₀ (S.ξ x) = -(S.φ x u₀ + S.hOp x u₀) := by
    have h0 := covDerivEndo_of_apply_eq_zero (contMDiff_φ_sec S) S.contMDiff_ξ S.φ_ξ x u₀
    change covDerivEndo S.φ x u₀ (S.ξ x) = -S.φ x (leviCivitaConnection I M S.ξ x u₀) at h0
    rw [h0, hKM.isAlmostKenmotsu.covDeriv_ξ_eq_hPrime, map_add, map_sub, map_smul, S.φ_ξ,
      smul_zero, sub_zero, hKM.isAlmostKenmotsu.φ_hPrime]
  have h0_left : covDerivEndo S.φ x u₀ v₀ = S.η x (covDerivEndo S.φ x u₀ v₀) • S.ξ x :=
    eq_eta_smul_ξ_of_contactDist S fun _ hrD ↦
      inner_covDerivEndo_φ_eq_zero_of_mem_contactDist hKM hne hu₀ hv₀ hrD
  have hη0 : S.η x (covDerivEndo S.φ x u₀ v₀) = inner ℝ (S.φ x u + S.hOp x u) v := by
    rw [← S.inner_ξ_right, inner_covDerivEndo_φ_skew, hξ_right, inner_neg_right,
      real_inner_comm, neg_neg]
    simp only [u₀, v₀, map_sub, map_smul, S.φ_ξ, hKM.isAlmostKenmotsu.hOp_ξ, smul_zero, sub_zero,
      inner_sub_right, real_inner_smul_right, inner_add_left, S.inner_ξ_right, S.η_φ,
      hKM.isAlmostKenmotsu.η_hOp, add_zero, mul_zero, sub_zero]
  conv_lhs => rw [hu_dec, hv_dec]
  simp only [covDerivEndo_add_dir, covDerivEndo_smul_dir, map_add, map_smul, hξ_left, smul_zero,
    zero_add]
  rw [h0_left, hη0, hξ_right]
  simp only [u₀, map_sub, map_smul, S.φ_ξ, hKM.isAlmostKenmotsu.hOp_ξ, smul_zero, sub_zero]
  module

end Section3CovDeriv

end Papers.arxiv_2005_02322

end
