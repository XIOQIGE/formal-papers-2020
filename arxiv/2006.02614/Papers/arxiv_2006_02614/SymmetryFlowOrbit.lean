module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achilles D. Speliotopoulos, "Constrained
   Dynamics: Generalized Lie Symmetries, Singular Lagrangians, and the Passage to Hamiltonian
   Mechanics", arXiv:2006.02614 (v1), https://arxiv.org/abs/2006.02614, DOI:
   https://doi.org/10.1088/2399-6528/ab923c. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2006_02614.EulerLagrangeSymmetry
public import Papers.arxiv_2006_02614.LegendreProjectability

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.Normed.Module.FiniteDimension

/-!
# Symmetry Group Flow Invariance on `O_{EL}(u₀)` and Local SOLVF-to-SOELVF Lift

Formalization of Section III.F of `arXiv:2006.02614v1`: variational and ODE flow invariance of
`lagrangianOmega L`, `vertNullSubspace L`, `constraintOneForm L`, `ker̄ Ω_L`, `T̄P_L`, and
`eulerLagrangeFlowOrbit` under smooth 1-parameter symmetry flows (reconciling Theorem 7,
unlabelled `Gr_Sym` on `O_{EL}`), together with local existence of a SOLVF-to-SOELVF lift
`X̄_L ∈ Sol̄` solving the repaired Cauchy system Eq. (65), under standard Lean axioms.

## Main declarations

- **Symmetry group flow invariance (reconciled Theorem 7)**: `pullback_lagrangianOmega_flow`,
  `pushforward_vertNullSubspace_flow`, `isOmegaLBarKerSectionOn_pushforward_flow`,
  `isVertNullNormalizerOn_pushforward_flow`, `constraintOneForm_pushforward_flow`,
  `flow_maps_eulerLagrangeFlowOrbit`, `flow_preserves_eulerLagrangeFlowOrbit_of_eq_zero`.
- **Local SOLVF-to-SOELVF lift existence**: `exists_local_solvf_lift`.

## Source correspondence

Corresponds to `arXiv:2006.02614v1`
(`CombConDyn_JOPC_PublishedVersion_20200519.tex`):
- Group action of `Gr_Sym` on `O_{EL}(u₀)` (Theorem 7, lines 1510–1562):
  `pullback_lagrangianOmega_flow`, `pushforward_vertNullSubspace_flow`,
  `constraintOneForm_pushforward_flow`, `flow_maps_eulerLagrangeFlowOrbit`,
  `flow_preserves_eulerLagrangeFlowOrbit_of_eq_zero`.
- Existence of local SOLVF lift `X̄_L` (`\label{f}`, lines 1564–1588): `exists_local_solvf_lift`.

## Formalization notes

- For `O_{EL}(u₀)` (lines 1500–1562), `flow_maps_eulerLagrangeFlowOrbit` records the exact shift
  of initial condition `u₀ ↦ Φ s u₀`, and `flow_preserves_eulerLagrangeFlowOrbit_of_eq_zero` proves
  orbit invariance when `P u₀ = 0` (complementing `flow_shifts_initial_point_singularBenchmark`).
- For Eq. (65) (line 1581), `exists_local_solvf_lift` establishes existence of smooth
  multipliers solving the sharp `+` equation `fderiv ℝ (f m) u (G n u) = Θ m u ([X_L, G n] u).1`.
-/

public section

namespace Papers.arxiv_2006_02614

open Filter Set TauCeti ContinuousLinearMap
open scoped Topology ContDiff

/-! ### 1. Symmetry flow invariance of `Ω_L`, `G`, `β`, and `O_{EL}(u₀)` -/

section SymmetryFlowInvariance
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem contDiffAt_flow_slice {n : ℕ∞ω} {I_s : Set ℝ} (hI_open : IsOpen I_s)
    {U : Set (E × E)} (hU : IsOpen U) {Φ : ℝ → E × E → E × E}
    (hΦ_smooth : ContDiffOn ℝ n (Function.uncurry Φ) (I_s ×ˢ U))
    {s : ℝ} (hs : s ∈ I_s) {y : E × E} (hy : y ∈ U) :
    ContDiffAt ℝ n (Φ s) y :=
  (hΦ_smooth.contDiffAt ((hI_open.prod hU).mem_nhds ⟨hs, hy⟩)).comp y
    (contDiffAt_const.prodMk contDiffAt_id)

private theorem fderiv_flow_eq_uncurry {I_s : Set ℝ} (hI_open : IsOpen I_s)
    {U : Set (E × E)} (hU : IsOpen U) {Φ : ℝ → E × E → E × E}
    (hΦ_smooth : ContDiffOn ℝ 2 (Function.uncurry Φ) (I_s ×ˢ U))
    {s : ℝ} (hs : s ∈ I_s) {y : E × E} (hy : y ∈ U) :
    fderiv ℝ (Φ s) y =
      (fderiv ℝ (Function.uncurry Φ) (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ (E × E)) := by
  have hFd : DifferentiableAt ℝ (Function.uncurry Φ) (s, y) :=
    (hΦ_smooth.contDiffAt ((hI_open.prod hU).mem_nhds ⟨hs, hy⟩)).differentiableAt two_ne_zero
  exact (hFd.hasFDerivAt.comp y ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y))).fderiv

private theorem fderiv_uncurry_flow_fst {I_s : Set ℝ} (hI_open : IsOpen I_s)
    {U : Set (E × E)} (hU : IsOpen U) {Φ : ℝ → E × E → E × E} {P : E × E → E × E}
    (hΦ_smooth : ContDiffOn ℝ 2 (Function.uncurry Φ) (I_s ×ˢ U))
    (hΦ_ode : ∀ s ∈ I_s, ∀ y ∈ U, HasDerivAt (fun τ ↦ Φ τ y) (P (Φ s y)) s)
    {s : ℝ} (hs : s ∈ I_s) {y : E × E} (hy : y ∈ U) :
    fderiv ℝ (Function.uncurry Φ) (s, y) (1, 0) = P (Φ s y) := by
  have hFd : DifferentiableAt ℝ (Function.uncurry Φ) (s, y) :=
    (hΦ_smooth.contDiffAt ((hI_open.prod hU).mem_nhds ⟨hs, hy⟩)).differentiableAt two_ne_zero
  have hd := (hFd.hasFDerivAt.comp s ((hasFDerivAt_id s).prodMk (hasFDerivAt_const y s))).hasDerivAt
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply] using hd.unique (hΦ_ode s hs y hy)

private theorem fderiv_flow_zero_eq_id {U : Set (E × E)} (hU : IsOpen U)
    {Φ : ℝ → E × E → E × E} (hΦ_zero : ∀ y ∈ U, Φ 0 y = y) {x : E × E} (hx : x ∈ U) :
    fderiv ℝ (Φ 0) x = ContinuousLinearMap.id ℝ (E × E) := by
  have hev : Φ 0 =ᶠ[𝓝 x] id := by
    filter_upwards [hU.mem_nhds hx] with y hy using hΦ_zero y hy
  rw [hev.fderiv_eq]
  exact (hasFDerivAt_id x).fderiv

private theorem hasDerivAt_fderiv_flow {I_s : Set ℝ} (hI_open : IsOpen I_s)
    {U : Set (E × E)} (hU : IsOpen U) {Φ : ℝ → E × E → E × E} {P : E × E → E × E}
    (hΦ_maps : ∀ s ∈ I_s, MapsTo (Φ s) U U)
    (hΦ_smooth : ContDiffOn ℝ 2 (Function.uncurry Φ) (I_s ×ˢ U))
    (hΦ_ode : ∀ s ∈ I_s, ∀ y ∈ U, HasDerivAt (fun τ ↦ Φ τ y) (P (Φ s y)) s)
    (hP_diff : DifferentiableOn ℝ P U) {s : ℝ} (hs : s ∈ I_s) {x : E × E} (hx : x ∈ U)
    (A : E × E) :
    HasDerivAt (fun τ ↦ fderiv ℝ (Φ τ) x A)
      (fderiv ℝ P (Φ s x) (fderiv ℝ (Φ s) x A)) s := by
  let F : ℝ × (E × E) → E × E := Function.uncurry Φ
  have hF2 : ContDiffAt ℝ 2 F (s, x) :=
    hΦ_smooth.contDiffAt ((hI_open.prod hU).mem_nhds ⟨hs, hx⟩)
  have hd_F_in : DifferentiableAt ℝ (fderiv ℝ F) (s, x) :=
    (hF2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h_tau : HasDerivAt (fun τ ↦ fderiv ℝ F (τ, x) (0, A))
      (fderiv ℝ (fderiv ℝ F) (s, x) (1, 0) (0, A)) s := by
    have hcomp := (((ContinuousLinearMap.apply ℝ (E × E) (0, A)).hasFDerivAt.comp (s, x)
      hd_F_in.hasFDerivAt).comp s ((hasFDerivAt_id s).prodMk (hasFDerivAt_const x s))).hasDerivAt
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      zero_apply] using hcomp
  have hev_tau : (fun τ ↦ fderiv ℝ (Φ τ) x A) =ᶠ[𝓝 s]
      fun τ ↦ fderiv ℝ F (τ, x) (0, A) := by
    filter_upwards [hI_open.mem_nhds hs] with τ hτ
    rw [fderiv_flow_eq_uncurry hI_open hU hΦ_smooth hτ hx]; rfl
  have hsymm : fderiv ℝ (fderiv ℝ F) (s, x) (1, 0) (0, A) =
      fderiv ℝ (fderiv ℝ F) (s, x) (0, A) (1, 0) :=
    (hF2.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, A)
  have hev_y : (fun y ↦ fderiv ℝ F (s, y) (1, 0)) =ᶠ[𝓝 x] fun y ↦ P (Φ s y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact fderiv_uncurry_flow_fst hI_open hU hΦ_smooth hΦ_ode hs hy
  have hy_lhs := ((ContinuousLinearMap.apply ℝ (E × E) (1, 0)).hasFDerivAt.comp (s, x)
    hd_F_in.hasFDerivAt).comp x (hasFDerivAt_prodMk_right s x)
  have hΦs_diff : DifferentiableAt ℝ (Φ s) x :=
    (contDiffAt_flow_slice hI_open hU hΦ_smooth hs hx).differentiableAt two_ne_zero
  have hy_rhs : HasFDerivAt (fun y ↦ P (Φ s y))
      ((fderiv ℝ P (Φ s x)).comp (fderiv ℝ (Φ s) x)) x :=
    (hP_diff.differentiableAt (hU.mem_nhds (hΦ_maps s hs hx))).hasFDerivAt.comp x
      hΦs_diff.hasFDerivAt
  have heq_fd : fderiv ℝ (fderiv ℝ F) (s, x) (0, A) (1, 0) =
      fderiv ℝ P (Φ s x) (fderiv ℝ (Φ s) x A) := by
    have h1 := congr_arg (fun T : (E × E) →L[ℝ] (E × E) ↦ T A)
      (hy_lhs.fderiv.symm.trans (hev_y.fderiv_eq.trans hy_rhs.fderiv))
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      show ContinuousLinearMap.inr ℝ ℝ (E × E) A = (0, A) from rfl] using h1
  rw [hsymm, heq_fd] at h_tau
  exact h_tau.congr_of_eventuallyEq hev_tau

private theorem isInvertible_fderiv_flow_of_inv {I_s : Set ℝ} (hI_open : IsOpen I_s)
    (hI_symm : ∀ s ∈ I_s, -s ∈ I_s) {U : Set (E × E)} (hU : IsOpen U)
    {Φ : ℝ → E × E → E × E} (hΦ_maps : ∀ s ∈ I_s, MapsTo (Φ s) U U)
    (hΦ_inv : ∀ s ∈ I_s, ∀ y ∈ U, Φ (-s) (Φ s y) = y)
    (hΦ_smooth : ContDiffOn ℝ 2 (Function.uncurry Φ) (I_s ×ˢ U))
    {s : ℝ} (hs : s ∈ I_s) {x : E × E} (hx : x ∈ U) :
    (fderiv ℝ (Φ s) x).IsInvertible ∧
      (fderiv ℝ (Φ s) x).inverse = fderiv ℝ (Φ (-s)) (Φ s x) := by
  have hs' : -s ∈ I_s := hI_symm s hs
  have hx' : Φ s x ∈ U := hΦ_maps s hs hx
  have hΦs_d : DifferentiableAt ℝ (Φ s) x :=
    (contDiffAt_flow_slice hI_open hU hΦ_smooth hs hx).differentiableAt two_ne_zero
  have hΦneg_d : DifferentiableAt ℝ (Φ (-s)) (Φ s x) :=
    (contDiffAt_flow_slice hI_open hU hΦ_smooth hs' hx').differentiableAt two_ne_zero
  have hev1 : Φ (-s) ∘ Φ s =ᶠ[𝓝 x] id := by
    filter_upwards [hU.mem_nhds hx] with y hy using hΦ_inv s hs y hy
  have hev2 : Φ s ∘ Φ (-s) =ᶠ[𝓝 (Φ s x)] id := by
    filter_upwards [hU.mem_nhds hx'] with y hy
    simpa only [Function.comp_apply, neg_neg, id_eq] using hΦ_inv (-s) hs' y hy
  have hc1 : (fderiv ℝ (Φ (-s)) (Φ s x)).comp (fderiv ℝ (Φ s) x) =
      ContinuousLinearMap.id ℝ (E × E) := by
    rw [← (hΦneg_d.hasFDerivAt.comp x hΦs_d.hasFDerivAt).fderiv, hev1.fderiv_eq,
      (hasFDerivAt_id x).fderiv]
  have hΦs_inv_d : HasFDerivAt (Φ s) (fderiv ℝ (Φ s) x) (Φ (-s) (Φ s x)) := by
    rw [hΦ_inv s hs x hx]; exact hΦs_d.hasFDerivAt
  have hc2 : (fderiv ℝ (Φ s) x).comp (fderiv ℝ (Φ (-s)) (Φ s x)) =
      ContinuousLinearMap.id ℝ (E × E) := by
    rw [← (hΦs_inv_d.comp (Φ s x) hΦneg_d.hasFDerivAt).fderiv, hev2.fderiv_eq,
      (hasFDerivAt_id (Φ s x)).fderiv]
  let e : (E × E) ≃L[ℝ] (E × E) :=
    { toLinearEquiv := LinearEquiv.ofLinearMap (fderiv ℝ (Φ s) x).toLinearMap
        (fderiv ℝ (Φ (-s)) (Φ s x)).toLinearMap
        (LinearMap.ext fun z ↦ congr_arg (· z) hc2)
        (LinearMap.ext fun z ↦ congr_arg (· z) hc1)
      continuous_toFun := (fderiv ℝ (Φ s) x).continuous
      continuous_invFun := (fderiv ℝ (Φ (-s)) (Φ s x)).continuous }
  have he : (e : (E × E) →L[ℝ] (E × E)) = fderiv ℝ (Φ s) x :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  have he_symm : (e.symm : (E × E) →L[ℝ] (E × E)) = fderiv ℝ (Φ (-s)) (Φ s x) :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  refine ⟨⟨e, he⟩, ?_⟩
  rw [← he, ContinuousLinearMap.inverse_equiv, he_symm]

private theorem omegaLFlat_closed_deriv_eq_zero {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U)
    (hL : ContDiffOn ℝ 3 L U) {P : E × E → E × E} (hP_diff : DifferentiableOn ℝ P U)
    (hP_ker : ∀ z ∈ U, P z ∈ omegaLKer L z) {y : E × E} (hy : y ∈ U) (A B : E × E) :
    fderiv ℝ (omegaLFlat L) y (P y) A B + omegaLFlat L y (fderiv ℝ P y A) B +
      omegaLFlat L y A (fderiv ℝ P y B) = 0 := by
  have hnhds : U ∈ 𝓝 y := hU.mem_nhds hy
  have hL3 : ContDiffAt ℝ 3 L y := hL.contDiffAt hnhds
  have hdΩ : DifferentiableAt ℝ (lagrangianOmega L) y :=
    (contDiffAt_lagrangianOmega_of_three hL3).differentiableAt one_ne_zero
  have hdB : DifferentiableAt ℝ (omegaLFlat L) y :=
    (contDiffAt_omegaLFlat_of_three hL3).differentiableAt one_ne_zero
  have hdP : DifferentiableAt ℝ P y := hP_diff.differentiableAt hnhds
  have hfB {C D : E × E → E × E} (hdC : DifferentiableAt ℝ C y) (hdD : DifferentiableAt ℝ D y)
      (d : E × E) : fderiv ℝ (fun z ↦ omegaLFlat L z (C z) (D z)) y d =
        omegaLFlat L y (C y) (fderiv ℝ D y d) + omegaLFlat L y (fderiv ℝ C y d) (D y) +
          fderiv ℝ (omegaLFlat L) y d (C y) (D y) := by
    rw [((hdB.hasFDerivAt.clm_apply hdC.hasFDerivAt).clm_apply hdD.hasFDerivAt).fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    ring
  have hclosed : extDeriv (lagrangianOmega L) y ![P y, A, B] = 0 := by
    rw [extDeriv_lagrangianOmega_eq_zero hL3]; rfl
  rw [extDeriv_apply hdΩ, Fin.sum_univ_three] at hclosed
  have hrem0 : Fin.removeNth (0 : Fin 3) ![P y, A, B] = ![A, B] :=
    funext fun i ↦ by fin_cases i <;> rfl
  have hrem1 : Fin.removeNth (1 : Fin 3) ![P y, A, B] = ![P y, B] :=
    funext fun i ↦ by fin_cases i <;> rfl
  have hrem2 : Fin.removeNth (2 : Fin 3) ![P y, A, B] = ![P y, A] :=
    funext fun i ↦ by fin_cases i <;> rfl
  have hconst (a b d : E × E) :
      fderiv ℝ (fun z ↦ lagrangianOmega L z ![a, b]) y d = fderiv ℝ (omegaLFlat L) y d a b := by
    rw [show (fun z ↦ lagrangianOmega L z ![a, b]) = fun z ↦ omegaLFlat L z a b from
      funext fun z ↦ (omegaLFlat_apply L z a b).symm,
      hfB (differentiableAt_const a) (differentiableAt_const b) d,
      (hasFDerivAt_const (𝕜 := ℝ) a y).fderiv, (hasFDerivAt_const (𝕜 := ℝ) b y).fderiv,
      zero_apply, (omegaLFlat L y a).map_zero, (omegaLFlat L y).map_zero,
      zero_apply, zero_add, zero_add]
  have hvar (Z d : E × E) :
      fderiv ℝ (omegaLFlat L) y d (P y) Z + omegaLFlat L y (fderiv ℝ P y d) Z = 0 := by
    have hev0 : (fun z ↦ omegaLFlat L z (P z) Z) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hnhds] with z hz
      rw [mem_omegaLKer_iff_flat.mp (hP_ker z hz), zero_apply]
    have h0 : fderiv ℝ (fun z ↦ omegaLFlat L z (P z) Z) y d = 0 := by
      rw [hev0.fderiv_eq, (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).fderiv]; rfl
    rw [hfB hdP (differentiableAt_const Z) d, (hasFDerivAt_const (𝕜 := ℝ) Z y).fderiv,
      zero_apply, map_zero, zero_add] at h0
    linarith only [h0]
  have hskew (a b : E × E) : omegaLFlat L y a b = -omegaLFlat L y b a := by
    have hsw : (![b, a] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![a, b] :=
      funext fun i ↦ by fin_cases i <;> rfl
    rw [omegaLFlat_apply, omegaLFlat_apply, ← hsw]
    exact (lagrangianOmega L y).toAlternatingMap.map_swap ![b, a] (by decide)
  have hc0 : (![P y, A, B] : Fin 3 → E × E) 0 = P y := rfl
  have hc1 : (![P y, A, B] : Fin 3 → E × E) 1 = A := rfl
  have hc2 : (![P y, A, B] : Fin 3 → E × E) 2 = B := rfl
  rw [hrem0, hrem1, hrem2, hc0, hc1, hc2, hconst A B (P y), hconst (P y) B A,
    hconst (P y) A B] at hclosed
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
    even_two, Even.neg_pow, one_pow] at hclosed
  have h1 := hvar B A
  have h2 := hvar A B
  have hsk := hskew A (fderiv ℝ P y B)
  linarith only [hclosed, h1, h2, hsk]

/-- Pullback invariance of `lagrangianOmega L` along a 1-parameter flow `Φ` generated by a
section `P` of `omegaLKer L`: `Φ_s^* Ω_L = Ω_L`, and `dΦ_s` maps `omegaLKer L x` into
`omegaLKer L (Φ s x)` whenever `fderiv ℝ (Φ s) x` is surjective. -/
theorem pullback_lagrangianOmega_flow {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U)
    (hL : ContDiffOn ℝ 3 L U) {I_s : Set ℝ} (hI_open : IsOpen I_s) (hI_conv : Convex ℝ I_s)
    (hI_zero : (0 : ℝ) ∈ I_s) {Φ : ℝ → E × E → E × E} {P : E × E → E × E}
    (hΦ_zero : ∀ y ∈ U, Φ 0 y = y) (hΦ_maps : ∀ s ∈ I_s, MapsTo (Φ s) U U)
    (hΦ_smooth : ContDiffOn ℝ 2 (Function.uncurry Φ) (I_s ×ˢ U))
    (hΦ_ode : ∀ s ∈ I_s, ∀ y ∈ U, HasDerivAt (fun τ ↦ Φ τ y) (P (Φ s y)) s)
    (hP_diff : DifferentiableOn ℝ P U) (hP_ker : ∀ y ∈ U, P y ∈ omegaLKer L y)
    {s : ℝ} (hs : s ∈ I_s) {x : E × E} (hx : x ∈ U) :
    (∀ A B : E × E,
      lagrangianOmega L (Φ s x) ![fderiv ℝ (Φ s) x A, fderiv ℝ (Φ s) x B] =
        lagrangianOmega L x ![A, B]) ∧
      (Function.Surjective (fderiv ℝ (Φ s) x) →
        ∀ K ∈ omegaLKer L x, fderiv ℝ (Φ s) x K ∈ omegaLKer L (Φ s x)) := by
  have hpull (A B : E × E) :
      lagrangianOmega L (Φ s x) ![fderiv ℝ (Φ s) x A, fderiv ℝ (Φ s) x B] =
        lagrangianOmega L x ![A, B] := by
    let g : ℝ → ℝ := fun τ ↦
      omegaLFlat L (Φ τ x) (fderiv ℝ (Φ τ) x A) (fderiv ℝ (Φ τ) x B)
    have hg_deriv : ∀ τ ∈ I_s, HasDerivAt g 0 τ := fun τ hτ ↦ by
      have hy : Φ τ x ∈ U := hΦ_maps τ hτ hx
      have hL3 : ContDiffAt ℝ 3 L (Φ τ x) := hL.contDiffAt (hU.mem_nhds hy)
      have hdB : DifferentiableAt ℝ (omegaLFlat L) (Φ τ x) :=
        (contDiffAt_omegaLFlat_of_three hL3).differentiableAt one_ne_zero
      have hφ : HasDerivAt (fun σ ↦ Φ σ x) (P (Φ τ x)) τ := hΦ_ode τ hτ x hx
      have hA : HasDerivAt (fun σ ↦ fderiv ℝ (Φ σ) x A)
          (fderiv ℝ P (Φ τ x) (fderiv ℝ (Φ τ) x A)) τ :=
        hasDerivAt_fderiv_flow hI_open hU hΦ_maps hΦ_smooth hΦ_ode hP_diff hτ hx A
      have hB : HasDerivAt (fun σ ↦ fderiv ℝ (Φ σ) x B)
          (fderiv ℝ P (Φ τ x) (fderiv ℝ (Φ τ) x B)) τ :=
        hasDerivAt_fderiv_flow hI_open hU hΦ_maps hΦ_smooth hΦ_ode hP_diff hτ hx B
      have hf_deriv : HasDerivAt (fun σ ↦ omegaLFlat L (Φ σ x))
          (fderiv ℝ (omegaLFlat L) (Φ τ x) (P (Φ τ x))) τ :=
        hdB.hasFDerivAt.comp_hasDerivAt τ hφ
      have hAB_deriv : HasDerivAt g
          (((fderiv ℝ (omegaLFlat L) (Φ τ x) (P (Φ τ x)) (fderiv ℝ (Φ τ) x A) +
            omegaLFlat L (Φ τ x) (fderiv ℝ P (Φ τ x) (fderiv ℝ (Φ τ) x A)))
            (fderiv ℝ (Φ τ) x B)) +
            omegaLFlat L (Φ τ x) (fderiv ℝ (Φ τ) x A)
              (fderiv ℝ P (Φ τ x) (fderiv ℝ (Φ τ) x B))) τ :=
        (hf_deriv.clm_apply hA).clm_apply hB
      have h0 :
          ((fderiv ℝ (omegaLFlat L) (Φ τ x) (P (Φ τ x)) (fderiv ℝ (Φ τ) x A) +
            omegaLFlat L (Φ τ x) (fderiv ℝ P (Φ τ x) (fderiv ℝ (Φ τ) x A)))
            (fderiv ℝ (Φ τ) x B)) +
            omegaLFlat L (Φ τ x) (fderiv ℝ (Φ τ) x A)
              (fderiv ℝ P (Φ τ x) (fderiv ℝ (Φ τ) x B)) = 0 := by
        rw [add_apply]
        exact omegaLFlat_closed_deriv_eq_zero hU hL hP_diff hP_ker hy
          (fderiv ℝ (Φ τ) x A) (fderiv ℝ (Φ τ) x B)
      exact hAB_deriv.congr_deriv h0
    have hconst_g : g s = g 0 :=
      hI_open.is_const_of_deriv_eq_zero hI_conv.isPreconnected
        (fun τ hτ ↦ (hg_deriv τ hτ).differentiableAt.differentiableWithinAt)
        (fun τ hτ ↦ (hg_deriv τ hτ).deriv) hs hI_zero
    have h0_eq : g 0 = lagrangianOmega L x ![A, B] := by
      dsimp only [g]
      rw [hΦ_zero x hx, fderiv_flow_zero_eq_id hU hΦ_zero hx, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.id_apply, omegaLFlat_apply]
    rw [← omegaLFlat_apply]
    exact hconst_g.trans h0_eq
  refine ⟨hpull, fun hsurj K hK ↦ mem_omegaLKer_iff_flat.mpr (ContinuousLinearMap.ext fun Y ↦ ?_)⟩
  rcases hsurj Y with ⟨Z, rfl⟩
  rw [omegaLFlat_apply, hpull K Z, ← omegaLFlat_apply, mem_omegaLKer_iff_flat.mp hK, zero_apply,
    zero_apply]

private theorem eq_zero_of_norm_deriv_le_mul_norm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f f' : ℝ → F} {C t₀ t₁ : ℝ}
    (hf_deriv : ∀ τ ∈ Set.uIcc t₀ t₁, HasDerivAt f (f' τ) τ) (hf₀ : f t₀ = 0)
    (hbound : ∀ τ ∈ Set.uIcc t₀ t₁, ‖f' τ‖ ≤ C * ‖f τ‖) : f t₁ = 0 := by
  rcases le_total t₀ t₁ with h | h
  · rw [Set.uIcc_of_le h] at hf_deriv hbound
    exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (fun τ hτ ↦ (hf_deriv τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hf_deriv τ ⟨hτ.1, hτ.2.le⟩).hasDerivWithinAt)
      hf₀ (fun τ hτ ↦ hbound τ ⟨hτ.1, hτ.2.le⟩) t₁ ⟨h, le_rfl⟩
  · rw [Set.uIcc_of_ge h] at hf_deriv hbound
    let g : ℝ → F := fun τ ↦ f (-τ)
    let g' : ℝ → F := fun τ ↦ -f' (-τ)
    have hg_deriv : ∀ τ ∈ Icc (-t₀) (-t₁), HasDerivAt g (g' τ) τ := fun τ hτ ↦ by
      have hneg : -τ ∈ Icc t₁ t₀ := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      simpa [g, g', Function.comp_def] using (hf_deriv (-τ) hneg).scomp τ (hasDerivAt_neg τ)
    have hg₀ : g (-t₀) = 0 := by simp [g, hf₀]
    have hg_bound : ∀ τ ∈ Icc (-t₀) (-t₁), ‖g' τ‖ ≤ C * ‖g τ‖ := fun τ hτ ↦ by
      have hneg : -τ ∈ Icc t₁ t₀ := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      simpa [g, g', norm_neg] using hbound (-τ) hneg
    have h0 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (fun τ hτ ↦ (hg_deriv τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hg_deriv τ ⟨hτ.1, hτ.2.le⟩).hasDerivWithinAt)
      hg₀ (fun τ hτ ↦ hg_bound τ ⟨hτ.1, hτ.2.le⟩) (-t₁) ⟨by linarith, le_rfl⟩
    simpa [g] using h0

private theorem exists_local_omegaLKer_horiz_bound [FiniteDimensional ℝ E]
    {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U)
    (hrank : ∀ u ∈ U, ∀ᶠ x in 𝓝 u, Module.finrank ℝ (hessianKer L x) =
      Module.finrank ℝ (hessianKer L u))
    {P : E × E → E × E} (hP_smooth : ContDiffOn ℝ 1 P U)
    (hP_bar : IsOmegaLBarKerSectionOn L U P) {u₀ : E × E} (hu₀ : u₀ ∈ U) :
    ∃ V : Set (E × E), IsOpen V ∧ u₀ ∈ V ∧ V ⊆ U ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ V, ∀ K ∈ omegaLKer L y, ‖(fderiv ℝ P y K).1‖ ≤ C * ‖K.1‖ := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (hessianKer L u₀)
  let A : E × E → W →L[ℝ] StrongDual ℝ W := fun y ↦
    ((ContinuousLinearMap.compL ℝ W E ℝ).flip W.subtypeL).comp
      ((lagrangianHessian L y).comp W.subtypeL)
  have hL2₀ : ContDiffAt ℝ 2 L u₀ := (hL.contDiffAt (hU.mem_nhds hu₀)).of_le (by norm_num)
  have hinj : Function.Injective (A u₀).toLinearMap := by
    refine (injective_iff_map_eq_zero _).mpr fun ⟨w, hwW⟩ hw0 ↦ ?_
    have hW0 : ∀ w' ∈ W, lagrangianHessian L u₀ w w' = 0 := fun w' hw' ↦
      congr_arg (fun α : StrongDual ℝ W ↦ α ⟨w', hw'⟩) hw0
    have hwK : w ∈ hessianKer L u₀ := mem_hessianKer_iff.mpr (ContinuousLinearMap.ext fun z ↦ by
      rcases Submodule.mem_sup.mp (hW.sup_eq_top.symm ▸ Submodule.mem_top : z ∈ _) with
        ⟨zK, hzK, zW, hzW, rfl⟩
      rw [map_add, lagrangianHessian_symm hL2₀ w zK, mem_hessianKer_iff.mp hzK, zero_apply,
        hW0 zW hzW, add_zero, zero_apply])
    exact Subtype.ext ((Submodule.mem_bot ℝ).mp (hW.inf_eq_bot ▸ ⟨hwK, hwW⟩))
  have hbij : Function.Bijective (A u₀).toLinearMap :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ContinuousLinearMap.dual_finrank_eq.symm).mp hinj⟩
  let e₀ : W ≃L[ℝ] StrongDual ℝ W :=
    (LinearEquiv.ofBijective (A u₀).toLinearMap hbij).toContinuousLinearEquiv
  have he₀ : (e₀ : W →L[ℝ] StrongDual ℝ W) = A u₀ := rfl
  have hdFL_at : ContinuousAt (fderiv ℝ (linearLegendreMap L)) u₀ :=
    ((contDiffAt_linearLegendreMap (m := 2) (n := 3) (hL.contDiffAt (hU.mem_nhds hu₀))
      (by norm_num)).fderiv_right (m := 1) (by norm_num)).continuousAt
  have hHess_eq : lagrangianHessian L =ᶠ[𝓝 u₀]
      fun y ↦ (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E)).comp
        ((fderiv ℝ (linearLegendreMap L) y).comp (ContinuousLinearMap.inr ℝ E E)) := by
    filter_upwards [hU.mem_nhds hu₀] with y hy
    ext δv w
    simp [fderiv_linearLegendreMap_apply ((hL.contDiffAt (hU.mem_nhds hy)).of_le (by norm_num))
      0 δv]
  have hMix_eq : lagrangianMixedDeriv L =ᶠ[𝓝 u₀]
      fun y ↦ (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E)).comp
        ((fderiv ℝ (linearLegendreMap L) y).comp (ContinuousLinearMap.inl ℝ E E)) := by
    filter_upwards [hU.mem_nhds hu₀] with y hy
    ext δq w
    simp [fderiv_linearLegendreMap_apply ((hL.contDiffAt (hU.mem_nhds hy)).of_le (by norm_num))
      δq 0]
  have hHess_at : ContinuousAt (lagrangianHessian L) u₀ := by
    rw [continuousAt_congr hHess_eq]
    exact (((ContinuousLinearMap.compL ℝ E (E × StrongDual ℝ E) (StrongDual ℝ E))
      (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E))).continuous.comp
        ((ContinuousLinearMap.compL ℝ E (E × E) (E × StrongDual ℝ E)).flip
          (ContinuousLinearMap.inr ℝ E E)).continuous).continuousAt.comp hdFL_at
  have hMix_at : ContinuousAt (lagrangianMixedDeriv L) u₀ := by
    rw [continuousAt_congr hMix_eq]
    exact (((ContinuousLinearMap.compL ℝ E (E × StrongDual ℝ E) (StrongDual ℝ E))
      (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E))).continuous.comp
        ((ContinuousLinearMap.compL ℝ E (E × E) (E × StrongDual ℝ E)).flip
          (ContinuousLinearMap.inl ℝ E E)).continuous).continuousAt.comp hdFL_at
  have hF_at : ContinuousAt (lagrangianForceBilin L) u₀ := by
    rw [show lagrangianForceBilin L = fun y ↦ (lagrangianMixedDeriv L y).flip -
      lagrangianMixedDeriv L y from funext (lagrangianForceBilin_def L)]
    exact ((ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).continuous.continuousAt.comp hMix_at).sub hMix_at
  have hA_at : ContinuousAt A u₀ :=
    (((ContinuousLinearMap.compL ℝ W (StrongDual ℝ E) (StrongDual ℝ W))
      ((ContinuousLinearMap.compL ℝ W E ℝ).flip W.subtypeL)).continuous.comp
        ((ContinuousLinearMap.compL ℝ W E (StrongDual ℝ E)).flip
          W.subtypeL).continuous).continuousAt.comp hHess_at
  have hinv_cont : ContinuousAt (fun y ↦ (A y).inverse) u₀ := by
    have hinv₀ : ContinuousAt ContinuousLinearMap.inverse (A u₀) := by
      rw [← he₀]; exact (contDiffAt_map_inverse (n := 1) e₀).continuousAt
    exact hinv₀.comp hA_at
  have hP_cont : ContinuousAt (fderiv ℝ P) u₀ :=
    ((hP_smooth.contDiffAt (hU.mem_nhds hu₀)).fderiv_right (m := 0) (by norm_num)).continuousAt
  let M_inv : ℝ := ‖(A u₀).inverse‖ + 1
  let M_F : ℝ := ‖lagrangianForceBilin L u₀‖ + 1
  let M_P : ℝ := ‖fderiv ℝ P u₀‖ + 1
  have hinv_nhds : ∀ᶠ y in 𝓝 u₀, ‖(A y).inverse‖ ≤ M_inv := by
    filter_upwards [(continuous_norm.continuousAt.comp hinv_cont).eventually
      (Iio_mem_nhds (lt_add_one _))] with y hy using hy.le
  have hF_nhds : ∀ᶠ y in 𝓝 u₀, ‖lagrangianForceBilin L y‖ ≤ M_F := by
    filter_upwards [(continuous_norm.continuousAt.comp hF_at).eventually
      (Iio_mem_nhds (lt_add_one _))] with y hy using hy.le
  have hP_nhds : ∀ᶠ y in 𝓝 u₀, ‖fderiv ℝ P y‖ ≤ M_P := by
    filter_upwards [(continuous_norm.continuousAt.comp hP_cont).eventually
      (Iio_mem_nhds (lt_add_one _))] with y hy using hy.le
  have heq_nhds : A ⁻¹' Set.range ContinuousLinearEquiv.toContinuousLinearMap ∈ 𝓝 u₀ :=
    hA_at (he₀ ▸ e₀.nhds)
  let S : Set (E × E) := {y ∈ U |
    (∃ e : W ≃L[ℝ] StrongDual ℝ W, (e : W →L[ℝ] StrongDual ℝ W) = A y) ∧
    Module.finrank ℝ (hessianKer L y) = Module.finrank ℝ (hessianKer L u₀) ∧
    ‖(A y).inverse‖ ≤ M_inv ∧ ‖lagrangianForceBilin L y‖ ≤ M_F ∧ ‖fderiv ℝ P y‖ ≤ M_P}
  have hS_nhds : S ∈ 𝓝 u₀ := by
    filter_upwards [hU.mem_nhds hu₀, heq_nhds, hrank u₀ hu₀, hinv_nhds, hF_nhds, hP_nhds] with
      y hyU hyE hyr hyI hyF hyP
    exact ⟨hyU, hyE, hyr, hyI, hyF, hyP⟩
  refine ⟨interior S, isOpen_interior, mem_interior_iff_mem_nhds.mpr hS_nhds,
    fun y hy ↦ (interior_subset hy).1, M_P * max 1 (M_inv * M_F), by positivity, fun y hy K hK ↦ ?_⟩
  rcases interior_subset hy with ⟨hyU, ⟨e_y, he_y⟩, hyr, hyI, hyF, hyP⟩
  have hL2y : ContDiffAt ℝ 2 L y := (hL.contDiffAt (hU.mem_nhds hyU)).of_le (by norm_num)
  let φ : StrongDual ℝ W := (-lagrangianForceForm L y K.1).comp W.subtypeL
  let w : W := e_y.symm φ
  let G : E × E := (0, K.2 - (w : E))
  have hcompl_y : IsCompl (hessianKer L y) W := by
    have hinf : hessianKer L y ⊓ W = ⊥ := by
      rw [eq_bot_iff]
      intro z ⟨hzK, hzW⟩
      have hAz : A y ⟨z, hzW⟩ = 0 := by
        ext ⟨w', _⟩
        change lagrangianHessian L y z w' = 0
        rw [mem_hessianKer_iff.mp hzK, zero_apply]
      have h0 : (⟨z, hzW⟩ : W) = 0 := e_y.injective (by
        rw [map_zero]
        exact (DFunLike.congr_fun he_y ⟨z, hzW⟩).trans hAz)
      exact (Submodule.mem_bot ℝ).mpr (congr_arg Subtype.val h0)
    refine IsCompl.of_eq hinf (Submodule.eq_top_of_finrank_eq ?_)
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (hessianKer L y) W
    have h0 := Submodule.finrank_add_eq_of_isCompl hW
    rw [hinf, finrank_bot, add_zero, hyr] at h1
    omega
  have hG_mem : G ∈ vertNullSubspace L y := by
    refine mem_vertNullSubspace_iff.mpr ⟨rfl, mem_hessianKer_iff.mpr (ContinuousLinearMap.ext
      fun z ↦ ?_)⟩
    rcases Submodule.mem_sup.mp (hcompl_y.sup_eq_top.symm ▸ Submodule.mem_top : z ∈ _) with
      ⟨zK, hzK, zW, hzW, rfl⟩
    have h1 : lagrangianHessian L y (K.2 - (w : E)) zK = 0 := by
      rw [lagrangianHessian_symm hL2y _ zK, mem_hessianKer_iff.mp hzK, zero_apply]
    have h2 : lagrangianHessian L y (K.2 - (w : E)) zW = 0 := by
      have hKw : lagrangianHessian L y K.2 zW = -lagrangianForceBilin L y zW K.1 :=
        ((mem_omegaLKer_iff hL2y).mp hK).2 zW
      have hew : A y w = φ := by rw [← he_y]; exact e_y.apply_symm_apply φ
      rw [map_sub, sub_apply, hKw, show lagrangianHessian L y (w : E) zW = A y w ⟨zW, hzW⟩ from rfl,
        hew]
      simp [φ]
    rw [map_add, h1, h2, add_zero, zero_apply]
  obtain ⟨H, hH_diff, hH_sec, hHy⟩ :=
    exists_differentiableOn_vertNullSection_apply_eq hU hL hyU (hrank y hyU) hG_mem
  have hPG_fst : (fderiv ℝ P y G).1 = 0 := by
    have hfst_P : (fderiv ℝ P y (H y)).1 = fderiv ℝ (fun x ↦ (P x).1) y (H y) := by
      have hc := ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp y
        ((hP_smooth.contDiffAt (hU.mem_nhds hyU)).differentiableAt
          one_ne_zero).hasFDerivAt).fderiv
      rw [show (⇑(ContinuousLinearMap.fst ℝ E E) ∘ P) = fun x ↦ (P x).1 from rfl] at hc
      rw [hc]; rfl
    rw [← hHy, hfst_P, ← fst_lieBracket_of_vert hU hyU (hH_diff.differentiableAt (hU.mem_nhds hyU))
      ((hP_smooth.contDiffAt (hU.mem_nhds hyU)).differentiableAt one_ne_zero)
      (fun z hz ↦ (mem_vertNullSubspace_iff.mp (isVertNullSectionOn_iff.mp hH_sec z hz)).1)]
    exact mem_vertSubspace_iff.mp
      ((isOmegaLBarKerSectionOn_iff.mp hP_bar).2.2.2 H hH_diff hH_sec y hyU)
  have hfst_eq : (fderiv ℝ P y K).1 = (fderiv ℝ P y (K - G)).1 := by
    rw [map_sub, Prod.fst_sub, hPG_fst, sub_zero]
  have hφ_norm : ‖φ‖ ≤ M_F * ‖K.1‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ⟨z, _⟩ ↦ ?_
    simp only [φ, ContinuousLinearMap.comp_apply, neg_apply,
      lagrangianForceForm_apply, Submodule.coe_subtypeL, Submodule.coe_subtype]
    rw [Real.norm_eq_abs, abs_neg]
    calc |lagrangianForceBilin L y z K.1|
        ≤ ‖lagrangianForceBilin L y z‖ * ‖K.1‖ := (lagrangianForceBilin L y z).le_opNorm K.1
      _ ≤ (‖lagrangianForceBilin L y‖ * ‖z‖) * ‖K.1‖ :=
          mul_le_mul_of_nonneg_right ((lagrangianForceBilin L y).le_opNorm z) (norm_nonneg _)
      _ ≤ (M_F * ‖z‖) * ‖K.1‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hyF (norm_nonneg _))
            (norm_nonneg _)
      _ = (M_F * ‖K.1‖) * ‖z‖ := by ring
  have hw_norm : ‖(w : E)‖ ≤ (M_inv * M_F) * ‖K.1‖ := by
    have hw_eq : (w : W) = (A y).inverse φ := by
      dsimp only [w]; rw [← he_y, ContinuousLinearMap.inverse_equiv]; rfl
    change ‖w‖ ≤ _
    rw [hw_eq]
    calc ‖(A y).inverse φ‖
        ≤ ‖(A y).inverse‖ * ‖φ‖ := (A y).inverse.le_opNorm φ
      _ ≤ M_inv * (M_F * ‖K.1‖) := mul_le_mul hyI hφ_norm (norm_nonneg _) (by positivity)
      _ = (M_inv * M_F) * ‖K.1‖ := by ring
  have hKG_norm : ‖K - G‖ ≤ max 1 (M_inv * M_F) * ‖K.1‖ := by
    rw [show K - G = (K.1, (w : E)) by ext <;> simp [G], Prod.norm_def]
    exact max_le (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
      (hw_norm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  calc ‖(fderiv ℝ P y K).1‖
      = ‖(fderiv ℝ P y (K - G)).1‖ := by rw [hfst_eq]
    _ ≤ ‖fderiv ℝ P y (K - G)‖ := norm_fst_le _
    _ ≤ ‖fderiv ℝ P y‖ * ‖K - G‖ := (fderiv ℝ P y).le_opNorm _
    _ ≤ M_P * (max 1 (M_inv * M_F) * ‖K.1‖) :=
        mul_le_mul hyP hKG_norm (norm_nonneg _) (by positivity)
    _ = (M_P * max 1 (M_inv * M_F)) * ‖K.1‖ := by ring

/-- Pushforward invariance of `vertNullSubspace L` along a flow `Φ` generated by a `C^1` section
`P` of `ker̄ Ω_L`: `dΦ_s(x)(vertNullSubspace L x) ≤ vertNullSubspace L (Φ s x)`. -/
theorem pushforward_vertNullSubspace_flow [FiniteDimensional ℝ E]
    {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U)
    (hrank : ∀ u ∈ U, ∀ᶠ x in 𝓝 u, Module.finrank ℝ (hessianKer L x) =
      Module.finrank ℝ (hessianKer L u))
    {I_s : Set ℝ} (hI_open : IsOpen I_s) (hI_conv : Convex ℝ I_s) (hI_zero : (0 : ℝ) ∈ I_s)
    {Φ : ℝ → E × E → E × E} {P : E × E → E × E}
    (hΦ_zero : ∀ y ∈ U, Φ 0 y = y) (hΦ_maps : ∀ s ∈ I_s, MapsTo (Φ s) U U)
    (hΦ_smooth : ContDiffOn ℝ 2 (Function.uncurry Φ) (I_s ×ˢ U))
    (hΦ_ode : ∀ s ∈ I_s, ∀ y ∈ U, HasDerivAt (fun τ ↦ Φ τ y) (P (Φ s y)) s)
    (hP_smooth : ContDiffOn ℝ 1 P U) (hP_bar : IsOmegaLBarKerSectionOn L U P)
    {s : ℝ} (hs : s ∈ I_s) {x : E × E} (hx : x ∈ U)
    (hΦ_inv_diff : ∀ τ ∈ I_s, (fderiv ℝ (Φ τ) x).IsInvertible)
    {v : E × E} (hv : v ∈ vertNullSubspace L x) :
    fderiv ℝ (Φ s) x v ∈ vertNullSubspace L (Φ s x) := by
  have hP_diff : DifferentiableOn ℝ P U := hP_smooth.differentiableOn one_ne_zero
  have hP_ker : ∀ y ∈ U, P y ∈ omegaLKer L y := (isOmegaLBarKerSectionOn_iff.mp hP_bar).2.2.1
  have hk_ker : ∀ τ ∈ I_s, fderiv ℝ (Φ τ) x v ∈ omegaLKer L (Φ τ x) := fun τ hτ ↦ by
    have hsurj : Function.Surjective (fderiv ℝ (Φ τ) x) := by
      rcases hΦ_inv_diff τ hτ with ⟨M, hM⟩; rw [← hM]; exact M.surjective
    have hv_ker : v ∈ omegaLKer L x :=
      vertNullSubspace_le_omegaLKer ((hL.contDiffAt (hU.mem_nhds hx)).of_le (by norm_num)) hv
    exact (pullback_lagrangianOmega_flow hU hL hI_open hI_conv hI_zero hΦ_zero hΦ_maps
      hΦ_smooth hΦ_ode hP_diff hP_ker hτ hx).2 hsurj v hv_ker
  have hJ_sub : Set.uIcc 0 s ⊆ I_s := by
    rcases le_total 0 s with h | h
    · rw [Set.uIcc_of_le h]; exact hI_conv.ordConnected.out hI_zero hs
    · rw [Set.uIcc_of_ge h]; exact hI_conv.ordConnected.out hs hI_zero
  have hK_comp : IsCompact ((fun τ ↦ Φ τ x) '' Set.uIcc 0 s) :=
    isCompact_uIcc.image_of_continuousOn fun τ hτ ↦
      (hΦ_ode τ (hJ_sub hτ) x hx).continuousAt.continuousWithinAt
  have hloc (u₀ : E × E) (hu₀ : u₀ ∈ U) :
      ∃ V : Set (E × E), IsOpen V ∧ u₀ ∈ V ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ V, ∀ K ∈ omegaLKer L y, ‖(fderiv ℝ P y K).1‖ ≤ C * ‖K.1‖ := by
    obtain ⟨V, hVo, huV, -, C, hC0, hCb⟩ :=
      exists_local_omegaLKer_horiz_bound hU hL hrank hP_smooth hP_bar hu₀
    exact ⟨V, hVo, huV, C, hC0, hCb⟩
  classical
  choose V hV_open huV C hC0 hCbound using fun (u : U) ↦ hloc u.1 u.2
  have hcov : (fun τ ↦ Φ τ x) '' Set.uIcc 0 s ⊆ ⋃ u : U, V u := by
    rintro _ ⟨τ, hτ, rfl⟩
    exact mem_iUnion.mpr ⟨⟨Φ τ x, hΦ_maps τ (hJ_sub hτ) hx⟩, huV _⟩
  obtain ⟨T, hT⟩ := hK_comp.elim_finite_subcover V hV_open hcov
  let Ctot : ℝ := ∑ u ∈ T, C u
  let w : ℝ → E := fun τ ↦ (fderiv ℝ (Φ τ) x v).1
  let w' : ℝ → E := fun τ ↦ (fderiv ℝ P (Φ τ x) (fderiv ℝ (Φ τ) x v)).1
  have hw_deriv : ∀ τ ∈ Set.uIcc 0 s, HasDerivAt w (w' τ) τ := fun τ hτ ↦
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt τ
      (hasDerivAt_fderiv_flow hI_open hU hΦ_maps hΦ_smooth hΦ_ode hP_diff (hJ_sub hτ) hx v)
  have hw₀ : w 0 = 0 := by
    dsimp only [w]
    rw [fderiv_flow_zero_eq_id hU hΦ_zero hx, ContinuousLinearMap.id_apply]
    exact (mem_vertNullSubspace_iff.mp hv).1
  have hw_bound : ∀ τ ∈ Set.uIcc 0 s, ‖w' τ‖ ≤ Ctot * ‖w τ‖ := fun τ hτ ↦ by
    rcases mem_iUnion₂.mp (hT (mem_image_of_mem _ hτ)) with ⟨u, huT, huV'⟩
    have hb := hCbound u (Φ τ x) huV' (fderiv ℝ (Φ τ) x v) (hk_ker τ (hJ_sub hτ))
    exact hb.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ ↦ hC0 j) huT)
      (norm_nonneg _))
  have hws : (fderiv ℝ (Φ s) x v).1 = 0 :=
    eq_zero_of_norm_deriv_le_mul_norm hw_deriv hw₀ hw_bound
  exact (mem_vertSubspace_iff_mem_vertNullSubspace_of_mem_omegaLKer
    ((hL.contDiffAt (hU.mem_nhds (hΦ_maps s hs hx))).of_le (by norm_num)) (hk_ker s hs)).mp
    (mem_vertSubspace_iff.mpr hws)

private theorem lieBracket_pushforward_flow [FiniteDimensional ℝ E]
    {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U)
    (hrank : ∀ u ∈ U, ∀ᶠ x in 𝓝 u, Module.finrank ℝ (hessianKer L x) =
      Module.finrank ℝ (hessianKer L u))
    {I_s : Set ℝ} (hI_open : IsOpen I_s) (hI_conv : Convex ℝ I_s) (hI_zero : (0 : ℝ) ∈ I_s)
    (hI_symm : ∀ s ∈ I_s, -s ∈ I_s) {Φ : ℝ → E × E → E × E} {P X G : E × E → E × E}
    (hΦ_zero : ∀ y ∈ U, Φ 0 y = y) (hΦ_maps : ∀ s ∈ I_s, MapsTo (Φ s) U U)
    (hΦ_inv : ∀ s ∈ I_s, ∀ y ∈ U, Φ (-s) (Φ s y) = y)
    (hΦ_smooth : ContDiffOn ℝ 2 (Function.uncurry Φ) (I_s ×ˢ U))
    (hΦ_ode : ∀ s ∈ I_s, ∀ y ∈ U, HasDerivAt (fun τ ↦ Φ τ y) (P (Φ s y)) s)
    (hP_smooth : ContDiffOn ℝ 1 P U) (hP_bar : IsOmegaLBarKerSectionOn L U P)
    (hX_diff : DifferentiableOn ℝ X U) (hG_diff : DifferentiableOn ℝ G U)
    (hG_sec : IsVertNullSectionOn L U G) {s : ℝ} (hs : s ∈ I_s) :
    let Xs : E × E → E × E := fun y ↦ fderiv ℝ (Φ s) (Φ (-s) y) (X (Φ (-s) y))
    let H : E × E → E × E := fun z ↦ fderiv ℝ (Φ (-s)) (Φ s z) (G (Φ s z))
    DifferentiableOn ℝ H U ∧ IsVertNullSectionOn L U H ∧
      ∀ y ∈ U, VectorField.lieBracket ℝ Xs G y =
        fderiv ℝ (Φ s) (Φ (-s) y) (VectorField.lieBracket ℝ X H (Φ (-s) y)) := by
  intro Xs H
  have hs' : -s ∈ I_s := hI_symm s hs
  have hΦneg_2 : ContDiffOn ℝ 2 (Φ (-s)) U := fun y hy ↦
    (contDiffAt_flow_slice hI_open hU hΦ_smooth hs' hy).contDiffWithinAt
  have hΦs_2 : ContDiffOn ℝ 2 (Φ s) U := fun y hy ↦
    (contDiffAt_flow_slice hI_open hU hΦ_smooth hs hy).contDiffWithinAt
  have hH_diff : DifferentiableOn ℝ H U := fun z hz ↦ by
    have hΦsz : Φ s z ∈ U := hΦ_maps s hs hz
    have hdΦneg : DifferentiableAt ℝ (fderiv ℝ (Φ (-s))) (Φ s z) :=
      ((hΦneg_2.fderiv_of_isOpen hU (m := 1) (by norm_num)).contDiffAt
        (hU.mem_nhds hΦsz)).differentiableAt one_ne_zero
    have hdΦs : DifferentiableAt ℝ (Φ s) z :=
      (hΦs_2.contDiffAt (hU.mem_nhds hz)).differentiableAt two_ne_zero
    exact ((hdΦneg.comp z hdΦs).clm_apply
      ((hG_diff.differentiableAt (hU.mem_nhds hΦsz)).comp z hdΦs)).differentiableWithinAt
  have hH_sec : IsVertNullSectionOn L U H := isVertNullSectionOn_iff.mpr fun z hz ↦ by
    have hΦsz : Φ s z ∈ U := hΦ_maps s hs hz
    have hinv_diff : ∀ τ ∈ I_s, (fderiv ℝ (Φ τ) (Φ s z)).IsInvertible := fun τ hτ ↦
      (isInvertible_fderiv_flow_of_inv hI_open hI_symm hU hΦ_maps hΦ_inv hΦ_smooth hτ hΦsz).1
    have h1 := pushforward_vertNullSubspace_flow hU hL hrank hI_open hI_conv hI_zero hΦ_zero
      hΦ_maps hΦ_smooth hΦ_ode hP_smooth hP_bar hs' hΦsz hinv_diff
      (isVertNullSectionOn_iff.mp hG_sec (Φ s z) hΦsz)
    simpa only [H, hΦ_inv s hs z hz] using h1
  refine ⟨hH_diff, hH_sec, fun y hy ↦ ?_⟩
  have hXs_eq : Xs =ᶠ[𝓝 y] VectorField.pullback ℝ (Φ (-s)) X := by
    filter_upwards [hU.mem_nhds hy] with w hw
    have hinv := isInvertible_fderiv_flow_of_inv hI_open hI_symm hU hΦ_maps hΦ_inv hΦ_smooth hs' hw
    simp only [Xs, VectorField.pullback, hinv.2, neg_neg]
  have hG_eq : G =ᶠ[𝓝 y] VectorField.pullback ℝ (Φ (-s)) H := by
    filter_upwards [hU.mem_nhds hy] with w hw
    have hinv := isInvertible_fderiv_flow_of_inv hI_open hI_symm hU hΦ_maps hΦ_inv hΦ_smooth hs' hw
    have hw' : Φ (-s) w ∈ U := hΦ_maps (-s) hs' hw
    have hcomp : Φ s (Φ (-s) w) = w := by simpa only [neg_neg] using hΦ_inv (-s) hs' w hw
    have hinv_s :=
      isInvertible_fderiv_flow_of_inv hI_open hI_symm hU hΦ_maps hΦ_inv hΦ_smooth hs hw'
    have hcomp_id : fderiv ℝ (Φ s) (Φ (-s) w) (fderiv ℝ (Φ (-s)) w (G w)) = G w := by
      have h1 : (fderiv ℝ (Φ s) (Φ (-s) w)).inverse = fderiv ℝ (Φ (-s)) w := by
        rw [hcomp] at hinv_s; exact hinv_s.2
      rcases hinv_s.1 with ⟨M, hM⟩
      have hM' : (M.symm : (E × E) →L[ℝ] (E × E)) = fderiv ℝ (Φ (-s)) w := by
        rw [← h1, ← hM, ContinuousLinearMap.inverse_equiv]
      rw [← hM, ← hM']
      exact M.apply_symm_apply (G w)
    simp only [VectorField.pullback, hinv.2, neg_neg, H, hcomp, hcomp_id]
  have hz : Φ (-s) y ∈ U := hΦ_maps (-s) hs' hy
  rw [hXs_eq.lieBracket_vectorField_eq hG_eq,
    ← VectorField.pullback_lieBracket (𝕜 := ℝ) (n := 2) (by simp)
      (hΦneg_2.contDiffAt (hU.mem_nhds hy))
      (hX_diff.differentiableAt (hU.mem_nhds hz)) (hH_diff.differentiableAt (hU.mem_nhds hz))]
  have hinv := isInvertible_fderiv_flow_of_inv hI_open hI_symm hU hΦ_maps hΦ_inv hΦ_smooth hs' hy
  simp only [VectorField.pullback, hinv.2, neg_neg]

private theorem differentiableOn_pushforward_flow {I_s : Set ℝ} (hI_open : IsOpen I_s)
    (hI_symm : ∀ s ∈ I_s, -s ∈ I_s) {U : Set (E × E)} (hU : IsOpen U)
    {Φ : ℝ → E × E → E × E} {X : E × E → E × E} (hΦ_maps : ∀ s ∈ I_s, MapsTo (Φ s) U U)
    (hΦ_smooth : ContDiffOn ℝ 2 (Function.uncurry Φ) (I_s ×ˢ U))
    (hX_diff : DifferentiableOn ℝ X U) {s : ℝ} (hs : s ∈ I_s) :
    DifferentiableOn ℝ (fun y ↦ fderiv ℝ (Φ s) (Φ (-s) y) (X (Φ (-s) y))) U := by
  have hs' : -s ∈ I_s := hI_symm s hs
  have hΦs_2 : ContDiffOn ℝ 2 (Φ s) U := fun y hy ↦
    (contDiffAt_flow_slice hI_open hU hΦ_smooth hs hy).contDiffWithinAt
  have hΦneg_2 : ContDiffOn ℝ 2 (Φ (-s)) U := fun y hy ↦
    (contDiffAt_flow_slice hI_open hU hΦ_smooth hs' hy).contDiffWithinAt
  intro y hy
  have hz : Φ (-s) y ∈ U := hΦ_maps (-s) hs' hy
  have hdΦs : DifferentiableAt ℝ (fderiv ℝ (Φ s)) (Φ (-s) y) :=
    ((hΦs_2.fderiv_of_isOpen hU (m := 1) (by norm_num)).contDiffAt
      (hU.mem_nhds hz)).differentiableAt one_ne_zero
  have hdΦneg : DifferentiableAt ℝ (Φ (-s)) y :=
    (hΦneg_2.contDiffAt (hU.mem_nhds hy)).differentiableAt two_ne_zero
  exact ((hdΦs.comp y hdΦneg).clm_apply
    ((hX_diff.differentiableAt (hU.mem_nhds hz)).comp y hdΦneg)).differentiableWithinAt

/-- Pushforward invariance of `IsOmegaLBarKerSectionOn` along a symmetry flow `Φ`. -/
theorem isOmegaLBarKerSectionOn_pushforward_flow [FiniteDimensional ℝ E]
    {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U)
    (hrank : ∀ u ∈ U, ∀ᶠ x in 𝓝 u, Module.finrank ℝ (hessianKer L x) =
      Module.finrank ℝ (hessianKer L u))
    {I_s : Set ℝ} (hI_open : IsOpen I_s) (hI_conv : Convex ℝ I_s) (hI_zero : (0 : ℝ) ∈ I_s)
    (hI_symm : ∀ s ∈ I_s, -s ∈ I_s) {Φ : ℝ → E × E → E × E} {P Q : E × E → E × E}
    (hΦ_zero : ∀ y ∈ U, Φ 0 y = y) (hΦ_maps : ∀ s ∈ I_s, MapsTo (Φ s) U U)
    (hΦ_inv : ∀ s ∈ I_s, ∀ y ∈ U, Φ (-s) (Φ s y) = y)
    (hΦ_smooth : ContDiffOn ℝ 2 (Function.uncurry Φ) (I_s ×ˢ U))
    (hΦ_ode : ∀ s ∈ I_s, ∀ y ∈ U, HasDerivAt (fun τ ↦ Φ τ y) (P (Φ s y)) s)
    (hP_smooth : ContDiffOn ℝ 1 P U) (hP_bar : IsOmegaLBarKerSectionOn L U P)
    (hQ_diff : DifferentiableOn ℝ Q U) (hQ_bar : IsOmegaLBarKerSectionOn L U Q)
    {s : ℝ} (hs : s ∈ I_s) :
    IsOmegaLBarKerSectionOn L U (fun y ↦ fderiv ℝ (Φ s) (Φ (-s) y) (Q (Φ (-s) y))) := by
  have hs' : -s ∈ I_s := hI_symm s hs
  have hP_diff : DifferentiableOn ℝ P U := hP_smooth.differentiableOn one_ne_zero
  have hP_ker : ∀ y ∈ U, P y ∈ omegaLKer L y := (isOmegaLBarKerSectionOn_iff.mp hP_bar).2.2.1
  have hQs_diff : DifferentiableOn ℝ (fun y ↦ fderiv ℝ (Φ s) (Φ (-s) y) (Q (Φ (-s) y))) U :=
    differentiableOn_pushforward_flow hI_open hI_symm hU hΦ_maps hΦ_smooth hQ_diff hs
  refine isOmegaLBarKerSectionOn_iff.mpr ⟨hU, hQs_diff, fun y hy ↦ ?_, fun G hG_diff hG y hy ↦ ?_⟩
  · have hz : Φ (-s) y ∈ U := hΦ_maps (-s) hs' hy
    have hsurj : Function.Surjective (fderiv ℝ (Φ s) (Φ (-s) y)) := by
      rcases (isInvertible_fderiv_flow_of_inv hI_open hI_symm hU hΦ_maps hΦ_inv hΦ_smooth
        hs hz).1 with ⟨M, hM⟩
      rw [← hM]; exact M.surjective
    have h1 := (pullback_lagrangianOmega_flow hU hL hI_open hI_conv hI_zero hΦ_zero hΦ_maps
      hΦ_smooth hΦ_ode hP_diff hP_ker hs hz).2 hsurj (Q (Φ (-s) y))
      ((isOmegaLBarKerSectionOn_iff.mp hQ_bar).2.2.1 _ hz)
    have hΦs_inv : Φ s (Φ (-s) y) = y := by simpa only [neg_neg] using hΦ_inv (-s) hs' y hy
    rwa [hΦs_inv] at h1
  · obtain ⟨hH_diff, hH_sec, hpull_br⟩ := lieBracket_pushforward_flow hU hL hrank hI_open hI_conv
      hI_zero hI_symm hΦ_zero hΦ_maps hΦ_inv hΦ_smooth hΦ_ode hP_smooth hP_bar hQ_diff hG_diff
      hG hs
    have hz : Φ (-s) y ∈ U := hΦ_maps (-s) hs' hy
    have hHQ_vert : VectorField.lieBracket ℝ (fun z ↦ fderiv ℝ (Φ (-s)) (Φ s z) (G (Φ s z))) Q
        (Φ (-s) y) ∈ vertNullSubspace L (Φ (-s) y) :=
      lieBracket_mem_vertNullSubspace_of_isOmegaLBarKerSectionOn hU hL hQ_diff hQ_bar hH_diff hH_sec
        (Φ (-s) y) hz
    have hinv_diff : ∀ τ ∈ I_s, (fderiv ℝ (Φ τ) (Φ (-s) y)).IsInvertible := fun τ hτ ↦
      (isInvertible_fderiv_flow_of_inv hI_open hI_symm hU hΦ_maps hΦ_inv hΦ_smooth hτ hz).1
    have hvert := pushforward_vertNullSubspace_flow hU hL hrank hI_open hI_conv hI_zero hΦ_zero
      hΦ_maps hΦ_smooth hΦ_ode hP_smooth hP_bar hs hz hinv_diff hHQ_vert
    rw [show Φ s (Φ (-s) y) = y from by simpa only [neg_neg] using hΦ_inv (-s) hs' y hy]
      at hvert
    rw [VectorField.lieBracket_swap, hpull_br y hy, VectorField.lieBracket_swap, map_neg, neg_neg]
    exact mem_vertSubspace_iff.mpr (mem_vertNullSubspace_iff.mp hvert).1

/-- Pushforward invariance of `IsVertNullNormalizerOn` (`T̄P_L`) along a symmetry flow `Φ`. -/
theorem isVertNullNormalizerOn_pushforward_flow [FiniteDimensional ℝ E]
    {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U)
    (hrank : ∀ u ∈ U, ∀ᶠ x in 𝓝 u, Module.finrank ℝ (hessianKer L x) =
      Module.finrank ℝ (hessianKer L u))
    {I_s : Set ℝ} (hI_open : IsOpen I_s) (hI_conv : Convex ℝ I_s) (hI_zero : (0 : ℝ) ∈ I_s)
    (hI_symm : ∀ s ∈ I_s, -s ∈ I_s) {Φ : ℝ → E × E → E × E} {P X : E × E → E × E}
    (hΦ_zero : ∀ y ∈ U, Φ 0 y = y) (hΦ_maps : ∀ s ∈ I_s, MapsTo (Φ s) U U)
    (hΦ_inv : ∀ s ∈ I_s, ∀ y ∈ U, Φ (-s) (Φ s y) = y)
    (hΦ_smooth : ContDiffOn ℝ 2 (Function.uncurry Φ) (I_s ×ˢ U))
    (hΦ_ode : ∀ s ∈ I_s, ∀ y ∈ U, HasDerivAt (fun τ ↦ Φ τ y) (P (Φ s y)) s)
    (hP_smooth : ContDiffOn ℝ 1 P U) (hP_bar : IsOmegaLBarKerSectionOn L U P)
    (hX_diff : DifferentiableOn ℝ X U) (hX_norm : IsVertNullNormalizerOn L U X)
    {s : ℝ} (hs : s ∈ I_s) :
    IsVertNullNormalizerOn L U (fun y ↦ fderiv ℝ (Φ s) (Φ (-s) y) (X (Φ (-s) y))) := by
  have hXs_diff : DifferentiableOn ℝ (fun y ↦ fderiv ℝ (Φ s) (Φ (-s) y) (X (Φ (-s) y))) U :=
    differentiableOn_pushforward_flow hI_open hI_symm hU hΦ_maps hΦ_smooth hX_diff hs
  refine isVertNullNormalizerOn_iff.mpr ⟨hU, hXs_diff, fun G hG_diff hG y hy ↦ ?_⟩
  have hs' : -s ∈ I_s := hI_symm s hs
  obtain ⟨hH_diff, hH_sec, hpull_br⟩ := lieBracket_pushforward_flow hU hL hrank hI_open hI_conv
    hI_zero hI_symm hΦ_zero hΦ_maps hΦ_inv hΦ_smooth hΦ_ode hP_smooth hP_bar hX_diff hG_diff hG hs
  have hz : Φ (-s) y ∈ U := hΦ_maps (-s) hs' hy
  have hinv_diff : ∀ τ ∈ I_s, (fderiv ℝ (Φ τ) (Φ (-s) y)).IsInvertible := fun τ hτ ↦
    (isInvertible_fderiv_flow_of_inv hI_open hI_symm hU hΦ_maps hΦ_inv hΦ_smooth hτ hz).1
  have hvert := pushforward_vertNullSubspace_flow hU hL hrank hI_open hI_conv hI_zero hΦ_zero
    hΦ_maps hΦ_smooth hΦ_ode hP_smooth hP_bar hs hz hinv_diff
    ((isVertNullNormalizerOn_iff.mp hX_norm).2.2 _ hH_diff hH_sec (Φ (-s) y) hz)
  rw [hpull_br y hy]
  simpa only [show Φ s (Φ (-s) y) = y from by simpa only [neg_neg] using hΦ_inv (-s) hs' y hy]
    using hvert

private theorem hasDerivAt_pushforward_flow {I_s : Set ℝ} (hI_open : IsOpen I_s)
    (hI_symm : ∀ s ∈ I_s, -s ∈ I_s) {U : Set (E × E)} (hU : IsOpen U)
    {Φ : ℝ → E × E → E × E} {P X : E × E → E × E}
    (hΦ_maps : ∀ s ∈ I_s, MapsTo (Φ s) U U)
    (hΦ_inv : ∀ s ∈ I_s, ∀ y ∈ U, Φ (-s) (Φ s y) = y)
    (hΦ_smooth : ContDiffOn ℝ 2 (Function.uncurry Φ) (I_s ×ˢ U))
    (hΦ_ode : ∀ s ∈ I_s, ∀ y ∈ U, HasDerivAt (fun τ ↦ Φ τ y) (P (Φ s y)) s)
    (hP_diff : DifferentiableOn ℝ P U) (hX_diff : DifferentiableOn ℝ X U)
    {s : ℝ} (hs : s ∈ I_s) {y : E × E} (hy : y ∈ U) :
    HasDerivAt (fun τ ↦ fderiv ℝ (Φ τ) (Φ (-τ) y) (X (Φ (-τ) y)))
      (fderiv ℝ (Φ s) (Φ (-s) y) (VectorField.lieBracket ℝ X P (Φ (-s) y))) s := by
  let F : ℝ × (E × E) → E × E := Function.uncurry Φ
  have hs' : -s ∈ I_s := hI_symm s hs
  let z := Φ (-s) y
  have hz : z ∈ U := hΦ_maps (-s) hs' hy
  have hΦsz : Φ s z = y := by simpa only [z, neg_neg] using hΦ_inv (-s) hs' y hy
  have hd_F_in : DifferentiableAt ℝ (fderiv ℝ F) (s, z) :=
    ((hΦ_smooth.contDiffAt ((hI_open.prod hU).mem_nhds ⟨hs, hz⟩)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  let G : ℝ × (E × E) → (E × E) →L[ℝ] (E × E) :=
    fun p ↦ (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ (E × E))
  have hG_diff : DifferentiableAt ℝ G (s, z) :=
    ((ContinuousLinearMap.compL ℝ (E × E) (ℝ × (E × E)) (E × E)).flip
      (ContinuousLinearMap.inr ℝ ℝ (E × E))).differentiableAt.comp (s, z) hd_F_in
  have hz_deriv : HasDerivAt (fun τ ↦ Φ (-τ) y) (-P z) s := by
    have hc := (hΦ_ode (-s) hs' y hy).scomp s (hasDerivAt_neg s)
    simpa only [Function.comp_def, neg_smul, one_smul, z] using hc
  have hXz_deriv : HasDerivAt (fun τ ↦ X (Φ (-τ) y)) (fderiv ℝ X z (-P z)) s :=
    (hX_diff.differentiableAt (hU.mem_nhds hz)).hasFDerivAt.comp_hasDerivAt s hz_deriv
  have hG_path : HasDerivAt (fun τ ↦ G (τ, Φ (-τ) y)) (fderiv ℝ G (s, z) (1, -P z)) s := by
    have hc :=
      (hG_diff.hasFDerivAt.comp s ((hasFDerivAt_id s).prodMk hz_deriv.hasFDerivAt)).hasDerivAt
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hc
  have hGγ_deriv : HasDerivAt (fun τ ↦ G (τ, Φ (-τ) y) (X (Φ (-τ) y)))
      (fderiv ℝ G (s, z) (1, -P z) (X z) + G (s, z) (fderiv ℝ X z (-P z))) s :=
    hG_path.clm_apply hXz_deriv
  have hev_τ : (fun τ ↦ fderiv ℝ (Φ τ) (Φ (-τ) y) (X (Φ (-τ) y))) =ᶠ[𝓝 s]
      fun τ ↦ G (τ, Φ (-τ) y) (X (Φ (-τ) y)) := by
    filter_upwards [hI_open.mem_nhds hs] with τ hτ
    rw [fderiv_flow_eq_uncurry hI_open hU hΦ_smooth hτ (hΦ_maps (-τ) (hI_symm τ hτ) hy)]
  have hG_sz : G (s, z) = fderiv ℝ (Φ s) z :=
    (fderiv_flow_eq_uncurry hI_open hU hΦ_smooth hs hz).symm
  have h10 : fderiv ℝ G (s, z) (1, 0) (X z) =
      fderiv ℝ P (Φ s z) (fderiv ℝ (Φ s) z (X z)) := by
    have hev_t : (fun τ ↦ G (τ, z) (X z)) =ᶠ[𝓝 s] fun τ ↦ fderiv ℝ (Φ τ) z (X z) := by
      filter_upwards [hI_open.mem_nhds hs] with τ hτ
      rw [fderiv_flow_eq_uncurry hI_open hU hΦ_smooth hτ hz]
    have hd1 : HasDerivAt (fun τ ↦ G (τ, z) (X z)) (fderiv ℝ G (s, z) (1, 0) (X z)) s := by
      have hc := (((ContinuousLinearMap.apply ℝ (E × E) (X z)).hasFDerivAt.comp (s, z)
        hG_diff.hasFDerivAt).comp s ((hasFDerivAt_id s).prodMk (hasFDerivAt_const z s))).hasDerivAt
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, zero_apply] using hc
    exact (hd1.congr_of_eventuallyEq hev_t.symm).unique
      (hasDerivAt_fderiv_flow hI_open hU hΦ_maps hΦ_smooth hΦ_ode hP_diff hs hz (X z))
  have h0P : fderiv ℝ G (s, z) (0, P z) (X z) = fderiv ℝ (fderiv ℝ (Φ s)) z (P z) (X z) := by
    have hev_w : (fun w ↦ G (s, w)) =ᶠ[𝓝 z] fderiv ℝ (Φ s) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact (fderiv_flow_eq_uncurry hI_open hU hΦ_smooth hs hw).symm
    have hcomp := (hG_diff.hasFDerivAt.comp z ((hasFDerivAt_const s z).prodMk
      (hasFDerivAt_id z))).fderiv
    have h1 := congr_arg (fun T : (E × E) →L[ℝ] ((E × E) →L[ℝ] (E × E)) ↦ T (P z) (X z))
      (hcomp.symm.trans hev_w.fderiv_eq)
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply,
      ContinuousLinearMap.id_apply] using h1
  have hinv_vec : ∀ u ∈ U, fderiv ℝ (Φ s) u (P u) = P (Φ s u) := fun u hu ↦ by
    let w := Φ s u
    have hw : w ∈ U := hΦ_maps s hs hu
    have h0_at : HasDerivAt (fun τ ↦ Φ τ (Φ (-τ) w)) 0 s := by
      have hev_id : (fun τ ↦ Φ τ (Φ (-τ) w)) =ᶠ[𝓝 s] fun _ ↦ w := by
        filter_upwards [hI_open.mem_nhds hs] with τ hτ
        simpa only [neg_neg] using hΦ_inv (-τ) (hI_symm τ hτ) w hw
      exact (hasDerivAt_const s w).congr_of_eventuallyEq hev_id
    have hw_deriv : HasDerivAt (fun τ ↦ Φ (-τ) w) (-P u) s := by
      have hc := (hΦ_ode (-s) hs' w hw).scomp s (hasDerivAt_neg s)
      simpa only [Function.comp_def, neg_smul, one_smul, w, hΦ_inv s hs u hu] using hc
    have hFd_u : DifferentiableAt ℝ F (s, Φ (-s) w) := by
      rw [hΦ_inv s hs u hu]
      exact (hΦ_smooth.contDiffAt ((hI_open.prod hU).mem_nhds ⟨hs, hu⟩)).differentiableAt
        two_ne_zero
    have hcomp_d : HasDerivAt (fun τ ↦ F (τ, Φ (-τ) w)) (fderiv ℝ F (s, u) (1, -P u)) s := by
      have hc :=
        (hFd_u.hasFDerivAt.comp s ((hasFDerivAt_id s).prodMk hw_deriv.hasFDerivAt)).hasDerivAt
      simpa only [Function.comp_def, id_eq, w, hΦ_inv s hs u hu, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hc
    have h0_eq := hcomp_d.unique h0_at
    rw [show (1, -P u) = ((1 : ℝ), (0 : E × E)) - ((0 : ℝ), P u) by ext <;> simp, map_sub,
      fderiv_uncurry_flow_fst hI_open hU hΦ_smooth hΦ_ode hs hu,
      show fderiv ℝ F (s, u) (0, P u) = fderiv ℝ (Φ s) u (P u) from by
        rw [fderiv_flow_eq_uncurry hI_open hU hΦ_smooth hs hu]; rfl, sub_eq_zero] at h0_eq
    exact h0_eq.symm
  have hΦs_2 : ContDiffAt ℝ 2 (Φ s) z := contDiffAt_flow_slice hI_open hU hΦ_smooth hs hz
  have hlhs_d : HasFDerivAt (fun u ↦ fderiv ℝ (Φ s) u (P u))
      ((fderiv ℝ (Φ s) z).comp (fderiv ℝ P z) +
        (fderiv ℝ (fderiv ℝ (Φ s)) z).flip (P z)) z :=
    ((hΦs_2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.clm_apply
      (hP_diff.differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  have hrhs_d : HasFDerivAt (fun u ↦ P (Φ s u))
      ((fderiv ℝ P (Φ s z)).comp (fderiv ℝ (Φ s) z)) z :=
    (hP_diff.differentiableAt (hU.mem_nhds (hΦ_maps s hs hz))).hasFDerivAt.comp z
      (hΦs_2.differentiableAt two_ne_zero).hasFDerivAt
  have hev_inv : (fun u ↦ fderiv ℝ (Φ s) u (P u)) =ᶠ[𝓝 z] fun u ↦ P (Φ s u) := by
    filter_upwards [hU.mem_nhds hz] with u hu using hinv_vec u hu
  have hdiff_id : fderiv ℝ (fderiv ℝ (Φ s)) z (X z) (P z) + fderiv ℝ (Φ s) z (fderiv ℝ P z (X z)) =
      fderiv ℝ P (Φ s z) (fderiv ℝ (Φ s) z (X z)) := by
    have h1 := congr_arg (fun T : (E × E) →L[ℝ] (E × E) ↦ T (X z))
      (hlhs_d.fderiv.symm.trans (hev_inv.fderiv_eq.trans hrhs_d.fderiv))
    simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      add_comm] using h1
  have hsymm_Φs : fderiv ℝ (fderiv ℝ (Φ s)) z (X z) (P z) =
      fderiv ℝ (fderiv ℝ (Φ s)) z (P z) (X z) :=
    (hΦs_2.isSymmSndFDerivAt (by simp)).eq (X z) (P z)
  have hcalc : fderiv ℝ G (s, z) (1, -P z) (X z) + G (s, z) (fderiv ℝ X z (-P z)) =
      fderiv ℝ (Φ s) z (VectorField.lieBracket ℝ X P z) := by
    rw [show (1, -P z) = ((1 : ℝ), (0 : E × E)) - ((0 : ℝ), P z) by ext <;> simp, map_sub,
      sub_apply, h10, h0P, hG_sz, map_neg, map_neg, VectorField.lieBracket, map_sub, ← hsymm_Φs,
      ← hdiff_id]
    abel
  rw [hcalc] at hGγ_deriv
  exact hGγ_deriv.congr_of_eventuallyEq hev_τ

/-- Pushforward invariance of `constraintOneForm L`, `IsEnergySolutionOn`, and
`IsVertNullNormalizerOn` along a symmetry flow `Φ` (using Lemma 6, `\label{X_EL}`). -/
theorem constraintOneForm_pushforward_flow [FiniteDimensional ℝ E]
    {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U)
    (hrank : ∀ u ∈ U, ∀ᶠ x in 𝓝 u, Module.finrank ℝ (hessianKer L x) =
      Module.finrank ℝ (hessianKer L u))
    {I_s : Set ℝ} (hI_open : IsOpen I_s) (hI_conv : Convex ℝ I_s) (hI_zero : (0 : ℝ) ∈ I_s)
    (hI_symm : ∀ s ∈ I_s, -s ∈ I_s) {Φ : ℝ → E × E → E × E} {P X_EL : E × E → E × E}
    (hΦ_zero : ∀ y ∈ U, Φ 0 y = y) (hΦ_maps : ∀ s ∈ I_s, MapsTo (Φ s) U U)
    (hΦ_inv : ∀ s ∈ I_s, ∀ y ∈ U, Φ (-s) (Φ s y) = y)
    (hΦ_smooth : ContDiffOn ℝ 3 (Function.uncurry Φ) (I_s ×ˢ U))
    (hΦ_ode : ∀ s ∈ I_s, ∀ y ∈ U, HasDerivAt (fun τ ↦ Φ τ y) (P (Φ s y)) s)
    (hP_smooth : ContDiffOn ℝ 2 P U) (hP_bar : IsOmegaLBarKerSectionOn L U P)
    (hX_smooth : ContDiffOn ℝ 2 X_EL U) (hX_sol : IsEnergySolutionOn L U X_EL)
    (hX_norm : IsVertNullNormalizerOn L U X_EL)
    (hdβ : ∀ u ∈ U, ∀ Y : E × E, extDeriv (constraintOneForm L X_EL) u ![P u, Y] = 0)
    {s : ℝ} (hs : s ∈ I_s) :
    let Y_s : E × E → E × E := fun y ↦ fderiv ℝ (Φ s) (Φ (-s) y) (X_EL (Φ (-s) y))
    ContDiffOn ℝ 2 Y_s U ∧
      (∀ y ∈ U, Y_s y - X_EL y ∈ omegaLKer L y) ∧
      (∀ y ∈ U, constraintOneForm L Y_s y = constraintOneForm L X_EL y) ∧
      IsEnergySolutionOn L U Y_s ∧
      IsVertNullNormalizerOn L U Y_s := by
  intro Y_s
  have hΦ2 : ContDiffOn ℝ 2 (Function.uncurry Φ) (I_s ×ˢ U) := hΦ_smooth.of_le (by norm_num)
  have hP1 : ContDiffOn ℝ 1 P U := hP_smooth.of_le (by norm_num)
  have hP_diff : DifferentiableOn ℝ P U := hP_smooth.differentiableOn two_ne_zero
  have hX_diff : DifferentiableOn ℝ X_EL U := hX_smooth.differentiableOn two_ne_zero
  have hs' : -s ∈ I_s := hI_symm s hs
  have hYs_smooth : ContDiffOn ℝ 2 Y_s U := fun y hy ↦ by
    have hz : Φ (-s) y ∈ U := hΦ_maps (-s) hs' hy
    have hΦneg_at : ContDiffAt ℝ 2 (Φ (-s)) y :=
      (contDiffAt_flow_slice hI_open hU hΦ_smooth hs' hy).of_le (by norm_num)
    have hdΦs_at : ContDiffAt ℝ 2 (fderiv ℝ (Φ s)) (Φ (-s) y) :=
      (contDiffAt_flow_slice hI_open hU hΦ_smooth hs hz).fderiv_right (m := 2) (by norm_num)
    exact ((hdΦs_at.comp y hΦneg_at).clm_apply
      ((hX_smooth.contDiffAt (hU.mem_nhds hz)).comp y hΦneg_at)).contDiffWithinAt
  have hbr_bar : IsOmegaLBarKerSectionOn L U (VectorField.lieBracket ℝ X_EL P) :=
    lieBracket_isOmegaLBarKerSectionOn_of_symmetry hU hL hrank hX_smooth hP_smooth hX_norm hP_bar
      hdβ
  have hbr_diff : DifferentiableOn ℝ (VectorField.lieBracket ℝ X_EL P) U := fun u hu ↦
    (((hX_smooth.contDiffAt (hU.mem_nhds hu)).lieBracket_vectorField
      (hP_smooth.contDiffAt (hU.mem_nhds hu)) (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).differentiableWithinAt
  have hdiff_ker : ∀ y ∈ U, Y_s y - X_EL y ∈ omegaLKer L y := fun y hy ↦ by
    let g : ℝ → StrongDual ℝ (E × E) := fun τ ↦
      omegaLFlat L y (fderiv ℝ (Φ τ) (Φ (-τ) y) (X_EL (Φ (-τ) y)))
    have hg_deriv : ∀ τ ∈ I_s, HasDerivAt g 0 τ := fun τ hτ ↦ by
      have hds := hasDerivAt_pushforward_flow hI_open hI_symm hU hΦ_maps hΦ_inv hΦ2 hΦ_ode
        hP_diff hX_diff hτ hy
      have hd_flat := (omegaLFlat L y).hasFDerivAt.comp_hasDerivAt τ hds
      have hbr_push_bar := isOmegaLBarKerSectionOn_pushforward_flow hU hL hrank hI_open hI_conv
        hI_zero hI_symm hΦ_zero hΦ_maps hΦ_inv hΦ2 hΦ_ode hP1 hP_bar hbr_diff hbr_bar hτ
      have hker0 : omegaLFlat L y
          (fderiv ℝ (Φ τ) (Φ (-τ) y) (VectorField.lieBracket ℝ X_EL P (Φ (-τ) y))) = 0 :=
        mem_omegaLKer_iff_flat.mp ((isOmegaLBarKerSectionOn_iff.mp hbr_push_bar).2.2.1 y hy)
      simpa only [g, ContinuousLinearMap.coe_id', Function.comp_def, hker0] using hd_flat
    have hconst : g s = g 0 :=
      hI_open.is_const_of_deriv_eq_zero hI_conv.isPreconnected
        (fun τ hτ ↦ (hg_deriv τ hτ).differentiableAt.differentiableWithinAt)
        (fun τ hτ ↦ (hg_deriv τ hτ).deriv) hs hI_zero
    have hg0 : g 0 = omegaLFlat L y (X_EL y) := by
      dsimp only [g]
      rw [neg_zero, hΦ_zero y hy, fderiv_flow_zero_eq_id hU hΦ_zero hy,
        ContinuousLinearMap.id_apply]
    refine mem_omegaLKer_iff_flat.mpr ?_
    rw [map_sub, show omegaLFlat L y (Y_s y) = g s from rfl, hconst, hg0, sub_self]
  have hβ_eq : ∀ y ∈ U, constraintOneForm L Y_s y = constraintOneForm L X_EL y := fun y hy ↦ by
    rw [show Y_s = X_EL + (Y_s - X_EL) from funext fun w ↦ by simp]
    exact constraintOneForm_add_omegaLKer (hdiff_ker y hy)
  have hYs_sol : IsEnergySolutionOn L U Y_s := isEnergySolutionOn_iff.mpr fun u hu ↦ by
    rw [hβ_eq u (firstOrderConstraintSet_subset L U hu), isEnergySolutionOn_iff.mp hX_sol u hu]
  exact ⟨hYs_smooth, hdiff_ker, hβ_eq, hYs_sol,
    isVertNullNormalizerOn_pushforward_flow hU hL hrank hI_open hI_conv hI_zero hI_symm
      hΦ_zero hΦ_maps hΦ_inv hΦ2 hΦ_ode hP1 hP_bar hX_diff hX_norm hs⟩

/-- Reconciled Theorem 7 (unlabelled `Gr_Sym` on `O_{EL}(u₀)`): a smooth symmetry flow `Φ_s` maps
integral curves `γ` of `X_EL ∈ Sol̄` in `eulerLagrangeFlowOrbit L U I t₀ u₀` to integral curves
`t ↦ Φ s (γ t)` in `eulerLagrangeFlowOrbit L U I t₀ (Φ s u₀)`. -/
theorem flow_maps_eulerLagrangeFlowOrbit [FiniteDimensional ℝ E]
    {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U)
    (hrank : ∀ u ∈ U, ∀ᶠ x in 𝓝 u, Module.finrank ℝ (hessianKer L x) =
      Module.finrank ℝ (hessianKer L u))
    {I_s : Set ℝ} (hI_open : IsOpen I_s) (hI_conv : Convex ℝ I_s) (hI_zero : (0 : ℝ) ∈ I_s)
    (hI_symm : ∀ s ∈ I_s, -s ∈ I_s) {Φ : ℝ → E × E → E × E} {P X_EL : E × E → E × E}
    (hΦ_zero : ∀ y ∈ U, Φ 0 y = y) (hΦ_maps : ∀ s ∈ I_s, MapsTo (Φ s) U U)
    (hΦ_inv : ∀ s ∈ I_s, ∀ y ∈ U, Φ (-s) (Φ s y) = y)
    (hΦ_smooth : ContDiffOn ℝ 3 (Function.uncurry Φ) (I_s ×ˢ U))
    (hΦ_ode : ∀ s ∈ I_s, ∀ y ∈ U, HasDerivAt (fun τ ↦ Φ τ y) (P (Φ s y)) s)
    (hP_smooth : ContDiffOn ℝ 2 P U) (hP_bar : IsOmegaLBarKerSectionOn L U P)
    (hX_smooth : ContDiffOn ℝ 2 X_EL U) (hX_sol : IsEnergySolutionOn L U X_EL)
    (hX_norm : IsVertNullNormalizerOn L U X_EL)
    (hdβ : ∀ u ∈ U, ∀ Y : E × E, extDeriv (constraintOneForm L X_EL) u ![P u, Y] = 0)
    {s : ℝ} (hs : s ∈ I_s) {I : Set ℝ} {t₀ : ℝ} {u₀ : E × E} {γ : ℝ → E × E}
    (hγ_U : ∀ t ∈ I, γ t ∈ U) (hγ_t₀ : γ t₀ = u₀)
    (hγ_ode : ∀ t ∈ I, HasDerivAt γ (X_EL (γ t)) t) :
    (fun t ↦ Φ s (γ t)) ∈ eulerLagrangeFlowOrbit L U I t₀ (Φ s u₀) := by
  obtain ⟨hYs_smooth, -, -, hYs_sol, hYs_norm⟩ :=
    constraintOneForm_pushforward_flow hU hL hrank hI_open hI_conv hI_zero hI_symm hΦ_zero
      hΦ_maps hΦ_inv hΦ_smooth hΦ_ode hP_smooth hP_bar hX_smooth hX_sol hX_norm hdβ hs
  refine mem_eulerLagrangeFlowOrbit_iff.mpr ⟨fun t ht ↦ hΦ_maps s hs (hγ_U t ht),
    by simp [hγ_t₀], fun y ↦ fderiv ℝ (Φ s) (Φ (-s) y) (X_EL (Φ (-s) y)),
    hYs_smooth, hYs_sol, hYs_norm, fun t ht ↦ ?_⟩
  have hΦs_at : DifferentiableAt ℝ (Φ s) (γ t) :=
    (contDiffAt_flow_slice hI_open hU hΦ_smooth hs (hγ_U t ht)).differentiableAt (by norm_num)
  simpa only [Function.comp_def, hΦ_inv s hs (γ t) (hγ_U t ht)] using
    hΦs_at.hasFDerivAt.comp_hasDerivAt t (hγ_ode t ht)

private theorem flow_apply_eq_self_of_eq_zero {I_s : Set ℝ} (hI_open : IsOpen I_s)
    (hI_conv : Convex ℝ I_s) (hI_zero : (0 : ℝ) ∈ I_s) {U : Set (E × E)} (hU : IsOpen U)
    {Φ : ℝ → E × E → E × E} {P : E × E → E × E}
    (hΦ_zero : ∀ y ∈ U, Φ 0 y = y) (hΦ_ode : ∀ s ∈ I_s, ∀ y ∈ U, HasDerivAt (fun τ ↦ Φ τ y)
      (P (Φ s y)) s)
    (hP_smooth : ContDiffOn ℝ 1 P U) {u₀ : E × E} (hu₀ : u₀ ∈ U) (hPu₀ : P u₀ = 0)
    {s : ℝ} (hs : s ∈ I_s) :
    Φ s u₀ = u₀ := by
  have hP_cont : ContinuousAt (fderiv ℝ P) u₀ :=
    ((hP_smooth.contDiffAt (hU.mem_nhds hu₀)).fderiv_right (m := 0) (by norm_num)).continuousAt
  let K : ℝ := ‖fderiv ℝ P u₀‖ + 1
  have hK_nhds : {y ∈ U | ‖fderiv ℝ P y‖ ≤ K} ∈ 𝓝 u₀ := by
    filter_upwards [hU.mem_nhds hu₀, (continuous_norm.continuousAt.comp hP_cont).eventually
      (Iio_mem_nhds (lt_add_one _))] with y hyU hyK using ⟨hyU, hyK.le⟩
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hK_nhds
  have hP_lip : ∀ y ∈ Metric.ball u₀ r, ‖P y‖ ≤ K * ‖y - u₀‖ := fun y hy ↦ by
    have hle := (convex_ball u₀ r).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ (hP_smooth.contDiffAt (hU.mem_nhds (hr_sub hz).1)).differentiableAt one_ne_zero)
      (fun z hz ↦ (hr_sub hz).2) (Metric.mem_ball_self hr) hy
    simpa only [hPu₀, sub_zero] using hle
  let S : Set ℝ := {τ ∈ I_s | Φ τ u₀ = u₀}
  let T : Set ℝ := {τ ∈ I_s | Φ τ u₀ ≠ u₀}
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun τ₀ ⟨hτ₀, hΦτ₀⟩ ↦ by
    have hball_τ₀ : (fun τ ↦ Φ τ u₀) ⁻¹' Metric.ball u₀ r ∈ 𝓝 τ₀ :=
      (hΦ_ode τ₀ hτ₀ u₀ hu₀).continuousAt
        (Metric.isOpen_ball.mem_nhds (by simpa only [hΦτ₀] using Metric.mem_ball_self hr))
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hI_open.mem_nhds hτ₀)
      hball_τ₀)
    refine mem_nhds_iff.mpr ⟨Metric.ball τ₀ δ, fun τ hτ ↦ ⟨(hδ_sub hτ).1, ?_⟩,
      Metric.isOpen_ball, Metric.mem_ball_self hδ⟩
    have hsub_seg : Set.uIcc τ₀ τ ⊆ Metric.ball τ₀ δ := by
      rcases le_total τ₀ τ with h | h
      · rw [Set.uIcc_of_le h]
        exact (convex_ball τ₀ δ).ordConnected.out (Metric.mem_ball_self hδ) hτ
      · rw [Set.uIcc_of_ge h]
        exact (convex_ball τ₀ δ).ordConnected.out hτ (Metric.mem_ball_self hδ)
    exact sub_eq_zero.mp (eq_zero_of_norm_deriv_le_mul_norm
      (fun σ hσ ↦ (hΦ_ode σ (hδ_sub (hsub_seg hσ)).1 u₀ hu₀).sub_const u₀)
      (sub_eq_zero.mpr hΦτ₀) (fun σ hσ ↦ hP_lip (Φ σ u₀) (hδ_sub (hsub_seg hσ)).2))
  have hT_open : IsOpen T := isOpen_iff_mem_nhds.mpr fun τ₀ ⟨hτ₀, hΦτ₀⟩ ↦
    Filter.inter_mem (hI_open.mem_nhds hτ₀)
      ((hΦ_ode τ₀ hτ₀ u₀ hu₀).continuousAt (isOpen_ne.mem_nhds hΦτ₀))
  by_contra hne
  classical
  rcases hI_conv.isPreconnected S T hS_open hT_open
    (fun τ hτ ↦ if h : Φ τ u₀ = u₀ then Or.inl ⟨hτ, h⟩ else Or.inr ⟨hτ, h⟩)
    ⟨0, hI_zero, hI_zero, hΦ_zero u₀ hu₀⟩ ⟨s, hs, hs, hne⟩ with ⟨_, _, ⟨_, h1⟩, ⟨_, h2⟩⟩
  exact h2 h1

/-- Fixed-initial-point specialization of `flow_maps_eulerLagrangeFlowOrbit`: when `P u₀ = 0`,
`Φ s` maps `γ` into `eulerLagrangeFlowOrbit L U I t₀ u₀`. -/
theorem flow_preserves_eulerLagrangeFlowOrbit_of_eq_zero [FiniteDimensional ℝ E]
    {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U)
    (hrank : ∀ u ∈ U, ∀ᶠ x in 𝓝 u, Module.finrank ℝ (hessianKer L x) =
      Module.finrank ℝ (hessianKer L u))
    {I_s : Set ℝ} (hI_open : IsOpen I_s) (hI_conv : Convex ℝ I_s) (hI_zero : (0 : ℝ) ∈ I_s)
    (hI_symm : ∀ s ∈ I_s, -s ∈ I_s) {Φ : ℝ → E × E → E × E} {P X_EL : E × E → E × E}
    (hΦ_zero : ∀ y ∈ U, Φ 0 y = y) (hΦ_maps : ∀ s ∈ I_s, MapsTo (Φ s) U U)
    (hΦ_inv : ∀ s ∈ I_s, ∀ y ∈ U, Φ (-s) (Φ s y) = y)
    (hΦ_smooth : ContDiffOn ℝ 3 (Function.uncurry Φ) (I_s ×ˢ U))
    (hΦ_ode : ∀ s ∈ I_s, ∀ y ∈ U, HasDerivAt (fun τ ↦ Φ τ y) (P (Φ s y)) s)
    (hP_smooth : ContDiffOn ℝ 2 P U) (hP_bar : IsOmegaLBarKerSectionOn L U P)
    (hX_smooth : ContDiffOn ℝ 2 X_EL U) (hX_sol : IsEnergySolutionOn L U X_EL)
    (hX_norm : IsVertNullNormalizerOn L U X_EL)
    (hdβ : ∀ u ∈ U, ∀ Y : E × E, extDeriv (constraintOneForm L X_EL) u ![P u, Y] = 0)
    {s : ℝ} (hs : s ∈ I_s) {I : Set ℝ} {t₀ : ℝ} {u₀ : E × E} (hu₀ : u₀ ∈ U)
    (hPu₀ : P u₀ = 0) {γ : ℝ → E × E} (hγ_U : ∀ t ∈ I, γ t ∈ U) (hγ_t₀ : γ t₀ = u₀)
    (hγ_ode : ∀ t ∈ I, HasDerivAt γ (X_EL (γ t)) t) :
    (fun t ↦ Φ s (γ t)) ∈ eulerLagrangeFlowOrbit L U I t₀ u₀ := by
  rw [← flow_apply_eq_self_of_eq_zero hI_open hI_conv hI_zero hU hΦ_zero hΦ_ode
    (hP_smooth.of_le (by norm_num)) hu₀ hPu₀ hs]
  exact flow_maps_eulerLagrangeFlowOrbit hU hL hrank hI_open hI_conv hI_zero hI_symm hΦ_zero
    hΦ_maps hΦ_inv hΦ_smooth hΦ_ode hP_smooth hP_bar hX_smooth hX_sol hX_norm hdβ hs hγ_U hγ_t₀
    hγ_ode

end SymmetryFlowInvariance

/-! ### 2. Local SOLVF-to-SOELVF lift existence (`exists_local_solvf_lift`) -/

section LocalSolvfLift
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem horiz_decomp_of_span_omegaLKer {N₀ : ℕ} {L : E × E → ℝ} {u : E × E}
    {P G : Fin N₀ → E × E} (hG : ∀ m, (G m).1 = 0)
    (hspan : omegaLKer L u ≤ Submodule.span ℝ (Set.range P ∪ Set.range G))
    {Θ : Fin N₀ → StrongDual ℝ E} (hΘ : ∀ m k : Fin N₀, Θ m (P k).1 = if m = k then 1 else 0)
    {K : E × E} (hK : K ∈ omegaLKer L u) :
    K.1 = ∑ m : Fin N₀, (Θ m K.1) • (P m).1 := by
  have hfst : K.1 ∈ Submodule.span ℝ (Set.range fun m : Fin N₀ ↦ (P m).1) := by
    have hmap : K.1 ∈ Submodule.map (LinearMap.fst ℝ E E)
        (Submodule.span ℝ (Set.range P ∪ Set.range G)) := ⟨K, hspan hK, rfl⟩
    rw [Submodule.map_span, Set.image_union, ← Set.range_comp, ← Set.range_comp] at hmap
    refine Submodule.span_le.mpr ?_ hmap
    rintro _ (⟨m, rfl⟩ | ⟨m, rfl⟩)
    · exact Submodule.subset_span ⟨m, rfl⟩
    · simp only [Function.comp_apply, LinearMap.fst_apply, hG m]; exact Submodule.zero_mem _
  rw [Submodule.mem_span_range_iff_exists_fun] at hfst
  rcases hfst with ⟨c, hc⟩
  have hcm (m : Fin N₀) : Θ m K.1 = c m := by rw [← hc, map_sum]; simp [map_smul, hΘ m]
  simp_rw [hcm]
  exact hc.symm

/-- Local SOLVF-to-SOELVF lift existence (repaired Eq. (65)): under constant Hessian
nullity `N₀` and `reducedForceBilin L = 0`, any `C^2` energy solution `X_L` satisfying
`[X_L, G] ∈ omegaLKer L` on `U` lifts on an open neighborhood `U₀ ⊆ U` of `u₀` to a `C^2` vector
field `X̄_L = X_L + ∑ m, f m • P m` solving the Cauchy PDE
`fderiv ℝ (f m) u (G n u) = Θ m u (VectorField.lieBracket ℝ X_L (G n) u).1` and belonging to
`Sol̄` (`IsEnergySolutionOn`, `IsVertNullNormalizerOn`, `IsEulerLagrangeEnergySolutionOn`). -/
theorem exists_local_solvf_lift [FiniteDimensional ℝ E]
    {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ L U)
    {N₀ : ℕ} (hrank : ∀ u ∈ U, Module.finrank ℝ (hessianKer L u) = N₀)
    (hF : ∀ u ∈ U, reducedForceBilin L u = 0) {u₀ : E × E} (hu₀ : u₀ ∈ U)
    {X_L : E × E → E × E} (hXL_smooth : ContDiffOn ℝ 2 X_L U)
    (hXL_sol : IsEnergySolutionOn L U X_L)
    (hXL_ker : ∀ G : E × E → E × E, DifferentiableOn ℝ G U → IsVertNullSectionOn L U G →
      ∀ u ∈ U, VectorField.lieBracket ℝ X_L G u ∈ omegaLKer L u) :
    ∃ (U₀ : Set (E × E)) (P G : Fin N₀ → E × E → E × E)
      (Θ : Fin N₀ → E × E → StrongDual ℝ E) (f : Fin N₀ → E × E → ℝ),
      let Xbar_L := X_L + fun x ↦ ∑ m : Fin N₀, f m x • P m x
      IsOpen U₀ ∧ u₀ ∈ U₀ ∧ U₀ ⊆ U ∧
      (∀ m, ContDiffOn ℝ ∞ (P m) U₀) ∧ (∀ n, ContDiffOn ℝ ∞ (G n) U₀) ∧
      (∀ m, IsOmegaLBarKerSectionOn L U₀ (P m)) ∧ (∀ n, IsVertNullSectionOn L U₀ (G n)) ∧
      (∀ u ∈ U₀, LinearIndependent ℝ (Sum.elim (fun m ↦ P m u) (fun n ↦ G n u))) ∧
      (∀ u ∈ U₀, Submodule.span ℝ (Set.range (Sum.elim (fun m ↦ P m u) (fun n ↦ G n u))) =
        omegaLKer L u) ∧
      (∀ m, ContDiffOn ℝ ∞ (Θ m) U₀) ∧
      (∀ u ∈ U₀, ∀ m k : Fin N₀, Θ m u (P k u).1 = if m = k then 1 else 0) ∧
      (∀ m, ContDiffOn ℝ 2 (f m) U₀) ∧
      (∀ u ∈ U₀, ∀ m n : Fin N₀,
        fderiv ℝ (f m) u (G n u) = Θ m u (VectorField.lieBracket ℝ X_L (G n) u).1) ∧
      ContDiffOn ℝ 2 Xbar_L U₀ ∧
      IsEnergySolutionOn L U₀ Xbar_L ∧
      IsVertNullNormalizerOn L U₀ Xbar_L ∧
      IsEulerLagrangeEnergySolutionOn L U₀ Xbar_L := by
  obtain ⟨U₁, P, G, hU₁_open, hu₀_U₁, hU₁_U, hP_smooth, hG_smooth, hP_bar, hG_sec, hPG_li,
      hPG_span, -⟩ := exists_local_basis_omegaLBarKer hU hL hrank hF hu₀
  obtain ⟨W, _, projK₀, r, e, -, -, -, -, -, hr, he_coe, hu₀_src, he_src_U₁, he_target,
      he_symm_smooth, -, hfiber_null, -, -, hV_base_open, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
    exists_local_chart_pkg hU₁_open (hL.mono hU₁_U) (fun u hu ↦ hrank u (hU₁_U hu)) hu₀_U₁
  let Φ := adaptedLegendreMap L W projK₀
  have he_app (x : E × E) : e x = Φ x := congr_fun he_coe x
  let b₀ := (Φ u₀).1
  let ξ₀ := (Φ u₀).2
  let V_base := Metric.ball b₀ r
  let V_fiber := Metric.ball ξ₀ r
  have hslice_maps : MapsTo (fun b : E × StrongDual ℝ W ↦ (b, ξ₀)) V_base e.target :=
    fun b hb ↦ by rw [he_target]; exact ⟨hb, Metric.mem_ball_self hr⟩
  let σ₀ : E × StrongDual ℝ W → E × E := fun b ↦ e.symm (b, ξ₀)
  have hσ₀_smooth : ContDiffOn ℝ ∞ σ₀ V_base :=
    he_symm_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn hslice_maps
  have hσ₀_maps : MapsTo σ₀ V_base e.source := fun _ hb ↦ e.map_target (hslice_maps hb)
  have hPfst_const : ∀ k : Fin N₀, ∀ u ∈ e.source, (P k u).1 = (P k (σ₀ (Φ u).1)).1 := by
    intro k u hu
    have hΦu_tgt : Φ u ∈ V_base ×ˢ V_fiber := by rw [← he_target, ← he_app]; exact e.map_source hu
    have hsub : ∀ ξ ∈ V_fiber, ((Φ u).1, ξ) ∈ e.target := fun ξ hξ ↦ by
      rw [he_target]; exact ⟨hΦu_tgt.1, hξ⟩
    have hφ_diff : ∀ ξ ∈ V_fiber,
        DifferentiableAt ℝ (fun x ↦ (P k x).1) (e.symm ((Φ u).1, ξ)) := fun ξ hξ ↦
      ((hP_smooth k).contDiffAt (hU₁_open.mem_nhds (he_src_U₁ (e.map_target
        (hsub ξ hξ))))).differentiableAt (by simp) |>.fst
    have h0 : ∀ ξ ∈ V_fiber, ∀ δξ : hessianKer L u₀,
        fderiv ℝ (fun x ↦ (P k x).1) (e.symm ((Φ u).1, ξ))
          (fderiv ℝ e.symm ((Φ u).1, ξ) (0, δξ)) = 0 := fun ξ hξ δξ ↦ by
      let y := e.symm ((Φ u).1, ξ)
      have hy_U₁ : y ∈ U₁ := he_src_U₁ (e.map_target (hsub ξ hξ))
      have hy_U : y ∈ U := hU₁_U hy_U₁
      have hrank_y : ∀ᶠ z in 𝓝 y, Module.finrank ℝ (hessianKer L z) =
          Module.finrank ℝ (hessianKer L y) := by
        filter_upwards [hU₁_open.mem_nhds hy_U₁] with z hz
        exact (hrank z (hU₁_U hz)).trans (hrank y hy_U).symm
      obtain ⟨H, hH_diff, hH_sec, hHy⟩ := exists_differentiableOn_vertNullSection_apply_eq
        hU₁_open ((hL.of_le (by norm_num)).mono hU₁_U) hy_U₁ hrank_y
        (hfiber_null (Φ u).1 hΦu_tgt.1 ξ hξ δξ)
      have hPk_d : DifferentiableAt ℝ (P k) y :=
        ((hP_smooth k).contDiffAt (hU₁_open.mem_nhds hy_U₁)).differentiableAt (by simp)
      rw [← hHy, ← fst_lieBracket_of_vert hU₁_open hy_U₁
        (hH_diff.differentiableAt (hU₁_open.mem_nhds hy_U₁)) hPk_d
        (fun z hz ↦ (mem_vertNullSubspace_iff.mp (isVertNullSectionOn_iff.mp hH_sec z hz)).1)]
      exact mem_vertSubspace_iff.mp
        ((isOmegaLBarKerSectionOn_iff.mp (hP_bar k)).2.2.2 H hH_diff hH_sec y hy_U₁)
    have hconst := eq_on_ball_of_fderiv_symm_slice_eq_zero he_symm_smooth hsub hφ_diff h0
      hΦu_tgt.2 (Metric.mem_ball_self hr)
    have hu_eq : e.symm ((Φ u).1, (Φ u).2) = u := by
      rw [Prod.eta (Φ u), ← he_app]; exact e.left_inv hu
    rwa [hu_eq] at hconst
  let v₀ : Fin N₀ → E := fun k ↦ (P k (σ₀ b₀)).1
  have hσ₀_b₀ : σ₀ b₀ = u₀ := by
    change e.symm ((Φ u₀).1, (Φ u₀).2) = u₀
    rw [Prod.eta, ← he_app]; exact e.left_inv hu₀_src
  have hli_v₀ : LinearIndependent ℝ v₀ := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
    let Z : E × E := ∑ k : Fin N₀, c k • P k u₀
    have hZ1 : Z.1 = 0 := by
      change (LinearMap.fst ℝ E E) (∑ k : Fin N₀, c k • P k u₀) = 0
      rw [map_sum]
      simpa only [LinearMap.fst_apply, Prod.smul_fst, v₀, hσ₀_b₀] using hc
    have hL2₀ : ContDiffAt ℝ 2 L u₀ := (hL.contDiffAt (hU.mem_nhds hu₀)).of_le (by norm_num)
    have hZ_ker : Z ∈ omegaLKer L u₀ := Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ ((isOmegaLBarKerSectionOn_iff.mp (hP_bar k)).2.2.1 u₀ hu₀_U₁)
    have hZ_vert : Z ∈ vertNullSubspace L u₀ :=
      (mem_vertSubspace_iff_mem_vertNullSubspace_of_mem_omegaLKer hL2₀ hZ_ker).mp
        (mem_vertSubspace_iff.mpr hZ1)
    have hspan_G : Submodule.span ℝ (Set.range fun n : Fin N₀ ↦ G n u₀) =
        vertNullSubspace L u₀ := by
      refine Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun n ↦
          isVertNullSectionOn_iff.mp (hG_sec n) u₀ hu₀_U₁)) ?_
      have hG_li : LinearIndependent ℝ (fun n : Fin N₀ ↦ G n u₀) :=
        (hPG_li u₀ hu₀_U₁).comp Sum.inr Sum.inr_injective
      rw [finrank_span_eq_card hG_li, Fintype.card_fin, finrank_vertNullSubspace, hrank u₀ hu₀]
    rw [← hspan_G, Submodule.mem_span_range_iff_exists_fun] at hZ_vert
    rcases hZ_vert with ⟨d, hd⟩
    have hsum0 : ∑ i : Fin N₀ ⊕ Fin N₀,
        (Sum.elim c (-d) i) • Sum.elim (fun k ↦ P k u₀) (fun n ↦ G n u₀) i = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
      rw [← sub_eq_add_neg, sub_eq_zero]
      exact hd.symm
    exact fun k ↦ Fintype.linearIndependent_iff.mp (hPG_li u₀ hu₀_U₁) _ hsum0 (Sum.inl k)
  let S_v₀ : Submodule ℝ E := Submodule.span ℝ (Set.range v₀)
  let bS : Module.Basis (Fin N₀) ℝ S_v₀ := Module.Basis.span hli_v₀
  obtain ⟨C_v₀, hC_v₀⟩ := Submodule.exists_isCompl S_v₀
  let α₀ : Fin N₀ → StrongDual ℝ E := fun m ↦
    (bS.coord m).toContinuousLinearMap.comp (S_v₀.projectionOnto C_v₀ hC_v₀).toContinuousLinearMap
  have hα₀_spec (m k : Fin N₀) : α₀ m (v₀ k) = if m = k then 1 else 0 := by
    have hbk : (bS k : E) = v₀ k := congr_arg Subtype.val (Module.Basis.span_apply hli_v₀ k)
    change bS.coord m (S_v₀.projectionOnto C_v₀ hC_v₀ (v₀ k)) = _
    rw [← hbk, Submodule.projectionOnto_apply_left hC_v₀ (bS k), Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
    by_cases h : k = m <;> simp [h, Ne.symm]
  let A_mat : (E × StrongDual ℝ W) → (Fin N₀ → ℝ) →L[ℝ] (Fin N₀ → ℝ) := fun b ↦
    ∑ i : Fin N₀, ∑ k : Fin N₀, (α₀ i ((P k (σ₀ b)).1)) •
      ((ContinuousLinearMap.proj k : (Fin N₀ → ℝ) →L[ℝ] ℝ).smulRight (Pi.single i (1 : ℝ)))
  have hA_b₀ : A_mat b₀ = ContinuousLinearMap.id ℝ (Fin N₀ → ℝ) := by
    ext c j
    simp only [A_mat, FunLike.coe_sum, Finset.sum_apply, smul_apply, smulRight_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.id_apply,
      show (P _ (σ₀ b₀)).1 = v₀ _ from rfl, hα₀_spec, Pi.smul_apply, smul_eq_mul, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  have hA_smooth : ContDiffOn ℝ ∞ A_mat V_base :=
    ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun k _ ↦
      ((α₀ i).contDiff.comp_contDiffOn ((contDiff_fst.comp_contDiffOn
        ((hP_smooth k).mono he_src_U₁)).comp hσ₀_smooth hσ₀_maps)).smul contDiffOn_const
  let e_id : (Fin N₀ → ℝ) ≃L[ℝ] (Fin N₀ → ℝ) := ContinuousLinearEquiv.refl ℝ (Fin N₀ → ℝ)
  have he_id : (e_id : (Fin N₀ → ℝ) →L[ℝ] (Fin N₀ → ℝ)) = ContinuousLinearMap.id ℝ (Fin N₀ → ℝ) :=
    rfl
  have heq_nhds : A_mat ⁻¹' Set.range ContinuousLinearEquiv.toContinuousLinearMap ∈ 𝓝 b₀ :=
    (hA_smooth.contDiffAt (hV_base_open.mem_nhds (Metric.mem_ball_self hr))).continuousAt
      (by rw [hA_b₀, ← he_id]; exact e_id.nhds)
  let V₀ : Set (E × StrongDual ℝ W) :=
    interior (V_base ∩ A_mat ⁻¹' Set.range ContinuousLinearEquiv.toContinuousLinearMap)
  have hV₀_open : IsOpen V₀ := isOpen_interior
  have hb₀_V₀ : b₀ ∈ V₀ := mem_interior_iff_mem_nhds.mpr
    (Filter.inter_mem (hV_base_open.mem_nhds (Metric.mem_ball_self hr)) heq_nhds)
  have hV₀_base : V₀ ⊆ V_base := fun b hb ↦ (interior_subset hb).1
  have hV₀_inv : ∀ b ∈ V₀,
      ∃ e_b : (Fin N₀ → ℝ) ≃L[ℝ] (Fin N₀ → ℝ), (e_b : _ →L[ℝ] _) = A_mat b :=
    fun b hb ↦ (interior_subset hb).2
  let Θ_base : Fin N₀ → (E × StrongDual ℝ W) → StrongDual ℝ E := fun m b ↦
    ∑ i : Fin N₀, ((A_mat b).inverse (Pi.single i 1) m) • α₀ i
  have hΘ_base_smooth : ∀ m : Fin N₀, ContDiffOn ℝ ∞ (Θ_base m) V₀ := fun m b hb ↦ by
    rcases hV₀_inv b hb with ⟨e_b, heb⟩
    have hinv_at : ContDiffAt ℝ ∞ (fun x ↦ (A_mat x).inverse) b :=
      (heb ▸ contDiffAt_map_inverse e_b).comp b
        (hA_smooth.contDiffAt (hV_base_open.mem_nhds (hV₀_base hb)))
    refine ContDiffWithinAt.sum fun i _ ↦ ?_
    let eval_im : ((Fin N₀ → ℝ) →L[ℝ] (Fin N₀ → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj m).comp (ContinuousLinearMap.apply ℝ (Fin N₀ → ℝ) (Pi.single i 1))
    exact ((eval_im.contDiff.contDiffAt.comp b hinv_at).smul contDiffAt_const).contDiffWithinAt
  have hΘ_base_spec : ∀ b ∈ V₀, ∀ m k : Fin N₀,
      Θ_base m b (P k (σ₀ b)).1 = if m = k then 1 else 0 := fun b hb m k ↦ by
    rcases hV₀_inv b hb with ⟨e_b, heb⟩
    have hA_sing : A_mat b (Pi.single k 1) =
        ∑ i : Fin N₀, α₀ i ((P k (σ₀ b)).1) • Pi.single i (1 : ℝ) := by
      simp only [A_mat, FunLike.coe_sum, Finset.sum_apply, smul_apply, smulRight_apply,
        ContinuousLinearMap.proj_apply, Pi.single_apply, ite_smul, one_smul, zero_smul,
        smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hinv_id : (A_mat b).inverse (A_mat b (Pi.single k 1)) = Pi.single k 1 := by
      rw [← heb, ContinuousLinearMap.inverse_equiv]; exact e_b.symm_apply_apply (Pi.single k 1)
    have hm := congr_arg (fun g : Fin N₀ → ℝ ↦ g m) hinv_id
    rw [hA_sing, map_sum] at hm
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hm
    simpa only [Θ_base, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, mul_comm,
      eq_comm] using hm
  let U₀ : Set (E × E) := e.source ∩ (fun u ↦ (Φ u).1) ⁻¹' V₀
  have hΦ_inf : ContDiffOn ℝ ∞ Φ U := contDiffOn_adaptedLegendreMap hU W projK₀ hL (by simp)
  have hU₀_open : IsOpen U₀ := isOpen_iff_mem_nhds.mpr fun u hu ↦ Filter.inter_mem
    (e.open_source.mem_nhds hu.1)
    (((hΦ_inf.contDiffAt (hU.mem_nhds (hU₁_U (he_src_U₁ hu.1)))).continuousAt).fst
      (hV₀_open.mem_nhds hu.2))
  have hU₀_src : U₀ ⊆ e.source := fun _ hu ↦ hu.1
  have hU₀_U₁ : U₀ ⊆ U₁ := hU₀_src.trans he_src_U₁
  have hU₀_U : U₀ ⊆ U := hU₀_U₁.trans hU₁_U
  let Θ : Fin N₀ → E × E → StrongDual ℝ E := fun m u ↦ Θ_base m (Φ u).1
  let f : Fin N₀ → E × E → ℝ := fun m u ↦ -Θ m u (X_L u).1
  have hΘ_smooth : ∀ m : Fin N₀, ContDiffOn ℝ ∞ (Θ m) U₀ := fun m ↦
    (hΘ_base_smooth m).comp (contDiff_fst.comp_contDiffOn (hΦ_inf.mono hU₀_U)) fun _ hu ↦ hu.2
  have hf_smooth : ∀ m : Fin N₀, ContDiffOn ℝ 2 (f m) U₀ := fun m ↦
    (((hΘ_smooth m).of_le (by simp)).clm_apply (contDiff_fst.comp_contDiffOn
      (hXL_smooth.mono hU₀_U))).neg
  have hΘ_spec : ∀ u ∈ U₀, ∀ m k : Fin N₀, Θ m u (P k u).1 = if m = k then 1 else 0 :=
    fun u hu m k ↦ by
      dsimp only [Θ]; rw [hPfst_const k u (hU₀_src hu)]; exact hΘ_base_spec (Φ u).1 hu.2 m k
  have hf_pde : ∀ (G' : E × E → E × E), DifferentiableOn ℝ G' U₀ →
      IsVertNullSectionOn L U₀ G' → ∀ u ∈ U₀, ∀ m : Fin N₀,
      fderiv ℝ (f m) u (G' u) = Θ m u (VectorField.lieBracket ℝ X_L G' u).1 := by
    intro G' hG'_diff hG'_sec u hu m
    have hnhds : U₀ ∈ 𝓝 u := hU₀_open.mem_nhds hu
    have huU : u ∈ U := hU₀_U hu
    have hL2 : ContDiffAt ℝ 2 L u := (hL.contDiffAt (hU.mem_nhds huU)).of_le (by norm_num)
    have hΦ1_G' : fderiv ℝ (fun x ↦ (Φ x).1) u (G' u) = 0 := by
      have heq : (fun x ↦ (Φ x).1) = cotangentRestrictCLM W ∘ linearLegendreMap L :=
        funext fun x ↦ by simp [Φ, adaptedLegendreMap_apply]
      have hFL_d := (hasFDerivAt_linearLegendreMap hL2).differentiableAt
      have hcomp := ((cotangentRestrictCLM W).hasFDerivAt.comp u hFL_d.hasFDerivAt).fderiv
      have hker : fderiv ℝ (linearLegendreMap L) u (G' u) = 0 := LinearMap.mem_ker.mp
        (by rw [ker_fderiv_linearLegendreMap hL2]; exact isVertNullSectionOn_iff.mp hG'_sec u hu)
      rw [heq, hcomp, ContinuousLinearMap.comp_apply, hker, map_zero]
    have hΘ_deriv : fderiv ℝ (Θ m) u (G' u) = 0 := by
      have hΘb_d : DifferentiableAt ℝ (Θ_base m) (Φ u).1 :=
        ((hΘ_base_smooth m).contDiffAt (hV₀_open.mem_nhds hu.2)).differentiableAt (by simp)
      have hΦ1_d : DifferentiableAt ℝ (fun x ↦ (Φ x).1) u :=
        ((hΦ_inf.contDiffAt (hU.mem_nhds huU)).differentiableAt (by simp)).fst
      change fderiv ℝ (Θ_base m ∘ fun x ↦ (Φ x).1) u (G' u) = 0
      rw [(hΘb_d.hasFDerivAt.comp u hΦ1_d.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
        hΦ1_G', map_zero]
    have hprod :=
      (((hΘ_smooth m).contDiffAt hnhds).differentiableAt (by simp)).hasFDerivAt.clm_apply
        (((hXL_smooth.contDiffAt (hU.mem_nhds huU)).differentiableAt
          two_ne_zero).fst).hasFDerivAt
    have hf_prod := hprod.neg.fderiv
    rw [show f m = -fun x ↦ Θ m x (X_L x).1 from rfl, hf_prod]
    simp only [neg_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, hΘ_deriv, zero_apply, add_zero]
    have hfst_br := fst_lieBracket_of_vert hU₀_open hu (hG'_diff.differentiableAt hnhds)
      ((hXL_smooth.contDiffAt (hU.mem_nhds huU)).differentiableAt two_ne_zero)
      (fun x hx ↦ (mem_vertNullSubspace_iff.mp (isVertNullSectionOn_iff.mp hG'_sec x hx)).1)
    rw [VectorField.lieBracket_swap, Prod.fst_neg, hfst_br, map_neg]
  let Xbar_L : E × E → E × E := X_L + fun x ↦ ∑ m : Fin N₀, f m x • P m x
  have hsum_smooth : ContDiffOn ℝ 2 (fun x ↦ ∑ m : Fin N₀, f m x • P m x) U₀ :=
    ContDiffOn.sum fun m _ ↦ (hf_smooth m).smul (((hP_smooth m).mono hU₀_U₁).of_le (by simp))
  have hXbar_smooth : ContDiffOn ℝ 2 Xbar_L U₀ := (hXL_smooth.mono hU₀_U).add hsum_smooth
  have hXbar_sol : IsEnergySolutionOn L U₀ Xbar_L := isEnergySolutionOn_iff.mpr fun u hu ↦ by
    have hu₀' : u ∈ U₀ := firstOrderConstraintSet_subset L U₀ hu
    have hK : (∑ m : Fin N₀, f m u • P m u) ∈ omegaLKer L u := Submodule.sum_mem _ fun m _ ↦
      Submodule.smul_mem _ _ ((isOmegaLBarKerSectionOn_iff.mp (hP_bar m)).2.2.1 u (hU₀_U₁ hu₀'))
    rw [constraintOneForm_add_omegaLKer hK]
    exact isEnergySolutionOn_iff.mp hXL_sol u
      (mem_firstOrderConstraintSet_iff.mpr ⟨hU₀_U hu₀', (mem_firstOrderConstraintSet_iff.mp hu).2⟩)
  have hXbar_norm : IsVertNullNormalizerOn L U₀ Xbar_L := by
    refine isVertNullNormalizerOn_iff.mpr
      ⟨hU₀_open, hXbar_smooth.differentiableOn two_ne_zero, fun G' hG'_diff hG'_sec u hu ↦ ?_⟩
    have hnhds : U₀ ∈ 𝓝 u := hU₀_open.mem_nhds hu
    have huU : u ∈ U := hU₀_U hu
    have hL2 : ContDiffAt ℝ 2 L u := (hL.contDiffAt (hU.mem_nhds huU)).of_le (by norm_num)
    obtain ⟨c, K_supp, hc_smooth, hc1, hK_closed, hK_sub, hc0⟩ :=
      exists_smooth_cutoff hU₀_open hu
    classical
    let G_ext : E × E → E × E := fun x ↦ if x ∈ U₀ then c x • G' x else 0
    have hGext_diff : Differentiable ℝ G_ext := fun x ↦ by
      by_cases hx : x ∈ U₀
      · have hev : G_ext =ᶠ[𝓝 x] fun y ↦ c y • G' y := by
          filter_upwards [hU₀_open.mem_nhds hx] with y hy; simp [G_ext, hy]
        exact hev.differentiableAt_iff.mpr ((hc_smooth.contDiffAt.differentiableAt (by simp)).smul
          (hG'_diff.differentiableAt (hU₀_open.mem_nhds hx)))
      · have hev : G_ext =ᶠ[𝓝 x] fun _ ↦ (0 : E × E) := by
          filter_upwards [hK_closed.isOpen_compl.mem_nhds (fun hm ↦ hx (hK_sub hm))] with y hy
          simp [G_ext, hc0 y hy]
        exact hev.differentiableAt_iff.mpr (differentiableAt_const 0)
    have hGext_sec : IsVertNullSectionOn L U G_ext := isVertNullSectionOn_iff.mpr fun x _ ↦ by
      by_cases hx : x ∈ U₀
      · simp only [G_ext, hx, ↓reduceIte]
        exact Submodule.smul_mem _ _ (isVertNullSectionOn_iff.mp hG'_sec x hx)
      · simp only [G_ext, hx, ↓reduceIte]; exact Submodule.zero_mem _
    have hG_eq : G' =ᶠ[𝓝 u] G_ext := by
      filter_upwards [hnhds, hc1] with y hy hcy; simp [G_ext, hy, hcy]
    have hXLG_ker : VectorField.lieBracket ℝ X_L G' u ∈ omegaLKer L u := by
      rw [(Filter.EventuallyEq.refl (𝓝 u) X_L).lieBracket_vectorField_eq hG_eq]
      exact hXL_ker G_ext hGext_diff.differentiableOn hGext_sec u huU
    have hd_sum := lieBracket_sum_smul_left (W := G') Finset.univ
      (fun m _ ↦ ((hf_smooth m).differentiableOn two_ne_zero).differentiableAt hnhds)
      (fun m _ ↦ (((hP_smooth m).mono hU₀_U₁).differentiableOn (by simp)).differentiableAt hnhds)
    have hbr_eq : VectorField.lieBracket ℝ Xbar_L G' u =
        VectorField.lieBracket ℝ X_L G' u + ∑ m : Fin N₀,
          (-(fderiv ℝ (f m) u (G' u)) • P m u + f m u • VectorField.lieBracket ℝ (P m) G' u) := by
      rw [VectorField.lieBracket_add_left
        ((hXL_smooth.differentiableOn two_ne_zero).differentiableAt (hU.mem_nhds huU)) hd_sum.1,
        hd_sum.2]
    have hPG_vert (m : Fin N₀) :
        VectorField.lieBracket ℝ (P m) G' u ∈ vertNullSubspace L u := by
      rw [VectorField.lieBracket_swap]
      exact Submodule.neg_mem _ (lieBracket_mem_vertNullSubspace_of_isOmegaLBarKerSectionOn
        hU₀_open ((hL.of_le (by norm_num)).mono hU₀_U)
        (((hP_smooth m).mono hU₀_U₁).differentiableOn (by simp))
        ((hP_bar m).mono_open hU₀_open hU₀_U₁) hG'_diff hG'_sec u hu)
    have hbr_ker : VectorField.lieBracket ℝ Xbar_L G' u ∈ omegaLKer L u := by
      rw [hbr_eq]
      exact Submodule.add_mem _ hXLG_ker (Submodule.sum_mem _ fun m _ ↦ Submodule.add_mem _
        (Submodule.smul_mem _ _ ((isOmegaLBarKerSectionOn_iff.mp (hP_bar m)).2.2.1 u (hU₀_U₁ hu)))
        (Submodule.smul_mem _ _ (vertNullSubspace_le_omegaLKer hL2 (hPG_vert m))))
    have hbr_fst : (VectorField.lieBracket ℝ Xbar_L G' u).1 = 0 := by
      have hm := congr_arg (LinearMap.fst ℝ E E) hbr_eq
      have hPG_fst (m : Fin N₀) : (VectorField.lieBracket ℝ (P m) G' u).1 = 0 :=
        (mem_vertNullSubspace_iff.mp (hPG_vert m)).1
      simp only [map_add, map_sum, LinearMap.fst_apply, neg_smul, Prod.fst_neg, Prod.smul_fst,
        hPG_fst, smul_zero, add_zero] at hm
      have hspan_u : omegaLKer L u ≤
          Submodule.span ℝ (Set.range (fun m ↦ P m u) ∪ Set.range (fun n ↦ G n u)) := by
        rw [show Set.range (fun m ↦ P m u) ∪ Set.range (fun n ↦ G n u) =
          Set.range (Sum.elim (fun m ↦ P m u) (fun n ↦ G n u)) from by ext z; simp]
        exact (hPG_span u (hU₀_U₁ hu)).ge
      have hdec := horiz_decomp_of_span_omegaLKer
        (fun n ↦ (mem_vertNullSubspace_iff.mp (isVertNullSectionOn_iff.mp (hG_sec n) u
          (hU₀_U₁ hu))).1) hspan_u (hΘ_spec u hu) hXLG_ker
      rw [hm]
      simp_rw [hf_pde G' hG'_diff hG'_sec u hu]
      rw [Finset.sum_neg_distrib, ← hdec, add_neg_cancel]
    exact (mem_vertSubspace_iff_mem_vertNullSubspace_of_mem_omegaLKer hL2 hbr_ker).mp
      (mem_vertSubspace_iff.mpr hbr_fst)
  have hXbar_el : IsEulerLagrangeEnergySolutionOn L U₀ Xbar_L :=
    isEulerLagrangeEnergySolutionOn_iff.mpr
      ⟨hU₀_open, hXbar_smooth.differentiableOn two_ne_zero, hXbar_sol,
        fun G' hG'_diff hG'_sec u hu ↦ by
          rw [VectorField.lieBracket_swap]
          exact Submodule.neg_mem _ (mem_vertSubspace_iff.mpr (mem_vertNullSubspace_iff.mp
            ((isVertNullNormalizerOn_iff.mp hXbar_norm).2.2 G' hG'_diff hG'_sec u hu)).1)⟩
  refine ⟨U₀, P, G, Θ, f, hU₀_open, ⟨hu₀_src, hb₀_V₀⟩, hU₀_U,
    fun m ↦ (hP_smooth m).mono hU₀_U₁, fun n ↦ (hG_smooth n).mono hU₀_U₁,
    fun m ↦ (hP_bar m).mono_open hU₀_open hU₀_U₁,
    fun n ↦ isVertNullSectionOn_iff.mpr fun u hu ↦ isVertNullSectionOn_iff.mp (hG_sec n) u
      (hU₀_U₁ hu),
    fun u hu ↦ hPG_li u (hU₀_U₁ hu), fun u hu ↦ hPG_span u (hU₀_U₁ hu), hΘ_smooth, hΘ_spec,
    hf_smooth, fun u hu m n ↦ hf_pde (G n)
      (((hG_smooth n).mono hU₀_U₁).differentiableOn (by simp))
      (isVertNullSectionOn_iff.mpr fun x hx ↦ isVertNullSectionOn_iff.mp (hG_sec n) x
        (hU₀_U₁ hx)) u hu m,
    hXbar_smooth, hXbar_sol, hXbar_norm, hXbar_el⟩

end LocalSolvfLift

end Papers.arxiv_2006_02614
