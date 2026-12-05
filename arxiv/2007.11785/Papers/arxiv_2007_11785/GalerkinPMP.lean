module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Honghu Liu, "Optimal
   management of harvested population at the edge of extinction", arXiv:2007.11785v1,
   https://arxiv.org/abs/2007.11785v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2007_11785.GalerkinSystem

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Order.Interval.Set.ProjIcc

/-!
# Pontryagin Maximum Principle Necessity for the Reduced Galerkin Problem

Formalizes the Pontryagin Maximum Principle (PMP) necessity and coupled two-point boundary value
problem synthesis for the finite-dimensional Galerkin optimal control problem from Section 3.2
of `arXiv:2007.11785v1`:

- First-order directional variation of the nonlinear Galerkin state trajectory and tracking cost
  functional over `admissibleCoeffControls τ T C` using `L¹`-Lipschitz Carathéodory ODE stability.
- Backward adjoint costate equation `(z*)' = g(ξ*, z*)` with terminal condition `z*(T) = 0`,
  a.e. Hamiltonian minimization and explicit feedback synthesis `Γ* = h(M z*)`, and classical
  bootstrap of the coupled two-point boundary value problem on `(τ, T)`.
- Pointwise Hamiltonian minimization and feedback characterization on `[τ, T]` for continuous
  optimal controls when `τ < T`.

## Main declarations

- `galerkin_pmp_necessity`: PMP necessity over `admissibleCoeffControls τ T C`, yielding a `C¹`
  backward costate `z*` with `z*(T) = 0`, a.e. Hamiltonian minimization and feedback synthesis
  `Γ* = h(M z*)`, and classical BVP satisfaction on `(τ, T)`.
- `galerkin_pmp_necessity_continuous`: pointwise PMP necessity on `[τ, T]` for continuous optimal
  Galerkin controls when `τ < T`.

## Source correspondence

Formalizes Section 3.2 of `arXiv:2007.11785v1`
(`KPP_optimal_control_arXiv.tex`, lines 625–745):

- eq. (3.18), eq. (3.18b), eq. (3.27),
  eq. (3.22), eq. (3.28):
  `galerkin_pmp_necessity`, `galerkin_pmp_necessity_continuous`.

-/

@[expose] public section

namespace Papers.arxiv_2007_11785

open MeasureTheory Set Filter TopologicalSpace Matrix
open scoped InnerProductSpace NNReal ENNReal Topology

/-! ### Pontryagin Maximum Principle necessity for the reduced Galerkin problem -/

section GalerkinPMPNecessity

variable {d N K : ℕ}

private noncomputable def boxProj (R₁ : ℝ) (hR₁ : 0 ≤ R₁) (ξ : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i ↦ (Set.projIcc (-R₁) R₁ (by linarith) (ξ i) : ℝ)

private lemma boxProj_eq_self {R₁ : ℝ} (hR₁ : 0 ≤ R₁) {ξ : EuclideanSpace ℝ (Fin N)}
    (hξ : ‖ξ‖ ≤ R₁) : boxProj R₁ hR₁ ξ = ξ := by
  ext i
  have hi : |ξ i| ≤ R₁ := (PiLp.norm_apply_le ξ i).trans hξ
  exact congrArg Subtype.val (Set.projIcc_of_mem (by linarith) (abs_le.mp hi))

private lemma norm_boxProj_sub_le {R₁ : ℝ} (hR₁ : 0 ≤ R₁)
    (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin N)) :
    ‖boxProj R₁ hR₁ ξ₁ - boxProj R₁ hR₁ ξ₂‖ ≤ ‖ξ₁ - ξ₂‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.sub_apply, boxProj, Real.norm_eq_abs]
  have h1 : |(Set.projIcc (-R₁) R₁ (by linarith) (ξ₁ i) : ℝ) -
      (Set.projIcc (-R₁) R₁ (by linarith) (ξ₂ i) : ℝ)| ≤ |ξ₁ i - ξ₂ i| :=
    Set.abs_projIcc_sub_projIcc (by linarith)
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

private lemma exists_lip_on_boxProj {f₀ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf₀ : ContDiff ℝ 1 f₀) {R₁ : ℝ} (hR₁ : 0 ≤ R₁) :
    ∃ L₀ : ℝ, 0 ≤ L₀ ∧ ∀ ξ₁ ξ₂ : EuclideanSpace ℝ (Fin N),
      ‖f₀ (boxProj R₁ hR₁ ξ₁) - f₀ (boxProj R₁ hR₁ ξ₂)‖ ≤ L₀ * ‖ξ₁ - ξ₂‖ := by
  let K_box : Set (EuclideanSpace ℝ (Fin N)) :=
    (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm '' Set.pi Set.univ fun _ : Fin N ↦ Icc (-R₁) R₁
  have hK_comp : IsCompact K_box :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toLinearMap.toContinuousLinearMap.continuous
  have hK_conv : Convex ℝ K_box :=
    (convex_pi fun _ _ ↦ convex_Icc (-R₁) R₁).linear_image
      (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toLinearMap
  obtain ⟨L_raw, hL_raw⟩ := hK_comp.exists_bound_of_continuousOn
    (hf₀.continuous_fderiv one_ne_zero).continuousOn
  let L₀ : ℝ := max L_raw 0
  have hL₀ : 0 ≤ L₀ := le_max_right _ _
  have hmem : ∀ ξ : EuclideanSpace ℝ (Fin N), boxProj R₁ hR₁ ξ ∈ K_box := fun ξ ↦
    ⟨fun i ↦ (Set.projIcc (-R₁) R₁ (by linarith) (ξ i) : ℝ),
      fun i _ ↦ (Set.projIcc (-R₁) R₁ (by linarith) (ξ i)).property, rfl⟩
  refine ⟨L₀, hL₀, fun ξ₁ ξ₂ ↦ ?_⟩
  have h1 := hK_conv.norm_image_sub_le_of_norm_fderiv_le (C := L₀)
    (fun x _ ↦ hf₀.differentiable one_ne_zero x)
    (fun x hx ↦ (hL_raw x hx).trans (le_max_left L_raw 0))
    (hmem ξ₂) (hmem ξ₁)
  exact h1.trans (mul_le_mul_of_nonneg_left (norm_boxProj_sub_le hR₁ ξ₁ ξ₂) hL₀)

private lemma inner_controlLaw_descent {κ : ℝ} (hκ : 0 < κ) {C : Fin K → ℝ}
    (hC : ∀ j, 0 ≤ C j) (w : EuclideanSpace ℝ (Fin K))
    {u : EuclideanSpace ℝ (Fin K)} (hu : u ∈ controlBox C) :
    ⟪κ • u + w, galerkinControlLaw κ C w - u⟫_ℝ ≤
      -κ * ‖u - galerkinControlLaw κ C w‖ ^ 2 := by
  set u_opt := galerkinControlLaw κ C w
  rw [PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have hopt_j : u_opt j = (Set.projIcc 0 (C j) (hC j) (-(w j) / κ) : ℝ) :=
    galerkinControlLaw_eq_projIcc hκ hC w j
  have hvi : 0 ≤ (u_opt j - -(w j) / κ) * (u j - u_opt j) := by
    rw [hopt_j]
    rcases le_total (-(w j) / κ) 0 with hle | hge
    · rw [Set.projIcc_of_le_left (hC j) hle]
      exact mul_nonneg (by linarith) (sub_nonneg.mpr (hu j).1)
    · rcases le_total (-(w j) / κ) (C j) with hle2 | hge2
      · rw [Set.projIcc_of_mem (hC j) ⟨hge, hle2⟩, sub_self, zero_mul]
      · rw [Set.projIcc_of_right_le (hC j) hge2]
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr (hu j).2)
  have hprod : 0 ≤ (κ * u_opt j + w j) * (u j - u_opt j) := by
    have heq : (κ * u_opt j + w j) * (u j - u_opt j) =
        κ * ((u_opt j - -(w j) / κ) * (u j - u_opt j)) := by field_simp [hκ.ne']; ring
    rw [heq]; exact mul_nonneg hκ.le hvi
  nlinarith

private lemma galerkin_cost_variational_ineq {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤)
    (lam : Fin N → ℝ) (B : Fin N → Fin N → Fin N → ℝ) (δ : ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) {ρ : ℝ → ℝ} (hρ : IsHarvestingFunc ε ρ)
    {e : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (he_meas : ∀ i, AEStronglyMeasurable (e i) (volume.restrict (Ω : Set _)))
    (he_bdd : ∃ C_e : ℝ, ∀ i, ∀ᵐ x ∂volume.restrict (Ω : Set _), ‖e i x‖ ≤ C_e)
    (M : Matrix (Fin K) (Fin N) ℝ)
    {τ T κ : ℝ} (hτT : τ ≤ T) (hκ : 0 < κ) {C : Fin K → ℝ}
    (P ξ₀ : EuclideanSpace ℝ (Fin N))
    {ξ_star : ℝ → EuclideanSpace ℝ (Fin N)} {Γ_star : ℝ → EuclideanSpace ℝ (Fin K)}
    (hΓ_star : Γ_star ∈ admissibleCoeffControls τ T C)
    (hξ_star_cont : ContinuousOn ξ_star (Icc τ T))
    (hξ_star_sol : ∀ t ∈ Icc τ T,
      ξ_star t = ξ₀ + ∫ s in τ..t, galerkinField Ω lam B δ ρ e M (ξ_star s) (Γ_star s))
    (h_opt : ∀ (Γ : ℝ → EuclideanSpace ℝ (Fin K)) (ξ : ℝ → EuclideanSpace ℝ (Fin N)),
      Γ ∈ admissibleCoeffControls τ T C → ContinuousOn ξ (Icc τ T) →
      (∀ t ∈ Icc τ T, ξ t = ξ₀ + ∫ s in τ..t, galerkinField Ω lam B δ ρ e M (ξ s) (Γ s)) →
      galerkinCoordCost τ T κ P ξ_star Γ_star ≤ galerkinCoordCost τ T κ P ξ Γ)
    {Γ : ℝ → EuclideanSpace ℝ (Fin K)} (hΓ : Γ ∈ admissibleCoeffControls τ T C) :
    let A : ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      fun t ↦ galerkinJacobian Ω lam B δ ρ e (ξ_star t)
    let v : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ galerkinControlOp M (Γ t - Γ_star t)
    ∃ η : ℝ → EuclideanSpace ℝ (Fin N),
      ContinuousOn η (Icc τ T) ∧ η τ = 0 ∧
      (∀ t ∈ Icc τ T, η t = 0 + ∫ s in τ..t, (A s (η s) + v s)) ∧
      0 ≤ (∫ t in τ..T, ⟪ξ_star t - P, η t⟫_ℝ) +
          ∫ t in τ..T, ⟪κ • Γ_star t, Γ t - Γ_star t⟫_ℝ := by
  intro A v
  let f₀ := galerkinDriftField Ω lam B δ ρ e
  have hf₀_c1 : ContDiff ℝ 1 f₀ := contDiff_galerkinDriftField hΩ lam B δ hε hρ he_meas he_bdd
  have hjac_cont : Continuous (galerkinJacobian Ω lam B δ ρ e) :=
    continuous_galerkinJacobian hΩ lam B δ hε hρ he_meas he_bdd
  have hA_cont : ContinuousOn A (Icc τ T) := hjac_cont.comp_continuousOn hξ_star_cont
  have hA_meas : AEStronglyMeasurable A (volume.restrict (Icc τ T)) :=
    hA_cont.aestronglyMeasurable measurableSet_Icc
  have hA_norm_int : IntegrableOn (fun t ↦ ‖A t‖) (Icc τ T) :=
    hA_cont.norm.integrableOn_Icc
  have hΓs_int : IntegrableOn Γ_star (Icc τ T) :=
    hΓ_star.1.integrable (μ := volume.restrict (Icc τ T)) one_le_two
  have hΓ_int : IntegrableOn Γ (Icc τ T) :=
    hΓ.1.integrable (μ := volume.restrict (Icc τ T)) one_le_two
  have hv_int : IntegrableOn v (Icc τ T) :=
    (galerkinControlOp M).integrable_comp (hΓ_int.sub hΓs_int)
  have hlin_car := ODE.isCaratheodoryLipschitzOn_linear hτT hA_meas hA_norm_int hv_int
  let η : ℝ → EuclideanSpace ℝ (Fin N) := hlin_car.forwardSol 0
  have hη_cont : ContinuousOn η (Icc τ T) := hlin_car.continuousOn_forwardSol 0
  have hη_init : η τ = 0 := hlin_car.forwardSol_initial 0
  have hη_sol : ∀ t ∈ Icc τ T, η t = 0 + ∫ s in τ..t, (A s (η s) + v s) :=
    hlin_car.forwardSol_eq_add_intervalIntegral 0
  refine ⟨η, hη_cont, hη_init, hη_sol, ?_⟩
  obtain ⟨R_raw, hR_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hξ_star_cont
  let R : ℝ := max R_raw 0
  have hR0 : 0 ≤ R := le_max_right _ _
  have hξ_bd : ∀ t ∈ Icc τ T, ‖ξ_star t‖ ≤ R := fun t ht ↦ (hR_raw t ht).trans (le_max_left _ _)
  let R₁ : ℝ := R + 1
  have hR₁0 : 0 ≤ R₁ := by dsimp only [R₁]; linarith
  obtain ⟨L₀, hL₀0, hL₀⟩ := exists_lip_on_boxProj hf₀_c1 hR₁0
  let Γ_s : ℝ → ℝ → EuclideanSpace ℝ (Fin K) := fun s t ↦ (1 - s) • Γ_star t + s • Γ t
  have hΓ_s_mem : ∀ s ∈ Icc (0 : ℝ) 1, Γ_s s ∈ admissibleCoeffControls τ T C := fun s hs ↦ by
    refine ⟨(hΓ_star.1.const_smul (1 - s)).add (hΓ.1.const_smul s), ?_⟩
    filter_upwards [hΓ_star.2, hΓ.2] with t h1 h2 j
    have hconv := convex_Icc (0 : ℝ) (C j) (h1 j) (h2 j) (sub_nonneg.mpr hs.2) hs.1
      (sub_add_cancel 1 s)
    simpa only [Γ_s, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hconv
  have hΓ_s_int : ∀ s, IntegrableOn (fun t ↦ galerkinControlOp M (Γ_s s t)) (Icc τ T) := fun s ↦
    (galerkinControlOp M).integrable_comp ((hΓs_int.smul (1 - s)).add (hΓ_int.smul s))
  have htrunc_car : ∀ s, ODE.IsCaratheodoryLipschitzOn
      (fun t ξ ↦ f₀ (boxProj R₁ hR₁0 ξ) + galerkinControlOp M (Γ_s s t)) τ T (fun _ ↦ L₀) :=
    fun s ↦
      ⟨hτT, integrableOn_const (hs := measure_Icc_lt_top.ne), Eventually.of_forall fun _ ↦ hL₀0,
        fun ξ ↦ aestronglyMeasurable_const.add (hΓ_s_int s).aestronglyMeasurable,
        (integrableOn_const (hs := measure_Icc_lt_top.ne)).add (hΓ_s_int s),
        Eventually.of_forall fun t ξ₁ ξ₂ ↦ by
          rw [add_sub_add_right_eq_sub]; exact hL₀ ξ₁ ξ₂⟩
  let ξ_s : ℝ → ℝ → EuclideanSpace ℝ (Fin N) := fun s ↦ (htrunc_car s).forwardSol ξ₀
  have hξ_star_trunc : ∀ t ∈ Icc τ T, ξ_star t = ξ₀ +
      ∫ r in τ..t, (f₀ (boxProj R₁ hR₁0 (ξ_star r)) + galerkinControlOp M (Γ_star r)) :=
    fun t ht ↦ by
      rw [hξ_star_sol t ht]; congr 1
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le ht.1] at hr
      have hrIcc : r ∈ Icc τ T := ⟨hr.1, hr.2.trans ht.2⟩
      rw [galerkinField_eq_drift_add_control,
        boxProj_eq_self hR₁0 ((hξ_bd r hrIcc).trans (by dsimp only [R₁]; linarith))]
  have hv_norm_int : IntervalIntegrable (fun r ↦ ‖v r‖) volume τ T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hτT).mpr hv_int.norm
  let C₁ : ℝ := (∫ r in τ..T, ‖v r‖) * Real.exp (L₀ * (T - τ))
  have hC₁0 : 0 ≤ C₁ := mul_nonneg
    (intervalIntegral.integral_nonneg hτT fun _ _ ↦ norm_nonneg _) (Real.exp_nonneg _)
  have hξ_s_diff : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc τ T, ‖ξ_s s t - ξ_star t‖ ≤ s * C₁ := by
    intro s hs t ht
    have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral
      (f₂ := fun r ξ ↦ f₀ (boxProj R₁ hR₁0 ξ) + galerkinControlOp M (Γ_star r))
      (htrunc_car s)
      ((htrunc_car s).continuousOn_forwardSol ξ₀) hξ_star_cont
      (((htrunc_car 0).integrableOn_comp hξ_star_cont).congr_fun
        (fun r _ ↦ by dsimp only [Γ_s]; rw [sub_zero, one_smul, zero_smul, add_zero])
        measurableSet_Icc)
      (fun r hr ↦ by
        rw [(htrunc_car s).forwardSol_initial ξ₀]
        exact (htrunc_car s).forwardSol_eq_add_intervalIntegral ξ₀ r hr)
      (fun r hr ↦ by
        have hinit := hξ_star_trunc τ (left_mem_Icc.mpr hτT)
        simp only [intervalIntegral.integral_same, add_zero] at hinit
        rw [hinit]; exact hξ_star_trunc r hr) t ht
    have hinit_star : ξ_star τ = ξ₀ := by
      simpa only [intervalIntegral.integral_same, add_zero] using
        hξ_star_sol τ (left_mem_Icc.mpr hτT)
    rw [(htrunc_car s).forwardSol_initial ξ₀, hinit_star, sub_self, norm_zero, zero_add] at hgr
    have hsub_eq : ∀ r, f₀ (boxProj R₁ hR₁0 (ξ_star r)) + galerkinControlOp M (Γ_s s r) -
        (f₀ (boxProj R₁ hR₁0 (ξ_star r)) + galerkinControlOp M (Γ_star r)) = s • v r := fun r ↦ by
      rw [add_sub_add_left_eq_sub, ← map_sub, ← map_smul]; congr 1
      dsimp only [Γ_s]; module
    simp_rw [hsub_eq, norm_smul, Real.norm_of_nonneg hs.1.le] at hgr
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hgr
    have hint_le : (∫ r in τ..t, ‖v r‖) ≤ ∫ r in τ..T, ‖v r‖ := by
      have hsub := intervalIntegral.integral_add_adjacent_intervals
        (hv_norm_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hτT ▸ ht)))
        (hv_norm_int.mono_set (uIcc_subset_uIcc (uIcc_of_le hτT ▸ ht) right_mem_uIcc))
      have hnn : 0 ≤ ∫ r in t..T, ‖v r‖ :=
        intervalIntegral.integral_nonneg ht.2 fun _ _ ↦ norm_nonneg _
      linarith
    have hexp_le : Real.exp ((t - τ) * L₀) ≤ Real.exp (L₀ * (T - τ)) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.2, hL₀0])
    calc ‖ξ_s s t - ξ_star t‖
        ≤ s * (∫ r in τ..t, ‖v r‖) * Real.exp ((t - τ) * L₀) := hgr
      _ ≤ s * (∫ r in τ..T, ‖v r‖) * Real.exp (L₀ * (T - τ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hint_le hs.1.le) hexp_le
            (Real.exp_nonneg _) (mul_nonneg hs.1.le
              (intervalIntegral.integral_nonneg hτT fun _ _ ↦ norm_nonneg _))
      _ = s * C₁ := by dsimp only [C₁]; ring
  let s₀ : ℝ := min 1 (1 / (2 * (C₁ + 1)))
  have hs₀_pos : 0 < s₀ := lt_min zero_lt_one (by positivity)
  have hs₀_le_one : s₀ ≤ 1 := min_le_left _ _
  have hξ_s_ball : ∀ s ∈ Ioc (0 : ℝ) s₀, ∀ t ∈ Icc τ T, ‖ξ_s s t‖ ≤ R₁ := fun s hs t ht ↦ by
    have hdiff := hξ_s_diff s ⟨hs.1, hs.2.trans hs₀_le_one⟩ t ht
    have hsc : s * C₁ ≤ 1 := by
      have hs_le : s ≤ 1 / (2 * (C₁ + 1)) := hs.2.trans (min_le_right _ _)
      have h1 : s * (2 * (C₁ + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hs_le
      nlinarith [hs.1, hC₁0]
    have htri := norm_le_insert' (ξ_s s t) (ξ_star t)
    dsimp only [R₁]; linarith [hξ_bd t ht]
  have hξ_s_true : ∀ s ∈ Ioc (0 : ℝ) s₀, ∀ t ∈ Icc τ T,
      ξ_s s t = ξ₀ + ∫ r in τ..t, galerkinField Ω lam B δ ρ e M (ξ_s s r) (Γ_s s r) :=
    fun s hs t ht ↦ by
      dsimp only [ξ_s]
      rw [(htrunc_car s).forwardSol_eq_add_intervalIntegral ξ₀ t ht]; congr 1
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le ht.1] at hr
      rw [galerkinField_eq_drift_add_control,
        boxProj_eq_self hR₁0 (hξ_s_ball s hs r ⟨hr.1, hr.2.trans ht.2⟩)]
  -- Uniform convergence of `q_s t = s⁻¹ • (ξ_s s t - ξ_star t)` to `η t` as `s → 0⁺`
  have hq_unif : ∀ ε' > 0, ∃ s₁ ∈ Ioc (0 : ℝ) s₀, ∀ s ∈ Ioc (0 : ℝ) s₁, ∀ t ∈ Icc τ T,
      ‖s⁻¹ • (ξ_s s t - ξ_star t) - η t‖ ≤ ε' := by
    intro ε' hε'
    obtain ⟨L_A_raw, hL_A_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_cont
    let L_A : ℝ := max L_A_raw 0
    have hL_A0 : 0 ≤ L_A := le_max_right _ _
    let denom : ℝ := (T - τ + 1) * (C₁ + 1) * Real.exp (L_A * (T - τ))
    have hdenom_pos : 0 < denom := by
      dsimp only [denom]
      have : 0 < T - τ + 1 := by linarith
      positivity
    let ε_j : ℝ := ε' / denom
    have hε_j : 0 < ε_j := div_pos hε' hdenom_pos
    have huc : UniformContinuousOn (galerkinJacobian Ω lam B δ ρ e) (Metric.closedBall 0 R₁) :=
      (isCompact_closedBall 0 R₁).uniformContinuousOn_of_continuous hjac_cont.continuousOn
    obtain ⟨δ_u, hδ_u, hδ_spec⟩ := Metric.uniformContinuousOn_iff.mp huc ε_j hε_j
    let s₁ : ℝ := min s₀ (δ_u / (2 * (C₁ + 1)))
    have hs₁_pos : 0 < s₁ := lt_min hs₀_pos (by positivity)
    refine ⟨s₁, ⟨hs₁_pos, min_le_left _ _⟩, fun s hs t ht ↦ ?_⟩
    have hs_s₀ : s ∈ Ioc (0 : ℝ) s₀ := ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
    have hsc_lt : s * C₁ < δ_u := by
      have hs_le : s ≤ δ_u / (2 * (C₁ + 1)) := hs.2.trans (min_le_right _ _)
      have h1 : s * (2 * (C₁ + 1)) ≤ δ_u := (le_div_iff₀ (by positivity)).mp hs_le
      nlinarith [hs.1, hC₁0, hδ_u]
    let q_s : ℝ → EuclideanSpace ℝ (Fin N) := fun r ↦ s⁻¹ • (ξ_s s r - ξ_star r)
    let rem_s : ℝ → EuclideanSpace ℝ (Fin N) := fun r ↦
      s⁻¹ • (f₀ (ξ_s s r) - f₀ (ξ_star r) - A r (ξ_s s r - ξ_star r))
    have hrem_bd : ∀ r ∈ Icc τ T, ‖rem_s r‖ ≤ ε_j * C₁ := fun r hr ↦ by
      let S_r : Set (EuclideanSpace ℝ (Fin N)) :=
        Metric.closedBall 0 R₁ ∩ Metric.closedBall (ξ_star r) (s * C₁)
      have hS_conv : Convex ℝ S_r :=
        (convex_closedBall _ _).inter (convex_closedBall _ _)
      have hstar_mem : ξ_star r ∈ S_r :=
        ⟨by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact (hξ_bd r hr).trans (by dsimp [R₁]; linarith),
          Metric.mem_closedBall_self (mul_nonneg hs.1.le hC₁0)⟩
      have hs_mem : ξ_s s r ∈ S_r :=
        ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hξ_s_ball s hs_s₀ r hr,
          by rw [Metric.mem_closedBall, dist_eq_norm]
             exact hξ_s_diff s ⟨hs.1, hs_s₀.2.trans hs₀_le_one⟩ r hr⟩
      let φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun x ↦ f₀ x - A r x
      have hφ_deriv : ∀ x, HasFDerivAt φ (galerkinJacobian Ω lam B δ ρ e x - A r) x := fun x ↦
        (hasFDerivAt_galerkinDriftField hΩ lam B δ hε hρ he_meas he_bdd x).sub (A r).hasFDerivAt
      have hmvt := hS_conv.norm_image_sub_le_of_norm_fderiv_le (C := ε_j)
        (fun x _ ↦ (hφ_deriv x).differentiableAt)
        (fun x hx ↦ by
          rw [(hφ_deriv x).fderiv, ← dist_eq_norm]
          have hdist : dist x (ξ_star r) < δ_u := lt_of_le_of_lt hx.2 hsc_lt
          exact (hδ_spec x hx.1 (ξ_star r) hstar_mem.1 hdist).le)
        hstar_mem hs_mem
      have hφ_sub : φ (ξ_s s r) - φ (ξ_star r) = f₀ (ξ_s s r) - f₀ (ξ_star r) -
          A r (ξ_s s r - ξ_star r) := by
        simp only [φ, map_sub]; abel
      rw [hφ_sub] at hmvt
      dsimp only [rem_s]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.1.le)]
      calc s⁻¹ * ‖f₀ (ξ_s s r) - f₀ (ξ_star r) - A r (ξ_s s r - ξ_star r)‖
          ≤ s⁻¹ * (ε_j * ‖ξ_s s r - ξ_star r‖) :=
            mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr hs.1.le)
        _ ≤ s⁻¹ * (ε_j * (s * C₁)) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hξ_s_diff s ⟨hs.1, hs_s₀.2.trans hs₀_le_one⟩ r hr) hε_j.le)
            (inv_nonneg.mpr hs.1.le)
        _ = ε_j * C₁ := by field_simp [hs.1.ne']
    have hq_cont : ContinuousOn q_s (Icc τ T) :=
      (((htrunc_car s).continuousOn_forwardSol ξ₀).sub hξ_star_cont).const_smul s⁻¹
    have hrem_cont : ContinuousOn rem_s (Icc τ T) := by
      have h1 :=
        (hf₀_c1.continuous.comp_continuousOn ((htrunc_car s).continuousOn_forwardSol ξ₀)).sub
          (hf₀_c1.continuous.comp_continuousOn hξ_star_cont)
      have h2 := hA_cont.clm_apply (((htrunc_car s).continuousOn_forwardSol ξ₀).sub hξ_star_cont)
      exact (h1.sub h2).const_smul s⁻¹
    have hq_sol : ∀ r ∈ Icc τ T, q_s r = q_s τ + ∫ u in τ..r, (A u (q_s u) + v u + rem_s u) := by
      intro r hr
      have hinit_q : q_s τ = 0 := by
        have h1 : ξ_s s τ = ξ₀ := (htrunc_car s).forwardSol_initial ξ₀
        have h2 : ξ_star τ = ξ₀ := by
          simpa only [intervalIntegral.integral_same, add_zero] using
            hξ_star_sol τ (left_mem_Icc.mpr hτT)
        simp [q_s, h1, h2]
      rw [hinit_q, zero_add]
      have hint1 : IntervalIntegrable
          (fun u ↦ galerkinField Ω lam B δ ρ e M (ξ_s s u) (Γ_s s u)) volume τ r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (((htrunc_car s).integrableOn_comp ((htrunc_car s).continuousOn_forwardSol ξ₀)).mono_set
            (Icc_subset_Icc_right hr.2) |>.congr_fun (fun u hu ↦ by
              dsimp only [f₀, ξ_s]
              rw [galerkinField_eq_drift_add_control,
                boxProj_eq_self hR₁0 (hξ_s_ball s hs_s₀ u ⟨hu.1, hu.2.trans hr.2⟩)])
            measurableSet_Icc)
      have hint2 : IntervalIntegrable
          (fun u ↦ galerkinField Ω lam B δ ρ e M (ξ_star u) (Γ_star u)) volume τ r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (((htrunc_car 0).integrableOn_comp hξ_star_cont).mono_set (Icc_subset_Icc_right hr.2)
            |>.congr_fun (fun u hu ↦ by
              dsimp only [f₀, Γ_s]
              rw [sub_zero, one_smul, zero_smul, add_zero, galerkinField_eq_drift_add_control,
                boxProj_eq_self hR₁0 ((hξ_bd u ⟨hu.1, hu.2.trans hr.2⟩).trans
                  (by dsimp [R₁]; linarith))]) measurableSet_Icc)
      dsimp only [q_s]
      rw [hξ_s_true s hs_s₀ r hr, hξ_star_sol r hr, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub hint1 hint2, ← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [galerkinField_eq_drift_add_control, galerkinField_eq_drift_add_control]
      have hctrl : galerkinControlOp M (Γ_s s u) - galerkinControlOp M (Γ_star u) = s • v u := by
        rw [← map_sub, ← map_smul]; congr 1; dsimp only [Γ_s]; module
      have hsplit : (f₀ (ξ_s s u) + galerkinControlOp M (Γ_s s u)) -
          (f₀ (ξ_star u) + galerkinControlOp M (Γ_star u)) =
          (f₀ (ξ_s s u) - f₀ (ξ_star u)) + s • v u := by rw [← hctrl]; abel
      rw [hsplit, smul_add, inv_smul_smul₀ hs.1.ne']
      dsimp only [rem_s]; rw [map_smul]; module
    have hgr2 := ODE.norm_sub_le_of_eq_add_intervalIntegral
      (f₁ := fun u y ↦ A u y + v u) (f₂ := fun u y ↦ A u y + v u + rem_s u)
      hlin_car hη_cont hq_cont
      ((hlin_car.integrableOn_comp hq_cont).add hrem_cont.integrableOn_Icc)
      (fun r hr ↦ by rw [hη_init]; exact hη_sol r hr)
      hq_sol t ht
    have hinit_q : q_s τ = 0 := by
      have h1 : ξ_s s τ = ξ₀ := (htrunc_car s).forwardSol_initial ξ₀
      have h2 : ξ_star τ = ξ₀ := by
        simpa only [intervalIntegral.integral_same, add_zero] using
          hξ_star_sol τ (left_mem_Icc.mpr hτT)
      simp [q_s, h1, h2]
    rw [hη_init, hinit_q, sub_self, norm_zero, zero_add] at hgr2
    have hrem_sub : ∀ u, A u (q_s u) + v u - (A u (q_s u) + v u + rem_s u) = -rem_s u := fun u ↦ by
      abel
    simp_rw [hrem_sub, norm_neg] at hgr2
    have hint_rem : (∫ u in τ..t, ‖rem_s u‖) ≤ (T - τ) * (ε_j * C₁) := by
      have h1 : (∫ u in τ..t, ‖rem_s u‖) ≤ ∫ _ in τ..t, (ε_j * C₁) :=
        intervalIntegral.integral_mono_on ht.1
          (hrem_cont.norm.mono (Icc_subset_Icc_right ht.2) |>.intervalIntegrable_of_Icc ht.1)
          intervalIntegrable_const fun u hu ↦ hrem_bd u ⟨hu.1, hu.2.trans ht.2⟩
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith [ht.2]) (by positivity))
    have hint_A : (∫ u in τ..t, ‖A u‖) ≤ L_A * (T - τ) := by
      have h1 : (∫ u in τ..t, ‖A u‖) ≤ ∫ _ in τ..t, L_A :=
        intervalIntegral.integral_mono_on ht.1
          (hA_cont.norm.mono (Icc_subset_Icc_right ht.2) |>.intervalIntegrable_of_Icc ht.1)
          intervalIntegrable_const fun u hu ↦
            (hL_A_raw u ⟨hu.1, hu.2.trans ht.2⟩).trans (le_max_left _ _)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      exact h1.trans (by nlinarith [ht.2, hL_A0])
    rw [norm_sub_rev]
    calc ‖η t - q_s t‖
        ≤ (∫ u in τ..t, ‖rem_s u‖) * Real.exp (∫ u in τ..t, ‖A u‖) := hgr2
      _ ≤ ((T - τ) * (ε_j * C₁)) * Real.exp (L_A * (T - τ)) :=
          mul_le_mul hint_rem (Real.exp_le_exp.mpr hint_A) (Real.exp_nonneg _) (by positivity)
      _ ≤ ((T - τ + 1) * (ε_j * (C₁ + 1))) * Real.exp (L_A * (T - τ)) := by
          gcongr <;> linarith
      _ = ε' := by dsimp only [ε_j, denom]; field_simp [hdenom_pos.ne']
  -- Differentiate the cost inequality `0 ≤ s⁻¹ * (J_N(ξ_s, Γ_s) - J_N(ξ_star, Γ_star))` as `s → 0⁺`
  have hΓs_sq : IntervalIntegrable (fun t ↦ ‖Γ_star t‖ ^ 2) volume τ T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hτT).mpr
      ((memLp_two_iff_integrable_sq_norm hΓ_star.1.aestronglyMeasurable).mp hΓ_star.1)
  have hΓd_sq : IntervalIntegrable (fun t ↦ ‖Γ t - Γ_star t‖ ^ 2) volume τ T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hτT).mpr
      ((memLp_two_iff_integrable_sq_norm (hΓ.1.sub hΓ_star.1).aestronglyMeasurable).mp
        (hΓ.1.sub hΓ_star.1))
  have hΓ_in : IntervalIntegrable (fun t ↦ ⟪κ • Γ_star t, Γ t - Γ_star t⟫_ℝ) volume τ T := by
    have hmem := hΓ_star.1.integrable_inner (𝕜 := ℝ) (hΓ.1.sub hΓ_star.1)
    have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le hτT).mpr hmem
    exact (hint.const_mul κ).congr fun t _ ↦ by
      rw [inner_smul_left, RCLike.conj_to_real, Pi.sub_apply]
  -- Show nonnegativity of the directional derivative by contradiction
  by_contra hneg
  push Not at hneg
  set I_dir := (∫ t in τ..T, ⟪ξ_star t - P, η t⟫_ℝ) +
    ∫ t in τ..T, ⟪κ • Γ_star t, Γ t - Γ_star t⟫_ℝ
  have hI_neg : I_dir < 0 := hneg
  have hneg_pos : 0 < -I_dir := neg_pos.mpr hI_neg
  have hlen_pos : 0 < T - τ + 1 := by linarith
  let M_P : ℝ := R + ‖P‖ + 1
  have hM_P : 0 < M_P := by dsimp only [M_P]; positivity
  let J_Γ : ℝ := ∫ t in τ..T, ‖Γ t - Γ_star t‖ ^ 2
  have hJ_Γ0 : 0 ≤ J_Γ := intervalIntegral.integral_nonneg hτT fun _ _ ↦ sq_nonneg _
  let ε' : ℝ := (-I_dir) / (4 * (T - τ + 1) * M_P)
  have hε' : 0 < ε' := by dsimp only [ε']; positivity
  obtain ⟨s₁, hs₁, hs₁_spec⟩ := hq_unif ε' hε'
  let B_rem : ℝ := ((T - τ) * C₁ ^ 2 + κ * J_Γ) / 2 + 1
  have hB_rem : 0 < B_rem := by
    dsimp only [B_rem]; have : 0 ≤ T - τ := sub_nonneg.mpr hτT; positivity
  let s : ℝ := min s₁ ((-I_dir) / (4 * B_rem))
  have hs_pos : 0 < s := lt_min hs₁.1 (by positivity)
  have hs_s₁ : s ∈ Ioc (0 : ℝ) s₁ := ⟨hs_pos, min_le_left _ _⟩
  have hs_s₀ : s ∈ Ioc (0 : ℝ) s₀ := ⟨hs_pos, hs_s₁.2.trans hs₁.2⟩
  have hs_le1 : s ≤ 1 := hs_s₀.2.trans hs₀_le_one
  have hcost_le := h_opt (Γ_s s) (ξ_s s) (hΓ_s_mem s ⟨hs_pos.le, hs_le1⟩)
    ((htrunc_car s).continuousOn_forwardSol ξ₀) (hξ_s_true s hs_s₀)
  let q_s : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ s⁻¹ • (ξ_s s t - ξ_star t)
  have hq_cont : ContinuousOn q_s (Icc τ T) :=
    (((htrunc_car s).continuousOn_forwardSol ξ₀).sub hξ_star_cont).const_smul s⁻¹
  have hstate_diff : (1 / 2 : ℝ) * (∫ t in τ..T, ‖ξ_s s t - P‖ ^ 2) -
      (1 / 2 : ℝ) * (∫ t in τ..T, ‖ξ_star t - P‖ ^ 2) =
      s * ((∫ t in τ..T, ⟪ξ_star t - P, q_s t⟫_ℝ) + (s / 2) * ∫ t in τ..T, ‖q_s t‖ ^ 2) := by
    have hi1 : IntervalIntegrable (fun t ↦ ‖ξ_s s t - P‖ ^ 2) volume τ T :=
      ((((htrunc_car s).continuousOn_forwardSol ξ₀).sub continuousOn_const).norm.pow
        2).intervalIntegrable_of_Icc hτT
    have hi2 : IntervalIntegrable (fun t ↦ ‖ξ_star t - P‖ ^ 2) volume τ T :=
      ((hξ_star_cont.sub continuousOn_const).norm.pow 2).intervalIntegrable_of_Icc hτT
    have hi3 : IntervalIntegrable (fun t ↦ ⟪ξ_star t - P, q_s t⟫_ℝ) volume τ T :=
      ((hξ_star_cont.sub continuousOn_const).inner hq_cont).intervalIntegrable_of_Icc hτT
    have hi4 : IntervalIntegrable (fun t ↦ ‖q_s t‖ ^ 2) volume τ T :=
      (hq_cont.norm.pow 2).intervalIntegrable_of_Icc hτT
    rw [← mul_sub, ← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul (s / 2),
      ← intervalIntegral.integral_add hi3 (hi4.const_mul _),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hdecomp : ξ_s s t - P = (ξ_star t - P) + s • q_s t := by
      dsimp only [q_s]; rw [smul_inv_smul₀ hs_pos.ne']; abel
    rw [hdecomp, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hs_pos.le, inner_smul_right]
    ring
  have hctrl_diff : (κ / 2) * (∫ t in τ..T, ‖Γ_s s t‖ ^ 2) -
      (κ / 2) * (∫ t in τ..T, ‖Γ_star t‖ ^ 2) =
      s * ((∫ t in τ..T, ⟪κ • Γ_star t, Γ t - Γ_star t⟫_ℝ) + (κ * s / 2) * J_Γ) := by
    have hΓ_s_mem_s := (hΓ_s_mem s ⟨hs_pos.le, hs_le1⟩).1
    have hΓ_s_sq : IntervalIntegrable (fun t ↦ ‖Γ_s s t‖ ^ 2) volume τ T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hτT).mpr
        ((memLp_two_iff_integrable_sq_norm hΓ_s_mem_s.aestronglyMeasurable).mp hΓ_s_mem_s)
    rw [← mul_sub, ← intervalIntegral.integral_sub hΓ_s_sq hΓs_sq,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul (κ * s / 2),
      ← intervalIntegral.integral_add hΓ_in (hΓd_sq.const_mul _),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hdecomp : Γ_s s t = Γ_star t + s • (Γ t - Γ_star t) := by dsimp only [Γ_s]; module
    rw [hdecomp, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hs_pos.le, inner_smul_right,
      inner_smul_left, RCLike.conj_to_real]
    ring
  have hdiv_nonneg : 0 ≤ (∫ t in τ..T, ⟪ξ_star t - P, q_s t⟫_ℝ) +
      (s / 2) * (∫ t in τ..T, ‖q_s t‖ ^ 2) +
      (∫ t in τ..T, ⟪κ • Γ_star t, Γ t - Γ_star t⟫_ℝ) + (κ * s / 2) * J_Γ := by
    have hcost_sub : 0 ≤ galerkinCoordCost τ T κ P (ξ_s s) (Γ_s s) -
        galerkinCoordCost τ T κ P ξ_star Γ_star := sub_nonneg.mpr hcost_le
    rw [galerkinCoordCost_def, galerkinCoordCost_def] at hcost_sub
    have hcomb : 0 ≤ s * ((∫ t in τ..T, ⟪ξ_star t - P, q_s t⟫_ℝ) +
        (s / 2) * (∫ t in τ..T, ‖q_s t‖ ^ 2) +
        (∫ t in τ..T, ⟪κ • Γ_star t, Γ t - Γ_star t⟫_ℝ) + (κ * s / 2) * J_Γ) := by
      linarith [hstate_diff, hctrl_diff]
    exact nonneg_of_mul_nonneg_right hcomb hs_pos
  have hclose : (∫ t in τ..T, ⟪ξ_star t - P, q_s t⟫_ℝ) -
      (∫ t in τ..T, ⟪ξ_star t - P, η t⟫_ℝ) ≤ -I_dir / 4 := by
    have hi1 : IntervalIntegrable (fun t ↦ ⟪ξ_star t - P, q_s t⟫_ℝ) volume τ T :=
      ((hξ_star_cont.sub continuousOn_const).inner hq_cont).intervalIntegrable_of_Icc hτT
    have hi2 : IntervalIntegrable (fun t ↦ ⟪ξ_star t - P, η t⟫_ℝ) volume τ T :=
      ((hξ_star_cont.sub continuousOn_const).inner hη_cont).intervalIntegrable_of_Icc hτT
    rw [← intervalIntegral.integral_sub hi1 hi2]
    have hle := intervalIntegral.integral_mono_on hτT (hi1.sub hi2) intervalIntegrable_const
      fun t ht ↦ by
        rw [← inner_sub_right]
        calc ⟪ξ_star t - P, q_s t - η t⟫_ℝ
            ≤ ‖ξ_star t - P‖ * ‖q_s t - η t‖ := real_inner_le_norm _ _
          _ ≤ M_P * ε' := mul_le_mul
              ((norm_sub_le _ _).trans (by dsimp only [M_P]; linarith [hξ_bd t ht]))
              (hs₁_spec s hs_s₁ t ht) (norm_nonneg _) hM_P.le
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hbound : (T - τ) * (M_P * ε') ≤ -I_dir / 4 := by
      have h1 : (T - τ) * (M_P * ε') ≤ (T - τ + 1) * (M_P * ε') := by nlinarith [hM_P, hε']
      have h2 : (T - τ + 1) * (M_P * ε') = -I_dir / 4 := by
        dsimp only [ε']; field_simp [hM_P.ne', hlen_pos.ne']
      linarith
    exact hle.trans hbound
  have hq_sq_le : (∫ t in τ..T, ‖q_s t‖ ^ 2) ≤ (T - τ) * C₁ ^ 2 := by
    have hq_sq_int : IntervalIntegrable (fun t ↦ ‖q_s t‖ ^ 2) volume τ T :=
      (hq_cont.norm.pow 2).intervalIntegrable_of_Icc hτT
    have h1 := intervalIntegral.integral_mono_on (μ := volume) hτT
      hq_sq_int intervalIntegrable_const
      fun t ht ↦ by
        have hq_bd : ‖q_s t‖ ≤ C₁ := by
          dsimp only [q_s]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
          calc s⁻¹ * ‖ξ_s s t - ξ_star t‖
              ≤ s⁻¹ * (s * C₁) := mul_le_mul_of_nonneg_left
                (hξ_s_diff s ⟨hs_pos, hs_le1⟩ t ht) (inv_nonneg.mpr hs_pos.le)
            _ = C₁ := by field_simp [hs_pos.ne']
        exact pow_le_pow_left₀ (norm_nonneg _) hq_bd 2
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using h1
  have hs_rem : (s / 2) * (∫ t in τ..T, ‖q_s t‖ ^ 2) + (κ * s / 2) * J_Γ ≤ -I_dir / 4 := by
    have hs_b : s ≤ (-I_dir) / (4 * B_rem) := min_le_right _ _
    have hs_b' : s * B_rem ≤ -I_dir / 4 := by
      have := (le_div_iff₀ (by positivity : 0 < 4 * B_rem)).mp hs_b; linarith
    have h1 : (s / 2) * (∫ t in τ..T, ‖q_s t‖ ^ 2) + (κ * s / 2) * J_Γ ≤ s * B_rem := by
      have := mul_le_mul_of_nonneg_left hq_sq_le (by positivity : 0 ≤ s / 2)
      dsimp only [B_rem]; linarith
    exact h1.trans hs_b'
  linarith

/-- **Pontryagin Maximum Principle (PMP) necessity for the reduced Galerkin problem** over
`admissibleCoeffControls τ T C` (eq. (3.18), eq. (3.22),
eq. (3.28)). Every optimal pair `(ξ*, Γ*)` admits a `C¹` backward costate `z*`
with `z*(T) = 0`, solving `(z*)' = g(ξ*, z*)` on `(τ, T)`, minimizing `H_G` a.e., satisfying
`Γ* = h(M z*)` a.e., and bootstrapping `ξ*` to a classical solution of the coupled BVP
`(ξ*)' = f(ξ*, h(M z*))` on `(τ, T)`. -/
theorem galerkin_pmp_necessity {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤)
    (lam : Fin N → ℝ) (B : Fin N → Fin N → Fin N → ℝ) (δ : ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) {ρ : ℝ → ℝ} (hρ : IsHarvestingFunc ε ρ)
    {e : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (he_meas : ∀ i, AEStronglyMeasurable (e i) (volume.restrict (Ω : Set _)))
    (he_bdd : ∃ C_e : ℝ, ∀ i, ∀ᵐ x ∂volume.restrict (Ω : Set _), ‖e i x‖ ≤ C_e)
    (M : Matrix (Fin K) (Fin N) ℝ)
    {τ T κ : ℝ} (hτT : τ ≤ T) (hκ : 0 < κ) {C : Fin K → ℝ} (hC : ∀ j, 0 ≤ C j)
    (P ξ₀ : EuclideanSpace ℝ (Fin N))
    {ξ_star : ℝ → EuclideanSpace ℝ (Fin N)} {Γ_star : ℝ → EuclideanSpace ℝ (Fin K)}
    (hΓ_star : Γ_star ∈ admissibleCoeffControls τ T C)
    (hξ_star_cont : ContinuousOn ξ_star (Icc τ T))
    (hξ_star_sol : ∀ t ∈ Icc τ T,
      ξ_star t = ξ₀ + ∫ s in τ..t, galerkinField Ω lam B δ ρ e M (ξ_star s) (Γ_star s))
    (h_opt : ∀ (Γ : ℝ → EuclideanSpace ℝ (Fin K)) (ξ : ℝ → EuclideanSpace ℝ (Fin N)),
      Γ ∈ admissibleCoeffControls τ T C → ContinuousOn ξ (Icc τ T) →
      (∀ t ∈ Icc τ T, ξ t = ξ₀ + ∫ s in τ..t, galerkinField Ω lam B δ ρ e M (ξ s) (Γ s)) →
      galerkinCoordCost τ T κ P ξ_star Γ_star ≤ galerkinCoordCost τ T κ P ξ Γ) :
    ∃ z_star : ℝ → EuclideanSpace ℝ (Fin N),
      ContinuousOn z_star (Icc τ T) ∧
      z_star T = 0 ∧
      (∀ t ∈ Ioo τ T,
        HasDerivAt z_star (galerkinCostateField Ω lam B δ ρ e P (ξ_star t) (z_star t)) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc τ T),
        IsMinOn (fun Γ ↦ galerkinHamiltonian Ω lam B δ κ ρ e M P (ξ_star t) (z_star t) Γ)
          (controlBox C) (Γ_star t)) ∧
      (∀ᵐ t ∂volume.restrict (Icc τ T),
        Γ_star t = galerkinControlLaw κ C (WithLp.toLp 2 (M *ᵥ WithLp.ofLp (z_star t)))) ∧
      (∀ t ∈ Ioo τ T,
        HasDerivAt ξ_star
          (galerkinField Ω lam B δ ρ e M (ξ_star t)
            (galerkinControlLaw κ C (WithLp.toLp 2 (M *ᵥ WithLp.ofLp (z_star t))))) t) := by
  let A : ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    fun t ↦ galerkinJacobian Ω lam B δ ρ e (ξ_star t)
  have hjac_cont : Continuous (galerkinJacobian Ω lam B δ ρ e) :=
    continuous_galerkinJacobian hΩ lam B δ hε hρ he_meas he_bdd
  have hA_cont : ContinuousOn A (Icc τ T) := hjac_cont.comp_continuousOn hξ_star_cont
  have hA_meas : AEStronglyMeasurable A (volume.restrict (Icc τ T)) :=
    hA_cont.aestronglyMeasurable measurableSet_Icc
  have hA_norm_int : IntegrableOn (fun t ↦ ‖A t‖) (Icc τ T) := hA_cont.norm.integrableOn_Icc
  have hg_cont : ContinuousOn (fun t ↦ ξ_star t - P) (Icc τ T) :=
    hξ_star_cont.sub continuousOn_const
  obtain ⟨z_star, hz_ac, hz_T, hz_sol, -, -⟩ :=
    ODE.existsUnique_backwardAdjointSol hτT hA_meas hA_norm_int hg_cont.integrableOn_Icc 0
  have hz_cont : ContinuousOn z_star (Icc τ T) :=
    hz_ac.continuousOn.mono (by rw [uIcc_of_le hτT])
  have hz_integrand_cont :
      ContinuousOn (fun s ↦ (A s).adjoint (z_star s) + (ξ_star s - P)) (Icc τ T) :=
    ((ContinuousLinearMap.adjoint.continuous.comp_continuousOn hA_cont).clm_apply hz_cont).add
      hg_cont
  have hz_deriv : ∀ t ∈ Ioo τ T,
      HasDerivAt z_star (galerkinCostateField Ω lam B δ ρ e P (ξ_star t) (z_star t)) t := by
    intro t ht
    have hftc := intervalIntegral.integral_hasDerivAt_left
      (hz_integrand_cont.mono (Icc_subset_Icc_left ht.1.le) |>.intervalIntegrable_of_Icc ht.2.le)
      ((hz_integrand_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hz_integrand_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))
    have hcongr : z_star =ᶠ[𝓝 t]
        fun r ↦ ∫ s in r..T, ((A s).adjoint (z_star s) + (ξ_star s - P)) :=
      Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun r hr ↦ by
        simpa only [zero_add] using hz_sol r hr
    refine (hftc.congr_of_eventuallyEq hcongr).congr_deriv ?_
    rw [← neg_adjoint_galerkinJacobian_sub_eq_costateField Ω lam B δ ρ e P (ξ_star t) (z_star t)]
    abel
  -- Define feedback candidate `Γ_law t = h(M z_star t)` and prove `Γ_star = Γ_law` a.e.
  let Γ_law : ℝ → EuclideanSpace ℝ (Fin K) :=
    fun t ↦ galerkinControlLaw κ C (WithLp.toLp 2 (M *ᵥ WithLp.ofLp (z_star t)))
  have hM_cont : Continuous fun z : EuclideanSpace ℝ (Fin N) ↦
      WithLp.toLp 2 (M *ᵥ WithLp.ofLp z) := by
    have heq : (fun z : EuclideanSpace ℝ (Fin N) ↦ WithLp.toLp 2 (M *ᵥ WithLp.ofLp z)) =
        (galerkinControlOp M).adjoint := funext fun z ↦ (adjoint_galerkinControlOp_apply M z).symm
    rw [heq]; exact (galerkinControlOp M).adjoint.continuous
  have hΓ_law_cont : ContinuousOn Γ_law (Icc τ T) :=
    (continuous_galerkinControlLaw hκ hC).comp_continuousOn (hM_cont.comp_continuousOn hz_cont)
  have hΓ_law_mem : Γ_law ∈ admissibleCoeffControls τ T C :=
    ⟨memLp_two_iff_integrable_sq_norm (hΓ_law_cont.aestronglyMeasurable measurableSet_Icc) |>.mpr
        (hΓ_law_cont.norm.pow 2).integrableOn_Icc,
      Eventually.of_forall fun t ↦ galerkinControlLaw_mem_controlBox hκ hC _⟩
  obtain ⟨η, hη_cont, hη_init, hη_sol, hvar⟩ :=
    galerkin_cost_variational_ineq hΩ lam B δ hε hρ he_meas he_bdd M hτT hκ P ξ₀
      hΓ_star hξ_star_cont hξ_star_sol h_opt hΓ_law_mem
  have hΓs_int : IntegrableOn Γ_star (Icc τ T) :=
    hΓ_star.1.integrable (μ := volume.restrict (Icc τ T)) one_le_two
  have hΓl_int : IntegrableOn Γ_law (Icc τ T) := hΓ_law_cont.integrableOn_Icc
  have hv_int : IntegrableOn (fun t ↦ galerkinControlOp M (Γ_law t - Γ_star t)) (Icc τ T) :=
    (galerkinControlOp M).integrable_comp (hΓl_int.sub hΓs_int)
  have hdual := ODE.inner_adjoint_sub_eq_integral hτT hA_meas hA_norm_int hv_int
    hg_cont.integrableOn_Icc hη_cont hz_cont
    (fun t ht ↦ by rw [hη_init]; exact hη_sol t ht)
    (fun t ht ↦ by rw [hz_T]; exact hz_sol t ht)
  rw [hz_T, hη_init, inner_zero_left, inner_zero_right, sub_zero] at hdual
  have hMz_mem : MemLp (fun t ↦ WithLp.toLp 2 (M *ᵥ WithLp.ofLp (z_star t))) 2
      (volume.restrict (Icc τ T)) :=
    memLp_two_iff_integrable_sq_norm
      ((hM_cont.comp_continuousOn hz_cont).aestronglyMeasurable measurableSet_Icc) |>.mpr
      ((hM_cont.comp_continuousOn hz_cont).norm.pow 2).integrableOn_Icc
  have hdual_int : (∫ t in τ..T, ⟪ξ_star t - P, η t⟫_ℝ) =
      ∫ t in τ..T, ⟪WithLp.toLp 2 (M *ᵥ WithLp.ofLp (z_star t)), Γ_law t - Γ_star t⟫_ℝ := by
    have h1 : IntervalIntegrable (fun t ↦ ⟪z_star t, galerkinControlOp M (Γ_law t - Γ_star t)⟫_ℝ)
        volume τ T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hτT).mpr <| by
        have hfun : (fun t ↦ ⟪z_star t, galerkinControlOp M (Γ_law t - Γ_star t)⟫_ℝ) =
            fun t ↦ ⟪WithLp.toLp 2 (M *ᵥ WithLp.ofLp (z_star t)), (Γ_law - Γ_star) t⟫_ℝ :=
          funext fun t ↦ inner_galerkinControlOp M (z_star t) _
        rw [hfun]
        exact hMz_mem.integrable_inner (𝕜 := ℝ) (hΓ_law_mem.1.sub hΓ_star.1)
    have h2 : IntervalIntegrable (fun t ↦ ⟪ξ_star t - P, η t⟫_ℝ) volume τ T :=
      (hg_cont.inner hη_cont).intervalIntegrable_of_Icc hτT
    rw [intervalIntegral.integral_sub h1 h2] at hdual
    have heq : (∫ t in τ..T, ⟪z_star t, galerkinControlOp M (Γ_law t - Γ_star t)⟫_ℝ) =
        ∫ t in τ..T, ⟪WithLp.toLp 2 (M *ᵥ WithLp.ofLp (z_star t)), Γ_law t - Γ_star t⟫_ℝ :=
      intervalIntegral.integral_congr fun t _ ↦ inner_galerkinControlOp M (z_star t) _
    linarith
  have hvi_int : 0 ≤ ∫ t in τ..T,
      ⟪κ • Γ_star t + WithLp.toLp 2 (M *ᵥ WithLp.ofLp (z_star t)), Γ_law t - Γ_star t⟫_ℝ := by
    have h1 : IntervalIntegrable
        (fun t ↦ ⟪WithLp.toLp 2 (M *ᵥ WithLp.ofLp (z_star t)), Γ_law t - Γ_star t⟫_ℝ)
        volume τ T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hτT).mpr <|
        hMz_mem.integrable_inner (𝕜 := ℝ) (hΓ_law_mem.1.sub hΓ_star.1)
    have h2 : IntervalIntegrable (fun t ↦ ⟪κ • Γ_star t, Γ_law t - Γ_star t⟫_ℝ) volume τ T :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hτT).mpr
        (hΓ_star.1.integrable_inner (𝕜 := ℝ) (hΓ_law_mem.1.sub hΓ_star.1))).const_mul κ |>.congr
        fun t _ ↦ by rw [inner_smul_left, RCLike.conj_to_real, Pi.sub_apply]
    have hadd := (intervalIntegral.integral_add h2 h1).symm
    have hpt : (fun t ↦ ⟪κ • Γ_star t, Γ_law t - Γ_star t⟫_ℝ +
          ⟪WithLp.toLp 2 (M *ᵥ WithLp.ofLp (z_star t)), Γ_law t - Γ_star t⟫_ℝ) =
        fun t ↦ ⟪κ • Γ_star t + WithLp.toLp 2 (M *ᵥ WithLp.ofLp (z_star t)),
          Γ_law t - Γ_star t⟫_ℝ := funext fun t ↦ (inner_add_left _ _ _).symm
    rw [hpt] at hadd; linarith
  have hsq_int : IntegrableOn (fun t ↦ ‖Γ_star t - Γ_law t‖ ^ 2) (Icc τ T) :=
    (memLp_two_iff_integrable_sq_norm (hΓ_star.1.sub hΓ_law_mem.1).aestronglyMeasurable).mp
      (hΓ_star.1.sub hΓ_law_mem.1)
  have hvi_le : (∫ t in τ..T,
        ⟪κ • Γ_star t + WithLp.toLp 2 (M *ᵥ WithLp.ofLp (z_star t)), Γ_law t - Γ_star t⟫_ℝ) ≤
      -κ * ∫ t in τ..T, ‖Γ_star t - Γ_law t‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    have h1 : IntervalIntegrable
        (fun t ↦ ⟪κ • Γ_star t + WithLp.toLp 2 (M *ᵥ WithLp.ofLp (z_star t)),
          Γ_law t - Γ_star t⟫_ℝ) volume τ T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hτT).mpr <|
        ((hΓ_star.1.const_smul κ).add hMz_mem).integrable_inner (𝕜 := ℝ)
          (hΓ_law_mem.1.sub hΓ_star.1)
    refine intervalIntegral.integral_mono_ae_restrict hτT h1
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hτT).mpr hsq_int).const_mul (-κ)) ?_
    filter_upwards [hΓ_star.2] with t ht
    exact inner_controlLaw_descent hκ hC _ ht
  have hsq_zero : ∫ t in Icc τ T, ‖Γ_star t - Γ_law t‖ ^ 2 = 0 := by
    have hIoc_eq : (∫ t in Icc τ T, ‖Γ_star t - Γ_law t‖ ^ 2) =
        ∫ t in τ..T, ‖Γ_star t - Γ_law t‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hτT, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    rw [hIoc_eq]
    have hnn : 0 ≤ ∫ t in τ..T, ‖Γ_star t - Γ_law t‖ ^ 2 :=
      intervalIntegral.integral_nonneg hτT fun _ _ ↦ sq_nonneg _
    nlinarith
  have hae_eq : ∀ᵐ t ∂volume.restrict (Icc τ T), Γ_star t = Γ_law t := by
    have h0 := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_int).mp hsq_zero
    filter_upwards [h0] with t ht
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ht))
  have hae_min : ∀ᵐ t ∂volume.restrict (Icc τ T),
      IsMinOn (fun Γ ↦ galerkinHamiltonian Ω lam B δ κ ρ e M P (ξ_star t) (z_star t) Γ)
        (controlBox C) (Γ_star t) := by
    filter_upwards [hΓ_star.2, hae_eq] with t ht heq
    exact (isMinOn_galerkinHamiltonian_iff_controlLaw Ω lam B δ hκ ρ e M P (ξ_star t) (z_star t)
      hC ht).mpr fun j ↦ congrArg (fun v : EuclideanSpace ℝ (Fin K) ↦ v j) heq
  have hξ_bvp : ∀ t ∈ Ioo τ T, HasDerivAt ξ_star
      (galerkinField Ω lam B δ ρ e M (ξ_star t) (Γ_law t)) t := by
    have hfield_cont :
        ContinuousOn (fun s ↦ galerkinField Ω lam B δ ρ e M (ξ_star s) (Γ_law s)) (Icc τ T) :=
      ((contDiff_galerkinDriftField hΩ lam B δ hε hρ he_meas he_bdd).continuous.comp_continuousOn
        hξ_star_cont).add ((galerkinControlOp M).continuous.comp_continuousOn hΓ_law_cont)
    have hξ_eq_law : ∀ r ∈ Icc τ T,
        ξ_star r = ξ₀ + ∫ s in τ..r, galerkinField Ω lam B δ ρ e M (ξ_star s) (Γ_law s) :=
      fun r hr ↦ by
        rw [hξ_star_sol r hr]; congr 1
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae_eq] with s hs hsr
        rw [uIoc_of_le hr.1] at hsr
        rw [hs ⟨hsr.1.le, hsr.2.trans hr.2⟩]
    intro t ht
    have hftc := (intervalIntegral.integral_hasDerivAt_right
      (hfield_cont.mono (Icc_subset_Icc_right ht.2.le) |>.intervalIntegrable_of_Icc ht.1.le)
      ((hfield_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hfield_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))).const_add ξ₀
    exact hftc.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun r hr ↦ hξ_eq_law r hr)
  exact ⟨z_star, hz_cont, hz_T, hz_deriv, hae_min, hae_eq, hξ_bvp⟩

/-- **Pointwise PMP necessity for continuous optimal Galerkin controls** (`τ < T`): when the
optimal control `Γ*` is continuous on `[τ, T]`, both the Hamiltonian minimization condition
eq. (3.18b) and the explicit feedback law eq. (3.27) hold at every
`t ∈ [τ, T]`. -/
theorem galerkin_pmp_necessity_continuous {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤)
    (lam : Fin N → ℝ) (B : Fin N → Fin N → Fin N → ℝ) (δ : ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) {ρ : ℝ → ℝ} (hρ : IsHarvestingFunc ε ρ)
    {e : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (he_meas : ∀ i, AEStronglyMeasurable (e i) (volume.restrict (Ω : Set _)))
    (he_bdd : ∃ C_e : ℝ, ∀ i, ∀ᵐ x ∂volume.restrict (Ω : Set _), ‖e i x‖ ≤ C_e)
    (M : Matrix (Fin K) (Fin N) ℝ)
    {τ T κ : ℝ} (hτT : τ < T) (hκ : 0 < κ) {C : Fin K → ℝ} (hC : ∀ j, 0 ≤ C j)
    (P ξ₀ : EuclideanSpace ℝ (Fin N))
    {ξ_star : ℝ → EuclideanSpace ℝ (Fin N)} {Γ_star : ℝ → EuclideanSpace ℝ (Fin K)}
    (hΓ_cont : ContinuousOn Γ_star (Icc τ T))
    (hΓ_box : ∀ t ∈ Icc τ T, Γ_star t ∈ controlBox C)
    (hξ_star_cont : ContinuousOn ξ_star (Icc τ T))
    (hξ_star_sol : ∀ t ∈ Icc τ T,
      ξ_star t = ξ₀ + ∫ s in τ..t, galerkinField Ω lam B δ ρ e M (ξ_star s) (Γ_star s))
    (h_opt : ∀ (Γ : ℝ → EuclideanSpace ℝ (Fin K)) (ξ : ℝ → EuclideanSpace ℝ (Fin N)),
      Γ ∈ admissibleCoeffControls τ T C → ContinuousOn ξ (Icc τ T) →
      (∀ t ∈ Icc τ T, ξ t = ξ₀ + ∫ s in τ..t, galerkinField Ω lam B δ ρ e M (ξ s) (Γ s)) →
      galerkinCoordCost τ T κ P ξ_star Γ_star ≤ galerkinCoordCost τ T κ P ξ Γ) :
    ∃ z_star : ℝ → EuclideanSpace ℝ (Fin N),
      ContinuousOn z_star (Icc τ T) ∧
      z_star T = 0 ∧
      (∀ t ∈ Ioo τ T,
        HasDerivAt z_star (galerkinCostateField Ω lam B δ ρ e P (ξ_star t) (z_star t)) t) ∧
      (∀ t ∈ Icc τ T,
        IsMinOn (fun Γ ↦ galerkinHamiltonian Ω lam B δ κ ρ e M P (ξ_star t) (z_star t) Γ)
          (controlBox C) (Γ_star t)) ∧
      (∀ t ∈ Icc τ T,
        Γ_star t = galerkinControlLaw κ C (WithLp.toLp 2 (M *ᵥ WithLp.ofLp (z_star t)))) ∧
      (∀ t ∈ Ioo τ T,
        HasDerivAt ξ_star
          (galerkinField Ω lam B δ ρ e M (ξ_star t)
            (galerkinControlLaw κ C (WithLp.toLp 2 (M *ᵥ WithLp.ofLp (z_star t))))) t) := by
  have hΓ_adm : Γ_star ∈ admissibleCoeffControls τ T C :=
    ⟨memLp_two_iff_integrable_sq_norm (hΓ_cont.aestronglyMeasurable measurableSet_Icc) |>.mpr
        (hΓ_cont.norm.pow 2).integrableOn_Icc,
      (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hΓ_box)⟩
  obtain ⟨z_star, hz_cont, hz_T, hz_deriv, -, hae_eq, hξ_bvp⟩ :=
    galerkin_pmp_necessity hΩ lam B δ hε hρ he_meas he_bdd M hτT.le hκ hC P ξ₀
      hΓ_adm hξ_star_cont hξ_star_sol h_opt
  have hM_cont : Continuous fun z : EuclideanSpace ℝ (Fin N) ↦
      WithLp.toLp 2 (M *ᵥ WithLp.ofLp z) := by
    have heq : (fun z : EuclideanSpace ℝ (Fin N) ↦ WithLp.toLp 2 (M *ᵥ WithLp.ofLp z)) =
        (galerkinControlOp M).adjoint := funext fun z ↦ (adjoint_galerkinControlOp_apply M z).symm
    rw [heq]; exact (galerkinControlOp M).adjoint.continuous
  let Γ_law : ℝ → EuclideanSpace ℝ (Fin K) :=
    fun t ↦ galerkinControlLaw κ C (WithLp.toLp 2 (M *ᵥ WithLp.ofLp (z_star t)))
  have hΓ_law_cont : ContinuousOn Γ_law (Icc τ T) :=
    (continuous_galerkinControlLaw hκ hC).comp_continuousOn (hM_cont.comp_continuousOn hz_cont)
  have hpt_eq : ∀ t ∈ Icc τ T, Γ_star t = Γ_law t := by
    intro t ht
    by_contra hne
    have hpos : 0 < ‖Γ_star t - Γ_law t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hcont_norm : ContinuousOn (fun s ↦ ‖Γ_star s - Γ_law s‖) (Icc τ T) :=
      (hΓ_cont.sub hΓ_law_cont).norm
    obtain ⟨U, hUopen, htU, hUsub⟩ := mem_nhdsWithin.mp (hcont_norm t ht (Ioi_mem_nhds hpos))
    have hopen_inter : IsOpen (Ioo τ T ∩ U) := isOpen_Ioo.inter hUopen
    have hne_inter : (Ioo τ T ∩ U).Nonempty := by
      have ht_cl : t ∈ closure (Ioo τ T) := by rw [closure_Ioo hτT.ne]; exact ht
      obtain ⟨s, hsU, hsIoo⟩ := mem_closure_iff.mp ht_cl U hUopen htU
      exact ⟨s, hsIoo, hsU⟩
    have hvol_pos := hopen_inter.measure_pos volume hne_inter
    have hvol_zero : volume (Ioo τ T ∩ U) = 0 := by
      rw [ae_restrict_iff' measurableSet_Icc] at hae_eq
      refine measure_mono_null (fun s hs ↦ ?_) (ae_iff.mp hae_eq)
      intro hmem
      have hgt : 0 < ‖Γ_star s - Γ_law s‖ := hUsub ⟨hs.2, Ioo_subset_Icc_self hs.1⟩
      rw [hmem (Ioo_subset_Icc_self hs.1), sub_self, norm_zero] at hgt
      exact lt_irrefl 0 hgt
    exact hvol_pos.ne' hvol_zero
  refine ⟨z_star, hz_cont, hz_T, hz_deriv, fun t ht ↦ ?_, hpt_eq, hξ_bvp⟩
  exact (isMinOn_galerkinHamiltonian_iff_controlLaw Ω lam B δ hκ ρ e M P (ξ_star t) (z_star t)
    hC (hΓ_box t ht)).mpr fun j ↦ congrArg (fun v : EuclideanSpace ℝ (Fin K) ↦ v j) (hpt_eq t ht)

end GalerkinPMPNecessity

end Papers.arxiv_2007_11785
