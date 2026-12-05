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

public import Papers.arxiv_2007_11785.ControlledGalerkin
public import Papers.arxiv_2007_11785.HarvestThresholds

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Controlled KPPH Galerkin Convergence, Optimal Control Error Estimates, and Witnesses

Completes the main optimal control convergence theory (Theorem 3.1 and Appendix B) for the
harvested Kolmogorov–Petrovsky–Piskunov (KPPH) equation on `[τ, T]` together with concrete
intended-domain non-vacuity witnesses on `Ω = (0, 1) ⊂ ℝ¹`:

1. **Condition (C1), time-shift cost equivalence, and Section 3.1 / Appendix A cost bridge**:
   defines the quadratic tracking loss `kpphTrackingLoss` and control effort `kpphControlEffort`,
   verifies local ball-Lipschitz regularity (C1), establishes time-shift equivalence with
   `OptimalControl.abstractControlCost` via `shiftControl` / `unshiftControl`, and proves the
   Pythagorean identity equating minimizers of the projected target cost (Section 3.1) and the
   unprojected target cost (Appendix A).
2. **Unshifted controlled KPPH and Galerkin system on `[τ, T]`**:
   proves `existsUnique_kpph_on_Icc` combining the spectral semigroup eigenbasis (H0)–(H1), exact
   nonnegative `IsControlledWeakKPPH` well-posedness on the invariant box `[0, M]`, mild solution
   uniqueness, and uniform-in-`(u, N)` Galerkin energy bounds (H4).
3. **Theorem 3.1 (`thm_cve_KPP`)**:
   proves uniform-in-`(u, t)` Galerkin state convergence (`thm_cve_KPP_uniform_state_conv`),
   convergence of Galerkin optimal values (`thm_cve_KPP_optimalValue_tendsto`), and the `L²`
   optimal control error estimate, uniform projection-tail vanishing, and strong `L²` convergence
   of Galerkin optimal controls under local quadratic growth (`thm_cve_KPP_control_error_estimate`,
   packaged jointly in `thm_cve_KPP`).
4. **Concrete intended-domain non-vacuity witnesses on `Ω = (0, 1) ⊂ ℝ¹`**:
   instantiates Theorem 2.1 (`witness_thm_RC07_unitInterval`) and Theorem 3.1 on the Case I
   heterogeneous habitat with `K = 8` control subdomains (`witness_thm_cve_KPP_unitInterval`),
   all proved under standard Lean axioms.

## Main declarations

- **Section 1**: `kpphTrackingLoss`, `kpphControlEffort`, `isBallLipschitzOn_kpphTrackingLoss`,
  `isBallLipschitz_kpphTrackingLoss`, `unshiftControl`, `shiftControl_unshiftControl`,
  `unshiftControl_shiftControl`, `kpphCost_eq_abstractControlCost_shift`,
  `norm_sub_sq_eq_proj_add_perp`, `kpphCost_eq_proj_add_perp`, `isMinOn_kpphCost_proj_iff`.
- **Section 2**: `existsUnique_kpph_on_Icc`.
- **Section 3**: `thm_cve_KPP_uniform_state_conv`, `thm_cve_KPP_optimalValue_tendsto`,
  `thm_cve_KPP_control_error_estimate`, `thm_cve_KPP`.
- **Section 4**: `witness_thm_RC07_unitInterval`, `witness_thm_cve_KPP_unitInterval`.

## Source correspondence

Formalizes Section 3.1, Appendix A–B, and the Section 4.1 Case I setup of `arXiv:2007.11785v1`
(`KPP_optimal_control_arXiv.tex`):

- eq. (3.7), eq. (A.13), eq. (A.12): `kpphTrackingLoss`,
  `kpphControlEffort`, `isBallLipschitzOn_kpphTrackingLoss`, `isBallLipschitz_kpphTrackingLoss`,
  `kpphCost_eq_abstractControlCost_shift`, `norm_sub_sq_eq_proj_add_perp`,
  `kpphCost_eq_proj_add_perp`, `isMinOn_kpphCost_proj_iff`.
- Appendix B: `existsUnique_kpph_on_Icc`.
- Theorem 3.1, eq. (3.13), eq. (3.14),
  eq. (3.15), eq. (A.14): `thm_cve_KPP_uniform_state_conv`,
  `thm_cve_KPP_optimalValue_tendsto`, `thm_cve_KPP_control_error_estimate`, `thm_cve_KPP`.
- Section 4.1 (Case I): `witness_thm_RC07_unitInterval`,
  `witness_thm_cve_KPP_unitInterval`.

## Formalization notes

Uses the `M`-truncated nonlinearity `kpphTruncNonlin` from `SpectralOperator.lean`, which
repairs Erratum 1 from Appendix B Step 1 and coincides a.e. with `-ν y² - δ ρ(y)` on `[0, M]`.
-/

public section

noncomputable section

namespace Papers.arxiv_2007_11785

open Filter MeasureTheory Metric Set TopologicalSpace
open TauCeti TauCeti.PDE TauCeti.Semigroups
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

/-! ### Section 1: Condition (C1), Time-Shift Cost Equivalence, and Cost Bridge -/

section CostBridge

variable {d : ℕ}

/-- Quadratic `L²(Ω)` state tracking loss `G(y) = (1 / 2) ‖y - pTarget‖²` for the KPPH optimal
control problem. -/
def kpphTrackingLoss {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (pTarget : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (y : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : ℝ :=
  (1 / 2 : ℝ) * ‖y - pTarget‖ ^ 2

theorem kpphTrackingLoss_def {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (pTarget : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    kpphTrackingLoss pTarget = fun y ↦ (1 / 2 : ℝ) * ‖y - pTarget‖ ^ 2 := by rfl

@[simp]
theorem kpphTrackingLoss_apply {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (pTarget y : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    kpphTrackingLoss pTarget y = (1 / 2 : ℝ) * ‖y - pTarget‖ ^ 2 := by rfl

/-- Quadratic `L²(Ω)` control effort `E(u) = (κ / 2) ‖u‖²` for the KPPH optimal control problem. -/
def kpphControlEffort {Ω : Opens (EuclideanSpace ℝ (Fin d))} (κ : ℝ)
    (u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : ℝ :=
  (κ / 2) * ‖u‖ ^ 2

theorem kpphControlEffort_def {Ω : Opens (EuclideanSpace ℝ (Fin d))} (κ : ℝ) :
    kpphControlEffort (Ω := Ω) κ = fun u ↦ (κ / 2) * ‖u‖ ^ 2 := by rfl

@[simp]
theorem kpphControlEffort_apply {Ω : Opens (EuclideanSpace ℝ (Fin d))} (κ : ℝ)
    (u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    kpphControlEffort κ u = (κ / 2) * ‖u‖ ^ 2 := by rfl

/-- Explicit ball-Lipschitz bound for `kpphTrackingLoss`: on the closed ball of radius `R` in
`L²(Ω)`, `G(y) = (1 / 2) ‖y - pTarget‖²` is Lipschitz with constant `R + ‖pTarget‖`. -/
theorem isBallLipschitzOn_kpphTrackingLoss {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (pTarget : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (R : ℝ) :
    OptimalControl.IsBallLipschitzOn (kpphTrackingLoss pTarget) R (R + ‖pTarget‖) := by
  rw [OptimalControl.isBallLipschitzOn_iff]
  intro y₁ y₂ hy₁ hy₂
  rw [kpphTrackingLoss_apply, kpphTrackingLoss_apply, Real.norm_eq_abs]
  have h1 : ‖y₁ - pTarget‖ ≤ R + ‖pTarget‖ :=
    (norm_sub_le y₁ pTarget).trans (add_le_add hy₁ le_rfl)
  have h2 : ‖y₂ - pTarget‖ ≤ R + ‖pTarget‖ :=
    (norm_sub_le y₂ pTarget).trans (add_le_add hy₂ le_rfl)
  have hdiff : |‖y₁ - pTarget‖ - ‖y₂ - pTarget‖| ≤ ‖y₁ - y₂‖ := by
    simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (y₁ - pTarget) (y₂ - pTarget)
  have hsum_nn : 0 ≤ ‖y₁ - pTarget‖ + ‖y₂ - pTarget‖ := by positivity
  have hfac : |(1 / 2 : ℝ) * ‖y₁ - pTarget‖ ^ 2 - (1 / 2 : ℝ) * ‖y₂ - pTarget‖ ^ 2| =
      (1 / 2 : ℝ) * (‖y₁ - pTarget‖ + ‖y₂ - pTarget‖) * |‖y₁ - pTarget‖ - ‖y₂ - pTarget‖| := by
    have heq : (1 / 2 : ℝ) * ‖y₁ - pTarget‖ ^ 2 - (1 / 2 : ℝ) * ‖y₂ - pTarget‖ ^ 2 =
        ((1 / 2 : ℝ) * (‖y₁ - pTarget‖ + ‖y₂ - pTarget‖)) * (‖y₁ - pTarget‖ - ‖y₂ - pTarget‖) := by
      ring
    rw [heq, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hsum_nn)]
  rw [hfac]
  calc (1 / 2 : ℝ) * (‖y₁ - pTarget‖ + ‖y₂ - pTarget‖) * |‖y₁ - pTarget‖ - ‖y₂ - pTarget‖|
      ≤ (1 / 2 : ℝ) * (2 * (R + ‖pTarget‖)) * ‖y₁ - y₂‖ :=
        mul_le_mul (by linarith) hdiff (abs_nonneg _) (by linarith [norm_nonneg y₁])
    _ = (R + ‖pTarget‖) * ‖y₁ - y₂‖ := by ring

/-- **Verification of Condition (C1).** `kpphTrackingLoss pTarget` is locally ball-Lipschitz on
`L²(Ω)`. -/
theorem isBallLipschitz_kpphTrackingLoss {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (pTarget : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    OptimalControl.IsBallLipschitz (kpphTrackingLoss pTarget) := by
  rw [OptimalControl.isBallLipschitz_iff]
  exact fun r hr ↦ ⟨r + ‖pTarget‖, by linarith [norm_nonneg pTarget],
    isBallLipschitzOn_kpphTrackingLoss pTarget r⟩

/-- Inverse time-shift `t ↦ f (t - τ)` mapping trajectories on `[0, T - τ]` back to `[τ, T]`. -/
def unshiftControl {α : Type*} (τ : ℝ) (f : ℝ → α) : ℝ → α :=
  fun t ↦ f (t - τ)

theorem unshiftControl_def {α : Type*} (τ : ℝ) (f : ℝ → α) :
    unshiftControl τ f = fun t ↦ f (t - τ) := by rfl

@[simp]
theorem unshiftControl_apply {α : Type*} (τ : ℝ) (f : ℝ → α) (t : ℝ) :
    unshiftControl τ f t = f (t - τ) := by rfl

@[simp]
theorem shiftControl_unshiftControl {α : Type*} (τ : ℝ) (f : ℝ → α) :
    shiftControl τ (unshiftControl τ f) = f := by
  funext s; simp

@[simp]
theorem unshiftControl_shiftControl {α : Type*} (τ : ℝ) (f : ℝ → α) :
    unshiftControl τ (shiftControl τ f) = f := by
  funext t; simp

/-- Time-shift equivalence between the KPPH cost functional on `[τ, T]` and
`OptimalControl.abstractControlCost` on `[0, T - τ]`. -/
theorem kpphCost_eq_abstractControlCost_shift (τ T κ : ℝ)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (pTarget : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (y u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hy : IntervalIntegrable (fun t ↦ ‖y t - pTarget‖ ^ 2) volume τ T)
    (hu : IntervalIntegrable (fun t ↦ ‖u t‖ ^ 2) volume τ T) :
    kpphCost τ T κ pTarget y u =
      OptimalControl.abstractControlCost (kpphTrackingLoss pTarget) (kpphControlEffort κ)
        (T - τ) (shiftControl τ y) (shiftControl τ u) := by
  rw [kpphCost_def, OptimalControl.abstractControlCost_apply]
  have hy_shift : IntervalIntegrable
      (fun s ↦ kpphTrackingLoss pTarget (shiftControl τ y s)) volume 0 (T - τ) := by
    have hcomp := hy.comp_add_right τ
    rw [sub_self] at hcomp
    simpa only [kpphTrackingLoss_apply, shiftControl_apply] using hcomp.const_mul (1 / 2 : ℝ)
  have hu_shift : IntervalIntegrable
      (fun s ↦ kpphControlEffort κ (shiftControl τ u s)) volume 0 (T - τ) := by
    have hcomp := hu.comp_add_right τ
    rw [sub_self] at hcomp
    simpa only [kpphControlEffort_apply, shiftControl_apply] using hcomp.const_mul (κ / 2)
  rw [intervalIntegral.integral_add hy_shift hu_shift]
  have h1 : ∫ s in (0 : ℝ)..(T - τ), kpphTrackingLoss pTarget (shiftControl τ y s) =
      (1 / 2 : ℝ) * ∫ t in τ..T, ‖y t - pTarget‖ ^ 2 := by
    simp only [kpphTrackingLoss_apply, shiftControl_apply]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun t ↦ ‖y t - pTarget‖ ^ 2) τ,
      zero_add, sub_add_cancel]
  have h2 : ∫ s in (0 : ℝ)..(T - τ), kpphControlEffort κ (shiftControl τ u s) =
      (κ / 2) * ∫ t in τ..T, ‖u t‖ ^ 2 := by
    simp only [kpphControlEffort_apply, shiftControl_apply]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun t ↦ ‖u t‖ ^ 2) τ,
      zero_add, sub_add_cancel]
  rw [h1, h2]

/-- Pythagorean decomposition of `‖y - p‖²` for `y ∈ H_N = galerkinSubspace e N`:
`‖y - p‖² = ‖y - Π_N p‖² + ‖Π_N^⊥ p‖²`. -/
theorem norm_sub_sq_eq_proj_add_perp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (e : HilbertBasis ℕ ℝ H) (N : ℕ)
    {y : H} (hy : y ∈ OptimalControl.galerkinSubspace e N) (p : H) :
    ‖y - p‖ ^ 2 =
      ‖y - OptimalControl.galerkinProj e N p‖ ^ 2 +
        ‖OptimalControl.galerkinProjPerp e N p‖ ^ 2 := by
  have hpyth := OptimalControl.norm_sq_eq_norm_galerkinProj_sq_add_perp e N (y - p)
  have hproj : OptimalControl.galerkinProj e N (y - p) = y - OptimalControl.galerkinProj e N p := by
    rw [map_sub, OptimalControl.galerkinProj_eq_self_of_mem e hy]
  have hperp : OptimalControl.galerkinProjPerp e N (y - p) =
      -OptimalControl.galerkinProjPerp e N p := by
    rw [OptimalControl.galerkinProjPerp_apply, OptimalControl.galerkinProjPerp_apply, hproj]
    abel
  rw [hpyth, hproj, hperp, norm_neg]

/-- Constant-offset identity linking Appendix A's Galerkin cost (target `pTarget`) and Section 3.1's
projected Galerkin cost (target `Π_N pTarget`) for any continuous trajectory `yN` in `H_N`. -/
theorem kpphCost_eq_proj_add_perp {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (e : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (N : ℕ) {τ T : ℝ} (hτT : τ ≤ T) (κ : ℝ)
    (pTarget : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {yN u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hmem : ∀ t ∈ Icc τ T, yN t ∈ OptimalControl.galerkinSubspace e N)
    (hcont : ContinuousOn yN (Icc τ T)) :
    kpphCost τ T κ pTarget yN u =
      kpphCost τ T κ (OptimalControl.galerkinProj e N pTarget) yN u +
        ((T - τ) / 2) * ‖OptimalControl.galerkinProjPerp e N pTarget‖ ^ 2 := by
  rw [kpphCost_def, kpphCost_def]
  have hcongr : ∫ t in τ..T, ‖yN t - pTarget‖ ^ 2 =
      ∫ t in τ..T,
        (‖yN t - OptimalControl.galerkinProj e N pTarget‖ ^ 2 +
          ‖OptimalControl.galerkinProjPerp e N pTarget‖ ^ 2) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hτT] at ht
      exact norm_sub_sq_eq_proj_add_perp e N (hmem t ht) pTarget
  have hint : IntervalIntegrable
      (fun t ↦ ‖yN t - OptimalControl.galerkinProj e N pTarget‖ ^ 2) volume τ T :=
    (((hcont.sub continuousOn_const).norm).pow 2).intervalIntegrable_of_Icc hτT
  rw [hcongr, intervalIntegral.integral_add hint intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Minimizing Section 3.1's projected Galerkin cost (`target = Π_N pTarget`) over `U_ad` is
equivalent to minimizing Appendix A's Galerkin cost (`target = pTarget`) over `U_ad`. -/
theorem isMinOn_kpphCost_proj_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (e : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (N : ℕ) {τ T : ℝ} (hτT : τ ≤ T) (κ : ℝ)
    (pTarget : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {U_ad : Set (ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    {yN : (ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) →
      ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hmem : ∀ u ∈ U_ad, ∀ t ∈ Icc τ T, yN u t ∈ OptimalControl.galerkinSubspace e N)
    (hcont : ∀ u ∈ U_ad, ContinuousOn (yN u) (Icc τ T))
    {uStar : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (huStar : uStar ∈ U_ad) :
    (∀ v ∈ U_ad,
      kpphCost τ T κ (OptimalControl.galerkinProj e N pTarget) (yN uStar) uStar ≤
        kpphCost τ T κ (OptimalControl.galerkinProj e N pTarget) (yN v) v) ↔
    (∀ v ∈ U_ad,
      kpphCost τ T κ pTarget (yN uStar) uStar ≤ kpphCost τ T κ pTarget (yN v) v) := by
  constructor <;> intro h v hv <;>
    linarith [h v hv,
      kpphCost_eq_proj_add_perp e N hτT κ pTarget (u := uStar) (hmem uStar huStar)
        (hcont uStar huStar),
      kpphCost_eq_proj_add_perp e N hτT κ pTarget (u := v) (hmem v hv) (hcont v hv)]

end CostBridge

/-! ### Section 2: Unshifted Controlled KPPH and Galerkin System on `[τ, T]` -/

section UnshiftedSystem

variable {d K : ℕ}

private lemma continuousOn_unshift_of_shift {α : Type*} [TopologicalSpace α]
    {τ T : ℝ} {f : ℝ → α} (hf : ContinuousOn (shiftControl τ f) (Icc 0 (T - τ))) :
    ContinuousOn f (Icc τ T) := by
  have hcomp : ContinuousOn (fun t ↦ shiftControl τ f (t - τ)) (Icc τ T) :=
    hf.comp (continuousOn_id.sub continuousOn_const) fun t ht ↦
      ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 τ⟩
  exact hcomp.congr fun t _ ↦ by simp [shiftControl_apply]

private lemma intervalIntegrable_norm_sq_of_memLp {E : Type*} [NormedAddCommGroup E]
    {τ T : ℝ} (hτT : τ ≤ T) {u : ℝ → E} (hu : MemLp u 2 (volume.restrict (Icc τ T))) :
    IntervalIntegrable (fun t ↦ ‖u t‖ ^ 2) volume τ T := by
  have hint : IntegrableOn (fun t ↦ ‖u t‖ ^ 2) (Icc τ T) volume :=
    (hu.norm.integrable_mul hu.norm).congr (Eventually.of_forall fun _ ↦ (sq _).symm)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hτT).mpr
    (hint.mono_set Ioc_subset_Icc_self)

private lemma memLp_shiftControl_Ioo_of_mem_admissibleControls
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Λ : Fin K → Set (EuclideanSpace ℝ (Fin d))}
    {hmeas : ∀ j, MeasurableSet (Λ j)} {hfin : ∀ j, volume (Λ j) ≠ ⊤}
    {τ T : ℝ} {C : Fin K → ℝ}
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hu : u ∈ admissibleControls Ω Λ hmeas hfin τ T C) :
    MemLp (shiftControl τ u) 2 (volume.restrict (Ioo 0 (T - τ))) := by
  have hbd := (mem_admissibleControls_iff_isBoundedAdmissibleControl Ω Λ hmeas hfin τ T C u).mp hu
  rw [OptimalControl.isBoundedAdmissibleControl_iff] at hbd
  simpa only [Measure.restrict_congr_set Ioo_ae_eq_Ioc] using hbd.1

private lemma ae_box_shiftControl_Ioo_of_mem_admissibleControls
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Λ : Fin K → Set (EuclideanSpace ℝ (Fin d))}
    {hmeas : ∀ j, MeasurableSet (Λ j)} {hfin : ∀ j, volume (Λ j) ≠ ⊤}
    (hdisj : Pairwise fun i j ↦ Disjoint (Λ i) (Λ j))
    {τ T : ℝ} {C : Fin K → ℝ}
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hu : u ∈ admissibleControls Ω Λ hmeas hfin τ T C) :
    ∀ᵐ s ∂volume.restrict (Ioo 0 (T - τ)),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        0 ≤ (shiftControl τ u s) x ∧ (shiftControl τ u s) x ≤ controlLinfBound Λ C := by
  have hbd := (mem_admissibleControls_iff_isBoundedAdmissibleControl Ω Λ hmeas hfin τ T C u).mp hu
  rw [OptimalControl.isBoundedAdmissibleControl_iff] at hbd
  have hIoo : ∀ᵐ s ∂volume.restrict (Ioo 0 (T - τ)),
      shiftControl τ u s ∈ admissibleValueSet Ω Λ hmeas hfin C := by
    simpa only [Measure.restrict_congr_set Ioo_ae_eq_Ioc] using hbd.2
  exact hIoo.mono fun _ hs ↦ admissibleValueSet_ae_nonneg_and_le hdisj hs

/-- **Complete unshifted controlled KPPH and Galerkin system on `[τ, T]`.**
Constructs the spectral semigroup eigenbasis `(S_L, e, φ, β)` satisfying (H0)–(H1) together with
the exact controlled KPPH trajectory family `y_sol` and `N`-mode Galerkin trajectory family
`yN_sol` on `[τ, T]` for all admissible controls `u ∈ U_ad`. Each `y_sol u` comes from the unique
nonnegative `IsControlledWeakKPPH` solution on `[0, T - τ]`, stays in `[0, M]` a.e. (so `F_M`
agrees a.e. with `-ν y² - δ ρ(y)`), and both `y_sol u` and `yN_sol N u` satisfy the common
uniform-in-`(u, N)` energy bound `R`. -/
theorem existsUnique_kpph_on_Icc (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {τ T D M Mμ νMin νMax δ ε : ℝ} (hτT : τ < T) (hD : 0 < D) (hM1 : 1 ≤ M)
    (hMμ : 0 ≤ Mμ) (hνMin : 0 < νMin) (hνMax : 0 ≤ νMax) (hδ : 0 ≤ δ)
    {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ → ℝ}
    (hμ_meas : AEStronglyMeasurable μ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hμ_bound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖μ x‖ ≤ Mμ)
    (hν_meas : AEStronglyMeasurable ν (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hν_bound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖ν x‖ ≤ νMax)
    (hν_lower : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), νMin ≤ ν x)
    (hρ : IsHarvestingFunc ε ρ)
    {Λ : Fin K → Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : ∀ j, MeasurableSet (Λ j)) (hfin : ∀ j, volume (Λ j) ≠ ⊤)
    (hdisj : Pairwise fun i j ↦ Disjoint (Λ i) (Λ j))
    {C : Fin K → ℝ} (hMbar : Mμ + controlLinfBound Λ C ≤ νMin * M)
    (y₀ : W1p volume Ω 2)
    (hy₀ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ (W1p.value y₀ : _ → ℝ) x ∧ (W1p.value y₀ : _ → ℝ) x ≤ M) :
    have hM0 : 0 ≤ M := by linarith
    let H := Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
    let hKρ := hρ.exists_lipschitzWith hρ.eps_pos.le
    let F_M := kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hKρ.choose_spec (hρ.2.2.1 0 le_rfl) hM0
    let U_ad := admissibleControls Ω Λ hmeas hfin τ T C
    let R := kpphGalerkinEnergyBound Ω Mμ δ (controlLinfBound Λ C) (T - τ) (W1p.value y₀)
    ∃ (S_L : StronglyContinuousSemigroup H) (e : HilbertBasis ℕ ℝ H)
      (φ : ℕ → W1p volume Ω 2) (β : ℕ → ℝ)
      (y_sol : (ℝ → H) → ℝ → H) (yN_sol : ℕ → (ℝ → H) → ℝ → H),
      S_L.generator = kpphLinearOp Ω μ hμ_meas hμ_bound D ∧
      S_L.HasGrowthBound Mμ 1 ∧
      Antitone β ∧ Tendsto β atTop atBot ∧ (∀ k, β k ≤ Mμ) ∧
      (∀ k, W1p.value (φ k) = e k) ∧
      (∀ k, IsWeakEigenpairKPPH Ω D μ (-β k) (φ k)) ∧
      (∀ k, ∃ hk : e k ∈ S_L.domain,
        S_L.generator ⟨e k, by rw [S_L.generator_domain]; exact hk⟩ = β k • e k) ∧
      (∀ u ∈ U_ad,
        OptimalControl.IsAbstractMildSolution S_L F_M (ContinuousLinearMap.id ℝ _) (T - τ)
          (W1p.value y₀) (shiftControl τ u) (shiftControl τ (y_sol u)) ∧
        (∀ y₁, OptimalControl.IsAbstractMildSolution S_L F_M (ContinuousLinearMap.id ℝ _) (T - τ)
          (W1p.value y₀) (shiftControl τ u) y₁ →
          EqOn y₁ (shiftControl τ (y_sol u)) (Icc 0 (T - τ))) ∧
        (∃ (yw : ℝ → W1p volume Ω 2) (yw' : ℝ → H),
          IsControlledWeakKPPH Ω (T - τ) D μ ν δ ρ y₀ (shiftControl τ u) yw yw' ∧
          (∀ t ∈ Icc τ T, W1p.value (yw (t - τ)) = y_sol u t) ∧
          (∀ t ∈ Icc τ T, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
            0 ≤ (y_sol u t : _ → ℝ) x ∧ (y_sol u t : _ → ℝ) x ≤ M) ∧
          (∀ t ∈ Icc τ T, (F_M (y_sol u t) : _ → ℝ) =ᵐ[volume.restrict
              (Ω : Set (EuclideanSpace ℝ (Fin d)))]
            fun x ↦ -ν x * ((y_sol u t : _ → ℝ) x) ^ 2 - δ * ρ ((y_sol u t : _ → ℝ) x)) ∧
          (∀ (v : ℝ → W1p volume Ω 2) (v' : ℝ → H),
            IsControlledWeakKPPH Ω (T - τ) D μ ν δ ρ y₀ (shiftControl τ u) v v' →
            (∀ s ∈ Icc 0 (T - τ), ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
              0 ≤ (W1p.value (v s) : _ → ℝ) x) →
            EqOn v yw (Icc 0 (T - τ)) ∧ v' =ᵐ[volume.restrict (Ioo 0 (T - τ))] yw')) ∧
        (∀ t ∈ Icc τ T, ‖y_sol u t‖ ≤ R)) ∧
      (∀ N, ∀ u ∈ U_ad,
        OptimalControl.IsGalerkinMildSolution e β N F_M (ContinuousLinearMap.id ℝ _) (T - τ)
          (W1p.value y₀) (shiftControl τ u) (shiftControl τ (yN_sol N u)) ∧
        (∀ t ∈ Icc τ T, yN_sol N u t ∈ OptimalControl.galerkinSubspace e N) ∧
        (∀ y₁, OptimalControl.IsGalerkinMildSolution e β N F_M (ContinuousLinearMap.id ℝ _)
          (T - τ) (W1p.value y₀) (shiftControl τ u) y₁ →
          EqOn y₁ (shiftControl τ (yN_sol N u)) (Icc 0 (T - τ))) ∧
        (∀ t ∈ Icc τ T, ‖yN_sol N u t‖ ≤ R)) := by
  intro hM0 H hKρ F_M U_ad R
  have hT' : 0 < T - τ := sub_pos.mpr hτT
  have hCu : 0 ≤ controlLinfBound Λ C := controlLinfBound_nonneg Λ C
  obtain ⟨S_L, e, φ, β, hgen, hgb, hanti, hlim, hle, hval, hweak, heig⟩ :=
    exists_kpphSemigroup_and_eigenbasis Ω μ hμ_meas hμ_bound hd hΩ hΩ_ne hD hMμ
  let U_shift : Set (ℝ → H) := shiftControl τ '' U_ad
  have hU_mem : ∀ u' ∈ U_shift, MemLp u' 2 (volume.restrict (Ioo 0 (T - τ))) := by
    rintro _ ⟨u, hu, rfl⟩; exact memLp_shiftControl_Ioo_of_mem_admissibleControls hu
  have hU_box : ∀ u' ∈ U_shift, ∀ᵐ s ∂volume.restrict (Ioo 0 (T - τ)),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        0 ≤ (u' s : _ → ℝ) x ∧ (u' s : _ → ℝ) x ≤ controlLinfBound Λ C := by
    rintro _ ⟨u, hu, rfl⟩; exact ae_box_shiftControl_Ioo_of_mem_admissibleControls hdisj hu
  obtain ⟨y_shift, yN_shift, hy_shift, hyN_shift⟩ :=
    existsUnique_kpph_mild_and_galerkin_uniform_bound hd hΩ hT' hD hM1 hMμ hνMin hνMax hCu hδ
      hMbar hμ_meas hμ_bound hν_meas hν_bound hν_lower hKρ.choose_spec hρ.2.2.1
      hρ.mem_Icc_zero_one S_L e φ β hanti hle hval hweak heig y₀ hy₀ U_shift hU_mem hU_box
  let y_sol := fun u ↦ unshiftControl τ (y_shift (shiftControl τ u))
  let yN_sol := fun N u ↦ unshiftControl τ (yN_shift N (shiftControl τ u))
  refine ⟨S_L, e, φ, β, y_sol, yN_sol, hgen, hgb, hanti, hlim, hle, hval, hweak, heig, ?_, ?_⟩
  · intro u hu
    have hu' : shiftControl τ u ∈ U_shift := ⟨u, hu, rfl⟩
    obtain ⟨hmild, huniq, hbd⟩ := hy_shift (shiftControl τ u) hu'
    have hshift_y : shiftControl τ (y_sol u) = y_shift (shiftControl τ u) := by
      simp only [y_sol, shiftControl_unshiftControl]
    rw [hshift_y]
    refine ⟨hmild, huniq, ?_, fun t ht ↦ ?_⟩
    · obtain ⟨yw, yw', hyw_exact, _, _, _, hyw_box, hyw_FM, hyw_uniq⟩ :=
        existsUnique_controlled_weakKPPH hd hΩ hT' hD hM1 hMμ hνMin hνMax hCu hδ hMbar
          hμ_meas hμ_bound hν_meas hν_bound hν_lower hKρ.choose_spec hρ.2.2.1
          (fun s ↦ (hρ.mem_Icc_zero_one s).1) y₀ hy₀ (hU_mem _ hu') (hU_box _ hu')
      have hyw_mild := isAbstractMildSolution_of_controlled_weakKPPH hT'.le hD hM0 hνMax
        hμ_meas hμ_bound hν_meas hν_bound hKρ.choose_spec (hρ.2.2.1 0 le_rfl)
        S_L e φ β hval hweak heig (hU_mem _ hu') hyw_exact hyw_box
      have hyw_eq := huniq _ hyw_mild
      have hts : ∀ t ∈ Icc τ T, t - τ ∈ Icc 0 (T - τ) :=
        fun _ ht ↦ ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 τ⟩
      refine ⟨yw, yw', hyw_exact,
        fun t ht ↦ by simpa [y_sol, unshiftControl_apply] using hyw_eq (hts t ht),
        fun t ht ↦ by
          have heq : y_sol u t = W1p.value (yw (t - τ)) := (hyw_eq (hts t ht)).symm
          rw [heq]; exact hyw_box (t - τ) (hts t ht),
        fun t ht ↦ by
          have heq : y_sol u t = W1p.value (yw (t - τ)) := (hyw_eq (hts t ht)).symm
          rw [heq]; exact (hyw_FM (t - τ) (hts t ht)).1,
        hyw_uniq⟩
    · exact hbd (t - τ) ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 τ⟩
  · intro N u hu
    have hu' : shiftControl τ u ∈ U_shift := ⟨u, hu, rfl⟩
    obtain ⟨hmildN, hmemN, huniqN, hbdN⟩ := hyN_shift N (shiftControl τ u) hu'
    have hshift_yN : shiftControl τ (yN_sol N u) = yN_shift N (shiftControl τ u) := by
      simp only [yN_sol, shiftControl_unshiftControl]
    rw [hshift_yN]
    refine ⟨hmildN,
      fun t ht ↦ hmemN (t - τ) ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 τ⟩,
      huniqN,
      fun t ht ↦ hbdN (t - τ) ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 τ⟩⟩

end UnshiftedSystem

/-! ### Section 3: Theorem 3.1 (Uniform Convergence, Optimal Value, and Control Error Estimates) -/

section Theorem31

variable {d K : ℕ}

private lemma integral_rpow_two_shift_eq {E : Type*} [NormedAddCommGroup E]
    (τ T : ℝ) (f g : ℝ → E) :
    ∫ s in (0 : ℝ)..(T - τ), ‖shiftControl τ f s - shiftControl τ g s‖ ^ (2 : ℝ) =
      ∫ t in τ..T, ‖f t - g t‖ ^ 2 := by
  have hcongr : ∫ s in (0 : ℝ)..(T - τ), ‖shiftControl τ f s - shiftControl τ g s‖ ^ (2 : ℝ) =
      ∫ s in (0 : ℝ)..(T - τ), ‖f (s + τ) - g (s + τ)‖ ^ 2 :=
    intervalIntegral.integral_congr fun s _ ↦ by
      simp only [shiftControl_apply, Real.rpow_two]
  rw [hcongr, intervalIntegral.integral_comp_add_right (fun t ↦ ‖f t - g t‖ ^ 2) τ,
    zero_add, sub_add_cancel]

private lemma integral_norm_perp_sq_shift_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (e : HilbertBasis ℕ ℝ H) (N : ℕ)
    (τ T : ℝ) (y : ℝ → H) :
    ∫ s in (0 : ℝ)..(T - τ),
        ‖OptimalControl.galerkinProjPerp e N (shiftControl τ y s)‖ ^ 2 =
      ∫ t in τ..T, ‖OptimalControl.galerkinProjPerp e N (y t)‖ ^ 2 := by
  simp only [shiftControl_apply]
  rw [intervalIntegral.integral_comp_add_right
    (fun t ↦ ‖OptimalControl.galerkinProjPerp e N (y t)‖ ^ 2) τ, zero_add, sub_add_cancel]

private lemma intervalIntegrable_kpphTrackingLoss_shift {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {τ T : ℝ} (hτT : τ ≤ T)
    (pTarget : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {y : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hy : ContinuousOn y (Icc 0 (T - τ))) :
    IntervalIntegrable (fun s ↦ kpphTrackingLoss pTarget (y s)) volume 0 (T - τ) := by
  have hcont : ContinuousOn (fun s ↦ (1 / 2 : ℝ) * ‖y s - pTarget‖ ^ 2) (Icc 0 (T - τ)) :=
    continuousOn_const.mul (((hy.sub continuousOn_const).norm).pow 2)
  simpa only [kpphTrackingLoss_apply] using hcont.intervalIntegrable_of_Icc (sub_nonneg.mpr hτT)

private lemma intervalIntegrable_kpphControlEffort_shift {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {τ T : ℝ} (hτT : τ ≤ T) (κ : ℝ)
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hu : MemLp u 2 (volume.restrict (Icc τ T))) :
    IntervalIntegrable (fun s ↦ kpphControlEffort κ (shiftControl τ u s)) volume 0 (T - τ) := by
  have hcomp := (intervalIntegrable_norm_sq_of_memLp hτT hu).comp_add_right τ
  rw [sub_self] at hcomp
  simpa only [kpphControlEffort_apply, shiftControl_apply] using hcomp.const_mul (κ / 2)

private lemma kpphCost_eq_abstract_of_continuousOn_shift {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {τ T : ℝ} (hτT : τ ≤ T) (κ : ℝ)
    (pTarget : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {y u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hy : ContinuousOn (shiftControl τ y) (Icc 0 (T - τ)))
    (hu : MemLp u 2 (volume.restrict (Icc τ T))) :
    kpphCost τ T κ pTarget y u =
      OptimalControl.abstractControlCost (kpphTrackingLoss pTarget) (kpphControlEffort κ)
        (T - τ) (shiftControl τ y) (shiftControl τ u) :=
  kpphCost_eq_abstractControlCost_shift τ T κ pTarget y u
    ((((continuousOn_unshift_of_shift hy).sub continuousOn_const).norm).pow 2
      |>.intervalIntegrable_of_Icc hτT)
    (intervalIntegrable_norm_sq_of_memLp hτT hu)

/-- **Theorem 3.1 (Uniform-in-control Galerkin state convergence,
eq. (3.15)).** The `N`-mode Galerkin trajectories `yN_sol N u` converge
uniformly over `(u, t) ∈ U_ad × [τ, T]` in `L²(Ω)` to the controlled KPPH mild trajectories
`y_sol u`. -/
theorem thm_cve_KPP_uniform_state_conv {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {τ T M νMax δ R : ℝ} (hτT : τ ≤ T) (hM : 0 ≤ M) (hνMax : 0 ≤ νMax) (hR : 0 ≤ R)
    {ν : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ → ℝ} {Kρ : ℝ≥0}
    (hν_meas : AEStronglyMeasurable ν (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hν_bound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖ν x‖ ≤ νMax)
    (hρ_lip : LipschitzWith Kρ ρ) (hρ0 : ρ 0 = 0)
    {Λ : Fin K → Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : ∀ j, MeasurableSet (Λ j)) (hsub : ∀ j, Λ j ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hfin : ∀ j, volume (Λ j) ≠ ⊤) (hpos : ∀ j, 0 < volume.real (Λ j))
    (hdisj : Pairwise fun i j ↦ Disjoint (Λ i) (Λ j))
    {C : Fin K → ℝ}
    (S_L : StronglyContinuousSemigroup
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (e : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {β : ℕ → ℝ} (hβ_anti : Antitone β) (hβ_lim : Tendsto β atTop atBot)
    (heig : ∀ k, ∃ hk : e k ∈ S_L.domain,
      S_L.generator ⟨e k, by rw [S_L.generator_domain]; exact hk⟩ = β k • e k)
    {y₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {y_sol : (ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) →
      ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {yN_sol : ℕ → (ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) →
      ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hy_mild : ∀ u ∈ admissibleControls Ω Λ hmeas hfin τ T C,
      OptimalControl.IsAbstractMildSolution S_L
        (kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip hρ0 hM)
        (ContinuousLinearMap.id ℝ _) (T - τ) y₀ (shiftControl τ u) (shiftControl τ (y_sol u)))
    (hyN_mild : ∀ N, ∀ u ∈ admissibleControls Ω Λ hmeas hfin τ T C,
      OptimalControl.IsGalerkinMildSolution e β N
        (kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip hρ0 hM)
        (ContinuousLinearMap.id ℝ _) (T - τ) y₀ (shiftControl τ u) (shiftControl τ (yN_sol N u)))
    (hyR : ∀ u ∈ admissibleControls Ω Λ hmeas hfin τ T C, ∀ t ∈ Icc τ T, ‖y_sol u t‖ ≤ R)
    (hyNR : ∀ N, ∀ u ∈ admissibleControls Ω Λ hmeas hfin τ T C, ∀ t ∈ Icc τ T,
      ‖yN_sol N u t‖ ≤ R) :
    let U_ad := admissibleControls Ω Λ hmeas hfin τ T C
    (∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ u ∈ U_ad, ∀ t ∈ Icc τ T,
      ‖yN_sol N u t - y_sol u t‖ < η) ∧
    Tendsto (fun N ↦ ⨆ u : U_ad, ⨆ t : Icc τ T, ‖yN_sol N u.1 t.1 - y_sol u.1 t.1‖)
      atTop (𝓝 0) := by
  intro U_ad
  let F_M := kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip hρ0 hM
  let L_F := kpphTruncLipConst M νMax δ Kρ
  let M_C := Real.sqrt (∑ j : Fin K, (C j) ^ 2)
  have hL_F : 0 ≤ L_F := kpphTruncLipConst_nonneg hM hνMax δ Kρ
  let U_shift := shiftControl τ '' U_ad
  let y_shift := fun u' ↦ shiftControl τ (y_sol (unshiftControl τ u'))
  let yN_shift := fun N u' ↦ shiftControl τ (yN_sol N (unshiftControl τ u'))
  have hconv := (OptimalControl.tendsto_sup_norm_galerkin_sub_mildSolution S_L e hβ_anti hβ_lim
    heig (F := F_M) (C := ContinuousLinearMap.id ℝ _) (T := T - τ) (R := R) (L_F := L_F)
    (M_F := L_F * R) (M_C := M_C) (y₀ := y₀) (U_ad := U_shift) (y := y_shift) (yN := yN_shift)
    (sub_nonneg.mpr hτT) hL_F
    (isBallLipschitzOn_kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip hρ0 hM R)
    (mul_nonneg hL_F hR) (Real.sqrt_nonneg _)
    (by rintro _ ⟨u, hu, rfl⟩; simpa only [y_shift, unshiftControl_shiftControl] using hy_mild u hu)
    (by rintro N _ ⟨u, hu, rfl⟩
        simpa only [yN_shift, unshiftControl_shiftControl] using hyN_mild N u hu)
    (by rintro _ ⟨u, hu, rfl⟩ s hs
        simpa only [y_shift, unshiftControl_shiftControl, shiftControl_apply] using
          hyR u hu (s + τ) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (by rintro N _ ⟨u, hu, rfl⟩ s hs
        simpa only [yN_shift, unshiftControl_shiftControl, shiftControl_apply] using
          hyNR N u hu (s + τ) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (by rintro _ ⟨u, hu, rfl⟩ s hs
        refine norm_kpphTruncNonlin_le_of_norm_le Ω hνMax hν_meas hν_bound δ hρ_lip hρ0 hM ?_
        simpa only [y_shift, unshiftControl_shiftControl, shiftControl_apply] using
          hyR u hu (s + τ) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (by rintro _ ⟨u, hu, rfl⟩
        simpa only [ContinuousLinearMap.id_apply] using
          shifted_admissibleControls_ae_norm_le hsub hpos hdisj hu)).1
  have hunif : ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ u ∈ U_ad, ∀ t ∈ Icc τ T,
      ‖yN_sol N u t - y_sol u t‖ < η := fun η hη ↦ by
    obtain ⟨N₀, hN₀⟩ := hconv η hη
    refine ⟨N₀, fun N hN u hu t ht ↦ ?_⟩
    simpa [y_shift, yN_shift, shiftControl_apply] using
      hN₀ N hN (shiftControl τ u) ⟨u, hu, rfl⟩ (t - τ)
        ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 τ⟩
  refine ⟨hunif, Metric.tendsto_atTop.mpr fun η hη ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := hunif (η / 2) (half_pos hη)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hsup_nn : 0 ≤ ⨆ u : U_ad, ⨆ t : Icc τ T, ‖yN_sol N u.1 t.1 - y_sol u.1 t.1‖ :=
    Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hsup_le : (⨆ u : U_ad, ⨆ t : Icc τ T, ‖yN_sol N u.1 t.1 - y_sol u.1 t.1‖) ≤ η / 2 :=
    Real.iSup_le (fun u ↦ Real.iSup_le (fun t ↦ (hN₀ N hN u.1 u.2 t.1 t.2).le) (half_pos hη).le)
      (half_pos hη).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]; linarith

/-- **Theorem 3.1 (Convergence of Galerkin optimal values).**
Both Section 3.1's projected Galerkin optimal value (`target = Π_N pTarget`) and Appendix A's
unprojected Galerkin optimal value (`target = pTarget`) converge to the exact KPPH optimal value
as `N → ∞`. -/
theorem thm_cve_KPP_optimalValue_tendsto {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {τ T M νMax δ R : ℝ} (hτT : τ ≤ T) (hM : 0 ≤ M) (hνMax : 0 ≤ νMax) (hR : 0 ≤ R)
    {ν : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ → ℝ} {Kρ : ℝ≥0}
    (hν_meas : AEStronglyMeasurable ν (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hν_bound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖ν x‖ ≤ νMax)
    (hρ_lip : LipschitzWith Kρ ρ) (hρ0 : ρ 0 = 0)
    {Λ : Fin K → Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : ∀ j, MeasurableSet (Λ j)) (hsub : ∀ j, Λ j ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hfin : ∀ j, volume (Λ j) ≠ ⊤) (hpos : ∀ j, 0 < volume.real (Λ j))
    (hdisj : Pairwise fun i j ↦ Disjoint (Λ i) (Λ j))
    {C : Fin K → ℝ}
    (S_L : StronglyContinuousSemigroup
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (e : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {β : ℕ → ℝ} (hβ_anti : Antitone β) (hβ_lim : Tendsto β atTop atBot)
    (heig : ∀ k, ∃ hk : e k ∈ S_L.domain,
      S_L.generator ⟨e k, by rw [S_L.generator_domain]; exact hk⟩ = β k • e k)
    {y₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {y_sol : (ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) →
      ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {yN_sol : ℕ → (ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) →
      ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hy_mild : ∀ u ∈ admissibleControls Ω Λ hmeas hfin τ T C,
      OptimalControl.IsAbstractMildSolution S_L
        (kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip hρ0 hM)
        (ContinuousLinearMap.id ℝ _) (T - τ) y₀ (shiftControl τ u) (shiftControl τ (y_sol u)))
    (hyN_mild : ∀ N, ∀ u ∈ admissibleControls Ω Λ hmeas hfin τ T C,
      OptimalControl.IsGalerkinMildSolution e β N
        (kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip hρ0 hM)
        (ContinuousLinearMap.id ℝ _) (T - τ) y₀ (shiftControl τ u) (shiftControl τ (yN_sol N u)))
    (hyN_mem : ∀ N, ∀ u ∈ admissibleControls Ω Λ hmeas hfin τ T C, ∀ t ∈ Icc τ T,
      yN_sol N u t ∈ OptimalControl.galerkinSubspace e N)
    (hyR : ∀ u ∈ admissibleControls Ω Λ hmeas hfin τ T C, ∀ t ∈ Icc τ T, ‖y_sol u t‖ ≤ R)
    (hyNR : ∀ N, ∀ u ∈ admissibleControls Ω Λ hmeas hfin τ T C, ∀ t ∈ Icc τ T,
      ‖yN_sol N u t‖ ≤ R)
    (κ : ℝ) (pTarget : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {uStar : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {uNStar : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (huStar : uStar ∈ admissibleControls Ω Λ hmeas hfin τ T C)
    (huNStar : ∀ N, uNStar N ∈ admissibleControls Ω Λ hmeas hfin τ T C)
    (hopt : ∀ v ∈ admissibleControls Ω Λ hmeas hfin τ T C,
      kpphCost τ T κ pTarget (y_sol uStar) uStar ≤ kpphCost τ T κ pTarget (y_sol v) v)
    (hoptN : ∀ N, ∀ v ∈ admissibleControls Ω Λ hmeas hfin τ T C,
      kpphCost τ T κ (OptimalControl.galerkinProj e N pTarget) (yN_sol N (uNStar N)) (uNStar N) ≤
        kpphCost τ T κ (OptimalControl.galerkinProj e N pTarget) (yN_sol N v) v) :
    Tendsto
        (fun N ↦ kpphCost τ T κ (OptimalControl.galerkinProj e N pTarget)
          (yN_sol N (uNStar N)) (uNStar N))
        atTop (𝓝 (kpphCost τ T κ pTarget (y_sol uStar) uStar)) ∧
    Tendsto
        (fun N ↦ kpphCost τ T κ pTarget (yN_sol N (uNStar N)) (uNStar N))
        atTop (𝓝 (kpphCost τ T κ pTarget (y_sol uStar) uStar)) := by
  let U_ad := admissibleControls Ω Λ hmeas hfin τ T C
  let F_M := kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip hρ0 hM
  let L_F := kpphTruncLipConst M νMax δ Kρ
  have hL_F : 0 ≤ L_F := kpphTruncLipConst_nonneg hM hνMax δ Kρ
  have hyN_cont : ∀ N, ∀ u ∈ U_ad, ContinuousOn (yN_sol N u) (Icc τ T) := fun N u hu ↦
    continuousOn_unshift_of_shift (hyN_mild N u hu).2.1
  have hcost_y : ∀ u ∈ U_ad, kpphCost τ T κ pTarget (y_sol u) u =
      OptimalControl.abstractControlCost (kpphTrackingLoss pTarget) (kpphControlEffort κ)
        (T - τ) (shiftControl τ (y_sol u)) (shiftControl τ u) := fun u hu ↦
    kpphCost_eq_abstract_of_continuousOn_shift hτT κ pTarget (hy_mild u hu).2.1 hu.1
  have hcost_yN : ∀ N, ∀ u ∈ U_ad, kpphCost τ T κ pTarget (yN_sol N u) u =
      OptimalControl.abstractControlCost (kpphTrackingLoss pTarget) (kpphControlEffort κ)
        (T - τ) (shiftControl τ (yN_sol N u)) (shiftControl τ u) := fun N u hu ↦
    kpphCost_eq_abstract_of_continuousOn_shift hτT κ pTarget (hyN_mild N u hu).2.1 hu.1
  have hoptN_full : ∀ N, ∀ v ∈ U_ad,
      kpphCost τ T κ pTarget (yN_sol N (uNStar N)) (uNStar N) ≤
        kpphCost τ T κ pTarget (yN_sol N v) v := fun N ↦
    (isMinOn_kpphCost_proj_iff e N hτT κ pTarget (hyN_mem N) (hyN_cont N) (huNStar N)).mp (hoptN N)
  let U_shift := shiftControl τ '' U_ad
  let y_shift := fun u' ↦ shiftControl τ (y_sol (unshiftControl τ u'))
  let yN_shift := fun N u' ↦ shiftControl τ (yN_sol N (unshiftControl τ u'))
  have hlim_abs := OptimalControl.tendsto_galerkin_optimalValue S_L e hβ_anti hβ_lim heig
    (F := F_M) (C := ContinuousLinearMap.id ℝ _) (G := kpphTrackingLoss pTarget)
    (E := kpphControlEffort κ) (T := T - τ) (R := R) (L_F := L_F) (L_G := R + ‖pTarget‖)
    (M_F := L_F * R) (M_C := Real.sqrt (∑ j : Fin K, (C j) ^ 2)) (y₀ := y₀) (U_ad := U_shift)
    (y := y_shift) (yN := yN_shift) (uStar := shiftControl τ uStar)
    (uNStar := fun N ↦ shiftControl τ (uNStar N)) (sub_nonneg.mpr hτT) hL_F
    (isBallLipschitzOn_kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip hρ0 hM R)
    (add_nonneg hR (norm_nonneg pTarget)) (isBallLipschitzOn_kpphTrackingLoss pTarget R)
    (mul_nonneg hL_F hR) (Real.sqrt_nonneg _)
    ⟨uStar, huStar, rfl⟩ (fun N ↦ ⟨uNStar N, huNStar N, rfl⟩)
    (by rintro _ ⟨u, hu, rfl⟩; simpa only [y_shift, unshiftControl_shiftControl] using hy_mild u hu)
    (by rintro N _ ⟨u, hu, rfl⟩
        simpa only [yN_shift, unshiftControl_shiftControl] using hyN_mild N u hu)
    (by rintro _ ⟨u, hu, rfl⟩ s hs
        simpa only [y_shift, unshiftControl_shiftControl, shiftControl_apply] using
          hyR u hu (s + τ) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (by rintro N _ ⟨u, hu, rfl⟩ s hs
        simpa only [yN_shift, unshiftControl_shiftControl, shiftControl_apply] using
          hyNR N u hu (s + τ) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (by rintro _ ⟨u, hu, rfl⟩ s hs
        refine norm_kpphTruncNonlin_le_of_norm_le Ω hνMax hν_meas hν_bound δ hρ_lip hρ0 hM ?_
        simpa only [y_shift, unshiftControl_shiftControl, shiftControl_apply] using
          hyR u hu (s + τ) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (by rintro _ ⟨u, hu, rfl⟩
        simpa only [ContinuousLinearMap.id_apply] using
          shifted_admissibleControls_ae_norm_le hsub hpos hdisj hu)
    (by rintro _ ⟨u, hu, rfl⟩
        simpa only [y_shift, unshiftControl_shiftControl] using
          intervalIntegrable_kpphTrackingLoss_shift hτT pTarget (hy_mild u hu).2.1)
    (by rintro N _ ⟨u, hu, rfl⟩
        simpa only [yN_shift, unshiftControl_shiftControl] using
          intervalIntegrable_kpphTrackingLoss_shift hτT pTarget (hyN_mild N u hu).2.1)
    (by rintro _ ⟨u, hu, rfl⟩; exact intervalIntegrable_kpphControlEffort_shift hτT κ hu.1)
    (by rintro _ ⟨v, hv, rfl⟩
        simpa only [y_shift, unshiftControl_shiftControl, ← hcost_y uStar huStar, ← hcost_y v hv]
          using hopt v hv)
    (by rintro N _ ⟨v, hv, rfl⟩
        simpa only [yN_shift, unshiftControl_shiftControl, ← hcost_yN N (uNStar N) (huNStar N),
          ← hcost_yN N v hv] using hoptN_full N v hv)
  simp only [y_shift, unshiftControl_shiftControl] at hlim_abs
  have hlim_full : Tendsto (fun N ↦ kpphCost τ T κ pTarget (yN_sol N (uNStar N)) (uNStar N))
      atTop (𝓝 (kpphCost τ T κ pTarget (y_sol uStar) uStar)) := by
    rw [hcost_y uStar huStar]
    exact hlim_abs.congr fun N ↦ by
      simpa only [yN_shift, unshiftControl_shiftControl] using
        (hcost_yN N (uNStar N) (huNStar N)).symm
  have hperp_lim : Tendsto
      (fun N ↦ ((T - τ) / 2) * ‖OptimalControl.galerkinProjPerp e N pTarget‖ ^ 2) atTop (𝓝 0) := by
    simpa only [norm_zero, zero_pow two_ne_zero, mul_zero] using
      (((OptimalControl.tendsto_galerkinProjPerp e pTarget).norm).pow 2).const_mul ((T - τ) / 2)
  have hlim_proj : Tendsto
      (fun N ↦ kpphCost τ T κ (OptimalControl.galerkinProj e N pTarget)
        (yN_sol N (uNStar N)) (uNStar N))
      atTop (𝓝 (kpphCost τ T κ pTarget (y_sol uStar) uStar)) := by
    have hsub := hlim_full.sub hperp_lim
    rw [sub_zero] at hsub
    exact hsub.congr fun N ↦ by
      linarith [kpphCost_eq_proj_add_perp e N hτT κ pTarget (u := uNStar N)
        (hyN_mem N (uNStar N) (huNStar N)) (hyN_cont N (uNStar N) (huNStar N))]
  exact ⟨hlim_proj, hlim_full⟩

/-- **Theorem 3.1 (Optimal control error estimate, uniform tail vanishing, and `L²` convergence;
eq. (3.13), eq. (3.14)).**
Under the local quadratic growth condition eq. (A.14) on a neighborhood `W ⊆ U_ad`
of `uStar`, proves:
1. the quantitative `L²` optimal control error estimate controlled by `√(∫ ε₁)` and `√(∫ ε₂)`,
2. uniform vanishing `sup_{t ∈ [τ, T]} ε_j(N, t) → 0` for `j = 1, 2`,
3. strong `L²` convergence `∫_τ^T ‖uStar t - uNStar N t‖² dt → 0` when `uNStar N ∈ W` eventually.
-/
theorem thm_cve_KPP_control_error_estimate {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {τ T M νMax δ R : ℝ} (hτT : τ ≤ T) (hM : 0 ≤ M) (hνMax : 0 ≤ νMax) (hR : 0 ≤ R)
    {ν : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ → ℝ} {Kρ : ℝ≥0}
    (hν_meas : AEStronglyMeasurable ν (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hν_bound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖ν x‖ ≤ νMax)
    (hρ_lip : LipschitzWith Kρ ρ) (hρ0 : ρ 0 = 0)
    {Λ : Fin K → Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : ∀ j, MeasurableSet (Λ j)) (hsub : ∀ j, Λ j ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hfin : ∀ j, volume (Λ j) ≠ ⊤) (hpos : ∀ j, 0 < volume.real (Λ j))
    (hdisj : Pairwise fun i j ↦ Disjoint (Λ i) (Λ j))
    {C : Fin K → ℝ}
    (S_L : StronglyContinuousSemigroup
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (e : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {β : ℕ → ℝ} (hβ_anti : Antitone β) (hβ_lim : Tendsto β atTop atBot)
    (heig : ∀ k, ∃ hk : e k ∈ S_L.domain,
      S_L.generator ⟨e k, by rw [S_L.generator_domain]; exact hk⟩ = β k • e k)
    {y₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {y_sol : (ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) →
      ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {yN_sol : ℕ → (ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) →
      ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hy_mild : ∀ u ∈ admissibleControls Ω Λ hmeas hfin τ T C,
      OptimalControl.IsAbstractMildSolution S_L
        (kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip hρ0 hM)
        (ContinuousLinearMap.id ℝ _) (T - τ) y₀ (shiftControl τ u) (shiftControl τ (y_sol u)))
    (hyN_mild : ∀ N, ∀ u ∈ admissibleControls Ω Λ hmeas hfin τ T C,
      OptimalControl.IsGalerkinMildSolution e β N
        (kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip hρ0 hM)
        (ContinuousLinearMap.id ℝ _) (T - τ) y₀ (shiftControl τ u) (shiftControl τ (yN_sol N u)))
    (hyN_mem : ∀ N, ∀ u ∈ admissibleControls Ω Λ hmeas hfin τ T C, ∀ t ∈ Icc τ T,
      yN_sol N u t ∈ OptimalControl.galerkinSubspace e N)
    (hyR : ∀ u ∈ admissibleControls Ω Λ hmeas hfin τ T C, ∀ t ∈ Icc τ T, ‖y_sol u t‖ ≤ R)
    (hyNR : ∀ N, ∀ u ∈ admissibleControls Ω Λ hmeas hfin τ T C, ∀ t ∈ Icc τ T,
      ‖yN_sol N u t‖ ≤ R)
    (κ : ℝ) (pTarget : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {uStar : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {uNStar : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {W : Set (ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))} {σ : ℝ}
    (hW : W ⊆ admissibleControls Ω Λ hmeas hfin τ T C)
    (huStar : uStar ∈ admissibleControls Ω Λ hmeas hfin τ T C)
    (huNStar : ∀ N, uNStar N ∈ admissibleControls Ω Λ hmeas hfin τ T C)
    (hoptN : ∀ N, ∀ v ∈ admissibleControls Ω Λ hmeas hfin τ T C,
      kpphCost τ T κ (OptimalControl.galerkinProj e N pTarget) (yN_sol N (uNStar N)) (uNStar N) ≤
        kpphCost τ T κ (OptimalControl.galerkinProj e N pTarget) (yN_sol N v) v)
    (hσ : 0 < σ)
    (hgrowth : ∀ v ∈ W,
      σ * (∫ t in τ..T, ‖uStar t - v t‖ ^ 2) ≤
        kpphCost τ T κ pTarget (y_sol v) v - kpphCost τ T κ pTarget (y_sol uStar) uStar) :
    let ε₁ : ℕ → ℝ → ℝ := fun N t ↦ ‖OptimalControl.galerkinProjPerp e N (y_sol uStar t)‖ ^ 2
    let ε₂ : ℕ → ℝ → ℝ := fun N t ↦ ‖OptimalControl.galerkinProjPerp e N (y_sol (uNStar N) t)‖ ^ 2
    (∃ C_err > 0, ∀ N, uNStar N ∈ W →
      (∫ t in τ..T, ‖uStar t - uNStar N t‖ ^ 2) ≤
        C_err * (Real.sqrt (T - τ) + (T - τ)) *
          (Real.sqrt (∫ t in τ..T, ε₁ N t) + Real.sqrt (∫ t in τ..T, ε₂ N t))) ∧
    (Tendsto (fun N ↦ ⨆ t : Icc τ T, ε₁ N t.1) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ ⨆ t : Icc τ T, ε₂ N t.1) atTop (𝓝 0)) ∧
    ((∀ᶠ N in atTop, uNStar N ∈ W) →
      Tendsto (fun N ↦ ∫ t in τ..T, ‖uStar t - uNStar N t‖ ^ 2) atTop (𝓝 0)) := by
  intro ε₁ ε₂
  let U_ad := admissibleControls Ω Λ hmeas hfin τ T C
  let F_M := kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip hρ0 hM
  let L_F := kpphTruncLipConst M νMax δ Kρ
  let L_G := R + ‖pTarget‖
  let M_C := Real.sqrt (∑ j : Fin K, (C j) ^ 2)
  have hT' : 0 ≤ T - τ := sub_nonneg.mpr hτT
  have hL_F : 0 ≤ L_F := kpphTruncLipConst_nonneg hM hνMax δ Kρ
  have hL_G : 0 ≤ L_G := add_nonneg hR (norm_nonneg pTarget)
  have hyN_cont : ∀ N, ∀ u ∈ U_ad, ContinuousOn (yN_sol N u) (Icc τ T) := fun N u hu ↦
    continuousOn_unshift_of_shift (hyN_mild N u hu).2.1
  have hcost_y : ∀ u ∈ U_ad, kpphCost τ T κ pTarget (y_sol u) u =
      OptimalControl.abstractControlCost (kpphTrackingLoss pTarget) (kpphControlEffort κ)
        (T - τ) (shiftControl τ (y_sol u)) (shiftControl τ u) := fun u hu ↦
    kpphCost_eq_abstract_of_continuousOn_shift hτT κ pTarget (hy_mild u hu).2.1 hu.1
  have hcost_yN : ∀ N, ∀ u ∈ U_ad, kpphCost τ T κ pTarget (yN_sol N u) u =
      OptimalControl.abstractControlCost (kpphTrackingLoss pTarget) (kpphControlEffort κ)
        (T - τ) (shiftControl τ (yN_sol N u)) (shiftControl τ u) := fun N u hu ↦
    kpphCost_eq_abstract_of_continuousOn_shift hτT κ pTarget (hyN_mild N u hu).2.1 hu.1
  have hoptN_full : ∀ N, ∀ v ∈ U_ad,
      kpphCost τ T κ pTarget (yN_sol N (uNStar N)) (uNStar N) ≤
        kpphCost τ T κ pTarget (yN_sol N v) v := fun N ↦
    (isMinOn_kpphCost_proj_iff e N hτT κ pTarget (hyN_mem N) (hyN_cont N) (huNStar N)).mp (hoptN N)
  let U_shift := shiftControl τ '' U_ad
  let W_shift := shiftControl τ '' W
  let y_shift := fun u' ↦ shiftControl τ (y_sol (unshiftControl τ u'))
  let yN_shift := fun N u' ↦ shiftControl τ (yN_sol N (unshiftControl τ u'))
  have hy_sh : ∀ u' ∈ U_shift, OptimalControl.IsAbstractMildSolution S_L F_M
      (ContinuousLinearMap.id ℝ _) (T - τ) y₀ u' (y_shift u') := by
    rintro _ ⟨u, hu, rfl⟩; simpa only [y_shift, unshiftControl_shiftControl] using hy_mild u hu
  have hyN_sh : ∀ N, ∀ u' ∈ U_shift, OptimalControl.IsGalerkinMildSolution e β N F_M
      (ContinuousLinearMap.id ℝ _) (T - τ) y₀ u' (yN_shift N u') := by
    rintro N _ ⟨u, hu, rfl⟩
    simpa only [yN_shift, unshiftControl_shiftControl] using hyN_mild N u hu
  have hyR_sh : ∀ u' ∈ U_shift, ∀ s ∈ Icc 0 (T - τ), ‖y_shift u' s‖ ≤ R := by
    rintro _ ⟨u, hu, rfl⟩ s hs
    simpa only [y_shift, unshiftControl_shiftControl, shiftControl_apply] using
      hyR u hu (s + τ) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hyNR_sh : ∀ N, ∀ u' ∈ U_shift, ∀ s ∈ Icc 0 (T - τ), ‖yN_shift N u' s‖ ≤ R := by
    rintro N _ ⟨u, hu, rfl⟩ s hs
    simpa only [yN_shift, unshiftControl_shiftControl, shiftControl_apply] using
      hyNR N u hu (s + τ) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hFy_sh : ∀ u' ∈ U_shift, ∀ s ∈ Icc 0 (T - τ), ‖F_M (y_shift u' s)‖ ≤ L_F * R := by
    rintro _ ⟨u, hu, rfl⟩ s hs
    refine norm_kpphTruncNonlin_le_of_norm_le Ω hνMax hν_meas hν_bound δ hρ_lip hρ0 hM ?_
    simpa only [y_shift, unshiftControl_shiftControl, shiftControl_apply] using
      hyR u hu (s + τ) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hCu_sh : ∀ u' ∈ U_shift,
      ∀ᵐ s ∂volume.restrict (Ioc 0 (T - τ)), ‖ContinuousLinearMap.id ℝ _ (u' s)‖ ≤ M_C := by
    rintro _ ⟨u, hu, rfl⟩
    simpa only [ContinuousLinearMap.id_apply] using
      shifted_admissibleControls_ae_norm_le hsub hpos hdisj hu
  have hGy_sh : ∀ u' ∈ U_shift,
      IntervalIntegrable (fun s ↦ kpphTrackingLoss pTarget (y_shift u' s)) volume 0 (T - τ) := by
    rintro _ ⟨u, hu, rfl⟩
    simpa only [y_shift, unshiftControl_shiftControl] using
      intervalIntegrable_kpphTrackingLoss_shift hτT pTarget (hy_mild u hu).2.1
  have hGyN_sh : ∀ N, ∀ u' ∈ U_shift,
      IntervalIntegrable (fun s ↦ kpphTrackingLoss pTarget (yN_shift N u' s))
        volume 0 (T - τ) := by
    rintro N _ ⟨u, hu, rfl⟩
    simpa only [yN_shift, unshiftControl_shiftControl] using
      intervalIntegrable_kpphTrackingLoss_shift hτT pTarget (hyN_mild N u hu).2.1
  have hEu_sh : ∀ u' ∈ U_shift,
      IntervalIntegrable (fun s ↦ kpphControlEffort κ (u' s)) volume 0 (T - τ) := by
    rintro _ ⟨u, hu, rfl⟩; exact intervalIntegrable_kpphControlEffort_shift hτT κ hu.1
  have hoptN_sh : ∀ N, ∀ v' ∈ U_shift,
      OptimalControl.abstractControlCost (kpphTrackingLoss pTarget) (kpphControlEffort κ) (T - τ)
          (yN_shift N (shiftControl τ (uNStar N))) (shiftControl τ (uNStar N)) ≤
        OptimalControl.abstractControlCost (kpphTrackingLoss pTarget) (kpphControlEffort κ) (T - τ)
          (yN_shift N v') v' := by
    rintro N _ ⟨v, hv, rfl⟩
    simpa only [yN_shift, unshiftControl_shiftControl, ← hcost_yN N (uNStar N) (huNStar N),
      ← hcost_yN N v hv] using hoptN_full N v hv
  have hgrowth_sh : ∀ v' ∈ W_shift,
      σ * (∫ s in (0 : ℝ)..(T - τ), ‖shiftControl τ uStar s - v' s‖ ^ (2 : ℝ)) ≤
        OptimalControl.abstractControlCost (kpphTrackingLoss pTarget) (kpphControlEffort κ) (T - τ)
            (y_shift v') v' -
          OptimalControl.abstractControlCost (kpphTrackingLoss pTarget) (kpphControlEffort κ)
            (T - τ) (y_shift (shiftControl τ uStar)) (shiftControl τ uStar) := by
    rintro _ ⟨v, hv, rfl⟩
    rw [integral_rpow_two_shift_eq]
    simpa only [y_shift, unshiftControl_shiftControl, ← hcost_y v (hW hv),
      ← hcost_y uStar huStar] using hgrowth v hv
  refine ⟨?_, ?_, ?_⟩
  · let M_T := Real.exp (max (β 0) 0 * (T - τ))
    let γ := M_T * L_F * Real.exp (M_T * L_F * (T - τ)) * Real.sqrt (T - τ)
    let C_err := (2 / σ) * (L_G + 1) * max 1 γ
    have hC_pos : 0 < C_err := by
      have : (0 : ℝ) < max 1 γ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have : 0 < L_G + 1 := by linarith
      positivity
    refine ⟨C_err, hC_pos, fun N hNW ↦ ?_⟩
    have herr := OptimalControl.galerkin_optimalControl_error_estimate S_L e hβ_anti heig N
      (F := F_M) (C := ContinuousLinearMap.id ℝ _) (G := kpphTrackingLoss pTarget)
      (E := kpphControlEffort κ) (T := T - τ) (R := R) (L_F := L_F) (L_G := L_G) (σ := σ)
      (q := (2 : ℝ)) (y₀ := y₀) (U_ad := U_shift) (W := W_shift) (y := y_shift)
      (yN := yN_shift N) (uStar := shiftControl τ uStar) (uNStar := shiftControl τ (uNStar N))
      (Set.image_mono hW) ⟨uStar, huStar, rfl⟩ ⟨uNStar N, hNW, rfl⟩ hy_sh (hyN_sh N) hyR_sh
      (hyNR_sh N) hL_F
      (isBallLipschitzOn_kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip hρ0 hM R)
      hL_G (isBallLipschitzOn_kpphTrackingLoss pTarget R) hGy_sh (hGyN_sh N) hEu_sh (hoptN_sh N)
      hσ hgrowth_sh
    dsimp only at herr
    rw [integral_rpow_two_shift_eq,
      show ∫ s in (0 : ℝ)..(T - τ),
          ‖OptimalControl.galerkinProjPerp e N (y_shift (shiftControl τ uStar) s)‖ ^ 2 =
          ∫ t in τ..T, ε₁ N t by
        simpa only [y_shift, unshiftControl_shiftControl, ε₁] using
          integral_norm_perp_sq_shift_eq e N τ T (y_sol uStar),
      show ∫ s in (0 : ℝ)..(T - τ),
          ‖OptimalControl.galerkinProjPerp e N (y_shift (shiftControl τ (uNStar N)) s)‖ ^ 2 =
          ∫ t in τ..T, ε₂ N t by
        simpa only [y_shift, unshiftControl_shiftControl, ε₂] using
          integral_norm_perp_sq_shift_eq e N τ T (y_sol (uNStar N))] at herr
    have hfac1 : Real.sqrt (T - τ) + γ * (T - τ) ≤ max 1 γ * (Real.sqrt (T - τ) + (T - τ)) := by
      have h1 := mul_le_mul_of_nonneg_right (le_max_left 1 γ) (Real.sqrt_nonneg (T - τ))
      have h2 := mul_le_mul_of_nonneg_right (le_max_right 1 γ) hT'
      linarith
    have hfac1_nn : 0 ≤ Real.sqrt (T - τ) + γ * (T - τ) := by
      have : 0 ≤ γ := by dsimp only [γ, M_T]; positivity
      positivity
    have hstep1 : (1 / σ) * L_G * (Real.sqrt (T - τ) + γ * (T - τ)) ≤
        (1 / σ) * (L_G + 1) * (max 1 γ * (Real.sqrt (T - τ) + (T - τ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hfac1 hfac1_nn
        (by positivity)
    have hstep2 := mul_le_mul hstep1
      (by linarith [Real.sqrt_nonneg (∫ t in τ..T, ε₁ N t)] :
        Real.sqrt (∫ t in τ..T, ε₁ N t) + 2 * Real.sqrt (∫ t in τ..T, ε₂ N t) ≤
          2 * (Real.sqrt (∫ t in τ..T, ε₁ N t) + Real.sqrt (∫ t in τ..T, ε₂ N t)))
      (by positivity)
      (by have : 0 ≤ max 1 γ := zero_le_one.trans (le_max_left _ _); positivity)
    exact herr.trans (hstep2.trans_eq (by dsimp only [C_err]; ring))
  · have htail := (OptimalControl.tendsto_sup_norm_galerkinProjPerp_mildSolution S_L e hβ_anti
      hβ_lim heig (F := F_M) (C := ContinuousLinearMap.id ℝ _) (T := T - τ) (M_F := L_F * R)
      (M_C := M_C) (y₀ := y₀) (U_ad := U_shift) (y := y_shift) (mul_nonneg hL_F hR)
      (Real.sqrt_nonneg _) hy_sh hFy_sh hCu_sh).1
    have hvanish : ∀ (uSeq : ℕ → ℝ → Lp ℝ 2 (volume.restrict
        (Ω : Set (EuclideanSpace ℝ (Fin d))))), (∀ N, uSeq N ∈ U_ad) →
        Tendsto (fun N ↦ ⨆ t : Icc τ T,
          ‖OptimalControl.galerkinProjPerp e N (y_sol (uSeq N) t.1)‖ ^ 2) atTop (𝓝 0) := by
      intro uSeq huSeq
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨N₀, hN₀⟩ := htail (Real.sqrt (η / 2)) (Real.sqrt_pos.mpr (half_pos hη))
      refine ⟨N₀, fun N hN ↦ ?_⟩
      have hsup_nn : 0 ≤ ⨆ t : Icc τ T,
          ‖OptimalControl.galerkinProjPerp e N (y_sol (uSeq N) t.1)‖ ^ 2 :=
        Real.iSup_nonneg fun _ ↦ sq_nonneg _
      have hsup_le : (⨆ t : Icc τ T,
          ‖OptimalControl.galerkinProjPerp e N (y_sol (uSeq N) t.1)‖ ^ 2) ≤ η / 2 := by
        refine Real.iSup_le (fun t ↦ ?_) (half_pos hη).le
        have hlt : ‖OptimalControl.galerkinProjPerp e N (y_sol (uSeq N) t.1)‖ <
            Real.sqrt (η / 2) := by
          simpa [y_shift, shiftControl_apply] using
            hN₀ N hN (shiftControl τ (uSeq N)) ⟨uSeq N, huSeq N, rfl⟩ (t.1 - τ)
              ⟨sub_nonneg.mpr t.2.1, sub_le_sub_right t.2.2 τ⟩
        exact (pow_le_pow_left₀ (norm_nonneg _) hlt.le 2).trans_eq (Real.sq_sqrt (half_pos hη).le)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]; linarith
    exact ⟨hvanish (fun _ ↦ uStar) (fun _ ↦ huStar), hvanish uNStar huNStar⟩
  · intro huN_ev
    have hlim := OptimalControl.tendsto_galerkin_optimalControl S_L e hβ_anti hβ_lim heig
      (F := F_M) (C := ContinuousLinearMap.id ℝ _) (G := kpphTrackingLoss pTarget)
      (E := kpphControlEffort κ) (T := T - τ) (R := R) (L_F := L_F) (L_G := L_G)
      (M_F := L_F * R) (M_C := M_C) (σ := σ) (q := (2 : ℝ)) (y₀ := y₀) (U_ad := U_shift)
      (W := W_shift) (y := y_shift) (yN := yN_shift) (uStar := shiftControl τ uStar)
      (uNStar := fun N ↦ shiftControl τ (uNStar N)) hT' hL_F
      (isBallLipschitzOn_kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip hρ0 hM R)
      hL_G (isBallLipschitzOn_kpphTrackingLoss pTarget R) (mul_nonneg hL_F hR)
      (Real.sqrt_nonneg _) hσ (Set.image_mono hW) ⟨uStar, huStar, rfl⟩
      (huN_ev.mono fun N hN ↦ ⟨uNStar N, hN, rfl⟩)
      hy_sh hyN_sh hyR_sh hyNR_sh hFy_sh hCu_sh hGy_sh hGyN_sh hEu_sh hoptN_sh hgrowth_sh
    exact hlim.congr fun N ↦ integral_rpow_two_shift_eq τ T uStar (uNStar N)

/-- **Unified Theorem 3.1.**
From the PDE, smooth bounded domain, harvesting function, and admissible control hypotheses on
`[τ, T]`, constructs the spectral semigroup eigenbasis `(S_L, e, φ, β)`, exact controlled KPPH
solution family `y_sol`, and `N`-mode Galerkin family `yN_sol` satisfying (H0)–(H1), exact
`IsControlledWeakKPPH` correspondence on `[0, M]`, uniform-in-`(u, t)` state convergence
(eq. (3.15)), optimal value convergence, and the optimal control error
estimate and strong `L²` convergence (eq. (3.13), eq. (3.14)). -/
theorem thm_cve_KPP (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {τ T D M Mμ νMin νMax δ ε : ℝ} (hτT : τ < T) (hD : 0 < D) (hM1 : 1 ≤ M)
    (hMμ : 0 ≤ Mμ) (hνMin : 0 < νMin) (hνMax : 0 ≤ νMax) (hδ : 0 ≤ δ)
    {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ → ℝ}
    (hμ_meas : AEStronglyMeasurable μ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hμ_bound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖μ x‖ ≤ Mμ)
    (hν_meas : AEStronglyMeasurable ν (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hν_bound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖ν x‖ ≤ νMax)
    (hν_lower : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), νMin ≤ ν x)
    (hρ : IsHarvestingFunc ε ρ)
    {Λ : Fin K → Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : ∀ j, MeasurableSet (Λ j)) (hsub : ∀ j, Λ j ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hfin : ∀ j, volume (Λ j) ≠ ⊤) (hpos : ∀ j, 0 < volume.real (Λ j))
    (hdisj : Pairwise fun i j ↦ Disjoint (Λ i) (Λ j))
    {C : Fin K → ℝ} (hMbar : Mμ + controlLinfBound Λ C ≤ νMin * M)
    (y₀ : W1p volume Ω 2)
    (hy₀ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ (W1p.value y₀ : _ → ℝ) x ∧ (W1p.value y₀ : _ → ℝ) x ≤ M)
    (κ : ℝ) (pTarget : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    have hM0 : 0 ≤ M := by linarith
    let H := Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
    let hKρ := hρ.exists_lipschitzWith hρ.eps_pos.le
    let F_M := kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hKρ.choose_spec (hρ.2.2.1 0 le_rfl) hM0
    let U_ad := admissibleControls Ω Λ hmeas hfin τ T C
    let R := kpphGalerkinEnergyBound Ω Mμ δ (controlLinfBound Λ C) (T - τ) (W1p.value y₀)
    ∃ (S_L : StronglyContinuousSemigroup H) (e : HilbertBasis ℕ ℝ H)
      (φ : ℕ → W1p volume Ω 2) (β : ℕ → ℝ)
      (y_sol : (ℝ → H) → ℝ → H) (yN_sol : ℕ → (ℝ → H) → ℝ → H),
      S_L.generator = kpphLinearOp Ω μ hμ_meas hμ_bound D ∧
      S_L.HasGrowthBound Mμ 1 ∧
      Antitone β ∧ Tendsto β atTop atBot ∧ (∀ k, β k ≤ Mμ) ∧
      (∀ k, W1p.value (φ k) = e k) ∧
      (∀ k, IsWeakEigenpairKPPH Ω D μ (-β k) (φ k)) ∧
      (∀ k, ∃ hk : e k ∈ S_L.domain,
        S_L.generator ⟨e k, by rw [S_L.generator_domain]; exact hk⟩ = β k • e k) ∧
      (∀ u ∈ U_ad,
        OptimalControl.IsAbstractMildSolution S_L F_M (ContinuousLinearMap.id ℝ _) (T - τ)
          (W1p.value y₀) (shiftControl τ u) (shiftControl τ (y_sol u)) ∧
        (∃ (yw : ℝ → W1p volume Ω 2) (yw' : ℝ → H),
          IsControlledWeakKPPH Ω (T - τ) D μ ν δ ρ y₀ (shiftControl τ u) yw yw' ∧
          (∀ t ∈ Icc τ T, W1p.value (yw (t - τ)) = y_sol u t) ∧
          (∀ t ∈ Icc τ T, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
            0 ≤ (y_sol u t : _ → ℝ) x ∧ (y_sol u t : _ → ℝ) x ≤ M)) ∧
        (∀ t ∈ Icc τ T, ‖y_sol u t‖ ≤ R)) ∧
      (∀ N, ∀ u ∈ U_ad,
        OptimalControl.IsGalerkinMildSolution e β N F_M (ContinuousLinearMap.id ℝ _) (T - τ)
          (W1p.value y₀) (shiftControl τ u) (shiftControl τ (yN_sol N u)) ∧
        (∀ t ∈ Icc τ T, yN_sol N u t ∈ OptimalControl.galerkinSubspace e N) ∧
        (∀ t ∈ Icc τ T, ‖yN_sol N u t‖ ≤ R)) ∧
      ((∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ u ∈ U_ad, ∀ t ∈ Icc τ T,
          ‖yN_sol N u t - y_sol u t‖ < η) ∧
        Tendsto (fun N ↦ ⨆ u : U_ad, ⨆ t : Icc τ T, ‖yN_sol N u.1 t.1 - y_sol u.1 t.1‖)
          atTop (𝓝 0)) ∧
      (∀ (uStar : ℝ → H) (uNStar : ℕ → ℝ → H), uStar ∈ U_ad → (∀ N, uNStar N ∈ U_ad) →
        (∀ v ∈ U_ad,
          kpphCost τ T κ pTarget (y_sol uStar) uStar ≤ kpphCost τ T κ pTarget (y_sol v) v) →
        (∀ N, ∀ v ∈ U_ad,
          kpphCost τ T κ (OptimalControl.galerkinProj e N pTarget) (yN_sol N (uNStar N))
              (uNStar N) ≤
            kpphCost τ T κ (OptimalControl.galerkinProj e N pTarget) (yN_sol N v) v) →
        Tendsto (fun N ↦ kpphCost τ T κ (OptimalControl.galerkinProj e N pTarget)
            (yN_sol N (uNStar N)) (uNStar N))
          atTop (𝓝 (kpphCost τ T κ pTarget (y_sol uStar) uStar)) ∧
        Tendsto (fun N ↦ kpphCost τ T κ pTarget (yN_sol N (uNStar N)) (uNStar N))
          atTop (𝓝 (kpphCost τ T κ pTarget (y_sol uStar) uStar))) ∧
      (∀ (uStar : ℝ → H) (uNStar : ℕ → ℝ → H) (W : Set (ℝ → H)) (σ : ℝ),
        W ⊆ U_ad → uStar ∈ U_ad → (∀ N, uNStar N ∈ U_ad) →
        (∀ N, ∀ v ∈ U_ad,
          kpphCost τ T κ (OptimalControl.galerkinProj e N pTarget) (yN_sol N (uNStar N))
              (uNStar N) ≤
            kpphCost τ T κ (OptimalControl.galerkinProj e N pTarget) (yN_sol N v) v) →
        0 < σ →
        (∀ v ∈ W, σ * (∫ t in τ..T, ‖uStar t - v t‖ ^ 2) ≤
          kpphCost τ T κ pTarget (y_sol v) v - kpphCost τ T κ pTarget (y_sol uStar) uStar) →
        let ε₁ : ℕ → ℝ → ℝ := fun N t ↦ ‖OptimalControl.galerkinProjPerp e N (y_sol uStar t)‖ ^ 2
        let ε₂ : ℕ → ℝ → ℝ :=
          fun N t ↦ ‖OptimalControl.galerkinProjPerp e N (y_sol (uNStar N) t)‖ ^ 2
        (∃ C_err > 0, ∀ N, uNStar N ∈ W →
          (∫ t in τ..T, ‖uStar t - uNStar N t‖ ^ 2) ≤
            C_err * (Real.sqrt (T - τ) + (T - τ)) *
              (Real.sqrt (∫ t in τ..T, ε₁ N t) + Real.sqrt (∫ t in τ..T, ε₂ N t))) ∧
        (Tendsto (fun N ↦ ⨆ t : Icc τ T, ε₁ N t.1) atTop (𝓝 0) ∧
          Tendsto (fun N ↦ ⨆ t : Icc τ T, ε₂ N t.1) atTop (𝓝 0)) ∧
        ((∀ᶠ N in atTop, uNStar N ∈ W) →
          Tendsto (fun N ↦ ∫ t in τ..T, ‖uStar t - uNStar N t‖ ^ 2) atTop (𝓝 0))) := by
  intro hM0 H hKρ F_M U_ad R
  obtain ⟨S_L, e, φ, β, y_sol, yN_sol, hgen, hgb, hanti, hlim, hle, hval, hweak, heig,
    hy_all, hyN_all⟩ :=
    existsUnique_kpph_on_Icc hd hΩ hΩ_ne hτT hD hM1 hMμ hνMin hνMax hδ
      hμ_meas hμ_bound hν_meas hν_bound hν_lower hρ hmeas hfin hdisj hMbar y₀ hy₀
  have hR_nn : 0 ≤ R := kpphGalerkinEnergyBound_nonneg Ω Mμ δ (controlLinfBound Λ C) (T - τ) _
  refine ⟨S_L, e, φ, β, y_sol, yN_sol, hgen, hgb, hanti, hlim, hle, hval, hweak, heig, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨hm, _, ⟨yw, yw', hex, heq, hbox, _, _⟩, hbd⟩ := hy_all u hu
    exact ⟨hm, ⟨yw, yw', hex, heq, hbox⟩, hbd⟩
  · intro N u hu
    obtain ⟨hm, hmem, _, hbd⟩ := hyN_all N u hu
    exact ⟨hm, hmem, hbd⟩
  · exact thm_cve_KPP_uniform_state_conv hτT.le hM0 hνMax hR_nn hν_meas hν_bound
      hKρ.choose_spec (hρ.2.2.1 0 le_rfl) hmeas hsub hfin hpos hdisj S_L e hanti hlim heig
      (fun u hu ↦ (hy_all u hu).1) (fun N u hu ↦ (hyN_all N u hu).1)
      (fun u hu ↦ (hy_all u hu).2.2.2) (fun N u hu ↦ (hyN_all N u hu).2.2.2)
  · intro uStar uNStar huStar huNStar hopt hoptN
    exact thm_cve_KPP_optimalValue_tendsto hτT.le hM0 hνMax hR_nn hν_meas hν_bound
      hKρ.choose_spec (hρ.2.2.1 0 le_rfl) hmeas hsub hfin hpos hdisj S_L e hanti hlim heig
      (fun u hu ↦ (hy_all u hu).1) (fun N u hu ↦ (hyN_all N u hu).1)
      (fun N u hu ↦ (hyN_all N u hu).2.1) (fun u hu ↦ (hy_all u hu).2.2.2)
      (fun N u hu ↦ (hyN_all N u hu).2.2.2) κ pTarget huStar huNStar hopt hoptN
  · intro uStar uNStar W σ hW huStar huNStar hoptN hσ hgrowth
    exact thm_cve_KPP_control_error_estimate hτT.le hM0 hνMax hR_nn hν_meas hν_bound
      hKρ.choose_spec (hρ.2.2.1 0 le_rfl) hmeas hsub hfin hpos hdisj S_L e hanti hlim heig
      (fun u hu ↦ (hy_all u hu).1) (fun N u hu ↦ (hyN_all N u hu).1)
      (fun N u hu ↦ (hyN_all N u hu).2.1) (fun u hu ↦ (hy_all u hu).2.2.2)
      (fun N u hu ↦ (hyN_all N u hu).2.2.2) κ pTarget hW huStar huNStar hoptN hσ hgrowth

end Theorem31

/-! ### Section 4: Concrete Intended-Domain Non-Vacuity Witnesses on `Ω = (0, 1) ⊂ ℝ¹` -/

section NonVacuityWitnesses

private def unitCoordEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma measurePreserving_unitCoordEquiv :
    MeasurePreserving unitCoordEquiv volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 1))

private lemma erratum1Domain_nonempty :
    (erratum1Domain : Set (EuclideanSpace ℝ (Fin 1))).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ)), by norm_num [erratum1Domain]⟩

private lemma volume_erratum1Domain_ne_top :
    volume (erratum1Domain : Set (EuclideanSpace ℝ (Fin 1))) ≠ ⊤ :=
  isSmoothConnectedDomain_erratum1Domain.isSmoothBoundedDomain.isBounded.measure_lt_top.ne

private lemma w1p_const_one_ne_zero :
    let _ : IsFiniteMeasure (volume.restrict (erratum1Domain : Set (EuclideanSpace ℝ (Fin 1)))) :=
      isFiniteMeasure_restrict_of_isBounded
        isSmoothConnectedDomain_erratum1Domain.isSmoothBoundedDomain.isBounded
    (W1p.const (1 : ℝ) : W1p volume erratum1Domain 2) ≠ 0 := by
  have : IsFiniteMeasure (volume.restrict (erratum1Domain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    isFiniteMeasure_restrict_of_isBounded
      isSmoothConnectedDomain_erratum1Domain.isSmoothBoundedDomain.isBounded
  intro _ h0
  have hval : W1p.value (W1p.const (1 : ℝ) : W1p volume erratum1Domain 2) = 0 := by
    rw [h0, ← W1p.valueL_apply, map_zero]
  have hae : ∀ᵐ _ ∂volume.restrict (erratum1Domain : Set (EuclideanSpace ℝ (Fin 1))), False := by
    have h1 := Lp.coeFn_const 2 (volume.restrict (erratum1Domain : Set (EuclideanSpace ℝ (Fin 1))))
      (1 : ℝ)
    have h2 := Lp.coeFn_zero ℝ 2 (volume.restrict (erratum1Domain : Set (EuclideanSpace ℝ (Fin 1))))
    rw [← W1p.value_const (mu := volume) (Omega := erratum1Domain) (p := 2) (1 : ℝ), hval] at h1
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx2, Pi.zero_apply] at hx1
    exact zero_ne_one hx1
  have hzero : volume (erratum1Domain : Set (EuclideanSpace ℝ (Fin 1))) = 0 := by
    simpa [Measure.restrict_apply_univ] using ae_iff.mp hae
  exact (erratum1Domain.isOpen.measure_pos volume erratum1Domain_nonempty).ne' hzero

/-- **Concrete Theorem 2.1 non-vacuity witness on `Ω = (0, 1) ⊂ ℝ¹`.**
Instantiates `exists_critical_harvest_threshold`, `exists_significant_of_le_thresholdDelta1`, and
`isRemnantOn_of_gt_thresholdDelta2` on `erratum1Domain = (0, 1) ⊂ ℝ¹` with `D = 1`, `μ ≡ 2`,
`ν ≡ 1/5`, `ρ = sinHarvestFunc (1/20)`, `φ₁ = const 1 ∈ W^{1,2}(Ω)`, `λ₁ = -2 < 0`, and
`φ₁_min = 1`, verifying `0 < δ*`, `δ₁ ≤ δ* ≤ δ₂`, existence of a significant stationary solution
for all `0 ≤ δ ≤ δ*`, and remnant collapse for every `δ > δ₂`. -/
theorem witness_thm_RC07_unitInterval :
    let _ : IsFiniteMeasure (volume.restrict (erratum1Domain : Set (EuclideanSpace ℝ (Fin 1)))) :=
      isFiniteMeasure_restrict_of_isBounded
        isSmoothConnectedDomain_erratum1Domain.isSmoothBoundedDomain.isBounded
    let μ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 2
    let ν : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1 / 5
    let ρ : ℝ → ℝ := sinHarvestFunc (1 / 20)
    let φ₁ : W1p volume erratum1Domain 2 := W1p.const (1 : ℝ)
    IsWeakEigenpairKPPH erratum1Domain 1 μ (-2) φ₁ ∧
    (∃ δStar : ℝ,
      0 < δStar ∧
      thresholdDelta1 (-2) 1 (1 / 5) ≤ δStar ∧
      δStar ≤ thresholdDelta2 (-2) (1 / 5) ∧
      (∀ δ, 0 ≤ δ → δ ≤ δStar →
        ∃ p : W1p volume erratum1Domain 2,
          (∃ M, ∀ᵐ x ∂volume.restrict (erratum1Domain : Set (EuclideanSpace ℝ (Fin 1))),
            0 ≤ W1p.value p x ∧ W1p.value p x ≤ M) ∧
          IsWeakStationaryKPPH erratum1Domain 1 μ ν δ ρ p ∧
          IsSignificantOn erratum1Domain (1 / 20) 1 (W1p.value p)) ∧
      (∀ δ, δStar < δ → ∀ p : W1p volume erratum1Domain 2,
        (∃ M, ∀ᵐ x ∂volume.restrict (erratum1Domain : Set (EuclideanSpace ℝ (Fin 1))),
          0 ≤ W1p.value p x ∧ W1p.value p x ≤ M) →
        IsWeakStationaryKPPH erratum1Domain 1 μ ν δ ρ p →
        ¬ IsSignificantOn erratum1Domain (1 / 20) 1 (W1p.value p))) ∧
    (∃ p : W1p volume erratum1Domain 2,
      IsWeakStationaryKPPH erratum1Domain 1 μ ν (thresholdDelta1 (-2) 1 (1 / 5)) ρ p ∧
      IsSignificantOn erratum1Domain (1 / 20) 1 (W1p.value p)) ∧
    (∀ (δ : ℝ) (p : W1p volume erratum1Domain 2) (M : ℝ),
      thresholdDelta2 (-2) (1 / 5) < δ →
      (∀ᵐ x ∂volume.restrict (erratum1Domain : Set (EuclideanSpace ℝ (Fin 1))),
        0 ≤ W1p.value p x ∧ W1p.value p x ≤ M) →
      IsWeakStationaryKPPH erratum1Domain 1 μ ν δ ρ p →
      IsRemnantOn erratum1Domain (1 / 20) 1 (W1p.value p)) := by
  have : IsFiniteMeasure (volume.restrict (erratum1Domain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    isFiniteMeasure_restrict_of_isBounded
      isSmoothConnectedDomain_erratum1Domain.isSmoothBoundedDomain.isBounded
  intro _ μ ν ρ φ₁
  have hρ : IsHarvestingFunc (1 / 20 : ℝ) ρ := isHarvestingFunc_sinHarvestFunc (by norm_num)
  have hφ_eig : IsWeakEigenpairKPPH erratum1Domain 1 μ (-2) φ₁ := by
    refine ⟨w1p_const_one_ne_zero, fun v ↦ ?_⟩
    rw [show W1p.gradient φ₁ = 0 from W1p.gradient_const (1 : ℝ),
      inner_zero_left, mul_zero, zero_sub, W1p.inner_value_eq_setIntegral]
    have hmul : ∫ x in (erratum1Domain : Set (EuclideanSpace ℝ (Fin 1))),
        2 * W1p.value φ₁ x * W1p.value v x =
        2 * ∫ x in (erratum1Domain : Set (EuclideanSpace ℝ (Fin 1))),
          W1p.value φ₁ x * W1p.value v x := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    dsimp only [μ]; rw [hmul]; ring
  have hφ_ae : ∀ᵐ x ∂volume.restrict (erratum1Domain : Set (EuclideanSpace ℝ (Fin 1))),
      (W1p.value φ₁ : _ → ℝ) x = 1 := by
    rw [show W1p.value φ₁ = Lp.const 2
      (volume.restrict (erratum1Domain : Set (EuclideanSpace ℝ (Fin 1)))) (1 : ℝ) from
      W1p.value_const (1 : ℝ)]
    exact Lp.coeFn_const 2 _ (1 : ℝ)
  have hφlo : ∀ᵐ x ∂volume.restrict (erratum1Domain : Set (EuclideanSpace ℝ (Fin 1))),
      (1 : ℝ) ≤ (W1p.value φ₁ : _ → ℝ) x :=
    hφ_ae.mono fun _ hx ↦ by rw [hx]
  have hφhi : ∀ᵐ x ∂volume.restrict (erratum1Domain : Set (EuclideanSpace ℝ (Fin 1))),
      (W1p.value φ₁ : _ → ℝ) x ≤ (1 : ℝ) :=
    hφ_ae.mono fun _ hx ↦ by rw [hx]
  have hμb : ∀ᵐ x ∂volume.restrict (erratum1Domain : Set (EuclideanSpace ℝ (Fin 1))),
      |μ x| ≤ (2 : ℝ) := Eventually.of_forall fun _ ↦ by dsimp only [μ]; norm_num
  have hνlo : ∀ᵐ x ∂volume.restrict (erratum1Domain : Set (EuclideanSpace ℝ (Fin 1))),
      (1 / 5 : ℝ) ≤ ν x := Eventually.of_forall fun _ ↦ le_rfl
  have hνhi : ∀ᵐ x ∂volume.restrict (erratum1Domain : Set (EuclideanSpace ℝ (Fin 1))),
      ν x ≤ (1 / 5 : ℝ) := Eventually.of_forall fun _ ↦ le_rfl
  have hεSmall : (1 / 20 : ℝ) / 1 ≤ -(-2 : ℝ) * 1 / ((1 / 5 : ℝ) * (1 + 1)) := by norm_num
  refine ⟨hφ_eig,
    exists_critical_harvest_threshold volume_erratum1Domain_ne_top zero_lt_one
      aestronglyMeasurable_const hμb aestronglyMeasurable_const hνlo hνhi (by norm_num) hρ hφ_eig
      (by norm_num) zero_lt_one hφlo hφhi hεSmall, ?_, ?_⟩
  · have hδ1_nn : (0 : ℝ) ≤ thresholdDelta1 (-2) 1 (1 / 5) :=
      (thresholdDelta1_pos (by norm_num) zero_lt_one (by norm_num)).le
    obtain ⟨p, hpSol, _, _, hpSig⟩ := exists_significant_of_le_thresholdDelta1
      volume_erratum1Domain_ne_top zero_lt_one aestronglyMeasurable_const hμb
      aestronglyMeasurable_const hνlo hνhi (by norm_num) hρ hφ_eig (by norm_num) zero_lt_one
      hφlo hφhi hδ1_nn le_rfl hεSmall
    exact ⟨p, hpSol, hpSig⟩
  · intro δ p M hδ2 hpBnd hpSol
    exact isRemnantOn_of_gt_thresholdDelta2 zero_lt_one aestronglyMeasurable_const hμb
      aestronglyMeasurable_const hνlo hνhi (by norm_num) hρ hφ_eig zero_lt_one hφlo hφhi hδ2
      hpBnd hpSol

private lemma kpphTruncNonlin_congr {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {ν₁ ν₂ : EuclideanSpace ℝ (Fin d) → ℝ} {νMax₁ νMax₂ M₁ M₂ δ₁ δ₂ : ℝ}
    {hνMax₁ : 0 ≤ νMax₁} {hνMax₂ : 0 ≤ νMax₂}
    {hν₁_meas : AEStronglyMeasurable ν₁ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {hν₂_meas : AEStronglyMeasurable ν₂ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {hν₁_bound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖ν₁ x‖ ≤ νMax₁}
    {hν₂_bound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖ν₂ x‖ ≤ νMax₂}
    {ρ₁ ρ₂ : ℝ → ℝ} {Kρ₁ Kρ₂ : ℝ≥0}
    {hρ₁_lip : LipschitzWith Kρ₁ ρ₁} {hρ₂_lip : LipschitzWith Kρ₂ ρ₂}
    {hρ₁0 : ρ₁ 0 = 0} {hρ₂0 : ρ₂ 0 = 0} {hM₁ : 0 ≤ M₁} {hM₂ : 0 ≤ M₂}
    (hν : ν₁ = ν₂) (hδ : δ₁ = δ₂) (hρ : ρ₁ = ρ₂) (hM : M₁ = M₂) :
    kpphTruncNonlin Ω hνMax₁ hν₁_meas hν₁_bound δ₁ hρ₁_lip hρ₁0 hM₁ =
      kpphTruncNonlin Ω hνMax₂ hν₂_meas hν₂_bound δ₂ hρ₂_lip hρ₂0 hM₂ := by
  subst hν hδ hρ hM
  funext y
  refine Lp.ext ?_
  filter_upwards [kpphTruncNonlin_ae Ω hνMax₁ hν₁_meas hν₁_bound δ₁ hρ₁_lip hρ₁0 hM₁ y,
    kpphTruncNonlin_ae Ω hνMax₂ hν₂_meas hν₂_bound δ₁ hρ₂_lip hρ₂0 hM₁ y] with x hx1 hx2
  rw [hx1, hx2]

/-- **Concrete Theorem 3.1 non-vacuity witness on `Ω = (0, 1) ⊂ ℝ¹` (Case I habitat).**
Instantiates `existsUnique_kpph_on_Icc` and `thm_cve_KPP_uniform_state_conv` on
`erratum1Domain = (0, 1) ⊂ ℝ¹` with the exact Case I habitat parameters (`D = 1`,
`μ = piecewiseGrowthRate 2 {x | 1/2 ≤ x 0}`, `ν ≡ 1/5`, `ρ = sinHarvestFunc (1/20)`,
`δ = 1612 / 1000`, `K = 8` disjoint subdomains `Λ_j = (1/2 + j/16, 1/2 + (j+1)/16)` of length
`1/16`, `C_j = 1/4`, `y₀ ≡ 1`, `τ = 1`, `T = 2`), verifying that all hypotheses hold jointly on a
genuinely nontrivial admissible control set containing a nonzero release control. -/
theorem witness_thm_cve_KPP_unitInterval :
    let _ : IsFiniteMeasure (volume.restrict (erratum1Domain : Set (EuclideanSpace ℝ (Fin 1)))) :=
      isFiniteMeasure_restrict_of_isBounded
        isSmoothConnectedDomain_erratum1Domain.isSmoothBoundedDomain.isBounded
    let H := Lp ℝ 2 (volume.restrict (erratum1Domain : Set (EuclideanSpace ℝ (Fin 1))))
    let μ := piecewiseGrowthRate (2 : ℝ) {x : EuclideanSpace ℝ (Fin 1) | (1 / 2 : ℝ) ≤ x 0}
    let ν : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1 / 5
    let ρ : ℝ → ℝ := sinHarvestFunc (1 / 20)
    let Λ : Fin 8 → Set (EuclideanSpace ℝ (Fin 1)) := fun j ↦
      {x : EuclideanSpace ℝ (Fin 1) |
        (1 / 2 : ℝ) + (j : ℝ) / 16 < x 0 ∧ x 0 < (1 / 2 : ℝ) + ((j : ℝ) + 1) / 16}
    let C : Fin 8 → ℝ := fun _ ↦ 1 / 4
    let y₀ : W1p volume erratum1Domain 2 := W1p.const (1 : ℝ)
    ∃ (hmeas : ∀ j, MeasurableSet (Λ j)) (hfin : ∀ j, volume (Λ j) ≠ ⊤),
      (∃ u ∈ admissibleControls erratum1Domain Λ hmeas hfin 1 2 C, u ≠ 0) ∧
      ∃ (S_L : StronglyContinuousSemigroup H) (e : HilbertBasis ℕ ℝ H)
        (φ : ℕ → W1p volume erratum1Domain 2) (β : ℕ → ℝ)
        (y_sol : (ℝ → H) → ℝ → H) (yN_sol : ℕ → (ℝ → H) → ℝ → H),
        (∀ k, IsWeakEigenpairKPPH erratum1Domain 1 μ (-β k) (φ k)) ∧
        (∀ k, W1p.value (φ k) = e k) ∧
        (∀ k, ∃ hk : e k ∈ S_L.domain,
          S_L.generator ⟨e k, by rw [S_L.generator_domain]; exact hk⟩ = β k • e k) ∧
        (∀ u ∈ admissibleControls erratum1Domain Λ hmeas hfin 1 2 C,
          ∃ (yw : ℝ → W1p volume erratum1Domain 2) (yw' : ℝ → H),
            IsControlledWeakKPPH erratum1Domain (2 - 1) 1 μ ν (1612 / 1000) ρ y₀
              (shiftControl 1 u) yw yw' ∧
            (∀ t ∈ Icc (1 : ℝ) 2, W1p.value (yw (t - 1)) = y_sol u t)) ∧
        (∀ N, ∀ u ∈ admissibleControls erratum1Domain Λ hmeas hfin 1 2 C,
          OptimalControl.IsGalerkinMildSolution e β N
            (kpphTruncNonlin erratum1Domain (by norm_num : (0 : ℝ) ≤ 1 / 5)
              (aestronglyMeasurable_const :
                AEStronglyMeasurable ν (volume.restrict (erratum1Domain : Set _)))
              (Eventually.of_forall fun _ ↦ by norm_num)
              (1612 / 1000)
              (lipschitzWith_sinHarvestFunc (by norm_num : (0 : ℝ) < 1 / 20))
              (sinHarvestFunc_of_le_zero (by norm_num : (0 : ℝ) < 1 / 20) le_rfl)
              (by norm_num : (0 : ℝ) ≤ 15))
            (ContinuousLinearMap.id ℝ _) (2 - 1) (W1p.value y₀)
            (shiftControl 1 u) (shiftControl 1 (yN_sol N u))) ∧
        (∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N ≥ N₀,
          ∀ u ∈ admissibleControls erratum1Domain Λ hmeas hfin 1 2 C,
          ∀ t ∈ Icc (1 : ℝ) 2, ‖yN_sol N u t - y_sol u t‖ < η) ∧
        Tendsto
          (fun N ↦ ⨆ u : admissibleControls erratum1Domain Λ hmeas hfin 1 2 C,
            ⨆ t : Icc (1 : ℝ) 2, ‖yN_sol N u.1 t.1 - y_sol u.1 t.1‖)
          atTop (𝓝 0) := by
  intro _ H μ ν ρ Λ C y₀
  have hpreΛ : ∀ j : Fin 8,
      unitCoordEquiv ⁻¹' Ioo ((1 / 2 : ℝ) + (j : ℝ) / 16) ((1 / 2 : ℝ) + ((j : ℝ) + 1) / 16) =
        Λ j := fun j ↦ by ext x; simp [unitCoordEquiv, Λ, mem_Ioo]
  have hmeas : ∀ j : Fin 8, MeasurableSet (Λ j) := fun j ↦ by
    rw [← hpreΛ j]; exact measurableSet_Ioo.preimage unitCoordEquiv.measurable
  have hvol : ∀ j : Fin 8, volume (Λ j) = ENNReal.ofReal (1 / 16 : ℝ) := fun j ↦ by
    rw [← hpreΛ j, measurePreserving_unitCoordEquiv.measure_preimage
      measurableSet_Ioo.nullMeasurableSet, Real.volume_Ioo]
    congr 1; ring
  have hfin : ∀ j : Fin 8, volume (Λ j) ≠ ⊤ := fun j ↦ by rw [hvol j]; exact ENNReal.ofReal_ne_top
  have hvol_real : ∀ j : Fin 8, volume.real (Λ j) = (1 / 16 : ℝ) := fun j ↦ by
    rw [Measure.real, hvol j, ENNReal.toReal_ofReal (by norm_num)]
  have hpos : ∀ j : Fin 8, 0 < volume.real (Λ j) := fun j ↦ by rw [hvol_real j]; norm_num
  have hsub : ∀ j : Fin 8, Λ j ⊆ (erratum1Domain : Set (EuclideanSpace ℝ (Fin 1))) :=
      fun j x hx ↦ by
    have hj_lt : (j : ℝ) + 1 ≤ 8 := by exact_mod_cast Nat.succ_le_of_lt j.2
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hdisj : Pairwise fun i j : Fin 8 ↦ Disjoint (Λ i) (Λ j) := fun i j hij ↦ by
    dsimp only
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [hxi.2, hxj.1]
    · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith [hxj.2, hxi.1]
  have hCbound : controlLinfBound Λ C = 1 := by
    rw [controlLinfBound_eq_sup' Λ (fun _ ↦ by dsimp only [C]; norm_num)]
    have hsqrt : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
    have hconst : ∀ j : Fin 8, C j / Real.sqrt (volume.real (Λ j)) = 1 := fun j ↦ by
      dsimp only [C]; rw [hvol_real j, hsqrt]; norm_num
    simp [hconst]
  have hmeas_half : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | (1 / 2 : ℝ) ≤ x 0} :=
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous).measurableSet
  have hμ_meas : AEStronglyMeasurable μ
      (volume.restrict (erratum1Domain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    aestronglyMeasurable_const.indicator hmeas_half
  have hμ_bound : ∀ᵐ x ∂volume.restrict (erratum1Domain : Set (EuclideanSpace ℝ (Fin 1))),
      ‖μ x‖ ≤ (2 : ℝ) := Eventually.of_forall fun x ↦ by
    dsimp only [μ]; rw [piecewiseGrowthRate_apply, Real.norm_eq_abs]
    by_cases hx : (1 / 2 : ℝ) ≤ x 0
    · rw [Set.indicator_of_mem hx]; norm_num
    · rw [Set.indicator_of_notMem hx]; norm_num
  have hν_bound : ∀ᵐ x ∂volume.restrict (erratum1Domain : Set (EuclideanSpace ℝ (Fin 1))),
      ‖ν x‖ ≤ (1 / 5 : ℝ) := Eventually.of_forall fun _ ↦ by dsimp only [ν]; norm_num
  have hν_lower : ∀ᵐ x ∂volume.restrict (erratum1Domain : Set (EuclideanSpace ℝ (Fin 1))),
      (1 / 5 : ℝ) ≤ ν x := Eventually.of_forall fun _ ↦ le_rfl
  have hρ : IsHarvestingFunc (1 / 20 : ℝ) ρ := isHarvestingFunc_sinHarvestFunc (by norm_num)
  have hMbar : (2 : ℝ) + controlLinfBound Λ C ≤ (1 / 5 : ℝ) * 15 := by rw [hCbound]; norm_num
  have hy₀ : ∀ᵐ x ∂volume.restrict (erratum1Domain : Set (EuclideanSpace ℝ (Fin 1))),
      0 ≤ (W1p.value y₀ : _ → ℝ) x ∧ (W1p.value y₀ : _ → ℝ) x ≤ 15 := by
    have hae : (W1p.value y₀ : _ → ℝ) =ᵐ[volume.restrict
        (erratum1Domain : Set (EuclideanSpace ℝ (Fin 1)))] fun _ ↦ (1 : ℝ) := by
      rw [show W1p.value y₀ = Lp.const 2
        (volume.restrict (erratum1Domain : Set (EuclideanSpace ℝ (Fin 1)))) (1 : ℝ) from
        W1p.value_const (1 : ℝ)]
      exact Lp.coeFn_const 2 _ (1 : ℝ)
    exact hae.mono fun _ hx ↦ by rw [hx]; norm_num
  have hu_nontriv : ∃ u ∈ admissibleControls erratum1Domain Λ hmeas hfin 1 2 C, u ≠ 0 := by
    let ψ := controlSynthesisMap erratum1Domain Λ hmeas hfin C
    refine ⟨fun _ ↦ ψ, ?_, ?_⟩
    · rw [mem_admissibleControls_iff]
      have : IsFiniteMeasure (volume.restrict (Icc (1 : ℝ) 2)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
      refine ⟨memLp_const ψ, Eventually.of_forall fun _ ↦ ?_⟩
      exact mem_admissibleValueSet_iff.mpr ⟨C, fun _ ↦ by dsimp only [C]; norm_num,
        (controlSynthesisMap_apply erratum1Domain Λ hmeas hfin C).symm⟩
    · intro h0
      have hψ0 : ψ = 0 := congrFun h0 1
      have hnorm : ‖ψ‖ ^ 2 = ∑ j : Fin 8, (C j) ^ 2 := by
        dsimp only [ψ]; rw [controlSynthesisMap_apply]
        exact norm_sum_smul_controlBasisLp_sq hmeas hsub hfin hpos hdisj C
      rw [hψ0, norm_zero, zero_pow two_ne_zero] at hnorm
      have hsum : (∑ j : Fin 8, (C j) ^ 2) = 1 / 2 := by dsimp only [C]; norm_num
      rw [hsum] at hnorm
      norm_num at hnorm
  obtain ⟨S_L, e, φ, β, y_sol, yN_sol, _, _, hanti, hlim, _, hval, hweak, heig, hy_all, hyN_all⟩ :=
    existsUnique_kpph_on_Icc (d := 1) le_rfl
      isSmoothConnectedDomain_erratum1Domain.isSmoothBoundedDomain erratum1Domain_nonempty
      (by norm_num : (1 : ℝ) < 2) zero_lt_one (by norm_num : (1 : ℝ) ≤ 15) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) ≤ 1612 / 1000)
      hμ_meas hμ_bound aestronglyMeasurable_const hν_bound hν_lower hρ hmeas hfin hdisj hMbar y₀ hy₀
  let hKρ := hρ.exists_lipschitzWith hρ.eps_pos.le
  have hFM_eq : kpphTruncNonlin erratum1Domain (by norm_num : (0 : ℝ) ≤ 1 / 5)
      aestronglyMeasurable_const hν_bound (1612 / 1000) hKρ.choose_spec
      (hρ.2.2.1 0 le_rfl) (by norm_num : (0 : ℝ) ≤ 15) =
      kpphTruncNonlin erratum1Domain (by norm_num : (0 : ℝ) ≤ 1 / 5)
        (aestronglyMeasurable_const :
          AEStronglyMeasurable ν (volume.restrict (erratum1Domain : Set _)))
        (Eventually.of_forall fun _ ↦ by norm_num)
        (1612 / 1000)
        (lipschitzWith_sinHarvestFunc (by norm_num : (0 : ℝ) < 1 / 20))
        (sinHarvestFunc_of_le_zero (by norm_num : (0 : ℝ) < 1 / 20) le_rfl)
        (by norm_num : (0 : ℝ) ≤ 15) :=
    kpphTruncNonlin_congr erratum1Domain rfl rfl rfl rfl
  have hconv := thm_cve_KPP_uniform_state_conv (by norm_num : (1 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) ≤ 15) (by norm_num : (0 : ℝ) ≤ 1 / 5)
    (kpphGalerkinEnergyBound_nonneg erratum1Domain 2 (1612 / 1000) (controlLinfBound Λ C) (2 - 1) _)
    aestronglyMeasurable_const hν_bound hKρ.choose_spec (hρ.2.2.1 0 le_rfl) hmeas hsub hfin hpos
    hdisj S_L e hanti hlim heig (fun u hu ↦ (hy_all u hu).1) (fun N u hu ↦ (hyN_all N u hu).1)
    (fun u hu ↦ (hy_all u hu).2.2.2) (fun N u hu ↦ (hyN_all N u hu).2.2.2)
  refine ⟨hmeas, hfin, hu_nontriv, S_L, e, φ, β, y_sol, yN_sol, hweak, hval, heig,
    fun u hu ↦ ?_, fun N u hu ↦ ?_, hconv.1, hconv.2⟩
  · obtain ⟨yw, yw', hex, heq, _, _, _⟩ := (hy_all u hu).2.2.1
    exact ⟨yw, yw', hex, heq⟩
  · simpa only [← hFM_eq] using (hyN_all N u hu).1

end NonVacuityWitnesses

end Papers.arxiv_2007_11785
