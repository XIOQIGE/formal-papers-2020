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

public import PaperLib.Analysis.PDE.NeumannEvolution.Compactness
public import PaperLib.Analysis.PDE.NeumannEvolution.Parabolic
public import Papers.arxiv_2007_11785.SpectralOperator

import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicCurry
import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.PDE.NeumannEvolution.Semilinear
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Controlled Weak KPPH Solutions, Stampacchia Invariant Box, and Uniform `L²` Energy Bound

Establishes the PDE-level half of Hypothesis (H4) for the controlled harvested KPPH equation on
`[0, T']` (shifted time `t' = t - τ ∈ [0, T - τ]`, Appendix B, Step 3 of `arXiv:2007.11785v1`):

1. **Stampacchia negative-part truncation & invariant box `0 ≤ y ≤ M`**:
   proves the Stampacchia negative-part gradient identity `∇ v⁻ = χ_{v < 0} ∇ v`, the parabolic
   negative-part energy identity, positivity via Stampacchia + Grönwall for the modified reaction
   `μ y - ν y |y| - δ ρ(y) + u` and the `M`-truncated reaction, the uniform upper barrier
   `y(t) ≤ M` a.e., and global existence and uniqueness `existsUnique_controlled_weakKPPH` of the
   bounded nonnegative controlled weak KPPH solution.
2. **Uniform-in-control `L²` energy & Grönwall bound**:
   derives the exact energy inequality `(1/2) d/dt ‖y‖² ≤ c₁ ‖y‖² + c₂` with
   `c₁ = M_μ + C_u / 2`, `c₂ = (C_u / 2) |Ω|`, yielding the uniform-in-control `L²` bound
   `kpphStateEnergyBound`.

## Main declarations

- **Stampacchia & invariant box**: `w1pNegPart`, `w1pNegPart_value_ae`, `w1pNegPart_gradient_ae`,
  `stampacchia_negPart_energy_identity`, `ae_ge_zero_of_linearNeumannParabolic_nonneg_forcing`,
  `IsControlledWeakKPPH`, `IsControlledModifiedWeakKPPH`, `IsControlledTruncWeakKPPH`,
  `ae_ge_zero_of_controlled_modified_kpph`, `ae_ge_zero_of_controlled_trunc_kpph`,
  `ae_le_const_of_controlled_trunc_kpph`, `ae_le_const_of_controlled_exact_kpph`,
  `existsUnique_controlled_weakKPPH`.
- **Uniform `L²` energy bound**: `integral_abs_lp_le_sqrt_vol_mul_norm`,
  `integral_abs_lp_le_half_vol_add_norm_sq`, `controlled_weakKPPH_l2_energy_ineq`,
  `kpphStateEnergyBound`, `norm_controlled_weakKPPH_le`.

## Source correspondence

Appendix B, Step 3 of `arXiv:2007.11785v1`
(`KPP_optimal_control_arXiv.tex`, lines 1347–1428):

- eq. (B.5): `w1pNegPart`, `w1pNegPart_value_ae`, `w1pNegPart_gradient_ae`.
- eq. (B.6), eq. (B.7): `stampacchia_negPart_energy_identity`,
  `ae_ge_zero_of_linearNeumannParabolic_nonneg_forcing`.
- eq. (B.8), eq. (B.9), eq. (B.10): `IsControlledWeakKPPH`,
  `IsControlledModifiedWeakKPPH`, `IsControlledTruncWeakKPPH`,
  `ae_ge_zero_of_controlled_modified_kpph`, `ae_ge_zero_of_controlled_trunc_kpph`,
  `ae_le_const_of_controlled_trunc_kpph`, `existsUnique_controlled_weakKPPH`.
- eq. (B.15), eq. (A.9a):
  `controlled_weakKPPH_l2_energy_ineq`, `kpphStateEnergyBound`, `norm_controlled_weakKPPH_le`.

## Formalization notes

The `M`-truncated nonlinearity `kpphTruncNonlin` from `SpectralOperator.lean` repairs
Erratum 1 from Appendix B Step 1 and coincides a.e. with both the exact and modified KPPH
reactions on the invariant box `[0, M]` established here.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2007_11785

open Filter MeasureTheory Metric Set TopologicalSpace
open TauCeti TauCeti.PDE TauCeti.Semigroups
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

/-! ### Section 1: Stampacchia Truncation, Positivity, Upper Barrier, and Weak Well-Posedness -/

section StampacchiaAndWeakKPPH

variable {d : ℕ}

private lemma isFiniteMeasure_restrict_Ioo_kpph (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma isFiniteMeasure_restrict_Icc_kpph (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Icc a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩

/-- Signed Stampacchia negative part `v⁻ = min(v, 0) = -(-v)⁺` in `W^{1,2}(Ω)`. -/
def w1pNegPart {Ω : Opens (EuclideanSpace ℝ (Fin d))} (v : W1p volume Ω 2) :
    W1p volume Ω 2 :=
  -W1p.posPart (p := 2) ENNReal.ofNat_ne_top (-v)

theorem w1pNegPart_def {Ω : Opens (EuclideanSpace ℝ (Fin d))} (v : W1p volume Ω 2) :
    w1pNegPart v = -W1p.posPart (p := 2) ENNReal.ofNat_ne_top (-v) := rfl

private lemma w1p_value_neg {Ω : Opens (EuclideanSpace ℝ (Fin d))} (v : W1p volume Ω 2) :
    W1p.value (-v) = -W1p.value v := by
  rw [← W1p.valueL_apply, map_neg, W1p.valueL_apply]

private lemma w1p_gradient_neg {Ω : Opens (EuclideanSpace ℝ (Fin d))} (v : W1p volume Ω 2) :
    W1p.gradient (-v) = -W1p.gradient v := by
  rw [← W1p.gradientL_apply, map_neg, W1p.gradientL_apply]

private lemma w1p_const_zero_sub {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    (v : W1p volume Ω 2) :
    W1p.const (0 : ℝ) - v = -v := by
  let Ωs : Set (EuclideanSpace ℝ (Fin d)) := Ω
  apply W1p.ext_value
  rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply, W1p.value_const,
    w1p_value_neg]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (Lp.const 2 (volume.restrict Ωs) (0 : ℝ)) (W1p.value v),
    Lp.coeFn_const 2 (volume.restrict Ωs) (0 : ℝ), Lp.coeFn_neg (W1p.value v)]
    with x hsub h0 hneg
  rw [hsub, Pi.sub_apply, h0, Function.const_apply, hneg, Pi.neg_apply, zero_sub]

/-- Almost everywhere on `Ω`, `w1pNegPart v` agrees with `x ↦ min (v x) 0`. -/
theorem w1pNegPart_value_ae {Ω : Opens (EuclideanSpace ℝ (Fin d))} (v : W1p volume Ω 2) :
    (W1p.value (w1pNegPart v) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ min ((W1p.value v : EuclideanSpace ℝ (Fin d) → ℝ) x) 0 := by
  rw [w1pNegPart_def, w1p_value_neg, W1p.value_posPart, w1p_value_neg]
  filter_upwards [Lp.coeFn_neg (Lp.posPart (-W1p.value v)), Lp.coeFn_posPart (-W1p.value v),
    Lp.coeFn_neg (W1p.value v)] with x hneg1 hpos hneg2
  rw [hneg1, Pi.neg_apply, hpos, hneg2, Pi.neg_apply]
  rcases le_total ((W1p.value v : _ → ℝ) x) 0 with hx | hx
  · rw [min_eq_left hx, max_eq_left (neg_nonneg.mpr hx), neg_neg]
  · rw [min_eq_right hx, max_eq_right (neg_nonpos.mpr hx), neg_zero]

/-- **Stampacchia gradient identity (eq. (B.5)).** Almost everywhere on `Ω`,
`∇(v⁻) = χ_{v < 0} ∇v`. -/
theorem w1pNegPart_gradient_ae {Ω : Opens (EuclideanSpace ℝ (Fin d))} (v : W1p volume Ω 2) :
    (W1p.gradient (w1pNegPart v) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      {x | (W1p.value v : EuclideanSpace ℝ (Fin d) → ℝ) x < 0}.indicator
        (W1p.gradient v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
  rw [w1pNegPart_def, w1p_gradient_neg]
  filter_upwards [Lp.coeFn_neg (W1p.gradient (W1p.posPart (p := 2) ENNReal.ofNat_ne_top (-v))),
    W1p.gradient_posPart_ae (p := 2) ENNReal.ofNat_ne_top (-v),
    Lp.coeFn_neg (W1p.value v), Lp.coeFn_neg (W1p.gradient v)] with x hneg1 hgp hvn hgn
  rw [hneg1, Pi.neg_apply, hgp, w1p_value_neg, w1p_gradient_neg,
    Set.indicator_apply, Set.indicator_apply]
  simp only [Set.mem_ofPred_eq, hvn, Pi.neg_apply, hgn]
  by_cases hx : (W1p.value v : _ → ℝ) x < 0
  · have hpos : 0 < -((W1p.value v : _ → ℝ) x) := neg_pos.mpr hx
    simp [hx, hpos]
  · have hnp : ¬ (0 < -((W1p.value v : _ → ℝ) x)) := by linarith
    simp [hx, hnp]

/-- `w1pNegPart v = 0` in `W^{1,2}(Ω)` if and only if `0 ≤ v` a.e. on `Ω`. -/
theorem w1pNegPart_eq_zero_iff_ae_nonneg {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (v : W1p volume Ω 2) :
    w1pNegPart v = 0 ↔
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        0 ≤ (W1p.value v : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  let Ωs : Set (EuclideanSpace ℝ (Fin d)) := Ω
  constructor
  · intro h0
    have hv0 : W1p.value (w1pNegPart v) = 0 := by rw [h0, ← W1p.valueL_apply, map_zero]
    filter_upwards [w1pNegPart_value_ae v,
      hv0 ▸ Lp.coeFn_zero ℝ 2 (volume.restrict Ωs)] with x hx hz
    have hmin : min ((W1p.value v : _ → ℝ) x) 0 = 0 := hx.symm.trans hz
    exact min_eq_right_iff.mp hmin
  · intro hnn
    apply W1p.ext_value
    rw [← W1p.valueL_apply (0 : W1p volume Ω 2), map_zero]
    apply Lp.ext
    filter_upwards [w1pNegPart_value_ae v,
      Lp.coeFn_zero ℝ 2 (volume.restrict Ωs), hnn] with x hx hz h0
    rw [hx, hz, Pi.zero_apply, min_eq_right h0]

/-- **Stampacchia parabolic negative-part energy identity (eq. (B.7)).**
For any strong-in-time homogeneous Neumann heat solution `∂_t y = D Δ y + f` on `[0, T']` with
`D > 0` on a finite-measure open domain `Ω`,
`(1/2) ‖y⁻(t)‖² + D ∫₀ᵗ ‖∇y⁻(s)‖² ds = (1/2) ‖y₀⁻‖² + ∫₀ᵗ ⟪f(s), y⁻(s)⟫ ds`. -/
theorem stampacchia_negPart_energy_identity {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    {T' D : ℝ} (hT' : 0 ≤ T') (hD : 0 < D) {y₀ : W1p volume Ω 2}
    {f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {y : ℝ → W1p volume Ω 2}
    {y' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hsol : IsLinearNeumannParabolicSolution Ω T' D⁻¹ y₀ (fun s ↦ D⁻¹ • f s) y y')
    {t : ℝ} (ht : t ∈ Icc 0 T') :
    (1 / 2 : ℝ) * ‖W1p.value (w1pNegPart (y t))‖ ^ 2 +
        D * ∫ s in (0 : ℝ)..t, ‖W1p.gradient (w1pNegPart (y s))‖ ^ 2 =
      (1 / 2 : ℝ) * ‖W1p.value (w1pNegPart y₀)‖ ^ 2 +
        ∫ s in (0 : ℝ)..t, ⟪f s, W1p.value (w1pNegPart (y s))⟫_ℝ := by
  have hid := linearNeumannParabolic_const_sub_posPart_energy_identity hT' 0 hsol ht
  have hval_norm : ∀ w : W1p volume Ω 2,
      ‖W1p.value (W1p.posPart (p := 2) ENNReal.ofNat_ne_top (W1p.const 0 - w))‖ =
        ‖W1p.value (w1pNegPart w)‖ := fun w ↦ by
    rw [w1p_const_zero_sub, w1pNegPart_def, w1p_value_neg, norm_neg]
  have hgrad_norm : ∀ w : W1p volume Ω 2,
      ‖W1p.gradient (W1p.posPart (p := 2) ENNReal.ofNat_ne_top (W1p.const 0 - w))‖ =
        ‖W1p.gradient (w1pNegPart w)‖ := fun w ↦ by
    rw [w1p_const_zero_sub, w1pNegPart_def, w1p_gradient_neg, norm_neg]
  have hinner_eq : ∀ s : ℝ,
      ⟪D⁻¹ • f s,
          W1p.value (W1p.posPart (p := 2) ENNReal.ofNat_ne_top (W1p.const 0 - y s))⟫_ℝ =
        -(D⁻¹ * ⟪f s, W1p.value (w1pNegPart (y s))⟫_ℝ) := fun s ↦ by
    rw [w1p_const_zero_sub, real_inner_smul_left, w1pNegPart_def, w1p_value_neg, inner_neg_right,
      mul_neg, neg_neg]
  simp_rw [hval_norm, hgrad_norm, hinner_eq, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul, sub_neg_eq_add] at hid
  have hmul := congrArg (D * ·) hid
  have hDne : D ≠ 0 := hD.ne'
  calc (1 / 2 : ℝ) * ‖W1p.value (w1pNegPart (y t))‖ ^ 2 +
          D * ∫ s in (0 : ℝ)..t, ‖W1p.gradient (w1pNegPart (y s))‖ ^ 2
      = D * (D⁻¹ / 2 * ‖W1p.value (w1pNegPart (y t))‖ ^ 2 +
          ∫ s in (0 : ℝ)..t, ‖W1p.gradient (w1pNegPart (y s))‖ ^ 2) := by
        field_simp [hDne]
    _ = D * (D⁻¹ / 2 * ‖W1p.value (w1pNegPart y₀)‖ ^ 2 +
          D⁻¹ * ∫ s in (0 : ℝ)..t, ⟪f s, W1p.value (w1pNegPart (y s))⟫_ℝ) := hmul
    _ = (1 / 2 : ℝ) * ‖W1p.value (w1pNegPart y₀)‖ ^ 2 +
          ∫ s in (0 : ℝ)..t, ⟪f s, W1p.value (w1pNegPart (y s))⟫_ℝ := by
        field_simp [hDne]

/-- **Classical maximum principle from `stampacchia_negPart_energy_identity`.** If `y₀ ≥ 0` a.e.
and `f ≥ 0` a.e., then `y(t) ≥ 0` a.e. for all `t ∈ [0, T']`. -/
theorem ae_ge_zero_of_linearNeumannParabolic_nonneg_forcing
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    {T' D : ℝ} (hT' : 0 ≤ T') (hD : 0 < D) {y₀ : W1p volume Ω 2}
    {f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {y : ℝ → W1p volume Ω 2}
    {y' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hsol : IsLinearNeumannParabolicSolution Ω T' D⁻¹ y₀ (fun s ↦ D⁻¹ • f s) y y')
    (hy₀ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ (W1p.value y₀ : EuclideanSpace ℝ (Fin d) → ℝ) x)
    (hf : ∀ᵐ s ∂volume.restrict (Ioo 0 T'),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ (f s : _ → ℝ) x)
    {t : ℝ} (ht : t ∈ Icc 0 T') :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ (W1p.value (y t) : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  have hhid := stampacchia_negPart_energy_identity hT' hD hsol ht
  have hy0_neg : W1p.value (w1pNegPart y₀) = 0 := by
    rw [(w1pNegPart_eq_zero_iff_ae_nonneg y₀).mpr hy₀, ← W1p.valueL_apply, map_zero]
  rw [hy0_neg, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add] at hhid
  have hrhs_le : ∫ s in (0 : ℝ)..t, ⟪f s, W1p.value (w1pNegPart (y s))⟫_ℝ ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    refine integral_nonpos_of_ae <|
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hf).mono fun s hs ↦ ?_
    change ⟪f s, W1p.value (w1pNegPart (y s))⟫_ℝ ≤ 0
    rw [L2.inner_def]
    refine integral_nonpos_of_ae <|
      (hs.and (w1pNegPart_value_ae (y s))).mono fun x ⟨hfx, hnx⟩ ↦ ?_
    change ⟪(f s : _ → ℝ) x, (W1p.value (w1pNegPart (y s)) : _ → ℝ) x⟫_ℝ ≤ 0
    rw [RCLike.inner_apply, conj_trivial, hnx]
    exact mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) hfx
  have hg_nn : 0 ≤ D * ∫ s in (0 : ℝ)..t, ‖W1p.gradient (w1pNegPart (y s))‖ ^ 2 :=
    mul_nonneg hD.le (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _)
  have hval0 : W1p.value (w1pNegPart (y t)) = 0 :=
    norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by nlinarith [sq_nonneg ‖W1p.value (w1pNegPart (y t))‖]
  exact (w1pNegPart_eq_zero_iff_ae_nonneg (y t)).mp <|
    W1p.ext_value (hval0.trans (by rw [← W1p.valueL_apply, map_zero]))

/-- Strong-in-time weak solution of the **exact controlled KPPH PDE** (eq. (B.8)) on `[0, T']`:
`∂_t y = D Δ y + μ y - ν y² - δ ρ(y) + u` with homogeneous Neumann boundary conditions and
`y(0) = y₀`. -/
def IsControlledWeakKPPH (Ω : Opens (EuclideanSpace ℝ (Fin d))) (T' D : ℝ)
    (μ ν : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) (ρ : ℝ → ℝ) (y₀ : W1p volume Ω 2)
    (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (y : ℝ → W1p volume Ω 2)
    (y' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : Prop :=
  ∃ h : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
    IsLinearNeumannParabolicSolution Ω T' D⁻¹ y₀ h y y' ∧
    ∀ᵐ t ∂volume.restrict (Ioo 0 T'),
      (h t : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ D⁻¹ * (μ x * (W1p.value (y t) : _ → ℝ) x -
          ν x * ((W1p.value (y t) : _ → ℝ) x) ^ 2 -
          δ * ρ ((W1p.value (y t) : _ → ℝ) x) + (u t : _ → ℝ) x)

theorem isControlledWeakKPPH_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (T' D : ℝ)
    (μ ν : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) (ρ : ℝ → ℝ) (y₀ : W1p volume Ω 2)
    (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (y : ℝ → W1p volume Ω 2)
    (y' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    IsControlledWeakKPPH Ω T' D μ ν δ ρ y₀ u y y' =
      (∃ h : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
        IsLinearNeumannParabolicSolution Ω T' D⁻¹ y₀ h y y' ∧
        ∀ᵐ t ∂volume.restrict (Ioo 0 T'),
          (h t : EuclideanSpace ℝ (Fin d) → ℝ)
            =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
            fun x ↦ D⁻¹ * (μ x * (W1p.value (y t) : _ → ℝ) x -
              ν x * ((W1p.value (y t) : _ → ℝ) x) ^ 2 -
              δ * ρ ((W1p.value (y t) : _ → ℝ) x) + (u t : _ → ℝ) x)) := rfl

@[simp]
theorem isControlledWeakKPPH_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))} {T' D : ℝ}
    {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ} {ρ : ℝ → ℝ} {y₀ : W1p volume Ω 2}
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {y : ℝ → W1p volume Ω 2}
    {y' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} :
    IsControlledWeakKPPH Ω T' D μ ν δ ρ y₀ u y y' ↔
      ∃ h : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
        IsLinearNeumannParabolicSolution Ω T' D⁻¹ y₀ h y y' ∧
        ∀ᵐ t ∂volume.restrict (Ioo 0 T'),
          (h t : EuclideanSpace ℝ (Fin d) → ℝ)
            =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
            fun x ↦ D⁻¹ * (μ x * (W1p.value (y t) : _ → ℝ) x -
              ν x * ((W1p.value (y t) : _ → ℝ) x) ^ 2 -
              δ * ρ ((W1p.value (y t) : _ → ℝ) x) + (u t : _ → ℝ) x) := Iff.rfl

/-- Strong-in-time weak solution of the **modified controlled KPPH PDE** (eq. (B.9))
on `[0, T']`: `∂_t y = D Δ y + μ y - ν y |y| - δ ρ(y) + u`. -/
def IsControlledModifiedWeakKPPH (Ω : Opens (EuclideanSpace ℝ (Fin d))) (T' D : ℝ)
    (μ ν : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) (ρ : ℝ → ℝ) (y₀ : W1p volume Ω 2)
    (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (y : ℝ → W1p volume Ω 2)
    (y' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : Prop :=
  ∃ h : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
    IsLinearNeumannParabolicSolution Ω T' D⁻¹ y₀ h y y' ∧
    ∀ᵐ t ∂volume.restrict (Ioo 0 T'),
      (h t : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ D⁻¹ * (μ x * (W1p.value (y t) : _ → ℝ) x -
          ν x * ((W1p.value (y t) : _ → ℝ) x * |(W1p.value (y t) : _ → ℝ) x|) -
          δ * ρ ((W1p.value (y t) : _ → ℝ) x) + (u t : _ → ℝ) x)

theorem isControlledModifiedWeakKPPH_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (T' D : ℝ)
    (μ ν : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) (ρ : ℝ → ℝ) (y₀ : W1p volume Ω 2)
    (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (y : ℝ → W1p volume Ω 2)
    (y' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    IsControlledModifiedWeakKPPH Ω T' D μ ν δ ρ y₀ u y y' =
      (∃ h : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
        IsLinearNeumannParabolicSolution Ω T' D⁻¹ y₀ h y y' ∧
        ∀ᵐ t ∂volume.restrict (Ioo 0 T'),
          (h t : EuclideanSpace ℝ (Fin d) → ℝ)
            =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
            fun x ↦ D⁻¹ * (μ x * (W1p.value (y t) : _ → ℝ) x -
              ν x * ((W1p.value (y t) : _ → ℝ) x * |(W1p.value (y t) : _ → ℝ) x|) -
              δ * ρ ((W1p.value (y t) : _ → ℝ) x) + (u t : _ → ℝ) x)) := rfl

@[simp]
theorem isControlledModifiedWeakKPPH_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))} {T' D : ℝ}
    {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ} {ρ : ℝ → ℝ} {y₀ : W1p volume Ω 2}
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {y : ℝ → W1p volume Ω 2}
    {y' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} :
    IsControlledModifiedWeakKPPH Ω T' D μ ν δ ρ y₀ u y y' ↔
      ∃ h : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
        IsLinearNeumannParabolicSolution Ω T' D⁻¹ y₀ h y y' ∧
        ∀ᵐ t ∂volume.restrict (Ioo 0 T'),
          (h t : EuclideanSpace ℝ (Fin d) → ℝ)
            =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
            fun x ↦ D⁻¹ * (μ x * (W1p.value (y t) : _ → ℝ) x -
              ν x * ((W1p.value (y t) : _ → ℝ) x * |(W1p.value (y t) : _ → ℝ) x|) -
              δ * ρ ((W1p.value (y t) : _ → ℝ) x) + (u t : _ → ℝ) x) := Iff.rfl

/-- Strong-in-time weak solution of the **`M`-truncated controlled KPPH PDE** on `[0, T']`:
`∂_t y = D Δ y + μ y - ν truncSq M y - δ ρ(y) + u`. -/
def IsControlledTruncWeakKPPH (Ω : Opens (EuclideanSpace ℝ (Fin d))) (T' D M : ℝ)
    (μ ν : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) (ρ : ℝ → ℝ) (y₀ : W1p volume Ω 2)
    (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (y : ℝ → W1p volume Ω 2)
    (y' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : Prop :=
  ∃ h : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
    IsLinearNeumannParabolicSolution Ω T' D⁻¹ y₀ h y y' ∧
    ∀ᵐ t ∂volume.restrict (Ioo 0 T'),
      (h t : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ D⁻¹ * (μ x * (W1p.value (y t) : _ → ℝ) x +
          kpphTruncReaction ν δ ρ M x ((W1p.value (y t) : _ → ℝ) x) + (u t : _ → ℝ) x)

theorem isControlledTruncWeakKPPH_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (T' D M : ℝ)
    (μ ν : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) (ρ : ℝ → ℝ) (y₀ : W1p volume Ω 2)
    (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (y : ℝ → W1p volume Ω 2)
    (y' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    IsControlledTruncWeakKPPH Ω T' D M μ ν δ ρ y₀ u y y' =
      (∃ h : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
        IsLinearNeumannParabolicSolution Ω T' D⁻¹ y₀ h y y' ∧
        ∀ᵐ t ∂volume.restrict (Ioo 0 T'),
          (h t : EuclideanSpace ℝ (Fin d) → ℝ)
            =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
            fun x ↦ D⁻¹ * (μ x * (W1p.value (y t) : _ → ℝ) x +
              kpphTruncReaction ν δ ρ M x ((W1p.value (y t) : _ → ℝ) x) +
              (u t : _ → ℝ) x)) := rfl

@[simp]
theorem isControlledTruncWeakKPPH_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))} {T' D M : ℝ}
    {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ} {ρ : ℝ → ℝ} {y₀ : W1p volume Ω 2}
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {y : ℝ → W1p volume Ω 2}
    {y' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} :
    IsControlledTruncWeakKPPH Ω T' D M μ ν δ ρ y₀ u y y' ↔
      ∃ h : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
        IsLinearNeumannParabolicSolution Ω T' D⁻¹ y₀ h y y' ∧
        ∀ᵐ t ∂volume.restrict (Ioo 0 T'),
          (h t : EuclideanSpace ℝ (Fin d) → ℝ)
            =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
            fun x ↦ D⁻¹ * (μ x * (W1p.value (y t) : _ → ℝ) x +
              kpphTruncReaction ν δ ρ M x ((W1p.value (y t) : _ → ℝ) x) + (u t : _ → ℝ) x) :=
  Iff.rfl

/-- Shared Stampacchia + Grönwall positivity engine (eq. (B.10)): if
`⟪D • h s, y⁻(s)⟫ ≤ Mμ * ‖y⁻(s)‖²` for a.e. `s ∈ (0, T')` and `y₀ ≥ 0` a.e., then `y(t) ≥ 0` a.e.
for all `t ∈ [0, T']`. -/
private lemma ae_ge_zero_of_stampacchia_gronwall {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    {T' D Mμ : ℝ} (hT' : 0 ≤ T') (hD : 0 < D) (hMμ : 0 ≤ Mμ) {y₀ : W1p volume Ω 2}
    {h : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {y : ℝ → W1p volume Ω 2}
    {y' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hsol : IsLinearNeumannParabolicSolution Ω T' D⁻¹ y₀ h y y')
    (hy₀ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ (W1p.value y₀ : EuclideanSpace ℝ (Fin d) → ℝ) x)
    (hinner : ∀ᵐ s ∂volume.restrict (Ioo 0 T'),
      ⟪D • h s, W1p.value (w1pNegPart (y s))⟫_ℝ ≤ Mμ * ‖W1p.value (w1pNegPart (y s))‖ ^ 2)
    {t : ℝ} (ht : t ∈ Icc 0 T') :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ (W1p.value (y t) : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  have := isFiniteMeasure_restrict_Icc_kpph 0 T'
  rcases isLinearNeumannParabolicSolution_iff.mp hsol with
    ⟨hsol_cont, _, hsol_mem, _, hsol_pde⟩
  have hsol' : IsLinearNeumannParabolicSolution Ω T' D⁻¹ y₀ (fun s ↦ D⁻¹ • (D • h s)) y y' := by
    convert hsol using 1
    funext s; rw [smul_smul, inv_mul_cancel₀ hD.ne', one_smul]
  have hy0_neg : W1p.value (w1pNegPart y₀) = 0 := by
    rw [(w1pNegPart_eq_zero_iff_ae_nonneg y₀).mpr hy₀, ← W1p.valueL_apply, map_zero]
  let z : ℝ → ℝ := fun s ↦ ‖W1p.value (w1pNegPart (y s))‖ ^ 2
  have hz_cont : ContinuousOn z (Icc 0 T') := by
    have hneg_cont : ContinuousOn (fun s ↦ w1pNegPart (y s)) (Icc 0 T') :=
      ((W1p.continuous_posPart (p := 2) ENNReal.ofNat_ne_top).comp_continuousOn
        hsol_cont.neg).neg
    exact ((((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.comp_continuousOn
      hneg_cont).congr fun s _ ↦ (W1p.valueL_apply _).symm).norm).pow 2
  have hz_le : ∀ r ∈ Icc 0 T', z r ≤ 0 + ∫ s in (0 : ℝ)..r, (2 * Mμ) * z s := by
    intro r hr
    have hid := stampacchia_negPart_energy_identity hT' hD hsol' hr
    rw [hy0_neg, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add] at hid
    have hg_nn : 0 ≤ D * ∫ s in (0 : ℝ)..r, ‖W1p.gradient (w1pNegPart (y s))‖ ^ 2 :=
      mul_nonneg hD.le (intervalIntegral.integral_nonneg hr.1 fun _ _ ↦ sq_nonneg _)
    have hint_rhs : IntervalIntegrable (fun s ↦ Mμ * z s) volume 0 r :=
      ((hz_cont.mono (Icc_subset_Icc_right hr.2)).const_mul Mμ).intervalIntegrable_of_Icc hr.1
    have hinner_int :
        IntegrableOn (fun s ↦ ⟪D • h s, W1p.value (w1pNegPart (y s))⟫_ℝ) (Ioo 0 r) volume := by
      have hval_cont : ContinuousOn (fun s ↦ W1p.value (w1pNegPart (y s))) (Icc 0 T') :=
        ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.comp_continuousOn
          (((W1p.continuous_posPart (p := 2) ENNReal.ofNat_ne_top).comp_continuousOn
            hsol_cont.neg).neg)).congr fun s _ ↦ (W1p.valueL_apply _).symm
      have hgrad_cont : ContinuousOn (fun s ↦ ‖W1p.gradient (w1pNegPart (y s))‖ ^ 2) (Icc 0 T') :=
        ((((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).continuous.comp_continuousOn
          (((W1p.continuous_posPart (p := 2) ENNReal.ofNat_ne_top).comp_continuousOn
            hsol_cont.neg).neg)).congr fun s _ ↦ (W1p.gradientL_apply _).symm).norm).pow 2
      have := isFiniteMeasure_restrict_Ioo_kpph 0 T'
      have hval_mem :
          MemLp (fun s ↦ W1p.value (w1pNegPart (y s))) 2 (volume.restrict (Ioo 0 T')) :=
        hval_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
          Ioo_subset_Icc_self 2
      have hint1 :
          IntegrableOn (fun s ↦ ⟪y' s, W1p.value (w1pNegPart (y s))⟫_ℝ) (Ioo 0 r) volume :=
        (hsol_mem.integrable_inner hval_mem).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right hr.2) le_rfl)
      have hint2 : IntegrableOn (fun s ↦ D * ‖W1p.gradient (w1pNegPart (y s))‖ ^ 2)
          (Ioo 0 r) volume :=
        ((hgrad_cont.const_mul D).integrableOn_Icc.mono_set
          (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hr.2)))
      refine (hint1.add hint2).congr ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hr.2)
        hsol_pde] with s hs
      have htest := hs (w1pNegPart (y s))
      have hgrad_self : ⟪W1p.gradient (y s), W1p.gradient (w1pNegPart (y s))⟫_ℝ =
          ‖W1p.gradient (w1pNegPart (y s))‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [w1pNegPart_gradient_ae (y s)] with x hx
        rw [hx]
        by_cases hlt : (W1p.value (y s) : _ → ℝ) x < 0 <;> simp [hlt]
      rw [hgrad_self] at htest
      have hmul := congrArg (D * ·) htest
      have hDne : D ≠ 0 := hD.ne'
      rw [real_inner_smul_left]
      dsimp only [Pi.add_apply]
      field_simp [hDne] at hmul ⊢
      linarith
    have hint_le : ∫ s in (0 : ℝ)..r, ⟪D • h s, W1p.value (w1pNegPart (y s))⟫_ℝ ≤
        ∫ s in (0 : ℝ)..r, Mμ * z s := by
      rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact integral_mono_ae hinner_int
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1).mp hint_rhs)
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hr.2) hinner)
    have h2eq : ∫ s in (0 : ℝ)..r, (2 * Mμ) * z s = 2 * ∫ s in (0 : ℝ)..r, Mμ * z s := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    change z r ≤ _
    dsimp only [z] at hid ⊢
    linarith
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hz_cont
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (.of_forall fun _ ↦ by positivity) hz_le t ht
  rw [zero_mul] at hgron
  have hval0 : W1p.value (w1pNegPart (y t)) = 0 :=
    norm_eq_zero.mp <| sq_eq_zero_iff.mp <| le_antisymm hgron (sq_nonneg _)
  exact (w1pNegPart_eq_zero_iff_ae_nonneg (y t)).mp <|
    W1p.ext_value (hval0.trans (by rw [← W1p.valueL_apply, map_zero]))

/-- Pointwise inner-product estimate `(Key_stamp2)` for a reaction of the form
`μ y - ν * q(y) - δ ρ(y) + u` with `q(s) * min s 0 ≥ 0`. -/
private lemma inner_negPart_le_of_reaction_ae {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {D Mμ δ : ℝ} (hD : 0 < D)
    {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {ρ q : ℝ → ℝ}
    (hμ_bound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖μ x‖ ≤ Mμ)
    (hν_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ν x)
    (hρ_le0 : ∀ s ≤ 0, ρ s = 0) (hq : ∀ s : ℝ, 0 ≤ q s * min s 0)
    {hs_lp u_lp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {v : W1p volume Ω 2}
    (hu_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ (u_lp : _ → ℝ) x)
    (hh_ae : (hs_lp : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ D⁻¹ * (μ x * (W1p.value v : _ → ℝ) x -
        ν x * q ((W1p.value v : _ → ℝ) x) -
        δ * ρ ((W1p.value v : _ → ℝ) x) + (u_lp : _ → ℝ) x)) :
    ⟪D • hs_lp, W1p.value (w1pNegPart v)⟫_ℝ ≤ Mμ * ‖W1p.value (w1pNegPart v)‖ ^ 2 := by
  rw [L2.inner_def, ← Lp.integral_norm_sq_eq_norm_sq (W1p.value (w1pNegPart v)),
    ← integral_const_mul]
  have hint1 : Integrable (fun x ↦ ⟪(D • hs_lp : _ → ℝ) x,
      (W1p.value (w1pNegPart v) : _ → ℝ) x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Lp.memLp (D • hs_lp)).integrable_inner (Lp.memLp (W1p.value (w1pNegPart v)))
  have hint2 : Integrable (fun x ↦ Mμ * ‖(W1p.value (w1pNegPart v) : _ → ℝ) x‖ ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((Lp.memLp (W1p.value (w1pNegPart v))).integrable_norm_pow two_ne_zero).const_mul Mμ
  refine integral_mono_ae hint1 hint2 ?_
  filter_upwards [Lp.coeFn_smul D hs_lp, hh_ae, w1pNegPart_value_ae v, hμ_bound, hν_nn, hu_nn]
    with x hsm hhx hnx hμx hνx hux
  rw [RCLike.inner_apply, conj_trivial, hsm, Pi.smul_apply, smul_eq_mul, hhx, hnx,
    mul_inv_cancel_left₀ hD.ne', Real.norm_eq_abs, sq_abs]
  set s := (W1p.value v : _ → ℝ) x
  have h1 : μ x * s * min s 0 ≤ Mμ * (min s 0) ^ 2 := by
    have hμ_le : μ x ≤ Mμ := (le_abs_self (μ x)).trans (by simpa [Real.norm_eq_abs] using hμx)
    have hprod : s * min s 0 = (min s 0) ^ 2 := by
      rcases le_total s 0 with h | h
      · rw [min_eq_left h, sq]
      · rw [min_eq_right h, mul_zero, zero_pow two_ne_zero]
    rw [mul_assoc, hprod]
    exact mul_le_mul_of_nonneg_right hμ_le (sq_nonneg _)
  have h2 : 0 ≤ ν x * (q s * min s 0) := mul_nonneg hνx (hq s)
  have h3 : ρ s * min s 0 = 0 := by
    rcases le_total s 0 with h | h
    · rw [hρ_le0 s h, zero_mul]
    · rw [min_eq_right h, mul_zero]
  have h4 : (u_lp : _ → ℝ) x * min s 0 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hux (min_le_right _ _)
  have hexpand : min s 0 * (μ x * s - ν x * q s - δ * ρ s + (u_lp : _ → ℝ) x) =
      μ x * s * min s 0 - ν x * (q s * min s 0) - δ * (ρ s * min s 0) +
        (u_lp : _ → ℝ) x * min s 0 := by ring
  rw [hexpand, h3, mul_zero, sub_zero]
  linarith

/-- **Positivity of modified controlled KPPH solutions (eq. (B.10) + Grönwall).**
If `y₀ ≥ 0` a.e. and `u(t) ≥ 0` a.e., then any weak solution with modified reaction
`μ y - ν y |y| - δ ρ(y) + u` satisfies `y(t) ≥ 0` a.e. for all `t ∈ [0, T']`. -/
theorem ae_ge_zero_of_controlled_modified_kpph {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    {T' D Mμ δ : ℝ} (hT' : 0 ≤ T') (hD : 0 < D) (hMμ : 0 ≤ Mμ)
    {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ → ℝ}
    (hμ_bound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖μ x‖ ≤ Mμ)
    (hν_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ν x)
    (hρ_le0 : ∀ s ≤ 0, ρ s = 0) {y₀ : W1p volume Ω 2}
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {y : ℝ → W1p volume Ω 2}
    {y' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hsol : IsControlledModifiedWeakKPPH Ω T' D μ ν δ ρ y₀ u y y')
    (hy₀ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ (W1p.value y₀ : EuclideanSpace ℝ (Fin d) → ℝ) x)
    (hu_nn : ∀ᵐ s ∂volume.restrict (Ioo 0 T'),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ (u s : _ → ℝ) x)
    {t : ℝ} (ht : t ∈ Icc 0 T') :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ (W1p.value (y t) : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  obtain ⟨h, hlin, hh_ae⟩ := hsol
  refine ae_ge_zero_of_stampacchia_gronwall hT' hD hMμ hlin hy₀ ?_ ht
  filter_upwards [hh_ae, hu_nn] with s hhs hus
  refine inner_negPart_le_of_reaction_ae hD hμ_bound hν_nn hρ_le0
    (q := fun r ↦ r * |r|) (fun r ↦ ?_) hus hhs
  rcases le_total r 0 with hr | hr
  · rw [min_eq_left hr, mul_right_comm, ← sq]; exact mul_nonneg (sq_nonneg r) (abs_nonneg r)
  · rw [min_eq_right hr, mul_zero]

/-- **Positivity of `M`-truncated controlled KPPH solutions.** If `y₀ ≥ 0` a.e. and `u(t) ≥ 0`
a.e., then any weak solution with `M`-truncated reaction (`0 ≤ M`) satisfies `y(t) ≥ 0` a.e. for
all `t ∈ [0, T']`. -/
theorem ae_ge_zero_of_controlled_trunc_kpph {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    {T' D M Mμ δ : ℝ} (hT' : 0 ≤ T') (hD : 0 < D) (hM : 0 ≤ M) (hMμ : 0 ≤ Mμ)
    {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ → ℝ}
    (hμ_bound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖μ x‖ ≤ Mμ)
    (hν_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ν x)
    (hρ_le0 : ∀ s ≤ 0, ρ s = 0) {y₀ : W1p volume Ω 2}
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {y : ℝ → W1p volume Ω 2}
    {y' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hsol : IsControlledTruncWeakKPPH Ω T' D M μ ν δ ρ y₀ u y y')
    (hy₀ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ (W1p.value y₀ : EuclideanSpace ℝ (Fin d) → ℝ) x)
    (hu_nn : ∀ᵐ s ∂volume.restrict (Ioo 0 T'),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ (u s : _ → ℝ) x)
    {t : ℝ} (ht : t ∈ Icc 0 T') :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ (W1p.value (y t) : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  obtain ⟨h, hlin, hh_ae⟩ := hsol
  refine ae_ge_zero_of_stampacchia_gronwall hT' hD hMμ hlin hy₀ ?_ ht
  filter_upwards [hh_ae, hu_nn] with s hhs hus
  refine inner_negPart_le_of_reaction_ae (δ := δ) hD hμ_bound hν_nn hρ_le0
    (q := truncSq M) (fun r ↦ ?_) hus (hhs.mono fun x hx ↦ by
      dsimp only at hx ⊢; rw [hx, kpphTruncReaction_def]; ring)
  rcases le_total r 0 with hr | hr
  · rw [min_eq_left hr, mul_comm]; exact truncSq_mul_nonneg hM r
  · rw [min_eq_right hr, mul_zero]

/-- **Uniform upper barrier `y(t) ≤ M` a.e. for `M`-truncated controlled KPPH solutions.**
Whenever `1 ≤ M`, `M_μ + C_u ≤ ν_min * M`, `0 ≤ u ≤ C_u` a.e., and `y₀ ≤ M` a.e., Stampacchia's
upper comparison principle yields `y(t) ≤ M` a.e. for all `t ∈ [0, T']`. -/
theorem ae_le_const_of_controlled_trunc_kpph {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    {T' D M Mμ νMin Cu δ : ℝ} (hT' : 0 ≤ T') (hD : 0 < D) (hM1 : 1 ≤ M)
    (hCu : 0 ≤ Cu) (hδ : 0 ≤ δ) (hMbar : Mμ + Cu ≤ νMin * M)
    {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ → ℝ}
    (hμ_bound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖μ x‖ ≤ Mμ)
    (hν_lower : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), νMin ≤ ν x)
    (hρ_nn : ∀ s, 0 ≤ ρ s) {y₀ : W1p volume Ω 2}
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {y : ℝ → W1p volume Ω 2}
    {y' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hsol : IsControlledTruncWeakKPPH Ω T' D M μ ν δ ρ y₀ u y y')
    (hy₀ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (W1p.value y₀ : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ M)
    (hu_le : ∀ᵐ s ∂volume.restrict (Ioo 0 T'),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), (u s : _ → ℝ) x ≤ Cu)
    {t : ℝ} (ht : t ∈ Icc 0 T') :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (W1p.value (y t) : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ M := by
  obtain ⟨h, hlin, hh_ae⟩ := hsol
  refine (ae_le_const_of_isLinearNeumannParabolicSolution hT' (inv_pos.mpr hD) M hlin hy₀ ?_ ht).2
  filter_upwards [hh_ae, hu_le] with s hhs hus
  filter_upwards [hhs, hus, hμ_bound, hν_lower] with x hhx hux hμx hνx hgt
  rw [hhx]
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hD.le) ?_
  set r := (W1p.value (y s) : _ → ℝ) x
  have hr_pos : 0 < r := lt_trans (lt_of_lt_of_le zero_lt_one hM1) hgt
  have hr_ge1 : 1 ≤ r := hM1.trans hgt.le
  have htrunc : truncSq M r = r * M := by
    rw [truncSq_def, abs_of_pos hr_pos, min_eq_right hgt.le]
  have hμ_le : μ x ≤ Mμ := (le_abs_self (μ x)).trans (by simpa [Real.norm_eq_abs] using hμx)
  rw [kpphTruncReaction_def, htrunc]
  have h1 : μ x * r ≤ Mμ * r := mul_le_mul_of_nonneg_right hμ_le hr_pos.le
  have h2 : νMin * M * r ≤ ν x * (r * M) := by
    have : νMin * (r * M) ≤ ν x * (r * M) :=
      mul_le_mul_of_nonneg_right hνx (mul_nonneg hr_pos.le (by linarith))
    linarith
  have h3 : 0 ≤ δ * ρ r := mul_nonneg hδ (hρ_nn r)
  have h4 : (u s : _ → ℝ) x ≤ Cu * r := hux.trans (le_mul_of_one_le_right hCu hr_ge1)
  nlinarith

/-- **Uniform upper barrier `y(t) ≤ M` a.e. for exact controlled KPPH solutions.**
Every weak solution of the exact controlled KPPH equation with `y₀ ≤ M` a.e. and
`M ≥ max 1 ((M_μ + C_u) / ν_min)` automatically satisfies `y(t) ≤ M` a.e. on `[0, T']`. -/
theorem ae_le_const_of_controlled_exact_kpph {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    {T' D M Mμ νMin Cu δ : ℝ} (hT' : 0 ≤ T') (hD : 0 < D) (hM1 : 1 ≤ M)
    (hνMin : 0 < νMin) (hCu : 0 ≤ Cu) (hδ : 0 ≤ δ) (hMbar : Mμ + Cu ≤ νMin * M)
    {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ → ℝ}
    (hμ_bound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖μ x‖ ≤ Mμ)
    (hν_lower : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), νMin ≤ ν x)
    (hρ_nn : ∀ s, 0 ≤ ρ s) {y₀ : W1p volume Ω 2}
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {y : ℝ → W1p volume Ω 2}
    {y' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hsol : IsControlledWeakKPPH Ω T' D μ ν δ ρ y₀ u y y')
    (hy₀ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (W1p.value y₀ : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ M)
    (hu_le : ∀ᵐ s ∂volume.restrict (Ioo 0 T'),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), (u s : _ → ℝ) x ≤ Cu)
    {t : ℝ} (ht : t ∈ Icc 0 T') :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (W1p.value (y t) : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ M := by
  obtain ⟨h, hlin, hh_ae⟩ := hsol
  refine (ae_le_const_of_isLinearNeumannParabolicSolution hT' (inv_pos.mpr hD) M hlin hy₀ ?_ ht).2
  filter_upwards [hh_ae, hu_le] with s hhs hus
  filter_upwards [hhs, hus, hμ_bound, hν_lower] with x hhx hux hμx hνx hgt
  rw [hhx]
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hD.le) ?_
  set r := (W1p.value (y s) : _ → ℝ) x
  have hr_pos : 0 < r := lt_trans (lt_of_lt_of_le zero_lt_one hM1) hgt
  have hr_ge1 : 1 ≤ r := hM1.trans hgt.le
  have hμ_le : μ x ≤ Mμ := (le_abs_self (μ x)).trans (by simpa [Real.norm_eq_abs] using hμx)
  have h1 : μ x * r ≤ Mμ * r := mul_le_mul_of_nonneg_right hμ_le hr_pos.le
  have h2 : νMin * M * r ≤ ν x * r ^ 2 := by
    have hsq : M * r ≤ r ^ 2 := by nlinarith
    calc νMin * M * r = νMin * (M * r) := by ring
      _ ≤ ν x * r ^ 2 :=
          mul_le_mul hνx hsq (mul_nonneg (by linarith) hr_pos.le) (hνMin.le.trans hνx)
  have h3 : 0 ≤ δ * ρ r := mul_nonneg hδ (hρ_nn r)
  have h4 : (u s : _ → ℝ) x ≤ Cu * r := hux.trans (le_mul_of_one_le_right hCu hr_ge1)
  nlinarith

/-- **Global existence and uniqueness of controlled weak KPPH solutions on `[0, T']`.**
For any smooth bounded domain `Ω ⊂ ℝ^d` (`d ≥ 1`), `T' > 0`, `D > 0`, bounded measurable `μ`,
uniformly positive bounded measurable `ν`, Lipschitz harvesting function `ρ`, barrier `M ≥ 1` with
`M_μ + C_u ≤ ν_min * M`, initial datum `y₀ ∈ W^{1,2}(Ω)` with `0 ≤ y₀ ≤ M` a.e., and control
`u ∈ L²(0, T'; L²(Ω))` with `0 ≤ u ≤ C_u` a.e., there exists a unique nonnegative strong-in-time
weak solution `(y, y')` of `IsControlledWeakKPPH` on `[0, T']`. It stays in the invariant box
`0 ≤ y(t) ≤ M` a.e. for all `t ∈ [0, T']`, simultaneously solves `IsControlledModifiedWeakKPPH`,
`IsControlledTruncWeakKPPH`, and the linear Neumann parabolic equation driven by
`D⁻¹ • (M_μ y + F_M y + u)`, where `F_M y` agrees a.e. with both `-ν y² - δ ρ(y)` and
`-ν y |y| - δ ρ(y)`. -/
theorem existsUnique_controlled_weakKPPH (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {T' D M Mμ νMin νMax Cu δ : ℝ} (hT' : 0 < T') (hD : 0 < D) (hM1 : 1 ≤ M)
    (hMμ : 0 ≤ Mμ) (hνMin : 0 < νMin) (hνMax : 0 ≤ νMax) (hCu : 0 ≤ Cu) (hδ : 0 ≤ δ)
    (hMbar : Mμ + Cu ≤ νMin * M)
    {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ → ℝ} {Kρ : ℝ≥0}
    (hμ_meas : AEStronglyMeasurable μ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hμ_bound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖μ x‖ ≤ Mμ)
    (hν_meas : AEStronglyMeasurable ν (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hν_bound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖ν x‖ ≤ νMax)
    (hν_lower : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), νMin ≤ ν x)
    (hρ_lip : LipschitzWith Kρ ρ) (hρ_le0 : ∀ s ≤ 0, ρ s = 0) (hρ_nn : ∀ s, 0 ≤ ρ s)
    (y₀ : W1p volume Ω 2)
    (hy₀ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ (W1p.value y₀ : _ → ℝ) x ∧ (W1p.value y₀ : _ → ℝ) x ≤ M)
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hu_mem : MemLp u 2 (volume.restrict (Ioo 0 T')))
    (hu_box : ∀ᵐ s ∂volume.restrict (Ioo 0 T'),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        0 ≤ (u s : _ → ℝ) x ∧ (u s : _ → ℝ) x ≤ Cu) :
    have hM0 : 0 ≤ M := by linarith
    ∃ (y : ℝ → W1p volume Ω 2)
      (y' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
      IsControlledWeakKPPH Ω T' D μ ν δ ρ y₀ u y y' ∧
      IsControlledModifiedWeakKPPH Ω T' D μ ν δ ρ y₀ u y y' ∧
      IsControlledTruncWeakKPPH Ω T' D M μ ν δ ρ y₀ u y y' ∧
      IsLinearNeumannParabolicSolution Ω T' D⁻¹ y₀
        (fun t ↦ D⁻¹ • (mulBoundedLp Ω μ hμ_meas hμ_bound (W1p.value (y t)) +
          kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip (hρ_le0 0 le_rfl) hM0
            (W1p.value (y t)) + u t)) y y' ∧
      (∀ t ∈ Icc 0 T',
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          0 ≤ (W1p.value (y t) : _ → ℝ) x ∧ (W1p.value (y t) : _ → ℝ) x ≤ M) ∧
      (∀ t ∈ Icc 0 T',
        (kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip (hρ_le0 0 le_rfl) hM0
            (W1p.value (y t)) : _ → ℝ)
          =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          (fun x ↦ -ν x * ((W1p.value (y t) : _ → ℝ) x) ^ 2 -
            δ * ρ ((W1p.value (y t) : _ → ℝ) x)) ∧
        (kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip (hρ_le0 0 le_rfl) hM0
            (W1p.value (y t)) : _ → ℝ)
          =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          (fun x ↦ -ν x * ((W1p.value (y t) : _ → ℝ) x * |(W1p.value (y t) : _ → ℝ) x|) -
            δ * ρ ((W1p.value (y t) : _ → ℝ) x))) ∧
      (∀ (v : ℝ → W1p volume Ω 2)
        (v' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
        IsControlledWeakKPPH Ω T' D μ ν δ ρ y₀ u v v' →
        (∀ t ∈ Icc 0 T', ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          0 ≤ (W1p.value (v t) : _ → ℝ) x) →
        EqOn v y (Icc 0 T') ∧ v' =ᵐ[volume.restrict (Ioo 0 T')] y') := by
  intro hM0
  have := isFiniteMeasure_restrict_of_isBounded hΩ.isBounded
  have := isFiniteMeasure_restrict_Ioo_kpph 0 T'
  let Ωs : Set (EuclideanSpace ℝ (Fin d)) := Ω
  let u_cyl : Lp ℝ 2 (parabolicCylinderMeasure Ωs T') :=
    uncurryCylOpenL Ω T' 2 ENNReal.ofNat_ne_top (hu_mem.toLp u)
  have hu_cyl_slice : ∀ᵐ t ∂volume.restrict (Ioo 0 T'),
      (u t : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ωs]
        fun x ↦ (u_cyl : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (x, t) := by
    filter_upwards [hu_mem.coeFn_toLp,
      coeFn_uncurryCylOpenL_slice (Ω := Ω) (T := T') (p := 2) ENNReal.ofNat_ne_top
        (hu_mem.toLp u)] with t ht1 ht2
    rw [← ht1]; exact ht2
  let g_M : EuclideanSpace ℝ (Fin d) × ℝ → ℝ → ℝ := fun z s ↦
    D⁻¹ * (μ z.1 * s + kpphTruncReaction ν δ ρ M z.1 s + (u_cyl : _ → ℝ) z)
  let L_g : ℝ≥0 := ⟨D⁻¹ * (Mμ + kpphTruncLipConst M νMax δ Kρ),
    mul_nonneg (inv_nonneg.mpr hD.le)
      (add_nonneg hMμ (kpphTruncLipConst_nonneg hM0 hνMax δ Kρ))⟩
  have hg_meas : ∀ r : ℝ, AEStronglyMeasurable (fun z ↦ g_M z r)
      (parabolicCylinderMeasure Ωs T') := fun r ↦ by
    have hμc : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ μ z.1)
        (parabolicCylinderMeasure Ωs T') := by
      rw [parabolicCylinderMeasure_def]; exact hμ_meas.comp_fst
    have hνc : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ ν z.1)
        (parabolicCylinderMeasure Ωs T') := by
      rw [parabolicCylinderMeasure_def]; exact hν_meas.comp_fst
    exact (((hμc.mul aestronglyMeasurable_const).add
      ((hνc.neg.mul aestronglyMeasurable_const).sub aestronglyMeasurable_const)).add
        (Lp.aestronglyMeasurable u_cyl)).const_mul D⁻¹
  have hg0 : MemLp (fun z ↦ g_M z 0) 2 (parabolicCylinderMeasure Ωs T') := by
    have heq : (fun z ↦ g_M z 0) = fun z ↦ D⁻¹ * (u_cyl : _ → ℝ) z := by
      funext z
      simp [g_M, kpphTruncReaction_zero ν δ (hρ_le0 0 le_rfl)]
    rw [heq]
    exact (Lp.memLp u_cyl).const_mul D⁻¹
  have hg_lip : ∀ᵐ z ∂parabolicCylinderMeasure Ωs T', LipschitzWith L_g (g_M z) := by
    have hμc : ∀ᵐ z ∂parabolicCylinderMeasure Ωs T', ‖μ z.1‖ ≤ Mμ := by
      rw [parabolicCylinderMeasure_def]; exact Measure.quasiMeasurePreserving_fst.ae hμ_bound
    have hνc : ∀ᵐ z ∂parabolicCylinderMeasure Ωs T', ‖ν z.1‖ ≤ νMax := by
      rw [parabolicCylinderMeasure_def]; exact Measure.quasiMeasurePreserving_fst.ae hν_bound
    filter_upwards [hμc, hνc] with z hμz hνz
    refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
    change |g_M z s₁ - g_M z s₂| ≤ D⁻¹ * (Mμ + kpphTruncLipConst M νMax δ Kρ) * |s₁ - s₂|
    have hrew : g_M z s₁ - g_M z s₂ =
        D⁻¹ * (μ z.1 * (s₁ - s₂) +
          (kpphTruncReaction ν δ ρ M z.1 s₁ - kpphTruncReaction ν δ ρ M z.1 s₂)) := by
      dsimp only [g_M]; ring
    rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hD), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hD.le)
    have h1 : |μ z.1 * (s₁ - s₂)| ≤ Mμ * |s₁ - s₂| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hμz) (abs_nonneg _)
    have h2 := abs_kpphTruncReaction_sub_le hM0 δ hρ_lip hνz s₁ s₂
    have hadd := abs_add_le (μ z.1 * (s₁ - s₂))
      (kpphTruncReaction ν δ ρ M z.1 s₁ - kpphTruncReaction ν δ ρ M z.1 s₂)
    linarith
  obtain ⟨y, y', hy_semilin, _, hy_uniq⟩ :=
    existsUnique_semilinearNeumannParabolic_H1H_C0V hd hΩ hT' (inv_pos.mpr hD) y₀
      hg_meas hg0 hg_lip
  obtain ⟨h, _, hh_ae_g, hy_lin⟩ :=
    exists_linear_of_isSemilinearNeumannParabolicSolution hd hΩ hT' hg_meas hg0 hg_lip hy_semilin
  have hh_ae_trunc : ∀ᵐ t ∂volume.restrict (Ioo 0 T'),
      (h t : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ωs]
        fun x ↦ D⁻¹ * (μ x * (W1p.value (y t) : _ → ℝ) x +
          kpphTruncReaction ν δ ρ M x ((W1p.value (y t) : _ → ℝ) x) + (u t : _ → ℝ) x) := by
    filter_upwards [hh_ae_g, hu_cyl_slice] with t hht hut
    filter_upwards [hht, hut] with x hhx hux
    rw [hhx]; dsimp only [g_M]; rw [hux]
  have hy_trunc : IsControlledTruncWeakKPPH Ω T' D M μ ν δ ρ y₀ u y y' :=
    ⟨h, hy_lin, hh_ae_trunc⟩
  have hν_nn : ∀ᵐ x ∂volume.restrict Ωs, 0 ≤ ν x := hν_lower.mono fun _ hx ↦ hνMin.le.trans hx
  have hy_box : ∀ t ∈ Icc 0 T',
      ∀ᵐ x ∂volume.restrict Ωs, 0 ≤ (W1p.value (y t) : _ → ℝ) x ∧
        (W1p.value (y t) : _ → ℝ) x ≤ M := fun t ht ↦ by
    have hge := ae_ge_zero_of_controlled_trunc_kpph hT'.le hD hM0 hMμ hμ_bound hν_nn hρ_le0
      hy_trunc (hy₀.mono fun _ hx ↦ hx.1) (hu_box.mono fun _ hs ↦ hs.mono fun _ hx ↦ hx.1) ht
    have hle := ae_le_const_of_controlled_trunc_kpph hT'.le hD hM1 hCu hδ hMbar
      hμ_bound hν_lower hρ_nn hy_trunc (hy₀.mono fun _ hx ↦ hx.2)
      (hu_box.mono fun _ hs ↦ hs.mono fun _ hx ↦ hx.2) ht
    filter_upwards [hge, hle] with x hx1 hx2; exact ⟨hx1, hx2⟩
  have hy_exact : IsControlledWeakKPPH Ω T' D μ ν δ ρ y₀ u y y' := by
    refine ⟨h, hy_lin, ?_⟩
    filter_upwards [hh_ae_trunc, ae_restrict_mem measurableSet_Ioo] with t hht ht_mem
    filter_upwards [hht, hy_box t (Ioo_subset_Icc_self ht_mem)] with x hhx hbx
    rw [hhx, kpphTruncReaction_eq_sq_of_mem_Icc ν δ ρ x hbx.1 hbx.2]; ring
  have hy_mod : IsControlledModifiedWeakKPPH Ω T' D μ ν δ ρ y₀ u y y' := by
    refine ⟨h, hy_lin, ?_⟩
    filter_upwards [hh_ae_trunc, ae_restrict_mem measurableSet_Ioo] with t hht ht_mem
    filter_upwards [hht, hy_box t (Ioo_subset_Icc_self ht_mem)] with x hhx hbx
    have habs : |(W1p.value (y t) : _ → ℝ) x| ≤ M := by rw [abs_of_nonneg hbx.1]; exact hbx.2
    rw [hhx, kpphTruncReaction_eq_mul_abs_of_abs_le ν δ ρ x habs]; ring
  have hy_lin_op : IsLinearNeumannParabolicSolution Ω T' D⁻¹ y₀
      (fun t ↦ D⁻¹ • (mulBoundedLp Ω μ hμ_meas hμ_bound (W1p.value (y t)) +
        kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip (hρ_le0 0 le_rfl) hM0
          (W1p.value (y t)) + u t)) y y' := by
    rcases isLinearNeumannParabolicSolution_iff.mp hy_lin with ⟨h1, h2, h3, h4, hpde⟩
    refine isLinearNeumannParabolicSolution_iff.mpr ⟨h1, h2, h3, h4, ?_⟩
    filter_upwards [hpde, hh_ae_trunc] with t ht hht v
    have heq : h t = D⁻¹ • (mulBoundedLp Ω μ hμ_meas hμ_bound (W1p.value (y t)) +
        kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip (hρ_le0 0 le_rfl) hM0
          (W1p.value (y t)) + u t) := by
      apply Lp.ext
      filter_upwards [hht,
        Lp.coeFn_smul D⁻¹ (mulBoundedLp Ω μ hμ_meas hμ_bound (W1p.value (y t)) +
          kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip (hρ_le0 0 le_rfl) hM0
            (W1p.value (y t)) + u t),
        Lp.coeFn_add (mulBoundedLp Ω μ hμ_meas hμ_bound (W1p.value (y t)) +
          kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip (hρ_le0 0 le_rfl) hM0
            (W1p.value (y t))) (u t),
        Lp.coeFn_add (mulBoundedLp Ω μ hμ_meas hμ_bound (W1p.value (y t)))
          (kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip (hρ_le0 0 le_rfl) hM0
            (W1p.value (y t))),
        mulBoundedLp_ae Ω μ hμ_meas hμ_bound (W1p.value (y t)),
        kpphTruncNonlin_ae Ω hνMax hν_meas hν_bound δ hρ_lip (hρ_le0 0 le_rfl) hM0
          (W1p.value (y t))] with x hhx hsm hadd1 hadd2 hmul htr
      rw [hhx, hsm, Pi.smul_apply, smul_eq_mul, hadd1, Pi.add_apply, hadd2, Pi.add_apply,
        hmul, htr]
    rw [← heq]; exact ht v
  have hagree : ∀ t ∈ Icc 0 T',
      (kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip (hρ_le0 0 le_rfl) hM0
          (W1p.value (y t)) : _ → ℝ)
        =ᵐ[volume.restrict Ωs]
        (fun x ↦ -ν x * ((W1p.value (y t) : _ → ℝ) x) ^ 2 -
          δ * ρ ((W1p.value (y t) : _ → ℝ) x)) ∧
      (kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip (hρ_le0 0 le_rfl) hM0
          (W1p.value (y t)) : _ → ℝ)
        =ᵐ[volume.restrict Ωs]
        (fun x ↦ -ν x * ((W1p.value (y t) : _ → ℝ) x * |(W1p.value (y t) : _ → ℝ) x|) -
          δ * ρ ((W1p.value (y t) : _ → ℝ) x)) := fun t ht ↦
    ⟨kpphTruncNonlin_ae_eq_sq Ω hνMax hν_meas hν_bound δ hρ_lip (hρ_le0 0 le_rfl) hM0
        (hy_box t ht),
     kpphTruncNonlin_ae_eq_mul_abs Ω hνMax hν_meas hν_bound δ hρ_lip (hρ_le0 0 le_rfl) hM0
       ((hy_box t ht).mono fun x hx ↦ by rw [abs_of_nonneg hx.1]; exact hx.2)⟩
  refine ⟨y, y', hy_exact, hy_mod, hy_trunc, hy_lin_op, hy_box, hagree, fun v v' hv hv_nn ↦ ?_⟩
  obtain ⟨hv_h, hv_lin, hv_ae⟩ := hv
  have hv_le : ∀ t ∈ Icc 0 T', ∀ᵐ x ∂volume.restrict Ωs, (W1p.value (v t) : _ → ℝ) x ≤ M :=
    fun t ht ↦ ae_le_const_of_controlled_exact_kpph hT'.le hD hM1 hνMin hCu hδ hMbar
      hμ_bound hν_lower hρ_nn ⟨hv_h, hv_lin, hv_ae⟩ (hy₀.mono fun _ hx ↦ hx.2)
      (hu_box.mono fun _ hs ↦ hs.mono fun _ hx ↦ hx.2) ht
  have hv_semilin : IsSemilinearNeumannParabolicSolution Ω T' D⁻¹ y₀ g_M v v' := by
    refine isSemilinearNeumannParabolicSolution_of_linear hv_lin ?_
    filter_upwards [hv_ae, hu_cyl_slice, ae_restrict_mem measurableSet_Ioo] with t hvt hut ht_mem
    filter_upwards [hvt, hut, hv_nn t (Ioo_subset_Icc_self ht_mem),
      hv_le t (Ioo_subset_Icc_self ht_mem)] with x hvx hux hge hle
    rw [hvx]; dsimp only [g_M]
    rw [kpphTruncReaction_eq_sq_of_mem_Icc ν δ ρ x hge hle, ← hux]; ring
  exact hy_uniq v v' hv_semilin

end StampacchiaAndWeakKPPH

/-! ### Section 2: Uniform-in-Control `L²` Energy & Grönwall Bound for `y` -/

section UniformStateEnergy

variable {d : ℕ}

/-- Spatial Cauchy–Schwarz bound on bounded `Ω`: `∫_Ω |v(x)| dx ≤ √|Ω| ‖v‖_{L²(Ω)}`. -/
theorem integral_abs_lp_le_sqrt_vol_mul_norm {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    (v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), |(v : _ → ℝ) x| ≤
      Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) * ‖v‖ := by
  let Ωs : Set (EuclideanSpace ℝ (Fin d)) := Ω
  let c1 : Lp ℝ 2 (volume.restrict Ωs) := Lp.const 2 (volume.restrict Ωs) (1 : ℝ)
  let va : Lp ℝ 2 (volume.restrict Ωs) := (Lp.memLp v).abs.toLp _
  have hinner : ⟪c1, va⟫_ℝ = ∫ x in Ωs, |(v : _ → ℝ) x| := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 (volume.restrict Ωs) (1 : ℝ),
      (Lp.memLp v).abs.coeFn_toLp] with x h1 ha
    dsimp only [c1, va]
    rw [RCLike.inner_apply, conj_trivial, h1, Function.const_apply, ha, Pi.abs_apply, mul_one]
  have hc1_norm : ‖c1‖ = Real.sqrt (volume.real Ωs) := by
    have hc1_sq : (fun x ↦ ‖(c1 : _ → ℝ) x‖ ^ 2) =ᵐ[volume.restrict Ωs] fun _ ↦ (1 : ℝ) :=
      (Lp.coeFn_const 2 (volume.restrict Ωs) (1 : ℝ)).mono fun x hx ↦ by
        dsimp only [c1]
        rw [hx, Function.const_apply, norm_one, one_pow]
    have hsq : ‖c1‖ ^ 2 = volume.real Ωs := by
      rw [← Lp.integral_norm_sq_eq_norm_sq c1, integral_congr_ae hc1_sq,
        integral_const, smul_eq_mul, mul_one, Measure.real, Measure.real,
        Measure.restrict_apply_univ]
    rw [← hsq, Real.sqrt_sq (norm_nonneg c1)]
  have hva_norm : ‖va‖ ≤ ‖v‖ :=
    Lp.norm_le_norm_of_ae_le ((Lp.memLp v).abs.coeFn_toLp.mono fun x hx ↦ by
      dsimp only [va]
      rw [hx, Pi.abs_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs])
  calc ∫ x in Ωs, |(v : _ → ℝ) x| = ⟪c1, va⟫_ℝ := hinner.symm
    _ ≤ ‖c1‖ * ‖va‖ := real_inner_le_norm c1 va
    _ ≤ Real.sqrt (volume.real Ωs) * ‖v‖ := by
        rw [hc1_norm]; exact mul_le_mul_of_nonneg_left hva_norm (Real.sqrt_nonneg _)

/-- AM–GM / Hölder corollary: `∫_Ω |v(x)| dx ≤ (1/2) (|Ω| + ‖v‖_{L²(Ω)}²)`. -/
theorem integral_abs_lp_le_half_vol_add_norm_sq {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    (v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), |(v : _ → ℝ) x| ≤
      (1 / 2 : ℝ) * (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) + ‖v‖ ^ 2) := by
  have hcs := integral_abs_lp_le_sqrt_vol_mul_norm v
  have hsq : (Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))))) ^ 2 =
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := Real.sq_sqrt measureReal_nonneg
  nlinarith [sq_nonneg (Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) - ‖v‖)]

/-- **Controlled KPPH `L²` energy inequality (eq. (B.15)).**
With `c₁ = M_μ + C_u / 2` and `c₂ = (C_u / 2) |Ω|`, every nonnegative controlled weak KPPH
solution satisfies
`(1/2) ‖y(t)‖² + D ∫₀ᵗ ‖∇y(s)‖² ds ≤ (1/2) ‖y₀‖² + ∫₀ᵗ (c₁ ‖y(s)‖² + c₂) ds`. -/
theorem controlled_weakKPPH_l2_energy_ineq {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    {T' D Mμ Cu δ : ℝ} (hT' : 0 ≤ T') (hD : 0 < D) (hCu : 0 ≤ Cu) (hδ : 0 ≤ δ)
    {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ → ℝ}
    (hμ_bound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖μ x‖ ≤ Mμ)
    (hν_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ν x)
    (hρ_nn : ∀ s, 0 ≤ ρ s) {y₀ : W1p volume Ω 2}
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {y : ℝ → W1p volume Ω 2}
    {y' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hsol : IsControlledWeakKPPH Ω T' D μ ν δ ρ y₀ u y y')
    (hy_nn : ∀ t ∈ Icc 0 T', ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ (W1p.value (y t) : _ → ℝ) x)
    (hu_le : ∀ᵐ s ∂volume.restrict (Ioo 0 T'),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), (u s : _ → ℝ) x ≤ Cu)
    {t : ℝ} (ht : t ∈ Icc 0 T') :
    let c₁ := Mμ + Cu / 2
    let c₂ := (Cu / 2) * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (1 / 2 : ℝ) * ‖W1p.value (y t)‖ ^ 2 + D * ∫ s in (0 : ℝ)..t, ‖W1p.gradient (y s)‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖W1p.value y₀‖ ^ 2 + ∫ s in (0 : ℝ)..t, (c₁ * ‖W1p.value (y s)‖ ^ 2 + c₂) := by
  intro c₁ c₂
  let Ωs : Set (EuclideanSpace ℝ (Fin d)) := Ω
  have := isFiniteMeasure_restrict_Ioo_kpph 0 T'
  obtain ⟨h, hlin, hh_ae⟩ := hsol
  rcases isLinearNeumannParabolicSolution_iff.mp hlin with
    ⟨hlin_cont, _, hlin_mem, _, hlin_pde⟩
  have hid := linearNeumannParabolic_l2_energy_identity hT' hlin ht
  have hmul := congrArg (D * ·) hid
  have hDne : D ≠ 0 := hD.ne'
  have hen : (1 / 2 : ℝ) * ‖W1p.value (y t)‖ ^ 2 +
      D * ∫ s in (0 : ℝ)..t, ‖W1p.gradient (y s)‖ ^ 2 =
      (1 / 2 : ℝ) * ‖W1p.value y₀‖ ^ 2 + ∫ s in (0 : ℝ)..t, ⟪D • h s, W1p.value (y s)⟫_ℝ := by
    have hpull : D * ∫ s in (0 : ℝ)..t, ⟪h s, W1p.value (y s)⟫_ℝ =
        ∫ s in (0 : ℝ)..t, ⟪D • h s, W1p.value (y s)⟫_ℝ := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ (real_inner_smul_left _ _ _).symm
    calc (1 / 2 : ℝ) * ‖W1p.value (y t)‖ ^ 2 + D * ∫ s in (0 : ℝ)..t, ‖W1p.gradient (y s)‖ ^ 2
        = D * (D⁻¹ / 2 * ‖W1p.value (y t)‖ ^ 2 +
            ∫ s in (0 : ℝ)..t, ‖W1p.gradient (y s)‖ ^ 2) := by
          field_simp [hDne]
      _ = D * (D⁻¹ / 2 * ‖W1p.value y₀‖ ^ 2 +
            ∫ s in (0 : ℝ)..t, ⟪h s, W1p.value (y s)⟫_ℝ) := hmul
      _ = (1 / 2 : ℝ) * ‖W1p.value y₀‖ ^ 2 + D * ∫ s in (0 : ℝ)..t, ⟪h s, W1p.value (y s)⟫_ℝ := by
          field_simp [hDne]
      _ = (1 / 2 : ℝ) * ‖W1p.value y₀‖ ^ 2 +
            ∫ s in (0 : ℝ)..t, ⟪D • h s, W1p.value (y s)⟫_ℝ := by
          rw [hpull]
  rw [hen]
  refine add_le_add le_rfl ?_
  have hval_cont : ContinuousOn (fun s ↦ W1p.value (y s)) (Icc 0 T') :=
    ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.comp_continuousOn
      hlin_cont).congr fun s _ ↦ (W1p.valueL_apply (y s)).symm
  have hgrad_cont : ContinuousOn (fun s ↦ ‖W1p.gradient (y s)‖ ^ 2) (Icc 0 T') :=
    ((((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).continuous.comp_continuousOn
      hlin_cont).congr fun s _ ↦ (W1p.gradientL_apply (y s)).symm).norm).pow 2
  have hval_mem : MemLp (fun s ↦ W1p.value (y s)) 2 (volume.restrict (Ioo 0 T')) :=
    hval_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hlhs_int : IntegrableOn (fun s ↦ ⟪D • h s, W1p.value (y s)⟫_ℝ) (Ioo 0 t) volume := by
    have hi1 : IntegrableOn (fun s ↦ ⟪y' s, W1p.value (y s)⟫_ℝ) (Ioo 0 t) volume :=
      (hlin_mem.integrable_inner hval_mem).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)
    have hi2 : IntegrableOn (fun s ↦ D * ‖W1p.gradient (y s)‖ ^ 2) (Ioo 0 t) volume :=
      (hgrad_cont.const_mul D).integrableOn_Icc.mono_set
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
    refine (hi1.add hi2).congr ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2)
      hlin_pde] with s hs
    have htest := hs (y s)
    rw [real_inner_self_eq_norm_sq] at htest
    have hmul' := congrArg (D * ·) htest
    rw [real_inner_smul_left]
    dsimp only [Pi.add_apply]
    field_simp [hDne] at hmul' ⊢
    linarith
  have hrhs_int : IntegrableOn (fun s ↦ c₁ * ‖W1p.value (y s)‖ ^ 2 + c₂) (Ioo 0 t) volume :=
    (((hval_cont.norm.pow 2).const_mul c₁).add continuousOn_const).integrableOn_Icc.mono_set
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine integral_mono_ae hlhs_int hrhs_int ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hh_ae,
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hu_le,
    ae_restrict_mem measurableSet_Ioo] with s hhs hus hs_mem
  have hs_nn := hy_nn s ⟨hs_mem.1.le, hs_mem.2.le.trans ht.2⟩
  have h1 : ⟪D • h s, W1p.value (y s)⟫_ℝ ≤
      Mμ * ‖W1p.value (y s)‖ ^ 2 + Cu * ∫ x in Ωs, |(W1p.value (y s) : _ → ℝ) x| := by
    rw [L2.inner_def, ← Lp.integral_norm_sq_eq_norm_sq (W1p.value (y s)), ← integral_const_mul,
      ← integral_const_mul]
    have hia : Integrable (fun x ↦ ⟪(D • h s : _ → ℝ) x, (W1p.value (y s) : _ → ℝ) x⟫_ℝ)
        (volume.restrict Ωs) :=
      (Lp.memLp (D • h s)).integrable_inner (Lp.memLp (W1p.value (y s)))
    have hib : Integrable (fun x ↦ Mμ * ‖(W1p.value (y s) : _ → ℝ) x‖ ^ 2)
        (volume.restrict Ωs) :=
      ((Lp.memLp (W1p.value (y s))).integrable_norm_pow two_ne_zero).const_mul Mμ
    have hic : Integrable (fun x ↦ Cu * |(W1p.value (y s) : _ → ℝ) x|)
        (volume.restrict Ωs) :=
      ((Lp.memLp (W1p.value (y s))).integrable one_le_two).norm.const_mul Cu
    rw [← integral_add hib hic]
    refine integral_mono_ae hia (hib.add hic) ?_
    filter_upwards [Lp.coeFn_smul D (h s), hhs, hs_nn, hus, hμ_bound, hν_nn]
      with x hsm hhx hyn hux hμx hνx
    rw [RCLike.inner_apply, conj_trivial, hsm, Pi.smul_apply, smul_eq_mul, hhx,
      mul_inv_cancel_left₀ hDne, Real.norm_eq_abs, sq_abs, abs_of_nonneg hyn]
    have hμ_le : μ x ≤ Mμ := (le_abs_self (μ x)).trans (by simpa [Real.norm_eq_abs] using hμx)
    set r := (W1p.value (y s) : _ → ℝ) x
    have hterm1 : μ x * r * r ≤ Mμ * r ^ 2 := by rw [mul_assoc, ← sq]; gcongr
    have hterm2 : 0 ≤ ν x * r ^ 2 * r := mul_nonneg (mul_nonneg hνx (sq_nonneg r)) hyn
    have hterm3 : 0 ≤ δ * ρ r * r := mul_nonneg (mul_nonneg hδ (hρ_nn r)) hyn
    have hterm4 : (u s : _ → ℝ) x * r ≤ Cu * r := mul_le_mul_of_nonneg_right hux hyn
    nlinarith
  have hholder := integral_abs_lp_le_half_vol_add_norm_sq (W1p.value (y s))
  dsimp only [c₁, c₂]
  nlinarith

/-- Explicit uniform-in-control `L²(Ω)` energy bound `C_y(T', y₀)` for controlled KPPH
trajectories. -/
def kpphStateEnergyBound (Ω : Opens (EuclideanSpace ℝ (Fin d))) (Mμ Cu T' : ℝ)
    (y₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : ℝ :=
  Real.sqrt ((‖y₀‖ ^ 2 + Cu * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) * T') *
    Real.exp ((2 * Mμ + Cu) * T'))

theorem kpphStateEnergyBound_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (Mμ Cu T' : ℝ)
    (y₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    kpphStateEnergyBound Ω Mμ Cu T' y₀ =
      Real.sqrt ((‖y₀‖ ^ 2 + Cu * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) * T') *
        Real.exp ((2 * Mμ + Cu) * T')) := rfl

theorem kpphStateEnergyBound_nonneg (Ω : Opens (EuclideanSpace ℝ (Fin d))) (Mμ Cu T' : ℝ)
    (y₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    0 ≤ kpphStateEnergyBound Ω Mμ Cu T' y₀ := Real.sqrt_nonneg _

/-- **Uniform-in-control `L²(Ω)` bound for controlled KPPH (eq. (A.9a)).**
Every nonnegative controlled weak KPPH trajectory satisfies
`‖y(t)‖_{L²(Ω)} ≤ kpphStateEnergyBound Ω Mμ Cu T' (W1p.value y₀)` uniformly over `[0, T']`,
independently of `u`. -/
theorem norm_controlled_weakKPPH_le {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    {T' D Mμ Cu δ : ℝ} (hT' : 0 ≤ T') (hD : 0 < D) (hMμ : 0 ≤ Mμ) (hCu : 0 ≤ Cu) (hδ : 0 ≤ δ)
    {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ → ℝ}
    (hμ_bound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖μ x‖ ≤ Mμ)
    (hν_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ν x)
    (hρ_nn : ∀ s, 0 ≤ ρ s) {y₀ : W1p volume Ω 2}
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {y : ℝ → W1p volume Ω 2}
    {y' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hsol : IsControlledWeakKPPH Ω T' D μ ν δ ρ y₀ u y y')
    (hy_nn : ∀ t ∈ Icc 0 T', ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ (W1p.value (y t) : _ → ℝ) x)
    (hu_le : ∀ᵐ s ∂volume.restrict (Ioo 0 T'),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), (u s : _ → ℝ) x ≤ Cu)
    {t : ℝ} (ht : t ∈ Icc 0 T') :
    ‖W1p.value (y t)‖ ≤ kpphStateEnergyBound Ω Mμ Cu T' (W1p.value y₀) := by
  let Ωs : Set (EuclideanSpace ℝ (Fin d)) := Ω
  have := isFiniteMeasure_restrict_Icc_kpph 0 T'
  have ⟨_, hlin, _⟩ := hsol
  rcases isLinearNeumannParabolicSolution_iff.mp hlin with ⟨hlin_cont, _, _, _, _⟩
  let z : ℝ → ℝ := fun s ↦ ‖W1p.value (y s)‖ ^ 2
  have hz_cont : ContinuousOn z (Icc 0 T') :=
    ((((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.comp_continuousOn
      hlin_cont).congr fun s _ ↦ (W1p.valueL_apply (y s)).symm).norm).pow 2
  let C₀ : ℝ := ‖W1p.value y₀‖ ^ 2 + Cu * volume.real Ωs * T'
  have hC₀_nn : 0 ≤ C₀ := by
    have hvol : 0 ≤ volume.real Ωs := measureReal_nonneg
    dsimp only [C₀]; positivity
  have hstep : ∀ r ∈ Icc 0 T', z r ≤ C₀ + ∫ s in (0 : ℝ)..r, (2 * Mμ + Cu) * z s := by
    intro r hr
    have hen := controlled_weakKPPH_l2_energy_ineq hT' hD hCu hδ hμ_bound hν_nn hρ_nn
      hsol hy_nn hu_le hr
    have hg_nn : 0 ≤ D * ∫ s in (0 : ℝ)..r, ‖W1p.gradient (y s)‖ ^ 2 :=
      mul_nonneg hD.le (intervalIntegral.integral_nonneg hr.1 fun _ _ ↦ sq_nonneg _)
    have hsplit : ∫ s in (0 : ℝ)..r,
        ((Mμ + Cu / 2) * z s + (Cu / 2) * volume.real Ωs) =
        (∫ s in (0 : ℝ)..r, (Mμ + Cu / 2) * z s) + r * ((Cu / 2) * volume.real Ωs) := by
      rw [intervalIntegral.integral_add
        ((hz_cont.mono (Icc_subset_Icc_right hr.2)).const_mul _ |>.intervalIntegrable_of_Icc hr.1)
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have h2int : ∫ s in (0 : ℝ)..r, (2 * Mμ + Cu) * z s =
        2 * ∫ s in (0 : ℝ)..r, (Mμ + Cu / 2) * z s := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    have hr_le : r * (Cu * volume.real Ωs) ≤ T' * (Cu * volume.real Ωs) :=
      mul_le_mul_of_nonneg_right hr.2 (mul_nonneg hCu measureReal_nonneg)
    dsimp only [z, C₀] at hen hsplit h2int ⊢
    linarith
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hz_cont
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (.of_forall fun _ ↦ by positivity) hstep t ht
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hgron
  have hexp_le : Real.exp (t * (2 * Mμ + Cu)) ≤ Real.exp ((2 * Mμ + Cu) * T') :=
    Real.exp_le_exp.mpr (by nlinarith [ht.2])
  have hsq_le : ‖W1p.value (y t)‖ ^ 2 ≤ C₀ * Real.exp ((2 * Mμ + Cu) * T') :=
    hgron.trans (mul_le_mul_of_nonneg_left hexp_le hC₀_nn)
  rw [kpphStateEnergyBound_def]
  exact Real.le_sqrt_of_sq_le hsq_le

end UniformStateEnergy

end Papers.arxiv_2007_11785
