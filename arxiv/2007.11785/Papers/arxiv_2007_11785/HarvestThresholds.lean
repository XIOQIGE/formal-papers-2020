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

public import Papers.arxiv_2007_11785.SteadyStates

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# KPPH Critical Harvesting Thresholds and Reserve Management Constraints

Analytic harvesting threshold bounds, sharp critical harvesting threshold existence, and reserve
management control constraints for the stationary harvested Kolmogorov–Petrovsky–Piskunov (KPPH)
equation on a domain `Ω ⊂ ℝᵈ` in `W^{1,2}(Ω)`:

1. Analytic lower harvesting threshold `δ₁`: an explicit scaled principal eigenfunction subsolution
   yields a significant stationary solution satisfying `p_δ ≥ -λ₁ φ₁ / (ν_max (1 + φ₁_min))` for
   all `0 ≤ δ ≤ δ₁`.
2. Analytic upper harvesting threshold `δ₂`: a dimension-independent weak Stampacchia `p / φ₁`
   test-function argument proves that every nonnegative bounded stationary solution for `δ > δ₂`
   is remnant.
3. Existence of the sharp critical harvesting threshold `δ* ∈ [δ₁, δ₂]` separating existence
   (`0 ≤ δ ≤ δ*`) and nonexistence (`δ > δ*`) of positive bounded significant stationary solutions.
4. Reserve management constraint equivalence on disjoint habitat subdomains, the implied
   unsupervised release bound, and the explicit constant `C = α M_tot / (2 (T - τ))` for `K = 8`,
   `|Λ_j| = 1 / 16`.

## Main declarations

- `isWeakKPPHSubsolution_eigenScale`, `exists_weakStationaryKPPH_ge_eigenScale`,
  `exists_significant_of_le_thresholdDelta1`: eigenfunction subsolution and existence of
  significant stationary solutions for `δ ≤ δ₁`.
- `isRemnantOn_of_gt_thresholdDelta2`, `isRemnantContinuousOn_of_gt_thresholdDelta2`: weak
  Stampacchia proof that every nonnegative bounded stationary solution for `δ > δ₂` is remnant.
- `significantHarvestSet`, `significantHarvestSet_def`, `exists_critical_harvest_threshold`:
  sharp critical harvesting threshold `δ* ∈ [δ₁, δ₂]`.
- `reserveControlConstraint_iff`, `unsupervisedRelease_le_of_reserveControlConstraint`,
  `reserveConst_eq_of_uniform_subdomains`, `reserveConst_eq_of_eight_subdomains`: reserve
  management constraint equivalence and explicit uniform control constant.

## Source correspondence

Formalizes harvesting-threshold and reserve-constraint results from `arXiv:2007.11785v1`
(`KPP_optimal_control_arXiv.tex`):

- Section 2.2, Theorem 2.1 parts (i)–(ii): `significantHarvestSet`,
  `exists_critical_harvest_threshold`.
- Section 2.2, Theorem 2.1 part (iii) and eq. (2.9):
  `isWeakKPPHSubsolution_eigenScale`, `exists_weakStationaryKPPH_ge_eigenScale`,
  `exists_significant_of_le_thresholdDelta1`.
- Section 2.2, Theorem 2.1 part (iv): `isRemnantOn_of_gt_thresholdDelta2`,
  `isRemnantContinuousOn_of_gt_thresholdDelta2`.
- Section 2.4, eq. (2.25) and eq. (2.26):
  `reserveControlConstraint_iff`, `unsupervisedRelease_le_of_reserveControlConstraint`.
- Section 4.2, eq. (4.4): `reserveConst_eq_of_uniform_subdomains`,
  `reserveConst_eq_of_eight_subdomains`.

-/

@[expose] public section

namespace Papers.arxiv_2007_11785

open MeasureTheory Set Filter TopologicalSpace TauCeti TauCeti.PDE
open scoped InnerProductSpace NNReal ENNReal Topology

/-! ### Private measure and integrability helpers -/

section Helpers

variable {d : ℕ}

private lemma nonempty_of_w1p_ne_zero {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : W1p volume Ω 2} (hu : u ≠ 0) :
    (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  apply hu
  apply W1p.ext_value
  apply Lp.ext
  have h0 : volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
    rw [h, Measure.restrict_empty]
  simp [h0, Filter.EventuallyEq]

private lemma ae_neBot_of_nonempty {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    (ae (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).NeBot := by
  rw [ae_neBot]
  intro h0
  have hpos := Ω.isOpen.measure_pos volume hΩ
  have hzero : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
    simpa [Measure.restrict_apply_univ] using congrArg (fun m ↦ m Set.univ) h0
  exact hpos.ne' hzero

private lemma nuMax_pos_of_w1p_ne_zero {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : W1p volume Ω 2} {ν : EuclideanSpace ℝ (Fin d) → ℝ} {nuMin nuMax : ℝ}
    (hu : u ≠ 0) (hnuMin : 0 < nuMin)
    (hνlo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), nuMin ≤ ν x)
    (hνhi : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ν x ≤ nuMax) :
    0 < nuMax := by
  have : (ae (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).NeBot :=
    ae_neBot_of_nonempty (nonempty_of_w1p_ne_zero hu)
  obtain ⟨x, hx1, hx2⟩ := (hνlo.and hνhi).exists
  exact lt_of_lt_of_le hnuMin (hx1.trans hx2)

private lemma integrable_mul_w1p_mul_w1p {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {μ : EuclideanSpace ℝ (Fin d) → ℝ} {Mμ : ℝ}
    (hμm : AEStronglyMeasurable μ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hμb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |μ x| ≤ Mμ)
    (u v : W1p volume Ω 2) :
    Integrable (fun x ↦ μ x * W1p.value u x * W1p.value v x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  refine (((Lp.memLp (W1p.value u)).norm.integrable_mul
    (Lp.memLp (W1p.value v)).norm).const_mul (max Mμ 0)).mono'
    ((hμm.mul (Lp.aestronglyMeasurable _)).mul (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [hμb] with x hμx
  simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hμx.trans (le_max_left _ _)) (abs_nonneg _)) (abs_nonneg _)

end Helpers

/-! ### Lower threshold `δ₁` and eigenfunction subsolution -/

section LowerThreshold

variable {d : ℕ}

/-- **Scaled principal eigenfunction subsolution.**
For `λ₁ < 0`, `0 < φ₁_min ≤ φ₁ ≤ 1` a.e., `0 ≤ δ ≤ δ₁`, and `0 < ν_max` bounding `ν` above, the
scaled eigenfunction `(-λ₁ / (ν_max (1 + φ₁_min))) • φ₁` is a weak KPPH subsolution. -/
theorem isWeakKPPHSubsolution_eigenScale {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {D : ℝ} {μ ν : EuclideanSpace ℝ (Fin d) → ℝ}
    {Mμ nuMax lam1 phi1Min δ ε : ℝ} {ρ : ℝ → ℝ} {φ₁ : W1p volume Ω 2}
    (hμm : AEStronglyMeasurable μ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hμb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |μ x| ≤ Mμ)
    (hνm : AEStronglyMeasurable ν (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hνb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |ν x| ≤ nuMax)
    (hnuMax : 0 < nuMax) (hρ : IsHarvestingFunc ε ρ)
    (hφ : IsWeakEigenpairKPPH Ω D μ lam1 φ₁)
    (hlam : lam1 < 0) (hphi1Min : 0 < phi1Min)
    (hφlo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      phi1Min ≤ W1p.value φ₁ x)
    (hφhi : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value φ₁ x ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ thresholdDelta1 lam1 phi1Min nuMax) :
    IsWeakKPPHSubsolution Ω D μ ν δ ρ ((-lam1 / (nuMax * (1 + phi1Min))) • φ₁) := by
  set c : ℝ := -lam1 / (nuMax * (1 + phi1Min))
  have hc : 0 < c := div_pos (neg_pos.mpr hlam) (by positivity)
  have h1p : (1 + phi1Min) ≠ 0 := by linarith
  have hcval : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value (c • φ₁) x = c * W1p.value φ₁ x := by
    filter_upwards [W1p.value_smul_ae c φ₁] with x hx; simpa [Pi.smul_apply] using hx
  have hcB : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |W1p.value (c • φ₁) x| ≤ c := by
    filter_upwards [hcval, hφlo, hφhi] with x hx hlo hhi
    rw [hx, abs_of_nonneg (mul_nonneg hc.le (hphi1Min.le.trans hlo))]
    nlinarith
  intro v hv
  have heig := hφ.2 v
  have hgrad : ⟪W1p.gradient (c • φ₁), W1p.gradient v⟫_ℝ =
      c * ⟪W1p.gradient φ₁, W1p.gradient v⟫_ℝ := by
    rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply, real_inner_smul_left]
  have hintμ := integrable_mul_w1p_mul_w1p hμm hμb φ₁ v
  have hintLam : Integrable (fun x ↦ lam1 * (W1p.value φ₁ x * W1p.value v x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((Lp.memLp (W1p.value φ₁)).integrable_mul (Lp.memLp (W1p.value v))).const_mul lam1
  have hLHS : D * ⟪W1p.gradient (c • φ₁), W1p.gradient v⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (μ x * (c * W1p.value φ₁ x) + lam1 * (c * W1p.value φ₁ x)) * W1p.value v x := by
    have h1 : D * ⟪W1p.gradient (c • φ₁), W1p.gradient v⟫_ℝ =
        c * ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            μ x * W1p.value φ₁ x * W1p.value v x) +
          lam1 * ⟪W1p.value φ₁, W1p.value v⟫_ℝ) := by rw [hgrad]; linear_combination c * heig
    rw [h1, W1p.inner_value_eq_setIntegral, ← integral_const_mul, ← integral_add hintμ hintLam,
      ← integral_const_mul]
    congr 1; ext x; ring
  rw [hLHS]
  refine integral_mono_ae ((hintμ.add hintLam).const_mul c |>.congr (Eventually.of_forall fun x ↦ by
      simp only [Pi.add_apply]; ring))
    (integrable_kpphRhs_mul hμm hμb hνm hνb hρ hcB v) ?_
  filter_upwards [hcval, hφlo, hφhi, hνb, hv] with x hcx hlo hhi hνx hvx
  rw [hcx]
  set s := W1p.value φ₁ x
  have hquad : nuMax * c ^ 2 * s ^ 2 + lam1 * c * s +
      thresholdDelta1 lam1 phi1Min nuMax =
      nuMax * c ^ 2 * (s - phi1Min) * (s - 1) := by
    rw [thresholdDelta1_def]
    simp only [c]
    field_simp [hnuMax.ne', h1p]
    ring
  have hprod : (s - phi1Min) * (s - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlo) (sub_nonpos.mpr hhi)
  have hq0 : nuMax * c ^ 2 * s ^ 2 + lam1 * c * s + δ ≤ 0 := by
    have h1 : nuMax * c ^ 2 * (s - phi1Min) * (s - 1) ≤ 0 := by
      rw [mul_assoc]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hprod
    linarith
  have hνle : ν x ≤ nuMax := (le_abs_self _).trans hνx
  have hρle : ρ (c * s) ≤ 1 := (hρ.mem_Icc_zero_one _).2
  have hmain : ν x * (c * s) ^ 2 + lam1 * (c * s) + δ * ρ (c * s) ≤ 0 := by
    nlinarith [sq_nonneg (c * s), mul_le_mul_of_nonneg_left hρle hδ0]
  nlinarith

/-- **Existence of a stationary solution bounded below by the scaled principal eigenfunction.**
For `λ₁ < 0` and `0 ≤ δ ≤ δ₁`, there exists a bounded nonnegative weak stationary KPPH solution
`p_δ ∈ W^{1,2}(Ω)` (maximal among all bounded nonnegative stationary solutions) satisfying
`p_δ ≥ (-λ₁ / (ν_max (1 + φ₁_min))) φ₁` almost everywhere on `Ω`. -/
theorem exists_weakStationaryKPPH_ge_eigenScale {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤) {D : ℝ} (hD : 0 < D)
    {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {Mμ nuMin nuMax lam1 phi1Min δ ε : ℝ} {ρ : ℝ → ℝ}
    {φ₁ : W1p volume Ω 2}
    (hμm : AEStronglyMeasurable μ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hμb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |μ x| ≤ Mμ)
    (hνm : AEStronglyMeasurable ν (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hνlo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), nuMin ≤ ν x)
    (hνhi : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ν x ≤ nuMax)
    (hnuMin : 0 < nuMin) (hρ : IsHarvestingFunc ε ρ)
    (hφ : IsWeakEigenpairKPPH Ω D μ lam1 φ₁)
    (hlam : lam1 < 0) (hphi1Min : 0 < phi1Min)
    (hφlo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      phi1Min ≤ W1p.value φ₁ x)
    (hφhi : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value φ₁ x ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ thresholdDelta1 lam1 phi1Min nuMax) :
    ∃ p : W1p volume Ω 2,
      IsWeakStationaryKPPH Ω D μ ν δ ρ p ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        0 ≤ W1p.value p x ∧ W1p.value p x ≤ max (Mμ / nuMin) 0) ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        -lam1 / (nuMax * (1 + phi1Min)) * W1p.value φ₁ x ≤ W1p.value p x := by
  have hnuMax : 0 < nuMax := nuMax_pos_of_w1p_ne_zero hφ.1 hnuMin hνlo hνhi
  have hνb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |ν x| ≤ nuMax := by
    filter_upwards [hνlo, hνhi] with x h1 h2
    rw [abs_of_nonneg (hnuMin.le.trans h1)]; exact h2
  set c : ℝ := -lam1 / (nuMax * (1 + phi1Min))
  have hc : 0 < c := div_pos (neg_pos.mpr hlam) (by positivity)
  have hsub := isWeakKPPHSubsolution_eigenScale hμm hμb hνm hνb hnuMax hρ hφ hlam hphi1Min
    hφlo hφhi hδ0 hδ1
  obtain ⟨p, ⟨hpSol, hpBnd, hpMax⟩, _⟩ := exists_unique_maximal_weakStationaryKPPH
    hΩfin hD hμm hμb hνm hνlo hνhi hnuMin hδ0 hρ
  have hcBnd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ W1p.value (c • φ₁) x ∧ W1p.value (c • φ₁) x ≤ c := by
    filter_upwards [W1p.value_smul_ae c φ₁, hφlo, hφhi] with x hx hlo hhi
    simp only [Pi.smul_apply, smul_eq_mul] at hx
    rw [hx]
    exact ⟨mul_nonneg hc.le (hphi1Min.le.trans hlo), by nlinarith⟩
  refine ⟨p, hpSol, hpBnd, ?_⟩
  filter_upwards [hpMax (c • φ₁) hsub ⟨c, hcBnd⟩, W1p.value_smul_ae c φ₁] with x hle hsm
  simp only [Pi.smul_apply, smul_eq_mul] at hsm
  rwa [hsm] at hle

/-- **Existence of a significant stationary solution for `0 ≤ δ ≤ δ₁`.**
Under the harvesting threshold smallness condition
`ε / φ₁_min ≤ -λ₁ φ₁_min / (ν_max (1 + φ₁_min))`, the stationary solution guaranteed by
`exists_weakStationaryKPPH_ge_eigenScale` is significant on `Ω`. -/
theorem exists_significant_of_le_thresholdDelta1 {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤) {D : ℝ} (hD : 0 < D)
    {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {Mμ nuMin nuMax lam1 phi1Min δ ε : ℝ} {ρ : ℝ → ℝ}
    {φ₁ : W1p volume Ω 2}
    (hμm : AEStronglyMeasurable μ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hμb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |μ x| ≤ Mμ)
    (hνm : AEStronglyMeasurable ν (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hνlo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), nuMin ≤ ν x)
    (hνhi : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ν x ≤ nuMax)
    (hnuMin : 0 < nuMin) (hρ : IsHarvestingFunc ε ρ)
    (hφ : IsWeakEigenpairKPPH Ω D μ lam1 φ₁)
    (hlam : lam1 < 0) (hphi1Min : 0 < phi1Min)
    (hφlo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      phi1Min ≤ W1p.value φ₁ x)
    (hφhi : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value φ₁ x ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ thresholdDelta1 lam1 phi1Min nuMax)
    (hεSmall : ε / phi1Min ≤ -lam1 * phi1Min / (nuMax * (1 + phi1Min))) :
    ∃ p : W1p volume Ω 2,
      IsWeakStationaryKPPH Ω D μ ν δ ρ p ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        0 ≤ W1p.value p x ∧ W1p.value p x ≤ max (Mμ / nuMin) 0) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        -lam1 / (nuMax * (1 + phi1Min)) * W1p.value φ₁ x ≤ W1p.value p x) ∧
      IsSignificantOn Ω ε phi1Min (W1p.value p) := by
  have hnuMax : 0 < nuMax := nuMax_pos_of_w1p_ne_zero hφ.1 hnuMin hνlo hνhi
  obtain ⟨p, hpSol, hpBnd, hpGe⟩ := exists_weakStationaryKPPH_ge_eigenScale hΩfin hD
    hμm hμb hνm hνlo hνhi hnuMin hρ hφ hlam hphi1Min hφlo hφhi hδ0 hδ1
  refine ⟨p, hpSol, hpBnd, hpGe, ?_⟩
  rw [isSignificantOn_def]
  filter_upwards [hpGe, hφlo] with x hge hlo
  have hc0 : 0 ≤ -lam1 / (nuMax * (1 + phi1Min)) := div_nonneg (by linarith) (by positivity)
  have hmul : -lam1 * phi1Min / (nuMax * (1 + phi1Min)) ≤
      -lam1 / (nuMax * (1 + phi1Min)) * W1p.value φ₁ x := by
    rw [show -lam1 * phi1Min / (nuMax * (1 + phi1Min)) =
        -lam1 / (nuMax * (1 + phi1Min)) * phi1Min by ring]
    exact mul_le_mul_of_nonneg_left hlo hc0
  exact hεSmall.trans (hmul.trans hge)

end LowerThreshold

/-! ### Upper threshold `δ₂` and weak Stampacchia remnant theorem -/

section UpperThreshold

variable {d : ℕ}

/-- Globally `C¹` function with bounded derivative agreeing with `s ↦ s²` on `[-R, R]`. -/
private noncomputable def truncSq (R s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, (2 : ℝ) * max (-R) (min t R)

private lemma continuous_truncSqDeriv (R : ℝ) :
    Continuous fun t : ℝ ↦ (2 : ℝ) * max (-R) (min t R) :=
  continuous_const.mul (continuous_const.max (continuous_id.min continuous_const))

private lemma hasDerivAt_truncSq (R s : ℝ) :
    HasDerivAt (truncSq R) ((2 : ℝ) * max (-R) (min s R)) s :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_truncSqDeriv R).intervalIntegrable _ _)
    ((continuous_truncSqDeriv R).stronglyMeasurableAtFilter _ _)
    (continuous_truncSqDeriv R).continuousAt

private lemma contDiff_truncSq (R : ℝ) : ContDiff ℝ 1 (truncSq R) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_truncSq R s).differentiableAt, ?_⟩
  rw [show deriv (truncSq R) = fun s ↦ (2 : ℝ) * max (-R) (min s R) from
    funext fun s ↦ (hasDerivAt_truncSq R s).deriv]
  exact continuous_truncSqDeriv R

private lemma truncSq_zero (R : ℝ) : truncSq R 0 = 0 := by
  simp [truncSq]

private lemma nnnorm_deriv_truncSq_le {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    ‖deriv (truncSq R) t‖₊ ≤ Real.toNNReal (2 * R) := by
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity),
    (hasDerivAt_truncSq R t).deriv, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h1 : -R ≤ max (-R) (min t R) := le_max_left _ _
  have h2 : max (-R) (min t R) ≤ R := max_le (by linarith) (min_le_right _ _)
  have h3 : |max (-R) (min t R)| ≤ R := abs_le.mpr ⟨h1, h2⟩
  linarith

private lemma truncSq_eq_sq {R s : ℝ} (hs : |s| ≤ R) : truncSq R s = s ^ 2 := by
  have hR : 0 ≤ R := (abs_nonneg s).trans hs
  have hcongr : truncSq R s = ∫ t in (0 : ℝ)..s, (2 : ℝ) * t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have hlo : -R ≤ t := by
      rcases le_or_gt 0 s with h | h
      · rw [Set.uIcc_of_le h] at ht; linarith [ht.1]
      · rw [Set.uIcc_of_ge h.le] at ht; linarith [ht.1, (abs_le.mp hs).1]
    have hhi : t ≤ R := by
      rcases le_or_gt 0 s with h | h
      · rw [Set.uIcc_of_le h] at ht; linarith [ht.2, (abs_le.mp hs).2]
      · rw [Set.uIcc_of_ge h.le] at ht; linarith [ht.2]
    rw [min_eq_left hhi, max_eq_right hlo]
  rw [hcongr]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ t ^ 2) (f' := fun t : ℝ ↦ (2 : ℝ) * t)
    (fun t _ ↦ by simpa using hasDerivAt_pow 2 t)
    ((continuous_const.mul continuous_id).intervalIntegrable 0 s)
  simpa using hftc

private lemma deriv_truncSq_eq {R s : ℝ} (hs : |s| ≤ R) : deriv (truncSq R) s = 2 * s := by
  rw [(hasDerivAt_truncSq R s).deriv, min_eq_left (abs_le.mp hs).2,
    max_eq_right (abs_le.mp hs).1]

/-- Polarization Leibniz product of two bounded functions in `W^{1,2}(Ω)` (valid in every
dimension `d ≥ 1`). -/
private lemma exists_mul_w1p {Ω : Opens (EuclideanSpace ℝ (Fin d))} {B : ℝ} (hB : 0 ≤ B)
    {u v : W1p volume Ω 2}
    (hu : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |W1p.value u x| ≤ B)
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |W1p.value v x| ≤ B) :
    ∃ w : W1p volume Ω 2,
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value w x = W1p.value u x * W1p.value v x) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.gradient w x =
          W1p.value u x • W1p.gradient v x + W1p.value v x • W1p.gradient u x) := by
  set R : ℝ := 2 * B
  have hR : 0 ≤ R := by positivity
  let p1 := W1p.contDiffComp ENNReal.ofNat_ne_top (contDiff_truncSq R)
    (nnnorm_deriv_truncSq_le hR) (truncSq_zero R) (u + v)
  let p2 := W1p.contDiffComp ENNReal.ofNat_ne_top (contDiff_truncSq R)
    (nnnorm_deriv_truncSq_le hR) (truncSq_zero R) (u - v)
  let w : W1p volume Ω 2 := (1 / 4 : ℝ) • (p1 - p2)
  refine ⟨w, ?_, ?_⟩
  · filter_upwards [W1p.value_smul_ae (1 / 4 : ℝ) (p1 - p2), W1p.value_sub_ae p1 p2,
      W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top (contDiff_truncSq R)
        (nnnorm_deriv_truncSq_le hR) (truncSq_zero R) (u + v),
      W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top (contDiff_truncSq R)
        (nnnorm_deriv_truncSq_le hR) (truncSq_zero R) (u - v),
      W1p.value_add_ae u v, W1p.value_sub_ae u v, hu, hv] with
      x hw hsub hp1 hp2 hadd hsubuv hux hvx
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply] at hw hsub hadd hsubuv
    have hb1 : |W1p.value (u + v) x| ≤ R := by
      rw [hadd]; exact (abs_add_le _ _).trans (by linarith)
    have hb2 : |W1p.value (u - v) x| ≤ R := by
      rw [hsubuv]; exact (abs_sub _ _).trans (by linarith)
    rw [hw, hsub, hp1, hp2, truncSq_eq_sq hb1, truncSq_eq_sq hb2, hadd, hsubuv]
    ring
  · have hgw : W1p.gradient w = (1 / 4 : ℝ) • (W1p.gradient p1 - W1p.gradient p2) := by
      rw [← W1p.gradientL_apply, map_smul, map_sub, W1p.gradientL_apply, W1p.gradientL_apply]
    filter_upwards [Lp.coeFn_smul (1 / 4 : ℝ) (W1p.gradient p1 - W1p.gradient p2),
      Lp.coeFn_sub (W1p.gradient p1) (W1p.gradient p2),
      W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top (contDiff_truncSq R)
        (nnnorm_deriv_truncSq_le hR) (truncSq_zero R) (u + v),
      W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top (contDiff_truncSq R)
        (nnnorm_deriv_truncSq_le hR) (truncSq_zero R) (u - v),
      Lp.coeFn_add (W1p.gradient u) (W1p.gradient v),
      Lp.coeFn_sub (W1p.gradient u) (W1p.gradient v),
      W1p.value_add_ae u v, W1p.value_sub_ae u v, hu, hv] with
      x hgsm hgsub hgp1 hgp2 hgadd hgsubuv hadd hsubuv hux hvx
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply] at hgsm hgsub hgadd hgsubuv hadd hsubuv
    have hb1 : |W1p.value (u + v) x| ≤ R := by
      rw [hadd]; exact (abs_add_le _ _).trans (by linarith)
    have hb2 : |W1p.value (u - v) x| ≤ R := by
      rw [hsubuv]; exact (abs_sub _ _).trans (by linarith)
    rw [hgw, hgsm, hgsub, hgp1, hgp2, deriv_truncSq_eq hb1, deriv_truncSq_eq hb2,
      hadd, hsubuv, W1p.gradient_add, W1p.gradient_sub, hgadd, hgsubuv]
    module

/-- Uniform positivity margin for `ν_min s² + λ₁ s + δ ρ(s)` near and above `ε` when `δ > δ₂`. -/
private lemma exists_harvest_quadratic_pos_margin {lam1 nuMin δ ε : ℝ} {ρ : ℝ → ℝ}
    (hnuMin : 0 < nuMin) (hρ : IsHarvestingFunc ε ρ)
    (hδ2 : thresholdDelta2 lam1 nuMin < δ) :
    ∃ η₁ > 0, η₁ < ε ∧ ∀ s : ℝ, ε - η₁ ≤ s →
      (δ - thresholdDelta2 lam1 nuMin) / 2 ≤ nuMin * s ^ 2 + lam1 * s + δ * ρ s := by
  set γ : ℝ := δ - thresholdDelta2 lam1 nuMin
  have hγ : 0 < γ := sub_pos.mpr hδ2
  have hδpos : 0 < δ := lt_of_le_of_lt (by rw [thresholdDelta2_def]; positivity) hδ2
  have hcont : ContinuousAt ρ ε := hρ.1.continuous.continuousAt
  obtain ⟨η₀, hη₀, hball⟩ := Metric.continuousAt_iff.mp hcont (γ / (2 * δ)) (by positivity)
  set η₁ : ℝ := min (η₀ / 2) (ε / 2)
  have hη₁ : 0 < η₁ := lt_min (by positivity) (by linarith [hρ.eps_pos])
  refine ⟨η₁, hη₁, lt_of_le_of_lt (min_le_right _ _) (by linarith [hρ.eps_pos]), fun s hs ↦ ?_⟩
  have hquad : γ ≤ nuMin * s ^ 2 + lam1 * s + δ := by
    have hcomp : nuMin * s ^ 2 + lam1 * s + thresholdDelta2 lam1 nuMin =
        nuMin * (s + lam1 / (2 * nuMin)) ^ 2 := by
      rw [thresholdDelta2_def]; field_simp [hnuMin.ne']; ring
    have : 0 ≤ nuMin * (s + lam1 / (2 * nuMin)) ^ 2 := by positivity
    linarith
  have hρclose : δ * (1 - ρ s) ≤ γ / 2 := by
    rcases le_or_gt ε s with hge | hlt
    · rw [hρ.2.2.2 s hge]; linarith
    · have hdist : dist s ε < η₀ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)]
        have : η₁ ≤ η₀ / 2 := min_le_left _ _
        linarith
      have hρd := hball hdist
      rw [Real.dist_eq, hρ.2.2.2 ε le_rfl] at hρd
      have h1 : 1 - ρ s < γ / (2 * δ) := by linarith [(neg_le_abs (ρ s - 1))]
      have h2 : δ * (1 - ρ s) ≤ δ * (γ / (2 * δ)) := mul_le_mul_of_nonneg_left h1.le hδpos.le
      have h3 : δ * (γ / (2 * δ)) = γ / 2 := by field_simp [hδpos.ne']
      linarith
  linarith

/-- **Remnant regime above the upper analytic harvesting threshold `δ₂`.**
For `λ₁ < 0`, `0 < φ₁_min ≤ φ₁ ≤ 1` a.e., `0 < ν_min ≤ ν ≤ ν_max` a.e., and `δ > δ₂`, every
nonnegative bounded weak stationary KPPH solution `p ∈ W^{1,2}(Ω)` is remnant on `Ω` (proved via
the dimension-independent weak Stampacchia test functions `φ₁ (p / φ₁ - c')⁺` and
`p (p / φ₁ - c')⁺`). -/
theorem isRemnantOn_of_gt_thresholdDelta2 {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {D : ℝ} (hD : 0 < D) {μ ν : EuclideanSpace ℝ (Fin d) → ℝ}
    {Mμ nuMin nuMax lam1 phi1Min δ ε M : ℝ} {ρ : ℝ → ℝ}
    {φ₁ p : W1p volume Ω 2}
    (hμm : AEStronglyMeasurable μ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hμb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |μ x| ≤ Mμ)
    (hνm : AEStronglyMeasurable ν (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hνlo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), nuMin ≤ ν x)
    (hνhi : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ν x ≤ nuMax)
    (hnuMin : 0 < nuMin) (hρ : IsHarvestingFunc ε ρ)
    (hφ : IsWeakEigenpairKPPH Ω D μ lam1 φ₁)
    (hphi1Min : 0 < phi1Min)
    (hφlo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      phi1Min ≤ W1p.value φ₁ x)
    (hφhi : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value φ₁ x ≤ 1)
    (hδ2 : thresholdDelta2 lam1 nuMin < δ)
    (hpBnd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ W1p.value p x ∧ W1p.value p x ≤ M)
    (hpSol : IsWeakStationaryKPPH Ω D μ ν δ ρ p) :
    IsRemnantOn Ω ε phi1Min (W1p.value p) := by
  have hνb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |ν x| ≤ nuMax := by
    filter_upwards [hνlo, hνhi] with x h1 h2
    rw [abs_of_nonneg (hnuMin.le.trans h1)]; exact h2
  obtain ⟨η₁, hη₁, hη₁ε, hmargin⟩ := exists_harvest_quadratic_pos_margin hnuMin hρ hδ2
  set γ : ℝ := δ - thresholdDelta2 lam1 nuMin
  have hγ : 0 < γ := sub_pos.mpr hδ2
  set c' : ℝ := (ε - η₁) / phi1Min
  have hc' : 0 ≤ c' := div_nonneg (by linarith) hphi1Min.le
  -- 1. Build `invφ = φ₁⁻¹ ∈ W^{1,2}(Ω)`
  obtain ⟨invφ, hinvV, hinvG⟩ := W1p.exists_value_gradient_ae_eq_rpow
    ENNReal.ofNat_ne_top hphi1Min (r := (-1 : ℝ)) (by norm_num) hφlo
  have hinvV' : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value invφ x = (W1p.value φ₁ x)⁻¹ := by
    filter_upwards [hinvV, hφlo] with x hx _
    rw [hx, Real.rpow_neg_one]
  have hinvG' : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.gradient invφ x = -((W1p.value φ₁ x) ^ 2)⁻¹ • W1p.gradient φ₁ x := by
    filter_upwards [hinvG, hφlo] with x hx hlo
    have hpos : 0 < W1p.value φ₁ x := lt_of_lt_of_le hphi1Min hlo
    rw [hx, show (-1 : ℝ) - 1 = -(2 : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_two]
    simp
  -- 2. Build bounded quotient `w = p * φ₁⁻¹ ∈ W^{1,2}(Ω)`
  set B₁ : ℝ := max (max M 0) phi1Min⁻¹
  have hB₁ : 0 ≤ B₁ := le_trans (inv_nonneg.mpr hphi1Min.le) (le_max_right _ _)
  have hpAbs : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |W1p.value p x| ≤ B₁ :=
    hpBnd.mono fun _ h ↦ by
      rw [abs_of_nonneg h.1]; exact (h.2.trans (le_max_left _ _)).trans (le_max_left _ _)
  have hinvAbs : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |W1p.value invφ x| ≤ B₁ := by
    filter_upwards [hinvV', hφlo] with x hx hlo
    have hpos : 0 < W1p.value φ₁ x := lt_of_lt_of_le hphi1Min hlo
    rw [hx, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
    exact (inv_anti₀ hphi1Min hlo).trans (le_max_right _ _)
  obtain ⟨w, hwV, hwG⟩ := exists_mul_w1p hB₁ hpAbs hinvAbs
  -- 3. Build truncation `ψ = (w - c')⁺ ∈ W^{1,2}(Ω)` and products `v₁ = φ₁ * ψ`, `v₂ = p * ψ`
  let ψ : W1p volume Ω 2 := W1p.posPartAbove ENNReal.ofNat_ne_top hc' w
  set B₂ : ℝ := max (max (max M 0) 1) (B₁ * B₁)
  have hB₂ : 0 ≤ B₂ := le_trans (by positivity) (le_max_right _ _)
  have hφAbs : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |W1p.value φ₁ x| ≤ B₂ := by
    filter_upwards [hφlo, hφhi] with x hlo hhi
    rw [abs_of_nonneg (hphi1Min.le.trans hlo)]
    exact (hhi.trans (le_max_right _ _)).trans (le_max_left _ _)
  have hpAbs₂ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |W1p.value p x| ≤ B₂ :=
    hpBnd.mono fun _ h ↦ by
      rw [abs_of_nonneg h.1]
      exact ((h.2.trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hψAbs : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |W1p.value ψ x| ≤ B₂ := by
    filter_upwards [W1p.value_posPartAbove_ae ENNReal.ofNat_ne_top hc' w, hwV, hpAbs, hinvAbs] with
      x hψx hwx hpx hix
    rw [hψx, abs_of_nonneg (le_max_right _ _)]
    have h1 : W1p.value w x ≤ B₁ * B₁ := by
      rw [hwx]
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hpx hix (abs_nonneg _) hB₁)
    exact max_le (le_trans (by linarith) (le_max_right _ _)) hB₂
  obtain ⟨v₁, hv₁V, hv₁G⟩ := exists_mul_w1p hB₂ hφAbs hψAbs
  obtain ⟨v₂, hv₂V, hv₂G⟩ := exists_mul_w1p hB₂ hpAbs₂ hψAbs
  -- 4. Gradient difference is nonnegative: `⟪∇p, ∇v₁⟫ - ⟪∇φ₁, ∇v₂⟫ = ∫ φ₁² ‖∇ψ‖² ≥ 0`
  have hgradDiff : 0 ≤ ⟪W1p.gradient p, W1p.gradient v₁⟫_ℝ -
      ⟪W1p.gradient φ₁, W1p.gradient v₂⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def,
      ← integral_sub (L2.integrable_inner (𝕜 := ℝ) _ _) (L2.integrable_inner (𝕜 := ℝ) _ _)]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hv₁G, hv₂G, hwG, hinvV', hinvG', hφlo,
      W1p.gradient_posPartAbove_ae ENNReal.ofNat_ne_top hc' w] with
      x hg1 hg2 hgw hiv hig hlo hgψ
    have hφpos : 0 < W1p.value φ₁ x := lt_of_lt_of_le hphi1Min hlo
    have hcancel : ⟪W1p.gradient p x, W1p.gradient v₁ x⟫_ℝ -
        ⟪W1p.gradient φ₁ x, W1p.gradient v₂ x⟫_ℝ =
        ⟪W1p.value φ₁ x • W1p.gradient p x - W1p.value p x • W1p.gradient φ₁ x,
          W1p.gradient ψ x⟫_ℝ := by
      rw [hg1, hg2, inner_add_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_comm (W1p.gradient φ₁ x) (W1p.gradient p x)]
      ring
    rw [hcancel, hgψ]
    by_cases hgt : c' < W1p.value w x
    · rw [Set.indicator_of_mem (show x ∈ {y | c' < W1p.value w y} from hgt)]
      have hscale : W1p.value φ₁ x • W1p.gradient p x - W1p.value p x • W1p.gradient φ₁ x =
          (W1p.value φ₁ x ^ 2) • W1p.gradient w x := by
        rw [hgw, hiv, hig, smul_add, smul_smul, smul_smul, smul_smul]
        have h1 : W1p.value φ₁ x ^ 2 * (W1p.value φ₁ x)⁻¹ = W1p.value φ₁ x := by
          field_simp [hφpos.ne']
        have h2 : W1p.value φ₁ x ^ 2 * W1p.value p x * -((W1p.value φ₁ x) ^ 2)⁻¹ =
            -W1p.value p x := by field_simp [hφpos.ne']
        rw [h1, h2, neg_smul, add_comm, sub_eq_add_neg]
      rw [hscale, real_inner_smul_left, real_inner_self_eq_norm_sq]
      positivity
    · simp [Set.indicator_of_notMem (show x ∉ {y | c' < W1p.value w y} from hgt)]
  -- 5. Subtract weak equations; the `μ` terms cancel identically
  have hkpph := hpSol v₁
  have heig := hφ.2 v₂
  have hintμ1 := integrable_mul_w1p_mul_w1p hμm hμb p v₁
  have hμEq : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        μ x * W1p.value p x * W1p.value v₁ x) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        μ x * W1p.value φ₁ x * W1p.value v₂ x := by
    refine integral_congr_ae ?_
    filter_upwards [hv₁V, hv₂V] with x h1 h2; rw [h1, h2]; ring
  have hintRhs := integrable_kpphRhs_mul (δ := δ) hμm hμb hνm hνb hρ hpAbs v₁
  have hintLam : Integrable (fun x ↦ lam1 * (W1p.value φ₁ x * W1p.value v₂ x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((Lp.memLp (W1p.value φ₁)).integrable_mul (Lp.memLp (W1p.value v₂))).const_mul lam1
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    (ν x * (W1p.value p x) ^ 2 + lam1 * W1p.value p x + δ * ρ (W1p.value p x)) *
      W1p.value φ₁ x * W1p.value ψ x
  have hhInt : Integrable h (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    refine ((hintμ1.sub hintRhs).add hintLam).congr ?_
    filter_upwards [hv₁V, hv₂V] with x h1 h2
    simp only [h, Pi.add_apply, Pi.sub_apply, h1, h2]; ring
  have hhEq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), h x =
      -(D * (⟪W1p.gradient p, W1p.gradient v₁⟫_ℝ - ⟪W1p.gradient φ₁, W1p.gradient v₂⟫_ℝ)) := by
    have hintDiff : Integrable (fun x ↦ μ x * W1p.value p x * W1p.value v₁ x -
        (μ x * W1p.value p x - ν x * (W1p.value p x) ^ 2 - δ * ρ (W1p.value p x)) *
          W1p.value v₁ x) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      hintμ1.sub hintRhs
    have hcongr : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), h x =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ((μ x * W1p.value p x * W1p.value v₁ x -
            (μ x * W1p.value p x - ν x * (W1p.value p x) ^ 2 - δ * ρ (W1p.value p x)) *
              W1p.value v₁ x) +
            lam1 * (W1p.value φ₁ x * W1p.value v₂ x)) := by
      refine integral_congr_ae ?_
      filter_upwards [hv₁V, hv₂V] with x h1 h2; simp only [h, h1, h2]; ring
    rw [hcongr, integral_add hintDiff hintLam, integral_sub hintμ1 hintRhs,
      hμEq, integral_const_mul, ← W1p.inner_value_eq_setIntegral]
    linarith
  -- 6. Pointwise strict positivity of `h` on `{c' < w}` forces `w ≤ c'` a.e.
  have hhPos : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ h x ∧ (c' < W1p.value w x → 0 < h x) := by
    filter_upwards [hνlo, hφlo, hwV, hinvV',
      W1p.value_posPartAbove_ae ENNReal.ofNat_ne_top hc' w] with x hνx hlo hwx hiv hψx
    have hφpos : 0 < W1p.value φ₁ x := lt_of_lt_of_le hphi1Min hlo
    by_cases hgt : c' < W1p.value w x
    · have hψpos : 0 < W1p.value ψ x := by rw [hψx, max_eq_left (sub_nonneg.mpr hgt.le)]; linarith
      have hpge : ε - η₁ ≤ W1p.value p x := by
        rw [hwx, hiv] at hgt
        have h1 : c' * W1p.value φ₁ x < W1p.value p x := by
          have := mul_lt_mul_of_pos_right hgt hφpos
          rwa [inv_mul_cancel_right₀ hφpos.ne'] at this
        have h2 : ε - η₁ = c' * phi1Min := by simp only [c']; field_simp [hphi1Min.ne']
        have h3 : c' * phi1Min ≤ c' * W1p.value φ₁ x := mul_le_mul_of_nonneg_left hlo hc'
        linarith
      have hm := hmargin (W1p.value p x) hpge
      have hquad : 0 < ν x * (W1p.value p x) ^ 2 + lam1 * W1p.value p x + δ * ρ (W1p.value p x) :=
        by nlinarith [sq_nonneg (W1p.value p x)]
      have hhx : 0 < h x := mul_pos (mul_pos hquad hφpos) hψpos
      exact ⟨hhx.le, fun _ ↦ hhx⟩
    · have hψ0 : W1p.value ψ x = 0 := by rw [hψx, max_eq_right (sub_nonpos.mpr (not_lt.mp hgt))]
      have hhx : h x = 0 := by simp [h, hψ0]
      exact ⟨hhx.ge, fun hlt ↦ absurd hlt hgt⟩
  have hint0 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), h x = 0 :=
    le_antisymm (by rw [hhEq]; nlinarith) (integral_nonneg_of_ae (hhPos.mono fun _ hx ↦ hx.1))
  have hhZero := (integral_eq_zero_iff_of_nonneg_ae (hhPos.mono fun _ hx ↦ hx.1) hhInt).mp hint0
  refine ⟨η₁ / phi1Min, div_pos hη₁ hphi1Min, ?_⟩
  filter_upwards [hhPos, hhZero, hwV, hinvV', hφlo, hφhi] with x hpx hz hwx hiv hlo hhi
  have hle : W1p.value w x ≤ c' := by
    by_contra hgt
    have h1 : 0 < h x := hpx.2 (not_le.mp hgt)
    rw [hz] at h1; exact lt_irrefl 0 h1
  have hφpos : 0 < W1p.value φ₁ x := lt_of_lt_of_le hphi1Min hlo
  rw [hwx, hiv] at hle
  have h1 : W1p.value p x ≤ c' * W1p.value φ₁ x := by
    have := mul_le_mul_of_nonneg_right hle hφpos.le
    rwa [inv_mul_cancel_right₀ hφpos.ne'] at this
  have h2 : c' * W1p.value φ₁ x ≤ c' := by nlinarith
  have h3 : c' = ε / phi1Min - η₁ / phi1Min := by simp only [c', sub_div]
  linarith

/-- Continuous-closure corollary of `isRemnantOn_of_gt_thresholdDelta2`: if a nonnegative bounded
weak stationary solution for `δ > δ₂` agrees a.e. on `Ω` with a function continuous on `closure Ω`,
then that representative is remnant at every point of `closure Ω`. -/
theorem isRemnantContinuousOn_of_gt_thresholdDelta2 {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {D : ℝ} (hD : 0 < D) {μ ν : EuclideanSpace ℝ (Fin d) → ℝ}
    {Mμ nuMin nuMax lam1 phi1Min δ ε M : ℝ} {ρ : ℝ → ℝ}
    {φ₁ p : W1p volume Ω 2} {pCont : EuclideanSpace ℝ (Fin d) → ℝ}
    (hμm : AEStronglyMeasurable μ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hμb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |μ x| ≤ Mμ)
    (hνm : AEStronglyMeasurable ν (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hνlo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), nuMin ≤ ν x)
    (hνhi : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ν x ≤ nuMax)
    (hnuMin : 0 < nuMin) (hρ : IsHarvestingFunc ε ρ)
    (hφ : IsWeakEigenpairKPPH Ω D μ lam1 φ₁)
    (hphi1Min : 0 < phi1Min)
    (hφlo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      phi1Min ≤ W1p.value φ₁ x)
    (hφhi : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value φ₁ x ≤ 1)
    (hδ2 : thresholdDelta2 lam1 nuMin < δ)
    (hpBnd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ W1p.value p x ∧ W1p.value p x ≤ M)
    (hpSol : IsWeakStationaryKPPH Ω D μ ν δ ρ p)
    (hcont : ContinuousOn pCont (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hae : (W1p.value p : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict
      (Ω : Set (EuclideanSpace ℝ (Fin d)))] pCont) :
    IsRemnantContinuousOn Ω ε phi1Min pCont := by
  obtain ⟨η, hη, hrem⟩ := isRemnantOn_of_gt_thresholdDelta2 hD hμm hμb hνm hνlo hνhi hnuMin hρ hφ
    hphi1Min hφlo hφhi hδ2 hpBnd hpSol
  refine IsRemnantOn.isRemnantContinuousOn hcont ⟨η, hη, ?_⟩
  filter_upwards [hae, hrem] with x hx hle; rwa [← hx]

end UpperThreshold

/-! ### Critical harvesting threshold `δ*` -/

section CriticalThreshold

variable {d : ℕ}

/-- The set of nonnegative harvesting intensities `δ` admitting at least one nonnegative bounded
weak stationary significant KPPH solution on `Ω`. -/
def significantHarvestSet (Ω : Opens (EuclideanSpace ℝ (Fin d))) (D : ℝ)
    (μ ν : EuclideanSpace ℝ (Fin d) → ℝ) (ε phi1Min : ℝ) (ρ : ℝ → ℝ) : Set ℝ :=
  {δ : ℝ | 0 ≤ δ ∧ ∃ p : W1p volume Ω 2,
    (∃ M, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ W1p.value p x ∧ W1p.value p x ≤ M) ∧
    IsWeakStationaryKPPH Ω D μ ν δ ρ p ∧
    IsSignificantOn Ω ε phi1Min (W1p.value p)}

theorem significantHarvestSet_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (D : ℝ)
    (μ ν : EuclideanSpace ℝ (Fin d) → ℝ) (ε phi1Min : ℝ) (ρ : ℝ → ℝ) :
    significantHarvestSet Ω D μ ν ε phi1Min ρ =
      {δ : ℝ | 0 ≤ δ ∧ ∃ p : W1p volume Ω 2,
        (∃ M, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          0 ≤ W1p.value p x ∧ W1p.value p x ≤ M) ∧
        IsWeakStationaryKPPH Ω D μ ν δ ρ p ∧
        IsSignificantOn Ω ε phi1Min (W1p.value p)} := rfl

/-- **Sharp critical harvesting threshold `δ* ∈ [δ₁, δ₂]`.**
When `λ₁ < 0` and `ε / φ₁_min ≤ -λ₁ φ₁_min / (ν_max (1 + φ₁_min))`, there exists
`δ* ∈ [δ₁, δ₂]` (in particular `δ* > 0`) such that:
- for every `0 ≤ δ ≤ δ*`, there exists a strictly positive bounded weak stationary significant
  solution of the KPPH equation on `Ω`;
- for every `δ > δ*`, no nonnegative bounded weak stationary significant solution exists. -/
theorem exists_critical_harvest_threshold {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤) {D : ℝ} (hD : 0 < D)
    {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {Mμ nuMin nuMax lam1 phi1Min ε : ℝ} {ρ : ℝ → ℝ}
    {φ₁ : W1p volume Ω 2}
    (hμm : AEStronglyMeasurable μ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hμb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |μ x| ≤ Mμ)
    (hνm : AEStronglyMeasurable ν (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hνlo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), nuMin ≤ ν x)
    (hνhi : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ν x ≤ nuMax)
    (hnuMin : 0 < nuMin) (hρ : IsHarvestingFunc ε ρ)
    (hφ : IsWeakEigenpairKPPH Ω D μ lam1 φ₁)
    (hlam : lam1 < 0) (hphi1Min : 0 < phi1Min)
    (hφlo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      phi1Min ≤ W1p.value φ₁ x)
    (hφhi : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value φ₁ x ≤ 1)
    (hεSmall : ε / phi1Min ≤ -lam1 * phi1Min / (nuMax * (1 + phi1Min))) :
    ∃ δStar : ℝ,
      0 < δStar ∧
      thresholdDelta1 lam1 phi1Min nuMax ≤ δStar ∧
      δStar ≤ thresholdDelta2 lam1 nuMin ∧
      (∀ δ, 0 ≤ δ → δ ≤ δStar →
        ∃ p : W1p volume Ω 2,
          (∃ M, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
            0 ≤ W1p.value p x ∧ W1p.value p x ≤ M) ∧
          IsWeakStationaryKPPH Ω D μ ν δ ρ p ∧
          IsSignificantOn Ω ε phi1Min (W1p.value p)) ∧
      (∀ δ, δStar < δ → ∀ p : W1p volume Ω 2,
        (∃ M, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          0 ≤ W1p.value p x ∧ W1p.value p x ≤ M) →
        IsWeakStationaryKPPH Ω D μ ν δ ρ p →
        ¬ IsSignificantOn Ω ε phi1Min (W1p.value p)) := by
  have hΩne := nonempty_of_w1p_ne_zero hφ.1
  have hnuMax : 0 < nuMax := nuMax_pos_of_w1p_ne_zero hφ.1 hnuMin hνlo hνhi
  have hνb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |ν x| ≤ nuMax := by
    filter_upwards [hνlo, hνhi] with x h1 h2
    rw [abs_of_nonneg (hnuMin.le.trans h1)]; exact h2
  let S := significantHarvestSet Ω D μ ν ε phi1Min ρ
  have hδ₁pos : 0 < thresholdDelta1 lam1 phi1Min nuMax :=
    thresholdDelta1_pos hlam.ne hphi1Min hnuMax
  have hδ₁mem : thresholdDelta1 lam1 phi1Min nuMax ∈ S := by
    obtain ⟨p, hpSol, hpBnd, _, hpSig⟩ := exists_significant_of_le_thresholdDelta1 hΩfin hD
      hμm hμb hνm hνlo hνhi hnuMin hρ hφ hlam hphi1Min hφlo hφhi hδ₁pos.le le_rfl hεSmall
    exact ⟨hδ₁pos.le, p, ⟨max (Mμ / nuMin) 0, hpBnd⟩, hpSol, hpSig⟩
  have hSbdd : ∀ δ ∈ S, δ ≤ thresholdDelta2 lam1 nuMin := by
    rintro δ ⟨_, p, ⟨M, hpBnd⟩, hpSol, hpSig⟩
    by_contra hgt
    have hrem := isRemnantOn_of_gt_thresholdDelta2 hD hμm hμb hνm hνlo hνhi hnuMin hρ hφ
      hphi1Min hφlo hφhi (not_le.mp hgt) hpBnd hpSol
    exact hpSig.not_isRemnantOn hΩne hrem
  set δStar : ℝ := sSup S
  have hδ₁le : thresholdDelta1 lam1 phi1Min nuMax ≤ δStar := le_csSup ⟨_, hSbdd⟩ hδ₁mem
  have hδ₂ge : δStar ≤ thresholdDelta2 lam1 nuMin := csSup_le ⟨_, hδ₁mem⟩ hSbdd
  have hδStarPos : 0 < δStar := lt_of_lt_of_le hδ₁pos hδ₁le
  -- Choose the maximal stationary solution for every `δ ≥ 0`
  have hmaxEx : ∀ δ : ℝ, 0 ≤ δ → ∃ p : W1p volume Ω 2,
      IsWeakStationaryKPPH Ω D μ ν δ ρ p ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        0 ≤ W1p.value p x ∧ W1p.value p x ≤ max (Mμ / nuMin) 0) ∧
      (∀ q : W1p volume Ω 2, IsWeakKPPHSubsolution Ω D μ ν δ ρ q →
        (∃ M, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          0 ≤ W1p.value q x ∧ W1p.value q x ≤ M) →
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          W1p.value q x ≤ W1p.value p x) := fun δ hδ ↦ by
    obtain ⟨p, hp, _⟩ := exists_unique_maximal_weakStationaryKPPH hΩfin hD hμm hμb hνm
      hνlo hνhi hnuMin hδ hρ
    exact ⟨p, hp⟩
  -- For every `0 ≤ δ < δStar`, the maximal solution at `δ` is significant
  have hlt : ∀ δ, 0 ≤ δ → δ < δStar → ∀ p : W1p volume Ω 2,
      (∀ q : W1p volume Ω 2, IsWeakKPPHSubsolution Ω D μ ν δ ρ q →
        (∃ M, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          0 ≤ W1p.value q x ∧ W1p.value q x ≤ M) →
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          W1p.value q x ≤ W1p.value p x) →
      IsSignificantOn Ω ε phi1Min (W1p.value p) := by
    intro δ hδ hδlt p hpMax
    obtain ⟨δ', hδ'S, hδlt'⟩ := exists_lt_of_lt_csSup ⟨_, hδ₁mem⟩ hδlt
    obtain ⟨_, q, ⟨Mq, hqBnd⟩, hqSol, hqSig⟩ := hδ'S
    have hqle := maximalStationaryKPPH_antitone hμm hμb hνm hνb hρ hδlt'.le hpMax hqBnd hqSol
    rw [isSignificantOn_def] at hqSig ⊢
    filter_upwards [hqSig, hqle] with x h1 h2; exact h1.trans h2
  -- Closure at `δ = δStar` via monotone sequence `δ_n ↑ δStar`
  have hAtStar : ∃ p : W1p volume Ω 2,
      (∃ M, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        0 ≤ W1p.value p x ∧ W1p.value p x ≤ M) ∧
      IsWeakStationaryKPPH Ω D μ ν δStar ρ p ∧
      IsSignificantOn Ω ε phi1Min (W1p.value p) := by
    set M₀ : ℝ := max (Mμ / nuMin) 0
    have hM₀0 : 0 ≤ M₀ := le_max_right _ _
    let δSeq : ℕ → ℝ := fun n ↦ δStar * (1 - ((n : ℝ) + 2)⁻¹)
    have hδSeq0 : ∀ n, 0 ≤ δSeq n := fun n ↦ by
      have h2 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hinv : ((n : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2
      exact mul_nonneg hδStarPos.le (sub_nonneg.mpr hinv)
    have hδSeqLt : ∀ n, δSeq n < δStar := fun n ↦ by
      have hpos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
      nlinarith
    have hδSeqMono : ∀ n, δSeq n ≤ δSeq (n + 1) := fun n ↦ by
      have h1 : ((n : ℝ) + 1 + 2)⁻¹ ≤ ((n : ℝ) + 2)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith)
      have h2 : 1 - ((n : ℝ) + 2)⁻¹ ≤ 1 - ((n : ℝ) + 1 + 2)⁻¹ := by linarith
      simpa [δSeq, Nat.cast_add, Nat.cast_one] using mul_le_mul_of_nonneg_left h2 hδStarPos.le
    have hδSeqLim : Tendsto δSeq atTop (𝓝 δStar) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [δSeq] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).const_mul δStar
    choose pSeq hpSol hpBnd hpMax using fun n ↦ hmaxEx (δSeq n) (hδSeq0 n)
    have hpSig : ∀ n, IsSignificantOn Ω ε phi1Min (W1p.value (pSeq n)) := fun n ↦
      hlt (δSeq n) (hδSeq0 n) (hδSeqLt n) (pSeq n) (hpMax n)
    have hpAnti : ∀ n, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value (pSeq (n + 1)) x ≤ W1p.value (pSeq n) x := fun n ↦
      maximalStationaryKPPH_antitone hμm hμb hνm hνb hρ (hδSeqMono n) (hpMax n)
        (hpBnd (n + 1)) (hpSol (n + 1))
    obtain ⟨w, hwL2, hwPt⟩ := ae_antitone_tendsto_L2 hΩfin
      (fun n ↦ (hpBnd n).mono fun _ h ↦ h.1) (fun n ↦ (hpBnd n).mono fun _ h ↦ h.2) hpAnti
    -- Pass to the limit via a fixed shifted Neumann resolvent
    obtain ⟨Lρ, hLρ⟩ := hρ.exists_lipschitzWith hρ.eps_pos.le
    set α : ℝ := max Mμ 0 + 2 * max nuMax 0 * M₀ + δStar * (Lρ : ℝ) + 1
    have hα : 0 < α := by positivity
    have hlam : 0 < α / D := div_pos hα hD
    let Nof : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      fun d' u ↦ (memLp_clampedReact hΩfin (α := α) (δ := d') hM₀0 hμm hμb hνm hνb hρ u).toLp
        (fun x ↦ clampedReact α M₀ μ ν d' ρ x (u x))
    have hNofAe : ∀ d' u, Nof d' u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ clampedReact α M₀ μ ν d' ρ x (u x) := fun _ _ ↦ MemLp.coeFn_toLp _
    have hNinner : ∀ (d' : ℝ) (q v : W1p volume Ω 2),
        (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          0 ≤ W1p.value q x ∧ W1p.value q x ≤ M₀) →
        ⟪Nof d' (W1p.value q), W1p.value v⟫_ℝ = α * ⟪W1p.value q, W1p.value v⟫_ℝ +
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (μ x * W1p.value q x - ν x * (W1p.value q x) ^ 2 -
              d' * ρ (W1p.value q x)) * W1p.value v x := fun d' q v hqBnd ↦ by
      have hqAbs : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          |W1p.value q x| ≤ M₀ :=
        hqBnd.mono fun _ h ↦ by rw [abs_of_nonneg h.1]; exact h.2
      have hint1 : Integrable (fun x ↦ α * (W1p.value q x * W1p.value v x))
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
        ((Lp.memLp (W1p.value q)).integrable_mul (Lp.memLp (W1p.value v))).const_mul α
      have hint2 := integrable_kpphRhs_mul (δ := d') hμm hμb hνm hνb hρ hqAbs v
      rw [L2.inner_def, W1p.inner_value_eq_setIntegral, ← integral_const_mul,
        ← integral_add hint1 hint2]
      refine integral_congr_ae ?_
      filter_upwards [hNofAe d' (W1p.value q), hqBnd] with x hx hbx
      simp only [RCLike.inner_apply, conj_trivial, hx, clampedReact_def,
        clamp0M_eq_self hbx.1 hbx.2]
      ring
    have hpEqRes : ∀ n, pSeq n = neumannResolventW1p Ω hlam
        (D⁻¹ • Nof (δSeq n) (W1p.value (pSeq n))) := fun n ↦ by
      refine eq_neumannResolventW1p Ω hlam fun v ↦ ?_
      rw [neumannForm_apply, real_inner_smul_left, hNinner (δSeq n) (pSeq n) v (hpBnd n),
        ← hpSol n v]
      field_simp [hD.ne']
      ring
    -- Show `Nof (δSeq n) (W1p.value (pSeq n)) → Nof δStar w` in `L²`
    have hNlim : Tendsto (fun n ↦ Nof (δSeq n) (W1p.value (pSeq n))) atTop
        (𝓝 (Nof δStar w)) := by
      have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
        isFiniteMeasure_restrict.mpr hΩfin
      set L : ℝ := |α| + max Mμ 0 + 2 * max nuMax 0 * M₀ + δStar * (Lρ : ℝ)
      let oneLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
        Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) 1
      have hbound : ∀ n, ‖Nof (δSeq n) (W1p.value (pSeq n)) - Nof δStar w‖ ≤
          L * ‖W1p.value (pSeq n) - w‖ + |δSeq n - δStar| * ‖oneLp‖ := fun n ↦ by
        have htri : ‖Nof (δSeq n) (W1p.value (pSeq n)) - Nof δStar w‖ ≤
            ‖Nof (δSeq n) (W1p.value (pSeq n)) - Nof (δSeq n) w‖ +
              ‖Nof (δSeq n) w - Nof δStar w‖ := by
          simpa [sub_add_sub_cancel] using
            norm_add_le (Nof (δSeq n) (W1p.value (pSeq n)) - Nof (δSeq n) w)
              (Nof (δSeq n) w - Nof δStar w)
        have hpart1 : ‖Nof (δSeq n) (W1p.value (pSeq n)) - Nof (δSeq n) w‖ ≤
            L * ‖W1p.value (pSeq n) - w‖ := by
          have hlip := norm_clampedReactLp_sub_le hM₀0 hμb hνb hLρ
            (hNofAe (δSeq n) (W1p.value (pSeq n))) (hNofAe (δSeq n) w)
          have hLle : |α| + max Mμ 0 + 2 * max nuMax 0 * M₀ + |δSeq n| * (Lρ : ℝ) ≤ L := by
            rw [abs_of_nonneg (hδSeq0 n)]
            have := mul_le_mul_of_nonneg_right (hδSeqLt n).le Lρ.coe_nonneg
            linarith
          exact hlip.trans (mul_le_mul_of_nonneg_right hLle (norm_nonneg _))
        have hpart2 : ‖Nof (δSeq n) w - Nof δStar w‖ ≤ |δSeq n - δStar| * ‖oneLp‖ := by
          have hle : ‖Nof (δSeq n) w - Nof δStar w‖ ≤ ‖|δSeq n - δStar| • oneLp‖ := by
            refine Lp.norm_le_norm_of_ae_le ?_
            filter_upwards [Lp.coeFn_sub (Nof (δSeq n) w) (Nof δStar w),
              hNofAe (δSeq n) w, hNofAe δStar w, Lp.coeFn_smul |δSeq n - δStar| oneLp,
              Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
                (1 : ℝ)] with x hsub h1 h2 hsm h1c
            rw [hsub, Pi.sub_apply, h1, h2, hsm, Pi.smul_apply, smul_eq_mul, h1c,
              Function.const_apply, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (abs_nonneg _)]
            have hdif : clampedReact α M₀ μ ν (δSeq n) ρ x (w x) -
                clampedReact α M₀ μ ν δStar ρ x (w x) =
                -(δSeq n - δStar) * ρ (clamp0M M₀ (w x)) := by
              simp only [clampedReact_def]; ring
            rw [hdif, abs_mul, abs_neg]
            simpa using mul_le_mul_of_nonneg_left (hρ.abs_le_one _) (abs_nonneg (δSeq n - δStar))
          exact hle.trans_eq (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)])
        linarith
      rw [tendsto_iff_norm_sub_tendsto_zero] at hwL2 hδSeqLim ⊢
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
      have h1 : Tendsto (fun n ↦ L * ‖W1p.value (pSeq n) - w‖) atTop (𝓝 0) := by
        simpa using hwL2.const_mul L
      have h2 : Tendsto (fun n ↦ |δSeq n - δStar| * ‖oneLp‖) atTop (𝓝 0) := by
        simpa [Real.norm_eq_abs] using hδSeqLim.mul_const ‖oneLp‖
      simpa using h1.add h2
    let pStar : W1p volume Ω 2 := neumannResolventW1p Ω hlam (D⁻¹ • Nof δStar w)
    have hTlim : Tendsto (fun n ↦ W1p.value (pSeq n)) atTop (𝓝 (W1p.value pStar)) := by
      have hcont : Continuous (fun f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
          ↦ W1p.value (neumannResolventW1p Ω hlam (D⁻¹ • f))) := by
        simp only [← W1p.valueL_apply]
        exact W1p.valueL.continuous.comp ((neumannResolventW1p Ω hlam).continuous.comp
          ((continuous_const (y := D⁻¹)).smul continuous_id))
      exact ((hcont.tendsto (Nof δStar w)).comp hNlim).congr fun n ↦
        congrArg W1p.value (hpEqRes n).symm
    have hpVal : W1p.value pStar = w := tendsto_nhds_unique hTlim hwL2
    have hpStarBnd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        0 ≤ W1p.value pStar x ∧ W1p.value pStar x ≤ M₀ := by
      filter_upwards [hwPt, ae_all_iff.mpr hpBnd] with x hpt hbx
      rw [hpVal]
      exact ⟨ge_of_tendsto hpt (Eventually.of_forall fun n ↦ (hbx n).1),
        le_of_tendsto hpt (Eventually.of_forall fun n ↦ (hbx n).2)⟩
    have hpStarSig : IsSignificantOn Ω ε phi1Min (W1p.value pStar) := by
      rw [isSignificantOn_def]
      filter_upwards [hwPt, ae_all_iff.mpr hpSig] with x hpt hsig
      rw [hpVal]
      exact ge_of_tendsto hpt (Eventually.of_forall hsig)
    have hpStarSol : IsWeakStationaryKPPH Ω D μ ν δStar ρ pStar := by
      intro v
      have hnf : ⟪W1p.gradient pStar, W1p.gradient v⟫_ℝ +
          (α / D) * ⟪W1p.value pStar, W1p.value v⟫_ℝ = D⁻¹ * ⟪Nof δStar w, W1p.value v⟫_ℝ := by
        simpa only [neumannForm_apply, real_inner_smul_left] using
          neumannForm_neumannResolventW1p Ω hlam (D⁻¹ • Nof δStar w) v
      rw [← hpVal, hNinner δStar pStar v hpStarBnd] at hnf
      have hmul := congrArg (D * ·) hnf
      have hL : D * (⟪W1p.gradient pStar, W1p.gradient v⟫_ℝ +
          (α / D) * ⟪W1p.value pStar, W1p.value v⟫_ℝ) =
          D * ⟪W1p.gradient pStar, W1p.gradient v⟫_ℝ +
            α * ⟪W1p.value pStar, W1p.value v⟫_ℝ := by field_simp [hD.ne']
      have hR : D * (D⁻¹ * (α * ⟪W1p.value pStar, W1p.value v⟫_ℝ +
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (μ x * W1p.value pStar x - ν x * (W1p.value pStar x) ^ 2 -
              δStar * ρ (W1p.value pStar x)) * W1p.value v x)) =
          α * ⟪W1p.value pStar, W1p.value v⟫_ℝ +
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              (μ x * W1p.value pStar x - ν x * (W1p.value pStar x) ^ 2 -
                δStar * ρ (W1p.value pStar x)) * W1p.value v x := by
        rw [← mul_assoc, mul_inv_cancel₀ hD.ne', one_mul]
      linarith
    exact ⟨pStar, ⟨M₀, hpStarBnd⟩, hpStarSol, hpStarSig⟩
  refine ⟨δStar, hδStarPos, hδ₁le, hδ₂ge, ?_, ?_⟩
  · intro δ hδ0 hδle
    rcases eq_or_lt_of_le hδle with rfl | hδlt
    · exact hAtStar
    · obtain ⟨p, hpSol, hpBnd, hpMax⟩ := hmaxEx δ hδ0
      exact ⟨p, ⟨max (Mμ / nuMin) 0, hpBnd⟩, hpSol, hlt δ hδ0 hδlt p hpMax⟩
  · intro δ hδgt p hpBnd hpSol hpSig
    have hmem : δ ∈ S := ⟨(hδStarPos.trans hδgt).le, p, hpBnd, hpSol, hpSig⟩
    exact not_le.mpr hδgt (le_csSup ⟨_, hSbdd⟩ hmem)

end CriticalThreshold

/-! ### Reserve management control constraints and explicit release constant -/

section ReserveConstraints

variable {d K : ℕ}

/-- **Reserve management constraint equivalence.**
On pairwise disjoint positive-measure habitat subdomains `Λ j ⊆ ΩHat`, the pointwise harvesting
dominance condition `∑ j, C j * φ_j(x) ≤ δHat * ∑ j, φ_j(x)` on `ΩHat` is equivalent to the
coordinatewise constraint `∀ j, C j ≤ δHat`. -/
theorem reserveControlConstraint_iff {ΩHat : Set (EuclideanSpace ℝ (Fin d))}
    {Λ : Fin K → Set (EuclideanSpace ℝ (Fin d))}
    (hsub : ∀ j, Λ j ⊆ ΩHat) (hpos : ∀ j, 0 < volume.real (Λ j))
    (hdisj : Pairwise fun i j ↦ Disjoint (Λ i) (Λ j))
    (C : Fin K → ℝ) (δHat : ℝ) :
    (∀ x ∈ ΩHat,
      ∑ j : Fin K, C j * controlBasisFun (Λ j) x ≤
        δHat * ∑ j : Fin K, controlBasisFun (Λ j) x) ↔
    ∀ j : Fin K, C j ≤ δHat := by
  constructor
  · intro h j
    have hne : (Λ j).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have h0 := hpos j
      rw [hempty, measureReal_empty] at h0
      exact lt_irrefl 0 h0
    obtain ⟨x, hx⟩ := hne
    have hpt := h x (hsub j hx)
    have hzero : ∀ i : Fin K, i ≠ j → controlBasisFun (Λ i) x = 0 := fun i hij ↦ by
      have hnot : x ∉ Λ i := Set.disjoint_right.mp (hdisj hij) hx
      simp [controlBasisFun_apply, Set.indicator_of_notMem hnot]
    have hL : ∑ i : Fin K, C i * controlBasisFun (Λ i) x =
        C j * controlBasisFun (Λ j) x :=
      Finset.sum_eq_single j (fun i _ hij ↦ by rw [hzero i hij, mul_zero])
        (fun hmem ↦ absurd (Finset.mem_univ j) hmem)
    have hR : ∑ i : Fin K, controlBasisFun (Λ i) x = controlBasisFun (Λ j) x :=
      Finset.sum_eq_single j (fun i _ hij ↦ hzero i hij)
        (fun hmem ↦ absurd (Finset.mem_univ j) hmem)
    rw [hL, hR] at hpt
    have hφpos : 0 < controlBasisFun (Λ j) x := by
      rw [controlBasisFun_apply, Set.indicator_of_mem hx, mul_one]
      exact inv_pos.mpr (Real.sqrt_pos.mpr (hpos j))
    exact le_of_mul_le_mul_right hpt hφpos
  · intro h x _
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (h j) ?_
    rw [controlBasisFun_apply]
    refine mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) ?_
    by_cases hx : x ∈ Λ j <;> simp [hx]

/-- **Unsupervised release upper bound under the pointwise reserve constraint.**
Under the reserve harvesting dominance condition on pairwise disjoint positive-measure subdomains,
the unsupervised released population over `[τ, T]` satisfies
`M_T ≤ δHat * (∑ j, √|Λ_j|) * (T - τ)`. -/
theorem unsupervisedRelease_le_of_reserveControlConstraint
    {ΩHat : Set (EuclideanSpace ℝ (Fin d))}
    {Λ : Fin K → Set (EuclideanSpace ℝ (Fin d))}
    (hsub : ∀ j, Λ j ⊆ ΩHat) (hpos : ∀ j, 0 < volume.real (Λ j))
    (hdisj : Pairwise fun i j ↦ Disjoint (Λ i) (Λ j))
    {C : Fin K → ℝ} {τ T δHat : ℝ}
    (hconstr : ∀ x ∈ ΩHat,
      ∑ j : Fin K, C j * controlBasisFun (Λ j) x ≤
        δHat * ∑ j : Fin K, controlBasisFun (Λ j) x)
    (hτT : τ ≤ T) :
    unsupervisedRelease C Λ τ T ≤
      δHat * (∑ j : Fin K, Real.sqrt (volume.real (Λ j))) * (T - τ) :=
  unsupervisedRelease_le_of_le
    ((reserveControlConstraint_iff hsub hpos hdisj C δHat).mp hconstr) hτT

/-- Explicit uniform control bound `c` when all `K > 0` subdomains share equal positive volume `v`
and constant release rate `C j = c` matching `α M_tot` over `[τ, T]`. -/
theorem reserveConst_eq_of_uniform_subdomains
    {Λ : Fin K → Set (EuclideanSpace ℝ (Fin d))} {C : Fin K → ℝ}
    {v c τ T α Mtot : ℝ} (hK : 0 < K) (hv : 0 < v)
    (hvol : ∀ j, volume.real (Λ j) = v) (hC : ∀ j, C j = c) (hτT : τ < T)
    (hrel : unsupervisedRelease C Λ τ T = α * Mtot) :
    c = α * Mtot / ((K : ℝ) * Real.sqrt v * (T - τ)) := by
  rw [unsupervisedRelease_def] at hrel
  have hsum : (∑ j : Fin K, C j * Real.sqrt (volume.real (Λ j))) =
      (K : ℝ) * (c * Real.sqrt v) := by
    simp [hC, hvol]
  rw [hsum] at hrel
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hdenom : (K : ℝ) * Real.sqrt v * (T - τ) ≠ 0 := by
    have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
    have ht : 0 < T - τ := sub_pos.mpr hτT
    positivity
  rw [eq_div_iff hdenom]
  linarith

/-- Explicit uniform control constraint `c = α M_tot / (2 (T - τ))` for `K = 8` subdomains of
volume `1 / 16` each. -/
theorem reserveConst_eq_of_eight_subdomains
    {Λ : Fin 8 → Set (EuclideanSpace ℝ (Fin d))} {C : Fin 8 → ℝ}
    {c τ T α Mtot : ℝ}
    (hvol : ∀ j, volume.real (Λ j) = (1 / 16 : ℝ)) (hC : ∀ j, C j = c) (hτT : τ < T)
    (hrel : unsupervisedRelease C Λ τ T = α * Mtot) :
    c = α * Mtot / (2 * (T - τ)) := by
  have h := reserveConst_eq_of_uniform_subdomains (by norm_num : 0 < 8)
    (by norm_num : (0 : ℝ) < 1 / 16) hvol hC hτT hrel
  have hsqrt : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  rw [h, Nat.cast_ofNat, hsqrt]
  ring

end ReserveConstraints

end Papers.arxiv_2007_11785
