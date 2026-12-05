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

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Optimization.Control.Galerkin.Convergence
public import PaperLib.Optimization.Control.Galerkin.SpectralProjection
public import Papers.arxiv_2007_11785.ControlledKPPH

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pettis

/-!
# Controlled KPPH Weak-to-Mild Bridge, Galerkin Carathéodory ODEs, and Hypothesis (H4)

Completes the verification of Hypothesis (H4) for the controlled harvested KPPH equation on
`[0, T']` (shifted time `t' = t - τ ∈ [0, T - τ]`, Appendix B, Step 3 of `arXiv:2007.11785v1`):

1. **Weak-to-mild bridge & uniqueness**:
   proves `isAbstractMildSolution_of_controlled_weakKPPH` linking any bounded nonnegative
   controlled weak KPPH trajectory to `OptimalControl.IsAbstractMildSolution` for `(S_L, F_M, id)`,
   together with Grönwall uniqueness `eqOn_isAbstractMildSolution_of_lipschitz`.
2. **Galerkin Carathéodory ODE well-posedness, uniform-in-`(u, N)` bound, and mild bridge**:
   constructs the unique global Carathéodory Galerkin solution `kpphGalerkinSol`, verifies
   invariance of `galerkinSubspace e N`, bridges it to `OptimalControl.IsGalerkinMildSolution`,
   establishes the uniform-in-`(u, N)` `L²` energy bound `kpphGalerkinEnergyBound`, and combines
   both bounds in `existsUnique_kpph_mild_and_galerkin_uniform_bound`.

## Main declarations

- **Weak-to-mild bridge**: `isAbstractMildSolution_of_controlled_weakKPPH`,
  `eqOn_isAbstractMildSolution_of_lipschitz`.
- **Galerkin ODE & uniform bound**: `kpphGalerkinField`,
  `isCaratheodoryLipschitzOn_kpphGalerkinField`, `kpphGalerkinSol`,
  `kpphGalerkinSol_mem_galerkinSubspace`, `kpphGalerkinSol_coord_ae_hasDerivAt`,
  `isGalerkinMildSolution_of_galerkinODE`, `eqOn_isGalerkinMildSolution_of_lipschitz`,
  `kpphGalerkinEnergyBound`, `kpphStateEnergyBound_le_kpphGalerkinEnergyBound`,
  `norm_kpphGalerkinSol_le`, `existsUnique_kpph_mild_and_galerkin_uniform_bound`.

## Source correspondence

Appendix B, Step 3 of `arXiv:2007.11785v1`
(`KPP_optimal_control_arXiv.tex`, lines 1428–1469):

- eq. (A.3): `isAbstractMildSolution_of_controlled_weakKPPH`,
  `eqOn_isAbstractMildSolution_of_lipschitz`.
- eq. (B.18), eq. (A.9b): `kpphGalerkinField`,
  `kpphGalerkinSol`, `isGalerkinMildSolution_of_galerkinODE`, `kpphGalerkinEnergyBound`,
  `norm_kpphGalerkinSol_le`, `existsUnique_kpph_mild_and_galerkin_uniform_bound`.

## Formalization notes

Uses the `M`-truncated nonlinearity `kpphTruncNonlin` from `SpectralOperator.lean`, which
repairs Erratum 1 from Appendix B Step 1 and coincides a.e. with both the exact and modified KPPH
reactions on the invariant box `[0, M]`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2007_11785

open Filter MeasureTheory Metric Set TopologicalSpace
open TauCeti TauCeti.PDE TauCeti.Semigroups
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

private lemma isFiniteMeasure_restrict_Ioo_galerkin (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma isFiniteMeasure_restrict_Icc_galerkin (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Icc a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩

/-! ### Section 1: Weak-to-Mild Bridge (`IsAbstractMildSolution`) and Uniqueness -/

section WeakToMild

variable {d : ℕ}

/-- Bochner interval integrability of `s ↦ S.realOperator (t - s) (u s)` for `u ∈ L²(0, T'; H)`
and a `C₀`-semigroup `S` diagonalized by a countable orthonormal eigenbasis `(e, β)`. -/
private lemma intervalIntegrable_semigroup_comp_memLp {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : StronglyContinuousSemigroup H) (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ)
    (heig : ∀ k, ∃ hk : e k ∈ S.domain,
      S.generator ⟨e k, by rw [S.generator_domain]; exact hk⟩ = β k • e k)
    {T' : ℝ} {u : ℝ → H} (hu : MemLp u 2 (volume.restrict (Ioo 0 T')))
    {t : ℝ} (ht : t ∈ Icc 0 T') :
    IntervalIntegrable (fun s ↦ S.realOperator (t - s) (u s)) volume 0 t := by
  have := isFiniteMeasure_restrict_Ioo_galerkin 0 T'
  have : SeparableSpace H := separableSpace_of_hilbertBasis e
  obtain ⟨ω, M_S, hgb⟩ := S.existsGrowthBound
  have hM_nn : 0 ≤ M_S := zero_le_one.trans hgb.one_le
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1]
  have hu_t : IntegrableOn u (Ioo 0 t) volume :=
    (hu.integrable one_le_two).mono_measure
      (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)
  have hmeas : AEStronglyMeasurable (fun s ↦ S.realOperator (t - s) (u s))
      (volume.restrict (Ioo 0 t)) := by
    rw [TauCeti.aestronglyMeasurable_iff_forall_inner (𝕜 := ℝ)]
    intro v
    have hpartial : ∀ N : ℕ, AEStronglyMeasurable
        (fun s ↦ ∑ k ∈ Finset.range N,
          ⟪v, e k⟫_ℝ * (Real.exp (β k * (t - s)) * ⟪e k, u s⟫_ℝ))
        (volume.restrict (Ioo 0 t)) := fun N ↦
      Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦
        aestronglyMeasurable_const.mul <|
          ((Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id))).aestronglyMeasurable.mul
            (((innerSL ℝ (e k)).continuous.comp_aestronglyMeasurable hu_t.aestronglyMeasurable)))
    refine aestronglyMeasurable_of_tendsto_ae atTop hpartial ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsum := (e.hasSum_inner_mul_inner v (S.realOperator (t - s) (u s))).congr_fun fun k ↦ by
      rw [OptimalControl.inner_eigenvec_realOperator S e β heig (sub_nonneg.mpr hs.2.le) k (u s)]
    exact hsum.tendsto_sum_nat
  refine (hu_t.norm.const_mul (M_S * Real.exp (max ω 0 * T'))).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hop := hgb.norm_le_mul_exp_max_zero_mul_of_le (t := t - s) (t₀ := T')
    (sub_nonneg.mpr hs.2.le) (by linarith [hs.1, ht.2])
  exact ((S.realOperator (t - s)).le_opNorm (u s)).trans
    (mul_le_mul_of_nonneg_right hop (norm_nonneg (u s)))

/-- **Weak-to-mild bridge (`isAbstractMildSolution_of_controlled_weakKPPH`).**
For the `C₀`-semigroup `S_L` and spectral eigenbasis `(e, φ, β)` from
`exists_kpphSemigroup_and_eigenbasis`, the `L²(Ω)` trajectory `t ↦ W1p.value (y t)` of any
controlled weak KPPH solution staying in `[0, M]` a.e. satisfies
`OptimalControl.IsAbstractMildSolution S_L F_M id T' (W1p.value y₀) u (fun t ↦ W1p.value (y t))`.
-/
theorem isAbstractMildSolution_of_controlled_weakKPPH
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {T' D M Mμ νMax δ : ℝ} (hT' : 0 ≤ T') (hD : 0 < D) (hM : 0 ≤ M) (hνMax : 0 ≤ νMax)
    {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ → ℝ} {Kρ : ℝ≥0}
    (hμ_meas : AEStronglyMeasurable μ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hμ_bound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖μ x‖ ≤ Mμ)
    (hν_meas : AEStronglyMeasurable ν (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hν_bound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖ν x‖ ≤ νMax)
    (hρ_lip : LipschitzWith Kρ ρ) (hρ0 : ρ 0 = 0)
    (S_L : StronglyContinuousSemigroup
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (e : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (φ : ℕ → W1p volume Ω 2) (β : ℕ → ℝ)
    (hφ_val : ∀ k, W1p.value (φ k) = e k)
    (hφ_weak : ∀ k, IsWeakEigenpairKPPH Ω D μ (-β k) (φ k))
    (heig : ∀ k, ∃ hk : e k ∈ S_L.domain,
      S_L.generator ⟨e k, by rw [S_L.generator_domain]; exact hk⟩ = β k • e k)
    {y₀ : W1p volume Ω 2}
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hu_mem : MemLp u 2 (volume.restrict (Ioo 0 T')))
    {y : ℝ → W1p volume Ω 2}
    {y' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hsol : IsControlledWeakKPPH Ω T' D μ ν δ ρ y₀ u y y')
    (hy_box : ∀ t ∈ Icc 0 T', ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ (W1p.value (y t) : _ → ℝ) x ∧ (W1p.value (y t) : _ → ℝ) x ≤ M) :
    OptimalControl.IsAbstractMildSolution S_L
      (kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip hρ0 hM)
      (ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
      T' (W1p.value y₀) u (fun t ↦ W1p.value (y t)) := by
  have := isFiniteMeasure_restrict_Ioo_galerkin 0 T'
  let F_M := kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip hρ0 hM
  obtain ⟨h, hlin, hh_ae⟩ := isControlledWeakKPPH_iff.mp hsol
  rcases isLinearNeumannParabolicSolution_iff.mp hlin with
    ⟨hlin_cont, hlin_zero, hlin_mem, hlin_ftc, hlin_pde⟩
  have hval_cont : ContinuousOn (fun t ↦ W1p.value (y t)) (Icc 0 T') :=
    ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.comp_continuousOn
      hlin_cont).congr fun t _ ↦ (W1p.valueL_apply (y t)).symm
  have hFM_cont : Continuous F_M :=
    (lipschitzWith_kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip hρ0 hM).continuous
  refine ⟨hT', hval_cont, fun t ht ↦ ?_⟩
  have hF_int : IntervalIntegrable (fun s ↦ S_L.realOperator (t - s) (F_M (W1p.value (y s))))
      volume 0 t :=
    (S_L.continuousOn_realOperator_apply
      (continuousOn_const.sub continuousOn_id)
      (hFM_cont.comp_continuousOn
        (hval_cont.mono (Icc_subset_Icc_right ht.2)))).intervalIntegrable_of_Icc ht.1
  have hu_int : IntervalIntegrable (fun s ↦ S_L.realOperator (t - s) (u s)) volume 0 t :=
    intervalIntegrable_semigroup_comp_memLp S_L e β heig hu_mem ht
  refine ⟨hF_int, hu_int, ?_⟩
  change W1p.value (y t) = S_L.realOperator t (W1p.value y₀) +
      (∫ s in (0 : ℝ)..t, S_L.realOperator (t - s) (F_M (W1p.value (y s)))) +
      ∫ s in (0 : ℝ)..t, S_L.realOperator (t - s) (u s)
  apply e.repr.injective
  refine lp.ext (funext fun k ↦ ?_)
  have hcommF :
      ⟪e k, ∫ s in (0 : ℝ)..t, S_L.realOperator (t - s) (F_M (W1p.value (y s)))⟫_ℝ =
      ∫ s in (0 : ℝ)..t,
        (innerSL ℝ (e k)) (S_L.realOperator (t - s) (F_M (W1p.value (y s)))) :=
    ((innerSL ℝ (e k)).intervalIntegral_comp_comm hF_int).symm
  have hcommu :
      ⟪e k, ∫ s in (0 : ℝ)..t, S_L.realOperator (t - s) (u s)⟫_ℝ =
      ∫ s in (0 : ℝ)..t, (innerSL ℝ (e k)) (S_L.realOperator (t - s) (u s)) :=
    ((innerSL ℝ (e k)).intervalIntegral_comp_comm hu_int).symm
  rw [e.repr_apply_apply, e.repr_apply_apply, inner_add_right, inner_add_right,
    OptimalControl.inner_eigenvec_realOperator S_L e β heig ht.1 k (W1p.value y₀),
    hcommF, hcommu]
  have hF_rw : (∫ s in (0 : ℝ)..t,
      (innerSL ℝ (e k)) (S_L.realOperator (t - s) (F_M (W1p.value (y s))))) =
      ∫ s in (0 : ℝ)..t, Real.exp (β k * (t - s)) * ⟪e k, F_M (W1p.value (y s))⟫_ℝ :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      exact OptimalControl.inner_eigenvec_realOperator S_L e β heig (sub_nonneg.mpr hs.2) k _
  have hu_rw : (∫ s in (0 : ℝ)..t, (innerSL ℝ (e k)) (S_L.realOperator (t - s) (u s))) =
      ∫ s in (0 : ℝ)..t, Real.exp (β k * (t - s)) * ⟪e k, u s⟫_ℝ :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      exact OptimalControl.inner_eigenvec_realOperator S_L e β heig (sub_nonneg.mpr hs.2) k _
  rw [hF_rw, hu_rw]
  let c : ℝ → ℝ := fun s ↦ ⟪e k, W1p.value (y s)⟫_ℝ
  let c' : ℝ → ℝ := fun s ↦ ⟪e k, y' s⟫_ℝ
  have hc'_int : IntegrableOn c' (Icc 0 t) volume := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact (((innerSL ℝ (e k)).comp_memLp' hlin_mem).integrable one_le_two).mono_measure
      (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)
  have hc_ftc : ∀ r ∈ Icc 0 t, c r = c 0 + ∫ s in (0 : ℝ)..r, c' s := fun r hr ↦ by
    have hrT : r ∈ Icc 0 T' := ⟨hr.1, hr.2.trans ht.2⟩
    have hy'_r : IntervalIntegrable y' volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1).mpr
        ((hlin_mem.integrable one_le_two).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right hrT.2) le_rfl))
    dsimp only [c, c']
    have hcommy : ⟪e k, ∫ s in (0 : ℝ)..r, y' s⟫_ℝ = ∫ s in (0 : ℝ)..r, ⟪e k, y' s⟫_ℝ :=
      ((innerSL ℝ (e k)).intervalIntegral_comp_comm hy'_r).symm
    rw [hlin_zero, hlin_ftc r hrT, inner_add_right, hcommy]
  obtain ⟨hc_ac, hc_deriv⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      ht.1 hc'_int).mpr hc_ftc
  have hmode_ae : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      c' s = β k * c s + ⟪e k, F_M (W1p.value (y s))⟫_ℝ + ⟪e k, u s⟫_ℝ := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hlin_pde,
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hh_ae,
      ae_restrict_mem measurableSet_Ioo] with s hpde hhs hs_mem
    have htest := hpde (φ k)
    have heig_test := (hφ_weak k).2 (y s)
    have hmul_eq : h s = D⁻¹ • (mulBoundedLp Ω μ hμ_meas hμ_bound (W1p.value (y s)) +
        F_M (W1p.value (y s)) + u s) := by
      apply Lp.ext
      filter_upwards [hhs,
        Lp.coeFn_smul D⁻¹ (mulBoundedLp Ω μ hμ_meas hμ_bound (W1p.value (y s)) +
          F_M (W1p.value (y s)) + u s),
        Lp.coeFn_add (mulBoundedLp Ω μ hμ_meas hμ_bound (W1p.value (y s)) +
          F_M (W1p.value (y s))) (u s),
        Lp.coeFn_add (mulBoundedLp Ω μ hμ_meas hμ_bound (W1p.value (y s)))
          (F_M (W1p.value (y s))),
        mulBoundedLp_ae Ω μ hμ_meas hμ_bound (W1p.value (y s)),
        kpphTruncNonlin_ae_eq_sq Ω hνMax hν_meas hν_bound δ hρ_lip hρ0 hM
          (hy_box s ⟨hs_mem.1.le, hs_mem.2.le.trans ht.2⟩)] with x hhx hsm hadd1 hadd2 hmul htr
      rw [hhx, hsm, Pi.smul_apply, smul_eq_mul, hadd1, Pi.add_apply, hadd2, Pi.add_apply,
        hmul, htr]; ring
    rw [hmul_eq, hφ_val k, real_inner_smul_left, inner_add_left, inner_add_left] at htest
    have hmul_int : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        μ x * (W1p.value (φ k) : _ → ℝ) x * (W1p.value (y s) : _ → ℝ) x =
        ⟪mulBoundedLp Ω μ hμ_meas hμ_bound (W1p.value (y s)), e k⟫_ℝ := by
      rw [inner_mulBoundedLp_eq_setIntegral, ← hφ_val k]
      congr 1; ext x; ring
    rw [hmul_int, hφ_val k,
      real_inner_comm (W1p.gradient (y s)) (W1p.gradient (φ k))] at heig_test
    have hmulD := congrArg (D * ·) htest
    have hDne : D ≠ 0 := hD.ne'
    dsimp only [c, c']
    rw [real_inner_comm (e k) (y' s), real_inner_comm (e k) (F_M (W1p.value (y s))),
      real_inner_comm (e k) (u s)] at hmulD
    field_simp [hDne] at hmulD
    linarith
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (β k * (t - s)) * c s
  have hψ_ac : AbsolutelyContinuousOnInterval ψ 0 t := by
    have hexp_c1 : ContDiff ℝ 1 (fun s : ℝ ↦ Real.exp (β k * (t - s))) := by fun_prop
    exact hexp_c1.contDiffOn.absolutelyContinuousOnInterval.fun_mul hc_ac
  have hψ_deriv : ∀ᵐ s, s ∈ uIoc 0 t →
      deriv ψ s = Real.exp (β k * (t - s)) * ⟪e k, F_M (W1p.value (y s))⟫_ℝ +
        Real.exp (β k * (t - s)) * ⟪e k, u s⟫_ℝ := by
    have h1 := (ae_restrict_iff' measurableSet_Icc).mp hc_deriv
    have h2 := (ae_restrict_iff' measurableSet_Icc).mp hmode_ae
    filter_upwards [h1, h2] with s hds hms hs
    rw [uIoc_of_le ht.1] at hs
    have hs_Icc : s ∈ Icc 0 t := ⟨hs.1.le, hs.2⟩
    have hexp_d : HasDerivAt (fun r ↦ Real.exp (β k * (t - r)))
        (Real.exp (β k * (t - s)) * (-β k)) s := by
      have hlin' : HasDerivAt (fun r ↦ β k * (t - r)) (-β k) s := by
        simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (β k)
      exact hlin'.exp
    have hψd : HasDerivAt ψ
        (Real.exp (β k * (t - s)) * (-β k) * c s + Real.exp (β k * (t - s)) * c' s) s :=
      hexp_d.mul (hds hs_Icc)
    rw [hψd.deriv, hms hs_Icc]; ring
  have hftc := hψ_ac.integral_deriv_eq_sub
  rw [intervalIntegral.integral_congr_ae hψ_deriv] at hftc
  have hiF_k : IntervalIntegrable
      (fun s ↦ Real.exp (β k * (t - s)) * ⟪e k, F_M (W1p.value (y s))⟫_ℝ) volume 0 t :=
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul
      ((innerSL ℝ (e k)).continuous.comp_continuousOn
        (hFM_cont.comp_continuousOn
          (hval_cont.mono (Icc_subset_Icc_right ht.2))))).intervalIntegrable_of_Icc ht.1
  have hiu_k : IntervalIntegrable
      (fun s ↦ Real.exp (β k * (t - s)) * ⟪e k, u s⟫_ℝ) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1]
    have hcont_e : Continuous (fun s ↦ Real.exp (β k * (t - s))) := by fun_prop
    obtain ⟨B, hB⟩ := isCompact_Icc (a := (0 : ℝ)) (b := t) |>.exists_bound_of_continuousOn
      hcont_e.continuousOn
    have hu_k : IntegrableOn (fun s ↦ ⟪e k, u s⟫_ℝ) (Ioo 0 t) volume :=
      (((innerSL ℝ (e k)).comp_memLp' hu_mem).integrable one_le_two).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)
    refine (hu_k.norm.const_mul (max B 0)).mono'
      (hcont_e.aestronglyMeasurable.mul hu_k.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hB s (Ioo_subset_Icc_self hs)).trans (le_max_left _ _))
      (norm_nonneg _)
  rw [intervalIntegral.integral_add hiF_k hiu_k] at hftc
  have hψt : ψ t = ⟪e k, W1p.value (y t)⟫_ℝ := by simp [ψ, c]
  have hψ0 : ψ 0 = Real.exp (β k * t) * ⟪e k, W1p.value y₀⟫_ℝ := by
    simp [ψ, c, hlin_zero]
  rw [hψt, hψ0] at hftc
  linarith

/-- **Uniqueness of abstract mild solutions** for any globally Lipschitz nonlinearity `F`. -/
theorem eqOn_isAbstractMildSolution_of_lipschitz {H V : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {S : StronglyContinuousSemigroup H} {F : H → H} {L_F : ℝ≥0} (hLip : LipschitzWith L_F F)
    {C : V → H} {T' : ℝ} {y₀ : H} {u : ℝ → V} {y₁ y₂ : ℝ → H}
    (hy₁ : OptimalControl.IsAbstractMildSolution S F C T' y₀ u y₁)
    (hy₂ : OptimalControl.IsAbstractMildSolution S F C T' y₀ u y₂) :
    EqOn y₁ y₂ (Icc 0 T') := by
  have := isFiniteMeasure_restrict_Icc_galerkin 0 T'
  obtain ⟨ω, M_S, hgb⟩ := S.existsGrowthBound
  have hM_nn : 0 ≤ M_S := zero_le_one.trans hgb.one_le
  let K : ℝ := M_S * Real.exp (max ω 0 * T') * (L_F : ℝ)
  have hK_nn : 0 ≤ K := by positivity
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
    (u := fun s ↦ ‖y₁ s - y₂ s‖) (k := fun _ ↦ K) (C := 0)
    (hy₁.2.1.sub hy₂.2.1).norm (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (.of_forall fun _ ↦ hK_nn) ?_
  · intro t ht
    have hle := hgron t ht
    rw [zero_mul] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  · intro r hr
    rw [zero_add]
    obtain ⟨hF₁, _, heq₁⟩ := hy₁.2.2 r hr
    obtain ⟨hF₂, _, heq₂⟩ := hy₂.2.2 r hr
    have hdiff : y₁ r - y₂ r =
        ∫ s in (0 : ℝ)..r, S.realOperator (r - s) (F (y₁ s) - F (y₂ s)) := by
      rw [heq₁, heq₂]
      have hc : (S.realOperator r y₀ + (∫ s in (0 : ℝ)..r, S.realOperator (r - s) (F (y₁ s))) +
          ∫ s in (0 : ℝ)..r, S.realOperator (r - s) (C (u s))) -
          (S.realOperator r y₀ + (∫ s in (0 : ℝ)..r, S.realOperator (r - s) (F (y₂ s))) +
          ∫ s in (0 : ℝ)..r, S.realOperator (r - s) (C (u s))) =
          (∫ s in (0 : ℝ)..r, S.realOperator (r - s) (F (y₁ s))) -
          ∫ s in (0 : ℝ)..r, S.realOperator (r - s) (F (y₂ s)) := by abel
      rw [hc, ← intervalIntegral.integral_sub hF₁ hF₂]
      exact intervalIntegral.integral_congr fun _ _ ↦ (map_sub _ _ _).symm
    rw [hdiff]
    refine (intervalIntegral.norm_integral_le_integral_norm hr.1).trans ?_
    refine intervalIntegral.integral_mono_on hr.1
      ((hF₁.sub hF₂).congr fun _ _ ↦ (map_sub _ _ _).symm).norm
      (((hy₁.2.1.sub hy₂.2.1).norm.mono (Icc_subset_Icc_right hr.2)).const_mul K
        |>.intervalIntegrable_of_Icc hr.1) fun s hs ↦ ?_
    have hop := hgb.norm_le_mul_exp_max_zero_mul_of_le (t := r - s) (t₀ := T')
      (sub_nonneg.mpr hs.2) (by linarith [hs.1, hr.2])
    have hfl : ‖F (y₁ s) - F (y₂ s)‖ ≤ (L_F : ℝ) * ‖y₁ s - y₂ s‖ := by
      simpa only [dist_eq_norm] using hLip.dist_le_mul (y₁ s) (y₂ s)
    calc ‖S.realOperator (r - s) (F (y₁ s) - F (y₂ s))‖
        ≤ ‖S.realOperator (r - s)‖ * ‖F (y₁ s) - F (y₂ s)‖ :=
          (S.realOperator (r - s)).le_opNorm _
      _ ≤ (M_S * Real.exp (max ω 0 * T')) * ((L_F : ℝ) * ‖y₁ s - y₂ s‖) :=
          mul_le_mul hop hfl (norm_nonneg _) (by positivity)
      _ = K * ‖y₁ s - y₂ s‖ := by dsimp only [K]; ring

end WeakToMild

/-! ### Section 2: Galerkin Carathéodory ODE, Uniform-in-`(u, N)` Bound, and Mild Bridge -/

section GalerkinODE

variable {d : ℕ}

/-- `N`-mode Galerkin vector field on `H`:
`f_N(t, y) = L_N y + Π_N F(y) + Π_N u(t)`. -/
def kpphGalerkinField {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ) (N : ℕ) (F : H → H) (u : ℝ → H)
    (t : ℝ) (y : H) : H :=
  OptimalControl.galerkinGen e β N y + OptimalControl.galerkinProj e N (F y) +
    OptimalControl.galerkinProj e N (u t)

theorem kpphGalerkinField_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ) (N : ℕ) (F : H → H) (u : ℝ → H)
    (t : ℝ) (y : H) :
    kpphGalerkinField e β N F u t y =
      OptimalControl.galerkinGen e β N y + OptimalControl.galerkinProj e N (F y) +
        OptimalControl.galerkinProj e N (u t) := rfl

/-- The `N`-mode Galerkin vector field `kpphGalerkinField` satisfies
`ODE.IsCaratheodoryLipschitzOn` on `[0, T']` whenever `F` is globally `L_F`-Lipschitz and
`u ∈ L²(0, T'; H)`. -/
theorem isCaratheodoryLipschitzOn_kpphGalerkinField {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ) (N : ℕ) {F : H → H} {L_F : ℝ≥0}
    (hLip : LipschitzWith L_F F) {T' : ℝ} (hT' : 0 ≤ T') {u : ℝ → H}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T'))) :
    ODE.IsCaratheodoryLipschitzOn (kpphGalerkinField e β N F u) 0 T'
      (fun _ ↦ ‖OptimalControl.galerkinGen e β N‖ + (L_F : ℝ)) := by
  have := isFiniteMeasure_restrict_Ioo_galerkin 0 T'
  have := isFiniteMeasure_restrict_Icc_galerkin 0 T'
  have hu_int : IntegrableOn u (Icc 0 T') volume := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact hu.integrable one_le_two
  have hproj_u_int : IntegrableOn (fun t ↦ OptimalControl.galerkinProj e N (u t)) (Icc 0 T')
      volume := (OptimalControl.galerkinProj e N).integrable_comp hu_int
  refine ⟨hT', integrableOn_const (hs := measure_Icc_lt_top.ne),
    .of_forall fun _ ↦ add_nonneg (norm_nonneg _) L_F.coe_nonneg,
    fun x ↦ (aestronglyMeasurable_const.add aestronglyMeasurable_const).add
      hproj_u_int.aestronglyMeasurable,
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add hproj_u_int,
    .of_forall fun t x y ↦ ?_⟩
  have hsub : kpphGalerkinField e β N F u t x - kpphGalerkinField e β N F u t y =
      OptimalControl.galerkinGen e β N (x - y) + OptimalControl.galerkinProj e N (F x - F y) := by
    simp only [kpphGalerkinField, map_sub]; abel
  rw [hsub]
  have h1 : ‖OptimalControl.galerkinGen e β N (x - y)‖ ≤
      ‖OptimalControl.galerkinGen e β N‖ * ‖x - y‖ :=
    (OptimalControl.galerkinGen e β N).le_opNorm (x - y)
  have h2 : ‖OptimalControl.galerkinProj e N (F x - F y)‖ ≤ (L_F : ℝ) * ‖x - y‖ := by
    calc ‖OptimalControl.galerkinProj e N (F x - F y)‖
        ≤ ‖OptimalControl.galerkinProj e N‖ * ‖F x - F y‖ :=
          (OptimalControl.galerkinProj e N).le_opNorm _
      _ ≤ 1 * ((L_F : ℝ) * ‖x - y‖) :=
          mul_le_mul (OptimalControl.norm_galerkinProj_le_one e N)
            (by simpa only [dist_eq_norm] using hLip.dist_le_mul x y) (norm_nonneg _) zero_le_one
      _ = (L_F : ℝ) * ‖x - y‖ := one_mul _
  calc ‖OptimalControl.galerkinGen e β N (x - y) + OptimalControl.galerkinProj e N (F x - F y)‖
      ≤ ‖OptimalControl.galerkinGen e β N (x - y)‖ +
          ‖OptimalControl.galerkinProj e N (F x - F y)‖ := norm_add_le _ _
    _ ≤ (‖OptimalControl.galerkinGen e β N‖ + (L_F : ℝ)) * ‖x - y‖ := by linarith

/-- Unique global Carathéodory solution `y_N(·; Π_N y₀, u)` of the `N`-mode Galerkin ODE on
`[0, T']`. -/
def kpphGalerkinSol {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ) (N : ℕ) {F : H → H} {L_F : ℝ≥0}
    (hLip : LipschitzWith L_F F) {T' : ℝ} (hT' : 0 ≤ T') (y₀ : H) {u : ℝ → H}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T'))) : ℝ → H :=
  (isCaratheodoryLipschitzOn_kpphGalerkinField e β N hLip hT' hu).forwardSol
    (OptimalControl.galerkinProj e N y₀)

theorem kpphGalerkinSol_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ) (N : ℕ) {F : H → H} {L_F : ℝ≥0}
    (hLip : LipschitzWith L_F F) {T' : ℝ} (hT' : 0 ≤ T') (y₀ : H) {u : ℝ → H}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T'))) :
    kpphGalerkinSol e β N hLip hT' y₀ hu =
      (isCaratheodoryLipschitzOn_kpphGalerkinField e β N hLip hT' hu).forwardSol
        (OptimalControl.galerkinProj e N y₀) := rfl

/-- The Galerkin Carathéodory trajectory `kpphGalerkinSol` stays in `galerkinSubspace e N` for all
`t ∈ [0, T']`. -/
theorem kpphGalerkinSol_mem_galerkinSubspace {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ) (N : ℕ) {F : H → H} {L_F : ℝ≥0}
    (hLip : LipschitzWith L_F F) {T' : ℝ} (hT' : 0 ≤ T') (y₀ : H) {u : ℝ → H}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T'))) {t : ℝ} (ht : t ∈ Icc 0 T') :
    kpphGalerkinSol e β N hLip hT' y₀ hu t ∈ OptimalControl.galerkinSubspace e N := by
  let hf := isCaratheodoryLipschitzOn_kpphGalerkinField e β N hLip hT' hu
  let yN := kpphGalerkinSol e β N hLip hT' y₀ hu
  have hy_eq : yN t = OptimalControl.galerkinProj e N y₀ +
      ∫ s in (0 : ℝ)..t, kpphGalerkinField e β N F u s (yN s) :=
    hf.forwardSol_eq_add_intervalIntegral (OptimalControl.galerkinProj e N y₀) t ht
  have hf_int : IntervalIntegrable (fun s ↦ kpphGalerkinField e β N F u s (yN s)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((hf.integrableOn_comp (hf.continuousOn_forwardSol _)).mono_set (Icc_subset_Icc_right ht.2))
  have hperp_zero : OptimalControl.galerkinProjPerp e N (yN t) = 0 := by
    rw [hy_eq, map_add, ← (OptimalControl.galerkinProjPerp e N).intervalIntegral_comp_comm hf_int]
    have h0 : OptimalControl.galerkinProjPerp e N (OptimalControl.galerkinProj e N y₀) = 0 := by
      rw [OptimalControl.galerkinProjPerp_apply, OptimalControl.galerkinProj_idempotent, sub_self]
    have hfield_mem : ∀ s, kpphGalerkinField e β N F u s (yN s) ∈
        OptimalControl.galerkinSubspace e N := fun s ↦ by
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_
        (OptimalControl.galerkinProj_mem_galerkinSubspace e N _))
        (OptimalControl.galerkinProj_mem_galerkinSubspace e N _)
      rw [OptimalControl.galerkinGen_apply]
      exact Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _
        (OptimalControl.eigenvec_mem_galerkinSubspace e (Finset.mem_range.mp hk))
    have hperp_f : ∀ s, OptimalControl.galerkinProjPerp e N
        (kpphGalerkinField e β N F u s (yN s)) = 0 := fun s ↦ by
      rw [OptimalControl.galerkinProjPerp_apply,
        OptimalControl.galerkinProj_eq_self_of_mem e (hfield_mem s), sub_self]
    simp [h0, hperp_f]
  have hproj_eq : OptimalControl.galerkinProj e N (yN t) = yN t := by
    rw [OptimalControl.galerkinProjPerp_apply] at hperp_zero
    exact (sub_eq_zero.mp hperp_zero).symm
  change yN t ∈ OptimalControl.galerkinSubspace e N
  rw [← hproj_eq]
  exact OptimalControl.galerkinProj_mem_galerkinSubspace e N (yN t)

/-- Coordinate ODE satisfied almost everywhere on `[0, T']` by `kpphGalerkinSol` for each mode
`k < N` (eq. (3.3)). -/
theorem kpphGalerkinSol_coord_ae_hasDerivAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ) (N : ℕ) {F : H → H} {L_F : ℝ≥0}
    (hLip : LipschitzWith L_F F) {T' : ℝ} (hT' : 0 ≤ T') (y₀ : H) {u : ℝ → H}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T'))) {k : ℕ} (hk : k < N) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T'),
      HasDerivAt (fun s ↦ ⟪e k, kpphGalerkinSol e β N hLip hT' y₀ hu s⟫_ℝ)
        (β k * ⟪e k, kpphGalerkinSol e β N hLip hT' y₀ hu t⟫_ℝ +
          ⟪e k, F (kpphGalerkinSol e β N hLip hT' y₀ hu t)⟫_ℝ + ⟪e k, u t⟫_ℝ) t := by
  let hf := isCaratheodoryLipschitzOn_kpphGalerkinField e β N hLip hT' hu
  filter_upwards [hf.ae_hasDerivAt_forwardSol (OptimalControl.galerkinProj e N y₀)] with t ht
  have hd := (innerSL ℝ (e k)).hasFDerivAt.comp_hasDerivAt t ht
  refine hd.congr_deriv ?_
  change ⟪e k, kpphGalerkinField e β N F u t (kpphGalerkinSol e β N hLip hT' y₀ hu t)⟫_ℝ = _
  simp only [kpphGalerkinField, inner_add_right, OptimalControl.inner_eigenvec_galerkinGen,
    OptimalControl.inner_eigenvec_galerkinProj, hk, ↓reduceIte]

/-- **Galerkin ODE-to-mild bridge (`isGalerkinMildSolution_of_galerkinODE`).**
The Carathéodory solution `kpphGalerkinSol` satisfies
`OptimalControl.IsGalerkinMildSolution e β N F id T' y₀ u (kpphGalerkinSol ...)`. -/
theorem isGalerkinMildSolution_of_galerkinODE {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ℕ ℝ H) (β : ℕ → ℝ) (N : ℕ) {F : H → H} {L_F : ℝ≥0}
    (hLip : LipschitzWith L_F F) {T' : ℝ} (hT' : 0 ≤ T') (y₀ : H) {u : ℝ → H}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T'))) :
    OptimalControl.IsGalerkinMildSolution e β N F (ContinuousLinearMap.id ℝ H) T' y₀ u
      (kpphGalerkinSol e β N hLip hT' y₀ hu) := by
  have := isFiniteMeasure_restrict_Ioo_galerkin 0 T'
  let hf := isCaratheodoryLipschitzOn_kpphGalerkinField e β N hLip hT' hu
  let yN := kpphGalerkinSol e β N hLip hT' y₀ hu
  have hy_cont : ContinuousOn yN (Icc 0 T') := hf.continuousOn_forwardSol _
  have hy_ac : AbsolutelyContinuousOnInterval yN 0 T' :=
    hf.absolutelyContinuousOnInterval_forwardSol _
  refine ⟨hT', hy_cont, fun t ht ↦ ?_⟩
  have hF_int : IntervalIntegrable
      (fun s ↦ OptimalControl.galerkinFlow e β N (t - s) (F (yN s))) volume 0 t := by
    have hfun : (fun s ↦ OptimalControl.galerkinFlow e β N (t - s) (F (yN s))) =
        fun s ↦ ∑ k ∈ Finset.range N, (Real.exp (β k * (t - s)) * ⟪e k, F (yN s)⟫_ℝ) • e k := by
      funext s; exact OptimalControl.galerkinFlow_apply e β N (t - s) (F (yN s))
    rw [hfun]
    refine (continuousOn_finsetSum (Finset.range N) fun k _ ↦ ?_).intervalIntegrable_of_Icc ht.1
    exact (((Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul
      ((innerSL ℝ (e k)).continuous.comp_continuousOn
        (hLip.continuous.comp_continuousOn (hy_cont.mono (Icc_subset_Icc_right ht.2))))).smul
      continuousOn_const)
  have hu_int : IntervalIntegrable
      (fun s ↦ OptimalControl.galerkinFlow e β N (t - s) (u s)) volume 0 t := by
    have hfun : (fun s ↦ OptimalControl.galerkinFlow e β N (t - s) (u s)) =
        ∑ k ∈ Finset.range N, fun s ↦ (Real.exp (β k * (t - s)) * ⟪e k, u s⟫_ℝ) • e k := by
      funext s
      rw [Finset.sum_apply]
      exact OptimalControl.galerkinFlow_apply e β N (t - s) (u s)
    rw [hfun]
    refine IntervalIntegrable.sum (Finset.range N) fun k _ ↦ ?_
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1]
    refine Integrable.smul_const ?_ (e k)
    have hcont_e : Continuous (fun s ↦ Real.exp (β k * (t - s))) := by fun_prop
    obtain ⟨B, hB⟩ := isCompact_Icc (a := (0 : ℝ)) (b := t) |>.exists_bound_of_continuousOn
      hcont_e.continuousOn
    have huk : IntegrableOn (fun s ↦ ⟪e k, u s⟫_ℝ) (Ioo 0 t) volume :=
      (((innerSL ℝ (e k)).comp_memLp' hu).integrable one_le_two).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)
    refine (huk.norm.const_mul (max B 0)).mono'
      (hcont_e.aestronglyMeasurable.mul huk.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hB s (Ioo_subset_Icc_self hs)).trans (le_max_left _ _))
      (norm_nonneg _)
  refine ⟨hF_int, hu_int, ?_⟩
  change yN t = OptimalControl.galerkinFlow e β N t y₀ +
      (∫ s in (0 : ℝ)..t, OptimalControl.galerkinFlow e β N (t - s) (F (yN s))) +
      ∫ s in (0 : ℝ)..t, OptimalControl.galerkinFlow e β N (t - s) (u s)
  apply e.repr.injective
  refine lp.ext (funext fun k ↦ ?_)
  have hcommF :
      ⟪e k, ∫ s in (0 : ℝ)..t, OptimalControl.galerkinFlow e β N (t - s) (F (yN s))⟫_ℝ =
      ∫ s in (0 : ℝ)..t,
        (innerSL ℝ (e k)) (OptimalControl.galerkinFlow e β N (t - s) (F (yN s))) :=
    ((innerSL ℝ (e k)).intervalIntegral_comp_comm hF_int).symm
  have hcommu :
      ⟪e k, ∫ s in (0 : ℝ)..t, OptimalControl.galerkinFlow e β N (t - s) (u s)⟫_ℝ =
      ∫ s in (0 : ℝ)..t,
        (innerSL ℝ (e k)) (OptimalControl.galerkinFlow e β N (t - s) (u s)) :=
    ((innerSL ℝ (e k)).intervalIntegral_comp_comm hu_int).symm
  rw [e.repr_apply_apply, e.repr_apply_apply, inner_add_right, inner_add_right,
    OptimalControl.inner_eigenvec_galerkinFlow, hcommF, hcommu]
  by_cases hk : k < N
  · simp only [hk, ↓reduceIte]
    have hF_rw : (∫ s in (0 : ℝ)..t,
        (innerSL ℝ (e k)) (OptimalControl.galerkinFlow e β N (t - s) (F (yN s)))) =
        ∫ s in (0 : ℝ)..t, Real.exp (β k * (t - s)) * ⟪e k, F (yN s)⟫_ℝ :=
      intervalIntegral.integral_congr fun s _ ↦ by
        change ⟪e k, OptimalControl.galerkinFlow e β N (t - s) (F (yN s))⟫_ℝ = _
        simp [OptimalControl.inner_eigenvec_galerkinFlow, hk]
    have hu_rw : (∫ s in (0 : ℝ)..t,
        (innerSL ℝ (e k)) (OptimalControl.galerkinFlow e β N (t - s) (u s))) =
        ∫ s in (0 : ℝ)..t, Real.exp (β k * (t - s)) * ⟪e k, u s⟫_ℝ :=
      intervalIntegral.integral_congr fun s _ ↦ by
        change ⟪e k, OptimalControl.galerkinFlow e β N (t - s) (u s)⟫_ℝ = _
        simp [OptimalControl.inner_eigenvec_galerkinFlow, hk]
    rw [hF_rw, hu_rw]
    let c : ℝ → ℝ := fun s ↦ ⟪e k, yN s⟫_ℝ
    have hc_ac : AbsolutelyContinuousOnInterval c 0 t :=
      ((innerSL ℝ (e k)).lipschitzWith.lipschitzOnWith.comp_absolutelyContinuousOnInterval
        (fun _ _ ↦ Set.mem_univ _) hy_ac).mono
          (by rw [uIcc_of_le ht.1, uIcc_of_le hT']; exact Icc_subset_Icc_right ht.2)
    let ψ : ℝ → ℝ := fun s ↦ Real.exp (β k * (t - s)) * c s
    have hψ_ac : AbsolutelyContinuousOnInterval ψ 0 t := by
      have hexp_c1 : ContDiff ℝ 1 (fun s : ℝ ↦ Real.exp (β k * (t - s))) := by fun_prop
      exact hexp_c1.contDiffOn.absolutelyContinuousOnInterval.fun_mul hc_ac
    have hψ_deriv : ∀ᵐ s, s ∈ uIoc 0 t →
        deriv ψ s = Real.exp (β k * (t - s)) * ⟪e k, F (yN s)⟫_ℝ +
          Real.exp (β k * (t - s)) * ⟪e k, u s⟫_ℝ := by
      have hcd := (ae_restrict_iff' measurableSet_Icc).mp
        (kpphGalerkinSol_coord_ae_hasDerivAt e β N hLip hT' y₀ hu hk)
      filter_upwards [hcd] with s hds hs
      rw [uIoc_of_le ht.1] at hs
      have hsT : s ∈ Icc 0 T' := ⟨hs.1.le, hs.2.trans ht.2⟩
      have hexp_d : HasDerivAt (fun r ↦ Real.exp (β k * (t - r)))
          (Real.exp (β k * (t - s)) * (-β k)) s := by
        have hlin' : HasDerivAt (fun r ↦ β k * (t - r)) (-β k) s := by
          simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (β k)
        exact hlin'.exp
      have hψd : HasDerivAt ψ
          (Real.exp (β k * (t - s)) * (-β k) * c s +
            Real.exp (β k * (t - s)) *
              (β k * ⟪e k, yN s⟫_ℝ + ⟪e k, F (yN s)⟫_ℝ + ⟪e k, u s⟫_ℝ)) s :=
        hexp_d.mul (hds hsT)
      rw [hψd.deriv]; dsimp only [c]; ring
    have hftc := hψ_ac.integral_deriv_eq_sub
    rw [intervalIntegral.integral_congr_ae hψ_deriv] at hftc
    have hiF_k : IntervalIntegrable
        (fun s ↦ Real.exp (β k * (t - s)) * ⟪e k, F (yN s)⟫_ℝ) volume 0 t :=
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul
        ((innerSL ℝ (e k)).continuous.comp_continuousOn
          (hLip.continuous.comp_continuousOn
            (hy_cont.mono (Icc_subset_Icc_right ht.2))))).intervalIntegrable_of_Icc ht.1
    have hiu_k : IntervalIntegrable
        (fun s ↦ Real.exp (β k * (t - s)) * ⟪e k, u s⟫_ℝ) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1]
      have hcont_e : Continuous (fun s ↦ Real.exp (β k * (t - s))) := by fun_prop
      obtain ⟨B, hB⟩ := isCompact_Icc (a := (0 : ℝ)) (b := t) |>.exists_bound_of_continuousOn
        hcont_e.continuousOn
      have huk : IntegrableOn (fun s ↦ ⟪e k, u s⟫_ℝ) (Ioo 0 t) volume :=
        (((innerSL ℝ (e k)).comp_memLp' hu).integrable one_le_two).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)
      refine (huk.norm.const_mul (max B 0)).mono'
        (hcont_e.aestronglyMeasurable.mul huk.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hB s (Ioo_subset_Icc_self hs)).trans (le_max_left _ _))
        (norm_nonneg _)
    rw [intervalIntegral.integral_add hiF_k hiu_k] at hftc
    have hψt : ψ t = ⟪e k, yN t⟫_ℝ := by simp [ψ, c]
    have hψ0 : ψ 0 = Real.exp (β k * t) * ⟪e k, y₀⟫_ℝ := by
      dsimp only [ψ, c, yN, kpphGalerkinSol]
      rw [hf.forwardSol_initial, OptimalControl.inner_eigenvec_galerkinProj, sub_zero]
      simp only [hk, ↓reduceIte]
    rw [hψt, hψ0] at hftc
    linarith
  · simp only [hk, ↓reduceIte, zero_add]
    have hmem := kpphGalerkinSol_mem_galerkinSubspace e β N hLip hT' y₀ hu ht
    have hkl : ⟪e k, yN t⟫_ℝ = 0 := by
      dsimp only [yN]
      rw [← OptimalControl.galerkinProj_eq_self_of_mem e hmem,
        OptimalControl.inner_eigenvec_galerkinProj]
      simp only [hk, ↓reduceIte]
    have hF0 : (∫ s in (0 : ℝ)..t,
        (innerSL ℝ (e k)) (OptimalControl.galerkinFlow e β N (t - s) (F (yN s)))) = 0 := by
      trans (∫ _ in (0 : ℝ)..t, (0 : ℝ))
      · exact intervalIntegral.integral_congr fun s _ ↦ by
          change ⟪e k, OptimalControl.galerkinFlow e β N (t - s) (F (yN s))⟫_ℝ = 0
          simp [OptimalControl.inner_eigenvec_galerkinFlow, hk]
      · exact intervalIntegral.integral_zero
    have hu0 : (∫ s in (0 : ℝ)..t,
        (innerSL ℝ (e k)) (OptimalControl.galerkinFlow e β N (t - s) (u s))) = 0 := by
      trans (∫ _ in (0 : ℝ)..t, (0 : ℝ))
      · exact intervalIntegral.integral_congr fun s _ ↦ by
          change ⟪e k, OptimalControl.galerkinFlow e β N (t - s) (u s)⟫_ℝ = 0
          simp [OptimalControl.inner_eigenvec_galerkinFlow, hk]
      · exact intervalIntegral.integral_zero
    rw [hkl, hF0, hu0, add_zero]

/-- **Uniqueness of Galerkin mild solutions** for any globally Lipschitz nonlinearity `F` and
antitone eigenvalues `β`. -/
theorem eqOn_isGalerkinMildSolution_of_lipschitz {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : HilbertBasis ℕ ℝ H) {β : ℕ → ℝ} (hβ : Antitone β) (N : ℕ)
    {F : H → H} {L_F : ℝ≥0} (hLip : LipschitzWith L_F F)
    {C : V → H} {T' : ℝ} {y₀ : H} {u : ℝ → V} {y₁ y₂ : ℝ → H}
    (hy₁ : OptimalControl.IsGalerkinMildSolution e β N F C T' y₀ u y₁)
    (hy₂ : OptimalControl.IsGalerkinMildSolution e β N F C T' y₀ u y₂) :
    EqOn y₁ y₂ (Icc 0 T') := by
  have := isFiniteMeasure_restrict_Icc_galerkin 0 T'
  let M_T : ℝ := Real.exp (max (β 0) 0 * T')
  let K : ℝ := M_T * (L_F : ℝ)
  have hK_nn : 0 ≤ K := by positivity
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
    (u := fun s ↦ ‖y₁ s - y₂ s‖) (k := fun _ ↦ K) (C := 0)
    (hy₁.2.1.sub hy₂.2.1).norm (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (.of_forall fun _ ↦ hK_nn) ?_
  · intro t ht
    have hle := hgron t ht
    rw [zero_mul] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  · intro r hr
    rw [zero_add]
    obtain ⟨hF₁, _, heq₁⟩ := hy₁.2.2 r hr
    obtain ⟨hF₂, _, heq₂⟩ := hy₂.2.2 r hr
    have hdiff : y₁ r - y₂ r =
        ∫ s in (0 : ℝ)..r, OptimalControl.galerkinFlow e β N (r - s) (F (y₁ s) - F (y₂ s)) := by
      rw [heq₁, heq₂]
      have hc : (OptimalControl.galerkinFlow e β N r y₀ +
          (∫ s in (0 : ℝ)..r, OptimalControl.galerkinFlow e β N (r - s) (F (y₁ s))) +
          ∫ s in (0 : ℝ)..r, OptimalControl.galerkinFlow e β N (r - s) (C (u s))) -
          (OptimalControl.galerkinFlow e β N r y₀ +
          (∫ s in (0 : ℝ)..r, OptimalControl.galerkinFlow e β N (r - s) (F (y₂ s))) +
          ∫ s in (0 : ℝ)..r, OptimalControl.galerkinFlow e β N (r - s) (C (u s))) =
          (∫ s in (0 : ℝ)..r, OptimalControl.galerkinFlow e β N (r - s) (F (y₁ s))) -
          ∫ s in (0 : ℝ)..r, OptimalControl.galerkinFlow e β N (r - s) (F (y₂ s)) := by abel
      rw [hc, ← intervalIntegral.integral_sub hF₁ hF₂]
      exact intervalIntegral.integral_congr fun _ _ ↦ (map_sub _ _ _).symm
    rw [hdiff]
    refine (intervalIntegral.norm_integral_le_integral_norm hr.1).trans ?_
    refine intervalIntegral.integral_mono_on hr.1
      ((hF₁.sub hF₂).congr fun _ _ ↦ (map_sub _ _ _).symm).norm
      (((hy₁.2.1.sub hy₂.2.1).norm.mono (Icc_subset_Icc_right hr.2)).const_mul K
        |>.intervalIntegrable_of_Icc hr.1) fun s hs ↦ ?_
    have hflow : ‖OptimalControl.galerkinFlow e β N (r - s)‖ ≤ M_T := by
      refine (OptimalControl.norm_galerkinFlow_le e hβ N (sub_nonneg.mpr hs.2)).trans ?_
      apply Real.exp_le_exp.mpr
      calc β 0 * (r - s) ≤ max (β 0) 0 * (r - s) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hs.2)
        _ ≤ max (β 0) 0 * T' :=
            mul_le_mul_of_nonneg_left (by linarith [hs.1, hr.2]) (le_max_right _ _)
    have hfl : ‖F (y₁ s) - F (y₂ s)‖ ≤ (L_F : ℝ) * ‖y₁ s - y₂ s‖ := by
      simpa only [dist_eq_norm] using hLip.dist_le_mul (y₁ s) (y₂ s)
    calc ‖OptimalControl.galerkinFlow e β N (r - s) (F (y₁ s) - F (y₂ s))‖
        ≤ ‖OptimalControl.galerkinFlow e β N (r - s)‖ * ‖F (y₁ s) - F (y₂ s)‖ :=
          (OptimalControl.galerkinFlow e β N (r - s)).le_opNorm _
      _ ≤ M_T * ((L_F : ℝ) * ‖y₁ s - y₂ s‖) :=
          mul_le_mul hflow hfl (norm_nonneg _) (Real.exp_nonneg _)
      _ = K * ‖y₁ s - y₂ s‖ := by dsimp only [K]; ring

/-- Explicit uniform-in-`(u, N)` `L²(Ω)` energy bound `C_gal(T', y₀)` for the Galerkin
approximations of the controlled KPPH equation. -/
def kpphGalerkinEnergyBound (Ω : Opens (EuclideanSpace ℝ (Fin d))) (Mμ δ Cu T' : ℝ)
    (y₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : ℝ :=
  Real.sqrt ((‖y₀‖ ^ 2 + (δ + Cu) * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) * T') *
    Real.exp ((2 * Mμ + δ + Cu) * T'))

theorem kpphGalerkinEnergyBound_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (Mμ δ Cu T' : ℝ)
    (y₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    kpphGalerkinEnergyBound Ω Mμ δ Cu T' y₀ =
      Real.sqrt ((‖y₀‖ ^ 2 + (δ + Cu) * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) * T') *
        Real.exp ((2 * Mμ + δ + Cu) * T')) := rfl

theorem kpphGalerkinEnergyBound_nonneg (Ω : Opens (EuclideanSpace ℝ (Fin d))) (Mμ δ Cu T' : ℝ)
    (y₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    0 ≤ kpphGalerkinEnergyBound Ω Mμ δ Cu T' y₀ := Real.sqrt_nonneg _

/-- The PDE state energy bound is bounded above by the Galerkin energy bound whenever
`0 ≤ δ`, `0 ≤ Cu`, and `0 ≤ T'`, yielding a single common uniform bound `C(T', y₀)` for both `y`
and `y_N`. -/
theorem kpphStateEnergyBound_le_kpphGalerkinEnergyBound
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {Mμ δ Cu T' : ℝ}
    (hδ : 0 ≤ δ) (hCu : 0 ≤ Cu) (hT' : 0 ≤ T')
    (y₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    kpphStateEnergyBound Ω Mμ Cu T' y₀ ≤ kpphGalerkinEnergyBound Ω Mμ δ Cu T' y₀ := by
  let Ωs : Set (EuclideanSpace ℝ (Fin d)) := Ω
  have hvol : 0 ≤ volume.real Ωs := measureReal_nonneg
  rw [kpphStateEnergyBound_def, kpphGalerkinEnergyBound_def]
  refine Real.sqrt_le_sqrt (mul_le_mul ?_ (Real.exp_le_exp.mpr (by nlinarith))
    (Real.exp_nonneg _) ?_)
  · have hδv : 0 ≤ δ * volume.real Ωs * T' := by positivity
    nlinarith
  · positivity

/-- **Uniform-in-`(u, N)` Galerkin `L²(Ω)` energy bound (eq. (B.18),
eq. (A.9b)).** For every mode count `N`, the Galerkin trajectory
`y_N = kpphGalerkinSol ...` for the `M`-truncated KPPH nonlinearity `F_M` satisfies
`‖y_N(t)‖ ≤ kpphGalerkinEnergyBound Ω Mμ δ Cu T' y₀` for all `t ∈ [0, T']`, independently of
both `N` and `u`. -/
theorem norm_kpphGalerkinSol_le {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    {T' M Mμ νMax Cu δ : ℝ} (hT' : 0 ≤ T') (hM : 0 ≤ M) (hMμ : 0 ≤ Mμ) (hνMax : 0 ≤ νMax)
    (hCu : 0 ≤ Cu) (hδ : 0 ≤ δ)
    {ν : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ → ℝ} {Kρ : ℝ≥0}
    (hν_meas : AEStronglyMeasurable ν (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hν_bound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖ν x‖ ≤ νMax)
    (hν_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ν x)
    (hρ_lip : LipschitzWith Kρ ρ) (hρ0 : ρ 0 = 0) (hρ_abs : ∀ s, |ρ s| ≤ 1)
    (e : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (β : ℕ → ℝ) (hβ_le : ∀ k, β k ≤ Mμ) (N : ℕ)
    (y₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hu_mem : MemLp u 2 (volume.restrict (Ioo 0 T')))
    (hu_box : ∀ᵐ s ∂volume.restrict (Ioo 0 T'),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        0 ≤ (u s : _ → ℝ) x ∧ (u s : _ → ℝ) x ≤ Cu)
    {t : ℝ} (ht : t ∈ Icc 0 T') :
    ‖kpphGalerkinSol e β N
        (lipschitzWith_kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip hρ0 hM)
        hT' y₀ hu_mem t‖ ≤
      kpphGalerkinEnergyBound Ω Mμ δ Cu T' y₀ := by
  let Ωs : Set (EuclideanSpace ℝ (Fin d)) := Ω
  have := isFiniteMeasure_restrict_Ioo_galerkin 0 T'
  have := isFiniteMeasure_restrict_Icc_galerkin 0 T'
  let F_M := kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip hρ0 hM
  let hLip := lipschitzWith_kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip hρ0 hM
  let hf := isCaratheodoryLipschitzOn_kpphGalerkinField e β N hLip hT' hu_mem
  let yN := kpphGalerkinSol e β N hLip hT' y₀ hu_mem
  have hy_cont : ContinuousOn yN (Icc 0 T') := hf.continuousOn_forwardSol _
  let w' : ℝ → Lp ℝ 2 (volume.restrict Ωs) :=
    fun s ↦ kpphGalerkinField e β N F_M u s (yN s)
  have hw'_mem : MemLp w' 2 (volume.restrict (Ioo 0 T')) := by
    have h1 : MemLp (fun s ↦ OptimalControl.galerkinGen e β N (yN s) +
        OptimalControl.galerkinProj e N (F_M (yN s))) 2 (volume.restrict (Ioo 0 T')) :=
      (((OptimalControl.galerkinGen e β N).continuous.comp_continuousOn hy_cont).add
        ((OptimalControl.galerkinProj e N).continuous.comp_continuousOn
          (hLip.continuous.comp_continuousOn hy_cont))).memLp_restrict_of_subset_isCompact
        isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
    exact h1.add ((OptimalControl.galerkinProj e N).comp_memLp' hu_mem)
  have hgen_le : ∀ v ∈ OptimalControl.galerkinSubspace e N,
      ⟪OptimalControl.galerkinGen e β N v, v⟫_ℝ ≤ Mμ * ‖v‖ ^ 2 := fun v hv ↦ by
    have hinner_g : ⟪OptimalControl.galerkinGen e β N v, v⟫_ℝ =
        ∑ k ∈ Finset.range N, β k * ⟪e k, v⟫_ℝ ^ 2 := by
      rw [OptimalControl.galerkinGen_apply, sum_inner]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_smul_left, sq, mul_assoc]
    have hnorm_v : ‖v‖ ^ 2 = ∑ k ∈ Finset.range N, ⟪e k, v⟫_ℝ ^ 2 := by
      conv_lhs => rw [← OptimalControl.galerkinProj_eq_self_of_mem e hv]
      exact OptimalControl.norm_galerkinProj_sq e N v
    rw [hinner_g, hnorm_v, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hβ_le k) (sq_nonneg _)
  let z : ℝ → ℝ := fun s ↦ ‖yN s‖ ^ 2
  have hz_cont : ContinuousOn z (Icc 0 T') := (hy_cont.norm).pow 2
  let C₀ : ℝ := ‖y₀‖ ^ 2 + (δ + Cu) * volume.real Ωs * T'
  have hC₀_nn : 0 ≤ C₀ := by
    have hvol : 0 ≤ volume.real Ωs := measureReal_nonneg
    dsimp only [C₀]; positivity
  have hstep : ∀ r ∈ Icc 0 T', z r ≤ C₀ + ∫ s in (0 : ℝ)..r, (2 * Mμ + δ + Cu) * z s := by
    intro r hr
    have hnorm := half_norm_sq_bochner_primitive_eq hT' (OptimalControl.galerkinProj e N y₀)
      hw'_mem hr
    have hy_eq_all : ∀ s ∈ Icc 0 T',
        yN s = OptimalControl.galerkinProj e N y₀ + ∫ τ in (0 : ℝ)..s, w' τ :=
      hf.forwardSol_eq_add_intervalIntegral (OptimalControl.galerkinProj e N y₀)
    rw [← hy_eq_all r hr] at hnorm
    have hprim_eq : ∫ s in (0 : ℝ)..r,
        ⟪w' s, OptimalControl.galerkinProj e N y₀ + ∫ τ in (0 : ℝ)..s, w' τ⟫_ℝ =
        ∫ s in (0 : ℝ)..r, ⟪w' s, yN s⟫_ℝ :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hr.1] at hs; rw [hy_eq_all s ⟨hs.1, hs.2.trans hr.2⟩]
    rw [hprim_eq] at hnorm
    have hyN_mem : MemLp yN 2 (volume.restrict (Ioo 0 T')) :=
      hy_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self 2
    have hlhs_int : IntegrableOn (fun s ↦ ⟪w' s, yN s⟫_ℝ) (Ioo 0 r) volume :=
      (hw'_mem.integrable_inner hyN_mem).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right hr.2) le_rfl)
    have hrhs_cont : ContinuousOn
        (fun s ↦ (Mμ + (δ + Cu) / 2) * z s + ((δ + Cu) / 2) * volume.real Ωs) (Icc 0 T') :=
      (hz_cont.const_mul (Mμ + (δ + Cu) / 2)).add continuousOn_const
    have hrhs_int : IntegrableOn
        (fun s ↦ (Mμ + (δ + Cu) / 2) * z s + ((δ + Cu) / 2) * volume.real Ωs)
        (Ioo 0 r) volume :=
      hrhs_cont.integrableOn_Icc.mono_set
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hr.2))
    have hint_le : ∫ s in (0 : ℝ)..r, ⟪w' s, yN s⟫_ℝ ≤
        ∫ s in (0 : ℝ)..r,
          ((Mμ + (δ + Cu) / 2) * z s + ((δ + Cu) / 2) * volume.real Ωs) := by
      rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_mono_ae hlhs_int hrhs_int ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hr.2) hu_box,
        ae_restrict_mem measurableSet_Ioo] with s hus hs_mem
      have hmem_s := kpphGalerkinSol_mem_galerkinSubspace e β N hLip hT' y₀ hu_mem
        ⟨hs_mem.1.le, hs_mem.2.le.trans hr.2⟩
      have hws : ⟪w' s, yN s⟫_ℝ = ⟪OptimalControl.galerkinGen e β N (yN s), yN s⟫_ℝ +
          ⟪F_M (yN s), yN s⟫_ℝ + ⟪u s, yN s⟫_ℝ := by
        dsimp only [w', kpphGalerkinField]
        rw [inner_add_left, inner_add_left, OptimalControl.inner_galerkinProj_left,
          OptimalControl.inner_galerkinProj_left,
          OptimalControl.galerkinProj_eq_self_of_mem e hmem_s]
      have hF_u : ⟪F_M (yN s), yN s⟫_ℝ + ⟪u s, yN s⟫_ℝ ≤
          (δ + Cu) * ∫ x in Ωs, |(yN s : _ → ℝ) x| := by
        rw [← inner_add_left, L2.inner_def, ← integral_const_mul]
        refine integral_mono_ae
          ((Lp.memLp (F_M (yN s) + u s)).integrable_inner (Lp.memLp (yN s)))
          (((Lp.memLp (yN s)).integrable one_le_two).norm.const_mul (δ + Cu)) ?_
        filter_upwards [Lp.coeFn_add (F_M (yN s)) (u s),
          kpphTruncNonlin_ae Ω hνMax hν_meas hν_bound δ hρ_lip hρ0 hM (yN s),
          hν_nn, hus] with x hadd hF hνx hux
        rw [RCLike.inner_apply, conj_trivial, hadd, Pi.add_apply, hF, kpphTruncReaction_def]
        set r0 := (yN s : _ → ℝ) x
        have h1 : 0 ≤ ν x * (r0 * truncSq M r0) := mul_nonneg hνx (truncSq_mul_nonneg hM r0)
        have h2 : -(δ * ρ r0 * r0) ≤ δ * |r0| := by
          have hab : |ρ r0 * r0| ≤ |r0| := by
            rw [abs_mul]; simpa only [one_mul] using
              mul_le_mul_of_nonneg_right (hρ_abs r0) (abs_nonneg r0)
          have hneg : -(ρ r0 * r0) ≤ |r0| := (neg_le_abs _).trans hab
          nlinarith
        have h3 : (u s : _ → ℝ) x * r0 ≤ Cu * |r0| :=
          calc (u s : _ → ℝ) x * r0 ≤ (u s : _ → ℝ) x * |r0| :=
                mul_le_mul_of_nonneg_left (le_abs_self r0) hux.1
            _ ≤ Cu * |r0| := mul_le_mul_of_nonneg_right hux.2 (abs_nonneg r0)
        have hexp : r0 * (-ν x * truncSq M r0 - δ * ρ r0 + (u s : _ → ℝ) x) =
            -(ν x * (r0 * truncSq M r0)) + -(δ * ρ r0 * r0) + (u s : _ → ℝ) x * r0 := by ring
        rw [hexp]
        nlinarith
      have hgen_s := hgen_le (yN s) hmem_s
      have hholder := integral_abs_lp_le_half_vol_add_norm_sq (yN s)
      dsimp only [z]
      nlinarith
    have hsplit : ∫ s in (0 : ℝ)..r,
        ((Mμ + (δ + Cu) / 2) * z s + ((δ + Cu) / 2) * volume.real Ωs) =
        (∫ s in (0 : ℝ)..r, (Mμ + (δ + Cu) / 2) * z s) +
          r * (((δ + Cu) / 2) * volume.real Ωs) := by
      rw [intervalIntegral.integral_add
        ((hz_cont.mono (Icc_subset_Icc_right hr.2)).const_mul _ |>.intervalIntegrable_of_Icc hr.1)
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have h2int : ∫ s in (0 : ℝ)..r, (2 * Mμ + δ + Cu) * z s =
        2 * ∫ s in (0 : ℝ)..r, (Mμ + (δ + Cu) / 2) * z s := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    have hproj0 : ‖OptimalControl.galerkinProj e N y₀‖ ^ 2 ≤ ‖y₀‖ ^ 2 := by
      have h1 : ‖OptimalControl.galerkinProj e N y₀‖ ≤ ‖y₀‖ := by
        simpa only [one_mul] using ((OptimalControl.galerkinProj e N).le_opNorm y₀).trans
          (mul_le_mul_of_nonneg_right (OptimalControl.norm_galerkinProj_le_one e N) (norm_nonneg _))
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hr_le : r * ((δ + Cu) * volume.real Ωs) ≤
        T' * ((δ + Cu) * volume.real Ωs) :=
      mul_le_mul_of_nonneg_right hr.2 (mul_nonneg (add_nonneg hδ hCu) measureReal_nonneg)
    dsimp only [z, C₀] at hnorm hint_le hsplit h2int ⊢
    linarith
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hz_cont
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (.of_forall fun _ ↦ by positivity) hstep t ht
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hgron
  have hexp_le : Real.exp (t * (2 * Mμ + δ + Cu)) ≤ Real.exp ((2 * Mμ + δ + Cu) * T') :=
    Real.exp_le_exp.mpr (by nlinarith [ht.2])
  have hsq_le : ‖yN t‖ ^ 2 ≤ C₀ * Real.exp ((2 * Mμ + δ + Cu) * T') :=
    hgron.trans (mul_le_mul_of_nonneg_left hexp_le hC₀_nn)
  rw [kpphGalerkinEnergyBound_def]
  exact Real.le_sqrt_of_sq_le hsq_le

/-- **Complete Verification of Hypothesis (H4) for the Controlled KPPH Equation.**
Constructs the unique controlled KPPH mild trajectory `y_sol u` (coming from the unique nonnegative
weak solution with `0 ≤ y ≤ M` a.e.) and the unique `N`-mode Galerkin mild trajectory `yN_sol N u`
for every admissible shifted control `u`, satisfying the common uniform-in-`(u, N)` `L²(Ω)` bound
`R = kpphGalerkinEnergyBound Ω Mμ δ Cu T' (W1p.value y₀)`. -/
theorem existsUnique_kpph_mild_and_galerkin_uniform_bound (hd : 1 ≤ d)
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
    (hρ_lip : LipschitzWith Kρ ρ) (hρ_le0 : ∀ s ≤ 0, ρ s = 0)
    (hρ_mem : ∀ s, ρ s ∈ Icc (0 : ℝ) 1)
    (S_L : StronglyContinuousSemigroup
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (e : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (φ : ℕ → W1p volume Ω 2) (β : ℕ → ℝ)
    (hβ_anti : Antitone β) (hβ_le : ∀ k, β k ≤ Mμ)
    (hφ_val : ∀ k, W1p.value (φ k) = e k)
    (hφ_weak : ∀ k, IsWeakEigenpairKPPH Ω D μ (-β k) (φ k))
    (heig : ∀ k, ∃ hk : e k ∈ S_L.domain,
      S_L.generator ⟨e k, by rw [S_L.generator_domain]; exact hk⟩ = β k • e k)
    (y₀ : W1p volume Ω 2)
    (hy₀ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ (W1p.value y₀ : _ → ℝ) x ∧ (W1p.value y₀ : _ → ℝ) x ≤ M)
    (U_shift : Set (ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (hU_mem : ∀ u ∈ U_shift, MemLp u 2 (volume.restrict (Ioo 0 T')))
    (hU_box : ∀ u ∈ U_shift, ∀ᵐ s ∂volume.restrict (Ioo 0 T'),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        0 ≤ (u s : _ → ℝ) x ∧ (u s : _ → ℝ) x ≤ Cu) :
    have hM0 : 0 ≤ M := by linarith
    let F_M := kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip (hρ_le0 0 le_rfl) hM0
    let R := kpphGalerkinEnergyBound Ω Mμ δ Cu T' (W1p.value y₀)
    ∃ (y_sol : (ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) →
        ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
      (yN_sol : ℕ → (ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) →
        ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
      (∀ u ∈ U_shift,
        OptimalControl.IsAbstractMildSolution S_L F_M (ContinuousLinearMap.id ℝ _) T'
          (W1p.value y₀) u (y_sol u) ∧
        (∀ y₁, OptimalControl.IsAbstractMildSolution S_L F_M (ContinuousLinearMap.id ℝ _) T'
          (W1p.value y₀) u y₁ → EqOn y₁ (y_sol u) (Icc 0 T')) ∧
        (∀ t ∈ Icc 0 T', ‖y_sol u t‖ ≤ R)) ∧
      (∀ N, ∀ u ∈ U_shift,
        OptimalControl.IsGalerkinMildSolution e β N F_M (ContinuousLinearMap.id ℝ _) T'
          (W1p.value y₀) u (yN_sol N u) ∧
        (∀ t ∈ Icc 0 T', yN_sol N u t ∈ OptimalControl.galerkinSubspace e N) ∧
        (∀ y₁, OptimalControl.IsGalerkinMildSolution e β N F_M (ContinuousLinearMap.id ℝ _) T'
          (W1p.value y₀) u y₁ → EqOn y₁ (yN_sol N u) (Icc 0 T')) ∧
        (∀ t ∈ Icc 0 T', ‖yN_sol N u t‖ ≤ R)) := by
  classical
  intro hM0 F_M R
  have := isFiniteMeasure_restrict_of_isBounded hΩ.isBounded
  have hν_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ν x :=
    hν_lower.mono fun _ hx ↦ hνMin.le.trans hx
  have hρ_nn : ∀ s, 0 ≤ ρ s := fun s ↦ (hρ_mem s).1
  have hρ_abs : ∀ s, |ρ s| ≤ 1 := fun s ↦ by
    rw [abs_of_nonneg (hρ_mem s).1]; exact (hρ_mem s).2
  have hLip :=
    lipschitzWith_kpphTruncNonlin Ω hνMax hν_meas hν_bound δ hρ_lip (hρ_le0 0 le_rfl) hM0
  have hex_y : ∀ u : U_shift,
      ∃ y : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
        OptimalControl.IsAbstractMildSolution S_L F_M (ContinuousLinearMap.id ℝ _) T'
          (W1p.value y₀) u.1 y ∧
        ∀ t ∈ Icc 0 T', ‖y t‖ ≤ R := fun u ↦ by
    obtain ⟨y, y', hy_exact, _, _, _, hy_box, _, _⟩ :=
      existsUnique_controlled_weakKPPH hd hΩ hT' hD hM1 hMμ hνMin hνMax hCu hδ hMbar
        hμ_meas hμ_bound hν_meas hν_bound hν_lower hρ_lip hρ_le0 hρ_nn y₀ hy₀
        (hU_mem u.1 u.2) (hU_box u.1 u.2)
    refine ⟨fun t ↦ W1p.value (y t),
      isAbstractMildSolution_of_controlled_weakKPPH hT'.le hD hM0 hνMax hμ_meas hμ_bound
        hν_meas hν_bound hρ_lip (hρ_le0 0 le_rfl) S_L e φ β hφ_val hφ_weak heig
        (hU_mem u.1 u.2) hy_exact hy_box,
      fun t ht ↦ (norm_controlled_weakKPPH_le hT'.le hD hMμ hCu hδ hμ_bound hν_nn hρ_nn
        hy_exact (fun s hs ↦ (hy_box s hs).mono fun _ h ↦ h.1)
        ((hU_box u.1 u.2).mono fun _ hs ↦ hs.mono fun _ h ↦ h.2) ht).trans
        (kpphStateEnergyBound_le_kpphGalerkinEnergyBound Ω hδ hCu hT'.le (W1p.value y₀))⟩
  choose y_sub hy_mild hy_bd using hex_y
  let y_sol : (ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) →
      ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun u ↦ if hu : u ∈ U_shift then y_sub ⟨u, hu⟩ else fun _ ↦ 0
  let yN_sol : ℕ → (ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) →
      ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun N u ↦ if hu : u ∈ U_shift then
      kpphGalerkinSol e β N hLip hT'.le (W1p.value y₀) (hU_mem u hu) else fun _ ↦ 0
  refine ⟨y_sol, yN_sol, fun u hu ↦ ?_, fun N u hu ↦ ?_⟩
  · have hy_eq : y_sol u = y_sub ⟨u, hu⟩ := by simp only [y_sol, hu, ↓reduceDIte]
    rw [hy_eq]
    exact ⟨hy_mild ⟨u, hu⟩,
      fun y₁ hy₁ ↦ eqOn_isAbstractMildSolution_of_lipschitz hLip hy₁ (hy_mild ⟨u, hu⟩),
      hy_bd ⟨u, hu⟩⟩
  · have hyN_eq : yN_sol N u =
        kpphGalerkinSol e β N hLip hT'.le (W1p.value y₀) (hU_mem u hu) := by
      simp only [yN_sol, hu, ↓reduceDIte]
    rw [hyN_eq]
    have hm :=
      isGalerkinMildSolution_of_galerkinODE e β N hLip hT'.le (W1p.value y₀) (hU_mem u hu)
    exact ⟨hm,
      fun t ht ↦ kpphGalerkinSol_mem_galerkinSubspace e β N hLip hT'.le (W1p.value y₀)
        (hU_mem u hu) ht,
      fun y₁ hy₁ ↦ eqOn_isGalerkinMildSolution_of_lipschitz e hβ_anti N hLip hy₁ hm,
      fun t ht ↦ norm_kpphGalerkinSol_le hT'.le hM0 hMμ hνMax hCu hδ hν_meas hν_bound hν_nn
        hρ_lip (hρ_le0 0 le_rfl) hρ_abs e β hβ_le N (W1p.value y₀) (hU_mem u hu)
        (hU_box u hu) ht⟩

end GalerkinODE

end Papers.arxiv_2007_11785
