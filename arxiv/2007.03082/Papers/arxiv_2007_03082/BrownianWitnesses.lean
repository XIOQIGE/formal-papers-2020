module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Włodzimierz Bryc, Jacek Wesołowski,
   Agnieszka Zięba, "Flows in near algebras with applications to harnesses", arXiv:2007.03082,
   https://arxiv.org/abs/2007.03082, DOI: https://doi.org/10.4064/cm8549-1-2022. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Papers.arxiv_2007_03082.Harnesses

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-!
# Real-Time Brownian Witnesses and Harness Boundary Counterexample

Real-time extensions of pre-Brownian motion, canonical coordinate witnesses on `ℝ≥0 → ℝ` for
the regression theorems of Section 4 of Bryc--Wesołowski--Zięba
(*Flows in near algebras with applications to harnesses*, `arXiv:2007.03082v3`), and an explicit
counterexample documenting the `r = 0` boundary discrepancy in Theorem 4.2 part (1):

1. **Real-time extension of pre-Brownian motion (`extendNNRealProcess`)**:
   Extending any measurable `IsPreBrownianReal B P` on `ℝ≥0` to `ℝ` via `t ↦ B t.toNNReal`
   produces a genuine harness (`IsPreBrownianReal.isHarness_extend`), a standard quadratic
   harness (`IsPreBrownianReal.isStandardQuadraticHarness_extend`), quadratic past regressions
   (`IsPreBrownianReal.condExp_sq_pastSigma_extend`), and `P`-a.e. linear independence of the
   six-, three-, and two-element function families
   (`IsPreBrownianReal.aeLinearIndep_six_extend`,
   `IsPreBrownianReal.aeLinearIndep_three_extend`,
   `IsPreBrownianReal.aeLinearIndep_two_extend`).
2. **Canonical Brownian witness on `ℝ≥0 → ℝ`**:
   Evaluating `extendNNRealProcess` on the coordinate process `(t, ω) ↦ ω t` under
   `BrownianReal.canonicalLaw` yields `canonicalBrownianProcess`, proving
   `isHarness_canonicalBrownian`, `isStandardQuadraticHarness_canonicalBrownian`, the a.e.
   linear-independence witnesses (`aeLinearIndep_six_canonicalBrownian`,
   `aeLinearIndep_three_canonicalBrownian`, `aeLinearIndep_two_canonicalBrownian`), and the
   full simultaneous instantiation `canonicalBrownian_satisfies_quadReg` of the bounded
   quadratic-regression theorem (`harness_quadratic_regression_bounded`).
3. **Boundary counterexample (Theorem 4.2 part (1))**:
   `errata_tw_g_harnesik_r_eq_zero_false` refutes the `0 ≤ r < s < u` extension in part (1)
   when Eq. (4.12) is only assumed on `0 < r < s < u`.

## Main declarations

- `extendNNRealProcess`, `extendNNRealProcess_def`, `extendNNRealProcess_apply`,
  `extendNNRealProcess_nonneg`
- `IsPreBrownianReal.isHarness_extend`, `IsPreBrownianReal.isStandardQuadraticHarness_extend`,
  `IsPreBrownianReal.condExp_sq_pastSigma_extend`,
  `IsPreBrownianReal.aeLinearIndep_six_extend`,
  `IsPreBrownianReal.aeLinearIndep_three_extend`,
  `IsPreBrownianReal.aeLinearIndep_two_extend`
- `canonicalBrownianProcess`, `canonicalBrownianProcess_def`, `canonicalBrownianProcess_apply`,
  `isHarness_canonicalBrownian`, `isStandardQuadraticHarness_canonicalBrownian`,
  `aeLinearIndep_six_canonicalBrownian`, `aeLinearIndep_three_canonicalBrownian`,
  `aeLinearIndep_two_canonicalBrownian`, `canonicalBrownian_satisfies_quadReg`
- `errata_tw_g_harnesik_r_eq_zero_false`

## Source correspondence

- `main.tex` (Section 4):
  - Eqs. (4.1)--(4.2): `IsPreBrownianReal.isHarness_extend`,
    `isHarness_canonicalBrownian`
  - Proposition 4.1: `IsPreBrownianReal.condExp_sq_pastSigma_extend`,
    `IsPreBrownianReal.aeLinearIndep_three_extend`, `aeLinearIndep_three_canonicalBrownian`,
    `canonicalBrownian_satisfies_quadReg`
  - Theorem 4.2: `IsPreBrownianReal.aeLinearIndep_two_extend`,
    `aeLinearIndep_two_canonicalBrownian`, `errata_tw_g_harnesik_r_eq_zero_false`
  - Eq. (4.22), Theorem 4.4:
    `IsPreBrownianReal.isStandardQuadraticHarness_extend`,
    `IsPreBrownianReal.aeLinearIndep_six_extend`, `isStandardQuadraticHarness_canonicalBrownian`,
    `aeLinearIndep_six_canonicalBrownian`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2007_03082

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

/-! ### 1. Real-time extension of pre-Brownian motion -/

section RealTimeExtension

/-- Extend a nonnegative-time real stochastic process `B : ℝ≥0 → Ω → ℝ` to all of `ℝ` by
clamping negative times to `0` (`B t.toNNReal ω`). -/
def extendNNRealProcess {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  B t.toNNReal ω

/-- Definitional equation for `extendNNRealProcess`. -/
theorem extendNNRealProcess_def {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    extendNNRealProcess B t ω = B t.toNNReal ω :=
  rfl

/-- Evaluation of `extendNNRealProcess`. -/
@[simp, grind =]
theorem extendNNRealProcess_apply {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    extendNNRealProcess B t ω = B t.toNNReal ω :=
  rfl

/-- On nonnegative times `0 ≤ t`, `extendNNRealProcess B t` agrees with `B ⟨t, ht⟩`. -/
theorem extendNNRealProcess_nonneg {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    extendNNRealProcess B t ω = B ⟨t, ht⟩ ω := by
  rw [extendNNRealProcess_apply]
  exact congrArg (fun x ↦ B x ω) (NNReal.eq (Real.coe_toNNReal t ht))

private lemma extendNNRealProcess_memLp_two {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsPreBrownianReal B P) (t : ℝ) :
    MemLp (extendNNRealProcess B t) 2 P :=
  (hB.isGaussianProcess.hasGaussianLaw_eval t.toNNReal).memLp_two

private lemma extendNNRealProcess_integral {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsPreBrownianReal B P) (t : ℝ) :
    ∫ ω, extendNNRealProcess B t ω ∂P = 0 :=
  hB.integral_eval t.toNNReal

private lemma extendNNRealProcess_cov {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsPreBrownianReal B P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    cov[extendNNRealProcess B s, extendNNRealProcess B t; P] = min s t := by
  change cov[B s.toNNReal, B t.toNNReal; P] = min s t
  rw [hB.covariance_eval s.toNNReal t.toNNReal, NNReal.coe_min, Real.coe_toNNReal s hs,
    Real.coe_toNNReal t ht]

private lemma extendNNRealProcess_integral_mul {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsPreBrownianReal B P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∫ ω, extendNNRealProcess B s ω * extendNNRealProcess B t ω ∂P = min s t := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hcov := covariance_eq_sub (extendNNRealProcess_memLp_two hB s)
    (extendNNRealProcess_memLp_two hB t)
  rw [extendNNRealProcess_cov hB hs ht, extendNNRealProcess_integral hB s,
    extendNNRealProcess_integral hB t, zero_mul, sub_zero] at hcov
  simpa [Pi.mul_apply] using hcov.symm

private lemma comap_process_subtype_eq_biSup {Ω : Type*} (X : ℝ → Ω → ℝ) (S : Set ℝ) :
    MeasurableSpace.comap (fun ω (t : S) ↦ X t.1 ω) inferInstance =
      ⨆ t ∈ S, MeasurableSpace.comap (X t) (borel ℝ) := by
  rw [MeasurableSpace.comap_process_pi (fun (t : S) ω ↦ X t.1 ω)]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun t ↦ le_iSup₂_of_le t.1 t.2 ?_
    rw [BorelSpace.measurable_eq (α := ℝ)]
  · refine iSup₂_le fun t ht ↦ ?_
    rw [← BorelSpace.measurable_eq (α := ℝ)]
    exact le_iSup (fun (q : S) ↦ MeasurableSpace.comap (fun ω ↦ X q.1 ω) inferInstance) ⟨t, ht⟩

private lemma condExp_add_sq_pullOut {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {P : Measure[m₀] Ω} [IsFiniteMeasure P] (hm : m ≤ m₀) {M Z : Ω → ℝ}
    (hM_meas : Measurable[m] M) (hM_L2 : MemLp M 2 P) (hZ_L2 : MemLp Z 2 P)
    (hZ_ce : P[Z | m] =ᵐ[P] 0) {c : ℝ} (hZsq_ce : P[fun ω ↦ Z ω ^ 2 | m] =ᵐ[P] fun _ ↦ c) :
    P[fun ω ↦ (Z ω + M ω) ^ 2 | m] =ᵐ[P] fun ω ↦ M ω ^ 2 + c := by
  have hMZ_ce : P[fun ω ↦ 2 * (M ω * Z ω) | m] =ᵐ[P] 0 := by
    have hpull : P[fun ω ↦ M ω * Z ω | m] =ᵐ[P] fun ω ↦ M ω * P[Z | m] ω :=
      condExp_mul_of_aestronglyMeasurable_left hM_meas.stronglyMeasurable.aestronglyMeasurable
        (integrable_mul_of_memLp_two hM_L2 hZ_L2) (hZ_L2.integrable one_le_two)
    have hsm : P[fun ω ↦ 2 * (M ω * Z ω) | m] =ᵐ[P] (2 : ℝ) • P[fun ω ↦ M ω * Z ω | m] :=
      condExp_smul (2 : ℝ) (fun ω ↦ M ω * Z ω) m
    filter_upwards [hsm, hpull, hZ_ce] with ω h1 h2 h3
    change P[fun ω ↦ 2 * (M ω * Z ω) | m] ω = 0
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, Pi.zero_apply, mul_zero, mul_zero]
  have hMsq_ce := condExp_of_stronglyMeasurable hm (hM_meas.pow_const 2).stronglyMeasurable
    hM_L2.integrable_sq
  have hdecomp : (fun ω ↦ (Z ω + M ω) ^ 2) =ᵐ[P] fun ω ↦ (Z ω ^ 2 + 2 * (M ω * Z ω)) + M ω ^ 2 :=
    Eventually.of_forall fun ω ↦ by ring
  have hadd1 := condExp_add
    (hZ_L2.integrable_sq.add ((integrable_mul_of_memLp_two hM_L2 hZ_L2).const_mul 2))
    hM_L2.integrable_sq m
  have hadd2 := condExp_add hZ_L2.integrable_sq
    ((integrable_mul_of_memLp_two hM_L2 hZ_L2).const_mul 2) m
  filter_upwards [(condExp_congr_ae hdecomp).trans hadd1, hadd2, hZsq_ce, hMZ_ce]
    with ω h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, hMsq_ce, Pi.zero_apply, add_zero, add_comm]

private lemma condExp_indep_eq_zero {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {P : Measure[m₀] Ω} [IsFiniteMeasure P] (hm : m ≤ m₀) {D : Ω → ℝ}
    (hD : Measurable D) (hindep : Indep (MeasurableSpace.comap D inferInstance) m P)
    (hint0 : ∫ ω, D ω ∂P = 0) : P[D | m] =ᵐ[P] 0 := by
  have hce := condExp_indep_eq hD.comap_le hm (comap_measurable D).stronglyMeasurable hindep
  filter_upwards [hce] with ω hω
  rw [hω, hint0]; rfl

private lemma indep_harnessResidual_pastFutureSigma {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsPreBrownianReal B P)
    (hmeas : ∀ t : ℝ≥0, Measurable (B t)) {r s u : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hsu : s < u) :
    Indep
      (MeasurableSpace.comap
        (fun ω ↦ extendNNRealProcess B s ω - ((u - s) / (u - r)) * extendNNRealProcess B r ω -
          ((s - r) / (u - r)) * extendNNRealProcess B u ω) inferInstance)
      (pastFutureSigma (extendNNRealProcess B) r u) P := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  let a : ℝ := (u - s) / (u - r)
  let b : ℝ := (s - r) / (u - r)
  let Z : Ω → ℝ := fun ω ↦
    extendNNRealProcess B s ω - a * extendNNRealProcess B r ω - b * extendNNRealProcess B u ω
  let S := {t : ℝ | (0 ≤ t ∧ t ≤ r) ∨ u ≤ t}
  let Y : S → Ω → ℝ := fun t ω ↦ extendNNRealProcess B t.1 ω
  have hG : IsGaussianProcess (Sum.elim (fun _ : Unit ↦ Z) Y) P := by
    refine IsGaussianProcess.of_isGaussianProcess hB.isGaussianProcess ?_
    rintro ⟨⟩
    · classical
      let I : Finset ℝ≥0 := {s.toNNReal, r.toNNReal, u.toNNReal}
      let L : (I → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) ⟨s.toNNReal, by simp [I]⟩ -
          a • ContinuousLinearMap.proj (R := ℝ) ⟨r.toNNReal, by simp [I]⟩ -
          b • ContinuousLinearMap.proj (R := ℝ) ⟨u.toNNReal, by simp [I]⟩
      exact ⟨I, L, fun ω ↦ by simp [L, Z, a, b, smul_eq_mul]⟩
    · rename_i t
      let I : Finset ℝ≥0 := {t.1.toNNReal}
      let L : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) ⟨t.1.toNNReal, by simp [I]⟩
      exact ⟨I, L, fun ω ↦ by simp [L, Y]⟩
  have hZ_meas : Measurable Z :=
    ((hmeas s.toNNReal).sub ((hmeas r.toNNReal).const_mul a)).sub
      ((hmeas u.toNNReal).const_mul b)
  have hcov_zero : ∀ (_ : Unit) (t : S), cov[Z, Y t; P] = 0 := by
    intro _ ⟨t, ht⟩
    have hs0 : 0 ≤ s := hr.trans hrs.le
    have hu0 : 0 ≤ u := hs0.trans hsu.le
    have ht0 : 0 ≤ t := ht.elim And.left (le_trans hu0)
    have hZ_cov : cov[Z, extendNNRealProcess B t; P] =
        cov[extendNNRealProcess B s, extendNNRealProcess B t; P] -
          a * cov[extendNNRealProcess B r, extendNNRealProcess B t; P] -
          b * cov[extendNNRealProcess B u, extendNNRealProcess B t; P] := by
      have hsr_L2 : MemLp (fun ω ↦ extendNNRealProcess B s ω - a * extendNNRealProcess B r ω) 2 P :=
        (extendNNRealProcess_memLp_two hB s).sub ((extendNNRealProcess_memLp_two hB r).const_mul a)
      have hZ_eq : Z = fun ω ↦ (extendNNRealProcess B s ω - a * extendNNRealProcess B r ω) -
          b * extendNNRealProcess B u ω := rfl
      rw [hZ_eq, covariance_fun_sub_left hsr_L2
        ((extendNNRealProcess_memLp_two hB u).const_mul b) (extendNNRealProcess_memLp_two hB t),
        covariance_fun_sub_left (extendNNRealProcess_memLp_two hB s)
          ((extendNNRealProcess_memLp_two hB r).const_mul a) (extendNNRealProcess_memLp_two hB t),
        covariance_const_mul_left, covariance_const_mul_left]
    rw [show Y ⟨t, ht⟩ = extendNNRealProcess B t from rfl, hZ_cov,
      extendNNRealProcess_cov hB hs0 ht0, extendNNRealProcess_cov hB hr ht0,
      extendNNRealProcess_cov hB hu0 ht0]
    have hur : u - r ≠ 0 := by linarith
    rcases ht with ⟨_, htr⟩ | hut
    · rw [min_eq_right (htr.trans hrs.le), min_eq_right htr,
        min_eq_right (htr.trans (hrs.trans hsu).le)]
      dsimp [a, b]; field_simp [hur]; ring
    · rw [min_eq_left (hsu.le.trans hut), min_eq_left ((hrs.le.trans hsu.le).trans hut),
        min_eq_left hut]
      dsimp [a, b]; field_simp [hur]; ring
  have hindep : IndepFun (fun ω (_ : Unit) ↦ Z ω) (fun ω (t : S) ↦ Y t ω) P :=
    IsGaussianProcess.indepFun_of_covariance_eq_zero hG
      (fun _ ↦ hZ_meas.aemeasurable) (fun t ↦ (hmeas t.1.toNNReal).aemeasurable) hcov_zero
  have hindepZ : IndepFun Z (fun ω (t : S) ↦ extendNNRealProcess B t.1 ω) P := by
    change IndepFun ((fun (f : Unit → ℝ) ↦ f ()) ∘ (fun ω (_ : Unit) ↦ Z ω))
      (fun ω (t : S) ↦ Y t ω) P
    exact hindep.comp (measurable_pi_apply ()) measurable_id
  rw [IndepFun_iff_Indep, comap_process_subtype_eq_biSup, ← pastFutureSigma_def] at hindepZ
  exact hindepZ

private lemma condExp_harnessResidual_ae_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsPreBrownianReal B P)
    (hmeas : ∀ t : ℝ≥0, Measurable (B t)) {r s u : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hsu : s < u) :
    P[fun ω ↦ extendNNRealProcess B s ω - ((u - s) / (u - r)) * extendNNRealProcess B r ω -
      ((s - r) / (u - r)) * extendNNRealProcess B u ω |
        pastFutureSigma (extendNNRealProcess B) r u] =ᵐ[P] 0 := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  let a : ℝ := (u - s) / (u - r)
  let b : ℝ := (s - r) / (u - r)
  let Z : Ω → ℝ := fun ω ↦
    extendNNRealProcess B s ω - a * extendNNRealProcess B r ω - b * extendNNRealProcess B u ω
  have hu0 : 0 ≤ u := hr.trans (hrs.le.trans hsu.le)
  have hX_meas : ∀ t : ℝ, 0 ≤ t → Measurable (extendNNRealProcess B t) :=
    fun t _ ↦ hmeas t.toNNReal
  have hZ_meas : Measurable Z :=
    ((hmeas s.toNNReal).sub ((hmeas r.toNNReal).const_mul a)).sub
      ((hmeas u.toNNReal).const_mul b)
  refine condExp_indep_eq_zero (pastFutureSigma_le hX_meas hu0) hZ_meas
    (indep_harnessResidual_pastFutureSigma hB hmeas hr hrs hsu) ?_
  have hs_int := (extendNNRealProcess_memLp_two hB s).integrable one_le_two
  have hr_int := (extendNNRealProcess_memLp_two hB r).integrable one_le_two
  have hu_int := (extendNNRealProcess_memLp_two hB u).integrable one_le_two
  have hsr_int : Integrable (fun ω ↦ extendNNRealProcess B s ω -
      a * extendNNRealProcess B r ω) P := hs_int.sub (hr_int.const_mul a)
  change ∫ ω, (extendNNRealProcess B s ω - a * extendNNRealProcess B r ω) -
      b * extendNNRealProcess B u ω ∂P = 0
  rw [integral_sub hsr_int (hu_int.const_mul b), integral_sub hs_int (hr_int.const_mul a),
    integral_const_mul, integral_const_mul,
    extendNNRealProcess_integral hB s, extendNNRealProcess_integral hB r,
    extendNNRealProcess_integral hB u]
  ring

private lemma condExp_eval_pastFutureSigma {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsPreBrownianReal B P)
    (hmeas : ∀ t : ℝ≥0, Measurable (B t)) {r s u : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hsu : s < u) :
    P[extendNNRealProcess B s | pastFutureSigma (extendNNRealProcess B) r u] =ᵐ[P]
      fun ω ↦ ((u - s) / (u - r)) * extendNNRealProcess B r ω +
        ((s - r) / (u - r)) * extendNNRealProcess B u ω := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hu0 : 0 ≤ u := hr.trans (hrs.le.trans hsu.le)
  have hX_meas : ∀ t : ℝ, 0 ≤ t → Measurable (extendNNRealProcess B t) :=
    fun t _ ↦ hmeas t.toNNReal
  have hM_meas : Measurable[pastFutureSigma (extendNNRealProcess B) r u]
      (fun ω ↦ ((u - s) / (u - r)) * extendNNRealProcess B r ω +
        ((s - r) / (u - r)) * extendNNRealProcess B u ω) :=
    ((measurable_eval_pastFutureSigma (extendNNRealProcess B)
      (Or.inl ⟨hr, le_rfl⟩ : (0 ≤ r ∧ r ≤ r) ∨ u ≤ r)).const_mul ((u - s) / (u - r))).add
      ((measurable_eval_pastFutureSigma (extendNNRealProcess B)
        (Or.inr le_rfl : (0 ≤ u ∧ u ≤ r) ∨ u ≤ u)).const_mul ((s - r) / (u - r)))
  have hM_int : Integrable (fun ω ↦ ((u - s) / (u - r)) * extendNNRealProcess B r ω +
      ((s - r) / (u - r)) * extendNNRealProcess B u ω) P :=
    ((extendNNRealProcess_memLp_two hB r).integrable one_le_two |>.const_mul _).add
      ((extendNNRealProcess_memLp_two hB u).integrable one_le_two |>.const_mul _)
  have hZ_int : Integrable (fun ω ↦ extendNNRealProcess B s ω -
      ((u - s) / (u - r)) * extendNNRealProcess B r ω -
      ((s - r) / (u - r)) * extendNNRealProcess B u ω) P :=
    (((extendNNRealProcess_memLp_two hB s).integrable one_le_two).sub
      ((extendNNRealProcess_memLp_two hB r).integrable one_le_two |>.const_mul _)).sub
      ((extendNNRealProcess_memLp_two hB u).integrable one_le_two |>.const_mul _)
  have hXs_ae : extendNNRealProcess B s =ᵐ[P] fun ω ↦
      (extendNNRealProcess B s ω - ((u - s) / (u - r)) * extendNNRealProcess B r ω -
        ((s - r) / (u - r)) * extendNNRealProcess B u ω) +
        (((u - s) / (u - r)) * extendNNRealProcess B r ω +
          ((s - r) / (u - r)) * extendNNRealProcess B u ω) :=
    Eventually.of_forall fun ω ↦ by ring
  have hadd := condExp_add hZ_int hM_int (pastFutureSigma (extendNNRealProcess B) r u)
  have hM_ce := condExp_of_stronglyMeasurable (pastFutureSigma_le hX_meas hu0)
    hM_meas.stronglyMeasurable hM_int
  filter_upwards [(condExp_congr_ae hXs_ae).trans hadd,
    condExp_harnessResidual_ae_eq_zero hB hmeas hr hrs hsu] with ω hω hZ0
  change P[extendNNRealProcess B s | pastFutureSigma (extendNNRealProcess B) r u] ω = _ at hω
  rw [hω, Pi.add_apply, hZ0, hM_ce, Pi.zero_apply, zero_add]

/-- Any measurable pre-Brownian motion `B : ℝ≥0 → Ω → ℝ` extends to a real-time harness
`extendNNRealProcess B` on `[0, ∞)`. -/
theorem IsPreBrownianReal.isHarness_extend {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsPreBrownianReal B P) (hmeas : ∀ t : ℝ≥0, Measurable (B t)) :
    IsHarness (extendNNRealProcess B) P := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  rw [isHarness_iff]
  exact ⟨fun t _ ↦ hmeas t.toNNReal,
    fun t _ ↦ (extendNNRealProcess_memLp_two hB t).integrable one_le_two,
    fun r s u hr hrs hsu ↦ condExp_eval_pastFutureSigma hB hmeas hr hrs hsu⟩

private lemma condExp_sq_eval_pastFutureSigma {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsPreBrownianReal B P)
    (hmeas : ∀ t : ℝ≥0, Measurable (B t)) {r s u : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hsu : s < u) :
    ∃ A B' C D E F : ℝ,
      P[fun ω ↦ extendNNRealProcess B s ω ^ 2 | pastFutureSigma (extendNNRealProcess B) r u] =ᵐ[P]
        fun ω ↦ A * extendNNRealProcess B r ω ^ 2 +
          B' * (extendNNRealProcess B r ω * extendNNRealProcess B u ω) +
          C * extendNNRealProcess B u ω ^ 2 + D * extendNNRealProcess B r ω +
          E * extendNNRealProcess B u ω + F := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  let a : ℝ := (u - s) / (u - r)
  let b : ℝ := (s - r) / (u - r)
  let M : Ω → ℝ := fun ω ↦ a * extendNNRealProcess B r ω + b * extendNNRealProcess B u ω
  let Z : Ω → ℝ := fun ω ↦
    extendNNRealProcess B s ω - a * extendNNRealProcess B r ω - b * extendNNRealProcess B u ω
  have hu0 : 0 ≤ u := hr.trans (hrs.le.trans hsu.le)
  have hX_meas : ∀ t : ℝ, 0 ≤ t → Measurable (extendNNRealProcess B t) :=
    fun t _ ↦ hmeas t.toNNReal
  have hM_L2 : MemLp M 2 P :=
    ((extendNNRealProcess_memLp_two hB r).const_mul a).add
      ((extendNNRealProcess_memLp_two hB u).const_mul b)
  have hZ_L2 : MemLp Z 2 P :=
    (((extendNNRealProcess_memLp_two hB s).sub
      ((extendNNRealProcess_memLp_two hB r).const_mul a)).sub
      ((extendNNRealProcess_memLp_two hB u).const_mul b))
  have hZ_meas : Measurable Z :=
    ((hmeas s.toNNReal).sub ((hmeas r.toNNReal).const_mul a)).sub
      ((hmeas u.toNNReal).const_mul b)
  have hM_meas : Measurable[pastFutureSigma (extendNNRealProcess B) r u] M :=
    ((measurable_eval_pastFutureSigma (extendNNRealProcess B)
      (Or.inl ⟨hr, le_rfl⟩ : (0 ≤ r ∧ r ≤ r) ∨ u ≤ r)).const_mul a).add
      ((measurable_eval_pastFutureSigma (extendNNRealProcess B)
        (Or.inr le_rfl : (0 ≤ u ∧ u ≤ r) ∨ u ≤ u)).const_mul b)
  have hZsq_ce : P[fun ω ↦ Z ω ^ 2 | pastFutureSigma (extendNNRealProcess B) r u] =ᵐ[P]
      fun _ ↦ ∫ ω, Z ω ^ 2 ∂P :=
    condExp_indep_eq hZ_meas.comap_le (pastFutureSigma_le hX_meas hu0)
      ((comap_measurable Z).pow_const 2).stronglyMeasurable
      (indep_harnessResidual_pastFutureSigma hB hmeas hr hrs hsu)
  have hsq := condExp_add_sq_pullOut (pastFutureSigma_le hX_meas hu0) hM_meas hM_L2 hZ_L2
    (condExp_harnessResidual_ae_eq_zero hB hmeas hr hrs hsu) hZsq_ce
  have hXs_ae : (fun ω ↦ extendNNRealProcess B s ω ^ 2) =ᵐ[P] fun ω ↦ (Z ω + M ω) ^ 2 :=
    Eventually.of_forall fun ω ↦ by dsimp [Z, M]; ring
  refine ⟨a ^ 2, 2 * a * b, b ^ 2, 0, 0, ∫ ω, Z ω ^ 2 ∂P, ?_⟩
  filter_upwards [(condExp_congr_ae hXs_ae).trans hsq] with ω hω; rw [hω]; dsimp [M]; ring

/-- Any measurable pre-Brownian motion `B : ℝ≥0 → Ω → ℝ` extends to a standard quadratic harness
`extendNNRealProcess B`. -/
theorem IsPreBrownianReal.isStandardQuadraticHarness_extend {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsPreBrownianReal B P)
    (hmeas : ∀ t : ℝ≥0, Measurable (B t)) :
    IsStandardQuadraticHarness (extendNNRealProcess B) P := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  rw [isStandardQuadraticHarness_iff]
  exact ⟨IsPreBrownianReal.isHarness_extend hB hmeas, fun t _ ↦ extendNNRealProcess_memLp_two hB t,
    fun t _ ↦ extendNNRealProcess_integral hB t,
    fun s t hs ht ↦ extendNNRealProcess_integral_mul hB hs ht,
    fun r s u hr hrs hsu ↦ condExp_sq_eval_pastFutureSigma hB hmeas hr hrs hsu⟩

/-- For any measurable pre-Brownian motion `B` and `0 ≤ s ≤ t`, the squared value `(B t)^2`
conditioned on `pastSigma (extendNNRealProcess B) s` equals `X_s^2 + (t - s)` almost surely. -/
theorem IsPreBrownianReal.condExp_sq_pastSigma_extend {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsPreBrownianReal B P)
    (hmeas : ∀ t : ℝ≥0, Measurable (B t)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    P[fun ω ↦ extendNNRealProcess B t ω ^ 2 | pastSigma (extendNNRealProcess B) s] =ᵐ[P]
      fun ω ↦ 1 * extendNNRealProcess B s ω ^ 2 + 0 * extendNNRealProcess B s ω + (t - s) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  let D : Ω → ℝ := fun ω ↦ extendNNRealProcess B t ω - extendNNRealProcess B s ω
  have ht : 0 ≤ t := hs.trans hst
  have hX_meas : ∀ u : ℝ, 0 ≤ u → Measurable (extendNNRealProcess B u) :=
    fun u _ ↦ hmeas u.toNNReal
  have hD_meas : Measurable D := (hmeas t.toNNReal).sub (hmeas s.toNNReal)
  have hXt_L2 : MemLp (extendNNRealProcess B t) 2 P := extendNNRealProcess_memLp_two hB t
  have hXs_L2 : MemLp (extendNNRealProcess B s) 2 P := extendNNRealProcess_memLp_two hB s
  have hD_L2 : MemLp D 2 P := hXt_L2.sub hXs_L2
  have hG : IsGaussianProcess
      (Sum.elim (fun _ : Unit ↦ D) (fun r : Set.Icc (0 : ℝ) s ↦ extendNNRealProcess B r.1)) P := by
    refine IsGaussianProcess.of_isGaussianProcess hB.isGaussianProcess ?_
    rintro ⟨⟩
    · classical
      let I : Finset ℝ≥0 := {t.toNNReal, s.toNNReal}
      let L : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) ⟨t.toNNReal, by simp [I]⟩ -
        ContinuousLinearMap.proj (R := ℝ) ⟨s.toNNReal, by simp [I]⟩
      exact ⟨I, L, fun ω ↦ by simp [L, D]⟩
    · rename_i r
      let I : Finset ℝ≥0 := {r.1.toNNReal}
      let L : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) ⟨r.1.toNNReal, by simp [I]⟩
      exact ⟨I, L, fun ω ↦ by simp [L]⟩
  have hcov0 : ∀ (_ : Unit) (r : Set.Icc (0 : ℝ) s), cov[D, extendNNRealProcess B r.1; P] = 0 := by
    intro _ ⟨r, hr0, hrs⟩
    rw [show D = extendNNRealProcess B t - extendNNRealProcess B s from rfl,
      covariance_sub_left hXt_L2 hXs_L2 (extendNNRealProcess_memLp_two hB r),
      extendNNRealProcess_cov hB ht hr0, extendNNRealProcess_cov hB hs hr0,
      min_eq_right (hrs.trans hst), min_eq_right hrs, sub_self]
  have hindep :
      Indep (MeasurableSpace.comap D inferInstance) (pastSigma (extendNNRealProcess B) s) P := by
    have h0 := IsGaussianProcess.indepFun_of_covariance_eq_zero hG
      (fun _ ↦ hD_meas.aemeasurable) (fun r ↦ (hmeas r.1.toNNReal).aemeasurable) hcov0
    have h1 : IndepFun D (fun ω (r : Set.Icc (0 : ℝ) s) ↦ extendNNRealProcess B r.1 ω) P := by
      have hcomp : (fun (f : Unit → ℝ) ↦ f ()) ∘ (fun ω (_ : Unit) ↦ D ω) = D := rfl
      simpa [hcomp] using h0.comp (measurable_pi_apply ()) measurable_id
    rw [IndepFun_iff_Indep, comap_process_subtype_eq_biSup, ← pastSigma_def] at h1
    exact h1
  have hD_ce : P[D | pastSigma (extendNNRealProcess B) s] =ᵐ[P] 0 := by
    refine condExp_indep_eq_zero (pastSigma_le hX_meas s) hD_meas hindep ?_
    rw [integral_sub (hXt_L2.integrable one_le_two) (hXs_L2.integrable one_le_two),
      extendNNRealProcess_integral hB t, extendNNRealProcess_integral hB s, sub_zero]
  have hDsq_ce : P[fun ω ↦ D ω ^ 2 | pastSigma (extendNNRealProcess B) s] =ᵐ[P] fun _ ↦ t - s := by
    have hce := condExp_indep_eq hD_meas.comap_le (pastSigma_le hX_meas s)
      ((comap_measurable D).pow_const 2).stronglyMeasurable hindep
    have hDsq_int : ∫ ω, D ω ^ 2 ∂P = t - s := by
      have heq : (fun ω ↦ D ω ^ 2) = fun ω ↦
          (extendNNRealProcess B t ω * extendNNRealProcess B t ω -
            2 * (extendNNRealProcess B t ω * extendNNRealProcess B s ω)) +
            extendNNRealProcess B s ω * extendNNRealProcess B s ω := by ext ω; dsimp [D]; ring
      have htt := integrable_mul_of_memLp_two hXt_L2 hXt_L2
      have hts := integrable_mul_of_memLp_two hXt_L2 hXs_L2
      have hss := integrable_mul_of_memLp_two hXs_L2 hXs_L2
      have hsub_int : Integrable (fun ω ↦ extendNNRealProcess B t ω * extendNNRealProcess B t ω -
          2 * (extendNNRealProcess B t ω * extendNNRealProcess B s ω)) P :=
        htt.sub (hts.const_mul 2)
      rw [heq, integral_add hsub_int hss, integral_sub htt (hts.const_mul 2), integral_const_mul,
        extendNNRealProcess_integral_mul hB ht ht, extendNNRealProcess_integral_mul hB ht hs,
        extendNNRealProcess_integral_mul hB hs hs, min_self, min_self, min_eq_right hst]
      ring
    filter_upwards [hce] with ω hω; rw [hω, hDsq_int]
  have hsq := condExp_add_sq_pullOut (pastSigma_le hX_meas s)
    (measurable_eval_pastSigma (extendNNRealProcess B) hs le_rfl) hXs_L2 hD_L2 hD_ce hDsq_ce
  have hXt_ae : (fun ω ↦ extendNNRealProcess B t ω ^ 2) =ᵐ[P]
      fun ω ↦ (D ω + extendNNRealProcess B s ω) ^ 2 :=
    Eventually.of_forall fun ω ↦ by dsimp [D]; ring
  filter_upwards [(condExp_congr_ae hXt_ae).trans hsq] with ω hω; rw [hω]; ring

/-- For any pre-Brownian motion `B : ℝ≥0 → Ω → ℝ` and `0 < r < u`, the six functions
`1, X_r, X_u, X_r X_u, X_r^2, X_u^2` of `X = extendNNRealProcess B` are `P`-a.e. linearly
independent. -/
theorem IsPreBrownianReal.aeLinearIndep_six_extend {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsPreBrownianReal B P)
    {r u : ℝ} (hr : 0 < r) (hru : r < u) :
    AELinearIndep P
      ![fun _ ↦ 1, extendNNRealProcess B r, extendNNRealProcess B u,
        fun ω ↦ extendNNRealProcess B r ω * extendNNRealProcess B u ω,
        fun ω ↦ extendNNRealProcess B r ω ^ 2,
        fun ω ↦ extendNNRealProcess B u ω ^ 2] := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  let r' : ℝ≥0 := r.toNNReal; let u' : ℝ≥0 := u.toNNReal
  have hr' : (r' : ℝ) = r := Real.coe_toNNReal r hr.le
  have hu' : (u' : ℝ) = u := Real.coe_toNNReal u (hr.trans hru).le
  have hr'u' : r' < u' := by rw [← NNReal.coe_lt_coe, hr', hu']; exact hru
  have hr'_ne : r' ≠ 0 := by rw [← NNReal.coe_ne_zero, hr']; exact hr.ne'
  let d' : ℝ≥0 := u' - r'
  have hd'_ne : d' ≠ 0 := (tsub_pos_iff_lt.mpr hr'u').ne'
  have hindep : (B r') ⟂ᵢ[P] (B u' - B r') :=
    hB.hasIndepIncrements.indepFun_eval_sub (bot_le : 0 ≤ r') hr'u'.le hB.eval_zero_ae_eq_zero
  let T : Ω → ℝ × ℝ := fun ω ↦ (B r' ω, (B u' - B r') ω)
  have hT_meas : AEMeasurable T P :=
    (hB.aemeasurable r').prodMk ((hB.aemeasurable u').sub (hB.aemeasurable r'))
  have hT_map : P.map T = (gaussianReal 0 r').prod (gaussianReal 0 d') := by
    rw [hindep.map_prod_eq_prod_map_map (hB.aemeasurable r')
      ((hB.aemeasurable u').sub (hB.aemeasurable r')),
      (hB.hasLaw_eval r').map_eq, (hB.hasLaw_sub u' r').map_eq]
    congr 2; apply NNReal.eq
    simp [Real.nndist_eq, hr', hu', d', NNReal.coe_sub hr'u'.le,
      abs_of_nonneg (sub_nonneg.mpr hru.le)]
  have hac : (volume : Measure (ℝ × ℝ)) ≪ P.map T := by
    rw [Measure.volume_eq_prod, hT_map]
    exact (gaussianReal_absolutelyContinuous' 0 hr'_ne).prod
      (gaussianReal_absolutelyContinuous' 0 hd'_ne)
  rw [aeLinearIndep_iff]; intro c hc
  let g : ℝ × ℝ → ℝ := fun p ↦ c 0 + c 1 * p.1 + c 2 * (p.1 + p.2) +
    c 3 * (p.1 * (p.1 + p.2)) + c 4 * p.1 ^ 2 + c 5 * (p.1 + p.2) ^ 2
  have hg_comp : g ∘ T =ᵐ[P] 0 := by
    filter_upwards [hc] with ω hω
    simpa [g, T, extendNNRealProcess_apply, r', u', Fin.sum_univ_six, add_assoc] using hω
  have hnull_map : P.map T {p : ℝ × ℝ | g p ≠ 0} = 0 := by
    change P.map T (g ⁻¹' {0}ᶜ) = 0
    rw [Measure.map_apply_of_aemeasurable hT_meas
      ((by fun_prop : Measurable g) (measurableSet_singleton 0).compl)]
    exact ae_iff.mp hg_comp
  have hg_zero : g = 0 :=
    Measure.eq_of_ae_eq (ae_iff.mpr (hac hnull_map)) (by fun_prop) continuous_zero
  have h00 := congr_fun hg_zero (0, 0); have h10 := congr_fun hg_zero (1, 0)
  have hn10 := congr_fun hg_zero (-1, 0); have h01 := congr_fun hg_zero (0, 1)
  have h0n1 := congr_fun hg_zero (0, -1); have h11 := congr_fun hg_zero (1, 1)
  simp only [g, Pi.zero_apply] at h00 h10 hn10 h01 h0n1 h11
  ext i; fin_cases i <;> simp <;> linarith

/-- For any pre-Brownian motion `B : ℝ≥0 → Ω → ℝ` and `0 < s`, `(X_s^2, X_s, 1)` of
`X = extendNNRealProcess B` is `P`-a.e. linearly independent. -/
theorem IsPreBrownianReal.aeLinearIndep_three_extend {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsPreBrownianReal B P) {s : ℝ} (hs : 0 < s) :
    AELinearIndep P
      ![fun ω ↦ extendNNRealProcess B s ω ^ 2, extendNNRealProcess B s, fun _ ↦ 1] := by
  intro c hc
  let d : Fin 6 → ℝ := ![c 2, c 1, 0, 0, c 0, 0]
  have hd : d = 0 := by
    refine IsPreBrownianReal.aeLinearIndep_six_extend hB hs (lt_add_one s) d ?_
    filter_upwards [hc] with ω hω
    have hω' : c 0 * B s.toNNReal ω ^ 2 + c 1 * B s.toNNReal ω + c 2 * 1 = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hω
    simpa [d, Fin.sum_univ_six] using by linarith
  ext i; fin_cases i
  · simpa [d] using congr_fun hd 4
  · simpa [d] using congr_fun hd 1
  · simpa [d] using congr_fun hd 0

/-- For any pre-Brownian motion `B : ℝ≥0 → Ω → ℝ` and `0 < r < u`, `(X_r, X_u)` of
`X = extendNNRealProcess B` is `P`-a.e. linearly independent. -/
theorem IsPreBrownianReal.aeLinearIndep_two_extend {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsPreBrownianReal B P)
    {r u : ℝ} (hr : 0 < r) (hru : r < u) :
    AELinearIndep P ![extendNNRealProcess B r, extendNNRealProcess B u] := by
  intro c hc
  let d : Fin 6 → ℝ := ![0, c 0, c 1, 0, 0, 0]
  have hd : d = 0 := by
    refine IsPreBrownianReal.aeLinearIndep_six_extend hB hr hru d ?_
    filter_upwards [hc] with ω hω
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply, extendNNRealProcess_apply] at hω
    simpa [d, Fin.sum_univ_six] using by linarith
  ext i; fin_cases i
  · simpa [d] using congr_fun hd 1
  · simpa [d] using congr_fun hd 2

end RealTimeExtension

/-! ### 2. Canonical coordinate Brownian witness on `ℝ≥0 → ℝ` -/

section CanonicalBrownian

/-- Canonical real-time coordinate Brownian process on the path space `(ℝ≥0 → ℝ, canonicalLaw)`. -/
def canonicalBrownianProcess (t : ℝ) (ω : ℝ≥0 → ℝ) : ℝ :=
  extendNNRealProcess (fun s (η : ℝ≥0 → ℝ) ↦ η s) t ω

/-- Definitional formula for `canonicalBrownianProcess`. -/
theorem canonicalBrownianProcess_def :
    canonicalBrownianProcess = extendNNRealProcess (fun s (η : ℝ≥0 → ℝ) ↦ η s) :=
  rfl

/-- Evaluation of `canonicalBrownianProcess`. -/
@[simp, grind =]
theorem canonicalBrownianProcess_apply (t : ℝ) (ω : ℝ≥0 → ℝ) :
    canonicalBrownianProcess t ω = ω t.toNNReal :=
  rfl

/-- The canonical Brownian process `canonicalBrownianProcess` under `BrownianReal.canonicalLaw`
is a harness. -/
theorem isHarness_canonicalBrownian :
    IsHarness canonicalBrownianProcess BrownianReal.canonicalLaw :=
  IsPreBrownianReal.isHarness_extend BrownianReal.isPreBrownianReal_eval measurable_pi_apply

/-- The canonical Brownian process `canonicalBrownianProcess` under `BrownianReal.canonicalLaw`
is a standard quadratic harness. -/
theorem isStandardQuadraticHarness_canonicalBrownian :
    IsStandardQuadraticHarness canonicalBrownianProcess BrownianReal.canonicalLaw :=
  IsPreBrownianReal.isStandardQuadraticHarness_extend BrownianReal.isPreBrownianReal_eval
    measurable_pi_apply

/-- For all `0 < r < u`, the six functions `1, X_r, X_u, X_r X_u, X_r^2, X_u^2` of
`canonicalBrownianProcess` are `BrownianReal.canonicalLaw`-a.e. linearly independent. -/
theorem aeLinearIndep_six_canonicalBrownian {r u : ℝ} (hr : 0 < r) (hru : r < u) :
    AELinearIndep BrownianReal.canonicalLaw
      ![fun _ ↦ 1, canonicalBrownianProcess r, canonicalBrownianProcess u,
        fun ω ↦ canonicalBrownianProcess r ω * canonicalBrownianProcess u ω,
        fun ω ↦ canonicalBrownianProcess r ω ^ 2,
        fun ω ↦ canonicalBrownianProcess u ω ^ 2] :=
  IsPreBrownianReal.aeLinearIndep_six_extend BrownianReal.isPreBrownianReal_eval hr hru

/-- For all `s > 0`, `(X_s^2, X_s, 1)` of `canonicalBrownianProcess` is
`BrownianReal.canonicalLaw`-a.e. linearly independent. -/
theorem aeLinearIndep_three_canonicalBrownian {s : ℝ} (hs : 0 < s) :
    AELinearIndep BrownianReal.canonicalLaw
      ![fun ω ↦ canonicalBrownianProcess s ω ^ 2, canonicalBrownianProcess s, fun _ ↦ 1] :=
  IsPreBrownianReal.aeLinearIndep_three_extend BrownianReal.isPreBrownianReal_eval hs

/-- For all `0 < r < u`, `(X_r, X_u)` of `canonicalBrownianProcess` is
`BrownianReal.canonicalLaw`-a.e. linearly independent. -/
theorem aeLinearIndep_two_canonicalBrownian {r u : ℝ} (hr : 0 < r) (hru : r < u) :
    AELinearIndep BrownianReal.canonicalLaw
      ![canonicalBrownianProcess r, canonicalBrownianProcess u] :=
  IsPreBrownianReal.aeLinearIndep_two_extend BrownianReal.isPreBrownianReal_eval hr hru

/-- Joint non-vacuity witness for quadratic-regression harnesses: `canonicalBrownianProcess` under
`BrownianReal.canonicalLaw` simultaneously satisfies every hypothesis of
`harness_quadratic_regression_bounded`, with bounded regression coefficients
`(a t s, b t s, c t s) = (1, 0, t - s)` matching the `α = 0, β = 0` classification. -/
theorem canonicalBrownian_satisfies_quadReg :
    let X := canonicalBrownianProcess
    let P := BrownianReal.canonicalLaw
    let a : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let b : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let c : ℝ → ℝ → ℝ := fun t s ↦ t - s
    IsHarness X P ∧
    (∀ t : ℝ, 0 ≤ t → MemLp (X t) 2 P) ∧
    (∀ t : ℝ, 0 ≤ t → ∫ ω, X t ω ∂P = 0) ∧
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∫ ω, X s ω * X t ω ∂P = min s t) ∧
    (∀ s : ℝ, 0 < s → AELinearIndep P ![fun ω ↦ X s ω ^ 2, X s, fun _ ↦ 1]) ∧
    (∀ s t : ℝ, 0 < s → s < t → a t s ≠ 0) ∧
    (∀ s t : ℝ, 0 < s → s < t →
      P[fun ω ↦ X t ω ^ 2 | pastSigma X s] =ᵐ[P]
        fun ω ↦ a t s * X s ω ^ 2 + b t s * X s ω + c t s) ∧
    (∃ t > 0, Bornology.IsBounded ((fun s ↦ a t s) '' Set.Ioc 0 t)) ∧
    (∃ (β : ℝ) (α : ℝ), 0 ≤ α ∧ ∀ s t : ℝ, 0 < s → s < t →
      a t s = (1 + t * α) / (1 + s * α) ∧
      b t s = (t - s) * β / (1 + s * α) ∧
      c t s = (t - s) / (1 + s * α)) := by
  have hsq := isStandardQuadraticHarness_canonicalBrownian
  have hlin : ∀ s : ℝ, 0 < s → AELinearIndep BrownianReal.canonicalLaw
      ![fun ω ↦ canonicalBrownianProcess s ω ^ 2, canonicalBrownianProcess s, fun _ ↦ 1] :=
    fun _ hs ↦ aeLinearIndep_three_canonicalBrownian hs
  have ha_ne : ∀ s t : ℝ, 0 < s → s < t → (1 : ℝ) ≠ 0 := fun _ _ _ _ ↦ one_ne_zero
  have hreg : ∀ s t : ℝ, 0 < s → s < t →
      BrownianReal.canonicalLaw[fun ω ↦ canonicalBrownianProcess t ω ^ 2 |
        pastSigma canonicalBrownianProcess s] =ᵐ[BrownianReal.canonicalLaw]
        fun ω ↦ (1 : ℝ) * canonicalBrownianProcess s ω ^ 2 +
          (0 : ℝ) * canonicalBrownianProcess s ω + (t - s) :=
    fun _ _ hs hst ↦ IsPreBrownianReal.condExp_sq_pastSigma_extend
      BrownianReal.isPreBrownianReal_eval measurable_pi_apply hs.le hst.le
  have hbdd : ∃ t > (0 : ℝ), Bornology.IsBounded ((fun _ : ℝ ↦ (1 : ℝ)) '' Set.Ioc 0 t) :=
    ⟨1, zero_lt_one, (Bornology.isBounded_singleton (x := (1 : ℝ))).subset
      (Set.image_subset_iff.mpr fun _ _ ↦ rfl)⟩
  exact ⟨hsq.1, hsq.2.1, hsq.2.2.1, hsq.2.2.2.1, hlin, ha_ne, hreg, hbdd,
    harness_quadratic_regression_bounded hsq.1 hsq.2.1 hsq.2.2.1 hsq.2.2.2.1
      hlin ha_ne hreg hbdd⟩

end CanonicalBrownian

/-! ### 3. Boundary counterexample at `r = 0` -/

section ErrataCounterexamples

private lemma ae_eq_zero_iff_forall_boolCube {f : Bool × Bool × Bool → ℝ} :
    f =ᵐ[(8⁻¹ : ℝ≥0∞) • Measure.count] 0 ↔ ∀ ω, f ω = 0 := by
  refine ⟨fun hf ω ↦ ?_, fun h ↦ Eventually.of_forall h⟩
  by_contra hne
  have hmeas : ((8⁻¹ : ℝ≥0∞) • Measure.count : Measure (Bool × Bool × Bool)) {ω} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp hf)
  simp at hmeas

private lemma integral_boolCube (f : Bool × Bool × Bool → ℝ) :
    ∫ ω, f ω ∂((8⁻¹ : ℝ≥0∞) • Measure.count) = (8⁻¹ : ℝ) * ∑ ω : Bool × Bool × Bool, f ω := by
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat, integral_fintype]
  exacts [by simp, .of_finite]

/-- **Boundary counterexample at `r = 0`**: assuming the divided-difference harness regression
and `AELinearIndep` only on `0 < r < s < u` does not force the symmetric bilinear-weight
representation on `0 ≤ r < s < u`, because `X_0` can be an independent centered Rademacher
random variable. -/
theorem errata_tw_g_harnesik_r_eq_zero_false :
    let P : Measure (Bool × Bool × Bool) := (8⁻¹ : ℝ≥0∞) • Measure.count
    let X : ℝ → Bool × Bool × Bool → ℝ := fun t ω ↦
      if t = 0 then (if ω.1 then 1 else -1)
      else (if ω.2.1 then 1 else -1) + t * (if ω.2.2 then 1 else -1)
    let A : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let B : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    IsProbabilityMeasure P ∧
    (∀ t : ℝ, 0 ≤ t → Measurable (X t)) ∧
    (∀ t : ℝ, 0 ≤ t → Integrable (X t) P) ∧
    (∀ t : ℝ, 0 ≤ t → ∫ ω, X t ω ∂P = 0) ∧
    (∀ r s : ℝ, 0 < r → r < s → AELinearIndep P ![X r, X s]) ∧
    (∀ r s u : ℝ, 0 < r → r < s → s < u →
      P[fun ω ↦ (X s ω - X r ω) / (s - r) - (X u ω - X s ω) / (u - s) |
        pastFutureSigma X r u] =ᵐ[P] fun ω ↦ A r u * X r ω + B r u * X u ω) ∧
    (∀ u : ℝ, 0 < u → Bornology.IsBounded ((fun r ↦ A r u) '' Set.Ioc 0 u)) ∧
    ¬ ∃ (α ρ : ℝ), 0 ≤ α ∧ ρ ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ r s u : ℝ, 0 ≤ r → r < s → s < u →
        let b : ℝ → ℝ → ℝ := fun x y ↦ α * x * y + ρ * (x + y) + 1 - ρ
        P[X s | pastFutureSigma X r u] =ᵐ[P]
          fun ω ↦ ((u - s) * b s u / ((u - r) * b r u)) * X r ω +
            ((s - r) * b r s / ((u - r) * b r u)) * X u ω := by
  intro P X A B
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, smul_apply, smul_eq_mul, Measure.count_univ]; norm_num [Fintype.card_prod]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have hmeas : ∀ t : ℝ, 0 ≤ t → Measurable (X t) := fun _ _ ↦ .of_discrete
  have hint : ∀ t : ℝ, 0 ≤ t → Integrable (X t) P := fun _ _ ↦ .of_finite
  have hmean : ∀ t : ℝ, 0 ≤ t → ∫ ω, X t ω ∂P = 0 := fun t _ ↦ by
    dsimp [P, X]; rw [integral_boolCube]
    by_cases ht : t = 0
    · simp [ht, Fintype.sum_prod_type]; norm_num
    · simp [ht, Fintype.sum_prod_type]; ring
  have hlin : ∀ r s : ℝ, 0 < r → r < s → AELinearIndep P ![X r, X s] := by
    intro r s hr hrs c hc
    have hc_all := ae_eq_zero_iff_forall_boolCube.mp hc
    have h1 := hc_all (true, true, true)
    have h2 := hc_all (true, true, false)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, X, hr.ne', (hr.trans hrs).ne', ↓reduceIte,
      mul_one, Bool.false_eq_true] at h1 h2
    have hsum : c 0 + c 1 = 0 := by linarith
    have hrsum : r * c 0 + s * c 1 = 0 := by linarith
    have hdiff : (s - r) * c 1 = 0 := by
      calc (s - r) * c 1 = (r * c 0 + s * c 1) - r * (c 0 + c 1) := by ring
        _ = 0 := by rw [hrsum, hsum]; ring
    have hc1 : c 1 = 0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hrs.ne')
    have hc0 : c 0 = 0 := by linarith
    ext i; fin_cases i <;> simp [hc0, hc1]
  have hZ : ∀ r s u : ℝ, 0 < r → r < s → s < u →
      P[fun ω ↦ (X s ω - X r ω) / (s - r) - (X u ω - X s ω) / (u - s) |
        pastFutureSigma X r u] =ᵐ[P] fun ω ↦ A r u * X r ω + B r u * X u ω := by
    intro r s u hr hrs hsu
    have hzero : (fun ω ↦ (X s ω - X r ω) / (s - r) - (X u ω - X s ω) / (u - s)) = 0 := by
      ext ω
      simp only [X, hr.ne', (hr.trans hrs).ne', (hr.trans (hrs.trans hsu)).ne', ↓reduceIte,
        Pi.zero_apply]
      field_simp [(sub_pos.mpr hrs).ne', (sub_pos.mpr hsu).ne']; ring
    rw [hzero, condExp_zero]; simp [A, B]; rfl
  have hbdd : ∀ u : ℝ, 0 < u → Bornology.IsBounded ((fun r ↦ A r u) '' Set.Ioc 0 u) :=
    fun _ _ ↦ (Bornology.isBounded_singleton (x := (0 : ℝ))).subset
      (Set.image_subset_iff.mpr fun _ _ ↦ rfl)
  refine ⟨hP_prob, hmeas, hint, hmean, hlin, hZ, hbdd, ?_⟩
  rintro ⟨α, ρ, hα, ⟨hρ0, _⟩, hrep⟩
  have h012 := hrep 0 1 2 le_rfl zero_lt_one one_lt_two
  have hX1_eq : X 1 = fun ω ↦ 2 * X 2 ω - X 3 ω := by
    ext ω; simp only [X, one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte]; ring
  have hX1_meas : StronglyMeasurable[pastFutureSigma X 0 2] (X 1) := by
    rw [hX1_eq]
    exact (((measurable_eval_pastFutureSigma X (Or.inr le_rfl)).const_mul 2).sub
      (measurable_eval_pastFutureSigma X (Or.inr (by norm_num)))).stronglyMeasurable
  rw [condExp_of_stronglyMeasurable (pastFutureSigma_le hmeas (by norm_num)) hX1_meas
    (hint 1 zero_le_one)] at h012
  have hdiff_ae : (fun ω ↦ X 1 ω -
      (((2 - 1) * (α * 1 * 2 + ρ * (1 + 2) + 1 - ρ) /
        ((2 - 0) * (α * 0 * 2 + ρ * (0 + 2) + 1 - ρ))) * X 0 ω +
       ((1 - 0) * (α * 0 * 1 + ρ * (0 + 1) + 1 - ρ) /
        ((2 - 0) * (α * 0 * 2 + ρ * (0 + 2) + 1 - ρ))) * X 2 ω)) =ᵐ[P] 0 := by
    filter_upwards [h012] with ω hω; simpa [sub_eq_zero] using hω
  have hall := ae_eq_zero_iff_forall_boolCube.mp hdiff_ae
  have hT := hall (true, true, true)
  have hF := hall (false, true, true)
  simp only [X, one_ne_zero, ↓reduceIte, OfNat.ofNat_ne_zero, Bool.false_eq_true] at hT hF
  have ha0 : (2 - 1) * (α * 1 * 2 + ρ * (1 + 2) + 1 - ρ) /
      ((2 - 0) * (α * 0 * 2 + ρ * (0 + 2) + 1 - ρ)) = 0 := by linarith
  exact (div_pos (by linarith) (by linarith)).ne' ha0

end ErrataCounterexamples

end Papers.arxiv_2007_03082
