module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Xin Dong, "Boundary asymptotics of
   the relative Bergman kernel metric for curves", arXiv:2005.11826v3,
   https://arxiv.org/abs/2005.11826, DOI: https://doi.org/10.1007/s00526-022-02347-9. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HyperellipticPeriod.BergmanSubharmonic
public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.RemovableLelong
public import Papers.arxiv_2005_11826.Basic
public import Papers.arxiv_2005_11826.CuspI
public import Papers.arxiv_2005_11826.CuspIGenusTwo
public import Papers.arxiv_2005_11826.CuspII
public import Papers.arxiv_2005_11826.CuspIRotation
public import Papers.arxiv_2005_11826.Nodal

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import PaperLib.Data.EReal.ENNReal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Jacobian Asymptotics (Theorem 1.5), Lelong Numbers (Corollary 1.4), and Joint Witnesses

This module completes the formalization of Robert Xin Dong, *Boundary asymptotics of the
relative Bergman kernel metric for curves* (`arXiv:2005.11826v3`) by establishing:

- **Section 9 & Theorem 1.5**: the Jacobian Bergman kernel density
  `jacobianBergmanDensity Z = (det (Im Z))⁻¹` on the complex torus `Jac(X) = ℂ^g / (ℤ^g + Z ℤ^g)`,
  explicit identifications with `Matrix.jacobianBergmanDensity` and the reciprocal covolume of
  `Matrix.siegelLattice` (`jacobianBergmanDensity_eq_matrix`,
  `jacobianBergmanDensity_eq_inv_covolume`,
  `jacobianBergmanDensity_normalizedPeriodMatrix_eq_inv_covolume`), all three slit-free asymptotic
  branches (`jacobian_nodal_log_density_asymp`, `jacobian_cuspII_log_density_asymp`,
  `jacobian_cuspI_log_density_asymp`), the degeneration vs. non-degeneration limit contrast
  (`μ_λ → 0` for nodal and Cusp II vs. `μ_λ → μ_0` for Cusp I), the unified `theorem_1_5_jacobian`,
  and its genus-2 specialization.
- **Corollary 1.4**: subharmonicity on the punctured disc, continuous
  subharmonic extension across `λ = 0`, and vanishing Lelong number `lelongNumber = 0` at `λ = 0`
  for all three degenerating hyperelliptic families (`corollary_1_4_nodal`,
  `corollary_1_4_cuspII`, `corollary_1_4_cuspI`, and unified `corollary_1_4_lelong`), with no
  slit-plane hypothesis.
- **Unconditional joint-hypothesis non-vacuity witnesses**: `nonvacuity_genusTwo_witness`
  (`g = 2`, `a = outerRootsTwo 2 3`), `nonvacuity_genusThree_witness` (`g = 3`,
  `a = ![2, 3, 4, 5]`), and `nonvacuity_cuspI_negRealRoots_witness` (`g = 2`,
  `a = outerRootsTwo (-2) (-3)` with negative real branch points outside `Complex.slitPlane`).

All results are proved under standard Lean axioms.
-/

public section

open Complex Filter Matrix MeasureTheory Metric Set Topology
open scoped Asymptotics BigOperators ComplexConjugate ENNReal Matrix

namespace Papers.arxiv_2005_11826

noncomputable section

/-! ### 1. Jacobian Bergman kernel density and Theorem 1.5 -/

section JacobianTheorem15

/-- Bergman kernel density `(det (Im Z))⁻¹` on the Jacobian variety
`Jac(X) = ℂ^g / (ℤ^g + Z ℤ^g)` (`main.tex:1499, 1503`). -/
def jacobianBergmanDensity {g : ℕ} (Z : Matrix (Fin g) (Fin g) ℂ) : ℝ :=
  ((Z.map Complex.im).det)⁻¹

/-- Definitional formula for `jacobianBergmanDensity`. -/
@[simp, grind =]
theorem jacobianBergmanDensity_def {g : ℕ} (Z : Matrix (Fin g) (Fin g) ℂ) :
    jacobianBergmanDensity Z = ((Z.map Complex.im).det)⁻¹ := by rfl

/-- Strict positivity of `jacobianBergmanDensity Z` on the Siegel upper half-space. -/
theorem jacobianBergmanDensity_pos {g : ℕ} {Z : Matrix (Fin g) (Fin g) ℂ}
    (hZ : Z.IsSiegelUpperHalf) : 0 < jacobianBergmanDensity Z := by
  rw [jacobianBergmanDensity_def]
  exact inv_pos.mpr hZ.posDef_im.det_pos

/-- Identification of `jacobianBergmanDensity` with the canonical Siegel-space Jacobian Bergman
kernel density `Matrix.jacobianBergmanDensity`. -/
theorem jacobianBergmanDensity_eq_matrix {g : ℕ} (Z : Matrix.SiegelUpperHalfSpace (Fin g)) :
    jacobianBergmanDensity Z.val = Matrix.jacobianBergmanDensity Z := by
  rw [jacobianBergmanDensity_def, Matrix.jacobianBergmanDensity_def]

/-- Identification of `jacobianBergmanDensity` with the reciprocal covolume of the complex-torus
period lattice `Matrix.siegelLattice Z` in `ℂ^g`. -/
theorem jacobianBergmanDensity_eq_inv_covolume {g : ℕ} (Z : Matrix.SiegelUpperHalfSpace (Fin g)) :
    jacobianBergmanDensity Z.val =
      (ZLattice.covolume (Matrix.siegelLattice Z) MeasureTheory.volume)⁻¹ := by
  rw [jacobianBergmanDensity_eq_matrix, Matrix.jacobianBergmanDensity_eq_inv_covolume]

/-- Identification of `jacobianBergmanDensity (Hyperelliptic.normalizedPeriodMatrix c r)` with
both `Matrix.jacobianBergmanDensity` and the reciprocal covolume of `Matrix.siegelLattice` on the
canonical Siegel period matrix `Hyperelliptic.siegelNormalizedPeriodMatrix hc hr`. -/
theorem jacobianBergmanDensity_normalizedPeriodMatrix_eq_inv_covolume {g : ℕ} {c : ℂ}
    (hc : c ≠ 0) {r : Fin (2 * g + 1) → ℂ} (hr : Hyperelliptic.IsOrderedModuli r) :
    jacobianBergmanDensity (Hyperelliptic.normalizedPeriodMatrix c r) =
      Matrix.jacobianBergmanDensity (Hyperelliptic.siegelNormalizedPeriodMatrix hc hr) ∧
    jacobianBergmanDensity (Hyperelliptic.normalizedPeriodMatrix c r) =
      (ZLattice.covolume
        (Matrix.siegelLattice (Hyperelliptic.siegelNormalizedPeriodMatrix hc hr))
        MeasureTheory.volume)⁻¹ := by
  have hval : (Hyperelliptic.siegelNormalizedPeriodMatrix hc hr).val =
      Hyperelliptic.normalizedPeriodMatrix c r :=
    Matrix.SiegelUpperHalfSpace.val_ofIsSiegelUpperHalf _
  rw [← hval]
  exact ⟨jacobianBergmanDensity_eq_matrix _, jacobianBergmanDensity_eq_inv_covolume _⟩

/-- **Theorem 1.5 (nodal branch)**:
`log μ_λ = -log (-log ‖λ‖) + log (π / det (Im Z_0)) + O((log ‖λ‖)⁻¹)` as `λ → 0` (`λ ≠ 0`). -/
theorem jacobian_nodal_log_density_asymp {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsOuterRoots a) :
    (fun lam : ℂ ↦
      Real.log
          (jacobianBergmanDensity (Hyperelliptic.normalizedPeriodMatrix 1 (nodalRoots a lam))) -
        (-Real.log (-Real.log ‖lam‖) +
          Real.log (Real.pi /
            ((Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots a)).map Complex.im).det)))
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ (Real.log ‖lam‖)⁻¹ := by
  simpa only [jacobianBergmanDensity_def] using
    isBigO_nodal_log_inv_det_im_normalizedPeriodMatrix hg ha

/-- **Theorem 1.5 (Cusp II branch)**:
`log μ_λ = -log (-log ‖λ‖) + log (π / det (Im Z_0)) + O((log ‖λ‖)⁻¹)` as `λ → 0` (`λ ≠ 0`). -/
theorem jacobian_cuspII_log_density_asymp {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) :
    (fun lam : ℂ ↦
      Real.log
          (jacobianBergmanDensity (Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam))) -
        (-Real.log (-Real.log ‖lam‖) +
          Real.log (Real.pi /
            ((Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a)).map Complex.im).det)))
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ (Real.log ‖lam‖)⁻¹ := by
  simpa only [jacobianBergmanDensity_def] using
    cuspII_log_inv_det_im_periodMatrix_isBigO hg ha

/-- **Theorem 1.5 (Cusp I branch)**:
`log μ_λ = -log (det (Im Z_0)) + O(‖λ‖^(1/2))` as `λ → 0` (`λ ≠ 0`), for arbitrary
`IsCuspOuterRoots a` with no slit-plane restriction. -/
theorem jacobian_cuspI_log_density_asymp {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) :
    (fun lam : ℂ ↦
      Real.log (jacobianBergmanDensity (cuspIZRot a lam)) -
        (-Real.log ((cuspIZNormRot a).map Complex.im).det))
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
  simpa only [jacobianBergmanDensity_def] using
    cuspI_log_inv_det_im_periodMatrix_isBigO_uncond hg ha

private lemma tendsto_neg_log_norm_atTop :
    Tendsto (fun lam : ℂ ↦ -Real.log ‖lam‖) (𝓝[≠] (0 : ℂ)) atTop := by
  have hnorm0 : Tendsto (fun lam : ℂ ↦ ‖lam‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  have hnorm : Tendsto (fun lam : ℂ ↦ ‖lam‖) (𝓝[≠] (0 : ℂ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hnorm0
      (eventually_nhdsWithin_of_forall fun _ hlam ↦ norm_pos_iff.mpr hlam)
  exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hnorm)

private lemma tendsto_zero_of_log_asymp_neg_log {μ : ℂ → ℝ} {c : ℝ}
    (hpos : ∀ᶠ lam : ℂ in 𝓝[≠] (0 : ℂ), 0 < μ lam)
    (hasymp : (fun lam : ℂ ↦ Real.log (μ lam) - (-Real.log (-Real.log ‖lam‖) + c))
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ (Real.log ‖lam‖)⁻¹) :
    Tendsto μ (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  have hlog_bot : Tendsto (fun lam : ℂ ↦ Real.log ‖lam‖) (𝓝[≠] (0 : ℂ)) atBot :=
    (tendsto_neg_atTop_atBot.comp tendsto_neg_log_norm_atTop).congr fun _ ↦ neg_neg _
  have hinv0 : Tendsto (fun lam : ℂ ↦ (Real.log ‖lam‖)⁻¹) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
    tendsto_inv_atBot_zero.comp hlog_bot
  have hdiff0 : Tendsto (fun lam : ℂ ↦ Real.log (μ lam) - (-Real.log (-Real.log ‖lam‖) + c))
      (𝓝[≠] (0 : ℂ)) (𝓝 0) := hasymp.trans_tendsto hinv0
  have hlead_bot : Tendsto (fun lam : ℂ ↦ -Real.log (-Real.log ‖lam‖) + c)
      (𝓝[≠] (0 : ℂ)) atBot :=
    (tendsto_neg_atTop_atBot.comp
      (Real.tendsto_log_atTop.comp tendsto_neg_log_norm_atTop)).atBot_add
      tendsto_const_nhds
  have hlog_mu_bot : Tendsto (fun lam : ℂ ↦ Real.log (μ lam)) (𝓝[≠] (0 : ℂ)) atBot := by
    refine tendsto_atBot_mono' _ ?_ (hlead_bot.atBot_add (tendsto_const_nhds (x := (1 : ℝ))))
    filter_upwards [hdiff0.eventually (Iio_mem_nhds one_pos)] with lam hlt
    linarith
  have hexp : Tendsto (fun lam : ℂ ↦ Real.exp (Real.log (μ lam))) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlog_mu_bot
  exact hexp.congr' (hpos.mono fun _ h ↦ Real.exp_log h)

/-- Degeneration of the Jacobian Bergman density in the nodal family (`main.tex:328, 1506–1508`):
`μ_λ → 0` as `λ → 0` (`λ ≠ 0`). -/
theorem jacobian_nodal_density_tendsto_zero {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsOuterRoots a) :
    Tendsto
      (fun lam : ℂ ↦
        jacobianBergmanDensity (Hyperelliptic.normalizedPeriodMatrix 1 (nodalRoots a lam)))
      (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  have hpos : ∀ᶠ lam : ℂ in 𝓝[≠] (0 : ℂ),
      0 < jacobianBergmanDensity (Hyperelliptic.normalizedPeriodMatrix 1 (nodalRoots a lam)) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with lam hne hball
    rw [mem_ball_zero_iff] at hball
    exact jacobianBergmanDensity_pos (Hyperelliptic.isSiegelUpperHalf_normalizedPeriodMatrix
      one_ne_zero (isOrderedModuli_nodalRoots ha (norm_pos_iff.mpr hne) hball))
  exact tendsto_zero_of_log_asymp_neg_log hpos (jacobian_nodal_log_density_asymp hg ha)

/-- Degeneration of the Jacobian Bergman density in the Cusp II family
(`main.tex:328, 1506–1508`):
`μ_λ → 0` as `λ → 0` (`λ ≠ 0`). -/
theorem jacobian_cuspII_density_tendsto_zero {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) :
    Tendsto
      (fun lam : ℂ ↦
        jacobianBergmanDensity (Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam)))
      (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  have hpos : ∀ᶠ lam : ℂ in 𝓝[≠] (0 : ℂ),
      0 < jacobianBergmanDensity (Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam)) := by
    filter_upwards [eventually_cuspII_ordered hg ha] with lam ⟨_, _, _, hord⟩
    exact jacobianBergmanDensity_pos
      (Hyperelliptic.isSiegelUpperHalf_normalizedPeriodMatrix one_ne_zero hord)
  exact tendsto_zero_of_log_asymp_neg_log hpos (jacobian_cuspII_log_density_asymp hg ha)

/-- Non-degeneration of the Jacobian Bergman density in the Cusp I family
(`main.tex:327–328, 1517`):
`μ_λ → μ_0 = (det (Im Z_0))⁻¹` as `λ → 0` (`λ ≠ 0`), with no slit-plane restriction. -/
theorem jacobian_cuspI_density_tendsto {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) :
    Tendsto (fun lam : ℂ ↦ jacobianBergmanDensity (cuspIZRot a lam))
      (𝓝[≠] (0 : ℂ)) (𝓝 (jacobianBergmanDensity (cuspIZNormRot a))) := by
  have hrpow0 : Tendsto (fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have hnorm0 : Tendsto (fun lam : ℂ ↦ ‖lam‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
    simpa [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
      ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0).comp hnorm0
  have hlog_lim : Tendsto
      (fun lam : ℂ ↦ Real.log (jacobianBergmanDensity (cuspIZRot a lam)))
      (𝓝[≠] (0 : ℂ)) (𝓝 (-Real.log ((cuspIZNormRot a).map Complex.im).det)) := by
    have hdiff := (jacobian_cuspI_log_density_asymp hg ha).trans_tendsto hrpow0
    simpa using hdiff.add_const (-Real.log ((cuspIZNormRot a).map Complex.im).det)
  have hμ0_pos : 0 < jacobianBergmanDensity (cuspIZNormRot a) :=
    jacobianBergmanDensity_pos (isSiegelUpperHalf_cuspIZNormRot ha)
  have hexp := (Real.continuous_exp.tendsto _).comp hlog_lim
  rw [← Real.log_inv, ← jacobianBergmanDensity_def, Real.exp_log hμ0_pos] at hexp
  refine hexp.congr' ?_
  filter_upwards [isSiegelUpperHalf_cuspIZRot ha] with lam hZlam
  exact Real.exp_log (jacobianBergmanDensity_pos hZlam)

/-- **Unified Theorem 1.5 (`main.tex:305–319`)**:
all three slit-free Jacobian Bergman density asymptotic branches (`X-node`, `X-cuspII`, and
`X-cuspI`), together with the canonical `Matrix.jacobianBergmanDensity` and `ZLattice.covolume`
identifications for each limiting Jacobian `Z_0`. -/
theorem theorem_1_5_jacobian {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsOuterRoots a) :
    let Z₀_node := Hyperelliptic.siegelNormalizedPeriodMatrix one_ne_zero
      (isOrderedModuli_nodalNormRoots ha)
    let Z₀_cuspII := Hyperelliptic.siegelNormalizedPeriodMatrix one_ne_zero
      (isOrderedModuli_cuspNormRoots ha.toCuspOuterRoots)
    let Z₀_cuspI := Hyperelliptic.siegelNormalizedPeriodMatrix one_ne_zero
      (isOrderedModuli_cuspNormRoots (isCuspOuterRoots_cuspIRotatedRoots ha.toCuspOuterRoots))
    ((fun lam : ℂ ↦
        Real.log
            (jacobianBergmanDensity (Hyperelliptic.normalizedPeriodMatrix 1 (nodalRoots a lam))) -
          (-Real.log (-Real.log ‖lam‖) +
            Real.log (Real.pi /
              ((Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots a)).map Complex.im).det)))
        =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ (Real.log ‖lam‖)⁻¹) ∧
    ((fun lam : ℂ ↦
        Real.log
            (jacobianBergmanDensity (Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam))) -
          (-Real.log (-Real.log ‖lam‖) +
            Real.log (Real.pi /
              ((Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a)).map Complex.im).det)))
        =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ (Real.log ‖lam‖)⁻¹) ∧
    ((fun lam : ℂ ↦
        Real.log (jacobianBergmanDensity (cuspIZRot a lam)) -
          (-Real.log ((cuspIZNormRot a).map Complex.im).det))
        =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ)) ∧
    (jacobianBergmanDensity (Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots a)) =
        Matrix.jacobianBergmanDensity Z₀_node ∧
      jacobianBergmanDensity (Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots a)) =
        (ZLattice.covolume (Matrix.siegelLattice Z₀_node) MeasureTheory.volume)⁻¹) ∧
    (jacobianBergmanDensity (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a)) =
        Matrix.jacobianBergmanDensity Z₀_cuspII ∧
      jacobianBergmanDensity (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a)) =
        (ZLattice.covolume (Matrix.siegelLattice Z₀_cuspII) MeasureTheory.volume)⁻¹) ∧
    (jacobianBergmanDensity (cuspIZNormRot a) = Matrix.jacobianBergmanDensity Z₀_cuspI ∧
      jacobianBergmanDensity (cuspIZNormRot a) =
        (ZLattice.covolume (Matrix.siegelLattice Z₀_cuspI) MeasureTheory.volume)⁻¹) :=
  ⟨jacobian_nodal_log_density_asymp hg ha,
    jacobian_cuspII_log_density_asymp hg ha.toCuspOuterRoots,
    jacobian_cuspI_log_density_asymp hg ha.toCuspOuterRoots,
    jacobianBergmanDensity_normalizedPeriodMatrix_eq_inv_covolume one_ne_zero
      (isOrderedModuli_nodalNormRoots ha),
    jacobianBergmanDensity_normalizedPeriodMatrix_eq_inv_covolume one_ne_zero
      (isOrderedModuli_cuspNormRoots ha.toCuspOuterRoots),
    by simpa only [cuspIZNormRot_def] using
      jacobianBergmanDensity_normalizedPeriodMatrix_eq_inv_covolume one_ne_zero
        (isOrderedModuli_cuspNormRoots
          (isCuspOuterRoots_cuspIRotatedRoots ha.toCuspOuterRoots))⟩

/-- Genus-two specialization of Theorem 1.5 across all three families with no
slit-plane hypothesis, where `det (Im Z_0)` simplifies to the scalar `(Z_0 0 0).im`, together with
the canonical `Matrix.jacobianBergmanDensity` and `ZLattice.covolume` identifications for `Z_0`. -/
theorem theorem_1_5_jacobian_genusTwo {a b : ℂ} (ha : 1 < ‖a‖) (hab : ‖a‖ < ‖b‖) :
    let r_a := outerRootsTwo a b
    let hout := isOuterRoots_outerRootsTwo ha hab
    let Z₀_node := Hyperelliptic.siegelNormalizedPeriodMatrix one_ne_zero
      (isOrderedModuli_nodalNormRoots hout)
    let Z₀_cuspII := Hyperelliptic.siegelNormalizedPeriodMatrix one_ne_zero
      (isOrderedModuli_cuspNormRoots hout.toCuspOuterRoots)
    let Z₀_cuspI := Hyperelliptic.siegelNormalizedPeriodMatrix one_ne_zero
      (isOrderedModuli_cuspNormRoots (isCuspOuterRoots_cuspIRotatedRoots hout.toCuspOuterRoots))
    ((fun lam : ℂ ↦
        Real.log
            (jacobianBergmanDensity (Hyperelliptic.normalizedPeriodMatrix 1 (nodalRoots r_a lam))) -
          (-Real.log (-Real.log ‖lam‖) +
            Real.log (Real.pi /
              (Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots r_a) 0 0).im)))
        =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ (Real.log ‖lam‖)⁻¹) ∧
    ((fun lam : ℂ ↦
        Real.log
            (jacobianBergmanDensity
              (Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots r_a lam))) -
          (-Real.log (-Real.log ‖lam‖) +
            Real.log (Real.pi /
              (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots r_a) 0 0).im)))
        =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ (Real.log ‖lam‖)⁻¹) ∧
    ((fun lam : ℂ ↦
        Real.log (jacobianBergmanDensity (cuspIZRot r_a lam)) -
          (-Real.log (cuspIZNormRot r_a 0 0).im))
        =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ)) ∧
    (jacobianBergmanDensity (Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots r_a)) =
        Matrix.jacobianBergmanDensity Z₀_node ∧
      jacobianBergmanDensity (Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots r_a)) =
        (ZLattice.covolume (Matrix.siegelLattice Z₀_node) MeasureTheory.volume)⁻¹) ∧
    (jacobianBergmanDensity (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots r_a)) =
        Matrix.jacobianBergmanDensity Z₀_cuspII ∧
      jacobianBergmanDensity (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots r_a)) =
        (ZLattice.covolume (Matrix.siegelLattice Z₀_cuspII) MeasureTheory.volume)⁻¹) ∧
    (jacobianBergmanDensity (cuspIZNormRot r_a) = Matrix.jacobianBergmanDensity Z₀_cuspI ∧
      jacobianBergmanDensity (cuspIZNormRot r_a) =
        (ZLattice.covolume (Matrix.siegelLattice Z₀_cuspI) MeasureTheory.volume)⁻¹) := by
  intro r_a hout Z₀_node Z₀_cuspII Z₀_cuspI
  obtain ⟨hn, hc2, hc1, hbn, hbc2, hbc1⟩ := theorem_1_5_jacobian (g := 2) le_rfl hout
  refine ⟨?_, ?_, ?_, hbn, hbc2, hbc1⟩
  · rwa [show ((Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots r_a)).map Complex.im).det =
      (Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots r_a) 0 0).im from
        Matrix.det_fin_one _] at hn
  · rwa [show ((Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots r_a)).map Complex.im).det =
      (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots r_a) 0 0).im from
        Matrix.det_fin_one _] at hc2
  · rwa [show ((cuspIZNormRot r_a).map Complex.im).det = (cuspIZNormRot r_a 0 0).im from
      Matrix.det_fin_one _] at hc1

end JacobianTheorem15

/-! ### 2. Corollary 1.4: Subharmonic extension and zero Lelong number -/

section Corollary14Lelong

private lemma fin_cases_three {n : ℕ} (hn : 3 ≤ n) (k : Fin n) :
    k = ⟨0, by omega⟩ ∨ k = ⟨1, by omega⟩ ∨ k = ⟨2, by omega⟩ ∨
      ∃ k' : Fin (n - 3), k = ⟨k'.val + 3, by omega⟩ := by
  have hlt := k.isLt
  rcases eq_or_ne k.val 0 with h0 | h0
  · exact Or.inl (Fin.ext h0)
  · rcases eq_or_ne k.val 1 with h1 | h1
    · exact Or.inr (Or.inl (Fin.ext h1))
    · rcases eq_or_ne k.val 2 with h2 | h2
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h2)))
      · exact Or.inr (Or.inr (Or.inr ⟨⟨k.val - 3, by omega⟩, Fin.ext (by dsimp; omega)⟩))

private abbrev LelongExtensionProp (B : ℂ → ℝ) (B₀ R : ℝ) : Prop :=
  let ψ := fun lam : ℂ ↦ Real.log (B lam)
  let L := Real.log B₀
  ContinuousAt (Function.update ψ 0 L) 0 ∧
    Complex.IsPlurisubharmonicOn (fun lam ↦ (Function.update ψ 0 L lam : EReal))
      (Metric.ball 0 R) ∧
    Complex.lelongNumber (fun lam ↦ (ψ lam : EReal)) 0 = 0 ∧
    Complex.lelongNumber (fun lam ↦ (Function.update ψ 0 L lam : EReal)) 0 = 0

private lemma lelong_extension_of_punctured_tendsto {B : ℂ → ℝ} {B₀ R : ℝ}
    (hpsh_punct : Complex.IsPlurisubharmonicOn (fun lam ↦ (Real.log (B lam) : EReal))
      (Metric.ball 0 R \ {0}))
    (hB_tend : Tendsto B (𝓝[≠] (0 : ℂ)) (𝓝 B₀)) (hB₀_pos : 0 < B₀) :
    LelongExtensionProp B B₀ R := by
  dsimp only [LelongExtensionProp]
  have htend : Tendsto (fun lam : ℂ ↦ Real.log (B lam)) (𝓝[≠] (0 : ℂ)) (𝓝 (Real.log B₀)) :=
    (Real.continuousAt_log hB₀_pos.ne').tendsto.comp hB_tend
  obtain ⟨hcont, hpsh, hlelong_upd⟩ :=
    Complex.isPlurisubharmonicOn_ball_of_punctured_tendsto hpsh_punct htend
  exact ⟨hcont, hpsh, Complex.lelongNumber_coe_eq_zero_of_tendsto htend, hlelong_upd⟩

private lemma isPlurisubharmonicOn_nodal_punctured {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsOuterRoots a)
    {z : ℂ} (hz : z ≠ 0) (hz1 : z ^ 2 ≠ 1) (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k)
    {R : ℝ} (hR1 : R ≤ 1) (hRz : R ≤ ‖z‖ ^ 2) :
    Complex.IsPlurisubharmonicOn
      (fun lam : ℂ ↦ (Real.log (Hyperelliptic.bergmanKernelZ 1 (nodalRoots a lam) z) : EReal))
      (Metric.ball 0 R \ {0}) := by
  refine Hyperelliptic.isPlurisubharmonicOn_log_bergmanKernelZ (by omega : 1 ≤ g)
    (Metric.isOpen_ball.sdiff isClosed_singleton)
    (differentiableOn_const (1 : ℂ)) (fun _ _ ↦ one_ne_zero)
    (fun k ↦ ?_) (fun lam hlam ↦ ?_)
    (differentiableOn_const z) (fun _ _ ↦ hz) (fun lam hlam k ↦ ?_)
  · rcases fin_cases_three (by omega : 3 ≤ 2 * g + 1) k with h0 | rfl | rfl | ⟨k', rfl⟩
    · have hk0 : k = 0 := h0.trans (Fin.ext rfl)
      subst hk0; simp_rw [nodalRoots_zero]; fun_prop
    · simp_rw [nodalRoots_one (by omega : 1 ≤ g)]; fun_prop
    · simp_rw [nodalRoots_two (by omega : 1 ≤ g)]; fun_prop
    · simp_rw [nodalRoots_add_three]; fun_prop
  · have hlam_ne : lam ≠ 0 := hlam.2
    have hlam_ball : ‖lam‖ < R := by simpa [mem_ball_zero_iff] using hlam.1
    exact (isOrderedModuli_nodalRoots ha (norm_pos_iff.mpr hlam_ne)
      (hlam_ball.trans_le hR1)).injective
  · have hlam_ball : ‖lam‖ < R := by simpa [mem_ball_zero_iff] using hlam.1
    rcases fin_cases_three (by omega : 3 ≤ 2 * g + 1) k with h0 | rfl | rfl | ⟨k', rfl⟩
    · have hk0 : k = 0 := h0.trans (Fin.ext rfl)
      rw [hk0, nodalRoots_zero]; exact pow_ne_zero 2 hz
    · rw [nodalRoots_one (by omega)]
      intro heq
      have hnorm : ‖z ^ 2‖ = ‖lam‖ := congrArg norm heq
      rw [norm_pow] at hnorm
      linarith
    · rw [nodalRoots_two (by omega)]; exact hz1
    · rw [nodalRoots_add_three]; exact hza k'

/-- **Corollary 1.4 (nodal branch)**:
for `2 ≤ g`, `IsOuterRoots a`, `z ≠ 0`, `z² ≠ 1`, `z² ≠ a k`, and `0 < R ≤ min 1 ‖z‖²`, the
function `ψ(λ) = log B_λ(z)` extends continuously to a subharmonic function on `Metric.ball 0 R`
(containing `0`) with Lelong number `0` at `λ = 0`. -/
theorem corollary_1_4_nodal {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ} (ha : IsOuterRoots a)
    {z : ℂ} (hz : z ≠ 0) (hz1 : z ^ 2 ≠ 1) (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k)
    {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) (hRz : R ≤ ‖z‖ ^ 2) :
    let ψ := fun lam : ℂ ↦ Real.log (Hyperelliptic.bergmanKernelZ 1 (nodalRoots a lam) z)
    let L := Real.log (Hyperelliptic.bergmanKernelZ 1 (nodalNormRoots a) z)
    (0 : ℂ) ∈ Metric.ball 0 R ∧
      ContinuousAt (Function.update ψ 0 L) 0 ∧
      Complex.IsPlurisubharmonicOn
        (fun lam ↦ (Function.update ψ 0 L lam : EReal)) (Metric.ball 0 R) ∧
      Complex.lelongNumber (fun lam ↦ (ψ lam : EReal)) 0 = 0 ∧
      Complex.lelongNumber (fun lam ↦ (Function.update ψ 0 L lam : EReal)) 0 = 0 := by
  refine ⟨Metric.mem_ball_self hR0, lelong_extension_of_punctured_tendsto
    (isPlurisubharmonicOn_nodal_punctured hg ha hz hz1 hza hR1 hRz)
    (nodal_bergmanKernelZ_tendsto hg ha hz hz1 hza) ?_⟩
  refine Hyperelliptic.bergmanKernelZ_pos (by omega : 1 ≤ g - 1) one_ne_zero
    (isOrderedModuli_nodalNormRoots ha).injective hz ?_
  rw [evalPoly_nodalNormRoots]
  exact mul_ne_zero (sub_ne_zero.mpr hz1) ((outerPoly_ne_zero_iff a (z ^ 2)).mpr hza)

private lemma isPlurisubharmonicOn_cuspII_punctured {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a)
    {z : ℂ} (hz : z ≠ 0) (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k)
    {R : ℝ} (hR1 : R ≤ 1) (hRa : R ≤ ‖a ⟨0, by omega⟩‖) (hRz2 : R ≤ ‖z‖ ^ 2)
    (hRz : R ≤ ‖z‖) :
    Complex.IsPlurisubharmonicOn
      (fun lam : ℂ ↦ (Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIIRoots a lam) z) : EReal))
      (Metric.ball 0 R \ {0}) := by
  refine Hyperelliptic.isPlurisubharmonicOn_log_bergmanKernelZ (by omega : 1 ≤ g)
    (Metric.isOpen_ball.sdiff isClosed_singleton)
    (differentiableOn_const (1 : ℂ)) (fun _ _ ↦ one_ne_zero)
    (fun k ↦ ?_) (fun lam hlam ↦ ?_)
    (differentiableOn_const z) (fun _ _ ↦ hz) (fun lam hlam k ↦ ?_)
  · rcases fin_cases_three (by omega : 3 ≤ 2 * g + 1) k with h0 | rfl | rfl | ⟨k', rfl⟩
    · have hk0 : k = 0 := h0.trans (Fin.ext rfl)
      subst hk0; simp_rw [cuspIIRoots_zero]; fun_prop
    · simp_rw [cuspIIRoots_one (by omega : 1 ≤ g)]; fun_prop
    · simp_rw [cuspIIRoots_two (by omega : 1 ≤ g)]; fun_prop
    · simp_rw [cuspIIRoots_add_three]; fun_prop
  · have hlam_ne : lam ≠ 0 := hlam.2
    have hlam_ball : ‖lam‖ < R := by simpa [mem_ball_zero_iff] using hlam.1
    exact (isOrderedModuli_cuspIIRoots_of_first hg ha (norm_pos_iff.mpr hlam_ne)
      (hlam_ball.trans_le hR1) (hlam_ball.trans_le hRa)).injective
  · have hlam_ball : ‖lam‖ < R := by simpa [mem_ball_zero_iff] using hlam.1
    rcases fin_cases_three (by omega : 3 ≤ 2 * g + 1) k with h0 | rfl | rfl | ⟨k', rfl⟩
    · have hk0 : k = 0 := h0.trans (Fin.ext rfl)
      rw [hk0, cuspIIRoots_zero]; exact pow_ne_zero 2 hz
    · rw [cuspIIRoots_one (by omega)]
      intro heq
      have hnorm : ‖z ^ 2‖ = ‖lam ^ 2‖ := congrArg norm heq
      rw [norm_pow, norm_pow] at hnorm
      have hlt : ‖lam‖ < ‖z‖ := hlam_ball.trans_le hRz
      nlinarith [norm_nonneg lam]
    · rw [cuspIIRoots_two (by omega)]
      intro heq
      have hnorm : ‖z ^ 2‖ = ‖lam‖ := congrArg norm heq
      rw [norm_pow] at hnorm
      linarith
    · rw [cuspIIRoots_add_three]; exact hza k'

/-- **Corollary 1.4 (Cusp II branch)**:
for `2 ≤ g`, `IsCuspOuterRoots a`, `z ≠ 0`, `z² ≠ a k`, and `0 < R ≤ min {1, ‖a₀‖, ‖z‖², ‖z‖}`,
the function `ψ(λ) = log B_λ(z)` extends continuously to a subharmonic function on
`Metric.ball 0 R` (containing `0`) with Lelong number `0` at `λ = 0`. -/
theorem corollary_1_4_cuspII {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) {z : ℂ} (hz : z ≠ 0)
    (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k)
    {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) (hRa : R ≤ ‖a ⟨0, by omega⟩‖)
    (hRz2 : R ≤ ‖z‖ ^ 2) (hRz : R ≤ ‖z‖) :
    let ψ := fun lam : ℂ ↦ Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIIRoots a lam) z)
    let L := Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots a) z)
    (0 : ℂ) ∈ Metric.ball 0 R ∧
      ContinuousAt (Function.update ψ 0 L) 0 ∧
      Complex.IsPlurisubharmonicOn (fun lam ↦ (Function.update ψ 0 L lam : EReal))
        (Metric.ball 0 R) ∧
      Complex.lelongNumber (fun lam ↦ (ψ lam : EReal)) 0 = 0 ∧
      Complex.lelongNumber (fun lam ↦ (Function.update ψ 0 L lam : EReal)) 0 = 0 := by
  refine ⟨Metric.mem_ball_self hR0, lelong_extension_of_punctured_tendsto
    (isPlurisubharmonicOn_cuspII_punctured hg ha hz hza hR1 hRa hRz2 hRz)
    (cuspII_bergmanKernelZ_tendsto hg ha hz hza) ?_⟩
  refine Hyperelliptic.bergmanKernelZ_pos (by omega : 1 ≤ g - 1) one_ne_zero
    (isOrderedModuli_cuspNormRoots ha).injective hz ?_
  rw [evalPoly_cuspNormRoots]
  exact mul_ne_zero (pow_ne_zero 2 hz) ((outerPoly_ne_zero_iff a (z ^ 2)).mpr hza)

private lemma cuspIRoots_neg_eq_comp_swap {g : ℕ} (hg : 2 ≤ g)
    (a : Fin (2 * g - 2) → ℂ) (s : ℂ) :
    cuspIRoots a (-s) =
      cuspIRoots a s ∘ Equiv.swap (⟨0, by omega⟩ : Fin (2 * g + 1)) ⟨2, by omega⟩ := by
  ext k
  rcases fin_cases_three (by omega : 3 ≤ 2 * g + 1) k with h0 | rfl | rfl | ⟨k', rfl⟩
  · have hk0 : k = 0 := h0.trans (Fin.ext rfl)
    rw [hk0, Function.comp_apply,
      show (0 : Fin (2 * g + 1)) = ⟨0, by omega⟩ from Fin.ext rfl,
      Equiv.swap_apply_left, cuspIRoots_two (by omega),
      show (⟨0, by omega⟩ : Fin (2 * g + 1)) = 0 from Fin.ext rfl,
      cuspIRoots_zero, neg_neg]
  · have hne0 : (⟨1, by omega⟩ : Fin (2 * g + 1)) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
    have hne2 : (⟨1, by omega⟩ : Fin (2 * g + 1)) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hne0 hne2, cuspIRoots_one (by omega),
      cuspIRoots_one (by omega)]
  · rw [Function.comp_apply, Equiv.swap_apply_right, cuspIRoots_two (by omega),
      show (⟨0, by omega⟩ : Fin (2 * g + 1)) = 0 from Fin.ext rfl, cuspIRoots_zero]
  · have hne0 : (⟨k'.val + 3, by omega⟩ : Fin (2 * g + 1)) ≠ ⟨0, by omega⟩ := by
      simp [Fin.ext_iff]
    have hne2 : (⟨k'.val + 3, by omega⟩ : Fin (2 * g + 1)) ≠ ⟨2, by omega⟩ := by
      simp [Fin.ext_iff]
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hne0 hne2,
      cuspIRoots_add_three, cuspIRoots_add_three]

private lemma bergmanKernelZ_cuspIRoots_neg {g : ℕ} (hg : 2 ≤ g)
    (a : Fin (2 * g - 2) → ℂ) (s z : ℂ) :
    Hyperelliptic.bergmanKernelZ 1 (cuspIRoots a (-s)) z =
      Hyperelliptic.bergmanKernelZ 1 (cuspIRoots a s) z := by
  rw [Hyperelliptic.bergmanKernelZ_def, Hyperelliptic.bergmanKernelZ_def,
    cuspIRoots_neg_eq_comp_swap hg a s, Hyperelliptic.bergmanKernelX_comp_equiv]

private lemma mem_slitPlane_one_add_of_norm_lt_one {u : ℂ} (hu : ‖u‖ < 1) :
    1 + u ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : |u.re| ≤ ‖u‖ := Complex.abs_re_le_norm u
  have hu_ge : -1 < u.re := (abs_lt.mp (hre.trans_lt hu)).1
  rw [Complex.add_re, Complex.one_re]
  linarith

private lemma cuspIRoots_injective_of_sq_lt {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) {s : ℂ}
    (hs0 : s ≠ 0) (hsa : ‖s‖ ^ 2 < ‖a ⟨0, by omega⟩‖ ^ 2) :
    Function.Injective (cuspIRoots a s) := by
  have hsa_all : ∀ k : Fin (2 * g - 2), ‖s‖ < ‖a k‖ := fun k ↦ by
    have h0k : ‖a ⟨0, by omega⟩‖ ≤ ‖a k‖ :=
      ha.2.monotone (show (⟨0, by omega⟩ : Fin (2 * g - 2)) ≤ k from Nat.zero_le k.val)
    have hsq : ‖s‖ ^ 2 < ‖a k‖ ^ 2 := by
      nlinarith [norm_nonneg s, ha.1 ⟨0, by omega⟩]
    nlinarith [norm_nonneg s, ha.1 k]
  intro i j hij
  have hi_lt := i.isLt
  have hj_lt := j.isLt
  rcases eq_or_ne i.val 0 with hi0 | hi0
  · have hi : i = 0 := Fin.ext hi0
    rcases eq_or_ne j.val 0 with hj0 | hj0
    · exact Fin.ext (hi0.trans hj0.symm)
    · rcases eq_or_ne j.val 1 with hj1 | hj1
      · have hj : j = ⟨1, by omega⟩ := Fin.ext hj1
        rw [hi, hj, cuspIRoots_zero, cuspIRoots_one (by omega)] at hij
        exact absurd hij (neg_ne_zero.mpr hs0)
      · rcases eq_or_ne j.val 2 with hj2 | hj2
        · have hj : j = ⟨2, by omega⟩ := Fin.ext hj2
          rw [hi, hj, cuspIRoots_zero, cuspIRoots_two (by omega)] at hij
          exact absurd (show s = 0 by linear_combination -hij / 2) hs0
        · let j' : Fin (2 * g - 2) := ⟨j.val - 3, by omega⟩
          have hj : j = ⟨j'.val + 3, by omega⟩ := Fin.ext (by dsimp [j']; omega)
          rw [hi, cuspIRoots_zero, hj, cuspIRoots_add_three] at hij
          have hnorm := congrArg norm hij
          rw [norm_neg] at hnorm
          linarith [hsa_all j']
  · rcases eq_or_ne i.val 1 with hi1 | hi1
    · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
      rcases eq_or_ne j.val 0 with hj0 | hj0
      · have hj : j = 0 := Fin.ext hj0
        rw [hi, hj, cuspIRoots_one (by omega), cuspIRoots_zero] at hij
        exact absurd hij.symm (neg_ne_zero.mpr hs0)
      · rcases eq_or_ne j.val 1 with hj1 | hj1
        · exact Fin.ext (hi1.trans hj1.symm)
        · rcases eq_or_ne j.val 2 with hj2 | hj2
          · have hj : j = ⟨2, by omega⟩ := Fin.ext hj2
            rw [hi, hj, cuspIRoots_one (by omega), cuspIRoots_two (by omega)] at hij
            exact absurd hij.symm hs0
          · let j' : Fin (2 * g - 2) := ⟨j.val - 3, by omega⟩
            have hj : j = ⟨j'.val + 3, by omega⟩ := Fin.ext (by dsimp [j']; omega)
            rw [hi, cuspIRoots_one (by omega), hj, cuspIRoots_add_three] at hij
            exact absurd hij.symm (ha.ne_zero j')
    · rcases eq_or_ne i.val 2 with hi2 | hi2
      · have hi : i = ⟨2, by omega⟩ := Fin.ext hi2
        rcases eq_or_ne j.val 0 with hj0 | hj0
        · have hj : j = 0 := Fin.ext hj0
          rw [hi, hj, cuspIRoots_two (by omega), cuspIRoots_zero] at hij
          exact absurd (show s = 0 by linear_combination hij / 2) hs0
        · rcases eq_or_ne j.val 1 with hj1 | hj1
          · have hj : j = ⟨1, by omega⟩ := Fin.ext hj1
            rw [hi, hj, cuspIRoots_two (by omega), cuspIRoots_one (by omega)] at hij
            exact absurd hij hs0
          · rcases eq_or_ne j.val 2 with hj2 | hj2
            · exact Fin.ext (hi2.trans hj2.symm)
            · let j' : Fin (2 * g - 2) := ⟨j.val - 3, by omega⟩
              have hj : j = ⟨j'.val + 3, by omega⟩ := Fin.ext (by dsimp [j']; omega)
              rw [hi, cuspIRoots_two (by omega), hj, cuspIRoots_add_three] at hij
              have hnorm := congrArg norm hij
              linarith [hsa_all j']
      · let i' : Fin (2 * g - 2) := ⟨i.val - 3, by omega⟩
        have hi : i = ⟨i'.val + 3, by omega⟩ := Fin.ext (by dsimp [i']; omega)
        rcases eq_or_ne j.val 0 with hj0 | hj0
        · have hj : j = 0 := Fin.ext hj0
          rw [hi, cuspIRoots_add_three, hj, cuspIRoots_zero] at hij
          have hnorm := congrArg norm hij
          rw [norm_neg] at hnorm
          linarith [hsa_all i']
        · rcases eq_or_ne j.val 1 with hj1 | hj1
          · have hj : j = ⟨1, by omega⟩ := Fin.ext hj1
            rw [hi, cuspIRoots_add_three, hj, cuspIRoots_one (by omega)] at hij
            exact absurd hij (ha.ne_zero i')
          · rcases eq_or_ne j.val 2 with hj2 | hj2
            · have hj : j = ⟨2, by omega⟩ := Fin.ext hj2
              rw [hi, cuspIRoots_add_three, hj, cuspIRoots_two (by omega)] at hij
              have hnorm := congrArg norm hij
              linarith [hsa_all i']
            · let j' : Fin (2 * g - 2) := ⟨j.val - 3, by omega⟩
              have hj : j = ⟨j'.val + 3, by omega⟩ := Fin.ext (by dsimp [j']; omega)
              rw [hi, cuspIRoots_add_three, hj, cuspIRoots_add_three] at hij
              have hfin := congrArg Fin.val (ha.injective hij)
              dsimp [i', j'] at hfin
              exact Fin.ext (by omega)

private lemma circleMap_surj_sphere_loc {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    ∃ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), circleMap 0 1 θ = ζ := by
  have hnorm : ‖ζ‖ = 1 := by simpa using hζ
  have harg := Complex.arg_mem_Ioc ζ
  by_cases hpos : 0 < Complex.arg ζ
  · exact ⟨Complex.arg ζ, ⟨hpos, by linarith [harg.2, Real.pi_pos]⟩,
      by simpa [circleMap, hnorm] using Complex.norm_mul_exp_arg_mul_I ζ⟩
  · refine ⟨Complex.arg ζ + 2 * Real.pi, ⟨by linarith [harg.1, Real.pi_pos], by linarith⟩, ?_⟩
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simpa [hnorm] using Complex.norm_mul_exp_arg_mul_I ζ

private lemma integral_norm_sq_add_circleMap_loc (ζ₀ : ℂ) (ρ : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖ζ₀ + circleMap 0 1 θ * (ρ : ℂ)‖ ^ 2) =
      (2 * Real.pi) * (‖ζ₀‖ ^ 2 + ρ ^ 2) := by
  have hpt : ∀ θ : ℝ, ‖ζ₀ + circleMap 0 1 θ * (ρ : ℂ)‖ ^ 2 =
      (‖ζ₀‖ ^ 2 + ρ ^ 2) + (2 * ρ * ζ₀.re) * Real.cos θ + (2 * ρ * ζ₀.im) * Real.sin θ := by
    intro θ
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    have hre : (ζ₀ + circleMap 0 1 θ * (ρ : ℂ)).re = ζ₀.re + ρ * Real.cos θ := by
      simp [circleMap, Complex.exp_ofReal_mul_I_re]; ring
    have him : (ζ₀ + circleMap 0 1 θ * (ρ : ℂ)).im = ζ₀.im + ρ * Real.sin θ := by
      simp [circleMap, Complex.exp_ofReal_mul_I_im]; ring
    rw [hre, him]; nlinarith [Real.cos_sq_add_sin_sq θ]
  simp_rw [hpt]
  have hi2 : IntervalIntegrable (fun θ ↦ (2 * ρ * ζ₀.re) * Real.cos θ) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.const_mul _).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun θ ↦ (2 * ρ * ζ₀.im) * Real.sin θ) volume 0 (2 * Real.pi) :=
    (Real.continuous_sin.const_mul _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (intervalIntegrable_const.add hi2) hi3,
    intervalIntegral.integral_add intervalIntegrable_const hi2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos, integral_sin]
  simp [smul_eq_mul]

private lemma upperSemicontinuousOn_coe_add {w g : ℂ → ℝ} {S : Set ℂ}
    (hw : UpperSemicontinuousOn (fun ζ ↦ (w ζ : EReal)) S) (hg : ContinuousOn g S) :
    UpperSemicontinuousOn (fun ζ ↦ ((w ζ + g ζ : ℝ) : EReal)) S := by
  intro z hz y hy
  induction y using EReal.rec with
  | bot => exact absurd hy (not_lt_of_gt (EReal.bot_lt_coe _))
  | top => exact Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
  | coe r =>
    have hlt : w z + g z < r := EReal.coe_lt_coe_iff.1 hy
    set δ : ℝ := (r - (w z + g z)) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hw_ev : ∀ᶠ ζ in 𝓝[S] z, (w ζ : EReal) < ((w z + δ : ℝ) : EReal) :=
      hw z hz _ (EReal.coe_lt_coe_iff.2 (by linarith))
    have hg_ev : ∀ᶠ ζ in 𝓝[S] z, g ζ < g z + δ :=
      (hg z hz).eventually (Iio_mem_nhds (by linarith))
    filter_upwards [hw_ev, hg_ev] with ζ hwζ hgζ
    rw [EReal.coe_lt_coe_iff] at hwζ ⊢
    dsimp [δ] at hwζ hgζ; linarith

private lemma local_max_principle_unitDisc_real {w : ℂ → ℝ}
    (hw_usc : UpperSemicontinuousOn (fun ζ ↦ (w ζ : EReal)) (closedBall (0 : ℂ) 1))
    (hw_loc : ∀ ζ ∈ ball (0 : ℂ) 1, ∃ ρ > 0, closedBall ζ ρ ⊆ ball (0 : ℂ) 1 ∧
      Complex.IsPlurisubharmonicOn (fun η ↦ (w η : EReal)) (closedBall ζ ρ))
    (hw_sph : ∀ ζ ∈ sphere (0 : ℂ) 1, w ζ ≤ 0) :
    ∀ ζ ∈ closedBall (0 : ℂ) 1, w ζ ≤ 0 := by
  have hle_eps : ∀ ε : ℝ, 0 < ε → ∀ ζ ∈ closedBall (0 : ℂ) 1, w ζ ≤ ε := by
    intro ε hε
    let F : ℂ → ℝ := fun ζ ↦ w ζ + ε * ‖ζ‖ ^ 2
    have hF_usc : UpperSemicontinuousOn (fun ζ ↦ (F ζ : EReal)) (closedBall 0 1) :=
      upperSemicontinuousOn_coe_add hw_usc
        (by fun_prop : Continuous fun ζ : ℂ ↦ ε * ‖ζ‖ ^ 2).continuousOn
    obtain ⟨ζ₀, hζ₀_cb, hζ₀_max⟩ :=
      hF_usc.exists_isMaxOn (nonempty_closedBall.2 zero_le_one) (isCompact_closedBall 0 1)
    have hF_max : ∀ ζ ∈ closedBall (0 : ℂ) 1, F ζ ≤ F ζ₀ := fun ζ hζ ↦
      EReal.coe_le_coe_iff.1 (isMaxOn_iff.1 hζ₀_max ζ hζ)
    have hζ₀_not_ball : ζ₀ ∉ ball (0 : ℂ) 1 := fun hζ₀_b ↦ by
      obtain ⟨ρ, hρ, hcb_ρ, hw_ρ⟩ := hw_loc ζ₀ hζ₀_b
      have hD : (fun ξ : ℂ ↦ ζ₀ + ξ • (ρ : ℂ)) '' closedBall (0 : ℂ) 1 ⊆ closedBall ζ₀ ρ := by
        rintro _ ⟨ξ, hξ, rfl⟩
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, smul_eq_mul, norm_mul,
          Complex.norm_of_nonneg hρ.le]
        exact mul_le_of_le_one_left hρ.le (mem_closedBall_zero_iff.1 hξ)
      let m : ℝ := F ζ₀
      have hpt : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
          w (ζ₀ + circleMap 0 1 θ • (ρ : ℂ)) ≤
            m - ε * ‖ζ₀ + circleMap 0 1 θ * (ρ : ℂ)‖ ^ 2 := fun θ _ ↦ by
        have hmem : ζ₀ + circleMap 0 1 θ • (ρ : ℂ) ∈ closedBall (0 : ℂ) 1 :=
          ball_subset_closedBall (hcb_ρ (hD (mem_image_of_mem _
            (sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ)))))
        have hle := hF_max _ hmem
        dsimp only [F, m, smul_eq_mul] at hle ⊢
        linarith
      have hdef := hw_ρ.deficit_lintegral_le (mem_closedBall_self hρ.le) hD (M := m)
        fun θ hθ ↦ EReal.coe_le_coe_iff.2 ((hpt θ hθ).trans
          (by nlinarith [sq_nonneg ‖ζ₀ + circleMap 0 1 θ * (ρ : ℂ)‖]))
      have hlint_eq : (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (ε * ‖ζ₀ + circleMap 0 1 θ * (ρ : ℂ)‖ ^ 2)) =
          ENNReal.ofReal ((2 * Real.pi) * (ε * (‖ζ₀‖ ^ 2 + ρ ^ 2))) := by
        rw [← ofReal_integral_eq_lintegral_ofReal ((by fun_prop : Continuous fun θ : ℝ ↦
              ε * ‖ζ₀ + circleMap 0 1 θ * (ρ : ℂ)‖ ^ 2).intervalIntegrable 0 (2 * Real.pi)).1
            (ae_restrict_of_forall_mem measurableSet_Ioc fun θ _ ↦ by positivity),
          ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
          intervalIntegral.integral_const_mul, integral_norm_sq_add_circleMap_loc]
        congr 1; ring
      have hchain : ENNReal.ofReal (ε * (‖ζ₀‖ ^ 2 + ρ ^ 2)) ≤ ENNReal.ofReal (ε * ‖ζ₀‖ ^ 2) :=
        calc ENNReal.ofReal (ε * (‖ζ₀‖ ^ 2 + ρ ^ 2))
            = (ENNReal.ofReal (2 * Real.pi))⁻¹ * ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
                  ENNReal.ofReal (ε * ‖ζ₀ + circleMap 0 1 θ * (ρ : ℂ)‖ ^ 2) := by
              rw [hlint_eq, ENNReal.ofReal_mul Real.two_pi_pos.le, ← mul_assoc,
                ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne'
                  ENNReal.ofReal_ne_top, one_mul]
          _ ≤ (ENNReal.ofReal (2 * Real.pi))⁻¹ * ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
                  ((m : EReal) - (w (ζ₀ + circleMap 0 1 θ • (ρ : ℂ)) : EReal)).toENNReal :=
              mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioc fun θ hθ ↦ by
                rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
                exact ENNReal.ofReal_le_ofReal (by linarith [hpt θ hθ])) zero_le
          _ ≤ ((m : EReal) - (w ζ₀ : EReal)).toENNReal := hdef
          _ = ENNReal.ofReal (ε * ‖ζ₀‖ ^ 2) := by
              rw [← EReal.coe_sub, EReal.real_coe_toENNReal]; congr 1; dsimp [m, F]; ring
      nlinarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hchain, sq_pos_of_pos hρ]
    have hζ₀_sph : ζ₀ ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2
      (le_antisymm (mem_closedBall_zero_iff.1 hζ₀_cb) (not_lt.1 (by simpa using hζ₀_not_ball)))
    have hF_le_eps : F ζ₀ ≤ ε := by
      dsimp only [F]
      rw [mem_sphere_zero_iff_norm.1 hζ₀_sph, one_pow, mul_one]
      linarith [hw_sph ζ₀ hζ₀_sph]
    intro ζ hζ
    have hnn : 0 ≤ ε * ‖ζ‖ ^ 2 := by positivity
    linarith [hF_max ζ hζ]
  intro ζ hζ
  by_contra! hpos
  linarith [hle_eps (w ζ / 2) (half_pos hpos) ζ hζ]

private lemma exists_planarPoissonExtension_unitDisc_loc {g : ℂ → ℝ}
    (hg : ContinuousOn g (sphere (0 : ℂ) 1)) :
    ∃ P : ℂ → ℝ, ContinuousOn P (closedBall 0 1) ∧ ContDiffOn ℝ 2 P (ball 0 1) ∧
      (∀ w ∈ ball (0 : ℂ) 1, TauCeti.leviForm P w = 0) ∧
      (∀ ζ ∈ sphere (0 : ℂ) 1, P ζ = g ζ) ∧ P 0 = Real.circleAverage g 0 1 := by
  classical
  have hg_abs : ContinuousOn g (sphere 0 |(1 : ℝ)|) := by simpa using hg
  let P : ℂ → ℝ := (ball (0 : ℂ) 1).piecewise (TauCeti.planarPoissonIntegral g 0 1) g
  have hPb : ∀ ζ ∈ ball (0 : ℂ) 1, P ζ = TauCeti.planarPoissonIntegral g 0 1 ζ :=
    fun ζ hζ ↦ piecewise_eq_of_mem _ _ _ hζ
  have hPs : ∀ ζ ∈ sphere (0 : ℂ) 1, P ζ = g ζ := fun ζ hζ ↦ piecewise_eq_of_notMem _ _ _ (by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hζ]; exact lt_irrefl 1)
  have hhar := TauCeti.harmonicOnNhd_planarPoissonIntegral hg_abs.circleIntegrable'
  have hgc : CircleIntegrable (fun ζ ↦ (g ζ : ℂ)) 0 1 := by
    have hgi := hg_abs.circleIntegrable'
    simp only [CircleIntegrable, intervalIntegrable_iff] at hgi ⊢
    exact Complex.ofRealCLM.integrable_comp hgi
  have hF := analyticOnNhd_circleAverage_herglotzRieszKernel_smul hgc
  have hcompl : ∀ w ∈ ball (0 : ℂ) 1, w ∈ (sphere (0 : ℂ) |(1 : ℝ)|)ᶜ := fun w hw ↦ by
    simp only [mem_compl_iff, mem_sphere_zero_iff_norm, abs_one]
    exact (mem_ball_zero_iff.1 hw).ne
  have heq_ball : ∀ w ∈ ball (0 : ℂ) 1, P =ᶠ[𝓝 w] TauCeti.planarPoissonIntegral g 0 1 :=
    fun w hw ↦ Filter.mem_of_superset (isOpen_ball.mem_nhds hw) fun y hy ↦ hPb y hy
  refine ⟨P, ?_, fun w hw ↦
      ((hhar w (hcompl w hw)).1.congr_of_eventuallyEq (heq_ball w hw)).contDiffWithinAt,
    ?_, hPs, ?_⟩
  · intro ζ hζ
    by_cases hζb : ζ ∈ ball (0 : ℂ) 1
    · exact ((hhar ζ (hcompl ζ hζb)).1.continuousAt.congr (heq_ball ζ hζb).symm).continuousWithinAt
    · have hζs : ζ ∈ sphere (0 : ℂ) 1 :=
        mem_sphere_zero_iff_norm.2 (le_antisymm (by simpa using hζ) (by simpa using hζb))
      rw [ContinuousWithinAt, hPs ζ hζs, ← ball_union_sphere, nhdsWithin_union]
      have ht := TauCeti.tendsto_planarPoissonIntegral hg_abs (by simpa using hζs)
      simp only [abs_one] at ht
      exact (ht.congr' (eventually_nhdsWithin_iff.2
        (Eventually.of_forall fun w hw ↦ (hPb w hw).symm))).sup
        ((hg ζ hζs).tendsto.congr' (eventually_nhdsWithin_iff.2
          (Eventually.of_forall fun w hw ↦ (hPs w hw).symm)))
  · intro w hw
    have heq2 : TauCeti.planarPoissonIntegral g 0 1 =ᶠ[𝓝 w]
        fun z ↦ (Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 z ζ • (g ζ : ℂ)) 0 1).re := by
      filter_upwards [isClosed_sphere.isOpen_compl.mem_nhds (hcompl w hw)] with z hz
      rw [TauCeti.planarPoissonIntegral_def, poissonKernel_eq_re_herglotzRieszKernel]
      exact (re_circleAverage_herglotzRieszKernel_smul hg_abs.circleIntegrable' hz).symm
    rw [TauCeti.leviForm_congr_of_eventuallyEq ((heq_ball w hw).trans heq2)]
    exact TauCeti.leviForm_re_eq_zero (hF w (hcompl w hw)).contDiffAt
  · rw [hPb 0 (mem_ball_self zero_lt_one), TauCeti.planarPoissonIntegral_def]
    exact Real.circleAverage_congr_sphere fun ζ hζ ↦ by
      simp [poissonKernel_def, show ‖ζ‖ = 1 by simpa using hζ]

private lemma le_circleAverage_of_locally_psh_unitDisc_real {g : ℂ → ℝ}
    (hg_usc : UpperSemicontinuousOn (fun ζ ↦ (g ζ : EReal)) (closedBall (0 : ℂ) 1))
    (hg_loc : ∀ ζ ∈ ball (0 : ℂ) 1, ∃ ρ > 0, closedBall ζ ρ ⊆ ball (0 : ℂ) 1 ∧
      Complex.IsPlurisubharmonicOn (fun η ↦ (g η : EReal)) (closedBall ζ ρ))
    {h : ℂ → ℝ} (hh_cont : ContinuousOn h (sphere (0 : ℂ) 1))
    (hgh : ∀ ζ ∈ sphere (0 : ℂ) 1, g ζ ≤ h ζ) :
    g 0 ≤ Real.circleAverage h 0 1 := by
  obtain ⟨P, hP_cont, hP_c2, hP_levi, hP_sph, hP0⟩ :=
    exists_planarPoissonExtension_unitDisc_loc hh_cont
  have hnegP_psh : Complex.IsPlurisubharmonicOn (fun ζ : ℂ ↦ ((-P ζ : ℝ) : EReal)) (ball 0 1) := by
    refine (Complex.isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_ball
      hP_c2.neg).2 fun w hw v ↦ ?_
    change 0 ≤ (TauCeti.leviForm (-P) w v v).re
    rw [TauCeti.leviForm_neg, hP_levi w hw]; simp
  have hw_usc : UpperSemicontinuousOn (fun ζ ↦ ((g ζ - P ζ : ℝ) : EReal)) (closedBall 0 1) := by
    simpa only [sub_eq_add_neg] using upperSemicontinuousOn_coe_add hg_usc hP_cont.fun_neg
  have hw0 := local_max_principle_unitDisc_real hw_usc
    (fun ζ hζ ↦ by
      obtain ⟨ρ, hρ, hcb, hgρ⟩ := hg_loc ζ hζ
      refine ⟨ρ, hρ, hcb, ?_⟩
      exact (hgρ.add (hnegP_psh.mono hcb)).congr fun η _ ↦ by simp [sub_eq_add_neg])
    (fun ζ hζ ↦ by rw [hP_sph ζ hζ]; linarith [hgh ζ hζ])
    0 (mem_closedBall_self zero_le_one)
  linarith

private lemma exists_lipschitz_approx_on_sphere_real {g : ℂ → ℝ}
    (hg_usc : UpperSemicontinuousOn (fun ζ ↦ (g ζ : EReal)) (closedBall (0 : ℂ) 1))
    {M : ℝ} (hM : ∀ ζ ∈ sphere (0 : ℂ) 1, g ζ ≤ M) :
    ∃ h : ℕ → ℂ → ℝ,
      (∀ n, Continuous (h n)) ∧
      (∀ n, ∀ ζ ∈ sphere (0 : ℂ) 1, g ζ ≤ h n ζ) ∧
      (∀ n ζ, h n ζ ≤ M) ∧
      (∀ n ζ, h (n + 1) ζ ≤ h n ζ) ∧
      (∀ ζ ∈ sphere (0 : ℂ) 1, Tendsto (fun n : ℕ ↦ h n ζ) atTop (𝓝 (g ζ))) := by
  classical
  let f : ℕ → ℂ → ℝ := fun n w ↦ max (M - (n : ℝ)) (g w)
  have hf_le_M : ∀ n, ∀ w ∈ sphere (0 : ℂ) 1, f n w ≤ M := fun n w hw ↦
    max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (hM w hw)
  have hg_le_f : ∀ n, ∀ w : ℂ, g w ≤ f n w := fun n w ↦ le_max_right _ _
  have hf_anti : ∀ n w, f (n + 1) w ≤ f n w := fun n w ↦
    max_le_max_right _ (by push_cast; linarith)
  let S : ℕ → ℂ → Set ℝ :=
    fun n ζ ↦ (fun w : ℂ ↦ f n w - (n : ℝ) * dist ζ w) '' sphere (0 : ℂ) 1
  have hS_ne : ∀ n ζ, (S n ζ).Nonempty := fun n ζ ↦ ⟨_, ⟨(1 : ℂ), by simp, rfl⟩⟩
  have hS_ub : ∀ n ζ, ∀ x ∈ S n ζ, x ≤ M := fun n ζ _ ⟨w, hw, hr⟩ ↦ by
    rw [← hr]; linarith [hf_le_M n w hw, mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
      (dist_nonneg (x := ζ) (y := w))]
  let h : ℕ → ℂ → ℝ := fun n ζ ↦ sSup (S n ζ)
  have hlip : ∀ n ζ₁ ζ₂, h n ζ₁ ≤ h n ζ₂ + (n : ℝ) * dist ζ₁ ζ₂ := fun n ζ₁ ζ₂ ↦
    csSup_le (hS_ne n ζ₁) fun _ ⟨w, hw, hr⟩ ↦ by
      rw [← hr]
      have hle_sup := le_csSup ⟨M, hS_ub n ζ₂⟩ (show f n w - (n : ℝ) * dist ζ₂ w ∈ S n ζ₂ from
        ⟨w, hw, rfl⟩)
      have htri : dist ζ₂ w ≤ dist ζ₁ ζ₂ + dist ζ₁ w := by
        simpa [dist_comm ζ₂ ζ₁] using dist_triangle ζ₂ ζ₁ w
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hh_ge_g : ∀ n, ∀ ζ ∈ sphere (0 : ℂ) 1, g ζ ≤ h n ζ := fun n ζ hζ ↦
    (hg_le_f n ζ).trans (by simpa [dist_self] using le_csSup ⟨M, hS_ub n ζ⟩ ⟨ζ, hζ, rfl⟩)
  have hh_anti : ∀ n ζ, h (n + 1) ζ ≤ h n ζ := fun n ζ ↦
    csSup_le (hS_ne (n + 1) ζ) fun _ ⟨w, hw, hr⟩ ↦ by
      rw [← hr]
      have hle_sup := le_csSup ⟨M, hS_ub n ζ⟩ (show f n w - (n : ℝ) * dist ζ w ∈ S n ζ from
        ⟨w, hw, rfl⟩)
      have h2 : (n : ℝ) * dist ζ w ≤ ((n + 1 : ℕ) : ℝ) * dist ζ w :=
        mul_le_mul_of_nonneg_right (by push_cast; linarith) dist_nonneg
      linarith [hf_anti n w]
  refine ⟨h, fun n ↦ (LipschitzWith.of_dist_le_mul (K := (n : NNReal)) fun ζ₁ ζ₂ ↦ by
      rw [Real.dist_eq, abs_le, NNReal.coe_natCast]
      have h21 : h n ζ₂ ≤ h n ζ₁ + (n : ℝ) * dist ζ₁ ζ₂ := by
        simpa [dist_comm ζ₂ ζ₁] using hlip n ζ₂ ζ₁
      exact ⟨by linarith, by linarith [hlip n ζ₁ ζ₂]⟩).continuous,
    hh_ge_g, fun n ζ ↦ csSup_le (hS_ne n ζ) (hS_ub n ζ), hh_anti, fun ζ hζ ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let t : ℝ := g ζ + ε / 2
  have hgt : (g ζ : EReal) < (t : EReal) := EReal.coe_lt_coe_iff.2 (by dsimp [t]; linarith)
  obtain ⟨δ, hδ_pos, hδ_lt⟩ :=
    Metric.mem_nhdsWithin_iff.1 (hg_usc ζ (sphere_subset_closedBall hζ) (t : EReal) hgt)
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (M - t)
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge ((M - t) / δ)
  let N : ℕ := max n₁ n₂
  have hn_le1 : M - (N : ℝ) ≤ t := by
    have : (n₁ : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 (le_max_left n₁ n₂); linarith
  have hn_le2 : M - (N : ℝ) * δ ≤ t := by
    linarith [(div_le_iff₀ hδ_pos).1 (hn₂.trans (Nat.cast_le.2 (le_max_right n₁ n₂)))]
  have hN_le : h N ζ ≤ t := csSup_le (hS_ne N ζ) fun _ ⟨w, hw, hr⟩ ↦ by
    rw [← hr]
    by_cases hdw : dist ζ w < δ
    · have hgw_lt : (g w : EReal) < (t : EReal) :=
        hδ_lt ⟨by simpa [mem_ball, dist_comm] using hdw, sphere_subset_closedBall hw⟩
      have hfw_le : f N w ≤ t := max_le hn_le1 (EReal.coe_lt_coe_iff.1 hgw_lt).le
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (dist_nonneg (x := ζ) (y := w))]
    · push Not at hdw
      linarith [hf_le_M N w hw, mul_le_mul_of_nonneg_left hdw (Nat.cast_nonneg (α := ℝ) N)]
  refine ⟨N, fun n hn ↦ ?_⟩
  have hanti_n : h n ζ ≤ h N ζ :=
    (antitone_nat_of_succ_le (f := fun k ↦ h k ζ) fun k ↦ hh_anti k ζ) hn
  rw [Real.dist_eq, abs_lt]
  dsimp [t] at hN_le
  exact ⟨by linarith [hh_ge_g n ζ hζ], by linarith⟩

private lemma isPlurisubharmonicOn_of_locally_real {u : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hloc : ∀ z ∈ U, ∃ W : Set ℂ, IsOpen W ∧ z ∈ W ∧ W ⊆ U ∧
      Complex.IsPlurisubharmonicOn (fun w ↦ (u w : EReal)) W) :
    Complex.IsPlurisubharmonicOn (fun w ↦ (u w : EReal)) U := by
  have husc : UpperSemicontinuousOn (fun w ↦ (u w : EReal)) U := fun z hz y hy ↦ by
    obtain ⟨W, hW_open, hzW, _, huW⟩ := hloc z hz
    have hW_ev := huW.upperSemicontinuousOn z hzW y hy
    rw [nhdsWithin_eq_nhds.2 (hW_open.mem_nhds hzW)] at hW_ev
    rwa [nhdsWithin_eq_nhds.2 (hU.mem_nhds hz)]
  refine ⟨fun _ _ ↦ EReal.coe_lt_top _, husc, fun z _ v hD M hM ↦ ?_⟩
  let g : ℂ → ℝ := fun ζ ↦ u (z + ζ • v)
  have hg_usc : UpperSemicontinuousOn (fun ζ ↦ (g ζ : EReal)) (closedBall (0 : ℂ) 1) :=
    husc.comp (by fun_prop : Continuous fun ζ : ℂ ↦ z + ζ • v).continuousOn
      fun ζ hζ ↦ hD (mem_image_of_mem _ hζ)
  have hg_loc : ∀ ζ ∈ ball (0 : ℂ) 1, ∃ ρ > 0, closedBall ζ ρ ⊆ ball (0 : ℂ) 1 ∧
      Complex.IsPlurisubharmonicOn (fun η ↦ (g η : EReal)) (closedBall ζ ρ) := fun ζ hζ ↦ by
    obtain ⟨W, hW_open, hzW, _, huW⟩ :=
      hloc (z + ζ • v) (hD (mem_image_of_mem _ (ball_subset_closedBall hζ)))
    let L : ℂ →L[ℂ] ℂ := (ContinuousLinearMap.id ℂ ℂ).smulRight v
    have hpull : Complex.IsPlurisubharmonicOn (fun η ↦ (g η : EReal)) {w : ℂ | L w + z ∈ W} := by
      have h1 := huW.comp_continuousLinearMap_add_const L z
      rwa [show (fun w : ℂ ↦ (u (L w + z) : EReal)) = fun η ↦ (g η : EReal) from
        funext fun w ↦ by simp [L, g, add_comm]] at h1
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1
      ((hW_open.preimage (L.continuous.add continuous_const)).inter isOpen_ball)
      ζ ⟨by simpa [L, add_comm] using hzW, hζ⟩
    exact ⟨r / 2, half_pos hr_pos,
      (closedBall_subset_ball (half_lt_self hr_pos)).trans (hr_sub.trans inter_subset_right),
      hpull.mono ((closedBall_subset_ball (half_lt_self hr_pos)).trans
        (hr_sub.trans inter_subset_left))⟩
  obtain ⟨h, hh_cont, hh_ge_g, hh_le_M, hh_anti, hh_tend⟩ :=
    exists_lipschitz_approx_on_sphere_real hg_usc fun ζ hζ ↦ by
      obtain ⟨θ, hθ, rfl⟩ := circleMap_surj_sphere_loc hζ
      exact EReal.coe_le_coe_iff.1 (hM θ hθ)
  have hstep : ∀ n : ℕ, (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (M - h n (circleMap 0 1 θ))) ≤
      ((M : EReal) - (g 0 : EReal)).toENNReal := fun n ↦ by
    have havg := le_circleAverage_of_locally_psh_unitDisc_real hg_usc hg_loc
      (hh_cont n).continuousOn (hh_ge_g n)
    have hγ_cont : Continuous fun θ : ℝ ↦ h n (circleMap 0 1 θ) := (hh_cont n).comp (by fun_prop)
    have hint : IntegrableOn (fun θ ↦ M - h n (circleMap 0 1 θ)) (Ioc 0 (2 * Real.pi)) :=
      ((continuous_const.sub hγ_cont).intervalIntegrable 0 (2 * Real.pi)).1
    have hlint : (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (M - h n (circleMap 0 1 θ))) =
        ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * Real.pi), (M - h n (circleMap 0 1 θ))) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_restrict_of_forall_mem measurableSet_Ioc fun θ _ ↦ sub_nonneg.2 (hh_le_M n _)),
        intervalIntegral.integral_of_le Real.two_pi_pos.le]
    rw [hlint, ← ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.2 Real.two_pi_pos.le),
      intervalIntegral.integral_sub intervalIntegrable_const
        (hγ_cont.intervalIntegrable 0 (2 * Real.pi)),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul, ← smul_eq_mul (2 * Real.pi)⁻¹,
      ← Real.circleAverage_def, ← EReal.coe_sub, EReal.real_coe_toENNReal]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left havg M)
  have hmeas : ∀ n : ℕ, Measurable fun θ : ℝ ↦ ENNReal.ofReal (M - h n (circleMap 0 1 θ)) :=
    fun n ↦ (ENNReal.continuous_ofReal.comp
      (continuous_const.sub ((hh_cont n).comp (by fun_prop)))).measurable
  have hmono : ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)),
      Monotone fun n : ℕ ↦ ENNReal.ofReal (M - h n (circleMap 0 1 θ)) :=
    Eventually.of_forall fun θ ↦ monotone_nat_of_le_succ fun n ↦
      ENNReal.ofReal_le_ofReal (sub_le_sub_left (hh_anti n _) M)
  have hpt_tend : ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)),
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal (M - h n (circleMap 0 1 θ)))
        atTop (𝓝 (ENNReal.ofReal (M - g (circleMap 0 1 θ)))) :=
    Eventually.of_forall fun θ ↦ ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.sub (hh_tend (circleMap 0 1 θ) (circleMap_mem_sphere 0 zero_le_one θ)))
  have hlint_tend :=
    lintegral_tendsto_of_tendsto_of_monotone (fun n ↦ (hmeas n).aemeasurable) hmono hpt_tend
  have hmul_tend := ENNReal.Tendsto.const_mul (a := (ENNReal.ofReal (2 * Real.pi))⁻¹) hlint_tend
    (Or.inr (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'))
  dsimp only
  rw [show u z = g 0 by simp [g]]
  have hrw : (fun θ : ℝ ↦ ((M : EReal) - (g (circleMap 0 1 θ) : EReal)).toENNReal) =
      fun θ : ℝ ↦ ENNReal.ofReal (M - g (circleMap 0 1 θ)) := funext fun θ ↦ by
    rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
  change (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        ((M : EReal) - (g (circleMap 0 1 θ) : EReal)).toENNReal) ≤
    ((M : EReal) - (g 0 : EReal)).toENNReal
  rw [hrw]
  exact le_of_tendsto hmul_tend (Eventually.of_forall hstep)

private lemma isPlurisubharmonicOn_cuspI_punctured {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a)
    {z : ℂ} (hz : z ≠ 0) (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k)
    {R : ℝ} (hRa : R ≤ ‖a ⟨0, by omega⟩‖ ^ 2) (hRz : R ≤ ‖z‖ ^ 4) :
    Complex.IsPlurisubharmonicOn
      (fun lam : ℂ ↦
        (Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIRoots a (cuspISqrt lam)) z) : EReal))
      (Metric.ball 0 R \ {0}) := by
  refine isPlurisubharmonicOn_of_locally_real
    (Metric.isOpen_ball.sdiff isClosed_singleton) fun lam₀ hlam₀ ↦ ?_
  have hlam₀_ball : ‖lam₀‖ < R := by simpa [mem_ball_zero_iff] using hlam₀.1
  have hlam₀_ne : lam₀ ≠ 0 := hlam₀.2
  have hlam₀_pos : 0 < ‖lam₀‖ := norm_pos_iff.mpr hlam₀_ne
  let r₀ : ℝ := min (‖lam₀‖ / 2) (R - ‖lam₀‖)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hlam₀_pos) (sub_pos.mpr hlam₀_ball)
  let W : Set ℂ := Metric.ball lam₀ r₀
  have hW_open : IsOpen W := Metric.isOpen_ball
  have hlam₀_W : lam₀ ∈ W := Metric.mem_ball_self hr₀_pos
  have hW_sub : W ⊆ Metric.ball (0 : ℂ) R \ {0} := fun w hw ↦ by
    have hdist : ‖w - lam₀‖ < r₀ := by simpa [W, Metric.mem_ball, dist_eq_norm] using hw
    have h1 : ‖w - lam₀‖ < ‖lam₀‖ / 2 := hdist.trans_le (min_le_left _ _)
    have h2 : ‖w - lam₀‖ < R - ‖lam₀‖ := hdist.trans_le (min_le_right _ _)
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      rw [h0, zero_sub, norm_neg] at h1; linarith
    have hw_ball : w ∈ Metric.ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff]
      have htri : ‖w‖ ≤ ‖w - lam₀‖ + ‖lam₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (w - lam₀) lam₀
      linarith
    exact ⟨hw_ball, hw_ne⟩
  let s : ℂ → ℂ := fun w ↦ cuspISqrt lam₀ * (1 + (w - lam₀) / lam₀) ^ ((1 : ℂ) / 2)
  have hslit_W : ∀ w ∈ W, 1 + (w - lam₀) / lam₀ ∈ Complex.slitPlane := fun w hw ↦ by
    have hdist : ‖w - lam₀‖ < r₀ := by simpa [W, Metric.mem_ball, dist_eq_norm] using hw
    have h1 : ‖w - lam₀‖ < ‖lam₀‖ / 2 := hdist.trans_le (min_le_left _ _)
    have hdiv : ‖(w - lam₀) / lam₀‖ < 1 := by
      rw [norm_div, div_lt_one hlam₀_pos]; linarith
    exact mem_slitPlane_one_add_of_norm_lt_one hdiv
  have hs_diff : DifferentiableOn ℂ s W := by
    intro w hw
    have hf_deriv : HasDerivAt (fun ζ : ℂ ↦ 1 + (ζ - lam₀) / lam₀) lam₀⁻¹ w := by
      simpa using
        (hasDerivAt_const w (1 : ℂ)).fun_add (((hasDerivAt_id w).sub_const lam₀).div_const lam₀)
    have hpow : DifferentiableAt ℂ (fun ζ : ℂ ↦ (1 + (ζ - lam₀) / lam₀) ^ ((1 : ℂ) / 2)) w :=
      (hf_deriv.cpow_const (hslit_W w hw)).differentiableAt
    exact (hpow.const_mul (cuspISqrt lam₀)).differentiableWithinAt
  have hs_sq : ∀ w ∈ W, s w ^ 2 = w := fun w _ ↦ by
    have hcp : ((1 + (w - lam₀) / lam₀) ^ ((1 : ℂ) / 2)) ^ 2 = 1 + (w - lam₀) / lam₀ := by
      simp
    dsimp only [s]
    rw [mul_pow, cuspISqrt_sq, hcp]
    field_simp [hlam₀_ne]; ring
  have hpsh_s : Complex.IsPlurisubharmonicOn
      (fun w : ℂ ↦ (Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIRoots a (s w)) z) : EReal))
      W := by
    refine Hyperelliptic.isPlurisubharmonicOn_log_bergmanKernelZ (by omega : 1 ≤ g) hW_open
      (differentiableOn_const (1 : ℂ)) (fun _ _ ↦ one_ne_zero)
      (fun k ↦ ?_) (fun w hw ↦ ?_)
      (differentiableOn_const z) (fun _ _ ↦ hz) (fun w hw k ↦ ?_)
    · rcases fin_cases_three (by omega : 3 ≤ 2 * g + 1) k with h0 | rfl | rfl | ⟨k', rfl⟩
      · have hk0 : k = 0 := h0.trans (Fin.ext rfl)
        subst hk0; simp_rw [cuspIRoots_zero]; exact hs_diff.neg
      · simp_rw [cuspIRoots_one (by omega : 1 ≤ g)]; exact differentiableOn_const 0
      · simp_rw [cuspIRoots_two (by omega : 1 ≤ g)]; exact hs_diff
      · simp_rw [cuspIRoots_add_three]; exact differentiableOn_const _
    · have hw_ball : ‖w‖ < R := by simpa [mem_ball_zero_iff] using (hW_sub hw).1
      have hw_ne : w ≠ 0 := (hW_sub hw).2
      have hsw_ne : s w ≠ 0 := fun h0 ↦ by
        have h := hs_sq w hw; rw [h0, zero_pow two_ne_zero] at h; exact hw_ne h.symm
      have hsn_sq : ‖s w‖ ^ 2 = ‖w‖ := by rw [← norm_pow, hs_sq w hw]
      exact cuspIRoots_injective_of_sq_lt hg ha hsw_ne (by linarith)
    · have hw_ball : ‖w‖ < R := by simpa [mem_ball_zero_iff] using (hW_sub hw).1
      rcases fin_cases_three (by omega : 3 ≤ 2 * g + 1) k with h0 | rfl | rfl | ⟨k', rfl⟩
      · have hk0 : k = 0 := h0.trans (Fin.ext rfl)
        rw [hk0, cuspIRoots_zero]
        intro heq
        have hsq := congrArg (· ^ 2) heq
        rw [neg_sq, hs_sq w hw, ← pow_mul] at hsq
        have hnorm := congrArg norm hsq
        rw [norm_pow, show (2 * 2 : ℕ) = 4 by norm_num] at hnorm
        linarith
      · rw [cuspIRoots_one (by omega)]
        exact pow_ne_zero 2 hz
      · rw [cuspIRoots_two (by omega)]
        intro heq
        have hsq := congrArg (· ^ 2) heq
        rw [hs_sq w hw, ← pow_mul] at hsq
        have hnorm := congrArg norm hsq
        rw [norm_pow, show (2 * 2 : ℕ) = 4 by norm_num] at hnorm
        linarith
      · rw [cuspIRoots_add_three]
        exact hza k'
  refine ⟨W, hW_open, hlam₀_W, hW_sub, hpsh_s.congr fun w hw ↦ ?_⟩
  dsimp only
  have hdiff_sq : (s w - cuspISqrt w) * (s w + cuspISqrt w) = 0 := by
    linear_combination hs_sq w hw - cuspISqrt_sq w
  rcases mul_eq_zero.mp hdiff_sq with hsub | hadd
  · rw [sub_eq_zero.mp hsub]
  · rw [show s w = -(cuspISqrt w) by linear_combination hadd,
      bergmanKernelZ_cuspIRoots_neg hg]

/-- **Corollary 1.4 (Cusp I branch)**:
for `2 ≤ g`, `IsCuspOuterRoots a`, `z ≠ 0`, `z² ≠ a k`, and `0 < R ≤ min ‖a₀‖² ‖z‖⁴` (with no
slit-plane hypothesis), the function `ψ(λ) = log B_λ(z)` extends continuously to a subharmonic
function on `Metric.ball 0 R` (containing `0`) with Lelong number `0` at `λ = 0`. -/
theorem corollary_1_4_cuspI {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a)
    {z : ℂ} (hz : z ≠ 0) (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k)
    {R : ℝ} (hR0 : 0 < R) (hRa : R ≤ ‖a ⟨0, by omega⟩‖ ^ 2) (hRz : R ≤ ‖z‖ ^ 4) :
    let ψ := fun lam : ℂ ↦
      Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIRoots a (cuspISqrt lam)) z)
    let L := Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots a) z)
    (0 : ℂ) ∈ Metric.ball 0 R ∧
      ContinuousAt (Function.update ψ 0 L) 0 ∧
      Complex.IsPlurisubharmonicOn (fun lam ↦ (Function.update ψ 0 L lam : EReal))
        (Metric.ball 0 R) ∧
      Complex.lelongNumber (fun lam ↦ (ψ lam : EReal)) 0 = 0 ∧
      Complex.lelongNumber (fun lam ↦ (Function.update ψ 0 L lam : EReal)) 0 = 0 := by
  refine ⟨Metric.mem_ball_self hR0, lelong_extension_of_punctured_tendsto
    (isPlurisubharmonicOn_cuspI_punctured hg ha hz hza hRa hRz)
    (cuspI_bergmanKernelZ_tendsto_uncond hg ha hz hza) ?_⟩
  refine Hyperelliptic.bergmanKernelZ_pos (by omega : 1 ≤ g - 1) one_ne_zero
    (isOrderedModuli_cuspNormRoots ha).injective hz ?_
  rw [evalPoly_cuspNormRoots]
  exact mul_ne_zero (pow_ne_zero 2 hz) ((outerPoly_ne_zero_iff a (z ^ 2)).mpr hza)

/-- **Unified Corollary 1.4 (`main.tex:292–296`)** across all three curve
families (`X-node`, `X-cuspII`, and `X-cuspI`), with no slit-plane restriction. -/
theorem corollary_1_4_lelong {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsOuterRoots a)
    {z : ℂ} (hz : z ≠ 0) (hz1 : z ^ 2 ≠ 1) (hza : ∀ k : Fin (2 * g - 2), z ^ 2 ≠ a k)
    {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) (hRz4 : R ≤ ‖z‖ ^ 4) :
    (0 : ℂ) ∈ Metric.ball 0 R ∧
    (ContinuousAt (Function.update
        (fun lam : ℂ ↦ Real.log (Hyperelliptic.bergmanKernelZ 1 (nodalRoots a lam) z)) 0
        (Real.log (Hyperelliptic.bergmanKernelZ 1 (nodalNormRoots a) z))) 0 ∧
      Complex.IsPlurisubharmonicOn (fun lam ↦ (Function.update
        (fun lam : ℂ ↦ Real.log (Hyperelliptic.bergmanKernelZ 1 (nodalRoots a lam) z)) 0
        (Real.log (Hyperelliptic.bergmanKernelZ 1 (nodalNormRoots a) z)) lam : EReal))
        (Metric.ball 0 R) ∧
      Complex.lelongNumber (fun lam ↦
        (Real.log (Hyperelliptic.bergmanKernelZ 1 (nodalRoots a lam) z) : EReal)) 0 = 0) ∧
    (ContinuousAt (Function.update
        (fun lam : ℂ ↦ Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIIRoots a lam) z)) 0
        (Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots a) z))) 0 ∧
      Complex.IsPlurisubharmonicOn (fun lam ↦ (Function.update
        (fun lam : ℂ ↦ Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIIRoots a lam) z)) 0
        (Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots a) z)) lam : EReal))
        (Metric.ball 0 R) ∧
      Complex.lelongNumber (fun lam ↦
        (Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIIRoots a lam) z) : EReal)) 0 = 0) ∧
    (ContinuousAt (Function.update
        (fun lam : ℂ ↦
          Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIRoots a (cuspISqrt lam)) z)) 0
        (Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots a) z))) 0 ∧
      Complex.IsPlurisubharmonicOn (fun lam ↦ (Function.update
        (fun lam : ℂ ↦
          Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIRoots a (cuspISqrt lam)) z)) 0
        (Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots a) z)) lam : EReal))
        (Metric.ball 0 R) ∧
      Complex.lelongNumber (fun lam ↦
        (Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIRoots a (cuspISqrt lam)) z) : EReal)) 0 =
        0) := by
  have ha0 : 1 < ‖a ⟨0, by omega⟩‖ := ha.1 ⟨0, by omega⟩
  have hRa1 : R ≤ ‖a ⟨0, by omega⟩‖ := hR1.trans ha0.le
  have hRa2 : R ≤ ‖a ⟨0, by omega⟩‖ ^ 2 := hR1.trans (by nlinarith)
  have hRz2 : R ≤ ‖z‖ ^ 2 := by
    by_cases hz_le : ‖z‖ ≤ 1
    · have hz_sq_le : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      exact hRz4.trans (by nlinarith [sq_nonneg ‖z‖])
    · push Not at hz_le; exact hR1.trans (by nlinarith)
  have hRz1 : R ≤ ‖z‖ := by
    by_cases hz_le : ‖z‖ ≤ 1
    · exact hRz2.trans (by nlinarith [norm_nonneg z])
    · push Not at hz_le; exact hR1.trans hz_le.le
  obtain ⟨h0, n1, n2, n3, _⟩ := corollary_1_4_nodal hg ha hz hz1 hza hR0 hR1 hRz2
  obtain ⟨_, c21, c22, c23, _⟩ :=
    corollary_1_4_cuspII hg ha.toCuspOuterRoots hz hza hR0 hR1 hRa1 hRz2 hRz1
  obtain ⟨_, c11, c12, c13, _⟩ :=
    corollary_1_4_cuspI hg ha.toCuspOuterRoots hz hza hR0 hRa2 hRz4
  exact ⟨h0, ⟨n1, n2, n3⟩, ⟨c21, c22, c23⟩, ⟨c11, c12, c13⟩⟩

end Corollary14Lelong

/-! ### 3. Unconditional non-degenerate joint-hypothesis witnesses -/

section JointWitnesses

/-- **Unconditional joint-hypothesis genus-2 witness**:
at `g = 2`, `a = outerRootsTwo 2 3`, `z = 1 / 2`, `R = 1 / 16`, all standing and local
hypotheses hold simultaneously and Theorems 1.1, 1.2, 1.3, Corollary 1.4 (all three families),
and Theorem 1.5 (all three families) are unconditionally instantiated. -/
theorem nonvacuity_genusTwo_witness :
    let a : Fin (2 * 2 - 2) → ℂ := outerRootsTwo 2 3
    let z : ℂ := 1 / 2
    let R : ℝ := 1 / 16
    IsOuterRoots a ∧ IsCuspOuterRoots a ∧ (0 : ℂ) ∈ Metric.ball 0 R ∧
      z ≠ 0 ∧ z ^ 2 ≠ 1 ∧ (∀ k : Fin (2 * 2 - 2), z ^ 2 ≠ a k) ∧
      Tendsto (fun lam : ℂ ↦ Hyperelliptic.bergmanKernelZ 1 (nodalRoots a lam) z)
        (𝓝[≠] (0 : ℂ)) (𝓝 (Hyperelliptic.bergmanKernelZ 1 (nodalNormRoots a) z)) ∧
      Tendsto (fun lam : ℂ ↦
          (-Real.log ‖lam‖) *
            (Real.log (Hyperelliptic.bergmanKernelZ 1 (nodalRoots a lam) z) -
              Real.log (Hyperelliptic.bergmanKernelZ 1 (nodalNormRoots a) z)))
        (𝓝[≠] (0 : ℂ)) (𝓝 (nodalGenuineAsympCoeff a z)) ∧
      Tendsto (fun lam : ℂ ↦
          (-Real.log ‖lam‖) *
            (Real.log (paperBergmanKernelZ
                (Hyperelliptic.normalizedPeriodMatrix 1 (nodalRoots a lam))
                (Hyperelliptic.evalPoly 1 (nodalRoots a lam)) z) -
              Real.log (paperBergmanKernelZ
                (Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots a))
                (Hyperelliptic.evalPoly 1 (nodalNormRoots a)) z)))
        (𝓝[≠] (0 : ℂ)) (𝓝 (nodalPaperAsympCoeff a z)) ∧
      Tendsto (fun lam : ℂ ↦ Hyperelliptic.bergmanKernelZ 1 (cuspIRoots a (cuspISqrt lam)) z)
        (𝓝[≠] (0 : ℂ)) (𝓝 (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots a) z)) ∧
      ((fun lam : ℂ ↦
          Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIRoots a (cuspISqrt lam)) z) -
            Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots a) z))
        =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ)) ∧
      Tendsto (fun lam : ℂ ↦
          paperBergmanKernelZ (cuspIZRot a lam)
            (Hyperelliptic.evalPoly 1 (cuspIRoots a (cuspISqrt lam))) z)
        (𝓝[≠] (0 : ℂ))
        (𝓝 (paperBergmanKernelZ (cuspIZNormRot a)
          (Hyperelliptic.evalPoly 1 (cuspNormRoots a)) z +
          4 / ‖z ^ 4 * outerPoly a (z ^ 2)‖)) ∧
      Tendsto (fun lam : ℂ ↦ Hyperelliptic.bergmanKernelZ 1 (cuspIIRoots a lam) z)
        (𝓝[≠] (0 : ℂ)) (𝓝 (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots a) z)) ∧
      ((fun lam : ℂ ↦
          Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIIRoots a lam) z) -
            Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots a) z))
        =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖) ∧
      Tendsto (fun lam : ℂ ↦
          (-Real.log ‖lam‖) *
            (Real.log (paperBergmanKernelZ
                (Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam))
                (Hyperelliptic.evalPoly 1 (cuspIIRoots a lam)) z) -
              Real.log (paperBergmanKernelZ
                (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a))
                (Hyperelliptic.evalPoly 1 (cuspNormRoots a)) z)))
        (𝓝[≠] (0 : ℂ))
        (𝓝 (4 * Real.pi /
          (paperBergmanKernelZ (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a))
            (Hyperelliptic.evalPoly 1 (cuspNormRoots a)) z *
            ‖z ^ 4 * outerPoly a (z ^ 2)‖))) ∧
      (Complex.IsPlurisubharmonicOn (fun lam ↦ (Function.update
          (fun lam : ℂ ↦ Real.log (Hyperelliptic.bergmanKernelZ 1 (nodalRoots a lam) z)) 0
          (Real.log (Hyperelliptic.bergmanKernelZ 1 (nodalNormRoots a) z)) lam : EReal))
          (Metric.ball 0 R) ∧
        Complex.lelongNumber (fun lam ↦
          (Real.log (Hyperelliptic.bergmanKernelZ 1 (nodalRoots a lam) z) : EReal)) 0 = 0) ∧
      (Complex.IsPlurisubharmonicOn (fun lam ↦ (Function.update
          (fun lam : ℂ ↦ Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIIRoots a lam) z)) 0
          (Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots a) z)) lam : EReal))
          (Metric.ball 0 R) ∧
        Complex.lelongNumber (fun lam ↦
          (Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIIRoots a lam) z) : EReal)) 0 = 0) ∧
      (Complex.IsPlurisubharmonicOn (fun lam ↦ (Function.update
          (fun lam : ℂ ↦
            Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIRoots a (cuspISqrt lam)) z)) 0
          (Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots a) z)) lam : EReal))
          (Metric.ball 0 R) ∧
        Complex.lelongNumber (fun lam ↦
          (Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIRoots a (cuspISqrt lam)) z) : EReal)) 0 =
          0) ∧
      (((fun lam : ℂ ↦
          Real.log
              (jacobianBergmanDensity (Hyperelliptic.normalizedPeriodMatrix 1 (nodalRoots a lam))) -
            (-Real.log (-Real.log ‖lam‖) +
              Real.log (Real.pi /
                (Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots a) 0 0).im)))
          =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ (Real.log ‖lam‖)⁻¹) ∧
        ((fun lam : ℂ ↦
          Real.log
              (jacobianBergmanDensity
                (Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam))) -
            (-Real.log (-Real.log ‖lam‖) +
              Real.log (Real.pi /
                (Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a) 0 0).im)))
          =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ (Real.log ‖lam‖)⁻¹) ∧
        ((fun lam : ℂ ↦
          Real.log (jacobianBergmanDensity (cuspIZRot a lam)) -
            (-Real.log (cuspIZNormRot a 0 0).im))
          =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ))) := by
  intro a z R
  have ha2 : (1 : ℝ) < ‖(2 : ℂ)‖ := by norm_num
  have hab : ‖(2 : ℂ)‖ < ‖(3 : ℂ)‖ := by norm_num
  have ha : IsOuterRoots a := isOuterRoots_outerRootsTwo ha2 hab
  have hcusp : IsCuspOuterRoots a := ha.toCuspOuterRoots
  have hz : z ≠ 0 := by norm_num [z]
  have hz1 : z ^ 2 ≠ 1 := by norm_num [z]
  have hza : ∀ k : Fin (2 * 2 - 2), z ^ 2 ≠ a k := fun k ↦ by fin_cases k <;> norm_num [a, z]
  have hR0 : 0 < R := by norm_num [R]
  have hR1 : R ≤ 1 := by norm_num [R]
  have hRz4 : R ≤ ‖z‖ ^ 4 := by norm_num [R, z]
  obtain ⟨h0, ⟨_, hn2, hn3⟩, ⟨_, hc22, hc23⟩, ⟨_, hc12, hc13⟩⟩ :=
    corollary_1_4_lelong (by omega : 2 ≤ 2) ha hz hz1 hza hR0 hR1 hRz4
  obtain ⟨j1, j2, j3, _, _, _⟩ := theorem_1_5_jacobian_genusTwo ha2 hab
  exact ⟨ha, hcusp, h0, hz, hz1, hza,
    nodal_bergmanKernelZ_tendsto (by omega : 2 ≤ 2) ha hz hz1 hza,
    nodal_log_bergmanKernelZ_asymp (by omega : 2 ≤ 2) ha hz hz1 hza,
    nodal_log_paperBergmanKernelZ_asymp (by omega : 2 ≤ 2) ha hz hz1 hza,
    cuspI_bergmanKernelZ_tendsto_uncond (by omega : 2 ≤ 2) hcusp hz hza,
    cuspI_log_bergmanKernelZ_isBigO_half_uncond (by omega : 2 ≤ 2) hcusp hz hza,
    cuspI_paperBergmanKernelZ_tendsto_uncond (by omega : 2 ≤ 2) hcusp hz hza,
    cuspII_bergmanKernelZ_tendsto (by omega : 2 ≤ 2) hcusp hz hza,
    cuspII_log_bergmanKernelZ_isBigO (by omega : 2 ≤ 2) hcusp hz hza,
    cuspII_log_paperBergmanKernelZ_asymp (by omega : 2 ≤ 2) hcusp hz hza,
    ⟨hn2, hn3⟩, ⟨hc22, hc23⟩, ⟨hc12, hc13⟩, ⟨j1, j2, j3⟩⟩

/-- **Unconditional joint-hypothesis genus-3 witness**:
at `g = 3`, `a = ![2, 3, 4, 5]`, `z = 1 / 2`, `R = 1 / 16`, all standing and local hypotheses
hold simultaneously and Corollary 1.4 (all three families) and Theorem 1.5 (all three families)
are unconditionally instantiated in higher genus. -/
theorem nonvacuity_genusThree_witness :
    let a : Fin (2 * 3 - 2) → ℂ := ![2, 3, 4, 5]
    let z : ℂ := 1 / 2
    let R : ℝ := 1 / 16
    IsOuterRoots a ∧ IsCuspOuterRoots a ∧ (0 : ℂ) ∈ Metric.ball 0 R ∧
      z ≠ 0 ∧ z ^ 2 ≠ 1 ∧ (∀ k : Fin (2 * 3 - 2), z ^ 2 ≠ a k) ∧
      (Complex.IsPlurisubharmonicOn (fun lam ↦ (Function.update
          (fun lam : ℂ ↦ Real.log (Hyperelliptic.bergmanKernelZ 1 (nodalRoots a lam) z)) 0
          (Real.log (Hyperelliptic.bergmanKernelZ 1 (nodalNormRoots a) z)) lam : EReal))
          (Metric.ball 0 R) ∧
        Complex.lelongNumber (fun lam ↦
          (Real.log (Hyperelliptic.bergmanKernelZ 1 (nodalRoots a lam) z) : EReal)) 0 = 0) ∧
      (Complex.IsPlurisubharmonicOn (fun lam ↦ (Function.update
          (fun lam : ℂ ↦ Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIIRoots a lam) z)) 0
          (Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots a) z)) lam : EReal))
          (Metric.ball 0 R) ∧
        Complex.lelongNumber (fun lam ↦
          (Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIIRoots a lam) z) : EReal)) 0 = 0) ∧
      (Complex.IsPlurisubharmonicOn (fun lam ↦ (Function.update
          (fun lam : ℂ ↦
            Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIRoots a (cuspISqrt lam)) z)) 0
          (Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots a) z)) lam : EReal))
          (Metric.ball 0 R) ∧
        Complex.lelongNumber (fun lam ↦
          (Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIRoots a (cuspISqrt lam)) z) : EReal)) 0 =
          0) ∧
      (((fun lam : ℂ ↦
          Real.log
              (jacobianBergmanDensity (Hyperelliptic.normalizedPeriodMatrix 1 (nodalRoots a lam))) -
            (-Real.log (-Real.log ‖lam‖) +
              Real.log (Real.pi /
                ((Hyperelliptic.normalizedPeriodMatrix 1 (nodalNormRoots a)).map Complex.im).det)))
          =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ (Real.log ‖lam‖)⁻¹) ∧
        ((fun lam : ℂ ↦
          Real.log
              (jacobianBergmanDensity
                (Hyperelliptic.normalizedPeriodMatrix 1 (cuspIIRoots a lam))) -
            (-Real.log (-Real.log ‖lam‖) +
              Real.log (Real.pi /
                ((Hyperelliptic.normalizedPeriodMatrix 1 (cuspNormRoots a)).map Complex.im).det)))
          =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ (Real.log ‖lam‖)⁻¹) ∧
        ((fun lam : ℂ ↦
          Real.log (jacobianBergmanDensity (cuspIZRot a lam)) -
            (-Real.log ((cuspIZNormRot a).map Complex.im).det))
          =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ))) := by
  intro a z R
  have ha : IsOuterRoots a := by
    refine ⟨fun k ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases k <;> norm_num [a]
    · fin_cases i <;> fin_cases j <;> simp_all [a] <;> norm_num
  have hz : z ≠ 0 := by norm_num [z]
  have hz1 : z ^ 2 ≠ 1 := by norm_num [z]
  have hza : ∀ k : Fin (2 * 3 - 2), z ^ 2 ≠ a k := fun k ↦ by fin_cases k <;> norm_num [a, z]
  have hR0 : 0 < R := by norm_num [R]
  have hR1 : R ≤ 1 := by norm_num [R]
  have hRz4 : R ≤ ‖z‖ ^ 4 := by norm_num [R, z]
  obtain ⟨h0, ⟨_, hn2, hn3⟩, ⟨_, hc22, hc23⟩, ⟨_, hc12, hc13⟩⟩ :=
    corollary_1_4_lelong (by omega : 2 ≤ 3) ha hz hz1 hza hR0 hR1 hRz4
  obtain ⟨j1, j2, j3, _, _, _⟩ := theorem_1_5_jacobian (by omega : 2 ≤ 3) ha
  exact ⟨ha, ha.toCuspOuterRoots, h0, hz, hz1, hza, ⟨hn2, hn3⟩, ⟨hc22, hc23⟩, ⟨hc12, hc13⟩,
    ⟨j1, j2, j3⟩⟩

/-- **Unconditional negative-real-root Cusp I witness**:
at `g = 2`, `a = outerRootsTwo (-2) (-3)`, `z = 1 / 2`, `R = 1 / 16`, every outer root lies on the
negative real ray `(-∞, 0)` outside `Complex.slitPlane`, and Theorems 1.2, 5.1, 1.5 (including the
`Matrix.jacobianBergmanDensity` / `ZLattice.covolume` bridge), and Corollary 1.4 are all
unconditionally instantiated. -/
theorem nonvacuity_cuspI_negRealRoots_witness :
    let a : Fin (2 * 2 - 2) → ℂ := outerRootsTwo (-2) (-3)
    let z : ℂ := 1 / 2
    let R : ℝ := 1 / 16
    let ψ : ℂ → ℝ :=
      fun lam ↦ Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspIRoots a (cuspISqrt lam)) z)
    let L : ℝ := Real.log (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots a) z)
    IsOuterRoots a ∧ IsCuspOuterRoots a ∧ (∀ k : Fin (2 * 2 - 2), a k ∉ Complex.slitPlane) ∧
      (0 : ℂ) ∈ Metric.ball 0 R ∧
      Tendsto (fun lam : ℂ ↦ Hyperelliptic.bergmanKernelZ 1 (cuspIRoots a (cuspISqrt lam)) z)
        (𝓝[≠] (0 : ℂ)) (𝓝 (Hyperelliptic.bergmanKernelZ 1 (cuspNormRoots a) z)) ∧
      ((fun lam : ℂ ↦ ψ lam - L) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ)) ∧
      Tendsto (fun lam : ℂ ↦
          paperBergmanKernelZ (cuspIZRot a lam)
            (Hyperelliptic.evalPoly 1 (cuspIRoots a (cuspISqrt lam))) z)
        (𝓝[≠] (0 : ℂ))
        (𝓝 (paperBergmanKernelZ (cuspIZNormRot a)
          (Hyperelliptic.evalPoly 1 (cuspNormRoots a)) z +
          4 / ‖z ^ 4 * ((z ^ 2 - (-2 : ℂ)) * (z ^ 2 - (-3 : ℂ)))‖)) ∧
      ((fun lam : ℂ ↦
          Real.log (jacobianBergmanDensity (cuspIZRot a lam)) -
            (-Real.log (cuspIZNormRot a 0 0).im))
        =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ)) ∧
      (ContinuousAt (Function.update ψ 0 L) 0 ∧
        Complex.IsPlurisubharmonicOn (fun lam ↦ (Function.update ψ 0 L lam : EReal))
          (Metric.ball 0 R) ∧
        Complex.lelongNumber (fun lam ↦ (ψ lam : EReal)) 0 = 0) := by
  intro a z R ψ L
  have ha1 : (1 : ℝ) < ‖(-2 : ℂ)‖ := by norm_num
  have hab : ‖(-2 : ℂ)‖ < ‖(-3 : ℂ)‖ := by norm_num
  have ha0 : (0 : ℝ) < ‖(-2 : ℂ)‖ := by norm_num
  have hout : IsOuterRoots a := isOuterRoots_outerRootsTwo ha1 hab
  have hnot_slit : ∀ k : Fin (2 * 2 - 2), a k ∉ Complex.slitPlane := fun k ↦ by
    fin_cases k <;> simp [a, Complex.mem_slitPlane_iff]
  have hz : z ≠ 0 := by norm_num [z]
  have hza : z ^ 2 ≠ (-2 : ℂ) := by norm_num [z]
  have hzb : z ^ 2 ≠ (-3 : ℂ) := by norm_num [z]
  have hza_all : ∀ k : Fin (2 * 2 - 2), z ^ 2 ≠ a k := fun k ↦ by fin_cases k; exacts [hza, hzb]
  have hR0 : 0 < R := by norm_num [R]
  have hRa : R ≤ ‖a ⟨0, by omega⟩‖ ^ 2 := by norm_num [a, R]
  have hRz : R ≤ ‖z‖ ^ 4 := by norm_num [z, R]
  obtain ⟨h0, hc11, hc12, hc13, _⟩ :=
    corollary_1_4_cuspI (g := 2) le_rfl hout.toCuspOuterRoots hz hza_all hR0 hRa hRz
  obtain ⟨_, _, hj1, _, _, _⟩ := theorem_1_5_jacobian_genusTwo ha1 hab
  exact ⟨hout, hout.toCuspOuterRoots, hnot_slit, h0,
    cuspI_genusTwo_bergmanKernelZ_tendsto_uncond ha0 hab hz hza hzb,
    cuspI_log_bergmanKernelZ_isBigO_half_uncond (g := 2) le_rfl hout.toCuspOuterRoots hz hza_all,
    cuspI_genusTwo_paperBergmanKernelZ_tendsto_uncond ha0 hab hz hza hzb,
    hj1, ⟨hc11, hc12, hc13⟩⟩

end JointWitnesses

end

end Papers.arxiv_2005_11826

end
