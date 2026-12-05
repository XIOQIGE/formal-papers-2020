module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Koroliouk, V. S. Koroliuk, "Differential
   diffusion model with two equilibrium states", arXiv:2008.03571,
   https://arxiv.org/abs/2008.03571. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2008_03571.ClampedMartingaleProblem

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.TimeAverage

/-!
# Martingale Problem Limits and Weak Convergence of Binary DSE Paths (Section 7)

Unclamped Stroock–Varadhan martingale problem characterization for subsequential path limits on
`C(ℝ≥0, ℝ)`, existence of subsequential martingale-problem solutions, full-sequence weak and
finite-dimensional convergence under uniqueness for both clamped and unclamped trajectories, and a
non-degenerate Rademacher witness from Section 7 (Theorem 6.1, Eqs. 7.5–7.6 and 7.12–7.13) of
D. Koroliouk and V. S. Koroliuk, "Differential diffusion model with two equilibrium states"
(`arXiv:2008.03571`), formalized under standard Lean axioms.

## Main declarations
- Unclamped martingale-problem limits: `thm6_1_martingale_problem_of_subseq` and
  `thm6_1_exists_subseq_martingale_problem`.
- Weak and finite-dimensional convergence under uniqueness:
  `thm6_1_tendstoInDistribution_of_unique`, `thm6_1_tendstoInDistribution_fdd_of_unique`,
  `thm6_1_unclamped_tendstoInDistribution_of_unique`, and
  `thm6_1_unclamped_tendstoInDistribution_fdd_of_unique`.
- Concrete Rademacher witness and non-degeneracy: `exists_thm6_1_witness`.

## Source correspondence
- Section 7, Theorem 6.1 and Eqs. (7.5)–(7.6), (7.12)–(7.13):
  `thm6_1_martingale_problem_of_subseq`, `thm6_1_exists_subseq_martingale_problem`,
  `thm6_1_tendstoInDistribution_of_unique`, `thm6_1_tendstoInDistribution_fdd_of_unique`,
  `thm6_1_unclamped_tendstoInDistribution_of_unique`,
  `thm6_1_unclamped_tendstoInDistribution_fdd_of_unique`, and `exists_thm6_1_witness`.

## Formalization Notes
None beyond those documented in `DiffusionApproximation.lean`.
-/

@[expose] public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2008_03571

section UnclampedMartingaleProblemLimit

/-- **Unclamped martingale-problem limit for binary DSE subsequences**: under `π₊ + π₋ = 1` and
`c₀ N ∈ [-1, 1]` a.s., any subsequential weak limit `ν` of `polygonalDiffPath_clamped` has paths
in `[-1, 1]` a.s. and solves the Stroock–Varadhan martingale problem on `C³_b(ℝ)` for the
**unclamped** generator `itoGenerator (-binaryDrift πPlus πMinus V) (binaryDiffCoeff πPlus
πMinus V)`. -/
theorem thm6_1_martingale_problem_of_subseq {πPlus πMinus V M₄ : ℝ} (hπ : πPlus + πMinus = 1)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)}
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    (ℱ : (N : ℕ) → Filtration ℕ (mΩ N))
    (c₀ : (N : ℕ) → Ω N → ℝ) (hc₀_meas : ∀ N ≥ 1, Measurable[ℱ N 0] (c₀ N))
    (hc₀_mem : ∀ N ≥ 1, ∀ᵐ ω ∂P N, c₀ N ω ∈ Set.Icc (-1 : ℝ) 1)
    (η : (N : ℕ) → ℕ → Ω N → ℝ)
    (hη_meas : ∀ N ≥ 1, ∀ j, Measurable[ℱ N (j + 1)] (η N j))
    (hη_indep : ∀ N ≥ 1, ∀ k, Indep (MeasurableSpace.comap (η N k) inferInstance) (ℱ N k) (P N))
    (hη_mean : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ∂P N = 0)
    (hη_var : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ^ 2 ∂P N = 1)
    (hη_mem4 : ∀ N ≥ 1, ∀ k, MemLp (η N k) 4 (P N))
    (hη_m4 : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ^ 4 ∂P N ≤ M₄)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (ν : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hlim : Tendsto (fun k ↦
      ((P (φ k + 1)).map (fun ω ↦ polygonalDiffPath_clamped πPlus πMinus V (φ k + 1)
        (fun j ↦ η (φ k + 1) j ω) (c₀ (φ k + 1) ω))).toProbabilityMeasure) atTop (𝓝 ν)) :
    ProbabilityTheory.IsMartingaleProblemSolution
      (ProbabilityTheory.itoGenerator (-binaryDrift πPlus πMinus V)
        (binaryDiffCoeff πPlus πMinus V))
      {f | IsContDiffThreeBounded f} (ProbabilityTheory.pathFiltration ℝ)
      (fun (t : ℝ≥0) (γ : C(ℝ≥0, ℝ)) ↦ γ t) (ν : Measure C(ℝ≥0, ℝ)) ∧
    (∀ᵐ γ ∂(ν : Measure C(ℝ≥0, ℝ)), ∀ t : ℝ≥0, γ t ∈ Set.Icc (-1 : ℝ) 1) := by
  have hcl_sol := thm6_1_clamped_martingale_problem_of_subseq πPlus πMinus V M₄ ℱ c₀ hc₀_meas
    η hη_meas hη_indep hη_mean hη_var hη_mem4 hη_m4 hφ ν hlim
  have hmem := ae_mem_Icc_of_subseq hπ ℱ c₀ hc₀_meas hc₀_mem η hη_meas hη_mem4 hη_m4 hφ ν hlim
  refine ⟨fun f hf ↦ ?_, hmem⟩
  let L_raw := ProbabilityTheory.itoGenerator (-binaryDrift πPlus πMinus V)
    (binaryDiffCoeff πPlus πMinus V)
  let L_cl := ProbabilityTheory.itoGenerator (-clampedBinaryDrift πPlus πMinus V)
    (clampedBinaryDiffCoeff πPlus πMinus V)
  let X_path : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t γ ↦ γ t
  have hL_cont : Continuous (L_raw f) := by
    rw [show L_raw f = fun x ↦ (-binaryDrift πPlus πMinus V x) * deriv f x +
        (1 / 2 : ℝ) * binaryDiffCoeff πPlus πMinus V x ^ 2 * deriv (deriv f) x from
      funext fun x ↦ ProbabilityTheory.itoGenerator_apply _ _ f x]
    exact (continuous_binaryDrift.neg.mul hf.isContDiffTwoBounded.continuous_deriv).add
      ((continuous_const.mul (continuous_binaryDiffCoeff.pow 2)).mul
        hf.isContDiffTwoBounded.continuous_deriv_deriv)
  have hX_adapt : StronglyAdapted (ProbabilityTheory.pathFiltration ℝ) X_path := fun t ↦
    (ProbabilityTheory.measurable_eval_pathFiltration (S := ℝ) t).stronglyMeasurable
  have hLX_adapt : StronglyAdapted (ProbabilityTheory.pathFiltration ℝ)
      (fun t γ ↦ L_raw f (X_path t γ)) := fun t ↦ hL_cont.comp_stronglyMeasurable (hX_adapt t)
  have hLX_prog : IsStronglyProgressive (ProbabilityTheory.pathFiltration ℝ)
      (fun t γ ↦ L_raw f (X_path t γ)) :=
    hLX_adapt.isStronglyProgressive_of_isRightContinuous fun γ ↦
      (hL_cont.comp γ.continuous).isRightContinuous
  have hM_adapt : StronglyAdapted (ProbabilityTheory.pathFiltration ℝ)
      (ProbabilityTheory.dynkinProcess L_raw X_path f) := fun t ↦
    ((hf.isContDiffTwoBounded.continuous.comp_stronglyMeasurable (hX_adapt t)).sub
      ((hf.isContDiffTwoBounded.continuous.comp_stronglyMeasurable (hX_adapt 0)).mono
        ((ProbabilityTheory.pathFiltration ℝ).mono bot_le))).sub
      (hLX_prog.stronglyAdapted_timeIntegral t)
  refine ⟨fun t ↦ ae_of_all _ fun γ ↦
      (hL_cont.comp (γ.continuous.comp continuous_real_toNNReal)).intervalIntegrable 0 (t : ℝ), ?_⟩
  refine (hcl_sol.martingale_dynkinProcess hf).congr hM_adapt fun t ↦ ?_
  filter_upwards [hmem] with γ hγ
  simp only [ProbabilityTheory.dynkinProcess_apply]
  have hint_eq : (∫ s in (0 : ℝ)..(t : ℝ), L_cl f (γ s.toNNReal)) =
      ∫ s in (0 : ℝ)..(t : ℝ), L_raw f (γ s.toNNReal) :=
    intervalIntegral.integral_congr fun s _ ↦ by
      dsimp only [L_cl, L_raw]
      rw [ProbabilityTheory.itoGenerator_apply, ProbabilityTheory.itoGenerator_apply,
        Pi.neg_apply, Pi.neg_apply,
        clampedBinaryDrift_eq_of_mem_Icc πPlus πMinus V (hγ s.toNNReal),
        clampedBinaryDiffCoeff_eq_of_mem_Icc πPlus πMinus V (hγ s.toNNReal)]
  rw [hint_eq]

/-- **Existence of subsequential Stroock–Varadhan martingale-problem solutions**: under
`π₊ + π₋ = 1`, `c₀ N ∈ [-1, 1]` a.s., `(P (n + 1)).map (c₀ (n + 1)) → μ₀`, and uniformly
`L⁴`-bounded standardized innovations, there exists a convergent subsequence of
`polygonalDiffPath_clamped` whose limit `ν` on `C(ℝ≥0, ℝ)` has paths in `[-1, 1]` a.s., initial
law `μ₀`, and solves the `C³_b(ℝ)` martingale problem for the binary diffusion generator. -/
theorem thm6_1_exists_subseq_martingale_problem {πPlus πMinus V M₄ : ℝ} (hπ : πPlus + πMinus = 1)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)}
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    (ℱ : (N : ℕ) → Filtration ℕ (mΩ N))
    (c₀ : (N : ℕ) → Ω N → ℝ) (hc₀_meas : ∀ N ≥ 1, Measurable[ℱ N 0] (c₀ N))
    (hc₀_mem : ∀ N ≥ 1, ∀ᵐ ω ∂P N, c₀ N ω ∈ Set.Icc (-1 : ℝ) 1)
    (μ₀ : ProbabilityMeasure ℝ)
    (hc₀_tend : Tendsto (fun n : ℕ ↦ ((P (n + 1)).map (c₀ (n + 1))).toProbabilityMeasure)
      atTop (𝓝 μ₀))
    (η : (N : ℕ) → ℕ → Ω N → ℝ)
    (hη_meas : ∀ N ≥ 1, ∀ j, Measurable[ℱ N (j + 1)] (η N j))
    (hη_indep : ∀ N ≥ 1, ∀ k, Indep (MeasurableSpace.comap (η N k) inferInstance) (ℱ N k) (P N))
    (hη_mean : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ∂P N = 0)
    (hη_var : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ^ 2 ∂P N = 1)
    (hη_mem4 : ∀ N ≥ 1, ∀ k, MemLp (η N k) 4 (P N))
    (hη_m4 : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ^ 4 ∂P N ≤ M₄) :
    ∃ (φ : ℕ → ℕ) (ν : ProbabilityMeasure C(ℝ≥0, ℝ)), StrictMono φ ∧
      Tendsto (fun k ↦
        ((P (φ k + 1)).map (fun ω ↦ polygonalDiffPath_clamped πPlus πMinus V (φ k + 1)
          (fun j ↦ η (φ k + 1) j ω) (c₀ (φ k + 1) ω))).toProbabilityMeasure) atTop (𝓝 ν) ∧
      ProbabilityTheory.IsMartingaleProblemSolution
        (ProbabilityTheory.itoGenerator (-binaryDrift πPlus πMinus V)
          (binaryDiffCoeff πPlus πMinus V))
        {f | IsContDiffThreeBounded f} (ProbabilityTheory.pathFiltration ℝ)
        (fun (t : ℝ≥0) (γ : C(ℝ≥0, ℝ)) ↦ γ t) (ν : Measure C(ℝ≥0, ℝ)) ∧
      (∀ᵐ γ ∂(ν : Measure C(ℝ≥0, ℝ)), ∀ t : ℝ≥0, γ t ∈ Set.Icc (-1 : ℝ) 1) ∧
      (ν : Measure C(ℝ≥0, ℝ)).map (fun γ ↦ γ 0) = (μ₀ : Measure ℝ) := by
  have htight := thm6_1_polygonal_tightness_of_mem_Icc πPlus πMinus V M₄ ℱ c₀ hc₀_meas hc₀_mem
    η hη_meas hη_indep hη_mean hη_var hη_mem4 hη_m4
  let μn : ℕ → ProbabilityMeasure C(ℝ≥0, ℝ) := fun n ↦
    ((P (n + 1)).map (fun ω ↦ polygonalDiffPath_clamped πPlus πMinus V (n + 1)
      (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω))).toProbabilityMeasure
  have h_set_eq : {((μ : ProbabilityMeasure C(ℝ≥0, ℝ)) : Measure C(ℝ≥0, ℝ)) |
      μ ∈ Set.range μn} = Set.range (fun n : ℕ ↦ (P (n + 1)).map (fun ω ↦
        polygonalDiffPath_clamped πPlus πMinus V (n + 1)
          (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω))) := by
    ext ρ; simp only [Set.mem_ofPred_eq, Set.mem_range, exists_exists_eq_and]; rfl
  have hcomp : IsCompact (closure (Set.range μn)) :=
    isCompact_closure_of_isTightMeasureSet (by rwa [h_set_eq])
  obtain ⟨ν, _, φ, hφ, hlim⟩ := hcomp.isSeqCompact fun n ↦ subset_closure (Set.mem_range_self n)
  obtain ⟨hsol, hmem⟩ := thm6_1_martingale_problem_of_subseq hπ ℱ c₀ hc₀_meas hc₀_mem
    η hη_meas hη_indep hη_mean hη_var hη_mem4 hη_m4 hφ ν hlim
  have hinit_sub : Tendsto (fun k ↦ (μn (φ k)).map (fun γ : C(ℝ≥0, ℝ) ↦ γ 0)) atTop
      (𝓝 (ν.map (fun γ : C(ℝ≥0, ℝ) ↦ γ 0))) :=
    (ProbabilityMeasure.continuous_map (continuous_eval_const 0)).tendsto ν |>.comp hlim
  have hinit_eq : (fun k ↦ (μn (φ k)).map (fun γ : C(ℝ≥0, ℝ) ↦ γ 0)) =
      fun k ↦ ((P (φ k + 1)).map (c₀ (φ k + 1))).toProbabilityMeasure := by
    ext1 k
    refine ProbabilityMeasure.toMeasure_injective ?_
    have hmeas_poly : Measurable (fun ω ↦ polygonalDiffPath_clamped πPlus πMinus V (φ k + 1)
        (fun j ↦ η (φ k + 1) j ω) (c₀ (φ k + 1) ω)) :=
      measurable_polygonalDiffPath_clamped πPlus πMinus V (φ k + 1)
        ((hc₀_meas (φ k + 1) (by omega)).mono ((ℱ (φ k + 1)).le 0) le_rfl)
        fun j ↦ (hη_meas (φ k + 1) (by omega) j).mono ((ℱ (φ k + 1)).le (j + 1)) le_rfl
    change (((P (φ k + 1)).map _).map (fun γ : C(ℝ≥0, ℝ) ↦ γ 0)) = _
    rw [Measure.map_map (ContinuousMap.measurable_eval 0) hmeas_poly]
    congr 1; ext ω; exact polygonalDiffPath_clamped_zero πPlus πMinus V (φ k + 1) _ _
  rw [hinit_eq] at hinit_sub
  have hν0 : ν.map (fun γ : C(ℝ≥0, ℝ) ↦ γ 0) = μ₀ :=
    tendsto_nhds_unique hinit_sub (hc₀_tend.comp hφ.tendsto_atTop)
  exact ⟨φ, ν, hφ, hlim, hsol, hmem, congrArg ProbabilityMeasure.toMeasure hν0⟩

end UnclampedMartingaleProblemLimit

/-! ### Weak and finite-dimensional convergence under uniqueness -/

section WeakAndFDDConvergence

/-- **Theorem 6.1 (path-space weak convergence on `C(ℝ≥0, ℝ)`, Eq. 7.12)**: under `π₊ + π₋ = 1`,
`c₀ N ∈ [-1, 1]` a.s., initial convergence `c₀ (n + 1) →ᵈ ζ · 0`, and uniqueness in law for the
binary diffusion martingale problem on `C³_b(ℝ)` inside `[-1, 1]`, the clamped polygonal paths
`polygonalDiffPath_clamped` converge in distribution on `C(ℝ≥0, ℝ)` to `ζ`. -/
theorem thm6_1_tendstoInDistribution_of_unique {πPlus πMinus V M₄ : ℝ} (hπ : πPlus + πMinus = 1)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)}
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    (ℱ : (N : ℕ) → Filtration ℕ (mΩ N))
    (c₀ : (N : ℕ) → Ω N → ℝ) (hc₀_meas : ∀ N ≥ 1, Measurable[ℱ N 0] (c₀ N))
    (hc₀_mem : ∀ N ≥ 1, ∀ᵐ ω ∂P N, c₀ N ω ∈ Set.Icc (-1 : ℝ) 1)
    (η : (N : ℕ) → ℕ → Ω N → ℝ)
    (hη_meas : ∀ N ≥ 1, ∀ j, Measurable[ℱ N (j + 1)] (η N j))
    (hη_indep : ∀ N ≥ 1, ∀ k, Indep (MeasurableSpace.comap (η N k) inferInstance) (ℱ N k) (P N))
    (hη_mean : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ∂P N = 0)
    (hη_var : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ^ 2 ∂P N = 1)
    (hη_mem4 : ∀ N ≥ 1, ∀ k, MemLp (η N k) 4 (P N))
    (hη_m4 : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ^ 4 ∂P N ≤ M₄)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ζ : Ω' → C(ℝ≥0, ℝ)) (hζ_meas : Measurable ζ)
    (hc₀_tend : TendstoInDistribution (fun n ω ↦ c₀ (n + 1) ω) atTop
      (fun ω' ↦ ζ ω' 0) (fun n ↦ P (n + 1)) P')
    (hζ_sol : ProbabilityTheory.IsMartingaleProblemSolution
      (ProbabilityTheory.itoGenerator (-binaryDrift πPlus πMinus V)
        (binaryDiffCoeff πPlus πMinus V))
      {f | IsContDiffThreeBounded f} (ProbabilityTheory.pathFiltration ℝ)
      (fun (t : ℝ≥0) (γ : C(ℝ≥0, ℝ)) ↦ γ t) (P'.map ζ))
    (hζ_mem : ∀ᵐ ω' ∂P', ∀ t : ℝ≥0, ζ ω' t ∈ Set.Icc (-1 : ℝ) 1)
    (huniq : ∀ μ₁ μ₂ : ProbabilityMeasure C(ℝ≥0, ℝ),
      ProbabilityTheory.IsMartingaleProblemSolution
        (ProbabilityTheory.itoGenerator (-binaryDrift πPlus πMinus V)
          (binaryDiffCoeff πPlus πMinus V))
        {f | IsContDiffThreeBounded f} (ProbabilityTheory.pathFiltration ℝ)
        (fun (t : ℝ≥0) (γ : C(ℝ≥0, ℝ)) ↦ γ t) (μ₁ : Measure C(ℝ≥0, ℝ)) →
      ProbabilityTheory.IsMartingaleProblemSolution
        (ProbabilityTheory.itoGenerator (-binaryDrift πPlus πMinus V)
          (binaryDiffCoeff πPlus πMinus V))
        {f | IsContDiffThreeBounded f} (ProbabilityTheory.pathFiltration ℝ)
        (fun (t : ℝ≥0) (γ : C(ℝ≥0, ℝ)) ↦ γ t) (μ₂ : Measure C(ℝ≥0, ℝ)) →
      (μ₁ : Measure C(ℝ≥0, ℝ)).map (fun γ ↦ γ 0) =
        (μ₂ : Measure C(ℝ≥0, ℝ)).map (fun γ ↦ γ 0) →
      (∀ᵐ γ ∂(μ₁ : Measure C(ℝ≥0, ℝ)), ∀ t : ℝ≥0, γ t ∈ Set.Icc (-1 : ℝ) 1) →
      (∀ᵐ γ ∂(μ₂ : Measure C(ℝ≥0, ℝ)), ∀ t : ℝ≥0, γ t ∈ Set.Icc (-1 : ℝ) 1) →
      μ₁ = μ₂) :
    TendstoInDistribution (fun n ω ↦
      polygonalDiffPath_clamped πPlus πMinus V (n + 1) (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω))
      atTop ζ (fun n ↦ P (n + 1)) P' := by
  have htight := thm6_1_polygonal_tightness_of_mem_Icc πPlus πMinus V M₄ ℱ c₀ hc₀_meas hc₀_mem
    η hη_meas hη_indep hη_mean hη_var hη_mem4 hη_m4
  have hpoly_aem : ∀ n : ℕ, AEMeasurable (fun ω ↦
      polygonalDiffPath_clamped πPlus πMinus V (n + 1) (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω))
      (P (n + 1)) := fun n ↦
    (measurable_polygonalDiffPath_clamped πPlus πMinus V (n + 1)
      ((hc₀_meas (n + 1) (by omega)).mono ((ℱ (n + 1)).le 0) le_rfl)
      fun j ↦ (hη_meas (n + 1) (by omega) j).mono ((ℱ (n + 1)).le (j + 1)) le_rfl).aemeasurable
  refine MeasureTheory.tendstoInDistribution_of_isTightMeasureSet_of_subseq hpoly_aem
    hζ_meas.aemeasurable htight fun φ ν hφ hlim ↦ ?_
  obtain ⟨hν_sol, hν_mem⟩ := thm6_1_martingale_problem_of_subseq hπ ℱ c₀ hc₀_meas hc₀_mem
    η hη_meas hη_indep hη_mean hη_var hη_mem4 hη_m4 hφ ν hlim
  have hinit_sub : Tendsto (fun k ↦ ((P (φ k + 1)).map (c₀ (φ k + 1))).toProbabilityMeasure)
      atTop (𝓝 (ν.map (fun γ : C(ℝ≥0, ℝ) ↦ γ 0))) := by
    have hmap :=
      (ProbabilityMeasure.continuous_map (continuous_eval_const 0)).tendsto ν |>.comp hlim
    refine hmap.congr fun k ↦ ProbabilityMeasure.toMeasure_injective ?_
    change (((P (φ k + 1)).map _).map (fun γ : C(ℝ≥0, ℝ) ↦ γ 0)) = _
    have hmp : Measurable (fun ω ↦ polygonalDiffPath_clamped πPlus πMinus V (φ k + 1)
        (fun j ↦ η (φ k + 1) j ω) (c₀ (φ k + 1) ω)) :=
      measurable_polygonalDiffPath_clamped πPlus πMinus V (φ k + 1)
        ((hc₀_meas (φ k + 1) (by omega)).mono ((ℱ (φ k + 1)).le 0) le_rfl)
        fun j ↦ (hη_meas (φ k + 1) (by omega) j).mono ((ℱ (φ k + 1)).le (j + 1)) le_rfl
    rw [Measure.map_map (ContinuousMap.measurable_eval 0) hmp]
    congr 1; ext ω; exact polygonalDiffPath_clamped_zero πPlus πMinus V (φ k + 1) _ _
  have hinit_eq : (ν : Measure C(ℝ≥0, ℝ)).map (fun γ ↦ γ 0) =
      (P'.map ζ).map (fun γ ↦ γ 0) := by
    have heq_prob : ν.map (fun γ : C(ℝ≥0, ℝ) ↦ γ 0) =
        (P'.map (fun ω' ↦ ζ ω' 0)).toProbabilityMeasure :=
      tendsto_nhds_unique hinit_sub (hc₀_tend.tendsto.comp hφ.tendsto_atTop)
    have h0 : ((P'.map ζ).map (fun γ : C(ℝ≥0, ℝ) ↦ γ 0)) = P'.map (fun ω' ↦ ζ ω' 0) :=
      Measure.map_map (ContinuousMap.measurable_eval 0) hζ_meas
    rw [h0]; exact congrArg ProbabilityMeasure.toMeasure heq_prob
  have hζ_mem' : ∀ᵐ γ ∂(P'.map ζ), ∀ t : ℝ≥0, γ t ∈ Set.Icc (-1 : ℝ) 1 := by
    let S : Set C(ℝ≥0, ℝ) := {γ | ∀ t : ℝ≥0, γ t ∈ Set.Icc (-1 : ℝ) 1}
    have hS_closed : IsClosed S := by
      have hS_eq : S = ⋂ t : ℝ≥0, (fun γ : C(ℝ≥0, ℝ) ↦ γ t) ⁻¹' Set.Icc (-1 : ℝ) 1 := by
        ext γ; simp [S]
      rw [hS_eq]
      exact isClosed_iInter fun t ↦ isClosed_Icc.preimage (continuous_eval_const t)
    exact (ae_map_iff hζ_meas.aemeasurable hS_closed.measurableSet).mpr hζ_mem
  have hν_eq := huniq ν (P'.map ζ).toProbabilityMeasure hν_sol hζ_sol
    (by simpa using hinit_eq) hν_mem (by simpa using hζ_mem')
  exact congrArg ProbabilityMeasure.toMeasure hν_eq

/-- **Theorem 6.1 (finite-dimensional convergence, Eq. 7.12)**: under the hypotheses of
`thm6_1_tendstoInDistribution_of_unique`, for every finite time set `I : Finset ℝ≥0`, both the
polygonal evaluations `ContinuousMap.evalFinset I ∘ polygonalDiffPath_clamped` and the
piecewise-constant step path `i ↦ clampedDiscreteDiffChain ... (gridStage (n + 1) i)` converge in
distribution to `ContinuousMap.evalFinset I ∘ ζ`. -/
theorem thm6_1_tendstoInDistribution_fdd_of_unique {πPlus πMinus V M₄ : ℝ} (hπ : πPlus + πMinus = 1)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)}
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    (ℱ : (N : ℕ) → Filtration ℕ (mΩ N))
    (c₀ : (N : ℕ) → Ω N → ℝ) (hc₀_meas : ∀ N ≥ 1, Measurable[ℱ N 0] (c₀ N))
    (hc₀_mem : ∀ N ≥ 1, ∀ᵐ ω ∂P N, c₀ N ω ∈ Set.Icc (-1 : ℝ) 1)
    (η : (N : ℕ) → ℕ → Ω N → ℝ)
    (hη_meas : ∀ N ≥ 1, ∀ j, Measurable[ℱ N (j + 1)] (η N j))
    (hη_indep : ∀ N ≥ 1, ∀ k, Indep (MeasurableSpace.comap (η N k) inferInstance) (ℱ N k) (P N))
    (hη_mean : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ∂P N = 0)
    (hη_var : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ^ 2 ∂P N = 1)
    (hη_mem4 : ∀ N ≥ 1, ∀ k, MemLp (η N k) 4 (P N))
    (hη_m4 : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ^ 4 ∂P N ≤ M₄)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ζ : Ω' → C(ℝ≥0, ℝ)) (hζ_meas : Measurable ζ)
    (hc₀_tend : TendstoInDistribution (fun n ω ↦ c₀ (n + 1) ω) atTop
      (fun ω' ↦ ζ ω' 0) (fun n ↦ P (n + 1)) P')
    (hζ_sol : ProbabilityTheory.IsMartingaleProblemSolution
      (ProbabilityTheory.itoGenerator (-binaryDrift πPlus πMinus V)
        (binaryDiffCoeff πPlus πMinus V))
      {f | IsContDiffThreeBounded f} (ProbabilityTheory.pathFiltration ℝ)
      (fun (t : ℝ≥0) (γ : C(ℝ≥0, ℝ)) ↦ γ t) (P'.map ζ))
    (hζ_mem : ∀ᵐ ω' ∂P', ∀ t : ℝ≥0, ζ ω' t ∈ Set.Icc (-1 : ℝ) 1)
    (huniq : ∀ μ₁ μ₂ : ProbabilityMeasure C(ℝ≥0, ℝ),
      ProbabilityTheory.IsMartingaleProblemSolution
        (ProbabilityTheory.itoGenerator (-binaryDrift πPlus πMinus V)
          (binaryDiffCoeff πPlus πMinus V))
        {f | IsContDiffThreeBounded f} (ProbabilityTheory.pathFiltration ℝ)
        (fun (t : ℝ≥0) (γ : C(ℝ≥0, ℝ)) ↦ γ t) (μ₁ : Measure C(ℝ≥0, ℝ)) →
      ProbabilityTheory.IsMartingaleProblemSolution
        (ProbabilityTheory.itoGenerator (-binaryDrift πPlus πMinus V)
          (binaryDiffCoeff πPlus πMinus V))
        {f | IsContDiffThreeBounded f} (ProbabilityTheory.pathFiltration ℝ)
        (fun (t : ℝ≥0) (γ : C(ℝ≥0, ℝ)) ↦ γ t) (μ₂ : Measure C(ℝ≥0, ℝ)) →
      (μ₁ : Measure C(ℝ≥0, ℝ)).map (fun γ ↦ γ 0) =
        (μ₂ : Measure C(ℝ≥0, ℝ)).map (fun γ ↦ γ 0) →
      (∀ᵐ γ ∂(μ₁ : Measure C(ℝ≥0, ℝ)), ∀ t : ℝ≥0, γ t ∈ Set.Icc (-1 : ℝ) 1) →
      (∀ᵐ γ ∂(μ₂ : Measure C(ℝ≥0, ℝ)), ∀ t : ℝ≥0, γ t ∈ Set.Icc (-1 : ℝ) 1) →
      μ₁ = μ₂)
    (I : Finset ℝ≥0) :
    TendstoInDistribution (fun n ω ↦ ContinuousMap.evalFinset I
      (polygonalDiffPath_clamped πPlus πMinus V (n + 1) (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω)))
      atTop (ContinuousMap.evalFinset I ∘ ζ) (fun n ↦ P (n + 1)) P' ∧
    TendstoInDistribution (fun n ω (i : I) ↦ clampedDiscreteDiffChain πPlus πMinus V (n + 1)
      (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω) (gridStage (n + 1) i.1))
      atTop (ContinuousMap.evalFinset I ∘ ζ) (fun n ↦ P (n + 1)) P' := by
  have hpoly := thm6_1_tendstoInDistribution_of_unique hπ ℱ c₀ hc₀_meas hc₀_mem η hη_meas hη_indep
    hη_mean hη_var hη_mem4 hη_m4 ζ hζ_meas hc₀_tend hζ_sol hζ_mem huniq
  have hfdd_poly : TendstoInDistribution (fun n ω ↦ ContinuousMap.evalFinset I
      (polygonalDiffPath_clamped πPlus πMinus V (n + 1) (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω)))
      atTop (ContinuousMap.evalFinset I ∘ ζ) (fun n ↦ P (n + 1)) P' :=
    hpoly.continuous_comp (ContinuousMap.continuous_evalFinset I)
  refine ⟨hfdd_poly, ?_⟩
  have hstep_aem : ∀ n : ℕ, AEMeasurable (fun ω (i : I) ↦
      clampedDiscreteDiffChain πPlus πMinus V (n + 1)
        (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω) (gridStage (n + 1) i.1)) (P (n + 1)) := fun n ↦ by
    refine (measurable_pi_iff.mpr fun i ↦ ?_).aemeasurable
    exact (measurable_clampedDiscreteDiffChain (ℱ (n + 1)) πPlus πMinus V (n + 1)
      (hc₀_meas (n + 1) (by omega)) (hη_meas (n + 1) (by omega)) _).mono
      ((ℱ (n + 1)).le _) le_rfl
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge' hfdd_poly hstep_aem
    fun ε hε ↦ ?_
  let B₀ : ℝ := 2 * |V| * (1 + |πPlus|) * (1 + |πMinus|)
  have hev : ∀ᶠ n : ℕ in atTop, (1 / ((n + 1 : ℕ) : ℝ)) * B₀ ≤ ε / 2 := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n + 1 : ℕ) : ℝ)) * B₀) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, zero_mul] using
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).mul_const B₀
    exact h0.eventually_le_const (half_pos hε)
  have hbd_ev : ∀ᶠ n : ℕ in atTop,
      (P (n + 1)) {ω | ε ≤ dist (fun i : I ↦ clampedDiscreteDiffChain πPlus πMinus V (n + 1)
        (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω) (gridStage (n + 1) i.1))
        (ContinuousMap.evalFinset I (polygonalDiffPath_clamped πPlus πMinus V (n + 1)
          (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω)))} ≤
      ENNReal.ofReal ((I.card : ℝ) / ((ε / 2) ^ 2 * ((n + 1 : ℕ) : ℝ))) := by
    filter_upwards [hev] with n hn
    let M := n + 1
    have hM : 1 ≤ M := Nat.succ_pos n
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    let E : I → Set (Ω M) := fun i ↦ {ω | (ε / 2) ^ 2 * (M : ℝ) ≤ η M (gridStage M i.1) ω ^ 2}
    have hsub : {ω | ε ≤ dist (fun i : I ↦ clampedDiscreteDiffChain πPlus πMinus V M
          (fun j ↦ η M j ω) (c₀ M ω) (gridStage M i.1))
          (ContinuousMap.evalFinset I (polygonalDiffPath_clamped πPlus πMinus V M
            (fun j ↦ η M j ω) (c₀ M ω)))} ⊆ ⋃ i : I, E i := fun ω hω ↦ by
      rw [Set.mem_ofPred_eq] at hω
      have h_ex : ∃ i : I, ε ≤ dist (clampedDiscreteDiffChain πPlus πMinus V M
          (fun j ↦ η M j ω) (c₀ M ω) (gridStage M i.1))
          (polygonalDiffPath_clamped πPlus πMinus V M (fun j ↦ η M j ω) (c₀ M ω) i.1) := by
        by_contra hnot; push Not at hnot
        exact not_lt_of_ge hω ((dist_pi_lt_iff hε).mpr fun i ↦ by
          simpa [ContinuousMap.evalFinset_apply] using hnot i)
      obtain ⟨i, hi⟩ := h_ex
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      rw [Set.mem_ofPred_eq]
      have hpt := dist_clampedStep_polygonalDiffPath_clamped_le πPlus πMinus V M
        (fun j ↦ η M j ω) (c₀ M ω) i.1
      have h1 : ε / 2 ≤ (1 / Real.sqrt (M : ℝ)) * |η M (gridStage M i.1) ω| := by linarith
      have hsq : (ε / 2) ^ 2 ≤ ((1 / Real.sqrt (M : ℝ)) * |η M (gridStage M i.1) ω|) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, one_div_pow, Real.sq_sqrt hM_pos.le, one_div, sq_abs] at hsq
      calc (ε / 2) ^ 2 * (M : ℝ)
          ≤ ((M : ℝ)⁻¹ * η M (gridStage M i.1) ω ^ 2) * (M : ℝ) :=
            mul_le_mul_of_nonneg_right hsq hM_pos.le
        _ = η M (gridStage M i.1) ω ^ 2 := by field_simp [hM_pos.ne']
    have hEi_bd : ∀ i : I, P M (E i) ≤ ENNReal.ofReal (1 / ((ε / 2) ^ 2 * (M : ℝ))) := fun i ↦ by
      have hη2_int : Integrable (fun ω ↦ η M (gridStage M i.1) ω ^ 2) (P M) :=
        ((hη_mem4 M hM (gridStage M i.1)).mono_exponent (by norm_num)).integrable_sq
      have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg _)
        hη2_int ((ε / 2) ^ 2 * (M : ℝ))
      have hreal : (P M).real (E i) ≤ 1 / ((ε / 2) ^ 2 * (M : ℝ)) := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact hmk.trans_eq (hη_var M hM (gridStage M i.1))
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal hreal
    calc P M _ ≤ P M (⋃ i : I, E i) := measure_mono hsub
      _ ≤ ∑ i : I, P M (E i) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _ : I, ENNReal.ofReal (1 / ((ε / 2) ^ 2 * (M : ℝ))) :=
          Finset.sum_le_sum fun i _ ↦ hEi_bd i
      _ = (I.card : ℝ≥0∞) * ENNReal.ofReal (1 / ((ε / 2) ^ 2 * (M : ℝ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((I.card : ℝ) / ((ε / 2) ^ 2 * (M : ℝ))) := by
          rw [← ENNReal.ofReal_natCast I.card, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            mul_one_div]
  have h_rhs0 : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal ((I.card : ℝ) / ((ε / 2) ^ 2 * ((n + 1 : ℕ) : ℝ)))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.continuous_ofReal.tendsto 0 |>.comp ?_
    have hdiv : (fun n : ℕ ↦ (I.card : ℝ) / ((ε / 2) ^ 2 * ((n + 1 : ℕ) : ℝ))) =
        fun n : ℕ ↦ ((I.card : ℝ) / (ε / 2) ^ 2) / ((n + 1 : ℕ) : ℝ) := funext fun n ↦ by ring
    rw [hdiv]
    exact (tendsto_const_nhds (x := (I.card : ℝ) / (ε / 2) ^ 2)).div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rhs0
    (.of_forall fun _ ↦ bot_le) hbd_ev

/-- **Theorem 6.1 (unclamped path-space weak convergence)**: when the unclamped chain
`discreteDiffChain` stays inside `[-1, 1]` almost surely at all steps, `polygonalDiffPath`
coincides with `polygonalDiffPath_clamped` a.s. and converges in distribution on `C(ℝ≥0, ℝ)`
to `ζ`. -/
theorem thm6_1_unclamped_tendstoInDistribution_of_unique {πPlus πMinus V M₄ : ℝ}
    (hπ : πPlus + πMinus = 1)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)}
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    (ℱ : (N : ℕ) → Filtration ℕ (mΩ N))
    (c₀ : (N : ℕ) → Ω N → ℝ) (hc₀_meas : ∀ N ≥ 1, Measurable[ℱ N 0] (c₀ N))
    (η : (N : ℕ) → ℕ → Ω N → ℝ)
    (hη_meas : ∀ N ≥ 1, ∀ j, Measurable[ℱ N (j + 1)] (η N j))
    (hη_indep : ∀ N ≥ 1, ∀ k, Indep (MeasurableSpace.comap (η N k) inferInstance) (ℱ N k) (P N))
    (hη_mean : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ∂P N = 0)
    (hη_var : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ^ 2 ∂P N = 1)
    (hη_mem4 : ∀ N ≥ 1, ∀ k, MemLp (η N k) 4 (P N))
    (hη_m4 : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ^ 4 ∂P N ≤ M₄)
    (hmem : ∀ N ≥ 1, ∀ᵐ ω ∂P N, ∀ k : ℕ,
      discreteDiffChain πPlus πMinus V N (fun j ↦ η N j ω) (c₀ N ω) k ∈ Set.Icc (-1 : ℝ) 1)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ζ : Ω' → C(ℝ≥0, ℝ)) (hζ_meas : Measurable ζ)
    (hc₀_tend : TendstoInDistribution (fun n ω ↦ c₀ (n + 1) ω) atTop
      (fun ω' ↦ ζ ω' 0) (fun n ↦ P (n + 1)) P')
    (hζ_sol : ProbabilityTheory.IsMartingaleProblemSolution
      (ProbabilityTheory.itoGenerator (-binaryDrift πPlus πMinus V)
        (binaryDiffCoeff πPlus πMinus V))
      {f | IsContDiffThreeBounded f} (ProbabilityTheory.pathFiltration ℝ)
      (fun (t : ℝ≥0) (γ : C(ℝ≥0, ℝ)) ↦ γ t) (P'.map ζ))
    (hζ_mem : ∀ᵐ ω' ∂P', ∀ t : ℝ≥0, ζ ω' t ∈ Set.Icc (-1 : ℝ) 1)
    (huniq : ∀ μ₁ μ₂ : ProbabilityMeasure C(ℝ≥0, ℝ),
      ProbabilityTheory.IsMartingaleProblemSolution
        (ProbabilityTheory.itoGenerator (-binaryDrift πPlus πMinus V)
          (binaryDiffCoeff πPlus πMinus V))
        {f | IsContDiffThreeBounded f} (ProbabilityTheory.pathFiltration ℝ)
        (fun (t : ℝ≥0) (γ : C(ℝ≥0, ℝ)) ↦ γ t) (μ₁ : Measure C(ℝ≥0, ℝ)) →
      ProbabilityTheory.IsMartingaleProblemSolution
        (ProbabilityTheory.itoGenerator (-binaryDrift πPlus πMinus V)
          (binaryDiffCoeff πPlus πMinus V))
        {f | IsContDiffThreeBounded f} (ProbabilityTheory.pathFiltration ℝ)
        (fun (t : ℝ≥0) (γ : C(ℝ≥0, ℝ)) ↦ γ t) (μ₂ : Measure C(ℝ≥0, ℝ)) →
      (μ₁ : Measure C(ℝ≥0, ℝ)).map (fun γ ↦ γ 0) =
        (μ₂ : Measure C(ℝ≥0, ℝ)).map (fun γ ↦ γ 0) →
      (∀ᵐ γ ∂(μ₁ : Measure C(ℝ≥0, ℝ)), ∀ t : ℝ≥0, γ t ∈ Set.Icc (-1 : ℝ) 1) →
      (∀ᵐ γ ∂(μ₂ : Measure C(ℝ≥0, ℝ)), ∀ t : ℝ≥0, γ t ∈ Set.Icc (-1 : ℝ) 1) →
      μ₁ = μ₂) :
    TendstoInDistribution (fun n ω ↦
      polygonalDiffPath πPlus πMinus V (n + 1) (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω))
      atTop ζ (fun n ↦ P (n + 1)) P' := by
  have hc₀_mem : ∀ N ≥ 1, ∀ᵐ ω ∂P N, c₀ N ω ∈ Set.Icc (-1 : ℝ) 1 := fun N hN ↦
    (hmem N hN).mono fun ω hω ↦ by simpa [discreteDiffChain_zero] using hω 0
  have hcl := thm6_1_tendstoInDistribution_of_unique hπ ℱ c₀ hc₀_meas hc₀_mem η hη_meas hη_indep
    hη_mean hη_var hη_mem4 hη_m4 ζ hζ_meas hc₀_tend hζ_sol hζ_mem huniq
  have hpoly_aem : ∀ n : ℕ, AEMeasurable (fun ω ↦
      polygonalDiffPath πPlus πMinus V (n + 1) (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω))
      (P (n + 1)) := fun n ↦
    (measurable_polygonalDiffPath πPlus πMinus V (n + 1)
      ((hc₀_meas (n + 1) (by omega)).mono ((ℱ (n + 1)).le 0) le_rfl)
      fun j ↦ (hη_meas (n + 1) (by omega) j).mono ((ℱ (n + 1)).le (j + 1)) le_rfl).aemeasurable
  refine ⟨hpoly_aem, hζ_meas.aemeasurable, ?_⟩
  have hcongr : ∀ n : ℕ, ((P (n + 1)).map (fun ω ↦
      polygonalDiffPath πPlus πMinus V (n + 1) (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω))) =
      ((P (n + 1)).map (fun ω ↦ polygonalDiffPath_clamped πPlus πMinus V (n + 1)
        (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω))) := fun n ↦ by
    refine Measure.map_congr ?_
    filter_upwards [hmem (n + 1) (by omega)] with ω hω
    exact (polygonalDiffPath_clamped_eq_polygonalDiffPath πPlus πMinus V (n + 1)
      (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω) hω).symm
  refine hcl.tendsto.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  simpa using (hcongr n).symm

/-- **Theorem 6.1 (unclamped finite-dimensional convergence)**: when the unclamped chain
`discreteDiffChain` stays inside `[-1, 1]` almost surely at all steps, both `polygonalDiffPath`
evaluations and the piecewise-constant step process `discreteDiffStepPath` converge in all
finite-dimensional distributions to `ContinuousMap.evalFinset I ∘ ζ`. -/
theorem thm6_1_unclamped_tendstoInDistribution_fdd_of_unique {πPlus πMinus V M₄ : ℝ}
    (hπ : πPlus + πMinus = 1)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)}
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    (ℱ : (N : ℕ) → Filtration ℕ (mΩ N))
    (c₀ : (N : ℕ) → Ω N → ℝ) (hc₀_meas : ∀ N ≥ 1, Measurable[ℱ N 0] (c₀ N))
    (η : (N : ℕ) → ℕ → Ω N → ℝ)
    (hη_meas : ∀ N ≥ 1, ∀ j, Measurable[ℱ N (j + 1)] (η N j))
    (hη_indep : ∀ N ≥ 1, ∀ k, Indep (MeasurableSpace.comap (η N k) inferInstance) (ℱ N k) (P N))
    (hη_mean : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ∂P N = 0)
    (hη_var : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ^ 2 ∂P N = 1)
    (hη_mem4 : ∀ N ≥ 1, ∀ k, MemLp (η N k) 4 (P N))
    (hη_m4 : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ^ 4 ∂P N ≤ M₄)
    (hmem : ∀ N ≥ 1, ∀ᵐ ω ∂P N, ∀ k : ℕ,
      discreteDiffChain πPlus πMinus V N (fun j ↦ η N j ω) (c₀ N ω) k ∈ Set.Icc (-1 : ℝ) 1)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ζ : Ω' → C(ℝ≥0, ℝ)) (hζ_meas : Measurable ζ)
    (hc₀_tend : TendstoInDistribution (fun n ω ↦ c₀ (n + 1) ω) atTop
      (fun ω' ↦ ζ ω' 0) (fun n ↦ P (n + 1)) P')
    (hζ_sol : ProbabilityTheory.IsMartingaleProblemSolution
      (ProbabilityTheory.itoGenerator (-binaryDrift πPlus πMinus V)
        (binaryDiffCoeff πPlus πMinus V))
      {f | IsContDiffThreeBounded f} (ProbabilityTheory.pathFiltration ℝ)
      (fun (t : ℝ≥0) (γ : C(ℝ≥0, ℝ)) ↦ γ t) (P'.map ζ))
    (hζ_mem : ∀ᵐ ω' ∂P', ∀ t : ℝ≥0, ζ ω' t ∈ Set.Icc (-1 : ℝ) 1)
    (huniq : ∀ μ₁ μ₂ : ProbabilityMeasure C(ℝ≥0, ℝ),
      ProbabilityTheory.IsMartingaleProblemSolution
        (ProbabilityTheory.itoGenerator (-binaryDrift πPlus πMinus V)
          (binaryDiffCoeff πPlus πMinus V))
        {f | IsContDiffThreeBounded f} (ProbabilityTheory.pathFiltration ℝ)
        (fun (t : ℝ≥0) (γ : C(ℝ≥0, ℝ)) ↦ γ t) (μ₁ : Measure C(ℝ≥0, ℝ)) →
      ProbabilityTheory.IsMartingaleProblemSolution
        (ProbabilityTheory.itoGenerator (-binaryDrift πPlus πMinus V)
          (binaryDiffCoeff πPlus πMinus V))
        {f | IsContDiffThreeBounded f} (ProbabilityTheory.pathFiltration ℝ)
        (fun (t : ℝ≥0) (γ : C(ℝ≥0, ℝ)) ↦ γ t) (μ₂ : Measure C(ℝ≥0, ℝ)) →
      (μ₁ : Measure C(ℝ≥0, ℝ)).map (fun γ ↦ γ 0) =
        (μ₂ : Measure C(ℝ≥0, ℝ)).map (fun γ ↦ γ 0) →
      (∀ᵐ γ ∂(μ₁ : Measure C(ℝ≥0, ℝ)), ∀ t : ℝ≥0, γ t ∈ Set.Icc (-1 : ℝ) 1) →
      (∀ᵐ γ ∂(μ₂ : Measure C(ℝ≥0, ℝ)), ∀ t : ℝ≥0, γ t ∈ Set.Icc (-1 : ℝ) 1) →
      μ₁ = μ₂)
    (I : Finset ℝ≥0) :
    TendstoInDistribution (fun n ω ↦ ContinuousMap.evalFinset I
      (polygonalDiffPath πPlus πMinus V (n + 1) (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω)))
      atTop (ContinuousMap.evalFinset I ∘ ζ) (fun n ↦ P (n + 1)) P' ∧
    TendstoInDistribution (fun n ω (i : I) ↦ discreteDiffStepPath πPlus πMinus V (n + 1)
      (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω) i.1)
      atTop (ContinuousMap.evalFinset I ∘ ζ) (fun n ↦ P (n + 1)) P' := by
  have hc₀_mem : ∀ N ≥ 1, ∀ᵐ ω ∂P N, c₀ N ω ∈ Set.Icc (-1 : ℝ) 1 := fun N hN ↦
    (hmem N hN).mono fun ω hω ↦ by simpa [discreteDiffChain_zero] using hω 0
  have hpoly := thm6_1_unclamped_tendstoInDistribution_of_unique hπ ℱ c₀ hc₀_meas η hη_meas
    hη_indep hη_mean hη_var hη_mem4 hη_m4 hmem ζ hζ_meas hc₀_tend hζ_sol hζ_mem huniq
  have hfdd_cl := (thm6_1_tendstoInDistribution_fdd_of_unique hπ ℱ c₀ hc₀_meas hc₀_mem η hη_meas
    hη_indep hη_mean hη_var hη_mem4 hη_m4 ζ hζ_meas hc₀_tend hζ_sol hζ_mem huniq I).2
  refine ⟨hpoly.continuous_comp (ContinuousMap.continuous_evalFinset I), ?_⟩
  have hstep_aem : ∀ n : ℕ, AEMeasurable (fun ω (i : I) ↦
      discreteDiffStepPath πPlus πMinus V (n + 1)
        (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω) i.1) (P (n + 1)) := fun n ↦ by
    refine (measurable_pi_iff.mpr fun i ↦ ?_).aemeasurable
    simp only [discreteDiffStepPath_apply]
    exact measurable_discreteDiffChain πPlus πMinus V (n + 1)
      ((hc₀_meas (n + 1) (by omega)).mono ((ℱ (n + 1)).le 0) le_rfl)
      (fun j ↦ (hη_meas (n + 1) (by omega) j).mono ((ℱ (n + 1)).le (j + 1)) le_rfl) _
  refine ⟨hstep_aem, hfdd_cl.aemeasurable_limit, ?_⟩
  have hcongr : ∀ n : ℕ, ((P (n + 1)).map (fun ω (i : I) ↦
      discreteDiffStepPath πPlus πMinus V (n + 1) (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω) i.1)) =
      ((P (n + 1)).map (fun ω (i : I) ↦ clampedDiscreteDiffChain πPlus πMinus V (n + 1)
        (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω) (gridStage (n + 1) i.1))) := fun n ↦ by
    refine Measure.map_congr ?_
    filter_upwards [hmem (n + 1) (by omega)] with ω hω
    ext i; simp only [discreteDiffStepPath_apply]
    exact (clampedDiscreteDiffChain_eq_discreteDiffChain πPlus πMinus V (n + 1)
      (fun j ↦ η (n + 1) j ω) (c₀ (n + 1) ω) _ fun j _ ↦ hω j).symm
  refine hfdd_cl.tendsto.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  simpa using (hcongr n).symm

end WeakAndFDDConvergence

/-! ### Concrete Rademacher witness and non-degeneracy -/

section ConcreteWitness

private noncomputable def rademacherMeasure' : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1)

private instance instIsProbRademacher : IsProbabilityMeasure rademacherMeasure' :=
  ⟨by simp [rademacherMeasure', ENNReal.inv_two_add_inv_two]⟩

private lemma integral_rademacherMeasure' (f : ℝ → ℝ) :
    ∫ x, f x ∂rademacherMeasure' = (1 / 2 : ℝ) * f 1 + (1 / 2 : ℝ) * f (-1) := by
  rw [rademacherMeasure', integral_add_measure ((integrable_dirac (by simp)).smul_measure
      (by norm_num)) ((integrable_dirac (by simp)).smul_measure (by norm_num)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [smul_eq_mul]

private noncomputable def rademacherFiltration' :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) where
  seq k := ⨆ j ∈ Set.Iio k, MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω j) inferInstance
  mono' _ _ hkm := biSup_mono fun j (hj : j < _) ↦ lt_of_lt_of_le hj hkm
  le' _ := iSup₂_le fun j _ ↦ (measurable_pi_apply j).comap_le

private lemma isContDiffThreeBounded_cos : IsContDiffThreeBounded Real.cos := by
  have h2 := ProbabilityTheory.isContDiffTwoBounded_cos
  refine ⟨Real.contDiff_cos, h2.2.1, h2.2.2.1, h2.2.2.2, ⟨1, fun x ↦ ?_⟩⟩
  have h1 : deriv Real.cos = -Real.sin := funext fun y ↦ (Real.hasDerivAt_cos y).deriv
  have h2' : deriv (-Real.sin) = -Real.cos :=
    funext fun y ↦ (Real.hasDerivAt_sin y).neg.deriv
  have h3 : deriv (-Real.cos) x = Real.sin x := by
    simp [(Real.hasDerivAt_cos x).neg.deriv]
  rw [h1, h2', h3]
  exact Real.abs_sin_le_one x

/-- **Non-vacuity and non-degeneracy witness for Section 7**: on the canonical Rademacher product
space with parameters `π₊ = 3 / 4`, `π₋ = 1 / 4`, `V = 2`, and initial state `c₀ = 0`, there exists
a subsequential weak limit `ν : ProbabilityMeasure C(ℝ≥0, ℝ)` of `polygonalDiffPath_clamped` that
solves the `C³_b(ℝ)` martingale problem for `itoGenerator (-binaryDrift (3/4) (1/4) 2)
(binaryDiffCoeff (3/4) (1/4) 2)`, remains inside `[-1, 1]` almost surely, starts at `δ₀`, and
differs from every deterministic constant-path Dirac measure (established via `Real.cos` and
`(itoGenerator ... Real.cos) 0 = -255 / 512`). -/
theorem exists_thm6_1_witness :
    ∃ ν : ProbabilityMeasure C(ℝ≥0, ℝ),
      ProbabilityTheory.IsMartingaleProblemSolution
        (ProbabilityTheory.itoGenerator (-binaryDrift (3 / 4) (1 / 4) 2)
          (binaryDiffCoeff (3 / 4) (1 / 4) 2))
        {f | IsContDiffThreeBounded f} (ProbabilityTheory.pathFiltration ℝ)
        (fun (t : ℝ≥0) (γ : C(ℝ≥0, ℝ)) ↦ γ t) (ν : Measure C(ℝ≥0, ℝ)) ∧
      (∀ᵐ γ ∂(ν : Measure C(ℝ≥0, ℝ)), ∀ t : ℝ≥0, γ t ∈ Set.Icc (-1 : ℝ) 1) ∧
      (ν : Measure C(ℝ≥0, ℝ)).map (fun γ ↦ γ 0) = Measure.dirac 0 ∧
      (∀ c : ℝ, (ν : Measure C(ℝ≥0, ℝ)) ≠ Measure.dirac (ContinuousMap.const ℝ≥0 c)) := by
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ rademacherMeasure')
  let P : ℕ → Measure (ℕ → ℝ) := fun _ ↦ P₀
  let ℱ : ℕ → Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
    fun _ ↦ rademacherFiltration'
  let c₀ : ℕ → (ℕ → ℝ) → ℝ := fun _ _ ↦ 0
  let η : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun _ j ω ↦ ω j
  have hpi : iIndepFun (fun j (ω : ℕ → ℝ) ↦ ω j) P₀ := iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hint_fn : ∀ (g : ℝ → ℝ) (_ : Measurable g) (k : ℕ),
      Integrable (fun ω : ℕ → ℝ ↦ g (ω k)) P₀ ∧
      ∫ ω : ℕ → ℝ, g (ω k) ∂P₀ = (1 / 2 : ℝ) * g 1 + (1 / 2 : ℝ) * g (-1) := fun g hg k ↦ by
    have hmap : P₀.map (fun ω : ℕ → ℝ ↦ ω k) = rademacherMeasure' :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ rademacherMeasure') k
    have hir : Integrable g rademacherMeasure' :=
      ((integrable_dirac (by simp)).smul_measure (by norm_num)).add_measure
        ((integrable_dirac (by simp)).smul_measure (by norm_num))
    exact ⟨(integrable_map_measure hg.aestronglyMeasurable
      (measurable_pi_apply k).aemeasurable).mp (hmap ▸ hir),
      by rw [← integral_map (measurable_pi_apply k).aemeasurable hg.aestronglyMeasurable,
        hmap, integral_rademacherMeasure']⟩
  have hη_meas : ∀ N ≥ 1, ∀ j, Measurable[(ℱ N) (j + 1)] (η N j) := fun _ _ j ↦
    measurable_iff_comap_le.mpr
      (le_biSup (fun i ↦ MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω i) inferInstance)
        (Nat.lt_succ_self j))
  have hη_indep : ∀ N ≥ 1, ∀ k,
      Indep (MeasurableSpace.comap (η N k) inferInstance) ((ℱ N) k) (P N) := fun _ _ k ↦ by
    have hset := hpi.indepFun_set {k} (Set.Iio k) (Set.disjoint_singleton_left.mpr (lt_irrefl k))
      measurable_pi_apply
    rw [IndepFun_iff_Indep] at hset
    refine indep_of_indep_of_le hset ?_ (iSup₂_le fun j hj ↦ ?_)
    · rw [show η 0 k = (fun f : ({k} : Set ℕ) → ℝ ↦ f ⟨k, rfl⟩) ∘
        (fun ω (i : ({k} : Set ℕ)) ↦ ω i) from rfl, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
    · rw [show (fun ω : ℕ → ℝ ↦ ω j) = (fun f : (Set.Iio k) → ℝ ↦ f ⟨j, hj⟩) ∘
        (fun ω (i : Set.Iio k) ↦ ω i) from rfl, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  have hη_mean : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ∂P N = 0 := fun _ _ k ↦ by
    rw [show (∫ ω, η 0 k ω ∂P₀) = ∫ ω, id (ω k) ∂P₀ from rfl, (hint_fn id measurable_id k).2]
    norm_num
  have hη_var : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ^ 2 ∂P N = 1 := fun _ _ k ↦ by
    rw [show (fun ω ↦ η 0 k ω ^ 2) = fun ω ↦ (ω k) ^ 2 from rfl,
      (hint_fn (· ^ 2) (measurable_id.pow_const 2) k).2]
    norm_num
  have hη_mem4 : ∀ N ≥ 1, ∀ k, MemLp (η N k) 4 (P N) := fun _ _ k ↦ by
    refine MemLp.of_bound (measurable_pi_apply k).aestronglyMeasurable 1 ?_
    have hmap : P₀.map (fun ω : ℕ → ℝ ↦ ω k) = rademacherMeasure' :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ rademacherMeasure') k
    have hnull : P₀ ((fun ω : ℕ → ℝ ↦ ω k) ⁻¹' {x : ℝ | 1 < |x|}) = 0 := by
      have hs : MeasurableSet ({x : ℝ | 1 < |x|}) :=
        measurableSet_lt measurable_const continuous_abs.measurable
      rw [← Measure.map_apply (measurable_pi_apply k) hs, hmap]
      simp [rademacherMeasure']
    rw [ae_iff]
    convert hnull using 2
    ext ω
    simp [η, Real.norm_eq_abs]
  have hη_m4 : ∀ N ≥ 1, ∀ k, ∫ ω, η N k ω ^ 4 ∂P N ≤ 1 := fun _ _ k ↦ by
    rw [show (fun ω ↦ η 0 k ω ^ 4) = fun ω ↦ (ω k) ^ 4 from rfl,
      (hint_fn (· ^ 4) (measurable_id.pow_const 4) k).2]
    norm_num
  let μ₀ : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
  have hc₀_tend : Tendsto (fun n : ℕ ↦ ((P (n + 1)).map (c₀ (n + 1))).toProbabilityMeasure)
      atTop (𝓝 μ₀) := by
    have hconst : (fun n : ℕ ↦ ((P (n + 1)).map (c₀ (n + 1))).toProbabilityMeasure) =
        fun _ ↦ μ₀ := funext fun n ↦ ProbabilityMeasure.toMeasure_injective (by simp [P, c₀, μ₀])
    rw [hconst]; exact tendsto_const_nhds
  obtain ⟨_, ν, _, _, hsol, hmem, hinit⟩ := thm6_1_exists_subseq_martingale_problem
    (V := 2) (M₄ := 1) (by norm_num : (3 / 4 : ℝ) + 1 / 4 = 1) ℱ c₀
    (fun _ _ ↦ measurable_const)
    (fun _ _ ↦ .of_forall fun _ ↦ ⟨by norm_num, by norm_num⟩) μ₀ hc₀_tend
    η hη_meas hη_indep hη_mean hη_var hη_mem4 hη_m4
  refine ⟨ν, hsol, hmem, hinit, fun c hc ↦ ?_⟩
  have hmap0 : (Measure.dirac (ContinuousMap.const ℝ≥0 c)).map (fun γ : C(ℝ≥0, ℝ) ↦ γ 0) =
      Measure.dirac c := by
    rw [Measure.map_dirac' (ContinuousMap.measurable_eval 0) _]; rfl
  have hc0 : c = 0 := by
    have hdir := hinit.symm.trans (congrArg (Measure.map fun γ : C(ℝ≥0, ℝ) ↦ γ 0) hc) |>.trans hmap0
    have hev := congrArg (fun ρ : Measure ℝ ↦ ρ {0}) hdir
    by_contra hne
    simp [μ₀, Ne.symm hne] at hev
  subst hc0
  have hcos_int : ∀ r : ℝ≥0,
      Integrable (fun γ : C(ℝ≥0, ℝ) ↦ Real.cos (γ r)) (ν : Measure C(ℝ≥0, ℝ)) := fun r ↦
    Integrable.of_bound
      (Real.continuous_cos.measurable.comp (ContinuousMap.measurable_eval r)).aestronglyMeasurable
      1 (.of_forall fun γ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hd := hsol.integral_comp_sub_eq isContDiffThreeBounded_cos (t := 1) (hcos_int 1) (hcos_int 0)
  rw [hc, integral_dirac, integral_dirac, integral_dirac] at hd
  have hL0 : ProbabilityTheory.itoGenerator (-binaryDrift (3 / 4) (1 / 4) 2)
      (binaryDiffCoeff (3 / 4) (1 / 4) 2) Real.cos 0 = -255 / 512 := by
    have hdrift : binaryDrift (3 / 4) (1 / 4) 2 0 = -1 / 16 := by
      rw [binaryDrift_eq (by norm_num)]; norm_num
    have hdiff2 : binaryDiffCoeff (3 / 4) (1 / 4) 2 0 ^ 2 = 255 / 256 := by
      rw [binaryDiffCoeff_sq_eq_of_mem_Icc (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩,
        binaryDiffCoeffSq_apply, binaryCondMean_apply, hdrift]
      norm_num
    have hd1 : deriv Real.cos 0 = 0 := by rw [Real.deriv_cos, Real.sin_zero, neg_zero]
    have hd2 : deriv (deriv Real.cos) 0 = -1 := by
      rw [show deriv Real.cos = -Real.sin from funext fun y ↦ (Real.hasDerivAt_cos y).deriv,
        show deriv (-Real.sin) 0 = -Real.cos 0 from (Real.hasDerivAt_sin 0).neg.deriv,
        Real.cos_zero]
    rw [ProbabilityTheory.itoGenerator_apply, Pi.neg_apply, hdrift, hdiff2, hd1, hd2]
    norm_num
  simp only [ContinuousMap.const_apply, sub_self, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, hL0] at hd
  norm_num at hd

end ConcreteWitness

end Papers.arxiv_2008_03571
