/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Dung Trinh, Khanh Duy Trinh, "Beta
   Laguerre processes in a high temperature regime", arXiv:2004.14613,
   https://arxiv.org/abs/2004.14613, DOI: https://doi.org/10.1016/j.spa.2021.03.002. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Tight
public import Papers.arxiv_2004_14613.EmpiricalTestMartingale
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel

import PaperLib.MeasureTheory.Constructions.SuslinProbability
import PaperLib.Probability.FunctionalLimit.PathConvergence
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Tightness and Limiting Integro-Differential Equation for High-Temperature β-Laguerre Flows

Formalizes path-space tightness and subsequential-limit characterization for the empirical measure
process of high-temperature β-Laguerre flows under standard Lean axioms:

1. **Path-space topology, Borel measurability, and empirical path laws**: homeomorphism
   `pathLPHomeomorph` between `C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ)` and the uniform
   Lévy–Prokhorov metric space `C(Set.Icc (0 : ℝ) T, LevyProkhorov (ProbabilityMeasure ℝ))`,
   almost-everywhere Borel measurability of `empiricalMeasurePath` and `empiricalMeasureNNPath`,
   and the induced Borel path laws `empiricalMeasurePathLaw` and `empiricalMeasureNNPathLaw`.
2. **Closedness of the limiting-equation solution locus**: closedness in
   `C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ)` of the set of paths satisfying
   `SatisfiesBetaLaguerreLimitingEq` (and prescribed initial measure `μ₀`).
3. **Tightness and subsequential-limit support**: combining the logarithmic Lyapunov sublevel
   estimate, Doob's $L^2$ maximal inequality on `expBasis`, Arzelà–Ascoli compactness, Prokhorov's
   theorem, and the countable exponential basis reduction proves that the empirical path laws are
   tight in both `C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ)` and
   `C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ≥0)` and that every subsequential weak limit is
   supported on solutions of `SatisfiesBetaLaguerreLimitingEq` starting at `μ₀`.
4. **Moment-condition corollary**: Conditions **H1** and **H2** imply the initial weak-convergence
   and logarithmic-moment hypotheses and hence path-space tightness and limiting-equation support.

## Main declarations

* `Papers.arxiv_2004_14613.pathLPHomeomorph`,
  `Papers.arxiv_2004_14613.pathToCurve`,
  `Papers.arxiv_2004_14613.empiricalMeasurePath`,
  `Papers.arxiv_2004_14613.empiricalMeasurePathLaw`,
  `Papers.arxiv_2004_14613.pushNNRealPath`,
  `Papers.arxiv_2004_14613.empiricalMeasureNNPath`,
  `Papers.arxiv_2004_14613.empiricalMeasureNNPathLaw`.
* `Papers.arxiv_2004_14613.isClosed_setOf_satisfiesBetaLaguerreLimitingEq`,
  `Papers.arxiv_2004_14613.isClosed_setOf_init_and_satisfiesBetaLaguerreLimitingEq`.
* `Papers.arxiv_2004_14613.isTightMeasureSet_and_subseq_limitingEq_of_log_bdd`,
  `Papers.arxiv_2004_14613.isTight_and_subseq_limitingEq_of_tendsto_init`,
  `Papers.arxiv_2004_14613.isTight_and_subseq_limitingEq_nnreal_of_tendsto_init`,
  `Papers.arxiv_2004_14613.isTight_and_subseq_limitingEq_of_H1_H2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2004.14613`), Section 1 (Theorem 1.1, Equations (4)–(5),
lines 213–225), Section 3.1 (lines 364–369, implication from **H1** and **H2** to the hypotheses
of Theorem 1.1), and Section 3.2 (Equation (11), lines 378–395).
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2004_14613

/-! ### Section 1: Path-Space Homeomorphism, Curves, and Empirical Path Laws -/

/-- Homeomorphism between `C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ)` and the uniform
Lévy–Prokhorov path space `C(Set.Icc (0 : ℝ) T, LevyProkhorov (ProbabilityMeasure ℝ))`. -/
def pathLPHomeomorph (T : ℝ) :
    C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ) ≃ₜ
      C(Set.Icc (0 : ℝ) T, LevyProkhorov (ProbabilityMeasure ℝ)) where
  toFun := ContinuousMap.comp
    ⟨LevyProkhorov.probabilityMeasureHomeomorph (Ω := ℝ),
      (LevyProkhorov.probabilityMeasureHomeomorph (Ω := ℝ)).continuous⟩
  invFun := ContinuousMap.comp
    ⟨(LevyProkhorov.probabilityMeasureHomeomorph (Ω := ℝ)).symm,
      (LevyProkhorov.probabilityMeasureHomeomorph (Ω := ℝ)).symm.continuous⟩
  left_inv γ := by
    ext1 t
    exact (LevyProkhorov.probabilityMeasureHomeomorph (Ω := ℝ)).symm_apply_apply (γ t)
  right_inv γ := by
    ext1 t
    exact (LevyProkhorov.probabilityMeasureHomeomorph (Ω := ℝ)).apply_symm_apply (γ t)
  continuous_toFun := ContinuousMap.continuous_postcomp _
  continuous_invFun := ContinuousMap.continuous_postcomp _

@[simp, grind =]
theorem pathLPHomeomorph_apply (T : ℝ) (γ : C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ))
    (t : Set.Icc (0 : ℝ) T) :
    pathLPHomeomorph T γ t = LevyProkhorov.ofMeasure (γ t) := by rfl

@[simp, grind =]
theorem pathLPHomeomorph_symm_apply (T : ℝ)
    (γ : C(Set.Icc (0 : ℝ) T, LevyProkhorov (ProbabilityMeasure ℝ)))
    (t : Set.Icc (0 : ℝ) T) :
    (pathLPHomeomorph T).symm γ t = (γ t).toMeasure := by rfl

/-- Clamped curve `ℝ → ProbabilityMeasure ℝ` associated to a continuous path
`γ ∈ C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ)`. -/
def pathToCurve {T : ℝ} (hT : 0 ≤ T) (γ : C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ)) :
    ℝ → ProbabilityMeasure ℝ :=
  lpPathToCurve hT (pathLPHomeomorph T γ)

theorem pathToCurve_def {T : ℝ} (hT : 0 ≤ T) (γ : C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ)) :
    pathToCurve hT γ = lpPathToCurve hT (pathLPHomeomorph T γ) := by rfl

@[simp, grind =]
theorem pathToCurve_apply_of_mem {T : ℝ} (hT : 0 ≤ T)
    (γ : C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    pathToCurve hT γ t = γ ⟨t, ht⟩ := by
  rw [pathToCurve_def, lpPathToCurve_apply_of_mem hT _ ht, pathLPHomeomorph_apply]

theorem continuous_pathToCurve {T : ℝ} (hT : 0 ≤ T)
    (γ : C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ)) :
    Continuous (pathToCurve hT γ) :=
  continuous_lpPathToCurve hT (pathLPHomeomorph T γ)

/-- Sample-path empirical measure process `ω ↦ (t ↦ μ_t^{(N)}(ω))` as an element of
`C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ)`. -/
def empiricalMeasurePath {N : ℕ} [NeZero N] {Ω : Type*} (T : ℝ)
    (Λ : Fin N → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ) :=
  (pathLPHomeomorph T).symm (empiricalMeasureLPPath T Λ ω)

theorem empiricalMeasurePath_def {N : ℕ} [NeZero N] {Ω : Type*} (T : ℝ)
    (Λ : Fin N → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    empiricalMeasurePath T Λ ω = (pathLPHomeomorph T).symm (empiricalMeasureLPPath T Λ ω) := by rfl

@[simp, grind =]
theorem pathLPHomeomorph_empiricalMeasurePath {N : ℕ} [NeZero N] {Ω : Type*} (T : ℝ)
    (Λ : Fin N → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    pathLPHomeomorph T (empiricalMeasurePath T Λ ω) = empiricalMeasureLPPath T Λ ω :=
  (pathLPHomeomorph T).apply_symm_apply _

theorem empiricalMeasurePath_apply_of_continuous {N : ℕ} [NeZero N] {Ω : Type*} {T : ℝ}
    {Λ : Fin N → ℝ≥0 → Ω → ℝ} {ω : Ω} (hω : ∀ i, Continuous (fun t ↦ Λ i t ω))
    (t : Set.Icc (0 : ℝ) T) :
    empiricalMeasurePath T Λ ω t = empiricalMeasureOfFintype (fun i ↦ Λ i ⟨t.1, t.2.1⟩ ω) := by
  rw [empiricalMeasurePath_def, pathLPHomeomorph_symm_apply,
    empiricalMeasureLPPath_apply_of_continuous hω]

/-- Pushforward map `ProbabilityMeasure ℝ≥0 → ProbabilityMeasure ℝ` along `((↑) : ℝ≥0 → ℝ)`. -/
def pushNNRealProb (μ : ProbabilityMeasure ℝ≥0) : ProbabilityMeasure ℝ :=
  μ.map ((↑) : ℝ≥0 → ℝ)

theorem pushNNRealProb_def (μ : ProbabilityMeasure ℝ≥0) :
    pushNNRealProb μ = μ.map ((↑) : ℝ≥0 → ℝ) := by rfl

/-- Retraction map `ProbabilityMeasure ℝ → ProbabilityMeasure ℝ≥0` along `Real.toNNReal`. -/
def pullNNRealProb (ν : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ≥0 :=
  ν.map Real.toNNReal

theorem pullNNRealProb_def (ν : ProbabilityMeasure ℝ) :
    pullNNRealProb ν = ν.map Real.toNNReal := by rfl

theorem continuous_pushNNRealProb : Continuous pushNNRealProb :=
  ProbabilityMeasure.continuous_map NNReal.continuous_coe

theorem continuous_pullNNRealProb : Continuous pullNNRealProb :=
  ProbabilityMeasure.continuous_map continuous_real_toNNReal

@[simp, grind =]
theorem pullNNRealProb_pushNNRealProb (μ : ProbabilityMeasure ℝ≥0) :
    pullNNRealProb (pushNNRealProb μ) = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [pullNNRealProb_def, pushNNRealProb_def, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map,
    Measure.map_map continuous_real_toNNReal.measurable NNReal.continuous_coe.measurable]
  have hcomp : Real.toNNReal ∘ ((↑) : ℝ≥0 → ℝ) = id := funext fun _ ↦ Real.toNNReal_coe
  rw [hcomp, Measure.map_id]

theorem pushNNRealProb_pullNNRealProb_of_Iio_zero {ν : ProbabilityMeasure ℝ}
    (hν : (ν : Measure ℝ) (Iio 0) = 0) :
    pushNNRealProb (pullNNRealProb ν) = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [pushNNRealProb_def, pullNNRealProb_def, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map,
    Measure.map_map NNReal.continuous_coe.measurable continuous_real_toNNReal.measurable]
  have hae : (((↑) : ℝ≥0 → ℝ) ∘ Real.toNNReal) =ᵐ[(ν : Measure ℝ)] id := by
    filter_upwards [compl_mem_ae_iff.mpr hν] with x hx
    exact Real.coe_toNNReal x (not_lt.mp hx)
  rw [Measure.map_congr hae, Measure.map_id]

theorem pullNNRealProb_empiricalMeasureOfFintype {N : ℕ} [NeZero N] (x : Fin N → ℝ) :
    pullNNRealProb (empiricalMeasureOfFintype x) =
      empiricalMeasureOfFintype (fun i ↦ Real.toNNReal (x i)) := by
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  rw [pullNNRealProb_def, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply continuous_real_toNNReal.measurable hs,
    empiricalMeasureOfFintype_apply (continuous_real_toNNReal.measurable hs),
    empiricalMeasureOfFintype_apply hs]
  rfl

/-- Continuous inclusion `C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ≥0) →
C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ)`. -/
def pushNNRealPath (T : ℝ) :
    C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ≥0) →
      C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ) :=
  ContinuousMap.comp ⟨pushNNRealProb, continuous_pushNNRealProb⟩

theorem continuous_pushNNRealPath (T : ℝ) : Continuous (pushNNRealPath T) :=
  ContinuousMap.continuous_postcomp _

@[simp, grind =]
theorem pushNNRealPath_apply (T : ℝ) (γ : C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ≥0))
    (t : Set.Icc (0 : ℝ) T) :
    pushNNRealPath T γ t = pushNNRealProb (γ t) := by rfl

/-- Continuous retraction `C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ) →
C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ≥0)`. -/
def pullNNRealPath (T : ℝ) :
    C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ) →
      C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ≥0) :=
  ContinuousMap.comp ⟨pullNNRealProb, continuous_pullNNRealProb⟩

theorem continuous_pullNNRealPath (T : ℝ) : Continuous (pullNNRealPath T) :=
  ContinuousMap.continuous_postcomp _

@[simp, grind =]
theorem pullNNRealPath_apply (T : ℝ) (γ : C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ))
    (t : Set.Icc (0 : ℝ) T) :
    pullNNRealPath T γ t = pullNNRealProb (γ t) := by rfl

@[simp, grind =]
theorem pullNNRealPath_pushNNRealPath (T : ℝ)
    (γ : C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ≥0)) :
    pullNNRealPath T (pushNNRealPath T γ) = γ := by
  ext1 t; simp

/-- Sample-path empirical measure process valued directly in
`C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ≥0)`. -/
def empiricalMeasureNNPath {N : ℕ} [NeZero N] {Ω : Type*} (T : ℝ)
    (Λ : Fin N → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ≥0) :=
  pullNNRealPath T (empiricalMeasurePath T Λ ω)

theorem empiricalMeasureNNPath_def {N : ℕ} [NeZero N] {Ω : Type*} (T : ℝ)
    (Λ : Fin N → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    empiricalMeasureNNPath T Λ ω = pullNNRealPath T (empiricalMeasurePath T Λ ω) := by rfl

section SingleProcessLaws

variable {N : ℕ} [NeZero N] {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : Fin N → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

omit [NeZero N] in
private lemma measurable_eval_betaLaguerre {hB : IsFilteredIndepPreBrownian ℱ B P} {α β : ℝ}
    {Λ : Fin N → ℝ≥0 → Ω → ℝ} (hΛ : IsBetaLaguerreProcess hB α β Λ) (s : ℝ≥0) :
    Measurable (fun ω : Ω ↦ fun i : Fin N ↦ Λ i s ω) :=
  measurable_pi_iff.mpr fun i ↦
    ((hΛ.isStronglyPredictable i).mono ℱ.predictable_le_prod).measurable.comp
      (measurable_const.prodMk measurable_id)

/-- Almost-everywhere Borel measurability of `empiricalMeasurePath T Λ`. -/
theorem aemeasurable_empiricalMeasurePath {hB : IsFilteredIndepPreBrownian ℱ B P} {α β : ℝ}
    {Λ : Fin N → ℝ≥0 → Ω → ℝ} (hΛ : IsBetaLaguerreProcess hB α β Λ) (T : ℝ) :
    AEMeasurable (empiricalMeasurePath T Λ) P := by
  rw [ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ]
  intro t _
  have hm : Measurable (fun ω : Ω ↦ empiricalMeasureOfFintype (fun i ↦ Λ i ⟨t.1, t.2.1⟩ ω)) :=
    continuous_empiricalMeasureOfFintype.measurable.comp
      (measurable_eval_betaLaguerre hΛ ⟨t.1, t.2.1⟩)
  exact hm.aemeasurable.congr ((ae_all_iff.mpr hΛ.ae_continuous).mono fun ω hcω ↦
    (empiricalMeasurePath_apply_of_continuous hcω t).symm)

/-- Almost-everywhere Borel measurability of `empiricalMeasureNNPath T Λ`. -/
theorem aemeasurable_empiricalMeasureNNPath {hB : IsFilteredIndepPreBrownian ℱ B P} {α β : ℝ}
    {Λ : Fin N → ℝ≥0 → Ω → ℝ} (hΛ : IsBetaLaguerreProcess hB α β Λ) (T : ℝ) :
    AEMeasurable (empiricalMeasureNNPath T Λ) P :=
  (continuous_pullNNRealPath T).measurable.comp_aemeasurable
    (aemeasurable_empiricalMeasurePath hΛ T)

/-- Borel probability law of `empiricalMeasurePath T Λ` on
`C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ)`. -/
def empiricalMeasurePathLaw (hB : IsFilteredIndepPreBrownian ℱ B P) {α β : ℝ}
    {Λ : Fin N → ℝ≥0 → Ω → ℝ} (hΛ : IsBetaLaguerreProcess hB α β Λ) (T : ℝ) :
    ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ) :=
  have := hB.isProbabilityMeasure
  ⟨P.map (empiricalMeasurePath T Λ),
    ⟨by rw [Measure.map_apply_of_aemeasurable (aemeasurable_empiricalMeasurePath hΛ T)
          MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩

@[simp, grind =]
theorem coe_empiricalMeasurePathLaw (hB : IsFilteredIndepPreBrownian ℱ B P) {α β : ℝ}
    {Λ : Fin N → ℝ≥0 → Ω → ℝ} (hΛ : IsBetaLaguerreProcess hB α β Λ) (T : ℝ) :
    (empiricalMeasurePathLaw hB hΛ T :
      Measure C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ)) = P.map (empiricalMeasurePath T Λ) := by
  rfl

/-- Borel probability law of `empiricalMeasureNNPath T Λ` on
`C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ≥0)`. -/
def empiricalMeasureNNPathLaw (hB : IsFilteredIndepPreBrownian ℱ B P) {α β : ℝ}
    {Λ : Fin N → ℝ≥0 → Ω → ℝ} (hΛ : IsBetaLaguerreProcess hB α β Λ) (T : ℝ) :
    ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ≥0) :=
  have := hB.isProbabilityMeasure
  ⟨P.map (empiricalMeasureNNPath T Λ),
    ⟨by rw [Measure.map_apply_of_aemeasurable (aemeasurable_empiricalMeasureNNPath hΛ T)
          MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩

@[simp, grind =]
theorem coe_empiricalMeasureNNPathLaw (hB : IsFilteredIndepPreBrownian ℱ B P) {α β : ℝ}
    {Λ : Fin N → ℝ≥0 → Ω → ℝ} (hΛ : IsBetaLaguerreProcess hB α β Λ) (T : ℝ) :
    (empiricalMeasureNNPathLaw hB hΛ T :
      Measure C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ≥0)) =
      P.map (empiricalMeasureNNPath T Λ) := by rfl

theorem map_pullNNRealPath_empiricalMeasurePathLaw (hB : IsFilteredIndepPreBrownian ℱ B P)
    {α β : ℝ} {Λ : Fin N → ℝ≥0 → Ω → ℝ} (hΛ : IsBetaLaguerreProcess hB α β Λ) (T : ℝ) :
    (empiricalMeasurePathLaw hB hΛ T).map (pullNNRealPath T) =
      empiricalMeasureNNPathLaw hB hΛ T := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change (P.map (empiricalMeasurePath T Λ)).map (pullNNRealPath T) =
    P.map (empiricalMeasureNNPath T Λ)
  exact AEMeasurable.map_map_of_aemeasurable (continuous_pullNNRealPath T).measurable.aemeasurable
    (aemeasurable_empiricalMeasurePath hΛ T)

theorem map_pushNNRealPath_empiricalMeasureNNPathLaw (hB : IsFilteredIndepPreBrownian ℱ B P)
    {α β : ℝ} {Λ : Fin N → ℝ≥0 → Ω → ℝ} (hΛ : IsBetaLaguerreProcess hB α β Λ) (T : ℝ) :
    (empiricalMeasureNNPathLaw hB hΛ T).map (pushNNRealPath T) =
      empiricalMeasurePathLaw hB hΛ T := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change (P.map (empiricalMeasureNNPath T Λ)).map (pushNNRealPath T) =
    P.map (empiricalMeasurePath T Λ)
  rw [AEMeasurable.map_map_of_aemeasurable (continuous_pushNNRealPath T).measurable.aemeasurable
    (aemeasurable_empiricalMeasureNNPath hΛ T)]
  refine Measure.map_congr ?_
  filter_upwards [ae_all_iff.mpr hΛ.ae_continuous, hΛ.ae_weylChamberB] with ω hcω hWω
  ext1 t
  simp only [Function.comp_apply, empiricalMeasureNNPath_def, pushNNRealPath_apply,
    pullNNRealPath_apply]
  exact pushNNRealProb_pullNNRealProb_of_Iio_zero (by
    rw [empiricalMeasurePath_apply_of_continuous hcω t]
    exact empiricalMeasureOfFintype_apply_Iio_zero (hWω ⟨t.1, t.2.1⟩).1)

end SingleProcessLaws

/-! ### Section 2: Closedness of the Limiting Equation Solution Set and Arzelà–Ascoli Helper -/

private lemma isClosed_setOf_Iio_zero :
    IsClosed {ν : ProbabilityMeasure ℝ | (ν : Measure ℝ) (Iio 0) = 0} := by
  let S₀ : Set (ProbabilityMeasure ℝ) := {ν | (ν : Measure ℝ) (Iio 0) = 0}
  refine isClosed_iff_clusterPt.mpr fun μ hcl ↦ ?_
  have : NeBot (𝓝 μ ⊓ 𝓟 S₀) := hcl
  have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (L := 𝓝 μ ⊓ 𝓟 S₀) (μs := id) inf_le_left (isOpen_Iio (a := (0 : ℝ)))
  dsimp only [id] at hle
  have hev : (fun ν : ProbabilityMeasure ℝ ↦ (ν : Measure ℝ) (Iio 0)) =ᶠ[𝓝 μ ⊓ 𝓟 S₀]
      fun _ ↦ (0 : ℝ≥0∞) :=
    eventually_inf_principal.mpr (Filter.Eventually.of_forall fun _ h ↦ h)
  rwa [Filter.liminf_congr hev, liminf_const, nonpos_iff_eq_zero] at hle

/-- The set of paths `γ ∈ C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ)` whose associated curve
`pathToCurve hT γ` satisfies `SatisfiesBetaLaguerreLimitingEq α c T` is closed. -/
theorem isClosed_setOf_satisfiesBetaLaguerreLimitingEq (α c : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    IsClosed {γ : C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ) |
      SatisfiesBetaLaguerreLimitingEq α c T (pathToCurve hT γ)} := by
  have heq : {γ : C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ) |
        SatisfiesBetaLaguerreLimitingEq α c T (pathToCurve hT γ)} =
      (⋂ t : Set.Icc (0 : ℝ) T,
        {γ : C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ) | (γ t : Measure ℝ) (Iio 0) = 0}) ∩
      ⋂ (j : ℕ) (t : Set.Icc (0 : ℝ) T),
        {γ : C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ) |
          limitingEqResidual α c (pathToCurve hT γ) (expBasis j) t.1 = 0} := by
    ext γ
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    refine ⟨fun h ↦ ?_, fun ⟨hsupp, hres⟩ ↦ ?_⟩
    · obtain ⟨-, hs, hr⟩ := satisfiesBetaLaguerreLimitingEq_iff_residual.mp h
      refine ⟨fun t ↦ ?_, fun j t ↦ hr (expBasis j) (isBoundedC2LinearWeighted_expBasis j) t.1 t.2⟩
      simpa [pathToCurve_apply_of_mem hT γ t.2] using hs t.1 t.2
    · refine satisfiesBetaLaguerreLimitingEq_of_expBasis (continuous_pathToCurve hT γ).continuousOn
        (fun t ht ↦ ?_) (fun j t ht ↦ hres j ⟨t, ht⟩)
      simpa [pathToCurve_apply_of_mem hT γ ht] using hsupp ⟨t, ht⟩
  rw [heq]
  refine (isClosed_iInter fun t ↦ isClosed_setOf_Iio_zero.preimage (continuous_eval_const t)).inter
    (isClosed_iInter fun j ↦ isClosed_iInter fun t ↦ isClosed_eq ?_ continuous_const)
  exact (continuous_limitingEqResidual_path hT (isBoundedC2LinearWeighted_expBasis j) t.2).comp
    (pathLPHomeomorph T).continuous

/-- Closedness of the set of paths in `C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ)` starting at `μ₀`
and satisfying `SatisfiesBetaLaguerreLimitingEq α c T`. -/
theorem isClosed_setOf_init_and_satisfiesBetaLaguerreLimitingEq (α c : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (μ₀ : ProbabilityMeasure ℝ) :
    IsClosed {γ : C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ) |
      γ ⟨0, ⟨le_rfl, hT⟩⟩ = μ₀ ∧ SatisfiesBetaLaguerreLimitingEq α c T (pathToCurve hT γ)} := by
  change IsClosed ({γ : C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ) | γ ⟨0, ⟨le_rfl, hT⟩⟩ = μ₀} ∩
    {γ : C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ) |
      SatisfiesBetaLaguerreLimitingEq α c T (pathToCurve hT γ)})
  exact (isClosed_eq (continuous_eval_const ⟨0, ⟨le_rfl, hT⟩⟩) continuous_const).inter
    (isClosed_setOf_satisfiesBetaLaguerreLimitingEq α c hT)

private lemma isCompact_modulusSet {T : ℝ} {K : Set (LevyProkhorov (ProbabilityMeasure ℝ))}
    (hK : IsCompact K) {δ : ℕ → ℝ} (hδ : ∀ m, 0 < δ m) :
    IsCompact {γ : C(Set.Icc (0 : ℝ) T, LevyProkhorov (ProbabilityMeasure ℝ)) |
      (∀ t, γ t ∈ K) ∧ ∀ (m : ℕ) (s t : Set.Icc (0 : ℝ) T),
        dist s t ≤ δ m → dist (γ s) (γ t) ≤ ((m : ℝ) + 1)⁻¹} := by
  let X := Set.Icc (0 : ℝ) T
  let E := LevyProkhorov (ProbabilityMeasure ℝ)
  let S : Set C(X, E) := {γ | (∀ t, γ t ∈ K) ∧
    ∀ (m : ℕ) (s t : X), dist s t ≤ δ m → dist (γ s) (γ t) ≤ ((m : ℝ) + 1)⁻¹}
  let Ppi : Set (X → E) := {g | (∀ t, g t ∈ K) ∧
    ∀ (m : ℕ) (s t : X), dist s t ≤ δ m → dist (g s) (g t) ≤ ((m : ℝ) + 1)⁻¹}
  have hPpi_closed : IsClosed Ppi := by
    have heq : Ppi = (⋂ t : X, (fun g : X → E ↦ g t) ⁻¹' K) ∩
        ⋂ (m : ℕ) (s : X) (t : X) (_ : dist s t ≤ δ m),
          {g : X → E | dist (g s) (g t) ≤ ((m : ℝ) + 1)⁻¹} := by
      ext g; simp [Ppi]
    rw [heq]
    refine (isClosed_iInter fun t ↦ hK.isClosed.preimage (continuous_apply t)).inter
      (isClosed_iInter fun m ↦ isClosed_iInter fun s ↦ isClosed_iInter fun t ↦
        isClosed_iInter fun _ ↦ ?_)
    exact isClosed_le (Continuous.dist (continuous_apply s) (continuous_apply t)) continuous_const
  have hPpi_comp : IsCompact Ppi :=
    (isCompact_univ_pi fun _ : X ↦ hK).of_isClosed_subset hPpi_closed fun g hg t _ ↦ hg.1 t
  have himg : ContinuousMap.toFun '' S = Ppi := by
    ext g; simp only [mem_image]
    refine ⟨by rintro ⟨γ, hγ, rfl⟩; exact hγ, fun hg ↦ ?_⟩
    have hg_cont : Continuous g := Metric.continuous_iff.mpr fun t₀ ε hε ↦ by
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      refine ⟨δ m, hδ m, fun s hs ↦ ?_⟩
      exact (hg.2 m s t₀ hs.le).trans_lt (by simpa only [one_div] using hm)
    exact ⟨⟨g, hg_cont⟩, hg, rfl⟩
  refine ArzelaAscoli.isCompact_of_equicontinuous S (himg ▸ hPpi_comp) fun t₀ ↦ ?_
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  refine ⟨δ m, hδ m, fun s hs ⟨γ, hγ⟩ ↦ ?_⟩
  rw [dist_comm]
  exact (hγ.2 m s t₀ hs.le).trans_lt (by simpa only [one_div] using hm)

private lemma exists_modulus_of_single_law {N : ℕ} [NeZero N] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin N → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P) {α β : ℝ} {Λ : Fin N → ℝ≥0 → Ω → ℝ}
    (hΛ : IsBetaLaguerreProcess hB α β Λ) (T : ℝ) {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
      P {ω | ¬ ∀ s t : Set.Icc (0 : ℝ) T, dist s t ≤ δ →
        dist (empiricalMeasureLPPath T Λ ω s) (empiricalMeasureLPPath T Λ ω t) ≤ r} ≤
        ENNReal.ofReal η := by
  let L : Measure C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ) :=
    (empiricalMeasurePathLaw hB hΛ T : Measure _)
  obtain ⟨C, hC_comp, hC_tail⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := L)) (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
  have hC_meas : P (empiricalMeasurePath T Λ ⁻¹' Cᶜ) ≤ ENNReal.ofReal η := by
    rw [← Measure.map_apply_of_aemeasurable (aemeasurable_empiricalMeasurePath hΛ T)
      hC_comp.isClosed.measurableSet.compl]
    exact hC_tail L rfl
  let CLP := pathLPHomeomorph T '' C
  have hCLP_comp : IsCompact (CLP ×ˢ (Set.univ : Set (Set.Icc (0 : ℝ) T))) :=
    (hC_comp.image (pathLPHomeomorph T).continuous).prod isCompact_univ
  have hu : UniformContinuousOn
      (fun p : C(Set.Icc (0 : ℝ) T, LevyProkhorov (ProbabilityMeasure ℝ)) × Set.Icc (0 : ℝ) T ↦
        p.1 p.2) (CLP ×ˢ Set.univ) :=
    hCLP_comp.uniformContinuousOn_of_continuous continuous_eval.continuousOn
  obtain ⟨δ₀, hδ₀, hδ_close⟩ := Metric.uniformContinuousOn_iff.mp hu r hr
  have hmono : P {ω | ¬ ∀ s t : Set.Icc (0 : ℝ) T, dist s t ≤ δ₀ / 2 →
      dist (empiricalMeasureLPPath T Λ ω s) (empiricalMeasureLPPath T Λ ω t) ≤ r} ≤
      P (empiricalMeasurePath T Λ ⁻¹' Cᶜ) := by
    refine measure_mono fun ω hω hmem ↦ hω fun s t hst ↦ ?_
    have hγ_mem : empiricalMeasureLPPath T Λ ω ∈ CLP :=
      ⟨empiricalMeasurePath T Λ ω, hmem, pathLPHomeomorph_empiricalMeasurePath T Λ ω⟩
    have hd_prod :
        dist (empiricalMeasureLPPath T Λ ω, s) (empiricalMeasureLPPath T Λ ω, t) < δ₀ := by
      rw [Prod.dist_eq, dist_self]
      exact max_lt hδ₀ (hst.trans_lt (half_lt_self hδ₀))
    exact (hδ_close (empiricalMeasureLPPath T Λ ω, s) ⟨hγ_mem, trivial⟩
      (empiricalMeasureLPPath T Λ ω, t) ⟨hγ_mem, trivial⟩ hd_prod).le
  exact ⟨δ₀ / 2, half_pos hδ₀, hmono.trans hC_meas⟩

/-! ### Section 3: Path-Space Tightness and Subsequential Limit Identification -/

section SequenceTheorems

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {ℱ : ∀ n, Filtration ℝ≥0 (mΩ n)}
  {N : ℕ → ℕ} [∀ n, NeZero (N n)] {B : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ} {P : ∀ n, Measure (Ω n)}

private lemma exists_modulus_all_n
    (hN_top : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop)
    (hB : ∀ n, IsFilteredIndepPreBrownian (ℱ n) (B n) (P n))
    (hcB : ∀ n i, ∀ᵐ ω ∂(P n), Continuous (fun t ↦ B n i t ω)) {α Cβ : ℝ} {β : ℕ → ℝ}
    (hβ_le : ∀ n, β n * (N n : ℝ) / 2 ≤ Cβ)
    {Λ : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ} (hΛ : ∀ n, IsBetaLaguerreProcess (hB n) α (β n) (Λ n))
    {T : ℝ} (hT : 0 ≤ T) {L r θ : ℝ} (hL : 0 < L) (hr : 0 < r) (hθ : 0 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ,
      (P n) {ω | (∀ t : Set.Icc (0 : ℝ) T,
          empiricalMeasureLPPath T (Λ n) ω t ∈ logTightSublevel L) ∧
        ¬ ∀ s t : Set.Icc (0 : ℝ) T, dist s t ≤ δ →
          dist (empiricalMeasureLPPath T (Λ n) ω s) (empiricalMeasureLPPath T (Λ n) ω t) ≤ r} ≤
        ENNReal.ofReal θ := by
  obtain ⟨J, η, hη, hLP_bd⟩ := exists_finset_expBasis_bound_levyProkhorov
    (isCompact_logTightSublevel hL.le) (fun _ hμ ↦ (mem_logTightSublevel.mp hμ).1) hr
  have hdr_ex (j : ℕ) :=
    exists_drift_bound_empirical_integral_sub α Cβ (isBoundedC2LinearWeighted_expBasis j)
  choose Mdr hMdr_nn hMdr_spec using hdr_ex
  let M_sup : ℝ := ∑ j ∈ Finset.range (J + 1), Mdr j
  have hM_sup_nn : 0 ≤ M_sup := Finset.sum_nonneg fun j _ ↦ hMdr_nn j
  have hMdr_le {j : ℕ} (hj : j ≤ J) : Mdr j ≤ M_sup :=
    Finset.single_le_sum (fun i _ ↦ hMdr_nn i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  let δ_large : ℝ := (η / 2) / (M_sup + 1)
  have hδ_large : 0 < δ_large := div_pos (half_pos hη) (by linarith)
  have hmart_tend (j : ℕ) :
      Tendsto (fun n ↦ (P n) {ω | η / 4 ≤ sSup ((fun u : ℝ≥0 ↦
        |empiricalTestMartingale (hB n) (expBasis j) (Λ n) u ω|) '' Set.Icc 0 ⟨T, hT⟩)})
        atTop (𝓝 0) := by
    have hexp_bc := isBoundedC2LinearWeighted_expBasis j
    rcases hexp_bc with ⟨-, -, ⟨C₁, hC₁⟩, -, ⟨Cx₁, hCx₁⟩, -⟩
    let Km : ℝ := 8 * C₁ * Cx₁ * T / (η / 4) ^ 2
    have hrhs : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Km / (N n : ℝ))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp
        (by simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hN_top).const_mul Km)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (.of_forall fun _ ↦ bot_le) (.of_forall fun n ↦ ?_)
    have := (hB n).isProbabilityMeasure
    let SM (ω : Ω n) : ℝ := sSup ((fun u : ℝ≥0 ↦
      |empiricalTestMartingale (hB n) (expBasis j) (Λ n) u ω|) '' Set.Icc 0 ⟨T, hT⟩)
    have hbi :=
      brownianIntegrable_empiricalTestIntegrand (hΛ n) (isBoundedC2LinearWeighted_expBasis j)
    have hhm := (hB n).martingale_indepMultiIto (hcB n) hbi
    have hSM_lp : MemLp SM 2 (P n) := by
      dsimp only [SM]
      simp_rw [empiricalTestMartingale_def]
      exact hhm.memLp_sSup_abs_Icc ((hB n).ae_continuous_indepMultiIto (hcB n) hbi) ⟨T, hT⟩
        ((hB n).memLp_indepMultiIto (hcB n) hbi ⟨T, hT⟩)
    have hdoob := integral_sq_sSup_empiricalTestMartingale_le (hB n) (hcB n) (hΛ n)
      (isBoundedC2LinearWeighted_expBasis j) (fun x _ ↦ hC₁ x) (fun x _ ↦ hCx₁ x) hT
    have hη4 : 0 < η / 4 := by positivity
    have hcheb : (P n) {ω | (η / 4) ^ 2 ≤ SM ω ^ 2} ≤
        ENNReal.ofReal ((∫ ω, SM ω ^ 2 ∂(P n)) / (η / 4) ^ 2) := by
      have hle := mul_le_mul' (le_refl (ENNReal.ofReal ((η / 4) ^ 2))⁻¹)
        (mul_meas_ge_le_lintegral₀ (μ := P n) hSM_lp.integrable_sq.aemeasurable.ennreal_ofReal
          (ENNReal.ofReal ((η / 4) ^ 2)))
      rw [← mul_assoc,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hη4)).ne'
          ENNReal.ofReal_ne_top,
        one_mul, ← ofReal_integral_eq_lintegral_ofReal hSM_lp.integrable_sq
          (.of_forall fun _ ↦ sq_nonneg _),
        ← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hη4),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _)), inv_mul_eq_div] at hle
      exact (measure_mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx).trans hle
    exact (measure_mono fun _ h ↦ pow_le_pow_left₀ hη4.le h 2).trans
      (hcheb.trans (ENNReal.ofReal_le_ofReal
        ((div_le_div_of_nonneg_right hdoob (sq_nonneg _)).trans_eq (by dsimp only [Km]; ring))))
  have hsum_tend : Tendsto (fun n ↦ ∑ j ∈ Finset.range (J + 1),
      (P n) {ω | η / 4 ≤ sSup ((fun u : ℝ≥0 ↦
        |empiricalTestMartingale (hB n) (expBasis j) (Λ n) u ω|) '' Set.Icc 0 ⟨T, hT⟩)})
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.range (J + 1)) fun j _ ↦ hmart_tend j
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hsum_tend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hθ)))
  have hsmall_each (k : Fin N₀) :=
    exists_modulus_of_single_law (hB k.1) (hΛ k.1) T hr hθ
  choose δ_fin hδ_fin_pos hδ_fin_bd using hsmall_each
  let Δset : Finset ℝ := insert δ_large (Finset.univ.image δ_fin)
  let δ : ℝ := Δset.min' (Finset.insert_nonempty _ _)
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx_img
    · exact hδ_large
    · rcases Finset.mem_image.mp hx_img with ⟨k, -, rfl⟩
      exact hδ_fin_pos k
  have hδ_le_large : δ ≤ δ_large := Finset.min'_le Δset δ_large (Finset.mem_insert_self _ _)
  refine ⟨δ, hδ_pos, fun n ↦ ?_⟩
  by_cases hn : n < N₀
  · let k : Fin N₀ := ⟨n, hn⟩
    have hδ_le_k : δ ≤ δ_fin k := Finset.min'_le Δset (δ_fin k)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem δ_fin (Finset.mem_univ k)))
    have hmono_k : (P n) {ω | (∀ t : Set.Icc (0 : ℝ) T,
          empiricalMeasureLPPath T (Λ n) ω t ∈ logTightSublevel L) ∧
        ¬ ∀ s t : Set.Icc (0 : ℝ) T, dist s t ≤ δ →
          dist (empiricalMeasureLPPath T (Λ n) ω s) (empiricalMeasureLPPath T (Λ n) ω t) ≤ r} ≤
        (P n) {ω | ¬ ∀ s t : Set.Icc (0 : ℝ) T, dist s t ≤ δ_fin k →
          dist (empiricalMeasureLPPath T (Λ n) ω s) (empiricalMeasureLPPath T (Λ n) ω t) ≤ r} :=
      measure_mono fun _ hω hgood ↦ hω.2 fun s t hst ↦ hgood s t (hst.trans hδ_le_k)
    exact hmono_k.trans (hδ_fin_bd k)
  · have hn_ge : N₀ ≤ n := Nat.le_of_not_lt hn
    have := (hB n).isProbabilityMeasure
    let BadM (j : ℕ) : Set (Ω n) := {ω | η / 4 ≤ sSup ((fun u : ℝ≥0 ↦
      |empiricalTestMartingale (hB n) (expBasis j) (Λ n) u ω|) '' Set.Icc 0 ⟨T, hT⟩)}
    have hae_sub : ({ω | (∀ t : Set.Icc (0 : ℝ) T,
          empiricalMeasureLPPath T (Λ n) ω t ∈ logTightSublevel L) ∧
        ¬ ∀ s t : Set.Icc (0 : ℝ) T, dist s t ≤ δ →
          dist (empiricalMeasureLPPath T (Λ n) ω s) (empiricalMeasureLPPath T (Λ n) ω t) ≤ r} :
        Set (Ω n)) ≤ᵐ[P n] ⋃ j ∈ Finset.range (J + 1), BadM j := by
      have hdr_all : ∀ᵐ ω ∂(P n), ∀ j ∈ Finset.range (J + 1),
          ∀ {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T),
            let μ_emp := lpPathToCurve hT (empiricalMeasureLPPath T (Λ n) ω)
            |(∫ x, expBasis j x ∂(μ_emp t : Measure ℝ)) -
                (∫ x, expBasis j x ∂(μ_emp s : Measure ℝ))| ≤
              |empiricalTestMartingale (hB n) (expBasis j) (Λ n) ⟨t, ht.1⟩ ω -
                empiricalTestMartingale (hB n) (expBasis j) (Λ n) ⟨s, hs.1⟩ ω| +
                Mdr j * |t - s| :=
        (ae_ball_iff (Finset.countable_toSet _)).mpr fun j _ ↦
          hMdr_spec j (hB n) (hcB n) (hβ_le n) (hΛ n) hT
      have hmc_all : ∀ᵐ ω ∂(P n), ∀ j ∈ Finset.range (J + 1),
          Continuous (fun u : ℝ≥0 ↦ empiricalTestMartingale (hB n) (expBasis j) (Λ n) u ω) := by
        simp_rw [empiricalTestMartingale_def]
        exact (ae_ball_iff (Finset.countable_toSet _)).mpr fun j _ ↦
          (hB n).ae_continuous_indepMultiIto (hcB n)
            (brownianIntegrable_empiricalTestIntegrand (hΛ n)
              (isBoundedC2LinearWeighted_expBasis j))
      filter_upwards [hdr_all, hmc_all] with ω hdrω hmcω ⟨hSω, hnot_mod⟩
      by_contra hnot_union
      refine hnot_mod fun s t hst ↦ hLP_bd _ (hSω s) _ (hSω t) fun j hj ↦ ?_
      have hj_mem : j ∈ Finset.range (J + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
      have hSM_lt : sSup ((fun u : ℝ≥0 ↦
          |empiricalTestMartingale (hB n) (expBasis j) (Λ n) u ω|) '' Set.Icc 0 ⟨T, hT⟩) < η / 4 :=
        lt_of_not_ge fun hge ↦ hnot_union (mem_iUnion₂.mpr ⟨j, hj_mem, hge⟩)
      have hbddM := ((isCompact_Icc (a := (0 : ℝ≥0)) (b := ⟨T, hT⟩)).image
        (hmcω j hj_mem).abs).bddAbove
      have hMs : |empiricalTestMartingale (hB n) (expBasis j) (Λ n) ⟨s.1, s.2.1⟩ ω| ≤ η / 4 :=
        (le_csSup hbddM ⟨⟨s.1, s.2.1⟩, ⟨zero_le, NNReal.coe_le_coe.mp s.2.2⟩, rfl⟩).trans hSM_lt.le
      have hMt : |empiricalTestMartingale (hB n) (expBasis j) (Λ n) ⟨t.1, t.2.1⟩ ω| ≤ η / 4 :=
        (le_csSup hbddM ⟨⟨t.1, t.2.1⟩, ⟨zero_le, NNReal.coe_le_coe.mp t.2.2⟩, rfl⟩).trans hSM_lt.le
      have hinc := hdrω j hj_mem t.2 s.2
      dsimp only at hinc
      rw [lpPathToCurve_apply_of_mem hT _ t.2, lpPathToCurve_apply_of_mem hT _ s.2,
        Subtype.eta, Subtype.eta] at hinc
      have hst_real : |s.1 - t.1| ≤ δ_large := by
        simpa only [Subtype.dist_eq, Real.dist_eq] using hst.trans hδ_le_large
      have hdr_term : Mdr j * |s.1 - t.1| ≤ η / 2 := by
        calc Mdr j * |s.1 - t.1|
            ≤ M_sup * δ_large := mul_le_mul (hMdr_le hj) hst_real (abs_nonneg _) hM_sup_nn
          _ ≤ (M_sup + 1) * ((η / 2) / (M_sup + 1)) :=
              mul_le_mul_of_nonneg_right (by linarith) hδ_large.le
          _ = η / 2 := mul_div_cancel₀ _ (by linarith)
      have hm_term : |empiricalTestMartingale (hB n) (expBasis j) (Λ n) ⟨s.1, s.2.1⟩ ω -
          empiricalTestMartingale (hB n) (expBasis j) (Λ n) ⟨t.1, t.2.1⟩ ω| ≤ η / 2 :=
        (abs_sub _ _).trans (by linarith)
      linarith
    exact (measure_mono_ae hae_sub).trans ((measure_biUnion_finset_le _ _).trans (hN₀ n hn_ge).le)

private lemma isTightMeasureSet_empiricalMeasurePathLaw
    (hN_top : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop)
    (hB : ∀ n, IsFilteredIndepPreBrownian (ℱ n) (B n) (P n))
    (hcB : ∀ n i, ∀ᵐ ω ∂(P n), Continuous (fun t ↦ B n i t ω)) {α c : ℝ} {β : ℕ → ℝ}
    (hc_lim : Tendsto (fun n ↦ β n * (N n : ℝ)) atTop (𝓝 (2 * c)))
    {Λ : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ} (hΛ : ∀ n, IsBetaLaguerreProcess (hB n) α (β n) (Λ n))
    (hlog_int : ∀ n, Integrable (fun ω ↦ ∫ x, Real.log (1 + x)
      ∂(empiricalMeasureOfFintype (fun i ↦ Λ n i 0 ω) : Measure ℝ)) (P n))
    (hlog_bdd : ∃ M : ℝ, ∀ n, ∫ ω, (∫ x, Real.log (1 + x)
      ∂(empiricalMeasureOfFintype (fun i ↦ Λ n i 0 ω) : Measure ℝ)) ∂(P n) ≤ M)
    {T : ℝ} (hT : 0 ≤ T) :
    IsTightMeasureSet
      (Set.range fun n ↦ (empiricalMeasurePathLaw (hB n) (hΛ n) T :
        Measure C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ))) := by
  obtain ⟨Cβ, hCβ⟩ := (hc_lim.div_const 2).bddAbove_range
  have hβ_le (n : ℕ) : β n * (N n : ℝ) / 2 ≤ Cβ := hCβ (mem_range_self n)
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε_pos
  rcases le_or_gt 1 ε with hε1 | hε1
  · refine ⟨∅, isCompact_empty, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    exact (prob_le_one (μ := (empiricalMeasurePathLaw (hB n) (hΛ n) T :
      Measure C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ)))).trans hε1
  have hε_ne_top : ε ≠ ⊤ := (hε1.trans_le le_top).ne_top
  let εr : ℝ := ε.toReal
  have hεr : 0 < εr := ENNReal.toReal_pos hε_pos.ne' hε_ne_top
  obtain ⟨L, hL, hL_prob⟩ := exists_prob_bound_sSup_log_empiricalMeasure hB hcB
    (fun n ↦ (hΛ n).beta_nonneg) hβ_le hΛ hlog_int hlog_bdd hT (half_pos hεr)
  have hmod_each (m : ℕ) := exists_modulus_all_n hN_top hB hcB hβ_le hΛ hT hL
    (r := ((m : ℝ) + 1)⁻¹) (θ := (εr / 2) * (1 / 2 : ℝ) ^ (m + 1))
    (by positivity) (by positivity)
  choose δ hδ_pos hδ_prob using hmod_each
  let SLP : Set C(Set.Icc (0 : ℝ) T, LevyProkhorov (ProbabilityMeasure ℝ)) :=
    {γ | (∀ t, γ t ∈ logTightSublevel L) ∧ ∀ (m : ℕ) (s t : Set.Icc (0 : ℝ) T),
      dist s t ≤ δ m → dist (γ s) (γ t) ≤ ((m : ℝ) + 1)⁻¹}
  have hSLP_comp : IsCompact SLP := isCompact_modulusSet (isCompact_logTightSublevel hL.le) hδ_pos
  let K : Set C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ) := (pathLPHomeomorph T).symm '' SLP
  have hK_comp : IsCompact K := hSLP_comp.image (pathLPHomeomorph T).symm.continuous
  refine ⟨K, hK_comp, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  rw [coe_empiricalMeasurePathLaw,
    Measure.map_apply_of_aemeasurable (aemeasurable_empiricalMeasurePath (hΛ n) T)
      hK_comp.isClosed.measurableSet.compl]
  let Null : Set (Ω n) := {ω | ¬ ∀ i, Continuous (fun s ↦ Λ n i s ω)}
  have hNull : (P n) Null = 0 := by
    change (P n) {ω | ¬ ∀ i, Continuous (fun s ↦ Λ n i s ω)} = 0
    rw [← ae_iff]
    exact ae_all_iff.mpr (hΛ n).ae_continuous
  let BadLog : Set (Ω n) := {ω | ¬ ∀ t : Set.Icc (0 : ℝ) T,
    (((empiricalMeasureLPPath T (Λ n) ω t).toMeasure : Measure ℝ) (Iio 0) = 0) ∧
      ∫ x, Real.log (1 + max x 0)
        ∂((empiricalMeasureLPPath T (Λ n) ω t).toMeasure : Measure ℝ) ≤ L}
  let BadMod (m : ℕ) : Set (Ω n) := {ω |
    (∀ t : Set.Icc (0 : ℝ) T, empiricalMeasureLPPath T (Λ n) ω t ∈ logTightSublevel L) ∧
      ¬ ∀ s t : Set.Icc (0 : ℝ) T, dist s t ≤ δ m →
        dist (empiricalMeasureLPPath T (Λ n) ω s) (empiricalMeasureLPPath T (Λ n) ω t) ≤
          ((m : ℝ) + 1)⁻¹}
  have hsub : empiricalMeasurePath T (Λ n) ⁻¹' Kᶜ ⊆ Null ∪ BadLog ∪ ⋃ m : ℕ, BadMod m :=
      fun ω hω ↦ by
    by_cases hcω : ∀ i, Continuous (fun s ↦ Λ n i s ω)
    · by_cases hlogω : ω ∈ BadLog
      · exact Or.inl (Or.inr hlogω)
      · refine Or.inr ?_
        have hSLω : ∀ t : Set.Icc (0 : ℝ) T,
            empiricalMeasureLPPath T (Λ n) ω t ∈ logTightSublevel L := fun t ↦ by
          have ht := (not_not.mp hlogω) t
          have hint : Integrable (fun x ↦ Real.log (1 + max x 0))
              ((empiricalMeasureLPPath T (Λ n) ω t).toMeasure : Measure ℝ) := by
            rw [empiricalMeasureLPPath_apply_of_continuous hcω]
            exact integrable_empiricalMeasureOfFintype _ _
          exact mem_logTightSublevel_of_integral_log_le ht.1 hint ht.2
        by_contra hnot_m
        apply hω
        refine ⟨empiricalMeasureLPPath T (Λ n) ω, ⟨hSLω, fun m s t hst ↦ ?_⟩, rfl⟩
        by_contra hgt
        exact hnot_m (mem_iUnion.mpr ⟨m, hSLω, fun hall ↦ hgt (hall s t hst)⟩)
    · exact Or.inl (Or.inl hcω)
  have htsum : ∑' m : ℕ, ENNReal.ofReal ((εr / 2) * (1 / 2 : ℝ) ^ (m + 1)) =
      ENNReal.ofReal (εr / 2) := by
    have hfun : (fun m : ℕ ↦ (εr / 2) * (1 / 2 : ℝ) ^ (m + 1)) =
        fun m : ℕ ↦ (εr / 2) / 2 / 2 ^ m := funext fun m ↦ by
      rw [one_div, inv_pow, pow_succ]; ring
    have hhas : HasSum (fun m : ℕ ↦ (εr / 2) * (1 / 2 : ℝ) ^ (m + 1)) (εr / 2) := by
      rw [hfun]
      exact hasSum_geometric_two' (εr / 2)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hhas.summable, hhas.tsum_eq]
  calc (P n) (empiricalMeasurePath T (Λ n) ⁻¹' Kᶜ)
      ≤ (P n) Null + (P n) BadLog + ∑' m : ℕ, (P n) (BadMod m) := by
          refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
          exact add_le_add (measure_union_le _ _) (measure_iUnion_le _)
    _ ≤ ENNReal.ofReal (εr / 2) + ∑' m : ℕ,
          ENNReal.ofReal ((εr / 2) * (1 / 2 : ℝ) ^ (m + 1)) := by
          rw [hNull, zero_add]
          exact add_le_add (hL_prob n) (tsum_le_tsum fun m ↦ hδ_prob m n)
    _ = ENNReal.ofReal εr := by
          rw [htsum, ← ENNReal.ofReal_add (half_pos hεr).le (half_pos hεr).le, add_halves]
    _ = ε := ENNReal.ofReal_toReal hε_ne_top

private lemma subseq_support_limitingEq
    (hN_top : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop)
    (hB : ∀ n, IsFilteredIndepPreBrownian (ℱ n) (B n) (P n))
    (hcB : ∀ n i, ∀ᵐ ω ∂(P n), Continuous (fun t ↦ B n i t ω)) {α c : ℝ} {β : ℕ → ℝ}
    (hc_lim : Tendsto (fun n ↦ β n * (N n : ℝ)) atTop (𝓝 (2 * c)))
    {Λ : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ} (hΛ : ∀ n, IsBetaLaguerreProcess (hB n) α (β n) (Λ n))
    {T : ℝ} (hT : 0 ≤ T) {φ : ℕ → ℕ}
    {Q : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ)} (hφ : StrictMono φ)
    (hQ : Tendsto (fun k ↦ empiricalMeasurePathLaw (hB (φ k)) (hΛ (φ k)) T) atTop (𝓝 Q)) :
    (Q : Measure C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ))
      {γ | SatisfiesBetaLaguerreLimitingEq α c T (pathToCurve hT γ)}ᶜ = 0 := by
  let E := C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ)
  let Fsupp : Set E := {γ | ∀ t : Set.Icc (0 : ℝ) T, (γ t : Measure ℝ) (Iio 0) = 0}
  have hFsupp_closed : IsClosed Fsupp := by
    have heq : Fsupp =
        ⋂ t : Set.Icc (0 : ℝ) T, (fun γ : E ↦ γ t) ⁻¹'
          {ν : ProbabilityMeasure ℝ | (ν : Measure ℝ) (Iio 0) = 0} := by
      ext γ; simp [Fsupp]
    rw [heq]
    exact isClosed_iInter fun t ↦ isClosed_setOf_Iio_zero.preimage (continuous_eval_const t)
  have hPs_supp (n : ℕ) : (empiricalMeasurePathLaw (hB n) (hΛ n) T : Measure E) Fsuppᶜ = 0 := by
    rw [coe_empiricalMeasurePathLaw,
      Measure.map_apply_of_aemeasurable (aemeasurable_empiricalMeasurePath (hΛ n) T)
        hFsupp_closed.isOpen_compl.measurableSet,
      ← compl_mem_ae_iff]
    filter_upwards [ae_all_iff.mpr (hΛ n).ae_continuous, (hΛ n).ae_weylChamberB] with
      ω hcω hWω hbad
    refine hbad fun t ↦ ?_
    rw [empiricalMeasurePath_apply_of_continuous hcω t]
    exact empiricalMeasureOfFintype_apply_Iio_zero (hWω ⟨t.1, t.2.1⟩).1
  have hQ_supp : (Q : Measure E) Fsuppᶜ = 0 := by
    have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hQ hFsupp_closed.isOpen_compl
    simp_rw [hPs_supp] at hle
    rwa [liminf_const, nonpos_iff_eq_zero] at hle
  let Ures (j m : ℕ) : Set E := ⋃ t ∈ Icc (0 : ℝ) T,
    {γ : E | ((m : ℝ) + 1)⁻¹ < |limitingEqResidual α c (pathToCurve hT γ) (expBasis j) t|}
  have hUres_open (j m : ℕ) : IsOpen (Ures j m) :=
    isOpen_biUnion fun t ht ↦ isOpen_lt continuous_const (continuous_abs.comp
      ((continuous_limitingEqResidual_path hT (isBoundedC2LinearWeighted_expBasis j) ht).comp
        (pathLPHomeomorph T).continuous))
  have hQ_res (j m : ℕ) : (Q : Measure E) (Ures j m) = 0 := by
    have htend_n : Tendsto (fun n ↦
        (empiricalMeasurePathLaw (hB n) (hΛ n) T : Measure E) (Ures j m)) atTop (𝓝 0) := by
      have hr : 0 < ((m : ℝ) + 1)⁻¹ := by positivity
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_prob_sSup_limitingEqResidual_empiricalMeasureLPPath hN_top hB hcB hc_lim hΛ
          (isBoundedC2LinearWeighted_expBasis j) hT hr)
        (.of_forall fun _ ↦ bot_le) (.of_forall fun n ↦ ?_)
      rw [coe_empiricalMeasurePathLaw,
        Measure.map_apply_of_aemeasurable (aemeasurable_empiricalMeasurePath (hΛ n) T)
          (hUres_open j m).measurableSet]
      refine measure_mono fun ω hω ↦ ?_
      rcases mem_iUnion₂.mp hω with ⟨t, ht, hlt⟩
      change ((m : ℝ) + 1)⁻¹ <
        |limitingEqResidual α c (pathToCurve hT (empiricalMeasurePath T (Λ n) ω)) (expBasis j) t|
        at hlt
      rw [pathToCurve_def, pathLPHomeomorph_empiricalMeasurePath] at hlt
      have hbdd : BddAbove ((fun s ↦
          |limitingEqResidual α c (lpPathToCurve hT (empiricalMeasureLPPath T (Λ n) ω))
            (expBasis j) s|) '' Icc 0 T) :=
        (isCompact_Icc.image_of_continuousOn
          ((continuousOn_limitingEqResidual_time (α := α) (c := c) (T := T)
            (continuous_lpPathToCurve hT (empiricalMeasureLPPath T (Λ n) ω)).continuousOn
            (isBoundedC2LinearWeighted_expBasis j)).abs)).bddAbove
      exact hlt.le.trans (le_csSup hbdd ⟨t, ht, rfl⟩)
    have htend_sub : Tendsto (fun k ↦
        (empiricalMeasurePathLaw (hB (φ k)) (hΛ (φ k)) T : Measure E) (Ures j m)) atTop (𝓝 0) :=
      htend_n.comp hφ.tendsto_atTop
    have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hQ (hUres_open j m)
    rwa [htend_sub.liminf_eq, nonpos_iff_eq_zero] at hle
  have hsub : {γ : E | SatisfiesBetaLaguerreLimitingEq α c T (pathToCurve hT γ)}ᶜ ⊆
      Fsuppᶜ ∪ ⋃ (j : ℕ) (m : ℕ), Ures j m := fun γ hnot ↦ by
    by_cases hs : γ ∈ Fsupp
    · refine Or.inr ?_
      by_contra hno_u
      apply hnot
      refine satisfiesBetaLaguerreLimitingEq_of_expBasis (continuous_pathToCurve hT γ).continuousOn
        (fun t ht ↦ ?_) (fun j t ht ↦ ?_)
      · simpa [pathToCurve_apply_of_mem hT γ ht] using hs ⟨t, ht⟩
      · by_contra hne
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (abs_pos.mpr hne)
        have hmem_m : γ ∈ {γ : E |
            ((m : ℝ) + 1)⁻¹ < |limitingEqResidual α c (pathToCurve hT γ) (expBasis j) t|} := by
          simpa only [one_div, mem_ofPred_eq] using hm
        exact hno_u (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨m, mem_iUnion₂.mpr ⟨t, ht, hmem_m⟩⟩⟩)
    · exact Or.inl hs
  exact measure_mono_null hsub
    (measure_union_null hQ_supp (measure_iUnion_null fun j ↦ measure_iUnion_null (hQ_res j)))

/-- **High-temperature path-space tightness and subsequential-limit characterization** under
uniformly bounded expected initial logarithmic moments. -/
theorem isTightMeasureSet_and_subseq_limitingEq_of_log_bdd
    (hN_top : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop)
    (hB : ∀ n, IsFilteredIndepPreBrownian (ℱ n) (B n) (P n))
    (hcB : ∀ n i, ∀ᵐ ω ∂(P n), Continuous (fun t ↦ B n i t ω)) {α c : ℝ} {β : ℕ → ℝ}
    (hc_lim : Tendsto (fun n ↦ β n * (N n : ℝ)) atTop (𝓝 (2 * c)))
    {Λ : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ} (hΛ : ∀ n, IsBetaLaguerreProcess (hB n) α (β n) (Λ n))
    (hlog_int : ∀ n, Integrable (fun ω ↦ ∫ x, Real.log (1 + x)
      ∂(empiricalMeasureOfFintype (fun i ↦ Λ n i 0 ω) : Measure ℝ)) (P n))
    (hlog_bdd : ∃ M : ℝ, ∀ n, ∫ ω, (∫ x, Real.log (1 + x)
      ∂(empiricalMeasureOfFintype (fun i ↦ Λ n i 0 ω) : Measure ℝ)) ∂(P n) ≤ M)
    {T : ℝ} (hT : 0 ≤ T) :
    IsTightMeasureSet (Set.range fun n ↦
      (empiricalMeasurePathLaw (hB n) (hΛ n) T :
        Measure C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ))) ∧
    (∃ (φ : ℕ → ℕ) (Q : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ)),
      StrictMono φ ∧
        Tendsto (fun k ↦ empiricalMeasurePathLaw (hB (φ k)) (hΛ (φ k)) T) atTop (𝓝 Q)) ∧
    ∀ (φ : ℕ → ℕ) (Q : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ)),
      StrictMono φ →
      Tendsto (fun k ↦ empiricalMeasurePathLaw (hB (φ k)) (hΛ (φ k)) T) atTop (𝓝 Q) →
        (Q : Measure C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ))
          {γ | SatisfiesBetaLaguerreLimitingEq α c T (pathToCurve hT γ)} = 1 ∧
        Measure.support (Q : Measure C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ)) ⊆
          {γ | SatisfiesBetaLaguerreLimitingEq α c T (pathToCurve hT γ)} := by
  let Ps := fun n ↦ empiricalMeasurePathLaw (hB n) (hΛ n) T
  have htight := isTightMeasureSet_empiricalMeasurePathLaw hN_top hB hcB hc_lim hΛ
    hlog_int hlog_bdd hT
  have hcomp_cl : IsCompact (closure (Set.range Ps)) := by
    refine isCompact_closure_of_isTightMeasureSet ?_
    convert htight using 1
    ext μ; simp [Ps]
  obtain ⟨Q₀, -, φ₀, hφ₀, hQ₀⟩ := hcomp_cl.tendsto_subseq fun n ↦ subset_closure (mem_range_self n)
  refine ⟨htight, ⟨φ₀, Q₀, hφ₀, hQ₀⟩, fun φ Q hφ hQ ↦ ?_⟩
  have hclosed := isClosed_setOf_satisfiesBetaLaguerreLimitingEq α c hT
  have hnull := subseq_support_limitingEq hN_top hB hcB hc_lim hΛ hT hφ hQ
  exact ⟨(prob_compl_eq_zero_iff hclosed.measurableSet).mp hnull,
    Measure.support_subset_of_isClosed hclosed (mem_ae_iff.mpr hnull)⟩

/-- **Tightness and subsequential-limit integro-differential equation** in
`C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ)` under weak convergence of initial empirical measures
and uniformly bounded initial logarithmic moments. -/
theorem isTight_and_subseq_limitingEq_of_tendsto_init
    (hN_top : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop)
    (hB : ∀ n, IsFilteredIndepPreBrownian (ℱ n) (B n) (P n))
    (hcB : ∀ n i, ∀ᵐ ω ∂(P n), Continuous (fun t ↦ B n i t ω)) {α c : ℝ} {β : ℕ → ℝ}
    (hc_lim : Tendsto (fun n ↦ β n * (N n : ℝ)) atTop (𝓝 (2 * c)))
    {Λ : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ} (hΛ : ∀ n, IsBetaLaguerreProcess (hB n) α (β n) (Λ n))
    {x₀ : ∀ n, Fin (N n) → ℝ} (hinit : ∀ n i, Λ n i 0 =ᵐ[P n] fun _ ↦ x₀ n i)
    {μ₀ : ProbabilityMeasure ℝ}
    (hμ₀ : Tendsto (fun n ↦ empiricalMeasureOfFintype (x₀ n)) atTop (𝓝 μ₀))
    (hlog : BddAbove (Set.range fun n ↦
      ∫ x, Real.log (1 + x) ∂(empiricalMeasureOfFintype (x₀ n) : Measure ℝ)))
    {T : ℝ} (hT : 0 ≤ T) :
    IsTightMeasureSet (Set.range fun n ↦
      (empiricalMeasurePathLaw (hB n) (hΛ n) T :
        Measure C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ))) ∧
    (∃ (φ : ℕ → ℕ) (Q : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ)),
      StrictMono φ ∧
        Tendsto (fun k ↦ empiricalMeasurePathLaw (hB (φ k)) (hΛ (φ k)) T) atTop (𝓝 Q)) ∧
    ∀ (φ : ℕ → ℕ) (Q : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ)),
      StrictMono φ →
      Tendsto (fun k ↦ empiricalMeasurePathLaw (hB (φ k)) (hΛ (φ k)) T) atTop (𝓝 Q) →
        (Q : Measure C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ))
          {γ | γ ⟨0, ⟨le_rfl, hT⟩⟩ = μ₀ ∧
            SatisfiesBetaLaguerreLimitingEq α c T (pathToCurve hT γ)} = 1 ∧
        Measure.support (Q : Measure C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ)) ⊆
          {γ | γ ⟨0, ⟨le_rfl, hT⟩⟩ = μ₀ ∧
            SatisfiesBetaLaguerreLimitingEq α c T (pathToCurve hT γ)} := by
  have hae_emp (n : ℕ) : (fun ω ↦ empiricalMeasureOfFintype (fun i ↦ Λ n i 0 ω)) =ᵐ[P n]
      fun _ ↦ empiricalMeasureOfFintype (x₀ n) := by
    filter_upwards [ae_all_iff.mpr (hinit n)] with ω hω
    exact congrArg empiricalMeasureOfFintype (funext hω)
  have hae_log (n : ℕ) : (fun ω ↦ ∫ x, Real.log (1 + x)
      ∂(empiricalMeasureOfFintype (fun i ↦ Λ n i 0 ω) : Measure ℝ)) =ᵐ[P n]
      fun _ ↦ ∫ x, Real.log (1 + x) ∂(empiricalMeasureOfFintype (x₀ n) : Measure ℝ) :=
    (hae_emp n).mono fun _ h ↦ congrArg (fun ν : ProbabilityMeasure ℝ ↦
      ∫ x, Real.log (1 + x) ∂(ν : Measure ℝ)) h
  obtain ⟨M, hM⟩ := hlog
  have := fun n ↦ (hB n).isProbabilityMeasure
  obtain ⟨htight, hex, hsubseq⟩ := isTightMeasureSet_and_subseq_limitingEq_of_log_bdd
    hN_top hB hcB hc_lim hΛ
    (fun n ↦ (integrable_const _).congr (hae_log n).symm)
    ⟨M, fun n ↦ by
      rw [integral_congr_ae (hae_log n), integral_const, probReal_univ, one_smul]
      exact hM (mem_range_self n)⟩ hT
  refine ⟨htight, hex, fun φ Q hφ hQ ↦ ?_⟩
  let E := C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ)
  let t₀ : Set.Icc (0 : ℝ) T := ⟨0, ⟨le_rfl, hT⟩⟩
  let V (m : ℕ) : Set E :=
    {γ | ((m : ℝ) + 1)⁻¹ <
      dist (LevyProkhorov.ofMeasure (γ t₀)) (LevyProkhorov.ofMeasure μ₀)}
  have hV_open (m : ℕ) : IsOpen (V m) :=
    isOpen_lt continuous_const
      ((LevyProkhorov.continuous_ofMeasure_probabilityMeasure.comp
        (continuous_eval_const t₀)).dist continuous_const)
  have hLP_init : Tendsto (fun n ↦
      LevyProkhorov.ofMeasure (empiricalMeasureOfFintype (x₀ n))) atTop
      (𝓝 (LevyProkhorov.ofMeasure μ₀)) :=
    (LevyProkhorov.continuous_ofMeasure_probabilityMeasure.tendsto μ₀).comp hμ₀
  have hQ_V (m : ℕ) : (Q : Measure E) (V m) = 0 := by
    have hm_pos : 0 < ((m : ℝ) + 1)⁻¹ := by positivity
    have hev0 : ∀ᶠ n in atTop,
        (empiricalMeasurePathLaw (hB n) (hΛ n) T : Measure E) (V m) = 0 := by
      filter_upwards [hLP_init.eventually (Metric.ball_mem_nhds _ hm_pos)] with n hn
      rw [coe_empiricalMeasurePathLaw,
        Measure.map_apply_of_aemeasurable (aemeasurable_empiricalMeasurePath (hΛ n) T)
          (hV_open m).measurableSet,
        ← compl_mem_ae_iff]
      filter_upwards [ae_all_iff.mpr (hΛ n).ae_continuous, hae_emp n] with ω hcω hemp hmem
      have hd : dist (LevyProkhorov.ofMeasure (empiricalMeasureOfFintype (x₀ n)))
          (LevyProkhorov.ofMeasure μ₀) < ((m : ℝ) + 1)⁻¹ := Metric.mem_ball.mp hn
      have ht0_eq : empiricalMeasurePath T (Λ n) ω t₀ =
          empiricalMeasureOfFintype (fun i ↦ Λ n i 0 ω) :=
        empiricalMeasurePath_apply_of_continuous hcω t₀
      have hmem' : ((m : ℝ) + 1)⁻¹ <
          dist (LevyProkhorov.ofMeasure (empiricalMeasurePath T (Λ n) ω t₀))
            (LevyProkhorov.ofMeasure μ₀) := hmem
      have hemp' : empiricalMeasureOfFintype (fun i ↦ Λ n i 0 ω) =
          empiricalMeasureOfFintype (x₀ n) := hemp
      rw [ht0_eq, hemp'] at hmem'
      exact not_lt_of_ge hmem'.le hd
    have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hQ (hV_open m)
    have hev_k : (fun k ↦ (empiricalMeasurePathLaw (hB (φ k)) (hΛ (φ k)) T : Measure E) (V m))
        =ᶠ[atTop] fun _ ↦ (0 : ℝ≥0∞) := hφ.tendsto_atTop.eventually hev0
    rwa [Filter.liminf_congr hev_k, liminf_const, nonpos_iff_eq_zero] at hle
  have hQ_init_ne : (Q : Measure E) {γ : E | γ t₀ ≠ μ₀} = 0 := by
    refine measure_mono_null (fun γ hne ↦ ?_) (measure_iUnion_null hQ_V)
    have hpos : 0 < dist (LevyProkhorov.ofMeasure (γ t₀)) (LevyProkhorov.ofMeasure μ₀) :=
      dist_pos.mpr fun heq ↦ hne (congrArg LevyProkhorov.toMeasure heq)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
    have hmem_m : γ ∈ V m := by
      change ((m : ℝ) + 1)⁻¹ <
        dist (LevyProkhorov.ofMeasure (γ t₀)) (LevyProkhorov.ofMeasure μ₀)
      rw [← one_div]
      exact hm
    exact mem_iUnion.mpr ⟨m, hmem_m⟩
  have hQ_eq := subseq_support_limitingEq hN_top hB hcB hc_lim hΛ hT hφ hQ
  have hclosed := isClosed_setOf_init_and_satisfiesBetaLaguerreLimitingEq α c hT μ₀
  have hnull : (Q : Measure E)
      {γ : E | γ t₀ = μ₀ ∧ SatisfiesBetaLaguerreLimitingEq α c T (pathToCurve hT γ)}ᶜ = 0 := by
    refine measure_mono_null (fun γ hnot ↦ ?_) (measure_union_null hQ_init_ne hQ_eq)
    by_cases h0 : γ t₀ = μ₀
    · exact Or.inr fun heq ↦ hnot ⟨h0, heq⟩
    · exact Or.inl h0
  exact ⟨(prob_compl_eq_zero_iff hclosed.measurableSet).mp hnull,
    Measure.support_subset_of_isClosed hclosed (mem_ae_iff.mpr hnull)⟩

/-- **Tightness and subsequential-limit integro-differential equation directly in
`C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ≥0)`** under weak convergence of initial empirical
measures on `ℝ≥0` and uniformly bounded initial logarithmic moments. -/
theorem isTight_and_subseq_limitingEq_nnreal_of_tendsto_init
    (hN_top : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop)
    (hB : ∀ n, IsFilteredIndepPreBrownian (ℱ n) (B n) (P n))
    (hcB : ∀ n i, ∀ᵐ ω ∂(P n), Continuous (fun t ↦ B n i t ω)) {α c : ℝ} {β : ℕ → ℝ}
    (hc_lim : Tendsto (fun n ↦ β n * (N n : ℝ)) atTop (𝓝 (2 * c)))
    {Λ : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ} (hΛ : ∀ n, IsBetaLaguerreProcess (hB n) α (β n) (Λ n))
    {x₀ : ∀ n, Fin (N n) → ℝ} (hinit : ∀ n i, Λ n i 0 =ᵐ[P n] fun _ ↦ x₀ n i)
    {μ₀ : ProbabilityMeasure ℝ≥0}
    (hμ₀ : Tendsto (fun n ↦ empiricalMeasureOfFintype (fun i ↦ Real.toNNReal (x₀ n i)))
      atTop (𝓝 μ₀))
    (hlog : BddAbove (Set.range fun n ↦
      ∫ x, Real.log (1 + x) ∂(empiricalMeasureOfFintype (x₀ n) : Measure ℝ)))
    {T : ℝ} (hT : 0 ≤ T) :
    IsTightMeasureSet (Set.range fun n ↦
      (empiricalMeasureNNPathLaw (hB n) (hΛ n) T :
        Measure C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ≥0))) ∧
    (∃ (φ : ℕ → ℕ) (Q : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ≥0)),
      StrictMono φ ∧
        Tendsto (fun k ↦ empiricalMeasureNNPathLaw (hB (φ k)) (hΛ (φ k)) T) atTop (𝓝 Q)) ∧
    ∀ (φ : ℕ → ℕ) (Q : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ≥0)),
      StrictMono φ →
      Tendsto (fun k ↦ empiricalMeasureNNPathLaw (hB (φ k)) (hΛ (φ k)) T) atTop (𝓝 Q) →
        (Q : Measure C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ≥0))
          {γ | γ ⟨0, ⟨le_rfl, hT⟩⟩ = μ₀ ∧
            SatisfiesBetaLaguerreLimitingEq α c T (pathToCurve hT (pushNNRealPath T γ))} = 1 ∧
        Measure.support (Q : Measure C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ≥0)) ⊆
          {γ | γ ⟨0, ⟨le_rfl, hT⟩⟩ = μ₀ ∧
            SatisfiesBetaLaguerreLimitingEq α c T (pathToCurve hT (pushNNRealPath T γ))} := by
  have hx₀_nn (n : ℕ) (i : Fin (N n)) : 0 ≤ x₀ n i := by
    have := (hB n).isProbabilityMeasure
    obtain ⟨ω, hWω, hinitω⟩ :=
      ((hΛ n).ae_weylChamberB.and (ae_all_iff.mpr (hinit n))).exists
    have h0 : Λ n i 0 ω = x₀ n i := hinitω i
    linarith [(hWω 0).1 i]
  have hμ₀_real : Tendsto (fun n ↦ empiricalMeasureOfFintype (x₀ n)) atTop
      (𝓝 (pushNNRealProb μ₀)) := by
    have hcomp := (continuous_pushNNRealProb.tendsto μ₀).comp hμ₀
    refine hcomp.congr fun n ↦ ?_
    rw [Function.comp_apply, ← pullNNRealProb_empiricalMeasureOfFintype]
    exact pushNNRealProb_pullNNRealProb_of_Iio_zero
      (empiricalMeasureOfFintype_apply_Iio_zero (hx₀_nn n))
  obtain ⟨htight_R, ⟨φ₀, Q₀_R, hφ₀, hQ₀_R⟩, hsubseq_R⟩ :=
    isTight_and_subseq_limitingEq_of_tendsto_init hN_top hB hcB hc_lim hΛ hinit hμ₀_real hlog hT
  have htight_NN : IsTightMeasureSet (Set.range fun n ↦
      (empiricalMeasureNNPathLaw (hB n) (hΛ n) T :
        Measure C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ≥0))) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight_R ⊢
    intro ε hε
    obtain ⟨K, hK_comp, hK_tail⟩ := htight_R ε hε
    refine ⟨pullNNRealPath T '' K, hK_comp.image (continuous_pullNNRealPath T), ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [← map_pullNNRealPath_empiricalMeasurePathLaw, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (continuous_pullNNRealPath T).measurable
        (hK_comp.image (continuous_pullNNRealPath T)).isClosed.measurableSet.compl]
    exact (measure_mono (compl_subset_compl.mpr (subset_preimage_image _ _))).trans
      (hK_tail _ (mem_range_self n))
  have hex_NN : ∃ (φ : ℕ → ℕ) (Q : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ≥0)),
      StrictMono φ ∧
        Tendsto (fun k ↦ empiricalMeasureNNPathLaw (hB (φ k)) (hΛ (φ k)) T) atTop (𝓝 Q) := by
    refine ⟨φ₀, Q₀_R.map (pullNNRealPath T), hφ₀, ?_⟩
    simpa only [map_pullNNRealPath_empiricalMeasurePathLaw] using
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ Q₀_R hQ₀_R
        (continuous_pullNNRealPath T)
  refine ⟨htight_NN, hex_NN, fun φ Q hφ hQ ↦ ?_⟩
  have hQ_push : Tendsto (fun k ↦ empiricalMeasurePathLaw (hB (φ k)) (hΛ (φ k)) T) atTop
      (𝓝 (Q.map (pushNNRealPath T))) := by
    simpa only [map_pushNNRealPath_empiricalMeasureNNPathLaw] using
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ Q hQ (continuous_pushNNRealPath T)
  have hR := (hsubseq_R φ (Q.map (pushNNRealPath T)) hφ hQ_push).1
  let SolR : Set C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ) :=
    {γ | γ ⟨0, ⟨le_rfl, hT⟩⟩ = pushNNRealProb μ₀ ∧
      SatisfiesBetaLaguerreLimitingEq α c T (pathToCurve hT γ)}
  have hSolR_closed :=
    isClosed_setOf_init_and_satisfiesBetaLaguerreLimitingEq α c hT (pushNNRealProb μ₀)
  let SolNN : Set C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ≥0) :=
    {γ | γ ⟨0, ⟨le_rfl, hT⟩⟩ = μ₀ ∧
      SatisfiesBetaLaguerreLimitingEq α c T (pathToCurve hT (pushNNRealPath T γ))}
  have hpre_eq : pushNNRealPath T ⁻¹' SolR = SolNN := by
    ext γ
    simp only [mem_preimage, SolR, SolNN, mem_ofPred_eq, pushNNRealPath_apply]
    refine ⟨fun ⟨h0, heq⟩ ↦ ⟨?_, heq⟩, fun ⟨h0, heq⟩ ↦ ⟨h0 ▸ rfl, heq⟩⟩
    have := congrArg pullNNRealProb h0
    simpa only [pullNNRealProb_pushNNRealProb] using this
  have hSolNN_closed : IsClosed SolNN := by
    rw [← hpre_eq]; exact hSolR_closed.preimage (continuous_pushNNRealPath T)
  have hQ_one : (Q : Measure _) SolNN = 1 := by
    rw [← hpre_eq, ← Measure.map_apply (continuous_pushNNRealPath T).measurable
      hSolR_closed.measurableSet]
    exact hR
  have hQ_null : (Q : Measure _) SolNNᶜ = 0 :=
    (prob_compl_eq_zero_iff hSolNN_closed.measurableSet).mpr hQ_one
  exact ⟨hQ_one, Measure.support_subset_of_isClosed hSolNN_closed (mem_ae_iff.mpr hQ_null)⟩

/-- **Moment-condition corollary**: Conditions **H1** and **H2** imply weak convergence of the
initial empirical measures, uniform boundedness of initial logarithmic moments, path-space
tightness, and subsequential-limit support on solutions of `SatisfiesBetaLaguerreLimitingEq`. -/
theorem isTight_and_subseq_limitingEq_of_H1_H2
    (hN_top : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop)
    (hB : ∀ n, IsFilteredIndepPreBrownian (ℱ n) (B n) (P n))
    (hcB : ∀ n i, ∀ᵐ ω ∂(P n), Continuous (fun t ↦ B n i t ω)) {α c : ℝ} (hα : 0 < α)
    (hc : 0 ≤ c) {β : ℕ → ℝ} (hc_lim : Tendsto (fun n ↦ β n * (N n : ℝ)) atTop (𝓝 (2 * c)))
    {Λ : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ} (hΛ : ∀ n, IsBetaLaguerreProcess (hB n) α (β n) (Λ n))
    {x₀ : ∀ n, Fin (N n) → ℝ} {a : ℕ → ℝ} (hH1 : SatisfiesMomentH1 N x₀ a)
    (hH2 : SatisfiesMomentBoundCarleman α c a)
    (hinit : ∀ n i, Λ n i 0 =ᵐ[P n] fun _ ↦ x₀ n i) {T : ℝ} (hT : 0 ≤ T) :
    ∃ μ₀ : ProbabilityMeasure ℝ,
      IsMomentDeterminateOn (Ici (0 : ℝ)) (μ₀ : Measure ℝ) ∧
      (∀ k : ℕ, 1 ≤ k → ∫ x, x ^ k ∂(μ₀ : Measure ℝ) = a k) ∧
      Tendsto (fun n ↦ empiricalMeasureOfFintype (x₀ n)) atTop (𝓝 μ₀) ∧
      BddAbove (Set.range fun n ↦
        ∫ x, Real.log (1 + x) ∂(empiricalMeasureOfFintype (x₀ n) : Measure ℝ)) ∧
      IsTightMeasureSet (Set.range fun n ↦
        (empiricalMeasurePathLaw (hB n) (hΛ n) T :
          Measure C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ))) ∧
      ∀ (φ : ℕ → ℕ) (Q : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ)),
        StrictMono φ →
        Tendsto (fun k ↦ empiricalMeasurePathLaw (hB (φ k)) (hΛ (φ k)) T) atTop (𝓝 Q) →
          (Q : Measure C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ))
            {γ | γ ⟨0, ⟨le_rfl, hT⟩⟩ = μ₀ ∧
              SatisfiesBetaLaguerreLimitingEq α c T (pathToCurve hT γ)} = 1 ∧
          Measure.support (Q : Measure C(Set.Icc (0 : ℝ) T, ProbabilityMeasure ℝ)) ⊆
            {γ | γ ⟨0, ⟨le_rfl, hT⟩⟩ = μ₀ ∧
              SatisfiesBetaLaguerreLimitingEq α c T (pathToCurve hT γ)} := by
  have hx₀_nn (n : ℕ) (i : Fin (N n)) : 0 ≤ x₀ n i := by
    have := (hB n).isProbabilityMeasure
    obtain ⟨ω, hWω, hinitω⟩ :=
      ((hΛ n).ae_weylChamberB.and (ae_all_iff.mpr (hinit n))).exists
    have h0 : Λ n i 0 ω = x₀ n i := hinitω i
    linarith [(hWω 0).1 i]
  obtain ⟨μ₀, hdet, hmom, hμ₀_tend⟩ :=
    exists_tendsto_initial_empiricalMeasure_of_H1_H2 hx₀_nn hα hc hH1 hH2
  have hlog := (bddAbove_integral_log_one_add_of_H1 hx₀_nn hH1).2
  obtain ⟨htight, -, hsub⟩ := isTight_and_subseq_limitingEq_of_tendsto_init
    hN_top hB hcB hc_lim hΛ hinit hμ₀_tend hlog hT
  exact ⟨μ₀, hdet, hmom, hμ₀_tend, hlog, htight, hsub⟩

end SequenceTheorems

end Papers.arxiv_2004_14613
end
end
