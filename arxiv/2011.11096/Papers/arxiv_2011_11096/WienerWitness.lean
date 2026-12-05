module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryeongkyung Yoon, Harish S. Bhat, Braxton
   Osting, "A non-autonomous equation discovery method for time signal classification",
   arXiv:2011.11096 (v1), https://arxiv.org/abs/2011.11096v1, DOI:
   https://doi.org/10.1137/21M1405216. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.LevyCiesielski
public import PaperLib.Probability.FunctionalLimit.BrownianGluing
public import Mathlib.Probability.BrownianMotion.Basic

import Mathlib.Probability.Independence.Basic

/-!
# Concrete Multi-Dimensional Continuous Pre-Brownian Motion Witness

This module builds a concrete $n$-dimensional independent continuous pre-Brownian motion
(`naedWienerSampleMeasure n`, `naedWienerSampleProcess n`) under standard Lean axioms by
delegating the standard Wiener measure on `C(unitInterval, ℝ)` to the canonical `PaperLib`
Lévy–Ciesielski construction (`ProbabilityTheory.levyCiesielskiWienerMeasure` in
`PaperLib.Probability.BrownianMotion.LevyCiesielski`) and pathwise gluing on `[0, ∞)` to
`ProbabilityTheory.gluedWienerProcess` (`PaperLib.Probability.FunctionalLimit.BrownianGluing`),
providing the probability-space realization needed by
`Papers.arxiv_2011_11096.StochasticStability`:

1. **Standard Wiener measure on `[0, 1]`**: `dyadicWienerMeasure` aliases
   `ProbabilityTheory.levyCiesielskiWienerMeasure`, with `isWienerMeasure_dyadicWienerMeasure`
   witnessing `ProbabilityTheory.IsWienerMeasure 1`.
2. **Glued $n$-dimensional independent Brownian motion on `[0, ∞)`**:
   `naedWienerSampleMeasure n` is the finite product of `n` independent copies of
   `ProbabilityTheory.levyCiesielskiStdMeasure`, and
   `naedWienerSampleProcess n j t ω := ProbabilityTheory.gluedWienerProcess t (ω j)`, together
   with probability, `IsPreBrownianReal`, `iIndepFun`, strong measurability, pathwise continuity,
   and zero-initialization theorems.
-/

public section

namespace Papers.arxiv_2011_11096

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-! ### Standard Wiener Measure on `C(unitInterval, ℝ)` -/

/-- Canonical standard Wiener Borel probability measure on `C(unitInterval, ℝ)`, delegating to
`ProbabilityTheory.levyCiesielskiWienerMeasure`. -/
noncomputable abbrev dyadicWienerMeasure : Measure C(unitInterval, ℝ) :=
  ProbabilityTheory.levyCiesielskiWienerMeasure

/-- `dyadicWienerMeasure` is a standard Wiener measure (`IsWienerMeasure 1`) on
`C(unitInterval, ℝ)`. -/
theorem isWienerMeasure_dyadicWienerMeasure :
    ProbabilityTheory.IsWienerMeasure 1 dyadicWienerMeasure :=
  ProbabilityTheory.isWienerMeasure_levyCiesielskiWienerMeasure

/-! ### Independent Multi-Dimensional Glued Pre-Brownian Motion -/

/-- Canonical $n$-dimensional Wiener product sample measure on
`Fin n → ℕ → C(unitInterval, ℝ)`, built as the finite product of `n` independent copies of
`ProbabilityTheory.levyCiesielskiStdMeasure`. -/
noncomputable def naedWienerSampleMeasure (n : ℕ) :
    Measure (Fin n → ℕ → C(unitInterval, ℝ)) :=
  Measure.pi fun _ : Fin n ↦ ProbabilityTheory.levyCiesielskiStdMeasure

theorem naedWienerSampleMeasure_def (n : ℕ) :
    naedWienerSampleMeasure n =
      Measure.pi fun _ : Fin n ↦ Measure.infinitePi fun _ : ℕ ↦ dyadicWienerMeasure := by
  rw [naedWienerSampleMeasure, ProbabilityTheory.levyCiesielskiStdMeasure_def]

/-- Canonical $n$-dimensional continuous pre-Brownian motion on `[0, ∞)` defined over
`Fin n → ℕ → C(unitInterval, ℝ)` by gluing each coordinate's sequence of unit-interval paths via
`ProbabilityTheory.gluedWienerProcess`. -/
noncomputable def naedWienerSampleProcess (n : ℕ) (j : Fin n) (t : ℝ≥0)
    (ω : Fin n → ℕ → C(unitInterval, ℝ)) : ℝ :=
  ProbabilityTheory.gluedWienerProcess t (ω j)

theorem naedWienerSampleProcess_def (n : ℕ) (j : Fin n) (t : ℝ≥0)
    (ω : Fin n → ℕ → C(unitInterval, ℝ)) :
    naedWienerSampleProcess n j t ω = ProbabilityTheory.gluedWienerProcess t (ω j) := by
  rw [naedWienerSampleProcess]

@[simp, grind =]
theorem naedWienerSampleProcess_apply (n : ℕ) (j : Fin n) (t : ℝ≥0)
    (ω : Fin n → ℕ → C(unitInterval, ℝ)) :
    naedWienerSampleProcess n j t ω = ProbabilityTheory.gluedWienerProcess t (ω j) := by
  rw [naedWienerSampleProcess]

/-- `naedWienerSampleMeasure n` is a probability measure for every dimension `n : ℕ`. -/
theorem isProbabilityMeasure_naedWienerSampleMeasure (n : ℕ) :
    IsProbabilityMeasure (naedWienerSampleMeasure n) := by
  have := ProbabilityTheory.isProbabilityMeasure_levyCiesielskiStdMeasure
  rw [naedWienerSampleMeasure]
  infer_instance

/-- Each coordinate process `naedWienerSampleProcess n j` is a pre-Brownian motion under
`naedWienerSampleMeasure n`. -/
theorem isPreBrownianReal_naedWienerSampleProcess (n : ℕ) (j : Fin n) :
    ProbabilityTheory.IsPreBrownianReal (naedWienerSampleProcess n j)
      (naedWienerSampleMeasure n) where
  hasLaw I := by
    have := ProbabilityTheory.isProbabilityMeasure_levyCiesielskiStdMeasure
    have hpre := ProbabilityTheory.isPreBrownianReal_gluedWienerProcess_levyCiesielski
    have heval : MeasurePreserving (Function.eval j) (naedWienerSampleMeasure n)
        ProbabilityTheory.levyCiesielskiStdMeasure :=
      MeasureTheory.measurePreserving_eval
        (fun _ : Fin n ↦ ProbabilityTheory.levyCiesielskiStdMeasure) j
    exact (hpre.hasLaw I).comp heval.hasLaw

/-- The coordinate processes `j ↦ naedWienerSampleProcess n j` are mutually independent under
`naedWienerSampleMeasure n`. -/
theorem iIndepFun_naedWienerSampleProcess (n : ℕ) :
    ProbabilityTheory.iIndepFun (fun j ω t ↦ naedWienerSampleProcess n j t ω)
      (naedWienerSampleMeasure n) := by
  have := ProbabilityTheory.isProbabilityMeasure_levyCiesielskiStdMeasure
  have hm : Measurable (fun (x : ℕ → C(unitInterval, ℝ)) (t : ℝ≥0) ↦
      ProbabilityTheory.gluedWienerProcess t x) :=
    measurable_pi_iff.mpr ProbabilityTheory.measurable_gluedWienerProcess
  rw [naedWienerSampleMeasure]
  simp_rw [naedWienerSampleProcess_apply]
  exact ProbabilityTheory.iIndepFun_pi
    (μ := fun _ : Fin n ↦ ProbabilityTheory.levyCiesielskiStdMeasure)
    (X := fun _ (x : ℕ → C(unitInterval, ℝ)) (t : ℝ≥0) ↦
      ProbabilityTheory.gluedWienerProcess t x)
    fun _ ↦ hm.aemeasurable

/-- Every coordinate evaluation `naedWienerSampleProcess n j t` is strongly Borel measurable on
`Fin n → ℕ → C(unitInterval, ℝ)`. -/
@[fun_prop]
theorem stronglyMeasurable_naedWienerSampleProcess (n : ℕ) (j : Fin n) (t : ℝ≥0) :
    StronglyMeasurable (naedWienerSampleProcess n j t) :=
  ((ProbabilityTheory.measurable_gluedWienerProcess t).comp
    (measurable_pi_apply j)).stronglyMeasurable

/-- Every sample path `t ↦ naedWienerSampleProcess n j t ω` is continuous on `[0, ∞)`. -/
@[fun_prop]
theorem continuous_naedWienerSampleProcess (n : ℕ) (j : Fin n)
    (ω : Fin n → ℕ → C(unitInterval, ℝ)) :
    Continuous (naedWienerSampleProcess n j · ω) :=
  ProbabilityTheory.continuous_gluedWienerProcess (ω j)

/-- Every coordinate sample path of `naedWienerSampleProcess` starts at `0`. -/
@[grind =]
theorem naedWienerSampleProcess_zero (n : ℕ) (j : Fin n)
    (ω : Fin n → ℕ → C(unitInterval, ℝ)) :
    naedWienerSampleProcess n j 0 ω = 0 :=
  ProbabilityTheory.gluedWienerProcess_zero (ω j)

end Papers.arxiv_2011_11096
