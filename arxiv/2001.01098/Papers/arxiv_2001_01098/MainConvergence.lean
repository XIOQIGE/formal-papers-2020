module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Kamm, Stefano Pagliarani, Andrea
   Pascucci, "On the Stochastic Magnus Expansion and Its Application to SPDEs",
   arXiv:2001.01098v5 (2022-05-19), https://arxiv.org/abs/2001.01098, DOI:
   https://doi.org/10.1007/s10915-021-01633-6. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Papers.arxiv_2001_01098.ParametricFlowMorrey
public import Papers.arxiv_2001_01098.ParametricFlowUniqueness
public import Papers.arxiv_2001_01098.RawHittingTime
public import Papers.arxiv_2001_01098.MagnusRecursion

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Probability.BrownianMotion.BesselProcess
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Papers.arxiv_2001_01098.MatrixLogarithm
import Papers.arxiv_2001_01098.MatrixLogarithmAnalytic
import Papers.arxiv_2001_01098.PolydiscCauchy
import Papers.arxiv_2001_01098.StoppedLogarithmicSDE
import Papers.arxiv_2001_01098.VerificationLemma
import TauCeti.Probability.Process.StochasticInterval

/-!
# Main Convergence Theorem for the Stochastic Magnus Expansion

Assembles the main convergence theorem (`stochastic_magnus_convergence`, Theorem 1.1
`\label{th:convergence}` in Kamm, Pagliarani, and Pascucci, *On the stochastic Magnus expansion
and its application to SPDEs*, `arXiv:2001.01098v5`), constructing the raw-filtration stopping time
`magnusConvStoppingTime` (`\label{eq:def_tau}`), establishing Parts (i)–(iii) with explicit
norm-only tail constant `magnusConvTailConst` under standard Lean axioms, and providing an
explicit non-commuting `d = 2, q = 2` joint non-vacuity witness
(`stochastic_magnus_convergence_nonvacuity`).

## Main declarations

- `Papers.arxiv_2001_01098.magnusConvStoppingTime`,
  `Papers.arxiv_2001_01098.magnusConvStoppingTime_def`,
  `Papers.arxiv_2001_01098.isStoppingTime_magnusConvStoppingTime`,
  `Papers.arxiv_2001_01098.pos_and_le_magnusConvStoppingTime`
- `Papers.arxiv_2001_01098.magnusConvTailConst`,
  `Papers.arxiv_2001_01098.magnusConvTailConst_pos`,
  `Papers.arxiv_2001_01098.magnusConvTailConst_mono`
- `Papers.arxiv_2001_01098.stochastic_magnus_convergence`,
  `Papers.arxiv_2001_01098.stochastic_magnus_convergence_exists`,
  `Papers.arxiv_2001_01098.stochastic_magnus_convergence_uniform_tail`
- `Papers.arxiv_2001_01098.stochastic_magnus_convergence_nonvacuity`

## Source correspondence

- `magnus_final.tex` (`arXiv:2001.01098v5`, Theorem 1.1
  `\label{th:convergence}`, `\label{eq:logarith_real_2}`, `\label{eq:convergence}`,
  `\label{eq:estimate_tau_conv_b}`, `\label{eq:def_tau}`, lines 704–725 and 1813–2016).

## Source notes

None in this module (the origin-exponent repair for `\eqref{eq:derestimates_Xepsdel}` is
formalized in `Papers.arxiv_2001_01098.ParametricFlowMorrey`).
-/

public section

noncomputable section

namespace Papers.arxiv_2001_01098

open Filter Matrix MeasureTheory NormedSpace ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix.Norms.L2Operator

/-! ### 1. Raw-Filtration Convergence Stopping Time (`\label{eq:def_tau}`) -/

section StoppingTime

private lemma nonempty_ball_three : Nonempty (Metric.ball (0 : WithLp 2 (ℂ × ℂ)) 3) :=
  ⟨⟨0, Metric.mem_ball_self (by norm_num)⟩⟩

private def magnusBallDenseSeq : ℕ → ↑(Metric.ball (0 : WithLp 2 (ℂ × ℂ)) 3) :=
  let : Nonempty (Metric.ball (0 : WithLp 2 (ℂ × ℂ)) 3) := nonempty_ball_three
  (TopologicalSpace.exists_dense_seq (Metric.ball (0 : WithLp 2 (ℂ × ℂ)) 3)).choose

private lemma denseRange_magnusBallDenseSeq : DenseRange magnusBallDenseSeq := by
  let : Nonempty (Metric.ball (0 : WithLp 2 (ℂ × ℂ)) 3) := nonempty_ball_three
  exact (TopologicalSpace.exists_dense_seq (Metric.ball (0 : WithLp 2 (ℂ × ℂ)) 3)).choose_spec

private lemma logThreshold_pos : 0 < 1 - Real.exp (-Real.pi) := by
  have hlt : Real.exp (-Real.pi) < 1 := by
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (neg_lt_zero.mpr Real.pi_pos)
  linarith

private lemma logThreshold_lt_one : 1 - Real.exp (-Real.pi) < 1 := by
  linarith [Real.exp_pos (-Real.pi)]

private def magnusConvRaw {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if t = 0 then 0 else
    ⨆ n : ℕ, min (Matrix.matrixFrobNorm
      (paramFlow hW T A B (WithLp.ofLp (magnusBallDenseSeq n : WithLp 2 (ℂ × ℂ))).1
        (WithLp.ofLp (magnusBallDenseSeq n : WithLp 2 (ℂ × ℂ))).2 (min t T) ω - 1)) 1

/-- Convergence stopping time `τ` (`\label{eq:def_tau}`, `magnus_final.tex`, lines 709 and
1828–1842) on an arbitrary raw filtration `ℱ`, defined as the raw hitting time of
`[1 - exp(-π), ∞)` before horizon `T` by the countable-dense supremum of
`min ‖X^{ε,δ}_{t ∧ T} - I_d‖_F 1` over `B_3(0) ⊆ ℂ²`. -/
def magnusConvStoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) : Ω → WithTop ℝ≥0 :=
  rawHittingTime (magnusConvRaw hW T A B) (1 - Real.exp (-Real.pi)) T

/-- Definitional expansion of `magnusConvStoppingTime`. -/
theorem magnusConvStoppingTime_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) :
    magnusConvStoppingTime hW T A B =
      let : Nonempty (Metric.ball (0 : WithLp 2 (ℂ × ℂ)) 3) :=
        ⟨⟨0, Metric.mem_ball_self (by norm_num)⟩⟩
      let qSeq :=
        (TopologicalSpace.exists_dense_seq (Metric.ball (0 : WithLp 2 (ℂ × ℂ)) 3)).choose
      rawHittingTime (fun t ω ↦ if t = 0 then 0 else
        ⨆ n : ℕ, min (Matrix.matrixFrobNorm
          (paramFlow hW T A B (WithLp.ofLp (qSeq n : WithLp 2 (ℂ × ℂ))).1
            (WithLp.ofLp (qSeq n : WithLp 2 (ℂ × ℂ))).2 (min t T) ω - 1)) 1)
        (1 - Real.exp (-Real.pi)) T := by
  unfold magnusConvStoppingTime magnusConvRaw magnusBallDenseSeq; rfl

private lemma magnusConvRaw_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (ω : Ω) :
    magnusConvRaw hW T A B 0 ω = 0 := by
  simp [magnusConvRaw]

private lemma magnusConvRaw_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (t : ℝ≥0) (ω : Ω) :
    0 ≤ magnusConvRaw hW T A B t ω ∧ magnusConvRaw hW T A B t ω ≤ 1 := by
  dsimp only [magnusConvRaw]; split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · have hbdd : BddAbove (range fun n : ℕ ↦ min (Matrix.matrixFrobNorm
        (paramFlow hW T A B (WithLp.ofLp (magnusBallDenseSeq n : WithLp 2 (ℂ × ℂ))).1
          (WithLp.ofLp (magnusBallDenseSeq n : WithLp 2 (ℂ × ℂ))).2 (min t T) ω - 1)) 1) :=
      ⟨1, by rintro _ ⟨n, rfl⟩; exact min_le_right _ _⟩
    exact ⟨(le_min (Matrix.matrixFrobNorm_nonneg _) zero_le_one).trans (le_ciSup hbdd 0),
      ciSup_le fun _ ↦ min_le_right _ _⟩

private lemma measurable_ciSup_of_bddAbove {Ω : Type*} {m : MeasurableSpace Ω}
    {f : ℕ → Ω → ℝ} (hf : ∀ n, Measurable[m] (f n))
    (hbdd : ∀ ω, BddAbove (range fun n ↦ f n ω)) :
    Measurable[m] (fun ω ↦ ⨆ n : ℕ, f n ω) := by
  let : MeasurableSpace Ω := m
  refine measurable_of_Ioi fun a ↦ ?_
  have heq : (fun ω ↦ ⨆ n : ℕ, f n ω) ⁻¹' Ioi a = ⋃ n : ℕ, {ω | a < f n ω} := by
    ext ω; simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_ofPred_eq, lt_ciSup_iff (hbdd ω)]
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦ measurableSet_lt measurable_const (hf n)

private lemma measurable_magnusConvRaw {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B) (t : ℝ≥0) :
    Measurable[ℱ t] (magnusConvRaw hW T A B t) := by
  by_cases ht : t = 0
  · subst ht
    exact (show magnusConvRaw hW T A B 0 = fun _ ↦ 0 from
      funext fun ω ↦ magnusConvRaw_zero hW T A B ω) ▸ measurable_const
  · have heq : magnusConvRaw hW T A B t = fun ω ↦ ⨆ n : ℕ, min (Matrix.matrixFrobNorm
        (paramFlow hW T A B (WithLp.ofLp (magnusBallDenseSeq n : WithLp 2 (ℂ × ℂ))).1
          (WithLp.ofLp (magnusBallDenseSeq n : WithLp 2 (ℂ × ℂ))).2 (min t T) ω - 1)) 1 := by
      ext ω; simp only [magnusConvRaw, ht, ↓reduceIte]
    rw [heq]
    refine measurable_ciSup_of_bddAbove (fun n ↦ ?_) fun ω ↦
      ⟨1, by rintro _ ⟨n, rfl⟩; exact min_le_right _ _⟩
    have hm : Measurable[ℱ t] (paramFlow hW T A B
        (WithLp.ofLp (magnusBallDenseSeq n : WithLp 2 (ℂ × ℂ))).1
        (WithLp.ofLp (magnusBallDenseSeq n : WithLp 2 (ℂ × ℂ))).2 (min t T)) :=
      (measurable_paramFlow hW hc hA hB _ _ (min t T)).mono (ℱ.mono (min_le_left t T)) le_rfl
    exact (Matrix.continuous_matrixFrobNorm.measurable.comp (hm.sub measurable_const)).min
      measurable_const

/-- `magnusConvStoppingTime hW T A B` is an `ℱ`-stopping time on any raw filtration `ℱ`. -/
theorem isStoppingTime_magnusConvStoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B) :
    IsStoppingTime ℱ (magnusConvStoppingTime hW T A B) :=
  isStoppingTime_rawHittingTime ℱ (measurable_magnusConvRaw hW hc hA hB)
    (magnusConvRaw_bounds hW T A B) (magnusConvRaw_zero hW T A B) logThreshold_pos T

/-- `magnusConvStoppingTime hW T A B` satisfies `0 < τ ω ≤ T` pointwise for every `ω : Ω`
whenever `0 < T`. -/
theorem pos_and_le_magnusConvStoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {T : ℝ≥0} (hT : 0 < T)
    (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (ω : Ω) :
    0 < magnusConvStoppingTime hW T A B ω ∧ magnusConvStoppingTime hW T A B ω ≤ T :=
  pos_and_le_rawHittingTime (magnusConvRaw_bounds hW T A B) (magnusConvRaw_zero hW T A B)
    logThreshold_pos hT ω

private lemma magnusConvRaw_eq_iSup_of_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {T : ℝ≥0}
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {ω : Ω}
    (h0 : ∀ ε δ : ℂ, paramFlow hW T A B ε δ 0 ω = 1) (t : ℝ≥0) :
    magnusConvRaw hW T A B t ω = ⨆ n : ℕ, min (Matrix.matrixFrobNorm
      (paramFlow hW T A B (WithLp.ofLp (magnusBallDenseSeq n : WithLp 2 (ℂ × ℂ))).1
        (WithLp.ofLp (magnusBallDenseSeq n : WithLp 2 (ℂ × ℂ))).2 (min t T) ω - 1)) 1 := by
  by_cases ht : t = 0
  · subst ht; simp only [magnusConvRaw, ↓reduceIte, min_eq_left zero_le]
    have hconst : (fun n : ℕ ↦ min (Matrix.matrixFrobNorm
        (paramFlow hW T A B (WithLp.ofLp (magnusBallDenseSeq n : WithLp 2 (ℂ × ℂ))).1
          (WithLp.ofLp (magnusBallDenseSeq n : WithLp 2 (ℂ × ℂ))).2 0 ω - 1)) 1) =
        fun _ ↦ (0 : ℝ) := funext fun n ↦ by
      rw [h0, sub_self, Matrix.matrixFrobNorm_zero, min_eq_left zero_le_one]
    rw [hconst, ciSup_const]
  · simp only [magnusConvRaw, ht, ↓reduceIte]

private lemma continuous_magnusConvRaw_of_reg {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {T : ℝ≥0}
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {ω : Ω}
    (hcont : Continuous (fun p : ℝ≥0 × WithLp 2 (ℂ × ℂ) ↦
      paramFlow hW T A B (WithLp.ofLp p.2).1 (WithLp.ofLp p.2).2 p.1 ω))
    (h0 : ∀ ε δ : ℂ, paramFlow hW T A B ε δ 0 ω = 1) :
    Continuous (fun t ↦ magnusConvRaw hW T A B t ω) := by
  let G : ℝ≥0 × WithLp 2 (ℂ × ℂ) → ℝ := fun p ↦
    min (Matrix.matrixFrobNorm (paramFlow hW T A B (WithLp.ofLp p.2).1 (WithLp.ofLp p.2).2
      p.1 ω - 1)) 1
  have hG_cont : Continuous G :=
    (Matrix.continuous_matrixFrobNorm.comp (hcont.sub continuous_const)).min continuous_const
  let K : Set (ℝ≥0 × WithLp 2 (ℂ × ℂ)) := Icc 0 T ×ˢ Metric.closedBall 0 3
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 3)
  have huc := hK_comp.uniformContinuousOn_of_continuous hG_cont.continuousOn
  rw [Metric.continuous_iff]
  intro t₀ ε hε
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  rw [magnusConvRaw_eq_iSup_of_zero hW h0 t, magnusConvRaw_eq_iSup_of_zero hW h0 t₀]
  have hbdd (u : ℝ≥0) : BddAbove (range fun n : ℕ ↦
      G (min u T, (magnusBallDenseSeq n : WithLp 2 (ℂ × ℂ)))) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact min_le_right _ _⟩
  have hpt (n : ℕ) : |G (min t T, (magnusBallDenseSeq n : WithLp 2 (ℂ × ℂ))) -
      G (min t₀ T, (magnusBallDenseSeq n : WithLp 2 (ℂ × ℂ)))| < ε / 2 := by
    have hmem (u : ℝ≥0) : (min u T, (magnusBallDenseSeq n : WithLp 2 (ℂ × ℂ))) ∈ K :=
      ⟨⟨zero_le, min_le_right u T⟩, Metric.ball_subset_closedBall (magnusBallDenseSeq n).2⟩
    have hd_min : dist (min t T) (min t₀ T) < δ := by
      have h1 : |(min (t : ℝ) (T : ℝ)) - min (t₀ : ℝ) (T : ℝ)| ≤ |(t : ℝ) - (t₀ : ℝ)| :=
        abs_min_sub_min_le_max (t : ℝ) (T : ℝ) (t₀ : ℝ) (T : ℝ) |>.trans_eq (by simp)
      have hd_eq : dist (min t T) (min t₀ T) = |min (t : ℝ) (T : ℝ) - min (t₀ : ℝ) (T : ℝ)| := by
        rw [NNReal.dist_eq, NNReal.coe_min, NNReal.coe_min]
      rw [hd_eq]; rw [NNReal.dist_eq] at ht; exact h1.trans_lt ht
    have hdp : dist (min t T, (magnusBallDenseSeq n : WithLp 2 (ℂ × ℂ)))
        (min t₀ T, (magnusBallDenseSeq n : WithLp 2 (ℂ × ℂ))) < δ := by
      rw [Prod.dist_eq, dist_self]; exact max_lt hd_min hδ
    simpa only [Real.dist_eq] using hdist _ (hmem t) _ (hmem t₀) hdp
  have hle1 : (⨆ n : ℕ, G (min t T, (magnusBallDenseSeq n : WithLp 2 (ℂ × ℂ)))) ≤
      (⨆ n : ℕ, G (min t₀ T, (magnusBallDenseSeq n : WithLp 2 (ℂ × ℂ)))) + ε / 2 :=
    ciSup_le fun n ↦ by
      have h1 := (abs_lt.mp (hpt n)).2
      have h2 := le_ciSup (hbdd t₀) n
      linarith
  have hle2 : (⨆ n : ℕ, G (min t₀ T, (magnusBallDenseSeq n : WithLp 2 (ℂ × ℂ)))) ≤
      (⨆ n : ℕ, G (min t T, (magnusBallDenseSeq n : WithLp 2 (ℂ × ℂ)))) + ε / 2 :=
    ciSup_le fun n ↦ by
      have h1 := (abs_lt.mp (hpt n)).1
      have h2 := le_ciSup (hbdd t) n
      linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma frobNorm_paramFlow_sub_one_lt_of_lt_tau {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {T : ℝ≥0} (hT : 0 < T)
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {ω : Ω}
    (hcont : Continuous (fun p : ℝ≥0 × WithLp 2 (ℂ × ℂ) ↦
      paramFlow hW T A B (WithLp.ofLp p.2).1 (WithLp.ofLp p.2).2 p.1 ω))
    (h0 : ∀ ε δ : ℂ, paramFlow hW T A B ε δ 0 ω = 1)
    {s : ℝ≥0} (hs : (s : WithTop ℝ≥0) < magnusConvStoppingTime hW T A B ω)
    {ε δ : ℂ} (hz : WithLp.toLp 2 (ε, δ) ∈ Metric.ball (0 : WithLp 2 (ℂ × ℂ)) 3) :
    Matrix.matrixFrobNorm (paramFlow hW T A B ε δ s ω - 1) < 1 - Real.exp (-Real.pi) := by
  have hcY := continuous_magnusConvRaw_of_reg hW hcont h0
  have hlt := rawHittingTime_lt_bound (magnusConvRaw_bounds hW T A B)
    (magnusConvRaw_zero hW T A B) logThreshold_pos hcY hs
  have hsT : s ≤ T :=
    WithTop.coe_le_coe.mp (hs.le.trans (pos_and_le_magnusConvStoppingTime hW hT A B ω).2)
  let z : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (ε, δ)
  let g : WithLp 2 (ℂ × ℂ) → ℝ := fun w ↦
    min (Matrix.matrixFrobNorm (paramFlow hW T A B (WithLp.ofLp w).1 (WithLp.ofLp w).2
      (min s T) ω - 1)) 1
  have hg_cont : Continuous g :=
    (Matrix.continuous_matrixFrobNorm.comp
      ((hcont.comp (continuous_const.prodMk continuous_id)).sub continuous_const)).min
      continuous_const
  have hg_le : g z ≤ magnusConvRaw hW T A B s ω := by
    rw [magnusConvRaw_eq_iSup_of_zero hW h0 s]
    have hbdd : BddAbove (range fun n : ℕ ↦ g (magnusBallDenseSeq n : WithLp 2 (ℂ × ℂ))) :=
      ⟨1, by rintro _ ⟨n, rfl⟩; exact min_le_right _ _⟩
    refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    obtain ⟨δ', hδ', hball⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := z)) η hη
    obtain ⟨n, hn⟩ := denseRange_magnusBallDenseSeq.exists_dist_lt (⟨z, hz⟩ :
      Metric.ball (0 : WithLp 2 (ℂ × ℂ)) 3) hδ'
    have hgn : g z < g (magnusBallDenseSeq n : WithLp 2 (ℂ × ℂ)) + η := by
      have hd : dist (magnusBallDenseSeq n : WithLp 2 (ℂ × ℂ)) z < δ' := by
        simpa only [Subtype.dist_eq, dist_comm] using hn
      have h1 := (abs_lt.mp (by simpa only [Real.dist_eq] using hball hd)).1
      linarith
    have hsup_ge : g (magnusBallDenseSeq n : WithLp 2 (ℂ × ℂ)) ≤
        ⨆ k : ℕ, g (magnusBallDenseSeq k : WithLp 2 (ℂ × ℂ)) := le_ciSup hbdd n
    change g z < (⨆ k : ℕ, g (magnusBallDenseSeq k : WithLp 2 (ℂ × ℂ))) + η
    linarith
  have hmin_lt : g z < 1 - Real.exp (-Real.pi) := hg_le.trans_lt hlt
  have hmin_lt1 : g z < 1 := hmin_lt.trans logThreshold_lt_one
  have heq_min : g z = Matrix.matrixFrobNorm (paramFlow hW T A B ε δ s ω - 1) := by
    dsimp only [g, z] at hmin_lt1 ⊢
    rw [min_eq_left hsT] at hmin_lt1 ⊢
    by_contra hne
    have hge : 1 ≤ Matrix.matrixFrobNorm (paramFlow hW T A B ε δ s ω - 1) := by
      by_contra hlt1; push Not at hlt1; exact hne (min_eq_left hlt1.le)
    rw [min_eq_right hge] at hmin_lt1; exact lt_irrefl _ hmin_lt1
  rwa [← heq_min]

private lemma frobNorm_paramFlow_sub_one_le_of_le_tau {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {T : ℝ≥0} (hT : 0 < T)
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {ω : Ω}
    (hcont : Continuous (fun p : ℝ≥0 × WithLp 2 (ℂ × ℂ) ↦
      paramFlow hW T A B (WithLp.ofLp p.2).1 (WithLp.ofLp p.2).2 p.1 ω))
    (h0 : ∀ ε δ : ℂ, paramFlow hW T A B ε δ 0 ω = 1)
    {s : ℝ≥0} (hs : (s : WithTop ℝ≥0) ≤ magnusConvStoppingTime hW T A B ω)
    {ε δ : ℂ} (hz : WithLp.toLp 2 (ε, δ) ∈ Metric.ball (0 : WithLp 2 (ℂ × ℂ)) 3) :
    Matrix.matrixFrobNorm (paramFlow hW T A B ε δ s ω - 1) ≤ 1 - Real.exp (-Real.pi) := by
  rcases eq_or_lt_of_le hs with hs_eq | hs_lt
  · have hpos := (pos_and_le_magnusConvStoppingTime hW hT A B ω).1
    have hs_pos : 0 < s := WithTop.coe_lt_coe.mp (hs_eq ▸ hpos)
    let seq (k : ℕ) : ℝ≥0 := s * ((k : ℝ≥0) / ((k : ℝ≥0) + 1))
    have hseq_lt (k : ℕ) : (seq k : WithTop ℝ≥0) < magnusConvStoppingTime hW T A B ω := by
      rw [← hs_eq, WithTop.coe_lt_coe]
      have hk : (k : ℝ≥0) / ((k : ℝ≥0) + 1) < 1 :=
        (div_lt_one (by positivity)).mpr (lt_add_one (k : ℝ≥0))
      simpa [seq] using mul_lt_mul_of_pos_left hk hs_pos
    have hseq_lim : Tendsto seq atTop (𝓝 s) := by
      have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) / ((k : ℝ) + 1))) atTop (𝓝 1) := by
        have heq_f : (fun k : ℕ ↦ ((k : ℝ) / ((k : ℝ) + 1))) = fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 1) :=
          funext fun k ↦ by
            have hk : (k : ℝ) + 1 ≠ 0 := by positivity
            rw [one_sub_div hk]; ring
        rw [heq_f]
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact NNReal.tendsto_coe.mp (by simpa [seq] using h1.const_mul (s : ℝ))
    have hf_cont : Continuous (fun u : ℝ≥0 ↦ Matrix.matrixFrobNorm
        (paramFlow hW T A B ε δ u ω - 1)) :=
      Matrix.continuous_matrixFrobNorm.comp
        ((hcont.comp (continuous_id.prodMk (continuous_const (y := WithLp.toLp 2 (ε, δ))))).sub
          continuous_const)
    exact le_of_tendsto (hf_cont.continuousAt.tendsto.comp hseq_lim)
      (.of_forall fun k ↦
        (frobNorm_paramFlow_sub_one_lt_of_lt_tau hW hT hcont h0 (hseq_lt k) hz).le)
  · exact (frobNorm_paramFlow_sub_one_lt_of_lt_tau hW hT hcont h0 hs_lt hz).le

end StoppingTime

/-! ### 2. Stopped Holomorphic Matrix Logarithm and Polydisc Cauchy Coefficients -/

section StoppedLogarithmCoefficients

private def clampOpBall {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  let r := 1 - Real.exp (-Real.pi)
  1 + ((r / max ‖M - 1‖ r : ℝ) : ℂ) • (M - 1)

private lemma continuous_clampOpBall {d : ℕ} :
    Continuous (clampOpBall (d := d)) := by
  let r := 1 - Real.exp (-Real.pi)
  have hden : ∀ M : Matrix (Fin d) (Fin d) ℂ, max ‖M - 1‖ r ≠ 0 := fun M ↦
    (logThreshold_pos.trans_le (le_max_right _ _)).ne'
  have hscale : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦
      ((r / max ‖M - 1‖ r : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (continuous_const.div ((continuous_norm.comp (continuous_id.sub continuous_const)).max
        continuous_const) hden)
  exact continuous_const.add (hscale.smul (continuous_id.sub continuous_const))

private lemma opNorm_clampOpBall_sub_one_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    ‖clampOpBall M - 1‖ ≤ 1 - Real.exp (-Real.pi) := by
  let r := 1 - Real.exp (-Real.pi)
  have hr : 0 < r := logThreshold_pos
  have hmax : 0 < max ‖M - 1‖ r := hr.trans_le (le_max_right _ _)
  dsimp only [clampOpBall]
  rw [add_sub_cancel_left, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg hr.le hmax.le)]
  rcases le_total ‖M - 1‖ r with hle | hge
  · rw [max_eq_right hle, div_self hr.ne', one_mul]; exact hle
  · rw [max_eq_left hge, div_mul_cancel₀ _ (hr.trans_le hge).ne']

private lemma clampOpBall_eq_self_of_le {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : ‖M - 1‖ ≤ 1 - Real.exp (-Real.pi)) : clampOpBall M = M := by
  let r := 1 - Real.exp (-Real.pi)
  have hr : 0 < r := logThreshold_pos
  dsimp only [clampOpBall]
  rw [max_eq_right hM, div_self hr.ne', Complex.ofReal_one, one_smul, add_sub_cancel]

private lemma continuous_log_clampOpBall {d : ℕ} :
    Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦ NormedSpace.log (clampOpBall M)) :=
  (analyticOnNhd_log_matrix_ball (𝕜 := ℂ) (d := d)).continuousOn.comp_continuous
    continuous_clampOpBall fun M ↦
      (opNorm_clampOpBall_sub_one_le M).trans_lt logThreshold_lt_one

private lemma opNorm_log_clampOpBall_le_pi {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    ‖NormedSpace.log (clampOpBall M)‖ ≤ Real.pi := by
  have hle := opNorm_clampOpBall_sub_one_le M
  have hlt1 : ‖clampOpBall M - 1‖ < 1 := hle.trans_lt logThreshold_lt_one
  have hexp : Real.exp (-Real.pi) ≤ 1 - ‖clampOpBall M - 1‖ := by linarith
  have hlog : -Real.pi ≤ Real.log (1 - ‖clampOpBall M - 1‖) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp
  exact (opNorm_log_le_neg_log_one_sub hlt1).trans (by linarith)

private lemma closedPolydisc_three_halves_subset_ball_three {z : Fin 2 → ℂ}
    (hz : z ∈ Set.univ.pi fun _ : Fin 2 ↦ Metric.closedBall (0 : ℂ) (3 / 2)) :
    WithLp.toLp 2 (z 0, z 1) ∈ Metric.ball (0 : WithLp 2 (ℂ × ℂ)) 3 := by
  have h0 : ‖z 0‖ ≤ 3 / 2 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz 0 trivial
  have h1 : ‖z 1‖ ≤ 3 / 2 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz 1 trivial
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖WithLp.toLp 2 (z 0, z 1)‖ ^ 2 < 3 ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    nlinarith [norm_nonneg (z 0), norm_nonneg (z 1)]
  nlinarith [norm_nonneg (WithLp.toLp 2 (z 0, z 1))]

private lemma min_untopA_eq_of_lt {r : WithTop ℝ≥0} {T t : ℝ≥0}
    (hr : r ≤ T) (ht : (t : WithTop ℝ≥0) < r) : min t r.untopA = t := by
  refine min_eq_left ?_
  rcases WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hr) with ⟨u, hu⟩
  rw [← hu] at ht ⊢
  exact (WithTop.coe_lt_coe.mp ht).le

private lemma measurableSet_summable_nonneg_prod {Ω : Type*} {m : MeasurableSpace Ω}
    {u : ℕ × ℕ → Ω → ℝ} (hu_meas : ∀ p, Measurable[m] (u p)) (hu_nn : ∀ p ω, 0 ≤ u p ω) :
    MeasurableSet[m] {ω | Summable (fun p : ℕ × ℕ ↦ u p ω)} := by
  let : MeasurableSpace Ω := m
  let S (k : ℕ) : Finset (ℕ × ℕ) := Finset.range k ×ˢ Finset.range k
  have hset : {ω | Summable (fun p : ℕ × ℕ ↦ u p ω)} =
      {ω | (⨆ k : ℕ, ∑ p ∈ S k, ENNReal.ofReal (u p ω)) < ⊤} := by
    ext ω; simp only [mem_ofPred_eq]
    constructor
    · intro hsum
      refine lt_of_le_of_lt (b := ENNReal.ofReal (∑' p : ℕ × ℕ, u p ω)) (iSup_le fun k ↦ ?_)
        ENNReal.ofReal_lt_top
      rw [← ENNReal.ofReal_sum_of_nonneg fun p _ ↦ hu_nn p ω]
      exact ENNReal.ofReal_le_ofReal (hsum.sum_le_tsum (S k) fun p _ ↦ hu_nn p ω)
    · intro hlt
      refine summable_of_sum_le (fun p ↦ hu_nn p ω) (c :=
        (⨆ k : ℕ, ∑ p ∈ S k, ENNReal.ofReal (u p ω)).toReal) fun A ↦ ?_
      let k := max (A.sup Prod.fst) (A.sup Prod.snd) + 1
      have hsub : A ⊆ S k := fun ⟨a, b⟩ hab ↦ Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr ((Finset.le_sup (f := Prod.fst) hab).trans (le_max_left _ _)
          |>.trans_lt (Nat.lt_succ_self _)),
         Finset.mem_range.mpr ((Finset.le_sup (f := Prod.snd) hab).trans (le_max_right _ _)
          |>.trans_lt (Nat.lt_succ_self _))⟩
      have h1 : ENNReal.ofReal (∑ p ∈ A, u p ω) ≤
          ⨆ k : ℕ, ∑ p ∈ S k, ENNReal.ofReal (u p ω) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun p _ ↦ hu_nn p ω]
        exact (Finset.sum_le_sum_of_subset hsub).trans (le_iSup (fun j ↦
          ∑ p ∈ S j, ENNReal.ofReal (u p ω)) k)
      exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp h1
  rw [hset]
  exact measurableSet_lt (Measurable.iSup fun k ↦
    Finset.measurable_sum (S k) fun p _ ↦ (hu_meas p).ennreal_ofReal) measurable_const

private lemma untopA_min_le {r : WithTop ℝ≥0} {T : ℝ≥0} (hr : r ≤ T) (t : ℝ≥0) :
    r.untopA ≤ T ∧ (min (t : WithTop ℝ≥0) r).untopA = min t r.untopA ∧
      ((min t r.untopA : ℝ≥0) : WithTop ℝ≥0) ≤ r := by
  rcases WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hr) with ⟨u, rfl⟩
  refine ⟨WithTop.coe_le_coe.mp hr, ?_, WithTop.coe_le_coe.mpr (min_le_right t u)⟩
  rw [← WithTop.coe_min]; rfl

private lemma stopped_picard_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (a b : ℕ) (t : ℝ≥0) :
    Measurable[ℱ t] (stoppedProcess (predictableLeftSample
      (fun u ω ↦ picardBivCoeff hW T A B a b (min u T) ω)) τ t) := by
  have hpred : IsStronglyPredictable ℱ (predictableLeftSample
      (fun u ω ↦ picardBivCoeff hW T A B a b (min u T) ω)) :=
    isStronglyPredictable_predictableLeftSample fun u ↦
      ((isStronglyPredictable_picardBivCoeff hW hc hA hB a b).stronglyAdapted (min u T)).mono
        (ℱ.mono (min_le_left u T))
  exact (hpred.isStronglyProgressive.stronglyAdapted_stoppedProcess hτ t).measurable

private lemma stopped_log_taylor_setup {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} (hT : 0 < T)
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B) :
    let τ : Ω → WithTop ℝ≥0 := magnusConvStoppingTime hW T A B
    ∃ Y_coeff : ℕ → ℕ → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ,
      (∀ a b, ∀ t ≤ T, Measurable[ℱ t] (Y_coeff a b t)) ∧
      (∀ a b, ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Y_coeff a b t ω) (Icc 0 T)) ∧
      (∀ᵐ ω ∂P,
        Summable (fun p : ℕ × ℕ ↦
          sSup ((fun s ↦ ‖Y_coeff p.1 p.2 s ω‖) '' Icc 0 T) * (5 / 4 : ℝ) ^ (p.1 + p.2))) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
        Summable (fun p : ℕ × ℕ ↦ ‖Y_coeff p.1 p.2 t ω‖) ∧
        (∀ ε δ : ℝ, |ε| < 3 / 2 → |δ| < 3 / 2 →
          NormedSpace.log (realFlow hW T A B ε δ t ω) =
            ∑' n : ℕ, ∑ r ∈ Finset.range (n + 1),
              (ε ^ r * δ ^ (n - r)) • Y_coeff r (n - r) t ω)) := by
  classical
  have := hW.isProbabilityMeasure
  let τ : Ω → WithTop ℝ≥0 := magnusConvStoppingTime hW T A B
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_magnusConvStoppingTime hW hc hA hB
  have hτ_pos_le (ω : Ω) := pos_and_le_magnusConvStoppingTime hW hT A B ω
  let Z_stop (a b : ℕ) (t : ℝ≥0) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
    stoppedProcess (predictableLeftSample
      (fun u ω' ↦ picardBivCoeff hW T A B a b (min u T) ω')) τ t ω
  let maj (t : ℝ≥0) (p : ℕ × ℕ) (ω : Ω) : ℝ :=
    (3 / 2 : ℝ) ^ (p.1 + p.2) * Matrix.matrixFrobNorm (Z_stop p.1 p.2 t ω)
  let S_set (t : ℝ≥0) : Set Ω := {ω | Summable (fun p : ℕ × ℕ ↦ maj t p ω)}
  let X_clean (t : ℝ≥0) (ω : Ω) (z : Fin 2 → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
    if ω ∈ S_set t then
      ∑' p : ℕ × ℕ, (z 0 ^ p.1 * z 1 ^ p.2) • (Z_stop p.1 p.2 t ω).map Complex.ofRealHom
    else 1
  let F_stop (t : ℝ≥0) (ω : Ω) (z : Fin 2 → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
    NormedSpace.log (clampOpBall (X_clean t ω z))
  let Y_coeff (a b : ℕ) (t : ℝ≥0) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
    polydiscBivCoeff (F_stop t ω) (3 / 2) a b
  have hZ_meas (a b : ℕ) (t : ℝ≥0) : Measurable[ℱ t] (Z_stop a b t) :=
    stopped_picard_measurable hW hc hA hB hτ a b t
  have hS_meas (t : ℝ≥0) : MeasurableSet[ℱ t] (S_set t) :=
    measurableSet_summable_nonneg_prod
      (fun p ↦ measurable_const.mul (Matrix.continuous_matrixFrobNorm.measurable.comp
        (hZ_meas p.1 p.2 t)))
      (fun p ω ↦ mul_nonneg (by positivity) (Matrix.matrixFrobNorm_nonneg _))
  have hterm_norm (t : ℝ≥0) (ω : Ω) {z : Fin 2 → ℂ}
      (hz : z ∈ Set.univ.pi fun _ : Fin 2 ↦ Metric.closedBall (0 : ℂ) (3 / 2)) (p : ℕ × ℕ) :
      ‖(z 0 ^ p.1 * z 1 ^ p.2) • (Z_stop p.1 p.2 t ω).map Complex.ofRealHom‖ ≤ maj t p ω := by
    have hz0 : ‖z 0‖ ≤ 3 / 2 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hz 0 trivial
    have hz1 : ‖z 1‖ ≤ 3 / 2 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hz 1 trivial
    rw [norm_smul, norm_mul, norm_pow, norm_pow, opNorm_map_ofReal]
    dsimp only [maj]
    rw [pow_add]
    exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz0 _)
      (pow_le_pow_left₀ (norm_nonneg _) hz1 _) (by positivity) (by positivity))
      (Matrix.l2_opNorm_le_matrixFrobNorm _) (norm_nonneg _) (by positivity)
  have hF_meas : ∀ t ≤ T, ∀ z ∈ Set.univ.pi (fun _ : Fin 2 ↦ Metric.closedBall (0 : ℂ) (3 / 2)),
      Measurable[ℱ t] (fun ω ↦ F_stop t ω z) := by
    intro t _ z hz
    let : MeasurableSpace Ω := ℱ t
    let sq (k : ℕ) : Finset (ℕ × ℕ) := Finset.range k ×ˢ Finset.range k
    have hsq_cof : Tendsto sq atTop atTop := tendsto_atTop_atTop.mpr fun A ↦
      ⟨max (A.sup Prod.fst) (A.sup Prod.snd) + 1, fun k hk ⟨a, b⟩ hab ↦ Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr ((Finset.le_sup (f := Prod.fst) hab).trans (le_max_left _ _)
          |>.trans_lt hk),
         Finset.mem_range.mpr ((Finset.le_sup (f := Prod.snd) hab).trans (le_max_right _ _)
          |>.trans_lt hk)⟩⟩
    have hlim : StronglyMeasurable (fun ω ↦ limUnder atTop fun k ↦
        ∑ p ∈ sq k, (z 0 ^ p.1 * z 1 ^ p.2) • (Z_stop p.1 p.2 t ω).map Complex.ofRealHom) :=
      StronglyMeasurable.limUnder fun k ↦
        (Finset.measurable_sum (sq k) fun p _ ↦ (continuous_const_smul _).measurable.comp
          (continuous_map_ofRealMatrix.measurable.comp (hZ_meas p.1 p.2 t))).stronglyMeasurable
    have hX_eq : (fun ω ↦ X_clean t ω z) = fun ω ↦ if ω ∈ S_set t then
        limUnder atTop (fun k ↦ ∑ p ∈ sq k, (z 0 ^ p.1 * z 1 ^ p.2) •
          (Z_stop p.1 p.2 t ω).map Complex.ofRealHom) else 1 := funext fun ω ↦ by
      dsimp only [X_clean]; split_ifs with hω
      · exact ((Summable.of_norm_bounded hω (hterm_norm t ω hz)).hasSum.comp
          hsq_cof).limUnder_eq.symm
      · rfl
    exact continuous_log_clampOpBall.measurable.comp
      (hX_eq ▸ Measurable.ite (hS_meas t) hlim.measurable measurable_const)
  have hF_cont_z : ∀ t ≤ T, ∀ ω, ContinuousOn (F_stop t ω)
      (Set.univ.pi fun _ : Fin 2 ↦ Metric.closedBall (0 : ℂ) (3 / 2)) := by
    intro t _ ω
    refine continuous_log_clampOpBall.comp_continuousOn ?_
    by_cases hω : ω ∈ S_set t
    · have heq : X_clean t ω = fun z ↦ ∑' p : ℕ × ℕ, (z 0 ^ p.1 * z 1 ^ p.2) •
          (Z_stop p.1 p.2 t ω).map Complex.ofRealHom := funext fun z ↦ by
        simp only [X_clean, hω, ↓reduceIte]
      rw [heq]
      exact continuousOn_tsum (fun p ↦ ((((continuous_apply 0).pow p.1).mul
        ((continuous_apply 1).pow p.2)).smul continuous_const).continuousOn) hω
        fun p z hz ↦ hterm_norm t ω hz p
    · have heq : X_clean t ω = fun _ ↦ 1 := funext fun z ↦ by simp only [X_clean, hω, ↓reduceIte]
      rw [heq]; exact continuousOn_const
  have hae_reg := (ae_summable_and_continuous_paramFlow hW hc hA hB).and
    (paramFlow_zero_time hW hc hA hB)
  have hF_eq_log : ∀ᵐ ω ∂P, ∀ t ≤ T,
      ∀ z ∈ Set.univ.pi (fun _ : Fin 2 ↦ Metric.closedBall (0 : ℂ) (3 / 2)),
        F_stop t ω z = NormedSpace.log
          (paramFlow hW T A B (z 0) (z 1) (min t (τ ω).untopA) ω) := by
    filter_upwards [hae_reg] with ω ⟨hreg, h0⟩ t ht z hz
    have hτ_untop := untopA_min_le (hτ_pos_le ω).2 t
    have hZ_eq (a b : ℕ) : Z_stop a b t ω =
        picardBivCoeff hW T A B a b (min t (τ ω).untopA) ω := by
      have hc_cap : Continuous (fun u : ℝ≥0 ↦ picardBivCoeff hW T A B a b (min u T) ω) :=
        (hreg.2.1 a b).comp (continuous_id.min continuous_const)
      dsimp only [Z_stop]
      rw [stoppedProcess_eq_stoppedValue_apply, stoppedValue, hτ_untop.2.1,
        predictableLeftSample_eq_of_continuous hc_cap,
        min_eq_left ((min_le_right t _).trans hτ_untop.1)]
    have hω_in : ω ∈ S_set t := by
      refine (hreg.1 (3 / 2) (by norm_num)).of_nonneg_of_le
        (fun p ↦ mul_nonneg (by positivity) (Matrix.matrixFrobNorm_nonneg _)) fun p ↦ ?_
      dsimp only [maj]; rw [hZ_eq p.1 p.2]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact le_csSup (isCompact_Icc.image (Matrix.continuous_matrixFrobNorm.comp
        (hreg.2.1 p.1 p.2))).bddAbove
        ⟨min t (τ ω).untopA, ⟨zero_le, (min_le_right t _).trans hτ_untop.1⟩, rfl⟩
    have hX_eq : X_clean t ω z = paramFlow hW T A B (z 0) (z 1) (min t (τ ω).untopA) ω := by
      simp only [X_clean, hω_in, ↓reduceIte, paramFlow_def]
      refine tsum_congr fun p ↦ ?_
      rw [hZ_eq p.1 p.2, min_eq_left ((min_le_right t _).trans hτ_untop.1)]
    have hball_le : ‖paramFlow hW T A B (z 0) (z 1) (min t (τ ω).untopA) ω - 1‖ ≤
        1 - Real.exp (-Real.pi) :=
      (Matrix.l2_opNorm_le_matrixFrobNorm _).trans
        (frobNorm_paramFlow_sub_one_le_of_le_tau hW hT hreg.2.2.1 h0 hτ_untop.2.2
          (closedPolydisc_three_halves_subset_ball_three hz))
    dsimp only [F_stop]; rw [hX_eq, clampOpBall_eq_self_of_le hball_le]
  have hF_cont : ∀ᵐ ω ∂P,
      ContinuousOn (fun p : ℝ≥0 × (Fin 2 → ℂ) ↦ F_stop p.1 ω p.2)
        (Icc 0 T ×ˢ Set.univ.pi (fun _ : Fin 2 ↦ Metric.closedBall (0 : ℂ) (3 / 2))) := by
    filter_upwards [hae_reg, hF_eq_log] with ω ⟨hreg, h0⟩ hFeq
    have hmap : Continuous (fun p : ℝ≥0 × (Fin 2 → ℂ) ↦
        (min p.1 (τ ω).untopA, WithLp.toLp 2 (p.2 0, p.2 1))) := by
      have hlp : Continuous (fun z : Fin 2 → ℂ ↦ WithLp.toLp 2 (z 0, z 1)) := by
        rw [show (fun z : Fin 2 → ℂ ↦ WithLp.toLp 2 (z 0, z 1)) = fun z ↦
            z 0 • WithLp.toLp 2 ((1 : ℂ), (0 : ℂ)) + z 1 • WithLp.toLp 2 ((0 : ℂ), (1 : ℂ)) by
          funext z; exact (WithLp.ext_iff 2).mpr (Prod.ext (by simp) (by simp))]
        exact ((continuous_apply 0).smul continuous_const).add
          ((continuous_apply 1).smul continuous_const)
      exact (continuous_fst.min continuous_const).prodMk (hlp.comp continuous_snd)
    refine (continuous_log_clampOpBall.comp (hreg.2.2.1.comp hmap)).continuousOn.congr fun p hp ↦ ?_
    rw [hFeq p.1 hp.1.2 p.2 hp.2]
    have hτ_untop := untopA_min_le (hτ_pos_le ω).2 p.1
    have hball_le : ‖paramFlow hW T A B (p.2 0) (p.2 1) (min p.1 (τ ω).untopA) ω - 1‖ ≤
        1 - Real.exp (-Real.pi) :=
      (Matrix.l2_opNorm_le_matrixFrobNorm _).trans
        (frobNorm_paramFlow_sub_one_le_of_le_tau hW hT hreg.2.2.1 h0 hτ_untop.2.2
          (closedPolydisc_three_halves_subset_ball_three hp.2))
    dsimp only [Function.comp_apply]
    rw [clampOpBall_eq_self_of_le hball_le]
  have hmc (a b : ℕ) := measurable_and_continuousOn_polydiscBivCoeff
    (hR := (by norm_num : (0 : ℝ) < 3 / 2)) hF_meas hF_cont_z hF_cont a b
  have hY_bd (a b : ℕ) (t : ℝ≥0) (ω : Ω) : ‖Y_coeff a b t ω‖ ≤ Real.pi / (3 / 2 : ℝ) ^ (a + b) :=
    norm_polydiscBivCoeff_le (by norm_num : (0 : ℝ) < 3 / 2)
      (fun z _ ↦ opNorm_log_clampOpBall_le_pi _) a b
  have hY_sum : ∀ᵐ ω ∂P,
      Summable (fun p : ℕ × ℕ ↦
        sSup ((fun s ↦ ‖Y_coeff p.1 p.2 s ω‖) '' Icc 0 T) * (5 / 4 : ℝ) ^ (p.1 + p.2)) := by
    have hg : Summable (fun k : ℕ ↦ (5 / 6 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hprod : Summable (fun p : ℕ × ℕ ↦ Real.pi * ((5 / 6 : ℝ) ^ p.1 * (5 / 6 : ℝ) ^ p.2)) :=
      (summable_mul_of_summable_norm
        (hg.congr fun k ↦ (Real.norm_of_nonneg (by positivity)).symm)
        (hg.congr fun k ↦ (Real.norm_of_nonneg (by positivity)).symm)).mul_left Real.pi
    refine .of_forall fun ω ↦ hprod.of_nonneg_of_le (fun p ↦ ?_) fun p ↦ ?_
    · refine mul_nonneg ?_ (by positivity)
      have hbdd : BddAbove ((fun s ↦ ‖Y_coeff p.1 p.2 s ω‖) '' Icc 0 T) :=
        ⟨Real.pi / (3 / 2 : ℝ) ^ (p.1 + p.2), by rintro _ ⟨s, _, rfl⟩; exact hY_bd p.1 p.2 s ω⟩
      exact (norm_nonneg _).trans (le_csSup hbdd ⟨0, left_mem_Icc.mpr zero_le, rfl⟩)
    · have hsup_le : sSup ((fun s ↦ ‖Y_coeff p.1 p.2 s ω‖) '' Icc 0 T) ≤
          Real.pi / (3 / 2 : ℝ) ^ (p.1 + p.2) :=
        csSup_le ⟨_, ⟨0, left_mem_Icc.mpr zero_le, rfl⟩⟩ fun _ ⟨s, _, hs⟩ ↦ hs ▸ hY_bd p.1 p.2 s ω
      refine (mul_le_mul_of_nonneg_right hsup_le (by positivity)).trans_eq ?_
      have hratio : (5 / 4 : ℝ) / (3 / 2 : ℝ) = 5 / 6 := by norm_num
      rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow, hratio, pow_add]
  refine ⟨Y_coeff, fun a b ↦ (hmc a b).1, fun a b ↦ (hmc a b).2, hY_sum, ?_⟩
  filter_upwards [hae_reg, hF_eq_log] with ω ⟨hreg, h0⟩ hFeq t ht
  have htT : t ≤ T := WithTop.coe_le_coe.mp (ht.le.trans (hτ_pos_le ω).2)
  have hmin_eq : min t (τ ω).untopA = t := min_untopA_eq_of_lt (hτ_pos_le ω).2 ht
  have hdiff : ∀ z ∈ Set.univ.pi (fun _ : Fin 2 ↦ Metric.closedBall (0 : ℂ) (3 / 2)), ∀ i : Fin 2,
      z i ∈ Metric.ball (0 : ℂ) (3 / 2) →
        DifferentiableAt ℂ (fun x ↦ F_stop t ω (Function.update z i x)) (z i) := by
    intro z hz i hzi
    have hopen : Metric.ball (0 : ℂ) (3 / 2) ∈ 𝓝 (z i) := Metric.isOpen_ball.mem_nhds hzi
    have hev : (fun x ↦ F_stop t ω (Function.update z i x)) =ᶠ[𝓝 (z i)]
        fun x ↦ NormedSpace.log (paramFlow hW T A B ((Function.update z i x) 0)
          ((Function.update z i x) 1) t ω) := by
      filter_upwards [hopen] with x hx
      have hupd_mem : Function.update z i x ∈
          Set.univ.pi (fun _ : Fin 2 ↦ Metric.closedBall (0 : ℂ) (3 / 2)) := fun j _ ↦ by
        by_cases hj : j = i
        · subst hj; simpa only [Function.update_self] using Metric.ball_subset_closedBall hx
        · simpa only [Function.update_of_ne hj] using hz j trivial
      rw [hFeq t htT _ hupd_mem, hmin_eq]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    have hball_z : ‖paramFlow hW T A B (z 0) (z 1) t ω - 1‖ < 1 :=
      ((Matrix.l2_opNorm_le_matrixFrobNorm _).trans_lt
        (frobNorm_paramFlow_sub_one_lt_of_lt_tau hW hT hreg.2.2.1 h0 ht
          (closedPolydisc_three_halves_subset_ball_three hz))).trans logThreshold_lt_one
    by_cases hi : i = 0
    · subst hi
      have heq0 : (fun x : ℂ ↦ NormedSpace.log (paramFlow hW T A B ((Function.update z 0 x) 0)
          ((Function.update z 0 x) 1) t ω)) =
          fun x ↦ NormedSpace.log (paramFlow hW T A B x (z 1) t ω) := by
        funext x; simp
      rw [heq0]
      exact (differentiableAt_log_matrix_ball hball_z).comp (z 0)
        (hreg.2.2.2.2.2.2.2.2.2 (z 0) (z 1) t).1.differentiableAt
    · have hi1 : i = 1 := Fin.ext (by omega)
      subst hi1
      have heq1 : (fun x : ℂ ↦ NormedSpace.log (paramFlow hW T A B ((Function.update z 1 x) 0)
          ((Function.update z 1 x) 1) t ω)) =
          fun x ↦ NormedSpace.log (paramFlow hW T A B (z 0) x t ω) := by
        funext x; simp
      rw [heq1]
      exact (differentiableAt_log_matrix_ball hball_z).comp (z 1)
        (hreg.2.2.2.2.2.2.2.2.2 (z 0) (z 1) t).2.1.differentiableAt
  have hreal : ∀ ε δ : ℝ, |ε| < 3 / 2 → |δ| < 3 / 2 →
      (F_stop t ω ![(ε : ℂ), (δ : ℂ)]).map Complex.im = 0 := by
    intro ε δ hε hδ
    have hmem : (![(ε : ℂ), (δ : ℂ)] : Fin 2 → ℂ) ∈
        Set.univ.pi (fun _ : Fin 2 ↦ Metric.closedBall (0 : ℂ) (3 / 2)) := fun i _ ↦ by
      by_cases hi : i = 0
      · subst hi
        simp only [Metric.mem_closedBall, dist_zero_right, Matrix.cons_val_zero,
          Complex.norm_real, Real.norm_eq_abs]; exact hε.le
      · have hi1 : i = 1 := Fin.ext (by omega)
        subst hi1
        simp only [Metric.mem_closedBall, dist_zero_right, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Complex.norm_real, Real.norm_eq_abs]; exact hδ.le
    rw [hFeq t htT _ hmem, hmin_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hball_r : ‖realFlow hW T A B ε δ t ω - 1‖ < 1 := by
      have hsub : (realFlow hW T A B ε δ t ω - 1).map Complex.ofRealHom =
          paramFlow hW T A B (ε : ℂ) (δ : ℂ) t ω - 1 := by
        rw [← map_ofReal_realFlow hW T A B ε δ t ω]
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [← opNorm_map_ofReal, hsub]
      exact ((Matrix.l2_opNorm_le_matrixFrobNorm _).trans_lt
        (frobNorm_paramFlow_sub_one_lt_of_lt_tau hW hT hreg.2.2.1 h0 ht
          (closedPolydisc_three_halves_subset_ball_three hmem))).trans logThreshold_lt_one
    rw [← map_ofReal_realFlow hW T A B ε δ t ω, ← map_ofReal_log_matrix hball_r]
    ext i j; simp
  obtain ⟨htay_sum, htay_eq⟩ := polydisc_real_taylor_representation
    (hR := (by norm_num : (0 : ℝ) < 3 / 2)) (hF_cont_z t htT ω) hdiff hreal
  refine ⟨(htay_sum 1 zero_lt_one (by norm_num)).congr fun p ↦ by rw [one_pow, mul_one],
    fun ε δ hε hδ ↦ ?_⟩
  have hmem : (![(ε : ℂ), (δ : ℂ)] : Fin 2 → ℂ) ∈
      Set.univ.pi (fun _ : Fin 2 ↦ Metric.closedBall (0 : ℂ) (3 / 2)) := fun i _ ↦ by
    by_cases hi : i = 0
    · subst hi
      simp only [Metric.mem_closedBall, dist_zero_right, Matrix.cons_val_zero,
        Complex.norm_real, Real.norm_eq_abs]; exact hε.le
    · have hi1 : i = 1 := Fin.ext (by omega)
      subst hi1
      simp only [Metric.mem_closedBall, dist_zero_right, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Complex.norm_real, Real.norm_eq_abs]; exact hδ.le
  have hball_r : ‖realFlow hW T A B ε δ t ω - 1‖ < 1 := by
    have hsub : (realFlow hW T A B ε δ t ω - 1).map Complex.ofRealHom =
        paramFlow hW T A B (ε : ℂ) (δ : ℂ) t ω - 1 := by
      rw [← map_ofReal_realFlow hW T A B ε δ t ω]
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [← opNorm_map_ofReal, hsub]
    exact ((Matrix.l2_opNorm_le_matrixFrobNorm _).trans_lt
      (frobNorm_paramFlow_sub_one_lt_of_lt_tau hW hT hreg.2.2.1 h0 ht
        (closedPolydisc_three_halves_subset_ball_three hmem))).trans logThreshold_lt_one
  have heq := htay_eq ε δ hε hδ
  rw [hFeq t htT _ hmem, hmin_eq] at heq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at heq
  rw [← map_ofReal_realFlow hW T A B ε δ t ω, ← map_ofReal_log_matrix hball_r] at heq
  have hre := congrArg (Matrix.map · Complex.re) heq
  ext i j
  simpa using congrFun (congrFun hre i) j

end StoppedLogarithmCoefficients

/-! ### 3. Main Convergence Theorem (`\label{th:convergence}`) -/

section MainTheorem

/-- Explicit positive norm-only tail constant `C(d, q, T, normA, normB)` for Theorem 1.1
Part (iii) (`\label{eq:estimate_tau_conv_b}`), depending solely on `(d, q, T, normA, normB)`
(with `q` implicit in `normA : Fin q → ℝ`). -/
def magnusConvTailConst (d q : ℕ) (T : ℝ≥0) (normA : Fin q → ℝ) (normB : ℝ) : ℝ :=
  max (magnusConvBallConst d q T normA normB 3 / (1 - Real.exp (-Real.pi)) ^ 2) (1 / (T : ℝ))

/-- `magnusConvTailConst` is strictly positive. -/
theorem magnusConvTailConst_pos (d q : ℕ) (T : ℝ≥0) (normA : Fin q → ℝ) (normB : ℝ) :
    0 < magnusConvTailConst d q T normA normB :=
  lt_of_lt_of_le (div_pos (magnusConvBallConst_pos d q T normA normB 3)
    (sq_pos_of_pos logThreshold_pos)) (le_max_left _ _)

/-- `magnusConvTailConst` is monotone nondecreasing in `(normA, normB)`. -/
theorem magnusConvTailConst_mono (d q : ℕ) (T : ℝ≥0) {normA₁ normA₂ : Fin q → ℝ}
    {normB₁ normB₂ : ℝ} (hA : ∀ j, normA₁ j ≤ normA₂ j) (hB : normB₁ ≤ normB₂) :
    magnusConvTailConst d q T normA₁ normB₁ ≤ magnusConvTailConst d q T normA₂ normB₂ :=
  max_le_max_right _ (div_le_div_of_nonneg_right
    (magnusConvBallConst_mono d q T hA hB 3) (sq_nonneg _))

private lemma magnusConvStoppingTime_tail_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} (hT : 0 < T)
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B) :
    ∀ t ≤ T,
      P.real {ω | magnusConvStoppingTime hW T A B ω ≤ (t : WithTop ℝ≥0)} ≤
        magnusConvTailConst d q T (fun j ↦ procFrobSupNorm P T (A j))
          (procFrobSupNorm P T B) * (t : ℝ) := by
  have := hW.isProbabilityMeasure
  let τ : Ω → WithTop ℝ≥0 := magnusConvStoppingTime hW T A B
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_magnusConvStoppingTime hW hc hA hB
  obtain ⟨goodΩ, hgood_meas, hgood_null, hgood_reg, hball_est⟩ :=
    integral_sq_sSup_frobNorm_paramFlow_sub_one_ball_le hW hc hA hB (h := 3) (by norm_num)
  let C_ball : ℝ := magnusConvBallConst d q T (fun j ↦ procFrobSupNorm P T (A j))
    (procFrobSupNorm P T B) 3
  let c₀ : ℝ := 1 - Real.exp (-Real.pi)
  have hc₀ : 0 < c₀ := logThreshold_pos
  intro t ht
  rcases eq_or_lt_of_le ht with ht_eq | htT
  · subst ht_eq
    have hprob_le : P.real {ω | τ ω ≤ (t : WithTop ℝ≥0)} ≤ 1 := measureReal_le_one
    have hT_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr hT
    have h1 : (1 : ℝ) = (1 / (t : ℝ)) * (t : ℝ) := by field_simp [hT_pos.ne']
    exact hprob_le.trans (h1.trans_le (mul_le_mul_of_nonneg_right
      (le_max_right _ _) t.coe_nonneg))
  · obtain ⟨hInt, hEst⟩ := hball_est t ht
    let S (ω : Ω) : ℝ := sSup (runningMaxFrob (fun s z ↦
      paramFlow hW T A B (WithLp.ofLp z).1 (WithLp.ofLp z).2 s ω - 1) t '' Metric.ball 0 3)
    let E : Set Ω := {ω | τ ω ≤ (t : WithTop ℝ≥0)} ∩ goodΩ
    have hE_meas : MeasurableSet E := (ℱ.le t _ (hτ t)).inter hgood_meas
    have hE_prob : P.real {ω | τ ω ≤ (t : WithTop ℝ≥0)} = P.real E := by
      have hdiff : {ω | τ ω ≤ (t : WithTop ℝ≥0)} \ E ⊆ goodΩᶜ := fun ω ⟨h1, h2⟩ hgood ↦
        h2 ⟨h1, hgood⟩
      have hnull : P ({ω | τ ω ≤ (t : WithTop ℝ≥0)} \ E) = 0 :=
        measure_mono_null hdiff hgood_null
      have heq_m : P {ω | τ ω ≤ (t : WithTop ℝ≥0)} = P E :=
        le_antisymm (by
          calc P {ω | τ ω ≤ (t : WithTop ℝ≥0)}
              ≤ P E + P ({ω | τ ω ≤ (t : WithTop ℝ≥0)} \ E) :=
                measure_mono (fun ω hω ↦ by
                  by_cases hE : ω ∈ E
                  · exact Or.inl hE
                  · exact Or.inr ⟨hω, hE⟩) |>.trans (measure_union_le _ _)
            _ = P E := by rw [hnull, add_zero])
          (measure_mono inter_subset_left)
      simp only [Measure.real, heq_m]
    have hpt_le : ∀ ω ∈ E, c₀ ^ 2 ≤ S ω ^ 2 := by
      intro ω ⟨hτ_le, hω⟩
      obtain ⟨hcont, _, h0⟩ := hgood_reg ω hω
      have hcY := continuous_magnusConvRaw_of_reg hW hcont h0
      have hc₀_le := rawHittingTime_le_sSup (magnusConvRaw_bounds hW T A B)
        (magnusConvRaw_zero hW T A B) logThreshold_pos htT hcY hτ_le
      have hrm_cont : ContinuousOn (runningMaxFrob (fun s z ↦
          paramFlow hW T A B (WithLp.ofLp z).1 (WithLp.ofLp z).2 s ω - 1) t)
          (Metric.closedBall 0 3) :=
        continuousOn_runningMaxFrob ((hcont.sub continuous_const).continuousOn)
      have hbdd_S : BddAbove (runningMaxFrob (fun s z ↦
          paramFlow hW T A B (WithLp.ofLp z).1 (WithLp.ofLp z).2 s ω - 1) t '' Metric.ball 0 3) :=
        ((isCompact_closedBall (0 : WithLp 2 (ℂ × ℂ)) 3).image_of_continuousOn
          hrm_cont).bddAbove.mono (Set.image_mono Metric.ball_subset_closedBall)
      have hY_le_S : sSup ((fun s ↦ magnusConvRaw hW T A B s ω) '' Icc 0 t) ≤ S ω := by
        refine csSup_le ⟨_, ⟨0, left_mem_Icc.mpr zero_le, rfl⟩⟩ ?_
        rintro _ ⟨s, hs, rfl⟩
        dsimp only
        rw [magnusConvRaw_eq_iSup_of_zero hW h0 s]
        refine ciSup_le fun n ↦ (min_le_left _ _).trans ?_
        have hsT : s ≤ T := hs.2.trans ht
        rw [min_eq_left hsT]
        have hrm_le : Matrix.matrixFrobNorm (paramFlow hW T A B
            (WithLp.ofLp (magnusBallDenseSeq n : WithLp 2 (ℂ × ℂ))).1
            (WithLp.ofLp (magnusBallDenseSeq n : WithLp 2 (ℂ × ℂ))).2 s ω - 1) ≤
            runningMaxFrob (fun u z ↦
              paramFlow hW T A B (WithLp.ofLp z).1 (WithLp.ofLp z).2 u ω - 1) t
              (magnusBallDenseSeq n : WithLp 2 (ℂ × ℂ)) := by
          rw [runningMaxFrob_def]
          exact le_csSup (isCompact_Icc.image (Matrix.continuous_matrixFrobNorm.comp
            ((hcont.comp (continuous_id.prodMk continuous_const)).sub continuous_const))).bddAbove
            ⟨s, hs, rfl⟩
        exact hrm_le.trans (le_csSup hbdd_S ⟨_, (magnusBallDenseSeq n).2, rfl⟩)
      exact pow_le_pow_left₀ hc₀.le (hc₀_le.trans hY_le_S) 2
    have hmarkov : c₀ ^ 2 * P.real E ≤ C_ball * (t : ℝ) := by
      calc c₀ ^ 2 * P.real E
          = ∫ _ in E, c₀ ^ 2 ∂P := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω in E, S ω ^ 2 ∂P :=
            setIntegral_mono_on (integrableOn_const (by simp)) hInt.integrableOn hE_meas hpt_le
        _ ≤ ∫ ω, S ω ^ 2 ∂P := setIntegral_le_integral hInt (.of_forall fun _ ↦ sq_nonneg _)
        _ ≤ C_ball * (t : ℝ) := hEst
    rw [hE_prob]
    have hdiv : P.real E ≤ (C_ball / c₀ ^ 2) * (t : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hc₀), mul_comm]
      exact hmarkov
    exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) t.coe_nonneg)

private lemma stopped_log_taylor_sde {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} (hT : 0 < T)
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B)
    {Y_coeff : ℕ → ℕ → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hY_taylor : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < magnusConvStoppingTime hW T A B ω →
      Summable (fun p : ℕ × ℕ ↦ ‖Y_coeff p.1 p.2 t ω‖) ∧
      (∀ ε δ : ℝ, |ε| < 3 / 2 → |δ| < 3 / 2 →
        NormedSpace.log (realFlow hW T A B ε δ t ω) =
          ∑' n : ℕ, ∑ r ∈ Finset.range (n + 1),
            (ε ^ r * δ ^ (n - r)) • Y_coeff r (n - r) t ω))
    {ε δ : ℝ} (hε : |ε| < 5 / 4) (hδ : |δ| < 5 / 4) :
    let τ : Ω → WithTop ℝ≥0 := magnusConvStoppingTime hW T A B
    ∃ σ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ,
      (∀ j r c, LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ j s ω r c)) ∧
      (∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω → ∀ j,
        σ j s ω = magnusSigmaCoeff ℝ ε (progToPredMatrix ℱ (A j) s ω)
          (∑' n : ℕ, ∑ r ∈ Finset.range (n + 1),
            (ε ^ r * δ ^ (n - r)) • Y_coeff r (n - r) s ω)) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
        (∑' n : ℕ, ∑ r ∈ Finset.range (n + 1),
          (ε ^ r * δ ^ (n - r)) • Y_coeff r (n - r) t ω) =
        matTimeIntegral (fun s ↦ magnusMuCoeff ℝ ε δ (fun j ↦ A j s ω) (B s ω)
          (∑' n : ℕ, ∑ r ∈ Finset.range (n + 1),
            (ε ^ r * δ ^ (n - r)) • Y_coeff r (n - r) s ω)) t +
        matLocalItoIntegral hW σ t ω) := by
  have := hW.isProbabilityMeasure
  let τ : Ω → WithTop ℝ≥0 := magnusConvStoppingTime hW T A B
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_magnusConvStoppingTime hW hc hA hB
  have hτ_pos_le (ω : Ω) := pos_and_le_magnusConvStoppingTime hW hT A B ω
  have hae_reg := (ae_summable_and_continuous_paramFlow hW hc hA hB).and
    (paramFlow_zero_time hW hc hA hB)
  have hε32 : |ε| < 3 / 2 := hε.trans (by norm_num)
  have hδ32 : |δ| < 3 / 2 := hδ.trans (by norm_num)
  have hmem_ball : WithLp.toLp 2 ((ε : ℂ), (δ : ℂ)) ∈ Metric.ball (0 : WithLp 2 (ℂ × ℂ)) 3 := by
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖WithLp.toLp 2 ((ε : ℂ), (δ : ℂ))‖ ^ 2 < 3 ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [abs_nonneg ε, abs_nonneg δ]
    nlinarith [norm_nonneg (WithLp.toLp 2 ((ε : ℂ), (δ : ℂ)))]
  have hsol := paramFlow_isParamLinearSDESolution hW hc hA hB (ε : ℂ) (δ : ℂ)
  have hball_ae : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ ω →
      ‖paramFlow hW T A B (ε : ℂ) (δ : ℂ) s ω - 1‖ < 1 - Real.exp (-Real.pi) :=
    hae_reg.mono fun ω ⟨hreg, h0⟩ s hs ↦ (Matrix.l2_opNorm_le_matrixFrobNorm _).trans_lt
      (frobNorm_paramFlow_sub_one_lt_of_lt_tau hW hT hreg.2.2.1 h0 hs hmem_ball)
  have hdiff_eq : paramDiffIntegrand ℱ T A (ε : ℂ) (paramFlow hW T A B (ε : ℂ) (δ : ℂ)) =
      fun j s ω' ↦ if s ≤ T then (ε : ℂ) • (progToPredMatrix ℱ (A j) s ω').map Complex.ofRealHom *
        predictableLeftSample
          (fun u ω'' ↦ paramFlow hW T A B (ε : ℂ) (δ : ℂ) (min u T) ω'') s ω' else 0 :=
    funext fun j ↦ funext fun s ↦ funext fun ω' ↦
      paramDiffIntegrand_def ℱ T A (ε : ℂ) (paramFlow hW T A B (ε : ℂ) (δ : ℂ)) j s ω'
  have hstopped := log_complexLinearSDESolution_solves_magnusSDE_stopped hW hc ε δ hA hB
    hsol.adapted_on hsol.ae_continuousOn
    (hsol.ae_integral_eq.mono fun ω hω t ht ↦ by rw [← hdiff_eq]; exact hω t ht)
    hτ (fun ω ↦ (hτ_pos_le ω).2) hball_ae
  refine ⟨_, hstopped.1, ?_, ?_⟩
  · filter_upwards [hae_reg, hY_taylor] with ω ⟨hreg, h0⟩ htay s hs j
    have hre_cont : Continuous (fun u : ℝ≥0 ↦
        (paramFlow hW T A B (ε : ℂ) (δ : ℂ) (min u T) ω).map Complex.re) :=
      continuous_map_reMatrix.comp
        (hreg.2.2.1.comp ((continuous_id.min (continuous_const (y := T))).prodMk
          (continuous_const (y := WithLp.toLp 2 ((ε : ℂ), (δ : ℂ))))))
    have hX_stop_eq (u : ℝ≥0) : stoppedProcess (predictableLeftSample
        (fun v ω' ↦ (paramFlow hW T A B (ε : ℂ) (δ : ℂ) (min v T) ω').map Complex.re)) τ u ω =
        realFlow hW T A B ε δ (min u (τ ω).untopA) ω := by
      have hu := untopA_min_le (hτ_pos_le ω).2 u
      rw [stoppedProcess_eq_stoppedValue_apply, stoppedValue, hu.2.1,
        predictableLeftSample_eq_of_continuous
          (X := fun v ω' ↦ (paramFlow hW T A B (ε : ℂ) (δ : ℂ) (min v T) ω').map Complex.re)
          hre_cont,
        min_eq_left ((min_le_right u _).trans hu.1), realFlow_def]
    have hX_stop_ball (u : ℝ≥0) :
        ‖realFlow hW T A B ε δ (min u (τ ω).untopA) ω - 1‖ < 1 := by
      have hu := untopA_min_le (hτ_pos_le ω).2 u
      have hsub : (realFlow hW T A B ε δ (min u (τ ω).untopA) ω - 1).map Complex.ofRealHom =
          paramFlow hW T A B (ε : ℂ) (δ : ℂ) (min u (τ ω).untopA) ω - 1 := by
        rw [← map_ofReal_realFlow hW T A B ε δ (min u (τ ω).untopA) ω]
        ext a b; by_cases hab : a = b <;> simp [hab]
      rw [← opNorm_map_ofReal, hsub]
      exact ((Matrix.l2_opNorm_le_matrixFrobNorm _).trans
        (frobNorm_paramFlow_sub_one_le_of_le_tau hW hT hreg.2.2.1 h0 hu.2.2 hmem_ball)).trans_lt
        logThreshold_lt_one
    have hY_stop_cont : Continuous (fun u : ℝ≥0 ↦
        logBallMatrix (stoppedProcess (predictableLeftSample
          (fun v ω' ↦ (paramFlow hW T A B (ε : ℂ) (δ : ℂ) (min v T) ω').map Complex.re))
          τ u ω)) := by
      have heq : (fun u : ℝ≥0 ↦ logBallMatrix (stoppedProcess (predictableLeftSample
          (fun v ω' ↦ (paramFlow hW T A B (ε : ℂ) (δ : ℂ) (min v T) ω').map Complex.re))
          τ u ω)) = fun u ↦ NormedSpace.log (realFlow hW T A B ε δ (min u (τ ω).untopA) ω) :=
        funext fun u ↦ by rw [hX_stop_eq u, logBallMatrix_of_norm_sub_one_lt_one (hX_stop_ball u)]
      rw [heq]
      have hrf_cont : Continuous (fun u : ℝ≥0 ↦
          realFlow hW T A B ε δ (min u (τ ω).untopA) ω) := by
        have : (fun u : ℝ≥0 ↦ realFlow hW T A B ε δ (min u (τ ω).untopA) ω) =
            fun u ↦ (paramFlow hW T A B (ε : ℂ) (δ : ℂ) (min u (τ ω).untopA) ω).map Complex.re :=
          funext fun u ↦ realFlow_def hW T A B ε δ (min u (τ ω).untopA) ω
        rw [this]
        exact continuous_map_reMatrix.comp
          (hreg.2.2.1.comp ((continuous_id.min (continuous_const (y := (τ ω).untopA))).prodMk
            (continuous_const (y := WithLp.toLp 2 ((ε : ℂ), (δ : ℂ))))))
      exact contDiffOn_log_matrix_real.continuousOn.comp_continuous hrf_cont hX_stop_ball
    have hsT : s ≤ T := WithTop.coe_le_coe.mp (hs.le.trans (hτ_pos_le ω).2)
    have hmin_s : min s (τ ω).untopA = s := min_untopA_eq_of_lt (hτ_pos_le ω).2 hs
    have hleft_s : predictableLeftSample (fun u ω' ↦ logBallMatrix (stoppedProcess
        (predictableLeftSample (fun v ω'' ↦
          (paramFlow hW T A B (ε : ℂ) (δ : ℂ) (min v T) ω'').map Complex.re)) τ u ω')) s ω =
        NormedSpace.log (realFlow hW T A B ε δ s ω) := by
      rw [predictableLeftSample_eq_of_continuous hY_stop_cont s, hX_stop_eq s,
        logBallMatrix_of_norm_sub_one_lt_one (hX_stop_ball s), hmin_s]
    have hlt_pi : ‖NormedSpace.log (realFlow hW T A B ε δ s ω)‖ < Real.pi := by
      have hsub : (realFlow hW T A B ε δ s ω - 1).map Complex.ofRealHom =
          paramFlow hW T A B (ε : ℂ) (δ : ℂ) s ω - 1 := by
        rw [← map_ofReal_realFlow hW T A B ε δ s ω]
        ext a b; by_cases hab : a = b <;> simp [hab]
      refine opNorm_log_lt_pi_of_sub_one_lt ?_
      rw [← opNorm_map_ofReal, hsub]
      exact (Matrix.l2_opNorm_le_matrixFrobNorm _).trans_lt
        (frobNorm_paramFlow_sub_one_lt_of_lt_tau hW hT hreg.2.2.1 h0 hs hmem_ball)
    rw [hleft_s, ite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨hsT, hs.le, hlt_pi⟩).elim,
      (htay s hs).2 ε δ hε32 hδ32]
  · filter_upwards [hstopped.2.2.2, hY_taylor] with ω hsde htay t ht
    rw [← (htay t ht).2 ε δ hε32 hδ32, realFlow_def hW T A B ε δ t ω, hsde t ht]
    congr 1
    refine matTimeIntegral_congr_ae ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ ?_)
    have hs_lt : (s : WithTop ℝ≥0) < τ ω := lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs) ht
    dsimp only
    rw [← realFlow_def hW T A B ε δ s ω, (htay s hs_lt).2 ε δ hε32 hδ32]

/-- **Main Convergence Theorem for the Stochastic Magnus Expansion** (Theorem 1.1
`\label{th:convergence}`, `magnus_final.tex`, lines 704–725 and 1813–2016):
given a filtered `q`-dimensional Brownian motion `W` on an arbitrary raw filtration `ℱ`, bounded
progressively measurable `(d × d)` matrix processes `A^{(1)}, …, A^{(q)}, B` on `[0, T]` (`0 < T`),
and a strong solution `X` of the linear matrix Itô SDE `\label{eq:SDE_linear_b}`, the stopping time
`τ := magnusConvStoppingTime hW T A B` satisfies `0 < τ ω ≤ T` everywhere and:
- **(i)** (`\label{eq:logarith_real_2}`) `P`-a.s. on `[0, τ)`, `‖NormedSpace.log (X t ω)‖ < π` and
  `X t ω = NormedSpace.exp (NormedSpace.log (X t ω))`;
- **(ii)** (`\label{eq:convergence}`) `P`-a.s. on `[0, τ)`, both the homogeneous stochastic Magnus
  series `∑_{n=0}^∞ Y^{(n)}_t` and its parabolic reordering converge to `NormedSpace.log (X t ω)`;
- **(iii)** (`\label{eq:estimate_tau_conv_b}`) with the positive norm-only constant
  `C := magnusConvTailConst d q T (fun j ↦ procFrobSupNorm P T (A j)) (procFrobSupNorm P T B)`
  depending solely on `(‖A^{(1)}‖_T, …, ‖A^{(q)}‖_T, ‖B‖_T, T, d)`,
  `P.real {ω | τ ω ≤ t} ≤ C * t` for all `t ≤ T`. -/
theorem stochastic_magnus_convergence {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} (hT : 0 < T)
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B)
    {X : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hX : IsLinearSDESolution ℱ P hW T A B X) :
    let τ : Ω → WithTop ℝ≥0 := magnusConvStoppingTime hW T A B
    let C : ℝ := magnusConvTailConst d q T (fun j ↦ procFrobSupNorm P T (A j))
      (procFrobSupNorm P T B)
    IsStoppingTime ℱ τ ∧
    (∀ ω, 0 < τ ω ∧ τ ω ≤ T) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ‖NormedSpace.log (X t ω)‖ < Real.pi ∧
        X t ω = NormedSpace.exp (NormedSpace.log (X t ω))) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      HasSum (fun n : ℕ ↦ magnusTerm hW T A B n t ω) (NormedSpace.log (X t ω)) ∧
        HasSum (fun n : ℕ ↦ magnusParabolicTerm hW T A B n t ω) (NormedSpace.log (X t ω))) ∧
    (0 < C ∧ ∀ t ≤ T, P.real {ω | τ ω ≤ (t : WithTop ℝ≥0)} ≤ C * (t : ℝ)) := by
  have := hW.isProbabilityMeasure
  let τ : Ω → WithTop ℝ≥0 := magnusConvStoppingTime hW T A B
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_magnusConvStoppingTime hW hc hA hB
  have hτ_pos_le (ω : Ω) := pos_and_le_magnusConvStoppingTime hW hT A B ω
  have hae_reg := (ae_summable_and_continuous_paramFlow hW hc hA hB).and
    (paramFlow_zero_time hW hc hA hB)
  have hX_uniq : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω = realFlow hW T A B 1 1 t ω :=
    linearSDE_unique_ae hW hc hA hB hX (realFlow_isLinearSDESolution hW hc hA hB)
  obtain ⟨Y_coeff, hY_ad, hY_cont, hY_sum, hY_taylor⟩ :=
    stopped_log_taylor_setup hW hc hT hA hB
  have hY_eq_magnus : ∀ a b : ℕ, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      Y_coeff a b t ω = magnusBivTerm hW T A B a b t ω :=
    verification_magnusBivTerm hW hc hA hB Y_coeff hY_ad hY_cont
      (by norm_num : (0 : ℝ) < 5 / 4) hY_sum hτ (fun ω ↦ (hτ_pos_le ω).2)
      (fun _ _ hε hδ ↦ stopped_log_taylor_sde hW hc hT hA hB hY_taylor hε hδ)
  have h11_ball : WithLp.toLp 2 ((1 : ℂ), (1 : ℂ)) ∈ Metric.ball (0 : WithLp 2 (ℂ × ℂ)) 3 := by
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖WithLp.toLp 2 ((1 : ℂ), (1 : ℂ))‖ ^ 2 < 3 ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ((1 : ℂ), (1 : ℂ)))]
  have hpart1 : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      ‖NormedSpace.log (X t ω)‖ < Real.pi ∧
        X t ω = NormedSpace.exp (NormedSpace.log (X t ω)) := by
    filter_upwards [hae_reg, hX_uniq] with ω ⟨hreg, h0⟩ huniq t ht
    have htT : t ≤ T := WithTop.coe_le_coe.mp (ht.le.trans (hτ_pos_le ω).2)
    rw [huniq t htT]
    have hball_r : ‖realFlow hW T A B 1 1 t ω - 1‖ < 1 - Real.exp (-Real.pi) := by
      have h11 : paramFlow hW T A B (1 : ℂ) (1 : ℂ) t ω =
          (realFlow hW T A B 1 1 t ω).map Complex.ofRealHom := by
        simpa using (map_ofReal_realFlow hW T A B 1 1 t ω).symm
      have hsub : (realFlow hW T A B 1 1 t ω - 1).map Complex.ofRealHom =
          paramFlow hW T A B 1 1 t ω - 1 := by
        rw [h11]; ext a b; by_cases hab : a = b <;> simp [hab]
      rw [← opNorm_map_ofReal, hsub]
      exact (Matrix.l2_opNorm_le_matrixFrobNorm _).trans_lt
        (frobNorm_paramFlow_sub_one_lt_of_lt_tau hW hT hreg.2.2.1 h0 ht h11_ball)
    exact ⟨opNorm_log_lt_pi_of_sub_one_lt hball_r,
      (exp_log_of_opNorm_sub_one_lt_one (hball_r.trans logThreshold_lt_one)).symm⟩
  have hpart2 : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
      HasSum (fun n : ℕ ↦ magnusTerm hW T A B n t ω) (NormedSpace.log (X t ω)) ∧
        HasSum (fun n : ℕ ↦ magnusParabolicTerm hW T A B n t ω) (NormedSpace.log (X t ω)) := by
    filter_upwards [hY_taylor, hX_uniq,
      ae_all_iff.mpr fun a : ℕ ↦ ae_all_iff.mpr fun b : ℕ ↦ hY_eq_magnus a b]
      with ω htay huniq hcoeff t ht
    have htT : t ≤ T := WithTop.coe_le_coe.mp (ht.le.trans (hτ_pos_le ω).2)
    rw [huniq t htT]
    have hnorm_sum : Summable (fun p : ℕ × ℕ ↦ ‖magnusBivTerm hW T A B p.1 p.2 t ω‖) :=
      (htay t ht).1.congr fun p ↦ by rw [hcoeff p.1 p.2 t ht]
    have hhom := summable_and_tsum_hom_of_summable_norm
      (f := fun a b ↦ magnusBivTerm hW T A B a b t ω) hnorm_sum
    have hpar := summable_and_tsum_parabolic_of_summable_norm
      (f := fun a b ↦ magnusBivTerm hW T A B a b t ω) hnorm_sum
    have hlog_eq : NormedSpace.log (realFlow hW T A B 1 1 t ω) =
        ∑' n : ℕ, magnusTerm hW T A B n t ω := by
      have h1 := (htay t ht).2 1 1 (by norm_num) (by norm_num)
      rw [h1]
      refine tsum_congr fun n ↦ ?_
      rw [magnusTerm_def]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [one_pow, one_pow, mul_one, one_smul, hcoeff r (n - r) t ht]
    have hhom_hasSum : HasSum (fun n : ℕ ↦ magnusTerm hW T A B n t ω)
        (NormedSpace.log (realFlow hW T A B 1 1 t ω)) := by
      have hs : Summable (fun n : ℕ ↦ magnusTerm hW T A B n t ω) :=
        hhom.1.congr fun n ↦ (magnusTerm_def hW T A B n t ω).symm
      rw [hlog_eq]; exact hs.hasSum
    have hpar_hasSum : HasSum (fun n : ℕ ↦ magnusParabolicTerm hW T A B n t ω)
        (NormedSpace.log (realFlow hW T A B 1 1 t ω)) := by
      have hs : Summable (fun n : ℕ ↦ magnusParabolicTerm hW T A B n t ω) :=
        hpar.1.congr fun n ↦ (magnusParabolicTerm_def hW T A B n t ω).symm
      have heq_par : (∑' n : ℕ, magnusParabolicTerm hW T A B n t ω) =
          NormedSpace.log (realFlow hW T A B 1 1 t ω) := by
        rw [hlog_eq]
        have h1 : (∑' n : ℕ, magnusTerm hW T A B n t ω) =
            ∑' n : ℕ, ∑ r ∈ Finset.range (n + 1), magnusBivTerm hW T A B r (n - r) t ω :=
          tsum_congr fun n ↦ magnusTerm_def hW T A B n t ω
        have h2 : (∑' n : ℕ, magnusParabolicTerm hW T A B n t ω) =
            ∑' n : ℕ, ∑ r ∈ Finset.range (n / 2 + 1), magnusBivTerm hW T A B (n - 2 * r) r t ω :=
          tsum_congr fun n ↦ magnusParabolicTerm_def hW T A B n t ω
        rw [h1, h2]
        exact (tsum_hom_eq_tsum_parabolic_of_summable_norm
          (f := fun a b ↦ magnusBivTerm hW T A B a b t ω) hnorm_sum).symm
      rw [← heq_par]; exact hs.hasSum
    exact ⟨hhom_hasSum, hpar_hasSum⟩
  exact ⟨hτ, hτ_pos_le, hpart1, hpart2, magnusConvTailConst_pos d q T _ _,
    magnusConvStoppingTime_tail_bound hW hc hT hA hB⟩

/-- Existential phrasing of Theorem 1.1 (`\label{th:convergence}`): there exists a strictly positive
`ℱ`-stopping time `τ ≤ T` and a.s. a real logarithm `Y_t` on `[0, τ)` such that `X_t = exp(Y_t)`,
`Y_t = ∑_{n=0}^∞ Y^{(n)}_t`, and `P(τ ≤ t) ≤ C * t` on `[0, T]` with the explicit norm-only
constant `C := magnusConvTailConst d q T (fun j ↦ procFrobSupNorm P T (A j))
  (procFrobSupNorm P T B)`. -/
theorem stochastic_magnus_convergence_exists {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} (hT : 0 < T)
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B)
    {X : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hX : IsLinearSDESolution ℱ P hW T A B X) :
    let C : ℝ := magnusConvTailConst d q T (fun j ↦ procFrobSupNorm P T (A j))
      (procFrobSupNorm P T B)
    ∃ τ : Ω → WithTop ℝ≥0,
      IsStoppingTime ℱ τ ∧
      (∀ ω, 0 < τ ω ∧ τ ω ≤ T) ∧
      (∀ᵐ ω ∂P, ∃ Y : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ,
        ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
          X t ω = NormedSpace.exp (Y t) ∧
          Y t = ∑' n : ℕ, magnusTerm hW T A B n t ω ∧
          Summable (fun n : ℕ ↦ magnusTerm hW T A B n t ω)) ∧
      (0 < C ∧ ∀ t ≤ T, P.real {ω | τ ω ≤ (t : WithTop ℝ≥0)} ≤ C * (t : ℝ)) := by
  obtain ⟨hτ, hpos, h1, h2, hC_pos, htail⟩ :=
    stochastic_magnus_convergence hW hc hT hA hB hX
  refine ⟨magnusConvStoppingTime hW T A B, hτ, hpos, ?_, hC_pos, htail⟩
  filter_upwards [h1, h2] with ω hω1 hω2
  exact ⟨fun t ↦ NormedSpace.log (X t ω), fun t ht ↦
    ⟨(hω1 t ht).2, (hω2 t ht).1.tsum_eq.symm, (hω2 t ht).1.summable⟩⟩

/-- Uniform norm-only existential phrasing of Theorem 1.1 (`\label{th:convergence}`) Part (iii):
given `(d, q, T > 0)` and norm bounds `M_A : Fin q → ℝ`, `M_B : ℝ`, there exists `C > 0`
independent of `(Ω, mΩ, P, ℱ, W, A, B)` such that `P.real {ω | τ ω ≤ t} ≤ C * t` on `[0, T]`
for every filtered Brownian setup and bounded progressive coefficients with
`‖A^{(j)}‖_T ≤ M_A j` and `‖B‖_T ≤ M_B`. -/
theorem stochastic_magnus_convergence_uniform_tail {d q : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (M_A : Fin q → ℝ) (M_B : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
        {W : Fin q → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P),
        (∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) →
        ∀ {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
          {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ},
          (∀ j, IsBoundedProgMatrixProcess ℱ P T (A j)) →
          IsBoundedProgMatrixProcess ℱ P T B →
          (∀ j, procFrobSupNorm P T (A j) ≤ M_A j) →
          procFrobSupNorm P T B ≤ M_B →
          ∀ t ≤ T, P.real {ω | magnusConvStoppingTime hW T A B ω ≤ (t : WithTop ℝ≥0)} ≤
            C * (t : ℝ) := by
  refine ⟨magnusConvTailConst d q T M_A M_B, magnusConvTailConst_pos d q T M_A M_B, ?_⟩
  intro Ω mΩ P ℱ W hW hc A B hA hB hAn hBn t ht
  exact (magnusConvStoppingTime_tail_bound hW hc hT hA hB t ht).trans
    (mul_le_mul_of_nonneg_right (magnusConvTailConst_mono d q T hAn hBn) t.coe_nonneg)

end MainTheorem

/-! ### 4. Joint Non-Vacuity Witness (`d = 2, q = 2`, Non-Commuting Coefficients) -/

section NonVacuity

/-- Joint non-vacuity witness for `stochastic_magnus_convergence` with `d = 2, q = 2`, `T = 1`,
two independent Brownian motions (`piGluedWienerProcess (Fin 2)` under
`piGluedWienerMeasure (Fin 2)`), and pairwise non-commuting constant `2 × 2` real matrices
`A₀, A₁, B₀` (`matComm A₀ B₀ ≠ 0` and `matComm A₀ A₁ ≠ 0`). -/
theorem stochastic_magnus_convergence_nonvacuity :
    let P := piGluedWienerMeasure (Fin 2)
    let W := piGluedWienerProcess (Fin 2)
    let ℱ : Filtration ℝ≥0
        (inferInstance : MeasurableSpace (Fin 2 → ℕ → C(unitInterval, ℝ))) :=
      Filtration.natural (fun u ω (i : Fin 2) ↦ W i u ω) fun u ↦
        (Measurable.of_eval fun i ↦
          (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
    let hW : IsFilteredIndepPreBrownian ℱ W P :=
      isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2)
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
    let B₀ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let A : Fin 2 → ℝ≥0 → (Fin 2 → ℕ → C(unitInterval, ℝ)) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun j _ _ ↦ if j = 0 then A₀ else A₁
    let B : ℝ≥0 → (Fin 2 → ℕ → C(unitInterval, ℝ)) → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ B₀
    let X := realFlow hW 1 A B 1 1
    let τ := magnusConvStoppingTime hW 1 A B
    let C := magnusConvTailConst 2 2 1 (fun j ↦ procFrobSupNorm P 1 (A j)) (procFrobSupNorm P 1 B)
    matComm A₀ B₀ ≠ 0 ∧ matComm A₀ A₁ ≠ 0 ∧
      (∀ j : Fin 2, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) ∧
      (∀ j : Fin 2, IsBoundedProgMatrixProcess ℱ P 1 (A j)) ∧
      IsBoundedProgMatrixProcess ℱ P 1 B ∧
      IsLinearSDESolution ℱ P hW 1 A B X ∧
      IsStoppingTime ℱ τ ∧
      (∀ ω, 0 < τ ω ∧ τ ω ≤ 1) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
        ‖NormedSpace.log (X t ω)‖ < Real.pi ∧
          X t ω = NormedSpace.exp (NormedSpace.log (X t ω))) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω →
        HasSum (fun n : ℕ ↦ magnusTerm hW 1 A B n t ω) (NormedSpace.log (X t ω)) ∧
          HasSum (fun n : ℕ ↦ magnusParabolicTerm hW 1 A B n t ω) (NormedSpace.log (X t ω))) ∧
      (0 < C ∧ ∀ t ≤ (1 : ℝ≥0), P.real {ω | τ ω ≤ (t : WithTop ℝ≥0)} ≤ C * (t : ℝ)) := by
  intro P W ℱ hW A₀ A₁ B₀ A B X τ C
  have := hW.isProbabilityMeasure
  have hcomm_AB : matComm A₀ B₀ ≠ 0 := by
    intro h0
    have h01 := congrFun (congrFun h0 0) 1
    simp [matComm_def, A₀, B₀] at h01
  have hcomm_AA : matComm A₀ A₁ ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [matComm_def, A₀, A₁] at h00
  have hc : ∀ j : Fin 2, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω) :=
    fun j ↦ (isIndepBrownian_piGluedWienerProcess (Fin 2)).ae_continuous j
  have hA : ∀ j : Fin 2, IsBoundedProgMatrixProcess ℱ P 1 (A j) := fun j ↦
    (IsBoundedProgMatrixProcess.of_forall_le (ℱ := ℱ) (P := P) (T := 1) (fun _ ↦ measurable_const)
      (K := 1) fun _ _ _ ↦ by
        fin_cases j
        · simp [A, A₀, Matrix.matrixFrobNorm_def, Fin.sum_univ_two]
        · simp [A, A₁, Matrix.matrixFrobNorm_def, Fin.sum_univ_two]).1
  have hB : IsBoundedProgMatrixProcess ℱ P 1 B :=
    (IsBoundedProgMatrixProcess.of_forall_le (ℱ := ℱ) (P := P) (T := 1) (fun _ ↦ measurable_const)
      (K := 1) fun _ _ _ ↦ by simp [B, B₀, Matrix.matrixFrobNorm_def, Fin.sum_univ_two]).1
  have hX : IsLinearSDESolution ℱ P hW 1 A B X := realFlow_isLinearSDESolution hW hc hA hB
  obtain ⟨hτ, hpos, h1, h2, hC_pos, htail⟩ :=
    stochastic_magnus_convergence hW hc zero_lt_one hA hB hX
  exact ⟨hcomm_AB, hcomm_AA, hc, hA, hB, hX, hτ, hpos, h1, h2, hC_pos, htail⟩

end NonVacuity

end Papers.arxiv_2001_01098

end
end
