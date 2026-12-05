module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Elena Braverman, Conall Kelly, and Alexandra Rodkina, "Stabilization of cycles with stochastic
prediction-based and target-oriented control", arXiv:2012.11086 (v1),
https://arxiv.org/abs/2012.11086. Original paper copyright (c) 2020 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2012_11086.General
public import Papers.arxiv_2012_11086.Cycles
public import Papers.arxiv_2012_11086.Models
public import Papers.arxiv_2012_11086.TOC
public import Papers.arxiv_2012_11086.PBC

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Stabilization Witnesses and Formalization-Note Counterexamples

This module connects the concrete population dynamics maps and the canonical symmetric Bernoulli
product probability space (`symBernoulliProdMeasure`, `symBernoulliSeq`) to the general pulsed
control, target-oriented control (TOC), and prediction-based control (PBC) stabilization theorems
for equilibria and periodic cycles. It also provides self-contained counterexamples on continuous
nonnegative scalar maps satisfying all standing and local hypotheses of `arXiv:2012.11086v1` for
the three statement adjustments documented in `Papers/arxiv-2012.11086/README.md`.

## Main declarations

* `Papers.arxiv_2012_11086.isBoundedIID_symBernoulliSeq`: `symBernoulliSeq` on
  `symBernoulliProdMeasure` satisfies `IsBoundedIID`.
* `Papers.arxiv_2012_11086.benchExpandMap`, `Papers.arxiv_2012_11086.benchExpandEnvelope`,
  `Papers.arxiv_2012_11086.localControlBound_benchExpandMap`,
  `Papers.arxiv_2012_11086.pulsedControl_benchExpandMap_local_stab`,
  `Papers.arxiv_2012_11086.toc_point_noise_stabilizes_unstable_eq`: purely stochastic (`α = 0`)
  local stabilization of an unstable fixed point (`L = 2 > 1`) via both the general
  `LocalControlBound` engine and point-equilibrium TOC.
* `Papers.arxiv_2012_11086.maynardSmith_pbc_local_stab`: active-noise single-step PBC stabilization
  of the unstable equilibrium `K = 2` (`f'(2) = 7 / 3 > 1`) of the Maynard Smith population map,
  where deterministic PBC fails for every `α < 1`.
* `Papers.arxiv_2012_11086.benchSignChangeMap`,
  `Papers.arxiv_2012_11086.benchSignChange_pbc_local_stab`: active-noise PBC stabilization of a
  sign-changing map (`L = 3 / 2`, `α = 3 / 10`, `l = 6 / 25`, `k = 1`) outside the deterministic
  contraction regime.
* `Papers.arxiv_2012_11086.benchTentMap`, `Papers.arxiv_2012_11086.benchTent_toc_cycle_local_stab`,
  `Papers.arxiv_2012_11086.logisticFourCycle`,
  `Papers.arxiv_2012_11086.logisticFour_pbc_cycle_local_stab`: pulsed stochastic TOC and PBC
  stabilization of genuine `2`-cycles, including the unstable `2`-cycle
  `((5 - √5) / 8, (5 + √5) / 8)` of the chaotic logistic map `logisticMap 4` (`A(2) = -4`).
* `Papers.arxiv_2012_11086.counterexample_toc_point_limit_zero`,
  `Papers.arxiv_2012_11086.counterexample_pbc_point_limit_zero`,
  `Papers.arxiv_2012_11086.counterexample_pbc_point_limit_zero_nonneg`,
  `Papers.arxiv_2012_11086.counterexample_tocCycle_between_bound_factor`: counterexamples to the
  literal `= 0` limit typos in Theorem II.11 and Theorem II.16 and the extra `|1 - α + l|^{m - 1}`
  factor in Lemma II.13.

## Source correspondence

Instantiates and tests results from `BravKellRodk_for_arxiv.tex` (`arXiv:2012.11086v1`):
* Assumption I.2: `isBoundedIID_symBernoulliSeq`
* Assumption II.2, Theorem II.4: `localControlBound_benchExpandMap`,
  `pulsedControl_benchExpandMap_local_stab`
* Theorem II.11, Remark II.12: `toc_point_noise_stabilizes_unstable_eq`,
  `counterexample_toc_point_limit_zero`
* Lemma II.13, Theorem II.14: `benchTent_toc_cycle_local_stab`,
  `counterexample_tocCycle_between_bound_factor`
* Theorem II.16, Example III.3: `maynardSmith_pbc_local_stab`,
  `counterexample_pbc_point_limit_zero`, `counterexample_pbc_point_limit_zero_nonneg`
* Theorem II.18, Remark II.19, Example III.5: `benchSignChange_pbc_local_stab`
* Theorem II.21: `logisticFour_pbc_cycle_local_stab`

## Formalization notes

Documents three statement adjustments relative to the printed text of `arXiv:2012.11086v1` under
all standing and local assumptions; see `Papers/arxiv-2012.11086/README.md`
(`## Formalization Notes`):
* Theorem II.11 (line 579) prints `\lim_{n \to \infty} x_n(\omega) = 0` instead of `= K`
  (`counterexample_toc_point_limit_zero`).
* Theorem II.16 (line 754) prints `\lim_{n \to \infty} x_n(\omega) = 0` instead of `= K`
  (`counterexample_pbc_point_limit_zero`, `counterexample_pbc_point_limit_zero_nonneg`).
* Lemma II.13 (lines 654–666) includes an extra factor `|1 - α + l|^{m - 1}` in the
  intermediate-step bound when control is pulsed only every `m * d` steps, which does not hold for
  `m = 2` and `|1 - α + l| < 1` (`counterexample_tocCycle_between_bound_factor`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace Papers.«arxiv_2012_11086»

/-! ### Private Helpers for Symmetric Bernoulli Noise and Piecewise-Linear Maps -/

private lemma symBernoulliSeq_eq_one_or_neg_one (n : ℕ) (ω : ℕ → Bool) :
    symBernoulliSeq n ω = 1 ∨ symBernoulliSeq n ω = -1 := by
  rw [symBernoulliSeq_def]
  cases ω n <;> simp

private lemma affine_symBernoulliSeq_ne_zero (n : ℕ) {a b : ℝ}
    (h1 : a + b ≠ 0) (h2 : a - b ≠ 0) (ω : ℕ → Bool) :
    a + b * symBernoulliSeq n ω ≠ 0 := by
  rcases symBernoulliSeq_eq_one_or_neg_one n ω with h | h <;> rw [h]
  · simpa using h1
  · rw [show a + b * (-1) = a - b by ring]
    exact h2

private lemma sub_mul_symBernoulliSeq_ne_zero (n : ℕ) {a l : ℝ}
    (h1 : a - l ≠ 0) (h2 : a + l ≠ 0) (ω : ℕ → Bool) :
    a - l * symBernoulliSeq n ω ≠ 0 := by
  have heq : a - l * symBernoulliSeq n ω = a + (-l) * symBernoulliSeq n ω := by ring
  rw [heq]
  exact affine_symBernoulliSeq_ne_zero n
    (fun h ↦ h1 (by linarith)) (fun h ↦ h2 (by linarith)) ω

private lemma integrable_comp_symBernoulliSeq (n : ℕ) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Integrable (fun ω ↦ φ (symBernoulliSeq n ω)) symBernoulliProdMeasure := by
  refine Integrable.of_bound (hφ.comp (symBernoulliSeq_measurable n)).aestronglyMeasurable
    (max |φ 1| |φ (-1)|) (Eventually.of_forall fun ω ↦ ?_)
  rcases symBernoulliSeq_eq_one_or_neg_one n ω with h | h <;> simp [h]

private lemma integrable_log_sub_mul_symBernoulliSeq (n : ℕ) (α l : ℝ) :
    Integrable (fun ω ↦ Real.log |1 - α - l * symBernoulliSeq n ω|) symBernoulliProdMeasure :=
  integrable_comp_symBernoulliSeq n (φ := fun v ↦ Real.log |1 - α - l * v|)
    (Real.measurable_log.comp
      (continuous_abs.comp (continuous_const.sub (continuous_const.mul continuous_id))).measurable)

private lemma integrable_log_add_mul_symBernoulliSeq (n : ℕ) (a b : ℝ) :
    Integrable (fun ω ↦ Real.log |a + b * symBernoulliSeq n ω|) symBernoulliProdMeasure :=
  integrable_comp_symBernoulliSeq n (φ := fun v ↦ Real.log |a + b * v|)
    (Real.measurable_log.comp
      (continuous_abs.comp (continuous_const.add (continuous_const.mul continuous_id))).measurable)

private lemma integral_log_sub_mul_symBernoulliSeq (n : ℕ) {α l : ℝ}
    (h1 : 1 - α - l ≠ 0) (h2 : 1 - α + l ≠ 0) :
    ∫ ω, Real.log |1 - α - l * symBernoulliSeq n ω| ∂symBernoulliProdMeasure =
      Real.log |(1 - α) ^ 2 - l ^ 2| / 2 := by
  have hfun : (fun ω ↦ Real.log |1 - α - l * symBernoulliSeq n ω|) =
      fun ω ↦ Real.log |(1 - α) + (-l) * symBernoulliSeq n ω| := by
    funext ω
    congr 2
    ring
  rw [hfun, integral_log_abs_symBernoulliSeq n
    (fun h ↦ h1 (by linarith)) (fun h ↦ h2 (by linarith))]
  have hsq : (1 - α) ^ 2 - (-l) ^ 2 = (1 - α) ^ 2 - l ^ 2 := by ring
  rw [hsq]

private lemma abs_max_zero_sub_max_zero_le (a b : ℝ) :
    |max 0 a - max 0 b| ≤ |a - b| := by
  have hab := abs_le.mp (le_rfl : |a - b| ≤ |a - b|)
  rw [abs_le]
  constructor <;> cases le_total 0 a <;> cases le_total 0 b <;>
    simp_all only [max_eq_left, max_eq_right] <;> linarith

private lemma nonempty_of_measureReal_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Set Ω} (h : 0 < μ.real s) : s.Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty.mp hempty, measureReal_empty] at h
  exact lt_irrefl 0 h

/-! ### Part A: Concrete Stabilization Witnesses -/

/-! #### 1. Symmetric Bernoulli Product Sequence Satisfies `IsBoundedIID` -/

/-- The canonical symmetric Bernoulli ($\pm 1$) coordinate process `symBernoulliSeq` on the
infinite product probability space `symBernoulliProdMeasure` satisfies `IsBoundedIID`. -/
theorem isBoundedIID_symBernoulliSeq :
    IsBoundedIID symBernoulliProdMeasure symBernoulliSeq :=
  IsBoundedIID.of_iIndepFun
    (fun n _ ↦ symBernoulliSeq_measurable n)
    (symBernoulliSeq_iIndepFun.precomp fun _ _ h ↦ Nat.succ.inj h)
    (fun n _ ↦ symBernoulliSeq_identDistrib n 1)
    (fun n ω _ ↦ symBernoulliSeq_abs_le_one n ω)

/-! #### 2. Noise-Induced Stabilization of an Unstable Equilibrium (`pulsedControl_local_stab` and
`toc_point_local_stab`) -/

/-- Continuous nonnegative piecewise-linear map `max 0 (1 + 2 * (x - 1))` with an unstable fixed
point at `K = 1` of local slope `2`. -/
def benchExpandMap (x : ℝ) : ℝ :=
  max 0 (1 + 2 * (x - 1))

/-- Unfolding lemma for `benchExpandMap`. -/
theorem benchExpandMap_def (x : ℝ) : benchExpandMap x = max 0 (1 + 2 * (x - 1)) := by
  rw [benchExpandMap]

/-- `benchExpandMap` is continuous on `ℝ`. -/
theorem continuous_benchExpandMap : Continuous benchExpandMap := by
  unfold benchExpandMap
  fun_prop

/-- `benchExpandMap` is nonnegative everywhere on `ℝ`. -/
theorem benchExpandMap_nonneg (x : ℝ) : 0 ≤ benchExpandMap x :=
  le_max_left 0 _

/-- `K = 1` is a positive fixed point of `benchExpandMap`. -/
@[simp]
theorem benchExpandMap_one : benchExpandMap 1 = 1 := by
  simp [benchExpandMap]

/-- Global Lipschitz bound `|benchExpandMap (z + 1) - 1| ≤ 2 * |z|` around `K = 1`. -/
theorem abs_benchExpandMap_sub_one_le (z : ℝ) :
    |benchExpandMap (z + 1) - 1| ≤ 2 * |z| := by
  calc |benchExpandMap (z + 1) - 1|
      = |max 0 (1 + 2 * z) - max 0 1| := by
        rw [benchExpandMap_def, show (z + 1) - 1 = z by ring, max_eq_right zero_le_one]
    _ ≤ |(1 + 2 * z) - 1| := abs_max_zero_sub_max_zero_le _ _
    _ = 2 * |z| := by
        rw [show (1 + 2 * z) - 1 = 2 * z by ring, abs_mul, abs_of_pos two_pos]

/-- Exact local expansion `|benchExpandMap (z + 1) - 1| = 2 * |z|` for `|z| ≤ 1 / 2`, confirming
that `K = 1` is genuinely unstable without control. -/
theorem abs_benchExpandMap_sub_one_eq {z : ℝ} (hz : |z| ≤ 1 / 2) :
    |benchExpandMap (z + 1) - 1| = 2 * |z| := by
  have hnonneg : 0 ≤ 1 + 2 * z := by linarith [(abs_le.mp hz).1]
  rw [benchExpandMap_def, show (z + 1) - 1 = z by ring, max_eq_right hnonneg,
    show 1 + 2 * z - 1 = 2 * z by ring, abs_mul, abs_of_pos two_pos]

/-- The shifted map `z ↦ benchExpandMap (z + 1) - 1` satisfies `LocalLipAtZero` with `u₀ = 1 / 2`
and `L = 2`. -/
theorem localLipAtZero_benchExpandMap :
    LocalLipAtZero (fun z ↦ benchExpandMap (z + 1) - 1) (1 / 2) 2 :=
  localLipAtZero_def.mpr ⟨by norm_num, by norm_num, fun z _ ↦ abs_benchExpandMap_sub_one_le z⟩

/-- Strictly positive continuous local Lipschitz envelope `|1 - a - b * v| * 2 + 1 / 100` for
`benchExpandMap` around `K = 1`. -/
noncomputable def benchExpandEnvelope (a b v _u : ℝ) : ℝ :=
  |1 - a - b * v| * 2 + 1 / 100

/-- Unfolding lemma for `benchExpandEnvelope`. -/
theorem benchExpandEnvelope_def (a b v u : ℝ) :
    benchExpandEnvelope a b v u = |1 - a - b * v| * 2 + 1 / 100 := by
  rw [benchExpandEnvelope]

/-- Concrete inhabitation of `LocalControlBound` on the unstable map `benchExpandMap` (`L = 2`)
with purely stochastic control (`α = 0`, `l = 19 / 20`, `k = 1`) and `symBernoulliSeq`. -/
theorem localControlBound_benchExpandMap :
    LocalControlBound symBernoulliProdMeasure
      (tocG (fun z ↦ benchExpandMap (z + 1) - 1)) benchExpandEnvelope symBernoulliSeq
      (1 / 2) 2 1 5 0 (19 / 20) 1 := by
  rw [localControlBound_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_⟩
  · have hcont : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦
        benchExpandEnvelope p.1 p.2.1 p.2.2.1 p.2.2.2) := by
      unfold benchExpandEnvelope
      fun_prop
    exact hcont.continuousOn
  · intro a _ b _ v _ u _
    rw [benchExpandEnvelope_def]
    positivity
  · intro z a b v u _ _ _ _ _ _ _
    rw [tocG_def, benchExpandEnvelope_def, abs_mul]
    calc |1 - a - b * v| * |benchExpandMap (z + 1) - 1|
        ≤ |1 - a - b * v| * (2 * |z|) :=
          mul_le_mul_of_nonneg_left (abs_benchExpandMap_sub_one_le z) (abs_nonneg _)
      _ ≤ (|1 - a - b * v| * 2 + 1 / 100) * |z| := by
          nlinarith [abs_nonneg z]
  · intro a b v u ha0 ha1 hb0 hb1 hv _ _
    rw [benchExpandEnvelope_def]
    rcases abs_le.mp hv with ⟨hv1, hv2⟩
    have hbv1 : -1 ≤ b * v := by nlinarith
    have hbv2 : b * v ≤ 1 := by nlinarith
    have habs : |1 - a - b * v| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · rw [integral_symBernoulliSeq 1 (fun v ↦ Real.log (benchExpandEnvelope 0 (19 / 20) v 0))]
    have hv1 : benchExpandEnvelope 0 (19 / 20) 1 0 = 11 / 100 := by
      rw [benchExpandEnvelope_def]; norm_num
    have hv2 : benchExpandEnvelope 0 (19 / 20) (-1) 0 = 391 / 100 := by
      rw [benchExpandEnvelope_def]; norm_num
    rw [hv1, hv2, ← Real.log_mul (by norm_num) (by norm_num)]
    have hneg : Real.log ((11 / 100 : ℝ) * (391 / 100)) < 0 :=
      Real.log_neg (by norm_num) (by norm_num)
    norm_num
    linarith

/-- Direct instantiation of `pulsedControl_local_stab` on `benchExpandMap` shifted to `0` under
purely stochastic control (`α = 0`, `l = 19 / 20`, `k = 1`, `symBernoulliSeq`). -/
theorem pulsedControl_benchExpandMap_local_stab {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ δ₀ > 0, ∃ Ω_γ, MeasurableSet Ω_γ ∧
      1 - γ < symBernoulliProdMeasure.real Ω_γ ∧
      ∀ z, IsPulsedControlSol (fun w ↦ benchExpandMap (w + 1) - 1)
          (tocG (fun w ↦ benchExpandMap (w + 1) - 1)) 1 0 (19 / 20) symBernoulliSeq z →
        (∀ ω, |z 0 ω| ≤ δ₀) →
        ∀ ω ∈ Ω_γ, Tendsto (fun n ↦ z n ω) atTop (𝓝 0) :=
  pulsedControl_local_stab le_rfl localLipAtZero_benchExpandMap isBoundedIID_symBernoulliSeq
    localControlBound_benchExpandMap hγ

/-- Purely stochastic TOC (`α = 0`, `l = 19 / 20`, `k = 1`, `symBernoulliSeq`) locally stabilizes
the unstable equilibrium `K = 1` of `benchExpandMap` with probability exceeding `1 - γ`. -/
theorem toc_point_noise_stabilizes_unstable_eq {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ δ₀ > 0, ∃ Ω_γ, MeasurableSet Ω_γ ∧
      1 - γ < symBernoulliProdMeasure.real Ω_γ ∧
      ∀ x, IsTocPointSol benchExpandMap 1 1 0 (19 / 20) symBernoulliSeq x →
        (∀ ω, |x 0 ω - 1| ≤ δ₀) →
        ∀ ω ∈ Ω_γ, Tendsto (fun n ↦ x n ω) atTop (𝓝 1) := by
  have hae_nz : ∀ᵐ ω ∂symBernoulliProdMeasure,
      1 - (0 : ℝ) - (19 / 20) * symBernoulliSeq 1 ω ≠ 0 :=
    Eventually.of_forall (sub_mul_symBernoulliSeq_ne_zero 1 (by norm_num) (by norm_num))
  have hint := integrable_log_sub_mul_symBernoulliSeq 1 0 (19 / 20)
  have hlog : -(∫ ω, Real.log |1 - (0 : ℝ) - (19 / 20) * symBernoulliSeq 1 ω|
      ∂symBernoulliProdMeasure) > ((1 : ℕ) : ℝ) * Real.log 2 := by
    rw [integral_log_sub_mul_symBernoulliSeq 1 (by norm_num) (by norm_num)]
    exact toc_bernoulli_cond_of_sq_mem_Ioo (by norm_num) (by norm_num) (by norm_num)
  exact toc_point_local_stab le_rfl (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 : ℝ) ≤ 2)
    (fun z _ ↦ abs_benchExpandMap_sub_one_le z) isBoundedIID_symBernoulliSeq hae_nz hint hlog hγ

/-! #### 3. Maynard Smith Active-Noise PBC Stabilization (`pbc_point_linear_local_stab`) -/

/-- Single-step stochastic PBC (`k = 1`, `α = 4 / 5`, `l = 6 / 5`) with `symBernoulliSeq` locally
stabilizes the unstable equilibrium `K = 2` (`f'(2) = 7 / 3 > 1`) of `maynardSmithMap` with
probability exceeding `1 - γ`, whereas deterministic PBC fails for every `α < 1`. -/
theorem maynardSmith_pbc_local_stab {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ α < 1,
      -Real.log |(1 - α) * (7 / 3) + α| ≤ (((1 : ℕ) : ℝ) - 1) * Real.log |(7 / 3 : ℝ)|) ∧
      ∃ δ₀ > 0, ∃ Ω_γ, MeasurableSet Ω_γ ∧
        1 - γ < symBernoulliProdMeasure.real Ω_γ ∧
        ∀ x, IsPbcPointSol maynardSmithMap 1 (4 / 5) (6 / 5) symBernoulliSeq x →
          (∀ ω, |x 0 ω - 2| ≤ δ₀) →
          ∀ ω ∈ Ω_γ, Tendsto (fun n ↦ x n ω) atTop (𝓝 2) := by
  refine ⟨fun α hα ↦ pbc_det_fails_of_gt_one (by norm_num) hα le_rfl, ?_⟩
  obtain ⟨u₀, φ, ψ, hf⟩ :=
    cycleLinearExp_one_of_hasDerivAt maynardSmithMap_two hasDerivAt_maynardSmithMap_two
  have hnonzero : ∀ᵐ ω ∂symBernoulliProdMeasure,
      (1 - (4 / 5 : ℝ)) * (7 / 3) + 4 / 5 +
        (1 - (7 / 3 : ℝ)) * (6 / 5) * symBernoulliSeq 1 ω ≠ 0 :=
    Eventually.of_forall (affine_symBernoulliSeq_ne_zero 1 (by norm_num) (by norm_num))
  have hint := integrable_log_add_mul_symBernoulliSeq 1
    ((1 - (4 / 5 : ℝ)) * (7 / 3) + 4 / 5) ((1 - (7 / 3 : ℝ)) * (6 / 5))
  have hlog : -(∫ ω, Real.log |(1 - (4 / 5 : ℝ)) * (7 / 3) + 4 / 5 +
      (1 - (7 / 3 : ℝ)) * (6 / 5) * symBernoulliSeq 1 ω| ∂symBernoulliProdMeasure) >
        (((1 : ℕ) : ℝ) - 1) * Real.log |(7 / 3 : ℝ)| := by
    rw [integral_log_abs_symBernoulliSeq 1 (by norm_num) (by norm_num), mul_pow]
    exact pbc_bernoulli_cond_of_sq_mem_Ioo (by norm_num)
      maynardSmith_bernoulli_stab_param.1 maynardSmith_bernoulli_stab_param.2 (by norm_num)
  exact pbc_point_linear_local_stab le_rfl hf isBoundedIID_symBernoulliSeq hnonzero hint hlog hγ

/-! #### 4. Sign-Changing Active-Noise PBC Stabilization (`pbc_signChange_local_stab`) -/

/-- Continuous nonnegative sign-changing piecewise-linear map `max 0 (1 - (3 / 2) * (x - 1))`
with unstable equilibrium `K = 1` of local Lipschitz constant `L = 3 / 2`. -/
noncomputable def benchSignChangeMap (x : ℝ) : ℝ :=
  max 0 (1 - (3 / 2) * (x - 1))

/-- Unfolding lemma for `benchSignChangeMap`. -/
theorem benchSignChangeMap_def (x : ℝ) :
    benchSignChangeMap x = max 0 (1 - (3 / 2) * (x - 1)) := by
  rw [benchSignChangeMap]

/-- `benchSignChangeMap` is continuous on `ℝ`. -/
theorem continuous_benchSignChangeMap : Continuous benchSignChangeMap := by
  unfold benchSignChangeMap
  fun_prop

/-- `benchSignChangeMap` is nonnegative everywhere on `ℝ`. -/
theorem benchSignChangeMap_nonneg (x : ℝ) : 0 ≤ benchSignChangeMap x :=
  le_max_left 0 _

/-- `K = 1` is a positive fixed point of `benchSignChangeMap`. -/
@[simp]
theorem benchSignChangeMap_one : benchSignChangeMap 1 = 1 := by
  simp [benchSignChangeMap]

/-- Active-noise single-step PBC (`k = 1`, `α = 3 / 10`, `l = 6 / 25`) with `symBernoulliSeq`
locally stabilizes `K = 1` for `benchSignChangeMap` (`L = 3 / 2`), even though `α = 3 / 10` lies
outside the deterministic contraction range `α > 1 - L⁻¹`. -/
theorem benchSignChange_pbc_local_stab {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ((3 / 10 : ℝ) > 1 - (3 / 2 : ℝ)⁻¹) ∧
      ∃ δ₀ > 0, ∃ Ω_γ, MeasurableSet Ω_γ ∧
        1 - γ < symBernoulliProdMeasure.real Ω_γ ∧
        ∀ x, IsPbcPointSol benchSignChangeMap 1 (3 / 10) (6 / 25) symBernoulliSeq x →
          (∀ ω, |x 0 ω - 1| ≤ δ₀) →
          ∀ ω ∈ Ω_γ, Tendsto (fun n ↦ x n ω) atTop (𝓝 1) := by
  refine ⟨remark_2pbc_ricker_k1.1, ?_⟩
  have hf : LocalLipAtZero (fun w ↦ benchSignChangeMap (w + 1) - 1) (1 / 2) (3 / 2) := by
    rw [localLipAtZero_def]
    refine ⟨by norm_num, by norm_num, fun z _ ↦ ?_⟩
    calc |benchSignChangeMap (z + 1) - 1|
        = |max 0 (1 - (3 / 2) * z) - max 0 1| := by
          rw [benchSignChangeMap_def, show (z + 1) - 1 = z by ring, max_eq_right zero_le_one]
      _ ≤ |(1 - (3 / 2) * z) - 1| := abs_max_zero_sub_max_zero_le _ _
      _ = (3 / 2) * |z| := by
          rw [show (1 - (3 / 2 : ℝ) * z) - 1 = -(3 / 2) * z by ring, abs_mul, abs_neg,
            abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  have hleft : ∀ x ∈ Set.Icc (1 - (1 / 2 : ℝ)) 1, 1 ≤ benchSignChangeMap x := by
    intro x hx
    rw [benchSignChangeMap_def]
    exact le_trans (by linarith [hx.2] : (1 : ℝ) ≤ 1 - (3 / 2) * (x - 1)) (le_max_right 0 _)
  have hright : ∀ x ∈ Set.Icc (1 : ℝ) (1 + 1 / 2), benchSignChangeMap x ≤ 1 := by
    intro x hx
    rw [benchSignChangeMap_def]
    exact max_le zero_le_one (by linarith [hx.1])
  exact pbc_signChange_local_stab le_rfl hf hleft hright (by norm_num) (by norm_num)
    isBoundedIID_symBernoulliSeq remark_2pbc_ricker_k1.2 hγ

/-! #### 5. Genuine 2-Cycle Stabilization Witnesses (`toc_cycle_local_stab` and
`pbc_cycle_linear_local_stab`) -/

/-- Continuous nonnegative reflected map `max 0 (3 - x)` possessing both the fixed point `3 / 2`
and the genuine `2`-cycle `(1, 2)`. -/
def benchTentMap (x : ℝ) : ℝ :=
  max 0 (3 - x)

/-- Unfolding lemma for `benchTentMap`. -/
theorem benchTentMap_def (x : ℝ) : benchTentMap x = max 0 (3 - x) := by
  rw [benchTentMap]

/-- `benchTentMap` is continuous on `ℝ`. -/
theorem continuous_benchTentMap : Continuous benchTentMap := by
  unfold benchTentMap
  fun_prop

/-- `benchTentMap` is nonnegative everywhere on `ℝ`. -/
theorem benchTentMap_nonneg (x : ℝ) : 0 ≤ benchTentMap x :=
  le_max_left 0 _

/-- `benchTentMap` maps `1` to `2`. -/
@[simp]
theorem benchTentMap_one : benchTentMap 1 = 2 := by
  rw [benchTentMap_def]
  norm_num

/-- `benchTentMap` maps `2` to `1`. -/
@[simp]
theorem benchTentMap_two : benchTentMap 2 = 1 := by
  rw [benchTentMap_def]
  norm_num

/-- `3 / 2` is a positive fixed point of `benchTentMap`. -/
@[simp]
theorem benchTentMap_three_halves : benchTentMap (3 / 2) = 3 / 2 := by
  rw [benchTentMap_def]
  norm_num

/-- `benchTentMap` satisfies `CycleGlobalLip` on its genuine `2`-cycle `![1, 2]` with unit
constants `![1, 1]`. -/
theorem cycleGlobalLip_benchTentMap :
    CycleGlobalLip benchTentMap Nat.zero_lt_two ![(1 : ℝ), 2] ![(1 : ℝ), 1] := by
  rw [cycleGlobalLip_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [isCycle_def, Fin.forall_fin_two]
    simp [cyclePt_def]
  · rw [Fin.forall_fin_two]
    norm_num
  · rw [Fin.forall_fin_two]
    constructor <;> intro x
    · have hpt : cyclePt Nat.zero_lt_two ![(1 : ℝ), 2] ((0 : Fin 2).val + 1) = 2 := by
        simp [cyclePt_def]
      rw [hpt, Matrix.cons_val_zero, Matrix.cons_val_zero, one_mul]
      calc |benchTentMap x - 2|
          = |max 0 (3 - x) - max 0 (3 - 1)| := by rw [benchTentMap_def]; norm_num
        _ ≤ |(3 - x) - (3 - 1)| := abs_max_zero_sub_max_zero_le _ _
        _ = |x - 1| := by rw [show (3 - x) - (3 - 1) = -(x - 1) by ring, abs_neg]
    · have hpt : cyclePt Nat.zero_lt_two ![(1 : ℝ), 2] ((1 : Fin 2).val + 1) = 1 := by
        simp [cyclePt_def]
      rw [hpt, Matrix.cons_val_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val_fin_one, one_mul]
      calc |benchTentMap x - 1|
          = |max 0 (3 - x) - max 0 (3 - 2)| := by rw [benchTentMap_def]; norm_num
        _ ≤ |(3 - x) - (3 - 2)| := abs_max_zero_sub_max_zero_le _ _
        _ = |x - 2| := by rw [show (3 - x) - (3 - 2) = -(x - 2) by ring, abs_neg]

/-- `benchTentMap` satisfies `CycleLocalLip` on `![1, 2]` with radius `1 / 2` and constants
`![1, 1]`. -/
theorem cycleLocalLip_benchTentMap :
    CycleLocalLip benchTentMap Nat.zero_lt_two ![(1 : ℝ), 2] (1 / 2) ![(1 : ℝ), 1] :=
  cycleGlobalLip_benchTentMap.toCycleLocalLip (by norm_num)

private lemma cycleLipConst_ones_two : cycleLipConst ![(1 : ℝ), 1] = 1 := by
  rw [cycleLipConst_def, Fin.prod_univ_two]
  norm_num

/-- Pulsed stochastic TOC (`m = 2`, `d = 2`, `α = 3 / 4`, `l = 1 / 8`, `symBernoulliSeq`) locally
stabilizes both phases of the genuine `2`-cycle `![1, 2]` of `benchTentMap`. -/
theorem benchTent_toc_cycle_local_stab {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ δ₀ > 0, ∃ Ω_γ, MeasurableSet Ω_γ ∧
      1 - γ < symBernoulliProdMeasure.real Ω_γ ∧
      ∀ x, IsTocCycleSol benchTentMap (![(1 : ℝ), 2] 0) 2 2 (3 / 4) (1 / 8)
          symBernoulliSeq x →
        (∀ ω, |x 0 ω - ![(1 : ℝ), 2] 0| ≤ δ₀) →
        ∀ ω ∈ Ω_γ, ∀ j < 2,
          Tendsto (fun n ↦ x (n * 2 + j) ω) atTop
            (𝓝 (cyclePt Nat.zero_lt_two ![(1 : ℝ), 2] j)) := by
  have hae_nz : ∀ᵐ ω ∂symBernoulliProdMeasure,
      1 - (3 / 4 : ℝ) - (1 / 8) * symBernoulliSeq 1 ω ≠ 0 :=
    Eventually.of_forall (sub_mul_symBernoulliSeq_ne_zero 1 (by norm_num) (by norm_num))
  have hint := integrable_log_sub_mul_symBernoulliSeq 1 (3 / 4) (1 / 8)
  have hlog : -(∫ ω, Real.log |1 - (3 / 4 : ℝ) - (1 / 8) * symBernoulliSeq 1 ω|
      ∂symBernoulliProdMeasure) > (2 : ℝ) * Real.log (cycleLipConst ![(1 : ℝ), 1]) := by
    rw [integral_log_sub_mul_symBernoulliSeq 1 (by norm_num) (by norm_num), cycleLipConst_ones_two,
      Real.log_one, mul_zero]
    have hneg : Real.log |(1 - (3 / 4 : ℝ)) ^ 2 - (1 / 8) ^ 2| < 0 :=
      Real.log_neg (by norm_num) (by norm_num)
    linarith
  exact toc_cycle_local_stab (by omega : 1 ≤ 2) cycleLocalLip_benchTentMap
    isBoundedIID_symBernoulliSeq hae_nz hint hlog hγ

/-- The genuine unstable `2`-cycle `!((5 - √5) / 8), ((5 + √5) / 8)` of the chaotic logistic map
`logisticMap 4`. -/
noncomputable def logisticFourCycle : Fin 2 → ℝ :=
  ![(5 - Real.sqrt 5) / 8, (5 + Real.sqrt 5) / 8]

/-- Unfolding lemma for `logisticFourCycle`. -/
theorem logisticFourCycle_def :
    logisticFourCycle = ![(5 - Real.sqrt 5) / 8, (5 + Real.sqrt 5) / 8] := by
  rw [logisticFourCycle]

/-- Both points of `logisticFourCycle` are strictly positive and distinct, and form a `2`-cycle of
`logisticMap 4`. -/
theorem isCycle_logisticFourCycle :
    0 < logisticFourCycle 0 ∧ 0 < logisticFourCycle 1 ∧
      logisticFourCycle 0 ≠ logisticFourCycle 1 ∧
      IsCycle (logisticMap 4) Nat.zero_lt_two logisticFourCycle := by
  have hsqrt_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt 5 < 5 := by
    have h1 : Real.sqrt 5 < Real.sqrt (5 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)] at h1
  have hcyc := logisticMap_twoCycle (by norm_num : (3 : ℝ) < 4)
  dsimp only at hcyc
  have hs5 : Real.sqrt ((4 - 3 : ℝ) * (4 + 1)) = Real.sqrt 5 := by norm_num
  have h0 : logisticFourCycle 0 = (4 + 1 - Real.sqrt ((4 - 3 : ℝ) * (4 + 1))) / (2 * 4) := by
    rw [logisticFourCycle_def, hs5]; norm_num
  have h1 : logisticFourCycle 1 = (4 + 1 + Real.sqrt ((4 - 3 : ℝ) * (4 + 1))) / (2 * 4) := by
    rw [logisticFourCycle_def, hs5]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [logisticFourCycle_def, Matrix.cons_val_zero]; linarith
  · rw [logisticFourCycle_def, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
  · rw [h0, h1]; exact hcyc.2.2
  · rw [isCycle_def, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · have hpt : cyclePt Nat.zero_lt_two logisticFourCycle ((0 : Fin 2).val + 1) =
          logisticFourCycle 1 := by
        rw [cyclePt_def]
        rfl
      rw [hpt, h0, h1]
      exact hcyc.1
    · have hpt : cyclePt Nat.zero_lt_two logisticFourCycle ((1 : Fin 2).val + 1) =
          logisticFourCycle 0 := by
        rw [cyclePt_def]
        rfl
      rw [hpt, h0, h1]
      exact hcyc.2.1

/-- Explicit first-order cycle expansion `CycleLinearExp` for `logisticMap 4` around
`logisticFourCycle`, with composite cycle multiplier `cycleDerivProd = -4`. -/
theorem cycleLinearExp_logisticFourCycle :
    let A : Fin 2 → ℝ := fun i ↦ 4 * (1 - 2 * logisticFourCycle i)
    cycleDerivProd A = -4 ∧
      CycleLinearExp (logisticMap 4) Nat.zero_lt_two logisticFourCycle 1 A
        (fun i x ↦ -4 * (x - logisticFourCycle i) ^ 2) (fun _ t ↦ 4 * |t|) := by
  intro A
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hprod : cycleDerivProd A = -4 := by
    rw [cycleDerivProd_def, Fin.prod_univ_two]
    dsimp only [A]
    rw [logisticFourCycle_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [hsq]
  refine ⟨hprod, ?_⟩
  rw [cycleLinearExp_def]
  refine ⟨zero_lt_one, isCycle_logisticFourCycle.2.2.2, fun _ t ↦ by positivity, ?_, ?_⟩
  · intro _
    have hcont : Continuous (fun t : ℝ ↦ 4 * |t|) := continuous_const.mul continuous_abs
    exact (hcont.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  · intro i x _
    have hci := isCycle_def.mp isCycle_logisticFourCycle.2.2.2 i
    refine ⟨?_, ?_⟩
    · rw [← hci, logisticMap_def, logisticMap_def]
      dsimp only [A]
      ring
    · rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow, abs_abs]
      exact le_of_eq (by ring)

/-- Pulsed stochastic PBC (`m = 1`, `d = 2`, `α = 1 / 2`, `l = 1 / 4`, `symBernoulliSeq`) locally
stabilizes both phases of the unstable `2`-cycle `logisticFourCycle` of `logisticMap 4`
(`A(2) = -4`), even though deterministic PBC at `α = 1 / 2` (`l = 0`) has multiplier `-3 / 2` of
magnitude strictly exceeding `1`. -/
theorem logisticFour_pbc_cycle_local_stab {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    |(1 - (1 / 2 : ℝ)) * (-4) + 1 / 2| > 1 ∧
      ∃ δ₀ > 0, ∃ Ω_γ, MeasurableSet Ω_γ ∧
        1 - γ < symBernoulliProdMeasure.real Ω_γ ∧
        ∀ x, IsPbcCycleSol (logisticMap 4) 1 2 (1 / 2) (1 / 4) symBernoulliSeq x →
          (∀ ω, |x 0 ω - logisticFourCycle 0| ≤ δ₀) →
          ∀ ω ∈ Ω_γ, ∀ j < 2,
            Tendsto (fun n ↦ x (n * 2 + j) ω) atTop
              (𝓝 (cyclePt Nat.zero_lt_two logisticFourCycle j)) := by
  refine ⟨by norm_num, ?_⟩
  obtain ⟨hprod, hf⟩ := cycleLinearExp_logisticFourCycle
  have hAm : (cycleDerivProd (fun i ↦ 4 * (1 - 2 * logisticFourCycle i))) ^ 1 = -4 := by
    rw [pow_one, hprod]
  have hnonzero : ∀ᵐ ω ∂symBernoulliProdMeasure,
      (1 - (1 / 2 : ℝ)) * (cycleDerivProd (fun i ↦ 4 * (1 - 2 * logisticFourCycle i))) ^ 1 +
        1 / 2 + (1 - (cycleDerivProd (fun i ↦ 4 * (1 - 2 * logisticFourCycle i))) ^ 1) *
          (1 / 4) * symBernoulliSeq 1 ω ≠ 0 := by
    rw [hAm]
    exact Eventually.of_forall (affine_symBernoulliSeq_ne_zero 1 (by norm_num) (by norm_num))
  have hint : Integrable (fun ω ↦ Real.log
      |(1 - (1 / 2 : ℝ)) * (cycleDerivProd (fun i ↦ 4 * (1 - 2 * logisticFourCycle i))) ^ 1 +
        1 / 2 + (1 - (cycleDerivProd (fun i ↦ 4 * (1 - 2 * logisticFourCycle i))) ^ 1) *
          (1 / 4) * symBernoulliSeq 1 ω|) symBernoulliProdMeasure := by
    rw [hAm]
    exact integrable_log_add_mul_symBernoulliSeq 1
      ((1 - (1 / 2 : ℝ)) * (-4) + 1 / 2) ((1 - (-4 : ℝ)) * (1 / 4))
  have hlog : -(∫ ω, Real.log
      |(1 - (1 / 2 : ℝ)) * (cycleDerivProd (fun i ↦ 4 * (1 - 2 * logisticFourCycle i))) ^ 1 +
        1 / 2 + (1 - (cycleDerivProd (fun i ↦ 4 * (1 - 2 * logisticFourCycle i))) ^ 1) *
          (1 / 4) * symBernoulliSeq 1 ω| ∂symBernoulliProdMeasure) > 0 := by
    rw [hAm, integral_log_abs_symBernoulliSeq 1 (by norm_num) (by norm_num)]
    have hneg : Real.log |((1 - (1 / 2 : ℝ)) * (-4) + 1 / 2) ^ 2 -
        ((1 - (-4 : ℝ)) * (1 / 4)) ^ 2| < 0 :=
      Real.log_neg (by norm_num) (by norm_num)
    linarith
  exact pbc_cycle_linear_local_stab le_rfl Nat.zero_lt_two hf isBoundedIID_symBernoulliSeq
    hnonzero hint hlog hγ

/-! ### Part B: Counterexamples for Formalization Notes -/

/-! #### 1. Counterexample to the Literal `= 0` Limit in Point-Equilibrium TOC (Theorem II.11) -/

/-- Under all standing and local assumptions of point-equilibrium pulsed stochastic TOC
(`Continuous benchExpandMap`, `benchExpandMap ≥ 0`, `K = 1 > 0`, `benchExpandMap 1 = 1`, `k = 1`,
`α = 0 ∈ [0, 1)`, `l = 19 / 20 > 0`, `LocalLipAtZero` with `u₀ = 1 / 2` and `L = 2`,
`IsBoundedIID symBernoulliProdMeasure symBernoulliSeq`, nonvanishing and integrability of the log
modulus, and the strict logarithmic stabilization condition), the literal conclusion
`Tendsto (fun n ↦ x n ω) atTop (𝓝 0)` on an event of probability `> 1 - γ` (`γ = 1 / 2`) is
false, witnessed by the positive constant equilibrium trajectory `x n ω = 1`. -/
theorem counterexample_toc_point_limit_zero :
    Continuous benchExpandMap ∧
      (∀ x, 0 ≤ benchExpandMap x) ∧
      (0 : ℝ) < 1 ∧ benchExpandMap 1 = 1 ∧
      1 ≤ (1 : ℕ) ∧ (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧ (0 : ℝ) < 19 / 20 ∧
      LocalLipAtZero (fun z ↦ benchExpandMap (z + 1) - 1) (1 / 2) 2 ∧
      IsBoundedIID symBernoulliProdMeasure symBernoulliSeq ∧
      (∀ᵐ ω ∂symBernoulliProdMeasure, 1 - (0 : ℝ) - (19 / 20) * symBernoulliSeq 1 ω ≠ 0) ∧
      Integrable (fun ω ↦ Real.log |1 - (0 : ℝ) - (19 / 20) * symBernoulliSeq 1 ω|)
        symBernoulliProdMeasure ∧
      -(∫ ω, Real.log |1 - (0 : ℝ) - (19 / 20) * symBernoulliSeq 1 ω|
          ∂symBernoulliProdMeasure) > ((1 : ℕ) : ℝ) * Real.log 2 ∧
      (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      ¬ (∃ δ₀ > 0, ∃ Ω_γ, MeasurableSet Ω_γ ∧
          1 - (1 / 2 : ℝ) < symBernoulliProdMeasure.real Ω_γ ∧
          ∀ x, IsTocPointSol benchExpandMap 1 1 0 (19 / 20) symBernoulliSeq x →
            (∀ ω, 0 < x 0 ω) →
            (∀ ω, |x 0 ω - 1| ≤ δ₀) →
            ∀ ω ∈ Ω_γ, Tendsto (fun n ↦ x n ω) atTop (𝓝 0)) := by
  have hae_nz : ∀ᵐ ω ∂symBernoulliProdMeasure,
      1 - (0 : ℝ) - (19 / 20) * symBernoulliSeq 1 ω ≠ 0 :=
    Eventually.of_forall (sub_mul_symBernoulliSeq_ne_zero 1 (by norm_num) (by norm_num))
  have hint := integrable_log_sub_mul_symBernoulliSeq 1 0 (19 / 20)
  have hlog : -(∫ ω, Real.log |1 - (0 : ℝ) - (19 / 20) * symBernoulliSeq 1 ω|
      ∂symBernoulliProdMeasure) > ((1 : ℕ) : ℝ) * Real.log 2 := by
    rw [integral_log_sub_mul_symBernoulliSeq 1 (by norm_num) (by norm_num)]
    exact toc_bernoulli_cond_of_sq_mem_Ioo (by norm_num) (by norm_num) (by norm_num)
  refine ⟨continuous_benchExpandMap, benchExpandMap_nonneg, zero_lt_one, benchExpandMap_one,
    le_rfl, ⟨le_rfl, zero_lt_one⟩, by norm_num, localLipAtZero_benchExpandMap,
    isBoundedIID_symBernoulliSeq, hae_nz, hint, hlog, ⟨by norm_num, by norm_num⟩, ?_⟩
  rintro ⟨δ₀, hδ₀, Ω_γ, -, hprob, hconv⟩
  obtain ⟨ω₀, hω₀⟩ :=
    nonempty_of_measureReal_pos (by linarith : 0 < symBernoulliProdMeasure.real Ω_γ)
  let x : ℕ → (ℕ → Bool) → ℝ := fun _ _ ↦ 1
  have hx : IsTocPointSol benchExpandMap 1 1 0 (19 / 20) symBernoulliSeq x := by
    rw [isTocPointSol_def]
    intro n ω
    simp only [x, Nat.one_dvd, ↓reduceIte, benchExpandMap_one]
    ring
  have ht0 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
    hconv x hx (fun _ ↦ zero_lt_one) (fun _ ↦ by simp [x, hδ₀.le]) ω₀ hω₀
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique ht0 tendsto_const_nhds
  norm_num at h01

/-! #### 2. Counterexample to the Literal `= 0` Limit in Point-Equilibrium PBC (Theorem II.16) -/

/-- Under all standing and local assumptions of linear-expansion pulsed stochastic PBC on the
Maynard Smith map (`maynardSmithMap`, `K = 2 > 0`, `A = 7 / 3`, `k = 1`, `α = 4 / 5`, `l = 6 / 5`,
`symBernoulliSeq`, `γ = 1 / 2`), the literal conclusion `Tendsto (fun n ↦ x n ω) atTop (𝓝 0)` is
false, witnessed by the positive constant equilibrium trajectory `x n ω = 2`. -/
theorem counterexample_pbc_point_limit_zero :
    Continuous maynardSmithMap ∧
      (∀ x, 0 ≤ x → 0 ≤ maynardSmithMap x) ∧
      (0 : ℝ) < 2 ∧ maynardSmithMap 2 = 2 ∧
      HasDerivAt maynardSmithMap (7 / 3) 2 ∧
      (∃ u₀ φ ψ,
        CycleLinearExp maynardSmithMap Nat.zero_lt_one (fun _ ↦ 2) u₀ (fun _ ↦ 7 / 3) φ ψ) ∧
      1 ≤ (1 : ℕ) ∧ (4 / 5 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧ (0 : ℝ) < 6 / 5 ∧
      IsBoundedIID symBernoulliProdMeasure symBernoulliSeq ∧
      (∀ᵐ ω ∂symBernoulliProdMeasure,
        (1 - (4 / 5 : ℝ)) * (7 / 3) + 4 / 5 +
          (1 - (7 / 3 : ℝ)) * (6 / 5) * symBernoulliSeq 1 ω ≠ 0) ∧
      Integrable (fun ω ↦ Real.log |(1 - (4 / 5 : ℝ)) * (7 / 3) + 4 / 5 +
        (1 - (7 / 3 : ℝ)) * (6 / 5) * symBernoulliSeq 1 ω|) symBernoulliProdMeasure ∧
      -(∫ ω, Real.log |(1 - (4 / 5 : ℝ)) * (7 / 3) + 4 / 5 +
          (1 - (7 / 3 : ℝ)) * (6 / 5) * symBernoulliSeq 1 ω| ∂symBernoulliProdMeasure) >
        (((1 : ℕ) : ℝ) - 1) * Real.log |(7 / 3 : ℝ)| ∧
      (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      ¬ (∃ δ₀ > 0, ∃ Ω_γ, MeasurableSet Ω_γ ∧
          1 - (1 / 2 : ℝ) < symBernoulliProdMeasure.real Ω_γ ∧
          ∀ x, IsPbcPointSol maynardSmithMap 1 (4 / 5) (6 / 5) symBernoulliSeq x →
            (∀ ω, 0 < x 0 ω) →
            (∀ ω, |x 0 ω - 2| ≤ δ₀) →
            ∀ ω ∈ Ω_γ, Tendsto (fun n ↦ x n ω) atTop (𝓝 0)) := by
  have hcont : Continuous maynardSmithMap := by
    rw [funext maynardSmithMap_def]
    exact (continuous_const.mul continuous_id).div
      (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
      fun x ↦ by positivity
  have hnonneg : ∀ x, 0 ≤ x → 0 ≤ maynardSmithMap x := fun x hx ↦ by
    rw [maynardSmithMap_def]
    positivity
  have hnonzero : ∀ᵐ ω ∂symBernoulliProdMeasure,
      (1 - (4 / 5 : ℝ)) * (7 / 3) + 4 / 5 +
        (1 - (7 / 3 : ℝ)) * (6 / 5) * symBernoulliSeq 1 ω ≠ 0 :=
    Eventually.of_forall (affine_symBernoulliSeq_ne_zero 1 (by norm_num) (by norm_num))
  have hint := integrable_log_add_mul_symBernoulliSeq 1
    ((1 - (4 / 5 : ℝ)) * (7 / 3) + 4 / 5) ((1 - (7 / 3 : ℝ)) * (6 / 5))
  have hlog : -(∫ ω, Real.log |(1 - (4 / 5 : ℝ)) * (7 / 3) + 4 / 5 +
      (1 - (7 / 3 : ℝ)) * (6 / 5) * symBernoulliSeq 1 ω| ∂symBernoulliProdMeasure) >
        (((1 : ℕ) : ℝ) - 1) * Real.log |(7 / 3 : ℝ)| := by
    rw [integral_log_abs_symBernoulliSeq 1 (by norm_num) (by norm_num), mul_pow]
    exact pbc_bernoulli_cond_of_sq_mem_Ioo (by norm_num)
      maynardSmith_bernoulli_stab_param.1 maynardSmith_bernoulli_stab_param.2 (by norm_num)
  refine ⟨hcont, hnonneg, two_pos, maynardSmithMap_two, hasDerivAt_maynardSmithMap_two,
    cycleLinearExp_one_of_hasDerivAt maynardSmithMap_two hasDerivAt_maynardSmithMap_two,
    le_rfl, ⟨by norm_num, by norm_num⟩, by norm_num, isBoundedIID_symBernoulliSeq,
    hnonzero, hint, hlog, ⟨by norm_num, by norm_num⟩, ?_⟩
  rintro ⟨δ₀, hδ₀, Ω_γ, -, hprob, hconv⟩
  obtain ⟨ω₀, hω₀⟩ :=
    nonempty_of_measureReal_pos (by linarith : 0 < symBernoulliProdMeasure.real Ω_γ)
  let x : ℕ → (ℕ → Bool) → ℝ := fun _ _ ↦ 2
  have hx : IsPbcPointSol maynardSmithMap 1 (4 / 5) (6 / 5) symBernoulliSeq x := by
    rw [isPbcPointSol_def]
    intro n ω
    simp only [x, Nat.one_dvd, ↓reduceIte, maynardSmithMap_two]
    ring
  have ht0 : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (𝓝 0) :=
    hconv x hx (fun _ ↦ two_pos) (fun _ ↦ by simp [x, hδ₀.le]) ω₀ hω₀
  have h02 : (0 : ℝ) = 2 := tendsto_nhds_unique ht0 tendsto_const_nhds
  norm_num at h02

/-- Companion counterexample to the literal `= 0` limit in point-equilibrium PBC using the globally
nonnegative extension `fun t ↦ max 0 (maynardSmithMap t) : ℝ → [0, ∞)` at `K = 2`. -/
theorem counterexample_pbc_point_limit_zero_nonneg :
    let f : ℝ → ℝ := fun t ↦ max 0 (maynardSmithMap t)
    Continuous f ∧ (∀ t, 0 ≤ f t) ∧ (0 : ℝ) < 2 ∧ f 2 = 2 ∧
      HasDerivAt f (7 / 3) 2 ∧
      (∃ u₀ φ ψ, CycleLinearExp f Nat.zero_lt_one (fun _ ↦ 2) u₀ (fun _ ↦ 7 / 3) φ ψ) ∧
      ¬ (∃ δ₀ > 0, ∃ Ω_γ, MeasurableSet Ω_γ ∧
          1 - (1 / 2 : ℝ) < symBernoulliProdMeasure.real Ω_γ ∧
          ∀ x, IsPbcPointSol f 1 (4 / 5) (6 / 5) symBernoulliSeq x →
            (∀ ω, 0 < x 0 ω) →
            (∀ ω, |x 0 ω - 2| ≤ δ₀) →
            ∀ ω ∈ Ω_γ, Tendsto (fun n ↦ x n ω) atTop (𝓝 0)) := by
  intro f
  obtain ⟨hcont_ms, hnn_ms, -, -, hderiv_ms, -, -, -, -, -, -, -, -, -, _⟩ :=
    counterexample_pbc_point_limit_zero
  have hf_cont : Continuous f := continuous_const.max hcont_ms
  have hf_two : f 2 = 2 := by
    dsimp only [f]
    rw [maynardSmithMap_two]
    norm_num
  have hf_eq_nhds : f =ᶠ[𝓝 2] maynardSmithMap := by
    filter_upwards [lt_mem_nhds two_pos] with t ht
    dsimp only [f]
    exact max_eq_right (hnn_ms t ht.le)
  have hf_deriv : HasDerivAt f (7 / 3) 2 := hderiv_ms.congr_of_eventuallyEq hf_eq_nhds
  refine ⟨hf_cont, fun _ ↦ le_max_left 0 _, two_pos, hf_two, hf_deriv,
    cycleLinearExp_one_of_hasDerivAt hf_two hf_deriv, ?_⟩
  rintro ⟨δ₀, hδ₀, Ω_γ, -, hprob, hconv⟩
  obtain ⟨ω₀, hω₀⟩ :=
    nonempty_of_measureReal_pos (by linarith : 0 < symBernoulliProdMeasure.real Ω_γ)
  let x : ℕ → (ℕ → Bool) → ℝ := fun _ _ ↦ 2
  have hx : IsPbcPointSol f 1 (4 / 5) (6 / 5) symBernoulliSeq x := by
    rw [isPbcPointSol_def]
    intro n ω
    simp only [x, Nat.one_dvd, ↓reduceIte, hf_two]
    ring
  have ht0 : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (𝓝 0) :=
    hconv x hx (fun _ ↦ two_pos) (fun _ ↦ by simp [x, hδ₀.le]) ω₀ hω₀
  have h02 : (0 : ℝ) = 2 := tendsto_nhds_unique ht0 tendsto_const_nhds
  norm_num at h02

/-! #### 3. Counterexample to the Literal `|1 - α + l|^{m - 1}` Factor in Cycle TOC
(Lemma II.13) -/

private lemma tocCycleSol_benchTent_block_step (x₀ : (ℕ → Bool) → ℝ) (ω : ℕ → Bool) (s : ℕ)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hs : tocCycleSol benchTentMap 1 2 2 (3 / 4) (1 / 8) symBernoulliSeq x₀ (s * 4) ω = 1 + y) :
    tocCycleSol benchTentMap 1 2 2 (3 / 4) (1 / 8) symBernoulliSeq x₀ (s * 4 + 2) ω = 1 + y ∧
      ∃ y' ∈ Set.Icc (0 : ℝ) y,
        tocCycleSol benchTentMap 1 2 2 (3 / 4) (1 / 8) symBernoulliSeq x₀ ((s + 1) * 4) ω =
          1 + y' := by
  let x := tocCycleSol benchTentMap 1 2 2 (3 / 4) (1 / 8) symBernoulliSeq x₀
  have hsol : IsTocCycleSol benchTentMap 1 2 2 (3 / 4) (1 / 8) symBernoulliSeq x :=
    isTocCycleSol_tocCycleSol benchTentMap 1 2 2 (3 / 4) (1 / 8) symBernoulliSeq x₀
  have hs' : x (s * 4) ω = 1 + y := hs
  have h1 : x (s * 4 + 1) ω = 2 - y := by
    have hstep := hsol.step_not_dvd (n := s * 4) (by omega) ω
    rw [hstep, hs', benchTentMap_def, show 3 - (1 + y) = 2 - y by ring,
      max_eq_right (by linarith : 0 ≤ 2 - y)]
  have h2 : x (s * 4 + 2) ω = 1 + y := by
    have hstep := hsol.step_not_dvd (n := s * 4 + 1) (by omega) ω
    rw [show s * 4 + 2 = s * 4 + 1 + 1 by omega, hstep, h1, benchTentMap_def,
      show 3 - (2 - y) = 1 + y by ring, max_eq_right (by linarith : 0 ≤ 1 + y)]
  have h3 : x (s * 4 + 3) ω = 2 - y := by
    have hstep := hsol.step_not_dvd (n := s * 4 + 2) (by omega) ω
    rw [show s * 4 + 3 = s * 4 + 2 + 1 by omega, hstep, h2, benchTentMap_def,
      show 3 - (1 + y) = 2 - y by ring, max_eq_right (by linarith : 0 ≤ 2 - y)]
  have h4 : x ((s + 1) * 4) ω =
      1 + (1 - (3 / 4 : ℝ) - (1 / 8) * symBernoulliSeq ((s + 1) * 4) ω) * y := by
    have hdvd : (2 * 2) ∣ s * 4 + 3 + 1 := ⟨s + 1, by omega⟩
    have hstep := hsol.step_dvd (n := s * 4 + 3) hdvd ω
    have heq : (s + 1) * 4 = s * 4 + 3 + 1 := by omega
    have hf3 : benchTentMap (2 - y) = 1 + y := by
      rw [benchTentMap_def, show 3 - (2 - y) = 1 + y by ring,
        max_eq_right (by linarith : 0 ≤ 1 + y)]
    rw [heq, hstep, h3, hf3]
    ring
  refine ⟨h2, (1 - (3 / 4 : ℝ) - (1 / 8) * symBernoulliSeq ((s + 1) * 4) ω) * y, ?_, h4⟩
  rcases abs_le.mp (symBernoulliSeq_abs_le_one ((s + 1) * 4) ω) with ⟨hv1, hv2⟩
  have hc0 : 0 ≤ 1 - (3 / 4 : ℝ) - (1 / 8) * symBernoulliSeq ((s + 1) * 4) ω := by linarith
  have hc1 : 1 - (3 / 4 : ℝ) - (1 / 8) * symBernoulliSeq ((s + 1) * 4) ω ≤ 1 := by linarith
  exact ⟨mul_nonneg hc0 hy0, mul_le_of_le_one_left hy0 hc1⟩

/-- Under all standing and local assumptions of cycle TOC (`Continuous benchTentMap`,
`benchTentMap ≥ 0`, genuine positive `2`-cycle `K = ![1, 2]`, `u₀ = 1 / 2`, `L = ![1, 1]`,
`m = 2`, `d = 2`, `α = 3 / 4`, `l = 1 / 8`, `IsBoundedIID symBernoulliProdMeasure symBernoulliSeq`,
nonvanishing and integrability of the log modulus, and the strict logarithmic cycle stabilization
condition), the literal intermediate-phase bound with the extra factor `|1 - α + l| ^ (m - 1)` fails
at `q = 1`, `j = 0` (`3 / 8 < 1`). -/
theorem counterexample_tocCycle_between_bound_factor :
    Continuous benchTentMap ∧
      (∀ x, 0 ≤ benchTentMap x) ∧
      (∀ i : Fin 2, 0 < (![(1 : ℝ), 2] i)) ∧
      (![(1 : ℝ), 2] 0 ≠ ![(1 : ℝ), 2] 1) ∧
      CycleLocalLip benchTentMap Nat.zero_lt_two ![(1 : ℝ), 2] (1 / 2) ![(1 : ℝ), 1] ∧
      IsBoundedIID symBernoulliProdMeasure symBernoulliSeq ∧
      (3 / 4 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧ (0 : ℝ) < 1 / 8 ∧
      (∀ᵐ ω ∂symBernoulliProdMeasure, 1 - (3 / 4 : ℝ) - (1 / 8) * symBernoulliSeq 1 ω ≠ 0) ∧
      Integrable (fun ω ↦ Real.log |1 - (3 / 4 : ℝ) - (1 / 8) * symBernoulliSeq 1 ω|)
        symBernoulliProdMeasure ∧
      -(∫ ω, Real.log |1 - (3 / 4 : ℝ) - (1 / 8) * symBernoulliSeq 1 ω|
          ∂symBernoulliProdMeasure) > (2 : ℝ) * Real.log (cycleLipConst ![(1 : ℝ), 1]) ∧
      (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      ¬ (∃ δ₀ > 0, ∃ Ω_γ, MeasurableSet Ω_γ ∧
          1 - (1 / 2 : ℝ) < symBernoulliProdMeasure.real Ω_γ ∧
          ∀ x, IsTocCycleSol benchTentMap (![(1 : ℝ), 2] 0) 2 2 (3 / 4) (1 / 8)
              symBernoulliSeq x →
            (∀ ω, 0 < x 0 ω) →
            (∀ ω, |x 0 ω - ![(1 : ℝ), 2] 0| ≤ δ₀) →
            ∀ ω ∈ Ω_γ, ∀ s₀ : ℕ,
              (∀ s ≥ s₀,
                |x (s * (2 * 2)) ω - ![(1 : ℝ), 2] 0| <
                  (1 / 2) * (cycleLipConst ![(1 : ℝ), 1]) ^ (-(2 : ℤ)) *
                    |1 - (3 / 4 : ℝ) + 1 / 8| ^ (-(((2 - 1 : ℕ) : ℤ)))) →
              ∀ s ≥ s₀, ∀ q < 2, ∀ j (hj : j < 2),
                |x (s * (2 * 2) + (q * 2 + j)) ω - (![(1 : ℝ), 2] ⟨j, hj⟩)| ≤
                  |1 - (3 / 4 : ℝ) + 1 / 8| ^ (2 - 1) *
                    (cycleLipConst ![(1 : ℝ), 1]) ^ 2 *
                    |x (s * (2 * 2)) ω - ![(1 : ℝ), 2] 0|) := by
  have hKpos : ∀ i : Fin 2, 0 < (![(1 : ℝ), 2] i) := by
    rw [Fin.forall_fin_two]; norm_num
  have hae_nz : ∀ᵐ ω ∂symBernoulliProdMeasure,
      1 - (3 / 4 : ℝ) - (1 / 8) * symBernoulliSeq 1 ω ≠ 0 :=
    Eventually.of_forall (sub_mul_symBernoulliSeq_ne_zero 1 (by norm_num) (by norm_num))
  have hint := integrable_log_sub_mul_symBernoulliSeq 1 (3 / 4) (1 / 8)
  have hlog : -(∫ ω, Real.log |1 - (3 / 4 : ℝ) - (1 / 8) * symBernoulliSeq 1 ω|
      ∂symBernoulliProdMeasure) > (2 : ℝ) * Real.log (cycleLipConst ![(1 : ℝ), 1]) := by
    rw [integral_log_sub_mul_symBernoulliSeq 1 (by norm_num) (by norm_num), cycleLipConst_ones_two,
      Real.log_one, mul_zero]
    have hneg : Real.log |(1 - (3 / 4 : ℝ)) ^ 2 - (1 / 8) ^ 2| < 0 :=
      Real.log_neg (by norm_num) (by norm_num)
    linarith
  refine ⟨continuous_benchTentMap, benchTentMap_nonneg, hKpos, by norm_num,
    cycleLocalLip_benchTentMap, isBoundedIID_symBernoulliSeq, ⟨by norm_num, by norm_num⟩,
    by norm_num, hae_nz, hint, hlog, ⟨by norm_num, by norm_num⟩, ?_⟩
  rintro ⟨δ₀, hδ₀, Ω_γ, -, hprob, hlem⟩
  obtain ⟨ω₀, hω₀⟩ :=
    nonempty_of_measureReal_pos (by linarith : 0 < symBernoulliProdMeasure.real Ω_γ)
  let η : ℝ := min (δ₀ / 2) (1 / 8)
  have hη_pos : 0 < η := lt_min (half_pos hδ₀) (by norm_num)
  have hη_le_δ₀ : η ≤ δ₀ := (min_le_left _ _).trans (half_lt_self hδ₀).le
  have hη_le_eighth : η ≤ 1 / 8 := min_le_right _ _
  let x₀ : (ℕ → Bool) → ℝ := fun _ ↦ 1 + η
  let x := tocCycleSol benchTentMap 1 2 2 (3 / 4) (1 / 8) symBernoulliSeq x₀
  have hx : IsTocCycleSol benchTentMap (![(1 : ℝ), 2] 0) 2 2 (3 / 4) (1 / 8) symBernoulliSeq x := by
    simpa only [Matrix.cons_val_zero] using
      isTocCycleSol_tocCycleSol benchTentMap 1 2 2 (3 / 4) (1 / 8) symBernoulliSeq x₀
  have hx0_pos : ∀ ω, 0 < x 0 ω := fun ω ↦ by
    dsimp only [x, x₀]; rw [tocCycleSol_zero]; linarith
  have hx0_rad : ∀ ω, |x 0 ω - ![(1 : ℝ), 2] 0| ≤ δ₀ := fun ω ↦ by
    dsimp only [x, x₀]
    rw [tocCycleSol_zero, Matrix.cons_val_zero, add_sub_cancel_left, abs_of_pos hη_pos]
    exact hη_le_δ₀
  have hinv : ∀ s : ℕ, ∃ y ∈ Set.Icc (0 : ℝ) η, x (s * 4) ω₀ = 1 + y := by
    intro s
    induction s with
    | zero =>
      refine ⟨η, ⟨hη_pos.le, le_rfl⟩, ?_⟩
      dsimp only [x, x₀]
      simp
    | succ s ih =>
      rcases ih with ⟨y, ⟨hy0, hyη⟩, hys⟩
      obtain ⟨-, y', ⟨hy'0, hy'y⟩, hy's⟩ :=
        tocCycleSol_benchTent_block_step x₀ ω₀ s hy0 (hyη.trans (by linarith)) hys
      exact ⟨y', ⟨hy'0, hy'y.trans hyη⟩, hy's⟩
  have hsmall : ∀ s ≥ 0,
      |x (s * (2 * 2)) ω₀ - ![(1 : ℝ), 2] 0| <
        (1 / 2) * (cycleLipConst ![(1 : ℝ), 1]) ^ (-(2 : ℤ)) *
          |1 - (3 / 4 : ℝ) + 1 / 8| ^ (-(((2 - 1 : ℕ) : ℤ))) := by
    intro s _
    rcases hinv s with ⟨y, ⟨hy0, hyη⟩, hys⟩
    rw [show s * (2 * 2) = s * 4 by ring, hys, Matrix.cons_val_zero, add_sub_cancel_left,
      abs_of_nonneg hy0, cycleLipConst_ones_two]
    have hrhs : (1 / 2 : ℝ) * (1 : ℝ) ^ (-(2 : ℤ)) *
        |1 - (3 / 4 : ℝ) + 1 / 8| ^ (-(((2 - 1 : ℕ) : ℤ))) = 4 / 3 := by
      norm_num
    rw [hrhs]
    linarith
  have hbad := hlem x hx hx0_pos hx0_rad ω₀ hω₀ 0 hsmall 0 le_rfl 1 (by omega) 0 Nat.zero_lt_two
  have hx2 : x 2 ω₀ = 1 + η :=
    (tocCycleSol_benchTent_block_step x₀ ω₀ 0 hη_pos.le (by linarith)
      (by dsimp only [x, x₀]; simp)).1
  have hx0_val : x 0 ω₀ = 1 + η := by dsimp only [x, x₀]; simp
  simp only [zero_mul, zero_add, one_mul, show (⟨0, Nat.zero_lt_two⟩ : Fin 2) = 0 from rfl,
    Matrix.cons_val_zero, cycleLipConst_ones_two] at hbad
  rw [hx2, hx0_val, add_sub_cancel_left, abs_of_pos hη_pos] at hbad
  have hcoef : |1 - (3 / 4 : ℝ) + 1 / 8| ^ (2 - 1) * (1 : ℝ) ^ 2 = 3 / 8 := by norm_num
  rw [hcoef] at hbad
  linarith

end Papers.«arxiv_2012_11086»
