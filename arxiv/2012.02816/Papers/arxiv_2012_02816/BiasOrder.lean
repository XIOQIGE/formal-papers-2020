module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yu Hang Jiang, Tong Liu, Zhiya Lou,
Jeffrey S. Rosenthal, Shanshan Shangguan, Fei Wang, and Zixuan Wu,
"MCMC Confidence Intervals and Biases", arXiv:2012.02816 (v2),
https://arxiv.org/abs/2012.02816. Original paper copyright (c) 2020 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Kernel.Irreducible
public import Papers.arxiv_2012_02816.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Kernel.Composition.Power

/-!
# MCMC Confidence Intervals and Biases: The Order of MCMC Bias

Formalization of Section 4 of Yu Hang Jiang, Tong Liu, Zhiya Lou, Jeffrey S. Rosenthal,
Shanshan Shangguan, Fei Wang, and Zixuan Wu, *MCMC Confidence Intervals and Biases*
(`arXiv:2012.02816v2`, `confbias.tex`):

1. **Counterexample to $O(1/n)$ and $o(1/\sqrt{n})$ bias (Example 1)**:
   construction of `Papers.arxiv_2012_02816.example1Kernel` on `ℕ` and the indicator observable
   `Papers.arxiv_2012_02816.example1Obs`, proofs of `Measure.dirac 0`-invariance, irreducibility,
   exact $n$-step laws, total-variation convergence from every initial distribution, polynomial
   ergodicity of order $1/2$ (and failure for every order $m > 1/2$), and the two-sided bias
   estimate $1/\sqrt{n+1} \le \mathrm{Bias}(e_n) \le 2/\sqrt{n}$, showing the bias is
   $O(1/\sqrt{n})$ but neither $o(1/\sqrt{n})$ nor $O(1/n)$.
2. **Bias bound under polynomial ergodicity (Theorem 4 & quantitative bound)**:
   `Papers.arxiv_2012_02816.abs_mcmcBias_le_of_probTvDist_rpow_bound`,
   `Papers.arxiv_2012_02816.isLittleO_abs_mcmcBias_of_isPolynomiallyErgodic`, and
   `Papers.arxiv_2012_02816.isLittleO_mcmcBias_inv_sqrt_of_isPolynomiallyErgodic`.
3. **Section 4 numerical remark**:
   explicit bias bound `< 2.53` at $n = 100$ (`Papers.arxiv_2012_02816.remark_bias_bound_hundred`)
   and conservative 95% confidence interval `(e_100 - 3.44, e_100 + 3.44)`
   (`Papers.arxiv_2012_02816.measureReal_mcmcEstimator_remark_hundred_ge`).

## Main declarations

- **Example 1 kernel & observable**:
  `Papers.arxiv_2012_02816.example1StepMeasure`,
  `Papers.arxiv_2012_02816.example1StepMeasure_def`,
  `Papers.arxiv_2012_02816.example1StepMeasure_zero`,
  `Papers.arxiv_2012_02816.example1StepMeasure_succ`,
  `Papers.arxiv_2012_02816.example1StepMeasure_of_pos`,
  `Papers.arxiv_2012_02816.instIsProbabilityMeasureExample1StepMeasure`,
  `Papers.arxiv_2012_02816.example1Kernel`, `Papers.arxiv_2012_02816.example1Kernel_def`,
  `Papers.arxiv_2012_02816.example1Kernel_apply`,
  `Papers.arxiv_2012_02816.instIsMarkovKernelExample1Kernel`,
  `Papers.arxiv_2012_02816.example1Obs`, `Papers.arxiv_2012_02816.example1Obs_def`,
  `Papers.arxiv_2012_02816.example1Obs_zero`, `Papers.arxiv_2012_02816.example1Obs_succ`,
  `Papers.arxiv_2012_02816.example1Obs_of_ne_zero`,
  `Papers.arxiv_2012_02816.measurable_example1Obs`,
  `Papers.arxiv_2012_02816.abs_example1Obs_le_one`,
  `Papers.arxiv_2012_02816.integral_example1Obs_dirac_zero`.
- **Example 1 ergodicity & exact dynamics**:
  `Papers.arxiv_2012_02816.invariant_example1Kernel_dirac_zero`,
  `Papers.arxiv_2012_02816.isIrreducible_example1Kernel_dirac_zero`,
  `Papers.arxiv_2012_02816.pow_example1Kernel_zero`,
  `Papers.arxiv_2012_02816.pow_example1Kernel_of_pos`,
  `Papers.arxiv_2012_02816.pow_example1Kernel_one`,
  `Papers.arxiv_2012_02816.measureReal_example1Kernel_ne_zero`,
  `Papers.arxiv_2012_02816.measureReal_example1Kernel_eq_add_one`,
  `Papers.arxiv_2012_02816.measureReal_example1Kernel_ne_zero_eq_add_one`,
  `Papers.arxiv_2012_02816.tendsto_measureReal_example1Kernel_ne_zero`,
  `Papers.arxiv_2012_02816.tendsto_probTvDist_pow_example1Kernel_comp`,
  `Papers.arxiv_2012_02816.isErgodicMarkovChain_example1Kernel`,
  `Papers.arxiv_2012_02816.isPolynomiallyErgodic_example1Kernel_half`,
  `Papers.arxiv_2012_02816.not_isPolynomiallyErgodic_example1Kernel_of_gt_half`.
- **Example 1 bias bounds & asymptotics**:
  `Papers.arxiv_2012_02816.mcmcBias_example1_eq_sum`,
  `Papers.arxiv_2012_02816.one_div_sqrt_succ_le_mcmcBias_example1`,
  `Papers.arxiv_2012_02816.mcmcBias_example1_le_two_div_sqrt`,
  `Papers.arxiv_2012_02816.isBigO_mcmcBias_example1_inv_sqrt`,
  `Papers.arxiv_2012_02816.not_isLittleO_mcmcBias_example1_inv_sqrt`,
  `Papers.arxiv_2012_02816.not_isBigO_mcmcBias_example1_inv_nat`.
- **Theorem 4 & Section 4 Remark**:
  `Papers.arxiv_2012_02816.abs_mcmcBias_le_of_probTvDist_rpow_bound`,
  `Papers.arxiv_2012_02816.isLittleO_abs_mcmcBias_of_isPolynomiallyErgodic`,
  `Papers.arxiv_2012_02816.isLittleO_mcmcBias_inv_sqrt_of_isPolynomiallyErgodic`,
  `Papers.arxiv_2012_02816.remark_bias_bound_hundred`,
  `Papers.arxiv_2012_02816.measureReal_mcmcEstimator_remark_hundred_ge`.

## Source correspondence

In `confbias.tex` (`arXiv:2012.02816v2`):
- Section 4, Example 1 (lines 429–474): `Papers.arxiv_2012_02816.example1Kernel`,
  `Papers.arxiv_2012_02816.example1Obs`,
  `Papers.arxiv_2012_02816.invariant_example1Kernel_dirac_zero`,
  `Papers.arxiv_2012_02816.isIrreducible_example1Kernel_dirac_zero`,
  `Papers.arxiv_2012_02816.pow_example1Kernel_one`,
  `Papers.arxiv_2012_02816.measureReal_example1Kernel_ne_zero`,
  `Papers.arxiv_2012_02816.measureReal_example1Kernel_eq_add_one`,
  `Papers.arxiv_2012_02816.measureReal_example1Kernel_ne_zero_eq_add_one`,
  `Papers.arxiv_2012_02816.tendsto_probTvDist_pow_example1Kernel_comp`,
  `Papers.arxiv_2012_02816.isErgodicMarkovChain_example1Kernel`,
  `Papers.arxiv_2012_02816.isPolynomiallyErgodic_example1Kernel_half`,
  `Papers.arxiv_2012_02816.not_isPolynomiallyErgodic_example1Kernel_of_gt_half`,
  `Papers.arxiv_2012_02816.mcmcBias_example1_eq_sum`,
  `Papers.arxiv_2012_02816.one_div_sqrt_succ_le_mcmcBias_example1`,
  `Papers.arxiv_2012_02816.mcmcBias_example1_le_two_div_sqrt`,
  `Papers.arxiv_2012_02816.isBigO_mcmcBias_example1_inv_sqrt`,
  `Papers.arxiv_2012_02816.not_isLittleO_mcmcBias_example1_inv_sqrt`, and
  `Papers.arxiv_2012_02816.not_isBigO_mcmcBias_example1_inv_nat`.
- Section 4, Theorem 4 (lines 483–528):
  `Papers.arxiv_2012_02816.abs_mcmcBias_le_of_probTvDist_rpow_bound`,
  `Papers.arxiv_2012_02816.isLittleO_abs_mcmcBias_of_isPolynomiallyErgodic`, and
  `Papers.arxiv_2012_02816.isLittleO_mcmcBias_inv_sqrt_of_isPolynomiallyErgodic`.
- Section 4, Remark (lines 530–548): `Papers.arxiv_2012_02816.remark_bias_bound_hundred` and
  `Papers.arxiv_2012_02816.measureReal_mcmcEstimator_remark_hundred_ge`.

## Formalization Notes

In `confbias.tex` (`arXiv:2012.02816v2`):
- Lines 416–420 and 452–458 switch between `$h$` and `$f$` for the observable; we use
  `example1Obs` (and `f`) uniformly.
- Lines 439–444 state $P[X_n \ne 0] = P[X_n = n + 1] = 1 / \sqrt{n + 1}$ for $n \ge 1$; the same
  identities also hold at $n = 0$.
- Line 487 prints `$x \in \mathbb{N}$` as a typographical slip for `$n \in \mathbb{N}$` ($n \ge 1$).
- Line 494 assumes `$D \in [0, \infty)$` alongside `$|f(x)| \le D$`; nonnegativity of $D$ follows
  automatically from $|f(x)| \le D$ at the initial state $x$.
- Lines 514–515 write the improper Riemann integral $\int_0^n x^{-m}\,dx = (1 - m)^{-1} n^{1 - m}$
  for $m \in (1/2, 1)$; we establish the discrete bound $\sum_{i=1}^n i^{-m} \le n^{1-m}/(1-m)$
  directly via the Mean Value Theorem on each unit interval $[k, k + 1]$.
- Lines 544–548 use the rounded numerical values $C = 8/\sqrt{10} \doteq 2.53$,
  $\delta \doteq 0.74$, and $a_{100} \doteq 3.44$; since $8/\sqrt{10} < 2.53$ and
  $2/\sqrt{5} + 2.53 < 3.44$, the resulting 95% confidence interval $(e_{100} - 3.44,
  e_{100} + 3.44)$ holds rigorously without rounding error.
-/

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2012_02816

/-! ### 1. Example 1: Transition Kernel, Observable, and Exact $n$-Step Laws -/

section Example1Kernel

/-- One-step transition measure on `ℕ`: absorbing at `0`, and from `n ≥ 1` jumping to `0` with
probability `1 - √n / √(n + 1)` and to `n + 1` with probability `√n / √(n + 1)`. -/
@[expose] public noncomputable def example1StepMeasure (n : ℕ) : Measure ℕ :=
  if n = 0 then Measure.dirac 0
  else
    ENNReal.ofReal (1 - Real.sqrt n / Real.sqrt (n + 1)) • Measure.dirac 0 +
      ENNReal.ofReal (Real.sqrt n / Real.sqrt (n + 1)) • Measure.dirac (n + 1)

/-- Definitional unfolding of `Papers.arxiv_2012_02816.example1StepMeasure`. -/
public theorem example1StepMeasure_def (n : ℕ) :
    example1StepMeasure n =
      if n = 0 then Measure.dirac 0
      else
        ENNReal.ofReal (1 - Real.sqrt n / Real.sqrt (n + 1)) • Measure.dirac 0 +
          ENNReal.ofReal (Real.sqrt n / Real.sqrt (n + 1)) • Measure.dirac (n + 1) :=
  rfl

/-- At state `0`, `Papers.arxiv_2012_02816.example1StepMeasure` is the point mass at `0`. -/
@[simp, grind =]
public theorem example1StepMeasure_zero : example1StepMeasure 0 = Measure.dirac 0 := by
  simp [example1StepMeasure_def]

/-- At a positive state `n + 1`, `example1StepMeasure` splits mass between `0`
and `n + 2`. -/
@[simp, grind =]
public theorem example1StepMeasure_succ (n : ℕ) :
    example1StepMeasure (n + 1) =
      ENNReal.ofReal (1 - Real.sqrt (n + 1) / Real.sqrt (n + 2)) • Measure.dirac 0 +
        ENNReal.ofReal (Real.sqrt (n + 1) / Real.sqrt (n + 2)) • Measure.dirac (n + 2) := by
  simp only [example1StepMeasure_def, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  push_cast; ring_nf

/-- Explicit transition measure formula for `example1StepMeasure` at any state
`n ≥ 1`. -/
public theorem example1StepMeasure_of_pos {n : ℕ} (hn : 1 ≤ n) :
    example1StepMeasure n =
      ENNReal.ofReal (1 - Real.sqrt n / Real.sqrt (n + 1)) • Measure.dirac 0 +
        ENNReal.ofReal (Real.sqrt n / Real.sqrt (n + 1)) • Measure.dirac (n + 1) := by
  simp only [example1StepMeasure_def, Nat.pos_iff_ne_zero.mp hn, ↓reduceIte]

private lemma sqrt_div_sqrt_succ_nonneg (k n : ℕ) : 0 ≤ Real.sqrt k / Real.sqrt (k + n) := by
  positivity

private lemma sqrt_div_sqrt_add_le_one (k n : ℕ) : Real.sqrt k / Real.sqrt (k + n) ≤ 1 := by
  by_cases hkn : k + n = 0
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hkn; simp
  · have hpos : 0 < Real.sqrt (k + n) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hkn)
    rw [div_le_one hpos]
    exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- Each row `Papers.arxiv_2012_02816.example1StepMeasure n` is a probability measure on `ℕ`. -/
public instance instIsProbabilityMeasureExample1StepMeasure (n : ℕ) :
    IsProbabilityMeasure (example1StepMeasure n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [example1StepMeasure_zero]; infer_instance
  · rw [example1StepMeasure_of_pos (Nat.pos_of_ne_zero hn)]
    refine ⟨?_⟩
    have h0 : 0 ≤ Real.sqrt n / Real.sqrt (n + 1) := by positivity
    have h1 : Real.sqrt n / Real.sqrt (n + 1) ≤ 1 := by
      simpa [Nat.cast_add, Nat.cast_one] using sqrt_div_sqrt_add_le_one n 1
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr h1) h0, sub_add_cancel, ENNReal.ofReal_one]

/-- Markov transition kernel on `ℕ` induced by `Papers.arxiv_2012_02816.example1StepMeasure`. -/
@[expose] public noncomputable def example1Kernel : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable example1StepMeasure

/-- Definitional unfolding of `Papers.arxiv_2012_02816.example1Kernel`. -/
public theorem example1Kernel_def :
    example1Kernel = Kernel.ofFunOfCountable example1StepMeasure := rfl

/-- Pointwise row evaluation of `Papers.arxiv_2012_02816.example1Kernel`. -/
@[simp, grind =]
public theorem example1Kernel_apply (n : ℕ) : example1Kernel n = example1StepMeasure n := rfl

/-- `Papers.arxiv_2012_02816.example1Kernel` is a Markov kernel. -/
public instance instIsMarkovKernelExample1Kernel : IsMarkovKernel example1Kernel :=
  ⟨fun n ↦ by rw [example1Kernel_apply]; infer_instance⟩

/-- Test observable `f(0) = 0`, `f(x) = 1` for `x ≥ 1` on `ℕ`. -/
@[expose] public def example1Obs (x : ℕ) : ℝ := if x = 0 then 0 else 1

/-- Definitional unfolding of `Papers.arxiv_2012_02816.example1Obs`. -/
public theorem example1Obs_def : example1Obs = fun x : ℕ ↦ if x = 0 then (0 : ℝ) else 1 := rfl

/-- `Papers.arxiv_2012_02816.example1Obs` vanishes at `0`. -/
@[simp, grind =]
public theorem example1Obs_zero : example1Obs 0 = 0 := by simp [example1Obs_def]

/-- `Papers.arxiv_2012_02816.example1Obs` equals `1` at every positive state `n + 1`. -/
@[simp, grind =]
public theorem example1Obs_succ (n : ℕ) : example1Obs (n + 1) = 1 := by simp [example1Obs_def]

/-- `Papers.arxiv_2012_02816.example1Obs` equals `1` at any nonzero state `x ≠ 0`. -/
public theorem example1Obs_of_ne_zero {x : ℕ} (hx : x ≠ 0) : example1Obs x = 1 := by
  simp [example1Obs_def, hx]

/-- Measurability of `Papers.arxiv_2012_02816.example1Obs`. -/
@[fun_prop]
public theorem measurable_example1Obs : Measurable example1Obs := measurable_of_countable _

/-- Uniform bound `|example1Obs x| ≤ 1`. -/
public theorem abs_example1Obs_le_one (x : ℕ) : |example1Obs x| ≤ 1 := by
  by_cases hx : x = 0 <;> simp [hx, example1Obs_def]

/-- Stationary expectation of `example1Obs` under `Measure.dirac 0` is `0`. -/
public theorem integral_example1Obs_dirac_zero :
    ∫ x, example1Obs x ∂(Measure.dirac 0) = 0 := by simp

/-- The point mass `Measure.dirac 0` is invariant under `Papers.arxiv_2012_02816.example1Kernel`. -/
public theorem invariant_example1Kernel_dirac_zero :
    example1Kernel.Invariant (Measure.dirac 0) := by
  rw [Kernel.Invariant, Measure.dirac_bind (Kernel.measurable _), example1Kernel_apply,
    example1StepMeasure_zero]

/-- `Papers.arxiv_2012_02816.example1Kernel` is `Measure.dirac 0`-irreducible (indeed every state
reaches `{0}` with positive probability in one step). -/
public theorem isIrreducible_example1Kernel_dirac_zero :
    Kernel.IsIrreducible (Measure.dirac 0) example1Kernel := by
  refine ⟨fun A hA hpos a ↦ ⟨1, ?_⟩⟩
  have h0A : (0 : ℕ) ∈ A := by
    by_contra h0
    rw [Measure.dirac_apply' _ hA, Set.indicator_of_notMem h0] at hpos
    exact lt_irrefl 0 hpos
  rw [pow_one, example1Kernel_apply]
  rcases eq_or_ne a 0 with rfl | ha
  · rw [example1StepMeasure_zero, Measure.dirac_apply' _ hA]
    simp [h0A]
  · rw [example1StepMeasure_of_pos (Nat.pos_of_ne_zero ha), add_apply,
      smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
    simp only [Set.indicator_of_mem h0A, Pi.one_apply, mul_one]
    have hlt : Real.sqrt a / Real.sqrt (a + 1) < 1 := by
      have hpos_r : 0 < Real.sqrt (a + 1) := by positivity
      rw [div_lt_one hpos_r]
      exact Real.sqrt_lt_sqrt (Nat.cast_nonneg a) (by linarith)
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)) le_self_add

/-- From state `0`, every `n`-step distribution of `Papers.arxiv_2012_02816.example1Kernel` remains
`Measure.dirac 0`. -/
@[simp]
public theorem pow_example1Kernel_zero (n : ℕ) : (example1Kernel ^ n) 0 = Measure.dirac 0 := by
  have hinv := invariant_example1Kernel_dirac_zero.pow_comp n
  rwa [Measure.dirac_bind (example1Kernel ^ n).measurable] at hinv

/-- Exact `n`-step distribution of `example1Kernel` started at any positive state
`k ≥ 1`. -/
public theorem pow_example1Kernel_of_pos {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (example1Kernel ^ n) k =
      ENNReal.ofReal (1 - Real.sqrt k / Real.sqrt (k + n)) • Measure.dirac 0 +
        ENNReal.ofReal (Real.sqrt k / Real.sqrt (k + n)) • Measure.dirac (k + n) := by
  induction n with
  | zero =>
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hsqrt_ne : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
    rw [pow_zero, Kernel.one_def, Kernel.id_apply]
    simp [hsqrt_ne]
  | succ n ih =>
    have hkn : 1 ≤ k + n := le_trans hk (Nat.le_add_right k n)
    have hkn_pos : (0 : ℝ) < (k : ℝ) + n := by exact_mod_cast hkn
    have hsqrt_kn_ne : Real.sqrt ((k : ℝ) + n) ≠ 0 := (Real.sqrt_pos.mpr hkn_pos).ne'
    have hcomp : (example1Kernel ^ (n + 1)) k = example1Kernel ∘ₘ ((example1Kernel ^ n) k) := by
      rw [Nat.add_comm n 1, Kernel.pow_add, pow_one, Kernel.comp_apply]
    rw [hcomp, ih, Measure.comp_add, Measure.comp_smul, Measure.comp_smul,
      Measure.dirac_bind (Kernel.measurable _), Measure.dirac_bind (Kernel.measurable _),
      example1Kernel_apply, example1StepMeasure_zero,
      example1Kernel_apply, example1StepMeasure_of_pos hkn]
    set p := Real.sqrt k / Real.sqrt ((k : ℝ) + n)
    set q := Real.sqrt (k + n : ℕ) / Real.sqrt ((k + n : ℕ) + 1)
    have hp0 : 0 ≤ p := sqrt_div_sqrt_succ_nonneg k n
    have hp1 : p ≤ 1 := sqrt_div_sqrt_add_le_one k n
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q ≤ 1 := by
      simpa [q, Nat.cast_add, Nat.cast_one] using sqrt_div_sqrt_add_le_one (k + n) 1
    have hpq : p * q = Real.sqrt k / Real.sqrt (↑k + ↑(n + 1)) := by
      simp only [p, q, Nat.cast_add, Nat.cast_one]
      rw [div_mul_div_cancel₀ hsqrt_kn_ne, add_assoc]
    have hcoeff0 : (1 - p) + p * (1 - q) = 1 - Real.sqrt k / Real.sqrt (↑k + ↑(n + 1)) := by
      rw [← hpq]; ring
    rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul,
      ← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_mul hp0,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hp1) (mul_nonneg hp0 (sub_nonneg.mpr hq1)),
      hcoeff0, hpq, add_assoc k n 1]

/-- Exact `n`-step distribution of `example1Kernel` started from state `1`. -/
public theorem pow_example1Kernel_one (n : ℕ) :
    (example1Kernel ^ n) 1 =
      ENNReal.ofReal (1 - 1 / Real.sqrt (n + 1)) • Measure.dirac 0 +
        ENNReal.ofReal (1 / Real.sqrt (n + 1)) • Measure.dirac (n + 1) := by
  simpa [add_comm (1 : ℝ) (n : ℝ), add_comm 1 n] using pow_example1Kernel_of_pos le_rfl n

end Example1Kernel

/-! ### 2. Example 1: Path Laws, Convergence in TV, Ergodicity, and Sharpness -/

section Example1Ergodicity

private lemma measureReal_pow_example1Kernel_one_ne_zero (n : ℕ) :
    ((example1Kernel ^ n) 1).real {x : ℕ | x ≠ 0} = 1 / Real.sqrt (n + 1) := by
  rw [measureReal_def, pow_example1Kernel_one n, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ (MeasurableSet.of_discrete),
    Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
  have h0 : (0 : ℕ) ∉ {x : ℕ | x ≠ 0} := by simp
  have h1 : n + 1 ∈ {x : ℕ | x ≠ 0} := Nat.succ_ne_zero n
  simp [h0, h1]

private lemma measureReal_pow_example1Kernel_one_singleton (n : ℕ) :
    ((example1Kernel ^ n) 1).real {n + 1} = 1 / Real.sqrt (n + 1) := by
  rw [measureReal_def, pow_example1Kernel_one n, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  have h0 : (0 : ℕ) ∉ ({n + 1} : Set ℕ) := by simp
  have h1 : n + 1 ∈ ({n + 1} : Set ℕ) := Set.mem_singleton _
  simp [h0, h1]

/-- Under `markovChainLaw (Measure.dirac 1) example1Kernel`, `P[X_n ≠ 0] = 1 / √(n + 1)`. -/
public theorem measureReal_example1Kernel_ne_zero (n : ℕ) :
    (markovChainLaw (Measure.dirac 1) example1Kernel).real {ω | ω n ≠ 0} =
      1 / Real.sqrt (n + 1) := by
  have hset : {ω : ℕ → ℕ | ω n ≠ 0} = (fun ω : ℕ → ℕ ↦ ω n) ⁻¹' {x : ℕ | x ≠ 0} := rfl
  rw [measureReal_def, hset, ← Measure.map_apply (measurable_pi_apply n) MeasurableSet.of_discrete,
    Measure.markovChainLaw_map_eval, Measure.dirac_bind (example1Kernel ^ n).measurable]
  exact measureReal_pow_example1Kernel_one_ne_zero n

/-- Under `markovChainLaw (Measure.dirac 1) example1Kernel`, `P[X_n = n + 1] = 1 / √(n + 1)`. -/
public theorem measureReal_example1Kernel_eq_add_one (n : ℕ) :
    (markovChainLaw (Measure.dirac 1) example1Kernel).real {ω | ω n = n + 1} =
      1 / Real.sqrt (n + 1) := by
  rw [measureReal_def, Measure.markovChainLaw_setOf_apply_eq_comp,
    Measure.dirac_bind (example1Kernel ^ n).measurable]
  exact measureReal_pow_example1Kernel_one_singleton n

/-- Under `markovChainLaw (Measure.dirac 1) example1Kernel`, `P[X_n ≠ 0] = P[X_n = n + 1]`. -/
public theorem measureReal_example1Kernel_ne_zero_eq_add_one (n : ℕ) :
    (markovChainLaw (Measure.dirac 1) example1Kernel).real {ω | ω n ≠ 0} =
      (markovChainLaw (Measure.dirac 1) example1Kernel).real {ω | ω n = n + 1} := by
  rw [measureReal_example1Kernel_ne_zero, measureReal_example1Kernel_eq_add_one]

/-- Under `markovChainLaw (Measure.dirac 1) example1Kernel`, `P[X_n ≠ 0] → 0` as `n → ∞`. -/
public theorem tendsto_measureReal_example1Kernel_ne_zero :
    Tendsto
      (fun n : ℕ ↦ (markovChainLaw (Measure.dirac 1) example1Kernel).real {ω | ω n ≠ 0})
      atTop (𝓝 0) := by
  simp_rw [measureReal_example1Kernel_ne_zero]
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (n + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hsqrt

private lemma measureReal_pow_example1Kernel_singleton_zero {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ((example1Kernel ^ n) k {0}).toReal = 1 - Real.sqrt k / Real.sqrt (k + n) := by
  rw [pow_example1Kernel_of_pos hk n, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton 0),
    Measure.dirac_apply' _ (measurableSet_singleton 0)]
  have h0 : (0 : ℕ) ∈ ({0} : Set ℕ) := Set.mem_singleton 0
  have hkn : k + n ∉ ({0} : Set ℕ) := by simp only [Set.mem_singleton_iff]; omega
  simp [h0, hkn, ENNReal.toReal_ofReal (sub_nonneg.mpr (sqrt_div_sqrt_add_le_one k n))]

/-- Starting from any initial probability measure `ν` on `ℕ`, the `n`-step distributions of
`Papers.arxiv_2012_02816.example1Kernel` converge in total variation to `Measure.dirac 0`. -/
public theorem tendsto_probTvDist_pow_example1Kernel_comp (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    Tendsto (fun n : ℕ ↦ probTvDist ((example1Kernel ^ n) ∘ₘ ν) (Measure.dirac 0))
      atTop (𝓝 0) := by
  have heq : ∀ n : ℕ,
      probTvDist ((example1Kernel ^ n) ∘ₘ ν) (Measure.dirac 0) =
        1 - ((example1Kernel ^ n) ∘ₘ ν).real {0} := fun n ↦ by
    rw [probTvDist_comm, probTvDist_dirac_left]
  have hreal : ∀ n : ℕ,
      ((example1Kernel ^ n) ∘ₘ ν).real {0} =
        ∫ k, ((example1Kernel ^ n) k {0}).toReal ∂ν := fun n ↦ by
    have hmeas : AEMeasurable (fun k ↦ (example1Kernel ^ n) k {0}) ν :=
      ((example1Kernel ^ n).measurable_coe (measurableSet_singleton 0)).aemeasurable
    have hlt : ∀ᵐ k ∂ν, (example1Kernel ^ n) k {0} < ∞ :=
      ae_of_all _ fun k ↦ lt_of_le_of_lt prob_le_one ENNReal.one_lt_top
    rw [measureReal_def, Measure.bind_apply (measurableSet_singleton 0) (Kernel.aemeasurable _),
      ← integral_toReal hmeas hlt]
  simp_rw [heq, hreal]
  have hdom : Tendsto (fun n : ℕ ↦ ∫ k, ((example1Kernel ^ n) k {0}).toReal ∂ν)
      atTop (𝓝 (∫ _k : ℕ, (1 : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (measurable_of_countable _).aestronglyMeasurable) (integrable_const 1)
      (fun n ↦ ae_of_all _ fun k ↦ ?_) (ae_of_all _ fun k ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    · rcases eq_or_ne k 0 with rfl | hk
      · simp
      · simp_rw [measureReal_pow_example1Kernel_singleton_zero (Nat.pos_of_ne_zero hk)]
        have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (k + n)) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp
            ((tendsto_const_nhds (x := (k : ℝ))).add_atTop tendsto_natCast_atTop_atTop)
        have hdiv : Tendsto (fun n : ℕ ↦ Real.sqrt k / Real.sqrt (k + n)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := Real.sqrt k)).mul
            (tendsto_inv_atTop_zero.comp hsqrt)
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
  have h1 : ∫ _k : ℕ, (1 : ℝ) ∂ν = 1 := by simp
  rw [h1] at hdom
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdom

/-- `Papers.arxiv_2012_02816.example1Kernel` is an ergodic Markov chain with stationary distribution
`Measure.dirac 0`. -/
public theorem isErgodicMarkovChain_example1Kernel :
    IsErgodicMarkovChain example1Kernel (Measure.dirac 0) := by
  refine isErgodicMarkovChain_iff.mpr
    ⟨inferInstance, invariant_example1Kernel_dirac_zero, ae_of_all _ fun x ↦ ?_⟩
  simpa [Measure.dirac_bind (example1Kernel ^ _).measurable] using
    tendsto_probTvDist_pow_example1Kernel_comp (Measure.dirac x)

private lemma probTvDist_pow_example1Kernel_of_pos {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    probTvDist ((example1Kernel ^ n) k) (Measure.dirac 0) = Real.sqrt k / Real.sqrt (k + n) := by
  rw [probTvDist_comm, probTvDist_dirac_left, measureReal_def,
    measureReal_pow_example1Kernel_singleton_zero hk n]
  ring

/-- `Papers.arxiv_2012_02816.example1Kernel` is polynomially ergodic of order `1 / 2` with
`M(x) = √x`. -/
public theorem isPolynomiallyErgodic_example1Kernel_half :
    IsPolynomiallyErgodic example1Kernel (Measure.dirac 0) (1 / 2) := by
  refine isPolynomiallyErgodic_iff.mpr
    ⟨by norm_num, inferInstance, invariant_example1Kernel_dirac_zero,
      fun x : ℕ ↦ Real.sqrt x, fun x ↦ Real.sqrt_nonneg x, fun x n hn ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hx1 : 1 ≤ x := Nat.pos_of_ne_zero hx
    rw [probTvDist_pow_example1Kernel_of_pos hx1 n]
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hle : Real.sqrt n ≤ Real.sqrt (x + n) :=
      Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) x])
    calc Real.sqrt x / Real.sqrt (x + n)
        ≤ Real.sqrt x / Real.sqrt n :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg x) hsqrt_pos hle
      _ = Real.sqrt x * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [div_eq_mul_inv, Real.sqrt_eq_rpow (n : ℝ), ← Real.rpow_neg (Nat.cast_nonneg n)]

/-- `example1Kernel` is not polynomially ergodic of any order `m > 1 / 2`. -/
public theorem not_isPolynomiallyErgodic_example1Kernel_of_gt_half {m : ℝ} (hm : 1 / 2 < m) :
    ¬ IsPolynomiallyErgodic example1Kernel (Measure.dirac 0) m := by
  intro hpoly
  obtain ⟨_, _, _, M, _, hM⟩ := isPolynomiallyErgodic_iff.mp hpoly
  have hle : ∀ n : ℕ, 1 ≤ n →
      Real.sqrt n / Real.sqrt (n + 1) ≤ M 1 * (n : ℝ) ^ (1 / 2 - m) := fun n hn ↦ by
    have h1 := hM 1 n hn
    have hpt := probTvDist_pow_example1Kernel_of_pos le_rfl n
    simp only [Nat.cast_one, Real.sqrt_one] at hpt
    rw [hpt, add_comm (1 : ℝ) (n : ℝ)] at h1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsq_nonneg : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
    calc Real.sqrt n / Real.sqrt (n + 1)
        = Real.sqrt n * (1 / Real.sqrt (n + 1)) := by ring
      _ ≤ Real.sqrt n * (M 1 * (n : ℝ) ^ (-m)) := mul_le_mul_of_nonneg_left h1 hsq_nonneg
      _ = M 1 * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-m)) := by
          rw [Real.sqrt_eq_rpow (n : ℝ)]; ring
      _ = M 1 * (n : ℝ) ^ (1 / 2 - m) := by
          rw [← Real.rpow_add hn_pos, sub_eq_add_neg]
  have hlim_lhs : Tendsto (fun n : ℕ ↦ Real.sqrt n / Real.sqrt (n + 1)) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      refine Tendsto.congr' ?_ (by simpa using hinv.inv₀ one_ne_zero)
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
      field_simp [hn0]
    have hsqrt_div := hdiv.sqrt
    rw [Real.sqrt_one] at hsqrt_div
    refine hsqrt_div.congr fun n ↦ ?_
    rw [Real.sqrt_div (Nat.cast_nonneg n)]
  have hlim_rhs : Tendsto (fun n : ℕ ↦ M 1 * (n : ℝ) ^ (1 / 2 - m)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(m - 1 / 2))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hm)).comp tendsto_natCast_atTop_atTop
    simpa [neg_sub, mul_zero] using hpow.const_mul (M 1)
  have h1le0 : (1 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs (fun n ↦ ?_)
  · linarith
  · by_cases hn : 1 ≤ n
    · exact hle n hn
    · have hn0 : n = 0 := by omega
      subst hn0
      have h0rpow : (0 : ℝ) ^ (1 / 2 - m) = 0 := Real.zero_rpow (by linarith)
      simp only [Nat.cast_zero, Real.sqrt_zero, zero_div, zero_add, Real.sqrt_one]
      rw [h0rpow, mul_zero]

end Example1Ergodicity

/-! ### 3. Example 1: Bias Formula, Two-Sided Bounds, and Asymptotics -/

section Example1Bias

/-- Exact `n`-step bias of `ProbabilityTheory.example1Obs` under `ProbabilityTheory.example1Kernel`
started from `Measure.dirac 1` for `n ≥ 1`. -/
public theorem mcmcBias_example1_eq_sum {n : ℕ} (hn : 1 ≤ n) :
    mcmcBias example1Kernel (Measure.dirac 0) (Measure.dirac 1) example1Obs n =
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 n, (1 / Real.sqrt (j + 1)) := by
  have hint : ∀ j ∈ Finset.Icc 1 n, Integrable example1Obs ((example1Kernel ^ j) 1) :=
    fun j _ ↦ Integrable.of_bound measurable_example1Obs.aestronglyMeasurable 1
      (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using abs_example1Obs_le_one y)
  rw [mcmcBias_dirac_eq hint hn]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_example1Obs_dirac_zero, sub_zero, pow_example1Kernel_one j]
  have hint0 : Integrable example1Obs
      (ENNReal.ofReal (1 - 1 / Real.sqrt (j + 1)) • Measure.dirac 0) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hint1 : Integrable example1Obs
      (ENNReal.ofReal (1 / Real.sqrt (j + 1)) • Measure.dirac (j + 1)) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure hint0 hint1, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, example1Obs_zero, example1Obs_succ, smul_eq_mul, smul_eq_mul,
    mul_zero, zero_add, mul_one, ENNReal.toReal_ofReal (by positivity)]

/-- For `n ≥ 1`, the estimator bias of `ProbabilityTheory.example1Obs` under
`ProbabilityTheory.example1Kernel` started at `1` satisfies `1 / √(n + 1) ≤ Bias(e_n)`. -/
public theorem one_div_sqrt_succ_le_mcmcBias_example1 {n : ℕ} (hn : 1 ≤ n) :
    1 / Real.sqrt (n + 1) ≤
      mcmcBias example1Kernel (Measure.dirac 0) (Measure.dirac 1) example1Obs n := by
  rw [mcmcBias_example1_eq_sum hn]
  have hsum : (n : ℝ) * (1 / Real.sqrt (n + 1)) ≤
      ∑ j ∈ Finset.Icc 1 n, (1 / Real.sqrt (j + 1)) := by
    calc (n : ℝ) * (1 / Real.sqrt (n + 1))
        = ∑ _j ∈ Finset.Icc 1 n, (1 / Real.sqrt (n + 1)) := by
          simp [Nat.card_Icc]
      _ ≤ ∑ j ∈ Finset.Icc 1 n, (1 / Real.sqrt (j + 1)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
          have hsqrt_pos : 0 < Real.sqrt (j + 1) := by positivity
          have hsqrt_le : Real.sqrt (j + 1) ≤ Real.sqrt (n + 1) :=
            Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hjn 1)
          exact div_le_div_of_nonneg_left zero_le_one hsqrt_pos hsqrt_le
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  calc 1 / Real.sqrt (n + 1)
      = (n : ℝ)⁻¹ * ((n : ℝ) * (1 / Real.sqrt (n + 1))) := by
        rw [inv_mul_cancel_left₀ hn_ne]
    _ ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 n, (1 / Real.sqrt (j + 1)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- For `n ≥ 1`, the estimator bias of `ProbabilityTheory.example1Obs` under
`ProbabilityTheory.example1Kernel` started at `1` satisfies `Bias(e_n) ≤ 2 / √n`. -/
public theorem mcmcBias_example1_le_two_div_sqrt {n : ℕ} (hn : 1 ≤ n) :
    mcmcBias example1Kernel (Measure.dirac 0) (Measure.dirac 1) example1Obs n ≤
      2 / Real.sqrt n := by
  rw [mcmcBias_example1_eq_sum hn]
  have hterm : ∀ k : ℕ, 1 / Real.sqrt (k + 2) ≤ 2 * (Real.sqrt (k + 1) - Real.sqrt k) := by
    intro k
    have hdiff_nonneg : 0 ≤ Real.sqrt (k + 1) - Real.sqrt k :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
    have hsq_diff : (Real.sqrt (k + 1) - Real.sqrt k) * (Real.sqrt (k + 1) + Real.sqrt k) = 1 := by
      have h1 : Real.sqrt (k + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
      have h2 : Real.sqrt k ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
      nlinarith
    have hsum_le : Real.sqrt (k + 1) + Real.sqrt k ≤ 2 * Real.sqrt (k + 2) := by
      have hle1 : Real.sqrt (k + 1) ≤ Real.sqrt (k + 2) := Real.sqrt_le_sqrt (by linarith)
      have hle2 : Real.sqrt k ≤ Real.sqrt (k + 2) := Real.sqrt_le_sqrt (by linarith)
      linarith
    have hmul_le : 1 ≤ 2 * (Real.sqrt (k + 1) - Real.sqrt k) * Real.sqrt (k + 2) := by
      calc (1 : ℝ)
          = (Real.sqrt (k + 1) - Real.sqrt k) * (Real.sqrt (k + 1) + Real.sqrt k) :=
            hsq_diff.symm
        _ ≤ (Real.sqrt (k + 1) - Real.sqrt k) * (2 * Real.sqrt (k + 2)) :=
            mul_le_mul_of_nonneg_left hsum_le hdiff_nonneg
        _ = 2 * (Real.sqrt (k + 1) - Real.sqrt k) * Real.sqrt (k + 2) := by ring
    exact (div_le_iff₀ (by positivity)).mpr hmul_le
  have hsum_le : ∑ j ∈ Finset.Icc 1 n, (1 / Real.sqrt (j + 1)) ≤ 2 * Real.sqrt n := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    calc ∑ k ∈ Finset.range n, (1 / Real.sqrt (↑(1 + k) + 1))
        = ∑ k ∈ Finset.range n, (1 / Real.sqrt (k + 2)) := by
          refine Finset.sum_congr rfl fun k _ ↦ by push_cast; ring_nf
      _ ≤ ∑ k ∈ Finset.range n, 2 * (Real.sqrt (k + 1) - Real.sqrt k) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = 2 * ∑ k ∈ Finset.range n, (Real.sqrt (k + 1) - Real.sqrt k) :=
          (Finset.mul_sum _ _ _).symm
      _ = 2 * ∑ k ∈ Finset.range n, (Real.sqrt ↑(k + 1) - Real.sqrt (k : ℝ)) := by
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ by push_cast; rfl
      _ = 2 * (Real.sqrt n - Real.sqrt 0) := by
          rw [Finset.sum_range_sub (fun k : ℕ ↦ Real.sqrt (k : ℝ))]
          simp
      _ = 2 * Real.sqrt n := by simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  calc (n : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 n, (1 / Real.sqrt (j + 1))
      ≤ (n : ℝ)⁻¹ * (2 * Real.sqrt n) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = 2 / Real.sqrt n := by
        field_simp [hn_pos.ne', hsqrt_ne]
        linarith [hsq]

/-- The estimator bias of `ProbabilityTheory.example1Obs` under `ProbabilityTheory.example1Kernel`
started at `1` is `O(1 / √n)` as `n → ∞`. -/
public theorem isBigO_mcmcBias_example1_inv_sqrt :
    (fun n : ℕ ↦ mcmcBias example1Kernel (Measure.dirac 0) (Measure.dirac 1) example1Obs n)
      =O[atTop] (fun n : ℕ ↦ 1 / Real.sqrt n) := by
  refine Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hlow : 0 ≤ mcmcBias example1Kernel (Measure.dirac 0) (Measure.dirac 1) example1Obs n :=
    le_trans (by positivity) (one_div_sqrt_succ_le_mcmcBias_example1 hn)
  have hhigh := mcmcBias_example1_le_two_div_sqrt hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlow, abs_of_nonneg (by positivity)]
  linarith [show 2 * (1 / Real.sqrt n) = 2 / Real.sqrt n by ring]

/-- The estimator bias of `ProbabilityTheory.example1Obs` under `ProbabilityTheory.example1Kernel`
started at `1` is not `o(1 / √n)` as `n → ∞`. -/
public theorem not_isLittleO_mcmcBias_example1_inv_sqrt :
    ¬ ((fun n : ℕ ↦ mcmcBias example1Kernel (Measure.dirac 0) (Measure.dirac 1) example1Obs n)
        =o[atTop] (fun n : ℕ ↦ 1 / Real.sqrt n)) := by
  intro ho
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (Asymptotics.isLittleO_iff.mp ho (by norm_num : (0 : ℝ) < 1 / 2))
  set n := max 1 N
  have hn1 : 1 ≤ n := le_max_left 1 N
  have hnN : N ≤ n := le_max_right 1 N
  have h1 := hN n hnN
  have hlow := one_div_sqrt_succ_le_mcmcBias_example1 hn1
  have hbias_nn : 0 ≤ mcmcBias example1Kernel (Measure.dirac 0) (Measure.dirac 1) example1Obs n :=
    le_trans (by positivity) hlow
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hbias_nn,
    abs_of_nonneg (by positivity)] at h1
  have hcmp : 1 / Real.sqrt (n + 1) ≤ 1 / (2 * Real.sqrt n) :=
    hlow.trans (h1.trans_eq (by ring))
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
  have hsqrt_succ_pos : 0 < Real.sqrt (n + 1) := by positivity
  have hle_sqrt : 2 * Real.sqrt n ≤ Real.sqrt (n + 1) := by
    rw [one_div, one_div] at hcmp
    exact (inv_le_inv₀ hsqrt_succ_pos (by positivity)).mp hcmp
  have hsq : (2 * Real.sqrt n) ^ 2 ≤ Real.sqrt (n + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hle_sqrt 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (by positivity)] at hsq
  have hn_real : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
  linarith

/-- The estimator bias of `ProbabilityTheory.example1Obs` under `ProbabilityTheory.example1Kernel`
started at `1` is not `O(1 / n)` as `n → ∞`. -/
public theorem not_isBigO_mcmcBias_example1_inv_nat :
    ¬ ((fun n : ℕ ↦ mcmcBias example1Kernel (Measure.dirac 0) (Measure.dirac 1) example1Obs n)
        =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ))) := by
  intro hO
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hO
  obtain ⟨N, hN⟩ := eventually_atTop.mp hc
  set n := max (max 1 N) (Nat.ceil (2 * c ^ 2) + 1)
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 N) (le_max_left _ _)
  have hnN : N ≤ n := le_trans (le_max_right 1 N) (le_max_left _ _)
  have hnc : Nat.ceil (2 * c ^ 2) + 1 ≤ n := le_max_right _ _
  have h1 := hN n hnN
  have hlow := one_div_sqrt_succ_le_mcmcBias_example1 hn1
  have hbias_nn : 0 ≤ mcmcBias example1Kernel (Measure.dirac 0) (Measure.dirac 1) example1Obs n :=
    le_trans (by positivity) hlow
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hbias_nn,
    abs_of_nonneg (by positivity)] at h1
  have hcmp : 1 / Real.sqrt (n + 1) ≤ c / (n : ℝ) :=
    hlow.trans (h1.trans_eq (by ring))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hc0 : 0 ≤ c := by
    have : 0 ≤ c / (n : ℝ) := (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (n + 1)).trans hcmp
    exact (div_nonneg_iff.mp this).elim (fun h ↦ h.1) (fun h ↦ by linarith)
  have hmul : (n : ℝ) ≤ c * Real.sqrt (n + 1) := by
    have hsqrt_pos : 0 < Real.sqrt (n + 1) := by positivity
    rw [div_le_div_iff₀ hsqrt_pos hn_pos, one_mul] at hcmp
    exact hcmp
  have hsq : (n : ℝ) ^ 2 ≤ (c * Real.sqrt (n + 1)) ^ 2 :=
    pow_le_pow_left₀ hn_pos.le hmul 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have h2n : (n : ℝ) ^ 2 ≤ c ^ 2 * (2 * (n : ℝ)) := by
    have h1n : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
      linarith
    exact hsq.trans (mul_le_mul_of_nonneg_left h1n (sq_nonneg c))
  have hn_le : (n : ℝ) ≤ 2 * c ^ 2 := by nlinarith
  have hn_gt : 2 * c ^ 2 < (n : ℝ) := by
    have hceil := Nat.le_ceil (2 * c ^ 2)
    have hcast : (Nat.ceil (2 * c ^ 2) + 1 : ℝ) ≤ n := by exact_mod_cast hnc
    linarith
  linarith

end Example1Bias

/-! ### 4. Theorem 4, Quantitative Bias Bound, and Section 4 Numerical Remark -/

section Theorem4

private lemma rpow_neg_succ_le_sub_of_mem_Ioo {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) ^ (-m) ≤
      (((k + 1 : ℕ) : ℝ) ^ (1 - m) - (k : ℝ) ^ (1 - m)) / (1 - m) := by
  have hm0 : 0 < m := hm.1
  have h1m_pos : 0 < 1 - m := sub_pos.mpr hm.2
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [Nat.zero_add, Nat.cast_one, Real.one_rpow, Nat.cast_zero,
      Real.zero_rpow h1m_pos.ne', sub_zero]
    rw [one_le_div h1m_pos]
    linarith
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    let g : ℝ → ℝ := fun t ↦ t ^ (1 - m) / (1 - m)
    have hcont : ContinuousOn g (Set.Icc (k : ℝ) (k + 1)) := by
      refine (continuousOn_id.rpow_const fun t ht ↦ ?_).div_const (1 - m)
      left
      exact (lt_of_lt_of_le hk_pos ht.1).ne'
    have hderiv : ∀ t ∈ Set.Ioo (k : ℝ) (k + 1), HasDerivAt g (t ^ (-m)) t := fun t ht ↦ by
      have ht_ne : t ≠ 0 := (lt_of_lt_of_le hk_pos ht.1.le).ne'
      have hd := (Real.hasDerivAt_rpow_const (p := 1 - m) (Or.inl ht_ne)).div_const (1 - m)
      have hsimp : (1 - m) * t ^ (1 - m - 1) / (1 - m) = t ^ (-m) := by
        rw [show (1 - m - 1 : ℝ) = -m by ring, mul_div_cancel_left₀ _ h1m_pos.ne']
      rwa [hsimp] at hd
    obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope g (fun t ↦ t ^ (-m)) (by linarith : (k : ℝ) < k + 1) hcont hderiv
    have hc_pos : 0 < c := lt_trans hk_pos hc.1
    have hc_le : ((k + 1 : ℕ) : ℝ) ^ (-m) ≤ c ^ (-m) := by
      push_cast
      exact Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
    have hdiff_eq : (g (k + 1) - g k) / ((k + 1 : ℝ) - k) =
        (((k + 1 : ℕ) : ℝ) ^ (1 - m) - (k : ℝ) ^ (1 - m)) / (1 - m) := by
      simp only [g, Nat.cast_add, Nat.cast_one]
      rw [show (k : ℝ) + 1 - k = 1 by ring, div_one, sub_div]
    rw [hslope, hdiff_eq] at hc_le
    exact hc_le

private lemma sum_rpow_neg_le_of_mem_Ioo {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ (-m) ≤ (n : ℝ) ^ (1 - m) / (1 - m) := by
  have h1m_pos : 0 < 1 - m := sub_pos.mpr hm.2
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  calc ∑ k ∈ Finset.range n, ((1 + k : ℕ) : ℝ) ^ (-m)
      = ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ (-m) := by
        refine Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_comm 1 k]
    _ ≤ ∑ k ∈ Finset.range n,
          (((k + 1 : ℕ) : ℝ) ^ (1 - m) - (k : ℝ) ^ (1 - m)) / (1 - m) :=
        Finset.sum_le_sum fun k _ ↦ rpow_neg_succ_le_sub_of_mem_Ioo hm k
    _ = (∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ℝ) ^ (1 - m) - (k : ℝ) ^ (1 - m))) / (1 - m) := by
        rw [Finset.sum_div]
    _ = ((n : ℝ) ^ (1 - m) - (0 : ℝ) ^ (1 - m)) / (1 - m) := by
        rw [Finset.sum_range_sub (fun k : ℕ ↦ (k : ℝ) ^ (1 - m))]
        simp
    _ = (n : ℝ) ^ (1 - m) / (1 - m) := by
        rw [Real.zero_rpow h1m_pos.ne', sub_zero]

/-- **Quantitative polynomial-ergodicity bias bound**: if `d_TV(κ^i(x, ·), π) ≤ M * i^(-m)` for
`1 ≤ i ≤ n` with `m ∈ (0, 1)` and `|f| ≤ D`, then
`|Bias(e_n)| ≤ (2 * D * M / (1 - m)) * n^(-m)`. -/
public theorem abs_mcmcBias_le_of_probTvDist_rpow_bound {X : Type*} [MeasurableSpace X]
    {κ : Kernel X X} [IsMarkovKernel κ] {π : Measure X} [IsProbabilityMeasure π]
    {f : X → ℝ} (hf : Measurable f) {D M m : ℝ} (hD : ∀ y, |f y| ≤ D) (hM : 0 ≤ M)
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) {x : X} {n : ℕ} (hn : 1 ≤ n)
    (hTV : ∀ i ∈ Finset.Icc 1 n, probTvDist ((κ ^ i) x) π ≤ M * (i : ℝ) ^ (-m)) :
    |mcmcBias κ π (Measure.dirac x) f n| ≤ 2 * D * M / (1 - m) * (n : ℝ) ^ (-m) := by
  have hD_nonneg : 0 ≤ D := (abs_nonneg (f x)).trans (hD x)
  have hint : ∀ i ∈ Finset.Icc 1 n, Integrable f ((κ ^ i) x) := fun i _ ↦
    Integrable.of_bound hf.aestronglyMeasurable D
      (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hD y)
  rw [mcmcBias_dirac_eq hint hn, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  have hsum : |∑ i ∈ Finset.Icc 1 n, ((∫ y, f y ∂((κ ^ i) x)) - ∫ y, f y ∂π)| ≤
      2 * D * M * ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ (-m) := by
    calc |∑ i ∈ Finset.Icc 1 n, ((∫ y, f y ∂((κ ^ i) x)) - ∫ y, f y ∂π)|
        ≤ ∑ i ∈ Finset.Icc 1 n, |(∫ y, f y ∂((κ ^ i) x)) - ∫ y, f y ∂π| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Icc 1 n, 2 * D * probTvDist ((κ ^ i) x) π :=
          Finset.sum_le_sum fun i _ ↦
            abs_integral_sub_integral_le_two_mul_probTvDist ((κ ^ i) x) π hf hD_nonneg
              (ae_of_all _ hD) (ae_of_all _ hD)
      _ ≤ ∑ i ∈ Finset.Icc 1 n, 2 * D * (M * (i : ℝ) ^ (-m)) :=
          Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left (hTV i hi) (by positivity)
      _ = 2 * D * M * ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ (-m) := by
          simp_rw [← mul_assoc]
          rw [← Finset.mul_sum]
  have hsum_bd : 2 * D * M * ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ (-m) ≤
      2 * D * M * ((n : ℝ) ^ (1 - m) / (1 - m)) :=
    mul_le_mul_of_nonneg_left (sum_rpow_neg_le_of_mem_Ioo hm n) (by positivity)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrpow : (n : ℝ)⁻¹ * (n : ℝ) ^ (1 - m) = (n : ℝ) ^ (-m) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
    congr 1
    ring
  calc (n : ℝ)⁻¹ * |∑ i ∈ Finset.Icc 1 n, ((∫ y, f y ∂((κ ^ i) x)) - ∫ y, f y ∂π)|
      ≤ (n : ℝ)⁻¹ * (2 * D * M * ((n : ℝ) ^ (1 - m) / (1 - m))) :=
        mul_le_mul_of_nonneg_left (hsum.trans hsum_bd) (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = 2 * D * M / (1 - m) * ((n : ℝ)⁻¹ * (n : ℝ) ^ (1 - m)) := by ring
    _ = 2 * D * M / (1 - m) * (n : ℝ) ^ (-m) := by rw [hrpow]

/-- For a polynomially ergodic Markov kernel of order `m > 1 / 2` with stationary distribution
`π`, any measurable observable `f` satisfying `|f y| ≤ D` for all `y`, and any starting state `x`,
`|Bias(e_n)| = o(n^(-1/2))` as `n → ∞`. -/
public theorem isLittleO_abs_mcmcBias_of_isPolynomiallyErgodic {X : Type*} [MeasurableSpace X]
    {κ : Kernel X X} [IsMarkovKernel κ] {π : Measure X} {m : ℝ}
    (hpoly : IsPolynomiallyErgodic κ π m) (hm : 1 / 2 < m) {D : ℝ}
    {f : X → ℝ} (hf : Measurable f) (hfD : ∀ y, |f y| ≤ D) (x : X) :
    (fun n : ℕ ↦ |mcmcBias κ π (Measure.dirac x) f n|) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  let β : ℝ := min m (3 / 4)
  have hβ_half : 1 / 2 < β := lt_min hm (by norm_num)
  have hβ_pos : 0 < β := by linarith
  have hβ_lt_one : β < 1 := lt_of_le_of_lt (min_le_right m (3 / 4)) (by norm_num)
  have hpolyβ := hpoly.mono hβ_pos (min_le_left m (3 / 4))
  obtain ⟨_, hprob, _, M, hM_nonneg, hM_le⟩ := isPolynomiallyErgodic_iff.mp hpolyβ
  have hD_nonneg : 0 ≤ D := (abs_nonneg (f x)).trans (hfD x)
  let C : ℝ := 2 * D * M x / (1 - β)
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ_lt_one
  have hC_nonneg : 0 ≤ C :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hD_nonneg) (hM_nonneg x)) h1β_pos.le
  have htend : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-(β - 1 / 2))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(β - 1 / 2))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hβ_half)).comp tendsto_natCast_atTop_atTop
    simpa [mul_zero] using hpow.const_mul C
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  have hev := htend.eventually (Metric.ball_mem_nhds 0 hc)
  filter_upwards [eventually_ge_atTop 1, hev] with n hn hball
  have hbd := abs_mcmcBias_le_of_probTvDist_rpow_bound hf hfD (hM_nonneg x) ⟨hβ_pos, hβ_lt_one⟩
    hn (fun i hi ↦ hM_le x i (Finset.mem_Icc.mp hi).1)
  have hball_le : C * (n : ℝ) ^ (-(β - 1 / 2)) ≤ c := by
    have hnn : 0 ≤ C * (n : ℝ) ^ (-(β - 1 / 2)) :=
      mul_nonneg hC_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hball
    exact hball.le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrpow_eq : (n : ℝ) ^ (-β) = (n : ℝ) ^ (-(β - 1 / 2)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hn_pos]
    congr 1
    ring
  have hrpow_nonneg : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs, abs_of_nonneg hrpow_nonneg]
  calc |mcmcBias κ π (Measure.dirac x) f n|
      ≤ C * (n : ℝ) ^ (-β) := hbd
    _ = (C * (n : ℝ) ^ (-(β - 1 / 2))) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hrpow_eq]; ring
    _ ≤ c * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hball_le hrpow_nonneg

/-- For a polynomially ergodic Markov kernel of order `m > 1 / 2` with stationary distribution
`π`, any measurable observable `f` satisfying `|f y| ≤ D` for all `y`, and any starting state `x`,
`Bias(e_n) = o(1 / √n)` as `n → ∞`. -/
public theorem isLittleO_mcmcBias_inv_sqrt_of_isPolynomiallyErgodic {X : Type*} [MeasurableSpace X]
    {κ : Kernel X X} [IsMarkovKernel κ] {π : Measure X} {m : ℝ}
    (hpoly : IsPolynomiallyErgodic κ π m) (hm : 1 / 2 < m) {D : ℝ}
    {f : X → ℝ} (hf : Measurable f) (hfD : ∀ y, |f y| ≤ D) (x : X) :
    mcmcBias κ π (Measure.dirac x) f =o[atTop] (fun n : ℕ ↦ 1 / Real.sqrt n) := by
  have h := isLittleO_abs_mcmcBias_of_isPolynomiallyErgodic hpoly hm hf hfD x
  rw [Asymptotics.isLittleO_iff] at h ⊢
  intro c hc
  filter_upwards [eventually_ge_atTop 1, h hc] with n hn hbd
  rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs] at hbd
  have hrpow_nonneg : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hinv_sqrt : (n : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt n := by
    rw [Real.rpow_neg (Nat.cast_nonneg n), Real.sqrt_eq_rpow (n : ℝ), ← one_div]
  rw [abs_of_nonneg hrpow_nonneg, hinv_sqrt] at hbd
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt n)]
  exact hbd

private lemma remark_const_lt_253 :
    2 * (5 : ℝ) * 2 / (1 - (3 / 4 : ℝ)) * (100 : ℝ) ^ (-(3 / 4 : ℝ)) < 2.53 := by
  have h100 : (100 : ℝ) ^ (-(3 / 4 : ℝ)) = (10 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [show (100 : ℝ) = (10 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h10 : (10 : ℝ) ^ (-(3 / 2 : ℝ)) = (10 : ℝ)⁻¹ * (Real.sqrt 10)⁻¹ := by
    rw [show (-(3 / 2 : ℝ)) = -1 + -(1 / 2 : ℝ) by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_neg_one, Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow]
  have hval : 2 * (5 : ℝ) * 2 / (1 - (3 / 4 : ℝ)) * (100 : ℝ) ^ (-(3 / 4 : ℝ)) =
      8 / Real.sqrt 10 := by
    rw [h100, h10]
    ring
  rw [hval]
  have hsq : (8 / Real.sqrt 10) ^ 2 < (2.53 : ℝ) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq

/-- If `f` is measurable with `|f y| ≤ 5` for all `y` and `probTvDist ((κ ^ i) x) π ≤ 2 * i^(-3/4)`
for every `1 ≤ i ≤ 100` against a probability measure `π`, then the 100-step estimator bias started
at `x` satisfies `|Bias(e_100)| < 2.53`. -/
public theorem remark_bias_bound_hundred {X : Type*} [MeasurableSpace X]
    {κ : Kernel X X} [IsMarkovKernel κ] {π : Measure X} [IsProbabilityMeasure π]
    {f : X → ℝ} (hf : Measurable f) (hfD : ∀ y, |f y| ≤ 5) {x : X}
    (hTV : ∀ i ∈ Finset.Icc (1 : ℕ) 100, probTvDist ((κ ^ i) x) π ≤ 2 * (i : ℝ) ^ (-(3 / 4 : ℝ))) :
    |mcmcBias κ π (Measure.dirac x) f 100| < 2.53 := by
  have hbd := abs_mcmcBias_le_of_probTvDist_rpow_bound hf hfD (by norm_num : (0 : ℝ) ≤ 2)
    ⟨by norm_num, by norm_num⟩ (by decide : 1 ≤ 100) hTV
  exact lt_of_le_of_lt (by simpa using hbd) remark_const_lt_253

/-- If `f` is measurable with `|f y| ≤ 5` for all `y`, `probTvDist ((κ ^ i) x) π ≤ 2 * i^(-3/4)`
for every `1 ≤ i ≤ 100` against a probability measure `π`, and `100 * eVar[e_100] ≤ 4` under the
chain started at `x`, then `(e_100 - 3.44, e_100 + 3.44)` contains `∫ y, f y ∂π` with probability
at least `19 / 20`. -/
public theorem measureReal_mcmcEstimator_remark_hundred_ge {X : Type*} [MeasurableSpace X]
    {κ : Kernel X X} [IsMarkovKernel κ] {π : Measure X} [IsProbabilityMeasure π]
    {f : X → ℝ} (hf : Measurable f) (hfD : ∀ y, |f y| ≤ 5) {x : X}
    (hTV : ∀ i ∈ Finset.Icc (1 : ℕ) 100, probTvDist ((κ ^ i) x) π ≤ 2 * (i : ℝ) ^ (-(3 / 4 : ℝ)))
    (hvar : (100 : ℝ≥0∞) * eVar[mcmcEstimator f 100; markovChainLaw (Measure.dirac x) κ] ≤
      ENNReal.ofReal 4) :
    19 / 20 ≤ (markovChainLaw (Measure.dirac x) κ).real
      {ω | (∫ y, f y ∂π) ∈ Set.Ioo (mcmcEstimator f 100 ω - 3.44)
        (mcmcEstimator f 100 ω + 3.44)} := by
  set P := markovChainLaw (Measure.dirac x) κ
  set Y := mcmcEstimator f 100
  have hbias : |∫ ω, Y ω ∂P - ∫ y, f y ∂π| < 2.53 := by
    simpa [P, Y, mcmcBias_def] using remark_bias_bound_hundred hf hfD hTV
  have h2sqrt5 : 2 / Real.sqrt 5 + 2.53 < 3.44 := by
    have hsq : (2 / Real.sqrt 5) ^ 2 < (0.91 : ℝ) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hlt := lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
    linarith
  let c : NNReal := ⟨2 / Real.sqrt 5, by positivity⟩
  have hc_ne : c ≠ 0 := NNReal.coe_ne_zero.mp (show (2 / Real.sqrt 5 : ℝ) ≠ 0 by positivity)
  have hcheb :=
    meas_ge_le_evariance_div_sq (aestronglyMeasurable_mcmcEstimator (n := 100) (P := P) hf) hc_ne
  have hevar_le : eVar[Y; P] ≤ ENNReal.ofReal (4 / 100) := by
    have h100 : (100 : ℝ≥0∞) ≠ 0 := by norm_num
    have htop : (100 : ℝ≥0∞) ≠ ∞ := by norm_num
    calc eVar[Y; P]
        ≤ ENNReal.ofReal 4 / 100 := (ENNReal.le_div_iff_mul_le (Or.inl h100) (Or.inl htop)).mpr
          (by simpa [mul_comm] using hvar)
      _ = ENNReal.ofReal (4 / 100) := by
          rw [show (100 : ℝ≥0∞) = ENNReal.ofReal 100 by norm_num,
            ENNReal.ofReal_div_of_pos (by norm_num)]
  have hc2 : (c : ℝ≥0∞) ^ 2 = ENNReal.ofReal (4 / 5) := by
    have hsq : ((c : ℝ) ^ 2) = 4 / 5 := by
      change (2 / Real.sqrt 5) ^ 2 = 4 / 5
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow, hsq]
  have hcheb_le : P {ω | (c : ℝ) ≤ |Y ω - ∫ z, Y z ∂P|} ≤ ENNReal.ofReal (1 / 20) := by
    refine hcheb.trans ?_
    rw [hc2]
    refine (ENNReal.div_le_div_right hevar_le _).trans_eq ?_
    rw [← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
    norm_num
  have hsub : {ω | 3.44 ≤ |Y ω - ∫ y, f y ∂π|} ⊆ {ω | (c : ℝ) ≤ |Y ω - ∫ z, Y z ∂P|} := by
    intro ω hω
    change 3.44 ≤ |Y ω - ∫ y, f y ∂π| at hω
    change (c : ℝ) ≤ |Y ω - ∫ z, Y z ∂P|
    have htri : |Y ω - ∫ y, f y ∂π| ≤ |Y ω - ∫ z, Y z ∂P| + |∫ z, Y z ∂P - ∫ y, f y ∂π| :=
      abs_sub_le _ _ _
    have hc_coe : (c : ℝ) = 2 / Real.sqrt 5 := rfl
    rw [hc_coe]
    linarith
  have hbad : P {ω | 3.44 ≤ |Y ω - ∫ y, f y ∂π|} ≤ ENNReal.ofReal (1 / 20) :=
    (measure_mono hsub).trans hcheb_le
  have hcompl_eq : {ω | (∫ y, f y ∂π) ∈ Set.Ioo (Y ω - 3.44) (Y ω + 3.44)} =
      {ω | 3.44 ≤ |Y ω - ∫ y, f y ∂π|}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_compl_iff, not_le, abs_sub_lt_iff]
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; constructor <;> linarith
  have hmeas_bad : MeasurableSet {ω | 3.44 ≤ |Y ω - ∫ y, f y ∂π|} :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp ((measurable_mcmcEstimator hf).sub measurable_const))
  rw [measureReal_def, hcompl_eq, prob_compl_eq_one_sub hmeas_bad]
  have hprob_ge : ENNReal.ofReal (19 / 20) ≤ 1 - P {ω | 3.44 ≤ |Y ω - ∫ y, f y ∂π|} := by
    rw [show (19 / 20 : ℝ) = 1 - 1 / 20 by norm_num,
      ENNReal.ofReal_sub 1 (by norm_num), ENNReal.ofReal_one]
    exact tsub_le_tsub_left hbad 1
  have hne_top : 1 - P {ω | 3.44 ≤ |Y ω - ∫ y, f y ∂π|} ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hres := ENNReal.toReal_mono hne_top hprob_ge
  rwa [ENNReal.toReal_ofReal (by norm_num)] at hres

end Theorem4

end Papers.arxiv_2012_02816
