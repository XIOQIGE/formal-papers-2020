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

import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Non-Asymptotic MCMC Confidence Intervals

Formalization of the non-asymptotic Markov chain Monte Carlo confidence intervals from Section 3 of
Yu Hang Jiang, Tong Liu, Zhiya Lou, Jeffrey S. Rosenthal, Shanshan Shangguan, Fei Wang, and
Zixuan Wu, *MCMC Confidence Intervals and Biases* (`arXiv:2012.02816v2`,
`confbias.tex`, Section 3).

## Main declarations

- **Non-asymptotic Chebyshev-bias parameters**:
  `Papers.arxiv_2012_02816.theorem2Delta`, `Papers.arxiv_2012_02816.theorem2Delta_def`,
  `Papers.arxiv_2012_02816.theorem2Delta_zero_bias`,
  `Papers.arxiv_2012_02816.theorem2Delta_mem_Ico`,
  `Papers.arxiv_2012_02816.theorem2HalfWidth`, `Papers.arxiv_2012_02816.theorem2HalfWidth_def`,
  `Papers.arxiv_2012_02816.theorem2HalfWidth_eq_add`,
  `Papers.arxiv_2012_02816.theorem2HalfWidth_pos`,
  `Papers.arxiv_2012_02816.theorem2Delta_mul_theorem2HalfWidth`,
  `Papers.arxiv_2012_02816.theorem2HalfWidth_zero_bias`.
- **Non-asymptotic variance-and-bias confidence intervals (Theorem 2)**:
  `Papers.arxiv_2012_02816.measureReal_mcmcEstimator_theorem2_ci_ge_of_memLp`,
  `Papers.arxiv_2012_02816.measureReal_mcmcEstimator_theorem2_ci_ge`,
  `Papers.arxiv_2012_02816.hasLaw_measureReal_theorem2_ci_ge`.
- **Stationary and post-burn-in specializations (repaired Corollary 1)**:
  `Papers.arxiv_2012_02816.measureReal_mcmcEstimator_stationary_ci_ge`,
  `Papers.arxiv_2012_02816.measureReal_mcmcEstimator_stationary_init_ci_ge`,
  `Papers.arxiv_2012_02816.measureReal_mcmcBurnInEstimator_ci_ge`.
- **Counterexample for the after-$n$-steps stationarity statement (Corollary 1)**:
  `Papers.arxiv_2012_02816.corollary1CounterexamplePi`,
  `Papers.arxiv_2012_02816.corollary1CounterexamplePi_def`,
  `Papers.arxiv_2012_02816.instIsProbabilityMeasureCorollary1CounterexamplePi`,
  `Papers.arxiv_2012_02816.corollary1CounterexampleKernel`,
  `Papers.arxiv_2012_02816.corollary1CounterexampleKernel_apply`,
  `Papers.arxiv_2012_02816.instIsMarkovKernelCorollary1CounterexampleKernel`,
  `Papers.arxiv_2012_02816.corollary1CounterexampleObs`,
  `Papers.arxiv_2012_02816.corollary1CounterexampleObs_def`,
  `Papers.arxiv_2012_02816.corollary1CounterexampleKernel_invariant`,
  `Papers.arxiv_2012_02816.isIrreducible_corollary1CounterexampleKernel`,
  `Papers.arxiv_2012_02816.isPolynomiallyErgodic_corollary1CounterexampleKernel`,
  `Papers.arxiv_2012_02816.isErgodicMarkovChain_corollary1CounterexampleKernel`,
  `Papers.arxiv_2012_02816.corollary1CounterexampleKernel_pow_eq_pi`,
  `Papers.arxiv_2012_02816.corollary1CounterexampleKernel_pow_ten_comp`,
  `Papers.arxiv_2012_02816.corollary1Counterexample_map_shift_ten`,
  `Papers.arxiv_2012_02816.corollary1Counterexample_evariance_le`,
  `Papers.arxiv_2012_02816.corollary1_after_n_steps_counterexample`.
- **First-moment non-asymptotic confidence interval and shrinking remark (Theorem 3)**:
  `Papers.arxiv_2012_02816.measureReal_mcmcEstimator_l1_ci_ge`,
  `Papers.arxiv_2012_02816.antitone_and_tendsto_l1_ci_halfWidth`.

## Source correspondence

In `confbias.tex` (`arXiv:2012.02816v2`, Section 3):
- Lines 304–313 (Theorem 2 and parameter identities):
  `Papers.arxiv_2012_02816.theorem2Delta`, `Papers.arxiv_2012_02816.theorem2HalfWidth`,
  `Papers.arxiv_2012_02816.theorem2Delta_mem_Ico`,
  `Papers.arxiv_2012_02816.theorem2HalfWidth_eq_add`,
  `Papers.arxiv_2012_02816.theorem2Delta_mul_theorem2HalfWidth`,
  `Papers.arxiv_2012_02816.measureReal_mcmcEstimator_theorem2_ci_ge_of_memLp`,
  `Papers.arxiv_2012_02816.measureReal_mcmcEstimator_theorem2_ci_ge`, and
  `Papers.arxiv_2012_02816.hasLaw_measureReal_theorem2_ci_ge`.
- Lines 344–363 (Corollary 1, repaired statements and counterexample):
  `Papers.arxiv_2012_02816.measureReal_mcmcEstimator_stationary_ci_ge`,
  `Papers.arxiv_2012_02816.measureReal_mcmcEstimator_stationary_init_ci_ge`,
  `Papers.arxiv_2012_02816.measureReal_mcmcBurnInEstimator_ci_ge`, and
  `Papers.arxiv_2012_02816.corollary1_after_n_steps_counterexample`.
- Lines 382–412 (Theorem 3 and shrinking interval remark):
  `Papers.arxiv_2012_02816.measureReal_mcmcEstimator_l1_ci_ge` and
  `Papers.arxiv_2012_02816.antitone_and_tendsto_l1_ci_halfWidth`.

## Formalization Notes

In `arXiv:2012.02816v2` (`confbias.tex`, Section 3, lines 344–363),
Corollary 1 is stated under the hypothesis that the Markov chain "is in stationarity after $n$
steps," and its proof concludes that $|\mathrm{E}(e_n) - \pi(h)| = 0$. When $e_n = \frac{1}{n}
\sum_{i=1}^n h(X_i)$ averages over steps $1, \dots, n$, reaching $\pi$ only at time $n$ does not
make the earlier marginals $\pi$ or annihilate the bias of $e_n$.
`Papers.arxiv_2012_02816.corollary1_after_n_steps_counterexample` exhibits a finite-state
$\pi$-irreducible, polynomially ergodic Markov chain on `Fin 11` that reaches exact stationarity
after $n = 10$ steps from $X_0 = 10$, satisfies the variance bound with $B = \frac{1}{2\sqrt{10}}$,
yet achieves coverage $0 < 1 - \frac{1}{20}$ at $\alpha = \frac{1}{20}$. The sharp valid conclusions
are captured by `measureReal_mcmcEstimator_stationary_ci_ge` (requiring stationary
marginals across steps $1, \dots, n$) and `measureReal_mcmcBurnInEstimator_ci_ge`
(post-burn-in averaging starting after $m$ steps once $(\kappa^m) \circ_m \nu = \pi$).
-/

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2012_02816

/-! ### 1. Non-Asymptotic Parameters and Algebraic Identities -/

section Parameters

/-- The bias-allocation parameter
$\delta = \frac{C}{\frac{B}{\sqrt{n\alpha}} + C} \in [0, 1)$ used in the non-asymptotic
Chebyshev confidence interval. -/
@[expose] public noncomputable def theorem2Delta (n : ℕ) (B C α : ℝ) : ℝ :=
  C / (B / Real.sqrt (n * α) + C)

/-- Definitional unfolding of `Papers.arxiv_2012_02816.theorem2Delta`. -/
public theorem theorem2Delta_def (n : ℕ) (B C α : ℝ) :
    theorem2Delta n B C α = C / (B / Real.sqrt (n * α) + C) := rfl

/-- When the bias bound vanishes ($C = 0$), `Papers.arxiv_2012_02816.theorem2Delta` equals $0$. -/
@[simp, grind =]
public theorem theorem2Delta_zero_bias (n : ℕ) (B α : ℝ) : theorem2Delta n B 0 α = 0 := by
  simp [theorem2Delta_def]

/-- For $0 < n$, $0 < B$, $0 \le C$, and $\alpha \in (0, 1)$, the parameter
`Papers.arxiv_2012_02816.theorem2Delta n B C α` lies in $[0, 1)$. -/
public theorem theorem2Delta_mem_Ico {n : ℕ} (hn : 0 < n) {B C α : ℝ} (hB : 0 < B)
    (hC : 0 ≤ C) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    theorem2Delta n B C α ∈ Set.Ico 0 1 := by
  have hsqrt : 0 < Real.sqrt (n * α) := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) hα.1)
  have hq : 0 < B / Real.sqrt (n * α) := div_pos hB hsqrt
  have hden : 0 < B / Real.sqrt (n * α) + C := add_pos_of_pos_of_nonneg hq hC
  rw [theorem2Delta_def, Set.mem_Ico]
  exact ⟨div_nonneg hC hden.le, (div_lt_one hden).mpr (lt_add_of_pos_left C hq)⟩

/-- Half-width $a_n = \frac{B}{\sqrt{n\alpha}(1 - \delta)}$ of the non-asymptotic Chebyshev
confidence interval. -/
@[expose] public noncomputable def theorem2HalfWidth (n : ℕ) (B C α : ℝ) : ℝ :=
  B / (Real.sqrt (n * α) * (1 - theorem2Delta n B C α))

/-- Definitional unfolding of `Papers.arxiv_2012_02816.theorem2HalfWidth`. -/
public theorem theorem2HalfWidth_def (n : ℕ) (B C α : ℝ) :
    theorem2HalfWidth n B C α = B / (Real.sqrt (n * α) * (1 - theorem2Delta n B C α)) := rfl

/-- Closed-form additive decomposition $a_n = \frac{B}{\sqrt{n\alpha}} + C$ for
`theorem2HalfWidth` when $0 < n$, $0 < B$, $0 \le C$, and $\alpha \in (0, 1)$. -/
public theorem theorem2HalfWidth_eq_add {n : ℕ} (hn : 0 < n) {B C α : ℝ} (hB : 0 < B)
    (hC : 0 ≤ C) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    theorem2HalfWidth n B C α = B / Real.sqrt (n * α) + C := by
  have hsqrt : 0 < Real.sqrt (n * α) := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) hα.1)
  have hden : 0 < B / Real.sqrt (n * α) + C := add_pos_of_pos_of_nonneg (div_pos hB hsqrt) hC
  have hsqrt_ne : Real.sqrt (n * α) ≠ 0 := hsqrt.ne'
  have hB_ne : B ≠ 0 := hB.ne'
  have hden_ne : B / Real.sqrt (n * α) + C ≠ 0 := hden.ne'
  rw [theorem2HalfWidth_def, theorem2Delta_def]
  field_simp
  rw [add_sub_cancel_right, div_self hB_ne]

/-- Positivity of `Papers.arxiv_2012_02816.theorem2HalfWidth` when $0 < n$, $0 < B$, $0 \le C$, and
$\alpha \in (0, 1)$. -/
public theorem theorem2HalfWidth_pos {n : ℕ} (hn : 0 < n) {B C α : ℝ} (hB : 0 < B)
    (hC : 0 ≤ C) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < theorem2HalfWidth n B C α := by
  rw [theorem2HalfWidth_eq_add hn hB hC hα]
  exact add_pos_of_pos_of_nonneg
    (div_pos hB (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) hα.1))) hC

/-- Fundamental allocation identity $\delta a_n = C$ when $0 < n$, $0 < B$, $0 \le C$, and
$\alpha \in (0, 1)$. -/
public theorem theorem2Delta_mul_theorem2HalfWidth {n : ℕ} (hn : 0 < n) {B C α : ℝ} (hB : 0 < B)
    (hC : 0 ≤ C) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    theorem2Delta n B C α * theorem2HalfWidth n B C α = C := by
  have hsqrt : 0 < Real.sqrt (n * α) := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) hα.1)
  have hden : B / Real.sqrt (n * α) + C ≠ 0 :=
    (add_pos_of_pos_of_nonneg (div_pos hB hsqrt) hC).ne'
  rw [theorem2HalfWidth_eq_add hn hB hC hα, theorem2Delta_def, div_mul_cancel₀ _ hden]

/-- When $C = 0$ (and $0 < n$, $0 < B$, $\alpha \in (0, 1)$), the half-width reduces to
$B / \sqrt{n\alpha}$. -/
@[simp]
public theorem theorem2HalfWidth_zero_bias {n : ℕ} (hn : 0 < n) {B α : ℝ} (hB : 0 < B)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    theorem2HalfWidth n B 0 α = B / Real.sqrt (n * α) := by
  rw [theorem2HalfWidth_eq_add hn hB le_rfl hα, add_zero]

private lemma rpow_neg_half_mul_rpow_neg_half_mul (n : ℕ) {B α : ℝ} (hα : 0 ≤ α) :
    (n : ℝ) ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 2 : ℝ)) * B = B / Real.sqrt (n * α) := by
  have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [Real.sqrt_eq_rpow, Real.mul_rpow hn_nonneg hα,
    Real.rpow_neg hn_nonneg, Real.rpow_neg hα]
  ring

end Parameters

/-! ### 2. Non-Asymptotic Chebyshev-Bias Confidence Intervals -/

section NonAsymptoticChebyshev

private lemma abs_sub_lt_iff_mem_Ioo (e c r : ℝ) :
    |e - c| < r ↔ c ∈ Set.Ioo (e - r) (e + r) := by
  rw [Set.mem_Ioo, abs_sub_comm, abs_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Non-asymptotic conservative $1 - \alpha$ confidence interval from an $L^2$ variance bound
$n \cdot \mathrm{Var}[e_n] \le B^2$ and a bias bound $|\mathrm{Bias}(e_n)| \le C$. -/
public theorem measureReal_mcmcEstimator_theorem2_ci_ge_of_memLp {X : Type*} [MeasurableSpace X]
    {κ : Kernel X X} [IsMarkovKernel κ] {π ν : Measure X} [IsProbabilityMeasure ν]
    {h : X → ℝ} {n : ℕ} (hn : 0 < n) {B C α : ℝ} (hB : 0 < B) (hC : 0 ≤ C)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hLp : MemLp (mcmcEstimator h n) 2 (markovChainLaw ν κ))
    (hVar : (n : ℝ) * Var[mcmcEstimator h n; markovChainLaw ν κ] ≤ B ^ 2)
    (hBias : |mcmcBias κ π ν h n| ≤ C) :
    1 - α ≤ (markovChainLaw ν κ).real {ω | (∫ x, h x ∂π) ∈
      Set.Ioo (mcmcEstimator h n ω - theorem2HalfWidth n B C α)
        (mcmcEstimator h n ω + theorem2HalfWidth n B C α)} := by
  set P := markovChainLaw ν κ
  set e := mcmcEstimator h n
  set m := ∫ x, h x ∂π
  set a := theorem2HalfWidth n B C α
  have hna_pos : 0 < (n : ℝ) * α := mul_pos (Nat.cast_pos.mpr hn) hα.1
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) * α) := Real.sqrt_pos.mpr hna_pos
  set c := B / Real.sqrt ((n : ℝ) * α)
  have hc_pos : 0 < c := div_pos hB hsqrt_pos
  have ha_eq : a = c + C := theorem2HalfWidth_eq_add hn hB hC hα
  have hbias' : |P[e] - m| ≤ C := by
    rw [mcmcBias_def] at hBias
    exact hBias
  have hsub_set : {ω | a ≤ |e ω - m|} ⊆ {ω | c ≤ |e ω - P[e]|} := by
    intro ω hω
    change a ≤ |e ω - m| at hω
    change c ≤ |e ω - P[e]|
    have htri : |e ω - m| ≤ |e ω - P[e]| + |P[e] - m| := abs_sub_le (e ω) (P[e]) m
    linarith
  have hcheb : P {ω | c ≤ |e ω - P[e]|} ≤ ENNReal.ofReal (Var[e; P] / c ^ 2) :=
    meas_ge_le_variance_div_sq hLp hc_pos
  have hdiv_le : Var[e; P] / c ^ 2 ≤ α := by
    have hsq : c ^ 2 = B ^ 2 / ((n : ℝ) * α) := by
      simp only [c, div_pow, Real.sq_sqrt hna_pos.le]
    have hB2_pos : 0 < B ^ 2 := sq_pos_of_pos hB
    rw [hsq]
    have heq : Var[e; P] / (B ^ 2 / ((n : ℝ) * α)) = ((n : ℝ) * Var[e; P]) * α / B ^ 2 := by
      field_simp
    rw [heq, div_le_iff₀ hB2_pos]
    calc ((n : ℝ) * Var[e; P]) * α
        ≤ B ^ 2 * α := mul_le_mul_of_nonneg_right hVar hα.1.le
      _ = α * B ^ 2 := mul_comm _ _
  have htail_enn : P {ω | a ≤ |e ω - m|} ≤ ENNReal.ofReal α :=
    (measure_mono hsub_set).trans (hcheb.trans (ENNReal.ofReal_le_ofReal hdiv_le))
  have htail_real : P.real {ω | a ≤ |e ω - m|} ≤ α := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hα.1.le htail_enn
  have hnull : NullMeasurableSet {ω | a ≤ |e ω - m|} P := by
    have hae : AEMeasurable (fun ω ↦ |e ω - m|) P :=
      continuous_abs.measurable.comp_aemeasurable
        (hLp.aestronglyMeasurable.aemeasurable.sub_const m)
    exact nullMeasurableSet_le aemeasurable_const hae
  have hcompl_eq : {ω | a ≤ |e ω - m|}ᶜ = {ω | m ∈ Set.Ioo (e ω - a) (e ω + a)} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    exact abs_sub_lt_iff_mem_Ioo (e ω) m a
  rw [← hcompl_eq, measureReal_compl₀ hnull, probReal_univ]
  linarith

/-- Non-asymptotic conservative $1 - \alpha$ confidence interval from an extended-variance bound
$n \cdot \mathrm{eVar}[e_n] \le \mathrm{ofReal}(B^2)$ and a bias bound $|\mathrm{Bias}(e_n)| \le C$.
-/
public theorem measureReal_mcmcEstimator_theorem2_ci_ge {X : Type*} [MeasurableSpace X]
    {κ : Kernel X X} [IsMarkovKernel κ] {π ν : Measure X} [IsProbabilityMeasure ν]
    {h : X → ℝ} (hh : Measurable h) {n : ℕ} (hn : 0 < n) {B C α : ℝ} (hB : 0 < B)
    (hC : 0 ≤ C) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hVar : (n : ℝ≥0∞) * eVar[mcmcEstimator h n; markovChainLaw ν κ] ≤ ENNReal.ofReal (B ^ 2))
    (hBias : |mcmcBias κ π ν h n| ≤ C) :
    1 - α ≤ (markovChainLaw ν κ).real {ω | (∫ x, h x ∂π) ∈
      Set.Ioo (mcmcEstimator h n ω - theorem2HalfWidth n B C α)
        (mcmcEstimator h n ω + theorem2HalfWidth n B C α)} := by
  obtain ⟨hLp, hVarReal⟩ :=
    (mul_evariance_le_ofReal_sq_iff (aestronglyMeasurable_mcmcEstimator hh) hn).mp hVar
  exact measureReal_mcmcEstimator_theorem2_ci_ge_of_memLp hn hB hC hα hLp hVarReal hBias

/-- Transfer of the non-asymptotic variance-and-bias confidence interval to any process
`X_proc : ℕ → Ω → X` on `(Ω, P)` with `HasLaw (fun ω i ↦ X_proc i ω) (markovChainLaw ν κ) P`. -/
public theorem hasLaw_measureReal_theorem2_ci_ge {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {X_proc : ℕ → Ω → X} {κ : Kernel X X} [IsMarkovKernel κ]
    {π ν : Measure X} [IsProbabilityMeasure ν]
    (hX : HasLaw (fun ω i ↦ X_proc i ω) (markovChainLaw ν κ) P)
    {h : X → ℝ} (hh : Measurable h) {n : ℕ} (hn : 0 < n) {B C α : ℝ} (hB : 0 < B)
    (hC : 0 ≤ C) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hVar : (n : ℝ≥0∞) * eVar[fun ω ↦ mcmcEstimator h n (fun i ↦ X_proc i ω); P] ≤
      ENNReal.ofReal (B ^ 2))
    (hBias : |(∫ ω, mcmcEstimator h n (fun i ↦ X_proc i ω) ∂P) - ∫ x, h x ∂π| ≤ C) :
    1 - α ≤ P.real {ω | (∫ x, h x ∂π) ∈
      Set.Ioo (mcmcEstimator h n (fun i ↦ X_proc i ω) - theorem2HalfWidth n B C α)
        (mcmcEstimator h n (fun i ↦ X_proc i ω) + theorem2HalfWidth n B C α)} := by
  set f := mcmcEstimator h n
  set m := ∫ x, h x ∂π
  set a := theorem2HalfWidth n B C α
  have hf_meas : Measurable f := measurable_mcmcEstimator hh
  have hf_aesm : AEStronglyMeasurable f (markovChainLaw ν κ) := hf_meas.aestronglyMeasurable
  have hint_eq : ∫ ω, f (fun i ↦ X_proc i ω) ∂P = ∫ ω', f ω' ∂(markovChainLaw ν κ) :=
    hX.integral_comp hf_aesm
  have hevar_eq : eVar[fun ω ↦ f (fun i ↦ X_proc i ω); P] = eVar[f; markovChainLaw ν κ] := by
    rw [evariance_eq_lintegral_ofReal, evariance_eq_lintegral_ofReal]
    have hmean : P[fun ω ↦ f (fun i ↦ X_proc i ω)] = (markovChainLaw ν κ)[f] := hint_eq
    simp_rw [hmean]
    exact hX.lintegral_comp ((hf_meas.sub_const _).pow_const 2).ennreal_ofReal.aemeasurable
  have hBias' : |mcmcBias κ π ν h n| ≤ C := by
    rwa [mcmcBias_def, ← hint_eq]
  have hVar' : (n : ℝ≥0∞) * eVar[f; markovChainLaw ν κ] ≤ ENNReal.ofReal (B ^ 2) := by
    rwa [← hevar_eq]
  have hci := measureReal_mcmcEstimator_theorem2_ci_ge hh hn hB hC hα hVar' hBias'
  have hs_meas : MeasurableSet {ω' : ℕ → X | m ∈ Set.Ioo (f ω' - a) (f ω' + a)} := by
    have hset : {ω' : ℕ → X | m ∈ Set.Ioo (f ω' - a) (f ω' + a)} =
        {ω' : ℕ → X | f ω' - a < m} ∩ {ω' : ℕ → X | m < f ω' + a} := by
      ext ω'
      simp [Set.mem_Ioo]
    rw [hset]
    exact (measurableSet_lt (hf_meas.sub_const a) measurable_const).inter
      (measurableSet_lt measurable_const (hf_meas.add_const a))
  have hreal_eq := hX.measureReal_eq hs_meas
  simpa only [f, m, a] using hci.trans_eq hreal_eq.symm

end NonAsymptoticChebyshev

/-! ### 3. Repaired Stationary and Post-Burn-In Confidence Intervals -/

section RepairedCorollary1

/-- Repaired stationary-marginal non-asymptotic confidence interval: if every marginal at steps
$1, \dots, n$ equals $\pi$, then the bias of `mcmcEstimator h n` vanishes and the interval
$(e_n - n^{-1/2} \alpha^{-1/2} B,\ e_n + n^{-1/2} \alpha^{-1/2} B)$ has coverage at least
$1 - \alpha$. -/
public theorem measureReal_mcmcEstimator_stationary_ci_ge {X : Type*} [MeasurableSpace X]
    {κ : Kernel X X} [IsMarkovKernel κ] {π ν : Measure X} [IsProbabilityMeasure ν]
    {h : X → ℝ} (hh : Integrable h π) {n : ℕ} (hn : 0 < n)
    (hstat : ∀ i ∈ Finset.Icc 1 n, (κ ^ i : Kernel X X) ∘ₘ ν = π)
    {B α : ℝ} (hB : 0 < B) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hVar : (n : ℝ≥0∞) * eVar[mcmcEstimator h n; markovChainLaw ν κ] ≤ ENNReal.ofReal (B ^ 2)) :
    1 - α ≤ (markovChainLaw ν κ).real {ω | (∫ x, h x ∂π) ∈
      Set.Ioo (mcmcEstimator h n ω - (n : ℝ) ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 2 : ℝ)) * B)
        (mcmcEstimator h n ω + (n : ℝ) ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 2 : ℝ)) * B)} := by
  have heval_int : ∀ i ∈ Finset.Icc 1 n,
      Integrable (fun ω : ℕ → X ↦ h (ω i)) (markovChainLaw ν κ) := fun i hi ↦
    integrable_eval_markovChainLaw (by rw [hstat i hi]; exact hh)
  have hest_int : Integrable (mcmcEstimator h n) (markovChainLaw ν κ) :=
    integrable_mcmcEstimator_of_integrable_eval heval_int
  obtain ⟨hLp, hVarReal⟩ :=
    (mul_evariance_le_ofReal_sq_iff hest_int.aestronglyMeasurable hn).mp hVar
  have hmean_eq : ∫ ω, mcmcEstimator h n ω ∂(markovChainLaw ν κ) = ∫ x, h x ∂π := by
    rw [integral_mcmcEstimator_eq heval_int]
    have hterm : ∀ i ∈ Finset.Icc 1 n,
        ∫ ω, h (ω i) ∂(markovChainLaw ν κ) = ∫ x, h x ∂π := fun i hi ↦ by
      have hhi : Integrable h ((κ ^ i : Kernel X X) ∘ₘ ν) := by rw [hstat i hi]; exact hh
      rw [integral_eval_markovChainLaw hhi, hstat i hi]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]
  have hBias : |mcmcBias κ π ν h n| ≤ 0 := by
    rw [mcmcBias_def, hmean_eq, sub_self, abs_zero]
  have hci := measureReal_mcmcEstimator_theorem2_ci_ge_of_memLp hn hB le_rfl hα hLp hVarReal hBias
  rwa [theorem2HalfWidth_zero_bias hn hB hα,
    ← rpow_neg_half_mul_rpow_neg_half_mul n hα.1.le] at hci

/-- Specialization of `measureReal_mcmcEstimator_stationary_ci_ge` when the chain
starts directly in a $\kappa$-invariant probability measure $\pi$. -/
public theorem measureReal_mcmcEstimator_stationary_init_ci_ge {X : Type*} [MeasurableSpace X]
    {κ : Kernel X X} [IsMarkovKernel κ] {π : Measure X} [IsProbabilityMeasure π]
    (hinv : κ.Invariant π) {h : X → ℝ} (hh : Integrable h π) {n : ℕ} (hn : 0 < n)
    {B α : ℝ} (hB : 0 < B) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hVar : (n : ℝ≥0∞) * eVar[mcmcEstimator h n; markovChainLaw π κ] ≤ ENNReal.ofReal (B ^ 2)) :
    1 - α ≤ (markovChainLaw π κ).real {ω | (∫ x, h x ∂π) ∈
      Set.Ioo (mcmcEstimator h n ω - (n : ℝ) ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 2 : ℝ)) * B)
        (mcmcEstimator h n ω + (n : ℝ) ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 2 : ℝ)) * B)} :=
  measureReal_mcmcEstimator_stationary_ci_ge hh hn (fun i _ ↦ hinv.pow_comp i) hB hα hVar

/-- Repaired post-burn-in non-asymptotic confidence interval: if $(\kappa^m) \circ_m \nu = \pi$
for a $\kappa$-invariant measure $\pi$, then for any sample count $n > 0$ the post-burn-in
estimator `Papers.arxiv_2012_02816.mcmcBurnInEstimator h m n` satisfies the $1 - \alpha$ confidence
bound. -/
public theorem measureReal_mcmcBurnInEstimator_ci_ge {X : Type*} [MeasurableSpace X]
    {κ : Kernel X X} [IsMarkovKernel κ] {π ν : Measure X} [IsProbabilityMeasure ν]
    {m n : ℕ} (hm : (κ ^ m : Kernel X X) ∘ₘ ν = π) (hinv : κ.Invariant π)
    {h : X → ℝ} (hh : Integrable h π) (hn : 0 < n) {B α : ℝ} (hB : 0 < B)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hVar : (n : ℝ≥0∞) * eVar[mcmcBurnInEstimator h m n; markovChainLaw ν κ] ≤
      ENNReal.ofReal (B ^ 2)) :
    1 - α ≤ (markovChainLaw ν κ).real {ω | (∫ x, h x ∂π) ∈
      Set.Ioo (mcmcBurnInEstimator h m n ω - (n : ℝ) ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 2 : ℝ)) * B)
        (mcmcBurnInEstimator h m n ω + (n : ℝ) ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 2 : ℝ)) * B)} := by
  have hπ_prob : IsProbabilityMeasure π := hm ▸ inferInstance
  set P := markovChainLaw ν κ
  set Pπ := markovChainLaw π κ
  set φ : (ℕ → X) → (ℕ → X) := (TauCeti.Probability.shift X)^[m]
  have hmap : P.map φ = Pπ := by
    rw [Measure.markovChainLaw_map_shift_iterate, hm]
  have hφ_law : HasLaw φ Pπ P := ⟨(measurable_shift_iterate m).aemeasurable, hmap⟩
  have he_int : Integrable (mcmcEstimator h n) Pπ := integrable_mcmcEstimator_stationary hinv hh
  have he_aesm : AEStronglyMeasurable (mcmcEstimator h n) Pπ := he_int.aestronglyMeasurable
  have hcomp : mcmcBurnInEstimator h m n = fun ω ↦ mcmcEstimator h n (φ ω) := by
    ext ω
    rw [mcmcBurnInEstimator_def]
  have hmean_eq : P[mcmcBurnInEstimator h m n] = Pπ[mcmcEstimator h n] := by
    rw [hcomp]
    exact hφ_law.integral_comp he_aesm
  have hevar_eq : eVar[mcmcBurnInEstimator h m n; P] = eVar[mcmcEstimator h n; Pπ] := by
    rw [hcomp, evariance_eq_lintegral_ofReal, evariance_eq_lintegral_ofReal]
    have hmean' : P[fun ω ↦ mcmcEstimator h n (φ ω)] = Pπ[mcmcEstimator h n] := by
      rw [← hcomp]; exact hmean_eq
    simp_rw [hmean']
    exact hφ_law.lintegral_comp ((he_aesm.aemeasurable.sub_const _).pow_const 2).ennreal_ofReal
  have hVar' : (n : ℝ≥0∞) * eVar[mcmcEstimator h n; Pπ] ≤ ENNReal.ofReal (B ^ 2) := by
    rwa [← hevar_eq]
  have hci := measureReal_mcmcEstimator_stationary_init_ci_ge hinv hh hn hB hα hVar'
  set r := (n : ℝ) ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 2 : ℝ)) * B
  set S : Set (ℕ → X) :=
    {ω' | (∫ x, h x ∂π) ∈ Set.Ioo (mcmcEstimator h n ω' - r) (mcmcEstimator h n ω' + r)}
  have hS_null : NullMeasurableSet S Pπ := by
    have hset : S = {ω' | mcmcEstimator h n ω' - r < ∫ x, h x ∂π} ∩
        {ω' | ∫ x, h x ∂π < mcmcEstimator h n ω' + r} := by
      ext ω'
      simp [S, Set.mem_Ioo]
    rw [hset]
    exact (nullMeasurableSet_lt (he_aesm.aemeasurable.sub_const r) aemeasurable_const).inter
      (nullMeasurableSet_lt aemeasurable_const (he_aesm.aemeasurable.add_const r))
  have hpre : φ ⁻¹' S = {ω | (∫ x, h x ∂π) ∈
      Set.Ioo (mcmcBurnInEstimator h m n ω - r) (mcmcBurnInEstimator h m n ω + r)} := by
    ext ω
    simp [S, hcomp]
  have hreal_eq : Pπ.real S = P.real (φ ⁻¹' S) := by
    rw [measureReal_def, measureReal_def, ← hmap,
      Measure.map_apply₀ hφ_law.aemeasurable (by rwa [hmap])]
  rw [← hpre, ← hreal_eq]
  exact hci

end RepairedCorollary1

/-! ### 4. Counterexample for After-$n$-Steps Stationarity -/

section Counterexample

/-- Stationary distribution $\pi = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ on `Fin 11` for the
after-$n$-steps stationarity counterexample. -/
@[expose] public noncomputable def corollary1CounterexamplePi : Measure (Fin 11) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

/-- Definitional unfolding of `Papers.arxiv_2012_02816.corollary1CounterexamplePi`. -/
public theorem corollary1CounterexamplePi_def :
    corollary1CounterexamplePi =
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1 := rfl

/-- `Papers.arxiv_2012_02816.corollary1CounterexamplePi` is a probability measure on `Fin 11`. -/
public instance instIsProbabilityMeasureCorollary1CounterexamplePi :
    IsProbabilityMeasure corollary1CounterexamplePi := by
  refine ⟨?_⟩
  simp [corollary1CounterexamplePi_def, ENNReal.inv_two_add_inv_two]

/-- Markov transition kernel on `Fin 11` sending $0, 1 \mapsto \pi$ and $k \mapsto \delta_{k-1}$
for $2 \le k \le 10$. -/
@[expose] public noncomputable def corollary1CounterexampleKernel : Kernel (Fin 11) (Fin 11) :=
  Kernel.mk
    (fun x : Fin 11 ↦
      if x.val ≤ 1 then corollary1CounterexamplePi else Measure.dirac ⟨x.val - 1, by omega⟩)
    (measurable_of_finite _)

/-- Pointwise evaluation formula for `Papers.arxiv_2012_02816.corollary1CounterexampleKernel`. -/
@[simp, grind =]
public theorem corollary1CounterexampleKernel_apply (x : Fin 11) :
    corollary1CounterexampleKernel x =
      if x.val ≤ 1 then corollary1CounterexamplePi else Measure.dirac ⟨x.val - 1, by omega⟩ := by
  rw [corollary1CounterexampleKernel, Kernel.coe_mk]

/-- `Papers.arxiv_2012_02816.corollary1CounterexampleKernel` is a Markov kernel on `Fin 11`. -/
public instance instIsMarkovKernelCorollary1CounterexampleKernel :
    IsMarkovKernel corollary1CounterexampleKernel := by
  refine ⟨fun x ↦ ?_⟩
  rw [corollary1CounterexampleKernel_apply]
  split_ifs <;> infer_instance

/-- Observable $h(0) = 0$ and $h(x) = 1$ ($x \neq 0$) on `Fin 11`. -/
@[expose] public def corollary1CounterexampleObs (x : Fin 11) : ℝ :=
  if x = 0 then 0 else 1

/-- Definitional unfolding of `Papers.arxiv_2012_02816.corollary1CounterexampleObs`. -/
public theorem corollary1CounterexampleObs_def (x : Fin 11) :
    corollary1CounterexampleObs x = if x = 0 then 0 else 1 := rfl

/-- Measurability of `Papers.arxiv_2012_02816.corollary1CounterexampleObs`. -/
@[fun_prop]
public theorem measurable_corollary1CounterexampleObs : Measurable corollary1CounterexampleObs :=
  measurable_of_finite corollary1CounterexampleObs

/-- Stationarity of `corollary1CounterexamplePi` under `corollary1CounterexampleKernel`. -/
public theorem corollary1CounterexampleKernel_invariant :
    corollary1CounterexampleKernel.Invariant corollary1CounterexamplePi := by
  change corollary1CounterexampleKernel ∘ₘ corollary1CounterexamplePi =
    corollary1CounterexamplePi
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), corollary1CounterexamplePi_def,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
    lintegral_dirac]
  simp only [corollary1CounterexampleKernel_apply, Fin.val_zero, Fin.val_one, Nat.zero_le, le_refl,
    ↓reduceIte, smul_eq_mul]
  have hhalf : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by simp [one_div, ENNReal.inv_two_add_inv_two]
  rw [← add_mul, hhalf, one_mul, corollary1CounterexamplePi_def]

private lemma corollary1CounterexampleKernel_pow_eq_pi_of_le :
    ∀ k : ℕ, 1 ≤ k → ∀ x : Fin 11, x.val ≤ k →
      (corollary1CounterexampleKernel ^ k) x = corollary1CounterexamplePi
  | 0, hk, _, _ => absurd hk (by omega)
  | 1, _, x, hx => by
    rw [pow_one, corollary1CounterexampleKernel_apply, ite_eq_left_iff]
    exact fun hnot ↦ absurd hx hnot
  | k + 2, _, x, hx => by
    rw [show k + 2 = (k + 1) + 1 from rfl, Kernel.pow_add, pow_one, Kernel.comp_apply,
      corollary1CounterexampleKernel_apply]
    split_ifs with h1
    · rw [corollary1CounterexampleKernel_invariant.pow_comp]
    · rw [Measure.dirac_bind (corollary1CounterexampleKernel ^ (k + 1)).measurable]
      exact corollary1CounterexampleKernel_pow_eq_pi_of_le (k + 1) (by omega)
        ⟨x.val - 1, by omega⟩ (by simp; omega)

/-- For all $k \ge 10$ and every state $x \in \mathrm{Fin}\ 11$, the $k$-step transition law of
`corollary1CounterexampleKernel` equals `corollary1CounterexamplePi`. -/
public theorem corollary1CounterexampleKernel_pow_eq_pi {k : ℕ} (hk : 10 ≤ k) (x : Fin 11) :
    (corollary1CounterexampleKernel ^ k) x = corollary1CounterexamplePi :=
  corollary1CounterexampleKernel_pow_eq_pi_of_le k (by omega) x (by omega)

/-- Exact $\pi$-irreducibility of `corollary1CounterexampleKernel`. -/
public theorem isIrreducible_corollary1CounterexampleKernel :
    Kernel.IsIrreducible corollary1CounterexamplePi corollary1CounterexampleKernel := by
  refine ⟨fun A _ hA x ↦ ⟨10, ?_⟩⟩
  rwa [corollary1CounterexampleKernel_pow_eq_pi le_rfl x]

/-- Polynomial ergodicity of order $1$ for `corollary1CounterexampleKernel`. -/
public theorem isPolynomiallyErgodic_corollary1CounterexampleKernel :
    IsPolynomiallyErgodic corollary1CounterexampleKernel corollary1CounterexamplePi 1 := by
  refine isPolynomiallyErgodic_iff.mpr ⟨one_pos, inferInstance,
    corollary1CounterexampleKernel_invariant, fun _ ↦ 10, fun _ ↦ by norm_num, fun x n hn ↦ ?_⟩
  by_cases h10 : 10 ≤ n
  · rw [corollary1CounterexampleKernel_pow_eq_pi h10 x, probTvDist_self]
    positivity
  · have hn_le : (n : ℝ) ≤ 10 := by exact_mod_cast (show n ≤ 10 by omega)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1 : 1 ≤ (10 : ℝ) * (n : ℝ) ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ hn_pos, one_mul]
      exact hn_le
    exact (probTvDist_le_one _ _).trans h1

/-- Ergodicity of `corollary1CounterexampleKernel` in the sense of
`Papers.arxiv_2012_02816.IsErgodicMarkovChain`. -/
public theorem isErgodicMarkovChain_corollary1CounterexampleKernel :
    IsErgodicMarkovChain corollary1CounterexampleKernel corollary1CounterexamplePi :=
  isPolynomiallyErgodic_corollary1CounterexampleKernel.isErgodicMarkovChain

/-- From initial state $10$, the marginal distribution after $n = 10$ steps is
`corollary1CounterexamplePi`. -/
public theorem corollary1CounterexampleKernel_pow_ten_comp :
    (corollary1CounterexampleKernel ^ 10 : Kernel (Fin 11) (Fin 11)) ∘ₘ Measure.dirac 10 =
      corollary1CounterexamplePi := by
  rw [Measure.dirac_bind (corollary1CounterexampleKernel ^ 10).measurable,
    corollary1CounterexampleKernel_pow_eq_pi le_rfl 10]

/-- Shifted path law after $10$ steps from $X_0 = 10$ equals the stationary path law. -/
public theorem corollary1Counterexample_map_shift_ten :
    (markovChainLaw (Measure.dirac 10) corollary1CounterexampleKernel).map
        (TauCeti.Probability.shift (Fin 11))^[10] =
      markovChainLaw corollary1CounterexamplePi corollary1CounterexampleKernel := by
  rw [Measure.markovChainLaw_map_shift_iterate, corollary1CounterexampleKernel_pow_ten_comp]

private lemma corollary1CounterexampleKernel_pow_ten_lt :
    ∀ i : ℕ, i < 10 →
      (corollary1CounterexampleKernel ^ i) 10 = Measure.dirac ⟨10 - i, by omega⟩
  | 0, _ => by
    rw [pow_zero, Kernel.one_def, Kernel.id_apply]
    rfl
  | i + 1, hi => by
    rw [show i + 1 = 1 + i from Nat.add_comm i 1, Kernel.pow_add, pow_one, Kernel.comp_apply,
      corollary1CounterexampleKernel_pow_ten_lt i (by omega),
      Measure.dirac_bind corollary1CounterexampleKernel.measurable,
      corollary1CounterexampleKernel_apply]
    split_ifs with h1
    · exfalso
      simp at h1
      omega
    · congr 1
      ext
      simp
      omega

private lemma corollary1Counterexample_ae_eval_lt :
    ∀ i ∈ Finset.Icc 1 9,
      ∀ᵐ ω ∂(markovChainLaw (Measure.dirac 10) corollary1CounterexampleKernel),
        ω i = ⟨10 - i, by omega⟩ := by
  intro i hi
  have hi_lt : i < 10 := by
    rw [Finset.mem_Icc] at hi
    omega
  have hlaw : HasLaw (fun ω : ℕ → Fin 11 ↦ ω i) (Measure.dirac ⟨10 - i, by omega⟩)
      (markovChainLaw (Measure.dirac 10) corollary1CounterexampleKernel) := by
    refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
    rw [Measure.markovChainLaw_map_eval,
      Measure.dirac_bind (corollary1CounterexampleKernel ^ i).measurable,
      corollary1CounterexampleKernel_pow_ten_lt i hi_lt]
  exact hlaw.ae_eq_of_dirac

private lemma corollary1Counterexample_ae_eq_estimator :
    mcmcEstimator corollary1CounterexampleObs 10 =ᵐ[
        markovChainLaw (Measure.dirac 10) corollary1CounterexampleKernel]
      fun ω ↦ (9 + corollary1CounterexampleObs (ω 10)) / 10 := by
  have hae : ∀ᵐ ω ∂(markovChainLaw (Measure.dirac 10) corollary1CounterexampleKernel),
      ∀ i ∈ Finset.Icc 1 9, ω i = ⟨10 - i, by omega⟩ :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr corollary1Counterexample_ae_eval_lt
  filter_upwards [hae] with ω hω
  rw [mcmcEstimator_apply]
  have hsplit : ∑ i ∈ Finset.Icc 1 10, corollary1CounterexampleObs (ω i) =
      (∑ i ∈ Finset.Icc 1 9, corollary1CounterexampleObs (ω i)) +
        corollary1CounterexampleObs (ω 10) :=
    Finset.sum_Icc_succ_top (by norm_num) _
  have hsum9 : ∑ i ∈ Finset.Icc 1 9, corollary1CounterexampleObs (ω i) = 9 := by
    have hterm : ∀ i ∈ Finset.Icc 1 9, corollary1CounterexampleObs (ω i) = 1 := by
      intro i hi
      have hne : ω i ≠ 0 := by
        rw [hω i hi]
        intro hzero
        have hval := congrArg Fin.val hzero
        rw [Finset.mem_Icc] at hi
        simp at hval
        omega
      simp [corollary1CounterexampleObs_def, hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc]
    norm_num
  rw [hsplit, hsum9]
  ring

private lemma integral_corollary1CounterexampleObs_pi :
    ∫ x, corollary1CounterexampleObs x ∂corollary1CounterexamplePi = 1 / 2 := by
  have hint0 : Integrable corollary1CounterexampleObs ((1 / 2 : ℝ≥0∞) • Measure.dirac 0) :=
    (integrable_dirac (by norm_num)).smul_measure (by norm_num)
  have hint1 : Integrable corollary1CounterexampleObs ((1 / 2 : ℝ≥0∞) • Measure.dirac 1) :=
    (integrable_dirac (by norm_num)).smul_measure (by norm_num)
  rw [corollary1CounterexamplePi_def, integral_add_measure hint0 hint1,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [corollary1CounterexampleObs_def]

/-- Variance bound at $n = 10$ and $B = \frac{1}{2\sqrt{10}}$ for
`Papers.arxiv_2012_02816.corollary1CounterexampleObs` under the path law started at $10$. -/
public theorem corollary1Counterexample_evariance_le :
    (10 : ℝ≥0∞) * eVar[mcmcEstimator corollary1CounterexampleObs 10;
        markovChainLaw (Measure.dirac 10) corollary1CounterexampleKernel] ≤
      ENNReal.ofReal ((1 / (2 * Real.sqrt 10)) ^ 2) := by
  set P := markovChainLaw (Measure.dirac 10) corollary1CounterexampleKernel
  set Y : (ℕ → Fin 11) → ℝ := fun ω ↦ (9 + corollary1CounterexampleObs (ω 10)) / 10
  have hY_meas : Measurable Y :=
    (measurable_const.add (measurable_corollary1CounterexampleObs.comp
      (measurable_pi_apply 10))).div_const 10
  have hY_icc : ∀ᵐ ω ∂P, Y ω ∈ Set.Icc (9 / 10 : ℝ) 1 := by
    refine Eventually.of_forall fun ω ↦ ?_
    simp only [Y, Set.mem_Icc, corollary1CounterexampleObs_def]
    split_ifs <;> norm_num
  have hvar_le : Var[Y; P] ≤ ((1 - 9 / 10 : ℝ) / 2) ^ 2 :=
    variance_le_sq_of_bounded hY_icc hY_meas.aemeasurable
  have hest_lp : MemLp (mcmcEstimator corollary1CounterexampleObs 10) 2 P :=
    memLp_mcmcEstimator_of_bounded (D := 1) measurable_corollary1CounterexampleObs fun x ↦ by
      simp only [corollary1CounterexampleObs_def]
      split_ifs <;> norm_num
  have hvar_eq : Var[mcmcEstimator corollary1CounterexampleObs 10; P] = Var[Y; P] :=
    variance_congr corollary1Counterexample_ae_eq_estimator
  have hmul_le : (10 : ℝ) * Var[mcmcEstimator corollary1CounterexampleObs 10; P] ≤
      (1 / (2 * Real.sqrt 10)) ^ 2 := by
    rw [hvar_eq]
    have hB2 : (1 / (2 * Real.sqrt 10)) ^ 2 = 1 / 40 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hbound : (10 : ℝ) * ((1 - 9 / 10 : ℝ) / 2) ^ 2 = 1 / 40 := by norm_num
    rw [hB2, ← hbound]
    exact mul_le_mul_of_nonneg_left hvar_le (by norm_num)
  exact (mul_evariance_le_ofReal_sq_iff (aestronglyMeasurable_mcmcEstimator
    measurable_corollary1CounterexampleObs) (by norm_num)).mpr ⟨hest_lp, hmul_le⟩

/-- Counterexample refuting the after-$n$-steps stationarity confidence-interval claim:
on `Fin 11`, `corollary1CounterexampleKernel` is Markov, preserves `corollary1CounterexamplePi`,
is $\pi$-irreducible, polynomially ergodic of order $1$, and ergodic; starting from $X_0 = 10$,
the chain reaches exact stationarity after $n = 10$ steps and satisfies the variance bound at
$B = \frac{1}{2\sqrt{10}}$, yet at $\alpha = \frac{1}{20}$ the resulting confidence interval has
coverage probability $0 < 1 - \alpha$. -/
public theorem corollary1_after_n_steps_counterexample :
    let B : ℝ := 1 / (2 * Real.sqrt 10)
    let α : ℝ := 1 / 20
    0 < B ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsProbabilityMeasure corollary1CounterexamplePi ∧
      IsMarkovKernel corollary1CounterexampleKernel ∧
      corollary1CounterexampleKernel.Invariant corollary1CounterexamplePi ∧
      Kernel.IsIrreducible corollary1CounterexamplePi corollary1CounterexampleKernel ∧
      IsPolynomiallyErgodic corollary1CounterexampleKernel corollary1CounterexamplePi 1 ∧
      IsErgodicMarkovChain corollary1CounterexampleKernel corollary1CounterexamplePi ∧
      Measurable corollary1CounterexampleObs ∧
      Integrable corollary1CounterexampleObs corollary1CounterexamplePi ∧
      (corollary1CounterexampleKernel ^ 10) 10 = corollary1CounterexamplePi ∧
      ((corollary1CounterexampleKernel ^ 10 : Kernel (Fin 11) (Fin 11)) ∘ₘ
        Measure.dirac 10 = corollary1CounterexamplePi) ∧
      ((markovChainLaw (Measure.dirac 10) corollary1CounterexampleKernel).map
        (TauCeti.Probability.shift (Fin 11))^[10] =
          markovChainLaw corollary1CounterexamplePi corollary1CounterexampleKernel) ∧
      ((10 : ℝ≥0∞) * eVar[mcmcEstimator corollary1CounterexampleObs 10;
        markovChainLaw (Measure.dirac 10) corollary1CounterexampleKernel] ≤
          ENNReal.ofReal (B ^ 2)) ∧
      (markovChainLaw (Measure.dirac 10) corollary1CounterexampleKernel).real
        {ω | (∫ x, corollary1CounterexampleObs x ∂corollary1CounterexamplePi) ∈
          Set.Ioo
            (mcmcEstimator corollary1CounterexampleObs 10 ω -
              (10 : ℝ) ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 2 : ℝ)) * B)
            (mcmcEstimator corollary1CounterexampleObs 10 ω +
              (10 : ℝ) ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 2 : ℝ)) * B)} = 0 ∧
      (markovChainLaw (Measure.dirac 10) corollary1CounterexampleKernel).real
        {ω | (∫ x, corollary1CounterexampleObs x ∂corollary1CounterexamplePi) ∈
          Set.Ioo
            (mcmcEstimator corollary1CounterexampleObs 10 ω -
              (10 : ℝ) ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 2 : ℝ)) * B)
            (mcmcEstimator corollary1CounterexampleObs 10 ω +
              (10 : ℝ) ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 2 : ℝ)) * B)} < 1 - α := by
  intro B α
  have hB_pos : 0 < B := by positivity
  have hα_mem : α ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [α]
  have hcov_zero : (markovChainLaw (Measure.dirac 10) corollary1CounterexampleKernel).real
      {ω | (∫ x, corollary1CounterexampleObs x ∂corollary1CounterexamplePi) ∈
        Set.Ioo
          (mcmcEstimator corollary1CounterexampleObs 10 ω -
            (10 : ℝ) ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 2 : ℝ)) * B)
          (mcmcEstimator corollary1CounterexampleObs 10 ω +
            (10 : ℝ) ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 2 : ℝ)) * B)} = 0 := by
    set P := markovChainLaw (Measure.dirac 10) corollary1CounterexampleKernel
    set r := (10 : ℝ) ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 2 : ℝ)) * B
    have hr_eq : r = B / Real.sqrt (10 * α) :=
      rpow_neg_half_mul_rpow_neg_half_mul 10 hα_mem.1.le
    have hr_lt : r < 2 / 5 := by
      have hsq10 : (Real.sqrt 10) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
      have hsqα : (Real.sqrt (10 * α)) ^ 2 = 10 * α := Real.sq_sqrt (by norm_num [α])
      have hr2 : r ^ 2 = 1 / 20 := by
        rw [hr_eq, div_pow, hsqα]
        simp only [B, div_pow, mul_pow, hsq10]
        norm_num [α]
      have hsq_lt : r ^ 2 < (2 / 5 : ℝ) ^ 2 := by
        rw [hr2]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq_lt
    have hnot_mem : ∀ᵐ ω ∂P,
        (∫ x, corollary1CounterexampleObs x ∂corollary1CounterexamplePi) ∉
          Set.Ioo (mcmcEstimator corollary1CounterexampleObs 10 ω - r)
            (mcmcEstimator corollary1CounterexampleObs 10 ω + r) := by
      filter_upwards [corollary1Counterexample_ae_eq_estimator] with ω hω
      rw [integral_corollary1CounterexampleObs_pi, hω, Set.mem_Ioo, not_and_or]
      left
      have hobs_nonneg : 0 ≤ corollary1CounterexampleObs (ω 10) := by
        simp only [corollary1CounterexampleObs_def]
        split_ifs <;> norm_num
      linarith
    have hnull : P {ω | (∫ x, corollary1CounterexampleObs x ∂corollary1CounterexamplePi) ∈
        Set.Ioo (mcmcEstimator corollary1CounterexampleObs 10 ω - r)
          (mcmcEstimator corollary1CounterexampleObs 10 ω + r)} = 0 := by
      simpa only [not_not] using ae_iff.mp hnot_mem
    rw [Measure.real, hnull, ENNReal.toReal_zero]
  refine ⟨hB_pos, hα_mem, inferInstance, inferInstance,
    corollary1CounterexampleKernel_invariant,
    isIrreducible_corollary1CounterexampleKernel,
    isPolynomiallyErgodic_corollary1CounterexampleKernel,
    isErgodicMarkovChain_corollary1CounterexampleKernel,
    measurable_corollary1CounterexampleObs,
    Integrable.of_finite,
    corollary1CounterexampleKernel_pow_eq_pi le_rfl 10,
    corollary1CounterexampleKernel_pow_ten_comp,
    corollary1Counterexample_map_shift_ten,
    corollary1Counterexample_evariance_le,
    hcov_zero, ?_⟩
  rw [hcov_zero]
  norm_num [α]

end Counterexample

/-! ### 5. First-Moment Non-Asymptotic Confidence Intervals and Shrinking Half-Widths -/

section FirstMoment

/-- Non-asymptotic conservative $1 - \alpha$ confidence interval from a first-moment bound
$\mathbb{E}[|e_n - \pi(h)|] \le \gamma$. -/
public theorem measureReal_mcmcEstimator_l1_ci_ge {X : Type*} [MeasurableSpace X]
    {κ : Kernel X X} [IsMarkovKernel κ] {π ν : Measure X} [IsProbabilityMeasure ν]
    {h : X → ℝ} (hh : Measurable h) {n : ℕ}
    (hInt : Integrable (mcmcEstimator h n) (markovChainLaw ν κ))
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hL1 : ∫ ω, |mcmcEstimator h n ω - ∫ x, h x ∂π| ∂(markovChainLaw ν κ) ≤ γ) :
    1 - α ≤ (markovChainLaw ν κ).real {ω | (∫ x, h x ∂π) ∈
      Set.Ioo (mcmcEstimator h n ω - γ * α⁻¹) (mcmcEstimator h n ω + γ * α⁻¹)} := by
  set P := markovChainLaw ν κ
  set e := mcmcEstimator h n
  set m := ∫ x, h x ∂π
  set r := γ * α⁻¹
  have hr_pos : 0 < r := mul_pos hγ (inv_pos.mpr hα.1)
  have hmeas_est : Measurable e := measurable_mcmcEstimator hh
  have hmeas_abs : Measurable fun ω ↦ |e ω - m| :=
    continuous_abs.measurable.comp (hmeas_est.sub_const m)
  have hs_meas : MeasurableSet {ω | r ≤ |e ω - m|} := measurableSet_le measurable_const hmeas_abs
  have hint_abs : Integrable (fun ω ↦ |e ω - m|) P := (hInt.sub (integrable_const m)).abs
  have hmarkov_enn :
      ENNReal.ofReal r * P {ω | r ≤ |e ω - m|} ≤ ∫⁻ ω, ENNReal.ofReal |e ω - m| ∂P := by
    simpa [ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)] using
      mul_meas_ge_le_lintegral₀ hmeas_abs.ennreal_ofReal.aemeasurable (ENNReal.ofReal r)
  have hlint_eq : ∫⁻ ω, ENNReal.ofReal |e ω - m| ∂P = ENNReal.ofReal (∫ ω, |e ω - m| ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hint_abs (Eventually.of_forall fun _ ↦ abs_nonneg _)).symm
  have hmarkov_real : r * P.real {ω | r ≤ |e ω - m|} ≤ γ := by
    have hmul_enn : ENNReal.ofReal (r * P.real {ω | r ≤ |e ω - m|}) ≤ ENNReal.ofReal γ := by
      rw [ENNReal.ofReal_mul hr_pos.le, ofReal_measureReal]
      exact hmarkov_enn.trans (hlint_eq ▸ ENNReal.ofReal_le_ofReal hL1)
    exact (ENNReal.ofReal_le_ofReal_iff hγ.le).mp hmul_enn
  have htail_real : P.real {ω | r ≤ |e ω - m|} ≤ α := by
    have hdiv : P.real {ω | r ≤ |e ω - m|} ≤ γ / r :=
      (le_div_iff₀ hr_pos).mpr (by simpa [mul_comm] using hmarkov_real)
    have hγ_div : γ / r = α := by
      simp only [r]
      field_simp [hγ.ne', hα.1.ne']
    exact hdiv.trans_eq hγ_div
  have hcompl_eq : {ω | r ≤ |e ω - m|}ᶜ = {ω | m ∈ Set.Ioo (e ω - r) (e ω + r)} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    exact abs_sub_lt_iff_mem_Ioo (e ω) m r
  rw [← hcompl_eq, measureReal_compl hs_meas, probReal_univ]
  linarith

/-- If $\gamma_n$ decreases monotonically to $0$ and $\alpha \in (0, 1)$, then the first-moment
confidence interval half-width $\gamma_n \alpha^{-1}$ also decreases monotonically to $0$. -/
public theorem antitone_and_tendsto_l1_ci_halfWidth {γ : ℕ → ℝ} (hγ_anti : Antitone γ)
    (hγ_tendsto : Tendsto γ atTop (𝓝 0)) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Antitone (fun n ↦ γ n * α⁻¹) ∧ Tendsto (fun n ↦ γ n * α⁻¹) atTop (𝓝 0) :=
  ⟨fun _ _ hmn ↦ mul_le_mul_of_nonneg_right (hγ_anti hmn) (inv_nonneg.mpr hα.1.le),
    by simpa only [zero_mul] using hγ_tendsto.mul_const α⁻¹⟩

end FirstMoment

end Papers.arxiv_2012_02816

end
