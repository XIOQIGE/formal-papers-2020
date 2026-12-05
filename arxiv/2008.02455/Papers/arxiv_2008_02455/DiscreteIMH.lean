module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guanyang Wang, "Exact Convergence Analysis of the Independent Metropolis-Hastings Algorithms",
arXiv:2008.02455 (v6), https://arxiv.org/abs/2008.02455. Original paper copyright (c) 2020–2021
Guanyang Wang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Probability.MarkovChain.RelaxationTime
public import Papers.arxiv_2008_02455.GeneralIMHConvergence

/-!
# Discrete-State Independent Metropolis–Hastings Convergence Speed

Formalization of Section 4.1 (`\label{subsec: exact speed, discrete space}`) of Guanyang Wang,
*Exact Convergence Analysis of the Independent Metropolis-Hastings Algorithms*
(`arXiv:2008.02455` v6), under standard Lean axioms. Liu's spectral decomposition and pointwise
convergence at every discrete state (`\label{subsec: converge every point, discrete}`) are
formalized in `Papers/arxiv_2008_02455/DiscreteIMHEigen.lean`.

## Main declarations

- **Discrete IMH transition matrix and kernel (`\label{eqn: markov kernel}`)**:
  `Papers.arxiv_2008_02455.discreteImhMatrix`,
  `Papers.arxiv_2008_02455.isStochasticMatrix_discreteImhMatrix`,
  `Papers.arxiv_2008_02455.isReversibleMeasure_discreteImhMatrix`,
  `Papers.arxiv_2008_02455.isStationaryMeasure_discreteImhMatrix`,
  `Papers.arxiv_2008_02455.discreteImhStochasticMatrix`,
  `Papers.arxiv_2008_02455.discreteImhKernel`,
  `Papers.arxiv_2008_02455.discreteImhKernel_eq_imhKernel_count`.
- **Exact convergence rate bounds (Theorem 5, `\label{thm: exact convergence rate, discrete}`,
  and Corollary 3)**:
  `Papers.arxiv_2008_02455.mem_support_imhTarget_count_iff`,
  `Papers.arxiv_2008_02455.probTvDist_imhKernel_count_pow_at_maxWeight`,
  `Papers.arxiv_2008_02455.maxVarDist_imhKernel_count_bounds`,
  `Papers.arxiv_2008_02455.maxVarDist_imhKernel_count_bounds_of_pos`,
  `Papers.arxiv_2008_02455.hasConvRate_imhKernel_count_at_maxWeight`,
  `Papers.arxiv_2008_02455.not_hasConvRate_imhKernel_count_dirac`.

## Source correspondence

In `imh.tex` (`arXiv:2008.02455` v6):
- Eq. 4.1 (`\label{eqn: markov kernel}`): `discreteImhMatrix`,
  `isStochasticMatrix_discreteImhMatrix`, `isReversibleMeasure_discreteImhMatrix`,
  `isStationaryMeasure_discreteImhMatrix`, `discreteImhStochasticMatrix`,
  `discreteImhKernel`, `discreteImhKernel_eq_imhKernel_count`.
- Theorem 5 (`\label{thm: exact convergence rate, discrete}`,
  Eq. 4.2 `\label{eqn: exact convergence rate, discrete}`):
  `probTvDist_imhKernel_count_pow_at_maxWeight`, `maxVarDist_imhKernel_count_bounds`,
  `maxVarDist_imhKernel_count_bounds_of_pos`.
- Corollary 3 (lines 1080–1082): `hasConvRate_imhKernel_count_at_maxWeight` and the boundary
  counterexample `not_hasConvRate_imhKernel_count_dirac` showing necessity of `π i₀ < 1`.
-/

@[expose] public section

open MeasureTheory Filter Set Finset
open scoped ENNReal NNReal Topology Matrix BigOperators

namespace Papers.arxiv_2008_02455

open ProbabilityTheory

/-! ### 1. Discrete IMH transition matrix and kernel (`\label{eqn: markov kernel}`) -/

section DiscreteMatrix

variable {S : Type*}

/-- Transition matrix $P(i, j)$ of the Independent Metropolis–Hastings chain on a finite state
space (`\label{eqn: markov kernel}`):
$P(i, j) = p_j \min\{1, w_j / w_i\}$ for $j \ne i$ and
$P(i, i) = p_i + \sum_k p_k \max\{0, 1 - w_k / w_i\}$. -/
noncomputable def discreteImhMatrix [Fintype S] [DecidableEq S] (π p : S → ℝ) : Matrix S S ℝ :=
  Matrix.of fun i j ↦
    if j ≠ i then p j * min 1 (imhWeight π p j / imhWeight π p i)
    else p i + ∑ k : S, p k * max 0 (1 - imhWeight π p k / imhWeight π p i)

/-- Definitional unfolding of `Papers.arxiv_2008_02455.discreteImhMatrix`. -/
theorem discreteImhMatrix_def [Fintype S] [DecidableEq S] (π p : S → ℝ) :
    discreteImhMatrix π p = Matrix.of fun i j ↦
      if j ≠ i then p j * min 1 (imhWeight π p j / imhWeight π p i)
      else p i + ∑ k : S, p k * max 0 (1 - imhWeight π p k / imhWeight π p i) := rfl

/-- Entrywise evaluation of `Papers.arxiv_2008_02455.discreteImhMatrix`. -/
@[simp, grind =]
theorem discreteImhMatrix_apply [Fintype S] [DecidableEq S] (π p : S → ℝ) (i j : S) :
    discreteImhMatrix π p i j =
      if j ≠ i then p j * min 1 (imhWeight π p j / imhWeight π p i)
      else p i + ∑ k : S, p k * max 0 (1 - imhWeight π p k / imhWeight π p i) := rfl

private lemma min_one_add_max_zero_one_sub (x : ℝ) : min 1 x + max 0 (1 - x) = 1 := by
  rcases le_total x 1 with hx | hx
  · rw [min_eq_right hx, max_eq_right (sub_nonneg.mpr hx)]; ring
  · rw [min_eq_left hx, max_eq_left (sub_nonpos.mpr hx)]; ring

private lemma one_sub_min_one_eq_max_zero (x : ℝ) : 1 - min 1 x = max 0 (1 - x) := by
  linarith [min_one_add_max_zero_one_sub x]

private lemma mul_min_one_div_eq_min {a b : ℝ} (ha : 0 < a) : a * min 1 (b / a) = min a b := by
  rw [mul_min_of_nonneg _ _ ha.le, mul_one, mul_div_cancel₀ _ ha.ne']

/-- Every entry of `discreteImhMatrix π p` is nonnegative when `π` and `p` are probability
distributions with positive `p`. -/
theorem discreteImhMatrix_nonneg [Fintype S] [DecidableEq S] {π p : S → ℝ} (hπ : IsProbDist π)
    (hp : IsProbDist p) (hp_pos : ∀ i, 0 < p i) (i j : S) : 0 ≤ discreteImhMatrix π p i j := by
  have hw_nn (k : S) : 0 ≤ imhWeight π p k := imhWeight_nonneg (hπ.nonneg k) (hp_pos k).le
  rw [discreteImhMatrix_apply]; split_ifs
  · exact mul_nonneg (hp.nonneg j) (le_min zero_le_one (div_nonneg (hw_nn j) (hw_nn i)))
  · exact add_nonneg (hp.nonneg i) (sum_nonneg fun k _ ↦ mul_nonneg (hp.nonneg k) (le_max_left 0 _))

/-- `discreteImhMatrix π p` is row-stochastic when `π` and `p` are strictly positive probability
distributions. -/
theorem isStochasticMatrix_discreteImhMatrix [Fintype S] [DecidableEq S] {π p : S → ℝ}
    (hπ : IsProbDist π) (hp : IsProbDist p) (hπ_pos : ∀ i, 0 < π i) (hp_pos : ∀ i, 0 < p i) :
    IsStochasticMatrix (discreteImhMatrix π p) := by
  refine ⟨discreteImhMatrix_nonneg hπ hp hp_pos, fun i ↦ ?_⟩
  have hself : min 1 (imhWeight π p i / imhWeight π p i) = 1 := by
    rw [imhWeight_apply, div_self (div_pos (hπ_pos i) (hp_pos i)).ne', min_self]
  rw [← add_sum_erase univ (fun j ↦ discreteImhMatrix π p i j) (Finset.mem_univ i),
    discreteImhMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd rfl h),
    show ∑ j ∈ univ.erase i, discreteImhMatrix π p i j =
      ∑ j ∈ univ.erase i, p j * min 1 (imhWeight π p j / imhWeight π p i) from
      sum_congr rfl fun j hj ↦ by simp [discreteImhMatrix_apply, (mem_erase.mp hj).1],
    add_right_comm,
    show p i + ∑ j ∈ univ.erase i, p j * min 1 (imhWeight π p j / imhWeight π p i) =
      ∑ k : S, p k * min 1 (imhWeight π p k / imhWeight π p i) by
      rw [← add_sum_erase univ (fun k ↦ p k * min 1 (imhWeight π p k / imhWeight π p i))
        (Finset.mem_univ i), hself, mul_one],
    ← sum_add_distrib,
    show ∑ k : S, (p k * min 1 (imhWeight π p k / imhWeight π p i) +
      p k * max 0 (1 - imhWeight π p k / imhWeight π p i)) = ∑ k : S, p k from
      sum_congr rfl fun k _ ↦ by rw [← mul_add, min_one_add_max_zero_one_sub, mul_one],
    hp.sum_eq_one]

/-- `discreteImhMatrix π p` satisfies detailed balance with respect to `π`. -/
theorem isReversibleMeasure_discreteImhMatrix [Fintype S] [DecidableEq S] {π p : S → ℝ}
    (hπ_pos : ∀ i, 0 < π i) (hp_pos : ∀ i, 0 < p i) :
    IsReversibleMeasure (discreteImhMatrix π p) π := by
  intro i j; rcases eq_or_ne i j with rfl | hij
  · rfl
  · simp only [discreteImhMatrix_apply, hij, hij.symm, ne_eq, not_false_eq_true, ↓reduceIte,
      imhWeight_apply]
    have hr1 : (π j / p j) / (π i / p i) = (π j * p i) / (π i * p j) := by
      field_simp [(hp_pos i).ne', (hp_pos j).ne', (hπ_pos i).ne']
    have hr2 : (π i / p i) / (π j / p j) = (π i * p j) / (π j * p i) := by
      field_simp [(hp_pos i).ne', (hp_pos j).ne', (hπ_pos j).ne']
    rw [← mul_assoc, ← mul_assoc, hr1, hr2, mul_min_one_div_eq_min (mul_pos (hπ_pos i) (hp_pos j)),
      mul_min_one_div_eq_min (mul_pos (hπ_pos j) (hp_pos i)), min_comm]

/-- `π` is a stationary distribution for `discreteImhMatrix π p`. -/
theorem isStationaryMeasure_discreteImhMatrix [Fintype S] [DecidableEq S] {π p : S → ℝ}
    (hπ : IsProbDist π) (hp : IsProbDist p) (hπ_pos : ∀ i, 0 < π i) (hp_pos : ∀ i, 0 < p i) :
    IsStationaryMeasure (discreteImhMatrix π p) π :=
  (isReversibleMeasure_discreteImhMatrix hπ_pos hp_pos).isStationaryMeasure
    (isStochasticMatrix_discreteImhMatrix hπ hp hπ_pos hp_pos)

/-- `discreteImhMatrix π p` bundled as a `Matrix.rowStochastic ℝ≥0 S` matrix. -/
noncomputable def discreteImhStochasticMatrix [Fintype S] [DecidableEq S] {π p : S → ℝ}
    (hπ : IsProbDist π) (hp : IsProbDist p) (hπ_pos : ∀ i, 0 < π i) (hp_pos : ∀ i, 0 < p i) :
    Matrix.rowStochastic ℝ≥0 S :=
  ⟨Matrix.of fun i j ↦ Real.toNNReal (discreteImhMatrix π p i j),
    (Matrix.mem_rowStochastic_iff_sum).2 ⟨fun _ _ ↦ zero_le, fun i ↦ NNReal.coe_injective (by
      rw [NNReal.coe_sum, NNReal.coe_one,
        show ∑ j : S, ((Matrix.of (fun a b ↦ Real.toNNReal (discreteImhMatrix π p a b)) i j :
          ℝ≥0) : ℝ) = ∑ j : S, discreteImhMatrix π p i j from
          Finset.sum_congr rfl fun j _ ↦
            Real.coe_toNNReal _ (discreteImhMatrix_nonneg hπ hp hp_pos i j),
        (isStochasticMatrix_discreteImhMatrix hπ hp hπ_pos hp_pos).row_sum i])⟩⟩

private lemma coe_discreteImhStochasticMatrix_apply [Fintype S] [DecidableEq S] {π p : S → ℝ}
    (hπ : IsProbDist π) (hp : IsProbDist p) (hπ_pos : ∀ i, 0 < π i) (hp_pos : ∀ i, 0 < p i)
    (i j : S) :
    ((discreteImhStochasticMatrix hπ hp hπ_pos hp_pos).val i j : ℝ) = discreteImhMatrix π p i j :=
  Real.coe_toNNReal _ (discreteImhMatrix_nonneg hπ hp hp_pos i j)

private lemma coe_discreteImhStochasticMatrix_pow_apply [Fintype S] [DecidableEq S] {π p : S → ℝ}
    (hπ : IsProbDist π) (hp : IsProbDist p) (hπ_pos : ∀ i, 0 < π i) (hp_pos : ∀ i, 0 < p i)
    (t : ℕ) (i j : S) :
    (((discreteImhStochasticMatrix hπ hp hπ_pos hp_pos).val ^ t) i j : ℝ) =
      (discreteImhMatrix π p ^ t) i j := by
  induction t generalizing i j with
  | zero => rw [pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  | succ t ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, NNReal.coe_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [NNReal.coe_mul, ih i k, coe_discreteImhStochasticMatrix_apply hπ hp hπ_pos hp_pos k j]

/-- Markov transition kernel induced by `discreteImhMatrix π p`. -/
noncomputable def discreteImhKernel [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {π p : S → ℝ}
    (hπ : IsProbDist π) (hp : IsProbDist p) (hπ_pos : ∀ i, 0 < π i) (hp_pos : ∀ i, 0 < p i) :
    Kernel S S :=
  Matrix.rowStochastic.toKernel (discreteImhStochasticMatrix hπ hp hπ_pos hp_pos)

/-- Definitional unfolding of `Papers.arxiv_2008_02455.discreteImhKernel`. -/
theorem discreteImhKernel_def [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {π p : S → ℝ}
    (hπ : IsProbDist π) (hp : IsProbDist p) (hπ_pos : ∀ i, 0 < π i) (hp_pos : ∀ i, 0 < p i) :
    discreteImhKernel hπ hp hπ_pos hp_pos =
      Matrix.rowStochastic.toKernel (discreteImhStochasticMatrix hπ hp hπ_pos hp_pos) := rfl

/-- Target probability measure on a finite state space associated with `IsProbDist π`. -/
noncomputable def discretePiMeasure [Fintype S] [MeasurableSpace S] {π : S → ℝ}
    (hπ : IsProbDist π) : Measure S :=
  hπ.toPMF.toMeasure

/-- Definitional unfolding of `Papers.arxiv_2008_02455.discretePiMeasure`. -/
theorem discretePiMeasure_def [Fintype S] [MeasurableSpace S] {π : S → ℝ}
    (hπ : IsProbDist π) : discretePiMeasure hπ = hπ.toPMF.toMeasure := rfl

/-- For a discrete probability distribution `f` on a finite type,
`∫⁻ x, ENNReal.ofReal (f x) ∂count = 1`. -/
lemma lintegral_count_ofReal_eq_one [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {f : S → ℝ} (hf : IsProbDist f) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂Measure.count = 1 := by
  rw [lintegral_count, tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hf.nonneg x,
    hf.sum_eq_one, ENNReal.ofReal_one]

private lemma setLIntegral_count_singleton [MeasurableSpace S] [MeasurableSingletonClass S]
    (f : S → ℝ≥0∞) (j : S) : ∫⁻ x in {j}, f x ∂Measure.count = f j := by
  rw [lintegral_singleton f j, Measure.count_singleton', mul_one]
  exact measurableSet_singleton j

private lemma toPMF_toMeasure_singleton [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {μ : S → ℝ} (hμ : IsProbDist μ) (j : S) :
    hμ.toPMF.toMeasure {j} = ENNReal.ofReal (μ j) := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j), IsProbDist.toPMF_apply]

/-- On a finite measurable space with measurable singletons, `imhTarget Measure.count π` agrees
with `discretePiMeasure hπ`. -/
theorem imhTarget_count_eq_discretePiMeasure [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {π : S → ℝ} (hπ : IsProbDist π) :
    imhTarget Measure.count π = discretePiMeasure hπ := by
  refine Measure.ext_iff_singleton.mpr fun j ↦ ?_
  rw [imhTarget_apply Measure.count π (measurableSet_singleton j),
    lintegral_count_ofReal_eq_one hπ, inv_one, one_mul, setLIntegral_count_singleton _ j,
    discretePiMeasure_def, toPMF_toMeasure_singleton hπ j]

/-- On a finite measurable space with measurable singletons and strictly positive `π` and `p`,
`discreteImhKernel hπ hp hπ_pos hp_pos` agrees with `imhKernel Measure.count π p`. -/
theorem discreteImhKernel_eq_imhKernel_count [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {π p : S → ℝ} (hπ : IsProbDist π) (hp : IsProbDist p)
    (hπ_pos : ∀ i, 0 < π i) (hp_pos : ∀ i, 0 < p i) :
    discreteImhKernel hπ hp hπ_pos hp_pos = imhKernel Measure.count π p := by
  have hπ_meas : Measurable π := Measurable.of_discrete
  have hp_meas : Measurable p := Measurable.of_discrete
  have hfp_meas : Measurable (fun y ↦ ENNReal.ofReal (p y)) :=
    ENNReal.measurable_ofReal.comp hp_meas
  have hq_meas : Measurable (Function.uncurry fun (_ : S) (y : S) ↦ ENNReal.ofReal (p y)) :=
    hfp_meas.comp measurable_snd
  have hp_int := lintegral_count_ofReal_eq_one hp
  have hacc (i k : S) :
      mhAcceptProb (ENNReal.ofReal ∘ π) (fun _ y ↦ ENNReal.ofReal (p y)) i k =
        ENNReal.ofReal (min 1 (imhWeight π p k / imhWeight π p i)) := by
    have hmul_ne : (ENNReal.ofReal ∘ π) i * ENNReal.ofReal (p k) ≠ 0 :=
      mul_ne_zero (ENNReal.ofReal_pos.mpr (hπ_pos i)).ne' (ENNReal.ofReal_pos.mpr (hp_pos k)).ne'
    have hratio : ((ENNReal.ofReal ∘ π) k * ENNReal.ofReal (p i)) /
        ((ENNReal.ofReal ∘ π) i * ENNReal.ofReal (p k)) =
        ENNReal.ofReal (imhWeight π p k / imhWeight π p i) := by
      rw [Function.comp_apply, Function.comp_apply, ← ENNReal.ofReal_mul (hπ_pos k).le,
        ← ENNReal.ofReal_mul (hπ_pos i).le,
        ← ENNReal.ofReal_div_of_pos (mul_pos (hπ_pos i) (hp_pos k))]
      congr 1; rw [imhWeight_apply, imhWeight_apply]
      field_simp [(hp_pos i).ne', (hp_pos k).ne', (hπ_pos i).ne']
    rw [mhAcceptProb_of_mul_ne_zero hmul_ne, hratio, ← ENNReal.ofReal_one,
      (ENNReal.ofReal_mono.map_min).symm]
  have hrej (i : S) :
      imhRejProb Measure.count π p i =
        ∑ k : S, p k * max 0 (1 - imhWeight π p k / imhWeight π p i) := by
    have hα_meas : Measurable
        (mhAcceptProb (ENNReal.ofReal ∘ π) (fun _ y ↦ ENNReal.ofReal (p y)) i) :=
      (measurable_uncurry_mhAcceptProb (ENNReal.measurable_ofReal.comp hπ_meas)
        hq_meas).of_uncurry_left
    have hsum_eq : (∑ b : S, ENNReal.ofReal (p b) *
        ((1 : ℝ≥0∞) - mhAcceptProb (ENNReal.ofReal ∘ π) (fun _ y ↦ ENNReal.ofReal (p y)) i b)) =
        ∑ k : S, ENNReal.ofReal (p k * max 0 (1 - imhWeight π p k / imhWeight π p i)) :=
      sum_congr rfl fun k _ ↦ by
        rw [hacc i k, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_sub 1 (le_min zero_le_one
            (div_nonneg (imhWeight_nonneg (hπ_pos k).le (hp_pos k).le)
              (imhWeight_nonneg (hπ_pos i).le (hp_pos i).le))),
          ← ENNReal.ofReal_mul (hp_pos k).le, one_sub_min_one_eq_max_zero]
    have hsub_meas : Measurable (fun θ' ↦ (1 : ℝ≥0∞) -
        mhAcceptProb (ENNReal.ofReal ∘ π) (fun _ y ↦ ENNReal.ofReal (p y)) i θ') :=
      measurable_const.sub hα_meas
    rw [imhRejProb_def, acceptRejectRejectionProb_apply,
      proposalDensityKernel_apply Measure.count hq_meas i,
      lintegral_withDensity_eq_lintegral_mul Measure.count hfp_meas hsub_meas,
      lintegral_count, tsum_fintype]
    simp only [Pi.mul_apply]
    rw [hsum_eq, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
    exact sum_congr rfl fun k _ ↦
      ENNReal.toReal_ofReal (mul_nonneg (hp_pos k).le (le_max_left 0 _))
  refine Kernel.ext fun i ↦ Measure.ext_iff_singleton.mpr fun j ↦ ?_
  have hα_meas : Measurable
      (mhAcceptProb (ENNReal.ofReal ∘ π) (fun _ y ↦ ENNReal.ofReal (p y)) i) :=
    (measurable_uncurry_mhAcceptProb (ENNReal.measurable_ofReal.comp hπ_meas)
      hq_meas).of_uncurry_left
  rw [discreteImhKernel_def, Matrix.rowStochastic.toKernel_apply_singleton,
    ← ENNReal.ofReal_coe_nnreal, coe_discreteImhStochasticMatrix_apply,
    imhKernel_apply_of_lintegral_eq_one Measure.count hπ_meas hp_meas hp_int i,
    add_apply, withDensity_apply _ (measurableSet_singleton j),
    setLIntegral_withDensity_eq_setLIntegral_mul Measure.count hfp_meas hα_meas
      (measurableSet_singleton j),
    setLIntegral_count_singleton _ j, Pi.mul_apply, hacc i j, ← ENNReal.ofReal_mul (hp_pos j).le,
    smul_apply, Measure.dirac_apply, smul_eq_mul, Set.indicator_singleton, Pi.one_apply,
    discreteImhMatrix_apply]
  rcases eq_or_ne j i with rfl | hji
  · have hself : min 1 (imhWeight π p j / imhWeight π p j) = 1 := by
      rw [imhWeight_apply, div_self (div_pos (hπ_pos j) (hp_pos j)).ne', min_self]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd rfl h), Pi.single_eq_same, mul_one, hself, mul_one,
      hrej j, ENNReal.ofReal_add (hp_pos j).le
        (sum_nonneg fun k _ ↦ mul_nonneg (hp_pos k).le (le_max_left 0 _))]
  · rw [Pi.single_eq_of_ne hji.symm, mul_zero, add_zero,
      ite_eq_left_iff.mpr (fun h ↦ absurd hji h)]

private lemma isProbDist_discreteImhMatrix_pow_row [Fintype S] [DecidableEq S] {π p : S → ℝ}
    (hπ : IsProbDist π) (hp : IsProbDist p) (hπ_pos : ∀ i, 0 < π i) (hp_pos : ∀ i, 0 < p i)
    (t : ℕ) (i : S) : IsProbDist ((discreteImhMatrix π p ^ t) i) :=
  let hP := (isStochasticMatrix_discreteImhMatrix hπ hp hπ_pos hp_pos).pow t
  ⟨fun j ↦ hP.nonneg i j, hP.row_sum i⟩

/-- Multi-step bridge between kernel total-variation distance and vector total-variation distance
for `discreteImhKernel`. -/
theorem probTvDist_discreteImhKernel_pow_eq [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {π p : S → ℝ} (hπ : IsProbDist π) (hp : IsProbDist p)
    (hπ_pos : ∀ i, 0 < π i) (hp_pos : ∀ i, 0 < p i) (t : ℕ) (i : S) :
    probTvDist ((discreteImhKernel hπ hp hπ_pos hp_pos ^ t) i) (discretePiMeasure hπ) =
      tvDistVec ((discreteImhMatrix π p ^ t) i) π := by
  have hker_pow : (discreteImhKernel hπ hp hπ_pos hp_pos ^ t) i =
      (isProbDist_discreteImhMatrix_pow_row hπ hp hπ_pos hp_pos t i).toPMF.toMeasure := by
    refine Measure.ext_iff_singleton.mpr fun j ↦ ?_
    rw [discreteImhKernel_def, ← Matrix.rowStochastic.toKernel_pow,
      Matrix.rowStochastic.toKernel_apply_singleton, SubmonoidClass.coe_pow,
      toPMF_toMeasure_singleton _ j,
      ← coe_discreteImhStochasticMatrix_pow_apply hπ hp hπ_pos hp_pos t i j,
      ENNReal.ofReal_coe_nnreal]
  rw [hker_pow, discretePiMeasure_def,
    ← tvDistVec_eq_probTvDist (isProbDist_discreteImhMatrix_pow_row hπ hp hπ_pos hp_pos t i) hπ]

end DiscreteMatrix

/-! ### 2. Exact convergence rate bounds
(Theorem 5, `\label{thm: exact convergence rate, discrete}`, and Corollary 3) -/

section DiscreteExactBounds

variable {S : Type*}

private lemma bddAbove_range_imhWeight [Finite S] (π p : S → ℝ) :
    BddAbove (Set.range (imhWeight π p)) :=
  (Set.finite_range (imhWeight π p)).bddAbove

private lemma imhWeightSup_eq_of_isMax [Finite S] {π p : S → ℝ} {i₀ : S}
    (hi₀_nn : 0 ≤ imhWeight π p i₀) (hmax : ∀ j : S, imhWeight π p j ≤ imhWeight π p i₀) :
    imhWeightSup π p = imhWeight π p i₀ := by
  rw [imhWeightSup_def]
  exact le_antisymm (Real.iSup_le hmax hi₀_nn) (le_ciSup (bddAbove_range_imhWeight π p) i₀)

/-- At any maximizer `i₀` of `imhWeight π p` for discrete probability distributions `π` and `p`,
the weight `imhWeight π p i₀` is at least `1`. -/
lemma one_le_imhWeight_of_isMax [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {π p : S → ℝ} (hπ : IsProbDist π) (hp : IsProbDist p)
    (hp_pos : ∀ i, 0 < p i) {i₀ : S} (hmax : ∀ j : S, imhWeight π p j ≤ imhWeight π p i₀) :
    1 ≤ imhWeight π p i₀ := by
  have : Nonempty S := ⟨i₀⟩
  rw [← imhWeightSup_eq_of_isMax (imhWeight_nonneg (hπ.nonneg i₀) (hp_pos i₀).le) hmax]
  exact one_le_imhWeightSup (lintegral_count_ofReal_eq_one hπ) (lintegral_count_ofReal_eq_one hp)
    hπ.nonneg hp.nonneg (fun y hy ↦ (ne_of_gt (hp_pos y) hy).elim) (bddAbove_range_imhWeight π p)

private lemma isMarkovKernel_imhKernel_count [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {π p : S → ℝ} (hp : IsProbDist p) :
    IsMarkovKernel (imhKernel Measure.count π p) :=
  isMarkovKernel_imhKernel Measure.count Measurable.of_discrete Measurable.of_discrete
    (lintegral_count_ofReal_eq_one hp)

private lemma isProbabilityMeasure_imhTarget_count [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {π : S → ℝ} (hπ : IsProbDist π) :
    IsProbabilityMeasure (imhTarget Measure.count π) :=
  isProbabilityMeasure_imhTarget_of_eq_one (lintegral_count_ofReal_eq_one hπ)

/-- On a finite discrete space, the topological support of `imhTarget Measure.count π` consists
precisely of the states with positive target probability `0 < π x`. -/
lemma mem_support_imhTarget_count_iff [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [TopologicalSpace S] [DiscreteTopology S]
    {π : S → ℝ} (hπ : IsProbDist π) (x : S) :
    x ∈ (imhTarget Measure.count π).support ↔ 0 < π x := by
  rw [Measure.mem_support_iff_forall]
  constructor
  · intro hx
    have hpos := hx {x} ((isOpen_discrete _).mem_nhds (mem_singleton x))
    rw [imhTarget_count_eq_discretePiMeasure hπ, discretePiMeasure_def,
      toPMF_toMeasure_singleton hπ x, ENNReal.ofReal_pos] at hpos
    exact hpos
  · intro hpos U hU
    have hsub : (imhTarget Measure.count π) {x} ≤ (imhTarget Measure.count π) U :=
      measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hU))
    refine lt_of_lt_of_le ?_ hsub
    rw [imhTarget_count_eq_discretePiMeasure hπ, discretePiMeasure_def,
      toPMF_toMeasure_singleton hπ x, ENNReal.ofReal_pos]
    exact hpos

private lemma probTvDist_dirac_imhTarget_count [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {π : S → ℝ} (hπ : IsProbDist π) (x : S) :
    probTvDist (Measure.dirac x) (imhTarget Measure.count π) = 1 - π x := by
  have := isProbabilityMeasure_imhTarget_count hπ
  rw [probTvDist_dirac_left, Measure.real, imhTarget_count_eq_discretePiMeasure hπ,
    discretePiMeasure_def, toPMF_toMeasure_singleton hπ x,
    ENNReal.toReal_ofReal (hπ.nonneg x)]

/-- Exact total-variation distance at a weight maximizer `i₀` for a discrete IMH chain
(Theorem 5, `\label{thm: exact convergence rate, discrete}` lower-bound calculation):
`probTvDist ((imhKernel Measure.count π p ^ t) i₀) (imhTarget Measure.count π) =`
`(1 - π i₀) * (1 - 1 / wStar) ^ t`. -/
theorem probTvDist_imhKernel_count_pow_at_maxWeight [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {π p : S → ℝ} (hπ : IsProbDist π) (hp : IsProbDist p)
    (hp_pos : ∀ i, 0 < p i) {i₀ : S} (hmax : ∀ j : S, imhWeight π p j ≤ imhWeight π p i₀)
    (t : ℕ) :
    probTvDist (((imhKernel Measure.count π p) ^ t) i₀) (imhTarget Measure.count π) =
      (1 - π i₀) * (1 - 1 / imhWeight π p i₀) ^ t := by
  classical
  have : Nonempty S := ⟨i₀⟩
  have hsup := imhWeightSup_eq_of_isMax (imhWeight_nonneg (hπ.nonneg i₀) (hp_pos i₀).le) hmax
  have hmix := imhKernel_pow_eq_smul_dirac_add_smul_target Measure.count Measurable.of_discrete
    Measurable.of_discrete (lintegral_count_ofReal_eq_one hπ) (lintegral_count_ofReal_eq_one hp)
    hπ.nonneg hp.nonneg (fun y hy ↦ (ne_of_gt (hp_pos y) hy).elim)
    (bddAbove_range_imhWeight π p) hsup.symm t
  rw [hsup] at hmix
  have hw_ge := one_le_imhWeight_of_isMax hπ hp hp_pos hmax
  set r : ℝ := 1 - 1 / imhWeight π p i₀
  have hr_nn : 0 ≤ r := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hw_ge)).mpr hw_ge)
  have hrn_nn : 0 ≤ r ^ t := pow_nonneg hr_nn t
  have h1_sub_rn : 0 ≤ 1 - r ^ t :=
    sub_nonneg.mpr
      (pow_le_one₀ hr_nn (sub_le_self 1 (div_nonneg zero_le_one (zero_le_one.trans hw_ge))))
  let μ : S → ℝ := fun j ↦ (if j = i₀ then r ^ t else 0) + (1 - r ^ t) * π j
  have hμ_prob : IsProbDist μ := ⟨fun j ↦ add_nonneg (by split_ifs <;> [exact hrn_nn; exact le_rfl])
    (mul_nonneg h1_sub_rn (hπ.nonneg j)), by
    simp only [μ, sum_add_distrib, sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← mul_sum,
      hπ.sum_eq_one, mul_one, add_sub_cancel]⟩
  have hker_eq : ((imhKernel Measure.count π p) ^ t) i₀ = hμ_prob.toPMF.toMeasure := by
    refine Measure.ext_iff_singleton.mpr fun j ↦ ?_
    rw [hmix, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      imhTarget_count_eq_discretePiMeasure hπ, discretePiMeasure_def,
      toPMF_toMeasure_singleton hπ j, toPMF_toMeasure_singleton hμ_prob j,
      ← ENNReal.ofReal_mul h1_sub_rn]
    by_cases hji : j = i₀
    · subst hji; simp [μ, ← ENNReal.ofReal_add hrn_nn (mul_nonneg h1_sub_rn (hπ.nonneg j))]
    · simp [μ, Ne.symm hji, hji]
  rw [hker_eq, imhTarget_count_eq_discretePiMeasure hπ, discretePiMeasure_def,
    ← tvDistVec_eq_probTvDist hμ_prob hπ, tvDistVec_apply,
    ← add_sum_erase univ (fun j ↦ |μ j - π j|) (Finset.mem_univ i₀),
    show |μ i₀ - π i₀| = (1 - π i₀) * r ^ t by
      rw [show μ i₀ - π i₀ = (1 - π i₀) * r ^ t by simp only [μ, ↓reduceIte]; ring,
        abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (hπ.le_one i₀)) hrn_nn)],
    show ∑ j ∈ univ.erase i₀, |μ j - π j| = (1 - π i₀) * r ^ t by
      rw [show ∑ j ∈ univ.erase i₀, |μ j - π j| = ∑ j ∈ univ.erase i₀, π j * r ^ t from
          sum_congr rfl fun j hj ↦ by
            rw [show μ j - π j = -(π j * r ^ t) by
              simp only [μ, (mem_erase.mp hj).1, ↓reduceIte, zero_add]; ring,
              abs_neg, abs_of_nonneg (mul_nonneg (hπ.nonneg j) hrn_nn)],
        ← sum_mul, sum_erase_eq_sub (Finset.mem_univ i₀), hπ.sum_eq_one]]
  ring

/-- Two-sided maximal variation bounds for discrete IMH (Theorem 5,
`\label{thm: exact convergence rate, discrete}`, Eq. 4.2):
`(1 - π i₀) * (1 - 1 / wStar) ^ t ≤ maxVarDist (imhKernel Measure.count π p)`
`(imhTarget Measure.count π) t ≤ (1 - ⨅ x : (imhTarget Measure.count π).support, π x.1) *`
`(1 - 1 / wStar) ^ t`. -/
theorem maxVarDist_imhKernel_count_bounds [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [TopologicalSpace S] [DiscreteTopology S]
    {π p : S → ℝ} (hπ : IsProbDist π) (hp : IsProbDist p)
    (hp_pos : ∀ i, 0 < p i) {i₀ : S} (hmax : ∀ j : S, imhWeight π p j ≤ imhWeight π p i₀)
    (t : ℕ) :
    (1 - π i₀) * (1 - 1 / imhWeight π p i₀) ^ t ≤
        maxVarDist (imhKernel Measure.count π p) (imhTarget Measure.count π) t ∧
      maxVarDist (imhKernel Measure.count π p) (imhTarget Measure.count π) t ≤
        (1 - ⨅ x : (imhTarget Measure.count π).support, π x.1) *
          (1 - 1 / imhWeight π p i₀) ^ t := by
  have : Nonempty S := ⟨i₀⟩
  have := isMarkovKernel_imhKernel_count (π := π) hp
  have := isProbabilityMeasure_imhTarget_count hπ
  have hw_ge := one_le_imhWeight_of_isMax hπ hp hp_pos hmax
  have hπi₀_pos : 0 < π i₀ := by
    have h1 : 1 ≤ π i₀ / p i₀ := by simpa [imhWeight_apply] using hw_ge
    have h2 : p i₀ ≤ π i₀ := (one_le_div (hp_pos i₀)).mp h1
    exact (hp_pos i₀).trans_le h2
  have hi₀_supp : i₀ ∈ (imhTarget Measure.count π).support :=
    (mem_support_imhTarget_count_iff hπ i₀).mpr hπi₀_pos
  have hr_nn : 0 ≤ 1 - 1 / imhWeight π p i₀ :=
    sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hw_ge)).mpr hw_ge)
  have hrn_nn : 0 ≤ (1 - 1 / imhWeight π p i₀) ^ t := pow_nonneg hr_nn t
  have hbdd : BddBelow (Set.range fun x : (imhTarget Measure.count π).support ↦ π x.1) :=
    (Set.finite_range _).bddBelow
  have hinf_le_i₀ : (⨅ x : (imhTarget Measure.count π).support, π x.1) ≤ π i₀ :=
    ciInf_le hbdd ⟨i₀, hi₀_supp⟩
  have hc_nn : 0 ≤ (1 - ⨅ x : (imhTarget Measure.count π).support, π x.1) *
      (1 - 1 / imhWeight π p i₀) ^ t :=
    mul_nonneg (sub_nonneg.mpr (hinf_le_i₀.trans (hπ.le_one i₀))) hrn_nn
  refine ⟨?_, ?_⟩
  · rw [← probTvDist_imhKernel_count_pow_at_maxWeight hπ hp hp_pos hmax t]
    exact probTvDist_le_maxVarDist t hi₀_supp
  · refine (maxVarDist_le_iff hc_nn).mpr fun x hx ↦ ?_
    have hstep := probTvDist_imhKernel_pow_le_mul_dirac Measure.count Measurable.of_discrete
      Measurable.of_discrete (lintegral_count_ofReal_eq_one hπ) (lintegral_count_ofReal_eq_one hp)
      hπ.nonneg hp.nonneg (fun y hy ↦ (ne_of_gt (hp_pos y) hy).elim) hmax t x
    rw [probTvDist_dirac_imhTarget_count hπ x, mul_comm] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (ciInf_le hbdd ⟨x, hx⟩) 1) hrn_nn)

/-- Specialization of Theorem 5 (`\label{thm: exact convergence rate, discrete}`, Eq. 4.2) when
`π` is strictly positive on `S`: the support infimum coincides with `⨅ i : S, π i`. -/
theorem maxVarDist_imhKernel_count_bounds_of_pos [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [TopologicalSpace S] [DiscreteTopology S]
    {π p : S → ℝ} (hπ : IsProbDist π) (hp : IsProbDist p)
    (hπ_pos : ∀ i, 0 < π i) (hp_pos : ∀ i, 0 < p i)
    {i₀ : S} (hmax : ∀ j : S, imhWeight π p j ≤ imhWeight π p i₀) (t : ℕ) :
    (1 - π i₀) * (1 - 1 / imhWeight π p i₀) ^ t ≤
        maxVarDist (imhKernel Measure.count π p) (imhTarget Measure.count π) t ∧
      maxVarDist (imhKernel Measure.count π p) (imhTarget Measure.count π) t ≤
        (1 - ⨅ i : S, π i) * (1 - 1 / imhWeight π p i₀) ^ t := by
  have : Nonempty S := ⟨i₀⟩
  have hinf_eq : (⨅ x : (imhTarget Measure.count π).support, π x.1) = ⨅ i : S, π i := by
    have : Nonempty (imhTarget Measure.count π).support :=
      ⟨⟨i₀, (mem_support_imhTarget_count_iff hπ i₀).mpr (hπ_pos i₀)⟩⟩
    have hbdd_s : BddBelow (Set.range fun x : (imhTarget Measure.count π).support ↦ π x.1) :=
      (Set.finite_range _).bddBelow
    refine le_antisymm ?_ ?_
    · exact le_ciInf fun i ↦ ciInf_le hbdd_s
        ⟨i, (mem_support_imhTarget_count_iff hπ i).mpr (hπ_pos i)⟩
    · exact le_ciInf fun x ↦ ciInf_le (Set.finite_range π).bddBelow x.1
  simpa only [hinf_eq] using maxVarDist_imhKernel_count_bounds hπ hp hp_pos hmax t

/-- Corollary 3 (`\label{thm: exact convergence rate, discrete}` corollary): at a weight maximizer
`i₀` with `π i₀ < 1`, the exact convergence rate is `1 - 1 / wStar`. -/
theorem hasConvRate_imhKernel_count_at_maxWeight [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {π p : S → ℝ} (hπ : IsProbDist π) (hp : IsProbDist p)
    (hp_pos : ∀ i, 0 < p i) {i₀ : S} (hmax : ∀ j : S, imhWeight π p j ≤ imhWeight π p i₀)
    (hπ_lt : π i₀ < 1) :
    HasConvRate (imhKernel Measure.count π p) (imhTarget Measure.count π) i₀
      (1 - 1 / imhWeight π p i₀) := by
  have hw_ge := one_le_imhWeight_of_isMax hπ hp hp_pos hmax
  have hr_nn : 0 ≤ 1 - 1 / imhWeight π p i₀ :=
    sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hw_ge)).mpr hw_ge)
  refine hasConvRate_of_eventually_le_of_le (sub_pos.mpr hπ_lt) zero_le_one hr_nn
    (Eventually.of_forall fun t ↦
      (probTvDist_imhKernel_count_pow_at_maxWeight hπ hp hp_pos hmax t).ge)
    (Eventually.of_forall fun t ↦ by
      rw [one_mul, probTvDist_imhKernel_count_pow_at_maxWeight hπ hp hp_pos hmax t]
      exact mul_le_of_le_one_left (pow_nonneg hr_nn t) (sub_le_self 1 (hπ.nonneg i₀)))

/-- Boundary witness showing that the non-degeneracy guard `π i₀ < 1` in Corollary 3
(`hasConvRate_imhKernel_count_at_maxWeight`) cannot be omitted: for the Dirac target
`π = ![1, 0]` and uniform proposal `p = ![1 / 2, 1 / 2]` on `Fin 2`, state `0` uniquely maximizes
`imhWeight π p` with `1 - 1 / w⋆ = 1 / 2`, yet the chain initialized at `0` is already stationary
and has convergence rate `0 ≠ 1 / 2`. -/
theorem not_hasConvRate_imhKernel_count_dirac :
    let π : Fin 2 → ℝ := ![1, 0]
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    IsProbDist π ∧ IsProbDist p ∧ (∀ i, 0 < p i) ∧
      (∀ j, imhWeight π p j ≤ imhWeight π p 0) ∧
      1 - 1 / imhWeight π p 0 = 1 / 2 ∧
      HasConvRate (imhKernel Measure.count π p) (imhTarget Measure.count π) 0 0 ∧
      ¬ HasConvRate (imhKernel Measure.count π p) (imhTarget Measure.count π) 0
          (1 - 1 / imhWeight π p 0) := by
  intro π p
  have hπ : IsProbDist π := ⟨fun i ↦ by fin_cases i <;> norm_num [π],
    by simp [Fin.sum_univ_two, π]⟩
  have hp : IsProbDist p := ⟨fun i ↦ by fin_cases i <;> norm_num [p],
    by simp [Fin.sum_univ_two, p]; norm_num⟩
  have hp_pos : ∀ i, 0 < p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hmax : ∀ j, imhWeight π p j ≤ imhWeight π p 0 := fun j ↦ by
    fin_cases j <;> norm_num [imhWeight_apply, π, p]
  have hr : 1 - 1 / imhWeight π p 0 = 1 / 2 := by norm_num [imhWeight_apply, π, p]
  have hzero : HasConvRate (imhKernel Measure.count π p) (imhTarget Measure.count π) 0 0 := by
    rw [HasConvRate]
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun t ht ↦ ?_)
    have htv := probTvDist_imhKernel_count_pow_at_maxWeight hπ hp hp_pos hmax t
    have hπ0 : π 0 = 1 := rfl
    rw [hπ0, sub_self, zero_mul] at htv
    dsimp only
    rw [htv, Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp ht)))]
  refine ⟨hπ, hp, hp_pos, hmax, hr, hzero, fun hbad ↦ ?_⟩
  have heq : (0 : ℝ) = 1 - 1 / imhWeight π p 0 := tendsto_nhds_unique hzero hbad
  linarith

end DiscreteExactBounds

end Papers.arxiv_2008_02455
