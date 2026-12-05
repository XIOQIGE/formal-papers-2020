module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tudor Giurgica-Tiron, Iordanis Kerenidis,
   Farrokh Labib, Anupam Prakash, William Zeng, "Low depth algorithms for quantum amplitude
   estimation", arXiv:2012.03348, https://arxiv.org/abs/2012.03348, DOI:
   https://doi.org/10.22331/q-2022-06-27-745. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Concentration
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplicative Chernoff Bounds, Bernoulli Hypothesis Testing, and Median Boosting

Formalizes the concentration inequalities and statistical preliminaries of `arXiv:2012.03348`:

- **Theorem 3.2** (Multiplicative Chernoff Bounds, `main.tex:487–494`):
  lower tail (`multiplicative_chernoff_lower`), upper tail (`multiplicative_chernoff_upper`),
  repaired two-sided bound with factor `2` (`multiplicative_chernoff_two_sided`), and a concrete
  counterexample (`multiplicative_chernoff_two_sided_without_two_false`) refuting the literal
  two-sided bound on `main.tex:493` lacking the factor `2`.
- **Corollary 3.3 (`c1`, `main.tex:499–512`)**:
  distinguishing two Bernoulli success probabilities `p₀, p₁` with `|p₀ - p₁| > δ` using
  `m ≥ 12 c / δ²` samples, proved for both the midpoint empirical-mean rule
  (`bernoulli_distinguish_midpoint`) and the exact binary maximum likelihood estimator
  (`bernoulli_distinguish_mle`), plus empirical-frequency concentration via
  `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul`.
- **Success-probability boosting** (`main.tex:387–388`):
  boosting a `0.9`-accurate estimator to accuracy probability `≥ 1 - ζ` via the median of
  `O(log (1 / ζ))` independent repetitions (`majority_boost_of_bernoulli`,
  `median_mem_Icc_of_majority`).
-/

public section

namespace Papers.arxiv_2012_03348

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

section MultiplicativeChernoff

private theorem exp_mul_le_linear_on_Icc (t : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp (t * x) ≤ 1 + (Real.exp t - 1) * x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
    (sub_nonneg.mpr hx.2) hx.1 (by ring : (1 - x) + x = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have hmul : x * t = t * x := mul_comm x t
  rw [hmul] at hconv
  linarith

private theorem chernoff_upper_exponent_ineq {β : ℝ} (hβ : 0 ≤ β) :
    β ^ 2 / (2 + β) ≤ (1 + β) * Real.log (1 + β) - β := by
  let g : ℝ → ℝ := fun x ↦ (1 + x) * Real.log (1 + x) - x - x ^ 2 / (2 + x)
  let g' : ℝ → ℝ := fun x ↦ Real.log (1 + x) - (4 * x + x ^ 2) / (2 + x) ^ 2
  have hg'_deriv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt g' (x * (x ^ 2 + 6 * x + 4) / ((1 + x) * (2 + x) ^ 3)) x := by
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := hx
    have h1 : 1 + x ≠ 0 := by linarith
    have h2 : 2 + x ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) ((1 + x)⁻¹) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := (hasDerivAt_id x).const_add 1
      simpa using hlin.log h1
    have hd2 : HasDerivAt (fun y : ℝ ↦ (4 * y + y ^ 2) / (2 + y) ^ 2)
        (((4 + 2 * x) * (2 + x) ^ 2 - (4 * x + x ^ 2) * (2 * (2 + x))) / ((2 + x) ^ 2) ^ 2) x := by
      have hnum : HasDerivAt (fun y : ℝ ↦ 4 * y + y ^ 2) (4 + 2 * x) x := by
        have ha : HasDerivAt (fun y : ℝ ↦ 4 * y) 4 x := by simpa using (hasDerivAt_id x).const_mul 4
        have hb : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
          simpa using (hasDerivAt_pow 2 x)
        exact ha.add hb
      have hden : HasDerivAt (fun y : ℝ ↦ (2 + y) ^ 2) (2 * (2 + x)) x := by
        have hlin : HasDerivAt (fun y : ℝ ↦ 2 + y) 1 x := (hasDerivAt_id x).const_add 2
        have hm := hlin.mul hlin
        have hfun : ((fun y : ℝ ↦ 2 + y) * fun y : ℝ ↦ 2 + y) = fun y ↦ (2 + y) ^ 2 := by
          ext y; simp [sq]
        rw [hfun] at hm
        have hval : 1 * (2 + x) + (2 + x) * 1 = 2 * (2 + x) := by ring
        rwa [hval] at hm
      exact hnum.div hden (pow_ne_zero 2 h2)
    have hsub := hd1.sub hd2
    have hval : (1 + x)⁻¹ -
        ((4 + 2 * x) * (2 + x) ^ 2 - (4 * x + x ^ 2) * (2 * (2 + x))) / ((2 + x) ^ 2) ^ 2 =
        x * (x ^ 2 + 6 * x + 4) / ((1 + x) * (2 + x) ^ 3) := by
      field_simp
      ring
    rw [hval] at hsub
    exact hsub
  have hg'_nonneg : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ g' x := by
    have hmono : MonotoneOn g' (Set.Ici (0 : ℝ)) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x hx ↦ (hg'_deriv x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hg'_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          have hx0 : 0 ≤ x := interior_subset hx
          rw [(hg'_deriv x hx0).deriv]
          positivity)
    intro x hx
    have h0 : g' 0 = 0 := by simp [g']
    rw [← h0]
    exact hmono (le_rfl : (0 : ℝ) ≤ 0) hx hx
  have hg_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt g (g' x) x := by
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := hx
    have h1 : 1 + x ≠ 0 := by linarith
    have h2 : 2 + x ≠ 0 := by linarith
    have hlin : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := (hasDerivAt_id x).const_add 1
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) ((1 + x)⁻¹) x := by
      simpa using hlin.log h1
    have hmul : HasDerivAt (fun y : ℝ ↦ (1 + y) * Real.log (1 + y))
        (1 * Real.log (1 + x) + (1 + x) * (1 + x)⁻¹) x := hlin.mul hlog
    have hdiv : HasDerivAt (fun y : ℝ ↦ y ^ 2 / (2 + y))
        ((2 * x * (2 + x) - x ^ 2 * 1) / (2 + x) ^ 2) x := by
      have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      have hd : HasDerivAt (fun y : ℝ ↦ 2 + y) 1 x := (hasDerivAt_id x).const_add 2
      exact hp.div hd h2
    have htot := (hmul.sub (hasDerivAt_id x)).sub hdiv
    have hval : 1 * Real.log (1 + x) + (1 + x) * (1 + x)⁻¹ - 1 -
        (2 * x * (2 + x) - x ^ 2 * 1) / (2 + x) ^ 2 = g' x := by
      simp only [g']
      field_simp
      ring
    rw [hval] at htot
    exact htot
  have hmono_g : MonotoneOn g (Set.Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hg_deriv x (interior_subset hx)).deriv]
        exact hg'_nonneg x (interior_subset hx))
  have hg0 : g 0 = 0 := by simp [g]
  have hgβ : 0 ≤ g β := by
    rw [← hg0]
    exact hmono_g (le_rfl : (0 : ℝ) ≤ 0) hβ hβ
  simp only [g] at hgβ
  linarith

private theorem chernoff_lower_exponent_ineq {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    β ^ 2 / 2 ≤ β + (1 - β) * Real.log (1 - β) := by
  let h : ℝ → ℝ := fun x ↦ x + (1 - x) * Real.log (1 - x) - x ^ 2 / 2
  let h' : ℝ → ℝ := fun x ↦ -Real.log (1 - x) - x
  have hh'_deriv : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt h' (x / (1 - x)) x := by
    intro x hx
    have h1x : 1 - x ≠ 0 := by linarith [hx.2]
    have hlin : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-1 / (1 - x)) x := hlin.log h1x
    have htot : HasDerivAt h' (-(-1 / (1 - x)) - 1) x := hlog.neg.sub (hasDerivAt_id x)
    have hval : -(-1 / (1 - x)) - 1 = x / (1 - x) := by
      field_simp
      ring
    rw [hval] at htot
    exact htot
  have hh'_nonneg : ∀ x ∈ Set.Ico (0 : ℝ) 1, 0 ≤ h' x := by
    have hmono : MonotoneOn h' (Set.Ico (0 : ℝ) 1) :=
      monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
        (fun x hx ↦ (hh'_deriv x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hh'_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          have hx' : x ∈ Set.Ico (0 : ℝ) 1 := interior_subset hx
          rw [(hh'_deriv x hx').deriv]
          exact div_nonneg hx'.1 (by linarith [hx'.2]))
    intro x hx
    have h0 : h' 0 = 0 := by simp [h']
    rw [← h0]
    exact hmono ⟨le_rfl, by norm_num⟩ hx hx.1
  have hh_deriv : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt h (h' x) x := by
    intro x hx
    have h1x : 1 - x ≠ 0 := by linarith [hx.2]
    have hlin : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-1 / (1 - x)) x := hlin.log h1x
    have hmul : HasDerivAt (fun y : ℝ ↦ (1 - y) * Real.log (1 - y))
        ((-1) * Real.log (1 - x) + (1 - x) * (-1 / (1 - x))) x := hlin.mul hlog
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) (2 * x / 2) x :=
      (by simpa using hasDerivAt_pow 2 x : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x).div_const 2
    have htot : HasDerivAt h
        (1 + ((-1) * Real.log (1 - x) + (1 - x) * (-1 / (1 - x))) - 2 * x / 2) x :=
      ((hasDerivAt_id x).add hmul).sub hsq
    have hval : 1 + ((-1) * Real.log (1 - x) + (1 - x) * (-1 / (1 - x))) - 2 * x / 2 = h' x := by
      simp only [h']
      field_simp
      ring
    rw [hval] at htot
    exact htot
  have hmono_h : MonotoneOn h (Set.Ico (0 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun x hx ↦ (hh_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hh_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hh_deriv x (interior_subset hx)).deriv]
        exact hh'_nonneg x (interior_subset hx))
  have hh0 : h 0 = 0 := by simp [h]
  have hhβ : 0 ≤ h β := by
    rw [← hh0]
    exact hmono_h ⟨le_rfl, by norm_num⟩ ⟨hβ0, hβ1⟩ hβ0
  simp only [h] at hhβ
  linarith

private theorem integrable_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hmeas : Measurable Y)
    (hbound : ∀ ω, Y ω ∈ Set.Icc (0 : ℝ) 1) : Integrable Y μ :=
  Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hbound ω).1]
    exact (hbound ω).2)

private theorem integrable_exp_mul_sum_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} {X : Fin m → Ω → ℝ}
    (hmeas : ∀ i, Measurable (X i)) (hbound : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * ∑ i : Fin m, X i ω)) μ := by
  have hS_meas : Measurable (fun ω ↦ ∑ i : Fin m, X i ω) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ hmeas i
  refine Integrable.of_bound ((hS_meas.const_mul t).exp.aestronglyMeasurable)
    (Real.exp (|t| * (m : ℝ))) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  have hsum0 : 0 ≤ ∑ i : Fin m, X i ω := Finset.sum_nonneg fun i _ ↦ (hbound i ω).1
  have hsum_le : ∑ i : Fin m, X i ω ≤ (m : ℝ) := by
    calc ∑ i : Fin m, X i ω ≤ ∑ _i : Fin m, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ (hbound i ω).2
      _ = (m : ℝ) := by simp
  calc t * ∑ i : Fin m, X i ω ≤ |t| * ∑ i : Fin m, X i ω :=
        mul_le_mul_of_nonneg_right (le_abs_self t) hsum0
    _ ≤ |t| * (m : ℝ) := mul_le_mul_of_nonneg_left hsum_le (abs_nonneg t)

private theorem prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hprod_nn (le_trans hfa hga)

/-- Moment generating function bound for a sum of independent `[0, 1]`-valued random variables:
`E[exp(t ∑ Xᵢ)] ≤ exp((eᵗ - 1) E[∑ Xᵢ])`. -/
theorem mgf_sum_le_exp_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} {X : Fin m → Ω → ℝ}
    (hindep : iIndepFun X μ) (hmeas : ∀ i, Measurable (X i))
    (hbound : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    mgf (fun ω ↦ ∑ i : Fin m, X i ω) μ t ≤
      Real.exp ((Real.exp t - 1) * ∫ ω, (∑ i : Fin m, X i ω) ∂μ) := by
  have hmgf_single : ∀ i : Fin m,
      mgf (X i) μ t ≤ Real.exp ((Real.exp t - 1) * ∫ ω, X i ω ∂μ) := by
    intro i
    have hintX : Integrable (X i) μ := integrable_of_mem_Icc (hmeas i) (hbound i)
    have hintExp : Integrable (fun ω ↦ Real.exp (t * X i ω)) μ := by
      refine Integrable.of_bound (((hmeas i).const_mul t).exp.aestronglyMeasurable)
        (Real.exp |t|) (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      calc t * X i ω ≤ |t| * X i ω := mul_le_mul_of_nonneg_right (le_abs_self t) (hbound i ω).1
        _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left (hbound i ω).2 (abs_nonneg t)
        _ = |t| := mul_one _
    have hlin_int : Integrable (fun ω ↦ 1 + (Real.exp t - 1) * X i ω) μ :=
      (integrable_const (1 : ℝ)).add (hintX.const_mul _)
    calc mgf (X i) μ t
        = ∫ ω, Real.exp (t * X i ω) ∂μ := rfl
      _ ≤ ∫ ω, (1 + (Real.exp t - 1) * X i ω) ∂μ :=
          integral_mono hintExp hlin_int fun ω ↦ exp_mul_le_linear_on_Icc t (hbound i ω)
      _ = 1 + (Real.exp t - 1) * ∫ ω, X i ω ∂μ := by
          rw [integral_add (integrable_const _) (hintX.const_mul _), integral_const,
            Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, integral_const_mul]
      _ ≤ Real.exp ((Real.exp t - 1) * ∫ ω, X i ω ∂μ) := by
          linarith [Real.add_one_le_exp ((Real.exp t - 1) * ∫ ω, X i ω ∂μ)]
  have hsum_fn : (fun ω ↦ ∑ i : Fin m, X i ω) = ∑ i ∈ Finset.univ, X i := by
    ext ω
    simp
  have hint_all : ∀ i ∈ (Finset.univ : Finset (Fin m)), Integrable (X i) μ :=
    fun i _ ↦ integrable_of_mem_Icc (hmeas i) (hbound i)
  have hprod_le :
      ∏ i : Fin m, mgf (X i) μ t ≤
        ∏ i : Fin m, Real.exp ((Real.exp t - 1) * ∫ ω, X i ω ∂μ) :=
    prod_le_prod_real Finset.univ (fun i _ ↦ mgf_nonneg) fun i _ ↦ hmgf_single i
  calc mgf (fun ω ↦ ∑ i : Fin m, X i ω) μ t
      = mgf (∑ i ∈ Finset.univ, X i) μ t := by rw [hsum_fn]
    _ = ∏ i : Fin m, mgf (X i) μ t := hindep.mgf_sum hmeas Finset.univ
    _ ≤ ∏ i : Fin m, Real.exp ((Real.exp t - 1) * ∫ ω, X i ω ∂μ) := hprod_le
    _ = Real.exp (∑ i : Fin m, (Real.exp t - 1) * ∫ ω, X i ω ∂μ) := (Real.exp_sum _ _).symm
    _ = Real.exp ((Real.exp t - 1) * ∫ ω, (∑ i : Fin m, X i ω) ∂μ) := by
        rw [← Finset.mul_sum]
        congr 2
        have hsum_int : ∀ s : Finset (Fin m),
            Integrable (fun ω ↦ ∑ i ∈ s, X i ω) μ ∧
              ∑ i ∈ s, ∫ ω, X i ω ∂μ = ∫ ω, (∑ i ∈ s, X i ω) ∂μ := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            exact ⟨integrable_zero _ _ _, by simp⟩
          | insert a s ha ih =>
            have hsum_eq : (fun ω ↦ ∑ i ∈ insert a s, X i ω) =
                (fun ω ↦ X a ω + ∑ i ∈ s, X i ω) := by
              ext ω; exact Finset.sum_insert ha
            refine ⟨?_, ?_⟩
            · rw [hsum_eq]
              exact (hint_all a (Finset.mem_univ a)).add ih.1
            · rw [Finset.sum_insert ha, ih.2, hsum_eq,
                integral_add (hint_all a (Finset.mem_univ a)) ih.1]
        exact (hsum_int Finset.univ).2

/-- **Theorem 3.2, Part 1** (Multiplicative Chernoff Lower Tail, `main.tex:490`):
for independent `[0, 1]`-valued random variables `X₁, …, Xₘ`, `S = ∑ Xᵢ`, `E = E[S]`, and
`0 < β < 1`, `Pr[S ≤ (1 - β) E] ≤ exp(-β² E / 2)` (and hence for strict `<`). -/
theorem multiplicative_chernoff_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} {X : Fin m → Ω → ℝ}
    (hindep : iIndepFun X μ) (hmeas : ∀ i, Measurable (X i))
    (hbound : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    μ.real {ω | ∑ i : Fin m, X i ω ≤ (1 - β) * ∫ ω', (∑ i : Fin m, X i ω') ∂μ} ≤
      Real.exp (-(β ^ 2 * (∫ ω', (∑ i : Fin m, X i ω') ∂μ) / 2)) := by
  set S : Ω → ℝ := fun ω ↦ ∑ i : Fin m, X i ω
  set E : ℝ := ∫ ω', S ω' ∂μ
  have hE0 : 0 ≤ E :=
    integral_nonneg fun ω ↦ Finset.sum_nonneg fun i _ ↦ (hbound i ω).1
  set t : ℝ := -Real.log (1 - β)
  have ht0 : 0 ≤ t := by
    have hlog : Real.log (1 - β) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    linarith
  have hevent : {ω | S ω ≤ (1 - β) * E} = {ω | -((1 - β) * E) ≤ (-S) ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Pi.neg_apply, neg_le_neg_iff]
  rw [hevent]
  have hint_neg : Integrable (fun ω ↦ Real.exp (t * (-S) ω)) μ := by
    simpa [mul_neg, neg_mul] using integrable_exp_mul_sum_of_mem_Icc hmeas hbound (-t)
  have hmarkov := measure_ge_le_exp_mul_mgf (μ := μ) (X := -S) (-((1 - β) * E)) ht0 hint_neg
  have hmgf : mgf (-S) μ t ≤ Real.exp ((Real.exp (-t) - 1) * E) := by
    rw [mgf_neg]
    exact mgf_sum_le_exp_of_mem_Icc hindep hmeas hbound (-t)
  have hexp_neg_t : Real.exp (-t) = 1 - β := by
    simp only [t, neg_neg]
    exact Real.exp_log (by linarith)
  have hineq := chernoff_lower_exponent_ineq (le_of_lt hβ0) hβ1
  calc μ.real {ω | -((1 - β) * E) ≤ (-S) ω}
      ≤ Real.exp (-t * -((1 - β) * E)) * mgf (-S) μ t := hmarkov
    _ ≤ Real.exp (-t * -((1 - β) * E)) * Real.exp ((Real.exp (-t) - 1) * E) :=
        mul_le_mul_of_nonneg_left hmgf (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-(β + (1 - β) * Real.log (1 - β)) * E) := by
        rw [← Real.exp_add, hexp_neg_t]
        congr 1
        simp only [t]
        ring
    _ ≤ Real.exp (-(β ^ 2 * E / 2)) := by
        refine Real.exp_le_exp.mpr ?_
        have hmul : (β ^ 2 / 2) * E ≤ (β + (1 - β) * Real.log (1 - β)) * E :=
          mul_le_mul_of_nonneg_right hineq hE0
        linarith

/-- Strict-inequality form of Theorem 3.2, Part 1 (`main.tex:490`):
`Pr[S < (1 - β) E] ≤ exp(-β² E / 2)`. -/
theorem multiplicative_chernoff_lower_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} {X : Fin m → Ω → ℝ}
    (hindep : iIndepFun X μ) (hmeas : ∀ i, Measurable (X i))
    (hbound : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    μ.real {ω | ∑ i : Fin m, X i ω < (1 - β) * ∫ ω', (∑ i : Fin m, X i ω') ∂μ} ≤
      Real.exp (-(β ^ 2 * (∫ ω', (∑ i : Fin m, X i ω') ∂μ) / 2)) :=
  (measureReal_mono (fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h)))).trans
    (multiplicative_chernoff_lower hindep hmeas hbound hβ0 hβ1)

/-- **Theorem 3.2, Part 2** (Multiplicative Chernoff Upper Tail, `main.tex:491`):
for independent `[0, 1]`-valued random variables `X₁, …, Xₘ`, `S = ∑ Xᵢ`, `E = E[S]`, and
`β > 0`, `Pr[S ≥ (1 + β) E] ≤ exp(-β² E / (2 + β))` (and hence for strict `>`). -/
theorem multiplicative_chernoff_upper {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} {X : Fin m → Ω → ℝ}
    (hindep : iIndepFun X μ) (hmeas : ∀ i, Measurable (X i))
    (hbound : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) {β : ℝ} (hβ0 : 0 < β) :
    μ.real {ω | (1 + β) * ∫ ω', (∑ i : Fin m, X i ω') ∂μ ≤ ∑ i : Fin m, X i ω} ≤
      Real.exp (-(β ^ 2 * (∫ ω', (∑ i : Fin m, X i ω') ∂μ) / (2 + β))) := by
  set S : Ω → ℝ := fun ω ↦ ∑ i : Fin m, X i ω
  set E : ℝ := ∫ ω', S ω' ∂μ
  have hE0 : 0 ≤ E :=
    integral_nonneg fun ω ↦ Finset.sum_nonneg fun i _ ↦ (hbound i ω).1
  set t : ℝ := Real.log (1 + β)
  have ht0 : 0 ≤ t := Real.log_nonneg (by linarith)
  have hint := integrable_exp_mul_sum_of_mem_Icc (μ := μ) hmeas hbound t
  have hmarkov := measure_ge_le_exp_mul_mgf (μ := μ) (X := S) ((1 + β) * E) ht0 hint
  have hmgf := mgf_sum_le_exp_of_mem_Icc hindep hmeas hbound t
  have hexp_t : Real.exp t = 1 + β := Real.exp_log (by linarith)
  have hineq := chernoff_upper_exponent_ineq (le_of_lt hβ0)
  calc μ.real {ω | (1 + β) * E ≤ S ω}
      ≤ Real.exp (-t * ((1 + β) * E)) * mgf S μ t := hmarkov
    _ ≤ Real.exp (-t * ((1 + β) * E)) * Real.exp ((Real.exp t - 1) * E) :=
        mul_le_mul_of_nonneg_left hmgf (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-((1 + β) * Real.log (1 + β) - β) * E) := by
        rw [← Real.exp_add, hexp_t]
        congr 1
        simp only [t]
        ring
    _ ≤ Real.exp (-(β ^ 2 * E / (2 + β))) := by
        refine Real.exp_le_exp.mpr ?_
        have hmul : (β ^ 2 / (2 + β)) * E ≤ ((1 + β) * Real.log (1 + β) - β) * E :=
          mul_le_mul_of_nonneg_right hineq hE0
        rw [div_mul_eq_mul_div] at hmul
        linarith

/-- Strict-inequality form of Theorem 3.2, Part 2 (`main.tex:491`):
`Pr[S > (1 + β) E] ≤ exp(-β² E / (2 + β))`. -/
theorem multiplicative_chernoff_upper_gt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} {X : Fin m → Ω → ℝ}
    (hindep : iIndepFun X μ) (hmeas : ∀ i, Measurable (X i))
    (hbound : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) {β : ℝ} (hβ0 : 0 < β) :
    μ.real {ω | (1 + β) * ∫ ω', (∑ i : Fin m, X i ω') ∂μ < ∑ i : Fin m, X i ω} ≤
      Real.exp (-(β ^ 2 * (∫ ω', (∑ i : Fin m, X i ω') ∂μ) / (2 + β))) :=
  (measureReal_mono (fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h)))).trans
    (multiplicative_chernoff_upper hindep hmeas hbound hβ0)

/-- **Repaired Theorem 3.2, Two-Sided Bound (`main.tex:493`)**:
for `0 < β < 1`, combining the lower and upper tails via a union bound yields
`Pr[|S - E| ≥ β E] ≤ 2 exp(-β² E / 3)`. (The literal `main.tex:493` omitted the factor `2`;
see `multiplicative_chernoff_two_sided_without_two_false`.) -/
theorem multiplicative_chernoff_two_sided {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} {X : Fin m → Ω → ℝ}
    (hindep : iIndepFun X μ) (hmeas : ∀ i, Measurable (X i))
    (hbound : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    μ.real {ω | β * ∫ ω', (∑ i : Fin m, X i ω') ∂μ ≤
        |(∑ i : Fin m, X i ω) - ∫ ω', (∑ i : Fin m, X i ω') ∂μ|} ≤
      2 * Real.exp (-(β ^ 2 * (∫ ω', (∑ i : Fin m, X i ω') ∂μ) / 3)) := by
  set S : Ω → ℝ := fun ω ↦ ∑ i : Fin m, X i ω
  set E : ℝ := ∫ ω', S ω' ∂μ
  have hE0 : 0 ≤ E :=
    integral_nonneg fun ω ↦ Finset.sum_nonneg fun i _ ↦ (hbound i ω).1
  have hsub : {ω | β * E ≤ |S ω - E|} ⊆
      {ω | S ω ≤ (1 - β) * E} ∪ {ω | (1 + β) * E ≤ S ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs.mp hω with h1 | h2
    · right; linarith
    · left; linarith
  have hunion : μ.real {ω | β * E ≤ |S ω - E|} ≤
      μ.real {ω | S ω ≤ (1 - β) * E} + μ.real {ω | (1 + β) * E ≤ S ω} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hlow := multiplicative_chernoff_lower hindep hmeas hbound hβ0 hβ1
  have hup := multiplicative_chernoff_upper hindep hmeas hbound hβ0
  have hlow3 : Real.exp (-(β ^ 2 * E / 2)) ≤ Real.exp (-(β ^ 2 * E / 3)) := by
    refine Real.exp_le_exp.mpr ?_
    have hnum : 0 ≤ β ^ 2 * E := by positivity
    linarith
  have hup3 : Real.exp (-(β ^ 2 * E / (2 + β))) ≤ Real.exp (-(β ^ 2 * E / 3)) := by
    refine Real.exp_le_exp.mpr ?_
    have hnum : 0 ≤ β ^ 2 * E := by positivity
    have hdiv : β ^ 2 * E / 3 ≤ β ^ 2 * E / (2 + β) :=
      div_le_div_of_nonneg_left hnum (by linarith) (by linarith)
    linarith
  linarith

end MultiplicativeChernoff

section BernoulliDistinguishing

/-- Bernoulli `PMF Bool` with success probability `p ∈ [0, 1]`. -/
noncomputable def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) <| by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, ← ENNReal.ofReal_add hp0 (by linarith : 0 ≤ 1 - p)]
    norm_num

@[simp]
theorem bernoulliPMF_apply_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliPMF p hp0 hp1 true = ENNReal.ofReal p := by
  simp [bernoulliPMF]

@[simp]
theorem bernoulliPMF_apply_false (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliPMF p hp0 hp1 false = ENNReal.ofReal (1 - p) := by
  simp [bernoulliPMF]

/-- **Counterexample to literal `main.tex:493`**:
for `m = 1`, `X₀ ~ Bernoulli(1/2)`, and `β = 1/2`, we have `E = 1/2`,
`Pr[|X₀ - E| ≥ β E] = 1`, whereas `exp(-β² E / 3) = exp(-1/24) < 1`. Thus the two-sided
Chernoff bound on `main.tex:493` requires the factor `2`. -/
theorem multiplicative_chernoff_two_sided_without_two_false :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (X : Fin 1 → Bool → ℝ) (β : ℝ),
      iIndepFun X μ ∧ (∀ i, Measurable (X i)) ∧ (∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) ∧
      0 < β ∧ β < 1 ∧
      Real.exp (-(β ^ 2 * (∫ ω', (∑ i : Fin 1, X i ω') ∂μ) / 3)) <
        μ.real {ω | β * ∫ ω', (∑ i : Fin 1, X i ω') ∂μ ≤
          |(∑ i : Fin 1, X i ω) - ∫ ω', (∑ i : Fin 1, X i ω') ∂μ|} := by
  let pHalf : PMF Bool := bernoulliPMF (1 / 2) (by norm_num) (by norm_num)
  let μ : Measure Bool := pHalf.toMeasure
  have hprob : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure pHalf
  let X : Fin 1 → Bool → ℝ := fun _ b ↦ if b then 1 else 0
  refine ⟨μ, hprob, X, 1 / 2, ?_, ?_, ?_, by norm_num, by norm_num, ?_⟩
  · rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    rcases Finset.eq_empty_or_nonempty S with rfl | ⟨i, hi⟩
    · simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ, Finset.prod_empty,
        measure_univ]
    · have hS : S = {i} := by
        ext j
        simp [Subsingleton.elim j i, hi]
      rw [hS]
      simp
  · intro _; exact measurable_of_finite _
  · intro _ b; cases b <;> simp [X]
  · have hE : ∫ ω', (∑ i : Fin 1, X i ω') ∂μ = 1 / 2 := by
      simp only [Fin.sum_univ_one, X, μ]
      rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, smul_eq_mul, mul_one, mul_zero, add_zero,
        Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        pHalf, bernoulliPMF_apply_true, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hset : {ω : Bool | (1 / 2 : ℝ) * (1 / 2 : ℝ) ≤ |(∑ i : Fin 1, X i ω) - 1 / 2|} =
        Set.univ := by
      ext b
      cases b <;> simp [X] <;> norm_num
    rw [hE, hset, Measure.real_def, measure_univ, ENNReal.toReal_one]
    exact Real.exp_lt_one_iff.mpr (by norm_num)

/-- `m` independent Bernoulli(`p`) samples as a `PMF (Fin m → Bool)` via
`Cslib.Probability.PMF.pi`. -/
noncomputable def bernoulliSamples (m : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF (Fin m → Bool) :=
  Cslib.Probability.PMF.pi (fun _ : Fin m ↦ bernoulliPMF p hp0 hp1)

/-- Congruence of `bernoulliSamples` in the success probability `p`. -/
theorem bernoulliSamples_congr {m : ℕ} {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p = q) :
    bernoulliSamples m p hp0 hp1 = bernoulliSamples m q hq0 hq1 := by
  subst hpq; rfl

/-- Empirical success frequency `(1 / m) ∑ j, 1_{ω j = true}` of `m` Boolean samples. -/
noncomputable def empiricalProb {m : ℕ} (ω : Fin m → Bool) : ℝ :=
  (∑ j : Fin m, if ω j then (1 : ℝ) else 0) / (m : ℝ)

/-- For `m > 0`, `empiricalProb ω` lies in `[0, 1]`. -/
theorem empiricalProb_mem_Icc {m : ℕ} (hm : 0 < m) (ω : Fin m → Bool) :
    0 ≤ empiricalProb ω ∧ empiricalProb ω ≤ 1 := by
  unfold empiricalProb
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun j _ ↦ by split_ifs <;> norm_num) (Nat.cast_nonneg m)
  · rw [div_le_one (Nat.cast_pos.mpr hm)]
    calc ∑ j : Fin m, (if ω j then (1 : ℝ) else 0)
        ≤ ∑ _j : Fin m, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by split_ifs <;> norm_num
      _ = (m : ℝ) := by simp

theorem bernoulliPMF_expect_indicator (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ b : Bool, (bernoulliPMF p hp0 hp1 b).toReal * (if b then (1 : ℝ) else 0) = p := by
  rw [Fintype.sum_bool]
  simp [hp0]

/-- Outer-measure probability of any set under a `PMF` is at most `1`. -/
theorem pmf_toOuterMeasure_le_one {α : Type*} (P : PMF α) (s : Set α) :
    P.toOuterMeasure s ≤ 1 := by
  calc P.toOuterMeasure s ≤ P.toOuterMeasure Set.univ := P.toOuterMeasure.mono (Set.subset_univ s)
    _ = 1 := by rw [PMF.toOuterMeasure_apply]; simp [P.tsum_coe]

/-- Outer-measure probability of any set under a `PMF` is finite (`≠ ⊤`). -/
theorem pmf_toOuterMeasure_ne_top {α : Type*} (P : PMF α) (s : Set α) :
    P.toOuterMeasure s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one P s)

private lemma bool_indicator_mem_Icc {α : Type*} {P : α → PMF Bool}
    (i : α) (b : Bool) (_ : b ∈ (P i).support) :
    (if b then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
  cases b <;> simp

private lemma bernoulliSamples_sum_mean (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ _i : Fin m, ∑ b : Bool,
      (bernoulliPMF p hp0 hp1 b).toReal * (if b then (1 : ℝ) else 0) = (m : ℝ) * p := by
  simp_rw [bernoulliPMF_expect_indicator]
  simp

/-- Two-sided Hoeffding concentration for the empirical Bernoulli frequency, directly invoking
`Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul`:
for `m > 0` and `η ≥ 0`, `Pr[|p̂ - p| ≥ η] ≤ 2 exp(-2 m η²)`. -/
theorem bernoulliSamples_empiricalProb_dev_le {m : ℕ} (hm : 0 < m)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {η : ℝ} (hη : 0 ≤ η) :
    ((bernoulliSamples m p hp0 hp1).toOuterMeasure
      {ω | η ≤ |empiricalProb ω - p|}).toReal ≤
      2 * Real.exp (-2 * (m : ℝ) * η ^ 2) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h := Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul
    (fun _ : Fin m ↦ bernoulliPMF p hp0 hp1)
    (fun _ b ↦ if b then (1 : ℝ) else 0)
    (bool_indicator_mem_Icc (P := fun _ : Fin m ↦ bernoulliPMF p hp0 hp1)) hη
  have hevent : {ω : Fin m → Bool | η ≤ |empiricalProb ω - p|} =
      {ω | (Fintype.card (Fin m) : ℝ) * η ≤
        |(∑ i : Fin m, if ω i then (1 : ℝ) else 0) -
          ∑ _i : Fin m, ∑ b : Bool,
            (bernoulliPMF p hp0 hp1 b).toReal * (if b then (1 : ℝ) else 0)|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Fintype.card_fin, bernoulliSamples_sum_mean, empiricalProb]
    have hdiff : (∑ i : Fin m, if ω i then (1 : ℝ) else 0) - (m : ℝ) * p =
        (m : ℝ) * ((∑ i : Fin m, if ω i then (1 : ℝ) else 0) / (m : ℝ) - p) := by
      field_simp
    rw [hdiff, abs_mul, abs_of_pos hmR, mul_le_mul_iff_right₀ hmR]
  rw [bernoulliSamples, hevent]
  simpa [Fintype.card_fin] using h

/-- Lower-tail Hoeffding concentration for `empiricalProb`:
`Pr[p̂ ≤ p - η] ≤ exp(-2 m η²)`. -/
theorem bernoulliSamples_empiricalProb_le_sub {m : ℕ} (hm : 0 < m)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {η : ℝ} (hη : 0 ≤ η) :
    ((bernoulliSamples m p hp0 hp1).toOuterMeasure
      {ω | empiricalProb ω ≤ p - η}).toReal ≤
      Real.exp (-2 * (m : ℝ) * η ^ 2) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h := Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul
    (fun _ : Fin m ↦ bernoulliPMF p hp0 hp1)
    (fun _ b ↦ if b then (1 : ℝ) else 0)
    (bool_indicator_mem_Icc (P := fun _ : Fin m ↦ bernoulliPMF p hp0 hp1)) hη
  have hevent : {ω : Fin m → Bool | empiricalProb ω ≤ p - η} =
      {ω | (∑ i : Fin m, if ω i then (1 : ℝ) else 0) ≤
        (∑ _i : Fin m, ∑ b : Bool,
          (bernoulliPMF p hp0 hp1 b).toReal * (if b then (1 : ℝ) else 0)) -
          (Fintype.card (Fin m) : ℝ) * η} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Fintype.card_fin, bernoulliSamples_sum_mean, empiricalProb]
    rw [div_le_iff₀ hmR]
    constructor <;> intro hle <;> linarith
  rw [bernoulliSamples, hevent]
  simpa [Fintype.card_fin] using h

/-- Upper-tail Hoeffding concentration for `empiricalProb`:
`Pr[p + η ≤ p̂] ≤ exp(-2 m η²)`. -/
theorem bernoulliSamples_empiricalProb_ge_add {m : ℕ} (hm : 0 < m)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {η : ℝ} (hη : 0 ≤ η) :
    ((bernoulliSamples m p hp0 hp1).toOuterMeasure
      {ω | p + η ≤ empiricalProb ω}).toReal ≤
      Real.exp (-2 * (m : ℝ) * η ^ 2) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h := Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul
    (fun _ : Fin m ↦ bernoulliPMF p hp0 hp1)
    (fun _ b ↦ if b then (1 : ℝ) else 0)
    (bool_indicator_mem_Icc (P := fun _ : Fin m ↦ bernoulliPMF p hp0 hp1)) hη
  have hevent : {ω : Fin m → Bool | p + η ≤ empiricalProb ω} =
      {ω | (∑ _i : Fin m, ∑ b : Bool,
          (bernoulliPMF p hp0 hp1 b).toReal * (if b then (1 : ℝ) else 0)) +
          (Fintype.card (Fin m) : ℝ) * η ≤
          ∑ i : Fin m, if ω i then (1 : ℝ) else 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Fintype.card_fin, bernoulliSamples_sum_mean, empiricalProb]
    rw [le_div_iff₀ hmR]
    constructor <;> intro hle <;> linarith
  rw [bernoulliSamples, hevent]
  simpa [Fintype.card_fin] using h

/-- Complement probability identity for finite `PMF` events:
`(P.toOuterMeasure sᶜ).toReal = 1 - (P.toOuterMeasure s).toReal`. -/
theorem pmf_toOuterMeasure_compl_toReal {α : Type*} [Finite α] (P : PMF α) (s : Set α) :
    (P.toOuterMeasure sᶜ).toReal = 1 - (P.toOuterMeasure s).toReal := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hadd : P.toOuterMeasure s + P.toOuterMeasure sᶜ = 1 := by
    rw [PMF.toOuterMeasure_apply_fintype, PMF.toOuterMeasure_apply_fintype,
      ← Finset.sum_add_distrib]
    have hsum : ∀ x : α, s.indicator P x + sᶜ.indicator P x = P x := fun x ↦ by
      by_cases hx : x ∈ s <;> simp [Set.indicator, hx]
    simp_rw [hsum]
    have htsum : ∑ x : α, P x = ∑' x : α, P x := (tsum_fintype _).symm
    rw [htsum, P.tsum_coe]
  have htoReal : (P.toOuterMeasure s).toReal + (P.toOuterMeasure sᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (pmf_toOuterMeasure_ne_top P s) (pmf_toOuterMeasure_ne_top P sᶜ),
      hadd, ENNReal.toReal_one]
  linarith

/-- Midpoint classifier distinguishing `p₀` (`false`) from `p₁` (`true`) via the empirical
frequency `empiricalProb ω`. -/
noncomputable def midpointClassifier (p₀ p₁ : ℝ) {m : ℕ} (ω : Fin m → Bool) : Bool :=
  decide (|empiricalProb ω - p₁| < |empiricalProb ω - p₀|)

/-- Exact Bernoulli likelihood `p ^ k * (1 - p) ^ (m - k)` of sample vector `ω`. -/
noncomputable def bernoulliLikelihood (p : ℝ) {m : ℕ} (ω : Fin m → Bool) : ℝ :=
  ∏ j : Fin m, if ω j then p else 1 - p

/-- Exact binary maximum likelihood classifier choosing `true` (`p₁`) iff `p₁` assigns strictly
higher likelihood than `p₀`. -/
noncomputable def bernoulliBinaryMLE (p₀ p₁ : ℝ) {m : ℕ} (ω : Fin m → Bool) : Bool :=
  decide (bernoulliLikelihood p₀ ω < bernoulliLikelihood p₁ ω)

/-- **Corollary 3.3 (`c1`, `main.tex:499–512`, midpoint rule)**:
given `c : ℝ`, `δ > 0`, `p₀, p₁ ∈ [0, 1]` with `|p₀ - p₁| > δ`, and `m ≥ 12 c / δ²`
(`m > 0`), the midpoint classifier correctly distinguishes `p₀` (`false`) from `p₁` (`true`)
with probability at least `1 - 2 e^{-c}` under both hypotheses. -/
theorem bernoulli_distinguish_midpoint {c δ p₀ p₁ : ℝ}
    (hδ0 : 0 < δ) (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ 1) (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1)
    (hsep : δ < |p₀ - p₁|) {m : ℕ} (hm : 0 < m) (hm_ge : 12 * c / δ ^ 2 ≤ (m : ℝ)) :
    1 - 2 * Real.exp (-c) ≤
        ((bernoulliSamples m p₀ hp₀0 hp₀1).toOuterMeasure
          {ω | midpointClassifier p₀ p₁ ω = false}).toReal ∧
    1 - 2 * Real.exp (-c) ≤
        ((bernoulliSamples m p₁ hp₁0 hp₁1).toOuterMeasure
          {ω | midpointClassifier p₀ p₁ ω = true}).toReal := by
  have hexp_le : 2 * Real.exp (-2 * (m : ℝ) * (δ / 2) ^ 2) ≤ 2 * Real.exp (-c) := by
    by_cases hc : 0 ≤ c
    · have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ0
      have hm_mul : 12 * c ≤ (m : ℝ) * δ ^ 2 := by
        rwa [div_le_iff₀ hδ2] at hm_ge
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      nlinarith
    · push Not at hc
      have hnonpos : -2 * (m : ℝ) * (δ / 2) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (δ / 2)]
      have h1 : Real.exp (-2 * (m : ℝ) * (δ / 2) ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr hnonpos
      have h2 : 1 ≤ Real.exp (-c) := Real.one_le_exp (by linarith)
      linarith
  have hdev0 := bernoulliSamples_empiricalProb_dev_le hm hp₀0 hp₀1 (by positivity : 0 ≤ δ / 2)
  have hdev1 := bernoulliSamples_empiricalProb_dev_le hm hp₁0 hp₁1 (by positivity : 0 ≤ δ / 2)
  constructor
  · have hsub : {ω : Fin m → Bool | midpointClassifier p₀ p₁ ω = false}ᶜ ⊆
        {ω | δ / 2 ≤ |empiricalProb ω - p₀|} := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, midpointClassifier, decide_eq_false_iff_not,
        not_not] at hω ⊢
      have htri : |p₀ - p₁| ≤ |empiricalProb ω - p₀| + |empiricalProb ω - p₁| := by
        have : p₀ - p₁ = (empiricalProb ω - p₁) - (empiricalProb ω - p₀) := by ring
        rw [this]
        linarith [abs_sub (empiricalProb ω - p₁) (empiricalProb ω - p₀)]
      linarith
    have herr : ((bernoulliSamples m p₀ hp₀0 hp₀1).toOuterMeasure
        {ω | midpointClassifier p₀ p₁ ω = false}ᶜ).toReal ≤ 2 * Real.exp (-c) :=
      (ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
        ((bernoulliSamples m p₀ hp₀0 hp₀1).toOuterMeasure.mono hsub)).trans
        (hdev0.trans hexp_le)
    rw [pmf_toOuterMeasure_compl_toReal] at herr
    linarith
  · have hsub : {ω : Fin m → Bool | midpointClassifier p₀ p₁ ω = true}ᶜ ⊆
        {ω | δ / 2 ≤ |empiricalProb ω - p₁|} := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, midpointClassifier, decide_eq_true_eq,
        not_lt] at hω ⊢
      have htri : |p₀ - p₁| ≤ |empiricalProb ω - p₀| + |empiricalProb ω - p₁| := by
        have : p₀ - p₁ = (empiricalProb ω - p₁) - (empiricalProb ω - p₀) := by ring
        rw [this]
        linarith [abs_sub (empiricalProb ω - p₁) (empiricalProb ω - p₀)]
      linarith
    have herr : ((bernoulliSamples m p₁ hp₁0 hp₁1).toOuterMeasure
        {ω | midpointClassifier p₀ p₁ ω = true}ᶜ).toReal ≤ 2 * Real.exp (-c) :=
      (ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
        ((bernoulliSamples m p₁ hp₁0 hp₁1).toOuterMeasure.mono hsub)).trans
        (hdev1.trans hexp_le)
    rw [pmf_toOuterMeasure_compl_toReal] at herr
    linarith

private theorem bhattacharyya_coeff_le_exp {p₀ p₁ δ : ℝ} (hδ0 : 0 ≤ δ)
    (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ 1) (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1)
    (hsep : δ ≤ |p₀ - p₁|) :
    Real.sqrt (p₀ * p₁) + Real.sqrt ((1 - p₀) * (1 - p₁)) ≤ Real.exp (-(δ ^ 2 / 4)) := by
  have h1m₀ : 0 ≤ 1 - p₀ := by linarith
  have h1m₁ : 0 ≤ 1 - p₁ := by linarith
  have hdiff1 : |p₀ - p₁| ≤ 2 * |Real.sqrt p₀ - Real.sqrt p₁| := by
    have hfac : p₀ - p₁ = (Real.sqrt p₀ - Real.sqrt p₁) * (Real.sqrt p₀ + Real.sqrt p₁) := by
      nlinarith [Real.sq_sqrt hp₀0, Real.sq_sqrt hp₁0]
    have hsum_le : Real.sqrt p₀ + Real.sqrt p₁ ≤ 2 := by
      have h1 : Real.sqrt p₀ ≤ 1 := (Real.sqrt_le_sqrt hp₀1).trans_eq Real.sqrt_one
      have h2 : Real.sqrt p₁ ≤ 1 := (Real.sqrt_le_sqrt hp₁1).trans_eq Real.sqrt_one
      linarith
    rw [hfac, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt p₀ + Real.sqrt p₁)]
    nlinarith [abs_nonneg (Real.sqrt p₀ - Real.sqrt p₁)]
  have hdiff2 : |p₀ - p₁| ≤ 2 * |Real.sqrt (1 - p₀) - Real.sqrt (1 - p₁)| := by
    have hfac : (1 - p₁) - (1 - p₀) =
        (Real.sqrt (1 - p₁) - Real.sqrt (1 - p₀)) * (Real.sqrt (1 - p₁) + Real.sqrt (1 - p₀)) := by
      nlinarith [Real.sq_sqrt h1m₀, Real.sq_sqrt h1m₁]
    have hsum_le : Real.sqrt (1 - p₁) + Real.sqrt (1 - p₀) ≤ 2 := by
      have h1 : Real.sqrt (1 - p₁) ≤ 1 :=
        (Real.sqrt_le_sqrt (by linarith : 1 - p₁ ≤ 1)).trans_eq Real.sqrt_one
      have h2 : Real.sqrt (1 - p₀) ≤ 1 :=
        (Real.sqrt_le_sqrt (by linarith : 1 - p₀ ≤ 1)).trans_eq Real.sqrt_one
      linarith
    have heq : |p₀ - p₁| = |(1 - p₁) - (1 - p₀)| := by congr 1; ring
    rw [heq, hfac, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ Real.sqrt (1 - p₁) + Real.sqrt (1 - p₀)), abs_sub_comm]
    nlinarith [abs_nonneg (Real.sqrt (1 - p₀) - Real.sqrt (1 - p₁))]
  have hhell : 1 - (Real.sqrt (p₀ * p₁) + Real.sqrt ((1 - p₀) * (1 - p₁))) =
      ((Real.sqrt p₀ - Real.sqrt p₁) ^ 2 +
        (Real.sqrt (1 - p₀) - Real.sqrt (1 - p₁)) ^ 2) / 2 := by
    rw [Real.sqrt_mul hp₀0, Real.sqrt_mul h1m₀]
    nlinarith [Real.sq_sqrt hp₀0, Real.sq_sqrt hp₁0, Real.sq_sqrt h1m₀, Real.sq_sqrt h1m₁]
  have hsq1 : δ ^ 2 / 4 ≤ (Real.sqrt p₀ - Real.sqrt p₁) ^ 2 := by
    have hle : δ ≤ 2 * |Real.sqrt p₀ - Real.sqrt p₁| := le_trans hsep hdiff1
    have hsq : δ ^ 2 ≤ (2 * |Real.sqrt p₀ - Real.sqrt p₁|) ^ 2 := by nlinarith
    rw [mul_pow, sq_abs] at hsq
    linarith
  have hsq2 : δ ^ 2 / 4 ≤ (Real.sqrt (1 - p₀) - Real.sqrt (1 - p₁)) ^ 2 := by
    have hle : δ ≤ 2 * |Real.sqrt (1 - p₀) - Real.sqrt (1 - p₁)| := le_trans hsep hdiff2
    have hsq : δ ^ 2 ≤ (2 * |Real.sqrt (1 - p₀) - Real.sqrt (1 - p₁)|) ^ 2 := by nlinarith
    rw [mul_pow, sq_abs] at hsq
    linarith
  have hbound : Real.sqrt (p₀ * p₁) + Real.sqrt ((1 - p₀) * (1 - p₁)) ≤ 1 - δ ^ 2 / 4 := by
    linarith
  exact hbound.trans (by linarith [Real.add_one_le_exp (-(δ ^ 2 / 4))])

private theorem bernoulliSamples_apply_toReal (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ω : Fin m → Bool) :
    (bernoulliSamples m p hp0 hp1 ω).toReal = bernoulliLikelihood p ω := by
  rw [bernoulliSamples, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
  unfold bernoulliLikelihood
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  cases h : ω j
  · simp [ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p)]
  · simp [ENNReal.toReal_ofReal hp0]

private theorem sum_sqrt_mul_bernoulliLikelihood (m : ℕ) {p₀ p₁ : ℝ}
    (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ 1) (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) :
    ∑ ω : Fin m → Bool, Real.sqrt (bernoulliLikelihood p₀ ω * bernoulliLikelihood p₁ ω) =
      (Real.sqrt (p₀ * p₁) + Real.sqrt ((1 - p₀) * (1 - p₁))) ^ m := by
  have hterm : ∀ ω : Fin m → Bool,
      Real.sqrt (bernoulliLikelihood p₀ ω * bernoulliLikelihood p₁ ω) =
        ∏ j : Fin m, if ω j then Real.sqrt (p₀ * p₁) else Real.sqrt ((1 - p₀) * (1 - p₁)) := by
    intro ω
    unfold bernoulliLikelihood
    rw [← Finset.prod_mul_distrib]
    have hprod_eq :
        ∏ j : Fin m, (if ω j then p₀ else 1 - p₀) * (if ω j then p₁ else 1 - p₁) =
          ∏ j : Fin m, if ω j then p₀ * p₁ else (1 - p₀) * (1 - p₁) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      cases ω j <;> simp
    rw [hprod_eq]
    have hsq :
        (∏ j : Fin m,
            if ω j then Real.sqrt (p₀ * p₁) else Real.sqrt ((1 - p₀) * (1 - p₁))) ^ 2 =
          ∏ j : Fin m, if ω j then p₀ * p₁ else (1 - p₀) * (1 - p₁) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      cases ω j
      · simp [Real.sq_sqrt (by nlinarith : 0 ≤ (1 - p₀) * (1 - p₁))]
      · simp [Real.sq_sqrt (by nlinarith : 0 ≤ p₀ * p₁)]
    rw [← hsq, Real.sqrt_sq]
    exact Finset.prod_nonneg fun j _ ↦ by cases ω j <;> positivity
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) ↦
    if b then Real.sqrt (p₀ * p₁) else Real.sqrt ((1 - p₀) * (1 - p₁)))]
  simp

/-- **Corollary 3.3 (`c1`, `main.tex:499–512`, exact Bernoulli MLE)**:
under the same hypotheses `|p₀ - p₁| > δ` and `m ≥ 12 c / δ²`, the exact binary maximum
likelihood estimator `bernoulliBinaryMLE p₀ p₁` also distinguishes `p₀` from `p₁` with
probability at least `1 - 2 e^{-c}` (via the Bhattacharyya bound `≤ exp(-m δ² / 4)`). -/
theorem bernoulli_distinguish_mle {c δ p₀ p₁ : ℝ}
    (hδ0 : 0 < δ) (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ 1) (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1)
    (hsep : δ < |p₀ - p₁|) {m : ℕ} (hm_ge : 12 * c / δ ^ 2 ≤ (m : ℝ)) :
    1 - 2 * Real.exp (-c) ≤
        ((bernoulliSamples m p₀ hp₀0 hp₀1).toOuterMeasure
          {ω | bernoulliBinaryMLE p₀ p₁ ω = false}).toReal ∧
    1 - 2 * Real.exp (-c) ≤
        ((bernoulliSamples m p₁ hp₁0 hp₁1).toOuterMeasure
          {ω | bernoulliBinaryMLE p₀ p₁ ω = true}).toReal := by
  classical
  have hbhatt : (Real.sqrt (p₀ * p₁) + Real.sqrt ((1 - p₀) * (1 - p₁))) ^ m ≤
      2 * Real.exp (-c) := by
    have hb1 := bhattacharyya_coeff_le_exp (le_of_lt hδ0) hp₀0 hp₀1 hp₁0 hp₁1 (le_of_lt hsep)
    have hpow : (Real.sqrt (p₀ * p₁) + Real.sqrt ((1 - p₀) * (1 - p₁))) ^ m ≤
        Real.exp (-((m : ℝ) * δ ^ 2 / 4)) := by
      calc (Real.sqrt (p₀ * p₁) + Real.sqrt ((1 - p₀) * (1 - p₁))) ^ m
          ≤ (Real.exp (-(δ ^ 2 / 4))) ^ m :=
            pow_le_pow_left₀ (by positivity) hb1 m
        _ = Real.exp (-((m : ℝ) * δ ^ 2 / 4)) := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
    by_cases hc : 0 ≤ c
    · have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ0
      have hm_mul : 12 * c ≤ (m : ℝ) * δ ^ 2 := by rwa [div_le_iff₀ hδ2] at hm_ge
      have hexp : Real.exp (-((m : ℝ) * δ ^ 2 / 4)) ≤ Real.exp (-c) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith [Real.exp_pos (-c)]
    · push Not at hc
      have hnonpos : -((m : ℝ) * δ ^ 2 / 4) ≤ 0 := by nlinarith [sq_nonneg δ]
      have h1 : Real.exp (-((m : ℝ) * δ ^ 2 / 4)) ≤ 1 := Real.exp_le_one_iff.mpr hnonpos
      have h2 : 1 ≤ Real.exp (-c) := Real.one_le_exp (by linarith)
      linarith
  have hlik_nn : ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 → ∀ ω : Fin m → Bool, 0 ≤ bernoulliLikelihood p ω :=
    fun hp0 hp1 ω ↦ Finset.prod_nonneg fun j _ ↦ by cases ω j <;> simp <;> linarith
  have herr_bound : ∀ {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
      (s : Set (Fin m → Bool)),
      (∀ ω ∈ s, bernoulliLikelihood p ω ≤ bernoulliLikelihood q ω) →
      ((bernoulliSamples m p hp0 hp1).toOuterMeasure s).toReal ≤
        ∑ ω : Fin m → Bool, Real.sqrt (bernoulliLikelihood p ω * bernoulliLikelihood q ω) := by
    intro p q hp0 hp1 hq0 hq1 s hs
    rw [PMF.toOuterMeasure_apply_fintype,
      ENNReal.toReal_sum (fun ω _ ↦ ne_top_of_le_ne_top ENNReal.one_ne_top
        (by by_cases h : ω ∈ s <;> simp [Set.indicator, h, PMF.coe_le_one]))]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    by_cases hω : ω ∈ s
    · simp only [Set.indicator_of_mem hω, bernoulliSamples_apply_toReal]
      have hle := hs ω hω
      have hp_nn := hlik_nn hp0 hp1 ω
      calc bernoulliLikelihood p ω
          = Real.sqrt (bernoulliLikelihood p ω * bernoulliLikelihood p ω) :=
            (Real.sqrt_mul_self hp_nn).symm
        _ ≤ Real.sqrt (bernoulliLikelihood p ω * bernoulliLikelihood q ω) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle hp_nn)
    · simp only [Set.indicator_of_notMem hω, ENNReal.toReal_zero]
      exact Real.sqrt_nonneg _
  constructor
  · have herr := herr_bound hp₀0 hp₀1 hp₁0 hp₁1
      {ω | bernoulliBinaryMLE p₀ p₁ ω = false}ᶜ fun ω hω ↦ by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, bernoulliBinaryMLE,
          decide_eq_false_iff_not, not_not] at hω
        exact le_of_lt hω
    rw [sum_sqrt_mul_bernoulliLikelihood m hp₀0 hp₀1 hp₁0 hp₁1,
      pmf_toOuterMeasure_compl_toReal] at herr
    linarith
  · have herr := herr_bound hp₁0 hp₁1 hp₀0 hp₀1
      {ω | bernoulliBinaryMLE p₀ p₁ ω = true}ᶜ fun ω hω ↦ by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, bernoulliBinaryMLE,
          decide_eq_true_eq, not_lt] at hω
        exact hω
    have hcomm :
        ∑ ω : Fin m → Bool, Real.sqrt (bernoulliLikelihood p₁ ω * bernoulliLikelihood p₀ ω) =
          ∑ ω : Fin m → Bool, Real.sqrt (bernoulliLikelihood p₀ ω * bernoulliLikelihood p₁ ω) :=
      Finset.sum_congr rfl fun ω _ ↦ by rw [mul_comm]
    rw [hcomm, sum_sqrt_mul_bernoulliLikelihood m hp₀0 hp₀1 hp₁0 hp₁1,
      pmf_toOuterMeasure_compl_toReal] at herr
    linarith

end BernoulliDistinguishing

section MedianBoosting

/-- Deterministic majority-median principle: if strictly more than half of the coordinates of
`v : Fin T → ℝ` lie in `[a, b]`, then the sorted median (element at rank `T / 2` in nondecreasing
order) also lies in `[a, b]`. -/
theorem median_mem_Icc_of_majority {T : ℕ} (hT : 0 < T) (v : Fin T → ℝ) {a b : ℝ}
    (hmaj : T / 2 < (Finset.univ.filter fun j : Fin T ↦ v j ∈ Set.Icc a b).card) :
    let σ : Fin T ≃ Fin T := Tuple.sort v
    v (σ ⟨T / 2, Nat.div_lt_self hT (by norm_num)⟩) ∈ Set.Icc a b := by
  intro σ
  set mid : Fin T := ⟨T / 2, Nat.div_lt_self hT (by norm_num)⟩
  have hmono : Monotone (v ∘ σ) := Tuple.monotone_sort v
  constructor
  · by_contra hlt
    push Not at hlt
    have hsub : (Finset.univ.filter fun j : Fin T ↦ v j ∈ Set.Icc a b) ⊆
        (Finset.univ.filter fun j : Fin T ↦ mid < σ.symm j) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hle
      push Not at hle
      have h1 : v (σ (σ.symm j)) ≤ v (σ mid) := hmono hle
      simp only [Equiv.apply_symm_apply] at h1
      linarith [hj.1]
    have hcard_le := Finset.card_le_card hsub
    have hcard_gt : (Finset.univ.filter fun j : Fin T ↦ mid < σ.symm j).card =
        (Finset.univ.filter fun i : Fin T ↦ mid < i).card := by
      refine Finset.card_bij (fun j _ ↦ σ.symm j) ?_ ?_ ?_
      · intro j hj; simpa using hj
      · intro j₁ _ j₂ _ h; exact σ.symm.injective h
      · intro i hi
        refine ⟨σ i, ?_, by simp⟩
        simpa using hi
    have hcount : (Finset.univ.filter fun i : Fin T ↦ mid < i).card ≤ T - (T / 2 + 1) := by
      have hsub2 : (Finset.univ.filter fun i : Fin T ↦ mid < i) ⊆
          (Finset.univ.filter fun i : Fin T ↦ T / 2 + 1 ≤ i.val) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, mid] at hi ⊢
        omega
      have hcard_Ico : (Finset.univ.filter fun i : Fin T ↦ T / 2 + 1 ≤ i.val).card =
          T - (T / 2 + 1) := by
        have hbij : (Finset.univ.filter fun i : Fin T ↦ T / 2 + 1 ≤ i.val).card =
            (Finset.Ico (T / 2 + 1) T).card := by
          refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hi ⊢
            exact ⟨hi, i.isLt⟩
          · intro i₁ _ i₂ _ h; exact Fin.ext h
          · intro n hn
            simp only [Finset.mem_Ico] at hn
            refine ⟨⟨n, hn.2⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hn.1
        rw [hbij, Nat.card_Ico]
      exact (Finset.card_le_card hsub2).trans_eq hcard_Ico
    omega
  · by_contra hgt
    push Not at hgt
    have hsub : (Finset.univ.filter fun j : Fin T ↦ v j ∈ Set.Icc a b) ⊆
        (Finset.univ.filter fun j : Fin T ↦ σ.symm j < mid) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hle
      push Not at hle
      have h1 : v (σ mid) ≤ v (σ (σ.symm j)) := hmono hle
      simp only [Equiv.apply_symm_apply] at h1
      linarith [hj.2]
    have hcard_le := Finset.card_le_card hsub
    have hcard_lt : (Finset.univ.filter fun j : Fin T ↦ σ.symm j < mid).card =
        (Finset.univ.filter fun i : Fin T ↦ i < mid).card := by
      refine Finset.card_bij (fun j _ ↦ σ.symm j) ?_ ?_ ?_
      · intro j hj; simpa using hj
      · intro j₁ _ j₂ _ h; exact σ.symm.injective h
      · intro i hi
        refine ⟨σ i, ?_, by simp⟩
        simpa using hi
    have hcount : (Finset.univ.filter fun i : Fin T ↦ i < mid).card = T / 2 := by
      have hbij : (Finset.univ.filter fun i : Fin T ↦ i < mid).card =
          (Finset.range (T / 2)).card := by
        refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Finset.mem_range,
            mid] at hi ⊢
          exact hi
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro n hn
          simp only [Finset.mem_range] at hn
          have hltT : n < T := lt_of_lt_of_le hn (Nat.div_le_self T 2)
          exact ⟨⟨n, hltT⟩, by simp [Fin.lt_def, mid, hn], rfl⟩
      rw [hbij, Finset.card_range]
    omega

/-- **Boosting success probability from `≥ 0.9` to `≥ 1 - ζ` (`main.tex:387–388`)**:
given `T ≥ 4 log (1 / ζ)` independent runs of an estimator that succeeds with probability
`p ≥ 9 / 10`, strictly more than `T / 2` runs succeed with probability at least `1 - ζ`. -/
theorem majority_boost_of_bernoulli {T : ℕ} (hT : 0 < T) {p ζ : ℝ}
    (hp9 : (9 / 10 : ℝ) ≤ p) (hp1 : p ≤ 1) (hζ : 0 < ζ)
    (hT_ge : 4 * Real.log (1 / ζ) ≤ (T : ℝ)) :
    1 - ζ ≤ ((bernoulliSamples T p (by linarith) hp1).toOuterMeasure
      {ω | T / 2 < (Finset.univ.filter fun j : Fin T ↦ ω j = true).card}).toReal := by
  have hp0 : 0 ≤ p := by linarith
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hlow := bernoulliSamples_empiricalProb_le_sub hT hp0 hp1 (η := 2 / 5) (by norm_num)
  have hsub :
      {ω : Fin T → Bool | T / 2 < (Finset.univ.filter fun j : Fin T ↦ ω j = true).card}ᶜ ⊆
      {ω | empiricalProb ω ≤ p - 2 / 5} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω ⊢
    have hsum_eq : (∑ j : Fin T, if ω j then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun j : Fin T ↦ ω j = true).card : ℝ) := by
      simp [Finset.sum_boole]
    have hcard_le : ((Finset.univ.filter fun j : Fin T ↦ ω j = true).card : ℝ) ≤ (T : ℝ) / 2 := by
      have h1 : (Finset.univ.filter fun j : Fin T ↦ ω j = true).card * 2 ≤ T := by omega
      have h2 : ((Finset.univ.filter fun j : Fin T ↦ ω j = true).card : ℝ) * 2 ≤ (T : ℝ) := by
        exact_mod_cast h1
      linarith
    rw [empiricalProb, hsum_eq, div_le_iff₀ hT_pos]
    nlinarith
  have herr_le : ((bernoulliSamples T p hp0 hp1).toOuterMeasure
      {ω | T / 2 < (Finset.univ.filter fun j : Fin T ↦ ω j = true).card}ᶜ).toReal ≤
      Real.exp (-2 * (T : ℝ) * (2 / 5 : ℝ) ^ 2) :=
    (ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
      ((bernoulliSamples T p hp0 hp1).toOuterMeasure.mono hsub)).trans hlow
  have hexp_le_ζ : Real.exp (-2 * (T : ℝ) * (2 / 5 : ℝ) ^ 2) ≤ ζ := by
    have hlog_le : -2 * (T : ℝ) * (2 / 5 : ℝ) ^ 2 ≤ Real.log ζ := by
      have hlog_inv : Real.log (1 / ζ) = -Real.log ζ := by simp [one_div]
      rw [hlog_inv] at hT_ge
      have hnonneg : 0 ≤ (T : ℝ) := le_of_lt hT_pos
      nlinarith
    calc Real.exp (-2 * (T : ℝ) * (2 / 5 : ℝ) ^ 2)
        ≤ Real.exp (Real.log ζ) := Real.exp_le_exp.mpr hlog_le
      _ = ζ := Real.exp_log hζ
  rw [pmf_toOuterMeasure_compl_toReal] at herr_le
  linarith

end MedianBoosting

end Papers.arxiv_2012_03348
