module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Wei, Sıla Çetinkaya, Daren B. H. Cline,
   "Inbound Replenishment and Outbound Dispatch Decisions under Hybrid Shipment Consolidation
   Policies: An Analytical Model and Comparison", arXiv:2012.02392,
   https://arxiv.org/abs/2012.02392. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02392.TruncatedPoissonMoments
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Tail

/-!
# Conditional Poisson Derivative and Unimodality (`arXiv:2012.02392`, Section 4.2 & Appendix A.2)

Formalizes the derivative formula for conditional Poisson expectations (Lemma 5, `lem:var`) and
the unimodality and strict inequality for third falling factorial moments (Lemma 6, `lem:useful2`)
of Wei, Cetinkaya, and Cline (`arXiv:2012.02392`).

## Main Declarations

* `lem_var_hasDerivAt`, `lem_var_deriv`, `condPoissonVar_nonneg`, `lem_var_eq_zero_iff`,
  `lem_var_strictMono`, `condPoissonMean_eq_setIntegral`, `condPoissonVar_eq_setIntegral`:
  derivative `d/dμ 𝔼[X | X ∈ A] = Var(X | X ∈ A) / μ ≥ 0`, strict monotonicity for nontrivial `A`,
  and equivalence with conditional expectations wrt `poissonMeasure μ`.
* `lem_useful2_unimodal`, `lem_useful2_lt`: unimodality of `𝔼[X_q]^3 / 𝔼[X_{q+1}^{(3)}]` on
  `(0, ∞)` and `𝔼[X_{q+1}^{(3)}] < 𝔼[X_q]^3` for all `μ > 0`.

## Source correspondence

* Lemma 5 (`lem:var`, `main.tex:717–724, 992–1001`): `lem_var_hasDerivAt`, `lem_var_deriv`,
  `condPoissonVar_nonneg`, `lem_var_eq_zero_iff`, `lem_var_strictMono`.
* Lemma 6 (`lem:useful2`, `main.tex:728–734, 1004–1048`, Eqs. (42)–(45) `eq:main2`, `eq:cross3`,
  `eq:cross4`, `eq: main3`): `lem_useful2_unimodal`, `lem_useful2_lt`.

## Formalization Notes

* `lem_useful2_unimodal` and `lem_useful2_lt` use the repaired formula `truncPoissonThirdFalling_eq`
  restoring the missing factor `q` in Eq. (43) (`eq:cross3`, `main.tex:1013`).
-/

namespace Papers.arxiv_2012_02392

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

public section

private lemma poissonMeasure_real_singleton_eq (μ : ℝ≥0) (x : ℕ) :
    (poissonMeasure μ).real {x} = Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ x / (Nat.factorial x : ℝ) := by
  rw [poissonMeasure_real_singleton]

private lemma summable_poissonMeasure_real_singleton (μ : ℝ≥0) :
    Summable (fun x : ℕ ↦ (poissonMeasure μ).real {x}) := by
  have heq : (fun x : ℕ ↦ (poissonMeasure μ).real {x}) =
      fun x : ℕ ↦ Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ x / (Nat.factorial x : ℝ) := by
    ext x
    exact poissonMeasure_real_singleton_eq μ x
  rw [heq]
  exact (hasSum_one_poissonMeasure μ).summable

private lemma tsum_poissonMeasure_real_singleton (μ : ℝ≥0) :
    ∑' x : ℕ, (poissonMeasure μ).real {x} = 1 := by
  have heq : (fun x : ℕ ↦ (poissonMeasure μ).real {x}) =
      fun x : ℕ ↦ Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ x / (Nat.factorial x : ℝ) := by
    ext x
    exact poissonMeasure_real_singleton_eq μ x
  rw [heq]
  exact (hasSum_one_poissonMeasure μ).tsum_eq

private lemma poissonMeasure_real_Ici_eq_one_sub (μ : ℝ≥0) (q : ℕ) :
    (poissonMeasure μ).real {x | q + 1 ≤ x} =
      1 - ∑ x ∈ Finset.range (q + 1), (poissonMeasure μ).real {x} := by
  have hcompl : {x : ℕ | q + 1 ≤ x} = (Set.Iic q)ᶜ := by
    ext x
    simp
  rw [hcompl, probReal_compl_eq_one_sub .of_discrete,
    TauCeti.Probability.poissonMeasure_real_Iic,
    TauCeti.Probability.sum_range_poissonMeasure_real_singleton]

private lemma poisson_rec_step (μ : ℝ≥0) (n : ℕ) :
    (μ : ℝ) * (poissonMeasure μ).real {n} = (n + 1 : ℝ) * (poissonMeasure μ).real {n + 1} := by
  rw [poissonMeasure_real_singleton_eq, poissonMeasure_real_singleton_eq, Nat.factorial_succ]
  push_cast
  have hfac : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [pow_succ]
  field_simp

/-! ### Lemma 5 (`lem:var`): Conditional Poisson Mean and Variance -/

private noncomputable def poissonWeightSum (A : Set ℕ) (m : ℕ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, A.indicator (fun n : ℕ ↦ (n : ℝ) ^ m * x ^ n / (Nat.factorial n : ℝ)) n

private lemma summable_pow_mul_pow_div_factorial (m : ℕ) (R : ℝ) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ m * R ^ n / (Nat.factorial n : ℝ)) := by
  induction m with
  | zero =>
    simpa only [pow_zero, one_mul] using NormedSpace.expSeries_div_hasSum_exp R |>.summable
  | succ m ih =>
    rw [← summable_nat_add_iff 1]
    have ih_abs : Summable (fun n : ℕ ↦ (n : ℝ) ^ m * |R| ^ n / (Nat.factorial n : ℝ)) := by
      refine ih.norm.congr fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_pow,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.factorial n : ℝ))]
    have hexp_abs : Summable (fun n : ℕ ↦ |R| ^ n / (Nat.factorial n : ℝ)) :=
      (NormedSpace.expSeries_div_hasSum_exp |R|).summable
    have hdom : Summable
        (fun n : ℕ ↦ |R| * (2 ^ m * ((n : ℝ) ^ m * |R| ^ n / (Nat.factorial n : ℝ) +
          |R| ^ n / (Nat.factorial n : ℝ)))) :=
      ((ih_abs.add hexp_abs).mul_left (2 ^ m)).mul_left |R|
    refine Summable.of_norm_bounded hdom fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_pow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.factorial (n + 1) : ℝ)),
      Nat.factorial_succ]
    push_cast
    have hfac : (Nat.factorial n : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hsimpl :
        ((n : ℝ) + 1) ^ (m + 1) * |R| ^ (n + 1) / (((n : ℝ) + 1) * (Nat.factorial n : ℝ)) =
        |R| * (((n : ℝ) + 1) ^ m * |R| ^ n / (Nat.factorial n : ℝ)) := by
      rw [pow_succ ((n : ℝ) + 1) m, pow_succ |R| n]
      field_simp
    rw [hsimpl]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg R)
    have hpow_le : ((n : ℝ) + 1) ^ m ≤ 2 ^ m * ((n : ℝ) ^ m + 1) := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp only [Nat.cast_zero, zero_add, one_pow]
        have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
        nlinarith [pow_nonneg (le_rfl : (0 : ℝ) ≤ 0) m]
      · have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
        calc ((n : ℝ) + 1) ^ m ≤ ((n : ℝ) + (n : ℝ)) ^ m :=
              pow_le_pow_left₀ (by positivity) (by linarith) m
          _ = 2 ^ m * (n : ℝ) ^ m := by rw [← two_mul, mul_pow]
          _ ≤ 2 ^ m * ((n : ℝ) ^ m + 1) := by nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2) m]
    have hsplit_rhs : 2 ^ m * ((n : ℝ) ^ m * |R| ^ n / (Nat.factorial n : ℝ) +
        |R| ^ n / (Nat.factorial n : ℝ)) =
        (2 ^ m * ((n : ℝ) ^ m + 1)) * |R| ^ n / (Nat.factorial n : ℝ) := by
      ring
    rw [hsplit_rhs]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right hpow_le (pow_nonneg (abs_nonneg R) n)

private lemma summable_indicator_poissonWeight (A : Set ℕ) (m : ℕ) (x : ℝ) :
    Summable (A.indicator (fun n : ℕ ↦ (n : ℝ) ^ m * x ^ n / (Nat.factorial n : ℝ))) := by
  classical
  refine Summable.of_norm_bounded (summable_pow_mul_pow_div_factorial m |x|) fun n ↦ ?_
  by_cases hn : n ∈ A
  · simp only [Set.indicator_of_mem hn, Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ m),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.factorial n : ℝ)), le_rfl]
  · simp only [Set.indicator_of_notMem hn, norm_zero]
    positivity

private lemma poissonWeightSum_zero_pos {A : Set ℕ} (hA : A.Nonempty) {μ : ℝ} (hμ : 0 < μ) :
    0 < poissonWeightSum A 0 μ := by
  classical
  rcases hA with ⟨a₀, ha₀⟩
  have hsumm := summable_indicator_poissonWeight A 0 μ
  have hle : A.indicator (fun n : ℕ ↦ (n : ℝ) ^ 0 * μ ^ n / (Nat.factorial n : ℝ)) a₀ ≤
      poissonWeightSum A 0 μ :=
    hsumm.le_tsum a₀ fun n _ ↦ by
      by_cases hn : n ∈ A
      · simp only [Set.indicator_of_mem hn]
        positivity
      · simp [hn]
  have hterm : 0 < A.indicator (fun n : ℕ ↦ (n : ℝ) ^ 0 * μ ^ n / (Nat.factorial n : ℝ)) a₀ := by
    simp only [Set.indicator_of_mem ha₀]
    positivity
  linarith

private lemma hasDerivAt_poissonWeightSum (A : Set ℕ) (m : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    HasDerivAt (poissonWeightSum A m) (poissonWeightSum A (m + 1) μ / μ) μ := by
  classical
  let g : ℕ → ℝ → ℝ := fun n y ↦
    A.indicator (fun n : ℕ ↦ (n : ℝ) ^ m * y ^ n / (Nat.factorial n : ℝ)) n
  let g' : ℕ → ℝ → ℝ := fun n y ↦
    A.indicator (fun n : ℕ ↦ (n : ℝ) ^ (m + 1) * y ^ (n - 1) / (Nat.factorial n : ℝ)) n
  have hμ_mem : μ ∈ Set.Ioo (μ / 2) (μ + 1) := ⟨by linarith, by linarith⟩
  have hd : HasDerivAt (fun y : ℝ ↦ ∑' n : ℕ, g n y) (∑' n : ℕ, g' n μ) μ := by
    refine hasDerivAt_tsum_of_isPreconnected
      (summable_pow_mul_pow_div_factorial (m + 1) (μ + 1))
      isOpen_Ioo isPreconnected_Ioo (fun n y _ ↦ ?_) (fun n y hy ↦ ?_) hμ_mem
      (summable_indicator_poissonWeight A m μ) hμ_mem
    · dsimp only [g, g']
      by_cases hn : n ∈ A
      · simp only [Set.indicator_of_mem hn]
        cases n with
        | zero =>
          simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero m), zero_mul, zero_div]
          simpa using (hasDerivAt_const y ((0 : ℝ) ^ m))
        | succ k =>
          have hpow := (hasDerivAt_pow (k + 1) y).const_mul (((k + 1 : ℕ) : ℝ) ^ m)
          have hdiv := hpow.div_const (Nat.factorial (k + 1) : ℝ)
          refine hdiv.congr_deriv ?_
          simp only [Nat.add_sub_cancel, pow_succ]
          ring
      · simp only [Set.indicator_of_notMem hn]
        exact hasDerivAt_const y 0
    · dsimp only [g']
      by_cases hn : n ∈ A
      · simp only [Set.indicator_of_mem hn, Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (m + 1)),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.factorial n : ℝ))]
        have hy_nonneg : 0 ≤ y := by linarith [hy.1]
        rw [abs_of_nonneg hy_nonneg]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc y ^ (n - 1) ≤ (μ + 1) ^ (n - 1) := pow_le_pow_left₀ hy_nonneg hy.2.le (n - 1)
          _ ≤ (μ + 1) ^ n := pow_le_pow_right₀ (by linarith) (Nat.sub_le n 1)
      · simp only [Set.indicator_of_notMem hn, norm_zero]
        positivity
  refine hd.congr_deriv ?_
  rw [poissonWeightSum, ← tsum_div_const]
  refine tsum_congr fun n ↦ ?_
  dsimp only [g']
  by_cases hn : n ∈ A
  · simp only [Set.indicator_of_mem hn]
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp [hμ.ne']
  · simp [hn]

private lemma condPoissonMean_eq_div (A : Set ℕ) (μ : ℝ≥0) :
    condPoissonMean A μ = poissonWeightSum A 1 (μ : ℝ) / poissonWeightSum A 0 (μ : ℝ) := by
  rw [condPoissonMean_def, poissonWeightSum, poissonWeightSum]
  simp only [pow_one, pow_zero, one_mul]

private lemma condPoissonVar_eq_div (A : Set ℕ) (μ : ℝ≥0) :
    condPoissonVar A μ =
      poissonWeightSum A 2 (μ : ℝ) / poissonWeightSum A 0 (μ : ℝ) -
        (condPoissonMean A μ) ^ 2 := by
  rw [condPoissonVar_def, poissonWeightSum, poissonWeightSum, condPoissonMean_def]
  simp only [pow_zero, one_mul]

/-- Derivative formula for conditional Poisson expectations: for `A ⊆ ℕ` nonempty and `μ > 0`,
`d/dμ 𝔼[X | X ∈ A] = Var(X | X ∈ A) / μ`. -/
theorem lem_var_hasDerivAt {A : Set ℕ} (hA : A.Nonempty) {μ : ℝ} (hμ : 0 < μ) :
    HasDerivAt (fun x : ℝ ↦ condPoissonMean A x.toNNReal)
      (condPoissonVar A μ.toNNReal / μ) μ := by
  have hS0_ne : poissonWeightSum A 0 μ ≠ 0 := (poissonWeightSum_zero_pos hA hμ).ne'
  have hd1 := hasDerivAt_poissonWeightSum A 1 hμ
  have hd0 := hasDerivAt_poissonWeightSum A 0 hμ
  have hquot := hd1.div hd0 hS0_ne
  have heq : (fun x : ℝ ↦ condPoissonMean A x.toNNReal) =ᶠ[𝓝 μ]
      fun x : ℝ ↦ poissonWeightSum A 1 x / poissonWeightSum A 0 x := by
    filter_upwards [Ioi_mem_nhds hμ] with x hx
    rw [condPoissonMean_eq_div, Real.coe_toNNReal _ hx.le]
  refine (hquot.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [condPoissonVar_eq_div, condPoissonMean_eq_div, Real.coe_toNNReal _ hμ.le]
  field_simp [hS0_ne, hμ.ne']

/-- Derivative of `μ ↦ 𝔼[X | X ∈ A]` at `μ > 0` for nonempty `A ⊆ ℕ`. -/
theorem lem_var_deriv {A : Set ℕ} (hA : A.Nonempty) {μ : ℝ} (hμ : 0 < μ) :
    deriv (fun x : ℝ ↦ condPoissonMean A x.toNNReal) μ = condPoissonVar A μ.toNNReal / μ :=
  (lem_var_hasDerivAt hA hμ).deriv

private lemma condPoissonVar_eq_centered {A : Set ℕ} (hA : A.Nonempty) {μ : ℝ≥0} (hμ : 0 < μ) :
    condPoissonVar A μ =
      (∑' n : ℕ,
          A.indicator
            (fun n : ℕ ↦ ((n : ℝ) - condPoissonMean A μ) ^ 2 * (μ : ℝ) ^ n /
              (Nat.factorial n : ℝ)) n) /
        poissonWeightSum A 0 (μ : ℝ) := by
  classical
  have hμr : (0 : ℝ) < μ := hμ
  have hS0_ne : poissonWeightSum A 0 (μ : ℝ) ≠ 0 := (poissonWeightSum_zero_pos hA hμr).ne'
  set m := condPoissonMean A μ
  have hs2 := summable_indicator_poissonWeight A 2 (μ : ℝ)
  have hs1 := (summable_indicator_poissonWeight A 1 (μ : ℝ)).mul_left (2 * m)
  have hs0 := (summable_indicator_poissonWeight A 0 (μ : ℝ)).mul_left (m ^ 2)
  have hterm : (fun n : ℕ ↦
      A.indicator (fun n : ℕ ↦ ((n : ℝ) - m) ^ 2 * (μ : ℝ) ^ n / (Nat.factorial n : ℝ)) n) =
      (fun n : ℕ ↦
        (A.indicator (fun n : ℕ ↦ (n : ℝ) ^ 2 * (μ : ℝ) ^ n / (Nat.factorial n : ℝ)) n -
          2 * m *
            A.indicator (fun n : ℕ ↦ (n : ℝ) ^ 1 * (μ : ℝ) ^ n / (Nat.factorial n : ℝ)) n) +
          m ^ 2 *
            A.indicator (fun n : ℕ ↦ (n : ℝ) ^ 0 * (μ : ℝ) ^ n / (Nat.factorial n : ℝ)) n) := by
    ext n
    by_cases hn : n ∈ A
    · simp [hn]
      ring
    · simp [hn]
  rw [hterm, (hs2.sub hs1).tsum_add hs0, hs2.tsum_sub hs1, tsum_mul_left, tsum_mul_left]
  change condPoissonVar A μ =
    (poissonWeightSum A 2 (μ : ℝ) -
        2 * m * poissonWeightSum A 1 (μ : ℝ) + m ^ 2 * poissonWeightSum A 0 (μ : ℝ)) /
      poissonWeightSum A 0 (μ : ℝ)
  rw [condPoissonVar_eq_div]
  have hm : poissonWeightSum A 1 (μ : ℝ) = m * poissonWeightSum A 0 (μ : ℝ) := by
    dsimp only [m]
    rw [condPoissonMean_eq_div, div_mul_cancel₀ _ hS0_ne]
  rw [hm]
  field_simp [hS0_ne]
  ring

/-- Nonnegativity of conditional Poisson variance `Var(X | X ∈ A) ≥ 0` for nonempty `A ⊆ ℕ` and
`μ > 0`. -/
theorem condPoissonVar_nonneg {A : Set ℕ} (hA : A.Nonempty) {μ : ℝ≥0} (hμ : 0 < μ) :
    0 ≤ condPoissonVar A μ := by
  classical
  rw [condPoissonVar_eq_centered hA hμ]
  refine div_nonneg (tsum_nonneg fun n ↦ ?_) (poissonWeightSum_zero_pos hA hμ).le
  by_cases hn : n ∈ A
  · simp only [Set.indicator_of_mem hn]
    positivity
  · simp [hn]

/-- Characterization of zero conditional Poisson variance: for `A ⊆ ℕ` nonempty and `μ > 0`,
`Var(X | X ∈ A) = 0 ↔ A.Subsingleton`. -/
theorem lem_var_eq_zero_iff {A : Set ℕ} (hA : A.Nonempty) {μ : ℝ≥0} (hμ : 0 < μ) :
    condPoissonVar A μ = 0 ↔ A.Subsingleton := by
  classical
  have hμr : (0 : ℝ) < μ := hμ
  have hS0 : 0 < poissonWeightSum A 0 (μ : ℝ) := poissonWeightSum_zero_pos hA hμr
  have hsumm : Summable (fun n : ℕ ↦
      A.indicator (fun n : ℕ ↦ ((n : ℝ) - condPoissonMean A μ) ^ 2 * (μ : ℝ) ^ n /
        (Nat.factorial n : ℝ)) n) := by
    set m := condPoissonMean A μ
    have hs := ((summable_indicator_poissonWeight A 2 (μ : ℝ)).sub
      ((summable_indicator_poissonWeight A 1 (μ : ℝ)).mul_left (2 * m))).add
      ((summable_indicator_poissonWeight A 0 (μ : ℝ)).mul_left (m ^ 2))
    refine hs.congr fun n ↦ ?_
    by_cases hn : n ∈ A
    · simp only [Set.indicator_of_mem hn, pow_one, pow_zero, one_mul]
      ring
    · simp [hn]
  have hnonneg : ∀ n : ℕ, 0 ≤
      A.indicator (fun n : ℕ ↦ ((n : ℝ) - condPoissonMean A μ) ^ 2 * (μ : ℝ) ^ n /
        (Nat.factorial n : ℝ)) n := by
    intro n
    by_cases hn : n ∈ A
    · simp only [Set.indicator_of_mem hn]
      positivity
    · simp [hn]
  rw [condPoissonVar_eq_centered hA hμ, div_eq_zero_iff, or_iff_left hS0.ne']
  have htsum_iff :
      (∑' n : ℕ, A.indicator (fun n : ℕ ↦ ((n : ℝ) - condPoissonMean A μ) ^ 2 * (μ : ℝ) ^ n /
        (Nat.factorial n : ℝ)) n) = 0 ↔
        ∀ n : ℕ, A.indicator (fun n : ℕ ↦ ((n : ℝ) - condPoissonMean A μ) ^ 2 * (μ : ℝ) ^ n /
          (Nat.factorial n : ℝ)) n = 0 := by
    refine ⟨fun h0 n ↦ ?_, fun hall ↦ ?_⟩
    · exact le_antisymm (h0 ▸ hsumm.le_tsum n fun k _ ↦ hnonneg k) (hnonneg n)
    · simp only [hall, tsum_zero]
  rw [htsum_iff]
  constructor
  · intro hall x hx y hy
    have hx0 := hall x
    have hy0 := hall y
    simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hy, div_eq_zero_iff,
      mul_eq_zero, sq_eq_zero_iff, sub_eq_zero] at hx0 hy0
    have hpx : (μ : ℝ) ^ x ≠ 0 := (pow_pos hμr x).ne'
    have hpy : (μ : ℝ) ^ y ≠ 0 := (pow_pos hμr y).ne'
    have hfx : (Nat.factorial x : ℝ) ≠ 0 := by positivity
    have hfy : (Nat.factorial y : ℝ) ≠ 0 := by positivity
    have hxm : (x : ℝ) = condPoissonMean A μ := by tauto
    have hym : (y : ℝ) = condPoissonMean A μ := by tauto
    exact_mod_cast hxm.trans hym.symm
  · intro hsub n
    by_cases hn : n ∈ A
    · simp only [Set.indicator_of_mem hn]
      have hsingleton : A = {n} := hsub.eq_singleton_of_mem hn
      have hmean : condPoissonMean A μ = (n : ℝ) := by
        rw [hsingleton, condPoissonMean_eq_div, poissonWeightSum, poissonWeightSum]
        have h1 : (∑' k : ℕ, ({n} : Set ℕ).indicator
            (fun k : ℕ ↦ (k : ℝ) ^ 1 * (μ : ℝ) ^ k / (Nat.factorial k : ℝ)) k) =
            (n : ℝ) * (μ : ℝ) ^ n / (Nat.factorial n : ℝ) := by
          rw [tsum_eq_single n]
          · simp
          · intro k hk
            simp [hk]
        have h0 : (∑' k : ℕ, ({n} : Set ℕ).indicator
            (fun k : ℕ ↦ (k : ℝ) ^ 0 * (μ : ℝ) ^ k / (Nat.factorial k : ℝ)) k) =
            (μ : ℝ) ^ n / (Nat.factorial n : ℝ) := by
          rw [tsum_eq_single n]
          · simp
          · intro k hk
            simp [hk]
        rw [h1, h0]
        have hden : (μ : ℝ) ^ n / (Nat.factorial n : ℝ) ≠ 0 := by positivity
        field_simp [hden]
      rw [hmean, sub_self]
      ring
    · simp [hn]

/-- Strict monotonicity of conditional Poisson expectation: whenever `A ⊆ ℕ` has at least two
elements (`A.Nontrivial`), `μ ↦ 𝔼[X | X ∈ A]` is strictly increasing on `(0, ∞)`. -/
theorem lem_var_strictMono {A : Set ℕ} (hA : A.Nontrivial) :
    StrictMonoOn (fun x : ℝ ↦ condPoissonMean A x.toNNReal) (Set.Ioi (0 : ℝ)) := by
  have hne : A.Nonempty := hA.nonempty
  refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) (fun μ hμ ↦ ?_) (fun μ hμ ↦ ?_)
  · exact (lem_var_hasDerivAt hne hμ).continuousAt.continuousWithinAt
  · rw [interior_Ioi] at hμ
    rw [(lem_var_hasDerivAt hne hμ).deriv]
    have hμ₀ : 0 < μ.toNNReal := Real.toNNReal_pos.mpr hμ
    have hnonneg := condPoissonVar_nonneg hne hμ₀
    have hne_zero : condPoissonVar A μ.toNNReal ≠ 0 := by
      intro h0
      rw [lem_var_eq_zero_iff hne hμ₀] at h0
      exact hA.not_subsingleton h0
    exact div_pos (lt_of_le_of_ne hnonneg (Ne.symm hne_zero)) hμ

private lemma setIntegral_poissonMeasure_eq (A : Set ℕ) (μ : ℝ≥0) (f : ℕ → ℝ) :
    ∫ x : ℕ in A, f x ∂poissonMeasure μ =
      Real.exp (-(μ : ℝ)) *
        ∑' n : ℕ, A.indicator (fun n : ℕ ↦ f n * (μ : ℝ) ^ n / (Nat.factorial n : ℝ)) n := by
  classical
  rw [← integral_indicator .of_discrete, integral_poissonMeasure]
  simp only [smul_eq_mul]
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  by_cases hn : n ∈ A
  · simp only [Set.indicator_of_mem hn]
    ring
  · simp [hn]

private lemma poissonMeasure_real_eq (A : Set ℕ) (μ : ℝ≥0) :
    (poissonMeasure μ).real A = Real.exp (-(μ : ℝ)) * poissonWeightSum A 0 (μ : ℝ) := by
  have h1 : (poissonMeasure μ).real A = ∫ _ : ℕ in A, (1 : ℝ) ∂poissonMeasure μ := by
    simp only [setIntegral_const, smul_eq_mul, mul_one]
  rw [h1, setIntegral_poissonMeasure_eq, poissonWeightSum]
  simp only [pow_zero, one_mul]

/-- Measure-theoretic equivalence for conditional Poisson mean: for `A ⊆ ℕ` nonempty and `μ > 0`,
`condPoissonMean A μ` equals `(∫ x in A, (x : ℝ) ∂poissonMeasure μ) / (poissonMeasure μ).real A`.
-/
theorem condPoissonMean_eq_setIntegral {A : Set ℕ} (hA : A.Nonempty) {μ : ℝ≥0} (hμ : 0 < μ) :
    condPoissonMean A μ =
      (∫ x : ℕ in A, (x : ℝ) ∂poissonMeasure μ) / (poissonMeasure μ).real A := by
  have hS0_ne : poissonWeightSum A 0 (μ : ℝ) ≠ 0 := (poissonWeightSum_zero_pos hA hμ).ne'
  have hexp_ne : Real.exp (-(μ : ℝ)) ≠ 0 := Real.exp_ne_zero _
  rw [condPoissonMean_eq_div, setIntegral_poissonMeasure_eq, poissonMeasure_real_eq]
  have hS1 : (∑' n : ℕ, A.indicator (fun n : ℕ ↦ (n : ℝ) * (μ : ℝ) ^ n /
      (Nat.factorial n : ℝ)) n) = poissonWeightSum A 1 (μ : ℝ) := by
    rw [poissonWeightSum]
    simp only [pow_one]
  rw [hS1]
  field_simp [hexp_ne, hS0_ne]

/-- Measure-theoretic equivalence for conditional Poisson variance: for `A ⊆ ℕ` nonempty and
`μ > 0`, `condPoissonVar A μ` equals
`(∫ x in A, ((x : ℝ) - condPoissonMean A μ) ^ 2 ∂poissonMeasure μ) / (poissonMeasure μ).real A`.
-/
theorem condPoissonVar_eq_setIntegral {A : Set ℕ} (hA : A.Nonempty) {μ : ℝ≥0} (hμ : 0 < μ) :
    condPoissonVar A μ =
      (∫ x : ℕ in A, ((x : ℝ) - condPoissonMean A μ) ^ 2 ∂poissonMeasure μ) /
        (poissonMeasure μ).real A := by
  have hS0_ne : poissonWeightSum A 0 (μ : ℝ) ≠ 0 := (poissonWeightSum_zero_pos hA hμ).ne'
  have hexp_ne : Real.exp (-(μ : ℝ)) ≠ 0 := Real.exp_ne_zero _
  rw [condPoissonVar_eq_centered hA hμ, setIntegral_poissonMeasure_eq, poissonMeasure_real_eq]
  field_simp [hexp_ne, hS0_ne]

/-! ### Lemma 6 (`lem:useful2`): Unimodality and Cube-Moment Inequality -/

private lemma poissonMeasure_real_Iic_pos (μ : ℝ≥0) (k : ℕ) :
    0 < (poissonMeasure μ).real {x | x ≤ k} := by
  have hIic : ({x : ℕ | x ≤ k} : Set ℕ) = Set.Iic k := rfl
  rw [hIic, TauCeti.Probability.poissonMeasure_real_Iic]
  exact sub_pos.mpr (TauCeti.regularizedGamma_lt_one _ _)

private lemma poissonMeasure_real_Ici_pos {μ : ℝ≥0} (hμ : 0 < μ) (k : ℕ) :
    0 < (poissonMeasure μ).real {x | k + 1 ≤ x} := by
  have hset : ({x : ℕ | k + 1 ≤ x} : Set ℕ) = {x : ℕ | k < x} := by
    ext x
    simp only [mem_ofPred_eq]
    omega
  rw [hset, TauCeti.Probability.poissonMeasure_tail_eq_regularizedGamma]
  exact TauCeti.regularizedGamma_pos (by positivity) hμ

private lemma condPoissonMean_Iic_eq (μ : ℝ≥0) {q : ℕ} (hq : 2 ≤ q) :
    condPoissonMean (Set.Iic (q - 1)) μ =
      (μ : ℝ) * (poissonMeasure μ).real {x | x ≤ q - 2} /
        (poissonMeasure μ).real {x | x ≤ q - 1} := by
  have hS0 : poissonWeightSum (Set.Iic (q - 1)) 0 (μ : ℝ) =
      Real.exp (μ : ℝ) * (poissonMeasure μ).real {x | x ≤ q - 1} := by
    have hIic : ({x : ℕ | x ≤ q - 1} : Set ℕ) = Set.Iic (q - 1) := rfl
    have hsub : q - 1 + 1 = q := by omega
    rw [poissonWeightSum, hIic, TauCeti.Probability.poissonMeasure_real_Iic,
      ← TauCeti.Probability.sum_range_poissonMeasure_real_singleton, hsub]
    have hsum : (∑' n : ℕ, (Set.Iic (q - 1)).indicator
        (fun n : ℕ ↦ (n : ℝ) ^ 0 * (μ : ℝ) ^ n / (Nat.factorial n : ℝ)) n) =
        ∑ n ∈ Finset.range q, (μ : ℝ) ^ n / (Nat.factorial n : ℝ) := by
      rw [tsum_eq_sum (s := Finset.range q)]
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn_mem : n ∈ Set.Iic (q - 1) := by
          have := Finset.mem_range.mp hn
          simp only [mem_Iic]
          omega
        simp [hn_mem]
      · intro n hn
        have hn_not : n ∉ Set.Iic (q - 1) := by
          simp only [Finset.mem_range, not_lt] at hn
          simp only [mem_Iic, not_le]
          omega
        simp [hn_not]
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [poissonMeasure_real_singleton_eq, mul_div_assoc, ← mul_assoc, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, one_mul]
  have hS1 : poissonWeightSum (Set.Iic (q - 1)) 1 (μ : ℝ) =
      (μ : ℝ) * Real.exp (μ : ℝ) * (poissonMeasure μ).real {x | x ≤ q - 2} := by
    have hIic : ({x : ℕ | x ≤ q - 2} : Set ℕ) = Set.Iic (q - 2) := rfl
    have hsub : q - 2 + 1 = q - 1 := by omega
    rw [poissonWeightSum, hIic, TauCeti.Probability.poissonMeasure_real_Iic,
      ← TauCeti.Probability.sum_range_poissonMeasure_real_singleton, hsub]
    have hsum : (∑' n : ℕ, (Set.Iic (q - 1)).indicator
        (fun n : ℕ ↦ (n : ℝ) ^ 1 * (μ : ℝ) ^ n / (Nat.factorial n : ℝ)) n) =
        ∑ n ∈ Finset.range q, (n : ℝ) * (μ : ℝ) ^ n / (Nat.factorial n : ℝ) := by
      rw [tsum_eq_sum (s := Finset.range q)]
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn_mem : n ∈ Set.Iic (q - 1) := by
          have := Finset.mem_range.mp hn
          simp only [mem_Iic]
          omega
        simp [hn_mem]
      · intro n hn
        have hn_not : n ∉ Set.Iic (q - 1) := by
          simp only [Finset.mem_range, not_lt] at hn
          simp only [mem_Iic, not_le]
          omega
        simp [hn_not]
    have hq_eq : q = (q - 1) + 1 := by omega
    rw [hsum, hq_eq, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [poissonMeasure_real_singleton_eq, Nat.factorial_succ, pow_succ]
    push_cast
    have hfac : (Nat.factorial n : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    calc ((n : ℝ) + 1) * ((μ : ℝ) ^ n * (μ : ℝ)) / (((n : ℝ) + 1) * (Nat.factorial n : ℝ))
        = (μ : ℝ) * ((μ : ℝ) ^ n / (Nat.factorial n : ℝ)) := by field_simp
      _ = (μ : ℝ) * Real.exp (μ : ℝ) *
            (Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ n / (Nat.factorial n : ℝ)) := by
          rw [mul_div_assoc, ← mul_assoc, mul_assoc (μ : ℝ), ← Real.exp_add, add_neg_cancel,
            Real.exp_zero, mul_one]
  rw [condPoissonMean_eq_div, hS1, hS0]
  have hexp : Real.exp (μ : ℝ) ≠ 0 := Real.exp_ne_zero _
  field_simp [hexp]

private lemma condPoissonMean_Ici_eq (μ : ℝ≥0) (q : ℕ) :
    condPoissonMean (Set.Ici (q + 2)) μ =
      (μ : ℝ) * (poissonMeasure μ).real {x | q + 1 ≤ x} /
        (poissonMeasure μ).real {x | q + 2 ≤ x} := by
  have hS0 : poissonWeightSum (Set.Ici (q + 2)) 0 (μ : ℝ) =
      Real.exp (μ : ℝ) * (poissonMeasure μ).real {x | q + 2 ≤ x} := by
    rw [poissonWeightSum]
    have hshift : (∑' n : ℕ, (Set.Ici (q + 2)).indicator
        (fun n : ℕ ↦ (n : ℝ) ^ 0 * (μ : ℝ) ^ n / (Nat.factorial n : ℝ)) n) =
        ∑' k : ℕ, (μ : ℝ) ^ (k + (q + 2)) / (Nat.factorial (k + (q + 2)) : ℝ) := by
      rw [← (summable_indicator_poissonWeight (Set.Ici (q + 2)) 0 (μ : ℝ)).sum_add_tsum_nat_add
        (q + 2)]
      have h0 : ∑ n ∈ Finset.range (q + 2), (Set.Ici (q + 2)).indicator
          (fun n : ℕ ↦ (n : ℝ) ^ 0 * (μ : ℝ) ^ n / (Nat.factorial n : ℝ)) n = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          have := Finset.mem_range.mp hn
          have hnot : ¬ q + 2 ≤ n := by omega
          simp [hnot]
      rw [h0, zero_add]
      refine tsum_congr fun k ↦ ?_
      have hmem : q + 2 ≤ k + (q + 2) := by omega
      simp [hmem]
    rw [hshift]
    have htail : (poissonMeasure μ).real {x | q + 2 ≤ x} =
        ∑' k : ℕ, (poissonMeasure μ).real {k + (q + 2)} := by
      have h1 := tsum_poissonMeasure_real_singleton μ
      rw [← (summable_poissonMeasure_real_singleton μ).sum_add_tsum_nat_add (q + 2)] at h1
      rw [poissonMeasure_real_Ici_eq_one_sub]
      linarith
    rw [htail, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [poissonMeasure_real_singleton_eq, mul_div_assoc, ← mul_assoc, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, one_mul]
  have hS1 : poissonWeightSum (Set.Ici (q + 2)) 1 (μ : ℝ) =
      (μ : ℝ) * Real.exp (μ : ℝ) * (poissonMeasure μ).real {x | q + 1 ≤ x} := by
    rw [poissonWeightSum]
    have hshift : (∑' n : ℕ, (Set.Ici (q + 2)).indicator
        (fun n : ℕ ↦ (n : ℝ) ^ 1 * (μ : ℝ) ^ n / (Nat.factorial n : ℝ)) n) =
        (μ : ℝ) * ∑' k : ℕ, (μ : ℝ) ^ (k + (q + 1)) / (Nat.factorial (k + (q + 1)) : ℝ) := by
      rw [← (summable_indicator_poissonWeight (Set.Ici (q + 2)) 1 (μ : ℝ)).sum_add_tsum_nat_add
        (q + 2), ← tsum_mul_left]
      have h0 : ∑ n ∈ Finset.range (q + 2), (Set.Ici (q + 2)).indicator
          (fun n : ℕ ↦ (n : ℝ) ^ 1 * (μ : ℝ) ^ n / (Nat.factorial n : ℝ)) n = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          have := Finset.mem_range.mp hn
          have hnot : ¬ q + 2 ≤ n := by omega
          simp [hnot]
      rw [h0, zero_add]
      refine tsum_congr fun k ↦ ?_
      have hk_mem : k + (q + 2) ∈ Set.Ici (q + 2) := by simp
      simp only [Set.indicator_of_mem hk_mem, pow_one]
      have hidx : k + (q + 2) = (k + (q + 1)) + 1 := by omega
      rw [hidx, Nat.factorial_succ, pow_succ]
      push_cast
      have hfac : (Nat.factorial (k + (q + 1)) : ℝ) ≠ 0 := by positivity
      have hn1 : ((k + (q + 1) : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [hshift]
    have htail : (poissonMeasure μ).real {x | q + 1 ≤ x} =
        ∑' k : ℕ, (poissonMeasure μ).real {k + (q + 1)} := by
      have h1 := tsum_poissonMeasure_real_singleton μ
      rw [← (summable_poissonMeasure_real_singleton μ).sum_add_tsum_nat_add (q + 1)] at h1
      rw [poissonMeasure_real_Ici_eq_one_sub]
      linarith
    rw [htail, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [poissonMeasure_real_singleton_eq, mul_div_assoc, ← mul_assoc, mul_assoc (μ : ℝ),
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [condPoissonMean_eq_div, hS1, hS0]
  have hexp : Real.exp (μ : ℝ) ≠ 0 := Real.exp_ne_zero _
  field_simp [hexp]

private noncomputable def useful2Margin (q : ℕ) (x : ℝ) : ℝ :=
  ((q : ℝ) ^ 2 - 1) / condPoissonMean (Set.Iic (q - 1)) x.toNNReal -
    condPoissonMean (Set.Ici (q + 2)) x.toNNReal

private lemma hasDerivAt_useful2_ratio {μ : ℝ} (hμ : 0 < μ) {q : ℕ} (hq : 2 ≤ q) :
    HasDerivAt
      (fun x : ℝ ↦
        (truncPoissonMean x.toNNReal q) ^ 3 / truncPoissonThirdFalling x.toNNReal (q + 1))
      ((3 * μ * (q : ℝ) * (truncPoissonMean μ.toNNReal q) ^ 2 *
          (poissonMeasure μ.toNNReal).real {x | q + 2 ≤ x} *
          (poissonMeasure μ.toNNReal).real {x | x ≤ q - 2} /
          (truncPoissonThirdFalling μ.toNNReal (q + 1)) ^ 2) *
        useful2Margin q μ) μ := by
  have hμ₀ : 0 < μ.toNNReal := Real.toNNReal_pos.mpr hμ
  have hE3_ne : truncPoissonThirdFalling μ.toNNReal (q + 1) ≠ 0 :=
    (truncPoissonThirdFalling_pos hμ₀ hq).ne'
  have hd1 : HasDerivAt (fun x : ℝ ↦ (truncPoissonMean x.toNNReal q) ^ 3)
      (3 * (truncPoissonMean μ.toNNReal q) ^ 2 *
        (poissonMeasure μ.toNNReal).real {x | x ≤ q - 1}) μ := by
    have h := (lem_key_hasDerivAt hμ (q := q) (k := 1) (by omega)).fun_pow 3
    simp only [← truncPoissonMean_def] at h
    refine h.congr_deriv ?_
    norm_num
  have hd2 : HasDerivAt (fun x : ℝ ↦ truncPoissonThirdFalling x.toNNReal (q + 1))
      (3 * μ ^ 2 * (poissonMeasure μ.toNNReal).real {x | x ≤ q - 2}) μ := by
    have h := lem_key_hasDerivAt hμ (q := q + 1) (k := 3) (by omega)
    have hsub : q + 1 - 3 = q - 2 := by omega
    simp only [← truncPoissonThirdFalling_def, hsub] at h
    refine h.congr_deriv ?_
    norm_num
  refine (hd1.div hd2 hE3_ne).congr_deriv ?_
  have hP1_pos := poissonMeasure_real_Iic_pos μ.toNNReal (q - 1)
  have hP2_pos := poissonMeasure_real_Iic_pos μ.toNNReal (q - 2)
  have hPT3_pos := poissonMeasure_real_Ici_pos hμ₀ (q + 1)
  rw [useful2Margin, condPoissonMean_Iic_eq μ.toNNReal hq, condPoissonMean_Ici_eq μ.toNNReal q,
    Real.coe_toNNReal _ hμ.le]
  have hE1 : truncPoissonMean μ.toNNReal q =
      (q : ℝ) * (poissonMeasure μ.toNNReal).real {x | q + 1 ≤ x} +
        μ * (poissonMeasure μ.toNNReal).real {x | x ≤ q - 1} := by
    rw [truncPoissonMean_eq μ.toNNReal (by omega), Real.coe_toNNReal _ hμ.le]
  have hE3 : truncPoissonThirdFalling μ.toNNReal (q + 1) =
      (q : ℝ) * ((q : ℝ) ^ 2 - 1) * (poissonMeasure μ.toNNReal).real {x | q + 2 ≤ x} +
        μ ^ 3 * (poissonMeasure μ.toNNReal).real {x | x ≤ q - 2} := by
    rw [truncPoissonThirdFalling_eq μ.toNNReal hq, Real.coe_toNNReal _ hμ.le]
  rw [hE1, hE3]
  field_simp [hμ.ne', hP1_pos.ne', hP2_pos.ne', hPT3_pos.ne', hE3_ne]
  ring

private lemma nontrivial_Iic_pred {q : ℕ} (hq : 2 ≤ q) : (Set.Iic (q - 1) : Set ℕ).Nontrivial :=
  ⟨0, by simp, 1, by simp only [mem_Iic]; omega, Nat.zero_ne_one⟩

private lemma nontrivial_Ici_add_two (q : ℕ) : (Set.Ici (q + 2) : Set ℕ).Nontrivial :=
  ⟨q + 2, by simp, q + 3, by simp, by omega⟩

private lemma condPoissonMean_Iic_pos {x : ℝ} (hx : 0 < x) {q : ℕ} (hq : 2 ≤ q) :
    0 < condPoissonMean (Set.Iic (q - 1)) x.toNNReal := by
  rw [condPoissonMean_Iic_eq x.toNNReal hq, Real.coe_toNNReal _ hx.le]
  have hP1 := poissonMeasure_real_Iic_pos x.toNNReal (q - 1)
  have hP2 := poissonMeasure_real_Iic_pos x.toNNReal (q - 2)
  positivity

private lemma condPoissonMean_Iic_le_self {x : ℝ} (hx : 0 < x) {q : ℕ} (hq : 2 ≤ q) :
    condPoissonMean (Set.Iic (q - 1)) x.toNNReal ≤ x := by
  rw [condPoissonMean_Iic_eq x.toNNReal hq, Real.coe_toNNReal _ hx.le,
    div_le_iff₀ (poissonMeasure_real_Iic_pos x.toNNReal (q - 1))]
  refine mul_le_mul_of_nonneg_left (measureReal_mono fun n (hn : n ≤ q - 2) ↦ ?_) hx.le
  change n ≤ q - 1
  omega

private lemma condPoissonMean_Ici_ge_self {x : ℝ} (hx : 0 < x) (q : ℕ) :
    x ≤ condPoissonMean (Set.Ici (q + 2)) x.toNNReal := by
  have hx₀ : 0 < x.toNNReal := Real.toNNReal_pos.mpr hx
  rw [condPoissonMean_Ici_eq x.toNNReal q, Real.coe_toNNReal _ hx.le,
    le_div_iff₀ (poissonMeasure_real_Ici_pos hx₀ (q + 1))]
  refine mul_le_mul_of_nonneg_left (measureReal_mono fun n (hn : q + 2 ≤ n) ↦ ?_) hx.le
  change q + 1 ≤ n
  omega

private lemma condPoissonMean_Ici_le_add_three {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (q : ℕ) :
    condPoissonMean (Set.Ici (q + 2)) x.toNNReal ≤ (q : ℝ) + 3 := by
  have hx₀ : 0 < x.toNNReal := Real.toNNReal_pos.mpr hx0
  rw [condPoissonMean_Ici_eq x.toNNReal q, Real.coe_toNNReal _ hx0.le,
    div_le_iff₀ (poissonMeasure_real_Ici_pos hx₀ (q + 1))]
  have hsplit : (poissonMeasure x.toNNReal).real {n | q + 1 ≤ n} =
      (poissonMeasure x.toNNReal).real {q + 1} +
        (poissonMeasure x.toNNReal).real {n | q + 2 ≤ n} := by
    have hunion : ({q + 1} : Set ℕ) ∪ {n | q + 2 ≤ n} = {n | q + 1 ≤ n} := by
      ext n
      simp only [mem_union, mem_singleton_iff, mem_ofPred_eq]
      omega
    have hdisj : Disjoint ({q + 1} : Set ℕ) {n | q + 2 ≤ n} := by
      rw [Set.disjoint_left]
      intro n hn1 hn2
      simp only [mem_singleton_iff] at hn1
      simp only [mem_ofPred_eq] at hn2
      omega
    rw [← hunion, measureReal_union hdisj .of_discrete]
  have hatom : x * (poissonMeasure x.toNNReal).real {q + 1} =
      ((q : ℝ) + 2) * (poissonMeasure x.toNNReal).real {q + 2} := by
    have h := poisson_rec_step x.toNNReal (q + 1)
    rw [Real.coe_toNNReal _ hx0.le] at h
    push_cast at h
    linarith
  have hle_tail : (poissonMeasure x.toNNReal).real {q + 2} ≤
      (poissonMeasure x.toNNReal).real {n | q + 2 ≤ n} :=
    measureReal_mono (fun n hn ↦ by simp only [mem_singleton_iff] at hn; simp [hn])
  rw [hsplit, mul_add, hatom]
  nlinarith [measureReal_nonneg (μ := poissonMeasure x.toNNReal) (s := {n | q + 2 ≤ n})]

private lemma strictAntiOn_useful2Margin {q : ℕ} (hq : 2 ≤ q) :
    StrictAntiOn (useful2Margin q) (Set.Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  have hm1 := lem_var_strictMono (nontrivial_Iic_pred hq) hx hy hxy
  have hm2 := lem_var_strictMono (nontrivial_Ici_add_two q) hx hy hxy
  have hq2 : (0 : ℝ) < (q : ℝ) ^ 2 - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  have hdiv : ((q : ℝ) ^ 2 - 1) / condPoissonMean (Set.Iic (q - 1)) y.toNNReal <
      ((q : ℝ) ^ 2 - 1) / condPoissonMean (Set.Iic (q - 1)) x.toNNReal :=
    div_lt_div_of_pos_left hq2 (condPoissonMean_Iic_pos hx hq) hm1
  dsimp only [useful2Margin]
  linarith

private lemma continuousOn_useful2Margin {q : ℕ} (hq : 2 ≤ q) :
    ContinuousOn (useful2Margin q) (Set.Ioi (0 : ℝ)) := by
  refine ContinuousOn.sub ?_ ?_
  · refine continuousOn_const.div ?_ (fun x hx ↦ (condPoissonMean_Iic_pos hx hq).ne')
    exact fun x hx ↦
      (lem_var_hasDerivAt (nontrivial_Iic_pred hq).nonempty hx).continuousAt.continuousWithinAt
  · exact fun x hx ↦
      (lem_var_hasDerivAt (nontrivial_Ici_add_two q).nonempty hx).continuousAt.continuousWithinAt

/-- Unimodality of the third-moment ratio: for `2 ≤ q`, there exists `μ' > 0` such that
`μ ↦ 𝔼[X_q]^3 / 𝔼[X_{q+1}^{(3)}]` is strictly increasing on `(0, μ']` and strictly decreasing on
`[μ', ∞)`. -/
theorem lem_useful2_unimodal {q : ℕ} (hq : 2 ≤ q) :
    ∃ μ' : ℝ, 0 < μ' ∧
      StrictMonoOn
        (fun μ : ℝ ↦
          (truncPoissonMean μ.toNNReal q) ^ 3 / truncPoissonThirdFalling μ.toNNReal (q + 1))
        (Set.Ioc 0 μ') ∧
      StrictAntiOn
        (fun μ : ℝ ↦
          (truncPoissonMean μ.toNNReal q) ^ 3 / truncPoissonThirdFalling μ.toNNReal (q + 1))
        (Set.Ici μ') := by
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq2 : (0 : ℝ) < (q : ℝ) ^ 2 - 1 := by nlinarith
  let x₁ : ℝ := min 1 (((q : ℝ) ^ 2 - 1) / (2 * ((q : ℝ) + 3)))
  have hx₁_pos : 0 < x₁ := lt_min zero_lt_one (by positivity)
  have hx₁_le1 : x₁ ≤ 1 := min_le_left _ _
  have hg_pos : 0 < useful2Margin q x₁ := by
    dsimp only [useful2Margin]
    have hm1_pos := condPoissonMean_Iic_pos hx₁_pos hq
    have hm1_le : condPoissonMean (Set.Iic (q - 1)) x₁.toNNReal ≤
        ((q : ℝ) ^ 2 - 1) / (2 * ((q : ℝ) + 3)) :=
      (condPoissonMean_Iic_le_self hx₁_pos hq).trans (min_le_right _ _)
    have hm2_le := condPoissonMean_Ici_le_add_three hx₁_pos hx₁_le1 q
    have hdiv_ge : 2 * ((q : ℝ) + 3) ≤
        ((q : ℝ) ^ 2 - 1) / condPoissonMean (Set.Iic (q - 1)) x₁.toNNReal := by
      rw [le_div_iff₀ hm1_pos]
      have hmul := mul_le_mul_of_nonneg_left hm1_le (by positivity : 0 ≤ 2 * ((q : ℝ) + 3))
      have hne : 2 * ((q : ℝ) + 3) ≠ 0 := by positivity
      calc 2 * ((q : ℝ) + 3) * condPoissonMean (Set.Iic (q - 1)) x₁.toNNReal
          ≤ 2 * ((q : ℝ) + 3) * (((q : ℝ) ^ 2 - 1) / (2 * ((q : ℝ) + 3))) := hmul
        _ = (q : ℝ) ^ 2 - 1 := by field_simp [hne]
    linarith
  let x₂ : ℝ := max 1 (((q : ℝ) ^ 2 - 1) / condPoissonMean (Set.Iic (q - 1)) (1 : ℝ).toNNReal + 1)
  have hx₁_le_x₂ : x₁ ≤ x₂ := hx₁_le1.trans (le_max_left _ _)
  have hx₂_pos : 0 < x₂ := lt_of_lt_of_le hx₁_pos hx₁_le_x₂
  have hg_neg : useful2Margin q x₂ < 0 := by
    dsimp only [useful2Margin]
    have hm1_1_pos := condPoissonMean_Iic_pos zero_lt_one hq
    have hm1_mono : condPoissonMean (Set.Iic (q - 1)) (1 : ℝ).toNNReal ≤
        condPoissonMean (Set.Iic (q - 1)) x₂.toNNReal :=
      (lem_var_strictMono (nontrivial_Iic_pred hq)).monotoneOn zero_lt_one hx₂_pos (le_max_left _ _)
    have hdiv_le : ((q : ℝ) ^ 2 - 1) / condPoissonMean (Set.Iic (q - 1)) x₂.toNNReal ≤
        ((q : ℝ) ^ 2 - 1) / condPoissonMean (Set.Iic (q - 1)) (1 : ℝ).toNNReal :=
      div_le_div_of_nonneg_left hq2.le hm1_1_pos hm1_mono
    have hm2_ge := condPoissonMean_Ici_ge_self hx₂_pos q
    have hx₂_gt : ((q : ℝ) ^ 2 - 1) / condPoissonMean (Set.Iic (q - 1)) (1 : ℝ).toNNReal + 1 ≤ x₂ :=
      le_max_right _ _
    linarith
  have hcont_Icc : ContinuousOn (useful2Margin q) (Set.Icc x₁ x₂) :=
    (continuousOn_useful2Margin hq).mono fun x hx ↦ lt_of_lt_of_le hx₁_pos hx.1
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (useful2Margin q x₂) (useful2Margin q x₁) :=
    ⟨hg_neg.le, hg_pos.le⟩
  rcases intermediate_value_Icc' hx₁_le_x₂ hcont_Icc hzero_mem with ⟨μ', hμ'_mem, hμ'_eq⟩
  have hμ'_pos : 0 < μ' := lt_of_lt_of_le hx₁_pos hμ'_mem.1
  refine ⟨μ', hμ'_pos, ?_, ?_⟩
  · refine strictMonoOn_of_deriv_pos (convex_Ioc 0 μ') (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · exact (hasDerivAt_useful2_ratio hx.1 hq).continuousAt.continuousWithinAt
    · rw [interior_Ioc] at hx
      have hx_pos : 0 < x := hx.1
      rw [(hasDerivAt_useful2_ratio hx_pos hq).deriv]
      have hx₀ : 0 < x.toNNReal := Real.toNNReal_pos.mpr hx_pos
      have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hq0 : (0 : ℝ) < (q : ℝ) := by positivity
      have hE1 : 0 < truncPoissonMean x.toNNReal q := truncPoissonMean_pos hx₀ (by omega)
      have hE3 : 0 < truncPoissonThirdFalling x.toNNReal (q + 1) :=
        truncPoissonThirdFalling_pos hx₀ hq
      have hP2 : 0 < (poissonMeasure x.toNNReal).real {n | n ≤ q - 2} :=
        poissonMeasure_real_Iic_pos x.toNNReal (q - 2)
      have hPT3 : 0 < (poissonMeasure x.toNNReal).real {n | q + 2 ≤ n} :=
        poissonMeasure_real_Ici_pos hx₀ (q + 1)
      have hg_x : 0 < useful2Margin q x := by
        rw [← hμ'_eq]
        exact strictAntiOn_useful2Margin hq hx_pos hμ'_pos hx.2
      exact mul_pos (by positivity) hg_x
  · refine strictAntiOn_of_deriv_neg (convex_Ici μ') (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · exact (hasDerivAt_useful2_ratio (lt_of_lt_of_le hμ'_pos (Set.mem_Ici.mp hx))
        hq).continuousAt.continuousWithinAt
    · rw [interior_Ici] at hx
      have hx_pos : 0 < x := lt_trans hμ'_pos hx
      rw [(hasDerivAt_useful2_ratio hx_pos hq).deriv]
      have hx₀ : 0 < x.toNNReal := Real.toNNReal_pos.mpr hx_pos
      have hq0 : (0 : ℝ) < (q : ℝ) := by positivity
      have hE1 : 0 < truncPoissonMean x.toNNReal q := truncPoissonMean_pos hx₀ (by omega)
      have hE3 : 0 < truncPoissonThirdFalling x.toNNReal (q + 1) :=
        truncPoissonThirdFalling_pos hx₀ hq
      have hP2 := poissonMeasure_real_Iic_pos x.toNNReal (q - 2)
      have hPT3 := poissonMeasure_real_Ici_pos hx₀ (q + 1)
      have hg_x : useful2Margin q x < 0 := by
        rw [← hμ'_eq]
        exact strictAntiOn_useful2Margin hq hμ'_pos hx_pos hx
      have hpref : 0 < 3 * x * (q : ℝ) * (truncPoissonMean x.toNNReal q) ^ 2 *
          (poissonMeasure x.toNNReal).real {n | q + 2 ≤ n} *
          (poissonMeasure x.toNNReal).real {n | n ≤ q - 2} /
          (truncPoissonThirdFalling x.toNNReal (q + 1)) ^ 2 := by
        positivity
      nlinarith

/-- Strict third-moment inequality `𝔼[X_{q+1}^{(3)}] < 𝔼[X_q]^3` for `1 ≤ q` and `μ > 0`. -/
theorem lem_useful2_lt {q : ℕ} (hq : 1 ≤ q) {μ : ℝ≥0} (hμ : 0 < μ) :
    truncPoissonThirdFalling μ (q + 1) < (truncPoissonMean μ q) ^ 3 := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · have hzero : truncPoissonThirdFalling μ 2 = 0 := by
      rw [truncPoissonThirdFalling_def, truncPoissonFallingMoment_def]
      simp
    rw [hzero]
    exact pow_pos (truncPoissonMean_pos hμ le_rfl) 3
  · have hq2' : 2 ≤ q := hq2
    let f : ℝ → ℝ := fun x ↦
      (truncPoissonMean x.toNNReal q) ^ 3 / truncPoissonThirdFalling x.toNNReal (q + 1)
    rcases lem_useful2_unimodal hq2' with ⟨μ', hμ'_pos, hmono, hanti⟩
    have hμr : (0 : ℝ) < μ := hμ
    have h1_lt : 1 < f (μ : ℝ) := by
      by_cases hle : (μ : ℝ) ≤ μ'
      · have hlim0 : Tendsto f (𝓝[>] 0) (𝓝 1) := by
          have hnum : Tendsto (fun x : ℝ ↦ (truncPoissonMean x.toNNReal q / x) ^ 3)
              (𝓝[>] 0) (𝓝 1) := by
            have h0 := (tendsto_truncPoissonFallingMoment_div_pow_nhdsGT_zero
              (q := q) (k := 1) hq).pow 3
            simpa only [← truncPoissonMean_def, pow_one, one_pow] using h0
          have hden : Tendsto (fun x : ℝ ↦ truncPoissonThirdFalling x.toNNReal (q + 1) / x ^ 3)
              (𝓝[>] 0) (𝓝 1) := by
            simpa only [truncPoissonThirdFalling_def] using
              tendsto_truncPoissonFallingMoment_div_pow_nhdsGT_zero
                (q := q + 1) (k := 3) (by omega)
          have hdiv : Tendsto
              ((fun x : ℝ ↦ (truncPoissonMean x.toNNReal q / x) ^ 3) /
                (fun x : ℝ ↦ truncPoissonThirdFalling x.toNNReal (q + 1) / x ^ 3))
              (𝓝[>] 0) (𝓝 1) := by
            simpa only [one_div, inv_one] using hnum.div hden one_ne_zero
          refine hdiv.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with x hx
          have hx0 : x ≠ 0 := hx.out.ne'
          dsimp only [f, Pi.div_apply]
          field_simp [hx0]
        have hhalf_pos : 0 < (μ : ℝ) / 2 := half_pos hμr
        have hhalf_mem : (μ : ℝ) / 2 ∈ Set.Ioc 0 μ' := ⟨hhalf_pos, by linarith⟩
        have hμ_mem : (μ : ℝ) ∈ Set.Ioc 0 μ' := ⟨hμr, hle⟩
        have h1_le : 1 ≤ f ((μ : ℝ) / 2) := by
          refine le_of_tendsto hlim0 ?_
          filter_upwards [Ioo_mem_nhdsGT hhalf_pos] with x hx
          exact (hmono ⟨hx.1, hx.2.le.trans (by linarith)⟩ hhalf_mem hx.2).le
        exact lt_of_le_of_lt h1_le (hmono hhalf_mem hμ_mem (half_lt_self hμr))
      · push Not at hle
        have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2'
        have hdesc3 : (Nat.descFactorial (q + 1) 3 : ℝ) = (q : ℝ) * ((q : ℝ) ^ 2 - 1) := by
          rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
          have hq1 : q + 1 - 1 = q := by omega
          have hq2'' : q + 1 - 2 = q - 1 := by omega
          rw [hq1, hq2'', Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
            Nat.cast_sub (by omega)]
          push_cast
          ring
        have hdesc3_pos : (0 : ℝ) < (Nat.descFactorial (q + 1) 3 : ℝ) := by
          rw [hdesc3]
          nlinarith
        have hlim_top : Tendsto f atTop (𝓝 ((q : ℝ) ^ 2 / ((q : ℝ) ^ 2 - 1))) := by
          have hnum : Tendsto (fun x : ℝ ↦ (truncPoissonMean x.toNNReal q) ^ 3)
              atTop (𝓝 ((q : ℝ) ^ 3)) := by
            simpa only [truncPoissonMean_def, Nat.descFactorial_one] using
              (tendsto_truncPoissonFallingMoment_atTop (q := q) (k := 1) hq).pow 3
          have hden : Tendsto (fun x : ℝ ↦ truncPoissonThirdFalling x.toNNReal (q + 1))
              atTop (𝓝 (Nat.descFactorial (q + 1) 3 : ℝ)) := by
            simpa only [truncPoissonThirdFalling_def] using
              tendsto_truncPoissonFallingMoment_atTop
                (q := q + 1) (k := 3) (by omega)
          have hdiv := hnum.div hden hdesc3_pos.ne'
          convert hdiv using 2
          rw [hdesc3]
          have hq_ne : (q : ℝ) ≠ 0 := by positivity
          field_simp [hq_ne]
        have hμ_mem : (μ : ℝ) ∈ Set.Ici μ' := le_of_lt hle
        have hsucc_mem : (μ : ℝ) + 1 ∈ Set.Ici μ' := by
          change μ' ≤ (μ : ℝ) + 1
          linarith [hle]
        have hlim_le : (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 - 1) ≤ f ((μ : ℝ) + 1) := by
          refine le_of_tendsto hlim_top ?_
          filter_upwards [eventually_gt_atTop ((μ : ℝ) + 1)] with x hx
          have hx_mem : x ∈ Set.Ici μ' := by
            change μ' ≤ x
            linarith [hle]
          exact (hanti hsucc_mem hx_mem hx).le
        have hgt1 : 1 < (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 - 1) := by
          rw [one_lt_div (by nlinarith)]
          linarith
        have hlt_succ : (μ : ℝ) < (μ : ℝ) + 1 := by linarith
        exact lt_of_lt_of_le (hgt1.trans_le hlim_le) (hanti hμ_mem hsucc_mem hlt_succ).le
    dsimp only [f] at h1_lt
    rw [Real.toNNReal_coe, one_lt_div (truncPoissonThirdFalling_pos hμ hq2')] at h1_lt
    exact h1_lt

end

end Papers.arxiv_2012_02392
