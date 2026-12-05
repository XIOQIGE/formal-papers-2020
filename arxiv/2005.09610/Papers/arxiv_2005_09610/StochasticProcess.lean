module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ranvir Rana, Sreeram Kannan, David Tse,
   Pramod Viswanath, "Free2Shard: Adaptive-adversary-resistant sharding via Dynamic Self
   Allocation", arXiv:2005.09610 (v1), https://arxiv.org/abs/2005.09610. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_09610.Defs
public import Papers.arxiv_2005_09610.StrategySpace
public import TauCeti.Probability.Distributions.Multinomial.Basic
public import TauCeti.Probability.Distributions.Multinomial.Marginal
import TauCeti.Probability.Distributions.Binomial.Basic
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Multinomial Node Sampling, Chernoff Tail Bounds, and Stochastic Strategy Space Inequality

Formalization of Section 3.3 (`dynamicSA.tex`) and Appendix B.3 (`proofs.tex`) of
`arXiv:2005.09610v1`:

- **Multinomial sampling & marginals**: `allocToSimplex`, `shardCountMeasure`,
  `shardCountMeasure_marginal`, `shardEmpPower`, `ae_isSubHonestAlloc_shardEmpPower`, and
  `integral_shardEmpPower`.
- **Chernoff / KL lower-tail bounds**: `klDivFrac`, `klDivFrac_ge_mul`, `klTerm_nonneg`,
  `klTerm_pos`, `shardEmpPower_lower_tail_le`, and `shardEmpPower_lt_lower_tail_le`.
- **Union bound & sample complexity**: `goodShardEvent`, `shardCountMeasure_goodShardEvent_ge`,
  `eqn_klogk_nat`, and `eqn_klogk`.
- **Stochastic strategy space inequality**: `hRepaired`, `sq_sum_sqrt_mul_f2sDistAlloc_ge`,
  `stochastic_strategy_space_ineq_iInf`, `stochastic_strategy_space_ineq`, and
  `stochasticProcess_nonempty`.

## Source correspondence

- `dynamicSA.tex:199-203`: `allocToSimplex`, `shardCountMeasure`, `shardCountMeasure_marginal`,
  `shardEmpPower`, `integral_shardEmpPower`.
- `proofs.tex:122-142`, `\eqref{eqn:inclusive2_divergence1}`, `\eqref{eqn:inclusive2_unionbound}`,
  `\eqref{eqn:inclusive2_divergence2}`: `klDivFrac`, `shardEmpPower_lower_tail_le`,
  `goodShardEvent`, `shardCountMeasure_goodShardEvent_ge`.
- `proofs.tex:144-158`, `dynamicSA.tex:212, 226-229`, `\eqref{eqn:klogk}`: `eqn_klogk`,
  `hRepaired`, `stochastic_strategy_space_ineq_iInf`, `stochastic_strategy_space_ineq`.

## Formalization notes

- Case 1 (`dynamicSA.tex:200`): `(1 / N) * Bin(n, γ_i)` with `n = γ * N` has expectation
  `γ * γ_i ≠ γ_i`, whereas `Bin(n, γ_i / γ)` has expectation `γ_i * N`
  (`erratum_dynamicSA_line200_binomial_param_false`).
- Case 1 (`proofs.tex:132-133, 142`): writes `b / K` instead of `b / s`, though `b / K < b / s`
  for `s < K`, `b > 0` (`erratum_proofs_line132_typo`).
- Case 1 (`dynamicSA.tex:212`, `proofs.tex:112, 118, 161`): `hRepaired` uses `1 / (1 + q / γ)`.
-/

public section

namespace Papers.arxiv_2005_09610

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory NNReal ENNReal

/-! ### Multinomial node sampling and Binomial shard marginals -/

/-- Embed a sub-budget honest allocation `g : Fin K → ℝ` (`∑ g ≤ γ`, `γ > 0`) into the standard
simplex over `Option (Fin K)`, with weight `g i / γ` on `some i` and `1 - (∑ g) / γ` on `none`. -/
noncomputable def allocToSimplex {K : ℕ} {γ : ℝ} (hγ : 0 < γ) (g : Fin K → ℝ)
    (hg : IsSubHonestAlloc K γ g) : Convexity.StdSimplex NNReal (Option (Fin K)) where
  weights := Finsupp.equivFunOnFinite.symm fun x : Option (Fin K) ↦ match x with
    | some i => NNReal.mk (g i / γ) (div_nonneg (hg.nonneg i) hγ.le)
    | none => NNReal.mk (1 - (∑ i : Fin K, g i) / γ)
        (sub_nonneg.mpr ((div_le_one hγ).mpr hg.sum_le))
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_option]
    apply NNReal.coe_injective
    push_cast
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, NNReal.coe_mk, ← Finset.sum_div]
    ring

/-- The simplex weight assigned by `allocToSimplex` to shard `some i` equals `g i / γ`. -/
@[simp]
theorem allocToSimplex_coe_some {K : ℕ} {γ : ℝ} (hγ : 0 < γ) (g : Fin K → ℝ)
    (hg : IsSubHonestAlloc K γ g) (i : Fin K) :
    ((allocToSimplex hγ g hg).weights (some i) : ℝ) = g i / γ := by
  unfold allocToSimplex; simp [NNReal.coe_mk]

/-- The simplex weight assigned by `allocToSimplex` to the slack cell `none`. -/
@[simp]
theorem allocToSimplex_coe_none {K : ℕ} {γ : ℝ} (hγ : 0 < γ) (g : Fin K → ℝ)
    (hg : IsSubHonestAlloc K γ g) :
    ((allocToSimplex hγ g hg).weights none : ℝ) = 1 - (∑ i : Fin K, g i) / γ := by
  unfold allocToSimplex; simp [NNReal.coe_mk]

/-- Multinomial distribution of honest node counts across `K` shards (plus slack cell `none`)
for `n` independent honest nodes sampling according to `allocToSimplex hγ g hg`. -/
noncomputable def shardCountMeasure {K : ℕ} (n : ℕ) {γ : ℝ} (hγ : 0 < γ) (g : Fin K → ℝ)
    (hg : IsSubHonestAlloc K γ g) : Measure (Option (Fin K) → ℕ) :=
  TauCeti.Probability.multinomialMeasure n (allocToSimplex hγ g hg)

theorem shardCountMeasure_def {K : ℕ} (n : ℕ) {γ : ℝ} (hγ : 0 < γ) (g : Fin K → ℝ)
    (hg : IsSubHonestAlloc K γ g) :
    shardCountMeasure n hγ g hg =
      TauCeti.Probability.multinomialMeasure n (allocToSimplex hγ g hg) := by
  unfold shardCountMeasure; rfl

/-- `shardCountMeasure` is a probability measure. -/
theorem isProbabilityMeasure_shardCountMeasure {K : ℕ} (n : ℕ) {γ : ℝ} (hγ : 0 < γ)
    (g : Fin K → ℝ) (hg : IsSubHonestAlloc K γ g) :
    IsProbabilityMeasure (shardCountMeasure n hγ g hg) :=
  TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n (allocToSimplex hγ g hg)

/-- Marginal distribution of shard `i`'s honest node count under `shardCountMeasure` is
binomial with `n` trials and success probability `g i / γ`. -/
theorem shardCountMeasure_marginal {K : ℕ} (n : ℕ) {γ : ℝ} (hγ : 0 < γ) (g : Fin K → ℝ)
    (hg : IsSubHonestAlloc K γ g) (i : Fin K) :
    (shardCountMeasure n hγ g hg).map (fun k ↦ k (some i)) =
      Bin(n, (allocToSimplex hγ g hg).multinomialCellProbability (some i)) :=
  TauCeti.Probability.map_eval_multinomialMeasure n (allocToSimplex hγ g hg) (some i)

/-- Law statement for shard `i`'s honest node count under `shardCountMeasure`. -/
theorem hasLaw_shardCountMeasure_eval {K : ℕ} (n : ℕ) {γ : ℝ} (hγ : 0 < γ) (g : Fin K → ℝ)
    (hg : IsSubHonestAlloc K γ g) (i : Fin K) :
    HasLaw (fun k : Option (Fin K) → ℕ ↦ k (some i))
      Bin(n, (allocToSimplex hγ g hg).multinomialCellProbability (some i))
      (shardCountMeasure n hγ g hg) :=
  ⟨(measurable_pi_apply (some i)).aemeasurable, shardCountMeasure_marginal n hγ g hg i⟩

/-- Every function on shard count vectors is integrable under `shardCountMeasure`. -/
theorem integrable_shardCountMeasure {K : ℕ} (n : ℕ) {γ : ℝ} (hγ : 0 < γ) (g : Fin K → ℝ)
    (hg : IsSubHonestAlloc K γ g) {E : Type*} [SeminormedAddGroup E]
    (f : (Option (Fin K) → ℕ) → E) :
    Integrable f (shardCountMeasure n hγ g hg) :=
  TauCeti.Probability.integrable_multinomialMeasure f n (allocToSimplex hγ g hg)

/-- Empirical honest power in shard `i` induced by count vector `k` with `n` honest nodes and
total honest power `γ`: `(k (some i) : ℝ) * (γ / (n : ℝ)) = (k (some i) : ℝ) / N` (`N = n / γ`). -/
noncomputable def shardEmpPower {K : ℕ} (n : ℕ) (γ : ℝ) (k : Option (Fin K) → ℕ)
    (i : Fin K) : ℝ :=
  (k (some i) : ℝ) * (γ / (n : ℝ))

theorem shardEmpPower_def {K : ℕ} (n : ℕ) (γ : ℝ) (k : Option (Fin K) → ℕ) :
    shardEmpPower n γ k = fun i ↦ (k (some i) : ℝ) * (γ / (n : ℝ)) := by
  unfold shardEmpPower; rfl

@[simp]
theorem shardEmpPower_apply {K : ℕ} (n : ℕ) (γ : ℝ) (k : Option (Fin K) → ℕ) (i : Fin K) :
    shardEmpPower n γ k i = (k (some i) : ℝ) * (γ / (n : ℝ)) := by
  unfold shardEmpPower; rfl

theorem shardEmpPower_nonneg {K : ℕ} (n : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (k : Option (Fin K) → ℕ)
    (i : Fin K) : 0 ≤ shardEmpPower n γ k i := by rw [shardEmpPower_apply]; positivity

/-- Any count vector `k` with `∑ i, k (some i) ≤ n` defines `IsSubHonestAlloc K γ`. -/
theorem isSubHonestAlloc_shardEmpPower_of_sum_le {K n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    {k : Option (Fin K) → ℕ} (hk : ∑ i : Fin K, k (some i) ≤ n) :
    IsSubHonestAlloc K γ (shardEmpPower n γ k) := by
  refine isSubHonestAlloc_iff.mpr ⟨shardEmpPower_nonneg n hγ k, ?_⟩
  simp only [shardEmpPower_apply, ← Finset.sum_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa only [Nat.cast_zero, div_zero, mul_zero] using hγ
  · have hsum_le : (∑ i : Fin K, (k (some i) : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hk
    exact (mul_le_mul_of_nonneg_right hsum_le (by positivity)).trans_eq
      (mul_div_cancel₀ γ (Nat.cast_ne_zero.mpr hn.ne'))

/-- Any count vector `k` summing to `n` across `Option (Fin K)` yields `IsSubHonestAlloc K γ`. -/
theorem isSubHonestAlloc_shardEmpPower {K n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    {k : Option (Fin K) → ℕ} (hk : ∑ x : Option (Fin K), k x = n) :
    IsSubHonestAlloc K γ (shardEmpPower n γ k) := by
  refine isSubHonestAlloc_shardEmpPower_of_sum_le hγ ?_
  rw [Fintype.sum_option] at hk; omega

/-- Almost surely under `shardCountMeasure`, `shardEmpPower` satisfies `IsSubHonestAlloc K γ`. -/
theorem ae_isSubHonestAlloc_shardEmpPower {K : ℕ} (n : ℕ) {γ : ℝ} (hγ : 0 < γ)
    (g : Fin K → ℝ) (hg : IsSubHonestAlloc K γ g) :
    ∀ᵐ k ∂(shardCountMeasure n hγ g hg), IsSubHonestAlloc K γ (shardEmpPower n γ k) := by
  rw [ae_iff]
  have hsub : {k : Option (Fin K) → ℕ | ¬ IsSubHonestAlloc K γ (shardEmpPower n γ k)} ⊆
      {k : Option (Fin K) → ℕ | ∑ x : Option (Fin K), k x ≠ n} := fun k hk hsum ↦
    hk (isSubHonestAlloc_shardEmpPower hγ.le hsum)
  refine measure_mono_null hsub ?_
  rw [shardCountMeasure_def, TauCeti.Probability.multinomialMeasure_def, _root_.sum_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hsum : ∑ x : Option (Fin K), k x = n :=
    ((@Finset.mem_piAntidiag _ _ (Classical.decEq _) _ _ _).mp hk).1
  rw [smul_apply, Measure.dirac_apply' k .of_discrete,
    Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq, not_not, hsum]), smul_zero]

/-- Expected node count in shard `i` under `shardCountMeasure` equals `(g i / γ) * n`. -/
theorem integral_shardCountMeasure_eval {K : ℕ} (n : ℕ) {γ : ℝ} (hγ : 0 < γ)
    (g : Fin K → ℝ) (hg : IsSubHonestAlloc K γ g) (i : Fin K) :
    ∫ k, (k (some i) : ℝ) ∂(shardCountMeasure n hγ g hg) = (g i / γ) * (n : ℝ) := by
  have hcast : HasLaw (Nat.cast : ℕ → ℝ)
      Bin(ℝ, n, (allocToSimplex hγ g hg).multinomialCellProbability (some i))
      Bin(n, (allocToSimplex hγ g hg).multinomialCellProbability (some i)) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hint :=
    integral_of_hasLaw_binomial (hcast.fun_comp (hasLaw_shardCountMeasure_eval n hγ g hg i))
  simpa [Function.comp_def, Convexity.StdSimplex.coe_multinomialCellProbability,
    allocToSimplex_coe_some] using hint

/-- Unbiasedness of empirical shard honest power: for `n > 0`, `shardEmpPower n γ k i` has
expectation `g i` under `shardCountMeasure n hγ g hg`. -/
theorem integral_shardEmpPower {K n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 0 < γ)
    (g : Fin K → ℝ) (hg : IsSubHonestAlloc K γ g) (i : Fin K) :
    ∫ k, shardEmpPower n γ k i ∂(shardCountMeasure n hγ g hg) = g i := by
  simp only [shardEmpPower_apply]
  rw [integral_mul_const, integral_shardCountMeasure_eval n hγ g hg i]
  field_simp [hγ.ne', Nat.cast_ne_zero.mpr hn.ne']

/-- Counterexample witnessing the Case-1 erratum in `dynamicSA.tex:200`: the unnormalized model
`(1 / N) * Bin(n, γ_i)` with `n = γ * N` has expectation `γ * γ_i ≠ γ_i` (`0 < γ < 1`,
`γ_i > 0`), whereas `Bin(n, γ_i / γ)` has expectation `γ_i * N` and `shardEmpPower` has
expectation `γ_i`. -/
theorem erratum_dynamicSA_line200_binomial_param_false :
    let K : ℕ := 2
    let n : ℕ := 10
    let γ : ℝ := 1 / 2
    let hγ : 0 < γ := by norm_num
    let N : ℝ := (n : ℝ) / γ
    let g : Fin K → ℝ := uniformAlloc K γ
    let hg : IsSubHonestAlloc K γ g :=
      (isHonestAlloc_uniformAlloc (by decide) hγ.le).isSubHonestAlloc
    let pWrong : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    (pWrong : ℝ) = g 0 ∧ (∫ m : ℕ, (1 / N) * (m : ℝ) ∂Bin(n, pWrong) = γ * g 0) ∧
      (∫ m : ℕ, (1 / N) * (m : ℝ) ∂Bin(n, pWrong) ≠ g 0) ∧
      (∫ k, (k (some 0) : ℝ) ∂(shardCountMeasure n hγ g hg) = g 0 * N) ∧
      (∫ k, shardEmpPower n γ k 0 ∂(shardCountMeasure n hγ g hg) = g 0) := by
  intro K n γ hγ N g hg pWrong
  have hp : (pWrong : ℝ) = g 0 := by dsimp [pWrong, g]; norm_num
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, pWrong) Bin(n, pWrong) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hwrong : ∫ m : ℕ, (1 / N) * (m : ℝ) ∂Bin(n, pWrong) = γ * g 0 := by
    rw [integral_const_mul, integral_of_hasLaw_binomial hcast, hp]
    dsimp [N, n, γ, g]; norm_num
  refine ⟨hp, hwrong, ?_, ?_, integral_shardEmpPower (by decide) hγ g hg 0⟩
  · rw [hwrong]; dsimp [γ, g]; norm_num
  · rw [integral_shardCountMeasure_eval n hγ g hg 0]; dsimp [N]; ring

/-! ### Chernoff / KL divergence lower-tail bound -/

/-- Binary KL divergence `D(c * p || p) = c * p * log c + (1 - c * p) * log ((1 - c * p) / (1 - p))`
appearing in `proofs.tex:128-129`. -/
noncomputable def klDivFrac (c p : ℝ) : ℝ :=
  c * p * Real.log c + (1 - c * p) * Real.log ((1 - c * p) / (1 - p))

theorem klDivFrac_def (c p : ℝ) :
    klDivFrac c p = c * p * Real.log c + (1 - c * p) * Real.log ((1 - c * p) / (1 - p)) := by
  unfold klDivFrac; rfl

/-- Elementary KL lower bound from `proofs.tex:130`: `(-c + c * log c + 1) * p ≤ klDivFrac c p`
for `p < 1` and `c * p < 1`. -/
theorem klDivFrac_ge_mul {c p : ℝ} (hp1 : p < 1) (hcp : c * p < 1) :
    (-c + c * Real.log c + 1) * p ≤ klDivFrac c p := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1cp : 0 < 1 - c * p := sub_pos.mpr hcp
  have hlog : Real.log ((1 - p) / (1 - c * p)) ≤ (1 - p) / (1 - c * p) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h1p h1cp)
  rw [← inv_div, Real.log_inv, inv_div] at hlog
  have hmul := mul_le_mul_of_nonneg_left
    (by linarith : 1 - (1 - p) / (1 - c * p) ≤ Real.log ((1 - c * p) / (1 - p))) h1cp.le
  have hcancel : (1 - c * p) * (1 - (1 - p) / (1 - c * p)) = (1 - c) * p := by
    field_simp [h1cp.ne']; ring
  rw [hcancel] at hmul; rw [klDivFrac_def]; linarith

/-- Nonnegativity of `-c + c * Real.log c + 1` for all `0 < c`. -/
theorem klTerm_nonneg {c : ℝ} (hc : 0 < c) : 0 ≤ -c + c * Real.log c + 1 := by
  have hlog : Real.log (1 / c) ≤ 1 / c - 1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hc)
  rw [one_div, Real.log_inv] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hc.le
  rw [mul_sub, mul_inv_cancel₀ hc.ne', mul_one] at hmul
  linarith

/-- Strict positivity of `-c + c * Real.log c + 1` for `0 < c < 1`. -/
theorem klTerm_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) : 0 < -c + c * Real.log c + 1 := by
  have hne : 1 / c ≠ 1 := by rw [one_div, inv_ne_one]; exact hc1.ne
  have hlog : Real.log (1 / c) < 1 / c - 1 := Real.log_lt_sub_one_of_pos (one_div_pos.mpr hc0) hne
  rw [one_div, Real.log_inv] at hlog
  have hmul := mul_lt_mul_of_pos_left hlog hc0
  rw [mul_sub, mul_inv_cancel₀ hc0.ne', mul_one] at hmul
  linarith

/-- Per-shard multiplicative Chernoff lower-tail bound (`\eqref{eqn:inclusive2_divergence1}`
corrected to `g i / γ`): `P(shardEmpPower ≤ c * g i) ≤ exp (-n * (g i / γ) * (-c + c log c + 1))`.
-/
theorem shardEmpPower_lower_tail_le {K n : ℕ} (hn : 0 < n) {γ c : ℝ} (hγ : 0 < γ)
    (hc0 : 0 < c) (hc1 : c ≤ 1) {g : Fin K → ℝ} (hg : IsSubHonestAlloc K γ g) (i : Fin K) :
    (shardCountMeasure n hγ g hg).real {k | shardEmpPower n γ k i ≤ c * g i} ≤
      Real.exp (-(n : ℝ) * (g i / γ) * (-c + c * Real.log c + 1)) := by
  have hprob : IsProbabilityMeasure (shardCountMeasure n hγ g hg) :=
    isProbabilityMeasure_shardCountMeasure n hγ g hg
  rcases eq_or_lt_of_le hc1 with rfl | hc1_lt
  · rw [Real.log_one]
    have hrhs : -(n : ℝ) * (g i / γ) * (-1 + 1 * 0 + 1) = 0 := by ring
    rw [hrhs, Real.exp_zero]
    exact measureReal_le_one
  · let p : unitInterval := (allocToSimplex hγ g hg).multinomialCellProbability (some i)
    let t : ℝ := Real.log c
    have hp_val : (p : ℝ) = g i / γ := by
      rw [Convexity.StdSimplex.coe_multinomialCellProbability, allocToSimplex_coe_some]
    have ht_nonpos : t ≤ 0 := (Real.log_neg hc0 hc1_lt).le
    have hexp_t : Real.exp t = c := Real.exp_log hc0
    have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p) :=
      ⟨Measurable.of_discrete.aemeasurable, rfl⟩
    have hlaw : HasLaw (fun k : Option (Fin K) → ℕ ↦ (k (some i) : ℝ))
        Bin(ℝ, n, p) (shardCountMeasure n hγ g hg) :=
      hcast.fun_comp (hasLaw_shardCountMeasure_eval n hγ g hg i)
    have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hset : {k : Option (Fin K) → ℕ | shardEmpPower n γ k i ≤ c * g i} =
        {k : Option (Fin K) → ℕ | (k (some i) : ℝ) ≤ c * ((p : ℝ) * (n : ℝ))} := by
      ext k
      simp only [Set.mem_ofPred_eq, shardEmpPower_apply, hp_val]
      constructor
      · intro hle
        have hmul := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ (n : ℝ) / γ)
        rwa [show (k (some i) : ℝ) * (γ / (n : ℝ)) * ((n : ℝ) / γ) = (k (some i) : ℝ) by
          field_simp [hγ.ne', hnr.ne'],
          show c * g i * ((n : ℝ) / γ) = c * (g i / γ * (n : ℝ)) by ring] at hmul
      · intro hle
        have hmul := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ γ / (n : ℝ))
        rwa [show c * (g i / γ * (n : ℝ)) * (γ / (n : ℝ)) = c * g i by
          field_simp [hγ.ne', hnr.ne']] at hmul
    have hint : Integrable (fun k : Option (Fin K) → ℕ ↦ Real.exp (t * (k (some i) : ℝ)))
        (shardCountMeasure n hγ g hg) :=
      integrable_shardCountMeasure n hγ g hg _
    have hchernoff := measure_le_le_exp_mul_mgf (c * ((p : ℝ) * (n : ℝ))) ht_nonpos hint
    have hmgf : mgf (fun k : Option (Fin K) → ℕ ↦ (k (some i) : ℝ))
        (shardCountMeasure n hγ g hg) t = (1 - (p : ℝ) + (p : ℝ) * c) ^ n := by
      rw [← mgf_id_map hlaw.aemeasurable, hlaw.map_eq, TauCeti.Probability.mgf_id_map_cast_binomial,
        hexp_t]
    have hbase_nn : 0 ≤ 1 - (p : ℝ) + (p : ℝ) * c :=
      add_nonneg (sub_nonneg.mpr p.2.2) (mul_nonneg p.2.1 hc0.le)
    have hbase_le : 1 - (p : ℝ) + (p : ℝ) * c ≤ Real.exp (-(p : ℝ) * (1 - c)) := by
      have h := Real.add_one_le_exp (-(p : ℝ) * (1 - c))
      linarith
    have hpow_le : (1 - (p : ℝ) + (p : ℝ) * c) ^ n ≤ Real.exp ((n : ℝ) * (-(p : ℝ) * (1 - c))) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ hbase_nn hbase_le n
    have hprod_le : Real.exp (-t * (c * ((p : ℝ) * (n : ℝ)))) *
        mgf (fun k : Option (Fin K) → ℕ ↦ (k (some i) : ℝ)) (shardCountMeasure n hγ g hg) t ≤
        Real.exp (-(n : ℝ) * (g i / γ) * (-c + c * Real.log c + 1)) := by
      rw [hmgf]
      refine (mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]
      congr 1
      dsimp [t]
      rw [hp_val]
      ring
    rw [hset]
    exact hchernoff.trans hprod_le

/-- Strict-inequality per-shard lower-tail bound `{k | shardEmpPower n γ k i < c * g i}`. -/
theorem shardEmpPower_lt_lower_tail_le {K n : ℕ} (hn : 0 < n) {γ c : ℝ} (hγ : 0 < γ)
    (hc0 : 0 < c) (hc1 : c ≤ 1) {g : Fin K → ℝ} (hg : IsSubHonestAlloc K γ g) (i : Fin K) :
    (shardCountMeasure n hγ g hg).real {k | shardEmpPower n γ k i < c * g i} ≤
      Real.exp (-(n : ℝ) * (g i / γ) * (-c + c * Real.log c + 1)) := by
  have : IsProbabilityMeasure (shardCountMeasure n hγ g hg) :=
    isProbabilityMeasure_shardCountMeasure n hγ g hg
  exact (measureReal_mono (fun _ hk ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hk)))
    (measure_ne_top _ _)).trans (shardEmpPower_lower_tail_le hn hγ hc0 hc1 hg i)

/-- On any shard with `g i = 0`, `{k | shardEmpPower < c * g i}` is empty and has measure zero. -/
theorem shardEmpPower_lt_zero_eq_zero {K : ℕ} (n : ℕ) {γ c : ℝ} (hγ : 0 < γ)
    {g : Fin K → ℝ} (hg : IsSubHonestAlloc K γ g) {i : Fin K} (hgi : g i = 0) :
    (shardCountMeasure n hγ g hg).real {k | shardEmpPower n γ k i < c * g i} = 0 := by
  have hempty : {k : Option (Fin K) → ℕ | shardEmpPower n γ k i < c * g i} = ∅ := by
    ext k; simp only [Set.mem_ofPred_eq, hgi, mul_zero, Set.mem_empty_iff_false, iff_false, not_lt]
    exact shardEmpPower_nonneg n hγ.le k i
  rw [hempty, measureReal_empty]

/-- Witness of `proofs.tex:132-133`: `b / K < b / s` whenever `0 < s < K` and `0 < b`. -/
theorem erratum_proofs_line132_typo {K s : ℕ} (hs : 0 < s) (hsK : s < K) {b : ℝ} (hb : 0 < b) :
    b / (K : ℝ) < b / (s : ℝ) :=
  div_lt_div_of_pos_left hb (Nat.cast_pos.mpr hs) (Nat.cast_lt.mpr hsK)

/-! ### Union bound on the good event `E(t)` and sample complexity -/

/-- Good event `E(t)` on which every shard realizes at least `c * g i`. -/
def goodShardEvent {K : ℕ} (n : ℕ) (γ c : ℝ) (g : Fin K → ℝ) : Set (Option (Fin K) → ℕ) :=
  {k | ∀ i : Fin K, c * g i ≤ shardEmpPower n γ k i}

theorem goodShardEvent_def {K : ℕ} (n : ℕ) (γ c : ℝ) (g : Fin K → ℝ) :
    goodShardEvent n γ c g = {k | ∀ i : Fin K, c * g i ≤ shardEmpPower n γ k i} := by
  unfold goodShardEvent; rfl

@[simp]
theorem mem_goodShardEvent_iff {K : ℕ} (n : ℕ) (γ c : ℝ) (g : Fin K → ℝ)
    (k : Option (Fin K) → ℕ) :
    k ∈ goodShardEvent n γ c g ↔ ∀ i : Fin K, c * g i ≤ shardEmpPower n γ k i := by
  unfold goodShardEvent; rfl

theorem measurableSet_goodShardEvent {K : ℕ} (n : ℕ) (γ c : ℝ) (g : Fin K → ℝ) :
    MeasurableSet (goodShardEvent n γ c g) := by
  have heq : goodShardEvent n γ c g =
      ⋂ i : Fin K, {k : Option (Fin K) → ℕ | c * g i ≤ shardEmpPower n γ k i} := by
    ext k; simp [goodShardEvent_def]
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const ?_
  simp only [shardEmpPower_apply]
  exact (measurable_from_nat.comp (measurable_pi_apply (some i))).mul measurable_const

/-- Union bound on `goodShardEvent` (`\eqref{eqn:inclusive2_divergence2}`) for `f2sDistAlloc`:
`P(E) ≥ 1 - s * exp (-n * (b_eff / s) * (-c + c * log c + 1))` where `b_eff = q / (1 + q / γ)`. -/
theorem shardCountMeasure_goodShardEvent_ge {K s n : ℕ} (hsK : s ≤ K)
    (hn : 0 < n) {γ q c : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hq : 0 ≤ q)
    (hc0 : 0 < c) (hc1 : c < 1) {u : Fin K → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hg : IsSubHonestAlloc K γ (f2sDistAlloc K s γ q u)) :
    1 - (s : ℝ) * Real.exp (-(n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) *
      (-c + c * Real.log c + 1)) ≤
      (shardCountMeasure n hγ0 (f2sDistAlloc K s γ q u) hg).real
        (goodShardEvent n γ c (f2sDistAlloc K s γ q u)) := by
  let g := f2sDistAlloc K s γ q u
  let μ := shardCountMeasure n hγ0 g hg
  let E := goodShardEvent n γ c g
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_shardCountMeasure n hγ0 g hg
  have hE_meas : MeasurableSet E := measurableSet_goodShardEvent n γ c g
  have hsub :
      Eᶜ ⊆ ⋃ i ∈ topSSet s u, {k : Option (Fin K) → ℕ | shardEmpPower n γ k i < c * g i} := by
    intro k hk
    simp only [E, Set.mem_compl_iff, mem_goodShardEvent_iff, not_forall, not_le] at hk
    obtain ⟨i, hi_lt⟩ := hk
    have hi_mem : i ∈ topSSet s u := by
      by_contra hi_not
      have hgi : g i = 0 := f2sDistAlloc_eq_zero_of_not_mem γ q hi_not
      have hnn : 0 ≤ shardEmpPower n γ k i := shardEmpPower_nonneg n hγ0.le k i
      rw [hgi, mul_zero] at hi_lt; linarith
    exact Set.mem_biUnion hi_mem hi_lt
  have hterm : ∀ i ∈ topSSet s u,
      μ.real {k : Option (Fin K) → ℕ | shardEmpPower n γ k i < c * g i} ≤
        Real.exp (-(n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) * (-c + c * Real.log c + 1)) := by
    intro i hi
    refine (shardEmpPower_lt_lower_tail_le hn hγ0 hc0 hc1.le hg i).trans (Real.exp_le_exp.mpr ?_)
    have hfloor : (q / (1 + q / γ)) / (s : ℝ) ≤ g i := by
      have hf := f2sDistAlloc_ge_floor_of_mem hγ0.le hq hi
      rwa [div_div, mul_comm (s : ℝ) (1 + q / γ), ← div_div] at hf
    have hdivγ : g i ≤ g i / γ := by
      simpa only [div_one] using
        div_le_div_of_nonneg_left (f2sDistAlloc_nonneg hγ0.le hq hu i) hγ0 hγ1
    have hmul : (n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) * (-c + c * Real.log c + 1) ≤
        (n : ℝ) * (g i / γ) * (-c + c * Real.log c + 1) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hfloor.trans hdivγ) (Nat.cast_nonneg n)) (klTerm_nonneg hc0)
    linarith
  have hsum_le :
      ∑ i ∈ topSSet s u, μ.real {k : Option (Fin K) → ℕ | shardEmpPower n γ k i < c * g i} ≤
        (s : ℝ) * Real.exp (-(n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) *
          (-c + c * Real.log c + 1)) := by
    have h := Finset.sum_le_sum hterm
    rwa [Finset.sum_const, topSSet_card, min_eq_left hsK, nsmul_eq_mul] at h
  have hcompl_le : μ.real Eᶜ ≤
      (s : ℝ) * Real.exp (-(n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) *
        (-c + c * Real.log c + 1)) :=
    (measureReal_mono hsub (measure_ne_top μ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans hsum_le)
  have hcomp_eq : μ.real E = 1 - μ.real Eᶜ := by
    rw [measureReal_compl hE_meas]
    simp only [measureReal_def, hprob.measure_univ, ENNReal.toReal_one]; ring
  linarith

/-- Sample-complexity bound (`\eqref{eqn:klogk}`, `n`-form): if
`n ≥ s * log (s / ε) / (b_eff * (-c + c * log c + 1))` with `b_eff = q / (1 + q / γ)`, then
`goodShardEvent` holds with probability at least `1 - ε`. -/
theorem eqn_klogk_nat {K s n : ℕ} (hs : 0 < s) (hsK : s ≤ K) (hn : 0 < n)
    {γ q c ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hq : 0 < q)
    (hc0 : 0 < c) (hc1 : c < 1) (hε : 0 < ε) {u : Fin K → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hg : IsSubHonestAlloc K γ (f2sDistAlloc K s γ q u))
    (hsample : (s : ℝ) * Real.log ((s : ℝ) / ε) /
      ((q / (1 + q / γ)) * (-c + c * Real.log c + 1)) ≤ (n : ℝ)) :
    1 - ε ≤ (shardCountMeasure n hγ0 (f2sDistAlloc K s γ q u) hg).real
      (goodShardEvent n γ c (f2sDistAlloc K s γ q u)) := by
  let bEff : ℝ := q / (1 + q / γ)
  let rate : ℝ := -c + c * Real.log c + 1
  have hbEff : 0 < bEff := by dsimp [bEff]; positivity
  have hrate : 0 < rate := klTerm_pos hc0 hc1
  have hsr : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have h1 : (s : ℝ) * Real.log ((s : ℝ) / ε) ≤ (n : ℝ) * (bEff * rate) :=
    (div_le_iff₀ (mul_pos hbEff hrate)).mp hsample
  have h2 : Real.log ((s : ℝ) / ε) ≤ (n : ℝ) * (bEff / (s : ℝ)) * rate := by
    rw [show (n : ℝ) * (bEff / (s : ℝ)) * rate = (n : ℝ) * (bEff * rate) / (s : ℝ) by ring,
      le_div_iff₀ hsr]; linarith
  have h3 : -(n : ℝ) * (bEff / (s : ℝ)) * rate ≤ Real.log (ε / (s : ℝ)) := by
    rw [← inv_div, Real.log_inv] at h2; linarith
  have hexp : Real.exp (-(n : ℝ) * (bEff / (s : ℝ)) * rate) ≤ ε / (s : ℝ) :=
    (Real.le_log_iff_exp_le (div_pos hε hsr)).mp h3
  have hs_exp : (s : ℝ) * Real.exp (-(n : ℝ) * (bEff / (s : ℝ)) * rate) ≤ ε :=
    (mul_le_mul_of_nonneg_left hexp hsr.le).trans_eq (mul_div_cancel₀ ε hsr.ne')
  have hgood := shardCountMeasure_goodShardEvent_ge hsK hn hγ0 hγ1 hq.le hc0 hc1 hu hg
  dsimp only [bEff, rate] at hs_exp
  linarith

/-- Sample-complexity bound (`\eqref{eqn:klogk}`, `N = n / γ` form): if
`N_eff := n / γ ≥ s * log (s / ε) / (γ * b_eff * (-c + c * log c + 1))`, then `goodShardEvent`
holds with probability at least `1 - ε`. -/
theorem eqn_klogk {K s n : ℕ} (hs : 0 < s) (hsK : s ≤ K) (hn : 0 < n)
    {γ q c ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hq : 0 < q)
    (hc0 : 0 < c) (hc1 : c < 1) (hε : 0 < ε) {u : Fin K → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hg : IsSubHonestAlloc K γ (f2sDistAlloc K s γ q u))
    (hsample : (s : ℝ) * Real.log ((s : ℝ) / ε) /
      (γ * (q / (1 + q / γ)) * (-c + c * Real.log c + 1)) ≤ (n : ℝ) / γ) :
    1 - ε ≤ (shardCountMeasure n hγ0 (f2sDistAlloc K s γ q u) hg).real
      (goodShardEvent n γ c (f2sDistAlloc K s γ q u)) := by
  have hmul := mul_le_mul_of_nonneg_left hsample hγ0.le
  have hr_pos : 0 < -c + c * Real.log c + 1 := klTerm_pos hc0 hc1
  have hq_pos : 0 < q / (1 + q / γ) := by positivity
  have hl : γ * ((s : ℝ) * Real.log ((s : ℝ) / ε) /
      (γ * (q / (1 + q / γ)) * (-c + c * Real.log c + 1))) =
      (s : ℝ) * Real.log ((s : ℝ) / ε) / ((q / (1 + q / γ)) * (-c + c * Real.log c + 1)) := by
    field_simp [hγ0.ne', hq_pos.ne', hr_pos.ne']
  rw [hl, mul_div_cancel₀ (n : ℝ) hγ0.ne'] at hmul
  exact eqn_klogk_nat hs hsK hn hγ0 hγ1 hq hc0 hc1 hε hu hg hmul

/-! ### Stochastic Strategy Space Inequality -/

/-- Repaired target honest fraction `h` achieving the stochastic strategy space inequality under
exact `1 / (1 + q / γ)` normalization and `b_eff = q / (1 + q / γ)`. -/
noncomputable def hRepaired (K s n : ℕ) (γ q c : ℝ) : ℝ :=
  (1 - (s : ℝ) * Real.exp (-(n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) *
    (-c + c * Real.log c + 1))) * c * (1 / (1 + q / γ)) * ((s : ℝ) / (K : ℝ)) * γ

theorem hRepaired_def (K s n : ℕ) (γ q c : ℝ) :
    hRepaired K s n γ q c =
      (1 - (s : ℝ) * Real.exp (-(n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) *
        (-c + c * Real.log c + 1))) * c * (1 / (1 + q / γ)) * ((s : ℝ) / (K : ℝ)) * γ := by
  unfold hRepaired; rfl

/-- `hRepaired K s n γ q c ≤ γ` across the valid parameter regime. -/
theorem hRepaired_le_target {K s n : ℕ} (hs : 0 < s) (hsK : s ≤ K) {γ q c : ℝ}
    (hγ : 0 < γ) (hq : 0 ≤ q) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    hRepaired K s n γ q c ≤ γ := by
  rw [hRepaired_def]
  have h1 : 1 - (s : ℝ) * Real.exp (-(n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) *
      (-c + c * Real.log c + 1)) ≤ 1 := by
    linarith [mul_nonneg (Nat.cast_nonneg s)
      (Real.exp_pos (-(n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) * (-c + c * Real.log c + 1))).le]
  have hα : 1 / (1 + q / γ) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [div_nonneg hq hγ.le])
  have hsK_le : (s : ℝ) / (K : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr (lt_of_lt_of_le hs hsK))).mpr (Nat.cast_le.mpr hsK)
  have hprod : (1 - (s : ℝ) * Real.exp (-(n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) *
      (-c + c * Real.log c + 1))) * c * (1 / (1 + q / γ)) * ((s : ℝ) / (K : ℝ)) ≤ 1 := by
    calc
      (1 - (s : ℝ) * Real.exp _) * c * (1 / (1 + q / γ)) * ((s : ℝ) / (K : ℝ))
        ≤ 1 * c * (1 / (1 + q / γ)) * ((s : ℝ) / (K : ℝ)) := by gcongr
      _ ≤ 1 * 1 * 1 * 1 := by gcongr
      _ = 1 := by norm_num
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hprod hγ.le

private lemma sq_sum_sqrt_mul_f2sTopSAlloc_ge {K s : ℕ} (hs : 0 < s) (hsK : s ≤ K)
    {γ : ℝ} (hγ : 0 ≤ γ) {u : Fin K → ℝ} (hu : ∀ i, 0 ≤ u i) :
    ((s : ℝ) / (K : ℝ)) * γ * (∑ i : Fin K, u i) ≤
      (∑ i : Fin K, √(u i * f2sTopSAlloc K s γ u i)) ^ 2 := by
  let T : ℝ := ∑ j : Fin K, truncShortfall s u j
  have hT_nonneg : 0 ≤ T := Finset.sum_nonneg fun j _ ↦ truncShortfall_nonneg s hu j
  rcases eq_or_lt_of_le hT_nonneg with hT0 | hTpos
  · have h1 : ((s : ℝ) / (K : ℝ)) * (∑ i : Fin K, u i) ≤ 0 :=
      (sum_truncShortfall_ge hsK u).trans_eq hT0.symm
    have hsk : 0 < (s : ℝ) / (K : ℝ) :=
      div_pos (Nat.cast_pos.mpr hs) (Nat.cast_pos.mpr (lt_of_lt_of_le hs hsK))
    have hsum_u : ∑ i : Fin K, u i = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h1 hsk) (Finset.sum_nonneg fun i _ ↦ hu i)
    rw [hsum_u, mul_zero]; exact sq_nonneg _
  · let g := f2sTopSAlloc K s γ u
    have hsqrt : ∀ i : Fin K, √(u i * g i) = √(γ / T) * truncShortfall s u i := fun i ↦ by
      have hgi : g i = γ * (truncShortfall s u i / T) := f2sTopSAlloc_of_sum_pos γ hTpos i
      by_cases hi : i ∈ topSSet s u
      · rw [hgi, truncShortfall_of_mem hi,
          show u i * (γ * (u i / T)) = (γ / T) * (u i) ^ 2 by ring,
          Real.sqrt_mul (div_nonneg hγ hTpos.le), Real.sqrt_sq (hu i)]
      · rw [hgi, truncShortfall_of_not_mem hi, zero_div, mul_zero, mul_zero, mul_zero,
          Real.sqrt_zero]
    have hsq_eq : (∑ i : Fin K, √(u i * g i)) ^ 2 = γ * T := by
      simp only [hsqrt, ← Finset.mul_sum]; rw [mul_pow, Real.sq_sqrt (div_nonneg hγ hTpos.le)]
      change γ / T * T ^ 2 = γ * T; field_simp [hTpos.ne']
    rw [hsq_eq, show ((s : ℝ) / (K : ℝ)) * γ * (∑ i : Fin K, u i) =
      γ * (((s : ℝ) / (K : ℝ)) * (∑ i : Fin K, u i)) by ring]
    exact mul_le_mul_of_nonneg_left (sum_truncShortfall_ge hsK u) hγ

/-- Lower bound on `(∑ i, √(u i * f2sDistAlloc K s γ q u i)) ^ 2` (`proofs.tex:148`). -/
theorem sq_sum_sqrt_mul_f2sDistAlloc_ge {K s : ℕ} (hs : 0 < s) (hsK : s ≤ K)
    {γ q : ℝ} (hγ : 0 ≤ γ) (hq : 0 ≤ q) {u : Fin K → ℝ} (hu : ∀ i, 0 ≤ u i) :
    (1 / (1 + q / γ)) * ((s : ℝ) / (K : ℝ)) * γ * (∑ i : Fin K, u i) ≤
      (∑ i : Fin K, √(u i * f2sDistAlloc K s γ q u i)) ^ 2 := by
  let α : ℝ := 1 / (1 + q / γ)
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hterm : ∀ i : Fin K,
      √α * √(u i * f2sTopSAlloc K s γ u i) ≤ √(u i * f2sDistAlloc K s γ q u i) := fun i ↦ by
    rw [← Real.sqrt_mul hα,
      show α * (u i * f2sTopSAlloc K s γ u i) = u i * (α * f2sTopSAlloc K s γ u i) by ring]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (f2sDistAlloc_ge_scaled_f2sTopSAlloc hγ hq u i) (hu i))
  have hsum_le : √α * ∑ i : Fin K, √(u i * f2sTopSAlloc K s γ u i) ≤
      ∑ i : Fin K, √(u i * f2sDistAlloc K s γ q u i) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hterm i
  have hnn : 0 ≤ √α * ∑ i : Fin K, √(u i * f2sTopSAlloc K s γ u i) :=
    mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
  have hsq : α * (∑ i : Fin K, √(u i * f2sTopSAlloc K s γ u i)) ^ 2 ≤
      (∑ i : Fin K, √(u i * f2sDistAlloc K s γ q u i)) ^ 2 := by
    rw [← Real.sq_sqrt hα, ← mul_pow]; exact sq_le_sq' (by linarith) hsum_le
  calc
    α * ((s : ℝ) / (K : ℝ)) * γ * (∑ i : Fin K, u i)
      = α * (((s : ℝ) / (K : ℝ)) * γ * (∑ i : Fin K, u i)) := by ring
    _ ≤ α * (∑ i : Fin K, √(u i * f2sTopSAlloc K s γ u i)) ^ 2 :=
        mul_le_mul_of_nonneg_left (sq_sum_sqrt_mul_f2sTopSAlloc_ge hs hsK hγ hu) hα
    _ ≤ (∑ i : Fin K, √(u i * f2sDistAlloc K s γ q u i)) ^ 2 := hsq

private lemma integral_ge_hRepaired_of_goodShardEvent {K s n : ℕ} (hsK : s ≤ K)
    (hn : 0 < n) {γ q c : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hq : 0 ≤ q)
    (hc0 : 0 < c) (hc1 : c < 1) {u : Fin K → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hg : IsSubHonestAlloc K γ (f2sDistAlloc K s γ q u))
    {Φ : (Option (Fin K) → ℕ) → ℝ} (hΦ_nonneg : ∀ k, 0 ≤ Φ k)
    (hΦ_good : ∀ k ∈ goodShardEvent n γ c (f2sDistAlloc K s γ q u),
      c * (1 / (1 + q / γ)) * ((s : ℝ) / (K : ℝ)) * γ * (∑ i : Fin K, u i) ≤ Φ k) :
    hRepaired K s n γ q c * (∑ i : Fin K, u i) ≤
      ∫ k, Φ k ∂(shardCountMeasure n hγ0 (f2sDistAlloc K s γ q u) hg) := by
  let g := f2sDistAlloc K s γ q u
  let μ := shardCountMeasure n hγ0 g hg
  let E := goodShardEvent n γ c g
  let M : ℝ := c * (1 / (1 + q / γ)) * ((s : ℝ) / (K : ℝ)) * γ * (∑ i : Fin K, u i)
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_shardCountMeasure n hγ0 g hg
  have hu_sum : 0 ≤ ∑ i : Fin K, u i := Finset.sum_nonneg fun i _ ↦ hu i
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hΦ_int : Integrable Φ μ := integrable_shardCountMeasure n hγ0 g hg Φ
  let pE : ℝ := 1 - (s : ℝ) * Real.exp (-(n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) *
    (-c + c * Real.log c + 1))
  rw [show hRepaired K s n γ q c * (∑ i : Fin K, u i) = pE * M by
    rw [hRepaired_def]; dsimp [pE, M]; ring]
  rcases le_or_gt pE 0 with hpE_le | hpE_pos
  · exact (mul_nonpos_of_nonpos_of_nonneg hpE_le hM).trans (integral_nonneg hΦ_nonneg)
  · have hgood := shardCountMeasure_goodShardEvent_ge hsK hn hγ0 hγ1 hq hc0 hc1 hu hg
    have hc_int : ∫ _k in E, M ∂μ = μ.real E * M := by rw [setIntegral_const, smul_eq_mul]
    have hE_int : μ.real E * M ≤ ∫ k in E, Φ k ∂μ := by
      rw [← hc_int]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ E))
        hΦ_int.integrableOn (measurableSet_goodShardEvent n γ c g) hΦ_good
    exact (mul_le_mul_of_nonneg_right hgood hM).trans
      (hE_int.trans (setIntegral_le_integral hΦ_int (Filter.Eventually.of_forall hΦ_nonneg)))

private lemma goodShardEvent_weighted_honestFrac_ge {K s n : ℕ} (hs : 0 < s) (hsK : s ≤ K)
    {γ β q c : ℝ} (hγ0 : 0 < γ) (hγβ : γ + β ≤ 1) (hq : 0 ≤ q)
    (hc0 : 0 < c) (hc1 : c < 1) {u : Fin K → ℝ} (hu : ∀ i, 0 ≤ u i)
    {k : Option (Fin K) → ℕ} (hk : k ∈ goodShardEvent n γ c (f2sDistAlloc K s γ q u))
    {b : Fin K → ℝ} (hb : IsSubAdvAlloc K β b) :
    c * (1 / (1 + q / γ)) * ((s : ℝ) / (K : ℝ)) * γ * (∑ i : Fin K, u i) ≤
      ∑ i : Fin K, u i * honestFrac (shardEmpPower n γ k) b i := by
  let g := f2sDistAlloc K s γ q u
  let g' : Fin K → ℝ := fun i ↦ c * g i
  have hg : IsSubHonestAlloc K γ g := isSubHonestAlloc_f2sDistAlloc hs hsK hγ0 hq hu
  have hg' : IsSubHonestAlloc K γ g' := by
    refine isSubHonestAlloc_iff.mpr ⟨fun i ↦ mul_nonneg hc0.le (hg.nonneg i), ?_⟩
    rw [← Finset.mul_sum]
    exact (mul_le_of_le_one_left (Finset.sum_nonneg fun i _ ↦ hg.nonneg i) hc1.le).trans hg.sum_le
  have hmono : ∑ i : Fin K, u i * honestFrac g' b i ≤
      ∑ i : Fin K, u i * honestFrac (shardEmpPower n γ k) b i := by
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hu i)
    rw [honestFrac_apply, honestFrac_apply]
    exact honestFrac_mono_left (hg'.nonneg i) ((mem_goodShardEvent_iff n γ c g k).mp hk i)
      (hb.nonneg i)
  have hsqrt_sq : (∑ i : Fin K, √(u i * g' i)) ^ 2 = c * (∑ i : Fin K, √(u i * g i)) ^ 2 := by
    have hterm : ∀ i : Fin K, √(u i * g' i) = √c * √(u i * g i) := fun i ↦ by
      dsimp [g']; rw [show u i * (c * g i) = c * (u i * g i) by ring, Real.sqrt_mul hc0.le]
    simp only [hterm, ← Finset.mul_sum, mul_pow, Real.sq_sqrt hc0.le]
  calc
    c * (1 / (1 + q / γ)) * ((s : ℝ) / (K : ℝ)) * γ * (∑ i : Fin K, u i)
      = c * ((1 / (1 + q / γ)) * ((s : ℝ) / (K : ℝ)) * γ * (∑ i : Fin K, u i)) := by ring
    _ ≤ c * (∑ i : Fin K, √(u i * g i)) ^ 2 :=
        mul_le_mul_of_nonneg_left (sq_sum_sqrt_mul_f2sDistAlloc_ge hs hsK hγ0.le hq hu) hc0.le
    _ = (∑ i : Fin K, √(u i * g' i)) ^ 2 := hsqrt_sq.symm
    _ ≤ ∑ i : Fin K, u i * honestFrac g' b i :=
        sum_weighted_honestFrac_ge_sq_of_subAlloc hu hg' hb hγβ
    _ ≤ ∑ i : Fin K, u i * honestFrac (shardEmpPower n γ k) b i := hmono

/-- Uniform-adversary (`⨅`) stochastic strategy space inequality (`dynamicSA.tex:228`,
`proofs.tex:144-152`). -/
theorem stochastic_strategy_space_ineq_iInf {K s n : ℕ} (hs : 0 < s) (hsK : s ≤ K)
    (hn : 0 < n) {γ β q c : ℝ} (hγ0 : 0 < γ) (hβ : 0 ≤ β) (hγβ : γ + β ≤ 1) (hq : 0 ≤ q)
    (hc0 : 0 < c) (hc1 : c < 1) {u : Fin K → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hg : IsSubHonestAlloc K γ (f2sDistAlloc K s γ q u)) :
    hRepaired K s n γ q c * (∑ i : Fin K, u i) ≤
      ∫ k, (⨅ b : {b : Fin K → ℝ // IsSubAdvAlloc K β b},
        ∑ i : Fin K, u i * honestFrac (shardEmpPower n γ k) b.1 i)
        ∂(shardCountMeasure n hγ0 (f2sDistAlloc K s γ q u) hg) := by
  have : Nonempty {b : Fin K → ℝ // IsSubAdvAlloc K β b} :=
    ⟨⟨fun _ ↦ 0, isSubAdvAlloc_iff.mpr ⟨fun _ ↦ le_rfl, by simp [hβ]⟩⟩⟩
  refine integral_ge_hRepaired_of_goodShardEvent hsK hn hγ0 (by linarith) hq hc0 hc1 hu hg
    (fun k ↦ le_ciInf fun b ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hu i) (honestFrac_nonneg (shardEmpPower_nonneg n hγ0.le k i) (b.2.nonneg i)))
    (fun k hk ↦ le_ciInf fun b ↦
      goodShardEvent_weighted_honestFrac_ge hs hsK hγ0 hγβ hq hc0 hc1 hu hk b.2)

/-- Stochastic strategy space inequality (`dynamicSA.tex:228`, `proofs.tex:144-152`): for any
post-realization adversarial response `adv : (Option (Fin K) → ℕ) → (Fin K → ℝ)` satisfying
`∀ k, IsSubAdvAlloc K β (adv k)`, the expected weighted honest fraction under
`shardCountMeasure n hγ0 (f2sDistAlloc K s γ q u) hg` is at least
`hRepaired K s n γ q c * ∑ i, u i`. -/
theorem stochastic_strategy_space_ineq {K s n : ℕ} (hs : 0 < s) (hsK : s ≤ K)
    (hn : 0 < n) {γ β q c : ℝ} (hγ0 : 0 < γ) (hβ : 0 ≤ β) (hγβ : γ + β ≤ 1) (hq : 0 ≤ q)
    (hc0 : 0 < c) (hc1 : c < 1) {u : Fin K → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hg : IsSubHonestAlloc K γ (f2sDistAlloc K s γ q u))
    (adv : (Option (Fin K) → ℕ) → (Fin K → ℝ)) (hadv : ∀ k, IsSubAdvAlloc K β (adv k)) :
    hRepaired K s n γ q c * (∑ i : Fin K, u i) ≤
      ∫ k, (∑ i : Fin K, u i * honestFrac (shardEmpPower n γ k) (adv k) i)
        ∂(shardCountMeasure n hγ0 (f2sDistAlloc K s γ q u) hg) :=
  integral_ge_hRepaired_of_goodShardEvent hsK hn hγ0 (by linarith) hq hc0 hc1 hu hg
    (fun k ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hu i) (honestFrac_nonneg (shardEmpPower_nonneg n hγ0.le k i)
        ((hadv k).nonneg i)))
    (fun k hk ↦ goodShardEvent_weighted_honestFrac_ge hs hsK hγ0 hγβ hq hc0 hc1 hu hk (hadv k))

/-- Repaired exact parameterization of `hRepaired`: setting `q = γ * b / (γ - b)` (`0 ≤ b < γ`)
yields `(1 - s * exp (-n * (b / s) * (-c + c * log c + 1))) * c * (1 - b / γ) * (s / K) * γ`. -/
theorem hRepaired_eq_of_repaired_q (K s n : ℕ) {γ b : ℝ} (hb0 : 0 ≤ b) (hbγ : b < γ)
    (c : ℝ) :
    let q : ℝ := γ * b / (γ - b)
    hRepaired K s n γ q c =
      (1 - (s : ℝ) * Real.exp (-(n : ℝ) * (b / (s : ℝ)) * (-c + c * Real.log c + 1))) *
        c * (1 - b / γ) * ((s : ℝ) / (K : ℝ)) * γ := by
  intro q
  have hγ : 0 < γ := lt_of_le_of_lt hb0 hbγ
  have hsub : 0 < γ - b := sub_pos.mpr hbγ
  have hnorm : 1 / (1 + q / γ) = 1 - b / γ := by dsimp [q]; field_simp [hγ.ne', hsub.ne']; ring
  have hfloor : q / (1 + q / γ) = b := by dsimp [q]; field_simp [hγ.ne', hsub.ne']; ring
  rw [hRepaired_def, hnorm, hfloor]

/-- Under `1 / 2 ≤ γ`, `q = b / (1 - 2 * b)` (`0 < b < 1 / 2`), and positive failure-margin
`0 ≤ 1 - s * exp (-n * (b / s) * (-c + c * log c + 1))`, `hRepaired` dominates the paper's
`1 - 2 * b` expression. -/
theorem hRepaired_ge_of_half_le {K s n : ℕ} (hs : 0 < s) {γ b c : ℝ}
    (hγ : 1 / 2 ≤ γ) (hb0 : 0 < b) (hb_half : b < 1 / 2) (hc0 : 0 < c)
    (hmargin : 0 ≤ 1 - (s : ℝ) * Real.exp (-(n : ℝ) * (b / (s : ℝ)) *
      (-c + c * Real.log c + 1))) :
    let q : ℝ := b / (1 - 2 * b)
    (1 - (s : ℝ) * Real.exp (-(n : ℝ) * (b / (s : ℝ)) * (-c + c * Real.log c + 1))) *
        c * (1 - 2 * b) * ((s : ℝ) / (K : ℝ)) * γ ≤
      hRepaired K s n γ q c := by
  intro q
  have hγ_pos : 0 < γ := by linarith
  have hchar := distAlloc_floor_ge_iff_half_le hs hγ_pos hb0 hb_half
  have hfloor : b / (s : ℝ) ≤ (q / (s : ℝ)) / (1 + q / γ) := hchar.1.mpr hγ
  have hnorm : 1 - 2 * b ≤ 1 / (1 + q / γ) := hchar.2.mpr hγ
  have hsr : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hfloor' : b / (s : ℝ) ≤ (q / (1 + q / γ)) / (s : ℝ) := by
    convert hfloor using 1; dsimp [q]; ring
  have hbeff : b ≤ q / (1 + q / γ) := (div_le_div_iff_of_pos_right hsr).mp hfloor'
  have hrate : 0 ≤ -c + c * Real.log c + 1 := klTerm_nonneg hc0
  have hexp : Real.exp (-(n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) * (-c + c * Real.log c + 1)) ≤
      Real.exp (-(n : ℝ) * (b / (s : ℝ)) * (-c + c * Real.log c + 1)) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : (n : ℝ) * (b / (s : ℝ)) * (-c + c * Real.log c + 1) ≤
        (n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) * (-c + c * Real.log c + 1) := by gcongr
    linarith
  have hprob_le : 1 - (s : ℝ) * Real.exp (-(n : ℝ) * (b / (s : ℝ)) * (-c + c * Real.log c + 1)) ≤
      1 - (s : ℝ) * Real.exp (-(n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) *
        (-c + c * Real.log c + 1)) := by gcongr
  have hprob_nn : 0 ≤ 1 - (s : ℝ) * Real.exp (-(n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) *
      (-c + c * Real.log c + 1)) := hmargin.trans hprob_le
  have h12b : 0 ≤ 1 - 2 * b := by linarith
  rw [hRepaired_def]; gcongr

/-! ### Joint non-vacuity witness -/

/-- Joint non-vacuity witness for the stochastic strategy space inequality and sample-complexity
bound at `(K = 4, s = 2, n = 300, γ = 1 / 2, β = 1 / 2, q = 1 / 2, c = 1 / 2, ε = 1 / 3)`. -/
theorem stochasticProcess_nonempty :
    ∃ (K s n : ℕ) (γ β q c ε : ℝ) (hγ : 0 < γ) (u : Fin K → ℝ)
      (hg : IsSubHonestAlloc K γ (f2sDistAlloc K s γ q u))
      (adv : (Option (Fin K) → ℕ) → (Fin K → ℝ)),
      0 < s ∧ s ≤ K ∧ 0 < n ∧ 0 ≤ β ∧ γ + β = 1 ∧ 0 < q ∧ 0 < c ∧ c < 1 ∧ 0 < ε ∧
      (∀ i, 0 ≤ u i) ∧ (∀ k, IsSubAdvAlloc K β (adv k)) ∧
      0 < hRepaired K s n γ q c ∧
      1 - ε ≤ (shardCountMeasure n hγ (f2sDistAlloc K s γ q u) hg).real
        (goodShardEvent n γ c (f2sDistAlloc K s γ q u)) ∧
      hRepaired K s n γ q c * (∑ i : Fin K, u i) ≤
        ∫ k, (∑ i : Fin K, u i * honestFrac (shardEmpPower n γ k) (adv k) i)
          ∂(shardCountMeasure n hγ (f2sDistAlloc K s γ q u) hg) ∧
      hRepaired K s n γ q c * (∑ i : Fin K, u i) ≤
        ∫ k, (⨅ b : {b : Fin K → ℝ // IsSubAdvAlloc K β b},
          ∑ i : Fin K, u i * honestFrac (shardEmpPower n γ k) b.1 i)
          ∂(shardCountMeasure n hγ (f2sDistAlloc K s γ q u) hg) := by
  let u : Fin 4 → ℝ := ![1 / 2, 1 / 3, 1 / 4, 1 / 8]
  have hu : ∀ i : Fin 4, 0 ≤ u i := fun i ↦ by fin_cases i <;> norm_num [u]
  have hg : IsSubHonestAlloc 4 (1 / 2) (f2sDistAlloc 4 2 (1 / 2) (1 / 2) u) :=
    isSubHonestAlloc_f2sDistAlloc (by decide) (by decide) (by norm_num) (by norm_num) hu
  let adv : (Option (Fin 4) → ℕ) → (Fin 4 → ℝ) := fun _ ↦ uniformAlloc 4 (1 / 2)
  have hadv : ∀ k, IsSubAdvAlloc 4 (1 / 2) (adv k) := fun _ ↦
    (isAdvAlloc_uniformAlloc (by decide) (by norm_num)).isSubAdvAlloc
  have hlog2 : Real.log 2 ≤ 5 / 6 := by
    rw [show (2 : ℝ) = (4 / 3) * (3 / 2) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3),
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  have hlog3 : Real.log 3 ≤ 4 / 3 := by
    rw [show (3 : ℝ) = 2 * (3 / 2) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [hlog2, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  have hrate : 1 / 12 ≤ -(1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.log (1 / 2) + 1 := by
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]; linarith
  have hexp_neg2 : Real.exp (-2 : ℝ) ≤ 1 / 3 := by
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith [Real.add_one_le_exp (2 : ℝ)])
  have hexp_arg : -(300 : ℝ) * (((1 / 2 : ℝ) / (1 + (1 / 2) / (1 / 2))) / (2 : ℝ)) *
      (-(1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.log (1 / 2) + 1) ≤ -2 := by
    rw [show ((1 / 2 : ℝ) / (1 + (1 / 2) / (1 / 2))) / (2 : ℝ) = 1 / 8 by norm_num]; linarith
  have hmargin : 0 < 1 - (2 : ℝ) * Real.exp
      (-(300 : ℝ) * (((1 / 2 : ℝ) / (1 + (1 / 2) / (1 / 2))) / (2 : ℝ)) *
        (-(1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.log (1 / 2) + 1)) := by
    linarith [(Real.exp_le_exp.mpr hexp_arg).trans hexp_neg2]
  have hh_pos : 0 < hRepaired 4 2 300 (1 / 2) (1 / 2) (1 / 2) := by
    rw [hRepaired_def]
    exact mul_pos (mul_pos (mul_pos (mul_pos hmargin (by norm_num)) (by norm_num)) (by norm_num))
      (by norm_num)
  have hsample : (2 : ℝ) * Real.log ((2 : ℝ) / (1 / 3)) /
      ((1 / 2 : ℝ) * ((1 / 2 : ℝ) / (1 + (1 / 2) / (1 / 2))) *
        (-(1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.log (1 / 2) + 1)) ≤ (300 : ℝ) / (1 / 2) := by
    have hlog6 : Real.log ((2 : ℝ) / (1 / 3)) ≤ 13 / 6 := by
      rw [show (2 : ℝ) / (1 / 3) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    have hden_ge : 1 / 96 ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) / (1 + (1 / 2) / (1 / 2))) *
        (-(1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.log (1 / 2) + 1) := by
      rw [show (1 / 2 : ℝ) * ((1 / 2 : ℝ) / (1 + (1 / 2) / (1 / 2))) = 1 / 8 by norm_num]; linarith
    exact (div_le_div₀ (by norm_num : (0 : ℝ) ≤ 2 * (13 / 6)) (by linarith) (by norm_num)
      hden_ge).trans (by norm_num)
  refine ⟨4, 2, 300, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 3, by norm_num, u, hg, adv,
    by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hu, hadv, hh_pos,
    eqn_klogk (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hu hg hsample,
    stochastic_strategy_space_ineq (by decide) (by decide) (by decide) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hu hg adv hadv,
    stochastic_strategy_space_ineq_iInf (by decide) (by decide) (by decide) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hu hg⟩

end Papers.arxiv_2005_09610
