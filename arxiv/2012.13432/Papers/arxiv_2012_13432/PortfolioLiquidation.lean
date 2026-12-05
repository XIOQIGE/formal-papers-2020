module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dimitra C. Antonopoulou, Marina Bitsaki, and Georgia Karali, "The multi-dimensional Stochastic
Stefan Financial Model for a portfolio of assets", arXiv:2012.13432 (v1),
https://arxiv.org/abs/2012.13432v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Portfolio Liquidation Optimization and Strictly Concave Utility Benchmarks

Formalization of the constrained portfolio liquidation model from Section 2.4 of Dimitra C.
Antonopoulou, Marina Bitsaki, and Georgia Karali, *The multi-dimensional Stochastic Stefan
Financial Model for a portfolio of assets* (`arXiv:2012.13432v1`), proved under standard Lean
axioms.

We formalize portfolio market value, post-sale share allocations, liquidated cash consumption,
share-count asset weights, remaining portfolio return rates (including positivity on positive
asset prices), compact convex feasible liquidation strategy sets under a total share-volume cap
`wStar`, existence of globally optimal liquidation strategies for continuous investor utilities,
uniqueness of the optimal post-liquidation `(value, consumption)` pair under strict concavity, and
a concrete two-asset strictly concave logarithmic benchmark exhibiting distinct optimal strategy
vectors that achieve the same unique optimal `(value, consumption)` pair `(20, 20)`.

## Main declarations

* `Papers.arxiv_2012_13432.portfolioValue`,
  `Papers.arxiv_2012_13432.remainingAllocation`,
  `Papers.arxiv_2012_13432.liquidatedConsumption`,
  `Papers.arxiv_2012_13432.portfolioValue_remainingAllocation_add_liquidatedConsumption`:
  pre- and post-liquidation portfolio market value, remaining share allocation, cash consumption,
  and conservation of total wealth.
* `Papers.arxiv_2012_13432.portfolioWeight`,
  `Papers.arxiv_2012_13432.portfolioWeight_mem_Icc`,
  `Papers.arxiv_2012_13432.sum_portfolioWeight_eq_one`,
  `Papers.arxiv_2012_13432.remainingReturnRate`,
  `Papers.arxiv_2012_13432.remainingReturnRate_eq_sum_div`,
  `Papers.arxiv_2012_13432.remainingReturnRate_self_eq_one`,
  `Papers.arxiv_2012_13432.remainingReturnRate_pos`: share-count weights and remaining portfolio
  return rate.
* `Papers.arxiv_2012_13432.feasibleStrategies`,
  `Papers.arxiv_2012_13432.convex_feasibleStrategies`,
  `Papers.arxiv_2012_13432.isCompact_feasibleStrategies`,
  `Papers.arxiv_2012_13432.IsOptimalLiquidationStrategy`: compact convex feasible liquidation
  strategies and global utility-optimality predicate.
* `Papers.arxiv_2012_13432.exists_isOptimalLiquidationStrategy`,
  `Papers.arxiv_2012_13432.eq_value_and_consumption_of_isOptimalLiquidationStrategy`: existence
  of optimal liquidation strategies and uniqueness of the optimal `(value, consumption)` pair
  under strict concavity.
* `Papers.arxiv_2012_13432.logAdditiveUtility`,
  `Papers.arxiv_2012_13432.continuousOn_logAdditiveUtility`,
  `Papers.arxiv_2012_13432.strictConcaveOn_logAdditiveUtility`,
  `Papers.arxiv_2012_13432.exists_isOptimalLiquidationStrategy_twoAsset`,
  `Papers.arxiv_2012_13432.twoAsset_optimal_nonunique_witness`: concrete two-asset strictly
  concave logarithmic utility benchmark.

## Source correspondence

* Section 2.4 , , , , , ,
  , Definition 2.8 ,  (`stefan_abk_forarxiv.tex`,
  lines 796–902): `portfolioValue`, `remainingAllocation`, `liquidatedConsumption`,
  `portfolioValue_remainingAllocation_add_liquidatedConsumption`, `portfolioWeight`,
  `portfolioWeight_mem_Icc`, `sum_portfolioWeight_eq_one`, `remainingReturnRate`,
  `remainingReturnRate_eq_sum_div`, `remainingReturnRate_self_eq_one`, `remainingReturnRate_pos`,
  `feasibleStrategies`, `mem_feasibleStrategies_iff`, `convex_feasibleStrategies`,
  `isCompact_feasibleStrategies`, `IsOptimalLiquidationStrategy`,
  `exists_isOptimalLiquidationStrategy`,
  `eq_value_and_consumption_of_isOptimalLiquidationStrategy`, `logAdditiveUtility`,
  `continuousOn_logAdditiveUtility`, `strictConcaveOn_logAdditiveUtility`,
  `exists_isOptimalLiquidationStrategy_twoAsset`, `twoAsset_optimal_nonunique_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_13432

/-! ### 1. Portfolio Value, Liquidation Fractions, Weights, Return Rate & Utility Maximization -/

/-- Total market value `𝒱 = ∑ j, sⱼ pⱼ` of an `n`-asset portfolio with share vector `s` and asset
price vector `p`. -/
def portfolioValue {n : ℕ} (s p : Fin n → ℝ) : ℝ :=
  ∑ j, s j * p j

/-- Definitional unfolding of `portfolioValue`. -/
theorem portfolioValue_def {n : ℕ} (s p : Fin n → ℝ) :
    portfolioValue s p = ∑ j, s j * p j := by rfl

@[simp, grind =]
theorem portfolioValue_zero_left {n : ℕ} (p : Fin n → ℝ) :
    portfolioValue (0 : Fin n → ℝ) p = 0 := by simp [portfolioValue_def]

@[simp, grind =]
theorem portfolioValue_zero_right {n : ℕ} (s : Fin n → ℝ) :
    portfolioValue s (0 : Fin n → ℝ) = 0 := by simp [portfolioValue_def]

@[simp, grind =]
theorem portfolioValue_add_left {n : ℕ} (s₁ s₂ p : Fin n → ℝ) :
    portfolioValue (s₁ + s₂) p = portfolioValue s₁ p + portfolioValue s₂ p := by
  simp only [portfolioValue_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

@[simp, grind =]
theorem portfolioValue_smul_left {n : ℕ} (c : ℝ) (s p : Fin n → ℝ) :
    portfolioValue (c • s) p = c * portfolioValue s p := by
  simp only [portfolioValue_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Post-liquidation share allocation `sᵢ = (1 - fᵢ) s₀ᵢ` remaining after selling fraction `fᵢ` of
initial asset allocation `s₀ᵢ`. -/
def remainingAllocation {n : ℕ} (s₀ f : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ (1 - f i) * s₀ i

/-- Definitional unfolding of `remainingAllocation`. -/
theorem remainingAllocation_def {n : ℕ} (s₀ f : Fin n → ℝ) :
    remainingAllocation s₀ f = fun i ↦ (1 - f i) * s₀ i := by rfl

@[simp, grind =]
theorem remainingAllocation_apply {n : ℕ} (s₀ f : Fin n → ℝ) (i : Fin n) :
    remainingAllocation s₀ f i = (1 - f i) * s₀ i := by rfl

/-- Coordinate subtraction form `sᵢ = s₀ᵢ - fᵢ s₀ᵢ` of the remaining allocation. -/
theorem remainingAllocation_apply_eq_sub {n : ℕ} (s₀ f : Fin n → ℝ) (i : Fin n) :
    remainingAllocation s₀ f i = s₀ i - f i * s₀ i := by
  rw [remainingAllocation_apply, sub_mul, one_mul]

@[simp, grind =]
theorem remainingAllocation_zero {n : ℕ} (s₀ : Fin n → ℝ) :
    remainingAllocation s₀ 0 = s₀ := by ext i; simp

@[simp, grind =]
theorem remainingAllocation_one {n : ℕ} (s₀ : Fin n → ℝ) :
    remainingAllocation s₀ 1 = 0 := by ext i; simp

/-- `remainingAllocation s₀` preserves affine combinations `a • f₁ + b • f₂` when `a + b = 1`. -/
theorem remainingAllocation_affine_comb {n : ℕ} (s₀ f₁ f₂ : Fin n → ℝ) {a b : ℝ}
    (hab : a + b = 1) :
    remainingAllocation s₀ (a • f₁ + b • f₂) =
      a • remainingAllocation s₀ f₁ + b • remainingAllocation s₀ f₂ := by
  ext i
  simp only [remainingAllocation_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc
    (1 - (a * f₁ i + b * f₂ i)) * s₀ i = (a + b - (a * f₁ i + b * f₂ i)) * s₀ i := by rw [hab]
    _ = a * ((1 - f₁ i) * s₀ i) + b * ((1 - f₂ i) * s₀ i) := by ring

/-- Cash consumption `C = ∑ j, fⱼ s₀ⱼ pⱼ` generated by liquidating fractions `f` of initial
allocations `s₀` at prices `p`. -/
def liquidatedConsumption {n : ℕ} (s₀ f p : Fin n → ℝ) : ℝ :=
  ∑ j, f j * s₀ j * p j

/-- Definitional unfolding of `liquidatedConsumption`. -/
theorem liquidatedConsumption_def {n : ℕ} (s₀ f p : Fin n → ℝ) :
    liquidatedConsumption s₀ f p = ∑ j, f j * s₀ j * p j := by rfl

@[simp, grind =]
theorem liquidatedConsumption_zero {n : ℕ} (s₀ p : Fin n → ℝ) :
    liquidatedConsumption s₀ 0 p = 0 := by simp [liquidatedConsumption_def]

@[simp, grind =]
theorem liquidatedConsumption_one {n : ℕ} (s₀ p : Fin n → ℝ) :
    liquidatedConsumption s₀ 1 p = portfolioValue s₀ p := by
  simp [liquidatedConsumption_def, portfolioValue_def]

@[simp, grind =]
theorem liquidatedConsumption_add {n : ℕ} (s₀ f₁ f₂ p : Fin n → ℝ) :
    liquidatedConsumption s₀ (f₁ + f₂) p =
      liquidatedConsumption s₀ f₁ p + liquidatedConsumption s₀ f₂ p := by
  simp only [liquidatedConsumption_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

@[simp, grind =]
theorem liquidatedConsumption_smul {n : ℕ} (c : ℝ) (s₀ f p : Fin n → ℝ) :
    liquidatedConsumption s₀ (c • f) p = c * liquidatedConsumption s₀ f p := by
  simp only [liquidatedConsumption_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Conservation of total wealth across partial liquidation: remaining portfolio value plus
liquidated cash consumption equals the pre-liquidation value `portfolioValue s₀ p`. -/
theorem portfolioValue_remainingAllocation_add_liquidatedConsumption {n : ℕ}
    (s₀ f p : Fin n → ℝ) :
    portfolioValue (remainingAllocation s₀ f) p + liquidatedConsumption s₀ f p =
      portfolioValue s₀ p := by
  rw [portfolioValue_def, liquidatedConsumption_def, portfolioValue_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [remainingAllocation_apply]
  ring

/-- Share-count portfolio weight `zᵢ = sᵢ / ∑ j, sⱼ` of asset `i`. -/
def portfolioWeight {n : ℕ} (s : Fin n → ℝ) (i : Fin n) : ℝ :=
  s i / ∑ j, s j

/-- Definitional unfolding of `portfolioWeight`. -/
theorem portfolioWeight_def {n : ℕ} (s : Fin n → ℝ) :
    portfolioWeight s = fun i ↦ s i / ∑ j, s j := by rfl

@[simp, grind =]
theorem portfolioWeight_apply {n : ℕ} (s : Fin n → ℝ) (i : Fin n) :
    portfolioWeight s i = s i / ∑ j, s j := by rfl

/-- For nonnegative share allocations `s` with strictly positive total share count `0 < ∑ j, s j`,
every weight `portfolioWeight s i` lies in `[0, 1]`. -/
theorem portfolioWeight_mem_Icc {n : ℕ} {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i)
    (hsum : 0 < ∑ j, s j) (i : Fin n) :
    portfolioWeight s i ∈ Set.Icc 0 1 := by
  rw [portfolioWeight_apply, Set.mem_Icc]
  exact ⟨div_nonneg (hs i) hsum.le,
    (div_le_one hsum).mpr (Finset.single_le_sum (fun j _ ↦ hs j) (Finset.mem_univ i))⟩

/-- Whenever the total share count is strictly positive (`0 < ∑ j, s j`), the asset weights sum to
`1`. -/
theorem sum_portfolioWeight_eq_one {n : ℕ} {s : Fin n → ℝ} (hsum : 0 < ∑ j, s j) :
    ∑ i, portfolioWeight s i = 1 := by
  simp_rw [portfolioWeight_apply, ← Finset.sum_div]
  exact div_self hsum.ne'

/-- Rate of return `ℛ = ∑ i, zᵢ (pᵢ / p₀ᵢ)` of the remaining portfolio after liquidating fractions
`f` of initial allocations `s₀`, relative to initial prices `p₀` and current prices `p`. -/
def remainingReturnRate {n : ℕ} (s₀ f p₀ p : Fin n → ℝ) : ℝ :=
  ∑ i, portfolioWeight (remainingAllocation s₀ f) i * (p i / p₀ i)

/-- Definitional unfolding of `remainingReturnRate`. -/
theorem remainingReturnRate_def {n : ℕ} (s₀ f p₀ p : Fin n → ℝ) :
    remainingReturnRate s₀ f p₀ p =
      ∑ i, portfolioWeight (remainingAllocation s₀ f) i * (p i / p₀ i) := by rfl

/-- Expanded quotient formula for the remaining portfolio return rate `remainingReturnRate`. -/
theorem remainingReturnRate_eq_sum_div {n : ℕ} (s₀ f p₀ p : Fin n → ℝ) :
    remainingReturnRate s₀ f p₀ p =
      ∑ i, ((1 - f i) * s₀ i / ∑ j, (1 - f j) * s₀ j) * (p i / p₀ i) := by
  simp only [remainingReturnRate_def, portfolioWeight_apply, remainingAllocation_apply]

/-- If prices are unchanged (`p = p₀`) with `∀ i, 0 < p₀ i` and strictly positive remaining share
sum, the remaining portfolio return rate equals `1`. -/
theorem remainingReturnRate_self_eq_one {n : ℕ} {s₀ f p₀ : Fin n → ℝ} (hp₀ : ∀ i, 0 < p₀ i)
    (hsum : 0 < ∑ j, remainingAllocation s₀ f j) :
    remainingReturnRate s₀ f p₀ p₀ = 1 := by
  have hdiv : ∀ i, p₀ i / p₀ i = 1 := fun i ↦ div_self (hp₀ i).ne'
  simp_rw [remainingReturnRate_def, hdiv, mul_one]
  exact sum_portfolioWeight_eq_one hsum

/-- When initial allocations are nonnegative, liquidation fractions lie in `[0, 1]`, the remaining
portfolio has strictly positive total share count, and both initial and current asset prices are
strictly positive, the remaining portfolio return rate is strictly positive. -/
theorem remainingReturnRate_pos {n : ℕ} {s₀ f p₀ p : Fin n → ℝ}
    (hs₀ : ∀ i, 0 ≤ s₀ i) (hf : ∀ i, f i ∈ Set.Icc 0 1)
    (hsum : 0 < ∑ j, remainingAllocation s₀ f j)
    (hp₀ : ∀ i, 0 < p₀ i) (hp : ∀ i, 0 < p i) :
    0 < remainingReturnRate s₀ f p₀ p := by
  have hrem_nonneg : ∀ i, 0 ≤ remainingAllocation s₀ f i := fun i ↦ by
    rw [remainingAllocation_apply]
    exact mul_nonneg (sub_nonneg.mpr (hf i).2) (hs₀ i)
  obtain ⟨i₀, -, hi₀⟩ : ∃ i ∈ Finset.univ, 0 < remainingAllocation s₀ f i := by
    by_contra! hle
    have hzero : ∑ j, remainingAllocation s₀ f j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ le_antisymm (hle j hj) (hrem_nonneg j)
    exact hsum.ne' hzero
  rw [remainingReturnRate_def]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · exact mul_nonneg (portfolioWeight_mem_Icc hrem_nonneg hsum i).1
      (div_pos (hp i) (hp₀ i)).le
  · rw [portfolioWeight_apply]
    exact mul_pos (div_pos hi₀ hsum) (div_pos (hp i₀) (hp₀ i₀))

/-- Feasible liquidation strategies `f : Fin n → ℝ` with coordinate fractions `fᵢ ∈ [0, 1]` and
total liquidated share volume `∑ j, s₀ⱼ - ∑ j, sⱼ ≤ wStar`. -/
def feasibleStrategies {n : ℕ} (s₀ : Fin n → ℝ) (wStar : ℝ) : Set (Fin n → ℝ) :=
  {f | (∀ i, f i ∈ Set.Icc 0 1) ∧ ∑ j, s₀ j - ∑ j, remainingAllocation s₀ f j ≤ wStar}

/-- Definitional unfolding of `feasibleStrategies`. -/
theorem feasibleStrategies_def {n : ℕ} (s₀ : Fin n → ℝ) (wStar : ℝ) :
    feasibleStrategies s₀ wStar =
      {f | (∀ i, f i ∈ Set.Icc 0 1) ∧
        ∑ j, s₀ j - ∑ j, remainingAllocation s₀ f j ≤ wStar} := by rfl

/-- Total shares sold `∑ j, s₀ⱼ - ∑ j, remainingAllocation s₀ f j` equals `∑ j, fⱼ s₀ⱼ`. -/
theorem sum_sub_sum_remainingAllocation {n : ℕ} (s₀ f : Fin n → ℝ) :
    ∑ j, s₀ j - ∑ j, remainingAllocation s₀ f j = ∑ j, f j * s₀ j := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [remainingAllocation_apply]
  ring

@[simp, grind =]
theorem mem_feasibleStrategies_iff {n : ℕ} {s₀ : Fin n → ℝ} {wStar : ℝ} {f : Fin n → ℝ} :
    f ∈ feasibleStrategies s₀ wStar ↔
      (∀ i, f i ∈ Set.Icc 0 1) ∧ ∑ j, f j * s₀ j ≤ wStar := by
  rw [feasibleStrategies_def, Set.mem_ofPred_eq, sum_sub_sum_remainingAllocation]

/-- For `0 ≤ wStar`, the zero liquidation vector `f = 0` (no shares sold) is feasible. -/
theorem zero_mem_feasibleStrategies {n : ℕ} (s₀ : Fin n → ℝ) {wStar : ℝ} (hw : 0 ≤ wStar) :
    0 ∈ feasibleStrategies s₀ wStar := by
  rw [mem_feasibleStrategies_iff]
  exact ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simpa using hw⟩

/-- For `0 ≤ wStar`, the feasible strategy set `feasibleStrategies s₀ wStar` is nonempty. -/
theorem feasibleStrategies_nonempty {n : ℕ} (s₀ : Fin n → ℝ) {wStar : ℝ} (hw : 0 ≤ wStar) :
    (feasibleStrategies s₀ wStar).Nonempty :=
  ⟨0, zero_mem_feasibleStrategies s₀ hw⟩

/-- Sharpness of `0 ≤ wStar`: if `∀ i, 0 ≤ s₀ i` and `wStar < 0`, no feasible strategy exists. -/
theorem feasibleStrategies_eq_empty_of_neg {n : ℕ} {s₀ : Fin n → ℝ} (hs₀ : ∀ i, 0 ≤ s₀ i)
    {wStar : ℝ} (hw : wStar < 0) :
    feasibleStrategies s₀ wStar = ∅ := by
  ext f
  simp only [mem_feasibleStrategies_iff, Set.mem_empty_iff_false, iff_false, not_and, not_le]
  exact fun hf ↦ hw.trans_le (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hf j).1 (hs₀ j))

/-- The feasible liquidation strategy set `feasibleStrategies s₀ wStar` is convex in
`Fin n → ℝ`. -/
theorem convex_feasibleStrategies {n : ℕ} (s₀ : Fin n → ℝ) (wStar : ℝ) :
    Convex ℝ (feasibleStrategies s₀ wStar) := by
  intro f₁ hf₁ f₂ hf₂ a b ha hb hab
  rw [mem_feasibleStrategies_iff] at hf₁ hf₂ ⊢
  refine ⟨fun i ↦ convex_Icc (0 : ℝ) 1 (hf₁.1 i) (hf₂.1 i) ha hb hab, ?_⟩
  have hcomb :
      ∑ j, (a • f₁ + b • f₂) j * s₀ j =
        a * (∑ j, f₁ j * s₀ j) + b * (∑ j, f₂ j * s₀ j) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
  rw [hcomb]
  calc
    a * (∑ j, f₁ j * s₀ j) + b * (∑ j, f₂ j * s₀ j) ≤ a * wStar + b * wStar :=
      add_le_add (mul_le_mul_of_nonneg_left hf₁.2 ha) (mul_le_mul_of_nonneg_left hf₂.2 hb)
    _ = (a + b) * wStar := (add_mul a b wStar).symm
    _ = wStar := by rw [hab, one_mul]

/-- The feasible liquidation strategy set `feasibleStrategies s₀ wStar` is compact in
`Fin n → ℝ`. -/
theorem isCompact_feasibleStrategies {n : ℕ} (s₀ : Fin n → ℝ) (wStar : ℝ) :
    IsCompact (feasibleStrategies s₀ wStar) := by
  have hEq :
      feasibleStrategies s₀ wStar =
        (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) ∩
          {f : Fin n → ℝ | ∑ j, f j * s₀ j ≤ wStar} := by
    ext f
    simp only [mem_feasibleStrategies_iff, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_ofPred_eq]
  rw [hEq]
  have hcube : IsCompact (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcont : Continuous fun f : Fin n → ℝ ↦ ∑ j, f j * s₀ j := by fun_prop
  exact hcube.inter_right (isClosed_Iic.preimage hcont)

/-- Global optimality predicate for the constrained utility-maximization problem over
`feasibleStrategies s₀ wStar`. -/
def IsOptimalLiquidationStrategy {n : ℕ} (U : ℝ × ℝ → ℝ) (s₀ p : Fin n → ℝ) (wStar : ℝ)
    (f : Fin n → ℝ) : Prop :=
  f ∈ feasibleStrategies s₀ wStar ∧
    ∀ g ∈ feasibleStrategies s₀ wStar,
      U (portfolioValue (remainingAllocation s₀ g) p, liquidatedConsumption s₀ g p) ≤
        U (portfolioValue (remainingAllocation s₀ f) p, liquidatedConsumption s₀ f p)

/-- Definitional unfolding of `IsOptimalLiquidationStrategy`. -/
theorem isOptimalLiquidationStrategy_def {n : ℕ} (U : ℝ × ℝ → ℝ) (s₀ p : Fin n → ℝ) (wStar : ℝ)
    (f : Fin n → ℝ) :
    IsOptimalLiquidationStrategy U s₀ p wStar f ↔
      f ∈ feasibleStrategies s₀ wStar ∧
        ∀ g ∈ feasibleStrategies s₀ wStar,
          U (portfolioValue (remainingAllocation s₀ g) p, liquidatedConsumption s₀ g p) ≤
            U (portfolioValue (remainingAllocation s₀ f) p, liquidatedConsumption s₀ f p) := by rfl

@[simp, grind =]
theorem isOptimalLiquidationStrategy_iff {n : ℕ} {U : ℝ × ℝ → ℝ} {s₀ p : Fin n → ℝ} {wStar : ℝ}
    {f : Fin n → ℝ} :
    IsOptimalLiquidationStrategy U s₀ p wStar f ↔
      f ∈ feasibleStrategies s₀ wStar ∧
        ∀ g ∈ feasibleStrategies s₀ wStar,
          U (portfolioValue (remainingAllocation s₀ g) p, liquidatedConsumption s₀ g p) ≤
            U (portfolioValue (remainingAllocation s₀ f) p, liquidatedConsumption s₀ f p) := by rfl

/-- Continuity of the affine `(value, consumption)` evaluation map
`g ↦ (portfolioValue (remainingAllocation s₀ g) p, liquidatedConsumption s₀ g p)`. -/
private lemma continuous_valueConsumptionMap {n : ℕ} (s₀ p : Fin n → ℝ) :
    Continuous fun g : Fin n → ℝ ↦
      (portfolioValue (remainingAllocation s₀ g) p, liquidatedConsumption s₀ g p) := by
  simp only [portfolioValue_def, remainingAllocation_apply, liquidatedConsumption_def]
  fun_prop

/-- Existence of an optimal liquidation strategy: whenever `0 ≤ wStar` and the utility `U` is
continuous on the feasible `(value, consumption)` image, there exists a strategy `f` maximizing
`U` over `feasibleStrategies s₀ wStar`. -/
theorem exists_isOptimalLiquidationStrategy {n : ℕ} {U : ℝ × ℝ → ℝ} (s₀ p : Fin n → ℝ)
    {wStar : ℝ} (hw : 0 ≤ wStar)
    (hU :
      ContinuousOn U
        ((fun g ↦ (portfolioValue (remainingAllocation s₀ g) p, liquidatedConsumption s₀ g p)) ''
          feasibleStrategies s₀ wStar)) :
    ∃ f, IsOptimalLiquidationStrategy U s₀ p wStar f := by
  let Φ : (Fin n → ℝ) → ℝ × ℝ := fun g ↦
    (portfolioValue (remainingAllocation s₀ g) p, liquidatedConsumption s₀ g p)
  have hcomp : ContinuousOn (U ∘ Φ) (feasibleStrategies s₀ wStar) :=
    hU.comp (continuous_valueConsumptionMap s₀ p).continuousOn
      (Set.mapsTo_image Φ (feasibleStrategies s₀ wStar))
  obtain ⟨f, hfmem, hfmax⟩ :=
    (isCompact_feasibleStrategies s₀ wStar).exists_isMaxOn
      (feasibleStrategies_nonempty s₀ hw) hcomp
  exact ⟨f, hfmem, fun g hg ↦ hfmax hg⟩

/-- Uniqueness of the optimal `(value, consumption)` pair under strict concavity: if `U` is
strictly concave on a convex domain `S ⊆ ℝ × ℝ` containing all feasible `(value, consumption)`
pairs, then any two optimal liquidation strategies `f₁` and `f₂` induce the exact same remaining
portfolio value and liquidated consumption. -/
theorem eq_value_and_consumption_of_isOptimalLiquidationStrategy {n : ℕ} {U : ℝ × ℝ → ℝ}
    {S : Set (ℝ × ℝ)} {s₀ p : Fin n → ℝ} {wStar : ℝ} {f₁ f₂ : Fin n → ℝ}
    (hU : StrictConcaveOn ℝ S U)
    (hmaps :
      ∀ g ∈ feasibleStrategies s₀ wStar,
        (portfolioValue (remainingAllocation s₀ g) p, liquidatedConsumption s₀ g p) ∈ S)
    (hf₁ : IsOptimalLiquidationStrategy U s₀ p wStar f₁)
    (hf₂ : IsOptimalLiquidationStrategy U s₀ p wStar f₂) :
    portfolioValue (remainingAllocation s₀ f₁) p = portfolioValue (remainingAllocation s₀ f₂) p ∧
      liquidatedConsumption s₀ f₁ p = liquidatedConsumption s₀ f₂ p := by
  let Φ : (Fin n → ℝ) → ℝ × ℝ := fun g ↦
    (portfolioValue (remainingAllocation s₀ g) p, liquidatedConsumption s₀ g p)
  have hΦ_aff : ∀ g₁ g₂ : Fin n → ℝ, ∀ {a b : ℝ}, a + b = 1 →
      Φ (a • g₁ + b • g₂) = a • Φ g₁ + b • Φ g₂ := by
    intro g₁ g₂ a b hab
    ext
    · dsimp only [Φ, Prod.smul_fst, Prod.fst_add, smul_eq_mul]
      rw [remainingAllocation_affine_comb s₀ g₁ g₂ hab, portfolioValue_add_left,
        portfolioValue_smul_left, portfolioValue_smul_left]
    · dsimp only [Φ, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      rw [liquidatedConsumption_add, liquidatedConsumption_smul, liquidatedConsumption_smul]
  let T : Set (ℝ × ℝ) := Φ '' feasibleStrategies s₀ wStar
  have hTS : T ⊆ S := fun _ ⟨g, hg, hEq⟩ ↦ hEq ▸ hmaps g hg
  have hTconv : Convex ℝ T := by
    rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩ a b ha hb hab
    exact ⟨a • g₁ + b • g₂, convex_feasibleStrategies s₀ wStar hg₁ hg₂ ha hb hab, hΦ_aff g₁ g₂ hab⟩
  have hUT : StrictConcaveOn ℝ T U := hU.subset hTS hTconv
  have hmax₁ : IsMaxOn U T (Φ f₁) := fun _ ⟨g, hg, hEq⟩ ↦ hEq ▸ hf₁.2 g hg
  have hmax₂ : IsMaxOn U T (Φ f₂) := fun _ ⟨g, hg, hEq⟩ ↦ hEq ▸ hf₂.2 g hg
  exact Prod.ext_iff.mp (hUT.eq_of_isMaxOn hmax₁ hmax₂ ⟨f₁, hf₁.1, rfl⟩ ⟨f₂, hf₂.1, rfl⟩)

/-! ### 2. Concrete 2-Asset Strictly Concave Logarithmic Benchmark -/

/-- Separable logarithmic investor utility `U(v, c) = log(1 + v) + log(1 + c)` on nonnegative
`(value, consumption)` pairs. -/
def logAdditiveUtility (q : ℝ × ℝ) : ℝ :=
  Real.log (1 + q.1) + Real.log (1 + q.2)

/-- Definitional unfolding of `logAdditiveUtility`. -/
theorem logAdditiveUtility_def (q : ℝ × ℝ) :
    logAdditiveUtility q = Real.log (1 + q.1) + Real.log (1 + q.2) := by rfl

@[simp, grind =]
theorem logAdditiveUtility_apply (v c : ℝ) :
    logAdditiveUtility (v, c) = Real.log (1 + v) + Real.log (1 + c) := by rfl

/-- `logAdditiveUtility` is continuous on `{q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}`. -/
theorem continuousOn_logAdditiveUtility :
    ContinuousOn logAdditiveUtility {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} := by
  refine ContinuousOn.add ?_ ?_
  · exact Real.continuousOn_log.comp (continuous_const.add continuous_fst).continuousOn
      fun q hq ↦ ne_of_gt (by linarith [hq.1])
  · exact Real.continuousOn_log.comp (continuous_const.add continuous_snd).continuousOn
      fun q hq ↦ ne_of_gt (by linarith [hq.2])

/-- `logAdditiveUtility (v, c) = log(1 + v) + log(1 + c)` is strictly concave on the nonnegative
quadrant `{q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}`. -/
theorem strictConcaveOn_logAdditiveUtility :
    StrictConcaveOn ℝ {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} logAdditiveUtility := by
  have hconvS : Convex ℝ {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} := by
    rintro ⟨x₁, y₁⟩ hx ⟨x₂, y₂⟩ hy a b ha hb _
    exact ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)⟩
  refine ⟨hconvS, ?_⟩
  rintro ⟨x₁, y₁⟩ hx ⟨x₂, y₂⟩ hy hne a b ha hb hab
  have hx₁ : 1 + x₁ ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith [hx.1])
  have hx₂ : 1 + x₂ ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith [hy.1])
  have hy₁ : 1 + y₁ ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith [hx.2])
  have hy₂ : 1 + y₂ ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith [hy.2])
  have hcomb_x : 1 + (a * x₁ + b * x₂) = a • (1 + x₁) + b • (1 + x₂) := by
    simp only [smul_eq_mul]; linarith
  have hcomb_y : 1 + (a * y₁ + b * y₂) = a • (1 + y₁) + b • (1 + y₂) := by
    simp only [smul_eq_mul]; linarith
  have hle_x :
      a * Real.log (1 + x₁) + b * Real.log (1 + x₂) ≤ Real.log (1 + (a * x₁ + b * x₂)) := by
    rw [hcomb_x]; exact strictConcaveOn_log_Ioi.concaveOn.2 hx₁ hx₂ ha.le hb.le hab
  have hle_y :
      a * Real.log (1 + y₁) + b * Real.log (1 + y₂) ≤ Real.log (1 + (a * y₁ + b * y₂)) := by
    rw [hcomb_y]; exact strictConcaveOn_log_Ioi.concaveOn.2 hy₁ hy₂ ha.le hb.le hab
  have hxy_ne : x₁ ≠ x₂ ∨ y₁ ≠ y₂ := by
    by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
  change
    a * (Real.log (1 + x₁) + Real.log (1 + y₁)) +
        b * (Real.log (1 + x₂) + Real.log (1 + y₂)) <
      Real.log (1 + (a * x₁ + b * x₂)) + Real.log (1 + (a * y₁ + b * y₂))
  have hsplit :
      a * (Real.log (1 + x₁) + Real.log (1 + y₁)) +
          b * (Real.log (1 + x₂) + Real.log (1 + y₂)) =
        (a * Real.log (1 + x₁) + b * Real.log (1 + x₂)) +
          (a * Real.log (1 + y₁) + b * Real.log (1 + y₂)) := by ring
  rw [hsplit]
  rcases hxy_ne with hne_x | hne_y
  · have hlt_x :
        a * Real.log (1 + x₁) + b * Real.log (1 + x₂) < Real.log (1 + (a * x₁ + b * x₂)) := by
      rw [hcomb_x]
      exact strictConcaveOn_log_Ioi.2 hx₁ hx₂ (fun h ↦ hne_x (add_left_cancel h)) ha hb hab
    exact add_lt_add_of_lt_of_le hlt_x hle_y
  · have hlt_y :
        a * Real.log (1 + y₁) + b * Real.log (1 + y₂) < Real.log (1 + (a * y₁ + b * y₂)) := by
      rw [hcomb_y]
      exact strictConcaveOn_log_Ioi.2 hy₁ hy₂ (fun h ↦ hne_y (add_left_cancel h)) ha hb hab
    exact add_lt_add_of_le_of_lt hle_x hlt_y

/-- Existence of an optimal liquidation strategy on the non-degenerate 2-asset benchmark portfolio
`s₀ = ![10, 10]`, `p = ![2, 2]`, `wStar = 10` for `logAdditiveUtility`. -/
theorem exists_isOptimalLiquidationStrategy_twoAsset :
    ∃ f : Fin 2 → ℝ, IsOptimalLiquidationStrategy logAdditiveUtility ![10, 10] ![2, 2] 10 f := by
  refine exists_isOptimalLiquidationStrategy ![10, 10] ![2, 2] (by norm_num) ?_
  refine continuousOn_logAdditiveUtility.mono ?_
  rintro _ ⟨g, hg, rfl⟩
  rw [mem_feasibleStrategies_iff] at hg
  have hg0 : 0 ≤ g 0 ∧ g 0 ≤ 1 := hg.1 0
  have hg1 : 0 ≤ g 1 ∧ g 1 ≤ 1 := hg.1 1
  simp only [portfolioValue_def, remainingAllocation_apply, liquidatedConsumption_def,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_ofPred_eq]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Any feasible strategy achieving `f 0 + f 1 = 1` on the 2-asset benchmark `s₀ = ![10, 10]`,
`p = ![2, 2]`, `wStar = 10` is globally optimal for `logAdditiveUtility` with `(V*, C*) = (20, 20)`.
-/
private lemma isOptimal_twoAsset_of_sum_eq_one {f : Fin 2 → ℝ}
    (hf0 : f 0 ∈ Set.Icc (0 : ℝ) 1) (hf1 : f 1 ∈ Set.Icc (0 : ℝ) 1) (hsum : f 0 + f 1 = 1) :
    IsOptimalLiquidationStrategy logAdditiveUtility ![10, 10] ![2, 2] 10 f ∧
      portfolioValue (remainingAllocation ![10, 10] f) ![2, 2] = 20 ∧
      liquidatedConsumption ![10, 10] f ![2, 2] = 20 := by
  have hVf : portfolioValue (remainingAllocation ![10, 10] f) ![2, 2] = 20 := by
    simp only [portfolioValue_def, remainingAllocation_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  have hCf : liquidatedConsumption ![10, 10] f ![2, 2] = 20 := by
    simp only [liquidatedConsumption_def, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]; linarith
  have hmem : f ∈ feasibleStrategies ![10, 10] 10 := by
    rw [mem_feasibleStrategies_iff]
    refine ⟨fun i ↦ by fin_cases i <;> assumption, ?_⟩
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  refine ⟨⟨hmem, fun g hg ↦ ?_⟩, hVf, hCf⟩
  rw [mem_feasibleStrategies_iff] at hg
  have hg0 : 0 ≤ g 0 ∧ g 0 ≤ 1 := hg.1 0
  have hg1 : 0 ≤ g 1 ∧ g 1 ≤ 1 := hg.1 1
  have hcap : g 0 * 10 + g 1 * 10 ≤ 10 := by
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hg.2
  set Cg := liquidatedConsumption ![10, 10] g ![2, 2]
  set Vg := portfolioValue (remainingAllocation ![10, 10] g) ![2, 2]
  have hCg_eq : Cg = 20 * (g 0 + g 1) := by
    simp only [Cg, liquidatedConsumption_def, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  have hVC : Vg + Cg = 40 := by
    have hcons := portfolioValue_remainingAllocation_add_liquidatedConsumption ![10, 10] g ![2, 2]
    have htot : portfolioValue ![10, 10] ![2, 2] = 40 := by
      simp only [portfolioValue_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    linarith
  have hVg_pos : 0 < 1 + Vg := by nlinarith
  have hCg_pos : 0 < 1 + Cg := by nlinarith
  rw [hVf, hCf, logAdditiveUtility_apply, logAdditiveUtility_apply,
    ← Real.log_mul hVg_pos.ne' hCg_pos.ne', ← Real.log_mul (by norm_num) (by norm_num)]
  refine Real.log_le_log (mul_pos hVg_pos hCg_pos) ?_
  have hsq : (1 + Vg) * (1 + Cg) = (1 + 20) * (1 + 20) - (20 - Cg) ^ 2 := by
    have hVg_sub : Vg = 40 - Cg := by linarith
    rw [hVg_sub]; ring
  nlinarith [sq_nonneg (20 - Cg)]

/-- Concrete 2-asset benchmark demonstrating non-uniqueness of the optimal strategy vector `f`
alongside uniqueness of the optimal `(value, consumption)` pair: on `s₀ = ![10, 10]`,
`p = ![2, 2]`, `wStar = 10`, the distinct strategies `![1, 0]` and `![0, 1]` are both optimal for
the strictly concave utility `logAdditiveUtility` and both achieve the unique optimal pair
`(V*, C*) = (20, 20)`. -/
theorem twoAsset_optimal_nonunique_witness :
    (![(1 : ℝ), 0] : Fin 2 → ℝ) ≠ ![0, 1] ∧
      IsOptimalLiquidationStrategy logAdditiveUtility ![10, 10] ![2, 2] 10 ![1, 0] ∧
      IsOptimalLiquidationStrategy logAdditiveUtility ![10, 10] ![2, 2] 10 ![0, 1] ∧
      portfolioValue (remainingAllocation ![10, 10] ![1, 0]) ![2, 2] = 20 ∧
      liquidatedConsumption ![10, 10] ![1, 0] ![2, 2] = 20 ∧
      portfolioValue (remainingAllocation ![10, 10] ![0, 1]) ![2, 2] = 20 ∧
      liquidatedConsumption ![10, 10] ![0, 1] ![2, 2] = 20 := by
  have hne : (![(1 : ℝ), 0] : Fin 2 → ℝ) ≠ ![0, 1] := fun h ↦ by
    have h0 := congrFun h 0; norm_num at h0
  obtain ⟨hopt1, hV1, hC1⟩ :=
    isOptimal_twoAsset_of_sum_eq_one (f := ![1, 0]) (by simp) (by simp) (by norm_num)
  obtain ⟨hopt2, hV2, hC2⟩ :=
    isOptimal_twoAsset_of_sum_eq_one (f := ![0, 1]) (by simp) (by simp) (by norm_num)
  exact ⟨hne, hopt1, hopt2, hV1, hC1, hV2, hC2⟩

end Papers.arxiv_2012_13432

end
