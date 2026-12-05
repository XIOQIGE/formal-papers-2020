module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Gaitonde, Eva Tardos, "Virtues of
   Patience in Strategic Queuing Systems", arXiv:2011.10205 (v1),
   https://arxiv.org/abs/2011.10205. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import PaperLib.Optimization.GameTheory.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Foundational Game, Set-Function, and Algorithmic Partition Definitions

This module formalizes the foundational objects, mediant inequalities, queuing system feasibility
conditions, priority-discounted expected packet clearance set functions, recursive bottleneck
partition algorithms, deterministic asymptotic aging rate functions, Nash equilibrium predicates,
and Price of Anarchy definitions for strategic patient queuing systems under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_10205.fracSum`, `Papers.arxiv_2011_10205.inf_div_le_sum_div_sum`,
  `Papers.arxiv_2011_10205.sum_div_sum_le_sup_div`, `Papers.arxiv_2011_10205.dans_ineq_eq_iff`:
  fractional sum (mediant) operation and sharp finite mediant bounds with equality characterization.
* `Papers.arxiv_2011_10205.StrategyProfile`, `Papers.arxiv_2011_10205.IsValidSystemParams`,
  `Papers.arxiv_2011_10205.IsCentrallyFeasible`: queue randomization profiles over the standard
  simplex, ordered arrival/service parameter regimes, and strict prefix majorization.
* `Papers.arxiv_2011_10205.arrivalSum`, `Papers.arxiv_2011_10205.discountedService`,
  `Papers.arxiv_2011_10205.expectedCleared`, `Papers.arxiv_2011_10205.clearRatio`: modular
  arrival sum, priority-discounted service rates, expected packets cleared, and clearance ratio.
* `Papers.arxiv_2011_10205.minClearRatio`, `Papers.arxiv_2011_10205.IsRatioMinimizer`,
  `Papers.arxiv_2011_10205.minimizerFamily`, `Papers.arxiv_2011_10205.nextBottleneckSet`:
  minimum clearance ratio and canonical union of ratio-minimizing subsets.
* `Papers.arxiv_2011_10205.fullBottleneckPartition`, `Papers.arxiv_2011_10205.fullGroups`,
  `Papers.arxiv_2011_10205.algPartition`, `Papers.arxiv_2011_10205.algGroups`,
  `Papers.arxiv_2011_10205.patientRate`: untruncated and truncated recursive bottleneck
  partitions and the deterministic queue aging rate function.
* `Papers.arxiv_2011_10205.IsPatientRateNash`, `Papers.arxiv_2011_10205.scaledArrival`,
  `Papers.arxiv_2011_10205.instanceUnstableScales`, `Papers.arxiv_2011_10205.instancePoA`,
  `Papers.arxiv_2011_10205.globalUnstableScales`, `Papers.arxiv_2011_10205.patientQueuingPoA`:
  Nash equilibrium condition, scaled arrival regimes, and instance/global Price of Anarchy.

## Source correspondence

* Preliminaries (`arXiv:2011.10205v1`, Fact 2.1): `fracSum`,
  `inf_div_le_sum_div_sum`, `sum_div_sum_le_sup_div`, `dans_ineq_eq_iff`.
* Queuing model & central feasibility (Section 2.1, Eq. (1)):
  `StrategyProfile`, `IsValidSystemParams`, `serverPrefixSum`, `arrivalPrefixSum`,
  `IsCentrallyFeasible`.
* Patient queuing game & Price of Anarchy (Section 2.2): `IsPatientRateNash`,
  `scaledArrival`, `instanceUnstableScales`, `instancePoA`, `globalUnstableScales`,
  `patientQueuingPoA`.
* Algorithmic rate construction & recurrence (Section 3.1,
  Eq. (2), Fact 3.1, Appendix B): `arrivalSum`,
  `discountedService`, `expectedCleared`, `clearRatio`, `minClearRatio`, `IsRatioMinimizer`,
  `minimizerFamily`, `nextBottleneckSet`, `fullBottleneckPartition`, `fullGroups`, `algPartition`,
  `algGroups`, `prefixUnion`, `groupClearRatio`, `groupRate`, `partitionRate`, `algRate`,
  `patientRate`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2011_10205

/-! ### Fractional sum (mediant) and finite mediant inequalities -/

/-- The fractional sum (mediant) `(p.1 + q.1) / (p.2 + q.2)` of two real numerator-denominator
pairs. -/
noncomputable def fracSum (p q : ℝ × ℝ) : ℝ := (p.1 + q.1) / (p.2 + q.2)

theorem fracSum_def : fracSum = fun p q ↦ (p.1 + q.1) / (p.2 + q.2) := by rfl

@[simp] theorem fracSum_apply (p q : ℝ × ℝ) : fracSum p q = (p.1 + q.1) / (p.2 + q.2) := by rfl

theorem fracSum_mk (a b c d : ℝ) : fracSum (a, b) (c, d) = (a + c) / (b + d) := by rfl

/-- Over any nonempty finite set with strictly positive denominators, the minimum individual ratio
is at most the ratio of the sums. -/
theorem inf_div_le_sum_div_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {a b : ι → ℝ}
    (hb : ∀ i ∈ s, 0 < b i) :
    s.inf' hs (fun i ↦ a i / b i) ≤ (∑ i ∈ s, a i) / (∑ i ∈ s, b i) := by
  rw [le_div_iff₀ (Finset.sum_pos hb hs), Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi ↦ (le_div_iff₀ (hb i hi)).mp (Finset.inf'_le _ hi)

/-- Over any nonempty finite set with strictly positive denominators, the ratio of the sums is at
most the maximum individual ratio. -/
theorem sum_div_sum_le_sup_div {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {a b : ι → ℝ}
    (hb : ∀ i ∈ s, 0 < b i) :
    (∑ i ∈ s, a i) / (∑ i ∈ s, b i) ≤ s.sup' hs (fun i ↦ a i / b i) := by
  rw [div_le_iff₀ (Finset.sum_pos hb hs), Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi ↦
    (div_le_iff₀ (hb i hi)).mp (Finset.le_sup' (fun j ↦ a j / b j) hi)

/-- Equality between the minimum individual ratio and the ratio of sums holds if and only if all
individual ratios on the finite set coincide. -/
theorem inf_div_eq_sum_div_sum_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {a b : ι → ℝ}
    (hb : ∀ i ∈ s, 0 < b i) :
    s.inf' hs (fun i ↦ a i / b i) = (∑ i ∈ s, a i) / (∑ i ∈ s, b i) ↔
      ∀ i ∈ s, ∀ j ∈ s, a i / b i = a j / b j := by
  set m := s.inf' hs (fun i ↦ a i / b i)
  have hsum_pos : 0 < ∑ i ∈ s, b i := Finset.sum_pos hb hs
  constructor
  · intro heq
    have hsum_eq : ∑ i ∈ s, (a i - m * b i) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, heq, div_mul_cancel₀ _ hsum_pos.ne', sub_self]
    have hterm_nonneg : ∀ i ∈ s, 0 ≤ a i - m * b i := fun i hi ↦ by
      linarith [(le_div_iff₀ (hb i hi)).mp (Finset.inf'_le (fun j ↦ a j / b j) hi)]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_eq
    intro i hi j hj
    have hi_eq : a i / b i = m := (div_eq_iff (hb i hi).ne').mpr (by linarith [hzero i hi])
    have hj_eq : a j / b j = m := (div_eq_iff (hb j hj).ne').mpr (by linarith [hzero j hj])
    exact hi_eq.trans hj_eq.symm
  · intro hall
    have ⟨i₀, hi₀⟩ := hs
    have hm_eq : m = a i₀ / b i₀ :=
      le_antisymm (Finset.inf'_le _ hi₀)
        ((Finset.le_inf'_iff hs (fun j ↦ a j / b j)).mpr fun j hj ↦ (hall i₀ hi₀ j hj).le)
    have hnum : ∑ i ∈ s, a i = (a i₀ / b i₀) * ∑ i ∈ s, b i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← hall i hi i₀ hi₀, div_mul_cancel₀ _ (hb i hi).ne']
    rw [hm_eq, hnum, mul_div_cancel_right₀ _ hsum_pos.ne']

/-- Equality between the ratio of sums and the maximum individual ratio holds if and only if all
individual ratios on the finite set coincide. -/
theorem sum_div_sum_eq_sup_div_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {a b : ι → ℝ}
    (hb : ∀ i ∈ s, 0 < b i) :
    (∑ i ∈ s, a i) / (∑ i ∈ s, b i) = s.sup' hs (fun i ↦ a i / b i) ↔
      ∀ i ∈ s, ∀ j ∈ s, a i / b i = a j / b j := by
  set M := s.sup' hs (fun i ↦ a i / b i)
  have hsum_pos : 0 < ∑ i ∈ s, b i := Finset.sum_pos hb hs
  constructor
  · intro heq
    have hsum_eq : ∑ i ∈ s, (M * b i - a i) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← heq, div_mul_cancel₀ _ hsum_pos.ne', sub_self]
    have hterm_nonneg : ∀ i ∈ s, 0 ≤ M * b i - a i := fun i hi ↦ by
      linarith [(div_le_iff₀ (hb i hi)).mp (Finset.le_sup' (fun j ↦ a j / b j) hi)]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_eq
    intro i hi j hj
    have hi_eq : a i / b i = M := (div_eq_iff (hb i hi).ne').mpr (by linarith [hzero i hi])
    have hj_eq : a j / b j = M := (div_eq_iff (hb j hj).ne').mpr (by linarith [hzero j hj])
    exact hi_eq.trans hj_eq.symm
  · intro hall
    have ⟨i₀, hi₀⟩ := hs
    have hM_eq : M = a i₀ / b i₀ :=
      le_antisymm
        ((Finset.sup'_le_iff hs (fun j ↦ a j / b j)).mpr fun j hj ↦ (hall j hj i₀ hi₀).le)
        (Finset.le_sup' (fun j ↦ a j / b j) hi₀)
    have hnum : ∑ i ∈ s, a i = (a i₀ / b i₀) * ∑ i ∈ s, b i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← hall i hi i₀ hi₀, div_mul_cancel₀ _ (hb i hi).ne']
    rw [hM_eq, hnum, mul_div_cancel_right₀ _ hsum_pos.ne']

/-- Tightness equivalence for the finite mediant inequality: the lower bound is tight if and only if
the upper bound is tight. -/
theorem dans_ineq_eq_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {a b : ι → ℝ}
    (hb : ∀ i ∈ s, 0 < b i) :
    s.inf' hs (fun i ↦ a i / b i) = (∑ i ∈ s, a i) / (∑ i ∈ s, b i) ↔
      (∑ i ∈ s, a i) / (∑ i ∈ s, b i) = s.sup' hs (fun i ↦ a i / b i) :=
  (inf_div_eq_sum_div_sum_iff hs hb).trans (sum_div_sum_eq_sup_div_iff hs hb).symm

/-- Two-term mediant lower bound for positive denominators. -/
theorem min_div_le_mediant {a₁ a₂ b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    min (a₁ / b₁) (a₂ / b₂) ≤ (a₁ + a₂) / (b₁ + b₂) := by
  rw [le_div_iff₀ (add_pos hb₁ hb₂)]
  linarith [(le_div_iff₀ hb₁).mp (min_le_left (a₁ / b₁) (a₂ / b₂)),
    (le_div_iff₀ hb₂).mp (min_le_right (a₁ / b₁) (a₂ / b₂))]

/-- Two-term mediant upper bound for positive denominators. -/
theorem mediant_le_max_div {a₁ a₂ b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    (a₁ + a₂) / (b₁ + b₂) ≤ max (a₁ / b₁) (a₂ / b₂) := by
  rw [div_le_iff₀ (add_pos hb₁ hb₂)]
  linarith [(div_le_iff₀ hb₁).mp (le_max_left (a₁ / b₁) (a₂ / b₂)),
    (div_le_iff₀ hb₂).mp (le_max_right (a₁ / b₁) (a₂ / b₂))]

/-- The mediant of two fractions with positive denominators equals the first fraction if and only
if the two fractions are equal. -/
theorem mediant_eq_left_iff {a₁ a₂ b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    (a₁ + a₂) / (b₁ + b₂) = a₁ / b₁ ↔ a₂ / b₂ = a₁ / b₁ := by
  rw [div_eq_div_iff (add_pos hb₁ hb₂).ne' hb₁.ne', div_eq_div_iff hb₂.ne' hb₁.ne']
  constructor <;> intro h <;> linarith

/-- The mediant of two fractions with positive denominators equals the second fraction if and only
if the two fractions are equal. -/
theorem mediant_eq_right_iff {a₁ a₂ b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    (a₁ + a₂) / (b₁ + b₂) = a₂ / b₂ ↔ a₁ / b₁ = a₂ / b₂ := by
  rw [div_eq_div_iff (add_pos hb₁ hb₂).ne' hb₂.ne', div_eq_div_iff hb₁.ne' hb₂.ne']
  constructor <;> intro h <;> linarith

/-- The first fraction is strictly less than the mediant if and only if it is strictly less than
the second fraction. -/
theorem lt_mediant_iff {a₁ a₂ b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    a₁ / b₁ < (a₁ + a₂) / (b₁ + b₂) ↔ a₁ / b₁ < a₂ / b₂ := by
  rw [div_lt_div_iff₀ hb₁ (add_pos hb₁ hb₂), div_lt_div_iff₀ hb₁ hb₂]
  constructor <;> intro h <;> linarith

/-- The mediant is strictly less than the second fraction if and only if the first fraction is
strictly less than the second fraction. -/
theorem mediant_lt_iff {a₁ a₂ b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    (a₁ + a₂) / (b₁ + b₂) < a₂ / b₂ ↔ a₁ / b₁ < a₂ / b₂ := by
  rw [div_lt_div_iff₀ (add_pos hb₁ hb₂) hb₂, div_lt_div_iff₀ hb₁ hb₂]
  constructor <;> intro h <;> linarith

theorem le_mediant_iff {a₁ a₂ b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    a₁ / b₁ ≤ (a₁ + a₂) / (b₁ + b₂) ↔ a₁ / b₁ ≤ a₂ / b₂ := by
  rw [div_le_div_iff₀ hb₁ (add_pos hb₁ hb₂), div_le_div_iff₀ hb₁ hb₂]
  constructor <;> intro h <;> linarith

theorem mediant_le_iff {a₁ a₂ b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    (a₁ + a₂) / (b₁ + b₂) ≤ a₂ / b₂ ↔ a₁ / b₁ ≤ a₂ / b₂ := by
  rw [div_le_div_iff₀ (add_pos hb₁ hb₂) hb₂, div_le_div_iff₀ hb₁ hb₂]
  constructor <;> intro h <;> linarith

/-! ### System parameters, strategy profiles, and central feasibility -/

/-- A strategy profile for `n` queues over `m` servers assigns each queue a probability
distribution in the standard simplex `Convexity.StdSimplex ℝ (Fin m)`. -/
abbrev StrategyProfile (n m : ℕ) : Type := Fin n → Convexity.StdSimplex ℝ (Fin m)

theorem strategy_nonneg {n m : ℕ} (p : StrategyProfile n m) (i : Fin n) (j : Fin m) :
    0 ≤ (p i).weights j := (p i).weights_nonneg j

theorem strategy_le_one {n m : ℕ} (p : StrategyProfile n m) (i : Fin n) (j : Fin m) :
    (p i).weights j ≤ 1 := (p i).weights_apply_le_one j

theorem one_sub_strategy_nonneg {n m : ℕ} (p : StrategyProfile n m) (i : Fin n) (j : Fin m) :
    0 ≤ 1 - (p i).weights j := sub_nonneg.mpr (strategy_le_one p i j)

theorem one_sub_strategy_le_one {n m : ℕ} (p : StrategyProfile n m) (i : Fin n) (j : Fin m) :
    1 - (p i).weights j ≤ 1 := sub_le_self 1 (strategy_nonneg p i j)

theorem strategy_sum_eq_one {n m : ℕ} (p : StrategyProfile n m) (i : Fin n) :
    ∑ j : Fin m, (p i).weights j = 1 := (p i).total_of_fintype

/-- Standing parameter validity for a queuing system: arrival rates lie strictly in `(0, 1)` in
nonincreasing order, and server success rates lie in `[0, 1]` in nonincreasing order. -/
def IsValidSystemParams {n m : ℕ} (μ : Fin m → ℝ) (lam : Fin n → ℝ) : Prop :=
  (∀ i, 0 < lam i ∧ lam i < 1) ∧ Antitone lam ∧ (∀ j, 0 ≤ μ j ∧ μ j ≤ 1) ∧ Antitone μ

theorem isValidSystemParams_def {n m : ℕ} :
    @IsValidSystemParams n m = fun μ lam ↦
      (∀ i, 0 < lam i ∧ lam i < 1) ∧ Antitone lam ∧ (∀ j, 0 ≤ μ j ∧ μ j ≤ 1) ∧ Antitone μ := by
  rfl

@[simp] theorem isValidSystemParams_iff {n m : ℕ} {μ : Fin m → ℝ} {lam : Fin n → ℝ} :
    IsValidSystemParams μ lam ↔
      (∀ i, 0 < lam i ∧ lam i < 1) ∧ Antitone lam ∧ (∀ j, 0 ≤ μ j ∧ μ j ≤ 1) ∧ Antitone μ := by
  rfl

theorem IsValidSystemParams.lam_pos {n m : ℕ} {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    (h : IsValidSystemParams μ lam) (i : Fin n) : 0 < lam i :=
  (isValidSystemParams_iff.mp h).1 i |>.1

theorem IsValidSystemParams.lam_lt_one {n m : ℕ} {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    (h : IsValidSystemParams μ lam) (i : Fin n) : lam i < 1 :=
  (isValidSystemParams_iff.mp h).1 i |>.2

theorem IsValidSystemParams.antitone_lam {n m : ℕ} {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    (h : IsValidSystemParams μ lam) : Antitone lam := (isValidSystemParams_iff.mp h).2.1

theorem IsValidSystemParams.μ_nonneg {n m : ℕ} {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    (h : IsValidSystemParams μ lam) (j : Fin m) : 0 ≤ μ j :=
  (isValidSystemParams_iff.mp h).2.2.1 j |>.1

theorem IsValidSystemParams.μ_le_one {n m : ℕ} {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    (h : IsValidSystemParams μ lam) (j : Fin m) : μ j ≤ 1 :=
  (isValidSystemParams_iff.mp h).2.2.1 j |>.2

theorem IsValidSystemParams.antitone_μ {n m : ℕ} {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    (h : IsValidSystemParams μ lam) : Antitone μ := (isValidSystemParams_iff.mp h).2.2.2

/-- Sum of the first `k` server success rates `∑_{j < k} μ_j`. -/
def serverPrefixSum {m : ℕ} (μ : Fin m → ℝ) (k : ℕ) : ℝ := ∑ j : Fin m with j.1 < k, μ j

theorem serverPrefixSum_def {m : ℕ} :
    @serverPrefixSum m = fun μ k ↦ ∑ j : Fin m with j.1 < k, μ j := by rfl

@[simp] theorem serverPrefixSum_apply {m : ℕ} (μ : Fin m → ℝ) (k : ℕ) :
    serverPrefixSum μ k = ∑ j : Fin m with j.1 < k, μ j := by rfl

/-- Sum of the first `k` queue arrival rates `∑_{i < k} λ_i`. -/
def arrivalPrefixSum {n : ℕ} (lam : Fin n → ℝ) (k : ℕ) : ℝ := ∑ i : Fin n with i.1 < k, lam i

theorem arrivalPrefixSum_def {n : ℕ} :
    @arrivalPrefixSum n = fun lam k ↦ ∑ i : Fin n with i.1 < k, lam i := by rfl

@[simp] theorem arrivalPrefixSum_apply {n : ℕ} (lam : Fin n → ℝ) (k : ℕ) :
    arrivalPrefixSum lam k = ∑ i : Fin n with i.1 < k, lam i := by rfl

/-- Central feasibility of a queuing instance: for every `1 ≤ k ≤ n`, the sum of the top `k`
server success rates strictly exceeds the sum of the top `k` queue arrival rates. -/
def IsCentrallyFeasible {n m : ℕ} (μ : Fin m → ℝ) (lam : Fin n → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ n → arrivalPrefixSum lam k < serverPrefixSum μ k

theorem isCentrallyFeasible_def {n m : ℕ} :
    @IsCentrallyFeasible n m = fun μ lam ↦
      ∀ k : ℕ, 1 ≤ k → k ≤ n → arrivalPrefixSum lam k < serverPrefixSum μ k := by rfl

@[simp] theorem isCentrallyFeasible_iff {n m : ℕ} {μ : Fin m → ℝ} {lam : Fin n → ℝ} :
    IsCentrallyFeasible μ lam ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ n → arrivalPrefixSum lam k < serverPrefixSum μ k := by rfl

/-! ### Arrival sum, discounted service, expected clearance, and clearance ratio -/

/-- Total arrival rate `λ(S) = ∑_{i ∈ S} λ_i` of a subset of queues `S`. -/
def arrivalSum {n : ℕ} (lam : Fin n → ℝ) (S : Finset (Fin n)) : ℝ := ∑ i ∈ S, lam i

theorem arrivalSum_def {n : ℕ} : @arrivalSum n = fun lam S ↦ ∑ i ∈ S, lam i := by rfl

@[simp] theorem arrivalSum_apply {n : ℕ} (lam : Fin n → ℝ) (S : Finset (Fin n)) :
    arrivalSum lam S = ∑ i ∈ S, lam i := by rfl

theorem arrivalSum_empty {n : ℕ} (lam : Fin n → ℝ) : arrivalSum lam ∅ = 0 := by simp

theorem arrivalSum_union_disjoint {n : ℕ} (lam : Fin n → ℝ) {S₁ S₂ : Finset (Fin n)}
    (h : Disjoint S₁ S₂) :
    arrivalSum lam (S₁ ∪ S₂) = arrivalSum lam S₁ + arrivalSum lam S₂ := by
  simp [Finset.sum_union h]

theorem arrivalSum_union_inter {n : ℕ} (lam : Fin n → ℝ) (S₁ S₂ : Finset (Fin n)) :
    arrivalSum lam (S₁ ∪ S₂) + arrivalSum lam (S₁ ∩ S₂) =
      arrivalSum lam S₁ + arrivalSum lam S₂ := by
  simp [Finset.sum_union_inter]

theorem arrivalSum_nonneg {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (S : Finset (Fin n)) : 0 ≤ arrivalSum lam S := by
  rw [arrivalSum_apply]
  exact Finset.sum_nonneg fun i _ ↦ hlam i

theorem arrivalSum_pos {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    {S : Finset (Fin n)} (hS : S.Nonempty) : 0 < arrivalSum lam S := by
  rw [arrivalSum_apply]
  exact Finset.sum_pos (fun i _ ↦ hlam i) hS

/-- Service rate `μ_j ∏_{i ∈ S'} (1 - p_{i,j})` of server `j` after discounting by higher-priority
queues `S'`. -/
def discountedService {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (S' : Finset (Fin n)) (j : Fin m) : ℝ :=
  μ j * ∏ i ∈ S', (1 - (p i).weights j)

theorem discountedService_def {n m : ℕ} :
    @discountedService n m = fun p μ S' j ↦ μ j * ∏ i ∈ S', (1 - (p i).weights j) := by rfl

@[simp] theorem discountedService_apply {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (S' : Finset (Fin n)) (j : Fin m) :
    discountedService p μ S' j = μ j * ∏ i ∈ S', (1 - (p i).weights j) := by rfl

@[simp] theorem discountedService_empty {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ) :
    discountedService p μ ∅ = μ := by ext j; simp

theorem discountedService_union_disjoint {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    {S₁ S₂ : Finset (Fin n)} (h : Disjoint S₁ S₂) :
    discountedService p (discountedService p μ S₁) S₂ = discountedService p μ (S₁ ∪ S₂) := by
  ext j; simp [Finset.prod_union h, mul_assoc]

theorem discountedService_nonneg {n m : ℕ} (p : StrategyProfile n m) {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) (S' : Finset (Fin n)) (j : Fin m) :
    0 ≤ discountedService p μ S' j := by
  rw [discountedService_apply]
  exact mul_nonneg (hμ j) (Finset.prod_nonneg fun i _ ↦ one_sub_strategy_nonneg p i j)

/-- Expected number of packets `α(S | p, μ, S')` cleared by queues `S` in one round when all
queues in `S' ∪ S` send packets and `S'` has priority over `S`. -/
def expectedCleared {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (S' S : Finset (Fin n)) : ℝ :=
  ∑ j : Fin m, μ j * (∏ i ∈ S', (1 - (p i).weights j)) * (1 - ∏ i ∈ S, (1 - (p i).weights j))

theorem expectedCleared_def {n m : ℕ} :
    @expectedCleared n m = fun p μ S' S ↦
      ∑ j : Fin m, μ j * (∏ i ∈ S', (1 - (p i).weights j)) *
        (1 - ∏ i ∈ S, (1 - (p i).weights j)) := by rfl

@[simp] theorem expectedCleared_apply {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (S' S : Finset (Fin n)) :
    expectedCleared p μ S' S =
      ∑ j : Fin m, μ j * (∏ i ∈ S', (1 - (p i).weights j)) *
        (1 - ∏ i ∈ S, (1 - (p i).weights j)) := by rfl

theorem expectedCleared_empty {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (S' : Finset (Fin n)) : expectedCleared p μ S' ∅ = 0 := by simp

theorem expectedCleared_eq_discountedService {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (S' S : Finset (Fin n)) :
    expectedCleared p μ S' S = expectedCleared p (discountedService p μ S') ∅ S := by simp

private lemma prod_one_sub_strategy_le_one {n m : ℕ} (p : StrategyProfile n m)
    (S : Finset (Fin n)) (j : Fin m) : ∏ i ∈ S, (1 - (p i).weights j) ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ ↦ one_sub_strategy_nonneg p i j)
    (fun i _ ↦ one_sub_strategy_le_one p i j)

private lemma prod_one_sub_strategy_anti {n m : ℕ} (p : StrategyProfile n m)
    {S₁ S₂ : Finset (Fin n)} (hsub : S₁ ⊆ S₂) (j : Fin m) :
    ∏ i ∈ S₂, (1 - (p i).weights j) ≤ ∏ i ∈ S₁, (1 - (p i).weights j) := by
  rw [← Finset.sdiff_union_of_subset hsub, Finset.prod_union Finset.sdiff_disjoint]
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun i _ ↦ one_sub_strategy_nonneg p i j)
    (prod_one_sub_strategy_le_one p (S₂ \ S₁) j)

theorem expectedCleared_nonneg {n m : ℕ} (p : StrategyProfile n m) {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) (S' S : Finset (Fin n)) : 0 ≤ expectedCleared p μ S' S := by
  rw [expectedCleared_apply]
  refine Finset.sum_nonneg fun j _ ↦
    mul_nonneg ?_ (sub_nonneg.mpr (prod_one_sub_strategy_le_one p S j))
  exact mul_nonneg (hμ j) (Finset.prod_nonneg fun i _ ↦ one_sub_strategy_nonneg p i j)

theorem expectedCleared_anti_priority {n m : ℕ} (p : StrategyProfile n m) {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) {S'₁ S'₂ : Finset (Fin n)} (hsub : S'₁ ⊆ S'₂) (S : Finset (Fin n)) :
    expectedCleared p μ S'₂ S ≤ expectedCleared p μ S'₁ S := by
  rw [expectedCleared_apply, expectedCleared_apply]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (prod_one_sub_strategy_le_one p S j))
  exact mul_le_mul_of_nonneg_left (prod_one_sub_strategy_anti p hsub j) (hμ j)

theorem expectedCleared_union_disjoint {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    {S' S₁ S₂ : Finset (Fin n)} (hS : Disjoint S₁ S₂) (hS' : Disjoint S' S₁) :
    expectedCleared p μ S' (S₁ ∪ S₂) =
      expectedCleared p μ S' S₁ + expectedCleared p μ (S' ∪ S₁) S₂ := by
  rw [expectedCleared_apply, expectedCleared_apply, expectedCleared_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.prod_union hS, Finset.prod_union hS']
  ring

/-- Normalized clearance ratio `f(S | p, μ, λ, S') = α(S | p, μ, λ, S') / λ(S)`. -/
noncomputable def clearRatio {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' S : Finset (Fin n)) : ℝ :=
  expectedCleared p μ S' S / arrivalSum lam S

theorem clearRatio_def {n m : ℕ} :
    @clearRatio n m = fun p μ lam S' S ↦ expectedCleared p μ S' S / arrivalSum lam S := by rfl

@[simp] theorem clearRatio_apply {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' S : Finset (Fin n)) :
    clearRatio p μ lam S' S = expectedCleared p μ S' S / arrivalSum lam S := by rfl

theorem clearRatio_eq_discountedService {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' S : Finset (Fin n)) :
    clearRatio p μ lam S' S = clearRatio p (discountedService p μ S') lam ∅ S := by simp

theorem clearRatio_nonneg {n m : ℕ} (p : StrategyProfile n m) {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i) (S' S : Finset (Fin n)) :
    0 ≤ clearRatio p μ lam S' S := by
  rw [clearRatio_apply]
  exact div_nonneg (expectedCleared_nonneg p hμ S' S) (arrivalSum_nonneg hlam S)

theorem clearRatio_anti_priority {n m : ℕ} (p : StrategyProfile n m) {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {S'₁ S'₂ : Finset (Fin n)} (hsub : S'₁ ⊆ S'₂) (S : Finset (Fin n)) :
    clearRatio p μ lam S'₂ S ≤ clearRatio p μ lam S'₁ S := by
  rw [clearRatio_apply, clearRatio_apply]
  exact div_le_div_of_nonneg_right (expectedCleared_anti_priority p hμ hsub S)
    (arrivalSum_nonneg hlam S)

/-- Fractional decomposition of the clearance ratio across disjoint queue subsets. -/
theorem clearRatio_union_disjoint {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) {S' S₁ S₂ : Finset (Fin n)} (hS : Disjoint S₁ S₂) (hS' : Disjoint S' S₁) :
    clearRatio p μ lam S' (S₁ ∪ S₂) =
      fracSum (expectedCleared p μ S' S₁, arrivalSum lam S₁)
        (expectedCleared p μ (S' ∪ S₁) S₂, arrivalSum lam S₂) := by
  rw [fracSum_mk, ← arrivalSum_union_disjoint lam hS, ← expectedCleared_union_disjoint p μ hS hS',
    clearRatio_apply]

/-! ### Minimum clearance ratio, canonical bottleneck sets, and recursive partitions -/

/-- Minimum clearance ratio over all nonempty subsets `S ⊆ I` given priority set `S'`. -/
noncomputable def minClearRatio {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' I : Finset (Fin n)) (hI : I.Nonempty) : ℝ :=
  (I.powerset.filter Finset.Nonempty).inf'
    (⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr le_rfl, hI⟩⟩ :
      (I.powerset.filter Finset.Nonempty).Nonempty)
    (fun S ↦ clearRatio p μ lam S' S)

theorem minClearRatio_def {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' I : Finset (Fin n)) (hI : I.Nonempty) :
    minClearRatio p μ lam S' I hI =
      (I.powerset.filter Finset.Nonempty).inf'
        (⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr le_rfl, hI⟩⟩ :
          (I.powerset.filter Finset.Nonempty).Nonempty)
        (fun S ↦ clearRatio p μ lam S' S) := by rfl

theorem minClearRatio_le {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' I : Finset (Fin n)) (hI : I.Nonempty)
    {S : Finset (Fin n)} (hS : S.Nonempty) (hSI : S ⊆ I) :
    minClearRatio p μ lam S' I hI ≤ clearRatio p μ lam S' S := by
  rw [minClearRatio_def]
  exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSI, hS⟩)

theorem le_minClearRatio_iff {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' I : Finset (Fin n)) (hI : I.Nonempty) {c : ℝ} :
    c ≤ minClearRatio p μ lam S' I hI ↔
      ∀ S : Finset (Fin n), S.Nonempty → S ⊆ I → c ≤ clearRatio p μ lam S' S := by
  rw [minClearRatio_def]
  refine (Finset.le_inf'_iff _ _).trans ?_
  refine ⟨fun h S hS hSI ↦ h S (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSI, hS⟩),
    fun h S hmem ↦ ?_⟩
  rcases Finset.mem_filter.mp hmem with ⟨hpow, hS⟩
  exact h S hS (Finset.mem_powerset.mp hpow)

/-- Predicate stating that `S` is a nonempty subset of `I` minimizing `clearRatio p μ lam S'`
over all nonempty subsets of `I`. -/
def IsRatioMinimizer {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' I S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ S ⊆ I ∧
    ∀ T : Finset (Fin n), T.Nonempty → T ⊆ I →
      clearRatio p μ lam S' S ≤ clearRatio p μ lam S' T

theorem isRatioMinimizer_def {n m : ℕ} :
    @IsRatioMinimizer n m = fun p μ lam S' I S ↦
      S.Nonempty ∧ S ⊆ I ∧
        ∀ T : Finset (Fin n), T.Nonempty → T ⊆ I →
          clearRatio p μ lam S' S ≤ clearRatio p μ lam S' T := by rfl

theorem isRatioMinimizer_iff {n m : ℕ} {p : StrategyProfile n m} {μ : Fin m → ℝ}
    {lam : Fin n → ℝ} {S' I S : Finset (Fin n)} :
    IsRatioMinimizer p μ lam S' I S ↔
      S.Nonempty ∧ S ⊆ I ∧
        ∀ T : Finset (Fin n), T.Nonempty → T ⊆ I →
          clearRatio p μ lam S' S ≤ clearRatio p μ lam S' T := by rfl

theorem isRatioMinimizer_iff_eq_minClearRatio {n m : ℕ} {p : StrategyProfile n m}
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} {S' I S : Finset (Fin n)} (hI : I.Nonempty) :
    IsRatioMinimizer p μ lam S' I S ↔
      S.Nonempty ∧ S ⊆ I ∧ clearRatio p μ lam S' S = minClearRatio p μ lam S' I hI := by
  rw [isRatioMinimizer_iff]
  refine and_congr_right fun hS ↦ and_congr_right fun hSI ↦ ?_
  rw [← le_minClearRatio_iff p μ lam S' I hI]
  exact ⟨fun hle ↦ le_antisymm hle (minClearRatio_le p μ lam S' I hI hS hSI), fun heq ↦ heq.le⟩

/-- Finite family of all nonempty subsets of `I` that minimize `clearRatio p μ lam S'`. -/
noncomputable def minimizerFamily {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' I : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  I.powerset.filter fun S ↦
    S.Nonempty ∧ ∀ T ∈ I.powerset, T.Nonempty → clearRatio p μ lam S' S ≤ clearRatio p μ lam S' T

theorem minimizerFamily_def {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' I : Finset (Fin n)) :
    minimizerFamily p μ lam S' I =
      I.powerset.filter fun S ↦
        S.Nonempty ∧
          ∀ T ∈ I.powerset, T.Nonempty → clearRatio p μ lam S' S ≤ clearRatio p μ lam S' T := by
  rfl

@[simp] theorem mem_minimizerFamily {n m : ℕ} {p : StrategyProfile n m} {μ : Fin m → ℝ}
    {lam : Fin n → ℝ} {S' I S : Finset (Fin n)} :
    S ∈ minimizerFamily p μ lam S' I ↔ IsRatioMinimizer p μ lam S' I S := by
  rw [minimizerFamily_def, Finset.mem_filter, Finset.mem_powerset, isRatioMinimizer_iff]
  exact ⟨fun ⟨hSI, hS, hmin⟩ ↦ ⟨hS, hSI, fun T hT hTI ↦ hmin T (Finset.mem_powerset.mpr hTI) hT⟩,
    fun ⟨hS, hSI, hmin⟩ ↦ ⟨hSI, hS, fun T hTI hT ↦ hmin T hT (Finset.mem_powerset.mp hTI)⟩⟩

@[simp] theorem minimizerFamily_empty {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' : Finset (Fin n)) :
    minimizerFamily p μ lam S' ∅ = ∅ := by
  ext S
  simp only [mem_minimizerFamily, isRatioMinimizer_iff, Finset.subset_empty, Finset.notMem_empty,
    iff_false, not_and]
  exact fun hne hsub _ ↦ Finset.not_nonempty_empty (hsub ▸ hne)

theorem minimizerFamily_nonempty {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' : Finset (Fin n)) {I : Finset (Fin n)} (hI : I.Nonempty) :
    (minimizerFamily p μ lam S' I).Nonempty := by
  obtain ⟨S, hmem, hmin⟩ :=
    Finset.exists_min_image (I.powerset.filter Finset.Nonempty)
      (fun T ↦ clearRatio p μ lam S' T)
      ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr le_rfl, hI⟩⟩
  rcases Finset.mem_filter.mp hmem with ⟨hpow, hS⟩
  exact ⟨S, mem_minimizerFamily.mpr (isRatioMinimizer_iff.mpr ⟨hS, Finset.mem_powerset.mp hpow,
    fun T hT hTI ↦ hmin T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTI, hT⟩)⟩)⟩

theorem minimizerFamily_eq_discountedService {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' I : Finset (Fin n)) :
    minimizerFamily p μ lam S' I = minimizerFamily p (discountedService p μ S') lam ∅ I := by
  ext S; simp [isRatioMinimizer_iff]

/-- Canonical next bottleneck set: the union of all ratio-minimizing nonempty subsets of `I`. -/
noncomputable def nextBottleneckSet {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' I : Finset (Fin n)) : Finset (Fin n) :=
  (minimizerFamily p μ lam S' I).biUnion id

theorem nextBottleneckSet_def {n m : ℕ} :
    @nextBottleneckSet n m = fun p μ lam S' I ↦ (minimizerFamily p μ lam S' I).biUnion id := by rfl

theorem nextBottleneckSet_apply {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' I : Finset (Fin n)) :
    nextBottleneckSet p μ lam S' I = (minimizerFamily p μ lam S' I).biUnion id := by rfl

@[simp] theorem nextBottleneckSet_empty {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' : Finset (Fin n)) :
    nextBottleneckSet p μ lam S' ∅ = ∅ := by simp [nextBottleneckSet_apply]

theorem subset_nextBottleneckSet_of_isRatioMinimizer {n m : ℕ} {p : StrategyProfile n m}
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} {S' I S : Finset (Fin n)}
    (hS : IsRatioMinimizer p μ lam S' I S) : S ⊆ nextBottleneckSet p μ lam S' I := by
  rw [nextBottleneckSet_apply]
  exact Finset.subset_biUnion_of_mem id (mem_minimizerFamily.mpr hS)

theorem nextBottleneckSet_subset {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' I : Finset (Fin n)) :
    nextBottleneckSet p μ lam S' I ⊆ I := by
  rw [nextBottleneckSet_apply, Finset.biUnion_subset]
  exact fun S hS ↦ (isRatioMinimizer_iff.mp (mem_minimizerFamily.mp hS)).2.1

theorem nextBottleneckSet_nonempty {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' : Finset (Fin n)) {I : Finset (Fin n)} (hI : I.Nonempty) :
    (nextBottleneckSet p μ lam S' I).Nonempty := by
  obtain ⟨S, hS⟩ := minimizerFamily_nonempty p μ lam S' hI
  have hmin := mem_minimizerFamily.mp hS
  exact (isRatioMinimizer_iff.mp hmin).1.mono (subset_nextBottleneckSet_of_isRatioMinimizer hmin)

theorem nextBottleneckSet_eq_discountedService {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' I : Finset (Fin n)) :
    nextBottleneckSet p μ lam S' I = nextBottleneckSet p (discountedService p μ S') lam ∅ I := by
  rw [nextBottleneckSet_apply, nextBottleneckSet_apply, minimizerFamily_eq_discountedService]

theorem card_sdiff_nextBottleneckSet_lt {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' : Finset (Fin n)) {I : Finset (Fin n)} (hI : I.Nonempty) :
    (I \ nextBottleneckSet p μ lam S' I).card < I.card := by
  obtain ⟨x, hx⟩ := nextBottleneckSet_nonempty p μ lam S' hI
  exact Finset.card_lt_card
    ⟨Finset.sdiff_subset, fun hsub ↦
      (Finset.mem_sdiff.mp (hsub (nextBottleneckSet_subset p μ lam S' I hx))).2 hx⟩

private lemma disjoint_nextBottleneckSet_step {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) {S' I : Finset (Fin n)} (hdisj : Disjoint S' I) :
    Disjoint S' (nextBottleneckSet p μ lam S' I) ∧
      Disjoint (S' ∪ nextBottleneckSet p μ lam S' I) (I \ nextBottleneckSet p μ lam S' I) :=
  ⟨Disjoint.mono_right (nextBottleneckSet_subset p μ lam S' I) hdisj,
    Finset.disjoint_union_left.mpr
      ⟨Disjoint.mono_right Finset.sdiff_subset hdisj, disjoint_sdiff_self_right⟩⟩

/-- Untruncated recursive bottleneck partition of a remaining pool `I` given higher-priority
queues `S'`. -/
noncomputable def fullBottleneckPartition {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' I : Finset (Fin n)) : List (Finset (Fin n)) :=
  if _hI : I.Nonempty then
    nextBottleneckSet p μ lam S' I ::
      fullBottleneckPartition p μ lam (S' ∪ nextBottleneckSet p μ lam S' I)
        (I \ nextBottleneckSet p μ lam S' I)
  else []
termination_by I.card
decreasing_by exact card_sdiff_nextBottleneckSet_lt p μ lam S' _hI

theorem fullBottleneckPartition_def {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' I : Finset (Fin n)) :
    fullBottleneckPartition p μ lam S' I =
      if I.Nonempty then
        nextBottleneckSet p μ lam S' I ::
          fullBottleneckPartition p μ lam (S' ∪ nextBottleneckSet p μ lam S' I)
            (I \ nextBottleneckSet p μ lam S' I)
      else [] := by
  rw [fullBottleneckPartition]; simp only [dite_eq_ite]

@[simp] theorem fullBottleneckPartition_empty {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' : Finset (Fin n)) :
    fullBottleneckPartition p μ lam S' ∅ = [] := by
  rw [fullBottleneckPartition_def]; simp

theorem fullBottleneckPartition_of_nonempty {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' : Finset (Fin n)) {I : Finset (Fin n)} (hI : I.Nonempty) :
    fullBottleneckPartition p μ lam S' I =
      nextBottleneckSet p μ lam S' I ::
        fullBottleneckPartition p μ lam (S' ∪ nextBottleneckSet p μ lam S' I)
          (I \ nextBottleneckSet p μ lam S' I) := by
  rw [fullBottleneckPartition_def, ite_eq_left_iff.mpr fun h ↦ absurd hI h]

/-- Full untruncated bottleneck partition of all queues `Finset.univ`. -/
noncomputable def fullGroups {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) : List (Finset (Fin n)) :=
  fullBottleneckPartition p μ lam ∅ Finset.univ

theorem fullGroups_def {n m : ℕ} :
    @fullGroups n m = fun p μ lam ↦ fullBottleneckPartition p μ lam ∅ Finset.univ := by rfl

theorem fullGroups_apply {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) :
    fullGroups p μ lam = fullBottleneckPartition p μ lam ∅ Finset.univ := by rfl

/-- Every subset emitted by `fullBottleneckPartition` is nonempty and contained in `I`. -/
theorem mem_fullBottleneckPartition_nonempty_subset {n m : ℕ} (p : StrategyProfile n m)
    (μ : Fin m → ℝ) (lam : Fin n → ℝ) (S' I : Finset (Fin n)) :
    ∀ S ∈ fullBottleneckPartition p μ lam S' I, S.Nonempty ∧ S ⊆ I := by
  induction hk : I.card using Nat.strong_induction_on generalizing S' I with
  | _ k ih =>
    by_cases hI : I.Nonempty
    · rw [fullBottleneckPartition_of_nonempty p μ lam S' hI]
      intro T hT
      rcases List.mem_cons.mp hT with rfl | hmem
      · exact ⟨nextBottleneckSet_nonempty p μ lam S' hI, nextBottleneckSet_subset p μ lam S' I⟩
      · rcases ih _ (hk ▸ card_sdiff_nextBottleneckSet_lt p μ lam S' hI) _ _ rfl T hmem with
          ⟨hne, hsub⟩
        exact ⟨hne, hsub.trans Finset.sdiff_subset⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hI, fullBottleneckPartition_empty]
      intro _ hmem; cases hmem

/-- The subsets emitted by `fullBottleneckPartition` are pairwise disjoint and partition `I`. -/
theorem pairwise_disjoint_and_sup_fullBottleneckPartition {n m : ℕ} (p : StrategyProfile n m)
    (μ : Fin m → ℝ) (lam : Fin n → ℝ) (S' I : Finset (Fin n)) :
    (fullBottleneckPartition p μ lam S' I).Pairwise Disjoint ∧
      (fullBottleneckPartition p μ lam S' I).foldr (· ∪ ·) ∅ = I := by
  induction hk : I.card using Nat.strong_induction_on generalizing S' I with
  | _ k ih =>
    by_cases hI : I.Nonempty
    · rw [fullBottleneckPartition_of_nonempty p μ lam S' hI]
      set S := nextBottleneckSet p μ lam S' I
      rcases ih _ (hk ▸ card_sdiff_nextBottleneckSet_lt p μ lam S' hI) (S' ∪ S) (I \ S) rfl with
        ⟨hpair, hfold⟩
      refine ⟨List.pairwise_cons.mpr ⟨fun T hT ↦ ?_, hpair⟩, ?_⟩
      · exact Disjoint.mono_right
          (mem_fullBottleneckPartition_nonempty_subset p μ lam (S' ∪ S) (I \ S) T hT).2
          disjoint_sdiff_self_right
      · simp only [List.foldr_cons, hfold]
        exact Finset.union_sdiff_of_subset (nextBottleneckSet_subset p μ lam S' I)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hI, fullBottleneckPartition_empty]; simp

/-- Discounted-service recurrence for `fullBottleneckPartition` on pools disjoint from `S'`. -/
theorem fullBottleneckPartition_eq_discountedService {n m : ℕ} (p : StrategyProfile n m)
    (μ : Fin m → ℝ) (lam : Fin n → ℝ) {S' I : Finset (Fin n)} (hdisj : Disjoint S' I) :
    fullBottleneckPartition p μ lam S' I =
      fullBottleneckPartition p (discountedService p μ S') lam ∅ I := by
  induction hk : I.card using Nat.strong_induction_on generalizing μ S' I with
  | _ k ih =>
    by_cases hI : I.Nonempty
    · rw [fullBottleneckPartition_of_nonempty p μ lam S' hI,
        fullBottleneckPartition_of_nonempty p (discountedService p μ S') lam ∅ hI,
        ← nextBottleneckSet_eq_discountedService p μ lam S' I]
      rcases disjoint_nextBottleneckSet_step p μ lam hdisj with ⟨hS'S, hdisj_next⟩
      have hlt := hk ▸ card_sdiff_nextBottleneckSet_lt p μ lam S' hI
      rw [Finset.empty_union, ih _ hlt μ hdisj_next rfl,
        ih _ hlt (discountedService p μ S') disjoint_sdiff_self_right rfl,
        discountedService_union_disjoint p μ hS'S]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hI]; simp

/-- Truncated recursive partition algorithm that halts with `[I]` as soon as every nonempty
subset `T ⊆ I` has clearance ratio at least `1`. -/
noncomputable def algPartition {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' I : Finset (Fin n)) : List (Finset (Fin n)) :=
  if _hI : I.Nonempty then
    if ∀ T ∈ I.powerset, T.Nonempty → 1 ≤ clearRatio p μ lam S' T then [I]
    else
      nextBottleneckSet p μ lam S' I ::
        algPartition p μ lam (S' ∪ nextBottleneckSet p μ lam S' I)
          (I \ nextBottleneckSet p μ lam S' I)
  else []
termination_by I.card
decreasing_by exact card_sdiff_nextBottleneckSet_lt p μ lam S' _hI

theorem algPartition_def {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' I : Finset (Fin n)) :
    algPartition p μ lam S' I =
      if I.Nonempty then
        if ∀ T ∈ I.powerset, T.Nonempty → 1 ≤ clearRatio p μ lam S' T then [I]
        else
          nextBottleneckSet p μ lam S' I ::
            algPartition p μ lam (S' ∪ nextBottleneckSet p μ lam S' I)
              (I \ nextBottleneckSet p μ lam S' I)
      else [] := by
  rw [algPartition]; simp only [dite_eq_ite]

@[simp] theorem algPartition_empty {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' : Finset (Fin n)) :
    algPartition p μ lam S' ∅ = [] := by
  rw [algPartition_def]; simp

theorem algPartition_of_forall_one_le {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' : Finset (Fin n)) {I : Finset (Fin n)} (hI : I.Nonempty)
    (hge : ∀ T : Finset (Fin n), T.Nonempty → T ⊆ I → 1 ≤ clearRatio p μ lam S' T) :
    algPartition p μ lam S' I = [I] := by
  have hpow : ∀ T ∈ I.powerset, T.Nonempty → 1 ≤ clearRatio p μ lam S' T :=
    fun T hTI hT ↦ hge T hT (Finset.mem_powerset.mp hTI)
  rw [algPartition_def, ite_eq_left_iff.mpr fun h ↦ absurd hI h,
    ite_eq_left_iff.mpr fun h ↦ absurd hpow h]

theorem algPartition_of_not_forall_one_le {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' : Finset (Fin n)) {I : Finset (Fin n)} (hI : I.Nonempty)
    (hlt : ¬ ∀ T : Finset (Fin n), T.Nonempty → T ⊆ I → 1 ≤ clearRatio p μ lam S' T) :
    algPartition p μ lam S' I =
      nextBottleneckSet p μ lam S' I ::
        algPartition p μ lam (S' ∪ nextBottleneckSet p μ lam S' I)
          (I \ nextBottleneckSet p μ lam S' I) := by
  have hnpow : ¬ ∀ T ∈ I.powerset, T.Nonempty → 1 ≤ clearRatio p μ lam S' T :=
    fun hpow ↦ hlt fun T hT hTI ↦ hpow T (Finset.mem_powerset.mpr hTI) hT
  rw [algPartition_def, ite_eq_left_iff.mpr fun h ↦ absurd hI h,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnpow]

/-- Truncated bottleneck partition of all queues `Finset.univ`. -/
noncomputable def algGroups {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) : List (Finset (Fin n)) :=
  algPartition p μ lam ∅ Finset.univ

theorem algGroups_def {n m : ℕ} :
    @algGroups n m = fun p μ lam ↦ algPartition p μ lam ∅ Finset.univ := by rfl

theorem algGroups_apply {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) :
    algGroups p μ lam = algPartition p μ lam ∅ Finset.univ := by rfl

/-- Every subset emitted by `algPartition` is nonempty and contained in `I`. -/
theorem mem_algPartition_nonempty_subset {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' I : Finset (Fin n)) :
    ∀ S ∈ algPartition p μ lam S' I, S.Nonempty ∧ S ⊆ I := by
  induction hk : I.card using Nat.strong_induction_on generalizing S' I with
  | _ k ih =>
    by_cases hI : I.Nonempty
    · by_cases hge : ∀ T : Finset (Fin n), T.Nonempty → T ⊆ I → 1 ≤ clearRatio p μ lam S' T
      · rw [algPartition_of_forall_one_le p μ lam S' hI hge]
        intro S hS; rcases List.mem_singleton.mp hS with rfl; exact ⟨hI, le_rfl⟩
      · rw [algPartition_of_not_forall_one_le p μ lam S' hI hge]
        intro T hT
        rcases List.mem_cons.mp hT with rfl | hmem
        · exact ⟨nextBottleneckSet_nonempty p μ lam S' hI, nextBottleneckSet_subset p μ lam S' I⟩
        · rcases ih _ (hk ▸ card_sdiff_nextBottleneckSet_lt p μ lam S' hI) _ _ rfl T hmem with
            ⟨hne, hsub⟩
          exact ⟨hne, hsub.trans Finset.sdiff_subset⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hI, algPartition_empty]
      intro _ hmem; cases hmem

/-- The subsets emitted by `algPartition` are pairwise disjoint and partition `I`. -/
theorem pairwise_disjoint_and_sup_algPartition {n m : ℕ} (p : StrategyProfile n m)
    (μ : Fin m → ℝ) (lam : Fin n → ℝ) (S' I : Finset (Fin n)) :
    (algPartition p μ lam S' I).Pairwise Disjoint ∧
      (algPartition p μ lam S' I).foldr (· ∪ ·) ∅ = I := by
  induction hk : I.card using Nat.strong_induction_on generalizing S' I with
  | _ k ih =>
    by_cases hI : I.Nonempty
    · by_cases hge : ∀ T : Finset (Fin n), T.Nonempty → T ⊆ I → 1 ≤ clearRatio p μ lam S' T
      · rw [algPartition_of_forall_one_le p μ lam S' hI hge]; simp
      · rw [algPartition_of_not_forall_one_le p μ lam S' hI hge]
        set S := nextBottleneckSet p μ lam S' I
        rcases ih _ (hk ▸ card_sdiff_nextBottleneckSet_lt p μ lam S' hI) (S' ∪ S) (I \ S) rfl with
          ⟨hpair, hfold⟩
        refine ⟨List.pairwise_cons.mpr ⟨fun T hT ↦ ?_, hpair⟩, ?_⟩
        · exact Disjoint.mono_right
            (mem_algPartition_nonempty_subset p μ lam (S' ∪ S) (I \ S) T hT).2
            disjoint_sdiff_self_right
        · simp only [List.foldr_cons, hfold]
          exact Finset.union_sdiff_of_subset (nextBottleneckSet_subset p μ lam S' I)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hI, algPartition_empty]; simp

/-- Discounted-service recurrence for `algPartition` on pools disjoint from `S'`. -/
theorem algPartition_eq_discountedService {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) {S' I : Finset (Fin n)} (hdisj : Disjoint S' I) :
    algPartition p μ lam S' I = algPartition p (discountedService p μ S') lam ∅ I := by
  induction hk : I.card using Nat.strong_induction_on generalizing μ S' I with
  | _ k ih =>
    by_cases hI : I.Nonempty
    · have hcond :
          (∀ T : Finset (Fin n), T.Nonempty → T ⊆ I → 1 ≤ clearRatio p μ lam S' T) ↔
            (∀ T : Finset (Fin n), T.Nonempty → T ⊆ I →
              1 ≤ clearRatio p (discountedService p μ S') lam ∅ T) := by
        simp only [← clearRatio_eq_discountedService]
      by_cases hge : ∀ T : Finset (Fin n), T.Nonempty → T ⊆ I → 1 ≤ clearRatio p μ lam S' T
      · rw [algPartition_of_forall_one_le p μ lam S' hI hge,
          algPartition_of_forall_one_le p (discountedService p μ S') lam ∅ hI (hcond.mp hge)]
      · rw [algPartition_of_not_forall_one_le p μ lam S' hI hge,
          algPartition_of_not_forall_one_le p (discountedService p μ S') lam ∅ hI
            (mt hcond.mpr hge),
          ← nextBottleneckSet_eq_discountedService p μ lam S' I]
        rcases disjoint_nextBottleneckSet_step p μ lam hdisj with ⟨hS'S, hdisj_next⟩
        have hlt := hk ▸ card_sdiff_nextBottleneckSet_lt p μ lam S' hI
        rw [Finset.empty_union, ih _ hlt μ hdisj_next rfl,
          ih _ hlt (discountedService p μ S') disjoint_sdiff_self_right rfl,
          discountedService_union_disjoint p μ hS'S]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hI]; simp

/-- Prefix union `U_k = ⋃_{ℓ < k} S_ℓ` of the first `k` groups in a list of queue subsets. -/
def prefixUnion {n : ℕ} (gs : List (Finset (Fin n))) (k : ℕ) : Finset (Fin n) :=
  (gs.take k).foldl (· ∪ ·) ∅

theorem prefixUnion_def {n : ℕ} :
    @prefixUnion n = fun gs k ↦ (gs.take k).foldl (· ∪ ·) ∅ := by rfl

theorem prefixUnion_apply {n : ℕ} (gs : List (Finset (Fin n))) (k : ℕ) :
    prefixUnion gs k = (gs.take k).foldl (· ∪ ·) ∅ := by rfl

@[simp] theorem prefixUnion_zero {n : ℕ} (gs : List (Finset (Fin n))) :
    prefixUnion gs 0 = ∅ := by rfl

theorem prefixUnion_succ {n : ℕ} (gs : List (Finset (Fin n))) {k : ℕ} (hk : k < gs.length) :
    prefixUnion gs (k + 1) = prefixUnion gs k ∪ gs[k] := by
  rw [prefixUnion_apply, prefixUnion_apply, List.take_add_one, List.getElem?_eq_getElem hk,
    Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Group clearance ratio `f_k` of the `k`-th group in `gs` given priority to `prefixUnion gs k`. -/
noncomputable def groupClearRatio {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (gs : List (Finset (Fin n))) (k : ℕ) : ℝ :=
  clearRatio p μ lam (prefixUnion gs k) (gs.getD k ∅)

theorem groupClearRatio_def {n m : ℕ} :
    @groupClearRatio n m = fun p μ lam gs k ↦
      clearRatio p μ lam (prefixUnion gs k) (gs.getD k ∅) := by rfl

theorem groupClearRatio_of_lt {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (gs : List (Finset (Fin n))) {k : ℕ} (hk : k < gs.length) :
    groupClearRatio p μ lam gs k = clearRatio p μ lam (prefixUnion gs k) gs[k] := by
  rw [groupClearRatio_def]; simp [hk]

/-- Group aging rate `g_k = max 0 (1 - f_k)` of the `k`-th group in `gs`. -/
noncomputable def groupRate {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (gs : List (Finset (Fin n))) (k : ℕ) : ℝ :=
  max 0 (1 - groupClearRatio p μ lam gs k)

theorem groupRate_def {n m : ℕ} :
    @groupRate n m = fun p μ lam gs k ↦ max 0 (1 - groupClearRatio p μ lam gs k) := by rfl

theorem groupRate_apply {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (gs : List (Finset (Fin n))) (k : ℕ) :
    groupRate p μ lam gs k = max 0 (1 - groupClearRatio p μ lam gs k) := by rfl

/-- Aging rate extracted sequentially from a list of ordered priority groups `gs` starting from
priority set `S'`. -/
noncomputable def partitionRate {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' : Finset (Fin n)) : List (Finset (Fin n)) → Fin n → ℝ
  | [], _ => 0
  | S :: rest, i =>
      if i ∈ S then max 0 (1 - clearRatio p μ lam S' S)
      else partitionRate p μ lam (S' ∪ S) rest i

@[simp] theorem partitionRate_nil {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' : Finset (Fin n)) (i : Fin n) :
    partitionRate p μ lam S' [] i = 0 := by rfl

@[simp] theorem partitionRate_cons {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' S : Finset (Fin n)) (rest : List (Finset (Fin n))) (i : Fin n) :
    partitionRate p μ lam S' (S :: rest) i =
      if i ∈ S then max 0 (1 - clearRatio p μ lam S' S)
      else partitionRate p μ lam (S' ∪ S) rest i := by rfl

/-- Queue aging rate computed on a sub-pool `I` with priority set `S'` from `algPartition`. -/
noncomputable def algRate {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' I : Finset (Fin n)) (i : Fin n) : ℝ :=
  partitionRate p μ lam S' (algPartition p μ lam S' I) i

theorem algRate_def {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' I : Finset (Fin n)) (i : Fin n) :
    algRate p μ lam S' I i = partitionRate p μ lam S' (algPartition p μ lam S' I) i := by rfl

theorem algRate_of_forall_one_le {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' I : Finset (Fin n))
    (hge : ∀ T : Finset (Fin n), T.Nonempty → T ⊆ I → 1 ≤ clearRatio p μ lam S' T)
    (i : Fin n) : algRate p μ lam S' I i = 0 := by
  by_cases hI : I.Nonempty
  · rw [algRate_def, algPartition_of_forall_one_le p μ lam S' hI hge, partitionRate_cons,
      partitionRate_nil]
    split_ifs
    · exact max_eq_left (sub_nonpos.mpr (hge I hI le_rfl))
    · rfl
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI, algRate_def, algPartition_empty, partitionRate_nil]

theorem algRate_of_not_forall_one_le {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S' : Finset (Fin n)) {I : Finset (Fin n)} (hI : I.Nonempty)
    (hlt : ¬ ∀ T : Finset (Fin n), T.Nonempty → T ⊆ I → 1 ≤ clearRatio p μ lam S' T)
    (i : Fin n) :
    algRate p μ lam S' I i =
      if i ∈ nextBottleneckSet p μ lam S' I then
        max 0 (1 - clearRatio p μ lam S' (nextBottleneckSet p μ lam S' I))
      else
        algRate p μ lam (S' ∪ nextBottleneckSet p μ lam S' I)
          (I \ nextBottleneckSet p μ lam S' I) i := by
  rw [algRate_def, algPartition_of_not_forall_one_le p μ lam S' hI hlt, partitionRate_cons,
    ← algRate_def]

/-- Deterministic asymptotic aging rate `r_i(p)` of queue `i` output by the truncated bottleneck
partition algorithm on `Finset.univ`. -/
noncomputable def patientRate {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (i : Fin n) : ℝ :=
  algRate p μ lam ∅ Finset.univ i

theorem patientRate_def {n m : ℕ} :
    @patientRate n m = fun p μ lam i ↦ algRate p μ lam ∅ Finset.univ i := by rfl

theorem patientRate_apply {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (i : Fin n) :
    patientRate p μ lam i = algRate p μ lam ∅ Finset.univ i := by rfl

private lemma partitionRate_eq_groupRate {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) :
    ∀ (gs : List (Finset (Fin n))) (S' : Finset (Fin n)),
      gs.Pairwise Disjoint →
      ∀ {k : ℕ} (hk : k < gs.length) {i : Fin n}, i ∈ gs[k] →
        partitionRate p μ lam S' gs i =
          max 0 (1 - clearRatio p μ lam ((gs.take k).foldl (· ∪ ·) S') gs[k])
  | [], _, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | S :: rest, S', _, 0, _, i, hi => by
      have hiS : i ∈ S := hi
      rw [partitionRate_cons, ite_eq_left_iff.mpr fun h ↦ absurd hiS h]; rfl
  | S :: rest, S', hpair, k + 1, hk, i, hi => by
      rcases List.pairwise_cons.mp hpair with ⟨hdisj, hpair_rest⟩
      have hk' : k < rest.length := Nat.lt_of_succ_lt_succ hk
      have hi_rest : i ∈ rest[k] := hi
      have hni : i ∉ S := Finset.disjoint_right.mp (hdisj _ (List.getElem_mem hk')) hi_rest
      rw [partitionRate_cons, ite_eq_right_iff.mpr fun h ↦ absurd h hni]
      exact partitionRate_eq_groupRate p μ lam rest (S' ∪ S) hpair_rest hk' hi_rest

/-- If queue `i` belongs to the `k`-th group of `algGroups p μ lam`, its `patientRate` equals
`groupRate p μ lam (algGroups p μ lam) k`. -/
theorem patientRate_eq_groupRate {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) {k : ℕ} (hk : k < (algGroups p μ lam).length) {i : Fin n}
    (hi : i ∈ (algGroups p μ lam)[k]) :
    patientRate p μ lam i = groupRate p μ lam (algGroups p μ lam) k := by
  rw [patientRate_apply, algRate_def, ← algGroups_apply,
    partitionRate_eq_groupRate p μ lam (algGroups p μ lam) ∅
      (pairwise_disjoint_and_sup_algPartition p μ lam ∅ Finset.univ).1 hk hi,
    groupRate_apply, groupClearRatio_of_lt p μ lam (algGroups p μ lam) hk, prefixUnion_apply]

private lemma partitionRate_nonneg {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) :
    ∀ (gs : List (Finset (Fin n))) (S' : Finset (Fin n)) (i : Fin n),
      0 ≤ partitionRate p μ lam S' gs i
  | [], _, _ => le_rfl
  | S :: rest, S', i => by
      rw [partitionRate_cons]; split_ifs
      · exact le_max_left 0 _
      · exact partitionRate_nonneg p μ lam rest (S' ∪ S) i

private lemma partitionRate_le_one {n m : ℕ} (p : StrategyProfile n m) {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    ∀ (gs : List (Finset (Fin n))) (S' : Finset (Fin n)) (i : Fin n),
      partitionRate p μ lam S' gs i ≤ 1
  | [], _, _ => zero_le_one
  | S :: rest, S', i => by
      rw [partitionRate_cons]; split_ifs
      · exact max_le zero_le_one (sub_le_self 1 (clearRatio_nonneg p hμ hlam S' S))
      · exact partitionRate_le_one p hμ hlam rest (S' ∪ S) i

/-- The deterministic queue aging rate `patientRate p μ lam i` is always nonnegative. -/
theorem patientRate_nonneg {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (i : Fin n) : 0 ≤ patientRate p μ lam i := by
  rw [patientRate_apply, algRate_def]; exact partitionRate_nonneg p μ lam _ ∅ i

/-- Under nonnegative service rates and positive arrival rates, `patientRate p μ lam i ≤ 1`. -/
theorem patientRate_le_one {n m : ℕ} (p : StrategyProfile n m) {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) (i : Fin n) :
    patientRate p μ lam i ≤ 1 := by
  rw [patientRate_apply, algRate_def]
  exact partitionRate_le_one p hμ (fun k ↦ (hlam k).le) _ ∅ i

/-- Discounted-service recurrence for `algRate` on pools disjoint from `S'`. -/
theorem algRate_eq_discountedService {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) {S' I : Finset (Fin n)} (hdisj : Disjoint S' I) (i : Fin n) :
    algRate p μ lam S' I i = algRate p (discountedService p μ S') lam ∅ I i := by
  induction hk : I.card using Nat.strong_induction_on generalizing μ S' I with
  | _ k ih =>
    by_cases hI : I.Nonempty
    · have hcond :
          (∀ T : Finset (Fin n), T.Nonempty → T ⊆ I → 1 ≤ clearRatio p μ lam S' T) ↔
            (∀ T : Finset (Fin n), T.Nonempty → T ⊆ I →
              1 ≤ clearRatio p (discountedService p μ S') lam ∅ T) := by
        simp only [← clearRatio_eq_discountedService]
      by_cases hge : ∀ T : Finset (Fin n), T.Nonempty → T ⊆ I → 1 ≤ clearRatio p μ lam S' T
      · rw [algRate_of_forall_one_le p μ lam S' I hge,
          algRate_of_forall_one_le p (discountedService p μ S') lam ∅ I (hcond.mp hge)]
      · rw [algRate_of_not_forall_one_le p μ lam S' hI hge,
          algRate_of_not_forall_one_le p (discountedService p μ S') lam ∅ hI (mt hcond.mpr hge),
          ← nextBottleneckSet_eq_discountedService p μ lam S' I,
          ← clearRatio_eq_discountedService p μ lam S']
        split_ifs
        · rfl
        · rcases disjoint_nextBottleneckSet_step p μ lam hdisj with ⟨hS'S, hdisj_next⟩
          have hlt := hk ▸ card_sdiff_nextBottleneckSet_lt p μ lam S' hI
          rw [Finset.empty_union, ih _ hlt μ hdisj_next rfl,
            ih _ hlt (discountedService p μ S') disjoint_sdiff_self_right rfl,
            discountedService_union_disjoint p μ hS'S]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hI]; simp [algRate_def]

/-! ### Nash equilibria, scaled arrival rates, and Price of Anarchy -/

/-- Pure Nash equilibrium condition for the patient queuing game with cost functions given by
`patientRate`. -/
def IsPatientRateNash {n m : ℕ} (μ : Fin m → ℝ) (lam : Fin n → ℝ)
    (p : StrategyProfile n m) : Prop :=
  ∀ (i : Fin n) (q : Convexity.StdSimplex ℝ (Fin m)),
    patientRate p μ lam i ≤ patientRate (Function.update p i q) μ lam i

theorem isPatientRateNash_def {n m : ℕ} :
    @IsPatientRateNash n m = fun μ lam p ↦
      ∀ (i : Fin n) (q : Convexity.StdSimplex ℝ (Fin m)),
        patientRate p μ lam i ≤ patientRate (Function.update p i q) μ lam i := by rfl

@[simp] theorem isPatientRateNash_iff {n m : ℕ} {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    {p : StrategyProfile n m} :
    IsPatientRateNash μ lam p ↔
      ∀ (i : Fin n) (q : Convexity.StdSimplex ℝ (Fin m)),
        patientRate p μ lam i ≤ patientRate (Function.update p i q) μ lam i := by rfl

/-- Cost-minimizing Nash equilibrium in the patient queuing game is equivalent to payoff-maximizing
`GameTheory.IsNashEquilibrium` with negated aging rates. -/
theorem isPatientRateNash_iff_isNashEquilibrium_neg {n m : ℕ} (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (p : StrategyProfile n m) :
    IsPatientRateNash μ lam p ↔
      GameTheory.IsNashEquilibrium (fun i prof ↦ -patientRate prof μ lam i) p := by
  rw [isPatientRateNash_iff, GameTheory.isNashEquilibrium_iff]
  exact forall_congr' fun i ↦ forall_congr' fun q ↦ neg_le_neg_iff.symm

/-- Scaled queue arrival rates `(α⁻¹ * lam)_i` for scaling factor `α`. -/
noncomputable def scaledArrival {n : ℕ} (α : ℝ) (lam : Fin n → ℝ) (i : Fin n) : ℝ := α⁻¹ * lam i

theorem scaledArrival_def {n : ℕ} : @scaledArrival n = fun α lam i ↦ α⁻¹ * lam i := by rfl

@[simp] theorem scaledArrival_apply {n : ℕ} (α : ℝ) (lam : Fin n → ℝ) (i : Fin n) :
    scaledArrival α lam i = α⁻¹ * lam i := by rfl

@[simp] theorem scaledArrival_one {n : ℕ} (lam : Fin n → ℝ) : scaledArrival 1 lam = lam := by
  ext i; simp

theorem arrivalSum_scaledArrival {n : ℕ} (α : ℝ) (lam : Fin n → ℝ) (S : Finset (Fin n)) :
    arrivalSum (scaledArrival α lam) S = α⁻¹ * arrivalSum lam S := by
  simp [Finset.mul_sum]

/-- Set of scaling factors `α ≥ 1` at which the scaled queuing game `(μ, α⁻¹ • lam)` admits a Nash
equilibrium with strictly positive aging rate for at least one queue. -/
def instanceUnstableScales {n m : ℕ} (μ : Fin m → ℝ) (lam : Fin n → ℝ) : Set ℝ :=
  {α : ℝ | 1 ≤ α ∧ ∃ p : StrategyProfile n m,
    IsPatientRateNash μ (scaledArrival α lam) p ∧
      ∃ i : Fin n, 0 < patientRate p μ (scaledArrival α lam) i}

theorem instanceUnstableScales_def {n m : ℕ} (μ : Fin m → ℝ) (lam : Fin n → ℝ) :
    instanceUnstableScales μ lam =
      {α : ℝ | 1 ≤ α ∧ ∃ p : StrategyProfile n m,
        IsPatientRateNash μ (scaledArrival α lam) p ∧
          ∃ i : Fin n, 0 < patientRate p μ (scaledArrival α lam) i} := by rfl

@[simp] theorem mem_instanceUnstableScales {n m : ℕ} {μ : Fin m → ℝ} {lam : Fin n → ℝ} {α : ℝ} :
    α ∈ instanceUnstableScales μ lam ↔
      1 ≤ α ∧ ∃ p : StrategyProfile n m,
        IsPatientRateNash μ (scaledArrival α lam) p ∧
          ∃ i : Fin n, 0 < patientRate p μ (scaledArrival α lam) i := by rfl

/-- Price of Anarchy of a queuing instance `(μ, lam)`, defined with baseline `1` as the supremum
of `insert 1 (instanceUnstableScales μ lam)`. -/
noncomputable def instancePoA {n m : ℕ} (μ : Fin m → ℝ) (lam : Fin n → ℝ) : ℝ :=
  sSup (insert 1 (instanceUnstableScales μ lam))

theorem instancePoA_def {n m : ℕ} (μ : Fin m → ℝ) (lam : Fin n → ℝ) :
    instancePoA μ lam = sSup (insert 1 (instanceUnstableScales μ lam)) := by rfl

/-- Set of unstable scaling factors `α ≥ 1` across all nonempty valid centrally feasible queuing
instances `(n, m, μ, lam)`. -/
def globalUnstableScales : Set ℝ :=
  {α : ℝ | 1 ≤ α ∧ ∃ (n m : ℕ) (μ : Fin m → ℝ) (lam : Fin n → ℝ),
    0 < n ∧ 0 < m ∧ IsValidSystemParams μ lam ∧ IsCentrallyFeasible μ lam ∧
      α ∈ instanceUnstableScales μ lam}

theorem globalUnstableScales_def :
    globalUnstableScales =
      {α : ℝ | 1 ≤ α ∧ ∃ (n m : ℕ) (μ : Fin m → ℝ) (lam : Fin n → ℝ),
        0 < n ∧ 0 < m ∧ IsValidSystemParams μ lam ∧ IsCentrallyFeasible μ lam ∧
          α ∈ instanceUnstableScales μ lam} := by rfl

@[simp] theorem mem_globalUnstableScales {α : ℝ} :
    α ∈ globalUnstableScales ↔
      1 ≤ α ∧ ∃ (n m : ℕ) (μ : Fin m → ℝ) (lam : Fin n → ℝ),
        0 < n ∧ 0 < m ∧ IsValidSystemParams μ lam ∧ IsCentrallyFeasible μ lam ∧
          α ∈ instanceUnstableScales μ lam := by rfl

/-- Global Price of Anarchy of the patient queuing game across all valid centrally feasible
instances. -/
noncomputable def patientQueuingPoA : ℝ := sSup globalUnstableScales

theorem patientQueuingPoA_def : patientQueuingPoA = sSup globalUnstableScales := by rfl

end Papers.arxiv_2011_10205
