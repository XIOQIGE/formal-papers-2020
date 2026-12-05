module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guidan Yao, Ahmed M. Bedewy, Ness B.
   Shroff, "Battle between Rate and Error in Minimizing Age of Information", arXiv:2012.09351
   (v1), https://arxiv.org/abs/2012.09351. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2012_09351.CostEquivalence

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# General Multi-Rate Transmission Selection MDP and Verification Theorems

This module constructs the general $N$-rate status update MDP discussed in Section 5 of Guidan
Yao, Ahmed M. Bedewy, and Ness B. Shroff, *"Battle between Rate and
Error in Minimizing Age of Information"* (`arXiv:2012.09351v1`), proving its discounted Bellman
verification theorem, its average-cost Poisson verification theorem, and average-cost optimality
of the fastest rate when it simultaneously minimizes mean delay and
$\beta \le (\frac{1}{1 - p_{u_*}} + \frac{1}{2}) d_{u_*}$.

## Main declarations

- `MultiAgeState`, `MultiStationaryPolicy`, `MultiCausalPolicy`, `multiStepPMF`,
  `multiStepKernel`, `multiPathMeasure`: $N$-rate state space, policies, and Ionescu–Tulcea
  trajectory measure.
- `multiInstCost`, `multiDiscCostFrom`, `multiOptDiscCost`, `multiQVal`, `multiBellmanOp`,
  `multiAvgCostFrom`, `multiAvgCost`, `multiOptAvgCostFrom`, `multiOptAvgCost`: $N$-rate
  discounted and average-cost MDP objectives.
- `multiOptDiscCost_eq_of_bellman_fix`, `multiAvgCostFrom_eq_and_le_of_poisson`: Bellman and
  Poisson verification theorems for the $N$-rate MDP.
- `multiRate_fastest_avgOptimal_of_meanDelay_ge`: optimality of the fastest rate when it minimizes
  mean delay and $\beta \le (\frac{1}{1 - p_{u_*}} + \frac{1}{2}) d_{u_*}$.

## Source correspondence

- `simu_conclusion.tex` (Section 5 `\label{diss}`, lines 1–30).

## Formalization Notes

- Provides the genuine $N$-rate MDP carriers used in `MultiRateCounterexample.lean` to test the
  monotonicity claims in Section 5.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

@[expose] public section

namespace Papers.arxiv_2012_09351

private lemma succPMF_apply (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (b : Bool) :
    succPMF p hp₀ hp₁ b = if b then ENNReal.ofReal (1 - p) else ENNReal.ofReal p := rfl

private lemma meanDelay_eq (d p : ℝ) : meanDelay d p = d / (1 - p) := rfl

private lemma le_limsup_cesaro_of_tele {f : ℕ → ℝ} {g B U : ℝ}
    (hlow : ∀ n : ℕ, 1 ≤ n → g - B / (n : ℝ) ≤ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, f i)
    (hf : ∀ i, f i ≤ U) (hU : 0 ≤ U) :
    g ≤ Filter.limsup (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, f i) Filter.atTop := by
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, f i) := by
    refine Filter.isBoundedUnder_of_eventually_le (a := U)
      (Filter.Eventually.of_forall fun n ↦ ?_)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hU]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsum := (Finset.sum_le_sum fun i _ ↦ hf i).trans_eq
        (by simp : ∑ _ ∈ Finset.range n, U = (n : ℝ) * U)
      rw [one_div, inv_mul_eq_div, div_le_iff₀ hn_pos]; linarith
  have ht : Tendsto (fun n : ℕ ↦ g - B / (n : ℝ)) Filter.atTop (𝓝 g) := by
    simpa using (tendsto_const_nhds (x := g)).sub
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hlim := Filter.limsup_le_limsup (Filter.eventually_ge_atTop 1 |>.mono hlow)
    ht.isCoboundedUnder_le hbdd
  rwa [ht.limsup_eq] at hlim

private lemma hlow_of_tele {f : ℕ → ℝ} {g h0 B : ℝ} {hval : ℕ → ℝ}
    (htele : ∀ n : ℕ, (n : ℝ) * g + h0 - hval n ≤ ∑ i ∈ Finset.range n, f i)
    (hbd : ∀ n : ℕ, |hval n| ≤ B - |h0|) :
    ∀ n : ℕ, 1 ≤ n → g - B / (n : ℝ) ≤ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, f i := by
  intro n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 := mul_le_mul_of_nonneg_left (htele n) (div_nonneg zero_le_one hn_pos.le)
  have hbn := (abs_le.mp (hbd n)).2
  have hb0 := (abs_le.mp (le_rfl : |h0| ≤ |h0|)).1
  have heq : (1 / (n : ℝ)) * ((n : ℝ) * g + h0 - hval n) + B / (n : ℝ) =
      g + (B + h0 - hval n) / (n : ℝ) := by field_simp [hn_pos.ne']; ring
  have hdiff : g - B / (n : ℝ) ≤ (1 / (n : ℝ)) * ((n : ℝ) * g + h0 - hval n) := by
    rw [sub_le_iff_le_add, heq, le_add_iff_nonneg_right]
    exact div_nonneg (by linarith) hn_pos.le
  exact hdiff.trans h1


section MultiRateMDPAndErratum3

/-- Multi-rate discrete age state space
$\mathcal{S}_N = \{\sum_{j=0}^{N-1} c_j d_j : c_j \in \mathbb{N}\}$ for $N$ rates. -/
def MultiAgeState {N : ℕ} (d : Fin N → ℝ) : Type :=
  {a : ℝ // ∃ c : Fin N → ℕ, a = ∑ j : Fin N, (c j : ℝ) * d j}

instance {N : ℕ} (d : Fin N → ℝ) : CoeOut (MultiAgeState d) ℝ where coe a := a.1
noncomputable instance {N : ℕ} (d : Fin N → ℝ) : LinearOrder (MultiAgeState d) :=
  Subtype.instLinearOrder _
instance {N : ℕ} (d : Fin N → ℝ) : Zero (MultiAgeState d) where
  zero := ⟨0, fun _ ↦ 0, by simp⟩
instance {N : ℕ} (d : Fin N → ℝ) : Inhabited (MultiAgeState d) where default := 0
instance {N : ℕ} (d : Fin N → ℝ) : MeasurableSpace (MultiAgeState d) :=
  Subtype.instMeasurableSpace
instance {N : ℕ} (d : Fin N → ℝ) : MeasurableSingletonClass (MultiAgeState d) :=
  Subtype.instMeasurableSingletonClass

instance {N : ℕ} (d : Fin N → ℝ) : Countable (MultiAgeState d) := by
  classical
  refine Function.Injective.countable (f := fun a : MultiAgeState d ↦ a.2.choose) ?_
  intro a b hab
  exact Subtype.ext (a.2.choose_spec.trans ((congrArg (fun c : Fin N → ℕ ↦
    ∑ j : Fin N, (c j : ℝ) * d j) hab).trans b.2.choose_spec.symm))

/-- Extensionality for `MultiAgeState` via its underlying real age value. -/
@[ext] lemma MultiAgeState.ext {N : ℕ} {d : Fin N → ℝ} {a b : MultiAgeState d}
    (h : (a : ℝ) = b) : a = b := Subtype.ext h

/-- The underlying real value of the zero `MultiAgeState` is `0`. -/
lemma MultiAgeState.coe_zero {N : ℕ} (d : Fin N → ℝ) :
    ((0 : MultiAgeState d) : ℝ) = 0 := rfl

/-- Coercion to `ℝ` reflects and preserves `≤` on `MultiAgeState`. -/
@[simp, grind =] lemma MultiAgeState.coe_le_coe {N : ℕ} {d : Fin N → ℝ}
    {a b : MultiAgeState d} : ((a : ℝ) ≤ (b : ℝ)) ↔ a ≤ b := Iff.rfl

/-- Coercion to `ℝ` reflects and preserves `<` on `MultiAgeState`. -/
@[simp, grind =] lemma MultiAgeState.coe_lt_coe {N : ℕ} {d : Fin N → ℝ}
    {a b : MultiAgeState d} : ((a : ℝ) < (b : ℝ)) ↔ a < b := Iff.rfl

/-- Post-delivery reset state $d_u \in \mathcal{S}_N$. -/
def MultiAgeState.ofDelay {N : ℕ} (d : Fin N → ℝ) (u : Fin N) : MultiAgeState d :=
  ⟨d u, fun j ↦ if j = u then 1 else 0, by simp⟩

/-- Real value of `MultiAgeState.ofDelay d u`. -/
@[simp, grind =] lemma MultiAgeState.coe_ofDelay {N : ℕ} (d : Fin N → ℝ) (u : Fin N) :
    (MultiAgeState.ofDelay d u : ℝ) = d u := rfl

/-- Post-failure incremented state $a + d_u \in \mathcal{S}_N$. -/
def MultiAgeState.addDelay {N : ℕ} (d : Fin N → ℝ) (a : MultiAgeState d) (u : Fin N) :
    MultiAgeState d :=
  ⟨(a : ℝ) + d u, by
    rcases a with ⟨x, c, rfl⟩
    refine ⟨fun j ↦ c j + if j = u then 1 else 0, ?_⟩
    simp only [Nat.cast_add, add_mul, Finset.sum_add_distrib]
    simp⟩

/-- Real value of `MultiAgeState.addDelay d a u`. -/
@[simp, grind =] lemma MultiAgeState.coe_addDelay {N : ℕ} (d : Fin N → ℝ)
    (a : MultiAgeState d) (u : Fin N) : (MultiAgeState.addDelay d a u : ℝ) = (a : ℝ) + d u := rfl

/-- One-step multi-rate age transition (`true` resets to $d_u$; `false` adds $d_u$ to $a$). -/
def MultiAgeState.step {N : ℕ} (d : Fin N → ℝ) (a : MultiAgeState d) (u : Fin N)
    (succ : Bool) : MultiAgeState d :=
  if succ then MultiAgeState.ofDelay d u else MultiAgeState.addDelay d a u

/-- Successful delivery resets `MultiAgeState.step` to `ofDelay d u`. -/
@[simp, grind =] lemma MultiAgeState.step_true {N : ℕ} (d : Fin N → ℝ)
    (a : MultiAgeState d) (u : Fin N) :
    MultiAgeState.step d a u true = MultiAgeState.ofDelay d u := rfl

/-- Failed delivery increments `MultiAgeState.step` to `addDelay d a u`. -/
@[simp, grind =] lemma MultiAgeState.step_false {N : ℕ} (d : Fin N → ℝ)
    (a : MultiAgeState d) (u : Fin N) :
    MultiAgeState.step d a u false = MultiAgeState.addDelay d a u := rfl

/-- Nonnegativity of every state in `MultiAgeState d` when all delays are nonnegative. -/
lemma MultiAgeState.nonneg {N : ℕ} {d : Fin N → ℝ} (hd : ∀ j, 0 ≤ d j) (a : MultiAgeState d) :
    0 ≤ (a : ℝ) := by
  rcases a with ⟨x, c, rfl⟩
  change 0 ≤ ∑ j : Fin N, (c j : ℝ) * d j
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hd j)

/-- Every bounded sublevel set of `MultiAgeState d` is finite when all delays are positive. -/
theorem MultiAgeState.finite_le {N : ℕ} {d : Fin N → ℝ} (hd : ∀ j, 0 < d j) (M : ℝ) :
    Set.Finite {a : MultiAgeState d | (a : ℝ) ≤ M} := by
  classical
  have hbound : ∀ j : Fin N, ∃ K : ℕ, M / d j < K := fun j ↦ exists_nat_gt (M / d j)
  let K : Fin N → ℕ := fun j ↦ (hbound j).choose
  let S : Finset (Fin N → ℕ) := Fintype.piFinset fun j ↦ Finset.range (K j)
  let f : (Fin N → ℕ) → MultiAgeState d := fun c ↦ ⟨∑ j : Fin N, (c j : ℝ) * d j, c, rfl⟩
  refine (S.finite_toSet.image f).subset ?_
  rintro ⟨x, c, rfl⟩ hx
  refine ⟨c, Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr ?_),
    Subtype.ext rfl⟩
  have hj_le : (c j : ℝ) * d j ≤ ∑ i : Fin N, (c i : ℝ) * d i :=
    Finset.single_le_sum (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hd i).le) (Finset.mem_univ j)
  have hlt : (c j : ℝ) < K j :=
    ((le_div_iff₀ (hd j)).mpr (hj_le.trans hx)).trans_lt (hbound j).choose_spec
  exact (@Nat.cast_lt ℝ _ _ _ _).mp hlt

/-- Stationary deterministic policy for the $N$-rate MDP. -/
abbrev MultiStationaryPolicy {N : ℕ} (d : Fin N → ℝ) : Type := MultiAgeState d → Fin N

/-- History-dependent causal policy for the $N$-rate MDP. -/
@[ext]
structure MultiCausalPolicy {N : ℕ} (d : Fin N → ℝ) where
  /-- Randomized action selection rule at stage $0$ given the initial age state. -/
  initRule : MultiAgeState d → PMF (Fin N)
  /-- Randomized action selection rule at stage $n + 1$ given history up to $n$ and current age. -/
  stepRule : (n : ℕ) → (Π _ : Finset.Iic n, MultiAgeState d × Fin N) →
    MultiAgeState d → PMF (Fin N)

/-- Embed a stationary $N$-rate policy as a causal policy. -/
noncomputable def MultiStationaryPolicy.toCausalPolicy {N : ℕ} {d : Fin N → ℝ}
    (π : MultiStationaryPolicy d) : MultiCausalPolicy d where
  initRule a := PMF.pure (π a)
  stepRule _ _ a := PMF.pure (π a)

/-- Initial action rule of an embedded stationary $N$-rate policy. -/
@[simp, grind =] lemma MultiStationaryPolicy.toCausalPolicy_initRule {N : ℕ} {d : Fin N → ℝ}
    (π : MultiStationaryPolicy d) (a : MultiAgeState d) :
    π.toCausalPolicy.initRule a = PMF.pure (π a) := rfl

/-- Step action rule of an embedded stationary $N$-rate policy. -/
@[simp, grind =] lemma MultiStationaryPolicy.toCausalPolicy_stepRule {N : ℕ} {d : Fin N → ℝ}
    (π : MultiStationaryPolicy d) (n : ℕ)
    (h : Π _ : Finset.Iic n, MultiAgeState d × Fin N) (a : MultiAgeState d) :
    π.toCausalPolicy.stepRule n h a = PMF.pure (π a) := rfl

noncomputable instance {N : ℕ} [NeZero N] (d : Fin N → ℝ) : Inhabited (MultiCausalPolicy d) where
  default := MultiStationaryPolicy.toCausalPolicy (fun _ ↦ 0)

/-- One-step transition `PMF` for the controlled $N$-rate chain. -/
noncomputable def multiStepPMF {N : ℕ} (d p : Fin N → ℝ)
    (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∀ j, p j ≤ 1) (π : MultiCausalPolicy d) (n : ℕ)
    (h : Π _ : Finset.Iic n, MultiAgeState d × Fin N) : PMF (MultiAgeState d × Fin N) :=
  let cur := h ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  (succPMF (p cur.2) (hp₀ cur.2) (hp₁ cur.2)).bind fun b ↦
    let a' := MultiAgeState.step d cur.1 cur.2 b
    (π.stepRule n h a').map fun u' ↦ (a', u')

/-- One-step Markov kernel for the $N$-rate controlled chain. -/
noncomputable def multiStepKernel {N : ℕ} (d p : Fin N → ℝ)
    (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∀ j, p j ≤ 1) (π : MultiCausalPolicy d) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, MultiAgeState d × Fin N) (MultiAgeState d × Fin N) :=
  Kernel.ofFunOfCountable fun h ↦ (multiStepPMF d p hp₀ hp₁ π n h).toMeasure

instance {N : ℕ} (d p : Fin N → ℝ) (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∀ j, p j ≤ 1)
    (π : MultiCausalPolicy d) (n : ℕ) :
    IsMarkovKernel (multiStepKernel d p hp₀ hp₁ π n) :=
  ⟨fun _ ↦ PMF.toMeasure.isProbabilityMeasure _⟩

/-- Ionescu–Tulcea trajectory measure $\mathbb{P}_{\pi, a_0}$ for the $N$-rate MDP. -/
noncomputable def multiPathMeasure {N : ℕ} (d p : Fin N → ℝ)
    (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∀ j, p j ≤ 1)
    (π : MultiCausalPolicy d) (a₀ : MultiAgeState d) :
    Measure (Π _ : ℕ, MultiAgeState d × Fin N) :=
  Kernel.trajMeasure ((π.initRule a₀).toMeasure.map (fun u ↦ (a₀, u)))
    (multiStepKernel d p hp₀ hp₁ π)

instance {N : ℕ} (d p : Fin N → ℝ) (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∀ j, p j ≤ 1)
    (π : MultiCausalPolicy d) (a₀ : MultiAgeState d) :
    IsProbabilityMeasure (multiPathMeasure d p hp₀ hp₁ π a₀) := by
  have hmap : Measurable (fun u : Fin N ↦ (a₀, u)) := measurable_const.prodMk measurable_id
  have _ : IsProbabilityMeasure ((π.initRule a₀).toMeasure.map (fun u ↦ (a₀, u))) :=
    ⟨by rw [Measure.map_apply hmap MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [multiPathMeasure]; infer_instance

/-- Instantaneous $N$-rate stage cost $C(a, u) = (a - \beta) d_u + \frac{1}{2} d_u^2$. -/
noncomputable def multiInstCost {N : ℕ} (d : Fin N → ℝ) (a : MultiAgeState d)
    (u : Fin N) (β : ℝ) : ℝ :=
  ((a : ℝ) - β) * d u + 1 / 2 * (d u) ^ 2

/-- Definitional unfolding equation for `multiInstCost`. -/
lemma multiInstCost_def {N : ℕ} (d : Fin N → ℝ) (a : MultiAgeState d)
    (u : Fin N) (β : ℝ) :
    multiInstCost d a u β = ((a : ℝ) - β) * d u + 1 / 2 * (d u) ^ 2 := rfl

/-- $\alpha$-discounted expected cost $V^\alpha(a_0; \pi)$ for the $N$-rate MDP. -/
noncomputable def multiDiscCostFrom {N : ℕ} (d p : Fin N → ℝ)
    (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∀ j, p j ≤ 1)
    (π : MultiCausalPolicy d) (a₀ : MultiAgeState d) (β α : ℝ) : ℝ :=
  Filter.limsup (fun n : ℕ ↦
    ∑ i ∈ Finset.range n, α ^ i *
      ∫ ω, multiInstCost d (ω i).1 (ω i).2 β ∂(multiPathMeasure d p hp₀ hp₁ π a₀)) Filter.atTop

/-- Optimal $\alpha$-discounted cost $V^\alpha(a_0) = \inf_\pi V^\alpha(a_0; \pi)$. -/
noncomputable def multiOptDiscCost {N : ℕ} (d p : Fin N → ℝ)
    (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∀ j, p j ≤ 1) (a₀ : MultiAgeState d) (β α : ℝ) : ℝ :=
  ⨅ π : MultiCausalPolicy d, multiDiscCostFrom d p hp₀ hp₁ π a₀ β α

/-- $N$-rate Bellman Q-factor $Q^\alpha(a, u)$ with respect to value function `f`. -/
noncomputable def multiQVal {N : ℕ} (d p : Fin N → ℝ) (β α : ℝ)
    (f : MultiAgeState d → ℝ) (a : MultiAgeState d) (u : Fin N) : ℝ :=
  multiInstCost d a u β +
    α * p u * f (MultiAgeState.addDelay d a u) +
    α * (1 - p u) * f (MultiAgeState.ofDelay d u)

/-- Definitional unfolding equation for `multiQVal`. -/
lemma multiQVal_def {N : ℕ} (d p : Fin N → ℝ) (β α : ℝ)
    (f : MultiAgeState d → ℝ) (a : MultiAgeState d) (u : Fin N) :
    multiQVal d p β α f a u =
      multiInstCost d a u β +
        α * p u * f (MultiAgeState.addDelay d a u) +
        α * (1 - p u) * f (MultiAgeState.ofDelay d u) := rfl

/-- $N$-rate Bellman optimality operator
$(T^\alpha f)(a) = \min_{u \in \mathrm{Fin}\,N} Q^\alpha(a, u)$. -/
noncomputable def multiBellmanOp {N : ℕ} [NeZero N] (d p : Fin N → ℝ) (β α : ℝ)
    (f : MultiAgeState d → ℝ) (a : MultiAgeState d) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun u ↦ multiQVal d p β α f a u)

/-- Definitional unfolding equation for `multiBellmanOp`. -/
lemma multiBellmanOp_def {N : ℕ} [NeZero N] (d p : Fin N → ℝ) (β α : ℝ)
    (f : MultiAgeState d → ℝ) (a : MultiAgeState d) :
    multiBellmanOp d p β α f a =
      Finset.univ.inf' Finset.univ_nonempty (fun u ↦ multiQVal d p β α f a u) := rfl

/-- Average cost from `a₀` in the $N$-rate MDP. -/
noncomputable def multiAvgCostFrom {N : ℕ} (d p : Fin N → ℝ)
    (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∀ j, p j ≤ 1)
    (π : MultiCausalPolicy d) (a₀ : MultiAgeState d) (β : ℝ) : ℝ :=
  Filter.limsup (fun n : ℕ ↦
    (1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
      ∫ ω, multiInstCost d (ω i).1 (ω i).2 β ∂(multiPathMeasure d p hp₀ hp₁ π a₀)) Filter.atTop

/-- Average cost starting from $0$ in the $N$-rate MDP. -/
noncomputable def multiAvgCost {N : ℕ} (d p : Fin N → ℝ)
    (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∀ j, p j ≤ 1) (π : MultiCausalPolicy d) (β : ℝ) : ℝ :=
  multiAvgCostFrom d p hp₀ hp₁ π 0 β

/-- Optimal average cost from `a₀` in the $N$-rate MDP. -/
noncomputable def multiOptAvgCostFrom {N : ℕ} (d p : Fin N → ℝ)
    (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∀ j, p j ≤ 1) (a₀ : MultiAgeState d) (β : ℝ) : ℝ :=
  ⨅ π : MultiCausalPolicy d, multiAvgCostFrom d p hp₀ hp₁ π a₀ β

/-- Optimal average cost starting from $0$ in the $N$-rate MDP. -/
noncomputable def multiOptAvgCost {N : ℕ} (d p : Fin N → ℝ)
    (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∀ j, p j ≤ 1) (β : ℝ) : ℝ :=
  multiOptAvgCostFrom d p hp₀ hp₁ 0 β

private lemma multi_integral_stepPMF {N : ℕ} (d p : Fin N → ℝ)
    (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∀ j, p j ≤ 1) (π : MultiCausalPolicy d) (n : ℕ)
    (h : Π _ : Finset.Iic n, MultiAgeState d × Fin N) (f : MultiAgeState d × Fin N → ℝ) :
    let cur := h ⟨n, Finset.mem_Iic.mpr le_rfl⟩
    ∫ y, f y ∂(multiStepPMF d p hp₀ hp₁ π n h).toMeasure =
      (1 - p cur.2) * (∑ u' : Fin N,
        ((π.stepRule n h (MultiAgeState.ofDelay d cur.2)) u').toReal *
          f (MultiAgeState.ofDelay d cur.2, u')) +
      p cur.2 * (∑ u' : Fin N,
        ((π.stepRule n h (MultiAgeState.addDelay d cur.1 cur.2)) u').toReal *
          f (MultiAgeState.addDelay d cur.1 cur.2, u')) := by
  intro cur; set q := p cur.2; set a₁ := MultiAgeState.ofDelay d cur.2
  set a₂ := MultiAgeState.addDelay d cur.1 cur.2
  have hm1 : Measurable (fun u' : Fin N ↦ (a₁, u')) := measurable_const.prodMk measurable_id
  have hm2 : Measurable (fun u' : Fin N ↦ (a₂, u')) := measurable_const.prodMk measurable_id
  have _ : IsProbabilityMeasure ((π.stepRule n h a₁).toMeasure.map (fun u' ↦ (a₁, u'))) :=
    ⟨by rw [Measure.map_apply hm1 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure ((π.stepRule n h a₂).toMeasure.map (fun u' ↦ (a₂, u'))) :=
    ⟨by rw [Measure.map_apply hm2 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hf₁ : Integrable f ((π.stepRule n h a₁).toMeasure.map (fun u' ↦ (a₁, u'))) := by
    rw [integrable_map_measure (measurable_of_countable f).aestronglyMeasurable hm1.aemeasurable]
    exact Integrable.of_finite
  have hf₂ : Integrable f ((π.stepRule n h a₂).toMeasure.map (fun u' ↦ (a₂, u'))) := by
    rw [integrable_map_measure (measurable_of_countable f).aestronglyMeasurable hm2.aemeasurable]
    exact Integrable.of_finite
  have hmeas : (multiStepPMF d p hp₀ hp₁ π n h).toMeasure =
      ENNReal.ofReal (1 - q) • ((π.stepRule n h a₁).toMeasure.map (fun u' ↦ (a₁, u'))) +
      ENNReal.ofReal q • ((π.stepRule n h a₂).toMeasure.map (fun u' ↦ (a₂, u'))) := by
    ext s hs
    rw [multiStepPMF, PMF.toMeasure_bind_apply _ _ s hs, tsum_fintype, Fintype.sum_bool]
    simp only [add_apply, smul_apply, smul_eq_mul, succPMF_apply, ↓reduceIte, Bool.false_eq_true,
      MultiAgeState.step_true, MultiAgeState.step_false, cur, q, a₁, a₂]
    rw [(π.stepRule n h a₁).toMeasure_map _ hm1, (π.stepRule n h a₂).toMeasure_map _ hm2]
  rw [hmeas, integral_add_measure (hf₁.smul_measure ENNReal.ofReal_ne_top)
    (hf₂.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure]
  change (ENNReal.ofReal (1 - q)).toReal •
      (∫ x, f x ∂((π.stepRule n h a₁).toMeasure.map (fun u' ↦ (a₁, u')))) +
    (ENNReal.ofReal q).toReal •
      (∫ x, f x ∂((π.stepRule n h a₂).toMeasure.map (fun u' ↦ (a₂, u')))) = _
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (hp₁ cur.2)), ENNReal.toReal_ofReal (hp₀ cur.2),
    integral_map hm1.aemeasurable (measurable_of_countable f).aestronglyMeasurable,
    integral_map hm2.aemeasurable (measurable_of_countable f).aestronglyMeasurable,
    PMF.integral_eq_sum, PMF.integral_eq_sum]
  simp only [smul_eq_mul, q, a₁, a₂]

private lemma multi_pathMeasure_map_zero {N : ℕ} (d p : Fin N → ℝ)
    (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∀ j, p j ≤ 1)
    (π : MultiCausalPolicy d) (a₀ : MultiAgeState d) :
    (multiPathMeasure d p hp₀ hp₁ π a₀).map (fun ω ↦ ω 0) =
      (π.initRule a₀).toMeasure.map (fun u ↦ (a₀, u)) := by
  let μ₀ := (π.initRule a₀).toMeasure.map (fun u ↦ (a₀, u))
  let κ := multiStepKernel d p hp₀ hp₁ π
  have hg : Measurable (fun h : Π i : Finset.Iic 0,
      (fun _ : ℕ ↦ MultiAgeState d × Fin N) i ↦ h ⟨0, Finset.mem_Iic.mpr le_rfl⟩) :=
    measurable_pi_apply _
  have hf : Measurable (Preorder.frestrictLe (π := fun _ : ℕ ↦ MultiAgeState d × Fin N) 0) :=
    Preorder.measurable_frestrictLe 0
  change (Kernel.trajMeasure μ₀ κ).map ((fun h ↦ h ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘
    Preorder.frestrictLe (π := fun _ : ℕ ↦ MultiAgeState d × Fin N) 0) = μ₀
  rw [← Measure.map_map hg hf]
  have hfr : (Kernel.trajMeasure μ₀ κ).map
      (Preorder.frestrictLe (π := fun _ : ℕ ↦ MultiAgeState d × Fin N) 0) =
      μ₀.map (MeasurableEquiv.piUnique
        (fun i : Finset.Iic 0 ↦ (fun _ : ℕ ↦ MultiAgeState d × Fin N) i)).symm := by
    rw [Kernel.trajMeasure, Measure.map_comp _ _ hf, Kernel.traj_map_frestrictLe,
      Kernel.partialTraj_self]; simp only [Kernel.id]
    rw [Measure.deterministic_comp_eq_map, Measure.map_id]
  rw [hfr, Measure.map_map hg (MeasurableEquiv.measurable _)]
  have hid : ((fun h : Π i : Finset.Iic 0, (fun _ : ℕ ↦ MultiAgeState d × Fin N) i ↦
      h ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘ (MeasurableEquiv.piUnique
      (fun i : Finset.Iic 0 ↦ (fun _ : ℕ ↦ MultiAgeState d × Fin N) i)).symm) = id := by
    ext x : 1; rfl
  rw [hid, Measure.map_id]

private lemma multi_pathMeasure_compProd {N : ℕ} (d p : Fin N → ℝ)
    (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∀ j, p j ≤ 1)
    (π : MultiCausalPolicy d) (a₀ : MultiAgeState d) (n : ℕ) :
    (multiPathMeasure d p hp₀ hp₁ π a₀).map
      (Preorder.frestrictLe (π := fun _ : ℕ ↦ MultiAgeState d × Fin N) n) ⊗ₘ
      multiStepKernel d p hp₀ hp₁ π n =
    (multiPathMeasure d p hp₀ hp₁ π a₀).map
      (fun ω : Π _ : ℕ, MultiAgeState d × Fin N ↦ (Preorder.frestrictLe n ω, ω (n + 1))) :=
  Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure

private lemma multi_ae_pmf_of_forall {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (q : PMF α) {P : α → Prop} (hP : ∀ y, q y ≠ 0 → P y) : ∀ᵐ y ∂q.toMeasure, P y := by
  rw [ae_iff, q.toMeasure_apply MeasurableSet.of_discrete, tsum_eq_zero_iff]
  intro y; by_cases hy : P y
  · simp [hy]
  · rw [Set.indicator_of_mem hy]; exact not_not.mp (not_imp_not.mpr (hP y) hy)

private lemma multiStepPMF_apply_ne_zero {N : ℕ} (d p : Fin N → ℝ)
    (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∀ j, p j ≤ 1) (π : MultiCausalPolicy d) (n : ℕ)
    (h : Π _ : Finset.Iic n, MultiAgeState d × Fin N) {y : MultiAgeState d × Fin N}
    (hy : multiStepPMF d p hp₀ hp₁ π n h y ≠ 0) :
    ∃ (b : Bool) (u' : Fin N),
      let cur := h ⟨n, Finset.mem_Iic.mpr le_rfl⟩
      y = (MultiAgeState.step d cur.1 cur.2 b, u') ∧
      (π.stepRule n h (MultiAgeState.step d cur.1 cur.2 b)) u' ≠ 0 := by
  rw [multiStepPMF, PMF.bind_apply] at hy
  by_contra! hnot; apply hy; rw [tsum_eq_zero_iff]; intro b; rw [PMF.map_apply]
  have hzero : (∑' u' : Fin N, if y = (MultiAgeState.step d (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1
      (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2 b, u') then
      (π.stepRule n h (MultiAgeState.step d (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1
        (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2 b)) u' else 0) = 0 := by
    rw [tsum_eq_zero_iff]; intro u'
    by_cases heq : y = (MultiAgeState.step d (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1
        (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2 b, u')
    · simp [heq, not_not.mp fun hne ↦ hnot b u' ⟨heq, hne⟩]
    · simp [heq]
  exact mul_eq_zero_of_right _ (by convert hzero)

private lemma multi_ae_age_le {N : ℕ} {d p : Fin N → ℝ} (hd : ∀ j, 0 < d j)
    (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∀ j, p j ≤ 1)
    (π : MultiCausalPolicy d) (a₀ : MultiAgeState d) {dmax : ℝ} (hdmax : ∀ j, d j ≤ dmax) :
    ∀ᵐ ω ∂(multiPathMeasure d p hp₀ hp₁ π a₀), ∀ n : ℕ, ((ω n).1 : ℝ) ≤ (a₀ : ℝ) + n * dmax := by
  let μ := multiPathMeasure d p hp₀ hp₁ π a₀
  have h0 : ∀ᵐ ω ∂μ, (ω 0).1 = a₀ := by
    have hmap : Measurable (fun u : Fin N ↦ (a₀, u)) := measurable_const.prodMk measurable_id
    have hm : ∀ᵐ x ∂((π.initRule a₀).toMeasure.map (fun u ↦ (a₀, u))), x.1 = a₀ := by
      rw [ae_map_iff hmap.aemeasurable (measurableSet_eq_fun measurable_fst measurable_const)]
      exact Filter.Eventually.of_forall fun _ ↦ rfl
    rw [← multi_pathMeasure_map_zero] at hm
    exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable hm
  have hstep : ∀ n : ℕ, ∀ᵐ ω ∂μ, ((ω (n + 1)).1 : ℝ) ≤ ((ω n).1 : ℝ) + dmax := fun n ↦ by
    have h_ae : ∀ᵐ q ∂(μ.map (Preorder.frestrictLe n) ⊗ₘ multiStepKernel d p hp₀ hp₁ π n),
        (q.2.1 : ℝ) ≤ ((q.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1 : ℝ) + dmax := by
      refine Measure.ae_compProd_of_ae_ae MeasurableSet.of_discrete
        (Filter.Eventually.of_forall fun h ↦ multi_ae_pmf_of_forall _ fun y hy ↦ ?_)
      rcases multiStepPMF_apply_ne_zero d p hp₀ hp₁ π n h hy with ⟨b, u', rfl, _⟩
      have ha := MultiAgeState.nonneg (fun j ↦ (hd j).le) (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1
      have hdl := hdmax (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2
      cases b <;> simp <;> linarith
    rw [multi_pathMeasure_compProd] at h_ae
    exact ae_of_ae_map ((Preorder.measurable_frestrictLe n).prodMk
      (measurable_pi_apply (n + 1))).aemeasurable h_ae
  filter_upwards [h0, ae_all_iff.mpr hstep] with ω hω0 hωs
  intro n; induction n with
  | zero => simp [hω0]
  | succ n ih => have := hωs n; push_cast; linarith

private lemma multi_integrable_step_fn {N : ℕ} [NeZero N] {d p : Fin N → ℝ} (hd : ∀ j, 0 < d j)
    (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∀ j, p j ≤ 1)
    (π : MultiCausalPolicy d) (a₀ : MultiAgeState d)
    (n : ℕ) (f : MultiAgeState d × Fin N → ℝ) :
    Integrable (fun ω ↦ f (ω n)) (multiPathMeasure d p hp₀ hp₁ π a₀) := by
  let dmax : ℝ := Finset.univ.sup' Finset.univ_nonempty d
  have hdmax : ∀ j, d j ≤ dmax := fun j ↦ Finset.le_sup' d (Finset.mem_univ j)
  have hfin := MultiAgeState.finite_le hd ((a₀ : ℝ) + n * dmax)
  let S : Finset (MultiAgeState d × Fin N) := hfin.toFinset ×ˢ Finset.univ
  have ha₀_mem : (a₀, (0 : Fin N)) ∈ S := Finset.mem_product.mpr ⟨hfin.mem_toFinset.mpr
    (by have : 0 ≤ (n : ℝ) * dmax := mul_nonneg (Nat.cast_nonneg n) ((hd 0).le.trans (hdmax 0))
        change (a₀ : ℝ) ≤ (a₀ : ℝ) + (n : ℝ) * dmax; linarith), Finset.mem_univ _⟩
  refine Integrable.of_bound
    ((measurable_of_countable f).comp (measurable_pi_apply n)).aestronglyMeasurable
    (S.sup' ⟨(a₀, 0), ha₀_mem⟩ (fun x ↦ ‖f x‖)) ?_
  filter_upwards [multi_ae_age_le hd hp₀ hp₁ π a₀ hdmax] with ω hω
  exact Finset.le_sup' (fun x ↦ ‖f x‖)
    (Finset.mem_product.mpr ⟨hfin.mem_toFinset.mpr (hω n), Finset.mem_univ _⟩)

private lemma multi_integral_init_step {N : ℕ} (d p : Fin N → ℝ)
    (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∀ j, p j ≤ 1)
    (π : MultiCausalPolicy d) (a₀ : MultiAgeState d) (f : MultiAgeState d × Fin N → ℝ) :
    ∫ ω, f (ω 0) ∂(multiPathMeasure d p hp₀ hp₁ π a₀) =
      ∑ u : Fin N, ((π.initRule a₀) u).toReal * f (a₀, u) := by
  rw [← integral_map (measurable_pi_apply 0).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable, multi_pathMeasure_map_zero]
  have hmap : Measurable (fun u : Fin N ↦ (a₀, u)) := measurable_const.prodMk measurable_id
  rw [integral_map hmap.aemeasurable (measurable_of_countable f).aestronglyMeasurable,
    PMF.integral_eq_sum]
  simp only [smul_eq_mul]

private lemma multi_integral_state_next_step {N : ℕ} [NeZero N] {d p : Fin N → ℝ}
    (hd : ∀ j, 0 < d j) (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∀ j, p j ≤ 1)
    (π : MultiCausalPolicy d) (a₀ : MultiAgeState d) (n : ℕ) (g : MultiAgeState d → ℝ) :
    ∫ ω, g (ω (n + 1)).1 ∂(multiPathMeasure d p hp₀ hp₁ π a₀) =
      ∫ ω, (1 - p (ω n).2) * g (MultiAgeState.ofDelay d (ω n).2) +
        p (ω n).2 * g (MultiAgeState.addDelay d (ω n).1 (ω n).2)
        ∂(multiPathMeasure d p hp₀ hp₁ π a₀) := by
  let μ := multiPathMeasure d p hp₀ hp₁ π a₀
  let κ := multiStepKernel d p hp₀ hp₁ π
  let hmap : (Π _ : ℕ, MultiAgeState d × Fin N) →
      (Π _ : Finset.Iic n, MultiAgeState d × Fin N) × (MultiAgeState d × Fin N) :=
    fun ω ↦ (Preorder.frestrictLe n ω, ω (n + 1))
  have hg : Measurable hmap :=
    (Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
  have hae : AEStronglyMeasurable (fun q :
      (Π _ : Finset.Iic n, MultiAgeState d × Fin N) × (MultiAgeState d × Fin N) ↦ g q.2.1)
      (μ.map hmap) := (measurable_of_countable _).aestronglyMeasurable
  have hint_prod : Integrable (fun q :
      (Π _ : Finset.Iic n, MultiAgeState d × Fin N) × (MultiAgeState d × Fin N) ↦ g q.2.1)
      (μ.map (Preorder.frestrictLe n) ⊗ₘ κ n) := by
    rw [multi_pathMeasure_compProd, integrable_map_measure hae hg.aemeasurable]
    exact multi_integrable_step_fn hd hp₀ hp₁ π a₀ (n + 1) (fun q ↦ g q.1)
  have h1 : ∫ ω, g (ω (n + 1)).1 ∂μ =
      ∫ h, (∫ y, g y.1 ∂(κ n h)) ∂(μ.map (Preorder.frestrictLe n)) := by
    rw [← Measure.integral_compProd hint_prod, multi_pathMeasure_compProd,
      integral_map hg.aemeasurable hae]
  rw [h1, integral_map (Preorder.measurable_frestrictLe n).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  congr 1 with ω
  refine (multi_integral_stepPMF d p hp₀ hp₁ π n (Preorder.frestrictLe n ω)
    (fun q ↦ g q.1)).trans ?_
  have hsum : ∀ q : PMF (Fin N), (∑ u' : Fin N, (q u').toReal) = 1 := fun q ↦ by
    have hts := q.tsum_coe; rw [tsum_fintype] at hts
    rw [← ENNReal.toReal_sum (fun u' _ ↦ PMF.apply_ne_top q u'), hts, ENNReal.toReal_one]
  simp_rw [← Finset.sum_mul, hsum, one_mul]; rfl

private lemma multi_integral_init_state {N : ℕ} (d p : Fin N → ℝ)
    (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∀ j, p j ≤ 1) (π : MultiCausalPolicy d)
    (a₀ : MultiAgeState d) (f : MultiAgeState d → ℝ) :
    ∫ ω, f (ω 0).1 ∂(multiPathMeasure d p hp₀ hp₁ π a₀) = f a₀ := by
  rw [multi_integral_init_step d p hp₀ hp₁ π a₀ (fun q ↦ f q.1)]
  have hts := (π.initRule a₀).tsum_coe; rw [tsum_fintype] at hts
  have hsum : (∑ u : Fin N, ((π.initRule a₀) u).toReal) = 1 := by
    rw [← ENNReal.toReal_sum (fun u _ ↦ PMF.apply_ne_top _ u), hts, ENNReal.toReal_one]
  simp_rw [← Finset.sum_mul, hsum, one_mul]

private lemma multi_integral_init_stationary {N : ℕ} (d p : Fin N → ℝ)
    (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∀ j, p j ≤ 1) (π : MultiStationaryPolicy d)
    (a₀ : MultiAgeState d) (f : MultiAgeState d × Fin N → ℝ) :
    ∫ ω, f (ω 0) ∂(multiPathMeasure d p hp₀ hp₁ π.toCausalPolicy a₀) = f (a₀, π a₀) := by
  rw [multi_integral_init_step]
  simp only [MultiStationaryPolicy.toCausalPolicy_initRule, PMF.pure_apply,
    apply_ite ENNReal.toReal, ENNReal.toReal_one, ENNReal.toReal_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma multi_ae_stationary_action_eq {N : ℕ} {d p : Fin N → ℝ}
    (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∀ j, p j ≤ 1)
    (π : MultiStationaryPolicy d) (a₀ : MultiAgeState d) :
    ∀ᵐ ω ∂(multiPathMeasure d p hp₀ hp₁ π.toCausalPolicy a₀), ∀ n : ℕ, (ω n).2 = π (ω n).1 := by
  let μ := multiPathMeasure d p hp₀ hp₁ π.toCausalPolicy a₀
  have h0 : ∀ᵐ ω ∂μ, (ω 0).2 = π (ω 0).1 := by
    have hmap : Measurable (fun u : Fin N ↦ (a₀, u)) := measurable_const.prodMk measurable_id
    have hm : ∀ᵐ x ∂((π.toCausalPolicy.initRule a₀).toMeasure.map (fun u ↦ (a₀, u))),
        x.2 = (π ∘ Prod.fst) x := by
      rw [ae_map_iff hmap.aemeasurable
        (measurableSet_eq_fun measurable_snd ((measurable_of_countable π).comp measurable_fst))]
      refine multi_ae_pmf_of_forall _ fun x hx ↦ ?_
      simp only [MultiStationaryPolicy.toCausalPolicy_initRule, PMF.pure_apply, ne_eq,
        ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hx; exact hx
    rw [← multi_pathMeasure_map_zero] at hm
    exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable hm
  have hsucc : ∀ n : ℕ, ∀ᵐ ω ∂μ, (ω (n + 1)).2 = π (ω (n + 1)).1 := fun n ↦ by
    have h_ae : ∀ᵐ q ∂(μ.map (Preorder.frestrictLe n) ⊗ₘ
        multiStepKernel d p hp₀ hp₁ π.toCausalPolicy n), q.2.2 = π q.2.1 := by
      refine Measure.ae_compProd_of_ae_ae MeasurableSet.of_discrete
        (Filter.Eventually.of_forall fun h ↦ multi_ae_pmf_of_forall _ fun y hy ↦ ?_)
      rcases multiStepPMF_apply_ne_zero d p hp₀ hp₁ π.toCausalPolicy n h hy with ⟨b, u', rfl, hu'⟩
      simp only [MultiStationaryPolicy.toCausalPolicy_stepRule, PMF.pure_apply, ne_eq,
        ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hu'; exact hu'
    rw [multi_pathMeasure_compProd] at h_ae
    exact ae_of_ae_map ((Preorder.measurable_frestrictLe n).prodMk
      (measurable_pi_apply (n + 1))).aemeasurable h_ae
  rw [ae_all_iff]; rintro (_ | n); exacts [h0, hsucc n]

private lemma multi_integral_age_le {N : ℕ} [NeZero N] {d p : Fin N → ℝ}
    (hd : ∀ j, 0 < d j) (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∀ j, p j < 1)
    (π : MultiCausalPolicy d) (a₀ : MultiAgeState d) (n : ℕ) :
    let dmax : ℝ := Finset.univ.sup' Finset.univ_nonempty d
    let pmax : ℝ := Finset.univ.sup' Finset.univ_nonempty p
    ∫ ω, ((ω n).1 : ℝ) ∂(multiPathMeasure d p hp₀ (fun j ↦ (hp₁ j).le) π a₀) ≤
      (a₀ : ℝ) + dmax / (1 - pmax) := by
  intro dmax pmax; let μ := multiPathMeasure d p hp₀ (fun j ↦ (hp₁ j).le) π a₀
  have hdmax : ∀ j, d j ≤ dmax := fun j ↦ Finset.le_sup' d (Finset.mem_univ j)
  have hpmax : ∀ j, p j ≤ pmax := fun j ↦ Finset.le_sup' p (Finset.mem_univ j)
  have hpmax_lt : pmax < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ ↦ hp₁ j
  have hpmax_nn : 0 ≤ pmax := (hp₀ 0).trans (hpmax 0)
  have hrec : ∀ k : ℕ, ∫ ω, ((ω k).1 : ℝ) ∂μ ≤
      pmax ^ k * (a₀ : ℝ) + dmax * ∑ i ∈ Finset.range k, pmax ^ i := fun k ↦ by
    induction k with
    | zero =>
      rw [multi_integral_init_state d p hp₀ (fun j ↦ (hp₁ j).le) π a₀ (fun a ↦ (a : ℝ))]; simp
    | succ k ih =>
      rw [multi_integral_state_next_step hd hp₀ (fun j ↦ (hp₁ j).le) π a₀ k (fun a ↦ (a : ℝ))]
      have hi_l := multi_integrable_step_fn hd hp₀ (fun j ↦ (hp₁ j).le) π a₀ k
        (fun q ↦ (1 - p q.2) * (MultiAgeState.ofDelay d q.2 : ℝ) +
          p q.2 * (MultiAgeState.addDelay d q.1 q.2 : ℝ))
      have hi_a := multi_integrable_step_fn hd hp₀ (fun j ↦ (hp₁ j).le) π a₀ k (fun q ↦ (q.1 : ℝ))
      have hmono := integral_mono hi_l
          ((integrable_const dmax).add (hi_a.const_mul pmax)) fun ω ↦ by
        simp only [MultiAgeState.coe_ofDelay, MultiAgeState.coe_addDelay, Pi.add_apply]
        have ha := MultiAgeState.nonneg (fun j ↦ (hd j).le) (ω k).1
        have heq : (1 - p (ω k).2) * d (ω k).2 + p (ω k).2 * (((ω k).1 : ℝ) + d (ω k).2) =
            d (ω k).2 + p (ω k).2 * ((ω k).1 : ℝ) := by ring
        rw [heq]; nlinarith [hdmax (ω k).2, hpmax (ω k).2]
      change ∫ ω, (1 - p (ω k).2) * (MultiAgeState.ofDelay d (ω k).2 : ℝ) +
        p (ω k).2 * (MultiAgeState.addDelay d (ω k).1 (ω k).2 : ℝ) ∂μ ≤
        ∫ ω, (dmax + pmax * ((ω k).1 : ℝ)) ∂μ at hmono
      rw [integral_add (integrable_const dmax) (hi_a.const_mul pmax), integral_const_mul,
        integral_const, probReal_univ, one_smul] at hmono
      have hmul := mul_le_mul_of_nonneg_left ih hpmax_nn
      refine (show _ ≤ dmax + pmax * (pmax ^ k * (a₀ : ℝ) +
        dmax * ∑ i ∈ Finset.range k, pmax ^ i) by linarith).trans_eq ?_
      have hs : pmax * (dmax * ∑ i ∈ Finset.range k, pmax ^ i) =
          dmax * ∑ i ∈ Finset.range k, pmax ^ (i + 1) := by
        rw [mul_left_comm, Finset.mul_sum]
        exact congrArg (dmax * ·) (Finset.sum_congr rfl fun i _ ↦ (pow_succ' _ _).symm)
      rw [mul_add, hs, ← mul_assoc, ← pow_succ', Finset.sum_range_succ', pow_zero]; ring
  refine (hrec n).trans ?_
  have hpow := mul_le_of_le_one_left (MultiAgeState.nonneg (fun j ↦ (hd j).le) a₀)
    (pow_le_one₀ hpmax_nn hpmax_lt.le : pmax ^ n ≤ 1)
  have hgeom : ∑ i ∈ Finset.range n, pmax ^ i ≤ 1 / (1 - pmax) := by
    rw [geom_sum_eq hpmax_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hpmax_nn n))
      (sub_pos.mpr hpmax_lt).le
  have hmul := mul_le_mul_of_nonneg_left hgeom ((hd 0).le.trans (hdmax 0))
  rw [← div_eq_mul_one_div] at hmul; linarith

private lemma multi_stage_cost_upper_bound {N : ℕ} [NeZero N] {d p : Fin N → ℝ}
    (hd : ∀ j, 0 < d j) (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∀ j, p j < 1)
    (π : MultiCausalPolicy d) (a₀ : MultiAgeState d) (β : ℝ) (i : ℕ) :
    let dmax : ℝ := Finset.univ.sup' Finset.univ_nonempty d
    let pmax : ℝ := Finset.univ.sup' Finset.univ_nonempty p
    ∫ ω, multiInstCost d (ω i).1 (ω i).2 β
      ∂(multiPathMeasure d p hp₀ (fun j ↦ (hp₁ j).le) π a₀) ≤
      ((a₀ : ℝ) + dmax / (1 - pmax) + |β|) * dmax + 1 / 2 * dmax ^ 2 := by
  intro dmax pmax; let μ := multiPathMeasure d p hp₀ (fun j ↦ (hp₁ j).le) π a₀
  have hdmax : ∀ j, d j ≤ dmax := fun j ↦ Finset.le_sup' d (Finset.mem_univ j)
  have hi_c := multi_integrable_step_fn hd hp₀ (fun j ↦ (hp₁ j).le) π a₀ i
    (fun q ↦ multiInstCost d q.1 q.2 β)
  have hi_a := multi_integrable_step_fn hd hp₀ (fun j ↦ (hp₁ j).le) π a₀ i (fun q ↦ (q.1 : ℝ))
  have hmono := integral_mono hi_c
      ((hi_a.mul_const dmax).add (integrable_const (|β| * dmax + 1 / 2 * dmax ^ 2))) fun ω ↦ by
    dsimp only [multiInstCost, Pi.add_apply]
    have ha := MultiAgeState.nonneg (fun j ↦ (hd j).le) (ω i).1
    have hd_nn := (hd (ω i).2).le
    have hd_le := hdmax (ω i).2
    have h1 : ((ω i).1 : ℝ) * d (ω i).2 ≤ ((ω i).1 : ℝ) * dmax :=
      mul_le_mul_of_nonneg_left hd_le ha
    have h2 : -β * d (ω i).2 ≤ |β| * dmax :=
      (le_abs_self _).trans (by
        rw [abs_mul, abs_neg, abs_of_nonneg hd_nn]
        exact mul_le_mul_of_nonneg_left hd_le (abs_nonneg β))
    have h3 : 1 / 2 * (d (ω i).2) ^ 2 ≤ 1 / 2 * dmax ^ 2 :=
      mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hd_le) (by norm_num)
    linarith
  change ∫ ω, multiInstCost d (ω i).1 (ω i).2 β ∂μ ≤
    ∫ ω, (((ω i).1 : ℝ) * dmax + (|β| * dmax + 1 / 2 * dmax ^ 2)) ∂μ at hmono
  rw [integral_add (hi_a.mul_const dmax) (integrable_const _), integral_mul_const,
    integral_const, probReal_univ, one_smul] at hmono
  have hmul := mul_le_mul_of_nonneg_right (multi_integral_age_le hd hp₀ hp₁ π a₀ i)
    ((hd 0).le.trans (hdmax 0))
  linarith

private lemma multi_abs_integral_lin_bound {N : ℕ} [NeZero N] {d p : Fin N → ℝ}
    (hd : ∀ j, 0 < d j) (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∀ j, p j < 1)
    (π : MultiCausalPolicy d) (a₀ : MultiAgeState d) (f : MultiAgeState d → ℝ)
    {C₀ C₁ : ℝ} (hC₁ : 0 ≤ C₁) (hbd : ∀ a, |f a| ≤ C₁ * (a : ℝ) + C₀) (n : ℕ) :
    |∫ ω, f (ω n).1 ∂(multiPathMeasure d p hp₀ (fun j ↦ (hp₁ j).le) π a₀)| ≤
      C₁ * ((a₀ : ℝ) + Finset.univ.sup' Finset.univ_nonempty d /
        (1 - Finset.univ.sup' Finset.univ_nonempty p)) + C₀ := by
  have hi_f := multi_integrable_step_fn hd hp₀ (fun j ↦ (hp₁ j).le) π a₀ n (fun q ↦ f q.1)
  have hi_a := multi_integrable_step_fn hd hp₀ (fun j ↦ (hp₁ j).le) π a₀ n (fun q ↦ (q.1 : ℝ))
  have hmono := integral_mono hi_f.norm ((hi_a.const_mul C₁).add (integrable_const C₀))
    fun ω ↦ by simpa [Real.norm_eq_abs] using hbd (ω n).1
  change ∫ ω, ‖f (ω n).1‖ ∂(multiPathMeasure d p hp₀ (fun j ↦ (hp₁ j).le) π a₀) ≤
    ∫ ω, (C₁ * ((ω n).1 : ℝ) + C₀) ∂(multiPathMeasure d p hp₀ (fun j ↦ (hp₁ j).le) π a₀) at hmono
  rw [integral_add (hi_a.const_mul C₁) (integrable_const C₀), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hmono
  have hnorm : |∫ ω, f (ω n).1 ∂(multiPathMeasure d p hp₀ (fun j ↦ (hp₁ j).le) π a₀)| ≤
      ∫ ω, ‖f (ω n).1‖ ∂(multiPathMeasure d p hp₀ (fun j ↦ (hp₁ j).le) π a₀) :=
    (Real.norm_eq_abs _).symm ▸ norm_integral_le_integral_norm _
  linarith [mul_le_mul_of_nonneg_left (multi_integral_age_le hd hp₀ hp₁ π a₀ n) hC₁]

private lemma multi_tendsto_pow_mul_integral_zero {N : ℕ} [NeZero N] {d p : Fin N → ℝ}
    (hd : ∀ j, 0 < d j) (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∀ j, p j < 1)
    (π : MultiCausalPolicy d) (a₀ : MultiAgeState d) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (V : MultiAgeState d → ℝ) (hV_bd : ∃ C₀ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ a, |V a| ≤ C₁ * (a : ℝ) + C₀) :
    Tendsto (fun n : ℕ ↦ α ^ n * ∫ ω, V (ω n).1
      ∂(multiPathMeasure d p hp₀ (fun j ↦ (hp₁ j).le) π a₀)) Filter.atTop (𝓝 0) := by
  obtain ⟨C₀, C₁, hC₁, hbd⟩ := hV_bd
  let B := C₁ * ((a₀ : ℝ) + Finset.univ.sup' Finset.univ_nonempty d /
    (1 - Finset.univ.sup' Finset.univ_nonempty p)) + C₀
  have ht : Tendsto (fun n : ℕ ↦ α ^ n * B) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα₀ hα₁).mul_const B
  have hle : ∀ n : ℕ, |α ^ n * ∫ ω, V (ω n).1
      ∂(multiPathMeasure d p hp₀ (fun j ↦ (hp₁ j).le) π a₀)| ≤ α ^ n * B := fun n ↦ by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hα₀ n)]
    exact mul_le_mul_of_nonneg_left
      (multi_abs_integral_lin_bound hd hp₀ hp₁ π a₀ V hC₁ hbd n) (pow_nonneg hα₀ n)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using ht.neg) ht
    (Filter.Eventually.of_forall fun n ↦ (abs_le.mp (hle n)).1)
    (Filter.Eventually.of_forall fun n ↦ (abs_le.mp (hle n)).2)

private lemma multi_discSum_bddAbove {N : ℕ} [NeZero N] {d p : Fin N → ℝ}
    (hd : ∀ j, 0 < d j) (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∀ j, p j < 1)
    (π : MultiCausalPolicy d) (a₀ : MultiAgeState d) (β : ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦
      ∑ i ∈ Finset.range n, α ^ i *
        ∫ ω, multiInstCost d (ω i).1 (ω i).2 β
          ∂(multiPathMeasure d p hp₀ (fun j ↦ (hp₁ j).le) π a₀)) := by
  let M := max (((a₀ : ℝ) + Finset.univ.sup' Finset.univ_nonempty d /
    (1 - Finset.univ.sup' Finset.univ_nonempty p) + |β|) *
    Finset.univ.sup' Finset.univ_nonempty d +
    1 / 2 * (Finset.univ.sup' Finset.univ_nonempty d) ^ 2) 0
  refine Filter.isBoundedUnder_of_eventually_le (a := M / (1 - α))
    (Filter.Eventually.of_forall fun n ↦ ?_)
  calc ∑ i ∈ Finset.range n, α ^ i *
        ∫ ω, multiInstCost d (ω i).1 (ω i).2 β
          ∂(multiPathMeasure d p hp₀ (fun j ↦ (hp₁ j).le) π a₀)
    _ ≤ (∑ i ∈ Finset.range n, α ^ i) * M := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        ((multi_stage_cost_upper_bound hd hp₀ hp₁ π a₀ β i).trans (le_max_left _ _))
        (pow_nonneg hα₀ i)
    _ ≤ (1 / (1 - α)) * M := mul_le_mul_of_nonneg_right (by
        rw [geom_sum_eq hα₁.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
        exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hα₀ n)) (sub_pos.mpr hα₁).le)
      (le_max_right _ _)
    _ = M / (1 - α) := by ring

private lemma multi_bellman_step_le {N : ℕ} [NeZero N] {d p : Fin N → ℝ}
    (hd : ∀ j, 0 < d j) (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∀ j, p j < 1)
    (π : MultiCausalPolicy d) (a₀ : MultiAgeState d) (β α : ℝ)
    (V : MultiAgeState d → ℝ) (hV_fix : ∀ a, multiBellmanOp d p β α V a = V a) (i : ℕ) :
    ∫ ω, V (ω i).1 ∂(multiPathMeasure d p hp₀ (fun j ↦ (hp₁ j).le) π a₀) ≤
      ∫ ω, multiInstCost d (ω i).1 (ω i).2 β
        ∂(multiPathMeasure d p hp₀ (fun j ↦ (hp₁ j).le) π a₀) +
      α * ∫ ω, V (ω (i + 1)).1 ∂(multiPathMeasure d p hp₀ (fun j ↦ (hp₁ j).le) π a₀) := by
  rw [multi_integral_state_next_step hd hp₀ (fun j ↦ (hp₁ j).le) π a₀ i V]
  have hi_V := multi_integrable_step_fn hd hp₀ (fun j ↦ (hp₁ j).le) π a₀ i (fun q ↦ V q.1)
  have hi_c := multi_integrable_step_fn hd hp₀ (fun j ↦ (hp₁ j).le) π a₀ i
    (fun q ↦ multiInstCost d q.1 q.2 β)
  have hi_n := multi_integrable_step_fn hd hp₀ (fun j ↦ (hp₁ j).le) π a₀ i
    (fun q ↦ (1 - p q.2) * V (MultiAgeState.ofDelay d q.2) +
      p q.2 * V (MultiAgeState.addDelay d q.1 q.2))
  refine (integral_mono hi_V (hi_c.add (hi_n.const_mul α)) fun ω ↦ by
    have h1 : V (ω i).1 ≤ multiQVal d p β α V (ω i).1 (ω i).2 := by
      rw [← hV_fix (ω i).1]; exact Finset.inf'_le _ (Finset.mem_univ (ω i).2)
    dsimp only [multiQVal, Pi.add_apply] at h1 ⊢; linarith).trans_eq ?_
  dsimp only [Pi.add_apply]; rw [integral_add hi_c (hi_n.const_mul α), integral_const_mul]

/-- Bellman verification theorem for the general $N$-rate discounted MDP: any linearly bounded
fixed point `V` of `multiBellmanOp` equals `multiOptDiscCost`, and any stationary optimal policy
achieves equality in the Bellman equation at every state. -/
theorem multiOptDiscCost_eq_of_bellman_fix {N : ℕ} [NeZero N] {d p : Fin N → ℝ}
    (hd : ∀ j, 0 < d j) (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∀ j, p j < 1)
    (β : ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (V : MultiAgeState d → ℝ) (hV_bd : ∃ C₀ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ a, |V a| ≤ C₁ * (a : ℝ) + C₀)
    (hV_fix : ∀ a, multiBellmanOp d p β α V a = V a)
    (ζ : MultiStationaryPolicy d) (hζ : ∀ a, multiQVal d p β α V a (ζ a) = V a) :
    (∀ a₀, multiOptDiscCost d p hp₀ (fun j ↦ (hp₁ j).le) a₀ β α = V a₀) ∧
    (∀ π : MultiStationaryPolicy d,
      (∀ a₀, multiDiscCostFrom d p hp₀ (fun j ↦ (hp₁ j).le) π.toCausalPolicy a₀ β α =
        multiOptDiscCost d p hp₀ (fun j ↦ (hp₁ j).le) a₀ β α) →
      ∀ a₀, multiQVal d p β α V a₀ (π a₀) = V a₀) := by
  have htele_bound : ∀ (π : MultiCausalPolicy d) (a₀ : MultiAgeState d),
      V a₀ ≤ multiDiscCostFrom d p hp₀ (fun j ↦ (hp₁ j).le) π a₀ β α := fun π a₀ ↦ by
    let μ := multiPathMeasure d p hp₀ (fun j ↦ (hp₁ j).le) π a₀
    have htele : ∀ n : ℕ, V a₀ - α ^ n * ∫ ω, V (ω n).1 ∂μ ≤
        ∑ i ∈ Finset.range n, α ^ i * ∫ ω, multiInstCost d (ω i).1 (ω i).2 β ∂μ := by
      intro n; induction n with
      | zero => rw [multi_integral_init_state]; simp
      | succ n ih =>
        have hmul := mul_le_mul_of_nonneg_left
          (multi_bellman_step_le hd hp₀ hp₁ π a₀ β α V hV_fix n) (pow_nonneg hα₀ n)
        rw [Finset.sum_range_succ]
        have : α ^ n * (α * ∫ ω, V (ω (n + 1)).1 ∂μ) = α ^ (n + 1) * ∫ ω, V (ω (n + 1)).1 ∂μ := by
          rw [pow_succ']; ring
        linarith
    have hlim : Tendsto (fun n : ℕ ↦ V a₀ - α ^ n * ∫ ω, V (ω n).1 ∂μ)
        Filter.atTop (𝓝 (V a₀)) := by
      simpa using tendsto_const_nhds.sub
        (multi_tendsto_pow_mul_integral_zero hd hp₀ hp₁ π a₀ hα₀ hα₁ V hV_bd)
    exact Filter.le_limsup_of_le (multi_discSum_bddAbove hd hp₀ hp₁ π a₀ β hα₀ hα₁) fun b hb ↦
      le_of_tendsto hlim (hb.mono fun n hn ↦ (htele n).trans hn)
  have hstat_eq : ∀ a₀,
      multiDiscCostFrom d p hp₀ (fun j ↦ (hp₁ j).le) ζ.toCausalPolicy a₀ β α = V a₀ := fun a₀ ↦ by
    let μ := multiPathMeasure d p hp₀ (fun j ↦ (hp₁ j).le) ζ.toCausalPolicy a₀
    have hstep : ∀ i : ℕ, ∫ ω, V (ω i).1 ∂μ =
        ∫ ω, multiInstCost d (ω i).1 (ω i).2 β ∂μ + α * ∫ ω, V (ω (i + 1)).1 ∂μ := fun i ↦ by
      rw [multi_integral_state_next_step hd hp₀ (fun j ↦ (hp₁ j).le) ζ.toCausalPolicy a₀ i V]
      have hae : (fun ω : Π _ : ℕ, MultiAgeState d × Fin N ↦ V (ω i).1) =ᵐ[μ]
          fun ω ↦ multiInstCost d (ω i).1 (ω i).2 β +
            α * ((1 - p (ω i).2) * V (MultiAgeState.ofDelay d (ω i).2) +
              p (ω i).2 * V (MultiAgeState.addDelay d (ω i).1 (ω i).2)) := by
        filter_upwards [multi_ae_stationary_action_eq hp₀ (fun j ↦ (hp₁ j).le) ζ a₀] with ω hω
        have h1 := (hζ (ω i).1).symm; rw [hω i]; dsimp only [multiQVal] at h1; linarith
      have hi_c := multi_integrable_step_fn hd hp₀ (fun j ↦ (hp₁ j).le) ζ.toCausalPolicy a₀ i
        (fun q ↦ multiInstCost d q.1 q.2 β)
      have hi_n := multi_integrable_step_fn hd hp₀ (fun j ↦ (hp₁ j).le) ζ.toCausalPolicy a₀ i
        (fun q ↦ (1 - p q.2) * V (MultiAgeState.ofDelay d q.2) +
          p q.2 * V (MultiAgeState.addDelay d q.1 q.2))
      rw [integral_congr_ae hae, integral_add hi_c (hi_n.const_mul α), integral_const_mul]
    have htele : ∀ n : ℕ,
        ∑ i ∈ Finset.range n, α ^ i * ∫ ω, multiInstCost d (ω i).1 (ω i).2 β ∂μ =
          V a₀ - α ^ n * ∫ ω, V (ω n).1 ∂μ := by
      intro n; induction n with
      | zero => rw [multi_integral_init_state]; simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have hmul := congrArg (α ^ n * ·) (hstep n)
        have : α ^ n * (α * ∫ ω, V (ω (n + 1)).1 ∂μ) = α ^ (n + 1) * ∫ ω, V (ω (n + 1)).1 ∂μ := by
          rw [pow_succ']; ring
        linarith
    have htend : Tendsto (fun n : ℕ ↦
        ∑ i ∈ Finset.range n, α ^ i * ∫ ω, multiInstCost d (ω i).1 (ω i).2 β ∂μ)
        Filter.atTop (𝓝 (V a₀)) := by
      simp_rw [htele]
      simpa using tendsto_const_nhds.sub
        (multi_tendsto_pow_mul_integral_zero hd hp₀ hp₁ ζ.toCausalPolicy a₀ hα₀ hα₁ V hV_bd)
    exact htend.limsup_eq
  have hopt_eq : ∀ a₀, multiOptDiscCost d p hp₀ (fun j ↦ (hp₁ j).le) a₀ β α = V a₀ := fun a₀ ↦
    le_antisymm
      (hstat_eq a₀ ▸ ciInf_le ⟨V a₀, by rintro _ ⟨π, rfl⟩; exact htele_bound π a₀⟩
        ζ.toCausalPolicy)
      (le_ciInf fun π ↦ htele_bound π a₀)
  refine ⟨hopt_eq, fun π hπ a₀ ↦ le_antisymm ?_
    (by rw [← hV_fix a₀]; exact Finset.inf'_le _ (Finset.mem_univ (π a₀)))⟩
  by_contra! hgt
  set δ := multiQVal d p β α V a₀ (π a₀) - V a₀
  let μ := multiPathMeasure d p hp₀ (fun j ↦ (hp₁ j).le) π.toCausalPolicy a₀
  have hstep0 : V a₀ + δ ≤
      ∫ ω, multiInstCost d (ω 0).1 (ω 0).2 β ∂μ + α * ∫ ω, V (ω 1).1 ∂μ := by
    rw [multi_integral_init_stationary d p hp₀ (fun j ↦ (hp₁ j).le) π a₀
        (fun q ↦ multiInstCost d q.1 q.2 β),
      multi_integral_state_next_step hd hp₀ (fun j ↦ (hp₁ j).le) π.toCausalPolicy a₀ 0 V,
      multi_integral_init_stationary d p hp₀ (fun j ↦ (hp₁ j).le) π a₀
        (fun q ↦ (1 - p q.2) * V (MultiAgeState.ofDelay d q.2) +
          p q.2 * V (MultiAgeState.addDelay d q.1 q.2))]
    dsimp only [δ, multiQVal]; linarith
  have htele_delta : ∀ n : ℕ, 1 ≤ n → V a₀ + δ - α ^ n * ∫ ω, V (ω n).1 ∂μ ≤
      ∑ i ∈ Finset.range n, α ^ i * ∫ ω, multiInstCost d (ω i).1 (ω i).2 β ∂μ := by
    intro n hn; induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul, pow_one]; linarith
      · have h1 := ih hn_pos
        have hmul := mul_le_mul_of_nonneg_left
          (multi_bellman_step_le hd hp₀ hp₁ π.toCausalPolicy a₀ β α V hV_fix n) (pow_nonneg hα₀ n)
        rw [Finset.sum_range_succ]
        have : α ^ n * (α * ∫ ω, V (ω (n + 1)).1 ∂μ) = α ^ (n + 1) * ∫ ω, V (ω (n + 1)).1 ∂μ := by
          rw [pow_succ']; ring
        linarith
  have hlim : Tendsto (fun n : ℕ ↦ V a₀ + δ - α ^ n * ∫ ω, V (ω n).1 ∂μ)
      Filter.atTop (𝓝 (V a₀ + δ)) := by
    simpa using tendsto_const_nhds.sub
      (multi_tendsto_pow_mul_integral_zero hd hp₀ hp₁ π.toCausalPolicy a₀ hα₀ hα₁ V hV_bd)
  have hge := Filter.le_limsup_of_le
      (multi_discSum_bddAbove hd hp₀ hp₁ π.toCausalPolicy a₀ β hα₀ hα₁)
      fun b hb ↦ le_of_tendsto hlim ((hb.and (Filter.eventually_ge_atTop 1)).mono
        fun n ⟨hnb, hn1⟩ ↦ (htele_delta n hn1).trans hnb)
  change V a₀ + δ ≤ multiDiscCostFrom d p hp₀ (fun j ↦ (hp₁ j).le) π.toCausalPolicy a₀ β α at hge
  rw [hπ a₀, hopt_eq a₀] at hge; linarith

/-- Average-cost Poisson verification theorem for the general $N$-rate MDP: any linearly bounded
potential `h` and scalar `g` satisfying the Poisson optimality inequality everywhere with equality
at `π*` proves `multiAvgCostFrom ... π*.toCausalPolicy a₀ β = g` and
`multiOptAvgCostFrom ... a₀ β = g` for every initial state `a₀`. -/
theorem multiAvgCostFrom_eq_and_le_of_poisson {N : ℕ} [NeZero N] {d p : Fin N → ℝ}
    (hd : ∀ j, 0 < d j) (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∀ j, p j < 1)
    (β g : ℝ) (h : MultiAgeState d → ℝ)
    (hbound : ∃ C₀ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ a, |h a| ≤ C₁ * (a : ℝ) + C₀)
    (hineq : ∀ a u, g + h a ≤ multiInstCost d a u β +
      p u * h (MultiAgeState.addDelay d a u) + (1 - p u) * h (MultiAgeState.ofDelay d u))
    (πstar : MultiStationaryPolicy d)
    (heq : ∀ a, g + h a = multiInstCost d a (πstar a) β +
      p (πstar a) * h (MultiAgeState.addDelay d a (πstar a)) +
      (1 - p (πstar a)) * h (MultiAgeState.ofDelay d (πstar a)))
    (a₀ : MultiAgeState d) :
    multiAvgCostFrom d p hp₀ (fun j ↦ (hp₁ j).le) πstar.toCausalPolicy a₀ β = g ∧
    multiOptAvgCostFrom d p hp₀ (fun j ↦ (hp₁ j).le) a₀ β = g := by
  let dmax : ℝ := Finset.univ.sup' Finset.univ_nonempty d
  let pmax : ℝ := Finset.univ.sup' Finset.univ_nonempty p
  have hpmax_lt : pmax < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ ↦ hp₁ j
  obtain ⟨C₀, C₁, hC₁, hbd⟩ := hbound
  let B := |h a₀| + (C₁ * ((a₀ : ℝ) + dmax / (1 - pmax)) + C₀)
  have hge : ∀ π : MultiCausalPolicy d,
      g ≤ multiAvgCostFrom d p hp₀ (fun j ↦ (hp₁ j).le) π a₀ β := fun π ↦ by
    let μ := multiPathMeasure d p hp₀ (fun j ↦ (hp₁ j).le) π a₀
    have hstep : ∀ i : ℕ, ∫ ω, h (ω i).1 ∂μ ≤
        ∫ ω, multiInstCost d (ω i).1 (ω i).2 β ∂μ - g + ∫ ω, h (ω (i + 1)).1 ∂μ := fun i ↦ by
      rw [multi_integral_state_next_step hd hp₀ (fun j ↦ (hp₁ j).le) π a₀ i h]
      have hi_h := multi_integrable_step_fn hd hp₀ (fun j ↦ (hp₁ j).le) π a₀ i (fun q ↦ h q.1)
      have hi_c := multi_integrable_step_fn hd hp₀ (fun j ↦ (hp₁ j).le) π a₀ i
        (fun q ↦ multiInstCost d q.1 q.2 β)
      have hi_cg : Integrable (fun ω ↦ multiInstCost d (ω i).1 (ω i).2 β - g) μ :=
        hi_c.sub (integrable_const g)
      have hi_n := multi_integrable_step_fn hd hp₀ (fun j ↦ (hp₁ j).le) π a₀ i
        (fun q ↦ (1 - p q.2) * h (MultiAgeState.ofDelay d q.2) +
          p q.2 * h (MultiAgeState.addDelay d q.1 q.2))
      refine (integral_mono hi_h (hi_cg.add hi_n) fun ω ↦ by
        dsimp only [Pi.add_apply]; linarith [hineq (ω i).1 (ω i).2]).trans_eq ?_
      dsimp only [Pi.add_apply]
      rw [integral_add hi_cg hi_n,
        integral_sub hi_c (integrable_const g), integral_const, probReal_univ, one_smul]
    have htele : ∀ n : ℕ, (n : ℝ) * g + h a₀ - ∫ ω, h (ω n).1 ∂μ ≤
        ∑ i ∈ Finset.range n, ∫ ω, multiInstCost d (ω i).1 (ω i).2 β ∂μ := by
      intro n; induction n with
      | zero => rw [multi_integral_init_state]; simp
      | succ n ih => rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]; linarith [hstep n]
    have hU : 0 ≤ ((a₀ : ℝ) + dmax / (1 - pmax) + |β|) * dmax + 1 / 2 * dmax ^ 2 := by
      have hd_nn : 0 ≤ dmax := (hd 0).le.trans (Finset.le_sup' d (Finset.mem_univ 0))
      have hp_nn : 0 ≤ 1 - pmax := (sub_pos.mpr hpmax_lt).le
      have ha_nn := MultiAgeState.nonneg (fun j ↦ (hd j).le) a₀
      positivity
    exact le_limsup_cesaro_of_tele (hlow_of_tele (B := B) htele fun n ↦ by
        have hbd_n : |∫ ω, h (ω n).1 ∂μ| ≤ C₁ * ((a₀ : ℝ) + dmax / (1 - pmax)) + C₀ :=
          multi_abs_integral_lin_bound hd hp₀ hp₁ π a₀ h hC₁ hbd n
        linarith [show B = |h a₀| + (C₁ * ((a₀ : ℝ) + dmax / (1 - pmax)) + C₀) from rfl])
      (fun i ↦ multi_stage_cost_upper_bound hd hp₀ hp₁ π a₀ β i) hU
  have hstar : multiAvgCostFrom d p hp₀ (fun j ↦ (hp₁ j).le) πstar.toCausalPolicy a₀ β = g := by
    let μ := multiPathMeasure d p hp₀ (fun j ↦ (hp₁ j).le) πstar.toCausalPolicy a₀
    have hstep : ∀ i : ℕ, ∫ ω, h (ω i).1 ∂μ =
        ∫ ω, multiInstCost d (ω i).1 (ω i).2 β ∂μ - g + ∫ ω, h (ω (i + 1)).1 ∂μ := fun i ↦ by
      rw [multi_integral_state_next_step hd hp₀ (fun j ↦ (hp₁ j).le) πstar.toCausalPolicy a₀ i h]
      have hae : (fun ω : Π _ : ℕ, MultiAgeState d × Fin N ↦ h (ω i).1) =ᵐ[μ]
          fun ω ↦ (multiInstCost d (ω i).1 (ω i).2 β - g) +
            ((1 - p (ω i).2) * h (MultiAgeState.ofDelay d (ω i).2) +
              p (ω i).2 * h (MultiAgeState.addDelay d (ω i).1 (ω i).2)) := by
        filter_upwards [multi_ae_stationary_action_eq hp₀ (fun j ↦ (hp₁ j).le) πstar a₀]
          with ω hω
        have h1 := heq (ω i).1; rw [hω i]; linarith
      have hi_c := multi_integrable_step_fn hd hp₀ (fun j ↦ (hp₁ j).le) πstar.toCausalPolicy a₀ i
        (fun q ↦ multiInstCost d q.1 q.2 β)
      have hi_cg : Integrable (fun ω ↦ multiInstCost d (ω i).1 (ω i).2 β - g) μ :=
        hi_c.sub (integrable_const g)
      have hi_n := multi_integrable_step_fn hd hp₀ (fun j ↦ (hp₁ j).le) πstar.toCausalPolicy a₀ i
        (fun q ↦ (1 - p q.2) * h (MultiAgeState.ofDelay d q.2) +
          p q.2 * h (MultiAgeState.addDelay d q.1 q.2))
      rw [integral_congr_ae hae, integral_add hi_cg hi_n,
        integral_sub hi_c (integrable_const g), integral_const, probReal_univ, one_smul]
    have htele : ∀ n : ℕ,
        ∑ i ∈ Finset.range n, ∫ ω, multiInstCost d (ω i).1 (ω i).2 β ∂μ =
          (n : ℝ) * g + h a₀ - ∫ ω, h (ω n).1 ∂μ := by
      intro n; induction n with
      | zero => rw [multi_integral_init_state]; simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]; linarith [hstep n]
    have hdiff_bd : ∀ n : ℕ, 1 ≤ n →
        |(1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
            ∫ ω, multiInstCost d (ω i).1 (ω i).2 β ∂μ - g| ≤ B / (n : ℝ) := fun n hn ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [htele n, show (1 / (n : ℝ)) * ((n : ℝ) * g + h a₀ - ∫ ω, h (ω n).1 ∂μ) - g =
        (h a₀ - ∫ ω, h (ω n).1 ∂μ) / (n : ℝ) by field_simp [hn_pos.ne']; ring,
        abs_div, abs_of_pos hn_pos]
      exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add le_rfl
        (multi_abs_integral_lin_bound hd hp₀ hp₁ πstar.toCausalPolicy a₀ h hC₁ hbd n))) hn_pos.le
    have hm_zero : Tendsto (fun n : ℕ ↦ B / (n : ℝ)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (tendsto_const_nhds (x := g)).sub hm_zero)
      (by simpa using (tendsto_const_nhds (x := g)).add hm_zero)
      (Filter.eventually_ge_atTop 1 |>.mono fun n hn ↦ by
        linarith [(abs_le.mp (hdiff_bd n hn)).1])
      (Filter.eventually_ge_atTop 1 |>.mono fun n hn ↦ by
        linarith [(abs_le.mp (hdiff_bd n hn)).2])).limsup_eq
  exact ⟨hstar, le_antisymm (hstar ▸ ciInf_le ⟨g, by rintro _ ⟨π, rfl⟩; exact hge π⟩
    πstar.toCausalPolicy) (le_ciInf hge)⟩

/-- When a transmission rate `uStar` simultaneously achieves minimal transmission delay and minimal
mean delay among all $N$ rates, and $\beta \le (\frac{1}{1 - p_{u_*}} + \frac{1}{2}) d_{u_*}$, the
constant (monotone) stationary policy `fun _ ↦ uStar` achieves optimal average cost
$(\frac{d_{u_*}}{1 - p_{u_*}} - \beta + \frac{1}{2} d_{u_*}) d_{u_*}$ from every initial state. -/
theorem multiRate_fastest_avgOptimal_of_meanDelay_ge {N : ℕ} [NeZero N] {d p : Fin N → ℝ}
    (hd : ∀ j, 0 < d j) (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∀ j, p j < 1)
    (uStar : Fin N) (hd_min : ∀ u, d uStar ≤ d u)
    (hmd_min : ∀ u, meanDelay (d uStar) (p uStar) ≤ meanDelay (d u) (p u))
    {β : ℝ} (hβ : β ≤ (1 / (1 - p uStar) + 1 / 2) * d uStar)
    (a₀ : MultiAgeState d) :
    multiAvgCostFrom d p hp₀ (fun j ↦ (hp₁ j).le)
      (MultiStationaryPolicy.toCausalPolicy (fun _ ↦ uStar)) a₀ β =
      (d uStar / (1 - p uStar) - β + 1 / 2 * d uStar) * d uStar ∧
    multiOptAvgCostFrom d p hp₀ (fun j ↦ (hp₁ j).le) a₀ β =
      (d uStar / (1 - p uStar) - β + 1 / 2 * d uStar) * d uStar := by
  let mStar : ℝ := d uStar / (1 - p uStar)
  let g : ℝ := (mStar - β + 1 / 2 * d uStar) * d uStar
  let h : MultiAgeState d → ℝ := fun a ↦ mStar * (a : ℝ)
  have hp_pos : ∀ u, 0 < 1 - p u := fun u ↦ sub_pos.mpr (hp₁ u)
  have hmStar_pos : 0 < mStar := div_pos (hd uStar) (hp_pos uStar)
  have hbound : ∃ C₀ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ a, |h a| ≤ C₁ * (a : ℝ) + C₀ := by
    refine ⟨0, mStar, hmStar_pos.le, fun a ↦ ?_⟩
    have ha := MultiAgeState.nonneg (fun j ↦ (hd j).le) a
    dsimp only [h]
    rw [abs_of_nonneg (mul_nonneg hmStar_pos.le ha), add_zero]
  have hineq : ∀ a u, g + h a ≤ multiInstCost d a u β +
      p u * h (MultiAgeState.addDelay d a u) + (1 - p u) * h (MultiAgeState.ofDelay d u) := by
    intro a u
    have ha := MultiAgeState.nonneg (fun j ↦ (hd j).le) a
    have hmd := hmd_min u
    rw [meanDelay_def, meanDelay_def] at hmd
    have hslope : 0 ≤ d u - (1 - p u) * mStar := by
      have hle : mStar * (1 - p u) ≤ d u := (le_div_iff₀ (hp_pos u)).mp hmd
      linarith
    have hterm1 : 0 ≤ (a : ℝ) * (d u - (1 - p u) * mStar) := mul_nonneg ha hslope
    have hd_diff : 0 ≤ d u - d uStar := sub_nonneg.mpr (hd_min u)
    have hfac : 0 ≤ mStar - β + 1 / 2 * (d u + d uStar) := by
      have hβ' : β ≤ mStar + 1 / 2 * d uStar := by
        have heq : (1 / (1 - p uStar) + 1 / 2) * d uStar = mStar + 1 / 2 * d uStar := by
          dsimp only [mStar]; ring
        linarith
      have hdu := hd u
      linarith
    have hterm2 : 0 ≤ (d u - d uStar) * (mStar - β + 1 / 2 * (d u + d uStar)) :=
      mul_nonneg hd_diff hfac
    dsimp only [g, h, multiInstCost]
    simp only [MultiAgeState.coe_addDelay, MultiAgeState.coe_ofDelay]
    have hid : ((a : ℝ) - β) * d u + 1 / 2 * d u ^ 2 +
        p u * (mStar * ((a : ℝ) + d u)) + (1 - p u) * (mStar * d u) -
        ((mStar - β + 1 / 2 * d uStar) * d uStar + mStar * (a : ℝ)) =
        (a : ℝ) * (d u - (1 - p u) * mStar) +
          (d u - d uStar) * (mStar - β + 1 / 2 * (d u + d uStar)) := by ring
    linarith
  have heq : ∀ a, g + h a = multiInstCost d a uStar β +
      p uStar * h (MultiAgeState.addDelay d a uStar) +
      (1 - p uStar) * h (MultiAgeState.ofDelay d uStar) := by
    intro a
    dsimp only [g, h, multiInstCost]
    simp only [MultiAgeState.coe_addDelay, MultiAgeState.coe_ofDelay]
    have hne : 1 - p uStar ≠ 0 := (hp_pos uStar).ne'
    dsimp only [mStar]
    field_simp [hne]; ring
  exact multiAvgCostFrom_eq_and_le_of_poisson hd hp₀ hp₁ β g h hbound hineq
    (fun _ ↦ uStar) heq a₀


end MultiRateMDPAndErratum3

end Papers.arxiv_2012_09351
