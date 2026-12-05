module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jalal Arabneydi, Amir G. Aghdam,
   "Near-Optimal Design for Fault-Tolerant Systems with Homogeneous Components under Incomplete
   Information", arXiv:2012.00961, https://arxiv.org/abs/2012.00961. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Control.WeightedSupSpace
public import Papers.arxiv_2012_00961.InfoState

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Infinite-Horizon Discounted Cost and Exact Bellman Optimality Equation

Infinite-horizon discounted cost criterion $J(g)$ over causal strategies, the exact Bellman
contraction operator on the countable information-state space $\mathcal{M} \times \mathbb{N}_0$,
Markov policy evaluation, and Theorem 2 establishing optimality of the stationary information-state
strategy $g^*$ for `arXiv:2012.00961`.

## Main declarations

- `Papers.arxiv_2012_00961.stepExpectedCost`,
  `Papers.arxiv_2012_00961.stepExpectedCost_eq_sum_hatC`,
  `Papers.arxiv_2012_00961.totalDiscountedCost`,
  `Papers.arxiv_2012_00961.summable_discounted_stepExpectedCost`,
  `Papers.arxiv_2012_00961.abs_totalDiscountedCost_le`: finite-stage expected cost and
  infinite-horizon discounted cost criterion $J(g)$ (equation `(4)`).
- `Papers.arxiv_2012_00961.ExactValueSpace`,
  `Papers.arxiv_2012_00961.exactBellmanActionVal`,
  `Papers.arxiv_2012_00961.exactBellmanOp`,
  `Papers.arxiv_2012_00961.exactBellmanOp_mono`,
  `Papers.arxiv_2012_00961.dist_exactBellmanOp_le`,
  `Papers.arxiv_2012_00961.contractingWith_exactBellmanOp`: exact dynamic programming operator
  on bounded functions over `InfoState n` and its $\beta$-contraction property.
- `Papers.arxiv_2012_00961.infoPolicyBellmanOp`,
  `Papers.arxiv_2012_00961.infoPolicyValue`,
  `Papers.arxiv_2012_00961.totalDiscountedCost_ofInfoPolicy_bellman_eq`: fixed-point Bellman
  evaluation for arbitrary stationary information-state policies $\pi : \mathrm{InfoState}\,n \to
  \mathcal{U}$.
- `Papers.arxiv_2012_00961.exactOptValue`,
  `Papers.arxiv_2012_00961.exactOptStrategy`,
  `Papers.arxiv_2012_00961.exactOptValue_bellman_eq`,
  `Papers.arxiv_2012_00961.exactOptValue_unique`,
  `Papers.arxiv_2012_00961.exactOptValue_le_totalDiscountedCost`,
  `Papers.arxiv_2012_00961.totalDiscountedCost_exactOptStrategy`,
  `Papers.arxiv_2012_00961.exactOptStrategy_isOptimal`: exact optimal value function $V^*$,
  greedy optimal strategy $g^*$, and **Theorem 2**.

## Source correspondence

Corresponds to `final.tex` (`arXiv:2012.00961`, Sections II–III):
- Equation `(4)`: `stepExpectedCost`, `totalDiscountedCost`,
  `summable_discounted_stepExpectedCost`, `abs_totalDiscountedCost_le`.
- Theorem 2: `ExactValueSpace`, `exactBellmanActionVal`,
  `exactBellmanOp`, `contractingWith_exactBellmanOp`, `exactOptValue`, `exactOptStrategy`,
  `exactOptValue_bellman_eq`, `exactOptValue_unique`, `exactOptValue_le_totalDiscountedCost`,
  `totalDiscountedCost_exactOptStrategy`, `exactOptStrategy_isOptimal`.

## Formalization Notes

None.
-/

public section
noncomputable section
open Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2012_00961

private lemma sum_pmf_toReal_eq_one {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ a : α, (μ a).toReal = 1 := by
  have h1 : ∑ a : α, μ a = 1 := by simpa using μ.tsum_coe
  rw [← ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top μ a), h1, ENNReal.toReal_one]

private lemma abs_sum_toReal_mul_le {ι : Type*} (s : Finset ι) (w : ι → ℝ≥0∞)
    (hw : ∑ i ∈ s, (w i).toReal = 1) (f : ι → ℝ) {B : ℝ} (hf : ∀ i ∈ s, |f i| ≤ B) :
    |∑ i ∈ s, (w i).toReal * f i| ≤ B := by
  calc
    |∑ i ∈ s, (w i).toReal * f i| ≤ ∑ i ∈ s, |(w i).toReal * f i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ s, (w i).toReal * |f i| := Finset.sum_congr rfl fun i _ ↦ by
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ i ∈ s, (w i).toReal * B := Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left (hf i hi) ENNReal.toReal_nonneg
    _ = (∑ i ∈ s, (w i).toReal) * B := (Finset.sum_mul _ _ _).symm
    _ = B := by rw [hw, one_mul]

private lemma histFinset_zero_eq (n : ℕ) : histFinset n 0 = {[]} := by
  ext h; simp

private lemma abs_inf'_sub_inf'_le {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f g : α → ℝ) {C : ℝ} (hfg : ∀ a ∈ s, |f a - g a| ≤ C) :
    |s.inf' hs f - s.inf' hs g| ≤ C := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · obtain ⟨a, ha, _⟩ := Finset.exists_mem_eq_inf' hs f
    have := Finset.inf'_le g ha; have := (abs_le.mp (hfg a ha)).1; linarith
  · obtain ⟨a, ha, _⟩ := Finset.exists_mem_eq_inf' hs g
    have := Finset.inf'_le f ha; have := (abs_le.mp (hfg a ha)).2; linarith

private lemma exists_cost_bound (n : ℕ) (c : Fin (n + 1) → FaultAction → ℝ) :
    ∃ cmax ≥ 0, ∀ m u, |c m u| ≤ cmax := by
  refine ⟨∑ m : Fin (n + 1), ∑ u : FaultAction, |c m u|,
    Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun u _ ↦ abs_nonneg _, fun m u ↦ ?_⟩
  have hu : |c m u| ≤ ∑ u' : FaultAction, |c m u'| :=
    Finset.single_le_sum (f := fun u' ↦ |c m u'|) (fun u' _ ↦ abs_nonneg _) (Finset.mem_univ u)
  exact hu.trans (Finset.single_le_sum (f := fun m' ↦ ∑ u' : FaultAction, |c m' u'|)
    (fun m' _ ↦ Finset.sum_nonneg fun u' _ ↦ abs_nonneg _) (Finset.mem_univ m))

/-- Banach space of bounded real-valued value functions on `InfoState n = Fin (n + 1) × ℕ`. -/
abbrev ExactValueSpace (n : ℕ) :=
  ProbabilityTheory.WeightedSupFun (InfoState n) (fun _ ↦ (1 : ℝ))

/-- Scoped unit weight positivity on `InfoState n` equipping `ExactValueSpace n` with its
supremum norm and complete metric space structure. -/
scoped instance instIsPosWeightOne (n : ℕ) :
    MeasureTheory.IsPosWeight (fun _ : InfoState n ↦ (1 : ℝ)) where
  pos _ := zero_lt_one

section Bellman

variable (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (c : Fin (n + 1) → FaultAction → ℝ)

/-! ### Stage Cost and Infinite-Horizon Discounted Cost $J(g)$ (Equation `(4)`) -/

/-- Expected stage cost $\mathbb{E}^g[c(m_{t+1}, u_{t+1})]$ at 0-indexed step `t` under causal
strategy `g`. -/
def stepExpectedCost (g : CausalPolicy n) (t : ℕ) : ℝ :=
  ∑ mh ∈ (Finset.univ : Finset (Fin (n + 1))) ×ˢ histFinset n t,
    (trajPMF n p hp g t mh).toReal * c mh.1 (g mh.2)

/-- Reduction of `stepExpectedCost` to the expectation of $\hat c(s_t, z_t, g(h_{1:t}))$ with
respect to the marginal history distribution `histPMF`. -/
theorem stepExpectedCost_eq_sum_hatC (g : CausalPolicy n) (t : ℕ) :
    stepExpectedCost n p hp c g t =
      ∑ h ∈ histFinset n t,
        (histPMF n p hp g t h).toReal * hatC n p hp c (infoStateOfHistory h) (g h) :=
  expectedStepCost_finset_eq_sum_histPMF_hatC n p hp c g t

/-- Initial-stage expected cost at `t = 0`:
`stepExpectedCost n p hp c g 0 = hatC n p hp c (0, 0) (g [])`. -/
theorem stepExpectedCost_zero (g : CausalPolicy n) :
    stepExpectedCost n p hp c g 0 = hatC n p hp c (0, 0) (g []) := by
  rw [stepExpectedCost_eq_sum_hatC, histFinset_zero_eq]; simp [PMF.pure_apply]

/-- Uniform bound on the reduced per-step cost $|\hat c(s, z, u)| \le c_{\max}$. -/
theorem abs_hatC_le {cmax : ℝ} (hc : ∀ m u, |c m u| ≤ cmax)
    (sz : InfoState n) (u : FaultAction) :
    |hatC n p hp c sz u| ≤ cmax := by
  rw [hatC_eq_sum_tmStepPMF]
  simpa only [mul_comm] using abs_sum_toReal_mul_le Finset.univ
    (tmStepPMF n p hp sz.2 sz.1) (sum_pmf_toReal_eq_one _) (fun m ↦ c m u) (fun m _ ↦ hc m u)

/-- Uniform bound on the expected stage cost $|\mathbb{E}^g[c(m_t, u_t)]| \le c_{\max}$. -/
theorem abs_stepExpectedCost_le {cmax : ℝ} (hc : ∀ m u, |c m u| ≤ cmax)
    (g : CausalPolicy n) (t : ℕ) :
    |stepExpectedCost n p hp c g t| ≤ cmax := by
  rw [stepExpectedCost_eq_sum_hatC]
  exact abs_sum_toReal_mul_le (histFinset n t) (histPMF n p hp g t)
    (sum_histPMF_toReal n p hp g t) (fun h ↦ hatC n p hp c (infoStateOfHistory h) (g h))
    (fun h _ ↦ abs_hatC_le n p hp c hc (infoStateOfHistory h) (g h))

/-- Infinite-horizon discounted cost
$J(g) = \sum_{t=0}^\infty \beta^t \mathbb{E}^g[c(m_{t+1}, u_{t+1})]$
(equation `(4)`). -/
def totalDiscountedCost (β : ℝ) (g : CausalPolicy n) : ℝ :=
  ∑' t : ℕ, β ^ t * stepExpectedCost n p hp c g t

/-- Summability of the discounted stage-cost series for $0 \le \beta < 1$. -/
theorem summable_discounted_stepExpectedCost {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (g : CausalPolicy n) :
    Summable fun t : ℕ ↦ β ^ t * stepExpectedCost n p hp c g t := by
  obtain ⟨cmax, _, hc⟩ := exists_cost_bound n c
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hβ₀ hβ₁).mul_left cmax) fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ t), mul_comm cmax]
  exact mul_le_mul_of_nonneg_left (abs_stepExpectedCost_le n p hp c hc g t) (pow_nonneg hβ₀ t)

/-- Discounted cost bound $|J(g)| \le c_{\max} / (1 - \beta)$ for $0 \le \beta < 1$. -/
theorem abs_totalDiscountedCost_le {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {cmax : ℝ} (hc : ∀ m u, |c m u| ≤ cmax) (g : CausalPolicy n) :
    |totalDiscountedCost n p hp c β g| ≤ cmax / (1 - β) := by
  have hsum_geom := (summable_geometric_of_lt_one hβ₀ hβ₁).mul_left cmax
  have hsum_norm := (summable_discounted_stepExpectedCost n p hp c hβ₀ hβ₁ g).norm
  calc
    |totalDiscountedCost n p hp c β g|
        = ‖∑' t : ℕ, β ^ t * stepExpectedCost n p hp c g t‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' t : ℕ, ‖β ^ t * stepExpectedCost n p hp c g t‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' t : ℕ, cmax * β ^ t := hsum_norm.tsum_le_tsum (fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ t), mul_comm cmax]
        exact mul_le_mul_of_nonneg_left (abs_stepExpectedCost_le n p hp c hc g t)
          (pow_nonneg hβ₀ t)) hsum_geom
    _ = cmax / (1 - β) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hβ₀ hβ₁, div_eq_mul_inv]

/-- Nonnegativity of `totalDiscountedCost` when stage costs are nonnegative and `0 ≤ β`. -/
theorem totalDiscountedCost_nonneg {β : ℝ} (hβ₀ : 0 ≤ β)
    (hc : ∀ m u, 0 ≤ c m u) (g : CausalPolicy n) :
    0 ≤ totalDiscountedCost n p hp c β g :=
  tsum_nonneg fun t ↦ mul_nonneg (pow_nonneg hβ₀ t)
    (Finset.sum_nonneg fun mh _ ↦ mul_nonneg ENNReal.toReal_nonneg (hc mh.1 (g mh.2)))

/-! ### Exact Bellman Operator on Countable Information State Space
$\mathcal{M} \times \mathbb{N}_0$ -/

/-- One-step Bellman action-value backup
$\hat c(s, z, u) + \beta \sum_{o \in \mathcal{O}} \mathbb{P}(o \mid s, z, u)
V(\hat f(s, z, u, o))$. -/
def exactBellmanActionVal (β : ℝ) (V : ExactValueSpace n)
    (sz : InfoState n) (u : FaultAction) : ℝ :=
  hatC n p hp c sz u +
    β * ∑ o : Option (Fin (n + 1)),
      (obsKernelPMF n p hp sz u o).toReal * V (hatF sz u o)

/-- Explicit evaluation of `exactBellmanActionVal` under action `doNothing`. -/
theorem exactBellmanActionVal_doNothing (β : ℝ) (V : ExactValueSpace n) (sz : InfoState n) :
    exactBellmanActionVal n p hp c β V sz .doNothing =
      hatC n p hp c sz .doNothing + β * V (sz.1, sz.2 + 1) := by
  simp [exactBellmanActionVal, PMF.pure_apply]

/-- Explicit evaluation of `exactBellmanActionVal` under action `inspect`. -/
theorem exactBellmanActionVal_inspect (β : ℝ) (V : ExactValueSpace n) (sz : InfoState n) :
    exactBellmanActionVal n p hp c β V sz .inspect =
      hatC n p hp c sz .inspect +
        β * ∑ m' : Fin (n + 1), (tmStepPMF n p hp (sz.2 + 1) sz.1 m').toReal * V (m', 0) := by
  simp only [exactBellmanActionVal, obsKernelPMF_inspect]
  congr 2; rw [Fintype.sum_option]
  have hnone : ((tmStepPMF n p hp (sz.2 + 1) sz.1).map some none).toReal = 0 := by
    simp [PMF.map_apply]
  rw [hnone, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun m' _ ↦ ?_
  rw [hatF_inspect_some]; congr 2
  rw [PMF.map_apply, tsum_fintype (L := SummationFilter.unconditional _)]
  refine (Finset.sum_eq_single m' ?_ ?_).trans ?_
  · intro k _ hk
    have hne : (some m' : Option (Fin (n + 1))) ≠ some k := fun h ↦ hk (Option.some.inj h).symm
    split_ifs with hif
    · exact absurd hif hne
    · rfl
  · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · simp

/-- Explicit evaluation of `exactBellmanActionVal` under action `repair`. -/
theorem exactBellmanActionVal_repair (β : ℝ) (V : ExactValueSpace n) (sz : InfoState n) :
    exactBellmanActionVal n p hp c β V sz .repair =
      hatC n p hp c sz .repair + β * V (0, 0) := by
  have hsum := sum_pmf_toReal_eq_one (obsKernelPMF n p hp sz .repair)
  simp only [exactBellmanActionVal, hatF_repair, ← Finset.sum_mul, hsum, one_mul]

/-- Pointwise bound on `exactBellmanActionVal` in terms of `cmax` and `‖V‖`. -/
theorem abs_exactBellmanActionVal_le {cmax : ℝ} (hc : ∀ m u, |c m u| ≤ cmax) (β : ℝ)
    (V : ExactValueSpace n) (sz : InfoState n) (u : FaultAction) :
    |exactBellmanActionVal n p hp c β V sz u| ≤ cmax + |β| * ‖V‖ := by
  have hexp := abs_sum_toReal_mul_le Finset.univ (obsKernelPMF n p hp sz u)
    (sum_pmf_toReal_eq_one _) (fun o ↦ V (hatF sz u o)) (fun o _ ↦ by
      simpa using ProbabilityTheory.WeightedSupFun.abs_apply_le_norm_mul V (hatF sz u o))
  calc
    |exactBellmanActionVal n p hp c β V sz u|
        ≤ |hatC n p hp c sz u| +
          |β * ∑ o : Option (Fin (n + 1)),
            (obsKernelPMF n p hp sz u o).toReal * V (hatF sz u o)| := abs_add_le _ _
    _ = |hatC n p hp c sz u| +
          |β| * |∑ o : Option (Fin (n + 1)),
            (obsKernelPMF n p hp sz u o).toReal * V (hatF sz u o)| := by rw [abs_mul]
    _ ≤ cmax + |β| * ‖V‖ :=
      add_le_add (abs_hatC_le n p hp c hc sz u)
        (mul_le_mul_of_nonneg_left hexp (abs_nonneg β))

private lemma abs_exactBellmanActionVal_sub_le {β : ℝ} (hβ₀ : 0 ≤ β)
    (V W : ExactValueSpace n) (sz : InfoState n) (u : FaultAction) :
    |exactBellmanActionVal n p hp c β V sz u - exactBellmanActionVal n p hp c β W sz u| ≤
      β * dist V W := by
  have hdiff :
      exactBellmanActionVal n p hp c β V sz u - exactBellmanActionVal n p hp c β W sz u =
        β * ∑ o : Option (Fin (n + 1)),
          (obsKernelPMF n p hp sz u o).toReal * (V (hatF sz u o) - W (hatF sz u o)) := by
    simp only [exactBellmanActionVal, Finset.mul_sum]
    rw [add_sub_add_left_eq_sub _ _ (hatC n p hp c sz u),
      ← Finset.sum_sub_distrib (s := Finset.univ)]
    exact Finset.sum_congr rfl fun o _ ↦ by ring
  rw [hdiff, abs_mul, abs_of_nonneg hβ₀]
  refine mul_le_mul_of_nonneg_left ?_ hβ₀
  exact abs_sum_toReal_mul_le Finset.univ (obsKernelPMF n p hp sz u) (sum_pmf_toReal_eq_one _)
    (fun o ↦ V (hatF sz u o) - W (hatF sz u o)) (fun o _ ↦ by
      simpa using ProbabilityTheory.WeightedSupFun.abs_sub_le_dist_mul V W (hatF sz u o))

/-- Exact Bellman optimality operator $(TV)(s, z) = \min_{u \in \mathcal{U}}
[\hat c(s, z, u) + \beta \mathbb{E}[V(\hat f(s, z, u, o))]]$ on `ExactValueSpace n`. -/
def exactBellmanOp (β : ℝ) (hc : ∃ cmax ≥ 0, ∀ m u, |c m u| ≤ cmax)
    (V : ExactValueSpace n) : ExactValueSpace n :=
  ProbabilityTheory.WeightedSupFun.ofFun
    (fun sz ↦ Finset.univ.inf' Finset.univ_nonempty
      (fun u ↦ exactBellmanActionVal n p hp c β V sz u))
    (add_nonneg hc.choose_spec.1 (mul_nonneg (abs_nonneg β) (norm_nonneg V)))
    (fun sz ↦ by
      rw [mul_one]
      obtain ⟨u_min, _, hu_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun u ↦ exactBellmanActionVal n p hp c β V sz u)
      rw [hu_min]
      exact abs_exactBellmanActionVal_le n p hp c hc.choose_spec.2 β V sz u_min)

@[simp] theorem exactBellmanOp_apply (β : ℝ) (hc : ∃ cmax ≥ 0, ∀ m u, |c m u| ≤ cmax)
    (V : ExactValueSpace n) (sz : InfoState n) :
    exactBellmanOp n p hp c β hc V sz =
      Finset.univ.inf' Finset.univ_nonempty
        (fun u ↦ exactBellmanActionVal n p hp c β V sz u) := by
  rw [exactBellmanOp, ProbabilityTheory.WeightedSupFun.ofFun_apply]

/-- Pointwise monotonicity of `exactBellmanOp` for `0 ≤ β`. -/
theorem exactBellmanOp_mono {β : ℝ} (hβ₀ : 0 ≤ β)
    (hc : ∃ cmax ≥ 0, ∀ m u, |c m u| ≤ cmax)
    {V W : ExactValueSpace n} (hVW : V ≤ W) :
    exactBellmanOp n p hp c β hc V ≤ exactBellmanOp n p hp c β hc W := by
  intro sz
  simp only [exactBellmanOp_apply, Finset.le_inf'_iff, Finset.mem_univ, forall_true_left]
  intro u
  refine (Finset.inf'_le (fun u' ↦ exactBellmanActionVal n p hp c β V sz u')
    (Finset.mem_univ u)).trans ?_
  dsimp only [exactBellmanActionVal]; gcongr; exact hVW (hatF sz u _)

/-- Supremum-norm Lipschitz bound `dist (T V) (T W) ≤ β * dist V W` for `0 ≤ β`. -/
theorem dist_exactBellmanOp_le {β : ℝ} (hβ₀ : 0 ≤ β)
    (hc : ∃ cmax ≥ 0, ∀ m u, |c m u| ≤ cmax) (V W : ExactValueSpace n) :
    dist (exactBellmanOp n p hp c β hc V) (exactBellmanOp n p hp c β hc W) ≤
      β * dist V W := by
  refine (ProbabilityTheory.WeightedSupFun.dist_le_iff
    (mul_nonneg hβ₀ dist_nonneg)).mpr fun sz ↦ ?_
  rw [mul_one]
  exact abs_inf'_sub_inf'_le Finset.univ Finset.univ_nonempty _ _ fun u _ ↦
    abs_exactBellmanActionVal_sub_le n p hp c hβ₀ V W sz u

/-- Contraction witness `ContractingWith ⟨β, hβ₀⟩ (exactBellmanOp ...)` for `0 ≤ β < 1`. -/
theorem contractingWith_exactBellmanOp {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hc : ∃ cmax ≥ 0, ∀ m u, |c m u| ≤ cmax) :
    ContractingWith ⟨β, hβ₀⟩ (exactBellmanOp n p hp c β hc) :=
  ⟨by exact_mod_cast hβ₁,
    LipschitzWith.of_dist_le_mul (dist_exactBellmanOp_le n p hp c hβ₀ hc)⟩

/-! ### Stationary Information-State Policy Evaluation -/

/-- Linear Bellman evaluation operator $T_\pi$ associated with a stationary information-state
strategy $\pi : \mathrm{InfoState}\,n \to \mathcal{U}$. -/
def infoPolicyBellmanOp (β : ℝ) (hc : ∃ cmax ≥ 0, ∀ m u, |c m u| ≤ cmax)
    (π : InfoPolicy n) (V : ExactValueSpace n) : ExactValueSpace n :=
  ProbabilityTheory.WeightedSupFun.ofFun
    (fun sz ↦ exactBellmanActionVal n p hp c β V sz (π sz))
    (add_nonneg hc.choose_spec.1 (mul_nonneg (abs_nonneg β) (norm_nonneg V)))
    (fun sz ↦ by
      rw [mul_one]
      exact abs_exactBellmanActionVal_le n p hp c hc.choose_spec.2 β V sz (π sz))

@[simp] theorem infoPolicyBellmanOp_apply (β : ℝ)
    (hc : ∃ cmax ≥ 0, ∀ m u, |c m u| ≤ cmax)
    (π : InfoPolicy n) (V : ExactValueSpace n) (sz : InfoState n) :
    infoPolicyBellmanOp n p hp c β hc π V sz =
      exactBellmanActionVal n p hp c β V sz (π sz) := by
  rw [infoPolicyBellmanOp, ProbabilityTheory.WeightedSupFun.ofFun_apply]

/-- Contraction witness `ContractingWith ⟨β, hβ₀⟩ (infoPolicyBellmanOp ... π)` for `0 ≤ β < 1`. -/
theorem contractingWith_infoPolicyBellmanOp {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hc : ∃ cmax ≥ 0, ∀ m u, |c m u| ≤ cmax) (π : InfoPolicy n) :
    ContractingWith ⟨β, hβ₀⟩ (infoPolicyBellmanOp n p hp c β hc π) := by
  refine ⟨by exact_mod_cast hβ₁, LipschitzWith.of_dist_le_mul fun V W ↦ ?_⟩
  refine (ProbabilityTheory.WeightedSupFun.dist_le_iff
    (mul_nonneg hβ₀ dist_nonneg)).mpr fun sz ↦ ?_
  rw [mul_one]
  exact abs_exactBellmanActionVal_sub_le n p hp c hβ₀ V W sz (π sz)

/-- Value function $V^\pi \in \mathrm{ExactValueSpace}\,n$ of a stationary information-state
strategy $\pi$, defined as the unique fixed point of `infoPolicyBellmanOp ... π`. -/
def infoPolicyValue {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hc : ∃ cmax ≥ 0, ∀ m u, |c m u| ≤ cmax) (π : InfoPolicy n) : ExactValueSpace n :=
  (contractingWith_infoPolicyBellmanOp n p hp c hβ₀ hβ₁ hc π).fixedPoint
    (infoPolicyBellmanOp n p hp c β hc π)

/-- Bellman evaluation equation satisfied by `infoPolicyValue ... π`. -/
theorem infoPolicyValue_bellman_eq {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hc : ∃ cmax ≥ 0, ∀ m u, |c m u| ≤ cmax) (π : InfoPolicy n) (sz : InfoState n) :
    infoPolicyValue n p hp c hβ₀ hβ₁ hc π sz =
      exactBellmanActionVal n p hp c β
        (infoPolicyValue n p hp c hβ₀ hβ₁ hc π) sz (π sz) := by
  have hfix :
      infoPolicyBellmanOp n p hp c β hc π (infoPolicyValue n p hp c hβ₀ hβ₁ hc π) =
        infoPolicyValue n p hp c hβ₀ hβ₁ hc π :=
    (contractingWith_infoPolicyBellmanOp n p hp c hβ₀ hβ₁ hc π).fixedPoint_isFixedPt
  exact (congrArg (fun V : ExactValueSpace n ↦ V sz) hfix).symm

/-- Uniqueness of the bounded solution to the policy Bellman equation for `π`. -/
theorem infoPolicyValue_unique {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hc : ∃ cmax ≥ 0, ∀ m u, |c m u| ≤ cmax) (π : InfoPolicy n) {V : ExactValueSpace n}
    (hV : ∀ sz, V sz = exactBellmanActionVal n p hp c β V sz (π sz)) :
    V = infoPolicyValue n p hp c hβ₀ hβ₁ hc π := by
  refine (contractingWith_infoPolicyBellmanOp n p hp c hβ₀ hβ₁ hc π).fixedPoint_unique ?_
  ext sz; rw [infoPolicyBellmanOp_apply, ← hV sz]

/-! ### Finite-Horizon Induction and Theorem 2 -/

private lemma sum_histPMF_succ_toReal (g : CausalPolicy n) (t : ℕ) (W : InfoState n → ℝ) :
    ∑ h' ∈ histFinset n (t + 1),
      (histPMF n p hp g (t + 1) h').toReal * W (infoStateOfHistory h') =
    ∑ h ∈ histFinset n t,
      (histPMF n p hp g t h).toReal *
        ∑ o : Option (Fin (n + 1)),
          (obsKernelPMF n p hp (infoStateOfHistory h) (g h) o).toReal *
            W (hatF (infoStateOfHistory h) (g h) o) := by
  have hexpand : ∀ h' ∈ histFinset n (t + 1),
      (histPMF n p hp g (t + 1) h').toReal =
        ∑ h ∈ histFinset n t, (histPMF n p hp g t h).toReal *
          ∑ o : Option (Fin (n + 1)), if h' = h ++ [(g h, o)] then
            (obsKernelPMF n p hp (infoStateOfHistory h) (g h) o).toReal else 0 := by
    intro h' _
    rw [histPMF_succ, PMF.bind_apply,
      tsum_eq_sum fun h hh ↦ by
        rw [histPMF_eq_zero_of_not_mem_histFinset n p hp g t hh, zero_mul],
      ENNReal.toReal_sum fun h _ ↦
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [ENNReal.toReal_mul, PMF.map_apply (fun o : Option (Fin (n + 1)) ↦ h ++ [(g h, o)]),
      tsum_fintype (L := SummationFilter.unconditional _),
      ENNReal.toReal_sum fun o _ ↦ by
        split_ifs
        · exact PMF.apply_ne_top _ _
        · exact ENNReal.zero_ne_top]
    congr 1; exact Finset.sum_congr rfl fun o _ ↦ by split_ifs <;> simp
  calc
    ∑ h' ∈ histFinset n (t + 1),
        (histPMF n p hp g (t + 1) h').toReal * W (infoStateOfHistory h')
        = ∑ h' ∈ histFinset n (t + 1), (∑ h ∈ histFinset n t, (histPMF n p hp g t h).toReal *
            ∑ o : Option (Fin (n + 1)), if h' = h ++ [(g h, o)] then
              (obsKernelPMF n p hp (infoStateOfHistory h) (g h) o).toReal else 0) *
            W (infoStateOfHistory h') :=
      Finset.sum_congr rfl fun h' hh' ↦ by rw [hexpand h' hh']
    _ = ∑ h ∈ histFinset n t, (histPMF n p hp g t h).toReal *
          ∑ o : Option (Fin (n + 1)), ∑ h' ∈ histFinset n (t + 1),
            (if h' = h ++ [(g h, o)] then
              (obsKernelPMF n p hp (infoStateOfHistory h) (g h) o).toReal else 0) *
              W (infoStateOfHistory h') := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    _ = ∑ h ∈ histFinset n t, (histPMF n p hp g t h).toReal *
          ∑ o : Option (Fin (n + 1)),
            (obsKernelPMF n p hp (infoStateOfHistory h) (g h) o).toReal *
              W (hatF (infoStateOfHistory h) (g h) o) := by
      refine Finset.sum_congr rfl fun h hh ↦ congrArg _ (Finset.sum_congr rfl fun o _ ↦ ?_)
      have hmem : h ++ [(g h, o)] ∈ histFinset n (t + 1) :=
        mem_histFinset_iff.mpr (by simp [mem_histFinset_iff.mp hh])
      have hterm :
          (fun h' : ObsActHistory n ↦
            (if h' = h ++ [(g h, o)] then
              (obsKernelPMF n p hp (infoStateOfHistory h) (g h) o).toReal else 0) *
              W (infoStateOfHistory h')) =
          (fun h' : ObsActHistory n ↦ if h' = h ++ [(g h, o)] then
            (obsKernelPMF n p hp (infoStateOfHistory h) (g h) o).toReal *
              W (infoStateOfHistory h') else 0) := funext fun h' ↦ by split_ifs <;> ring
      rw [hterm, Finset.sum_ite_eq' (histFinset n (t + 1)) (h ++ [(g h, o)])]
      simp [hmem, infoStateOfHistory_snoc]

private lemma horizon_inductive_relation (β : ℝ)
    (g : CausalPolicy n) (V : ExactValueSpace n) (T : ℕ) :
    (∑ t ∈ Finset.range T, β ^ t * stepExpectedCost n p hp c g t) +
      β ^ T * ∑ h ∈ histFinset n T,
        (histPMF n p hp g T h).toReal * V (infoStateOfHistory h) =
    V (0, 0) +
      ∑ t ∈ Finset.range T, β ^ t *
        ∑ h ∈ histFinset n t,
          (histPMF n p hp g t h).toReal *
            (exactBellmanActionVal n p hp c β V (infoStateOfHistory h) (g h) -
              V (infoStateOfHistory h)) := by
  induction T with
  | zero => rw [histFinset_zero_eq]; simp [PMF.pure_apply]
  | succ T ih =>
    have hstep : stepExpectedCost n p hp c g T + β * ∑ h' ∈ histFinset n (T + 1),
          (histPMF n p hp g (T + 1) h').toReal * V (infoStateOfHistory h') =
        (∑ h ∈ histFinset n T, (histPMF n p hp g T h).toReal * V (infoStateOfHistory h)) +
          ∑ h ∈ histFinset n T, (histPMF n p hp g T h).toReal *
            (exactBellmanActionVal n p hp c β V (infoStateOfHistory h) (g h) -
              V (infoStateOfHistory h)) := by
      rw [stepExpectedCost_eq_sum_hatC, sum_histPMF_succ_toReal, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun h _ ↦ by dsimp only [exactBellmanActionVal]; ring
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc, add_assoc _ (β ^ T * _),
      pow_succ, mul_assoc, ← mul_add, hstep, mul_add, ← add_assoc, ih]

private lemma tendsto_terminal_hist_expectation_zero {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (g : CausalPolicy n) (V : ExactValueSpace n) :
    Tendsto
      (fun T : ℕ ↦ β ^ T * ∑ h ∈ histFinset n T,
        (histPMF n p hp g T h).toReal * V (infoStateOfHistory h))
      atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun T ↦ ?_)
    (by simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀ hβ₁).mul_const ‖V‖)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ T)]
  refine mul_le_mul_of_nonneg_left (abs_sum_toReal_mul_le (histFinset n T)
    (histPMF n p hp g T) (sum_histPMF_toReal n p hp g T)
    (fun h ↦ V (infoStateOfHistory h)) (fun h _ ↦ by
      simpa using ProbabilityTheory.WeightedSupFun.abs_apply_le_norm_mul V
        (infoStateOfHistory h))) (pow_nonneg hβ₀ T)

/-- Exact discounted cost evaluation of any stationary information-state strategy
$g(h) = \pi(\mathrm{infoStateOfHistory}(h))$: $V^\pi(0, 0) = J(\pi)$. -/
theorem totalDiscountedCost_ofInfoPolicy_bellman_eq {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hc : ∃ cmax ≥ 0, ∀ m u, |c m u| ≤ cmax) (π : InfoPolicy n) :
    infoPolicyValue n p hp c hβ₀ hβ₁ hc π (0, 0) =
      totalDiscountedCost n p hp c β (CausalPolicy.ofInfoPolicy π) := by
  set Vπ := infoPolicyValue n p hp c hβ₀ hβ₁ hc π
  set gπ := CausalPolicy.ofInfoPolicy π
  have hconst : ∀ T : ℕ,
      (∑ t ∈ Finset.range T, β ^ t * stepExpectedCost n p hp c gπ t) +
        β ^ T * ∑ h ∈ histFinset n T,
          (histPMF n p hp gπ T h).toReal * Vπ (infoStateOfHistory h) = Vπ (0, 0) := by
    intro T
    rw [horizon_inductive_relation n p hp c β gπ Vπ T]
    have hzero :
        ∑ t ∈ Finset.range T, β ^ t * ∑ h ∈ histFinset n t, (histPMF n p hp gπ t h).toReal *
          (exactBellmanActionVal n p hp c β Vπ (infoStateOfHistory h) (gπ h) -
            Vπ (infoStateOfHistory h)) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun h _ ↦
        mul_eq_zero_of_right _ (by
          simp only [gπ, CausalPolicy.ofInfoPolicy_apply, Vπ, infoPolicyValue_bellman_eq,
            sub_self]))
    rw [hzero, add_zero]
  have htend :=
    (summable_discounted_stepExpectedCost n p hp c hβ₀ hβ₁ gπ).hasSum.tendsto_sum_nat.add
      (tendsto_terminal_hist_expectation_zero n p hp hβ₀ hβ₁ gπ Vπ)
  rw [add_zero] at htend
  exact tendsto_nhds_unique (by simpa only [hconst] using tendsto_const_nhds) htend

section Optimal

variable {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hc : ∃ cmax ≥ 0, ∀ m u, |c m u| ≤ cmax)

/-- Exact optimal value function $V^* \in \mathrm{ExactValueSpace}\,n$, defined as the unique
fixed point of `exactBellmanOp`. -/
def exactOptValue : ExactValueSpace n :=
  (contractingWith_exactBellmanOp n p hp c hβ₀ hβ₁ hc).fixedPoint (exactBellmanOp n p hp c β hc)

/-- Stationary greedy optimal strategy $g^*(s, z) \in \arg\min_{u \in \mathcal{U}}
[\hat c(s, z, u) + \beta \mathbb{E}[V^*(\hat f(s, z, u, o))]]$. -/
def exactOptStrategy : InfoPolicy n :=
  fun sz ↦ (Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun u ↦ exactBellmanActionVal n p hp c β (exactOptValue n p hp c hβ₀ hβ₁ hc) sz u)).choose

/-- Exact Bellman optimality equation satisfied by `exactOptValue`.
-/
theorem exactOptValue_bellman_eq (sz : InfoState n) :
    exactOptValue n p hp c hβ₀ hβ₁ hc sz =
      Finset.univ.inf' Finset.univ_nonempty
        (fun u ↦ exactBellmanActionVal n p hp c β (exactOptValue n p hp c hβ₀ hβ₁ hc) sz u) := by
  have hfix : exactBellmanOp n p hp c β hc (exactOptValue n p hp c hβ₀ hβ₁ hc) =
      exactOptValue n p hp c hβ₀ hβ₁ hc :=
    (contractingWith_exactBellmanOp n p hp c hβ₀ hβ₁ hc).fixedPoint_isFixedPt
  exact (congrArg (fun V : ExactValueSpace n ↦ V sz) hfix).symm

/-- Greedy action-value attaining identity for `exactOptStrategy`. -/
theorem exactOptStrategy_bellman_eq (sz : InfoState n) :
    exactBellmanActionVal n p hp c β (exactOptValue n p hp c hβ₀ hβ₁ hc) sz
      (exactOptStrategy n p hp c hβ₀ hβ₁ hc sz) = exactOptValue n p hp c hβ₀ hβ₁ hc sz := by
  have hchoose := (Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun u ↦ exactBellmanActionVal n p hp c β
      (exactOptValue n p hp c hβ₀ hβ₁ hc) sz u)).choose_spec.2
  rw [exactOptValue_bellman_eq, exactOptStrategy]; exact hchoose.symm

/-- Uniqueness of the bounded solution `exactOptValue` to the exact Bellman equation. -/
theorem exactOptValue_unique {V : ExactValueSpace n}
    (hV : ∀ sz, V sz = Finset.univ.inf' Finset.univ_nonempty
      (fun u ↦ exactBellmanActionVal n p hp c β V sz u)) :
    V = exactOptValue n p hp c hβ₀ hβ₁ hc := by
  refine (contractingWith_exactBellmanOp n p hp c hβ₀ hβ₁ hc).fixedPoint_unique ?_
  ext sz; rw [exactBellmanOp_apply, ← hV sz]

/-- Supremum norm bound `‖exactOptValue ...‖ ≤ cmax / (1 - β)`. -/
theorem norm_exactOptValue_le {cmax : ℝ} (hcmax : 0 ≤ cmax) (hcb : ∀ m u, |c m u| ≤ cmax) :
    ‖exactOptValue n p hp c hβ₀ hβ₁ hc‖ ≤ cmax / (1 - β) := by
  have hdist := (contractingWith_exactBellmanOp n p hp c hβ₀ hβ₁ hc).dist_fixedPoint_le 0
  have h0norm : ‖exactBellmanOp n p hp c β hc 0‖ ≤ cmax := by
    refine (ProbabilityTheory.WeightedSupFun.norm_le_iff hcmax).mpr fun sz ↦ ?_
    rw [mul_one, exactBellmanOp_apply]
    obtain ⟨u_min, _, hu_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun u ↦ exactBellmanActionVal n p hp c β 0 sz u)
    rw [hu_min]; simpa using abs_exactBellmanActionVal_le n p hp c hcb β 0 sz u_min
  rw [dist_zero_left, dist_zero_left] at hdist
  exact hdist.trans (div_le_div_of_nonneg_right h0norm (sub_pos.mpr hβ₁).le)

/-- Pointwise nonnegativity of `exactOptValue` when stage costs are nonnegative. -/
theorem exactOptValue_nonneg (hc0 : ∀ m u, 0 ≤ c m u) (sz : InfoState n) :
    0 ≤ exactOptValue n p hp c hβ₀ hβ₁ hc sz := by
  let S := ProbabilityTheory.WeightedSupFun.nonnegSet (InfoState n) (fun _ ↦ (1 : ℝ))
  have hmap : Set.MapsTo (exactBellmanOp n p hp c β hc) S S := fun V hV sz' ↦ by
    rw [exactBellmanOp_apply, Finset.le_inf'_iff]; intro u _
    refine add_nonneg ?_ (mul_nonneg hβ₀ (Finset.sum_nonneg fun o _ ↦
      mul_nonneg ENNReal.toReal_nonneg (hV (hatF sz' u o))))
    rw [hatC_eq_sum_tmStepPMF]
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hc0 m u) ENNReal.toReal_nonneg
  exact ProbabilityTheory.WeightedSupFun.isClosed_nonnegSet.mem_of_tendsto
    ((contractingWith_exactBellmanOp n p hp c hβ₀ hβ₁ hc).tendsto_iterate_fixedPoint 0)
    (Eventually.of_forall fun k ↦
      hmap.iterate k ProbabilityTheory.WeightedSupFun.zero_mem_nonnegSet) sz

/-- Lower bound $V^*(0, 0) \le J(g)$ valid for every causal strategy `g`. -/
theorem exactOptValue_le_totalDiscountedCost (g : CausalPolicy n) :
    exactOptValue n p hp c hβ₀ hβ₁ hc (0, 0) ≤ totalDiscountedCost n p hp c β g := by
  set Vstar := exactOptValue n p hp c hβ₀ hβ₁ hc
  have hT : ∀ T : ℕ, Vstar (0, 0) ≤
      (∑ t ∈ Finset.range T, β ^ t * stepExpectedCost n p hp c g t) +
        β ^ T * ∑ h ∈ histFinset n T,
          (histPMF n p hp g T h).toReal * Vstar (infoStateOfHistory h) := by
    intro T; rw [horizon_inductive_relation n p hp c β g Vstar T]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun t _ ↦ mul_nonneg (pow_nonneg hβ₀ t)
      (Finset.sum_nonneg fun h _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_))
    rw [sub_nonneg, exactOptValue_bellman_eq]; exact Finset.inf'_le _ (Finset.mem_univ (g h))
  have htend := (summable_discounted_stepExpectedCost n p hp c hβ₀ hβ₁ g).hasSum.tendsto_sum_nat.add
    (tendsto_terminal_hist_expectation_zero n p hp hβ₀ hβ₁ g Vstar)
  rw [add_zero] at htend; exact ge_of_tendsto htend (Eventually.of_forall hT)

/-- Exact attainment $J(g^*) = V^*(0, 0)$ by the stationary optimal strategy `exactOptStrategy`. -/
theorem totalDiscountedCost_exactOptStrategy :
    totalDiscountedCost n p hp c β
      (CausalPolicy.ofInfoPolicy (exactOptStrategy n p hp c hβ₀ hβ₁ hc)) =
      exactOptValue n p hp c hβ₀ hβ₁ hc (0, 0) := by
  have heq : exactOptValue n p hp c hβ₀ hβ₁ hc =
      infoPolicyValue n p hp c hβ₀ hβ₁ hc (exactOptStrategy n p hp c hβ₀ hβ₁ hc) :=
    infoPolicyValue_unique n p hp c hβ₀ hβ₁ hc (exactOptStrategy n p hp c hβ₀ hβ₁ hc)
      (fun sz ↦ (exactOptStrategy_bellman_eq n p hp c hβ₀ hβ₁ hc sz).symm)
  rw [heq, totalDiscountedCost_ofInfoPolicy_bellman_eq]

/-- **Theorem 2**: The stationary information-state strategy $g^*$
obtained by solving the exact Bellman optimality equation minimizes the infinite-horizon discounted
cost $J(g)$ over all causal strategies `g : CausalPolicy n`. -/
theorem exactOptStrategy_isOptimal (g : CausalPolicy n) :
    totalDiscountedCost n p hp c β
      (CausalPolicy.ofInfoPolicy (exactOptStrategy n p hp c hβ₀ hβ₁ hc)) ≤
      totalDiscountedCost n p hp c β g := by
  rw [totalDiscountedCost_exactOptStrategy]
  exact exactOptValue_le_totalDiscountedCost n p hp c hβ₀ hβ₁ hc g

end Optimal

end Bellman

end Papers.arxiv_2012_00961
