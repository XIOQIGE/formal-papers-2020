module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jalal Arabneydi, Amir G. Aghdam,
   "Near-Optimal Design for Fault-Tolerant Systems with Homogeneous Components under Incomplete
   Information", arXiv:2012.00961v1, https://arxiv.org/abs/2012.00961. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import Papers.arxiv_2012_00961.ExactBellman

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Finite-State Truncated Bellman Equation and Near-Optimal Strategy (Theorem 3)

Finite-state truncated information space $\mathcal{M} \times \{0, 1, \dots, k\}$, truncated
dynamic programming equation `(10)`, the proposed stationary $\varepsilon$-optimal strategy
$g^*_\varepsilon$ `(11)`, and the suboptimality and $\varepsilon$-optimality guarantees of
Theorem 3 for `arXiv:2012.00961v1`.

## Main declarations

- `Papers.arxiv_2012_00961.TruncInfoState`, `Papers.arxiv_2012_00961.approxKernel`,
  `Papers.arxiv_2012_00961.approxOptValue`, `Papers.arxiv_2012_00961.approxBellmanActionVal`,
  `Papers.arxiv_2012_00961.approxBellmanActionVal_eq_neg_bellmanActionVal`,
  `Papers.arxiv_2012_00961.approxOptValue_bellman_eq`,
  `Papers.arxiv_2012_00961.abs_approxOptValue_le`,
  `Papers.arxiv_2012_00961.approxOptValue_nonneg`: finite-state truncated MDP kernel, value
  function $\hat V_k$, and truncated Bellman equation `(10)`.
- `Papers.arxiv_2012_00961.clampTruncInfoState`,
  `Papers.arxiv_2012_00961.proposedStrategyTrunc`,
  `Papers.arxiv_2012_00961.proposedStrategy`,
  `Papers.arxiv_2012_00961.proposedStrategyTrunc_bellman_eq`: proposed stationary strategy
  $g^*_\varepsilon$ `(11)` and its Bellman-attaining property.
- `Papers.arxiv_2012_00961.threshold_bound_of_log_le`,
  `Papers.arxiv_2012_00961.trunc_bellman_error_bound`,
  `Papers.arxiv_2012_00961.proposedStrategy_suboptimality_bound`,
  `Papers.arxiv_2012_00961.proposedStrategy_suboptimality_bound_signed`,
  `Papers.arxiv_2012_00961.proposedStrategy_eps_optimal`: logarithmic horizon threshold,
  truncated-to-exact contraction error bound, suboptimality bounds, and **Theorem 3**.

## Source correspondence

Corresponds to `final.tex` (`arXiv:2012.00961v1`, Section III):
- Equation `(10)`: `TruncInfoState`, `approxKernel`, `approxOptValue`,
  `approxBellmanActionVal`, `approxOptValue_bellman_eq`.
- Equation `(11)`: `clampTruncInfoState`,
  `proposedStrategyTrunc`, `proposedStrategy`, `proposedStrategyTrunc_bellman_eq`.
- Theorem 3: `threshold_bound_of_log_le`,
  `trunc_bellman_error_bound`, `proposedStrategy_suboptimality_bound`,
  `proposedStrategy_suboptimality_bound_signed`, `proposedStrategy_eps_optimal`.

## Formalization notes

In `final.tex` (proof of Theorem 3, line 260), the inequality direction in the final sentence is
written $\varepsilon \leq \frac{2 \beta^k c_{\text{max}}}{1-\beta}$ instead of
$\frac{2 \beta^k c_{\text{max}}}{1-\beta} \leq \varepsilon$, whereas the theorem statement (line
247) gives the intended condition $k \geq \log((1-\beta)\varepsilon / (2 c_{\text{max}})) /
\log \beta$. Here `threshold_bound_of_log_le` and `proposedStrategy_eps_optimal` formalize the
exact statement of Theorem 3 under $0 \le c(m, u)$ and $c_{\max} > 0$, extending $g^*_\varepsilon$
to $z > k$ via `clampTruncInfoState`. See `Papers/arxiv_2012_00961/README.md`.
-/

public section
noncomputable section
open Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2012_00961

private lemma sum_pmf_toReal_eq_one_trunc {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ a : α, (μ a).toReal = 1 := by
  have h1 : ∑ a : α, μ a = 1 := by simpa using μ.tsum_coe
  rw [← ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top μ a), h1, ENNReal.toReal_one]

private lemma sum_pure_toReal_mul {α : Type*} [Fintype α] (x₀ : α) (f : α → ℝ) :
    ∑ x : α, (PMF.pure x₀ x).toReal * f x = f x₀ := by
  classical
  refine (Finset.sum_eq_single x₀ (fun x _ hx ↦ by simp [PMF.pure_apply, hx])
    (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp [PMF.pure_apply])

/-! ### Finite-State Truncated Bellman Equation $\hat V_k$ (Equation `(10)`) -/

/-- Finite truncated information-state space $\mathcal{M} \times \{0, 1, \dots, k\}$. -/
abbrev TruncInfoState (n k : ℕ) := Fin (n + 1) × Fin (k + 1)

/-- Project `InfoState n` onto `TruncInfoState n k` by clamping $z$ to $\min(z, k)$. -/
def clampTruncInfoState (n k : ℕ) (sz : InfoState n) : TruncInfoState n k :=
  (sz.1, ⟨min sz.2 k, Nat.lt_succ_of_le (Nat.min_le_right sz.2 k)⟩)

@[simp] lemma clampTruncInfoState_fst (n k : ℕ) (sz : InfoState n) :
    (clampTruncInfoState n k sz).1 = sz.1 := by rw [clampTruncInfoState]

@[simp] lemma clampTruncInfoState_snd_val (n k : ℕ) (sz : InfoState n) :
    (clampTruncInfoState n k sz).2.val = min sz.2 k := by rw [clampTruncInfoState]

@[simp] lemma clampTruncInfoState_trunc (n k : ℕ) (sz : TruncInfoState n k) :
    clampTruncInfoState n k (sz.1, sz.2.val) = sz := by
  ext; · simp
  · simp [Nat.min_eq_left (Nat.le_of_lt_succ sz.2.isLt)]

private lemma sum_map_zero_toReal_mul {n k : ℕ} (μ : PMF (Fin (n + 1)))
    (V : TruncInfoState n k → ℝ) :
    (∑ sz' : TruncInfoState n k, ((μ.map fun m ↦ (m, (0 : Fin (k + 1)))) sz').toReal * V sz') =
      ∑ m : Fin (n + 1), (μ m).toReal * V (m, 0) := by
  classical
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hterm (z : Fin (k + 1)) :
      ((μ.map fun m' ↦ (m', (0 : Fin (k + 1)))) (m, z)).toReal =
        if z = 0 then (μ m).toReal else 0 := by
    simp only [PMF.map_apply, tsum_fintype, Prod.mk.injEq]
    split_ifs with hz
    · subst hz; simp only [and_true]
      have h1 : (∑ m' : Fin (n + 1), if m = m' then μ m' else 0) = μ m :=
        (Finset.sum_eq_single m (fun m' _ hm' ↦ by simp [hm'.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp)
      rw [h1]
    · simp [hz]
  simp_rw [hterm]; simp

section ApproxBellman

variable (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1)

/-- Transition kernel of the finite-state approximate MDP on `TruncInfoState n k`. -/
def approxKernel (k : ℕ) (sz : TruncInfoState n k) (u : FaultAction) :
    PMF (TruncInfoState n k) :=
  match u with
  | .doNothing =>
    if h : sz.2.val < k then PMF.pure (sz.1, ⟨sz.2.val + 1, by omega⟩) else PMF.pure (0, 0)
  | .inspect => (tmStepPMF n p hp (sz.2.val + 1) sz.1).map fun m ↦ (m, 0)
  | .repair => PMF.pure (0, 0)

@[simp] lemma approxKernel_doNothing (k : ℕ) (sz : TruncInfoState n k) :
    approxKernel n p hp k sz .doNothing =
      if h : sz.2.val < k then PMF.pure (sz.1, ⟨sz.2.val + 1, by omega⟩) else PMF.pure (0, 0) := by
  simp [approxKernel]

@[simp] lemma approxKernel_inspect (k : ℕ) (sz : TruncInfoState n k) :
    approxKernel n p hp k sz .inspect =
      (tmStepPMF n p hp (sz.2.val + 1) sz.1).map fun m ↦ (m, 0) := by simp [approxKernel]

@[simp] lemma approxKernel_repair (k : ℕ) (sz : TruncInfoState n k) :
    approxKernel n p hp k sz .repair = PMF.pure (0, 0) := by simp [approxKernel]

variable (c : Fin (n + 1) → FaultAction → ℝ) (k : ℕ)

/-- Optimal value function $\hat V_k(s, z)$ of the finite-state approximate MDP on
`TruncInfoState n k`, defined via `ProbabilityTheory.optValue` on negated costs. -/
def approxOptValue {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (sz : TruncInfoState n k) : ℝ :=
  -ProbabilityTheory.optValue (approxKernel n p hp k)
    (fun sz' u ↦ -hatC n p hp c (sz'.1, sz'.2.val) u) hβ₀ hβ₁ sz

lemma approxOptValue_def {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (sz : TruncInfoState n k) :
    approxOptValue n p hp c k hβ₀ hβ₁ sz =
      -ProbabilityTheory.optValue (approxKernel n p hp k)
        (fun sz' u ↦ -hatC n p hp c (sz'.1, sz'.2.val) u) hβ₀ hβ₁ sz := by rw [approxOptValue]

/-- One-step truncated Bellman action values $\hat V_k^1, \hat V_k^2, \hat V_k^3$ from
equation `(10)`. -/
def approxBellmanActionVal (β : ℝ) (V : TruncInfoState n k → ℝ) (sz : TruncInfoState n k)
    (u : FaultAction) : ℝ :=
  match u with
  | .doNothing =>
    hatC n p hp c (sz.1, sz.2.val) .doNothing +
      β * (if h : sz.2.val < k then V (sz.1, ⟨sz.2.val + 1, by omega⟩) else V (0, 0))
  | .inspect =>
    hatC n p hp c (sz.1, sz.2.val) .inspect +
      β * ∑ m : Fin (n + 1), (tmStepPMF n p hp (sz.2.val + 1) sz.1 m).toReal * V (m, 0)
  | .repair => hatC n p hp c (sz.1, sz.2.val) .repair + β * V (0, 0)

@[simp] lemma approxBellmanActionVal_doNothing (β : ℝ) (V : TruncInfoState n k → ℝ)
    (sz : TruncInfoState n k) :
    approxBellmanActionVal n p hp c k β V sz .doNothing =
      hatC n p hp c (sz.1, sz.2.val) .doNothing +
        β * (if h : sz.2.val < k then V (sz.1, ⟨sz.2.val + 1, by omega⟩) else V (0, 0)) := by
  simp [approxBellmanActionVal]

@[simp] lemma approxBellmanActionVal_inspect (β : ℝ) (V : TruncInfoState n k → ℝ)
    (sz : TruncInfoState n k) :
    approxBellmanActionVal n p hp c k β V sz .inspect =
      hatC n p hp c (sz.1, sz.2.val) .inspect +
        β * ∑ m : Fin (n + 1), (tmStepPMF n p hp (sz.2.val + 1) sz.1 m).toReal * V (m, 0) := by
  simp [approxBellmanActionVal]

@[simp] lemma approxBellmanActionVal_repair (β : ℝ) (V : TruncInfoState n k → ℝ)
    (sz : TruncInfoState n k) :
    approxBellmanActionVal n p hp c k β V sz .repair =
      hatC n p hp c (sz.1, sz.2.val) .repair + β * V (0, 0) := by simp [approxBellmanActionVal]

/-- Sign duality between `approxBellmanActionVal` and `ProbabilityTheory.bellmanActionVal`
on negated costs and value functions. -/
theorem approxBellmanActionVal_eq_neg_bellmanActionVal (β : ℝ) (V : TruncInfoState n k → ℝ)
    (sz : TruncInfoState n k) (u : FaultAction) :
    approxBellmanActionVal n p hp c k β V sz u =
      -ProbabilityTheory.bellmanActionVal (approxKernel n p hp k)
        (fun sz' u' ↦ -hatC n p hp c (sz'.1, sz'.2.val) u') β (fun sz' ↦ -V sz') sz u := by
  classical
  rw [ProbabilityTheory.bellmanActionVal_def]
  have hneg :
      -(-hatC n p hp c (sz.1, sz.2.val) u +
          β * ∑ sz' : TruncInfoState n k,
            (approxKernel n p hp k sz u sz').toReal * (-V sz')) =
        hatC n p hp c (sz.1, sz.2.val) u +
          β * ∑ sz' : TruncInfoState n k,
            (approxKernel n p hp k sz u sz').toReal * V sz' := by
    simp only [mul_neg, Finset.sum_neg_distrib]; ring
  rw [hneg]
  cases u with
  | doNothing =>
    rw [approxBellmanActionVal_doNothing, approxKernel_doNothing]
    congr 2; split_ifs with h
    · exact (sum_pure_toReal_mul (sz.1, ⟨sz.2.val + 1, by omega⟩) V).symm
    · exact (sum_pure_toReal_mul (0, 0) V).symm
  | inspect =>
    rw [approxBellmanActionVal_inspect, approxKernel_inspect]
    congr 2; exact (sum_map_zero_toReal_mul _ V).symm
  | repair =>
    rw [approxBellmanActionVal_repair, approxKernel_repair]
    congr 2; exact (sum_pure_toReal_mul (0, 0) V).symm

/-- **Equation `(10)`**: Finite-state truncated Bellman optimality
equation $\hat V_k(s, z) = \min_{u \in \mathcal{U}} \hat V_k^u(s, z)$ on `TruncInfoState n k`. -/
theorem approxOptValue_bellman_eq {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (sz : TruncInfoState n k) :
    approxOptValue n p hp c k hβ₀ hβ₁ sz =
      Finset.univ.inf' Finset.univ_nonempty
        (fun u ↦ approxBellmanActionVal n p hp c k β
          (approxOptValue n p hp c k hβ₀ hβ₁) sz u) := by
  let P := approxKernel n p hp k
  let r : TruncInfoState n k → FaultAction → ℝ :=
    fun sz' u ↦ -hatC n p hp c (sz'.1, sz'.2.val) u
  have hfix := congrFun (ProbabilityTheory.optBellmanOp_optValue P r hβ₀ hβ₁) sz
  apply le_antisymm
  · rw [Finset.le_inf'_iff]; intro u _
    rw [approxBellmanActionVal_eq_neg_bellmanActionVal]
    simp only [approxOptValue_def, neg_neg, neg_le_neg_iff]; rw [← hfix]
    exact ProbabilityTheory.bellmanActionVal_le_optBellmanOp P r β
      (ProbabilityTheory.optValue P r hβ₀ hβ₁) sz u
  · obtain ⟨u_max, _, hu_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun u ↦ ProbabilityTheory.bellmanActionVal P r β
        (ProbabilityTheory.optValue P r hβ₀ hβ₁) sz u)
    refine (Finset.inf'_le
      (fun u ↦ approxBellmanActionVal n p hp c k β
        (approxOptValue n p hp c k hβ₀ hβ₁) sz u) (Finset.mem_univ u_max)).trans ?_
    rw [approxBellmanActionVal_eq_neg_bellmanActionVal]
    simp only [approxOptValue_def, neg_neg, neg_le_neg_iff]
    rw [← hfix, ProbabilityTheory.optBellmanOp_apply, hu_max]

/-- Uniform bound $|\hat V_k(s, z)| \le c_{\max} / (1 - \beta)$ on `TruncInfoState n k`. -/
theorem abs_approxOptValue_le {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {cmax : ℝ} (hc : ∀ m u, |c m u| ≤ cmax) (sz : TruncInfoState n k) :
    |approxOptValue n p hp c k hβ₀ hβ₁ sz| ≤ cmax / (1 - β) := by
  let P := approxKernel n p hp k
  let r : TruncInfoState n k → FaultAction → ℝ := fun sz' u ↦ -hatC n p hp c (sz'.1, sz'.2.val) u
  have hcmax : 0 ≤ cmax := (abs_nonneg _).trans (hc 0 .doNothing)
  have hiter := ProbabilityTheory.norm_iterate_optBellmanOp_sub_optValue_le P r hβ₀ hβ₁ 0 0
  simp only [Function.iterate_zero, id_eq, zero_sub, sub_zero, norm_neg, pow_zero, one_div] at hiter
  have h0norm : ‖ProbabilityTheory.optBellmanOp P r β 0‖ ≤ cmax := by
    refine (pi_norm_le_iff_of_nonneg hcmax).mpr fun sz' ↦ ?_
    rw [ProbabilityTheory.optBellmanOp_apply, Real.norm_eq_abs]
    obtain ⟨u_max, _, hu_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun u ↦ ProbabilityTheory.bellmanActionVal P r β 0 sz' u)
    rw [hu_max, ProbabilityTheory.bellmanActionVal_zero_val]
    simpa [r] using abs_hatC_le n p hp c hc (sz'.1, sz'.2.val) u_max
  have hsz_le : |ProbabilityTheory.optValue P r hβ₀ hβ₁ sz| ≤
      ‖ProbabilityTheory.optValue P r hβ₀ hβ₁‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (ProbabilityTheory.optValue P r hβ₀ hβ₁) sz
  rw [approxOptValue_def, abs_neg, div_eq_inv_mul]
  exact hsz_le.trans (hiter.trans (mul_le_mul_of_nonneg_left h0norm
    (inv_nonneg.mpr (sub_pos.mpr hβ₁).le)))

/-- Pointwise nonnegativity of `approxOptValue` when per-step costs are nonnegative. -/
theorem approxOptValue_nonneg {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hc0 : ∀ m u, 0 ≤ c m u) (sz : TruncInfoState n k) :
    0 ≤ approxOptValue n p hp c k hβ₀ hβ₁ sz := by
  let P := approxKernel n p hp k
  let r : TruncInfoState n k → FaultAction → ℝ := fun sz' u ↦ -hatC n p hp c (sz'.1, sz'.2.val) u
  have hle0 : ProbabilityTheory.optBellmanOp P r β 0 ≤ 0 := by
    intro sz'
    rw [ProbabilityTheory.optBellmanOp_apply, Finset.sup'_le_iff]; intro u _
    rw [ProbabilityTheory.bellmanActionVal_zero_val]; dsimp only [r, Pi.zero_apply]
    rw [neg_nonpos, hatC_eq_sum_tmStepPMF]
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hc0 m u) ENNReal.toReal_nonneg
  rw [approxOptValue_def, neg_nonneg]
  exact ProbabilityTheory.optValue_le_of_optBellmanOp_le P r hβ₀ hβ₁ hle0 sz

/-! ### Proposed Near-Optimal Strategy $g^*_\varepsilon$ (Equation `(11)`) -/

/-- Action selection rule of the proposed near-optimal strategy $g^*_\varepsilon$ on
`TruncInfoState n k` (equation `(11)`). -/
def proposedStrategyTrunc {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (sz : TruncInfoState n k) : FaultAction :=
  if approxBellmanActionVal n p hp c k β (approxOptValue n p hp c k hβ₀ hβ₁) sz .doNothing =
      approxOptValue n p hp c k hβ₀ hβ₁ sz then .doNothing
  else if approxBellmanActionVal n p hp c k β (approxOptValue n p hp c k hβ₀ hβ₁) sz .inspect =
      approxOptValue n p hp c k hβ₀ hβ₁ sz then .inspect
  else .repair

/-- Proposed stationary near-optimal strategy $g^*_\varepsilon : \mathrm{InfoPolicy}\,n$
obtained by evaluating `proposedStrategyTrunc` at `clampTruncInfoState n k sz`. -/
def proposedStrategy {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) : InfoPolicy n :=
  fun sz ↦ proposedStrategyTrunc n p hp c k hβ₀ hβ₁ (clampTruncInfoState n k sz)

@[simp] lemma proposedStrategy_apply {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (sz : InfoState n) :
    proposedStrategy n p hp c k hβ₀ hβ₁ sz =
      proposedStrategyTrunc n p hp c k hβ₀ hβ₁ (clampTruncInfoState n k sz) := by
  rw [proposedStrategy]

/-- `proposedStrategyTrunc` achieves the minimum in the truncated Bellman equation `(10)` at
every state `sz : TruncInfoState n k`. -/
theorem proposedStrategyTrunc_bellman_eq {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (sz : TruncInfoState n k) :
    approxBellmanActionVal n p hp c k β (approxOptValue n p hp c k hβ₀ hβ₁) sz
      (proposedStrategyTrunc n p hp c k hβ₀ hβ₁ sz) =
      approxOptValue n p hp c k hβ₀ hβ₁ sz := by
  obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun u ↦ approxBellmanActionVal n p hp c k β (approxOptValue n p hp c k hβ₀ hβ₁) sz u)
  rw [← approxOptValue_bellman_eq] at hu₀
  unfold proposedStrategyTrunc
  split_ifs with h1 h2
  · exact h1
  · exact h2
  · cases u₀ <;> simp_all

/-! ### Logarithmic Horizon Threshold, Contraction Error, and Theorem 3 -/

omit n p hp c k in
/-- Logarithmic horizon condition
$k \ge \log((1 - \beta)\varepsilon / (2 c_{\max})) / \log \beta$ implies
$2 \beta^k c_{\max} / (1 - \beta) \le \varepsilon$. -/
theorem threshold_bound_of_log_le {β ε cmax : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hε : 0 < ε) (hcmax : 0 < cmax) {k : ℕ}
    (hk : (k : ℝ) ≥ Real.log ((1 - β) * ε / (2 * cmax)) / Real.log β) :
    2 * β ^ k * cmax / (1 - β) ≤ ε := by
  have hmul_log : (k : ℝ) * Real.log β ≤ Real.log ((1 - β) * ε / (2 * cmax)) :=
    (div_le_iff_of_neg (Real.log_neg hβ₀ hβ₁)).mp hk
  rw [← Real.log_pow, Real.log_le_log_iff (pow_pos hβ₀ k) (by positivity)] at hmul_log
  have hmul_c : β ^ k * (2 * cmax) ≤ (1 - β) * ε := (le_div_iff₀ (by positivity)).mp hmul_log
  rw [div_le_iff₀ (sub_pos.mpr hβ₁)]; linarith

private def truncActionGap {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (W : ExactValueSpace n) (sz : TruncInfoState n k) (u : FaultAction) : ℝ :=
  match u with
  | .doNothing =>
    if h : sz.2.val < k then
      |W (sz.1, sz.2.val + 1) -
        approxOptValue n p hp c k hβ₀ hβ₁ (sz.1, ⟨sz.2.val + 1, by omega⟩)|
    else |W (sz.1, k + 1) - approxOptValue n p hp c k hβ₀ hβ₁ (0, 0)|
  | .inspect =>
    ∑ m : Fin (n + 1), (tmStepPMF n p hp (sz.2.val + 1) sz.1 m).toReal *
      |W (m, 0) - approxOptValue n p hp c k hβ₀ hβ₁ (m, 0)|
  | .repair => |W (0, 0) - approxOptValue n p hp c k hβ₀ hβ₁ (0, 0)|

private lemma abs_exact_sub_approxBellmanActionVal_le {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (W : ExactValueSpace n) (sz : TruncInfoState n k) (u : FaultAction) :
    |exactBellmanActionVal n p hp c β W (sz.1, sz.2.val) u -
      approxBellmanActionVal n p hp c k β (approxOptValue n p hp c k hβ₀ hβ₁) sz u| ≤
      β * truncActionGap n p hp c k hβ₀ hβ₁ W sz u := by
  set Vhat := approxOptValue n p hp c k hβ₀ hβ₁
  cases u with
  | doNothing =>
    rw [exactBellmanActionVal_doNothing, approxBellmanActionVal_doNothing, truncActionGap]
    have hdiff : (hatC n p hp c (sz.1, sz.2.val) .doNothing + β * W (sz.1, sz.2.val + 1)) -
        (hatC n p hp c (sz.1, sz.2.val) .doNothing +
          β * (if h : sz.2.val < k then Vhat (sz.1, ⟨sz.2.val + 1, by omega⟩) else Vhat (0, 0))) =
        β * (W (sz.1, sz.2.val + 1) -
          (if h : sz.2.val < k then Vhat (sz.1, ⟨sz.2.val + 1, by omega⟩) else Vhat (0, 0))) := by
      ring
    rw [hdiff, abs_mul, abs_of_nonneg hβ₀]
    refine mul_le_mul_of_nonneg_left ?_ hβ₀
    split_ifs with h; · exact le_rfl
    · have hzk : sz.2.val = k := by omega
      simp [hzk, Vhat]
  | inspect =>
    rw [exactBellmanActionVal_inspect, approxBellmanActionVal_inspect, truncActionGap]
    have hdiff :
        (hatC n p hp c (sz.1, sz.2.val) .inspect +
          β * ∑ m : Fin (n + 1), (tmStepPMF n p hp (sz.2.val + 1) sz.1 m).toReal * W (m, 0)) -
        (hatC n p hp c (sz.1, sz.2.val) .inspect +
          β * ∑ m : Fin (n + 1), (tmStepPMF n p hp (sz.2.val + 1) sz.1 m).toReal * Vhat (m, 0)) =
        β * ∑ m : Fin (n + 1), (tmStepPMF n p hp (sz.2.val + 1) sz.1 m).toReal *
          (W (m, 0) - Vhat (m, 0)) := by
      rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hdiff, abs_mul, abs_of_nonneg hβ₀]
    refine mul_le_mul_of_nonneg_left ?_ hβ₀
    calc
      |∑ m : Fin (n + 1), (tmStepPMF n p hp (sz.2.val + 1) sz.1 m).toReal *
          (W (m, 0) - Vhat (m, 0))|
        ≤ ∑ m : Fin (n + 1), |(tmStepPMF n p hp (sz.2.val + 1) sz.1 m).toReal *
            (W (m, 0) - Vhat (m, 0))| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m : Fin (n + 1), (tmStepPMF n p hp (sz.2.val + 1) sz.1 m).toReal *
            |W (m, 0) - Vhat (m, 0)| :=
          Finset.sum_congr rfl fun m _ ↦ by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  | repair =>
    rw [exactBellmanActionVal_repair, approxBellmanActionVal_repair, truncActionGap]
    have hdiff : (hatC n p hp c (sz.1, sz.2.val) .repair + β * W (0, 0)) -
        (hatC n p hp c (sz.1, sz.2.val) .repair + β * Vhat (0, 0)) =
        β * (W (0, 0) - Vhat (0, 0)) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg hβ₀]

/-- Backward-induction and `z = 0` contraction error bound: any bounded value function
`W : ExactValueSpace n` within `D ≥ 0` of `approxOptValue ... (0, 0)` whose error on
`TruncInfoState n k` is dominated by a Bellman action backup satisfies
`|W (0, 0) - approxOptValue ... (0, 0)| ≤ β ^ (k + 1) * D`. -/
theorem trunc_bellman_error_bound {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (W : ExactValueSpace n) {D : ℝ} (hD₀ : 0 ≤ D)
    (hbound : ∀ sz : InfoState n, |W sz - approxOptValue n p hp c k hβ₀ hβ₁ (0, 0)| ≤ D)
    (hbellman : ∀ sz : TruncInfoState n k, ∃ u : FaultAction,
      |W (sz.1, sz.2.val) - approxOptValue n p hp c k hβ₀ hβ₁ sz| ≤
        |exactBellmanActionVal n p hp c β W (sz.1, sz.2.val) u -
          approxBellmanActionVal n p hp c k β (approxOptValue n p hp c k hβ₀ hβ₁) sz u|) :
    |W (0, 0) - approxOptValue n p hp c k hβ₀ hβ₁ (0, 0)| ≤ β ^ (k + 1) * D := by
  let g : TruncInfoState n k → ℝ :=
    fun sz ↦ |W (sz.1, sz.2.val) - approxOptValue n p hp c k hβ₀ hβ₁ sz|
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty g
  have hC_ge : ∀ sz : TruncInfoState n k, g sz ≤ C := fun sz ↦ Finset.le_sup' g (Finset.mem_univ sz)
  have hC_nonneg : 0 ≤ C := (abs_nonneg _).trans (hC_ge (0, 0))
  have hiter : ∀ (N : ℕ) (sz : TruncInfoState n k),
      g sz ≤ β ^ (k + 1 - sz.2.val) * D + β ^ N * C := by
    intro N; induction N with
    | zero =>
      intro sz; rw [pow_zero, one_mul]
      exact le_add_of_nonneg_of_le (mul_nonneg (pow_nonneg hβ₀ _) hD₀) (hC_ge sz)
    | succ N ih =>
      intro sz; obtain ⟨u, hu⟩ := hbellman sz
      have hstep : g sz ≤ β * truncActionGap n p hp c k hβ₀ hβ₁ W sz u :=
        hu.trans (abs_exact_sub_approxBellmanActionVal_le n p hp c k hβ₀ hβ₁ W sz u)
      have hpow_le : β ^ (k + 2) ≤ β ^ (k + 1 - sz.2.val) :=
        pow_le_pow_of_le_one hβ₀ hβ₁.le (by omega)
      have hfinish (hgap : truncActionGap n p hp c k hβ₀ hβ₁ W sz u ≤
          β ^ (k + 1) * D + β ^ N * C) :
          g sz ≤ β ^ (k + 1 - sz.2.val) * D + β ^ (N + 1) * C := by
        calc
          g sz ≤ β * (β ^ (k + 1) * D + β ^ N * C) :=
              hstep.trans (mul_le_mul_of_nonneg_left hgap hβ₀)
          _ = β ^ (k + 2) * D + β ^ (N + 1) * C := by rw [pow_succ', pow_succ']; ring
          _ ≤ β ^ (k + 1 - sz.2.val) * D + β ^ (N + 1) * C :=
              add_le_add_left (mul_le_mul_of_nonneg_right hpow_le hD₀) _
      cases u with
      | doNothing =>
        simp only [truncActionGap] at hstep
        split_ifs at hstep with hlt
        · have hpow : k + 1 - (sz.2.val + 1) + 1 = k + 1 - sz.2.val := by omega
          calc
            g sz ≤ β * g (sz.1, ⟨sz.2.val + 1, by omega⟩) := hstep
            _ ≤ β * (β ^ (k + 1 - (sz.2.val + 1)) * D + β ^ N * C) :=
                mul_le_mul_of_nonneg_left (ih (sz.1, ⟨sz.2.val + 1, by omega⟩)) hβ₀
            _ = β ^ (k + 1 - sz.2.val) * D + β ^ (N + 1) * C := by
                rw [← hpow, pow_succ', pow_succ']; ring
        · have hzk : k + 1 - sz.2.val = 1 := by omega
          calc
            g sz ≤ β * |W (sz.1, k + 1) - approxOptValue n p hp c k hβ₀ hβ₁ (0, 0)| := hstep
            _ ≤ β * D := mul_le_mul_of_nonneg_left (hbound (sz.1, k + 1)) hβ₀
            _ = β ^ (k + 1 - sz.2.val) * D := by rw [hzk, pow_one]
            _ ≤ β ^ (k + 1 - sz.2.val) * D + β ^ (N + 1) * C :=
                le_add_of_nonneg_right (mul_nonneg (pow_nonneg hβ₀ _) hC_nonneg)
      | inspect =>
        refine hfinish ?_; simp only [truncActionGap]
        calc
          ∑ m : Fin (n + 1), (tmStepPMF n p hp (sz.2.val + 1) sz.1 m).toReal * g (m, 0)
            ≤ ∑ m : Fin (n + 1), (tmStepPMF n p hp (sz.2.val + 1) sz.1 m).toReal *
                (β ^ (k + 1) * D + β ^ N * C) :=
              Finset.sum_le_sum fun m _ ↦
                mul_le_mul_of_nonneg_left (ih (m, 0)) ENNReal.toReal_nonneg
          _ = (∑ m : Fin (n + 1), (tmStepPMF n p hp (sz.2.val + 1) sz.1 m).toReal) *
                (β ^ (k + 1) * D + β ^ N * C) := (Finset.sum_mul _ _ _).symm
          _ = β ^ (k + 1) * D + β ^ N * C := by rw [sum_pmf_toReal_eq_one_trunc, one_mul]
      | repair => exact hfinish (ih (0, 0))
  have htend :
      Tendsto (fun N : ℕ ↦ β ^ (k + 1) * D + β ^ N * C) atTop (𝓝 (β ^ (k + 1) * D)) := by
    simpa [zero_mul, add_zero] using
      tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀ hβ₁).mul_const C)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun N ↦ by simpa [g] using hiter N (0, 0)

omit k in
private lemma norm_infoPolicyValue_le {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hc : ∃ cmax ≥ 0, ∀ m u, |c m u| ≤ cmax) (π : InfoPolicy n)
    {cmax : ℝ} (hcmax : 0 ≤ cmax) (hcb : ∀ m u, |c m u| ≤ cmax) :
    ‖infoPolicyValue n p hp c hβ₀ hβ₁ hc π‖ ≤ cmax / (1 - β) := by
  set Vπ := infoPolicyValue n p hp c hβ₀ hβ₁ hc π
  have hnorm : ‖Vπ‖ ≤ cmax + β * ‖Vπ‖ := by
    refine (ProbabilityTheory.WeightedSupFun.norm_le_iff
      (add_nonneg hcmax (mul_nonneg hβ₀ (norm_nonneg Vπ)))).mpr fun sz ↦ ?_
    rw [mul_one, infoPolicyValue_bellman_eq]
    simpa [abs_of_nonneg hβ₀] using abs_exactBellmanActionVal_le n p hp c hcb β Vπ sz (π sz)
  rw [le_div_iff₀ (sub_pos.mpr hβ₁)]; linarith

omit k in
private lemma abs_exactOptValue_le_div {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hc : ∃ cmax ≥ 0, ∀ m u, |c m u| ≤ cmax)
    {cmax : ℝ} (hcmax : 0 ≤ cmax) (hcb : ∀ m u, |c m u| ≤ cmax) (sz : InfoState n) :
    |exactOptValue n p hp c hβ₀ hβ₁ hc sz| ≤ cmax / (1 - β) := by
  have h1 : |exactOptValue n p hp c hβ₀ hβ₁ hc sz| ≤ ‖exactOptValue n p hp c hβ₀ hβ₁ hc‖ := by
    simpa using ProbabilityTheory.WeightedSupFun.abs_apply_le_norm_mul
      (exactOptValue n p hp c hβ₀ hβ₁ hc) sz
  exact h1.trans (norm_exactOptValue_le n p hp c hβ₀ hβ₁ hc hcmax hcb)

omit k in
private lemma abs_infoPolicyValue_le_div {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hc : ∃ cmax ≥ 0, ∀ m u, |c m u| ≤ cmax) (π : InfoPolicy n)
    {cmax : ℝ} (hcmax : 0 ≤ cmax) (hcb : ∀ m u, |c m u| ≤ cmax) (sz : InfoState n) :
    |infoPolicyValue n p hp c hβ₀ hβ₁ hc π sz| ≤ cmax / (1 - β) := by
  have h1 : |infoPolicyValue n p hp c hβ₀ hβ₁ hc π sz| ≤
      ‖infoPolicyValue n p hp c hβ₀ hβ₁ hc π‖ := by
    simpa using ProbabilityTheory.WeightedSupFun.abs_apply_le_norm_mul
      (infoPolicyValue n p hp c hβ₀ hβ₁ hc π) sz
  exact h1.trans (norm_infoPolicyValue_le n p hp c hβ₀ hβ₁ hc π hcmax hcb)

omit k in
private lemma infoPolicyValue_nonneg {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hc : ∃ cmax ≥ 0, ∀ m u, |c m u| ≤ cmax) (π : InfoPolicy n)
    (hc0 : ∀ m u, 0 ≤ c m u) (sz : InfoState n) :
    0 ≤ infoPolicyValue n p hp c hβ₀ hβ₁ hc π sz := by
  set Vπ := infoPolicyValue n p hp c hβ₀ hβ₁ hc π
  have hbdd : BddBelow (Set.range fun s : InfoState n ↦ Vπ s) := by
    refine ⟨-‖Vπ‖, ?_⟩; rintro _ ⟨s, rfl⟩
    have h1 : |Vπ s| ≤ ‖Vπ‖ := by
      simpa using ProbabilityTheory.WeightedSupFun.abs_apply_le_norm_mul Vπ s
    linarith [(abs_le.mp h1).1]
  set m_inf := sInf (Set.range fun s : InfoState n ↦ Vπ s)
  have hm_le : ∀ s : InfoState n, m_inf ≤ Vπ s := fun s ↦ csInf_le hbdd ⟨s, rfl⟩
  have hm_step : β * m_inf ≤ m_inf := by
    refine le_csInf ⟨Vπ (0, 0), ⟨(0, 0), rfl⟩⟩ ?_
    rintro _ ⟨s, rfl⟩; change β * m_inf ≤ Vπ s; rw [infoPolicyValue_bellman_eq]
    have hc_nonneg : 0 ≤ hatC n p hp c s (π s) := by
      rw [hatC_eq_sum_tmStepPMF]
      exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hc0 m (π s)) ENNReal.toReal_nonneg
    cases hu : π s with
    | doNothing =>
      rw [hu] at hc_nonneg; rw [exactBellmanActionVal_doNothing]
      linarith [mul_le_mul_of_nonneg_left (hm_le (s.1, s.2 + 1)) hβ₀]
    | inspect =>
      rw [hu] at hc_nonneg; rw [exactBellmanActionVal_inspect]
      have hsum : m_inf ≤ ∑ m : Fin (n + 1),
          (tmStepPMF n p hp (s.2 + 1) s.1 m).toReal * Vπ (m, 0) := by
        calc
          m_inf = ∑ m : Fin (n + 1), (tmStepPMF n p hp (s.2 + 1) s.1 m).toReal * m_inf := by
              rw [← Finset.sum_mul, sum_pmf_toReal_eq_one_trunc, one_mul]
          _ ≤ ∑ m : Fin (n + 1), (tmStepPMF n p hp (s.2 + 1) s.1 m).toReal * Vπ (m, 0) :=
              Finset.sum_le_sum fun m _ ↦
                mul_le_mul_of_nonneg_left (hm_le (m, 0)) ENNReal.toReal_nonneg
      linarith [mul_le_mul_of_nonneg_left hsum hβ₀]
    | repair =>
      rw [hu] at hc_nonneg; rw [exactBellmanActionVal_repair]
      linarith [mul_le_mul_of_nonneg_left (hm_le (0, 0)) hβ₀]
  exact (by nlinarith : 0 ≤ m_inf).trans (hm_le sz)

private lemma exactOptValue_bellman_gap_exists {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hc : ∃ cmax ≥ 0, ∀ m u, |c m u| ≤ cmax) (sz : TruncInfoState n k) :
    ∃ u : FaultAction,
      |exactOptValue n p hp c hβ₀ hβ₁ hc (sz.1, sz.2.val) -
        approxOptValue n p hp c k hβ₀ hβ₁ sz| ≤
        |exactBellmanActionVal n p hp c β (exactOptValue n p hp c hβ₀ hβ₁ hc) (sz.1, sz.2.val) u -
          approxBellmanActionVal n p hp c k β (approxOptValue n p hp c k hβ₀ hβ₁) sz u| := by
  set Vstar := exactOptValue n p hp c hβ₀ hβ₁ hc
  set Vhat := approxOptValue n p hp c k hβ₀ hβ₁
  rcases le_total (Vhat sz) (Vstar (sz.1, sz.2.val)) with hle | hle
  · refine ⟨proposedStrategyTrunc n p hp c k hβ₀ hβ₁ sz, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    have h1 : Vstar (sz.1, sz.2.val) ≤
        exactBellmanActionVal n p hp c β Vstar (sz.1, sz.2.val)
          (proposedStrategyTrunc n p hp c k hβ₀ hβ₁ sz) := by
      rw [exactOptValue_bellman_eq]; exact Finset.inf'_le _ (Finset.mem_univ _)
    have h2 : approxBellmanActionVal n p hp c k β Vhat sz
        (proposedStrategyTrunc n p hp c k hβ₀ hβ₁ sz) = Vhat sz :=
      proposedStrategyTrunc_bellman_eq n p hp c k hβ₀ hβ₁ sz
    rw [← h2]; exact (sub_le_sub_right h1 _).trans (le_abs_self _)
  · refine ⟨exactOptStrategy n p hp c hβ₀ hβ₁ hc (sz.1, sz.2.val), ?_⟩
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm]
    have h1 : Vhat sz ≤ approxBellmanActionVal n p hp c k β Vhat sz
        (exactOptStrategy n p hp c hβ₀ hβ₁ hc (sz.1, sz.2.val)) := by
      dsimp only [Vhat]; rw [approxOptValue_bellman_eq]; exact Finset.inf'_le _ (Finset.mem_univ _)
    have h2 := exactOptStrategy_bellman_eq n p hp c hβ₀ hβ₁ hc (sz.1, sz.2.val)
    exact (sub_le_sub h1 h2.le).trans (le_abs_self _)

private lemma proposedStrategy_bellman_gap_exists {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hc : ∃ cmax ≥ 0, ∀ m u, |c m u| ≤ cmax) (sz : TruncInfoState n k) :
    ∃ u : FaultAction,
      |infoPolicyValue n p hp c hβ₀ hβ₁ hc (proposedStrategy n p hp c k hβ₀ hβ₁) (sz.1, sz.2.val) -
        approxOptValue n p hp c k hβ₀ hβ₁ sz| ≤
        |exactBellmanActionVal n p hp c β
          (infoPolicyValue n p hp c hβ₀ hβ₁ hc (proposedStrategy n p hp c k hβ₀ hβ₁))
          (sz.1, sz.2.val) u -
          approxBellmanActionVal n p hp c k β (approxOptValue n p hp c k hβ₀ hβ₁) sz u| := by
  refine ⟨proposedStrategyTrunc n p hp c k hβ₀ hβ₁ sz, ?_⟩
  have h1 := infoPolicyValue_bellman_eq n p hp c hβ₀ hβ₁ hc
    (proposedStrategy n p hp c k hβ₀ hβ₁) (sz.1, sz.2.val)
  simp only [proposedStrategy_apply, clampTruncInfoState_trunc] at h1
  rw [h1, proposedStrategyTrunc_bellman_eq]

private lemma proposedStrategy_suboptimality_of_diff_bound {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hc : ∃ cmax ≥ 0, ∀ m u, |c m u| ≤ cmax) {D : ℝ} (hD₀ : 0 ≤ D)
    (hstar : ∀ sz : InfoState n,
      |exactOptValue n p hp c hβ₀ hβ₁ hc sz - approxOptValue n p hp c k hβ₀ hβ₁ (0, 0)| ≤ D)
    (hpi : ∀ sz : InfoState n,
      |infoPolicyValue n p hp c hβ₀ hβ₁ hc (proposedStrategy n p hp c k hβ₀ hβ₁) sz -
        approxOptValue n p hp c k hβ₀ hβ₁ (0, 0)| ≤ D) :
    |exactOptValue n p hp c hβ₀ hβ₁ hc (0, 0) -
      totalDiscountedCost n p hp c β
        (CausalPolicy.ofInfoPolicy (proposedStrategy n p hp c k hβ₀ hβ₁))| ≤
      2 * β ^ k * D := by
  set Vstar := exactOptValue n p hp c hβ₀ hβ₁ hc
  set π := proposedStrategy n p hp c k hβ₀ hβ₁
  set Vπ := infoPolicyValue n p hp c hβ₀ hβ₁ hc π
  set Vhat := approxOptValue n p hp c k hβ₀ hβ₁
  have herr1 := trunc_bellman_error_bound n p hp c k hβ₀ hβ₁ Vstar hD₀ hstar
    (exactOptValue_bellman_gap_exists n p hp c k hβ₀ hβ₁ hc)
  have herr2 := trunc_bellman_error_bound n p hp c k hβ₀ hβ₁ Vπ hD₀ hpi
    (proposedStrategy_bellman_gap_exists n p hp c k hβ₀ hβ₁ hc)
  rw [← totalDiscountedCost_ofInfoPolicy_bellman_eq n p hp c hβ₀ hβ₁ hc π]
  have hpow : β ^ (k + 1) ≤ β ^ k := by
    rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hβ₀ k) hβ₁.le
  calc
    |Vstar (0, 0) - Vπ (0, 0)|
      ≤ |Vstar (0, 0) - Vhat (0, 0)| + |Vhat (0, 0) - Vπ (0, 0)| := abs_sub_le _ _ _
    _ = |Vstar (0, 0) - Vhat (0, 0)| + |Vπ (0, 0) - Vhat (0, 0)| := by
        rw [abs_sub_comm (Vhat (0, 0))]
    _ ≤ β ^ (k + 1) * D + β ^ (k + 1) * D := add_le_add herr1 herr2
    _ ≤ β ^ k * D + β ^ k * D :=
        add_le_add (mul_le_mul_of_nonneg_right hpow hD₀) (mul_le_mul_of_nonneg_right hpow hD₀)
    _ = 2 * β ^ k * D := by ring

/-- Suboptimality bound for `proposedStrategy` under nonnegative per-step costs
$0 \le c(m, u) \le c_{\max}$:
$|V^*(0, 0) - J(g^*_\varepsilon)| \le 2 \beta^k c_{\max} / (1 - \beta)$. -/
theorem proposedStrategy_suboptimality_bound {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hc : ∃ cmax ≥ 0, ∀ m u, |c m u| ≤ cmax) {cmax : ℝ}
    (hc0 : ∀ m u, 0 ≤ c m u) (hcb : ∀ m u, c m u ≤ cmax) :
    |exactOptValue n p hp c hβ₀ hβ₁ hc (0, 0) -
      totalDiscountedCost n p hp c β
        (CausalPolicy.ofInfoPolicy (proposedStrategy n p hp c k hβ₀ hβ₁))| ≤
      2 * β ^ k * cmax / (1 - β) := by
  have hcmax : 0 ≤ cmax := (hc0 0 .doNothing).trans (hcb 0 .doNothing)
  have hcb_abs : ∀ m u, |c m u| ≤ cmax := fun m u ↦ abs_le.mpr ⟨by linarith [hc0 m u], hcb m u⟩
  have hD₀ : 0 ≤ cmax / (1 - β) := div_nonneg hcmax (sub_pos.mpr hβ₁).le
  have hhat0 := approxOptValue_nonneg n p hp c k hβ₀ hβ₁ hc0 (0, 0)
  have hhat1 := (le_abs_self _).trans (abs_approxOptValue_le n p hp c k hβ₀ hβ₁ hcb_abs (0, 0))
  have hmem : ∀ {x : ℝ}, 0 ≤ x → x ≤ cmax / (1 - β) →
      |x - approxOptValue n p hp c k hβ₀ hβ₁ (0, 0)| ≤ cmax / (1 - β) :=
    fun hx0 hx1 ↦ abs_le.mpr ⟨by linarith, by linarith⟩
  refine (proposedStrategy_suboptimality_of_diff_bound n p hp c k hβ₀ hβ₁ hc hD₀
    (fun sz ↦ hmem (exactOptValue_nonneg n p hp c hβ₀ hβ₁ hc hc0 sz)
      ((le_abs_self _).trans (abs_exactOptValue_le_div n p hp c hβ₀ hβ₁ hc hcmax hcb_abs sz)))
    (fun sz ↦ hmem
      (infoPolicyValue_nonneg n p hp c hβ₀ hβ₁ hc (proposedStrategy n p hp c k hβ₀ hβ₁) hc0 sz)
      ((le_abs_self _).trans
        (abs_infoPolicyValue_le_div n p hp c hβ₀ hβ₁ hc _ hcmax hcb_abs sz)))).trans_eq
    (by ring)

/-- Suboptimality bound for `proposedStrategy` under general signed per-step costs
$|c(m, u)| \le c_{\max}$:
$|V^*(0, 0) - J(g^*_\varepsilon)| \le 4 \beta^k c_{\max} / (1 - \beta)$. -/
theorem proposedStrategy_suboptimality_bound_signed {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hc : ∃ cmax ≥ 0, ∀ m u, |c m u| ≤ cmax) {cmax : ℝ}
    (hcb : ∀ m u, |c m u| ≤ cmax) :
    |exactOptValue n p hp c hβ₀ hβ₁ hc (0, 0) -
      totalDiscountedCost n p hp c β
        (CausalPolicy.ofInfoPolicy (proposedStrategy n p hp c k hβ₀ hβ₁))| ≤
      4 * β ^ k * cmax / (1 - β) := by
  have hcmax : 0 ≤ cmax := (abs_nonneg _).trans (hcb 0 .doNothing)
  have hD₀ : 0 ≤ 2 * cmax / (1 - β) := div_nonneg (by positivity) (sub_pos.mpr hβ₁).le
  have hhat_abs := abs_approxOptValue_le n p hp c k hβ₀ hβ₁ hcb (0, 0)
  have hres := proposedStrategy_suboptimality_of_diff_bound n p hp c k hβ₀ hβ₁ hc hD₀
    (fun sz ↦ (abs_sub _ _).trans
      ((add_le_add (abs_exactOptValue_le_div n p hp c hβ₀ hβ₁ hc hcmax hcb sz) hhat_abs).trans_eq
        (by ring)))
    (fun sz ↦ (abs_sub _ _).trans
      ((add_le_add (abs_infoPolicyValue_le_div n p hp c hβ₀ hβ₁ hc _ hcmax hcb sz)
        hhat_abs).trans_eq (by ring)))
  exact hres.trans_eq (by ring)

/-- **Theorem 3**: For any $\varepsilon > 0$ and
truncation horizon $k \ge \log((1 - \beta)\varepsilon / (2 c_{\max})) / \log \beta$, the
proposed stationary strategy $g^*_\varepsilon$ obtained from the finite-state Bellman equation
`(10)` is $\varepsilon$-optimal: $|J^* - J(g^*_\varepsilon)| \le \varepsilon$. -/
theorem proposedStrategy_eps_optimal {β : ℝ} (hβ_pos : 0 < β) (hβ₁ : β < 1)
    (hc : ∃ cmax ≥ 0, ∀ m u, |c m u| ≤ cmax) {cmax : ℝ} (hcmax : 0 < cmax)
    (hc0 : ∀ m u, 0 ≤ c m u) (hcb : ∀ m u, c m u ≤ cmax) {ε : ℝ} (hε : 0 < ε)
    (hk : (k : ℝ) ≥ Real.log ((1 - β) * ε / (2 * cmax)) / Real.log β) :
    |exactOptValue n p hp c hβ_pos.le hβ₁ hc (0, 0) -
      totalDiscountedCost n p hp c β
        (CausalPolicy.ofInfoPolicy (proposedStrategy n p hp c k hβ_pos.le hβ₁))| ≤ ε :=
  (proposedStrategy_suboptimality_bound n p hp c k hβ_pos.le hβ₁ hc hc0 hcb).trans
    (threshold_bound_of_log_le hβ_pos hβ₁ hε hcmax hk)

end ApproxBellman

end Papers.arxiv_2012_00961
