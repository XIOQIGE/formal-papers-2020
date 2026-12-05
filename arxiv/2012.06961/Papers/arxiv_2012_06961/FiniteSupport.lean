module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashuo Jiang, Xiaocheng Li, Jiawei Zhang,
   "Online Stochastic Optimization with Wasserstein Based Non-stationarity", arXiv:2012.06961,
   https://arxiv.org/abs/2012.06961. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.RhsSensitivity
public import Papers.arxiv_2012_06961.FiniteSupportConcentration

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Improved Regret Bound under Finite Support Assumption (Section 6.1 and Appendix D.1)

Formalizes the online linear programming setup, fluid LP `\eqref{UBfinitesupport}`, Algorithm 3
(`\ref{alg:Finitesupport}`, Re-solving with Prior Estimate), Bellman telescoping `\eqref{04}`–
`\eqref{05}`, and Theorem `\ref{thm:finitesupport}` (both explicit non-asymptotic and
`O((1 / p_min) * (1 + W_T))` worst-case regret forms) for Jiashuo Jiang, Xiaocheng Li, and Jiawei
Zhang, *Online Stochastic Optimization with Wasserstein Based Non-stationarity*, `arXiv:2012.06961`.

## Main declarations

* Online LP setup and fluid LP: `lpX`, `lpF`, `lpG`, `lpMatrix`, `lpReward`, `suffixHindsightVal`,
  `fluidLPVal`, `offlineOptVal_eq_suffixHindsightVal`, `expected_suffixHindsightVal_le_fluidLPVal`.
* Algorithm 3 (`\ref{alg:Finitesupport}`): `fluidLPArgmax`, `resolveStepAction`, `resolveCap`,
  `resolveAct`, `resolvePolicy`.
* Bellman optimality and telescoping (`\eqref{04}`–`\eqref{05}`): `boxMaxVal_eq_add_of_ge_one`,
  `boxMaxVal_eq_of_sub_ge_one`, `resolveStepLoss`, `resolveStepLoss_le_one_add_q_mul_m`,
  `expectedRegret_resolvePolicy_eq_sum`.
* Main Theorem `\ref{thm:finitesupport}`: `ambiguitySetPriorFiniteSupport`, `thm_finitesupport`,
  `thm_finitesupport_O_one_add_W`.

## Source correspondence

Formalizes Section 6.1 (, `\eqref{UBfinitesupport}`, Algorithm 3
, Theorem ) and Appendix D.1
(, `\eqref{04}`, `\eqref{05}`) of `arXiv:2012.06961`. The finite-support
assumption, Wasserstein count stability, Hoeffding concentration, and the Remark
(`\eqref{eqn:concentration}`) non-example are imported from `FiniteSupportConcentration.lean`.

## Formalization Notes

1. Algorithm 3 (`\ref{alg:Finitesupport}`) checks only
   `\hat{z}_{j_t}(c_t) ≥ (1/2) E_{\hat{P}}[H_{j_t}(t)]`, which near the end of the horizon (when
   `(1/2) E_{\hat{P}}[H_{j_t}(t)] < 1`) can attempt to accept even when remaining capacity is less
   than `a_{j_t}`. Adding the standard feasibility guard `∀ i, a_i(θ^{(j_t)}) ≤ c_{t,i}` ensures a
   strictly feasible `CausalPolicy` and is automatically non-binding throughout the early-period
   regime where `(1/2) E_{\hat{P}}[H_{j_t}(t)] ≥ 1`.
2. Appendix D.1 (L1820, L1867) bounds the one-step Bellman loss by `1`, whereas accepting an order
   consuming `a_{j_t} ∈ [0, 1]^m` can reduce future hindsight LP value by up to `q * m` (repaired
   to `1 + q * m` via dual price clamping `LinearProgramming.boxMaxVal_sub_le_mul_of_ratio`).
3. Appendix D.1 (L1830, L1850, L1859, L1868) omits the union-bound factor `2 n`, the `+ 1`
   in the denominator `4(1 + α)` needed for Case II, and the explicit separation of `θ_t` from
   the independent future suffix `H(t + 1)` when conditioning on `θ_t = θ^{(j)}`; factoring out
   `P_t({θ^{(j)}})` and telescoping against `E_P[H_j(t)]` recovers the exact
   `O((1 / p_min) * (1 + W_T))` scaling
   `((1 + q * m) / p_min) * (16 n^2 (1 + α)^2 + 4 (α + 3/2) / δ_min * W_T + 4 (2 + α))`.
-/

public section

open MeasureTheory Set Filter PaperLib
open scoped ENNReal NNReal Topology Matrix

namespace Papers.arxiv_2012_06961

/-! ### 1. Online LP Setup, Suffix Hindsight LP, and Fluid LP (`UBfinitesupport`) -/

/-- Action set `X = [0, 1]` (embedded in `Fin 1 → ℝ`) for the online linear programming problem
in Section 6.1. -/
def lpX : Set (Fin 1 → ℝ) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ 1}

@[simp]
lemma mem_lpX_iff {x : Fin 1 → ℝ} : x ∈ lpX ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 := by rfl

/-- The full-acceptance action `x = 1` lies in `lpX`. -/
lemma one_mem_lpX : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ lpX :=
  ⟨zero_le_one, le_rfl⟩

/-- Linear reward function `f(x, θ) = r(θ) * x_0` for the online LP formulation. -/
def lpF {Θ : Type*} (rFn : Θ → ℝ) (x : Fin 1 → ℝ) (θ : Θ) : ℝ :=
  rFn θ * x 0

lemma lpF_def {Θ : Type*} (rFn : Θ → ℝ) (x : Fin 1 → ℝ) (θ : Θ) :
    lpF rFn x θ = rFn θ * x 0 := by rfl

/-- Linear resource consumption `g_i(x, θ) = a_i(θ) * x_0` for the online LP formulation. -/
def lpG {m : ℕ} {Θ : Type*} (aFn : Θ → Fin m → ℝ) (x : Fin 1 → ℝ) (θ : Θ) (i : Fin m) : ℝ :=
  aFn θ i * x 0

lemma lpG_def {m : ℕ} {Θ : Type*} (aFn : Θ → Fin m → ℝ) (x : Fin 1 → ℝ) (θ : Θ) (i : Fin m) :
    lpG aFn x θ i = aFn θ i * x 0 := by rfl

/-- Constraint matrix `A_{i, j} = a_i(θ^{(j)})` on the finite type support
`{θ^{(1)}, ..., θ^{(n)}}`. -/
def lpMatrix {m n : ℕ} {Θ : Type*} (aFn : Θ → Fin m → ℝ) (support : Fin n → Θ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ aFn (support j) i

@[simp]
lemma lpMatrix_apply {m n : ℕ} {Θ : Type*} (aFn : Θ → Fin m → ℝ) (support : Fin n → Θ)
    (i : Fin m) (j : Fin n) :
    lpMatrix aFn support i j = aFn (support j) i := by rfl

/-- Reward vector `r_j = r(θ^{(j)})` on the finite type support `{θ^{(1)}, ..., θ^{(n)}}`. -/
def lpReward {n : ℕ} {Θ : Type*} (rFn : Θ → ℝ) (support : Fin n → Θ) : Fin n → ℝ :=
  fun j ↦ rFn (support j)

@[simp]
lemma lpReward_apply {n : ℕ} {Θ : Type*} (rFn : Θ → ℝ) (support : Fin n → Θ) (j : Fin n) :
    lpReward rFn support j = rFn (support j) := by rfl

section LPAssumptionOne

variable {m n : ℕ} {Θ : Type*} [MetricSpace Θ]
  {rFn : Θ → ℝ} {aFn : Θ → Fin m → ℝ} {q : ℝ}

/-- Under `AssumptionOne` for the online LP, `|r(θ)| ≤ 1` for every `θ`. -/
lemma AssumptionOne.abs_rFn_le_one (h : AssumptionOne lpX (lpF rFn) (lpG aFn) q) (θ : Θ) :
    |rFn θ| ≤ 1 := by
  simpa [lpF_def] using h.abs_f_le_one (fun _ ↦ 1) one_mem_lpX θ

/-- Under `AssumptionOne` for the online LP, `0 ≤ a_i(θ)` for every `θ` and `i`. -/
lemma AssumptionOne.aFn_nonneg (h : AssumptionOne lpX (lpF rFn) (lpG aFn) q) (θ : Θ) (i : Fin m) :
    0 ≤ aFn θ i := by
  simpa [lpG_def] using h.g_nonneg (fun _ ↦ 1) one_mem_lpX θ i

/-- Under `AssumptionOne` for the online LP, `a_i(θ) ≤ 1` for every `θ` and `i`. -/
lemma AssumptionOne.aFn_le_one (h : AssumptionOne lpX (lpF rFn) (lpG aFn) q) (θ : Θ) (i : Fin m) :
    aFn θ i ≤ 1 := by
  simpa [lpG_def] using h.g_le_one (fun _ ↦ 1) one_mem_lpX θ i

/-- Under `AssumptionOne` for the online LP, `a_i(θ) > 0 → r(θ) ≤ q * a_i(θ)`. -/
lemma AssumptionOne.rFn_le_q_mul_aFn (h : AssumptionOne lpX (lpF rFn) (lpG aFn) q)
    (θ : Θ) (i : Fin m) (hpos : 0 < aFn θ i) :
    rFn θ ≤ q * aFn θ i := by
  simpa [lpF_def, lpG_def] using
    h.f_le_q_mul_g (fun _ ↦ 1) one_mem_lpX θ i (by simpa [lpG_def] using hpos)

/-- Under `AssumptionOne`, `lpMatrix aFn support` is entrywise nonnegative. -/
lemma AssumptionOne.lpMatrix_nonneg (h : AssumptionOne lpX (lpF rFn) (lpG aFn) q)
    (support : Fin n → Θ) (i : Fin m) (j : Fin n) :
    0 ≤ lpMatrix aFn support i j :=
  h.aFn_nonneg (support j) i

/-- Under `AssumptionOne`, every entry of `lpMatrix aFn support` is at most `1`. -/
lemma AssumptionOne.lpMatrix_le_one (h : AssumptionOne lpX (lpF rFn) (lpG aFn) q)
    (support : Fin n → Θ) (i : Fin m) (j : Fin n) :
    lpMatrix aFn support i j ≤ 1 :=
  h.aFn_le_one (support j) i

/-- Under `AssumptionOne`, every entry of `lpReward rFn support` has absolute value at most `1`. -/
lemma AssumptionOne.abs_lpReward_le_one (h : AssumptionOne lpX (lpF rFn) (lpG aFn) q)
    (support : Fin n → Θ) (j : Fin n) :
    |lpReward rFn support j| ≤ 1 :=
  h.abs_rFn_le_one (support j)

/-- Under `AssumptionOne`, positive entries of `lpMatrix` satisfy `r_j ≤ q * A_{ij}`. -/
lemma AssumptionOne.lpReward_le_q_mul_lpMatrix (h : AssumptionOne lpX (lpF rFn) (lpG aFn) q)
    (support : Fin n → Θ) (i : Fin m) (j : Fin n) (hpos : 0 < lpMatrix aFn support i j) :
    lpReward rFn support j ≤ q * lpMatrix aFn support i j :=
  h.rFn_le_q_mul_aFn (support j) i hpos

end LPAssumptionOne

/-- Suffix hindsight LP optimal value `R^*_t(\mathbf{c}_t, \mathcal{H}(t))` (Section 6.1). -/
noncomputable def suffixHindsightVal {m n T : ℕ} {Θ : Type*}
    (rFn : Θ → ℝ) (aFn : Θ → Fin m → ℝ) (support : Fin n → Θ)
    (t : ℕ) (c : Fin m → ℝ) (H : Fin T → Θ) : ℝ :=
  LinearProgramming.boxMaxVal (lpMatrix aFn support) (lpReward rFn support) c
    (suffixCount support t H)

lemma suffixHindsightVal_def {m n T : ℕ} {Θ : Type*}
    (rFn : Θ → ℝ) (aFn : Θ → Fin m → ℝ) (support : Fin n → Θ)
    (t : ℕ) (c : Fin m → ℝ) (H : Fin T → Θ) :
    suffixHindsightVal rFn aFn support t c H =
      LinearProgramming.boxMaxVal (lpMatrix aFn support) (lpReward rFn support) c
        (suffixCount support t H) := by rfl

/-- Fluid LP upper bound `R^{\mathrm{UB}}_t(\mathbf{c}_t, \mathcal{P})`
(`\eqref{UBfinitesupport}`). -/
noncomputable def fluidLPVal {m n T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (rFn : Θ → ℝ) (aFn : Θ → Fin m → ℝ) (support : Fin n → Θ)
    (t : ℕ) (c : Fin m → ℝ) (P : Fin T → Measure Θ) : ℝ :=
  LinearProgramming.boxMaxVal (lpMatrix aFn support) (lpReward rFn support) c
    (expSuffixCount support P t)

lemma fluidLPVal_def {m n T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (rFn : Θ → ℝ) (aFn : Θ → Fin m → ℝ) (support : Fin n → Θ)
    (t : ℕ) (c : Fin m → ℝ) (P : Fin T → Measure Θ) :
    fluidLPVal rFn aFn support t c P =
      LinearProgramming.boxMaxVal (lpMatrix aFn support) (lpReward rFn support) c
        (expSuffixCount support P t) := by rfl

/-- Exact equivalence between `Model.lean`'s `offlineOptVal` for the online LP and the finite-type
box-constrained LP `suffixHindsightVal` at `t = 0` on trajectories taking values in
`Set.range support`. -/
theorem offlineOptVal_eq_suffixHindsightVal {m n T : ℕ} {Θ : Type*} [MetricSpace Θ]
    {rFn : Θ → ℝ} {aFn : Θ → Fin m → ℝ} {q : ℝ}
    (h : AssumptionOne lpX (lpF rFn) (lpG aFn) q)
    {support : Fin n → Θ} (hinj : Function.Injective support)
    {c : Fin m → ℝ} (hc : ∀ i, 0 ≤ c i)
    {H : Fin T → Θ} (hH : ∀ t : Fin T, H t ∈ Set.range support) :
    offlineOptVal lpX (lpF rFn) (lpG aFn) c H =
      suffixHindsightVal rFn aFn support 0 c H := by
  classical
  have hfilter0 : Finset.univ.filter (fun τ : Fin T ↦ 0 ≤ τ.1) = Finset.univ := by ext τ; simp
  have hcount0 (j : Fin n) : suffixCount support 0 H j =
      ∑ τ : Fin T, Set.indicator ({support j} : Set Θ) (fun _ ↦ (1 : ℝ)) (H τ) := by
    rw [suffixCount_def, hfilter0]
  have hchoose : ∀ τ : Fin T, ∃ j : Fin n, support j = H τ := hH
  let idx : Fin T → Fin n := fun τ ↦ (hchoose τ).choose
  have hidx_eq (τ : Fin T) : support (idx τ) = H τ := (hchoose τ).choose_spec
  have hidx_iff (τ : Fin T) (j : Fin n) : H τ = support j ↔ idx τ = j :=
    ⟨fun heq ↦ hinj ((hidx_eq τ).trans heq), fun heq ↦ by rw [← hidx_eq τ, heq]⟩
  rw [suffixHindsightVal_def]
  refine le_antisymm ?_ ?_
  · obtain ⟨xs, hxs_feas, hxs_val⟩ := exists_offlineOptimal h hc H
    rw [← hxs_val]
    let z : Fin n → ℝ := fun j ↦
      ∑ τ : Fin T, Set.indicator ({support j} : Set Θ) (fun _ ↦ xs τ 0) (H τ)
    have hdot (u : Fin n → ℝ) :
        ∑ j : Fin n, u j * z j = ∑ τ : Fin T, u (idx τ) * xs τ 0 := by
      simp only [z, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Finset.sum_eq_single (idx τ)]
      · simp [hidx_eq τ]
      · intro j _ hne
        have hne' : H τ ≠ support j := fun heq ↦ hne ((hidx_iff τ j).mp heq).symm
        simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne')]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hz_feas : LinearProgramming.boxMaxFeasible (lpMatrix aFn support) c
        (suffixCount support 0 H) z := by
      refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
      · have hsum : (lpMatrix aFn support *ᵥ z) i = ∑ τ : Fin T, lpG aFn (xs τ) (H τ) i := by
          change ∑ j : Fin n, aFn (support j) i * z j = _
          rw [hdot (fun j ↦ aFn (support j) i)]
          exact Finset.sum_congr rfl fun τ _ ↦ by rw [lpG_def, hidx_eq τ]
        rw [hsum]
        exact hxs_feas.sum_g_le i
      · exact Finset.sum_nonneg fun τ _ ↦
          Set.indicator_nonneg (fun _ _ ↦ (hxs_feas.mem_X τ).1) _
      · rw [hcount0]
        exact Finset.sum_le_sum fun τ _ ↦ Set.indicator_le_indicator (hxs_feas.mem_X τ).2
    have hrew : policyReward (lpF rFn) H xs = lpReward rFn support ⬝ᵥ z := by
      rw [policyReward_def]
      change _ = ∑ j : Fin n, rFn (support j) * z j
      rw [hdot (fun j ↦ rFn (support j))]
      exact Finset.sum_congr rfl fun τ _ ↦ by rw [lpF_def, hidx_eq τ]
    rw [hrew]
    exact LinearProgramming.dotProduct_le_boxMaxVal hz_feas
  · obtain ⟨z, hz_opt⟩ := LinearProgramming.exists_boxMaxOptimal (A := lpMatrix aFn support)
      (lpReward rFn support) hc (suffixCount_nonneg support 0 H)
    rw [← hz_opt.dotProduct_eq_boxMaxVal]
    let xs : Fin T → Fin 1 → ℝ := fun τ _ ↦ z (idx τ) / suffixCount support 0 H (idx τ)
    have hcnt_pos (τ : Fin T) : 0 < suffixCount support 0 H (idx τ) := by
      rw [hcount0]
      have hle := Finset.single_le_sum
        (f := fun τ' : Fin T ↦ Set.indicator ({support (idx τ)} : Set Θ)
          (fun _ ↦ (1 : ℝ)) (H τ'))
        (fun τ' _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (Finset.mem_univ τ)
      rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr (hidx_eq τ).symm)] at hle
      linarith
    have hgroup (u : Fin n → ℝ) :
        ∑ τ : Fin T, u (idx τ) * xs τ 0 = ∑ j : Fin n, u j * z j := by
      have hsplit (τ : Fin T) : u (idx τ) * xs τ 0 =
          ∑ j : Fin n, Set.indicator ({support j} : Set Θ) (fun _ ↦ u j * xs τ 0) (H τ) := by
        rw [Finset.sum_eq_single (idx τ)]
        · simp [hidx_eq τ]
        · intro j _ hne
          have hne' : H τ ≠ support j := fun heq ↦ hne ((hidx_iff τ j).mp heq).symm
          simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne')]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      simp_rw [hsplit]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h0 : suffixCount support 0 H j = 0
      · have hz0 : z j = 0 :=
          le_antisymm ((hz_opt.1.le_upper j).trans h0.le) (hz_opt.1.nonneg j)
        rw [hz0, mul_zero]
        refine Finset.sum_eq_zero fun τ _ ↦ ?_
        by_cases heq : H τ = support j
        · exfalso
          have hpos : 0 < suffixCount support 0 H j := by
            rw [← (hidx_iff τ j).mp heq]; exact hcnt_pos τ
          linarith
        · exact Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr heq) _
      · have hterm (τ : Fin T) :
            Set.indicator ({support j} : Set Θ) (fun _ ↦ u j * xs τ 0) (H τ) =
              (u j * (z j / suffixCount support 0 H j)) *
                Set.indicator ({support j} : Set Θ) (fun _ ↦ (1 : ℝ)) (H τ) := by
          by_cases heq : H τ = support j
          · simp [heq, xs, (hidx_iff τ j).mp heq]
          · simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr heq)]
        simp_rw [hterm, ← Finset.mul_sum, ← hcount0]
        field_simp [h0]
    have hxs_feas : offlineFeasible lpX (lpG aFn) c H xs := by
      refine offlineFeasible_iff.mpr ⟨fun τ ↦ ?_, fun i ↦ ?_⟩
      · rw [mem_lpX_iff]
        have hpos := hcnt_pos τ
        exact ⟨div_nonneg (hz_opt.1.nonneg _) hpos.le,
          (div_le_one hpos).mpr (hz_opt.1.le_upper _)⟩
      · have hsum : ∑ τ : Fin T, lpG aFn (xs τ) (H τ) i = (lpMatrix aFn support *ᵥ z) i := by
          have hrew : ∀ τ : Fin T, lpG aFn (xs τ) (H τ) i = aFn (support (idx τ)) i * xs τ 0 :=
            fun τ ↦ by rw [lpG_def, hidx_eq τ]
          simp_rw [hrew]
          exact hgroup (fun j ↦ aFn (support j) i)
        rw [hsum]
        exact hz_opt.1.mulVec_le i
    have hrew : policyReward (lpF rFn) H xs = lpReward rFn support ⬝ᵥ z := by
      rw [policyReward_def]
      have hterm : ∀ τ : Fin T, lpF rFn (xs τ) (H τ) = rFn (support (idx τ)) * xs τ 0 :=
        fun τ ↦ by rw [lpF_def, hidx_eq τ]
      simp_rw [hterm]
      exact hgroup (fun j ↦ rFn (support j))
    rw [← hrew]
    exact offlineOptVal_ge_of_feasible h hxs_feas

/-- **Fluid LP upper bound (`\eqref{UBfinitesupport}`)**: for any nonnegative capacity `c`,
`E_{H ~ P}[R^*_t(c, H(t))] ≤ R^{UB}_t(c, P)`. -/
theorem expected_suffixHindsightVal_le_fluidLPVal {m n T : ℕ} {Θ : Type*}
    [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (rFn : Θ → ℝ) (aFn : Θ → Fin m → ℝ) (support : Fin n → Θ)
    (hinj : Function.Injective support)
    (t : ℕ) {c : Fin m → ℝ} (hc : ∀ i, 0 ≤ c i)
    (P : Fin T → Measure Θ) [∀ τ, IsProbabilityMeasure (P τ)] :
    ∫ H, suffixHindsightVal rFn aFn support t c H ∂(Measure.pi P) ≤
      fluidLPVal rFn aFn support t c P := by
  obtain ⟨p, hp_nonneg, hp_opt⟩ := LinearProgramming.exists_boxMax_dual_opt
    (A := lpMatrix aFn support) (lpReward rFn support)
    ⟨0, LinearProgramming.boxMaxFeasible_zero hc (expSuffixCount_nonneg support P t)⟩
  have hmeas_cnt : ∀ j : Fin n, Measurable fun H : Fin T → Θ ↦ suffixCount support t H j :=
    fun j ↦ by
      simp_rw [suffixCount_def]
      exact Finset.measurable_sum _ fun τ _ ↦
        (measurable_const.indicator isClosed_singleton.measurableSet).comp (measurable_pi_apply τ)
  have hint_cnt : ∀ j : Fin n, Integrable (fun H : Fin T → Θ ↦ suffixCount support t H j)
      (Measure.pi P) := fun j ↦
    Integrable.of_bound (hmeas_cnt j).aestronglyMeasurable (T : ℝ)
      (Eventually.of_forall fun H ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (suffixCount_nonneg support t H j)]
        exact suffixCount_le_T support t H j)
  let F : (Fin T → Option (Fin n)) → ℝ := fun σ ↦
    LinearProgramming.boxMaxVal (lpMatrix aFn support) (lpReward rFn support) c
      (fun j ↦ ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ t ≤ τ.1),
        if σ τ = some j then (1 : ℝ) else 0)
  have hmeas_val : Measurable (suffixHindsightVal rFn aFn support t c (T := T)) := by
    have heq : (suffixHindsightVal rFn aFn support t c (T := T)) =
        fun H ↦ F (fun τ ↦ typeOf support (H τ)) := by
      ext H
      rw [suffixHindsightVal_def]
      dsimp only [F]
      congr 1; ext j; rw [suffixCount_def]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      by_cases hmem : H τ = support j
      · simp [hmem, typeOf_support hinj j]
      · have hne : typeOf support (H τ) ≠ some j := fun heq ↦
          hmem (eq_support_of_typeOf_eq_some heq)
        simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hmem), hne]
    rw [heq]
    exact measurable_comp_typeOf support F
  have hbound_val (H : Fin T → Θ) :
      |suffixHindsightVal rFn aFn support t c H| ≤ (∑ j : Fin n, |lpReward rFn support j|) * T := by
    obtain ⟨z, hz⟩ := LinearProgramming.exists_boxMaxOptimal (A := lpMatrix aFn support)
      (lpReward rFn support) hc (suffixCount_nonneg support t H)
    rw [suffixHindsightVal_def, ← hz.dotProduct_eq_boxMaxVal, dotProduct, Finset.sum_mul]
    calc |∑ j : Fin n, lpReward rFn support j * z j|
        ≤ ∑ j : Fin n, |lpReward rFn support j * z j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin n, |lpReward rFn support j| * (T : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (hz.1.nonneg j)]
          exact mul_le_mul_of_nonneg_left
            ((hz.1.le_upper j).trans (suffixCount_le_T support t H j)) (abs_nonneg _)
  have hint_val : Integrable (suffixHindsightVal rFn aFn support t c) (Measure.pi P) :=
    Integrable.of_bound hmeas_val.aestronglyMeasurable
      ((∑ j : Fin n, |lpReward rFn support j|) * T)
      (Eventually.of_forall fun H ↦ by simpa [Real.norm_eq_abs] using hbound_val H)
  let rhs : (Fin T → Θ) → ℝ := fun H ↦
    c ⬝ᵥ p + ∑ j : Fin n, suffixCount support t H j *
      max 0 (lpReward rFn support j - ((lpMatrix aFn support)ᵀ *ᵥ p) j)
  have hint_rhs : Integrable rhs (Measure.pi P) :=
    (integrable_const _).add (integrable_finsetSum _ fun j _ ↦ (hint_cnt j).mul_const _)
  have hpt : ∀ H : Fin T → Θ, suffixHindsightVal rFn aFn support t c H ≤ rhs H := fun H ↦
    LinearProgramming.boxMaxVal_le_of_dual
      ⟨0, LinearProgramming.boxMaxFeasible_zero hc (suffixCount_nonneg support t H)⟩ hp_nonneg
  calc ∫ H, suffixHindsightVal rFn aFn support t c H ∂(Measure.pi P)
      ≤ ∫ H, rhs H ∂(Measure.pi P) := integral_mono hint_val hint_rhs hpt
    _ = c ⬝ᵥ p + ∑ j : Fin n, expSuffixCount support P t j *
          max 0 (lpReward rFn support j - ((lpMatrix aFn support)ᵀ *ᵥ p) j) := by
        dsimp only [rhs]
        rw [integral_add (integrable_const _)
            (integrable_finsetSum _ fun j _ ↦ (hint_cnt j).mul_const _),
          integral_const, probReal_univ, one_smul,
          integral_finsetSum _ fun j _ ↦ (hint_cnt j).mul_const _]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_mul_const, integral_suffixCount_eq_expSuffixCount]
    _ = fluidLPVal rFn aFn support t c P := hp_opt

/-! ### 2. Algorithm 3 (`alg:Finitesupport`): Re-solving with Prior Estimate -/

/-- Optimal solution selector `\hat{z}(\mathbf{c}_t)` for the prior fluid LP
`R^{\mathrm{UB}}_t(\mathbf{c}_t, \hat{\mathcal{P}})` in Algorithm 3 (`\ref{alg:Finitesupport}`).
Returns `0` if the LP is infeasible (never reached when `c_t ≥ 0`). -/
noncomputable def fluidLPArgmax {m n T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (rFn : Θ → ℝ) (aFn : Θ → Fin m → ℝ) (support : Fin n → Θ)
    (Phat : Fin T → Measure Θ) (t : ℕ) (c : Fin m → ℝ) : Fin n → ℝ := by
  classical
  exact if h : ∃ z, LinearProgramming.boxMaxOptimal (lpMatrix aFn support) (lpReward rFn support)
      c (expSuffixCount support Phat t) z then h.choose else 0

/-- Whenever `c ≥ 0`, `fluidLPArgmax` returns an optimal solution of the prior fluid LP. -/
theorem fluidLPArgmax_optimal {m n T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (rFn : Θ → ℝ) (aFn : Θ → Fin m → ℝ) (support : Fin n → Θ)
    (Phat : Fin T → Measure Θ) (t : ℕ) {c : Fin m → ℝ} (hc : ∀ i, 0 ≤ c i) :
    LinearProgramming.boxMaxOptimal (lpMatrix aFn support) (lpReward rFn support)
      c (expSuffixCount support Phat t) (fluidLPArgmax rFn aFn support Phat t c) := by
  classical
  have hex := LinearProgramming.exists_boxMaxOptimal (A := lpMatrix aFn support)
    (lpReward rFn support) hc (expSuffixCount_nonneg support Phat t)
  simp only [fluidLPArgmax, hex, ↓reduceDIte]
  exact hex.choose_spec

/-- Single-period scalar decision of Algorithm 3 (`\ref{alg:Finitesupport}`): accepts (`1`) when
`θ_t = θ^{(j)}`, remaining capacity covers `a(θ^{(j)})`, and
`\hat{z}_j(c_t) ≥ (1/2) E_{\hat{P}}[H_j(t)]`; otherwise rejects (`0`). -/
noncomputable def resolveStepAction {m n T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (rFn : Θ → ℝ) (aFn : Θ → Fin m → ℝ) (support : Fin n → Θ)
    (Phat : Fin T → Measure Θ) (t : ℕ) (c : Fin m → ℝ) (o : Option (Fin n)) : ℝ := by
  classical
  exact match o with
  | none => 0
  | some j =>
    if (∀ i : Fin m, aFn (support j) i ≤ c i) ∧
        (1 / 2 : ℝ) * expSuffixCount support Phat t j ≤
          fluidLPArgmax rFn aFn support Phat t c j then
      1
    else 0

private lemma resolveStepAction_mem_Icc {m n T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (rFn : Θ → ℝ) (aFn : Θ → Fin m → ℝ) (support : Fin n → Θ)
    (Phat : Fin T → Measure Θ) (t : ℕ) (c : Fin m → ℝ) (o : Option (Fin n)) :
    0 ≤ resolveStepAction rFn aFn support Phat t c o ∧
      resolveStepAction rFn aFn support Phat t c o ≤ 1 := by
  classical
  cases o with
  | none => simp [resolveStepAction]
  | some j =>
    dsimp only [resolveStepAction]
    split_ifs <;> norm_num

/-- Remaining capacity vector `\mathbf{c}_t` at the start of period `t` under Algorithm 3, defined
recursively from the type trajectory `σ : Fin T → Option (Fin n)`. -/
noncomputable def resolveCap {m n T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (rFn : Θ → ℝ) (aFn : Θ → Fin m → ℝ) (support : Fin n → Θ)
    (Phat : Fin T → Measure Θ) (c : Fin m → ℝ) (σ : Fin T → Option (Fin n)) : ℕ → Fin m → ℝ
  | 0 => c
  | t + 1 =>
    if ht : t < T then
      let ct := resolveCap rFn aFn support Phat c σ t
      let xt := resolveStepAction rFn aFn support Phat t ct (σ ⟨t, ht⟩)
      fun i ↦ ct i - (match σ ⟨t, ht⟩ with | none => 0 | some j => aFn (support j) i) * xt
    else resolveCap rFn aFn support Phat c σ t

/-- Remaining capacity `resolveCap` stays nonnegative at every period `t` whenever `c ≥ 0`. -/
theorem resolveCap_nonneg {m n T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (rFn : Θ → ℝ) (aFn : Θ → Fin m → ℝ) (support : Fin n → Θ)
    (Phat : Fin T → Measure Θ) {c : Fin m → ℝ} (hc : ∀ i, 0 ≤ c i)
    (σ : Fin T → Option (Fin n)) (t : ℕ) (i : Fin m) :
    0 ≤ resolveCap rFn aFn support Phat c σ t i := by
  classical
  induction t with
  | zero => exact hc i
  | succ t ih =>
    dsimp only [resolveCap]
    split_ifs with ht
    · cases hσ : σ ⟨t, ht⟩ with
      | none => simpa [resolveStepAction] using ih
      | some j =>
        dsimp only [resolveStepAction]
        split_ifs with hcond
        · linarith [hcond.1 i]
        · simpa using ih
    · exact ih

private lemma resolveCap_causal {m n T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (rFn : Θ → ℝ) (aFn : Θ → Fin m → ℝ) (support : Fin n → Θ)
    (Phat : Fin T → Measure Θ) (c : Fin m → ℝ)
    {σ₁ σ₂ : Fin T → Option (Fin n)} (t : ℕ)
    (heq : ∀ s : Fin T, s.1 < t → σ₁ s = σ₂ s) :
    resolveCap rFn aFn support Phat c σ₁ t = resolveCap rFn aFn support Phat c σ₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' := ih fun s hs ↦ heq s (Nat.lt_succ_of_lt hs)
    dsimp only [resolveCap]
    split_ifs with ht
    · have hst : σ₁ ⟨t, ht⟩ = σ₂ ⟨t, ht⟩ := heq ⟨t, ht⟩ (Nat.lt_succ_self t)
      rw [ih', hst]
    · exact ih'

private lemma resolveCap_add_sum_eq {m n T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (rFn : Θ → ℝ) (aFn : Θ → Fin m → ℝ) (support : Fin n → Θ)
    (Phat : Fin T → Measure Θ) (c : Fin m → ℝ) (σ : Fin T → Option (Fin n))
    (t : ℕ) (ht : t ≤ T) (i : Fin m) :
    resolveCap rFn aFn support Phat c σ t i +
      ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 < t),
        (match σ s with | none => 0 | some j => aFn (support j) i) *
          resolveStepAction rFn aFn support Phat s.1 (resolveCap rFn aFn support Phat c σ s.1)
            (σ s) = c i := by
  induction t with
  | zero => simp [resolveCap]
  | succ t ih =>
    have hlt : t < T := Nat.lt_of_succ_le ht
    have hfilt : Finset.univ.filter (fun s : Fin T ↦ s.1 < t + 1) =
        insert ⟨t, hlt⟩ (Finset.univ.filter fun s : Fin T ↦ s.1 < t) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hs
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with h1 | h2
        · right; exact h1
        · left; exact Fin.ext h2
      · rintro (rfl | h1)
        · exact Nat.lt_succ_self t
        · exact Nat.lt_succ_of_lt h1
    have hnotmem : (⟨t, hlt⟩ : Fin T) ∉ Finset.univ.filter (fun s : Fin T ↦ s.1 < t) := by simp
    rw [hfilt, Finset.sum_insert hnotmem]
    have hstep : resolveCap rFn aFn support Phat c σ (t + 1) i =
        resolveCap rFn aFn support Phat c σ t i -
          (match σ ⟨t, hlt⟩ with | none => 0 | some j => aFn (support j) i) *
            resolveStepAction rFn aFn support Phat t (resolveCap rFn aFn support Phat c σ t)
              (σ ⟨t, hlt⟩) := by
      simp only [resolveCap, hlt, ↓reduceDIte]
    rw [hstep]
    linarith [ih (Nat.le_of_succ_le ht)]

/-- Realized action sequence of Algorithm 3 (`\ref{alg:Finitesupport}`) on trajectory `H`. -/
noncomputable def resolveAct {m n T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (rFn : Θ → ℝ) (aFn : Θ → Fin m → ℝ) (support : Fin n → Θ)
    (Phat : Fin T → Measure Θ) (c : Fin m → ℝ) (H : Fin T → Θ) (t : Fin T) : Fin 1 → ℝ :=
  fun _ ↦ resolveStepAction rFn aFn support Phat t.1
    (resolveCap rFn aFn support Phat c (fun s ↦ typeOf support (H s)) t.1)
    (typeOf support (H t))

lemma resolveAct_def {m n T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (rFn : Θ → ℝ) (aFn : Θ → Fin m → ℝ) (support : Fin n → Θ)
    (Phat : Fin T → Measure Θ) (c : Fin m → ℝ) (H : Fin T → Θ) (t : Fin T) :
    resolveAct rFn aFn support Phat c H t =
      fun _ ↦ resolveStepAction rFn aFn support Phat t.1
        (resolveCap rFn aFn support Phat c (fun s ↦ typeOf support (H s)) t.1)
        (typeOf support (H t)) := by rfl

/-- **Algorithm 3 (`\ref{alg:Finitesupport}`)**: Re-solving with Prior Estimate packaged as a
strictly feasible, Borel-measurable `CausalPolicy`. -/
noncomputable def resolvePolicy {m n T : ℕ} {Θ : Type*}
    [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (rFn : Θ → ℝ) (aFn : Θ → Fin m → ℝ) (support : Fin n → Θ)
    (Phat : Fin T → Measure Θ) (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i) :
    CausalPolicy lpX (lpG aFn) c (T := T) where
  act := resolveAct rFn aFn support Phat c
  measurable_act t :=
    measurable_comp_typeOf support fun σ _ ↦
      resolveStepAction rFn aFn support Phat t.1
        (resolveCap rFn aFn support Phat c σ t.1) (σ t)
  causal t H₁ H₂ heq := by
    rw [resolveAct_def, resolveAct_def]
    have hcap := resolveCap_causal rFn aFn support Phat c
      (σ₁ := fun s ↦ typeOf support (H₁ s)) (σ₂ := fun s ↦ typeOf support (H₂ s)) t.1
      fun s hs ↦ by rw [heq s (Fin.le_def.mpr hs.le)]
    rw [hcap, heq t le_rfl]
  feasible H := by
    refine offlineFeasible_iff.mpr ⟨fun t ↦ ?_, fun i ↦ ?_⟩
    · rw [mem_lpX_iff, resolveAct_def]
      exact resolveStepAction_mem_Icc rFn aFn support Phat t.1 _ _
    · let σ : Fin T → Option (Fin n) := fun s ↦ typeOf support (H s)
      have hbal := resolveCap_add_sum_eq rFn aFn support Phat c σ T le_rfl i
      have hfilt : Finset.univ.filter (fun s : Fin T ↦ s.1 < T) = Finset.univ := by
        ext s; simp
      rw [hfilt] at hbal
      have hterm (s : Fin T) :
          lpG aFn (resolveAct rFn aFn support Phat c H s) (H s) i =
            (match σ s with | none => 0 | some j => aFn (support j) i) *
              resolveStepAction rFn aFn support Phat s.1 (resolveCap rFn aFn support Phat c σ s.1)
                (σ s) := by
        rw [lpG_def, resolveAct_def]
        cases hσs : σ s with
        | none =>
          have htype : typeOf support (H s) = none := hσs
          simp [resolveStepAction, htype]
        | some j =>
          have htype : typeOf support (H s) = some j := hσs
          have hHs : H s = support j := eq_support_of_typeOf_eq_some htype
          simp only [htype, σ]
          rw [hHs]
      simp_rw [hterm]
      linarith [resolveCap_nonneg rFn aFn support Phat hc σ T i]

lemma resolvePolicy_act_def {m n T : ℕ} {Θ : Type*}
    [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (rFn : Θ → ℝ) (aFn : Θ → Fin m → ℝ) (support : Fin n → Θ)
    (Phat : Fin T → Measure Θ) (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i) :
    (resolvePolicy rFn aFn support Phat c hc).act = resolveAct rFn aFn support Phat c := by rfl

/-! ### 3. Bellman Optimality Identities (`05`), One-Step Loss Bound, and Telescoping (`04`) -/

/-- **Bellman identity `\eqref{05}`, accept branch**: if an optimal solution `zStar` of the
box-LP with upper bounds `h' + e_{j₀}` satisfies `1 ≤ zStar j₀`, then `A · j₀ ≤ c` and
`boxMaxVal A r c (h' + e_{j₀}) = r j₀ + boxMaxVal A r (c - A · j₀) h'`. -/
theorem boxMaxVal_eq_add_of_ge_one {m n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) (r : n → ℝ)
    {c : m → ℝ} {h' zStar : n → ℝ} (hh' : ∀ j, 0 ≤ h' j) (j₀ : n)
    (hzStar : LinearProgramming.boxMaxOptimal A r c (Function.update h' j₀ (h' j₀ + 1)) zStar)
    (hge : 1 ≤ zStar j₀) :
    (∀ i, A i j₀ ≤ c i) ∧
      LinearProgramming.boxMaxVal A r c (Function.update h' j₀ (h' j₀ + 1)) =
        r j₀ + LinearProgramming.boxMaxVal A r (fun i ↦ c i - A i j₀) h' := by
  have hcap : ∀ i, A i j₀ ≤ c i := fun i ↦ by
    have hsingle : A i j₀ * zStar j₀ ≤ (A *ᵥ zStar) i :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (hA i j) (hzStar.1.nonneg j)) (Finset.mem_univ j₀)
    have hmul : A i j₀ ≤ A i j₀ * zStar j₀ := by
      simpa using mul_le_mul_of_nonneg_left hge (hA i j₀)
    exact hmul.trans (hsingle.trans (hzStar.1.mulVec_le i))
  refine ⟨hcap, le_antisymm ?_ ?_⟩
  · let z' : n → ℝ := Function.update zStar j₀ (zStar j₀ - 1)
    have hz'_feas : LinearProgramming.boxMaxFeasible A (fun i ↦ c i - A i j₀) h' z' := by
      refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
      · have hmv : (A *ᵥ z') i = (A *ᵥ zStar) i - A i j₀ := by
          simp only [Matrix.mulVec, dotProduct, z']
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
            ← Finset.add_sum_erase _ (fun j ↦ A i j * zStar j) (Finset.mem_univ j₀)]
          have hcongr : ∑ j ∈ Finset.univ.erase j₀, A i j * Function.update zStar j₀
              (zStar j₀ - 1) j = ∑ j ∈ Finset.univ.erase j₀, A i j * zStar j :=
            Finset.sum_congr rfl fun j hj ↦ by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [hcongr, Function.update_self]; ring
        rw [hmv]; linarith [hzStar.1.mulVec_le i]
      · rcases eq_or_ne j j₀ with rfl | hj
        · simp [z']; linarith
        · simp [z', Function.update_of_ne hj, hzStar.1.nonneg j]
      · rcases eq_or_ne j j₀ with rfl | hj
        · have hle := hzStar.1.le_upper j
          simp only [Function.update_self] at hle
          simp only [z', Function.update_self]; linarith
        · have hle := hzStar.1.le_upper j
          simp only [Function.update_of_ne hj] at hle
          simp only [z', Function.update_of_ne hj]; exact hle
    have hdot : r ⬝ᵥ z' = r ⬝ᵥ zStar - r j₀ := by
      simp only [dotProduct, z']
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase _ (fun j ↦ r j * zStar j) (Finset.mem_univ j₀)]
      have hcongr : ∑ j ∈ Finset.univ.erase j₀, r j * Function.update zStar j₀
          (zStar j₀ - 1) j = ∑ j ∈ Finset.univ.erase j₀, r j * zStar j :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hcongr, Function.update_self]; ring
    have hle := LinearProgramming.dotProduct_le_boxMaxVal (r := r) hz'_feas
    rw [hdot, hzStar.dotProduct_eq_boxMaxVal] at hle
    linarith
  · obtain ⟨w, hw⟩ := LinearProgramming.exists_boxMaxOptimal (A := A) r
      (fun i ↦ sub_nonneg.mpr (hcap i)) hh'
    let w' : n → ℝ := Function.update w j₀ (w j₀ + 1)
    have hw'_feas :
        LinearProgramming.boxMaxFeasible A c (Function.update h' j₀ (h' j₀ + 1)) w' := by
      refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
      · have hmv : (A *ᵥ w') i = (A *ᵥ w) i + A i j₀ := by
          simp only [Matrix.mulVec, dotProduct, w']
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
            ← Finset.add_sum_erase _ (fun j ↦ A i j * w j) (Finset.mem_univ j₀)]
          have hcongr : ∑ j ∈ Finset.univ.erase j₀, A i j * Function.update w j₀ (w j₀ + 1) j =
              ∑ j ∈ Finset.univ.erase j₀, A i j * w j :=
            Finset.sum_congr rfl fun j hj ↦ by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [hcongr, Function.update_self]; ring
        rw [hmv]; linarith [hw.1.mulVec_le i]
      · rcases eq_or_ne j j₀ with rfl | hj
        · simp only [w', Function.update_self]; linarith [hw.1.nonneg j]
        · simp [w', Function.update_of_ne hj, hw.1.nonneg j]
      · rcases eq_or_ne j j₀ with rfl | hj
        · simp only [w', Function.update_self]; linarith [hw.1.le_upper j]
        · simp [w', Function.update_of_ne hj, hw.1.le_upper j]
    have hdot : r ⬝ᵥ w' = r j₀ + r ⬝ᵥ w := by
      simp only [dotProduct, w']
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase _ (fun j ↦ r j * w j) (Finset.mem_univ j₀)]
      have hcongr : ∑ j ∈ Finset.univ.erase j₀, r j * Function.update w j₀ (w j₀ + 1) j =
          ∑ j ∈ Finset.univ.erase j₀, r j * w j :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hcongr, Function.update_self]; ring
    have hle := LinearProgramming.dotProduct_le_boxMaxVal (r := r) hw'_feas
    rw [hdot, hw.dotProduct_eq_boxMaxVal] at hle
    exact hle

/-- **Bellman identity `\eqref{05}`, reject branch**: if an optimal solution `zStar` of the
box-LP with upper bounds `h = h' + e_{j₀}` satisfies `1 ≤ h j₀ - zStar j₀`, then
`boxMaxVal A r c (h' + e_{j₀}) = boxMaxVal A r c h'`. -/
theorem boxMaxVal_eq_of_sub_ge_one {m n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (r : n → ℝ)
    {c : m → ℝ} {h' zStar : n → ℝ} (hc : ∀ i, 0 ≤ c i) (hh' : ∀ j, 0 ≤ h' j) (j₀ : n)
    (hzStar : LinearProgramming.boxMaxOptimal A r c (Function.update h' j₀ (h' j₀ + 1)) zStar)
    (hge : 1 ≤ Function.update h' j₀ (h' j₀ + 1) j₀ - zStar j₀) :
    LinearProgramming.boxMaxVal A r c (Function.update h' j₀ (h' j₀ + 1)) =
      LinearProgramming.boxMaxVal A r c h' := by
  refine le_antisymm ?_ ?_
  · have hz_feas : LinearProgramming.boxMaxFeasible A c h' zStar := by
      refine ⟨hzStar.1.mulVec_le, hzStar.1.nonneg, fun j ↦ ?_⟩
      rcases eq_or_ne j j₀ with rfl | hj
      · simp only [Function.update_self] at hge; linarith
      · have hle := hzStar.1.le_upper j
        rwa [Function.update_of_ne hj] at hle
    rw [← hzStar.dotProduct_eq_boxMaxVal]
    exact LinearProgramming.dotProduct_le_boxMaxVal hz_feas
  · refine LinearProgramming.boxMaxVal_mono_h
      ⟨0, LinearProgramming.boxMaxFeasible_zero hc hh'⟩ fun j ↦ ?_
    rcases eq_or_ne j j₀ with rfl | hj
    · simp
    · simp [Function.update_of_ne hj]

private lemma boxMaxVal_update_add_one_sub_le {m n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) (r : n → ℝ)
    {c : m → ℝ} {h' : n → ℝ} (hc : ∀ i, 0 ≤ c i) (hh' : ∀ j, 0 ≤ h' j) (j₀ : n) :
    LinearProgramming.boxMaxVal A r c (Function.update h' j₀ (h' j₀ + 1)) -
      LinearProgramming.boxMaxVal A r c h' ≤ max (r j₀) 0 := by
  have hh : ∀ j, 0 ≤ Function.update h' j₀ (h' j₀ + 1) j := fun j ↦ by
    rcases eq_or_ne j j₀ with rfl | hj
    · simp; linarith [hh' j]
    · simp [Function.update_of_ne hj, hh' j]
  obtain ⟨z, hz⟩ := LinearProgramming.exists_boxMaxOptimal (A := A) r hc hh
  let z' : n → ℝ := Function.update z j₀ (min (z j₀) (h' j₀))
  have hz'_le_z (j : n) : z' j ≤ z j := by
    rcases eq_or_ne j j₀ with rfl | hj
    · simp [z']
    · simp [z', Function.update_of_ne hj]
  have hz'_feas : LinearProgramming.boxMaxFeasible A c h' z' := by
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · exact (Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (hz'_le_z j) (hA i j)).trans (hz.1.mulVec_le i)
    · rcases eq_or_ne j j₀ with rfl | hj
      · simp [z', hz.1.nonneg j, hh' j]
      · simp [z', Function.update_of_ne hj, hz.1.nonneg j]
    · rcases eq_or_ne j j₀ with rfl | hj
      · simp [z']
      · have hle := hz.1.le_upper j
        simp only [Function.update_of_ne hj] at hle
        simp only [z', Function.update_of_ne hj]; exact hle
  have hval' := LinearProgramming.dotProduct_le_boxMaxVal (r := r) hz'_feas
  have hdiff : r ⬝ᵥ z - r ⬝ᵥ z' = r j₀ * (z j₀ - min (z j₀) (h' j₀)) := by
    simp only [dotProduct, z']
    rw [← Finset.add_sum_erase _ (fun j ↦ r j * z j) (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ (fun j ↦ r j * Function.update z j₀ (min (z j₀) (h' j₀)) j)
        (Finset.mem_univ j₀)]
    have hcongr : ∑ j ∈ Finset.univ.erase j₀,
        r j * Function.update z j₀ (min (z j₀) (h' j₀)) j =
        ∑ j ∈ Finset.univ.erase j₀, r j * z j :=
      Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hcongr, Function.update_self]; ring
  have hδ0 : 0 ≤ z j₀ - min (z j₀) (h' j₀) := sub_nonneg.mpr (min_le_left _ _)
  have hδ1 : z j₀ - min (z j₀) (h' j₀) ≤ 1 := by
    have hle := hz.1.le_upper j₀
    simp only [Function.update_self] at hle
    rcases le_total (z j₀) (h' j₀) with hzh | hzh
    · simp [min_eq_left hzh]
    · rw [min_eq_right hzh]; linarith
  have hprod : r j₀ * (z j₀ - min (z j₀) (h' j₀)) ≤ max (r j₀) 0 := by
    calc r j₀ * (z j₀ - min (z j₀) (h' j₀))
        ≤ max (r j₀) 0 * (z j₀ - min (z j₀) (h' j₀)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hδ0
      _ ≤ max (r j₀) 0 * 1 := mul_le_mul_of_nonneg_left hδ1 (le_max_right _ _)
      _ = max (r j₀) 0 := mul_one _
  rw [← hz.dotProduct_eq_boxMaxVal]
  linarith

/-- One-period Bellman regret increment
`R^*_t(\mathbf{c}_t, \mathcal{H}(t)) - R^*_{t+1}(\mathbf{c}_{t+1}, \mathcal{H}(t+1)) - r_t x_t`
appearing as the integrand of `I_t` in `\eqref{04}`. -/
noncomputable def resolveStepLoss {m n T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (rFn : Θ → ℝ) (aFn : Θ → Fin m → ℝ) (support : Fin n → Θ)
    (Phat : Fin T → Measure Θ) (c : Fin m → ℝ) (t : Fin T) (H : Fin T → Θ) : ℝ :=
  let σ := fun s : Fin T ↦ typeOf support (H s)
  suffixHindsightVal rFn aFn support t.1 (resolveCap rFn aFn support Phat c σ t.1) H -
    suffixHindsightVal rFn aFn support (t.1 + 1) (resolveCap rFn aFn support Phat c σ (t.1 + 1)) H -
    lpF rFn (resolveAct rFn aFn support Phat c H t) (H t)

lemma resolveStepLoss_def {m n T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (rFn : Θ → ℝ) (aFn : Θ → Fin m → ℝ) (support : Fin n → Θ)
    (Phat : Fin T → Measure Θ) (c : Fin m → ℝ) (t : Fin T) (H : Fin T → Θ) :
    resolveStepLoss rFn aFn support Phat c t H =
      suffixHindsightVal rFn aFn support t.1
          (resolveCap rFn aFn support Phat c (fun s ↦ typeOf support (H s)) t.1) H -
        suffixHindsightVal rFn aFn support (t.1 + 1)
          (resolveCap rFn aFn support Phat c (fun s ↦ typeOf support (H s)) (t.1 + 1)) H -
        lpF rFn (resolveAct rFn aFn support Phat c H t) (H t) := by rfl

/-- Uniform pointwise upper bound on each one-period Bellman loss increment:
`resolveStepLoss ≤ 1 + q * m` on every trajectory in `Set.range support`. -/
theorem resolveStepLoss_le_one_add_q_mul_m {m n T : ℕ} {Θ : Type*}
    [MetricSpace Θ] [MeasurableSpace Θ]
    {rFn : Θ → ℝ} {aFn : Θ → Fin m → ℝ} {q : ℝ}
    (h : AssumptionOne lpX (lpF rFn) (lpG aFn) q)
    {support : Fin n → Θ} (hinj : Function.Injective support)
    (Phat : Fin T → Measure Θ) {c : Fin m → ℝ} (hc : ∀ i, 0 ≤ c i)
    (t : Fin T) {H : Fin T → Θ} (hH : ∀ s : Fin T, H s ∈ Set.range support) :
    resolveStepLoss rFn aFn support Phat c t H ≤ 1 + q * (m : ℝ) := by
  classical
  rcases hH t with ⟨j₀, hj₀⟩
  let σ : Fin T → Option (Fin n) := fun s ↦ typeOf support (H s)
  let ct : Fin m → ℝ := resolveCap rFn aFn support Phat c σ t.1
  have hct_nonneg : ∀ i, 0 ≤ ct i := resolveCap_nonneg rFn aFn support Phat hc σ t.1
  have hσt : σ t = some j₀ := by simp [σ, ← hj₀, typeOf_support hinj j₀]
  have hstep_cnt := suffixCount_step hinj t H hj₀.symm
  have hA : ∀ i j, 0 ≤ lpMatrix aFn support i j := h.lpMatrix_nonneg support
  have hh' : ∀ j, 0 ≤ suffixCount support (t.1 + 1) H j := suffixCount_nonneg support (t.1 + 1) H
  have hbase := boxMaxVal_update_add_one_sub_le hA (lpReward rFn support) hct_nonneg hh' j₀
  have hr_abs : |lpReward rFn support j₀| ≤ 1 := h.abs_lpReward_le_one support j₀
  have hqm_nonneg : 0 ≤ q * (m : ℝ) := mul_nonneg h.q_pos.le (Nat.cast_nonneg m)
  rw [resolveStepLoss_def, suffixHindsightVal_def, suffixHindsightVal_def, hstep_cnt]
  have hcap_next : resolveCap rFn aFn support Phat c σ (t.1 + 1) =
      fun i ↦ ct i - aFn (support j₀) i *
        resolveStepAction rFn aFn support Phat t.1 ct (some j₀) := by
    ext i
    simp only [resolveCap, t.2, ↓reduceDIte, hσt, ct]
  have hact_eq : lpF rFn (resolveAct rFn aFn support Phat c H t) (H t) =
      lpReward rFn support j₀ * resolveStepAction rFn aFn support Phat t.1 ct (some j₀) := by
    rw [lpF_def, resolveAct_def, ← hj₀, lpReward_apply]
    simp only [σ, typeOf_support hinj j₀, ct]
  rw [hcap_next, hact_eq]
  dsimp only [resolveStepAction]
  split_ifs with hcond
  · simp only [mul_one]
    let cnext : Fin m → ℝ := fun i ↦ ct i - aFn (support j₀) i
    have hcnext_nonneg : ∀ i, 0 ≤ cnext i := fun i ↦ sub_nonneg.mpr (hcond.1 i)
    have hΔ_nonneg : ∀ i, 0 ≤ aFn (support j₀) i := fun i ↦ h.aFn_nonneg (support j₀) i
    have hct_eq : cnext + (fun i ↦ aFn (support j₀) i) = ct := by ext i; simp [cnext]
    have hratio := LinearProgramming.boxMaxVal_sub_le_mul_of_ratio hA h.q_pos.le
      (h.lpReward_le_q_mul_lpMatrix support) hcnext_nonneg hΔ_nonneg hh'
    rw [hct_eq] at hratio
    have hsum_a : ∑ i : Fin m, aFn (support j₀) i ≤ (m : ℝ) := by
      calc ∑ i : Fin m, aFn (support j₀) i ≤ ∑ _i : Fin m, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ h.aFn_le_one (support j₀) i
        _ = (m : ℝ) := by simp
    have hcap_loss : q * ∑ i : Fin m, aFn (support j₀) i ≤ q * (m : ℝ) :=
      mul_le_mul_of_nonneg_left hsum_a h.q_pos.le
    have hmax_sub : max (lpReward rFn support j₀) 0 - lpReward rFn support j₀ ≤ 1 := by
      rcases le_total 0 (lpReward rFn support j₀) with hr0 | hr0
      · rw [max_eq_left hr0]; linarith
      · rw [max_eq_right hr0]; linarith [(abs_le.mp hr_abs).1]
    change LinearProgramming.boxMaxVal (lpMatrix aFn support) (lpReward rFn support) ct
          (Function.update (suffixCount support (t.1 + 1) H) j₀
            (suffixCount support (t.1 + 1) H j₀ + 1)) -
        LinearProgramming.boxMaxVal (lpMatrix aFn support) (lpReward rFn support) cnext
          (suffixCount support (t.1 + 1) H) -
        lpReward rFn support j₀ ≤ 1 + q * (m : ℝ)
    linarith
  · simp only [mul_zero, sub_zero]
    have hmax_le : max (lpReward rFn support j₀) 0 ≤ 1 :=
      max_le (abs_le.mp hr_abs).2 zero_le_one
    linarith

private lemma integrable_resolveStepLoss {m n T : ℕ} {Θ : Type*}
    [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {rFn : Θ → ℝ} {aFn : Θ → Fin m → ℝ} {q : ℝ}
    (h : AssumptionOne lpX (lpF rFn) (lpG aFn) q)
    {support : Fin n → Θ} (hinj : Function.Injective support)
    (P Phat : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    {c : Fin m → ℝ} (hc : ∀ i, 0 ≤ c i) (t : Fin T) :
    Integrable (resolveStepLoss rFn aFn support Phat c t) (Measure.pi P) := by
  let cntF : ℕ → (Fin T → Option (Fin n)) → Fin n → ℝ := fun k σ j ↦
    ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ k ≤ τ.1), if σ τ = some j then (1 : ℝ) else 0
  have hcnt_eq (k : ℕ) (H : Fin T → Θ) :
      suffixCount support k H = cntF k (fun s ↦ typeOf support (H s)) := by
    ext j
    rw [suffixCount_def]
    dsimp only [cntF]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    by_cases hmem : H τ = support j
    · simp [hmem, typeOf_support hinj j]
    · have hne : typeOf support (H τ) ≠ some j := fun heq ↦
        hmem (eq_support_of_typeOf_eq_some heq)
      simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hmem), hne]
  let F : (Fin T → Option (Fin n)) → ℝ := fun σ ↦
    LinearProgramming.boxMaxVal (lpMatrix aFn support) (lpReward rFn support)
        (resolveCap rFn aFn support Phat c σ t.1) (cntF t.1 σ) -
      LinearProgramming.boxMaxVal (lpMatrix aFn support) (lpReward rFn support)
        (resolveCap rFn aFn support Phat c σ (t.1 + 1)) (cntF (t.1 + 1) σ) -
      (match σ t with | none => 0 | some j => rFn (support j)) *
        resolveStepAction rFn aFn support Phat t.1 (resolveCap rFn aFn support Phat c σ t.1) (σ t)
  have hmeas : Measurable (resolveStepLoss rFn aFn support Phat c t) := by
    have heq : resolveStepLoss rFn aFn support Phat c t =
        fun H ↦ F (fun s ↦ typeOf support (H s)) := by
      ext H
      rw [resolveStepLoss_def, suffixHindsightVal_def, suffixHindsightVal_def,
        hcnt_eq t.1 H, hcnt_eq (t.1 + 1) H, lpF_def, resolveAct_def]
      dsimp only [F]
      cases hσt : typeOf support (H t) with
      | none => simp [resolveStepAction]
      | some j =>
        have hHt : H t = support j := eq_support_of_typeOf_eq_some hσt
        simp [hHt]
    rw [heq]
    exact measurable_comp_typeOf support F
  have hval_bound (k : ℕ) (H : Fin T → Θ) :
      |suffixHindsightVal rFn aFn support k
          (resolveCap rFn aFn support Phat c (fun s ↦ typeOf support (H s)) k) H| ≤
        (n : ℝ) * (T : ℝ) := by
    obtain ⟨z, hz⟩ := LinearProgramming.exists_boxMaxOptimal (A := lpMatrix aFn support)
      (lpReward rFn support) (resolveCap_nonneg rFn aFn support Phat hc _ k)
      (suffixCount_nonneg support k H)
    rw [suffixHindsightVal_def, ← hz.dotProduct_eq_boxMaxVal, dotProduct]
    calc |∑ j : Fin n, lpReward rFn support j * z j|
        ≤ ∑ j : Fin n, |lpReward rFn support j * z j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, (T : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (hz.1.nonneg j)]
          calc |lpReward rFn support j| * z j ≤ 1 * (T : ℝ) :=
                mul_le_mul (h.abs_lpReward_le_one support j)
                  ((hz.1.le_upper j).trans (suffixCount_le_T support k H j))
                  (hz.1.nonneg j) zero_le_one
            _ = (T : ℝ) := one_mul _
      _ = (n : ℝ) * (T : ℝ) := by simp
  refine Integrable.of_bound hmeas.aestronglyMeasurable (2 * ((n : ℝ) * (T : ℝ)) + 1)
    (Eventually.of_forall fun H ↦ ?_)
  rw [Real.norm_eq_abs, resolveStepLoss_def]
  have hrew_abs : |lpF rFn (resolveAct rFn aFn support Phat c H t) (H t)| ≤ 1 :=
    h.abs_f_le_one _ (resolveStepAction_mem_Icc rFn aFn support Phat t.1 _ _) (H t)
  have h1 := hval_bound t.1 H
  have h2 := hval_bound (t.1 + 1) H
  calc |suffixHindsightVal rFn aFn support t.1 _ H -
          suffixHindsightVal rFn aFn support (t.1 + 1) _ H -
          lpF rFn (resolveAct rFn aFn support Phat c H t) (H t)|
      ≤ |suffixHindsightVal rFn aFn support t.1 _ H -
          suffixHindsightVal rFn aFn support (t.1 + 1) _ H| +
        |lpF rFn (resolveAct rFn aFn support Phat c H t) (H t)| := abs_sub _ _
    _ ≤ (|suffixHindsightVal rFn aFn support t.1 _ H| +
          |suffixHindsightVal rFn aFn support (t.1 + 1) _ H|) +
        |lpF rFn (resolveAct rFn aFn support Phat c H t) (H t)| :=
        add_le_add (abs_sub _ _) le_rfl
    _ ≤ 2 * ((n : ℝ) * (T : ℝ)) + 1 := by linarith

/-- **Bellman telescoping identity (`\eqref{04}`)**: under finite support on `Set.range support`,
the expected regret of Algorithm 3 equals the sum of expected one-period Bellman losses `I_t`. -/
theorem expectedRegret_resolvePolicy_eq_sum {m n T : ℕ} {Θ : Type*}
    [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {rFn : Θ → ℝ} {aFn : Θ → Fin m → ℝ} {q : ℝ}
    (h : AssumptionOne lpX (lpF rFn) (lpG aFn) q)
    {support : Fin n → Θ} (hinj : Function.Injective support)
    (P Phat : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    (hP : ∀ t : Fin T, (P t) (Set.range support)ᶜ = 0)
    {c : Fin m → ℝ} (hc : ∀ i, 0 ≤ c i) :
    expectedRegret lpX (lpF rFn) (lpG aFn) c P (resolvePolicy rFn aFn support Phat c hc) =
      ∑ t : Fin T, ∫ H, resolveStepLoss rFn aFn support Phat c t H ∂(Measure.pi P) := by
  rw [expectedRegret_def, ← integral_finsetSum _ fun t _ ↦
    integrable_resolveStepLoss h hinj P Phat hc t]
  refine integral_congr_ae ?_
  filter_upwards [ae_forall_mem_range_support hP] with H hH
  let R : ℕ → ℝ := fun k ↦
    suffixHindsightVal rFn aFn support k
      (resolveCap rFn aFn support Phat c (fun s ↦ typeOf support (H s)) k) H
  have hR0 : R 0 = offlineOptVal lpX (lpF rFn) (lpG aFn) c H := by
    simp only [R, resolveCap]
    exact (offlineOptVal_eq_suffixHindsightVal h hinj hc hH).symm
  have hRT : R T = 0 := by
    dsimp only [R]
    rw [suffixHindsightVal_def]
    have hzero_cnt : suffixCount support T H = 0 := funext (suffixCount_T_eq_zero support H)
    rw [hzero_cnt]
    have hopt0 : LinearProgramming.boxMaxOptimal (lpMatrix aFn support) (lpReward rFn support)
        (resolveCap rFn aFn support Phat c (fun s ↦ typeOf support (H s)) T) 0 0 := by
      refine ⟨LinearProgramming.boxMaxFeasible_zero
          (resolveCap_nonneg rFn aFn support Phat hc _ T) (fun _ ↦ le_rfl), fun z' hz' ↦ ?_⟩
      have hz0 : z' = 0 := funext fun j ↦ le_antisymm (hz'.le_upper j) (hz'.nonneg j)
      simp [hz0]
    rw [← hopt0.dotProduct_eq_boxMaxVal, dotProduct_zero]
  have htele : ∑ t : Fin T, (R t.1 - R (t.1 + 1)) = R 0 - R T := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ R k - R (k + 1)) T, Finset.sum_range_sub']
  have hsum_loss : ∑ t : Fin T, resolveStepLoss rFn aFn support Phat c t H =
      (∑ t : Fin T, (R t.1 - R (t.1 + 1))) -
        policyReward (lpF rFn) H ((resolvePolicy rFn aFn support Phat c hc).act H) := by
    simp only [resolveStepLoss_def, R, Finset.sum_sub_distrib, policyReward_def,
      resolvePolicy_act_def]
  rw [hsum_loss, htele, hR0, hRT, sub_zero]

/-! ### 4. Main Theorem (`thm:finitesupport`) and Worst-Case Regret Corollary -/

private lemma expSuffixCount_T_eq_zero {n T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (support : Fin n → Θ) (P : Fin T → Measure Θ) (j : Fin n) :
    expSuffixCount support P T j = 0 := by
  rw [expSuffixCount_def, Finset.filter_eq_empty_iff.mpr fun τ _ ↦ not_le.mpr τ.2,
    Finset.sum_empty]

private lemma expSuffixCount_le_sub {n T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (support : Fin n → Θ) (P : Fin T → Measure Θ) [∀ τ, IsProbabilityMeasure (P τ)]
    (t : ℕ) (j : Fin n) : expSuffixCount support P t j ≤ ((T - t : ℕ) : ℝ) := by
  rw [expSuffixCount_def]
  calc ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ t ≤ τ.1), (P τ).real {support j}
      ≤ ∑ _τ ∈ Finset.univ.filter (fun τ : Fin T ↦ t ≤ τ.1), (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    _ = ((T - t : ℕ) : ℝ) := by simp [card_filter_le_fin]

private lemma expSuffixCount_step {n T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (support : Fin n → Θ) (P : Fin T → Measure Θ) (t : Fin T) (j : Fin n) :
    expSuffixCount support P t.1 j =
      (P t).real {support j} + expSuffixCount support P (t.1 + 1) j := by
  have hfilt : Finset.univ.filter (fun τ : Fin T ↦ t.1 ≤ τ.1) =
      insert t (Finset.univ.filter fun τ : Fin T ↦ t.1 + 1 ≤ τ.1) := by
    ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun h ↦ h.eq_or_lt.imp (fun e ↦ Fin.ext e.symm) (by omega),
      fun h ↦ h.elim (fun e ↦ e ▸ le_rfl) (by omega)⟩
  rw [expSuffixCount_def, hfilt, Finset.sum_insert (by simp), ← expSuffixCount_def]

private lemma sum_sub_mul_exp_neg_le {S : ℕ → ℝ} {T : ℕ} {β : ℝ} (hβ : 0 < β) :
    ∑ t : Fin T, (S t.1 - S (t.1 + 1)) * Real.exp (-β * S t.1) ≤
      (Real.exp (-β * S T) - Real.exp (-β * S 0)) / β := by
  have hterm (t : Fin T) : (S t.1 - S (t.1 + 1)) * Real.exp (-β * S t.1) ≤
      (Real.exp (-β * S (t.1 + 1)) - Real.exp (-β * S t.1)) / β := by
    rw [le_div_iff₀ hβ, show (S t.1 - S (t.1 + 1)) * Real.exp (-β * S t.1) * β =
      (β * (S t.1 - S (t.1 + 1))) * Real.exp (-β * S t.1) by ring]
    refine (mul_le_mul_of_nonneg_right (show β * (S t.1 - S (t.1 + 1)) ≤
        Real.exp (β * (S t.1 - S (t.1 + 1))) - 1 by
      linarith [Real.add_one_le_exp (β * (S t.1 - S (t.1 + 1)))])
      (Real.exp_pos (-β * S t.1)).le).trans_eq ?_
    rw [sub_mul, one_mul, ← Real.exp_add]; congr 1; ring
  refine (Finset.sum_le_sum fun t _ ↦ hterm t).trans_eq ?_
  rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range
    (fun k ↦ Real.exp (-β * S (k + 1)) - Real.exp (-β * S k)) T,
    Finset.sum_range_sub (fun k ↦ Real.exp (-β * S k)) T]

private lemma sum_late_sub_le {S : ℕ → ℝ} {T : ℕ} {K₀ : ℝ}
    (hK : 0 ≤ K₀) (hST : S T = 0) (hmono : ∀ k l : ℕ, k ≤ l → S l ≤ S k) :
    ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ S t.1 < K₀), (S t.1 - S (t.1 + 1)) ≤ K₀ := by
  by_cases hne : (Finset.univ.filter fun t : Fin T ↦ S t.1 < K₀).Nonempty
  · let t₀ : Fin T := (Finset.univ.filter fun t : Fin T ↦ S t.1 < K₀).min' hne
    have hsub : Finset.univ.filter (fun t : Fin T ↦ S t.1 < K₀) ⊆
        Finset.univ.filter (fun t : Fin T ↦ t₀.1 ≤ t.1) := fun t ht ↦ by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
        Fin.le_def.mp (Finset.min'_le _ t ht)
    have hsum1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦
      sub_nonneg.mpr (hmono t.1 (t.1 + 1) (Nat.le_succ t.1))
    have hsum2 : ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t₀.1 ≤ t.1), (S t.1 - S (t.1 + 1)) =
        ∑ k ∈ Finset.Ico t₀.1 T, (S k - S (k + 1)) :=
      Finset.sum_nbij' (fun t : Fin T ↦ t.1) (fun k ↦ if hk : k < T then ⟨k, hk⟩ else t₀)
        (fun t ht ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp ht).2, t.2⟩)
        (fun k hk ↦ by
          rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
          simpa only [hk2, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] using hk1)
        (fun t _ ↦ by simp [t.2]) (fun k hk ↦ by simp [(Finset.mem_Ico.mp hk).2]) (fun _ _ ↦ rfl)
    have hsum3 : ∑ k ∈ Finset.Ico t₀.1 T, (S k - S (k + 1)) = S t₀.1 - S T := by
      rw [Finset.sum_Ico_eq_sub _ t₀.2.le, Finset.sum_range_sub', Finset.sum_range_sub']; ring
    linarith [(Finset.mem_filter.mp (Finset.min'_mem _ hne)).2]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; exact hK

private lemma measureReal_eval_eq_inter_of_update_invariant {T : ℕ} {Θ : Type*}
    [MeasurableSpace Θ] (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    (t : Fin T) (θj : Θ) (hmθ : MeasurableSet ({θj} : Set Θ))
    (bad : Set (Fin T → Θ)) (hbad_meas : MeasurableSet bad)
    (hbad_upd : ∀ H : Fin T → Θ, Function.update H t θj ∈ bad ↔ H ∈ bad) :
    (Measure.pi P).real ({H : Fin T → Θ | H t = θj} ∩ bad) =
      (P t).real {θj} * (Measure.pi P).real bad := by
  cases T with
  | zero => exact Fin.elim0 t
  | succ T' =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T' + 1) ↦ Θ) t
    let B : Set (Fin T' → Θ) := (fun f : Fin T' → Θ ↦ e.symm (θj, f)) ⁻¹' bad
    have hB_meas : MeasurableSet B :=
      (e.symm.measurable.comp (measurable_const.prodMk measurable_id)) hbad_meas
    have hins_upd (H : Fin (T' + 1) → Θ) :
        e.symm (θj, fun k ↦ H (t.succAbove k)) = Function.update H t θj := by
      ext s; simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      by_cases hst : s = t
      · subst hst; simp
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hst; simp
    have hpre1 : e ⁻¹' ({θj} ×ˢ B) = {H : Fin (T' + 1) → Θ | H t = θj} ∩ bad := by
      ext H; change H t = θj ∧ e.symm (θj, fun k ↦ H (t.succAbove k)) ∈ bad ↔ H t = θj ∧ H ∈ bad
      rw [hins_upd H, hbad_upd H]
    have hpre2 : e ⁻¹' (Set.univ ×ˢ B) = bad := by
      ext H; change (True ∧ e.symm (θj, fun k ↦ H (t.succAbove k)) ∈ bad) ↔ H ∈ bad
      rw [hins_upd H, hbad_upd H, true_and]
    have mp := measurePreserving_piFinSuccAbove P t
    have hm1 := mp.measure_preimage (hmθ.prod hB_meas).nullMeasurableSet
    have hm2 := mp.measure_preimage (MeasurableSet.univ.prod hB_meas).nullMeasurableSet
    rw [hpre1, Measure.prod_prod] at hm1
    rw [hpre2, Measure.prod_prod, measure_univ, one_mul] at hm2
    simp only [Measure.real, hm1, hm2, ENNReal.toReal_mul]

private lemma card_support_mul_pMin_le_one {n T : ℕ} {Θ : Type*}
    [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {support : Fin n → Θ} {P : Fin T → Measure Θ} [∀ t, IsProbabilityMeasure (P t)]
    {pMin : ℝ} (hfs : FiniteSupportAssumption support P pMin) (hT : 1 ≤ T) :
    (n : ℝ) * pMin ≤ 1 := by
  obtain ⟨hinj, _, _, hpMin_le⟩ := finiteSupportAssumption_iff.mp hfs
  have hdisj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      fun j ↦ ({support j} : Set Θ) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr fun heq ↦ hne (hinj heq)
  calc (n : ℝ) * pMin = ∑ _j : Fin n, pMin := by simp
    _ ≤ ∑ j : Fin n, (P ⟨0, hT⟩).real {support j} := Finset.sum_le_sum fun j _ ↦ hpMin_le ⟨0, hT⟩ j
    _ = (P ⟨0, hT⟩).real (⋃ j ∈ (Finset.univ : Finset (Fin n)), ({support j} : Set Θ)) :=
        (measureReal_biUnion_finset hdisj fun _ _ ↦ isClosed_singleton.measurableSet).symm
    _ ≤ (P ⟨0, hT⟩).real Set.univ := measureReal_mono (Set.subset_univ _)
    _ = 1 := probReal_univ

private lemma measurableSet_badSuffix {n T : ℕ} {Θ : Type*}
    [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (support : Fin n → Θ) (P : Fin T → Measure Θ) (t : Fin T) (j₀ : Fin n) (α : ℝ) :
    MeasurableSet {H : Fin T → Θ | ∃ j' : Fin n, expSuffixCount support P t.1 j₀ / (4 * (1 + α)) ≤
      |suffixCount support (t.1 + 1) H j' - expSuffixCount support P (t.1 + 1) j'|} := by
  simp_rw [Set.ofPred_exists, suffixCount_def]
  exact MeasurableSet.iUnion fun j' ↦ measurableSet_le measurable_const
    (continuous_abs.measurable.comp ((Finset.measurable_sum _ fun τ _ ↦
      (measurable_const.indicator isClosed_singleton.measurableSet).comp
        (measurable_pi_apply τ)).sub measurable_const))

private lemma badSuffix_inter_measureReal_le {n T : ℕ} {Θ : Type*}
    [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {support : Fin n → Θ} {P : Fin T → Measure Θ} [∀ t, IsProbabilityMeasure (P t)]
    {pMin α : ℝ} (hfs : FiniteSupportAssumption support P pMin) (hα_pos : 0 < α)
    (t : Fin T) (j₀ : Fin n) (hS_gt : 8 < expSuffixCount support P t.1 j₀) :
    let bad : Set (Fin T → Θ) :=
      {H | ∃ j' : Fin n, expSuffixCount support P t.1 j₀ / (4 * (1 + α)) ≤
        |suffixCount support (t.1 + 1) H j' - expSuffixCount support P (t.1 + 1) j'|}
    (Measure.pi P).real ({H : Fin T → Θ | H t = support j₀} ∩ bad) ≤
      2 * (n : ℝ) * ((expSuffixCount support P t.1 j₀ -
        expSuffixCount support P (t.1 + 1) j₀) *
        Real.exp (-(pMin / (8 * (1 + α) ^ 2)) * expSuffixCount support P t.1 j₀)) := by
  intro bad
  have hbad_upd (H : Fin T → Θ) : Function.update H t (support j₀) ∈ bad ↔ H ∈ bad := by
    have hcnt (j' : Fin n) : suffixCount support (t.1 + 1) (Function.update H t (support j₀)) j' =
        suffixCount support (t.1 + 1) H j' := by
      simp only [suffixCount_def]; refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      rw [Function.update_of_ne fun heq ↦ by have := (Finset.mem_filter.mp hτ).2; subst heq; omega]
    simp only [bad, Set.mem_ofPred_eq, hcnt]
  rw [measureReal_eval_eq_inter_of_update_invariant P t (support j₀)
    isClosed_singleton.measurableSet bad (measurableSet_badSuffix support P t j₀ α) hbad_upd]
  have ht_next : t.1 + 1 < T := by
    have : 8 < T - t.1 := by exact_mod_cast hS_gt.trans_le (expSuffixCount_le_sub support P t.1 j₀)
    omega
  let t' : Fin T := ⟨t.1 + 1, ht_next⟩
  let S : ℝ := expSuffixCount support P t.1 j₀
  let ε : ℝ := S / (4 * (1 + α))
  let β₃ : ℝ := pMin / (8 * (1 + α) ^ 2)
  have hS_nn : 0 ≤ S := expSuffixCount_nonneg support P t.1 j₀
  have hε_nn : 0 ≤ ε := by dsimp only [ε]; positivity
  have hexp_le : -2 * ε ^ 2 / ((T - t'.1 : ℕ) : ℝ) ≤ -β₃ * S := by
    have hpMin_nn : 0 ≤ pMin := (finiteSupportAssumption_iff.mp hfs).2.1.le
    have hN₁ : (0 : ℝ) < ((T - (t.1 + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt ht_next
    have hN₁_le : ((T - (t.1 + 1) : ℕ) : ℝ) ≤ ((T - t.1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le_sub_left (Nat.le_succ t.1) T
    have hmul : pMin * ((T - (t.1 + 1) : ℕ) : ℝ) * S ≤ S ^ 2 :=
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hN₁_le hpMin_nn).trans
        (expSuffixCount_ge_pMin_mul hfs t j₀)) hS_nn).trans_eq (sq S).symm
    have hdiv : β₃ * S ≤ 2 * ε ^ 2 / ((T - (t.1 + 1) : ℕ) : ℝ) := by
      rw [le_div_iff₀ hN₁, show 2 * ε ^ 2 = S ^ 2 / (8 * (1 + α) ^ 2) by
        dsimp only [ε]; field_simp [(show (0 : ℝ) < 1 + α by linarith).ne']; ring]
      exact (show β₃ * S * ((T - (t.1 + 1) : ℕ) : ℝ) =
        pMin * ((T - (t.1 + 1) : ℕ) : ℝ) * S / (8 * (1 + α) ^ 2) by
          dsimp only [β₃]; ring).trans_le (div_le_div_of_nonneg_right hmul (by positivity))
    simpa [t', neg_div] using neg_le_neg hdiv
  have hbad_le : (Measure.pi P).real bad ≤ 2 * (n : ℝ) * Real.exp (-β₃ * S) :=
    (hoeffding_suffixCount_sup support P t' hε_nn).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity))
  have hstepP : (P t).real {support j₀} = S - expSuffixCount support P (t.1 + 1) j₀ := by
    dsimp only [S]; rw [expSuffixCount_step]; ring
  exact (mul_le_mul_of_nonneg_left hbad_le measureReal_nonneg).trans_eq (by rw [hstepP]; ring)

private lemma resolveStepLoss_eq_zero_of_good {m n T : ℕ} {Θ : Type*}
    [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {rFn : Θ → ℝ} {aFn : Θ → Fin m → ℝ} {q : ℝ} (h : AssumptionOne lpX (lpF rFn) (lpG aFn) q)
    {support : Fin n → Θ} (hinj : Function.Injective support) {α : ℝ} (hα_pos : 0 < α)
    (hLip : ∀ (c' : Fin m → ℝ) (h1 h2 zHat : Fin n → ℝ), (∀ i, 0 ≤ c' i) →
      (∀ j, 0 ≤ h1 j) → (∀ j, 0 ≤ h2 j) →
      LinearProgramming.boxMaxOptimal (lpMatrix aFn support) (lpReward rFn support) c' h2 zHat →
      ∃ zStar : Fin n → ℝ,
        LinearProgramming.boxMaxOptimal (lpMatrix aFn support) (lpReward rFn support) c' h1 zStar ∧
        ∀ j, |zStar j - zHat j| ≤
          α * ((Finset.univ.sup fun j' ↦ ‖h1 j' - h2 j'‖₊ : ℝ≥0) : ℝ))
    (P Phat : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    [∀ t, IsProbabilityMeasure (Phat t)] {pMin WT : ℝ}
    (hfs : FiniteSupportAssumption support P pMin)
    (hPhat : ∀ t : Fin T, (Phat t) (Set.range support)ᶜ = 0) (hWT : 0 ≤ WT)
    (hwbdb : wbdb P Phat ≤ WT) {c : Fin m → ℝ} (hc : ∀ i, 0 ≤ c i) (t : Fin T) {j₀ : Fin n}
    (hearly : 4 * (α + 3 / 2) / minSupportSep support * WT + 4 * (2 + α) ≤
      expSuffixCount support P t.1 j₀) {H : Fin T → Θ} (hHt : H t = support j₀)
    (hgood : ∀ j : Fin n,
      |suffixCount support (t.1 + 1) H j - expSuffixCount support P (t.1 + 1) j| <
        expSuffixCount support P t.1 j₀ / (4 * (1 + α))) :
    resolveStepLoss rFn aFn support Phat c t H = 0 := by
  classical
  obtain ⟨_, _, hP_supp, _⟩ := finiteSupportAssumption_iff.mp hfs
  let S : ℝ := expSuffixCount support P t.1 j₀
  let β₂ : ℝ := 1 / minSupportSep support
  let ε : ℝ := S / (4 * (1 + α))
  have hβ₂_pos : 0 < β₂ := one_div_pos.mpr (minSupportSep_pos hinj)
  have hbw : 0 ≤ β₂ * WT := mul_nonneg hβ₂_pos.le hWT
  have hS_ineq : 4 * (α * (β₂ * WT)) + 6 * (β₂ * WT) + 8 + 4 * α ≤ S := by
    linarith [hearly, show 4 * (α + 3 / 2) / minSupportSep support * WT + 4 * (2 + α) =
      4 * (α * (β₂ * WT)) + 6 * (β₂ * WT) + 8 + 4 * α by dsimp only [β₂]; ring]
  have hε_nn : 0 ≤ ε := div_nonneg (expSuffixCount_nonneg support P t.1 j₀) (by positivity)
  let σ : Fin T → Option (Fin n) := fun s ↦ typeOf support (H s)
  let ct : Fin m → ℝ := resolveCap rFn aFn support Phat c σ t.1
  have hct_nonneg : ∀ i, 0 ≤ ct i := resolveCap_nonneg rFn aFn support Phat hc σ t.1
  have hσt : σ t = some j₀ := by simp [σ, hHt, typeOf_support hinj j₀]
  let zHat : Fin n → ℝ := fluidLPArgmax rFn aFn support Phat t.1 ct
  have hzHat_opt := fluidLPArgmax_optimal rFn aFn support Phat t.1 hct_nonneg
  obtain ⟨zStar, hzStar_opt, hzStar_dist⟩ := hLip ct (suffixCount support t.1 H)
    (expSuffixCount support Phat t.1) zHat hct_nonneg (suffixCount_nonneg support t.1 H)
    (expSuffixCount_nonneg support Phat t.1) hzHat_opt
  have hstep_cnt := suffixCount_step hinj t H hHt
  have hdiffP_j (j : Fin n) :
      |suffixCount support t.1 H j - expSuffixCount support P t.1 j| ≤ ε + 1 := by
    have hΔH : suffixCount support t.1 H j - suffixCount support (t.1 + 1) H j ∈ Icc (0 : ℝ) 1 := by
      rw [hstep_cnt]; rcases eq_or_ne j j₀ with rfl | hj
      · simp
      · simp [Function.update_of_ne hj]
    have hΔP : expSuffixCount support P t.1 j - expSuffixCount support P (t.1 + 1) j ∈
        Icc (0 : ℝ) 1 := by
      rw [expSuffixCount_step, add_sub_cancel_right]
      exact ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
    have hgd := abs_lt.mp (hgood j)
    exact abs_le.mpr ⟨by linarith [hgd.1, hΔH.1, hΔP.2], by linarith [hgd.2, hΔH.2, hΔP.1]⟩
  have hwb (j : Fin n) : |expSuffixCount support P t.1 j - expSuffixCount support Phat t.1 j| ≤
      β₂ * WT :=
    (abs_expSuffixCount_sub_le_wbdb h hinj P Phat hP_supp hPhat t.1 j).trans
      (mul_le_mul_of_nonneg_left hwbdb hβ₂_pos.le)
  have hsup_le : ((Finset.univ.sup fun j' : Fin n ↦
      ‖suffixCount support t.1 H j' - expSuffixCount support Phat t.1 j'‖₊ : ℝ≥0) : ℝ) ≤
      ε + 1 + β₂ * WT := by
    rw [← NNReal.coe_mk (ε + 1 + β₂ * WT) (by linarith), NNReal.coe_le_coe]
    refine Finset.sup_le fun j _ ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_mk]
    linarith [abs_sub_le (suffixCount support t.1 H j) (expSuffixCount support P t.1 j)
      (expSuffixCount support Phat t.1 j), hdiffP_j j, hwb j]
  have hz_close : |zStar j₀ - zHat j₀| ≤ α * ε + α + α * (β₂ * WT) :=
    (hzStar_dist j₀).trans ((mul_le_mul_of_nonneg_left hsup_le hα_pos.le).trans_eq (by ring))
  have hwb0 := abs_le.mp (hwb j₀)
  have h1α_ε : ε + α * ε = S / 4 := by
    dsimp only [ε]; field_simp [(show (0 : ℝ) < 1 + α by linarith).ne']
  have hαbw : 0 ≤ α * (β₂ * WT) := mul_nonneg hα_pos.le hbw
  have hcap_next : resolveCap rFn aFn support Phat c σ (t.1 + 1) = fun i ↦
      ct i - aFn (support j₀) i * resolveStepAction rFn aFn support Phat t.1 ct (some j₀) := by
    ext i; simp only [resolveCap, t.2, ↓reduceDIte, hσt, ct]
  have hact_eq : lpF rFn (resolveAct rFn aFn support Phat c H t) (H t) =
      lpReward rFn support j₀ * resolveStepAction rFn aFn support Phat t.1 ct (some j₀) := by
    rw [lpF_def, resolveAct_def, hHt, lpReward_apply]; simp only [σ, typeOf_support hinj j₀, ct]
  rw [resolveStepLoss_def, suffixHindsightVal_def, suffixHindsightVal_def, hcap_next, hact_eq]
  rw [hstep_cnt] at hzStar_opt ⊢
  by_cases hbranch : (1 / 2 : ℝ) * expSuffixCount support Phat t.1 j₀ ≤ zHat j₀
  · have hzHat_ge1 : 1 ≤ zHat j₀ := by linarith [hwb0.2, hS_ineq, hbw, hα_pos.le, hαbw]
    have hcap_j0 (i : Fin m) : aFn (support j₀) i ≤ ct i :=
      ((Finset.single_le_sum (fun j _ ↦ mul_nonneg (h.lpMatrix_nonneg support i j)
        (hzHat_opt.1.nonneg j)) (Finset.mem_univ j₀)).trans' (by
        simpa [lpMatrix_apply] using mul_le_mul_of_nonneg_left hzHat_ge1
          (h.aFn_nonneg (support j₀) i))).trans (hzHat_opt.1.mulVec_le i)
    have hact1 : resolveStepAction rFn aFn support Phat t.1 ct (some j₀) = 1 := by
      dsimp only [resolveStepAction]
      exact ite_eq_left_iff.mpr fun hc0 ↦ absurd ⟨hcap_j0, hbranch⟩ hc0
    have hid := (boxMaxVal_eq_add_of_ge_one (h.lpMatrix_nonneg support) (lpReward rFn support)
      (suffixCount_nonneg support (t.1 + 1) H) j₀ hzStar_opt (by linarith [(abs_le.mp hz_close).1,
        hwb0.2, h1α_ε, hε_nn, hS_ineq, hbw, hα_pos.le, hαbw])).2
    rw [hact1, mul_one]; simp only [mul_one, lpMatrix_apply] at hid ⊢; linarith
  · have hact0 : resolveStepAction rFn aFn support Phat t.1 ct (some j₀) = 0 := by
      dsimp only [resolveStepAction]; exact ite_eq_right_iff.mpr fun hc0 ↦ absurd hc0.2 hbranch
    have hsub_ge1 : 1 ≤ Function.update (suffixCount support (t.1 + 1) H) j₀
        (suffixCount support (t.1 + 1) H j₀ + 1) j₀ - zStar j₀ := by
      rw [← congrFun hstep_cnt j₀]
      linarith [(abs_le.mp (hdiffP_j j₀)).1, (abs_le.mp hz_close).2, hwb0.1,
        not_le.mp hbranch, h1α_ε, hS_ineq, hbw, hα_pos.le, hαbw]
    have hid := boxMaxVal_eq_of_sub_ge_one (lpReward rFn support) hct_nonneg
      (suffixCount_nonneg support (t.1 + 1) H) j₀ hzStar_opt hsub_ge1
    rw [hact0, mul_zero, sub_zero]; simp only [mul_zero, sub_zero]; linarith

/-- Finite-support data-driven ambiguity set: distribution profiles `P ∈ \Xi_P(W_T)` satisfying
Assumption 2 (`\ref{assump:finitesupport}`) on `support` with minimum probability `pMin`. -/
def ambiguitySetPriorFiniteSupport {n T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ]
    (support : Fin n → Θ) (Phat : Fin T → Measure Θ) (pMin WT : ℝ) :
    Set (Fin T → Measure Θ) :=
  {P | P ∈ ambiguitySetPrior Phat WT ∧ FiniteSupportAssumption support P pMin}

@[simp]
lemma mem_ambiguitySetPriorFiniteSupport_iff {n T : ℕ} {Θ : Type*}
    [MetricSpace Θ] [MeasurableSpace Θ]
    {support : Fin n → Θ} {Phat P : Fin T → Measure Θ} {pMin WT : ℝ} :
    P ∈ ambiguitySetPriorFiniteSupport support Phat pMin WT ↔
      P ∈ ambiguitySetPrior Phat WT ∧ FiniteSupportAssumption support P pMin := by rfl

/-- **Theorem `\ref{thm:finitesupport}` (explicit non-asymptotic bound)**: for the online LP
under Assumption 1 (`AssumptionOne`) and Assumption 2 (`FiniteSupportAssumption`), there exists a
constant `α > 0` depending only on `(support, rFn, aFn)` (from Mangasarian–Shiau sensitivity) such
that for every horizon `T`, nonnegative capacity `c`, true profile `P ∈ \Xi_P(W_T)`, and prior
estimate `Phat` supported on `Set.range support`, Algorithm 3 (`resolvePolicy`) achieves the
horizon-independent regret bound linear in `1 / pMin`:
`Reg_T(P, π_Resolve) ≤ ((1 + q m) / p_min) * (16 n^2 (1 + α)^2 + 4 (α + 3/2) / δ_min * W_T`
`+ 4 (2 + α))`. -/
theorem thm_finitesupport {m n : ℕ} {Θ : Type*}
    [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {rFn : Θ → ℝ} {aFn : Θ → Fin m → ℝ} {q : ℝ}
    (h : AssumptionOne lpX (lpF rFn) (lpG aFn) q)
    (support : Fin n → Θ) :
    ∃ α > 0, ∀ (T : ℕ) (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i)
      (P Phat : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
      [∀ t, IsProbabilityMeasure (Phat t)] (pMin WT : ℝ),
      FiniteSupportAssumption support P pMin →
      (∀ t : Fin T, (Phat t) (Set.range support)ᶜ = 0) →
      0 ≤ WT →
      P ∈ ambiguitySetPrior Phat WT →
      expectedRegret lpX (lpF rFn) (lpG aFn) c P
          (resolvePolicy rFn aFn support Phat c hc) ≤
        (1 + q * (m : ℝ)) / pMin *
          (16 * (n : ℝ) ^ 2 * (1 + α) ^ 2 +
            4 * (α + 3 / 2) / minSupportSep support * WT + 4 * (2 + α)) := by
  classical
  obtain ⟨α, hα_pos, hLip⟩ := LinearProgramming.exists_boxMax_rhs_lipschitz_solution
    (h.lpMatrix_nonneg support) (lpReward rFn support)
  refine ⟨α, hα_pos, fun T c hc P Phat _ _ pMin WT hfs hPhat hWT hmem ↦ ?_⟩
  obtain ⟨hinj, hpMin_pos, hP_supp, _⟩ := finiteSupportAssumption_iff.mp hfs
  have hwbdb : wbdb P Phat ≤ WT := (mem_ambiguitySetPrior_iff.mp hmem).2
  have hqm_pos : 0 < 1 + q * (m : ℝ) := by
    have : 0 ≤ q * (m : ℝ) := mul_nonneg h.q_pos.le (Nat.cast_nonneg m); linarith
  have hδ_pos : 0 < minSupportSep support := minSupportSep_pos hinj
  rcases Nat.eq_zero_or_pos T with rfl | hT_pos
  · rw [expectedRegret_resolvePolicy_eq_sum h hinj P Phat hP_supp hc]
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have : 0 ≤ 1 + q * (m : ℝ) := hqm_pos.le; positivity
  · let K₀ : ℝ := 4 * (α + 3 / 2) / minSupportSep support * WT + 4 * (2 + α)
    have hK₀_gt : 8 < K₀ := by
      dsimp only [K₀]; linarith [show 0 ≤
        4 * (α + 3 / 2) / minSupportSep support * WT by positivity]
    have hK₀_nn : 0 ≤ K₀ := by linarith
    let β₃ : ℝ := pMin / (8 * (1 + α) ^ 2)
    have hβ₃_pos : 0 < β₃ := by dsimp only [β₃]; positivity
    let bad : Fin T → Fin n → Set (Fin T → Θ) := fun t j₀ ↦
      {H | ∃ j' : Fin n, expSuffixCount support P t.1 j₀ / (4 * (1 + α)) ≤
        |suffixCount support (t.1 + 1) H j' - expSuffixCount support P (t.1 + 1) j'|}
    let ev : Fin T → Fin n → Set (Fin T → Θ) := fun t j₀ ↦
      if K₀ ≤ expSuffixCount support P t.1 j₀ then
        {H : Fin T → Θ | H t = support j₀} ∩ bad t j₀
      else {H : Fin T → Θ | H t = support j₀}
    have hmeas_ev (t : Fin T) (j₀ : Fin n) : MeasurableSet (ev t j₀) := by
      have heq : MeasurableSet ({H : Fin T → Θ | H t = support j₀}) :=
        (measurable_pi_apply t) isClosed_singleton.measurableSet
      dsimp only [ev]; split_ifs
      exacts [heq.inter (measurableSet_badSuffix support P t j₀ α), heq]
    have hstep_le (t : Fin T) :
        ∫ H, resolveStepLoss rFn aFn support Phat c t H ∂(Measure.pi P) ≤
          (1 + q * (m : ℝ)) * ∑ j₀ : Fin n, (Measure.pi P).real (ev t j₀) := by
      let rhs : (Fin T → Θ) → ℝ := fun H ↦
        (1 + q * (m : ℝ)) * ∑ j₀ : Fin n, Set.indicator (ev t j₀) (fun _ ↦ (1 : ℝ)) H
      have hint_ind (j₀ : Fin n) :
          Integrable (fun H ↦ Set.indicator (ev t j₀) (fun _ ↦ (1 : ℝ)) H) (Measure.pi P) :=
        (integrable_const (1 : ℝ)).indicator (hmeas_ev t j₀)
      have hae : ∀ᵐ H ∂(Measure.pi P), resolveStepLoss rFn aFn support Phat c t H ≤ rhs H := by
        filter_upwards [ae_forall_mem_range_support hP_supp] with H hH
        rcases hH t with ⟨j₁, hj₁⟩
        have hsum1 (hm : H ∈ ev t j₁) :
            1 ≤ ∑ j₀ : Fin n, Set.indicator (ev t j₀) (fun _ ↦ (1 : ℝ)) H := by
          simpa [Set.indicator_of_mem hm] using Finset.single_le_sum
            (f := fun j₀ : Fin n ↦ Set.indicator (ev t j₀) (fun _ ↦ (1 : ℝ)) H)
            (fun j₀ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (Finset.mem_univ j₁)
        by_cases hgood : K₀ ≤ expSuffixCount support P t.1 j₁ ∧ H ∉ bad t j₁
        · exact (resolveStepLoss_eq_zero_of_good h hinj hα_pos hLip P Phat hfs hPhat hWT hwbdb
            hc t hgood.1 hj₁.symm (fun j' ↦ not_le.mp fun hge ↦ hgood.2 ⟨j', hge⟩)).trans_le
            (mul_nonneg hqm_pos.le (Finset.sum_nonneg fun _ _ ↦
              Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
        · have hev : H ∈ ev t j₁ := by
            dsimp only [ev]; split_ifs with hK
            · exact ⟨hj₁.symm, not_not.mp fun hn ↦ hgood ⟨hK, hn⟩⟩
            · exact hj₁.symm
          exact (resolveStepLoss_le_one_add_q_mul_m h hinj Phat hc t hH).trans
            (by dsimp only [rhs]; nlinarith [hsum1 hev])
      calc ∫ H, resolveStepLoss rFn aFn support Phat c t H ∂(Measure.pi P)
          ≤ ∫ H, rhs H ∂(Measure.pi P) := integral_mono_ae
            (integrable_resolveStepLoss h hinj P Phat hc t)
            ((integrable_finsetSum _ fun j₀ _ ↦ hint_ind j₀).const_mul _) hae
        _ = (1 + q * (m : ℝ)) * ∑ j₀ : Fin n, (Measure.pi P).real (ev t j₀) := by
            dsimp only [rhs]; rw [integral_const_mul, integral_finsetSum _ fun j₀ _ ↦ hint_ind j₀]
            congr 1; exact Finset.sum_congr rfl fun j₀ _ ↦ integral_indicator_one (hmeas_ev t j₀)
    have hj_bound (j₀ : Fin n) :
        ∑ t : Fin T, (Measure.pi P).real (ev t j₀) ≤ 16 * (n : ℝ) * (1 + α) ^ 2 / pMin + K₀ := by
      let early := Finset.univ.filter fun t : Fin T ↦ K₀ ≤ expSuffixCount support P t.1 j₀
      let late := Finset.univ.filter fun t : Fin T ↦ ¬ (K₀ ≤ expSuffixCount support P t.1 j₀)
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun t : Fin T ↦ K₀ ≤ expSuffixCount support P t.1 j₀)]
      have hearly_j : ∑ t ∈ early, (Measure.pi P).real (ev t j₀) ≤
          16 * (n : ℝ) * (1 + α) ^ 2 / pMin := by
        have htele := sum_sub_mul_exp_neg_le (S := fun k ↦ expSuffixCount support P k j₀)
          (T := T) hβ₃_pos
        rw [expSuffixCount_T_eq_zero, mul_zero, Real.exp_zero] at htele
        have hsum_early : ∑ t ∈ early, (Measure.pi P).real (ev t j₀) ≤
            2 * (n : ℝ) * ∑ t ∈ early, (expSuffixCount support P t.1 j₀ -
              expSuffixCount support P (t.1 + 1) j₀) *
              Real.exp (-β₃ * expSuffixCount support P t.1 j₀) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
          rw [show ev t j₀ = {H : Fin T → Θ | H t = support j₀} ∩ bad t j₀ by
            simp [ev, (Finset.mem_filter.mp ht).2]]
          exact badSuffix_inter_measureReal_le hfs hα_pos t j₀
            (hK₀_gt.trans_le (Finset.mem_filter.mp ht).2)
        have hsum_univ : ∑ t ∈ early, (expSuffixCount support P t.1 j₀ -
              expSuffixCount support P (t.1 + 1) j₀) *
              Real.exp (-β₃ * expSuffixCount support P t.1 j₀) ≤ 1 / β₃ := by
          refine (Finset.sum_le_univ_sum_of_nonneg fun t ↦ ?_).trans (htele.trans
            (div_le_div_of_nonneg_right
              (by linarith [Real.exp_pos (-β₃ * expSuffixCount support P 0 j₀)]) hβ₃_pos.le))
          rw [expSuffixCount_step, add_sub_cancel_right]
          exact mul_nonneg measureReal_nonneg (Real.exp_pos _).le
        exact (hsum_early.trans (mul_le_mul_of_nonneg_left hsum_univ (by positivity))).trans_eq
          (by dsimp only [β₃]; field_simp [hpMin_pos.ne']; ring)
      have hlate_j : ∑ t ∈ late, (Measure.pi P).real (ev t j₀) ≤ K₀ := by
        have hterm (t : Fin T) (ht : t ∈ late) : (Measure.pi P).real (ev t j₀) =
            expSuffixCount support P t.1 j₀ - expSuffixCount support P (t.1 + 1) j₀ := by
          have hm : (Measure.pi P) ((fun H ↦ H t) ⁻¹' {support j₀}) = P t {support j₀} :=
            (measurePreserving_eval P t).measure_preimage
              isClosed_singleton.measurableSet.nullMeasurableSet
          rw [show ev t j₀ = (fun H ↦ H t) ⁻¹' {support j₀} by
              ext H; simp [ev, (Finset.mem_filter.mp ht).2],
            show (Measure.pi P).real ((fun H ↦ H t) ⁻¹' {support j₀}) =
              (P t).real {support j₀} by simp [Measure.real, hm], expSuffixCount_step]; ring
        rw [Finset.sum_congr rfl hterm, show late = Finset.univ.filter fun t : Fin T ↦
            expSuffixCount support P t.1 j₀ < K₀ by ext t; simp [late, not_le]]
        exact sum_late_sub_le (S := fun k ↦ expSuffixCount support P k j₀) hK₀_nn
          (expSuffixCount_T_eq_zero support P j₀) fun _ _ hkl ↦ by
          rw [expSuffixCount_def, expSuffixCount_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun τ hτ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hkl.trans (Finset.mem_filter.mp hτ).2⟩)
            fun _ _ _ ↦ measureReal_nonneg
      linarith
    have hn_le : (n : ℝ) ≤ 1 / pMin :=
      (le_div_iff₀ hpMin_pos).mpr (card_support_mul_pMin_le_one hfs hT_pos)
    rw [expectedRegret_resolvePolicy_eq_sum h hinj P Phat hP_supp hc]
    calc ∑ t : Fin T, ∫ H, resolveStepLoss rFn aFn support Phat c t H ∂(Measure.pi P)
        ≤ (1 + q * (m : ℝ)) * ∑ j₀ : Fin n, ∑ t : Fin T, (Measure.pi P).real (ev t j₀) := by
          rw [Finset.sum_comm, Finset.mul_sum]; exact Finset.sum_le_sum fun t _ ↦ hstep_le t
      _ ≤ (1 + q * (m : ℝ)) * ((n : ℝ) * (16 * (n : ℝ) * (1 + α) ^ 2 / pMin + K₀)) :=
          mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun j₀ _ ↦ hj_bound j₀).trans_eq (by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
            hqm_pos.le
      _ ≤ (1 + q * (m : ℝ)) * (16 * (n : ℝ) ^ 2 * (1 + α) ^ 2 / pMin + (1 / pMin) * K₀) :=
          mul_le_mul_of_nonneg_left ((show (n : ℝ) * (16 * (n : ℝ) * (1 + α) ^ 2 / pMin + K₀) =
            16 * (n : ℝ) ^ 2 * (1 + α) ^ 2 / pMin + (n : ℝ) * K₀ by ring).trans_le
            (add_le_add le_rfl (mul_le_mul_of_nonneg_right hn_le hK₀_nn))) hqm_pos.le
      _ = (1 + q * (m : ℝ)) / pMin * (16 * (n : ℝ) ^ 2 * (1 + α) ^ 2 +
            4 * (α + 3 / 2) / minSupportSep support * WT + 4 * (2 + α)) := by dsimp only [K₀]; ring

/-- **Corollary of Theorem `\ref{thm:finitesupport}`**: for fixed finite-support LP parameters
`(support, rFn, aFn)`, the worst-case regret of Algorithm 3 (`resolvePolicy`) over
`ambiguitySetPriorFiniteSupport support Phat pMin WT` is bounded by `C * ((1 / pMin) * (1 + WT))`
uniformly in the horizon `T`, initial capacity `c ≥ 0`, prior estimate `Phat`, minimum probability
`pMin > 0`, and deviation budget `WT ≥ 0`. -/
theorem thm_finitesupport_O_one_add_W {m n : ℕ} {Θ : Type*}
    [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {rFn : Θ → ℝ} {aFn : Θ → Fin m → ℝ} {q : ℝ}
    (h : AssumptionOne lpX (lpF rFn) (lpG aFn) q) (support : Fin n → Θ) :
    ∃ C > 0, ∀ (T : ℕ) (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i)
      (Phat : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (Phat t)] (pMin WT : ℝ),
      0 < pMin → (∀ t : Fin T, (Phat t) (Set.range support)ᶜ = 0) → 0 ≤ WT →
      worstCaseRegret lpX (lpF rFn) (lpG aFn) c
          (ambiguitySetPriorFiniteSupport support Phat pMin WT)
          (resolvePolicy rFn aFn support Phat c hc) ≤ C * ((1 / pMin) * (1 + WT)) := by
  classical
  obtain ⟨α, hα_pos, hbound⟩ := thm_finitesupport h support
  let C₁ : ℝ := (1 + q * (m : ℝ)) * (16 * (n : ℝ) ^ 2 * (1 + α) ^ 2 + 4 * (2 + α))
  let C₂ : ℝ := if Function.Injective support then
    (1 + q * (m : ℝ)) * (4 * (α + 3 / 2) / minSupportSep support) else 0
  let C : ℝ := max C₁ C₂
  have hC₁_pos : 0 < C₁ := mul_pos
    (by linarith [mul_nonneg h.q_pos.le (Nat.cast_nonneg m)]) (by positivity)
  refine ⟨C, lt_of_lt_of_le hC₁_pos (le_max_left _ _),
    fun T c hc Phat _ pMin WT hpMin hPhat hWT ↦ ?_⟩
  by_cases hne : (ambiguitySetPriorFiniteSupport support Phat pMin WT).Nonempty
  · refine worstCaseRegret_le hne fun P hP ↦ ?_
    have : ∀ t, IsProbabilityMeasure (P t) := (mem_ambiguitySetPrior_iff.mp hP.1).1
    have hinj : Function.Injective support := (finiteSupportAssumption_iff.mp hP.2).1
    have hsplit : (1 + q * (m : ℝ)) / pMin * (16 * (n : ℝ) ^ 2 * (1 + α) ^ 2 +
        4 * (α + 3 / 2) / minSupportSep support * WT + 4 * (2 + α)) =
        (1 / pMin) * (C₁ + C₂ * WT) := by simp only [C₁, C₂, hinj, ↓reduceIte]; ring
    have hsum : C₁ + C₂ * WT ≤ C * (1 + WT) := by
      linarith [le_max_left C₁ C₂, mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hWT]
    exact ((hbound T c hc P Phat pMin WT hP.2 hPhat hWT hP.1).trans_eq hsplit).trans
      ((mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr hpMin.le)).trans_eq (by ring))
  · rw [worstCaseRegret_def, Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty]
    positivity

end Papers.arxiv_2012_06961
