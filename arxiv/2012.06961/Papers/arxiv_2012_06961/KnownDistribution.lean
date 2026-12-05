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

public import Papers.arxiv_2012_06961.SubdiffAllocation

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Known Non-Stationary Distributions: Algorithm 1 (`IGD(γ)`), Lemma `newupperlemma`,
# and Theorem `newnonstationtheorem`

Formalizes the Informative Gradient Descent meta-algorithm `IGD(γ)` (Algorithm `\ref{alg:SOA}`),
proves its measurability, causality, feasibility, dual-price boundedness (Lemma
`\ref{newupperlemma}`), general pointwise and expected dual-regret decomposition bounds (reused in
the prior-estimate and uninformative settings), and proves the `O(√T)` regret upper bound of
Theorem `\ref{newnonstationtheorem}` for `arXiv:2012.06961`.

## Main declarations

* Re-exports `IsOptimalAllocation`, `exists_optimalAllocation`,
  `exists_dualL_minimizer_and_optimalAllocation`, `isOptimalAllocation_of_argmax_kkt`,
  `isOptimalAllocation_of_argmax_differentiableAt`, and `prop_uppernew2` from
  `Papers.arxiv_2012_06961.SubdiffAllocation`.
* Algorithm 1 (`IGD(γ)`): `igdStep`, `igdState`, `igdPrice`, `igdRemCap`, `igdVirtualAction`,
  `igdAction`, `igdPolicyWithSel`, `canonicalArgmaxSel`, and `igdPolicy`.
* Structural & measurability properties: `igdPrice_nonneg`, `igdRemCap_nonneg`,
  `igdAction_offlineFeasible`, `igdPrice_depends_only_on_past`, `igdPrice_update_self`,
  `igdAction_causal`, `measurable_igdPrice`, `measurable_igdRemCap`, `measurable_igdVirtualAction`,
  and `measurable_igdAction`.
* Lemma `\ref{newupperlemma}`: `igd_price_bound` and `norm_igdPrice_le`.
* Pointwise & expected IGD bounds: `igd_virtual_sub_actual_reward_le`, `igd_telescoping_coord_le`,
  `igd_telescoping_sum_le`, `igd_cum_consumption_sub_cap_le`, `integral_dualLQ_igdPrice_eq`, and
  `igd_expected_sub_dualLt_le`.
* Theorem `\ref{newnonstationtheorem}`: `expectedRegret_igdPolicy_le_of_isOptimalAllocation`,
  `thm_newnonstationtheorem`, and `thm_newnonstationtheorem_O_sqrt`.

## Source correspondence

Formalizes Section 3 (, Algorithm `\ref{alg:SOA}`, Lemma
`\ref{newupperlemma}`, Theorem `\ref{newnonstationtheorem}`) and Appendix A (proofs of Lemma
`\ref{newupperlemma}` and Theorem `\ref{newnonstationtheorem}`) of `arXiv:2012.06961`.

## Formalization Notes

Both Lemma `\ref{newupperlemma}` (`igd_price_bound`) and the virtual-vs-actual reward comparison in
Theorem `\ref{newnonstationtheorem}` (`igd_virtual_sub_actual_reward_le`) rely on `f(0; θ) ≥ 0`
(`ZeroActionNonneg f`), omitted from Assumption 1 in `arXiv:2012.06961`.
The optimal budget allocation `γ` is supplied via `exists_optimalAllocation` (repairing Erratum 2
when `L` is non-differentiable at `p*`).
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2012_06961

/-! ### 1. Algorithm 1 (`IGD(γ)`): Trajectory State, Actions, Causality, and Measurability -/

/-- One step of the Informative Gradient Descent (`IGD(γ)`) state transition updating `(p, c_rem)`
upon observing `θ`, with step size `η` and per-period target budget vector `γt`. -/
noncomputable def igdStep {k m : ℕ} {Θ : Type*}
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ)
    (xSel : (Fin m → ℝ) → Θ → Fin k → ℝ)
    (η : ℝ) (γt : Fin m → ℝ)
    (st : (Fin m → ℝ) × (Fin m → ℝ)) (θ : Θ) : (Fin m → ℝ) × (Fin m → ℝ) := by
  classical
  let xTilde := xSel st.1 θ
  let xAct := if ∀ i : Fin m, g xTilde θ i ≤ st.2 i then xTilde else 0
  let pNext := fun i : Fin m ↦ max (st.1 i + η * (g xTilde θ i - γt i)) 0
  let cNext := fun i : Fin m ↦ st.2 i - g xAct θ i
  exact (pNext, cNext)

/-- State `(p_n, c_n)` of `IGD(γ)` (Algorithm 1) before 0-indexed period `n` (`n = 0` yields
`(0, c)`, `n = T` yields the post-horizon state `(p_T, c_T)`). -/
noncomputable def igdState {k m T : ℕ} {Θ : Type*}
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (c : Fin m → ℝ)
    (γ : Fin T → Fin m → ℝ) (xSel : (Fin m → ℝ) → Θ → Fin k → ℝ) :
    ℕ → (Fin T → Θ) → (Fin m → ℝ) × (Fin m → ℝ)
  | 0, _ => (0, c)
  | n + 1, H =>
    if hn : n < T then
      igdStep g xSel (1 / Real.sqrt (T : ℝ)) (γ ⟨n, hn⟩) (igdState g c γ xSel n H) (H ⟨n, hn⟩)
    else
      igdState g c γ xSel n H

/-- Dual price vector `p_n` maintained by `IGD(γ)` before period `n` (0-indexed; `n = T` is the
post-horizon price `p_{T+1}` in 1-indexed paper notation). -/
noncomputable def igdPrice {k m T : ℕ} {Θ : Type*}
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (c : Fin m → ℝ)
    (γ : Fin T → Fin m → ℝ) (xSel : (Fin m → ℝ) → Θ → Fin k → ℝ)
    (n : ℕ) (H : Fin T → Θ) : Fin m → ℝ :=
  (igdState g c γ xSel n H).1

lemma igdPrice_def {k m T : ℕ} {Θ : Type*}
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (c : Fin m → ℝ)
    (γ : Fin T → Fin m → ℝ) (xSel : (Fin m → ℝ) → Θ → Fin k → ℝ)
    (n : ℕ) (H : Fin T → Θ) :
    igdPrice g c γ xSel n H = (igdState g c γ xSel n H).1 := by rfl

/-- Remaining resource capacity vector `c_n` maintained by `IGD(γ)` before period `n`. -/
noncomputable def igdRemCap {k m T : ℕ} {Θ : Type*}
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (c : Fin m → ℝ)
    (γ : Fin T → Fin m → ℝ) (xSel : (Fin m → ℝ) → Θ → Fin k → ℝ)
    (n : ℕ) (H : Fin T → Θ) : Fin m → ℝ :=
  (igdState g c γ xSel n H).2

lemma igdRemCap_def {k m T : ℕ} {Θ : Type*}
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (c : Fin m → ℝ)
    (γ : Fin T → Fin m → ℝ) (xSel : (Fin m → ℝ) → Θ → Fin k → ℝ)
    (n : ℕ) (H : Fin T → Θ) :
    igdRemCap g c γ xSel n H = (igdState g c γ xSel n H).2 := by rfl

/-- Virtual action `\tilde{x}_t` chosen by `IGD(γ)` at period `t` before checking remaining
capacity. -/
noncomputable def igdVirtualAction {k m T : ℕ} {Θ : Type*}
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (c : Fin m → ℝ)
    (γ : Fin T → Fin m → ℝ) (xSel : (Fin m → ℝ) → Θ → Fin k → ℝ)
    (H : Fin T → Θ) (t : Fin T) : Fin k → ℝ :=
  xSel (igdPrice g c γ xSel t.1 H) (H t)

lemma igdVirtualAction_def {k m T : ℕ} {Θ : Type*}
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (c : Fin m → ℝ)
    (γ : Fin T → Fin m → ℝ) (xSel : (Fin m → ℝ) → Θ → Fin k → ℝ)
    (H : Fin T → Θ) (t : Fin T) :
    igdVirtualAction g c γ xSel H t = xSel (igdPrice g c γ xSel t.1 H) (H t) := by rfl

/-- Executed feasible action `x_t` of `IGD(γ)` at period `t`: equals `\tilde{x}_t` if remaining
capacity permits `g(\tilde{x}_t; θ_t)`, and `0` otherwise. -/
noncomputable def igdAction {k m T : ℕ} {Θ : Type*}
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (c : Fin m → ℝ)
    (γ : Fin T → Fin m → ℝ) (xSel : (Fin m → ℝ) → Θ → Fin k → ℝ)
    (H : Fin T → Θ) (t : Fin T) : Fin k → ℝ := by
  classical
  exact if ∀ i : Fin m, g (igdVirtualAction g c γ xSel H t) (H t) i ≤
      igdRemCap g c γ xSel t.1 H i then
    igdVirtualAction g c γ xSel H t
  else 0

section IGDBasic

variable {k m T : ℕ} {Θ : Type*}
  {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {c : Fin m → ℝ}
  {γ : Fin T → Fin m → ℝ} {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}

@[simp]
lemma igdPrice_zero (H : Fin T → Θ) : igdPrice g c γ xSel 0 H = 0 := by rfl

@[simp]
lemma igdRemCap_zero (H : Fin T → Θ) : igdRemCap g c γ xSel 0 H = c := by rfl

lemma igdPrice_succ_lt {n : ℕ} (hn : n < T) (H : Fin T → Θ) (i : Fin m) :
    igdPrice g c γ xSel (n + 1) H i =
      max (igdPrice g c γ xSel n H i + (1 / Real.sqrt (T : ℝ)) *
        (g (igdVirtualAction g c γ xSel H ⟨n, hn⟩) (H ⟨n, hn⟩) i - γ ⟨n, hn⟩ i)) 0 := by
  simp only [igdPrice, igdState, hn, ↓reduceDIte, igdStep, igdVirtualAction]

lemma igdPrice_succ_fin (t : Fin T) (H : Fin T → Θ) (i : Fin m) :
    igdPrice g c γ xSel (t.1 + 1) H i =
      max (igdPrice g c γ xSel t.1 H i + (1 / Real.sqrt (T : ℝ)) *
        (g (igdVirtualAction g c γ xSel H t) (H t) i - γ t i)) 0 :=
  igdPrice_succ_lt t.2 H i

lemma igdPrice_succ_ge {n : ℕ} (hn : ¬ n < T) (H : Fin T → Θ) :
    igdPrice g c γ xSel (n + 1) H = igdPrice g c γ xSel n H := by
  simp only [igdPrice, igdState, hn, ↓reduceDIte]

lemma igdRemCap_succ_lt {n : ℕ} (hn : n < T) (H : Fin T → Θ) (i : Fin m) :
    igdRemCap g c γ xSel (n + 1) H i =
      igdRemCap g c γ xSel n H i - g (igdAction g c γ xSel H ⟨n, hn⟩) (H ⟨n, hn⟩) i := by
  classical
  simp only [igdRemCap, igdState, hn, ↓reduceDIte, igdStep, igdAction, igdVirtualAction, igdPrice]
  by_cases hcond : ∀ j : Fin m,
      g (xSel (igdState g c γ xSel n H).1 (H ⟨n, hn⟩)) (H ⟨n, hn⟩) j ≤
        (igdState g c γ xSel n H).2 j <;>
    simp only [hcond]

lemma igdRemCap_succ_fin (t : Fin T) (H : Fin T → Θ) (i : Fin m) :
    igdRemCap g c γ xSel (t.1 + 1) H i =
      igdRemCap g c γ xSel t.1 H i - g (igdAction g c γ xSel H t) (H t) i :=
  igdRemCap_succ_lt t.2 H i

lemma igdRemCap_succ_ge {n : ℕ} (hn : ¬ n < T) (H : Fin T → Θ) :
    igdRemCap g c γ xSel (n + 1) H = igdRemCap g c γ xSel n H := by
  simp only [igdRemCap, igdState, hn, ↓reduceDIte]

/-- Virtual IGD actions always lie in `X` whenever `xSel` maps into `X`. -/
lemma igdVirtualAction_mem_X {X : Set (Fin k → ℝ)} (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (H : Fin T → Θ) (t : Fin T) :
    igdVirtualAction g c γ xSel H t ∈ X :=
  hxSel_mem (igdPrice g c γ xSel t.1 H) (H t)

/-- Every coordinate of the IGD dual price vector is nonnegative at every step. -/
theorem igdPrice_nonneg (n : ℕ) (H : Fin T → Θ) (i : Fin m) :
    0 ≤ igdPrice g c γ xSel n H i := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n < T
    · rw [igdPrice_succ_lt hn]; exact le_max_right _ _
    · rw [igdPrice_succ_ge hn]; exact ih

/-- Remaining capacity stays nonnegative whenever `c ≥ 0` and `g 0 θ i = 0`. -/
theorem igdRemCap_nonneg (hc : ∀ i, 0 ≤ c i) (hg0 : ∀ θ i, g 0 θ i = 0)
    (n : ℕ) (H : Fin T → Θ) (i : Fin m) :
    0 ≤ igdRemCap g c γ xSel n H i := by
  classical
  induction n with
  | zero => exact hc i
  | succ n ih =>
    by_cases hn : n < T
    · rw [igdRemCap_succ_lt hn]
      dsimp only [igdAction]
      split_ifs with hcap
      · linarith [hcap i]
      · rw [hg0]; linarith
    · rw [igdRemCap_succ_ge hn]; exact ih

/-- Remaining capacity before period `n ≤ T` equals initial capacity minus cumulative executed
consumption strictly before period `n`. -/
theorem igdRemCap_eq_sub_sum {n : ℕ} (hn : n ≤ T) (H : Fin T → Θ) (i : Fin m) :
    igdRemCap g c γ xSel n H i =
      c i - ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t.1 < n),
        g (igdAction g c γ xSel H t) (H t) i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn_lt : n < T := Nat.lt_of_succ_le hn
    rw [igdRemCap_succ_lt hn_lt, ih hn_lt.le]
    have hfilt : Finset.univ.filter (fun t : Fin T ↦ t.1 < n + 1) =
        insert ⟨n, hn_lt⟩ (Finset.univ.filter (fun t : Fin T ↦ t.1 < n)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨n, hn_lt⟩ : Fin T) ∉ Finset.univ.filter (fun t : Fin T ↦ t.1 < n) := by
      simp
    rw [hfilt, Finset.sum_insert hnotmem]
    ring

/-- The IGD state at step `n` depends only on coordinates `H s` with `s.1 < n`. -/
theorem igdState_depends_only_on_past (n : ℕ) {H₁ H₂ : Fin T → Θ}
    (hH : ∀ s : Fin T, s.1 < n → H₁ s = H₂ s) :
    igdState g c γ xSel n H₁ = igdState g c γ xSel n H₂ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ih' : igdState g c γ xSel n H₁ = igdState g c γ xSel n H₂ :=
      ih fun s hs ↦ hH s (Nat.lt_succ_of_lt hs)
    by_cases hn : n < T
    · simp only [igdState, hn, ↓reduceDIte]
      rw [ih', hH ⟨n, hn⟩ (Nat.lt_succ_self n)]
    · simp only [igdState, hn, ↓reduceDIte, ih']

/-- The IGD dual price `p_n` depends only on strictly past observations `H s` (`s.1 < n`). -/
theorem igdPrice_depends_only_on_past (n : ℕ) {H₁ H₂ : Fin T → Θ}
    (hH : ∀ s : Fin T, s.1 < n → H₁ s = H₂ s) :
    igdPrice g c γ xSel n H₁ = igdPrice g c γ xSel n H₂ :=
  congrArg Prod.fst (igdState_depends_only_on_past n hH)

/-- The IGD remaining capacity `c_n` depends only on strictly past observations (`s.1 < n`). -/
theorem igdRemCap_depends_only_on_past (n : ℕ) {H₁ H₂ : Fin T → Θ}
    (hH : ∀ s : Fin T, s.1 < n → H₁ s = H₂ s) :
    igdRemCap g c γ xSel n H₁ = igdRemCap g c γ xSel n H₂ :=
  congrArg Prod.snd (igdState_depends_only_on_past n hH)

/-- Updating coordinate `t` of `H` does not change `igdPrice` before period `t`. -/
theorem igdPrice_update_self (t : Fin T) (H : Fin T → Θ) (θ : Θ) :
    igdPrice g c γ xSel t.1 (Function.update H t θ) = igdPrice g c γ xSel t.1 H := by
  classical
  exact igdPrice_depends_only_on_past t.1 fun s hs ↦
    Function.update_of_ne (Fin.ne_of_lt hs) θ H

/-- Executed IGD actions are causal (depend only on `H s` for `s ≤ t`). -/
theorem igdAction_causal (t : Fin T) {H₁ H₂ : Fin T → Θ}
    (hH : ∀ s : Fin T, s ≤ t → H₁ s = H₂ s) :
    igdAction g c γ xSel H₁ t = igdAction g c γ xSel H₂ t := by
  classical
  have hp : igdPrice g c γ xSel t.1 H₁ = igdPrice g c γ xSel t.1 H₂ :=
    igdPrice_depends_only_on_past t.1 fun s hs ↦ hH s (le_of_lt hs)
  have hc_rem : igdRemCap g c γ xSel t.1 H₁ = igdRemCap g c γ xSel t.1 H₂ :=
    igdRemCap_depends_only_on_past t.1 fun s hs ↦ hH s (le_of_lt hs)
  have ht : H₁ t = H₂ t := hH t le_rfl
  simp only [igdAction, igdVirtualAction, hp, hc_rem, ht]
  by_cases hcond : ∀ j : Fin m,
      g (xSel (igdPrice g c γ xSel t.1 H₂) (H₂ t)) (H₂ t) j ≤ igdRemCap g c γ xSel t.1 H₂ j <;>
    simp only [hcond]

end IGDBasic

section IGDPolicyBuild

variable {k m T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  {X : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → Θ → ℝ}
  {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {q : ℝ} {c : Fin m → ℝ}

omit [MeasurableSpace Θ] [BorelSpace Θ] in
/-- Executed IGD actions always lie in `X`. -/
theorem igdAction_mem_X (h : AssumptionOne X f g q) {γ : Fin T → Fin m → ℝ}
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ} (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (H : Fin T → Θ) (t : Fin T) :
    igdAction g c γ xSel H t ∈ X := by
  classical
  dsimp only [igdAction]
  split_ifs
  · exact igdVirtualAction_mem_X hxSel_mem H t
  · exact h.zero_mem_X

omit [MeasurableSpace Θ] [BorelSpace Θ] in
/-- Every realized IGD trajectory is offline feasible whenever `c ≥ 0`. -/
theorem igdAction_offlineFeasible (h : AssumptionOne X f g q) (hc : ∀ i, 0 ≤ c i)
    {γ : Fin T → Fin m → ℝ} {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X) (H : Fin T → Θ) :
    offlineFeasible X g c H (igdAction g c γ xSel H) := by
  refine offlineFeasible_iff.mpr ⟨fun t ↦ igdAction_mem_X h hxSel_mem H t, fun i ↦ ?_⟩
  have hrem : igdRemCap g c γ xSel T H i =
      c i - ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t.1 < T),
        g (igdAction g c γ xSel H t) (H t) i :=
    igdRemCap_eq_sub_sum le_rfl H i
  have hnn : 0 ≤ igdRemCap g c γ xSel T H i := igdRemCap_nonneg hc h.g_zero T H i
  have hall : Finset.univ.filter (fun t : Fin T ↦ t.1 < T) = Finset.univ := by
    ext t; simp
  rw [hall] at hrem
  linarith

private lemma measurable_igdStep_comp {Ω : Type*} [MeasurableSpace Ω]
    (h : AssumptionOne X f g q) {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_meas : Measurable (Function.uncurry xSel)) (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (η : ℝ) (γt : Fin m → ℝ) {st : Ω → (Fin m → ℝ) × (Fin m → ℝ)} {θ : Ω → Θ}
    (hst : Measurable st) (hθ : Measurable θ) :
    Measurable (fun ω ↦ igdStep g xSel η γt (st ω) (θ ω)) := by
  classical
  have := h.secondCountableTopology
  have hp : Measurable (fun ω ↦ (st ω).1) := measurable_fst.comp hst
  have hcr : Measurable (fun ω ↦ (st ω).2) := measurable_snd.comp hst
  have hxT : Measurable (fun ω ↦ xSel (st ω).1 (θ ω)) := hxSel_meas.comp (hp.prodMk hθ)
  have hgT : ∀ i : Fin m, Measurable (fun ω ↦ g (xSel (st ω).1 (θ ω)) (θ ω) i) := fun i ↦
    measurable_comp_continuousOn_closed (h.continuousOn_g_prod i) (hxT.prodMk hθ)
      fun ω ↦ ⟨hxSel_mem _ _, mem_univ _⟩
  have hset : MeasurableSet {ω | ∀ i : Fin m, g (xSel (st ω).1 (θ ω)) (θ ω) i ≤ (st ω).2 i} := by
    have heq : {ω | ∀ i : Fin m, g (xSel (st ω).1 (θ ω)) (θ ω) i ≤ (st ω).2 i} =
        ⋂ i : Fin m, {ω | g (xSel (st ω).1 (θ ω)) (θ ω) i ≤ (st ω).2 i} := by ext ω; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le (hgT i) ((measurable_pi_apply i).comp hcr)
  let xAct : Ω → Fin k → ℝ := fun ω ↦
    if ∀ i : Fin m, g (xSel (st ω).1 (θ ω)) (θ ω) i ≤ (st ω).2 i then xSel (st ω).1 (θ ω) else 0
  have hxAct_m : Measurable xAct := Measurable.ite hset hxT measurable_const
  have hxAct_mem : ∀ ω, xAct ω ∈ X := fun ω ↦ by
    dsimp only [xAct]; split_ifs
    · exact hxSel_mem _ _
    · exact h.zero_mem_X
  have hgAct : ∀ i : Fin m, Measurable (fun ω ↦ g (xAct ω) (θ ω) i) := fun i ↦
    measurable_comp_continuousOn_closed (h.continuousOn_g_prod i) (hxAct_m.prodMk hθ)
      fun ω ↦ ⟨hxAct_mem ω, mem_univ _⟩
  have hpNext : Measurable (fun ω ↦ fun i : Fin m ↦
      max ((st ω).1 i + η * (g (xSel (st ω).1 (θ ω)) (θ ω) i - γt i)) 0) :=
    Measurable.of_eval fun i ↦
      (((measurable_pi_apply i).comp hp).add
        (measurable_const.mul ((hgT i).sub measurable_const))).max measurable_const
  have hcNext : Measurable (fun ω ↦ fun i : Fin m ↦ (st ω).2 i - g (xAct ω) (θ ω) i) :=
    Measurable.of_eval fun i ↦ ((measurable_pi_apply i).comp hcr).sub (hgAct i)
  exact hpNext.prodMk hcNext

/-- Measurability of the IGD state trajectory `H ↦ igdState g c γ xSel n H`. -/
theorem measurable_igdState (h : AssumptionOne X f g q) (c : Fin m → ℝ) (γ : Fin T → Fin m → ℝ)
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ} (hxSel_meas : Measurable (Function.uncurry xSel))
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X) (n : ℕ) :
    Measurable (igdState g c γ xSel n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    by_cases hn : n < T
    · have hfun : igdState g c γ xSel (n + 1) = fun H ↦
          igdStep g xSel (1 / Real.sqrt (T : ℝ)) (γ ⟨n, hn⟩)
            (igdState g c γ xSel n H) (H ⟨n, hn⟩) := by
        ext H <;> simp only [igdState, hn, ↓reduceDIte]
      rw [hfun]
      exact measurable_igdStep_comp h hxSel_meas hxSel_mem _ _ ih
        (measurable_pi_apply (⟨n, hn⟩ : Fin T))
    · have hfun : igdState g c γ xSel (n + 1) = igdState g c γ xSel n := by
        ext H <;> simp only [igdState, hn, ↓reduceDIte]
      rw [hfun]
      exact ih

/-- Measurability of `igdPrice g c γ xSel n`. -/
theorem measurable_igdPrice (h : AssumptionOne X f g q) (c : Fin m → ℝ) (γ : Fin T → Fin m → ℝ)
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ} (hxSel_meas : Measurable (Function.uncurry xSel))
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X) (n : ℕ) :
    Measurable (igdPrice g c γ xSel n) :=
  measurable_fst.comp (measurable_igdState h c γ hxSel_meas hxSel_mem n)

/-- Measurability of `igdRemCap g c γ xSel n`. -/
theorem measurable_igdRemCap (h : AssumptionOne X f g q) (c : Fin m → ℝ) (γ : Fin T → Fin m → ℝ)
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ} (hxSel_meas : Measurable (Function.uncurry xSel))
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X) (n : ℕ) :
    Measurable (igdRemCap g c γ xSel n) :=
  measurable_snd.comp (measurable_igdState h c γ hxSel_meas hxSel_mem n)

/-- Measurability of `H ↦ igdVirtualAction g c γ xSel H t`. -/
theorem measurable_igdVirtualAction (h : AssumptionOne X f g q) (c : Fin m → ℝ)
    (γ : Fin T → Fin m → ℝ) {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_meas : Measurable (Function.uncurry xSel)) (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (t : Fin T) :
    Measurable (fun H ↦ igdVirtualAction g c γ xSel H t) :=
  hxSel_meas.comp
    ((measurable_igdPrice h c γ hxSel_meas hxSel_mem t.1).prodMk (measurable_pi_apply t))

/-- Measurability of `H ↦ igdAction g c γ xSel H t`. -/
theorem measurable_igdAction (h : AssumptionOne X f g q) (c : Fin m → ℝ) (γ : Fin T → Fin m → ℝ)
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ} (hxSel_meas : Measurable (Function.uncurry xSel))
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X) (t : Fin T) :
    Measurable (fun H ↦ igdAction g c γ xSel H t) := by
  classical
  have := h.secondCountableTopology
  have hxT := measurable_igdVirtualAction h c γ hxSel_meas hxSel_mem t
  have hcr := measurable_igdRemCap h c γ hxSel_meas hxSel_mem t.1
  have hθ : Measurable (fun H : Fin T → Θ ↦ H t) := measurable_pi_apply t
  have hgT : ∀ i : Fin m,
      Measurable (fun H : Fin T → Θ ↦ g (igdVirtualAction g c γ xSel H t) (H t) i) := fun i ↦
    measurable_comp_continuousOn_closed (h.continuousOn_g_prod i) (hxT.prodMk hθ)
      fun H ↦ ⟨igdVirtualAction_mem_X hxSel_mem H t, mem_univ _⟩
  have hset : MeasurableSet {H : Fin T → Θ | ∀ i : Fin m,
      g (igdVirtualAction g c γ xSel H t) (H t) i ≤ igdRemCap g c γ xSel t.1 H i} := by
    have heq : {H : Fin T → Θ | ∀ i : Fin m,
        g (igdVirtualAction g c γ xSel H t) (H t) i ≤ igdRemCap g c γ xSel t.1 H i} =
        ⋂ i : Fin m, {H : Fin T → Θ |
          g (igdVirtualAction g c γ xSel H t) (H t) i ≤ igdRemCap g c γ xSel t.1 H i} := by
      ext H; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le (hgT i) ((measurable_pi_apply i).comp hcr)
  exact Measurable.ite hset hxT measurable_const

/-- Causal online policy `IGD(γ)` built from any measurable Lagrangian maximizer selector. -/
noncomputable def igdPolicyWithSel (h : AssumptionOne X f g q) (hc : ∀ i, 0 ≤ c i)
    (γ : Fin T → Fin m → ℝ) (xSel : (Fin m → ℝ) → Θ → Fin k → ℝ)
    (hxSel_meas : Measurable (Function.uncurry xSel))
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X) : CausalPolicy X g c (T := T) where
  act := igdAction g c γ xSel
  measurable_act := fun t ↦ measurable_igdAction h c γ hxSel_meas hxSel_mem t
  causal := fun t _ _ hH ↦ igdAction_causal t hH
  feasible := fun H ↦ igdAction_offlineFeasible h hc hxSel_mem H

/-- Canonical Borel measurable pointwise Lagrangian maximizer selector `(p, θ) ↦ x*(p, θ)`. -/
noncomputable def canonicalArgmaxSel (h : AssumptionOne X f g q) :
    (Fin m → ℝ) → Θ → Fin k → ℝ :=
  Classical.choose (exists_measurable_lagrangianArgmax h)

theorem measurable_canonicalArgmaxSel (h : AssumptionOne X f g q) :
    Measurable (Function.uncurry (canonicalArgmaxSel h)) :=
  (Classical.choose_spec (exists_measurable_lagrangianArgmax h)).1

theorem canonicalArgmaxSel_mem_X (h : AssumptionOne X f g q) (p : Fin m → ℝ) (θ : Θ) :
    canonicalArgmaxSel h p θ ∈ X :=
  ((Classical.choose_spec (exists_measurable_lagrangianArgmax h)).2 p θ).1

theorem canonicalArgmaxSel_opt (h : AssumptionOne X f g q) (p : Fin m → ℝ) (θ : Θ) :
    f (canonicalArgmaxSel h p θ) θ - ∑ i : Fin m, p i * g (canonicalArgmaxSel h p θ) θ i =
      dualH X f g p θ :=
  ((Classical.choose_spec (exists_measurable_lagrangianArgmax h)).2 p θ).2

/-- Canonical `IGD(γ)` causal policy (Algorithm 1, `alg:SOA`) using `canonicalArgmaxSel h`. -/
noncomputable def igdPolicy (h : AssumptionOne X f g q) (hc : ∀ i, 0 ≤ c i)
    (γ : Fin T → Fin m → ℝ) : CausalPolicy X g c (T := T) :=
  igdPolicyWithSel h hc γ (canonicalArgmaxSel h) (measurable_canonicalArgmaxSel h)
    (canonicalArgmaxSel_mem_X h)

lemma igdPolicy_act (h : AssumptionOne X f g q) (hc : ∀ i, 0 ≤ c i) (γ : Fin T → Fin m → ℝ) :
    (igdPolicy h hc γ).act = igdAction g c γ (canonicalArgmaxSel h) := by rfl

end IGDPolicyBuild

/-! ### 2. Lemma `newupperlemma`: Dual Price Boundedness -/

section DualPriceBounds

variable {k m T : ℕ} {Θ : Type*} [MetricSpace Θ]
  {X : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → Θ → ℝ}
  {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {q : ℝ}

/-- Deterministic step-sum upper bound on `igdPrice` (valid for arbitrary `γ`, without requiring
`ZeroActionNonneg f` or `γ ≥ 0`), used to verify Bochner integrability unconditionally. -/
theorem igdPrice_le_step_sum (h : AssumptionOne X f g q) (c : Fin m → ℝ) (γ : Fin T → Fin m → ℝ)
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ} (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (n : ℕ) (H : Fin T → Θ) (i : Fin m) :
    igdPrice g c γ xSel n H i ≤
      ∑ t : Fin T, (1 / Real.sqrt (T : ℝ)) * (1 + |γ t i|) := by
  have hle : ∀ n ≤ T, igdPrice g c γ xSel n H i ≤
      ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t.1 < n),
        (1 / Real.sqrt (T : ℝ)) * (1 + |γ t i|) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hn_lt : n < T := Nat.lt_of_succ_le hn
      rw [igdPrice_succ_lt hn_lt]
      have hfilt : Finset.univ.filter (fun t : Fin T ↦ t.1 < n + 1) =
          insert ⟨n, hn_lt⟩ (Finset.univ.filter (fun t : Fin T ↦ t.1 < n)) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨n, hn_lt⟩ : Fin T) ∉ Finset.univ.filter (fun t : Fin T ↦ t.1 < n) := by
        simp
      rw [hfilt, Finset.sum_insert hnotmem]
      have hterm_nn : ∀ t : Fin T, 0 ≤ (1 / Real.sqrt (T : ℝ)) * (1 + |γ t i|) := fun t ↦ by
        positivity
      refine max_le ?_ (add_nonneg (hterm_nn _) (Finset.sum_nonneg fun t _ ↦ hterm_nn t))
      have hdiff : g (igdVirtualAction g c γ xSel H ⟨n, hn_lt⟩) (H ⟨n, hn_lt⟩) i - γ ⟨n, hn_lt⟩ i ≤
          1 + |γ ⟨n, hn_lt⟩ i| := by
        have hg1 := h.g_le_one (igdVirtualAction g c γ xSel H ⟨n, hn_lt⟩)
          (igdVirtualAction_mem_X hxSel_mem H ⟨n, hn_lt⟩) (H ⟨n, hn_lt⟩) i
        have habs := neg_le_abs (γ ⟨n, hn_lt⟩ i)
        linarith
      have hstep : (1 / Real.sqrt (T : ℝ)) *
          (g (igdVirtualAction g c γ xSel H ⟨n, hn_lt⟩) (H ⟨n, hn_lt⟩) i - γ ⟨n, hn_lt⟩ i) ≤
          (1 / Real.sqrt (T : ℝ)) * (1 + |γ ⟨n, hn_lt⟩ i|) :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
      linarith [ih hn_lt.le]
  have hclamp : ∀ r : ℕ, igdPrice g c γ xSel (T + r) H i = igdPrice g c γ xSel T H i := fun r ↦ by
    induction r with
    | zero => rfl
    | succ r ih => rw [← Nat.add_assoc, igdPrice_succ_ge (by omega), ih]
  by_cases hn : n ≤ T
  · exact (hle n hn).trans (Finset.sum_le_univ_sum_of_nonneg fun t ↦ by positivity)
  · have hEq : n = T + (n - T) := by omega
    rw [hEq, hclamp]
    have hT_le := hle T le_rfl
    have hall : Finset.univ.filter (fun t : Fin T ↦ t.1 < T) = Finset.univ := by ext t; simp
    rwa [hall] at hT_le

/-- **Lemma `newupperlemma`** (Section 3.2, Appendix A.4; reused for Lemmas `upperlemmawp2` and
`upperlemma`): under `AssumptionOne`, `ZeroActionNonneg f`, `γ ≥ 0`, and `1 ≤ T`, every coordinate
of the IGD dual price satisfies `p_n i ≤ q + 1` for all `n : ℕ` (including post-horizon `n = T`). -/
theorem igd_price_bound (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f) (c : Fin m → ℝ)
    {γ : Fin T → Fin m → ℝ} (hγ_nonneg : ∀ t i, 0 ≤ γ t i) (hT : 1 ≤ T)
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (hxSel_opt : ∀ p θ, f (xSel p θ) θ - ∑ i : Fin m, p i * g (xSel p θ) θ i = dualH X f g p θ)
    (n : ℕ) (H : Fin T → Θ) (i : Fin m) :
    igdPrice g c γ xSel n H i ≤ q + 1 := by
  have hstep_le_one : 1 / Real.sqrt (T : ℝ) ≤ 1 := by
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (T : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hT)
    exact (div_le_one (lt_of_lt_of_le zero_lt_one hsqrt_ge)).mpr hsqrt_ge
  induction n generalizing i with
  | zero => simp; linarith [h.q_pos]
  | succ n ih =>
    by_cases hn : n < T
    · rw [igdPrice_succ_lt hn]
      refine max_le ?_ (by linarith [h.q_pos])
      let t : Fin T := ⟨n, hn⟩
      let p : Fin m → ℝ := igdPrice g c γ xSel n H
      let xT : Fin k → ℝ := igdVirtualAction g c γ xSel H t
      have hxT_mem : xT ∈ X := igdVirtualAction_mem_X hxSel_mem H t
      by_cases hpq : p i ≤ q
      · have hdiff : g xT (H t) i - γ t i ≤ 1 := by
          linarith [h.g_le_one xT hxT_mem (H t) i, hγ_nonneg t i]
        have hmul : (1 / Real.sqrt (T : ℝ)) * (g xT (H t) i - γ t i) ≤ 1 := by
          calc (1 / Real.sqrt (T : ℝ)) * (g xT (H t) i - γ t i)
              ≤ (1 / Real.sqrt (T : ℝ)) * 1 :=
                mul_le_mul_of_nonneg_left hdiff (by positivity)
            _ = 1 / Real.sqrt (T : ℝ) := mul_one _
            _ ≤ 1 := hstep_le_one
        change p i + (1 / Real.sqrt (T : ℝ)) * (g xT (H t) i - γ t i) ≤ q + 1
        linarith
      · push Not at hpq
        have hg_zero : g xT (H t) i = 0 := by
          by_contra hne
          have hpos : 0 < g xT (H t) i :=
            lt_of_le_of_ne (h.g_nonneg xT hxT_mem (H t) i) (Ne.symm hne)
          have hf_le : f xT (H t) ≤ q * g xT (H t) i := h.f_le_q_mul_g xT hxT_mem (H t) i hpos
          have hsingle : p i * g xT (H t) i ≤ ∑ j : Fin m, p j * g xT (H t) j :=
            Finset.single_le_sum
              (fun j _ ↦ mul_nonneg (igdPrice_nonneg n H j) (h.g_nonneg xT hxT_mem (H t) j))
              (Finset.mem_univ i)
          have hopt : f xT (H t) - ∑ j : Fin m, p j * g xT (H t) j = dualH X f g p (H t) :=
            hxSel_opt p (H t)
          have hnn : 0 ≤ dualH X f g p (H t) := dualH_nonneg h hf0 p (H t)
          nlinarith
        have hstep_nonpos : (1 / Real.sqrt (T : ℝ)) * (g xT (H t) i - γ t i) ≤ 0 := by
          rw [hg_zero, zero_sub]
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr (hγ_nonneg t i))
        change p i + (1 / Real.sqrt (T : ℝ)) * (g xT (H t) i - γ t i) ≤ q + 1
        linarith [ih i]
    · rw [igdPrice_succ_ge hn]
      exact ih i

/-- `ℓ_∞` norm form of Lemma `newupperlemma`: `‖p_n‖_∞ ≤ q + 1`. -/
theorem norm_igdPrice_le (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f) (c : Fin m → ℝ)
    {γ : Fin T → Fin m → ℝ} (hγ_nonneg : ∀ t i, 0 ≤ γ t i) (hT : 1 ≤ T)
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (hxSel_opt : ∀ p θ, f (xSel p θ) θ - ∑ i : Fin m, p i * g (xSel p θ) θ i = dualH X f g p θ)
    (n : ℕ) (H : Fin T → Θ) :
    ‖igdPrice g c γ xSel n H‖ ≤ q + 1 := by
  rw [pi_norm_le_iff_of_nonneg (by linarith [h.q_pos])]
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (igdPrice_nonneg n H i)]
  exact igd_price_bound h hf0 c hγ_nonneg hT hxSel_mem hxSel_opt n H i

end DualPriceBounds

/-! ### 3. Pointwise Virtual-vs-Actual, Telescoping Dual-Norm, and Consumption Bounds -/

section PointwiseIGDBounds

variable {k m T : ℕ} {Θ : Type*} [MetricSpace Θ]
  {X : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → Θ → ℝ}
  {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {q : ℝ} {c : Fin m → ℝ}

private lemma sum_indicator_prefix_gt_le {T : ℕ} (a : Fin T → ℝ)
    (ha0 : ∀ t, 0 ≤ a t) (ha1 : ∀ t, a t ≤ 1) (C : ℝ) :
    ∑ t : Fin T, (if C < ∑ s ∈ Finset.univ.filter (· ≤ t), a s then a t else 0) ≤
      max ((∑ t : Fin T, a t) - (C - 1)) 0 := by
  classical
  let A : Finset (Fin T) :=
    Finset.univ.filter (fun t : Fin T ↦ C < ∑ s ∈ Finset.univ.filter (· ≤ t), a s)
  rw [show (∑ t : Fin T, if C < ∑ s ∈ Finset.univ.filter (· ≤ t), a s then a t else 0) =
      ∑ t ∈ A, a t from (Finset.sum_filter _ _).symm]
  by_cases hA : A.Nonempty
  · let t₀ : Fin T := A.min' hA
    have hA_sub : A ⊆ Finset.univ.filter (fun t : Fin T ↦ t₀ ≤ t) := fun t ht ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ t, Finset.min'_le A t ht⟩
    have hsum_le : ∑ t ∈ A, a t ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t₀ ≤ t), a t :=
      Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun t _ _ ↦ ha0 t
    have hpart : (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t₀ ≤ t), a t) +
        (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t < t₀), a t) = ∑ t : Fin T, a t := by
      have hnot : Finset.univ.filter (fun t : Fin T ↦ ¬ t₀ ≤ t) =
          Finset.univ.filter (fun t : Fin T ↦ t < t₀) := by ext t; simp [not_le]
      rw [← hnot]
      exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin T ↦ t₀ ≤ t) a
    have hpref : ∑ s ∈ Finset.univ.filter (· ≤ t₀), a s =
        a t₀ + ∑ s ∈ Finset.univ.filter (· < t₀), a s := by
      have hset : Finset.univ.filter (fun s : Fin T ↦ s ≤ t₀) =
          insert t₀ (Finset.univ.filter (fun s : Fin T ↦ s < t₀)) := by
        ext s; simp [le_iff_eq_or_lt]
      have hnotmem : t₀ ∉ Finset.univ.filter (fun s : Fin T ↦ s < t₀) := by simp
      rw [hset, Finset.sum_insert hnotmem]
    have hgt : C < ∑ s ∈ Finset.univ.filter (· ≤ t₀), a s :=
      (Finset.mem_filter.mp (Finset.min'_mem A hA)).2
    exact (show ∑ t ∈ A, a t ≤ (∑ t : Fin T, a t) - (C - 1) by linarith [ha1 t₀]).trans
      (le_max_left _ _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.sum_empty]
    exact le_max_right _ _

/-- **Pointwise virtual-vs-actual reward bound** (Appendix A.5, lines 1327–1345):
`∑ t, (f(x̃_t; θ_t) - f(x_t; θ_t)) ≤ q * ∑ i, max (∑ t, g_i(x̃_t; θ_t) - (c_i - 1)) 0`. -/
theorem igd_virtual_sub_actual_reward_le (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f)
    (hc : ∀ i, 0 ≤ c i) {γ : Fin T → Fin m → ℝ} {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X) (H : Fin T → Θ) :
    ∑ t : Fin T,
        (f (igdVirtualAction g c γ xSel H t) (H t) - f (igdAction g c γ xSel H t) (H t)) ≤
      q * ∑ i : Fin m,
        max ((∑ t : Fin T, g (igdVirtualAction g c γ xSel H t) (H t) i) - (c i - 1)) 0 := by
  classical
  let xV : Fin T → Fin k → ℝ := igdVirtualAction g c γ xSel H
  let xA : Fin T → Fin k → ℝ := igdAction g c γ xSel H
  have hxV_mem : ∀ t : Fin T, xV t ∈ X := fun t ↦ igdVirtualAction_mem_X hxSel_mem H t
  have hg_le_virt : ∀ (s : Fin T) (i : Fin m), g (xA s) (H s) i ≤ g (xV s) (H s) i := fun s i ↦ by
    dsimp only [xA, igdAction]
    split_ifs
    · exact le_rfl
    · rw [h.g_zero]; exact h.g_nonneg _ (hxV_mem s) (H s) i
  have hper_t : ∀ t : Fin T, f (xV t) (H t) - f (xA t) (H t) ≤
      q * ∑ i : Fin m, if c i < ∑ s ∈ Finset.univ.filter (· ≤ t), g (xV s) (H s) i
        then g (xV t) (H t) i else 0 := fun t ↦ by
    dsimp only [xA, igdAction]
    split_ifs with hcap
    · rw [sub_self]
      refine mul_nonneg h.q_pos.le (Finset.sum_nonneg fun i _ ↦ ?_)
      split_ifs
      · exact h.g_nonneg _ (hxV_mem t) (H t) i
      · exact le_rfl
    · push Not at hcap
      obtain ⟨i₀, hi₀⟩ := hcap
      have hrem_nn : 0 ≤ igdRemCap g c γ xSel t.1 H i₀ := igdRemCap_nonneg hc h.g_zero t.1 H i₀
      have hg_pos : 0 < g (xV t) (H t) i₀ := lt_of_le_of_lt hrem_nn hi₀
      have hf_le : f (xV t) (H t) ≤ q * g (xV t) (H t) i₀ :=
        h.f_le_q_mul_g _ (hxV_mem t) (H t) i₀ hg_pos
      have hf0_nn : 0 ≤ f 0 (H t) := (zeroActionNonneg_iff.mp hf0) (H t)
      have hrem_eq : igdRemCap g c γ xSel t.1 H i₀ =
          c i₀ - ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 < t.1), g (xA s) (H s) i₀ :=
        igdRemCap_eq_sub_sum t.2.le H i₀
      have hsum_le : ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 < t.1), g (xA s) (H s) i₀ ≤
          ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s < t), g (xV s) (H s) i₀ := by
        have hfeq : Finset.univ.filter (fun s : Fin T ↦ s.1 < t.1) =
            Finset.univ.filter (fun s : Fin T ↦ s < t) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
        rw [hfeq]
        exact Finset.sum_le_sum fun s _ ↦ hg_le_virt s i₀
      have hpref : ∑ s ∈ Finset.univ.filter (· ≤ t), g (xV s) (H s) i₀ =
          g (xV t) (H t) i₀ + ∑ s ∈ Finset.univ.filter (· < t), g (xV s) (H s) i₀ := by
        have hset : Finset.univ.filter (fun s : Fin T ↦ s ≤ t) =
            insert t (Finset.univ.filter (fun s : Fin T ↦ s < t)) := by
          ext s; simp [le_iff_eq_or_lt]
        have hnotmem : t ∉ Finset.univ.filter (fun s : Fin T ↦ s < t) := by simp
        rw [hset, Finset.sum_insert hnotmem]
      have hci₀ : c i₀ < ∑ s ∈ Finset.univ.filter (· ≤ t), g (xV s) (H s) i₀ := by linarith
      have hsingle : g (xV t) (H t) i₀ ≤ ∑ i : Fin m,
          if c i < ∑ s ∈ Finset.univ.filter (· ≤ t), g (xV s) (H s) i
          then g (xV t) (H t) i else 0 := by
        have h1 := Finset.single_le_sum (f := fun i : Fin m ↦
            if c i < ∑ s ∈ Finset.univ.filter (· ≤ t), g (xV s) (H s) i
            then g (xV t) (H t) i else 0)
          (fun i _ ↦ by
            split_ifs
            · exact h.g_nonneg _ (hxV_mem t) (H t) i
            · exact le_rfl)
          (Finset.mem_univ i₀)
        simpa [hci₀] using h1
      have hqmul := mul_le_mul_of_nonneg_left hsingle h.q_pos.le
      linarith
  calc ∑ t : Fin T, (f (xV t) (H t) - f (xA t) (H t))
      ≤ ∑ t : Fin T, q * ∑ i : Fin m,
          if c i < ∑ s ∈ Finset.univ.filter (· ≤ t), g (xV s) (H s) i
          then g (xV t) (H t) i else 0 := Finset.sum_le_sum fun t _ ↦ hper_t t
    _ = q * ∑ i : Fin m, ∑ t : Fin T,
          if c i < ∑ s ∈ Finset.univ.filter (· ≤ t), g (xV s) (H s) i
          then g (xV t) (H t) i else 0 := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ q * ∑ i : Fin m, max ((∑ t : Fin T, g (xV t) (H t) i) - (c i - 1)) 0 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          sum_indicator_prefix_gt_le (fun t ↦ g (xV t) (H t) i)
            (fun t ↦ h.g_nonneg _ (hxV_mem t) (H t) i)
            (fun t ↦ h.g_le_one _ (hxV_mem t) (H t) i) (c i)) h.q_pos.le

omit [MetricSpace Θ] in
/-- Coordinatewise telescoping dual-norm inequality for `IGD(γ)` (valid for any `γ`). -/
theorem igd_telescoping_coord_le (hT : 1 ≤ T) (c : Fin m → ℝ) (γ : Fin T → Fin m → ℝ)
    (xSel : (Fin m → ℝ) → Θ → Fin k → ℝ) (H : Fin T → Θ) (i : Fin m) :
    ∑ t : Fin T,
        igdPrice g c γ xSel t.1 H i * (γ t i - g (igdVirtualAction g c γ xSel H t) (H t) i) ≤
      (1 / (2 * Real.sqrt (T : ℝ))) *
        ∑ t : Fin T, (g (igdVirtualAction g c γ xSel H t) (H t) i - γ t i) ^ 2 := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hsq_sqrt : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hT_pos.le
  have hper_t : ∀ t : Fin T,
      igdPrice g c γ xSel t.1 H i * (γ t i - g (igdVirtualAction g c γ xSel H t) (H t) i) ≤
        (Real.sqrt (T : ℝ) / 2) *
          (igdPrice g c γ xSel t.1 H i ^ 2 - igdPrice g c γ xSel (t.1 + 1) H i ^ 2) +
        (1 / (2 * Real.sqrt (T : ℝ))) *
          (g (igdVirtualAction g c γ xSel H t) (H t) i - γ t i) ^ 2 := fun t ↦ by
    set p := igdPrice g c γ xSel t.1 H i
    set d := g (igdVirtualAction g c γ xSel H t) (H t) i - γ t i
    set a := p + (1 / Real.sqrt (T : ℝ)) * d
    have hnext : igdPrice g c γ xSel (t.1 + 1) H i = max a 0 := igdPrice_succ_fin t H i
    have hmax_sq : (max a 0) ^ 2 ≤ a ^ 2 := by
      rcases le_total 0 a with ha | ha
      · rw [max_eq_left ha]
      · rw [max_eq_right ha]; simpa using sq_nonneg a
    rw [hnext]
    have hkey : p * (-d) = (Real.sqrt (T : ℝ) / 2) * (p ^ 2 - a ^ 2) +
        (1 / (2 * Real.sqrt (T : ℝ))) * d ^ 2 := by
      dsimp only [a]
      field_simp [hsqrt_pos.ne']
      nlinarith [hsq_sqrt]
    have hmul := mul_le_mul_of_nonneg_left (show p ^ 2 - a ^ 2 ≤ p ^ 2 - (max a 0) ^ 2 by linarith)
      (by positivity : (0 : ℝ) ≤ Real.sqrt (T : ℝ) / 2)
    have hneg : γ t i - g (igdVirtualAction g c γ xSel H t) (H t) i = -d := by ring
    rw [hneg]
    linarith
  have htel : ∑ t : Fin T,
      (igdPrice g c γ xSel t.1 H i ^ 2 - igdPrice g c γ xSel (t.1 + 1) H i ^ 2) =
      -(igdPrice g c γ xSel T H i ^ 2) := by
    rw [Fin.sum_univ_eq_sum_range (n := T)
        (fun n ↦ igdPrice g c γ xSel n H i ^ 2 - igdPrice g c γ xSel (n + 1) H i ^ 2),
      Finset.sum_range_sub' (fun n ↦ igdPrice g c γ xSel n H i ^ 2) T]
    simp
  calc ∑ t : Fin T,
        igdPrice g c γ xSel t.1 H i * (γ t i - g (igdVirtualAction g c γ xSel H t) (H t) i)
      ≤ ∑ t : Fin T,
          ((Real.sqrt (T : ℝ) / 2) *
              (igdPrice g c γ xSel t.1 H i ^ 2 - igdPrice g c γ xSel (t.1 + 1) H i ^ 2) +
            (1 / (2 * Real.sqrt (T : ℝ))) *
              (g (igdVirtualAction g c γ xSel H t) (H t) i - γ t i) ^ 2) :=
        Finset.sum_le_sum fun t _ ↦ hper_t t
    _ = (Real.sqrt (T : ℝ) / 2) * (-(igdPrice g c γ xSel T H i ^ 2)) +
          (1 / (2 * Real.sqrt (T : ℝ))) *
            ∑ t : Fin T, (g (igdVirtualAction g c γ xSel H t) (H t) i - γ t i) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htel]
    _ ≤ (1 / (2 * Real.sqrt (T : ℝ))) *
          ∑ t : Fin T, (g (igdVirtualAction g c γ xSel H t) (H t) i - γ t i) ^ 2 := by
        have hnonpos : (Real.sqrt (T : ℝ) / 2) * (-(igdPrice g c γ xSel T H i ^ 2)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr (sq_nonneg _))
        linarith

/-- If `1 ≤ γ t i` at every period `t` for resource `i`, then `igdPrice` stays `0` at coordinate
`i` throughout the entire horizon (useful for `UGD` when `c_i ≥ T`). -/
theorem igdPrice_eq_zero_of_one_le_gamma (h : AssumptionOne X f g q) (c : Fin m → ℝ)
    {γ : Fin T → Fin m → ℝ} {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X) {i : Fin m} (hγ1 : ∀ t : Fin T, 1 ≤ γ t i)
    (n : ℕ) (H : Fin T → Θ) :
    igdPrice g c γ xSel n H i = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n < T
    · rw [igdPrice_succ_lt hn, ih, zero_add]
      have hdiff : g (igdVirtualAction g c γ xSel H ⟨n, hn⟩) (H ⟨n, hn⟩) i - γ ⟨n, hn⟩ i ≤ 0 := by
        have hg1 := h.g_le_one (igdVirtualAction g c γ xSel H ⟨n, hn⟩)
          (igdVirtualAction_mem_X hxSel_mem H ⟨n, hn⟩) (H ⟨n, hn⟩) i
        linarith [hγ1 ⟨n, hn⟩]
      exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) hdiff)
    · rw [igdPrice_succ_ge hn, ih]

/-- **Pointwise telescoping dual-norm bound** (Appendix A.5, lines 1370–1381): whenever for each
resource `i`, either `γ t i ∈ [0, 1]` for all `t` or `1 ≤ γ t i` for all `t`,
`∑ t, ∑ i, p_t i * (γ t i - g_i(x̃_t; θ_t)) ≤ m * √T / 2`. -/
theorem igd_telescoping_sum_le (h : AssumptionOne X f g q) (c : Fin m → ℝ) (hT : 1 ≤ T)
    {γ : Fin T → Fin m → ℝ}
    (hγ_bound : ∀ i : Fin m, (∀ t : Fin T, 0 ≤ γ t i ∧ γ t i ≤ 1) ∨ (∀ t : Fin T, 1 ≤ γ t i))
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ} (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (H : Fin T → Θ) :
    ∑ t : Fin T, ∑ i : Fin m,
        igdPrice g c γ xSel t.1 H i * (γ t i - g (igdVirtualAction g c γ xSel H t) (H t) i) ≤
      (m : ℝ) * Real.sqrt (T : ℝ) / 2 := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  rw [Finset.sum_comm]
  calc ∑ i : Fin m, ∑ t : Fin T,
          igdPrice g c γ xSel t.1 H i * (γ t i - g (igdVirtualAction g c γ xSel H t) (H t) i)
      ≤ ∑ _i : Fin m, (Real.sqrt (T : ℝ) / 2) := Finset.sum_le_sum fun i _ ↦ by
        rcases hγ_bound i with h01 | hge1
        · refine (igd_telescoping_coord_le hT c γ xSel H i).trans ?_
          have hsq : ∑ t : Fin T,
              (g (igdVirtualAction g c γ xSel H t) (H t) i - γ t i) ^ 2 ≤ (T : ℝ) := by
            calc ∑ t : Fin T, (g (igdVirtualAction g c γ xSel H t) (H t) i - γ t i) ^ 2
                ≤ ∑ _t : Fin T, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ by
                  have hg0 := h.g_nonneg (igdVirtualAction g c γ xSel H t)
                    (igdVirtualAction_mem_X hxSel_mem H t) (H t) i
                  have hg1 := h.g_le_one (igdVirtualAction g c γ xSel H t)
                    (igdVirtualAction_mem_X hxSel_mem H t) (H t) i
                  have hγ0 := (h01 t).1
                  have hγ1 := (h01 t).2
                  nlinarith
              _ = (T : ℝ) := by simp
          calc (1 / (2 * Real.sqrt (T : ℝ))) *
                ∑ t : Fin T, (g (igdVirtualAction g c γ xSel H t) (H t) i - γ t i) ^ 2
              ≤ (1 / (2 * Real.sqrt (T : ℝ))) * (T : ℝ) :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = Real.sqrt (T : ℝ) / 2 := by
                have hsqT : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hT_pos.le
                field_simp [hsqrt_pos.ne']
                linarith
        · have hzero : ∑ t : Fin T,
              igdPrice g c γ xSel t.1 H i *
                (γ t i - g (igdVirtualAction g c γ xSel H t) (H t) i) = 0 :=
            Finset.sum_eq_zero fun t _ ↦ by
              rw [igdPrice_eq_zero_of_one_le_gamma h c hxSel_mem hge1 t.1 H, zero_mul]
          rw [hzero]
          positivity
    _ = (m : ℝ) * Real.sqrt (T : ℝ) / 2 := by simp [mul_div_assoc]

omit [MetricSpace Θ] in
/-- **Pointwise cumulative consumption bound** (Appendix A.5, line 1388):
`∑ t, g_i(x̃_t; θ_t) - ∑ t, γ t i ≤ √T * p_T i`. -/
theorem igd_cum_consumption_sub_sum_gamma_le (hT : 1 ≤ T) (c : Fin m → ℝ) (γ : Fin T → Fin m → ℝ)
    (xSel : (Fin m → ℝ) → Θ → Fin k → ℝ) (H : Fin T → Θ) (i : Fin m) :
    (∑ t : Fin T, g (igdVirtualAction g c γ xSel H t) (H t) i) - ∑ t : Fin T, γ t i ≤
      Real.sqrt (T : ℝ) * igdPrice g c γ xSel T H i := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hstep : ∀ t : Fin T,
      g (igdVirtualAction g c γ xSel H t) (H t) i - γ t i ≤
        Real.sqrt (T : ℝ) * igdPrice g c γ xSel (t.1 + 1) H i -
          Real.sqrt (T : ℝ) * igdPrice g c γ xSel t.1 H i := fun t ↦ by
    have hge : igdPrice g c γ xSel t.1 H i + (1 / Real.sqrt (T : ℝ)) *
        (g (igdVirtualAction g c γ xSel H t) (H t) i - γ t i) ≤
        igdPrice g c γ xSel (t.1 + 1) H i := by
      rw [igdPrice_succ_fin]
      exact le_max_left _ _
    have hmul := mul_le_mul_of_nonneg_left hge hsqrt_pos.le
    rw [mul_add, ← mul_assoc, mul_one_div_cancel hsqrt_pos.ne', one_mul] at hmul
    linarith
  have htel : ∑ t : Fin T,
      (Real.sqrt (T : ℝ) * igdPrice g c γ xSel (t.1 + 1) H i -
        Real.sqrt (T : ℝ) * igdPrice g c γ xSel t.1 H i) =
      Real.sqrt (T : ℝ) * igdPrice g c γ xSel T H i := by
    rw [Fin.sum_univ_eq_sum_range (n := T)
        (fun n ↦ Real.sqrt (T : ℝ) * igdPrice g c γ xSel (n + 1) H i -
          Real.sqrt (T : ℝ) * igdPrice g c γ xSel n H i),
      Finset.sum_range_sub (fun n ↦ Real.sqrt (T : ℝ) * igdPrice g c γ xSel n H i) T]
    simp
  rw [← Finset.sum_sub_distrib, ← htel]
  exact Finset.sum_le_sum fun t _ ↦ hstep t

omit [MetricSpace Θ] in
/-- When `∑ t, γ t i ≤ c i`, cumulative virtual consumption excess satisfies
`∑ t, g_i(x̃_t; θ_t) - c_i ≤ √T * p_T i`. -/
theorem igd_cum_consumption_sub_cap_le (hT : 1 ≤ T) (g : (Fin k → ℝ) → Θ → Fin m → ℝ)
    {γ : Fin T → Fin m → ℝ} (hγ_cap : ∀ i, ∑ t : Fin T, γ t i ≤ c i)
    (xSel : (Fin m → ℝ) → Θ → Fin k → ℝ) (H : Fin T → Θ) (i : Fin m) :
    (∑ t : Fin T, g (igdVirtualAction g c γ xSel H t) (H t) i) - c i ≤
      Real.sqrt (T : ℝ) * igdPrice g c γ xSel T H i :=
  (sub_le_sub_left (hγ_cap i) _).trans (igd_cum_consumption_sub_sum_gamma_le hT c γ xSel H i)

/-- **Combined Bound II** (Appendix A.5, line 1392): pointwise bound on total virtual-minus-actual
reward loss `∑ t, (f(x̃_t; θ_t) - f(x_t; θ_t)) ≤ m q (q + 1) √T + q m`. -/
theorem igd_virtual_sub_actual_reward_bound (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f)
    (hc : ∀ i, 0 ≤ c i) (hT : 1 ≤ T) {γ : Fin T → Fin m → ℝ}
    (hγ_nonneg : ∀ t i, 0 ≤ γ t i) (hγ_cap : ∀ i, ∑ t : Fin T, γ t i ≤ c i)
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (hxSel_opt : ∀ p θ, f (xSel p θ) θ - ∑ i : Fin m, p i * g (xSel p θ) θ i = dualH X f g p θ)
    (H : Fin T → Θ) :
    ∑ t : Fin T,
        (f (igdVirtualAction g c γ xSel H t) (H t) - f (igdAction g c γ xSel H t) (H t)) ≤
      (m : ℝ) * q * (q + 1) * Real.sqrt (T : ℝ) + q * (m : ℝ) := by
  refine (igd_virtual_sub_actual_reward_le h hf0 hc hxSel_mem H).trans ?_
  have hcoord : ∀ i : Fin m,
      max ((∑ t : Fin T, g (igdVirtualAction g c γ xSel H t) (H t) i) - (c i - 1)) 0 ≤
        (q + 1) * Real.sqrt (T : ℝ) + 1 := fun i ↦ by
    have hcum := igd_cum_consumption_sub_cap_le hT g hγ_cap xSel H i
    have hpT := igd_price_bound h hf0 c hγ_nonneg hT hxSel_mem hxSel_opt T H i
    have hmul : Real.sqrt (T : ℝ) * igdPrice g c γ xSel T H i ≤ Real.sqrt (T : ℝ) * (q + 1) :=
      mul_le_mul_of_nonneg_left hpT (Real.sqrt_nonneg _)
    refine max_le ?_ (by positivity [h.q_pos.le])
    linarith
  calc q * ∑ i : Fin m,
          max ((∑ t : Fin T, g (igdVirtualAction g c γ xSel H t) (H t) i) - (c i - 1)) 0
      ≤ q * ∑ _i : Fin m, ((q + 1) * Real.sqrt (T : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcoord i) h.q_pos.le
    _ = (m : ℝ) * q * (q + 1) * Real.sqrt (T : ℝ) + q * (m : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end PointwiseIGDBounds

/-! ### 4. Fubini Identity and Master IGD Expected-Dual Bound (Reusable for Sections 3–5) -/

section ExpectedIGDBounds

variable {k m T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  {X : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → Θ → ℝ}
  {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {q : ℝ}

/-- Integrability of `H ↦ dualLt (γ t) (P t) (p_t H)` under `Measure.pi P`. -/
theorem integrable_dualLt_igdPrice (h : AssumptionOne X f g q) (c : Fin m → ℝ)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    (γ : Fin T → Fin m → ℝ) {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_meas : Measurable (Function.uncurry xSel))
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X) (t : Fin T) :
    Integrable (fun H ↦ dualLt X f g (γ t) (P t) (igdPrice g c γ xSel t.1 H)) (Measure.pi P) := by
  have hp_meas : Measurable (igdPrice g c γ xSel t.1) :=
    measurable_igdPrice h c γ hxSel_meas hxSel_mem t.1
  have hcont : Continuous (dualLt X f g (γ t) (P t)) := by
    have hfun : dualLt X f g (γ t) (P t) =
        fun p ↦ (∑ i : Fin m, γ t i * p i) + dualLQ X f g (P t) p :=
      funext fun p ↦ dualLt_def X f g (γ t) (P t) p
    rw [hfun]
    exact (continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul (continuous_apply i)).add (continuous_dualLQ h (P t))
  let B : Fin m → ℝ := fun i ↦ ∑ s : Fin T, (1 / Real.sqrt (T : ℝ)) * (1 + |γ s i|)
  have hp_abs : ∀ (H : Fin T → Θ) (i : Fin m), |igdPrice g c γ xSel t.1 H i| ≤ B i := fun H i ↦ by
    rw [abs_of_nonneg (igdPrice_nonneg t.1 H i)]
    exact igdPrice_le_step_sum h c γ hxSel_mem t.1 H i
  refine Integrable.of_bound (hcont.measurable.comp hp_meas).aestronglyMeasurable
    ((∑ i : Fin m, |γ t i| * B i) + (1 + ∑ i : Fin m, B i))
    (Eventually.of_forall fun H ↦ ?_)
  rw [Real.norm_eq_abs, dualLt_def]
  have h1 : |∑ i : Fin m, γ t i * igdPrice g c γ xSel t.1 H i| ≤ ∑ i : Fin m, |γ t i| * B i :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hp_abs H i) (abs_nonneg _))
  have h2 : |dualLQ X f g (P t) (igdPrice g c γ xSel t.1 H)| ≤ 1 + ∑ i : Fin m, B i := by
    rw [dualLQ_def]
    calc |∫ θ, dualH X f g (igdPrice g c γ xSel t.1 H) θ ∂(P t)|
        ≤ ∫ θ, |dualH X f g (igdPrice g c γ xSel t.1 H) θ| ∂(P t) := abs_integral_le_integral_abs
      _ ≤ ∫ _θ, (1 + ∑ i : Fin m, B i) ∂(P t) :=
          integral_mono (integrable_dualH h _ (P t)).abs (integrable_const _) fun θ ↦
            (abs_dualH_le h _ θ).trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ hp_abs H i))
      _ = 1 + ∑ i : Fin m, B i := by simp
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- **Fubini / independence identity for `IGD(γ)`**: because `p_t(H)` depends only on strictly
earlier periods `< t`, `E[L_{P_t}(p_t)] = E[h(p_t; θ_t)]` under `Measure.pi P`. -/
theorem integral_dualLQ_igdPrice_eq (h : AssumptionOne X f g q) (c : Fin m → ℝ)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    (γ : Fin T → Fin m → ℝ) {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_meas : Measurable (Function.uncurry xSel))
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (hxSel_opt : ∀ p θ, f (xSel p θ) θ - ∑ i : Fin m, p i * g (xSel p θ) θ i = dualH X f g p θ)
    (t : Fin T) :
    ∫ H, dualLQ X f g (P t) (igdPrice g c γ xSel t.1 H) ∂(Measure.pi P) =
      ∫ H, dualH X f g (igdPrice g c γ xSel t.1 H) (H t) ∂(Measure.pi P) := by
  classical
  have := h.secondCountableTopology
  let p_t : (Fin T → Θ) → Fin m → ℝ := igdPrice g c γ xSel t.1
  have hp_meas : Measurable p_t := measurable_igdPrice h c γ hxSel_meas hxSel_mem t.1
  let B : Fin m → ℝ := fun i ↦ ∑ s : Fin T, (1 / Real.sqrt (T : ℝ)) * (1 + |γ s i|)
  have hp_abs : ∀ (H : Fin T → Θ) (i : Fin m), |p_t H i| ≤ B i := fun H i ↦ by
    rw [abs_of_nonneg (igdPrice_nonneg t.1 H i)]
    exact igdPrice_le_step_sum h c γ hxSel_mem t.1 H i
  have hdualH_meas : Measurable (fun z : (Fin m → ℝ) × Θ ↦ dualH X f g z.1 z.2) := by
    have heq : (fun z : (Fin m → ℝ) × Θ ↦ dualH X f g z.1 z.2) =
        fun z ↦ f (xSel z.1 z.2) z.2 - ∑ i : Fin m, z.1 i * g (xSel z.1 z.2) z.2 i :=
      funext fun z ↦ (hxSel_opt z.1 z.2).symm
    rw [heq]
    have hf_m : Measurable (fun z : (Fin m → ℝ) × Θ ↦ f (xSel z.1 z.2) z.2) :=
      measurable_comp_continuousOn_closed h.continuousOn_f_prod
        (hxSel_meas.prodMk measurable_snd) fun z ↦ ⟨hxSel_mem z.1 z.2, mem_univ _⟩
    have hg_m : ∀ i : Fin m,
        Measurable (fun z : (Fin m → ℝ) × Θ ↦ z.1 i * g (xSel z.1 z.2) z.2 i) := fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).mul
        (measurable_comp_continuousOn_closed (h.continuousOn_g_prod i)
          (hxSel_meas.prodMk measurable_snd) fun z ↦ ⟨hxSel_mem z.1 z.2, mem_univ _⟩)
    exact hf_m.sub (Finset.measurable_sum Finset.univ fun i _ ↦ hg_m i)
  let u : (Fin T → Θ) × Θ → Fin T → Θ := fun z ↦ Function.update z.1 t z.2
  have hu_meas : Measurable u :=
    Measurable.of_eval fun s ↦ by
      by_cases hst : s = t
      · subst hst; simpa [u] using measurable_snd
      · simp only [u, Function.update_of_ne hst]
        exact (measurable_pi_apply s).comp measurable_fst
  have hΦ_meas : Measurable (fun H : Fin T → Θ ↦ dualH X f g (p_t H) (H t)) :=
    hdualH_meas.comp (hp_meas.prodMk (measurable_pi_apply t))
  have hprod_int : Integrable (fun z : (Fin T → Θ) × Θ ↦ dualH X f g (p_t z.1) z.2)
      ((Measure.pi P).prod (P t)) :=
    Integrable.of_bound
      (hdualH_meas.comp ((hp_meas.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
      (1 + ∑ i : Fin m, B i)
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_dualH_le h (p_t z.1) z.2).trans
          (add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ hp_abs z.1 i)))
  symm
  calc ∫ H, dualH X f g (p_t H) (H t) ∂(Measure.pi P)
      = ∫ H, dualH X f g (p_t H) (H t) ∂(((Measure.pi P).prod (P t)).map u) := by
        rw [measure_pi_map_update P t]
    _ = ∫ z, dualH X f g (p_t (u z)) (u z t) ∂((Measure.pi P).prod (P t)) :=
        integral_map hu_meas.aemeasurable hΦ_meas.aestronglyMeasurable
    _ = ∫ z, dualH X f g (p_t z.1) z.2 ∂((Measure.pi P).prod (P t)) := by
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        simp only [u, p_t, igdPrice_update_self, Function.update_self]
    _ = ∫ H', (∫ θ, dualH X f g (p_t H') θ ∂(P t)) ∂(Measure.pi P) :=
        integral_prod _ hprod_int
    _ = ∫ H', dualLQ X f g (P t) (p_t H') ∂(Measure.pi P) := by
        simp only [dualLQ_def]

/-- **Master IGD expected-dual regret bound** (reused across Sections 3, 4, and 5):
for any product probability measure `P` and any budget allocation `γ ≥ 0` satisfying `∑ t, γ t ≤ c`
and `(∀ t, γ t i ≤ 1) ∨ (∀ t, 1 ≤ γ t i)` for every resource `i`,
`∑ t, E[L_t(p_t)] - E[R_T(IGD(γ))] ≤ (m / 2 + m q (q + 1)) √T + q m`. -/
theorem igd_expected_sub_dualLt_le (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f)
    {c : Fin m → ℝ} (hc : ∀ i, 0 ≤ c i) (hT : 1 ≤ T)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    {γ : Fin T → Fin m → ℝ}
    (hγ_nonneg : ∀ t i, 0 ≤ γ t i) (hγ_cap : ∀ i, ∑ t : Fin T, γ t i ≤ c i)
    (hγ_bound : ∀ i : Fin m, (∀ t : Fin T, γ t i ≤ 1) ∨ (∀ t : Fin T, 1 ≤ γ t i))
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_meas : Measurable (Function.uncurry xSel))
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (hxSel_opt : ∀ p θ, f (xSel p θ) θ - ∑ i : Fin m, p i * g (xSel p θ) θ i = dualH X f g p θ) :
    (∑ t : Fin T, ∫ H, dualLt X f g (γ t) (P t) (igdPrice g c γ xSel t.1 H) ∂(Measure.pi P)) -
        ∫ H, policyReward f H (igdAction g c γ xSel H) ∂(Measure.pi P) ≤
      ((m : ℝ) / 2 + (m : ℝ) * q * (q + 1)) * Real.sqrt (T : ℝ) + q * (m : ℝ) := by
  have := h.secondCountableTopology
  have hp_bound : ∀ (t : Fin T) (H : Fin T → Θ) (i : Fin m),
      |igdPrice g c γ xSel t.1 H i| ≤ q + 1 := fun t H i ↦ by
    rw [abs_of_nonneg (igdPrice_nonneg t.1 H i)]
    exact igd_price_bound h hf0 c hγ_nonneg hT hxSel_mem hxSel_opt t.1 H i
  have hint_lin : ∀ t : Fin T,
      Integrable (fun H ↦ ∑ i : Fin m, γ t i * igdPrice g c γ xSel t.1 H i) (Measure.pi P) :=
    fun t ↦ by
      have hm : Measurable (fun H ↦ ∑ i : Fin m, γ t i * igdPrice g c γ xSel t.1 H i) :=
        Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_const.mul ((measurable_pi_apply i).comp
            (measurable_igdPrice h c γ hxSel_meas hxSel_mem t.1))
      exact Integrable.of_bound hm.aestronglyMeasurable (∑ i : Fin m, |γ t i| * (q + 1))
        (Eventually.of_forall fun H ↦ by
          rw [Real.norm_eq_abs]
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hp_bound t H i) (abs_nonneg _)))
  have hint_LQ : ∀ t : Fin T,
      Integrable (fun H ↦ dualLQ X f g (P t) (igdPrice g c γ xSel t.1 H)) (Measure.pi P) :=
    fun t ↦ by
      have heq : (fun H ↦ dualLQ X f g (P t) (igdPrice g c γ xSel t.1 H)) =
          fun H ↦ dualLt X f g (γ t) (P t) (igdPrice g c γ xSel t.1 H) -
            ∑ i : Fin m, γ t i * igdPrice g c γ xSel t.1 H i :=
        funext fun H ↦ by rw [dualLt_def]; ring
      rw [heq]
      exact (integrable_dualLt_igdPrice h c P γ hxSel_meas hxSel_mem t).sub (hint_lin t)
  have hint_dualH : ∀ t : Fin T,
      Integrable (fun H ↦ dualH X f g (igdPrice g c γ xSel t.1 H) (H t)) (Measure.pi P) :=
    fun t ↦ by
      have hxT_m := measurable_igdVirtualAction h c γ hxSel_meas hxSel_mem t
      have hp_m := measurable_igdPrice h c γ hxSel_meas hxSel_mem t.1
      have hθ_m : Measurable (fun H : Fin T → Θ ↦ H t) := measurable_pi_apply t
      have hmeas : Measurable (fun H ↦ dualH X f g (igdPrice g c γ xSel t.1 H) (H t)) := by
        have heq : (fun H ↦ dualH X f g (igdPrice g c γ xSel t.1 H) (H t)) =
            fun H ↦ f (igdVirtualAction g c γ xSel H t) (H t) -
              ∑ i : Fin m, igdPrice g c γ xSel t.1 H i *
                g (igdVirtualAction g c γ xSel H t) (H t) i :=
          funext fun H ↦ (hxSel_opt _ _).symm
        rw [heq]
        exact (measurable_comp_continuousOn_closed h.continuousOn_f_prod (hxT_m.prodMk hθ_m)
          fun H ↦ ⟨igdVirtualAction_mem_X hxSel_mem H t, mem_univ _⟩).sub
          (Finset.measurable_sum Finset.univ fun i _ ↦
            ((measurable_pi_apply i).comp hp_m).mul
              (measurable_comp_continuousOn_closed (h.continuousOn_g_prod i) (hxT_m.prodMk hθ_m)
                fun H ↦ ⟨igdVirtualAction_mem_X hxSel_mem H t, mem_univ _⟩))
      exact Integrable.of_bound hmeas.aestronglyMeasurable (1 + (m : ℝ) * (q + 1))
        (Eventually.of_forall fun H ↦ by
          rw [Real.norm_eq_abs]
          calc |dualH X f g (igdPrice g c γ xSel t.1 H) (H t)|
              ≤ 1 + ∑ i : Fin m, |igdPrice g c γ xSel t.1 H i| := abs_dualH_le h _ _
            _ ≤ 1 + ∑ _i : Fin m, (q + 1) :=
                add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ hp_bound t H i)
            _ = 1 + (m : ℝ) * (q + 1) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  let term : Fin T → (Fin T → Θ) → ℝ := fun t H ↦
    (∑ i : Fin m, γ t i * igdPrice g c γ xSel t.1 H i) +
      dualH X f g (igdPrice g c γ xSel t.1 H) (H t)
  have hint_term : ∀ t : Fin T, Integrable (term t) (Measure.pi P) :=
    fun t ↦ (hint_lin t).add (hint_dualH t)
  have hterm_eq : ∀ t : Fin T,
      ∫ H, dualLt X f g (γ t) (P t) (igdPrice g c γ xSel t.1 H) ∂(Measure.pi P) =
        ∫ H, term t H ∂(Measure.pi P) := fun t ↦ by
    simp only [dualLt_def, term]
    rw [integral_add (hint_lin t) (hint_LQ t),
      integral_dualLQ_igdPrice_eq h c P γ hxSel_meas hxSel_mem hxSel_opt t,
      ← integral_add (hint_lin t) (hint_dualH t)]
  have hint_rew : Integrable (fun H ↦ policyReward f H (igdAction g c γ xSel H)) (Measure.pi P) :=
    (igdPolicyWithSel h hc γ xSel hxSel_meas hxSel_mem).integrable_policyReward h P
  have hint_sum_lhs : Integrable (fun H ↦ ∑ t : Fin T, term t H) (Measure.pi P) :=
    integrable_finsetSum Finset.univ fun t _ ↦ hint_term t
  have hrew_sub :
      (∑ t : Fin T, ∫ H, dualLt X f g (γ t) (P t) (igdPrice g c γ xSel t.1 H) ∂(Measure.pi P)) -
        ∫ H, policyReward f H (igdAction g c γ xSel H) ∂(Measure.pi P) =
      ∫ H, ((∑ t : Fin T, term t H) - policyReward f H (igdAction g c γ xSel H))
        ∂(Measure.pi P) := by
    simp_rw [hterm_eq]
    rw [← integral_finsetSum Finset.univ fun t _ ↦ hint_term t,
      ← integral_sub hint_sum_lhs hint_rew]
  rw [hrew_sub]
  have hpt : ∀ H : Fin T → Θ,
      (∑ t : Fin T, term t H) - policyReward f H (igdAction g c γ xSel H) ≤
        ((m : ℝ) / 2 + (m : ℝ) * q * (q + 1)) * Real.sqrt (T : ℝ) + q * (m : ℝ) := fun H ↦ by
    have hsplit : (∑ t : Fin T, term t H) - policyReward f H (igdAction g c γ xSel H) =
        (∑ t : Fin T, ∑ i : Fin m,
          igdPrice g c γ xSel t.1 H i *
            (γ t i - g (igdVirtualAction g c γ xSel H t) (H t) i)) +
        ∑ t : Fin T,
          (f (igdVirtualAction g c γ xSel H t) (H t) - f (igdAction g c γ xSel H t) (H t)) := by
      rw [policyReward_def, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hopt : f (igdVirtualAction g c γ xSel H t) (H t) -
          ∑ i : Fin m, igdPrice g c γ xSel t.1 H i *
            g (igdVirtualAction g c γ xSel H t) (H t) i =
          dualH X f g (igdPrice g c γ xSel t.1 H) (H t) :=
        hxSel_opt (igdPrice g c γ xSel t.1 H) (H t)
      have hlin : ∑ i : Fin m, igdPrice g c γ xSel t.1 H i *
            (γ t i - g (igdVirtualAction g c γ xSel H t) (H t) i) =
          (∑ i : Fin m, γ t i * igdPrice g c γ xSel t.1 H i) -
            ∑ i : Fin m, igdPrice g c γ xSel t.1 H i *
              g (igdVirtualAction g c γ xSel H t) (H t) i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      dsimp only [term]
      linarith
    rw [hsplit]
    have hI := igd_telescoping_sum_le h c hT (fun i ↦
      (hγ_bound i).imp (fun hle t ↦ ⟨hγ_nonneg t i, hle t⟩) id) hxSel_mem H
    have hII := igd_virtual_sub_actual_reward_bound h hf0 hc hT hγ_nonneg hγ_cap
      hxSel_mem hxSel_opt H
    linarith
  have hint_le := integral_mono (hint_sum_lhs.sub hint_rew)
    (integrable_const (((m : ℝ) / 2 + (m : ℝ) * q * (q + 1)) * Real.sqrt (T : ℝ) + q * (m : ℝ)))
    hpt
  simpa using hint_le

/-- Convenience specialization of `igd_expected_sub_dualLt_le` when `γ t i ∈ [0, 1]` everywhere. -/
theorem igd_expected_sub_dualLt_le_of_le_one (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f)
    {c : Fin m → ℝ} (hc : ∀ i, 0 ≤ c i) (hT : 1 ≤ T)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    {γ : Fin T → Fin m → ℝ}
    (hγ_nonneg : ∀ t i, 0 ≤ γ t i) (hγ_le_one : ∀ t i, γ t i ≤ 1)
    (hγ_cap : ∀ i, ∑ t : Fin T, γ t i ≤ c i)
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_meas : Measurable (Function.uncurry xSel))
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (hxSel_opt : ∀ p θ, f (xSel p θ) θ - ∑ i : Fin m, p i * g (xSel p θ) θ i = dualH X f g p θ) :
    (∑ t : Fin T, ∫ H, dualLt X f g (γ t) (P t) (igdPrice g c γ xSel t.1 H) ∂(Measure.pi P)) -
        ∫ H, policyReward f H (igdAction g c γ xSel H) ∂(Measure.pi P) ≤
      ((m : ℝ) / 2 + (m : ℝ) * q * (q + 1)) * Real.sqrt (T : ℝ) + q * (m : ℝ) :=
  igd_expected_sub_dualLt_le h hf0 hc hT P hγ_nonneg hγ_cap
    (fun i ↦ Or.inl fun t ↦ hγ_le_one t i) hxSel_meas hxSel_mem hxSel_opt

end ExpectedIGDBounds

/-! ### 5. Theorem `newnonstationtheorem`: `O(√T)` Regret for Known Non-Stationary Distributions -/

section KnownDistributionTheorem

variable {k m T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  {X : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → Θ → ℝ}
  {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {q : ℝ} {c : Fin m → ℝ}

omit [BorelSpace Θ] in
/-- For horizon `T = 0`, every causal policy incurs zero expected regret. -/
theorem expectedRegret_eq_zero_of_T_eq_zero (h : AssumptionOne X f g q) (hc : ∀ i, 0 ≤ c i)
    (P : Fin 0 → Measure Θ) (π : CausalPolicy X g c (T := 0)) :
    expectedRegret X f g c P π = 0 := by
  rw [expectedRegret_def]
  have hzero : ∀ H : Fin 0 → Θ, offlineOptVal X f g c H - policyReward f H (π.act H) = 0 := by
    intro H
    obtain ⟨xs, _, hval⟩ := exists_offlineOptimal h hc H
    rw [← hval, policyReward_def, policyReward_def]
    simp
  simp [hzero]

/-- Explicit `O(√T)` expected regret bound for `IGD(γ)` with any measurable argmax selector and
any optimal budget allocation `γ` relative to a nonnegative dual solution `p*`. -/
theorem expectedRegret_igdPolicyWithSel_le_of_isOptimalAllocation
    (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f) (hc : ∀ i, 0 ≤ c i)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    {pStar : Fin m → ℝ} (hpStar : ∀ i, 0 ≤ pStar i)
    {γ : Fin T → Fin m → ℝ} (hγ : IsOptimalAllocation X f g c P pStar γ)
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_meas : Measurable (Function.uncurry xSel))
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (hxSel_opt : ∀ p θ, f (xSel p θ) θ - ∑ i : Fin m, p i * g (xSel p θ) θ i = dualH X f g p θ) :
    expectedRegret X f g c P (igdPolicyWithSel h hc γ xSel hxSel_meas hxSel_mem) ≤
      ((m : ℝ) / 2 + (m : ℝ) * q * (q + 1)) * Real.sqrt (T : ℝ) + q * (m : ℝ) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT_pos
  · rw [expectedRegret_eq_zero_of_T_eq_zero h hc P]
    have hq_nn : 0 ≤ q := h.q_pos.le
    positivity
  · rw [expectedRegret_eq_sub h hc P]
    have hopt_le : ∫ H, offlineOptVal X f g c H ∂(Measure.pi P) ≤
        ∑ t : Fin T, dualLt X f g (γ t) (P t) pStar := by
      have hprop := prop_uppernew2 h hc P hpStar hγ
      exact hprop.2.2.1.trans (hprop.2.2.2.1.trans hprop.2.2.2.2).le
    have hmin_le : ∀ t : Fin T,
        dualLt X f g (γ t) (P t) pStar ≤
          ∫ H, dualLt X f g (γ t) (P t) (igdPrice g c γ xSel t.1 H) ∂(Measure.pi P) := fun t ↦ by
      have hint : ∫ _H : Fin T → Θ, dualLt X f g (γ t) (P t) pStar ∂(Measure.pi P) ≤
          ∫ H, dualLt X f g (γ t) (P t) (igdPrice g c γ xSel t.1 H) ∂(Measure.pi P) :=
        integral_mono (integrable_const _)
          (integrable_dualLt_igdPrice h c P γ hxSel_meas hxSel_mem t)
          fun H ↦ hγ.isMinOn_dualLt t (igdPrice_nonneg t.1 H)
      simpa using hint
    have hsum_le : ∫ H, offlineOptVal X f g c H ∂(Measure.pi P) ≤
        ∑ t : Fin T,
          ∫ H, dualLt X f g (γ t) (P t) (igdPrice g c γ xSel t.1 H) ∂(Measure.pi P) :=
      hopt_le.trans (Finset.sum_le_sum fun t _ ↦ hmin_le t)
    have hmaster := igd_expected_sub_dualLt_le_of_le_one h hf0 hc hT_pos P
      hγ.gamma_nonneg hγ.gamma_le_one hγ.sum_gamma_le hxSel_meas hxSel_mem hxSel_opt
    change (∫ H, offlineOptVal X f g c H ∂(Measure.pi P)) -
        ∫ H, policyReward f H (igdAction g c γ xSel H) ∂(Measure.pi P) ≤ _
    linarith

/-- Explicit `O(√T)` expected regret bound for the canonical policy `igdPolicy h hc γ` under any
optimal budget allocation `γ`. -/
theorem expectedRegret_igdPolicy_le_of_isOptimalAllocation
    (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f) (hc : ∀ i, 0 ≤ c i)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    {pStar : Fin m → ℝ} (hpStar : ∀ i, 0 ≤ pStar i)
    {γ : Fin T → Fin m → ℝ} (hγ : IsOptimalAllocation X f g c P pStar γ) :
    expectedRegret X f g c P (igdPolicy h hc γ) ≤
      ((m : ℝ) / 2 + (m : ℝ) * q * (q + 1)) * Real.sqrt (T : ℝ) + q * (m : ℝ) :=
  expectedRegret_igdPolicyWithSel_le_of_isOptimalAllocation h hf0 hc P hpStar hγ
    (measurable_canonicalArgmaxSel h) (canonicalArgmaxSel_mem_X h) (canonicalArgmaxSel_opt h)

/-- **Theorem `newnonstationtheorem`** (Section 3.2, Appendix A.5): for any known non-stationary
product distribution `P = (P_1, ..., P_T)`, there exist a bounded dual minimizer `p* ∈ [0, q]^m`
and an optimal budget allocation `γ` such that `IGD(γ)` achieves expected regret (and singleton
worst-case regret) at most `(m / 2 + m q (q + 1)) √T + q m`. -/
theorem thm_newnonstationtheorem (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f)
    (hc : ∀ i, 0 ≤ c i) (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)] :
    ∃ (pStar : Fin m → ℝ) (γ : Fin T → Fin m → ℝ),
      (∀ i, pStar i ∈ Icc 0 q) ∧
      IsMinOn (dualL X f g c P) {p | ∀ i, 0 ≤ p i} pStar ∧
      IsOptimalAllocation X f g c P pStar γ ∧
      expectedRegret X f g c P (igdPolicy h hc γ) ≤
        ((m : ℝ) / 2 + (m : ℝ) * q * (q + 1)) * Real.sqrt (T : ℝ) + q * (m : ℝ) ∧
      worstCaseRegret X f g c {P} (igdPolicy h hc γ) ≤
        ((m : ℝ) / 2 + (m : ℝ) * q * (q + 1)) * Real.sqrt (T : ℝ) + q * (m : ℝ) := by
  obtain ⟨pStar, γ, hpStar_box, hmin, hγ⟩ :=
    exists_dualL_minimizer_and_optimalAllocation h hf0 hc P
  have hreg := expectedRegret_igdPolicy_le_of_isOptimalAllocation h hf0 hc P
    (fun i ↦ (hpStar_box i).1) hγ
  have hwc : worstCaseRegret X f g c {P} (igdPolicy h hc γ) ≤
      ((m : ℝ) / 2 + (m : ℝ) * q * (q + 1)) * Real.sqrt (T : ℝ) + q * (m : ℝ) :=
    worstCaseRegret_le (Set.singleton_nonempty P) fun P' hP' ↦ by
      rw [Set.mem_singleton_iff.mp hP']
      exact hreg
  exact ⟨pStar, γ, hpStar_box, hmin, hγ, hreg, hwc⟩

/-- Asymptotic `O(√T)` form of **Theorem `newnonstationtheorem`**: there exists a constant `C ≥ 0`
(depending only on `m` and `q`, independent of `T`, `c`, and `P`) such that for every horizon
`T ≥ 1`, every capacity vector `c ≥ 0`, and every distribution profile `P`, `IGD(γ)` with an
optimal allocation `γ` achieves regret at most `C √T`. -/
theorem thm_newnonstationtheorem_O_sqrt (h : AssumptionOne X f g q) (hf0 : ZeroActionNonneg f) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : ℕ), 1 ≤ T →
        ∀ (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i)
          (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)],
          ∃ (pStar : Fin m → ℝ) (γ : Fin T → Fin m → ℝ),
            IsOptimalAllocation X f g c P pStar γ ∧
            expectedRegret X f g c P (igdPolicy h hc γ) ≤ C * Real.sqrt (T : ℝ) ∧
            worstCaseRegret X f g c {P} (igdPolicy h hc γ) ≤ C * Real.sqrt (T : ℝ) := by
  refine ⟨(m : ℝ) / 2 + (m : ℝ) * q * (q + 1) + q * (m : ℝ), by positivity [h.q_pos.le], ?_⟩
  intro T hT c hc P _
  obtain ⟨pStar, γ, _, _, hγ, hreg, hwc⟩ := thm_newnonstationtheorem h hf0 hc P
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (T : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hT)
  have hqm : q * (m : ℝ) ≤ q * (m : ℝ) * Real.sqrt (T : ℝ) := by
    have hnn : 0 ≤ q * (m : ℝ) := mul_nonneg h.q_pos.le (Nat.cast_nonneg m)
    nlinarith
  have hbd : ((m : ℝ) / 2 + (m : ℝ) * q * (q + 1)) * Real.sqrt (T : ℝ) + q * (m : ℝ) ≤
      ((m : ℝ) / 2 + (m : ℝ) * q * (q + 1) + q * (m : ℝ)) * Real.sqrt (T : ℝ) := by
    linarith
  exact ⟨pStar, γ, hγ, hreg.trans hbd, hwc.trans hbd⟩

end KnownDistributionTheorem

end Papers.arxiv_2012_06961
