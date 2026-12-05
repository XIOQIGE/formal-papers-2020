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

public import Papers.arxiv_2012_06961.DualAndWasserstein

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.OptimalTransport.Coupling

/-!
# Static Policies and Linear Instance Setup (Section 6.2)

Formalizes Definition 1 (randomized static policies with budget-clipped execution),
feasibility/causality/measurability of static policies, and the 1-resource linear instance
`(staticX, staticF, staticG, staticCap)` with its Wasserstein deviation bound for Proposition 4.

## Main declarations

* Static policies: `StaticPolicy`, `staticRemCap`, `staticAct`, `offlineFeasible_staticAct`,
  `staticAct_eq_rule_of_lt_cap`, `staticAct_causal`, `measurable_staticAct`,
  `StaticPolicy.toCausalPolicy`, `expectedStaticReward`, `staticPubRegret`.
* Linear 1-resource instance: `staticX`, `staticF`, `staticG`, `staticCap`,
  `assumptionOne_static`, `zeroActionNonneg_static`, `dualH_static`, `clamp01`, `unifIcc01`,
  `isProbabilityMeasure_unifIcc01`, `staticOne`, `staticDist`, `isProbabilityMeasure_staticDist`,
  `staticPrior`, `staticShifted`, `pubVal_staticShifted_ge`, `pubVal_staticPrior`,
  `wDist_staticDist_le`, `wbdb_staticShifted_le`.

## Source correspondence

Formalizes Definition `\ref{def:staticpolicy}` and the construction in Appendix
`\ref{pfprop:static}` of `arXiv:2012.06961`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2012_06961

/-! ### 1. Static Policies and Budget-Clipped Execution (Definition 1) -/

/-- A (possibly randomized) static policy described by time-dependent measurable decision rules
`rule ω t θ ∈ X` that do not depend on the realized resource consumption trajectory. -/
structure StaticPolicy {k m T : ℕ} {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    (X : Set (Fin k → ℝ)) (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (c : Fin m → ℝ) where
  /-- Possibly randomized time-dependent decision rule `h_t^π(θ)`. -/
  rule : Ω → Fin T → Θ → Fin k → ℝ
  /-- Joint measurability of `(ω, θ) ↦ rule ω t θ` for each period `t`. -/
  measurable_rule : ∀ t, Measurable (Function.uncurry (fun ω θ ↦ rule ω t θ))
  /-- Every proposed action belongs to the action set `X`. -/
  mem_X : ∀ ω t θ, rule ω t θ ∈ X

/-- Remaining resource capacity before period `n` under budget-clipped execution of a static
policy `π`. -/
@[expose]
noncomputable def staticRemCap {k m T : ℕ} {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {X : Set (Fin k → ℝ)} (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (c : Fin m → ℝ)
    (π : StaticPolicy X g c (T := T) (Ω := Ω) (Θ := Θ)) (ω : Ω) (H : Fin T → Θ) :
    ℕ → Fin m → ℝ
  | 0 => c
  | n + 1 =>
    if h : n < T then
      let rem := staticRemCap g c π ω H n
      let t : Fin T := ⟨n, h⟩
      let x := π.rule ω t (H t)
      if ∀ i : Fin m, g x (H t) i ≤ rem i then
        fun i ↦ rem i - g x (H t) i
      else
        rem
    else
      staticRemCap g c π ω H n

@[simp]
lemma staticRemCap_zero {k m T : ℕ} {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {X : Set (Fin k → ℝ)} (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (c : Fin m → ℝ)
    (π : StaticPolicy X g c (T := T) (Ω := Ω) (Θ := Θ)) (ω : Ω) (H : Fin T → Θ) :
    staticRemCap g c π ω H 0 = c := rfl

lemma staticRemCap_succ_of_lt {k m T : ℕ} {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {X : Set (Fin k → ℝ)} (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (c : Fin m → ℝ)
    (π : StaticPolicy X g c (T := T) (Ω := Ω) (Θ := Θ)) (ω : Ω) (H : Fin T → Θ)
    {n : ℕ} (hn : n < T) :
    staticRemCap g c π ω H (n + 1) =
      if ∀ i : Fin m, g (π.rule ω ⟨n, hn⟩ (H ⟨n, hn⟩)) (H ⟨n, hn⟩) i ≤
          staticRemCap g c π ω H n i then
        fun i ↦ staticRemCap g c π ω H n i -
          g (π.rule ω ⟨n, hn⟩ (H ⟨n, hn⟩)) (H ⟨n, hn⟩) i
      else
        staticRemCap g c π ω H n := by
  simp only [staticRemCap, hn, ↓reduceDIte]

lemma staticRemCap_succ_of_ge {k m T : ℕ} {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {X : Set (Fin k → ℝ)} (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (c : Fin m → ℝ)
    (π : StaticPolicy X g c (T := T) (Ω := Ω) (Θ := Θ)) (ω : Ω) (H : Fin T → Θ)
    {n : ℕ} (hn : ¬ n < T) :
    staticRemCap g c π ω H (n + 1) = staticRemCap g c π ω H n := by
  simp only [staticRemCap, hn, ↓reduceDIte]

/-- Executed action at period `t` under budget-clipped execution of a static policy `π`: takes
`π.rule ω t (H t)` if all resource constraints hold against `staticRemCap`, and `0` otherwise. -/
@[expose]
noncomputable def staticAct {k m T : ℕ} {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {X : Set (Fin k → ℝ)} (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (c : Fin m → ℝ)
    (π : StaticPolicy X g c (T := T) (Ω := Ω) (Θ := Θ)) (ω : Ω) (H : Fin T → Θ)
    (t : Fin T) : Fin k → ℝ :=
  if ∀ i : Fin m, g (π.rule ω t (H t)) (H t) i ≤ staticRemCap g c π ω H t.1 i then
    π.rule ω t (H t)
  else
    0

lemma staticAct_def {k m T : ℕ} {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {X : Set (Fin k → ℝ)} (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (c : Fin m → ℝ)
    (π : StaticPolicy X g c (T := T) (Ω := Ω) (Θ := Θ)) (ω : Ω) (H : Fin T → Θ)
    (t : Fin T) :
    staticAct g c π ω H t =
      if ∀ i : Fin m, g (π.rule ω t (H t)) (H t) i ≤ staticRemCap g c π ω H t.1 i then
        π.rule ω t (H t)
      else
        0 := rfl

section StaticPolicyProps

variable {k m T : ℕ} {Ω Θ : Type*} [MeasurableSpace Ω]
  [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  {X : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → Θ → ℝ}
  {g : (Fin k → ℝ) → Θ → Fin m → ℝ} {q : ℝ} {c : Fin m → ℝ}

omit [MetricSpace Θ] [BorelSpace Θ] in
/-- Remaining capacity stays nonnegative at every step when initial capacity is nonnegative. -/
lemma staticRemCap_nonneg (hc : ∀ i, 0 ≤ c i)
    (π : StaticPolicy X g c (T := T) (Ω := Ω) (Θ := Θ)) (ω : Ω) (H : Fin T → Θ)
    (n : ℕ) (i : Fin m) :
    0 ≤ staticRemCap g c π ω H n i := by
  classical
  induction n with
  | zero => exact hc i
  | succ n ih =>
    by_cases hn : n < T
    · rw [staticRemCap_succ_of_lt g c π ω H hn]
      split_ifs with hfit
      · exact sub_nonneg.mpr (hfit i)
      · exact ih
    · rw [staticRemCap_succ_of_ge g c π ω H hn]
      exact ih

omit [BorelSpace Θ] [MeasurableSpace Θ] in
private lemma staticRemCap_add_sum (h : AssumptionOne X f g q)
    [MeasurableSpace Θ]
    (π : StaticPolicy X g c (T := T) (Ω := Ω) (Θ := Θ)) (ω : Ω) (H : Fin T → Θ)
    {n : ℕ} (hn : n ≤ T) (i : Fin m) :
    staticRemCap g c π ω H n i +
      ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t.1 < n),
        g (staticAct g c π ω H t) (H t) i = c i := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    have hlt : n < T := Nat.lt_of_succ_le hn
    have hle : n ≤ T := Nat.le_of_lt hlt
    let t₀ : Fin T := ⟨n, hlt⟩
    have hfilt : Finset.univ.filter (fun t : Fin T ↦ t.1 < n + 1) =
        insert t₀ (Finset.univ.filter (fun t : Fin T ↦ t.1 < n)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, t₀]
      omega
    have hnotmem : t₀ ∉ Finset.univ.filter (fun t : Fin T ↦ t.1 < n) := by
      simp [t₀]
    rw [hfilt, Finset.sum_insert hnotmem, staticRemCap_succ_of_lt g c π ω H hlt, staticAct_def]
    have ih' := ih hle
    by_cases hfit : ∀ j : Fin m,
        g (π.rule ω ⟨n, hlt⟩ (H ⟨n, hlt⟩)) (H ⟨n, hlt⟩) j ≤ staticRemCap g c π ω H n j
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hfit hnot,
        ite_eq_left_iff.mpr fun hnot ↦ absurd hfit hnot]
      change staticRemCap g c π ω H n i - g (π.rule ω t₀ (H t₀)) (H t₀) i +
          (g (π.rule ω t₀ (H t₀)) (H t₀) i +
            ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t.1 < n),
              g (staticAct g c π ω H t) (H t) i) = c i
      linarith
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hfit,
        ite_eq_right_iff.mpr fun hp ↦ absurd hp hfit, h.g_zero (H t₀) i, zero_add]
      exact ih'

omit [BorelSpace Θ] in
/-- Every executed action of a static policy belongs to `X`. -/
lemma staticAct_mem_X (h : AssumptionOne X f g q)
    (π : StaticPolicy X g c (T := T) (Ω := Ω) (Θ := Θ)) (ω : Ω) (H : Fin T → Θ)
    (t : Fin T) :
    staticAct g c π ω H t ∈ X := by
  classical
  rw [staticAct_def]
  split_ifs
  · exact π.mem_X ω t (H t)
  · exact h.zero_mem_X

omit [BorelSpace Θ] in
/-- Budget-clipped execution of a static policy is always offline feasible. -/
theorem offlineFeasible_staticAct (h : AssumptionOne X f g q) (hc : ∀ i, 0 ≤ c i)
    (π : StaticPolicy X g c (T := T) (Ω := Ω) (Θ := Θ)) (ω : Ω) (H : Fin T → Θ) :
    offlineFeasible X g c H (staticAct g c π ω H) := by
  refine offlineFeasible_iff.mpr ⟨fun t ↦ staticAct_mem_X h π ω H t, fun i ↦ ?_⟩
  have hsum := staticRemCap_add_sum h π ω H (le_refl T) i
  have hfilt : Finset.univ.filter (fun t : Fin T ↦ t.1 < T) = Finset.univ := by
    ext t; simp
  rw [hfilt] at hsum
  linarith [staticRemCap_nonneg hc π ω H T i]

omit [BorelSpace Θ] in
/-- Lower bound on remaining capacity after `n` periods: each period consumes at most `1` unit
of every resource. -/
lemma staticRemCap_ge_sub (h : AssumptionOne X f g q)
    (π : StaticPolicy X g c (T := T) (Ω := Ω) (Θ := Θ)) (ω : Ω) (H : Fin T → Θ)
    (n : ℕ) (i : Fin m) :
    c i - (n : ℝ) ≤ staticRemCap g c π ω H n i := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    by_cases hn : n < T
    · rw [staticRemCap_succ_of_lt g c π ω H hn]
      split_ifs with hfit
      · have hg1 : g (π.rule ω ⟨n, hn⟩ (H ⟨n, hn⟩)) (H ⟨n, hn⟩) i ≤ 1 :=
          h.g_le_one _ (π.mem_X ω ⟨n, hn⟩ (H ⟨n, hn⟩)) _ i
        change c i - ((n : ℝ) + 1) ≤
          staticRemCap g c π ω H n i - g (π.rule ω ⟨n, hn⟩ (H ⟨n, hn⟩)) (H ⟨n, hn⟩) i
        linarith
      · linarith
    · rw [staticRemCap_succ_of_ge g c π ω H hn]
      linarith

omit [BorelSpace Θ] in
/-- Whenever `t.1 + 1 ≤ c i` for every resource `i`, the budget constraint cannot be violated at
period `t`, so `staticAct` executes `π.rule ω t (H t)` verbatim. -/
theorem staticAct_eq_rule_of_lt_cap (h : AssumptionOne X f g q)
    (π : StaticPolicy X g c (T := T) (Ω := Ω) (Θ := Θ)) (ω : Ω) (H : Fin T → Θ)
    {t : Fin T} (ht : ∀ i, (t.1 : ℝ) + 1 ≤ c i) :
    staticAct g c π ω H t = π.rule ω t (H t) := by
  classical
  rw [staticAct_def]
  refine ite_eq_left_iff.mpr fun hnot ↦ False.elim <| hnot fun i ↦ ?_
  have hg1 : g (π.rule ω t (H t)) (H t) i ≤ 1 := h.g_le_one _ (π.mem_X ω t (H t)) _ i
  have hrem := staticRemCap_ge_sub h π ω H t.1 i
  linarith [ht i]

omit [MetricSpace Θ] [BorelSpace Θ] in
private lemma staticRemCap_causal
    (π : StaticPolicy X g c (T := T) (Ω := Ω) (Θ := Θ)) (ω : Ω)
    {H₁ H₂ : Fin T → Θ} {n : ℕ} (hH : ∀ s : Fin T, s.1 < n → H₁ s = H₂ s) :
    staticRemCap g c π ω H₁ n = staticRemCap g c π ω H₂ n := by
  classical
  induction n with
  | zero => rfl
  | succ n ih =>
    have ih' : staticRemCap g c π ω H₁ n = staticRemCap g c π ω H₂ n :=
      ih fun s hs ↦ hH s (Nat.lt_succ_of_lt hs)
    by_cases hn : n < T
    · have hHt : H₁ ⟨n, hn⟩ = H₂ ⟨n, hn⟩ := hH ⟨n, hn⟩ (Nat.lt_succ_self n)
      rw [staticRemCap_succ_of_lt g c π ω H₁ hn, staticRemCap_succ_of_lt g c π ω H₂ hn, ih', hHt]
    · rw [staticRemCap_succ_of_ge g c π ω H₁ hn, staticRemCap_succ_of_ge g c π ω H₂ hn]
      exact ih'

omit [MetricSpace Θ] [BorelSpace Θ] in
/-- Budget-clipped execution of a static policy is causal. -/
theorem staticAct_causal
    (π : StaticPolicy X g c (T := T) (Ω := Ω) (Θ := Θ)) (ω : Ω)
    (t : Fin T) {H₁ H₂ : Fin T → Θ} (hH : ∀ s : Fin T, s ≤ t → H₁ s = H₂ s) :
    staticAct g c π ω H₁ t = staticAct g c π ω H₂ t := by
  have hrem : staticRemCap g c π ω H₁ t.1 = staticRemCap g c π ω H₂ t.1 :=
    staticRemCap_causal π ω fun s hs ↦ hH s (le_of_lt hs)
  have hHt : H₁ t = H₂ t := hH t le_rfl
  rw [staticAct_def, staticAct_def, hrem, hHt]

private lemma measurable_staticRemCap (h : AssumptionOne X f g q)
    (π : StaticPolicy X g c (T := T) (Ω := Ω) (Θ := Θ)) (n : ℕ) :
    Measurable (fun z : Ω × (Fin T → Θ) ↦ staticRemCap g c π z.1 z.2 n) := by
  classical
  have := h.secondCountableTopology
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    by_cases hn : n < T
    · let t : Fin T := ⟨n, hn⟩
      have hrule : Measurable (fun z : Ω × (Fin T → Θ) ↦ π.rule z.1 t (z.2 t)) :=
        (π.measurable_rule t).comp
          (measurable_fst.prodMk ((measurable_pi_apply t).comp measurable_snd))
      have hg : ∀ i : Fin m, Measurable (fun z : Ω × (Fin T → Θ) ↦
          g (π.rule z.1 t (z.2 t)) (z.2 t) i) := fun i ↦
        measurable_comp_continuousOn_closed (h.continuousOn_g_prod i)
          (hrule.prodMk ((measurable_pi_apply t).comp measurable_snd))
          fun z ↦ ⟨π.mem_X z.1 t (z.2 t), mem_univ _⟩
      have hset : MeasurableSet {z : Ω × (Fin T → Θ) |
          ∀ i : Fin m, g (π.rule z.1 t (z.2 t)) (z.2 t) i ≤ staticRemCap g c π z.1 z.2 n i} := by
        have heq : {z : Ω × (Fin T → Θ) |
            ∀ i : Fin m, g (π.rule z.1 t (z.2 t)) (z.2 t) i ≤ staticRemCap g c π z.1 z.2 n i} =
            ⋂ i : Fin m, {z | g (π.rule z.1 t (z.2 t)) (z.2 t) i ≤
              staticRemCap g c π z.1 z.2 n i} := by
          ext z; simp
        rw [heq]
        exact MeasurableSet.iInter fun i ↦
          measurableSet_le (hg i) ((measurable_pi_apply i).comp ih)
      have hsub : Measurable (fun z : Ω × (Fin T → Θ) ↦ fun i : Fin m ↦
          staticRemCap g c π z.1 z.2 n i - g (π.rule z.1 t (z.2 t)) (z.2 t) i) :=
        Measurable.of_eval fun i ↦ ((measurable_pi_apply i).comp ih).sub (hg i)
      have hfun : (fun z : Ω × (Fin T → Θ) ↦ staticRemCap g c π z.1 z.2 (n + 1)) =
          fun z ↦ if z ∈ {z' : Ω × (Fin T → Θ) |
            ∀ i : Fin m, g (π.rule z'.1 t (z'.2 t)) (z'.2 t) i ≤ staticRemCap g c π z'.1 z'.2 n i}
          then (fun i ↦ staticRemCap g c π z.1 z.2 n i - g (π.rule z.1 t (z.2 t)) (z.2 t) i)
          else staticRemCap g c π z.1 z.2 n := by
        ext z i
        simp only [mem_ofPred_eq, staticRemCap_succ_of_lt g c π z.1 z.2 hn]
        split_ifs <;> rfl
      rw [hfun]
      exact Measurable.ite hset hsub ih
    · have hfun : (fun z : Ω × (Fin T → Θ) ↦ staticRemCap g c π z.1 z.2 (n + 1)) =
          fun z ↦ staticRemCap g c π z.1 z.2 n := by
        ext z i
        rw [staticRemCap_succ_of_ge g c π z.1 z.2 hn]
      rw [hfun]
      exact ih

/-- Joint measurability of the executed action `(ω, H) ↦ staticAct g c π ω H t` at each period. -/
theorem measurable_staticAct_apply (h : AssumptionOne X f g q)
    (π : StaticPolicy X g c (T := T) (Ω := Ω) (Θ := Θ)) (t : Fin T) :
    Measurable (fun z : Ω × (Fin T → Θ) ↦ staticAct g c π z.1 z.2 t) := by
  classical
  have := h.secondCountableTopology
  have hrule : Measurable (fun z : Ω × (Fin T → Θ) ↦ π.rule z.1 t (z.2 t)) :=
    (π.measurable_rule t).comp (measurable_fst.prodMk ((measurable_pi_apply t).comp measurable_snd))
  have hrem := measurable_staticRemCap h π t.1
  have hg : ∀ i : Fin m, Measurable (fun z : Ω × (Fin T → Θ) ↦
      g (π.rule z.1 t (z.2 t)) (z.2 t) i) := fun i ↦
    measurable_comp_continuousOn_closed (h.continuousOn_g_prod i)
      (hrule.prodMk ((measurable_pi_apply t).comp measurable_snd))
      fun z ↦ ⟨π.mem_X z.1 t (z.2 t), mem_univ _⟩
  have hset : MeasurableSet {z : Ω × (Fin T → Θ) |
      ∀ i : Fin m, g (π.rule z.1 t (z.2 t)) (z.2 t) i ≤ staticRemCap g c π z.1 z.2 t.1 i} := by
    have heq : {z : Ω × (Fin T → Θ) |
        ∀ i : Fin m, g (π.rule z.1 t (z.2 t)) (z.2 t) i ≤ staticRemCap g c π z.1 z.2 t.1 i} =
        ⋂ i : Fin m, {z | g (π.rule z.1 t (z.2 t)) (z.2 t) i ≤
          staticRemCap g c π z.1 z.2 t.1 i} := by
      ext z; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le (hg i) ((measurable_pi_apply i).comp hrem)
  have hfun : (fun z : Ω × (Fin T → Θ) ↦ staticAct g c π z.1 z.2 t) =
      fun z ↦ if z ∈ {z' : Ω × (Fin T → Θ) |
        ∀ i : Fin m, g (π.rule z'.1 t (z'.2 t)) (z'.2 t) i ≤ staticRemCap g c π z'.1 z'.2 t.1 i}
      then π.rule z.1 t (z.2 t) else 0 := by
    ext z j
    simp only [mem_ofPred_eq, staticAct_def]
  rw [hfun]
  exact Measurable.ite hset hrule measurable_const

/-- Joint measurability of the executed trajectory `(ω, H) ↦ staticAct g c π ω H`. -/
theorem measurable_staticAct (h : AssumptionOne X f g q)
    (π : StaticPolicy X g c (T := T) (Ω := Ω) (Θ := Θ)) :
    Measurable (fun z : Ω × (Fin T → Θ) ↦ staticAct g c π z.1 z.2) :=
  Measurable.of_eval fun t ↦ measurable_staticAct_apply h π t

/-- Fixing the internal randomness `ω` of a static policy produces a deterministic causal policy. -/
@[expose]
noncomputable def StaticPolicy.toCausalPolicy (h : AssumptionOne X f g q) (hc : ∀ i, 0 ≤ c i)
    (π : StaticPolicy X g c (T := T) (Ω := Ω) (Θ := Θ)) (ω : Ω) :
    CausalPolicy X g c (T := T) (Θ := Θ) where
  act := staticAct g c π ω
  measurable_act t :=
    (measurable_staticAct_apply h π t).comp (measurable_const.prodMk measurable_id)
  causal t _ _ hH := staticAct_causal π ω t hH
  feasible H := offlineFeasible_staticAct h hc π ω H

@[simp]
lemma StaticPolicy.toCausalPolicy_act (h : AssumptionOne X f g q) (hc : ∀ i, 0 ≤ c i)
    (π : StaticPolicy X g c (T := T) (Ω := Ω) (Θ := Θ)) (ω : Ω) (H : Fin T → Θ) :
    (π.toCausalPolicy h hc ω).act H = staticAct g c π ω H := rfl

end StaticPolicyProps

/-- Expected total reward of a (possibly randomized) static policy `π` with internal randomness
law `ν` under parameter distribution profile `P`. -/
noncomputable def expectedStaticReward {k m T : ℕ} {Ω Θ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Θ]
    (X : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → Θ → ℝ)
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (c : Fin m → ℝ)
    (P : Fin T → Measure Θ) (ν : Measure Ω)
    (π : StaticPolicy X g c (T := T) (Ω := Ω) (Θ := Θ)) : ℝ :=
  ∫ z, policyReward f z.2 (staticAct g c π z.1 z.2) ∂(ν.prod (Measure.pi P))

lemma expectedStaticReward_def {k m T : ℕ} {Ω Θ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Θ]
    (X : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → Θ → ℝ)
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (c : Fin m → ℝ)
    (P : Fin T → Measure Θ) (ν : Measure Ω)
    (π : StaticPolicy X g c (T := T) (Ω := Ω) (Θ := Θ)) :
    expectedStaticReward X f g c P ν π =
      ∫ z, policyReward f z.2 (staticAct g c π z.1 z.2) ∂(ν.prod (Measure.pi P)) := by
  unfold expectedStaticReward
  rfl

/-- Regret of a static policy `π` relative to the deterministic upper bound `pubVal`. -/
noncomputable def staticPubRegret {k m T : ℕ} {Ω Θ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Θ]
    (X : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → Θ → ℝ)
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (c : Fin m → ℝ)
    (P : Fin T → Measure Θ) (ν : Measure Ω)
    (π : StaticPolicy X g c (T := T) (Ω := Ω) (Θ := Θ)) : ℝ :=
  pubVal X f g c P - expectedStaticReward X f g c P ν π

lemma staticPubRegret_def {k m T : ℕ} {Ω Θ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Θ]
    (X : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → Θ → ℝ)
    (g : (Fin k → ℝ) → Θ → Fin m → ℝ) (c : Fin m → ℝ)
    (P : Fin T → Measure Θ) (ν : Measure Ω)
    (π : StaticPolicy X g c (T := T) (Ω := Ω) (Θ := Θ)) :
    staticPubRegret X f g c P ν π =
      pubVal X f g c P - expectedStaticReward X f g c P ν π := by
  unfold staticPubRegret
  rfl

/-! ### 2. Linear 1-Resource Instance for Proposition 4 -/

/-- One-dimensional action box `[0, 1] ⊆ ℝ¹` for Proposition 4 and the bid-price example. -/
@[expose]
def staticX : Set (Fin 1 → ℝ) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}

@[simp]
lemma mem_staticX_iff {x : Fin 1 → ℝ} : x ∈ staticX ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 := Iff.rfl

/-- Linear reward function `f(x; θ) = θ · x₀` on `Θ = [0, 1]`. -/
@[expose]
def staticF (x : Fin 1 → ℝ) (θ : Set.Icc (0 : ℝ) 1) : ℝ := θ.1 * x 0

@[simp]
lemma staticF_apply (x : Fin 1 → ℝ) (θ : Set.Icc (0 : ℝ) 1) :
    staticF x θ = θ.1 * x 0 := rfl

/-- Unit resource consumption function `g(x; θ) = x₀`. -/
@[expose]
def staticG (x : Fin 1 → ℝ) (_θ : Set.Icc (0 : ℝ) 1) (_i : Fin 1) : ℝ := x 0

@[simp]
lemma staticG_apply (x : Fin 1 → ℝ) (θ : Set.Icc (0 : ℝ) 1) (i : Fin 1) :
    staticG x θ i = x 0 := rfl

/-- Initial capacity `c_T = ⌊3T / 4⌋` for Proposition 4. -/
@[expose]
def staticCap (T : ℕ) : Fin 1 → ℝ := fun _ ↦ (((3 * T) / 4 : ℕ) : ℝ)

@[simp]
lemma staticCap_apply (T : ℕ) (i : Fin 1) :
    staticCap T i = (((3 * T) / 4 : ℕ) : ℝ) := rfl

/-- The 1-resource linear instance `(staticX, staticF, staticG)` satisfies `AssumptionOne` with
ratio bound `q = 1`. -/
theorem assumptionOne_static : AssumptionOne staticX staticF staticG 1 where
  compact_X := by
    have hpi : staticX = Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1) := by
      ext x
      simp only [mem_staticX_iff, Set.mem_pi, mem_univ, mem_Icc, forall_true_left,
        Fin.forall_fin_one]
    rw [hpi]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  convex_X := by
    have hpi : staticX = Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1) := by
      ext x
      simp only [mem_staticX_iff, Set.mem_pi, mem_univ, mem_Icc, forall_true_left,
        Fin.forall_fin_one]
    rw [hpi]
    exact convex_pi fun _ _ ↦ convex_Icc 0 1
  zero_mem_X := mem_staticX_iff.mpr ⟨le_rfl, zero_le_one⟩
  cont_f θ := (continuous_const.mul (continuous_apply 0)).continuousOn
  cont_g _ _ := (continuous_apply 0).continuousOn
  dist_eq_rho θ₁ θ₂ := by
    rw [rhoDist_def, Subtype.dist_eq, Real.dist_eq]
    have hpt : ∀ x : Fin 1 → ℝ, pointSupDiff staticF staticG θ₁ θ₂ x = |θ₁.1 - θ₂.1| * |x 0| :=
      fun x ↦ by
        rw [pointSupDiff_def]
        have hg0 : ((Finset.univ.sup fun i : Fin 1 ↦ ‖staticG x θ₁ i - staticG x θ₂ i‖₊ : ℝ≥0) :
            ℝ) = 0 := by
          simp
        rw [hg0, max_eq_left (abs_nonneg _), staticF_apply, staticF_apply, ← sub_mul, abs_mul]
    have hgre : IsGreatest (pointSupDiff staticF staticG θ₁ θ₂ '' staticX) |θ₁.1 - θ₂.1| := by
      refine ⟨⟨fun _ ↦ 1, mem_staticX_iff.mpr ⟨zero_le_one, le_rfl⟩, by rw [hpt]; simp⟩, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [mem_staticX_iff] at hx
      rw [hpt, abs_of_nonneg hx.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hx.2
    exact hgre.csSup_eq.symm
  abs_f_le_one x hx θ := by
    rw [mem_staticX_iff] at hx
    rw [staticF_apply, abs_mul, abs_of_nonneg θ.2.1, abs_of_nonneg hx.1]
    simpa only [one_mul] using mul_le_mul θ.2.2 hx.2 hx.1 zero_le_one
  g_nonneg _ hx _ _ := (mem_staticX_iff.mp hx).1
  g_le_one _ hx _ _ := (mem_staticX_iff.mp hx).2
  g_zero _ _ := rfl
  q_pos := zero_lt_one
  f_le_q_mul_g x hx θ _ _ := by
    rw [staticF_apply, staticG_apply, one_mul]
    exact mul_le_of_le_one_left (mem_staticX_iff.mp hx).1 θ.2.2
  concave_f θ := by
    refine ⟨?_, fun x _ y _ a b _ _ _ ↦ ?_⟩
    · have hpi : staticX = Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1) := by
        ext x
        simp only [mem_staticX_iff, Set.mem_pi, mem_univ, mem_Icc, forall_true_left,
          Fin.forall_fin_one]
      rw [hpi]
      exact convex_pi fun _ _ ↦ convex_Icc 0 1
    · simp only [staticF_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
  convex_g _ _ := by
    refine ⟨?_, fun x _ y _ a b _ _ _ ↦ ?_⟩
    · have hpi : staticX = Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1) := by
        ext x
        simp only [mem_staticX_iff, Set.mem_pi, mem_univ, mem_Icc, forall_true_left,
          Fin.forall_fin_one]
      rw [hpi]
      exact convex_pi fun _ _ ↦ convex_Icc 0 1
    · simp only [staticG_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith

/-- The 1-resource linear instance satisfies `ZeroActionNonneg`. -/
theorem zeroActionNonneg_static : ZeroActionNonneg staticF :=
  zeroActionNonneg_iff.mpr fun _ ↦ by simp

/-- Pointwise dual function `dualH` for the 1-resource linear instance. -/
theorem dualH_static (p : Fin 1 → ℝ) (θ : Set.Icc (0 : ℝ) 1) :
    dualH staticX staticF staticG p θ = max (θ.1 - p 0) 0 := by
  refine le_antisymm ?_ ?_
  · refine dualH_le assumptionOne_static p θ fun x hx ↦ ?_
    rw [mem_staticX_iff] at hx
    simp only [staticF_apply, Fin.sum_univ_one, staticG_apply, ← sub_mul]
    rcases le_total 0 (θ.1 - p 0) with hnn | hnp
    · exact (mul_le_of_le_one_right hnn hx.2).trans (le_max_left _ _)
    · exact (mul_nonpos_of_nonpos_of_nonneg hnp hx.1).trans (le_max_right _ _)
  · refine max_le ?_ ?_
    · have h1 := le_dualH assumptionOne_static (x := fun _ ↦ 1)
        (mem_staticX_iff.mpr ⟨zero_le_one, le_rfl⟩) p θ
      simpa using h1
    · have h0 := le_dualH assumptionOne_static (x := 0)
        (mem_staticX_iff.mpr ⟨le_rfl, zero_le_one⟩) p θ
      simpa using h0

/-- Continuous clamping map `ℝ → [0, 1]`. -/
@[expose]
def clamp01 (r : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨max 0 (min r 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

lemma clamp01_val_of_mem {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (clamp01 r).1 = r := by
  simp only [clamp01, min_eq_left hr.2, max_eq_right hr.1]

lemma continuous_clamp01 : Continuous clamp01 :=
  Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _

/-- Uniform probability measure on `Set.Icc (0 : ℝ) 1`. -/
@[expose]
noncomputable def unifIcc01 : Measure (Set.Icc (0 : ℝ) 1) :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).map clamp01

lemma unifIcc01_def :
    unifIcc01 = (volume.restrict (Set.Icc (0 : ℝ) 1)).map clamp01 := rfl

/-- `unifIcc01` is a probability measure on `[0, 1]`. -/
theorem isProbabilityMeasure_unifIcc01 : IsProbabilityMeasure unifIcc01 := by
  constructor
  rw [unifIcc01_def, Measure.map_apply continuous_clamp01.measurable MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

lemma integral_unifIcc01 {φ : Set.Icc (0 : ℝ) 1 → ℝ} (hφ : Measurable φ) :
    ∫ θ, φ θ ∂unifIcc01 = ∫ r in Set.Icc (0 : ℝ) 1, φ (clamp01 r) := by
  rw [unifIcc01_def,
    integral_map continuous_clamp01.measurable.aemeasurable hφ.aestronglyMeasurable]

lemma unifIcc01_singleton (θ₀ : Set.Icc (0 : ℝ) 1) :
    unifIcc01 {θ₀} = 0 := by
  rw [unifIcc01_def, Measure.map_apply continuous_clamp01.measurable (measurableSet_singleton θ₀),
    Measure.restrict_apply (continuous_clamp01.measurable (measurableSet_singleton θ₀))]
  have hsub : clamp01 ⁻¹' {θ₀} ∩ Set.Icc (0 : ℝ) 1 ⊆ {θ₀.1} := by
    intro r ⟨hr1, hr2⟩
    have hval : (clamp01 r).1 = θ₀.1 := congrArg Subtype.val hr1
    rw [clamp01_val_of_mem hr2] at hval
    exact hval
  exact measure_mono_null hsub (Real.volume_singleton)

lemma integral_val_unifIcc01 :
    ∫ θ : Set.Icc (0 : ℝ) 1, θ.1 ∂unifIcc01 = (1 / 2 : ℝ) := by
  rw [integral_unifIcc01 continuous_subtype_val.measurable]
  have hcongr : ∫ r in Set.Icc (0 : ℝ) 1, (clamp01 r).1 = ∫ r in Set.Icc (0 : ℝ) 1, r :=
    setIntegral_congr_fun measurableSet_Icc fun r hr ↦ clamp01_val_of_mem hr
  rw [hcongr, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

/-- Point `1 ∈ [0, 1]`. -/
@[expose]
def staticOne : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩

@[simp]
lemma staticOne_val : staticOne.1 = 1 := rfl

/-- Mixture distribution `(3/4) δ_{rHat} + (1/4) Unif[0, 1]` on `[0, 1]`. -/
@[expose]
noncomputable def staticDist (rHat : Set.Icc (0 : ℝ) 1) : Measure (Set.Icc (0 : ℝ) 1) :=
  (3 / 4 : ℝ≥0∞) • Measure.dirac rHat + (1 / 4 : ℝ≥0∞) • unifIcc01

lemma staticDist_def (rHat : Set.Icc (0 : ℝ) 1) :
    staticDist rHat = (3 / 4 : ℝ≥0∞) • Measure.dirac rHat + (1 / 4 : ℝ≥0∞) • unifIcc01 := rfl

/-- `staticDist rHat` is a probability measure for every `rHat ∈ [0, 1]`. -/
theorem isProbabilityMeasure_staticDist (rHat : Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (staticDist rHat) := by
  have := isProbabilityMeasure_unifIcc01
  constructor
  rw [staticDist_def]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.add_div]
  norm_num
  exact ENNReal.div_self (by norm_num) (by finiteness)

/-- Prior distribution profile `Phat` for Proposition 4: `(3/4) δ₁ + (1/4) Unif[0, 1]` at every
period `t`. -/
@[expose]
noncomputable def staticPrior (T : ℕ) : Fin T → Measure (Set.Icc (0 : ℝ) 1) :=
  fun _ ↦ staticDist staticOne

@[simp]
lemma staticPrior_apply (T : ℕ) (t : Fin T) :
    staticPrior T t = staticDist staticOne := rfl

/-- Shifted true distribution profile `P(rHat)` for Proposition 4:
`(3/4) δ_{rHat} + (1/4) Unif[0, 1]` at every period `t`. -/
@[expose]
noncomputable def staticShifted (T : ℕ) (rHat : Set.Icc (0 : ℝ) 1) :
    Fin T → Measure (Set.Icc (0 : ℝ) 1) :=
  fun _ ↦ staticDist rHat

@[simp]
lemma staticShifted_apply (T : ℕ) (rHat : Set.Icc (0 : ℝ) 1) (t : Fin T) :
    staticShifted T rHat t = staticDist rHat := rfl

lemma integral_staticDist {rHat : Set.Icc (0 : ℝ) 1}
    {φ : Set.Icc (0 : ℝ) 1 → ℝ} (hφ : Measurable φ) {B : ℝ} (hB : ∀ θ, |φ θ| ≤ B) :
    ∫ θ, φ θ ∂(staticDist rHat) =
      (3 / 4 : ℝ) * φ rHat + (1 / 4 : ℝ) * ∫ θ, φ θ ∂unifIcc01 := by
  have := isProbabilityMeasure_unifIcc01
  have hint_dirac : Integrable φ (Measure.dirac rHat) :=
    Integrable.of_bound hφ.aestronglyMeasurable B
      (Eventually.of_forall fun θ ↦ by simpa [Real.norm_eq_abs] using hB θ)
  have hint_unif : Integrable φ unifIcc01 :=
    Integrable.of_bound hφ.aestronglyMeasurable B
      (Eventually.of_forall fun θ ↦ by simpa [Real.norm_eq_abs] using hB θ)
  have hfin34 : (3 / 4 : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hfin14 : (1 / 4 : ℝ≥0∞) ≠ ⊤ := by finiteness
  rw [staticDist_def, integral_add_measure (hint_dirac.smul_measure hfin34)
    (hint_unif.smul_measure hfin14), integral_smul_measure, integral_smul_measure,
    integral_dirac' _ _ hφ.stronglyMeasurable]
  have h34 : (3 / 4 : ℝ≥0∞).toReal = (3 / 4 : ℝ) := by norm_num
  have h14 : (1 / 4 : ℝ≥0∞).toReal = (1 / 4 : ℝ) := by norm_num
  simp only [smul_eq_mul, h34, h14]

/-- Lower bound on the deterministic upper bound `pubVal` for `staticShifted T rHat`:
`⌊3T/4⌋ · rHat ≤ pubVal(P(rHat))`. -/
theorem pubVal_staticShifted_ge (T : ℕ) (rHat : Set.Icc (0 : ℝ) 1) :
    (((3 * T) / 4 : ℕ) : ℝ) * rHat.1 ≤
      pubVal staticX staticF staticG (staticCap T) (staticShifted T rHat) := by
  classical
  have : ∀ t : Fin T, IsProbabilityMeasure (staticShifted T rHat t) :=
    fun _ ↦ isProbabilityMeasure_staticDist rHat
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have hfeas0 : pubFeasible staticX staticG (staticCap 0) (staticShifted 0 rHat)
        (fun _ _ ↦ 0) :=
      pubFeasible_iff.mpr ⟨fun _ ↦ measurable_const,
        fun _ _ ↦ mem_staticX_iff.mpr ⟨le_rfl, zero_le_one⟩, fun _ ↦ by simp⟩
    have hle := pubObj_le_pubVal assumptionOne_static (staticShifted 0 rHat) hfeas0
    simpa [pubObj_def] using hle
  · let N : ℕ := (3 * T) / 4
    let α : ℝ := (N : ℝ) / ((3 / 4 : ℝ) * (T : ℝ))
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hN_le : (N : ℝ) ≤ (3 / 4 : ℝ) * (T : ℝ) := by
      have h4 : 4 * N ≤ 3 * T := Nat.mul_div_le (3 * T) 4
      have h4r : (4 : ℝ) * (N : ℝ) ≤ 3 * (T : ℝ) := by exact_mod_cast h4
      linarith
    have hα_nonneg : 0 ≤ α := div_nonneg (Nat.cast_nonneg N) (by positivity)
    have hα_le_one : α ≤ 1 := (div_le_one (by positivity)).mpr hN_le
    let x : Fin T → Set.Icc (0 : ℝ) 1 → Fin 1 → ℝ :=
      fun _ θ ↦ if θ = rHat then (fun _ ↦ α) else 0
    have hx_meas : ∀ t, Measurable (x t) := fun _ ↦
      Measurable.ite (measurableSet_singleton rHat) measurable_const measurable_const
    have hx_mem : ∀ t θ, x t θ ∈ staticX := fun _ θ ↦ by
      rw [mem_staticX_iff]
      dsimp only [x]
      split_ifs
      · exact ⟨hα_nonneg, hα_le_one⟩
      · exact ⟨le_rfl, zero_le_one⟩
    have hint_ind : ∀ (ψ : Set.Icc (0 : ℝ) 1 → ℝ), Measurable ψ →
        (∀ θ, |ψ θ| ≤ 1) →
        ∫ θ, (if θ = rHat then ψ θ else 0) ∂(staticDist rHat) = (3 / 4 : ℝ) * ψ rHat := by
      intro ψ hψ hψB
      have hmi : Measurable (fun θ ↦ if θ = rHat then ψ θ else 0) :=
        Measurable.ite (measurableSet_singleton rHat) hψ measurable_const
      rw [integral_staticDist hmi (B := 1) (fun θ ↦ by
        split_ifs
        · exact hψB θ
        · simp)]
      have hzero : ∫ θ, (if θ = rHat then ψ θ else 0) ∂unifIcc01 = 0 := by
        refine integral_eq_zero_of_ae ?_
        have hnull : unifIcc01 {rHat} = 0 := unifIcc01_singleton rHat
        filter_upwards [compl_mem_ae_iff.mpr hnull] with θ hθ
        have hne : θ ≠ rHat := by simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hθ
        simp [hne]
      simp [hzero]
    have hx_cap : ∀ i : Fin 1,
        ∑ t : Fin T, ∫ θ, staticG (x t θ) θ i ∂(staticShifted T rHat t) ≤ staticCap T i := by
      intro i
      have hterm : ∀ t : Fin T,
          ∫ θ, staticG (x t θ) θ i ∂(staticShifted T rHat t) = (3 / 4 : ℝ) * α := fun s ↦ by
        have heq : (fun θ ↦ staticG (x s θ) θ i) = fun θ ↦ if θ = rHat then α else 0 := by
          ext θ; dsimp only [x, staticG]; split_ifs <;> rfl
        rw [staticShifted_apply, heq]
        exact hint_ind (fun _ ↦ α) measurable_const (fun _ ↦ by
          rw [abs_of_nonneg hα_nonneg]; exact hα_le_one)
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        staticCap_apply]
      have hval : (T : ℝ) * ((3 / 4 : ℝ) * α) = (N : ℝ) := by
        dsimp only [α]
        field_simp
      rw [hval]
    have hfeas : pubFeasible staticX staticG (staticCap T) (staticShifted T rHat) x :=
      pubFeasible_iff.mpr ⟨hx_meas, hx_mem, hx_cap⟩
    have hobj : pubObj staticF (staticShifted T rHat) x = (N : ℝ) * rHat.1 := by
      rw [pubObj_def]
      have hterm : ∀ t : Fin T,
          ∫ θ, staticF (x t θ) θ ∂(staticShifted T rHat t) = (3 / 4 : ℝ) * (rHat.1 * α) :=
        fun s ↦ by
          have heq : (fun θ ↦ staticF (x s θ) θ) =
              fun θ ↦ if θ = rHat then θ.1 * α else 0 := by
            ext θ; dsimp only [x, staticF]; split_ifs <;> simp
          rw [staticShifted_apply, heq]
          exact hint_ind (fun θ ↦ θ.1 * α) (continuous_subtype_val.measurable.mul measurable_const)
            (fun θ ↦ by
              rw [abs_mul, abs_of_nonneg θ.2.1, abs_of_nonneg hα_nonneg]
              simpa only [one_mul] using mul_le_mul θ.2.2 hα_le_one hα_nonneg zero_le_one)
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [α]
      field_simp
    rw [← hobj]
    exact pubObj_le_pubVal assumptionOne_static (staticShifted T rHat) hfeas

/-- Exact value of the deterministic upper bound on `staticPrior T`:
`pubVal(Phat) = ⌊3T / 4⌋`. -/
theorem pubVal_staticPrior (T : ℕ) :
    pubVal staticX staticF staticG (staticCap T) (staticPrior T) = (((3 * T) / 4 : ℕ) : ℝ) := by
  have : ∀ t : Fin T, IsProbabilityMeasure (staticPrior T t) :=
    fun _ ↦ isProbabilityMeasure_staticDist staticOne
  refine le_antisymm ?_ ?_
  · have hne : ({x | pubFeasible staticX staticG (staticCap T) (staticPrior T) x}).Nonempty :=
      ⟨fun _ _ ↦ 0, pubFeasible_iff.mpr ⟨fun _ ↦ measurable_const,
        fun _ _ ↦ mem_staticX_iff.mpr ⟨le_rfl, zero_le_one⟩, fun _ ↦ by simp⟩⟩
    rw [pubVal_def]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [pubObj_def]
    calc ∑ t : Fin T, ∫ θ, staticF (x t θ) θ ∂(staticPrior T t)
        ≤ ∑ t : Fin T, ∫ θ, staticG (x t θ) θ 0 ∂(staticPrior T t) := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          have hm_f : Measurable (fun θ ↦ staticF (x t θ) θ) :=
            continuous_subtype_val.measurable.mul ((measurable_pi_apply 0).comp (hx.measurable t))
          have hm_g : Measurable (fun θ ↦ staticG (x t θ) θ 0) :=
            (measurable_pi_apply 0).comp (hx.measurable t)
          have hint_f : Integrable (fun θ ↦ staticF (x t θ) θ) (staticPrior T t) :=
            Integrable.of_bound hm_f.aestronglyMeasurable 1 (Eventually.of_forall fun θ ↦ by
              simpa [Real.norm_eq_abs] using
                assumptionOne_static.abs_f_le_one _ (hx.mem_X t θ) θ)
          have hint_g : Integrable (fun θ ↦ staticG (x t θ) θ 0) (staticPrior T t) :=
            Integrable.of_bound hm_g.aestronglyMeasurable 1 (Eventually.of_forall fun θ ↦ by
              have hxt := mem_staticX_iff.mp (hx.mem_X t θ)
              rw [Real.norm_eq_abs, staticG_apply, abs_of_nonneg hxt.1]
              exact hxt.2)
          exact integral_mono hint_f hint_g fun θ ↦
            mul_le_of_le_one_left (mem_staticX_iff.mp (hx.mem_X t θ)).1 θ.2.2
      _ ≤ staticCap T 0 := hx.sum_integral_le 0
  · convert pubVal_staticShifted_ge T staticOne using 1
    · simp
    · congr 1

/-- Explicit coupling bound on `wDist (staticDist rHat) (staticDist staticOne)`. -/
theorem wDist_staticDist_le (rHat : Set.Icc (0 : ℝ) 1) :
    wDist (staticDist rHat) (staticDist staticOne) ≤ (3 / 4 : ℝ) * (1 - rHat.1) := by
  let diag : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :=
    unifIcc01.map fun θ ↦ (θ, θ)
  let γ : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :=
    (3 / 4 : ℝ≥0∞) • Measure.dirac (rHat, staticOne) + (1 / 4 : ℝ≥0∞) • diag
  have hdiag_meas : Measurable (fun θ : Set.Icc (0 : ℝ) 1 ↦ (θ, θ)) :=
    measurable_id.prodMk measurable_id
  have hcoup : TauCeti.IsCoupling γ (staticDist rHat) (staticDist staticOne) := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_add _ _ measurable_fst,
        Measure.map_smul _ measurable_fst.aemeasurable,
        Measure.map_smul _ measurable_fst.aemeasurable,
        Measure.map_dirac' measurable_fst,
        Measure.map_map measurable_fst hdiag_meas]
      have hfst_id : (Prod.fst ∘ fun θ : Set.Icc (0 : ℝ) 1 ↦ (θ, θ)) = id := rfl
      rw [hfst_id, Measure.map_id, staticDist_def]
    · rw [Measure.snd, Measure.map_add _ _ measurable_snd,
        Measure.map_smul _ measurable_snd.aemeasurable,
        Measure.map_smul _ measurable_snd.aemeasurable,
        Measure.map_dirac' measurable_snd,
        Measure.map_map measurable_snd hdiag_meas]
      have hsnd_id : (Prod.snd ∘ fun θ : Set.Icc (0 : ℝ) 1 ↦ (θ, θ)) = id := rfl
      rw [hsnd_id, Measure.map_id, staticDist_def]
  have hed : Measurable (fun z : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ edist z.1 z.2) :=
    continuous_edist.measurable
  have hle : TauCeti.wassersteinEDist 1 (staticDist rHat) (staticDist staticOne) ≤
      (3 / 4 : ℝ≥0∞) * ENNReal.ofReal (1 - rHat.1) := by
    calc TauCeti.wassersteinEDist 1 (staticDist rHat) (staticDist staticOne)
        ≤ eLpNorm (fun z : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ edist z.1 z.2) 1 γ :=
          TauCeti.wassersteinEDist_le hcoup 1
      _ = ∫⁻ z, edist z.1 z.2 ∂γ := by
          simp [eLpNorm, eLpNorm', hed.aestronglyMeasurable]
      _ = (3 / 4 : ℝ≥0∞) * edist rHat staticOne +
            (1 / 4 : ℝ≥0∞) * ∫⁻ z, edist z.1 z.2 ∂diag := by
          rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
            lintegral_dirac' _ hed]
          simp [smul_eq_mul]
      _ = (3 / 4 : ℝ≥0∞) * ENNReal.ofReal (1 - rHat.1) := by
          have hdiag0 : ∫⁻ z, edist z.1 z.2 ∂diag = 0 := by
            rw [lintegral_map hed hdiag_meas]
            simp
          have hed_pt : edist rHat staticOne = ENNReal.ofReal (1 - rHat.1) := by
            rw [edist_dist, Subtype.dist_eq, Real.dist_eq, staticOne_val,
              abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr rHat.2.2)]
          rw [hdiag0, mul_zero, add_zero, hed_pt]
  have hfin : (3 / 4 : ℝ≥0∞) * ENNReal.ofReal (1 - rHat.1) ≠ ⊤ :=
    ENNReal.mul_ne_top (by finiteness) ENNReal.ofReal_ne_top
  calc wDist (staticDist rHat) (staticDist staticOne)
      = (TauCeti.wassersteinEDist 1 (staticDist rHat) (staticDist staticOne)).toReal :=
        wDist_def _ _
    _ ≤ ((3 / 4 : ℝ≥0∞) * ENNReal.ofReal (1 - rHat.1)).toReal := ENNReal.toReal_mono hfin hle
    _ = (3 / 4 : ℝ) * (1 - rHat.1) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr rHat.2.2)]
        norm_num

/-- Wasserstein deviation budget bound:
`wbdb (staticShifted T rHat) (staticPrior T) ≤ (3/4) · T · (1 - rHat)`. -/
theorem wbdb_staticShifted_le (T : ℕ) (rHat : Set.Icc (0 : ℝ) 1) :
    wbdb (staticShifted T rHat) (staticPrior T) ≤ (3 / 4 : ℝ) * (T : ℝ) * (1 - rHat.1) := by
  rw [wbdb_def]
  calc ∑ t : Fin T, wDist (staticShifted T rHat t) (staticPrior T t)
      ≤ ∑ _t : Fin T, (3 / 4 : ℝ) * (1 - rHat.1) :=
        Finset.sum_le_sum fun _ _ ↦ wDist_staticDist_le rHat
    _ = (3 / 4 : ℝ) * (T : ℝ) * (1 - rHat.1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

lemma integral_rule_apply_prod {Ω : Type*} [MeasurableSpace Ω]
    {T : ℕ} (P : Fin T → Measure (Set.Icc (0 : ℝ) 1)) [∀ t, IsProbabilityMeasure (P t)]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (π : StaticPolicy staticX staticG (staticCap T) (T := T) (Ω := Ω))
    (t : Fin T) (φ : Set.Icc (0 : ℝ) 1 → ℝ) (hφ : Measurable φ) {B : ℝ} (hB : ∀ θ, |φ θ| ≤ B) :
    ∫ z : Ω × (Fin T → Set.Icc (0 : ℝ) 1), φ (z.2 t) * π.rule z.1 t (z.2 t) 0
        ∂(ν.prod (Measure.pi P)) =
      ∫ θ, φ θ * (∫ ω, π.rule ω t θ 0 ∂ν) ∂(P t) := by
  have hm_rule : Measurable (fun p : Ω × Set.Icc (0 : ℝ) 1 ↦ π.rule p.1 t p.2 0) :=
    (measurable_pi_apply 0).comp (π.measurable_rule t)
  have hm_g : Measurable (fun p : Ω × Set.Icc (0 : ℝ) 1 ↦ φ p.2 * π.rule p.1 t p.2 0) :=
    (hφ.comp measurable_snd).mul hm_rule
  have hmap_eval : (Measure.pi P).map (fun H : Fin T → Set.Icc (0 : ℝ) 1 ↦ H t) = P t :=
    (measurePreserving_eval P t).map_eq
  have hmap_prod : (ν.prod (Measure.pi P)).map
      (fun z : Ω × (Fin T → Set.Icc (0 : ℝ) 1) ↦ (z.1, z.2 t)) = ν.prod (P t) := by
    have hid : (fun z : Ω × (Fin T → Set.Icc (0 : ℝ) 1) ↦ (z.1, z.2 t)) =
        Prod.map id (fun H : Fin T → Set.Icc (0 : ℝ) 1 ↦ H t) := rfl
    rw [hid, ← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply t),
      Measure.map_id, hmap_eval]
  have hproj_meas : Measurable (fun z : Ω × (Fin T → Set.Icc (0 : ℝ) 1) ↦ (z.1, z.2 t)) :=
    measurable_fst.prodMk ((measurable_pi_apply t).comp measurable_snd)
  have hint_prod : Integrable (fun p : Ω × Set.Icc (0 : ℝ) 1 ↦ φ p.2 * π.rule p.1 t p.2 0)
      (ν.prod (P t)) :=
    Integrable.of_bound hm_g.aestronglyMeasurable B (Eventually.of_forall fun p ↦ by
      have hp := mem_staticX_iff.mp (π.mem_X p.1 t p.2)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) hp.2).trans (hB p.2))
  calc ∫ z, φ (z.2 t) * π.rule z.1 t (z.2 t) 0 ∂(ν.prod (Measure.pi P))
      = ∫ p, φ p.2 * π.rule p.1 t p.2 0 ∂((ν.prod (Measure.pi P)).map
          (fun z : Ω × (Fin T → Set.Icc (0 : ℝ) 1) ↦ (z.1, z.2 t))) :=
        (integral_map hproj_meas.aemeasurable hm_g.aestronglyMeasurable).symm
    _ = ∫ p, φ p.2 * π.rule p.1 t p.2 0 ∂(ν.prod (P t)) := by rw [hmap_prod]
    _ = ∫ θ, (∫ ω, φ θ * π.rule ω t θ 0 ∂ν) ∂(P t) := integral_prod_symm _ hint_prod
    _ = ∫ θ, φ θ * (∫ ω, π.rule ω t θ 0 ∂ν) ∂(P t) := by
        refine integral_congr_ae (Eventually.of_forall fun θ ↦ integral_const_mul _ _)

lemma integral_Icc_one_sub {a : ℝ} (ha0 : 0 ≤ a) :
    ∫ r in Set.Icc (1 - a) 1, (1 - r) = a ^ 2 / 2 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : 1 - a ≤ 1),
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    intervalIntegral.integral_const, smul_eq_mul, mul_one, integral_id]
  ring

end Papers.arxiv_2012_06961
