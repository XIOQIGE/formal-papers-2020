module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongxin Li, Bo Sun, Yue Chen, Zixin Ye,
   Steven H. Low, Adam Wierman, "Learning-Based Predictive Control via Real-Time Aggregate
   Flexibility", arXiv:2012.11261 (updated 2022-05-31), https://arxiv.org/abs/2012.11261, DOI:
   https://doi.org/10.1109/TSG.2021.3094719. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Papers.arxiv_2012_11261.Defs

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Borel Measurability of Feasible Action Trajectories and EV Charging Example

Borel measurability of aggregator state trajectories, general time-varying and time-coupling
feasible action sets, subsequent feasible action sections, and the EV charging aggregator example,
proved under standard Lean axioms.

## Main declarations

- State trajectory measurability and prefix causality: `measurable_stateTraj_apply`,
  `measurable_stateTraj`, `stateTraj_eq_of_prefixVec_eq`, `stateFromPrefix`,
  `stateFromPrefix_prefixVec`, `measurable_stateFromPrefix`.
- Borel measurability of feasible sets (Lemma 1 and Appendix A): `lemma_measurability`,
  `lemma_measurability_offline`, `actionStatePreimage`, `feasibleSet_timeVarying_eq`,
  `lemma_measurability_timeVarying`, and `lemma_measurability_subsequent`.
- EV charging aggregator dynamics and schedule feasibility (Section II-E): `evStateUpdate`,
  `evStateTraj`, `evStateTraj_last_fst_eq_zero_iff`, `evPolicyTransition`,
  `measurable_evPolicyTransition`, `stateTraj_evPolicyTransition`, `evScheduleFeasible`,
  `evChargingSchedules`, `evFeasibleActionSet`, `isClosed_evScheduleFeasible`,
  `isCompact_evScheduleFeasible`, `isClosed_evFeasibleActionSet`, and
  `measurableSet_evFeasibleActionSet`.

## Source correspondence

Formalizes Assumption 1 (`ass:1`), Section II-E (`sec:example`, `eq:ev_transition_a`–`eq:f123`),
Lemma 1 (`lemma:measurability`), Appendix A (`app:measurability`), and the subsequent-set
measurability remark in Section V-D of `bare_jrnl.tex`
(`arXiv:2012.11261`).
-/

namespace Papers.arxiv_2012_11261

open MeasureTheory

public section

/-! ### State trajectory measurability and prefix causality -/

/-- For each time index `t`, the state `stateTraj f x₀ u t` is a Borel measurable function of the
action trajectory `u` whenever all transition maps `f_s` are jointly Borel measurable. -/
theorem measurable_stateTraj_apply {T m : ℕ}
    {f : (t : Fin T) → (Fin m → ℝ) → ℝ → (Fin m → ℝ)}
    (hf : ∀ t : Fin T, Measurable fun p : (Fin m → ℝ) × ℝ ↦ f t p.1 p.2)
    (x₀ : Fin m → ℝ) (t : Fin (T + 1)) :
    Measurable (fun u : Fin T → ℝ ↦ stateTraj f x₀ u t) := by
  refine Fin.induction ?_ ?_ t
  · have hfun : (fun u : Fin T → ℝ ↦ stateTraj f x₀ u 0) = fun _ ↦ x₀ :=
      funext fun u ↦ stateTraj_zero f x₀ u
    rw [hfun]
    exact measurable_const
  · intro s ih
    have hfun : (fun u : Fin T → ℝ ↦ stateTraj f x₀ u s.succ) =
        (fun p : (Fin m → ℝ) × ℝ ↦ f s p.1 p.2) ∘
          fun u ↦ (stateTraj f x₀ u s.castSucc, u s) :=
      funext fun u ↦ stateTraj_succ f x₀ u s
    rw [hfun]
    exact (hf s).comp (ih.prodMk (measurable_pi_apply s))

/-- The full state trajectory map `u ↦ stateTraj f x₀ u` is Borel measurable whenever all
transition maps `f_t` are jointly Borel measurable. -/
theorem measurable_stateTraj {T m : ℕ}
    {f : (t : Fin T) → (Fin m → ℝ) → ℝ → (Fin m → ℝ)}
    (hf : ∀ t : Fin T, Measurable fun p : (Fin m → ℝ) × ℝ ↦ f t p.1 p.2)
    (x₀ : Fin m → ℝ) :
    Measurable (stateTraj f x₀) :=
  measurable_pi_iff.mpr (measurable_stateTraj_apply hf x₀)

/-- Causality of the state trajectory: `stateTraj f x₀ u t` depends only on the action prefix
`u_{<t}` of length `t.1`. -/
theorem stateTraj_eq_of_prefixVec_eq {T m : ℕ}
    (f : (t : Fin T) → (Fin m → ℝ) → ℝ → (Fin m → ℝ))
    (x₀ : Fin m → ℝ) {u v : Fin T → ℝ} (t : Fin (T + 1))
    (huv : prefixVec t.1 (Nat.lt_succ_iff.mp t.2) u =
      prefixVec t.1 (Nat.lt_succ_iff.mp t.2) v) :
    stateTraj f x₀ u t = stateTraj f x₀ v t := by
  induction t using Fin.induction with
  | zero =>
    rw [stateTraj_zero, stateTraj_zero]
  | succ s ih =>
    have hprev : prefixVec s.1 s.2.le u = prefixVec s.1 s.2.le v := by
      funext i
      have hi := congrFun huv ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      simpa [prefixVec_apply] using hi
    have hcur : u s = v s := by
      have hs := congrFun huv ⟨s.1, Nat.lt_succ_self s.1⟩
      simpa [prefixVec_apply] using hs
    rw [stateTraj_succ, stateTraj_succ, ih hprev, hcur]

/-- The aggregator state at step `k` determined solely by the initial state `x₀`, dynamics `f`,
and past actions `uPrev : Fin k → ℝ`. -/
def stateFromPrefix {T m : ℕ}
    (f : (t : Fin T) → (Fin m → ℝ) → ℝ → (Fin m → ℝ))
    (x₀ : Fin m → ℝ) (k : ℕ) (hk : k ≤ T) (uPrev : Fin k → ℝ) : Fin m → ℝ :=
  stateTraj f x₀ (joinVec k hk (uPrev, fun _ ↦ 0)) ⟨k, Nat.lt_succ_of_le hk⟩

/-- Unfolding lemma for `stateFromPrefix`. -/
theorem stateFromPrefix_def {T m : ℕ}
    (f : (t : Fin T) → (Fin m → ℝ) → ℝ → (Fin m → ℝ))
    (x₀ : Fin m → ℝ) (k : ℕ) (hk : k ≤ T) (uPrev : Fin k → ℝ) :
    stateFromPrefix f x₀ k hk uPrev =
      stateTraj f x₀ (joinVec k hk (uPrev, fun _ ↦ 0)) ⟨k, Nat.lt_succ_of_le hk⟩ := by rfl

/-- Evaluating `stateFromPrefix` on the prefix of `u` recovers `stateTraj f x₀ u t`. -/
theorem stateFromPrefix_prefixVec {T m : ℕ}
    (f : (t : Fin T) → (Fin m → ℝ) → ℝ → (Fin m → ℝ))
    (x₀ : Fin m → ℝ) (u : Fin T → ℝ) (t : Fin (T + 1)) :
    stateFromPrefix f x₀ t.1 (Nat.lt_succ_iff.mp t.2)
      (prefixVec t.1 (Nat.lt_succ_iff.mp t.2) u) = stateTraj f x₀ u t := by
  rw [stateFromPrefix_def]
  exact stateTraj_eq_of_prefixVec_eq f x₀ t (prefixVec_joinVec t.1 (Nat.lt_succ_iff.mp t.2) _ _)

/-- The prefix-to-state map `stateFromPrefix f x₀ k hk` is Borel measurable whenever all
transition maps `f_t` are jointly Borel measurable. -/
theorem measurable_stateFromPrefix {T m : ℕ}
    {f : (t : Fin T) → (Fin m → ℝ) → ℝ → (Fin m → ℝ)}
    (hf : ∀ t : Fin T, Measurable fun p : (Fin m → ℝ) × ℝ ↦ f t p.1 p.2)
    (x₀ : Fin m → ℝ) (k : ℕ) (hk : k ≤ T) :
    Measurable (stateFromPrefix f x₀ k hk) := by
  have hfun : stateFromPrefix f x₀ k hk =
      (fun u : Fin T → ℝ ↦ stateTraj f x₀ u ⟨k, Nat.lt_succ_of_le hk⟩) ∘
        joinVec k hk ∘ fun uPrev ↦ (uPrev, fun _ ↦ 0) :=
    funext fun uPrev ↦ stateFromPrefix_def f x₀ k hk uPrev
  rw [hfun]
  exact (measurable_stateTraj_apply hf x₀ ⟨k, Nat.lt_succ_of_le hk⟩).comp
    ((measurable_joinVec k hk).comp (measurable_id.prodMk measurable_const))

/-! ### Borel measurability of feasible action trajectories -/

/-- The set of feasible action trajectories is Borel measurable under jointly Borel measurable
transition maps and jointly Borel time-varying, time-coupling state and action constraint
graphs. -/
theorem lemma_measurability {T m : ℕ} {U : Set ℝ}
    {f : (t : Fin T) → (Fin m → ℝ) → ℝ → (Fin m → ℝ)} {x₀ : Fin m → ℝ}
    {X : (t : Fin (T + 1)) → (Fin t.1 → (Fin m → ℝ)) → (Fin t.1 → ℝ) → Set (Fin m → ℝ)}
    {Uc : (t : Fin T) → (Fin t.1 → (Fin m → ℝ)) → (Fin t.1 → ℝ) → Set ℝ}
    (hU : MeasurableSet U)
    (hf : ∀ t : Fin T, Measurable fun p : (Fin m → ℝ) × ℝ ↦ f t p.1 p.2)
    (hX : ∀ t : Fin (T + 1),
      MeasurableSet { p : ((Fin t.1 → (Fin m → ℝ)) × (Fin t.1 → ℝ)) × (Fin m → ℝ) |
        p.2 ∈ X t p.1.1 p.1.2 })
    (hUc : ∀ t : Fin T,
      MeasurableSet { p : ((Fin t.1 → (Fin m → ℝ)) × (Fin t.1 → ℝ)) × ℝ |
        p.2 ∈ Uc t p.1.1 p.1.2 }) :
    MeasurableSet (feasibleSet U f x₀ X Uc) := by
  have htraj : Measurable (stateTraj f x₀) := measurable_stateTraj hf x₀
  have hEq : feasibleSet U f x₀ X Uc =
      (⋂ t : Fin T, (fun u : Fin T → ℝ ↦ u t) ⁻¹' U) ∩
      (⋂ t : Fin (T + 1),
        (fun u : Fin T → ℝ ↦
          ((prefixVec t.1 (Nat.le_of_lt t.2) (stateTraj f x₀ u),
            prefixVec t.1 (Nat.lt_succ_iff.mp t.2) u),
            stateTraj f x₀ u t)) ⁻¹'
          { p : ((Fin t.1 → (Fin m → ℝ)) × (Fin t.1 → ℝ)) × (Fin m → ℝ) |
            p.2 ∈ X t p.1.1 p.1.2 }) ∩
      (⋂ t : Fin T,
        (fun u : Fin T → ℝ ↦
          ((prefixVec t.1 (Nat.le_succ_of_le t.2.le) (stateTraj f x₀ u),
            prefixVec t.1 t.2.le u),
            u t)) ⁻¹'
          { p : ((Fin t.1 → (Fin m → ℝ)) × (Fin t.1 → ℝ)) × ℝ |
            p.2 ∈ Uc t p.1.1 p.1.2 }) := by
    ext u
    simp only [mem_feasibleSet_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_ofPred_eq, and_assoc]
  rw [hEq]
  refine ((MeasurableSet.iInter fun t ↦ hU.preimage (measurable_pi_apply t)).inter ?_).inter ?_
  · refine MeasurableSet.iInter fun t ↦ (hX t).preimage ?_
    exact (((measurable_prefixVec t.1 (Nat.le_of_lt t.2)).comp htraj).prodMk
      (measurable_prefixVec t.1 (Nat.lt_succ_iff.mp t.2))).prodMk
      (measurable_stateTraj_apply hf x₀ t)
  · refine MeasurableSet.iInter fun t ↦ (hUc t).preimage ?_
    exact (((measurable_prefixVec t.1 (Nat.le_succ_of_le t.2.le)).comp htraj).prodMk
      (measurable_prefixVec t.1 t.2.le)).prodMk
      (measurable_pi_apply t)

/-- Offline variant of feasible-set Borel measurability where state constraints are indexed over
`t : Fin T` and the terminal state is unconstrained. -/
theorem lemma_measurability_offline {T m : ℕ} {U : Set ℝ}
    {f : (t : Fin T) → (Fin m → ℝ) → ℝ → (Fin m → ℝ)} {x₀ : Fin m → ℝ}
    {X : (t : Fin T) → (Fin t.1 → (Fin m → ℝ)) → (Fin t.1 → ℝ) → Set (Fin m → ℝ)}
    {Uc : (t : Fin T) → (Fin t.1 → (Fin m → ℝ)) → (Fin t.1 → ℝ) → Set ℝ}
    (hU : MeasurableSet U)
    (hf : ∀ t : Fin T, Measurable fun p : (Fin m → ℝ) × ℝ ↦ f t p.1 p.2)
    (hX : ∀ t : Fin T,
      MeasurableSet { p : ((Fin t.1 → (Fin m → ℝ)) × (Fin t.1 → ℝ)) × (Fin m → ℝ) |
        p.2 ∈ X t p.1.1 p.1.2 })
    (hUc : ∀ t : Fin T,
      MeasurableSet { p : ((Fin t.1 → (Fin m → ℝ)) × (Fin t.1 → ℝ)) × ℝ |
        p.2 ∈ Uc t p.1.1 p.1.2 }) :
    MeasurableSet (feasibleSetOffline U f x₀ X Uc) := by
  have htraj : Measurable (stateTraj f x₀) := measurable_stateTraj hf x₀
  have hEq : feasibleSetOffline U f x₀ X Uc =
      (⋂ t : Fin T, (fun u : Fin T → ℝ ↦ u t) ⁻¹' U) ∩
      (⋂ t : Fin T,
        (fun u : Fin T → ℝ ↦
          ((prefixVec t.1 (Nat.le_succ_of_le t.2.le) (stateTraj f x₀ u),
            prefixVec t.1 t.2.le u),
            stateTraj f x₀ u t.castSucc)) ⁻¹'
          { p : ((Fin t.1 → (Fin m → ℝ)) × (Fin t.1 → ℝ)) × (Fin m → ℝ) |
            p.2 ∈ X t p.1.1 p.1.2 }) ∩
      (⋂ t : Fin T,
        (fun u : Fin T → ℝ ↦
          ((prefixVec t.1 (Nat.le_succ_of_le t.2.le) (stateTraj f x₀ u),
            prefixVec t.1 t.2.le u),
            u t)) ⁻¹'
          { p : ((Fin t.1 → (Fin m → ℝ)) × (Fin t.1 → ℝ)) × ℝ |
            p.2 ∈ Uc t p.1.1 p.1.2 }) := by
    ext u
    simp only [mem_feasibleSetOffline_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_ofPred_eq, and_assoc]
  rw [hEq]
  refine ((MeasurableSet.iInter fun t ↦ hU.preimage (measurable_pi_apply t)).inter ?_).inter ?_
  · refine MeasurableSet.iInter fun t ↦ (hX t).preimage ?_
    exact (((measurable_prefixVec t.1 (Nat.le_succ_of_le t.2.le)).comp htraj).prodMk
      (measurable_prefixVec t.1 t.2.le)).prodMk
      (measurable_stateTraj_apply hf x₀ t.castSucc)
  · refine MeasurableSet.iInter fun t ↦ (hUc t).preimage ?_
    exact (((measurable_prefixVec t.1 (Nat.le_succ_of_le t.2.le)).comp htraj).prodMk
      (measurable_prefixVec t.1 t.2.le)).prodMk
      (measurable_pi_apply t)

/-- The action preimage `{ u ∈ U | f_t(x_t(u_{<t}), u) ∈ Xt }` of a state constraint set `Xt`
given past actions `uPrev`. -/
def actionStatePreimage {T m : ℕ} (U : Set ℝ)
    (f : (t : Fin T) → (Fin m → ℝ) → ℝ → (Fin m → ℝ))
    (x₀ : Fin m → ℝ) (t : Fin T) (Xt : Set (Fin m → ℝ))
    (uPrev : Fin t.1 → ℝ) : Set ℝ :=
  { u ∈ U | f t (stateFromPrefix f x₀ t.1 t.2.le uPrev) u ∈ Xt }

/-- Unfolding lemma for `actionStatePreimage`. -/
theorem actionStatePreimage_def {T m : ℕ} (U : Set ℝ)
    (f : (t : Fin T) → (Fin m → ℝ) → ℝ → (Fin m → ℝ))
    (x₀ : Fin m → ℝ) (t : Fin T) (Xt : Set (Fin m → ℝ))
    (uPrev : Fin t.1 → ℝ) :
    actionStatePreimage U f x₀ t Xt uPrev =
      { u ∈ U | f t (stateFromPrefix f x₀ t.1 t.2.le uPrev) u ∈ Xt } := by rfl

@[simp]
theorem mem_actionStatePreimage_iff {T m : ℕ} {U : Set ℝ}
    {f : (t : Fin T) → (Fin m → ℝ) → ℝ → (Fin m → ℝ)} {x₀ : Fin m → ℝ}
    {t : Fin T} {Xt : Set (Fin m → ℝ)} {uPrev : Fin t.1 → ℝ} {u : ℝ} :
    u ∈ actionStatePreimage U f x₀ t Xt uPrev ↔
      u ∈ U ∧ f t (stateFromPrefix f x₀ t.1 t.2.le uPrev) u ∈ Xt := by exact Iff.rfl

/-- For fixed past actions `uPrev`, the action preimage `actionStatePreimage U f x₀ t Xt uPrev`
is Borel measurable whenever `U`, `f_t`, and `Xt` are Borel measurable. -/
theorem measurableSet_actionStatePreimage {T m : ℕ} {U : Set ℝ}
    {f : (t : Fin T) → (Fin m → ℝ) → ℝ → (Fin m → ℝ)} {x₀ : Fin m → ℝ}
    {t : Fin T} {Xt : Set (Fin m → ℝ)}
    (hU : MeasurableSet U)
    (hf : Measurable fun p : (Fin m → ℝ) × ℝ ↦ f t p.1 p.2)
    (hXt : MeasurableSet Xt) (uPrev : Fin t.1 → ℝ) :
    MeasurableSet (actionStatePreimage U f x₀ t Xt uPrev) := by
  rw [actionStatePreimage_def]
  exact hU.inter (hXt.preimage (hf.comp (measurable_const.prodMk measurable_id)))

/-- The joint graph `{ (uPrev, u) | u ∈ actionStatePreimage U f x₀ t Xt uPrev }` is Borel
measurable whenever `U`, `f`, and `Xt` are Borel measurable. -/
theorem measurableSet_actionStatePreimage_graph {T m : ℕ} {U : Set ℝ}
    {f : (t : Fin T) → (Fin m → ℝ) → ℝ → (Fin m → ℝ)} {x₀ : Fin m → ℝ}
    {t : Fin T} {Xt : Set (Fin m → ℝ)}
    (hU : MeasurableSet U)
    (hf : ∀ s : Fin T, Measurable fun p : (Fin m → ℝ) × ℝ ↦ f s p.1 p.2)
    (hXt : MeasurableSet Xt) :
    MeasurableSet { p : (Fin t.1 → ℝ) × ℝ |
      p.2 ∈ actionStatePreimage U f x₀ t Xt p.1 } := by
  have hEq : { p : (Fin t.1 → ℝ) × ℝ | p.2 ∈ actionStatePreimage U f x₀ t Xt p.1 } =
      (Prod.snd ⁻¹' U) ∩
      ((fun p : (Fin t.1 → ℝ) × ℝ ↦
        f t (stateFromPrefix f x₀ t.1 t.2.le p.1) p.2) ⁻¹' Xt) := by
    ext p
    simp only [Set.mem_ofPred_eq, mem_actionStatePreimage_iff, Set.mem_inter_iff,
      Set.mem_preimage]
  rw [hEq]
  refine (hU.preimage measurable_snd).inter (hXt.preimage ?_)
  exact (hf t).comp (((measurable_stateFromPrefix hf x₀ t.1 t.2.le).comp measurable_fst).prodMk
    measurable_snd)

/-- Characterization of the time-varying feasible set via action constraints intersected with
state-transition preimages `actionStatePreimage`. -/
theorem feasibleSet_timeVarying_eq {T m : ℕ} (U : Set ℝ)
    (f : (t : Fin T) → (Fin m → ℝ) → ℝ → (Fin m → ℝ)) (x₀ : Fin m → ℝ)
    (Xt : Fin (T + 1) → Set (Fin m → ℝ)) (Uct : Fin T → Set ℝ) :
    feasibleSet U f x₀ (fun t _ _ ↦ Xt t) (fun t _ _ ↦ Uct t) =
      { u | x₀ ∈ Xt 0 ∧
        ∀ t : Fin T,
          u t ∈ Uct t ∩ actionStatePreimage U f x₀ t (Xt t.succ) (prefixVec t.1 t.2.le u) } := by
  ext u
  simp only [mem_feasibleSet_iff, Set.mem_ofPred_eq, Set.mem_inter_iff,
    mem_actionStatePreimage_iff]
  constructor
  · rintro ⟨hU, hX, hUc⟩
    refine ⟨?_, fun t ↦ ⟨hUc t, hU t, ?_⟩⟩
    · simpa [stateTraj_zero] using hX 0
    · have hstate :
          stateFromPrefix f x₀ t.1 t.2.le (prefixVec t.1 t.2.le u) =
            stateTraj f x₀ u t.castSucc :=
        stateFromPrefix_prefixVec f x₀ u t.castSucc
      have hsucc := hX t.succ
      rw [stateTraj_succ] at hsucc
      rwa [hstate]
  · rintro ⟨h0, hstep⟩
    refine ⟨fun t ↦ (hstep t).2.1, fun t ↦ ?_, fun t ↦ (hstep t).1⟩
    refine Fin.cases ?_ (fun s ↦ ?_) t
    · simpa [stateTraj_zero] using h0
    · have hstate :
          stateFromPrefix f x₀ s.1 s.2.le (prefixVec s.1 s.2.le u) =
            stateTraj f x₀ u s.castSucc :=
        stateFromPrefix_prefixVec f x₀ u s.castSucc
      rw [stateTraj_succ, ← hstate]
      exact (hstep s).2.2

/-- Specialization of feasible-set Borel measurability to purely time-varying Borel constraint
sets `Xt` and `Uct`, proved via the transition preimage representation `actionStatePreimage`. -/
theorem lemma_measurability_timeVarying {T m : ℕ} {U : Set ℝ}
    {f : (t : Fin T) → (Fin m → ℝ) → ℝ → (Fin m → ℝ)} {x₀ : Fin m → ℝ}
    {Xt : Fin (T + 1) → Set (Fin m → ℝ)} {Uct : Fin T → Set ℝ}
    (hU : MeasurableSet U)
    (hf : ∀ t : Fin T, Measurable fun p : (Fin m → ℝ) × ℝ ↦ f t p.1 p.2)
    (hX : ∀ t : Fin (T + 1), MeasurableSet (Xt t))
    (hUc : ∀ t : Fin T, MeasurableSet (Uct t)) :
    MeasurableSet (feasibleSet U f x₀ (fun t _ _ ↦ Xt t) (fun t _ _ ↦ Uct t)) := by
  rw [feasibleSet_timeVarying_eq]
  by_cases h0 : x₀ ∈ Xt 0
  · have hEq :
        { u : Fin T → ℝ | x₀ ∈ Xt 0 ∧
          ∀ t : Fin T,
            u t ∈ Uct t ∩ actionStatePreimage U f x₀ t (Xt t.succ) (prefixVec t.1 t.2.le u) } =
        ⋂ t : Fin T,
          ((fun u : Fin T → ℝ ↦ u t) ⁻¹' Uct t) ∩
          ((fun u : Fin T → ℝ ↦ (prefixVec t.1 t.2.le u, u t)) ⁻¹'
            { p : (Fin t.1 → ℝ) × ℝ | p.2 ∈ actionStatePreimage U f x₀ t (Xt t.succ) p.1 }) := by
      ext u
      simp [h0]
    rw [hEq]
    refine MeasurableSet.iInter fun t ↦ ?_
    refine ((hUc t).preimage (measurable_pi_apply t)).inter ?_
    exact (measurableSet_actionStatePreimage_graph hU hf (hX t.succ)).preimage
      ((measurable_prefixVec t.1 t.2.le).prodMk (measurable_pi_apply t))
  · have hEmpty :
        { u : Fin T → ℝ | x₀ ∈ Xt 0 ∧
          ∀ t : Fin T,
            u t ∈ Uct t ∩ actionStatePreimage U f x₀ t (Xt t.succ) (prefixVec t.1 t.2.le u) } =
        ∅ := by
      ext u
      simp [h0]
    rw [hEmpty]
    exact MeasurableSet.empty

/-- Every subsequent feasible action section `subsequentSet (feasibleSet U f x₀ X Uc) k hk uPrev`
is Borel measurable under jointly Borel dynamics and constraint graphs. -/
theorem lemma_measurability_subsequent {T m : ℕ} {U : Set ℝ}
    {f : (t : Fin T) → (Fin m → ℝ) → ℝ → (Fin m → ℝ)} {x₀ : Fin m → ℝ}
    {X : (t : Fin (T + 1)) → (Fin t.1 → (Fin m → ℝ)) → (Fin t.1 → ℝ) → Set (Fin m → ℝ)}
    {Uc : (t : Fin T) → (Fin t.1 → (Fin m → ℝ)) → (Fin t.1 → ℝ) → Set ℝ}
    (hU : MeasurableSet U)
    (hf : ∀ t : Fin T, Measurable fun p : (Fin m → ℝ) × ℝ ↦ f t p.1 p.2)
    (hX : ∀ t : Fin (T + 1),
      MeasurableSet { p : ((Fin t.1 → (Fin m → ℝ)) × (Fin t.1 → ℝ)) × (Fin m → ℝ) |
        p.2 ∈ X t p.1.1 p.1.2 })
    (hUc : ∀ t : Fin T,
      MeasurableSet { p : ((Fin t.1 → (Fin m → ℝ)) × (Fin t.1 → ℝ)) × ℝ |
        p.2 ∈ Uc t p.1.1 p.1.2 })
    (k : ℕ) (hk : k ≤ T) (uPrev : Fin k → ℝ) :
    MeasurableSet (subsequentSet (feasibleSet U f x₀ X Uc) k hk uPrev) :=
  measurableSet_subsequentSet (lemma_measurability hU hf hX hUc) k hk uPrev

/-! ### EV charging aggregator example -/

/-- Single-step EV aggregator state transition updating remaining energy demand `ePrev` and
remaining charging time `dPrev` given charging decision `s_t` and time step unit `Δ`. -/
def evStateUpdate {N : ℕ} (Δ : ℝ) (ePrev dPrev s_t : Fin N → ℝ) :
    (Fin N → ℝ) × (Fin N → ℝ) :=
  (fun j ↦ ePrev j - s_t j, fun j ↦ dPrev j - Δ)

/-- Unfolding lemma for `evStateUpdate`. -/
theorem evStateUpdate_def {N : ℕ} (Δ : ℝ) (ePrev dPrev s_t : Fin N → ℝ) :
    evStateUpdate Δ ePrev dPrev s_t = (fun j ↦ ePrev j - s_t j, fun j ↦ dPrev j - Δ) := by rfl

@[simp]
theorem evStateUpdate_fst {N : ℕ} (Δ : ℝ) (ePrev dPrev s_t : Fin N → ℝ) :
    (evStateUpdate Δ ePrev dPrev s_t).1 = fun j ↦ ePrev j - s_t j := by rfl

@[simp]
theorem evStateUpdate_snd {N : ℕ} (Δ : ℝ) (ePrev dPrev s_t : Fin N → ℝ) :
    (evStateUpdate Δ ePrev dPrev s_t).2 = fun j ↦ dPrev j - Δ := by rfl

/-- The EV state transition `evStateUpdate` is jointly continuous in state and charging
decision. -/
theorem continuous_evStateUpdate {N : ℕ} (Δ : ℝ) :
    Continuous (fun q : ((Fin N → ℝ) × (Fin N → ℝ)) × (Fin N → ℝ) ↦
      evStateUpdate Δ q.1.1 q.1.2 q.2) := by
  have hfun : (fun q : ((Fin N → ℝ) × (Fin N → ℝ)) × (Fin N → ℝ) ↦
      evStateUpdate Δ q.1.1 q.1.2 q.2) =
      fun q ↦ (fun j ↦ q.1.1 j - q.2 j, fun j ↦ q.1.2 j - Δ) :=
    funext fun q ↦ evStateUpdate_def Δ q.1.1 q.1.2 q.2
  rw [hfun]
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun j ↦ ?_
    exact ((continuous_apply j).comp (continuous_fst.comp continuous_fst)).sub
      ((continuous_apply j).comp continuous_snd)
  · refine continuous_pi fun j ↦ ?_
    exact ((continuous_apply j).comp (continuous_snd.comp continuous_fst)).sub continuous_const

/-- The EV state transition `evStateUpdate` is jointly Borel measurable. -/
theorem measurable_evStateUpdate {N : ℕ} (Δ : ℝ) :
    Measurable (fun q : ((Fin N → ℝ) × (Fin N → ℝ)) × (Fin N → ℝ) ↦
      evStateUpdate Δ q.1.1 q.1.2 q.2) :=
  (continuous_evStateUpdate Δ).measurable

/-- Multi-step EV aggregator state trajectory obtained by iterating `evStateUpdate` along a
charging schedule `s : Fin T → Fin N → ℝ`. -/
def evStateTraj {T N : ℕ} (Δ : ℝ) (e₀ d₀ : Fin N → ℝ) (s : Fin T → Fin N → ℝ) :
    Fin (T + 1) → (Fin N → ℝ) × (Fin N → ℝ) :=
  Fin.induction (e₀, d₀) (fun t st ↦ evStateUpdate Δ st.1 st.2 (s t))

/-- Unfolding lemma for `evStateTraj`. -/
theorem evStateTraj_def {T N : ℕ} (Δ : ℝ) (e₀ d₀ : Fin N → ℝ) (s : Fin T → Fin N → ℝ) :
    evStateTraj Δ e₀ d₀ s =
      Fin.induction (e₀, d₀) (fun t st ↦ evStateUpdate Δ st.1 st.2 (s t)) := by rfl

@[simp]
theorem evStateTraj_zero {T N : ℕ} (Δ : ℝ) (e₀ d₀ : Fin N → ℝ) (s : Fin T → Fin N → ℝ) :
    evStateTraj Δ e₀ d₀ s 0 = (e₀, d₀) := by
  rw [evStateTraj_def, Fin.induction_zero]

@[simp]
theorem evStateTraj_succ {T N : ℕ} (Δ : ℝ) (e₀ d₀ : Fin N → ℝ) (s : Fin T → Fin N → ℝ)
    (t : Fin T) :
    evStateTraj Δ e₀ d₀ s t.succ =
      evStateUpdate Δ (evStateTraj Δ e₀ d₀ s t.castSucc).1
        (evStateTraj Δ e₀ d₀ s t.castSucc).2 (s t) :=
  Fin.induction_succ (motive := fun _ ↦ (Fin N → ℝ) × (Fin N → ℝ)) (e₀, d₀)
    (fun k st ↦ evStateUpdate Δ st.1 st.2 (s k)) t

/-- Closed-form remaining energy after `t` charging steps: initial demand minus cumulative energy
delivered up to step `t`. -/
theorem evStateTraj_fst {T N : ℕ} (Δ : ℝ) (e₀ d₀ : Fin N → ℝ) (s : Fin T → Fin N → ℝ)
    (t : Fin (T + 1)) (j : Fin N) :
    (evStateTraj Δ e₀ d₀ s t).1 j =
      e₀ j - ∑ k : Fin t.1, s ⟨k.1, lt_of_lt_of_le k.2 (Nat.lt_succ_iff.mp t.2)⟩ j := by
  induction t using Fin.induction with
  | zero =>
    rw [evStateTraj_zero]
    have hsum : (∑ k : Fin (0 : Fin (T + 1)).1,
        s ⟨k.1, lt_of_lt_of_le k.2 (Nat.lt_succ_iff.mp (0 : Fin (T + 1)).2)⟩ j) = 0 := by
      exact Finset.sum_eq_zero fun k _ ↦ Fin.elim0 k
    rw [hsum, sub_zero]
  | succ k ih =>
    rw [evStateTraj_succ, evStateUpdate_fst]
    dsimp only
    rw [ih, sub_sub]
    congr 1
    exact (Fin.sum_univ_castSucc (fun i : Fin (k.1 + 1) ↦
      s ⟨i.1, lt_of_lt_of_le i.2 k.2⟩ j)).symm

/-- Closed-form remaining charging time after `t` steps: `d₀(j) - t * Δ`. -/
theorem evStateTraj_snd {T N : ℕ} (Δ : ℝ) (e₀ d₀ : Fin N → ℝ) (s : Fin T → Fin N → ℝ)
    (t : Fin (T + 1)) (j : Fin N) :
    (evStateTraj Δ e₀ d₀ s t).2 j = d₀ j - (t.1 : ℝ) * Δ := by
  induction t using Fin.induction with
  | zero =>
    simp
  | succ k ih =>
    rw [evStateTraj_succ, evStateUpdate_snd]
    dsimp only
    rw [ih]
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring

/-- Remaining energy at the terminal horizon step `T` equals `e₀(j) - ∑_t s_t(j)`. -/
theorem evStateTraj_last_fst {T N : ℕ} (Δ : ℝ) (e₀ d₀ : Fin N → ℝ) (s : Fin T → Fin N → ℝ)
    (j : Fin N) :
    (evStateTraj Δ e₀ d₀ s (Fin.last T)).1 j = e₀ j - ∑ t : Fin T, s t j := by
  simpa using evStateTraj_fst Δ e₀ d₀ s (Fin.last T) j

/-- For each user `j`, the remaining energy after `T` steps is zero if and only if the cumulative
delivered energy equals the initial demand `e₀(j)`. -/
theorem evStateTraj_last_fst_eq_zero_iff {T N : ℕ} (Δ : ℝ) (e₀ d₀ : Fin N → ℝ)
    (s : Fin T → Fin N → ℝ) (j : Fin N) :
    (evStateTraj Δ e₀ d₀ s (Fin.last T)).1 j = 0 ↔ ∑ t : Fin T, s t j = e₀ j := by
  rw [evStateTraj_last_fst, sub_eq_zero, eq_comm]

/-- Across all users, the terminal remaining energy vector vanishes if and only if every user's
total energy demand is met. -/
theorem evStateTraj_last_energy_eq_zero_iff {T N : ℕ} (Δ : ℝ) (e₀ d₀ : Fin N → ℝ)
    (s : Fin T → Fin N → ℝ) :
    (evStateTraj Δ e₀ d₀ s (Fin.last T)).1 = 0 ↔ ∀ j : Fin N, ∑ t : Fin T, s t j = e₀ j := by
  constructor
  · intro h j
    exact (evStateTraj_last_fst_eq_zero_iff Δ e₀ d₀ s j).mp (congrFun h j)
  · intro h
    funext j
    exact (evStateTraj_last_fst_eq_zero_iff Δ e₀ d₀ s j).mpr (h j)

/-- Embedding of the EV state dynamics under a scheduling policy `π_t(u_t)` into the generic
`stateTraj` transition signature on `Fin (N + N) → ℝ`. -/
def evPolicyTransition {T N : ℕ} (Δ : ℝ) (π : (t : Fin T) → ℝ → (Fin N → ℝ))
    (t : Fin T) (x : Fin (N + N) → ℝ) (u : ℝ) : Fin (N + N) → ℝ :=
  Fin.append (fun j : Fin N ↦ x (Fin.castAdd N j) - π t u j)
    (fun j : Fin N ↦ x (Fin.natAdd N j) - Δ)

/-- Unfolding lemma for `evPolicyTransition`. -/
theorem evPolicyTransition_def {T N : ℕ} (Δ : ℝ) (π : (t : Fin T) → ℝ → (Fin N → ℝ))
    (t : Fin T) (x : Fin (N + N) → ℝ) (u : ℝ) :
    evPolicyTransition Δ π t x u =
      Fin.append (fun j : Fin N ↦ x (Fin.castAdd N j) - π t u j)
        (fun j : Fin N ↦ x (Fin.natAdd N j) - Δ) := by rfl

/-- Any Borel measurable scheduling policy `π_t` induces a jointly Borel measurable transition map
`evPolicyTransition Δ π t`. -/
theorem measurable_evPolicyTransition {T N : ℕ} (Δ : ℝ)
    {π : (t : Fin T) → ℝ → (Fin N → ℝ)} (hπ : ∀ t : Fin T, Measurable (π t)) (t : Fin T) :
    Measurable fun p : (Fin (N + N) → ℝ) × ℝ ↦ evPolicyTransition Δ π t p.1 p.2 := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · have hfun : (fun p : (Fin (N + N) → ℝ) × ℝ ↦
        evPolicyTransition Δ π t p.1 p.2 (Fin.castAdd N j)) =
        fun p ↦ p.1 (Fin.castAdd N j) - π t p.2 j :=
      funext fun p ↦ by rw [evPolicyTransition_def, Fin.append_left]
    rw [hfun]
    exact ((measurable_pi_apply (Fin.castAdd N j)).comp measurable_fst).sub
      (((measurable_pi_apply j).comp (hπ t)).comp measurable_snd)
  · have hfun : (fun p : (Fin (N + N) → ℝ) × ℝ ↦
        evPolicyTransition Δ π t p.1 p.2 (Fin.natAdd N j)) =
        fun p ↦ p.1 (Fin.natAdd N j) - Δ :=
      funext fun p ↦ by rw [evPolicyTransition_def, Fin.append_right]
    rw [hfun]
    exact ((measurable_pi_apply (Fin.natAdd N j)).comp measurable_fst).sub measurable_const

/-- Iterating `evPolicyTransition Δ π` via `stateTraj` agrees with `evStateTraj` along the
disaggregated schedule `s_t = π_t(u_t)`. -/
theorem stateTraj_evPolicyTransition {T N : ℕ} (Δ : ℝ) (π : (t : Fin T) → ℝ → (Fin N → ℝ))
    (e₀ d₀ : Fin N → ℝ) (u : Fin T → ℝ) (t : Fin (T + 1)) :
    stateTraj (evPolicyTransition Δ π) (Fin.append e₀ d₀) u t =
      Fin.append (evStateTraj Δ e₀ d₀ (fun s ↦ π s (u s)) t).1
        (evStateTraj Δ e₀ d₀ (fun s ↦ π s (u s)) t).2 := by
  induction t using Fin.induction with
  | zero =>
    simp
  | succ k ih =>
    rw [stateTraj_succ, ih, evPolicyTransition_def, evStateTraj_succ, evStateUpdate_fst,
      evStateUpdate_snd]
    congr 1 <;> funext j
    · rw [Fin.append_left]
    · rw [Fin.append_right]

/-- Feasibility predicate for an aggregate power trajectory `u` and EV charging schedule `s`
with arrival slots `a`, departure slots `d`, energy demands `e`, and peak charging rates `r`. -/
def evScheduleFeasible {T N : ℕ} (a d : Fin N → ℕ) (e r : Fin N → ℝ)
    (u : Fin T → ℝ) (s : Fin T → Fin N → ℝ) : Prop :=
  (∀ (t : Fin T) (j : Fin N), t.1 + 1 < a j → s t j = 0) ∧
  (∀ (t : Fin T) (j : Fin N), d j < t.1 + 1 → s t j = 0) ∧
  (∀ t : Fin T, ∑ j : Fin N, s t j = u t) ∧
  (∀ j : Fin N, ∑ t : Fin T, s t j = e j) ∧
  (∀ (t : Fin T) (j : Fin N), 0 ≤ s t j ∧ s t j ≤ r j)

/-- Unfolding lemma for `evScheduleFeasible`. -/
theorem evScheduleFeasible_def {T N : ℕ} (a d : Fin N → ℕ) (e r : Fin N → ℝ)
    (u : Fin T → ℝ) (s : Fin T → Fin N → ℝ) :
    evScheduleFeasible a d e r u s ↔
      (∀ (t : Fin T) (j : Fin N), t.1 + 1 < a j → s t j = 0) ∧
      (∀ (t : Fin T) (j : Fin N), d j < t.1 + 1 → s t j = 0) ∧
      (∀ t : Fin T, ∑ j : Fin N, s t j = u t) ∧
      (∀ j : Fin N, ∑ t : Fin T, s t j = e j) ∧
      (∀ (t : Fin T) (j : Fin N), 0 ≤ s t j ∧ s t j ≤ r j) := by exact Iff.rfl

/-- The set of jointly feasible pairs `(u, s)` of aggregate power trajectories and EV charging
schedules. -/
def evChargingSchedules {T N : ℕ} (a d : Fin N → ℕ) (e r : Fin N → ℝ) :
    Set ((Fin T → ℝ) × (Fin T → Fin N → ℝ)) :=
  { p | evScheduleFeasible a d e r p.1 p.2 }

/-- Unfolding lemma for `evChargingSchedules`. -/
theorem evChargingSchedules_def {T N : ℕ} (a d : Fin N → ℕ) (e r : Fin N → ℝ) :
    evChargingSchedules (T := T) a d e r =
      { p | evScheduleFeasible a d e r p.1 p.2 } := by rfl

@[simp]
theorem mem_evChargingSchedules_iff {T N : ℕ} {a d : Fin N → ℕ} {e r : Fin N → ℝ}
    {p : (Fin T → ℝ) × (Fin T → Fin N → ℝ)} :
    p ∈ evChargingSchedules a d e r ↔ evScheduleFeasible a d e r p.1 p.2 := by exact Iff.rfl

/-- The set of feasible aggregate EV power trajectories `u ∈ U^T` admitting a valid charging
schedule `s`. -/
def evFeasibleActionSet {T N : ℕ} (U : Set ℝ) (a d : Fin N → ℕ) (e r : Fin N → ℝ) :
    Set (Fin T → ℝ) :=
  { u | (∀ t : Fin T, u t ∈ U) ∧ ∃ s : Fin T → Fin N → ℝ, evScheduleFeasible a d e r u s }

/-- Unfolding lemma for `evFeasibleActionSet`. -/
theorem evFeasibleActionSet_def {T N : ℕ} (U : Set ℝ) (a d : Fin N → ℕ) (e r : Fin N → ℝ) :
    evFeasibleActionSet (T := T) U a d e r =
      { u | (∀ t : Fin T, u t ∈ U) ∧
        ∃ s : Fin T → Fin N → ℝ, evScheduleFeasible a d e r u s } := by rfl

@[simp]
theorem mem_evFeasibleActionSet_iff {T N : ℕ} {U : Set ℝ} {a d : Fin N → ℕ} {e r : Fin N → ℝ}
    {u : Fin T → ℝ} :
    u ∈ evFeasibleActionSet U a d e r ↔
      (∀ t : Fin T, u t ∈ U) ∧ ∃ s : Fin T → Fin N → ℝ, evScheduleFeasible a d e r u s := by
  exact Iff.rfl

/-- The set of feasible `(u, s)` pairs defined by `evScheduleFeasible` is closed in the product
topology. -/
theorem isClosed_evScheduleFeasible {T N : ℕ} (a d : Fin N → ℕ) (e r : Fin N → ℝ) :
    IsClosed { p : (Fin T → ℝ) × (Fin T → Fin N → ℝ) | evScheduleFeasible a d e r p.1 p.2 } := by
  have hEq :
      { p : (Fin T → ℝ) × (Fin T → Fin N → ℝ) | evScheduleFeasible a d e r p.1 p.2 } =
      (⋂ (t : Fin T) (j : Fin N) (_ : t.1 + 1 < a j),
        { p : (Fin T → ℝ) × (Fin T → Fin N → ℝ) | p.2 t j = 0 }) ∩
      (⋂ (t : Fin T) (j : Fin N) (_ : d j < t.1 + 1),
        { p : (Fin T → ℝ) × (Fin T → Fin N → ℝ) | p.2 t j = 0 }) ∩
      (⋂ t : Fin T,
        { p : (Fin T → ℝ) × (Fin T → Fin N → ℝ) | ∑ j : Fin N, p.2 t j = p.1 t }) ∩
      (⋂ j : Fin N,
        { p : (Fin T → ℝ) × (Fin T → Fin N → ℝ) | ∑ t : Fin T, p.2 t j = e j }) ∩
      (⋂ (t : Fin T) (j : Fin N),
        { p : (Fin T → ℝ) × (Fin T → Fin N → ℝ) | 0 ≤ p.2 t j } ∩
        { p : (Fin T → ℝ) × (Fin T → Fin N → ℝ) | p.2 t j ≤ r j }) := by
    ext p
    simp only [Set.mem_ofPred_eq, evScheduleFeasible_def, Set.mem_inter_iff, Set.mem_iInter,
      and_assoc]
  rw [hEq]
  have hcoord : ∀ (t : Fin T) (j : Fin N),
      Continuous (fun p : (Fin T → ℝ) × (Fin T → Fin N → ℝ) ↦ p.2 t j) :=
    fun t j ↦ (continuous_apply j).comp ((continuous_apply t).comp continuous_snd)
  refine ((((isClosed_iInter fun t ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_eq (hcoord t j) continuous_const).inter
    (isClosed_iInter fun t ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_eq (hcoord t j) continuous_const)).inter
    (isClosed_iInter fun t ↦
      isClosed_eq (continuous_finsetSum _ fun j _ ↦ hcoord t j)
        ((continuous_apply t).comp continuous_fst))).inter
    (isClosed_iInter fun j ↦
      isClosed_eq (continuous_finsetSum _ fun t _ ↦ hcoord t j) continuous_const)).inter
    (isClosed_iInter fun t ↦ isClosed_iInter fun j ↦
      (isClosed_le continuous_const (hcoord t j)).inter
        (isClosed_le (hcoord t j) continuous_const))

/-- The set `evChargingSchedules a d e r` is closed. -/
theorem isClosed_evChargingSchedules {T N : ℕ} (a d : Fin N → ℕ) (e r : Fin N → ℝ) :
    IsClosed (evChargingSchedules (T := T) a d e r) := by
  rw [evChargingSchedules_def]
  exact isClosed_evScheduleFeasible a d e r

/-- Every feasible `(u, s)` pair lies in the compact product box
`[0, ∑ j, r j]^T × (∏ t, ∏ j, [0, r j])`, so the feasible `(u, s)` set is compact. -/
theorem isCompact_evScheduleFeasible {T N : ℕ} (a d : Fin N → ℕ) (e r : Fin N → ℝ) :
    IsCompact { p : (Fin T → ℝ) × (Fin T → Fin N → ℝ) | evScheduleFeasible a d e r p.1 p.2 } := by
  let Ku : Set (Fin T → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) (∑ j : Fin N, r j)
  let Ks : Set (Fin T → Fin N → ℝ) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun j ↦ Set.Icc (0 : ℝ) (r j)
  have hKu : IsCompact Ku := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hKs : IsCompact Ks := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine (hKu.prod hKs).of_isClosed_subset (isClosed_evScheduleFeasible a d e r) ?_
  rintro ⟨u, s⟩ hp
  rcases (evScheduleFeasible_def a d e r u s).mp hp with ⟨_, _, hsumU, _, hbounds⟩
  refine ⟨?_, ?_⟩
  · intro t _
    dsimp only
    refine ⟨?_, ?_⟩
    · rw [← hsumU t]
      exact Finset.sum_nonneg fun j _ ↦ (hbounds t j).1
    · rw [← hsumU t]
      exact Finset.sum_le_sum fun j _ ↦ (hbounds t j).2
  · intro t _ j _
    exact hbounds t j

/-- The set `evChargingSchedules a d e r` is compact. -/
theorem isCompact_evChargingSchedules {T N : ℕ} (a d : Fin N → ℕ) (e r : Fin N → ℝ) :
    IsCompact (evChargingSchedules (T := T) a d e r) := by
  rw [evChargingSchedules_def]
  exact isCompact_evScheduleFeasible a d e r

/-- The projection of feasible EV schedules onto aggregate action trajectories `u` is compact. -/
theorem isCompact_evFeasibleActionProjection {T N : ℕ} (a d : Fin N → ℕ) (e r : Fin N → ℝ) :
    IsCompact { u : Fin T → ℝ | ∃ s : Fin T → Fin N → ℝ, evScheduleFeasible a d e r u s } := by
  have hEq :
      { u : Fin T → ℝ | ∃ s : Fin T → Fin N → ℝ, evScheduleFeasible a d e r u s } =
      Prod.fst '' { p : (Fin T → ℝ) × (Fin T → Fin N → ℝ) |
        evScheduleFeasible a d e r p.1 p.2 } := by
    ext u
    simp
  rw [hEq]
  exact (isCompact_evScheduleFeasible a d e r).image continuous_fst

/-- The projection of feasible EV schedules onto aggregate action trajectories `u` is closed. -/
theorem isClosed_evFeasibleActionProjection {T N : ℕ} (a d : Fin N → ℕ) (e r : Fin N → ℝ) :
    IsClosed { u : Fin T → ℝ | ∃ s : Fin T → Fin N → ℝ, evScheduleFeasible a d e r u s } :=
  (isCompact_evFeasibleActionProjection a d e r).isClosed

/-- For any closed action space `U`, the feasible EV action trajectory set
`evFeasibleActionSet U a d e r` is compact. -/
theorem isCompact_evFeasibleActionSet {T N : ℕ} {U : Set ℝ} (hU : IsClosed U)
    (a d : Fin N → ℕ) (e r : Fin N → ℝ) :
    IsCompact (evFeasibleActionSet (T := T) U a d e r) := by
  have hEq : evFeasibleActionSet (T := T) U a d e r =
      (Set.univ.pi fun _ : Fin T ↦ U) ∩
      { u : Fin T → ℝ | ∃ s : Fin T → Fin N → ℝ, evScheduleFeasible a d e r u s } := by
    ext u
    simp [mem_evFeasibleActionSet_iff]
  rw [hEq]
  exact (isCompact_evFeasibleActionProjection a d e r).inter_left
    (isClosed_set_pi fun _ _ ↦ hU)

/-- For any closed action space `U`, the feasible EV action trajectory set
`evFeasibleActionSet U a d e r` is closed. -/
theorem isClosed_evFeasibleActionSet {T N : ℕ} {U : Set ℝ} (hU : IsClosed U)
    (a d : Fin N → ℕ) (e r : Fin N → ℝ) :
    IsClosed (evFeasibleActionSet (T := T) U a d e r) :=
  (isCompact_evFeasibleActionSet hU a d e r).isClosed

/-- For any Borel measurable action space `U`, the feasible EV action trajectory set
`evFeasibleActionSet U a d e r` is Borel measurable. -/
theorem measurableSet_evFeasibleActionSet {T N : ℕ} {U : Set ℝ} (hU : MeasurableSet U)
    (a d : Fin N → ℕ) (e r : Fin N → ℝ) :
    MeasurableSet (evFeasibleActionSet (T := T) U a d e r) := by
  have hEq : evFeasibleActionSet (T := T) U a d e r =
      (Set.univ.pi fun _ : Fin T ↦ U) ∩
      { u : Fin T → ℝ | ∃ s : Fin T → Fin N → ℝ, evScheduleFeasible a d e r u s } := by
    ext u
    simp [mem_evFeasibleActionSet_iff]
  rw [hEq]
  exact (MeasurableSet.univ_pi fun _ ↦ hU).inter
    (isClosed_evFeasibleActionProjection a d e r).measurableSet

end

end Papers.arxiv_2012_11261
