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

public import Papers.arxiv_2012_00961.Model

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Information State, Sufficient-Statistic Filtering, and Observation/Cost Kernels

Aggregate state and observation kernels, recursive information state $(s_t, z_t)$,
sufficient-statistic filtering of the faulty-component count $m_t$ given observation-action
histories, and reduced observation and per-step expected cost functions for `arXiv:2012.00961`.

## Main declarations

- `Papers.arxiv_2012_00961.aggKernelPMF`, `Papers.arxiv_2012_00961.obsGenPMF`: aggregate
  state transition kernel and observation generation kernel.
- `Papers.arxiv_2012_00961.InfoState`, `Papers.arxiv_2012_00961.ObsActHistory`,
  `Papers.arxiv_2012_00961.hatF`, `Papers.arxiv_2012_00961.infoStateOfHistory`: information
  state $(s_t, z_t)$ and recursive update map $\hat f$ (Lemma 1).
- `Papers.arxiv_2012_00961.ValidObsActHistory`,
  `Papers.arxiv_2012_00961.infoStateOfHistory_eq_lastObs_trailingNone`: verification that on
  every valid history, $s_t$ is the most recent non-blank observation (defaulting to $0$ at
  $t = 1$) and $z_t$ is the elapsed time since that observation.
- `Papers.arxiv_2012_00961.CausalPolicy`, `Papers.arxiv_2012_00961.InfoPolicy`,
  `Papers.arxiv_2012_00961.stepJointPMF`, `Papers.arxiv_2012_00961.trajPMF`,
  `Papers.arxiv_2012_00961.histPMF`, `Papers.arxiv_2012_00961.trajPMF_eq_histPMF_bind`:
  causal strategies, induced trajectory distributions, and the policy-independent Bayesian
  filtering identity $\mathbb{P}(m_t = m \mid h_{1:t}) = T_m^{z_t}(m, s_t)$.
- `Papers.arxiv_2012_00961.obsKernelPMF`, `Papers.arxiv_2012_00961.obsKernelPMF_apply`,
  `Papers.arxiv_2012_00961.nextObsPMF_eq_histPMF_bind_obsKernelPMF`: reduced observation kernel
  and Lemma 2 (`\label{lemma:prob_o}`, equation `(8)`).
- `Papers.arxiv_2012_00961.hatC`, `Papers.arxiv_2012_00961.hatC_eq_sum_tmStepPMF`,
  `Papers.arxiv_2012_00961.histFinset`,
  `Papers.arxiv_2012_00961.expectedStepCost_eq_sum_histPMF_hatC`: reduced expected step cost
  function $\hat c(s_t, z_t, u_t)$, finite history support, and Lemma 3.

## Source correspondence

Corresponds to `final.tex` (`arXiv:2012.00961`, Sections II–III):
- Equations `(1)`–`(3)` and `(6)`:
  `aggKernelPMF`, `componentStepPMF_map_faultyCount_eq_aggKernelPMF`, `obsGenPMF`.
- Lemma 1: `InfoState`, `hatF`, `infoStateOfHistory`,
  `infoStateOfHistory_snoc`, `infoStateOfHistory_eq_lastObs_trailingNone`.
- Lemma 2 (`\label{lemma:prob_o}`, equation `(8)` `\label{eq:prob_o}`): `obsKernelPMF`,
  `obsKernelPMF_apply`, `nextObsPMF_eq_histPMF_bind_obsKernelPMF`.
- Lemma 3 (equation `(10)` `\label{eq:hat_c}`): `hatC`, `hatC_eq_sum_tmStepPMF`,
  `expectedStepCost_eq_sum_histPMF_hatC`.

## Formalization Notes

In `final.tex` (`\label{eq:prob_o}`, lines 200–201), a `+` sign is omitted at the line break
between $\mathbb{1}(u_t = 1, o_{t+1} = \mathtt{blank})$ and
$\mathbb{1}(u_t = 2) T_m^{1+z_t}(o_{t+1}, s_t)$. Here `obsKernelPMF_apply` states the exact
three-branch evaluation over the mutually exclusive cases.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2012_00961

/-! ### Aggregate State and Observation Kernels -/

/-- Aggregate transition kernel of the faulty-component count $m_{t+1} \in \{0, \dots, n\}$
given $(m_t, u_t)$: passive transition `TmPMF` under `doNothing` or `inspect`, and reset
`PMF.pure 0` under `repair`. -/
def aggKernelPMF (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (m : Fin (n + 1)) (u : FaultAction) :
    PMF (Fin (n + 1)) :=
  match u with
  | .doNothing | .inspect => TmPMF n p hp m
  | .repair => PMF.pure 0

lemma aggKernelPMF_def (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (m : Fin (n + 1)) (u : FaultAction) :
    aggKernelPMF n p hp m u =
      match u with
      | .doNothing | .inspect => TmPMF n p hp m
      | .repair => PMF.pure 0 := by
  cases u <;> rfl

@[simp] lemma aggKernelPMF_doNothing (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (m : Fin (n + 1)) :
    aggKernelPMF n p hp m .doNothing = TmPMF n p hp m := by
  simp [aggKernelPMF]

@[simp] lemma aggKernelPMF_inspect (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (m : Fin (n + 1)) :
    aggKernelPMF n p hp m .inspect = TmPMF n p hp m := by
  simp [aggKernelPMF]

@[simp] lemma aggKernelPMF_repair (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (m : Fin (n + 1)) :
    aggKernelPMF n p hp m .repair = PMF.pure 0 := by
  simp [aggKernelPMF]

/-- Exact lumpability of the `n`-component transition kernel onto `aggKernelPMF`. -/
theorem componentStepPMF_map_faultyCount_eq_aggKernelPMF (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1)
    (x : Fin n → Bool) (u : FaultAction) :
    (componentStepPMF n p hp x u).map faultyCount = aggKernelPMF n p hp (faultyCount x) u := by
  rw [componentStepPMF_map_faultyCount]
  cases u <;> simp [TmPMF_def]

/-- Observation generation kernel $\mathbb{P}(o_{t+1} \mid u_t, m_{t+1})$: `none` (`blank`) under
`doNothing`, `some mNext` under `inspect`, and `some 0` under `repair`. -/
def obsGenPMF (n : ℕ) (u : FaultAction) (mNext : Fin (n + 1)) :
    PMF (Option (Fin (n + 1))) :=
  match u with
  | .doNothing => PMF.pure none
  | .inspect => PMF.pure (some mNext)
  | .repair => PMF.pure (some 0)

lemma obsGenPMF_def (n : ℕ) (u : FaultAction) (mNext : Fin (n + 1)) :
    obsGenPMF n u mNext =
      match u with
      | .doNothing => PMF.pure none
      | .inspect => PMF.pure (some mNext)
      | .repair => PMF.pure (some 0) := by
  cases u <;> rfl

@[simp] lemma obsGenPMF_doNothing (n : ℕ) (mNext : Fin (n + 1)) :
    obsGenPMF n .doNothing mNext = PMF.pure none := by
  simp [obsGenPMF]

@[simp] lemma obsGenPMF_inspect (n : ℕ) (mNext : Fin (n + 1)) :
    obsGenPMF n .inspect mNext = PMF.pure (some mNext) := by
  simp [obsGenPMF]

@[simp] lemma obsGenPMF_repair (n : ℕ) (mNext : Fin (n + 1)) :
    obsGenPMF n .repair mNext = PMF.pure (some 0) := by
  simp [obsGenPMF]

/-! ### Information State $(s_t, z_t)$ and Lemma 1 -/

/-- Information state $(s_t, z_t) \in \{0, \dots, n\} \times \mathbb{N}$ recording the latest
non-blank faulty-component observation $s_t$ and the elapsed time $z_t$ since that observation. -/
abbrev InfoState (n : ℕ) := Fin (n + 1) × ℕ

/-- Finite sequence of executed control actions and subsequent observations
$((u_1, o_2), \dots, (u_{t-1}, o_t))$ following the initial observation $o_1 = 0$. -/
abbrev ObsActHistory (n : ℕ) := List (FaultAction × Option (Fin (n + 1)))

/-- Recursive information-state update map $\hat f(s_t, z_t, u_t, o_{t+1})$ from Lemma 1. -/
def hatF {n : ℕ} (sz : InfoState n) (u : FaultAction) (o : Option (Fin (n + 1))) :
    InfoState n :=
  match u with
  | .doNothing => (sz.1, sz.2 + 1)
  | .inspect => (o.getD sz.1, 0)
  | .repair => (0, 0)

lemma hatF_def {n : ℕ} (sz : InfoState n) (u : FaultAction) (o : Option (Fin (n + 1))) :
    hatF sz u o =
      match u with
      | .doNothing => (sz.1, sz.2 + 1)
      | .inspect => (o.getD sz.1, 0)
      | .repair => (0, 0) := by
  cases u <;> rfl

@[simp] lemma hatF_doNothing {n : ℕ} (sz : InfoState n) (o : Option (Fin (n + 1))) :
    hatF sz .doNothing o = (sz.1, sz.2 + 1) := by
  simp [hatF]

@[simp] lemma hatF_inspect {n : ℕ} (sz : InfoState n) (o : Option (Fin (n + 1))) :
    hatF sz .inspect o = (o.getD sz.1, 0) := by
  simp [hatF]

lemma hatF_inspect_some {n : ℕ} (sz : InfoState n) (m : Fin (n + 1)) :
    hatF sz .inspect (some m) = (m, 0) := by
  simp [hatF]

@[simp] lemma hatF_repair {n : ℕ} (sz : InfoState n) (o : Option (Fin (n + 1))) :
    hatF sz .repair o = (0, 0) := by
  simp [hatF]

/-- Information state $(s_t, z_t)$ induced by an observation-action history `h` starting from
initial state $(s_1, z_1) = (0, 0)$ (corresponding to $o_1 = 0$). -/
def infoStateOfHistory {n : ℕ} (h : ObsActHistory n) : InfoState n :=
  h.foldl (fun sz uo ↦ hatF sz uo.1 uo.2) (0, 0)

@[simp] lemma infoStateOfHistory_nil (n : ℕ) :
    infoStateOfHistory ([] : ObsActHistory n) = (0, 0) := by
  rw [infoStateOfHistory, List.foldl_nil]

lemma infoStateOfHistory_append {n : ℕ} (h₁ h₂ : ObsActHistory n) :
    infoStateOfHistory (h₁ ++ h₂) =
      h₂.foldl (fun sz uo ↦ hatF sz uo.1 uo.2) (infoStateOfHistory h₁) := by
  rw [infoStateOfHistory, List.foldl_append]
  rfl

/-- **Lemma 1**: Appending a one-step action-observation pair `(u, o)` to
a history `h` updates the information state via
`(s_{t+1}, z_{t+1}) = \hat f(s_t, z_t, u_t, o_{t+1})`. -/
@[simp] theorem infoStateOfHistory_snoc {n : ℕ} (h : ObsActHistory n)
    (u : FaultAction) (o : Option (Fin (n + 1))) :
    infoStateOfHistory (h ++ [(u, o)]) = hatF (infoStateOfHistory h) u o := by
  rw [infoStateOfHistory_append, List.foldl_cons, List.foldl_nil]

theorem infoStateOfHistory_snoc_doNothing {n : ℕ} (h : ObsActHistory n)
    (o : Option (Fin (n + 1))) :
    infoStateOfHistory (h ++ [(.doNothing, o)]) =
      ((infoStateOfHistory h).1, (infoStateOfHistory h).2 + 1) := by
  simp

theorem infoStateOfHistory_snoc_inspect_some {n : ℕ} (h : ObsActHistory n) (m : Fin (n + 1)) :
    infoStateOfHistory (h ++ [(.inspect, some m)]) = (m, 0) := by
  simp

theorem infoStateOfHistory_snoc_repair {n : ℕ} (h : ObsActHistory n)
    (o : Option (Fin (n + 1))) :
    infoStateOfHistory (h ++ [(.repair, o)]) = (0, 0) := by
  simp

/-- One-step consistency between an executed action and the resulting observation: `doNothing`
produces `none`, `inspect` produces `some m`, and `repair` produces `some 0`. -/
def ValidObsActStep {n : ℕ} (uo : FaultAction × Option (Fin (n + 1))) : Prop :=
  match uo.1 with
  | .doNothing => uo.2 = none
  | .inspect => uo.2.isSome
  | .repair => uo.2 = some 0

/-- Predicate asserting that every action-observation pair in `h` obeys the observation model. -/
def ValidObsActHistory {n : ℕ} (h : ObsActHistory n) : Prop :=
  ∀ uo ∈ h, ValidObsActStep uo

lemma validObsActHistory_nil (n : ℕ) :
    ValidObsActHistory ([] : ObsActHistory n) := by
  intro _ hmem
  cases hmem

lemma validObsActHistory_snoc_iff {n : ℕ} (h : ObsActHistory n)
    (uo : FaultAction × Option (Fin (n + 1))) :
    ValidObsActHistory (h ++ [uo]) ↔ ValidObsActHistory h ∧ ValidObsActStep uo := by
  simp only [ValidObsActHistory, List.mem_append, List.mem_singleton]
  constructor
  · intro hall
    exact ⟨fun x hx ↦ hall x (Or.inl hx), hall uo (Or.inr rfl)⟩
  · rintro ⟨hh, huo⟩ x (hx | rfl)
    · exact hh x hx
    · exact huo

/-- Number of consecutive trailing `none` (blank) observations at the end of `h`, i.e., elapsed
steps since the most recent non-blank observation (or since $t = 1$ if all observations are
blank). -/
def trailingNoneCount {n : ℕ} (h : ObsActHistory n) : ℕ :=
  h.foldl (fun z uo ↦ match uo.2 with | none => z + 1 | some _ => 0) 0

@[simp] lemma trailingNoneCount_nil (n : ℕ) :
    trailingNoneCount ([] : ObsActHistory n) = 0 := by
  rw [trailingNoneCount, List.foldl_nil]

@[simp] lemma trailingNoneCount_snoc_none {n : ℕ} (h : ObsActHistory n) (u : FaultAction) :
    trailingNoneCount (h ++ [(u, none)]) = trailingNoneCount h + 1 := by
  simp [trailingNoneCount, List.foldl_append]

@[simp] lemma trailingNoneCount_snoc_some {n : ℕ} (h : ObsActHistory n)
    (u : FaultAction) (s : Fin (n + 1)) :
    trailingNoneCount (h ++ [(u, some s)]) = 0 := by
  simp [trailingNoneCount, List.foldl_append]

/-- Direct non-recursive characterization of $(s_t, z_t)$ on any valid observation-action
history: $s_t$ is the last non-blank element of `[some 0] ++ h.map Prod.snd` (defaulting to `0` at
$t = 1$) and $z_t$ is the elapsed steps since that observation. -/
theorem infoStateOfHistory_eq_lastObs_trailingNone {n : ℕ} {h : ObsActHistory n}
    (hv : ValidObsActHistory h) :
    infoStateOfHistory h =
      (((some 0 :: h.map Prod.snd).filterMap id).getLast (by simp), trailingNoneCount h) := by
  induction h using List.reverseRecOn with
  | nil =>
    simp
  | append_singleton h uo ih =>
    rcases (validObsActHistory_snoc_iff h uo).mp hv with ⟨hv_h, hv_uo⟩
    have ih' := ih hv_h
    rcases uo with ⟨u, o⟩
    cases u with
    | doNothing =>
      have ho : o = none := hv_uo
      subst ho
      simp [ih', List.filterMap_append]
    | inspect =>
      obtain ⟨s, rfl⟩ : ∃ s, o = some s := Option.isSome_iff_exists.mp hv_uo
      simp [List.filterMap_append]
    | repair =>
      have ho : o = some 0 := hv_uo
      subst ho
      simp [List.filterMap_append]

/-! ### Causal Strategies, Trajectory Distributions, and Filtering Invariant -/

/-- Causal control strategy mapping available observation-action history to a control action. -/
abbrev CausalPolicy (n : ℕ) := ObsActHistory n → FaultAction

/-- Markovian information-state strategy mapping $(s_t, z_t)$ to a control action. -/
abbrev InfoPolicy (n : ℕ) := InfoState n → FaultAction

/-- Lift an information-state policy $\pi(s_t, z_t)$ to a causal history policy
$g(h_{1:t}) = \pi(\mathrm{infoStateOfHistory}(h_{1:t}))$. -/
def CausalPolicy.ofInfoPolicy {n : ℕ} (π : InfoPolicy n) : CausalPolicy n :=
  fun h ↦ π (infoStateOfHistory h)

@[simp] lemma CausalPolicy.ofInfoPolicy_apply {n : ℕ} (π : InfoPolicy n) (h : ObsActHistory n) :
    CausalPolicy.ofInfoPolicy π h = π (infoStateOfHistory h) := by
  rw [CausalPolicy.ofInfoPolicy]

/-- One-step joint transition kernel of $(m_t, h_{1:t}) \mapsto (m_{t+1}, h_{1:t+1})$ under
causal strategy `g`. -/
def stepJointPMF (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (g : CausalPolicy n)
    (mh : Fin (n + 1) × ObsActHistory n) : PMF (Fin (n + 1) × ObsActHistory n) :=
  (aggKernelPMF n p hp mh.1 (g mh.2)).bind fun m' ↦
    (obsGenPMF n (g mh.2) m').map fun o' ↦
      (m', mh.2 ++ [(g mh.2, o')])

/-- Joint probability mass function of $(m_{t+1}, h_{1:t+1})$ at 0-indexed step `t` under
causal strategy `g`, initialized at $(m_1, h_{1:1}) = (0, [])$. -/
def trajPMF (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (g : CausalPolicy n) :
    ℕ → PMF (Fin (n + 1) × ObsActHistory n)
  | 0 => PMF.pure (0, [])
  | t + 1 => (trajPMF n p hp g t).bind (stepJointPMF n p hp g)

@[simp] lemma trajPMF_zero (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (g : CausalPolicy n) :
    trajPMF n p hp g 0 = PMF.pure (0, []) := by
  rw [trajPMF]

lemma trajPMF_succ (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (g : CausalPolicy n) (t : ℕ) :
    trajPMF n p hp g (t + 1) = (trajPMF n p hp g t).bind (stepJointPMF n p hp g) := by
  rw [trajPMF]

/-- Marginal probability mass function of the observation-action history at step `t` under `g`. -/
abbrev histPMF (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (g : CausalPolicy n) (t : ℕ) :
    PMF (ObsActHistory n) :=
  (trajPMF n p hp g t).map Prod.snd

@[simp] lemma histPMF_zero (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (g : CausalPolicy n) :
    histPMF n p hp g 0 = PMF.pure [] := by
  simp [histPMF, PMF.map]

private def beliefLiftPMF (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (h : ObsActHistory n) :
    PMF (Fin (n + 1) × ObsActHistory n) :=
  (tmStepPMF n p hp (infoStateOfHistory h).2 (infoStateOfHistory h).1).map fun m ↦ (m, h)

private lemma step_beliefLiftPMF_eq (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1)
    (g : CausalPolicy n) (h : ObsActHistory n) :
    (beliefLiftPMF n p hp h).bind (stepJointPMF n p hp g) =
      (((beliefLiftPMF n p hp h).bind (stepJointPMF n p hp g)).map Prod.snd).bind
        (beliefLiftPMF n p hp) := by
  unfold beliefLiftPMF stepJointPMF
  simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
  cases hu : g h with
  | doNothing =>
    simp only [aggKernelPMF_doNothing, obsGenPMF_doNothing, PMF.pure_bind,
      infoStateOfHistory_snoc_doNothing, Function.comp_apply, PMF.bind_const, tmStepPMF_succ,
      PMF.bind_bind]
    rfl
  | inspect =>
    simp only [aggKernelPMF_inspect, obsGenPMF_inspect, PMF.pure_bind,
      infoStateOfHistory_snoc_inspect_some, tmStepPMF_zero, Function.comp_apply]
  | repair =>
    simp [aggKernelPMF_repair, obsGenPMF_repair, PMF.bind_const, tmStepPMF_zero]

/-- **Sufficient-statistic filtering theorem**: For every causal strategy `g` and time `t`, the
joint distribution of `(m_t, h_{1:t})` factors into the marginal history distribution `histPMF`
and the policy-independent posterior `tmStepPMF n p hp z_t s_t` determined solely by
`(s_t, z_t) = infoStateOfHistory h_{1:t}`. -/
theorem trajPMF_eq_histPMF_bind (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1)
    (g : CausalPolicy n) (t : ℕ) :
    trajPMF n p hp g t =
      (histPMF n p hp g t).bind fun h ↦
        (tmStepPMF n p hp (infoStateOfHistory h).2 (infoStateOfHistory h).1).map fun m ↦
          (m, h) := by
  change trajPMF n p hp g t = (histPMF n p hp g t).bind (beliefLiftPMF n p hp)
  induction t with
  | zero =>
    simp [beliefLiftPMF, PMF.map]
  | succ t ih =>
    have hstep : trajPMF n p hp g (t + 1) =
        (histPMF n p hp g t).bind fun h ↦
          (beliefLiftPMF n p hp h).bind (stepJointPMF n p hp g) := by
      rw [trajPMF_succ, ih, PMF.bind_bind]
    have hmarg : histPMF n p hp g (t + 1) =
        (histPMF n p hp g t).bind fun h ↦
          ((beliefLiftPMF n p hp h).bind (stepJointPMF n p hp g)).map Prod.snd := by
      rw [histPMF, hstep, PMF.map_bind]
    rw [hstep, hmarg, PMF.bind_bind]
    congr 1
    funext h
    exact step_beliefLiftPMF_eq n p hp g h

lemma trajPMF_apply_eq_histPMF_mul (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1)
    (g : CausalPolicy n) (t : ℕ) (m : Fin (n + 1)) (h : ObsActHistory n) :
    trajPMF n p hp g t (m, h) =
      histPMF n p hp g t h *
        tmStepPMF n p hp (infoStateOfHistory h).2 (infoStateOfHistory h).1 m := by
  rw [trajPMF_eq_histPMF_bind, PMF.bind_apply]
  refine (tsum_eq_single h ?_).trans ?_
  · intro h' hh'
    have hzero :
        ((tmStepPMF n p hp (infoStateOfHistory h').2 (infoStateOfHistory h').1).map
          fun m' ↦ (m', h')) (m, h) = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun m' _ ↦ ?_
      have hne : (m, h) ≠ (m', h') := fun heq ↦ hh' (congrArg Prod.snd heq).symm
      split_ifs with hif
      · exact absurd hif hne
      · rfl
    rw [hzero, mul_zero]
  · congr 1
    rw [PMF.map_apply, tsum_fintype]
    refine (Finset.sum_eq_single m ?_ ?_).trans ?_
    · intro m' _ hm'
      have hne : (m, h) ≠ (m', h) := fun heq ↦ hm' (congrArg Prod.fst heq).symm
      split_ifs with hif
      · exact absurd hif hne
      · rfl
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
    · simp

/-- Every state-history pair `(m, h)` in the support of `trajPMF n p hp g t` has history length
`t` and satisfies `ValidObsActHistory h`. -/
theorem trajPMF_validObsActHistory (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1)
    (g : CausalPolicy n) (t : ℕ) {m : Fin (n + 1)} {h : ObsActHistory n}
    (hmem : (m, h) ∈ (trajPMF n p hp g t).support) :
    h.length = t ∧ ValidObsActHistory h := by
  induction t generalizing m h with
  | zero =>
    rw [trajPMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hmem
    rcases Prod.mk.inj hmem with ⟨_, rfl⟩
    exact ⟨rfl, validObsActHistory_nil n⟩
  | succ t ih =>
    rw [trajPMF_succ, PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨⟨m₀, h₀⟩, hm₀, hstep⟩
    rcases ih hm₀ with ⟨hlen₀, hv₀⟩
    unfold stepJointPMF at hstep
    rw [PMF.mem_support_bind_iff] at hstep
    rcases hstep with ⟨m', _, hobs⟩
    rw [PMF.mem_support_map_iff] at hobs
    rcases hobs with ⟨o', ho', heq⟩
    rcases Prod.mk.inj heq with ⟨_, rfl⟩
    refine ⟨by simp [hlen₀], (validObsActHistory_snoc_iff h₀ (g h₀, o')).mpr ⟨hv₀, ?_⟩⟩
    cases hu : g h₀ with
    | doNothing =>
      rw [hu, obsGenPMF_doNothing, PMF.support_pure, Set.mem_singleton_iff] at ho'
      simpa [ValidObsActStep] using ho'
    | inspect =>
      rw [hu, obsGenPMF_inspect, PMF.support_pure, Set.mem_singleton_iff] at ho'
      subst ho'
      simp [ValidObsActStep]
    | repair =>
      rw [hu, obsGenPMF_repair, PMF.support_pure, Set.mem_singleton_iff] at ho'
      simpa [ValidObsActStep] using ho'

/-! ### Reduced Observation Kernel and Lemma 2 -/

/-- Reduced conditional observation kernel $\mathbb{P}(o_{t+1} \mid s_t, z_t, u_t)$
(Lemma 2). -/
def obsKernelPMF (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (sz : InfoState n) (u : FaultAction) :
    PMF (Option (Fin (n + 1))) :=
  match u with
  | .doNothing => PMF.pure none
  | .inspect => (tmStepPMF n p hp (sz.2 + 1) sz.1).map some
  | .repair => PMF.pure (some 0)

lemma obsKernelPMF_def (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (sz : InfoState n) (u : FaultAction) :
    obsKernelPMF n p hp sz u =
      match u with
      | .doNothing => PMF.pure none
      | .inspect => (tmStepPMF n p hp (sz.2 + 1) sz.1).map some
      | .repair => PMF.pure (some 0) := by
  cases u <;> rfl

@[simp] lemma obsKernelPMF_doNothing (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (sz : InfoState n) :
    obsKernelPMF n p hp sz .doNothing = PMF.pure none := by
  simp [obsKernelPMF]

@[simp] lemma obsKernelPMF_inspect (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (sz : InfoState n) :
    obsKernelPMF n p hp sz .inspect = (tmStepPMF n p hp (sz.2 + 1) sz.1).map some := by
  simp [obsKernelPMF]

@[simp] lemma obsKernelPMF_repair (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (sz : InfoState n) :
    obsKernelPMF n p hp sz .repair = PMF.pure (some 0) := by
  simp [obsKernelPMF]

/-- **Equation `(8)`**: Explicit matrix-power evaluation of the
conditional observation distribution $\mathbb{P}(o_{t+1} \mid s_t, z_t, u_t)$. -/
theorem obsKernelPMF_apply (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1)
    (sz : InfoState n) (u : FaultAction) (o : Option (Fin (n + 1))) :
    (obsKernelPMF n p hp sz u o).toReal =
      match u, o with
      | .doNothing, none => 1
      | .doNothing, some _ => 0
      | .inspect, none => 0
      | .inspect, some m' => (TmMat n p hp ^ (sz.2 + 1)) m' sz.1
      | .repair, none => 0
      | .repair, some m' => if m' = 0 then 1 else 0 := by
  cases u with
  | doNothing =>
    cases o <;> simp [PMF.pure_apply]
  | inspect =>
    cases o with
    | none =>
      simp [PMF.map_apply]
    | some m' =>
      dsimp only
      rw [obsKernelPMF_inspect, PMF.map_apply, tsum_fintype, tmMat_pow_apply]
      congr 1
      refine (Finset.sum_eq_single m' ?_ ?_).trans ?_
      · intro k _ hk
        have hne : (some m' : Option (Fin (n + 1))) ≠ some k :=
          fun h ↦ hk (Option.some.inj h).symm
        split_ifs with hif
        · exact absurd hif hne
        · rfl
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
      · simp
  | repair =>
    cases o with
    | none => simp [PMF.pure_apply]
    | some m' =>
      dsimp only
      rw [obsKernelPMF_repair, PMF.pure_apply]
      by_cases hm' : m' = 0
      · subst hm'
        simp
      · have hne : (some m' : Option (Fin (n + 1))) ≠ some 0 :=
          fun h ↦ hm' (Option.some.inj h)
        simp [hm', hne]

/-- **Lemma 2**: Under any causal strategy `g`, the joint distribution
of `(h_{1:t}, o_{t+1})` is obtained by sampling `h_{1:t} ~ histPMF` and then drawing
`o_{t+1} ~ obsKernelPMF n p hp (infoStateOfHistory h_{1:t}) (g h_{1:t})`, showing that the
conditional law of $o_{t+1}$ given $h_{1:t}$ depends on $g$ only through $u_t = g(h_{1:t})$. -/
theorem nextObsPMF_eq_histPMF_bind_obsKernelPMF (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1)
    (g : CausalPolicy n) (t : ℕ) :
    ((trajPMF n p hp g t).bind fun mh ↦
      (aggKernelPMF n p hp mh.1 (g mh.2)).bind fun m' ↦
        (obsGenPMF n (g mh.2) m').map fun o' ↦ (mh.2, o')) =
    (histPMF n p hp g t).bind fun h ↦
      (obsKernelPMF n p hp (infoStateOfHistory h) (g h)).map fun o' ↦ (h, o') := by
  rw [trajPMF_eq_histPMF_bind, PMF.bind_bind]
  congr 1
  funext h
  simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
  cases hu : g h with
  | doNothing =>
    simp [obsKernelPMF_doNothing, PMF.bind_const]
  | inspect =>
    simp [obsKernelPMF_inspect, tmStepPMF_succ, PMF.bind_bind]
    rfl
  | repair =>
    simp [obsKernelPMF_repair, PMF.bind_const]

/-- Marginal history recursion induced by Lemma 2: `histPMF (t + 1)` evolves solely through
`infoStateOfHistory h` and `obsKernelPMF`. -/
theorem histPMF_succ (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (g : CausalPolicy n) (t : ℕ) :
    histPMF n p hp g (t + 1) =
      (histPMF n p hp g t).bind fun h ↦
        (obsKernelPMF n p hp (infoStateOfHistory h) (g h)).map fun o' ↦
          h ++ [(g h, o')] := by
  have hmap :
      histPMF n p hp g (t + 1) =
        ((trajPMF n p hp g t).bind fun mh ↦
          (aggKernelPMF n p hp mh.1 (g mh.2)).bind fun m' ↦
            (obsGenPMF n (g mh.2) m').map fun o' ↦ (mh.2, o')).map
          fun ho ↦ ho.1 ++ [(g ho.1, ho.2)] := by
    rw [histPMF, trajPMF_succ]
    unfold stepJointPMF
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
  rw [hmap, nextObsPMF_eq_histPMF_bind_obsKernelPMF, PMF.map_bind]
  congr 1
  funext h
  rw [PMF.map_comp]
  rfl

/-! ### Expected Step Cost $\hat c$, Finite History Support, and Lemma 3 -/

/-- Reduced per-step expected cost
$\hat c(s_t, z_t, u_t) = \sum_{m=0}^n c(m, u_t) T_m^{z_t}(m, s_t)$ (equation `(10)`). -/
def hatC (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (c : Fin (n + 1) → FaultAction → ℝ)
    (sz : InfoState n) (u : FaultAction) : ℝ :=
  ∑ m : Fin (n + 1), c m u * (TmMat n p hp ^ sz.2) m sz.1

/-- Expression of $\hat c(s, z, u)$ in terms of the `z`-step transition PMF `tmStepPMF`. -/
theorem hatC_eq_sum_tmStepPMF (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1)
    (c : Fin (n + 1) → FaultAction → ℝ) (sz : InfoState n) (u : FaultAction) :
    hatC n p hp c sz u =
      ∑ m : Fin (n + 1), c m u * (tmStepPMF n p hp sz.2 sz.1 m).toReal := by
  simp only [hatC, tmMat_pow_apply]

/-- Finite set of all observation-action histories of length `t`. -/
def histFinset (n : ℕ) : ℕ → Finset (ObsActHistory n)
  | 0 => {[]}
  | t + 1 =>
    (histFinset n t ×ˢ (Finset.univ : Finset (FaultAction × Option (Fin (n + 1))))).image
      fun huo ↦ huo.1 ++ [huo.2]

@[simp] lemma mem_histFinset_iff {n t : ℕ} {h : ObsActHistory n} :
    h ∈ histFinset n t ↔ h.length = t := by
  induction t generalizing h with
  | zero =>
    simp [histFinset]
  | succ t ih =>
    simp only [histFinset, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, ih]
    constructor
    · rintro ⟨⟨h', uo⟩, hlen, rfl⟩
      simp [hlen]
    · intro hlen
      induction h using List.reverseRecOn with
      | nil => simp at hlen
      | append_singleton h' uo _ =>
        exact ⟨⟨h', uo⟩, by simpa using hlen, rfl⟩

lemma histPMF_eq_zero_of_not_mem_histFinset (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1)
    (g : CausalPolicy n) (t : ℕ) {h : ObsActHistory n} (hh : h ∉ histFinset n t) :
    histPMF n p hp g t h = 0 := by
  by_contra hne
  have hmem : h ∈ (histPMF n p hp g t).support := (PMF.mem_support_iff _ _).mpr hne
  rw [histPMF, PMF.mem_support_map_iff] at hmem
  rcases hmem with ⟨⟨m, h'⟩, hsupp, rfl⟩
  exact hh (mem_histFinset_iff.mpr (trajPMF_validObsActHistory n p hp g t hsupp).1)

lemma trajPMF_eq_zero_of_not_mem (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1)
    (g : CausalPolicy n) (t : ℕ) {mh : Fin (n + 1) × ObsActHistory n}
    (hmh : mh ∉ (Finset.univ : Finset (Fin (n + 1))) ×ˢ histFinset n t) :
    trajPMF n p hp g t mh = 0 := by
  rcases mh with ⟨m, h⟩
  simp only [Finset.mem_product, Finset.mem_univ, true_and] at hmh
  rw [trajPMF_apply_eq_histPMF_mul, histPMF_eq_zero_of_not_mem_histFinset n p hp g t hmh,
    zero_mul]

/-- The marginal history PMF `histPMF n p hp g t` sums to `1` over `histFinset n t`. -/
lemma sum_histPMF_toReal (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (g : CausalPolicy n) (t : ℕ) :
    ∑ h ∈ histFinset n t, (histPMF n p hp g t h).toReal = 1 := by
  have hsum_enn : ∑ h ∈ histFinset n t, histPMF n p hp g t h = 1 := by
    rw [← (histPMF n p hp g t).tsum_coe]
    symm
    refine tsum_eq_sum fun h hh ↦ histPMF_eq_zero_of_not_mem_histFinset n p hp g t hh
  rw [← ENNReal.toReal_sum (fun h _ ↦ PMF.apply_ne_top _ _), hsum_enn, ENNReal.toReal_one]

lemma tsum_histPMF_eq_sum (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (g : CausalPolicy n) (t : ℕ)
    (f : ObsActHistory n → ℝ) :
    (∑' h : ObsActHistory n, (histPMF n p hp g t h).toReal * f h) =
      ∑ h ∈ histFinset n t, (histPMF n p hp g t h).toReal * f h := by
  refine tsum_eq_sum fun h hh ↦ ?_
  rw [histPMF_eq_zero_of_not_mem_histFinset n p hp g t hh, ENNReal.toReal_zero, zero_mul]

lemma tsum_trajPMF_eq_sum (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (g : CausalPolicy n) (t : ℕ)
    (f : Fin (n + 1) × ObsActHistory n → ℝ) :
    (∑' mh : Fin (n + 1) × ObsActHistory n, (trajPMF n p hp g t mh).toReal * f mh) =
      ∑ mh ∈ (Finset.univ : Finset (Fin (n + 1))) ×ˢ histFinset n t,
        (trajPMF n p hp g t mh).toReal * f mh := by
  refine tsum_eq_sum fun mh hmh ↦ ?_
  rw [trajPMF_eq_zero_of_not_mem n p hp g t hmh, ENNReal.toReal_zero, zero_mul]

/-- Finite-sum form of Lemma 3 over `histFinset n t`. -/
theorem expectedStepCost_finset_eq_sum_histPMF_hatC (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1)
    (c : Fin (n + 1) → FaultAction → ℝ) (g : CausalPolicy n) (t : ℕ) :
    (∑ mh ∈ (Finset.univ : Finset (Fin (n + 1))) ×ˢ histFinset n t,
      (trajPMF n p hp g t mh).toReal * c mh.1 (g mh.2)) =
    ∑ h ∈ histFinset n t,
      (histPMF n p hp g t h).toReal * hatC n p hp c (infoStateOfHistory h) (g h) := by
  rw [Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [hatC_eq_sum_tmStepPMF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [trajPMF_apply_eq_histPMF_mul, ENNReal.toReal_mul]
  ring

/-- **Lemma 3**: Under any causal strategy `g`, the unconditional expected
per-step cost $\mathbb{E}^g[c(m_t, u_t)]$ equals the expectation of the reduced cost function
$\hat c(s_t, z_t, g(h_{1:t}))$ with respect to the history distribution `histPMF`. -/
theorem expectedStepCost_eq_sum_histPMF_hatC (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1)
    (c : Fin (n + 1) → FaultAction → ℝ) (g : CausalPolicy n) (t : ℕ) :
    (∑' mh : Fin (n + 1) × ObsActHistory n,
      (trajPMF n p hp g t mh).toReal * c mh.1 (g mh.2)) =
    ∑' h : ObsActHistory n,
      (histPMF n p hp g t h).toReal * hatC n p hp c (infoStateOfHistory h) (g h) := by
  rw [tsum_trajPMF_eq_sum, tsum_histPMF_eq_sum]
  exact expectedStepCost_finset_eq_sum_histPMF_hatC n p hp c g t

end Papers.arxiv_2012_00961
