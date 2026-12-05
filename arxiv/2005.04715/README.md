# A Compositional Sheaf-Theoretic Framework for Event-Based Systems (Extended Version)

Lean 4 formalization of *A Compositional Sheaf-Theoretic Framework for Event-Based Systems
(Extended Version)* (`arXiv:2005.04715v1`, DOI `10.4204/EPTCS.333.10`).

## Source & Attribution

- **Title**: *A Compositional Sheaf-Theoretic Framework for Event-Based Systems (Extended Version)*
- **Author(s)**: Gioele Zardini, David I. Spivak, Andrea Censi, Emilio Frazzoli
- **Copyright**: Copyright © 2020 Gioele Zardini, David I. Spivak, Andrea Censi, Emilio Frazzoli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2005.04715 (`arXiv:2005.04715v1`); DOI: https://doi.org/10.4204/EPTCS.333.10; arXiv eess.SY (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, examples, constructions,
propositions, and appendix proofs in `arXiv:2005.04715v1` (`chapters/20_background.tex`,
`chapters/30_event.tex`, `chapters/40_examples.tex`, and `chapters/60_appendix.tex`). Every
declaration is placed inside `namespace Papers.arxiv_2005_04715` and proved under standard Lean
axioms with zero `sorry`.

Where the compiled source contains genuine mathematical discrepancies (such as unshifted interval
restrictions, un-anchored state presheaves failing sheaf gluing, or boundary/sign errors in
component specifications), both a compiling counterexample to the literal formulation and the
repaired construction are formalized and documented in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Sections | Key Declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv_2005_04715.lean`](Papers/arxiv_2005_04715/) | Full paper | Top-level umbrella re-exporting all 16 modules |
| [`IntervalSheaf.lean`](Papers/arxiv_2005_04715/IntervalSheaf.lean) | Sec. 2 (`def:categoryint`, `prop:intcat`, `def:intsheaf`, `ex_init_term_behavior_types`); App. A.1–A.2 (`app:intcat`) | `IntervalCat`, `IntervalHom`, `IntPresheaf`, `IsIntSheaf`, `IntSheaf`, `IntSheaf.terminal`, `IntSheaf.initial`, small limits, cartesian symmetric monoidal structure |
| [`Machines.lean`](Papers/arxiv_2005_04715/Machines.lean) | Sec. 2 (Period-$d$ clock, `def.mach`, `def:composition`); Sec. 3 (`def:product`, `def:trace`); App. A.1 (`app:discat`) | `IntervalSet`, `clockSheaf`, `Machine`, `Machine.id`, `Machine.comp`, `Machine.prod`, `Machine.pi`, `Machine.trace`, `Machine.loopTrace`, `MachCat` |
| [`Causality.lean`](Papers/arxiv_2005_04715/Causality.lean) | Sec. 2 (`rem.det_tot_inert`, `ex:delay`); Sec. 4.2.4; App. A.1 (`def:totaldet`, $\varepsilon$-extension, inertiality) | `extFunctor`, `delayMachine`, `IsEpsInertialMorph`, `IsTotalMorph`, `IsDeterministicMorph`, `Machine.trace_isTotalFin`, `Machine.trace_isDeterministicFin`, `Machine.loopTrace_existsUnique_section` |
| [`EventStream.lean`](Papers/arxiv_2005_04715/EventStream.lean) | Sec. 3 (`def.rest_event_stream`, `prop:evfunctorial`, `prop:evsheaf`, traffic light); App. A.2 (`app:evfunctorial`, `app:evsheaf`) | `EventStream`, `TrafficLightTransition`, `swissTrafficLightStream`, `EventStream.restrict`, `eventSheaf`, `eventSheafFunctor` |
| [`EventMonoidal.lean`](Papers/arxiv_2005_04715/EventMonoidal.lean) | Sec. 3 (`remark:monoidalstructure`, `prop:evstrong`); Sec. 4.2.1–4.2.2; App. A.1–A.2 (`def.smc`, `app:evstrong`) | `EventProd`, `EventSet`, `eventMonoidalFunctor`, `eventMuIso`, `instMonoidalEventMonoidalFunctor`, `IndexedEventProd`, `NonemptySubmap`, `eventPiIso` |
| [`EventSystems.lean`](Papers/arxiv_2005_04715/EventSystems.lean) | Sec. 3 (`def:eventbasedsystem`, `ex:dds`, `def:filter`, `def:compositionevent`, `def:product`, `def:trace`) | `EventSystem`, `DiscreteDynamicalSystem`, `ddsSheaf`, `ddsMachine`, `ddsMealyMachine`, `filterSystem`, `EventSystem.comp`, `EventSystem.tensor`, `EventSystem.traceProd`, `EventSystem.traceOnEventProd`, `EventSystem.loopTrace` |
| [`ContinuousStreams.lean`](Papers/arxiv_2005_04715/ContinuousStreams.lean) | Sec. 3 (`def.continuous`, codiscrete topology); App. A.1 (topological spaces, `app:discat`) | `intervalGlueFun`, `contSheaf`, `contFunctor`, `rawStreamSheaf`, `contTrivialIsoRawStream`, `InputTotalDetMachCat`, `inputTotalDetMachCatInclusion` |
| [`LipschitzStreams.lean`](Papers/arxiv_2005_04715/LipschitzStreams.lean) | Sec. 3 (Lipschitz functions & streams); App. A.1 (metric spaces) | `IsLipschitzFun`, `LipschitzStream`, `lipschitzSheaf`, `lipschitzToCont`, `lipschitzMap`, `lipschitzPiIso` |
| [`PositiveLipschitz.lean`](Papers/arxiv_2005_04715/PositiveLipschitz.lean) | Sec. 4.2.1 (`def:ebpixel`), Sec. 4.2.4 (`def:scenepixel`) | `PosLipschitzStream`, `posLipschitzSheaf`, `posLipschitzLog`, `log_nnreal_not_continuous` |
| [`ContinuousDynamics.lean`](Papers/arxiv_2005_04715/ContinuousDynamics.lean) | Sec. 2 (`ex:cds`); Sec. 4.2.3 (`def:body`) | `C1Section`, `c1Sheaf`, `ContinuousDynamicalSystem`, `cdsMachine`, `MeasurableStream`, `measurableStreamSheaf`, `sat`, `satBodyMachine` |
| [`Samplers.lean`](Papers/arxiv_2005_04715/Samplers.lean) | Sec. 3 (`def.sampler`, `def:levelcrossing`, `def:reconstructor`) | `periodSampler`, `levelCrossingList`, `levelCrossingSheaf`, `levelCrossingSampler`, `zohFun`, `zohSheaf`, `reconstructor` |
| [`EventCamera.lean`](Papers/arxiv_2005_04715/EventCamera.lean) | Sec. 4.1 (Event generation model); Sec. 4.2.1 (`def:ebpixel`, `def:eventcamera`) | `Polarity`, `pixelLogMachine`, `pixelPolarityDds`, `pixelPolarityMachine`, `pixelMachine`, `pixelMachine_event_generation_law`, `eventCamera`, `eventCameraSubmap` |
| [`HeadingRegulator.lean`](Papers/arxiv_2005_04715/HeadingRegulator.lean) | Sec. 4.2.2 (`eq:functionForStats`, `def:headingregulatorEB`) | `IsHeadingEstimator`, `convHeadingEstimator`, `circleConvHeadingEstimator`, `RegulatorState`, `regulatorStepUpd`, `regulatorSheaf`, `headingRegulator`, `headingRegulatorSubmap` |
| [`ObservedScene.lean`](Papers/arxiv_2005_04715/ObservedScene.lean) | Sec. 4.2.3 (`def:body`); Sec. 4.2.4 (`def:scenepixel`, `def:scenecamera`) | `measurableReconstructor`, `bodyDynamics`, `bodyDynamics_satisfies_ode`, `scenePixelMachine`, `scenePixelNNRealMachine`, `observedScene`, `observedSceneIsoDirect` |
| [`OpenLoopRobot.lean`](Papers/arxiv_2005_04715/OpenLoopRobot.lean) | Sec. 4.2.4 (`fig:robot`, open-loop chain) | `openLoopRobot`, `openLoopRobotSubmap`, `openLoopRobot_isInputTotal`, `openLoopRobot_isInputDeterministic`, `openLoopRobot_not_isInertial` |
| [`ClosedLoopRobot.lean`](Papers/arxiv_2005_04715/ClosedLoopRobot.lean) | Sec. 4.2.4 (`fig:robot`, closed-loop trace remark) | `delayedLoopRobot`, `closedLoopRobot`, `closedLoopRobot_isTotalFin`, `closedLoopRobot_isDeterministicFin`, `closedLoopRobot_existsUnique_section`, `closedLoopRobot_body_ode`, `closedLoopRobot_nonvacuous_example` |

## Formalization Notes

- **Canonical carriers**: Interval durations use `ℝ≥0`, categorical constructions use Mathlib's
  `CategoryTheory`, `CategoryTheory.Limits`, `CategoryTheory.MonoidalCategory`, and
  `CategoryTheory.CartesianMonoidalCategory`, continuous ODE flows use
  `TauCeti.Dynamics.Flow.TimeDependent`, and pixel directions / heading rotations use Mathlib's
  `Circle` (`SO(2)`) with its metric from `TauCeti.Topology.Circle.Metric`.
- **Notational shorthands in the paper**:
  - In Definition  (`chapters/30_event.tex`, line 108), $D = A$ is shorthand
    for the apex sheaf $D = \mathrm{Ev}_A$ (`eventSheaf A`) with $f^{\mathrm{in}} =
    \mathrm{id}_{\mathrm{Ev}_A}$ (`filterSystem`).
  - In Definition  (`chapters/30_event.tex`, lines 262–269), the source writes
    type $(A \times C, B \times C)$ while projecting into $\mathrm{Ev}_A, \mathrm{Ev}_B,
    \mathrm{Ev}_C$; both the cartesian-wire form (`EventSystem.traceProd`) and the equivalent
    $\odot$-alphabet form (`EventSystem.traceOnEventProd`) are formalized.
  - In Definition  (`chapters/40_examples.tex`, line 89;
    `chapters/tikz/40_closed_loop.tex`, line 14), the source writes the camera input sheaf as
    $\mathsf{LCont}_{\bigodot_{s \in \mathcal{S}} \mathbb{R}_{\ge 0}}$, whereas taking the product
    $\prod_{s \in \mathcal{S}} P_C$ gives the product input sheaf
    $\prod_{s \in \mathcal{S}} \mathsf{LCont}_{>0}$ (matching the output of `observedScene` in
    Definition ), while the event output uses the strong monoidal
    isomorphism $\prod_{s \in \mathcal{S}} \mathrm{Ev}_Q \cong
    \mathrm{Ev}_{\bigodot_{s \in \mathcal{S}} Q}$ (`eventPiIsoIndexed`, `eventPiIso`).
  - In the Section 4.2.4 closed-loop Remark (`chapters/40_examples.tex`, lines 205–208),
    $\mathrm{Del}^{\mathbb{R}}_\varepsilon$ and $\mathrm{Tr}^{\mathbb{R}}$ are shorthand for
    the delay and trace on the real-valued event control wire $\mathrm{Ev}_{\mathbb{R}}$,
    formalized as `delayMachine (eventSheaf ℝ) ε` and `EventSystem.loopTrace` in `ClosedLoopRobot`.
- **Literal heading regulator update**: In Definition 
  (`chapters/40_examples.tex`, line 130), `regulatorStepUpd` formalizes the compiled update
  formula verbatim (with $e^{-a(t - \pi_1(x))}\pi_2(x)$ inside the sum over $s_i \in S$), and
  proves its algebraic expansion (`regulatorStepUpd_snd_eq_card_mul`), singleton reduction
  (`regulatorStepUpd_singleton`), and multi-pixel scaling behavior
  (`regulatorStepUpd_multi_factor`).
- **Verification**: All modules compile cleanly via `lake build` under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

This document records mathematical discrepancies identified in the compiled LaTeX source of
G. Zardini, D. I. Spivak, A. Censi, and E. Frazzoli, *A Compositional Sheaf-Theoretic Framework
for Event-Based Systems (Extended Version)* (`arXiv:2005.04715v1`, DOI `10.4204/EPTCS.333.10`).
Every item below is accompanied by a compiling Lean 4 counterexample theorem under the paper's
standing assumptions and the corresponding faithful repair formalized in `Papers.arxiv_2005_04715`.

### 1. Period-$d$ Clock: Restriction Shift, Tick Count Bound, and Sheaf Gluing
- **Source location**: Chapter 2, Example (Period-$d$ clock), `chapters/20_background.tex`,
  lines 66–72.
- **Discrepancy**:
  1. The restriction formula $\mathrm{Clock}_d(\mathrm{Ph}_a)(\phi) \coloneqq \phi \cap \tilde{\ell}'$
     does not translate timestamps by $-a$, so for $a > 0$ ticks in $[a, a + \ell']$ need not lie
     in $\tilde{\ell}' = [0, \ell']$.
  2. On closed intervals $[0, \ell]$, the stated upper bound $n \le \ell / d$ fails when ticks
     occur at both endpoints (e.g. $d = 1$, $\ell = 1$, $\phi = \{0, 1\}$ has $n = 2 > 1 / 1$).
  3. Storing only the tick subset $\phi \subseteq [0, \ell]$ loses clock phase on intervals of
     length $\ell < d$ (in particular $\ell = 0$), so the bare tick-subset presheaf fails the
     $\mathsf{Int}$-sheaf gluing condition.
- **Counterexamples**:
  - `Papers.arxiv_2005_04715.clock_unshifted_subinterval_not_subset` (`Machines.lean`)
  - `Papers.arxiv_2005_04715.clockTickSet_card_gt_div` (`Machines.lean`)
  - `Papers.arxiv_2005_04715.not_isIntSheaf_clockTickPresheaf` (`Machines.lean`)
- **Repair**: Translate timestamps by $-a$ on restriction (`clockTickRestrict`), state the sharp
  closed-interval cardinality bounds $\ell / d - 1 \le n \le \ell / d + 1$
  (`clockTickSet_card_bounds`), and track the clock phase in $\mathbb{R} / d\mathbb{Z}$
  (`clockSheaf`), which recovers tick sets bijectively for $\ell \ge d$
  (`clockTicks_bijective_of_le`).

### 2. Continuous Dynamical Systems: $C^1$ Endpoint Gluing and Global Existence
- **Source location**: Chapter 2, Example  (Continuous dynamical system),
  `chapters/20_background.tex`, lines 90–107.
- **Discrepancy**:
  1. Bare $C^1$ sections $a : [0, \ell] \to A$ with endpoint compatibility checking only values
     $a(\ell) = a'(0)$ fail the $\mathsf{Int}$-sheaf gluing condition because glued curves can
     have a corner at the junction.
  2. Arbitrary smooth dynamics $\dot{s} = f^{\mathrm{dyn}}(s, a)$ without a global growth or
     Lipschitz bound need not admit solutions on all durations $[0, \ell]$ (e.g. $\dot{s} = s^2$
     blows up in finite time from $s(0) = 1$, failing totality on $[0, 1]$).
- **Counterexamples**:
  - `Papers.arxiv_2005_04715.not_isIntSheaf_naiveC1Presheaf` (`ContinuousDynamics.lean`)
  - `Papers.arxiv_2005_04715.blowup_cds_not_total` (`ContinuousDynamics.lean`)
- **Repair**: Formalize $C^1$ streams as 1-jet sections tracking both value and derivative at the
  interval endpoints (`c1Sheaf`), and state global totality/determinism of continuous dynamical
  systems (`cdsMachine`) under global Lipschitz regularity via `TauCeti.Dynamics.Flow.TimeDependent`.

### 3. $\varepsilon$-Delay Machine Projection Orientation
- **Source location**: Chapter 2, Example  ($\varepsilon$-delay),
  `chapters/20_background.tex`, lines 116–119.
- **Discrepancy**: The source writes $f^{\mathrm{in}}(a) = a|_{[0, \ell]}$ and
  $f^{\mathrm{out}}(a) = a|_{[\varepsilon, \ell + \varepsilon]}$. With this orientation the output
  leads the input by $\varepsilon$ (an $\varepsilon$-advance) rather than lagging by $\varepsilon$,
  so the machine is not inertial on nontrivial sheaves such as $\mathsf{Cont}_{\mathbb{R}}$.
- **Counterexample**:
  - `Papers.arxiv_2005_04715.naiveAdvanceMachine_not_isInertial_contSheaf_real`
    (`ContinuousStreams.lean`)
- **Repair**: Swap the span projections to $f^{\mathrm{in}}(a) = a|_{[\varepsilon, \ell + \varepsilon]}$
  and $f^{\mathrm{out}}(a) = a|_{[0, \ell]}$ (`delayMachine` in `Causality.lean`), which is proved
  $\varepsilon$-inertial, total, and deterministic.

### 4. Event Stream Restriction Shift
- **Source location**: Chapter 3, Definition  (Restriction map on
  event streams), `chapters/30_event.tex`, lines 33–35.
- **Discrepancy**: Restricting $e = (S, a) \in \mathrm{Ev}_A(\ell)$ to $[t, t'] \subseteq [0, \ell]$
  using untranslated timestamps $S_{t, t'} = \{s \in S \mid t \le s \le t'\}$ fails to produce a
  subset of $[0, t' - t]$ whenever $t > 0$ and some $s \in S_{t, t'}$ satisfies $s > t' - t$
  (whereas Appendix  uses shifted timestamps when gluing).
- **Counterexample**:
  - `Papers.arxiv_2005_04715.EventStream.unshiftedTimestamps_not_subset_Icc` (`EventStream.lean`)
- **Repair**: Shift restricted timestamps by $-a$ along $\mathrm{Ph}_a : \ell' \to \ell$
  (`EventStream.restrict`, `EventStream.restrictIcc`), making $\mathrm{Ev}_A$ a genuine
  $\mathsf{Int}$-sheaf (`eventSheaf`).

### 5. Discrete Dynamical Systems: Un-Anchored State Streams Fail Sheaf Gluing
- **Source location**: Chapter 3, Example  (Discrete dynamical systems as
  event-based systems), `chapters/30_event.tex`, lines 87–102.
- **Discrepancy**: Defining sections $D(\ell)$ solely as finite event-time pairs $(T, a, s)$
  satisfying $s_{i+1} = f^{\mathrm{upd}}(a_i, s_i)$ drops the state across event-free boundaries,
  so two compatible length-$1$ sections with an event-free gap at the junction can fail to glue on
  $[0, 2]$.
- **Counterexample**:
  - `Papers.arxiv_2005_04715.not_isIntSheaf_naiveDdsPresheaf` (`EventSystems.lean`)
- **Repair**: Anchor each section with its entering pre-boundary state `init : S` and evolve it
  across $[0, a)$ under restriction (`DdsSection`, `ddsRunState`, `ddsSheaf`, `ddsMachine`).

### 6. Period-$d$ Sampler: Degenerate Sampling Time $d = 0$
- **Source location**: Chapter 3, Definition  (Sampler),
  `chapters/30_event.tex`, lines 148–163.
- **Discrepancy**: The definition quantifies over $d \in \mathbb{R}_{\ge 0}$, whereas
  $\mathrm{Clock}_d$ requires $d > 0$ and admits no valid tick set when $d \le 0$.
- **Counterexample**:
  - `Papers.arxiv_2005_04715.isClockTickSet_empty_of_nonpos` (`Samplers.lean`)
- **Repair**: Require $d > 0$ in `periodSampler` (`Samplers.lean`).

### 7. $L$-Level-Crossing Sampler: Sign of $L$ and Naturality of the Reference Value
- **Source location**: Chapter 3, Definition  ($L$-level-crossing
  sampler), `chapters/30_event.tex`, lines 165–184.
- **Discrepancy**:
  1. The definition allows $L \in \mathbb{R}$, but for $L \le 0$ the crossing condition
     $\mathrm{dist}(c(t), a_0) \ge L$ holds at every $t \in [0, \ell]$, violating finiteness of
     crossings.
  2. Holding the reference value $a_0$ unchanged under interval restriction on
     $P(\ell) = \{(c, a_0)\}$ breaks naturality of $f^{\mathrm{evt}} : P \to \mathrm{Ev}_A$
     along phase shifts $\mathrm{Ph}_a$ with $a > 0$.
- **Counterexamples**:
  - `Papers.arxiv_2005_04715.levelCrossing_nonpos_all_ge` (`Samplers.lean`)
  - `Papers.arxiv_2005_04715.naiveLevelCrossing_not_natural` (`Samplers.lean`)
- **Repair**: Require $L > 0$ and advance the entering reference value along $[0, a)$ via
  `levelCrossingLastRef` on restriction (`LevelCrossingSection`, `levelCrossingSheaf`,
  `levelCrossingSampler`).

### 8. Reconstructor (Zero-Order Hold): Middle-Branch Index Range
- **Source location**: Chapter 3, Definition  (Reconstructor),
  `chapters/30_event.tex`, lines 186–203.
- **Discrepancy**: The middle case of the piecewise definition writes
  $a'(t) = a(s_i)$ for $s_i \le t < s_{i+1}$ with $i \in \{2, \dots, n - 1\}$, which omits the
  interval $[s_1, s_2)$ whenever $n \ge 2$.
- **Counterexample**:
  - `Papers.arxiv_2005_04715.reconstructor_index_erratum_witness` (`Samplers.lean`)
- **Repair**: Use $i \in \{1, \dots, n - 1\}$ (`zohFun`, `zohFun_piecewise_eq`, `reconstructor`).

### 9. Event-Camera Pixel: Brightness Domain, Threshold Sign, State Space, and Readout Timing
- **Source location**: Chapter 4, Section 4.1 (Event Generation Model) and Section 4.2.1,
  Definition  (Event camera pixel), `chapters/40_examples.tex`, lines 23–37
  and 58–81.
- **Discrepancy**:
  1. Line 36 prints $|\Delta L(s, t)| = pC$ with $p \in \{-1, 1\}$ and $C > 0$, which is
     impossible for $p = -1$ since $|\Delta L| \ge 0 > -C$.
  2. Stage $P_1$ applies $\log$ to $\mathsf{LCont}_{\mathbb{R}_{\ge 0}}$ (with apex written using
     $\mathbb{R}$-valued Lipschitz streams), but $\log$ is discontinuous at $0$, so it fails to map
     $\mathsf{LCont}_{\mathbb{R}_{\ge 0}}$ into $\mathsf{LCont}_{\mathbb{R}}$.
  3. Stage $P_3$ specifies state space $S = \mathbb{R}_{\ge 0} \times Q$, which cannot store
     negative log-brightness values $\log(I) < 0$ when $0 < I < 1$.
  4. The second branch of $f^{\mathrm{upd}}$ prints $r' - r \le C$ instead of $r' - r \le -C$,
     which overlaps with $r' - r \ge C$ at $r' - r = C$ and fires on sub-threshold inputs
     $-C < r' - r < C$.
  5. With a Moore readout $f^{\mathrm{rdt}}(r, q) = q$ evaluated on the pre-update state, the
     emitted polarity lags by one crossing instead of reflecting the polarity of the event just
     triggered.
- **Counterexamples**:
  - `Papers.arxiv_2005_04715.eventGeneration_abs_ne_neg_polarity` (`EventCamera.lean`)
  - `Papers.arxiv_2005_04715.log_nnreal_not_continuous` (`PositiveLipschitz.lean`)
  - `Papers.arxiv_2005_04715.pixelDds_nnreal_fails_negative_log` (`EventCamera.lean`)
  - `Papers.arxiv_2005_04715.naivePixelUpd_overlap_and_subthreshold` (`EventCamera.lean`)
  - `Papers.arxiv_2005_04715.pixelPolarity_moore_vs_mealy_diff` (`EventCamera.lean`)
- **Repair**: Restrict $P_1$ to strictly positive Lipschitz streams `posLipschitzSheaf` with
  `posLipschitzLog`, use state space $\mathbb{R} \times \mathrm{Polarity}$, repair the negative
  threshold branch to $r' - r \le -C$ (`pixelPolarityDds`), and emit the post-update polarity via
  `ddsMealyMachine` (`pixelPolarityMachine`, `pixelMachine`), recovering the exact threshold law
  $\Delta L = pC$ and $|\Delta L| = C$ (`pixelMachine_event_generation_law`).

### 10. Heading Regulator: Restriction Timestamp Domain and State Anchoring
- **Source location**: Chapter 4, Section 4.2.2, Definition 
  (Heading regulator), `chapters/40_examples.tex`, lines 119–147.
- **Discrepancy**:
  1. With state space $X = \mathbb{R}_{\ge 0} \times \mathbb{R}$, restricting a section along a
     phase shift $\mathrm{Ph}_\alpha$ shifts the stored previous-event time by
     $t_{\mathrm{last}} \mapsto t_{\mathrm{last}} - \alpha$, which becomes negative whenever
     $t_{\mathrm{last}} < \alpha$ and therefore leaves $\mathbb{R}_{\ge 0}$.
  2. As in , an un-anchored state-event presheaf fails sheaf gluing across
     event-free boundaries.
- **Counterexamples**:
  - `Papers.arxiv_2005_04715.regulator_nnreal_lastTime_fails_restriction` (`HeadingRegulator.lean`)
  - `Papers.arxiv_2005_04715.not_isIntSheaf_naiveRegulatorPresheaf` (`HeadingRegulator.lean`)
- **Repair**: Use `RegulatorState := ℝ × ℝ` (preserving exact time-shift invariance
  `headingRegulator_time_shift_invariant`) and anchor each section with its entering state
  `init : ℝ × ℝ` (`RegulatorSection`, `regulatorSheaf`, `headingRegulator`).

### 11. Body Dynamics: Reconstructor Continuity and Saturation Differentiability
- **Source location**: Chapter 4, Section 4.2.3, Definition  (Body dynamics),
  `chapters/40_examples.tex`, lines 149–172.
- **Discrepancy**: The definition composes the ZOH reconstructor $P_1$ with a $C^1$ continuous
  dynamical system $P_2$ driven by $\dot{s} = \mathsf{sat}_b(u)$. However, the ZOH reconstructor
  produces piecewise constant discontinuous streams (not $C^1$ or even continuous), and
  $\mathsf{sat}_b$ fails to be differentiable at $\pm b$.
- **Counterexamples**:
  - `Papers.arxiv_2005_04715.reconstructor_not_continuous_real` (`Samplers.lean`)
  - `Papers.arxiv_2005_04715.sat_not_differentiableAt` (`ContinuousDynamics.lean`)
- **Repair**: Upgrade the ZOH reconstructor output to measurable streams
  (`measurableReconstructor`) and compose it with the Carathéodory saturated integrator
  `satBodyMachine b hb : Machine (measurableStreamSheaf ℝ) (lipschitzSheaf ℝ)`, producing
  $b$-Lipschitz pose trajectories satisfying the integral equation and classical derivative
  $\dot{\theta}(t) = \mathsf{sat}_b(u(t))$ away from event timestamps (`bodyDynamics`,
  `bodyDynamics_satisfies_ode`).

### 12. Observed Scene Pixel: Regularity and Positivity of Reflectance
- **Source location**: Chapter 4, Section 4.2.4, Definition  (Scene
  observed by an event-camera pixel), `chapters/40_examples.tex`, lines 178–195.
- **Discrepancy**: A merely continuous reflectance map $m : \mathbb{S}^1 \to \mathbb{R}_{\ge 0}$
  need not map Lipschitz pose trajectories $\theta \in \mathsf{LCont}_{\mathbb{R}}(\ell)$ to
  Lipschitz light-intensity streams in $\mathsf{LCont}_{\mathbb{R}_{\ge 0}}(\ell)$ (for instance
  $m(z) = 1 + \sqrt{\mathrm{dist}(z, 1)}$ with $\theta(t) = t$ on $[0, 1]$), and strict positivity
  $m > 0$ is required for composition with the pixel logarithm stage $P_1$.
- **Counterexample**:
  - `Papers.arxiv_2005_04715.scenePixel_non_lipschitz_continuous_witness` (`ObservedScene.lean`)
- **Repair**: Require $m : \mathrm{Circle} \to \mathbb{R}$ to be Lipschitz continuous and strictly
  positive (`scenePixelMachine`, `observedScene`), which composes directly with `eventCamera`;
  the standalone $\mathsf{LCont}_{\mathbb{R}_{\ge 0}}$ companion `scenePixelNNRealMachine` takes
  any Lipschitz $m : \mathrm{Circle} \to \mathbb{R}_{\ge 0}$ without positivity
  (`scenePixelNNRealMachine_vanishing_example`).

### 13. Subcategory of Total and Deterministic Machines vs. Inertiality
- **Source location**: Appendix A.1, Discussion  (`chapters/60_appendix.tex`,
  lines 353–356) in conjunction with Definition  (`chapters/60_appendix.tex`,
  lines 344–351).
- **Discrepancy**: Discussion  states that total and deterministic machines
  form a subcategory of $\mathsf{Mach}$ that is not traced. Under Definition 
  (which requires $f^{\mathrm{out}}$ to be inertial), identity machines on nontrivial sheaves such
  as $\mathsf{Cont}_{\mathbb{R}}$ are not inertial and hence are neither total nor deterministic,
  so -total/deterministic machines lack identities and do not form a
  subcategory of $\mathsf{Mach}$; moreover, inertial total and deterministic machines *are* closed
  under feedback trace (`Machine.IsTotal.trace`, `Machine.IsDeterministic.trace`).
- **Counterexamples**:
  - `Papers.arxiv_2005_04715.not_isTotal_and_not_isDeterministic_id_contSheaf_real`
    (`ContinuousStreams.lean`)
  - `Papers.arxiv_2005_04715.not_isInputDeterministic_trace_id_contSheaf_real`
    (`ContinuousStreams.lean`)
  - `Papers.arxiv_2005_04715.not_isInputTotal_trace_addFeedbackContMachine`
    (`ContinuousStreams.lean`)
- **Repair**: Dropping the inertiality requirement on $f^{\mathrm{out}}$ yields the wide
  subcategory `InputTotalDetMachCat` (with faithful inclusion functor
  `inputTotalDetMachCatInclusion : InputTotalDetMachCat ⥤ MachCat`) of input-total and
  input-deterministic machines, which is indeed not closed under `Machine.trace` for either
  determinism or totality, while inertial total and deterministic machines are closed under trace
  via the Causal Trace Theorem (`Causality.lean`).
