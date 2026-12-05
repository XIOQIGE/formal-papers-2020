module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioele Zardini, David I. Spivak, Andrea
   Censi, Emilio Frazzoli, "A Compositional Sheaf-Theoretic Framework for Event-Based Systems
   (Extended Version)", arXiv:2005.04715 (v1), https://arxiv.org/abs/2005.04715v1, DOI:
   https://doi.org/10.4204/EPTCS.333.10. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2005_04715.EventCamera
public import Papers.arxiv_2005_04715.HeadingRegulator
public import Papers.arxiv_2005_04715.ObservedScene
public import Papers.arxiv_2005_04715.OpenLoopRobot

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Closed-Loop Neuromorphic Heading Regulation Robot

This module formalizes the delayed open-loop composition, closed-loop trace, Causal Trace Theorem,
coupled trajectory semantics, and concrete closed-loop witness from Section 4.2.4 and Figure 4
(, `chapters/40_examples.tex` lines 202–210) of G. Zardini, D. I. Spivak,
A. Censi, and E. Frazzoli, *A Compositional Sheaf-Theoretic Framework for Event-Based Systems
(Extended Version)* (`arXiv:2005.04715v1`), under standard Lean axioms.

Building on `openLoopRobot` and its non-inertiality theorem (`openLoopRobot_not_isInertial` in
`OpenLoopRobot.lean`), it composes on the right with `delayMachine (eventSheaf ℝ) ε`
(`delayedLoopRobot`), applies the Causal Trace Theorem (`closedLoopRobot := EventSystem.loopTrace
...`) to obtain total and deterministic closed-loop well-posedness with unique trajectory
extension (`closedLoopRobot_existsUnique_section`), proves the coupled ODE, light-intensity,
camera-event, regulator-update, and $\varepsilon$-delayed feedback trajectory equations, and
constructs a concrete non-vacuous closed-loop witness (`closedLoopRobot_nonvacuous_example`).

## Main declarations

* `Papers.arxiv_2005_04715.delayedLoopRobot`,
  `Papers.arxiv_2005_04715.delayedLoopRobotSubmap`,
  `Papers.arxiv_2005_04715.closedLoopRobot`,
  `Papers.arxiv_2005_04715.closedLoopRobotSubmap`,
  `Papers.arxiv_2005_04715.closedLoopRobotIsoTrace`,
  `Papers.arxiv_2005_04715.closedLoopRobotIsoSubmap`: $\varepsilon$-delayed open-loop robot,
  closed-loop trace $\mathrm{Tr}(B \fatsemi O \fatsemi C \fatsemi H \fatsemi
  \mathrm{Del}^{\mathrm{Ev}_{\mathbb{R}}}_\varepsilon)$, and span isomorphisms.
* `Papers.arxiv_2005_04715.closedLoopRobot_isTotalFin`,
  `Papers.arxiv_2005_04715.closedLoopRobot_isDeterministicFin`,
  `Papers.arxiv_2005_04715.closedLoopRobot_existsUnique_section`: Causal Trace Theorem for the
  full closed-loop robot.
* `Papers.arxiv_2005_04715.ClosedLoopSection`,
  `Papers.arxiv_2005_04715.closedLoopRobot_body_ode`,
  `Papers.arxiv_2005_04715.closedLoopRobot_pixel_intensity`,
  `Papers.arxiv_2005_04715.closedLoopRobot_camera_events`,
  `Papers.arxiv_2005_04715.closedLoopRobot_regulator_output`,
  `Papers.arxiv_2005_04715.closedLoopRobot_feedback_delay`,
  `Papers.arxiv_2005_04715.closedLoopRobot_nonvacuous_example`: coupled physical trajectory laws
  and concrete closed-loop crossing witness.

## Source correspondence

* Section 4.2.4, Figure 4 and closed-loop trace Remark
  (`chapters/40_examples.tex` lines 42–53, 202–210): `delayedLoopRobot`, `closedLoopRobot`,
  totality/determinism/unique-extension theorems, coupled trajectory laws, and non-vacuous witness.

## Formalization Notes

None.

## Notational conventions

* Closed-loop Remark (`chapters/40_examples.tex` lines 205–208): writes $\mathrm{Del}^{\mathbb{R}}
  _\varepsilon$ and $\mathrm{Tr}^{\mathbb{R}}$ with the set superscript $\mathbb{R}$ as shorthand
  for the feedback wire sheaf $\mathrm{Ev}_{\mathbb{R}}$ (`eventSheaf ℝ`); `delayedLoopRobot`
  composes with `delayMachine (eventSheaf ℝ) ε` matching the $\mathrm{Ev}_{\mathbb{R}}$ control
  wire between heading regulator and body dynamics (`fig:robot`).
-/

public section

noncomputable section

open scoped NNReal Topology

namespace Papers.arxiv_2005_04715

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory Opposite intervalIntegral

/-! ### 1. Delayed Open Loop, Closed-Loop Trace, and Causal Trace Theorem -/

section ClosedLoopDefinition

/-- $\varepsilon$-delayed open-loop robotic system
$B \fatsemi O \fatsemi C \fatsemi H \fatsemi \mathrm{Del}^{\mathrm{Ev}_{\mathbb{R}}}_\varepsilon$
(`chapters/40_examples.tex` lines 205–208). -/
@[expose] noncomputable def delayedLoopRobot
    (S : Type) [Fintype S] (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z)
    (b : ℝ) (hb : 0 ≤ b) (c_sens : ℝ) (hc : 0 < c_sens)
    (f : _root_.Circle → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ) (ε : ℝ≥0) :
    EventSystem ℝ ℝ :=
  (openLoopRobot S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ).comp
    (delayMachine (eventSheaf ℝ) ε)

/-- Subset-map presentation of the $\varepsilon$-delayed open-loop robotic system. -/
@[expose] noncomputable def delayedLoopRobotSubmap
    (S : Type) [Fintype S] (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z)
    (b : ℝ) (hb : 0 ≤ b) (c_sens : ℝ) (hc : 0 < c_sens)
    (f : _root_.Circle → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ) (ε : ℝ≥0) :
    EventSystem ℝ ℝ :=
  (openLoopRobotSubmap S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ).comp
    (delayMachine (eventSheaf ℝ) ε)

/-- Explicit span isomorphism between `delayedLoopRobot` and `delayedLoopRobotSubmap`. -/
def delayedLoopRobotIsoSubmap
    (S : Type) [Fintype S] (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z)
    (b : ℝ) (hb : 0 ≤ b) (c_sens : ℝ) (hc : 0 < c_sens)
    (f : _root_.Circle → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ) (ε : ℝ≥0) :
    Machine.Iso
      (delayedLoopRobot S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε)
      (delayedLoopRobotSubmap S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε) :=
  Machine.compCongrIso
    (openLoopRobotIsoSubmap S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ)
    (Machine.Iso.refl (delayMachine (eventSheaf ℝ) ε))

/-- `delayedLoopRobot` is $\varepsilon$-inertial. -/
theorem delayedLoopRobot_isEpsInertial
    (S : Type) [Fintype S] (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z)
    (b : ℝ) (hb : 0 ≤ b) (c_sens : ℝ) (hc : 0 < c_sens)
    (f : _root_.Circle → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ) (ε : ℝ≥0) :
    (delayedLoopRobot S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε).IsEpsInertial ε :=
  Machine.comp_delayMachine_isEpsInertial _ ε

/-- For $\varepsilon > 0$, `delayedLoopRobot` is total. -/
theorem delayedLoopRobot_isTotal
    (S : Type) [Fintype S] (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z)
    (b : ℝ) (hb : 0 ≤ b) (c_sens : ℝ) (hc : 0 < c_sens)
    (f : _root_.Circle → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ)
    {ε : ℝ≥0} (hε : 0 < ε) :
    (delayedLoopRobot S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε).IsTotal :=
  Machine.comp_delayMachine_isTotal
    (openLoopRobot_isInputTotal S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ) hε

/-- For $\varepsilon > 0$, `delayedLoopRobot` is deterministic. -/
theorem delayedLoopRobot_isDeterministic
    (S : Type) [Fintype S] (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z)
    (b : ℝ) (hb : 0 ≤ b) (c_sens : ℝ) (hc : 0 < c_sens)
    (f : _root_.Circle → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ)
    {ε : ℝ≥0} (hε : 0 < ε) :
    (delayedLoopRobot S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε).IsDeterministic :=
  Machine.comp_delayMachine_isDeterministic
    (openLoopRobot_isInputDeterministic S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ) hε

/-- Closed-loop autonomous robotic system
$\mathrm{Tr}(B \fatsemi O \fatsemi C \fatsemi H \fatsemi
\mathrm{Del}^{\mathrm{Ev}_{\mathbb{R}}}_\varepsilon)$
(`chapters/40_examples.tex` lines 202–210; Figure 4 ). -/
@[expose] noncomputable def closedLoopRobot
    (S : Type) [Fintype S] (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z)
    (b : ℝ) (hb : 0 ≤ b) (c_sens : ℝ) (hc : 0 < c_sens)
    (f : _root_.Circle → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ) (ε : ℝ≥0) :
    Machine (𝟙_ IntSheaf.{0}) (𝟙_ IntSheaf.{0}) :=
  EventSystem.loopTrace (delayedLoopRobot S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε)

/-- Subset-map presentation of the closed-loop autonomous robotic system. -/
@[expose] noncomputable def closedLoopRobotSubmap
    (S : Type) [Fintype S] (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z)
    (b : ℝ) (hb : 0 ≤ b) (c_sens : ℝ) (hc : 0 < c_sens)
    (f : _root_.Circle → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ) (ε : ℝ≥0) :
    Machine (𝟙_ IntSheaf.{0}) (𝟙_ IntSheaf.{0}) :=
  EventSystem.loopTrace
    (delayedLoopRobotSubmap S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε)

/-- Span isomorphism identifying `closedLoopRobot` with the general categorical trace of
`delayedLoopRobot.unitLeft`. -/
def closedLoopRobotIsoTrace
    (S : Type) [Fintype S] (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z)
    (b : ℝ) (hb : 0 ≤ b) (c_sens : ℝ) (hc : 0 < c_sens)
    (f : _root_.Circle → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ) (ε : ℝ≥0) :
    Machine.Iso
      (closedLoopRobot S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε)
      (delayedLoopRobot S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε).unitLeft.trace :=
  Machine.loopTraceIsoTrace _

private def loopTraceCongrIso {C : IntSheaf.{0}} {M M' : Machine C C}
    (e : Machine.Iso M M') : Machine.Iso M.loopTrace M'.loopTrace :=
  let eU : Machine.Iso M.unitLeft M'.unitLeft :=
    { iso := e.iso
      fin_comp := by
        change e.iso.hom ≫ M'.fin ≫ (λ_ C).inv = M.fin ≫ (λ_ C).inv
        rw [← Category.assoc, e.fin_comp]
      fout_comp := by
        change e.iso.hom ≫ M'.fout ≫ (λ_ C).inv = M.fout ≫ (λ_ C).inv
        rw [← Category.assoc, e.fout_comp] }
  (Machine.loopTraceIsoTrace M).trans
    ((Machine.traceCongrIso eU).trans (Machine.loopTraceIsoTrace M').symm)

/-- Explicit span isomorphism between `closedLoopRobot` and `closedLoopRobotSubmap`. -/
def closedLoopRobotIsoSubmap
    (S : Type) [Fintype S] (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z)
    (b : ℝ) (hb : 0 ≤ b) (c_sens : ℝ) (hc : 0 < c_sens)
    (f : _root_.Circle → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ) (ε : ℝ≥0) :
    Machine.Iso
      (closedLoopRobot S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε)
      (closedLoopRobotSubmap S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε) :=
  loopTraceCongrIso
    (delayedLoopRobotIsoSubmap S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε)

/-- Closed-loop Causal Trace Theorem (totality): for every $\varepsilon > 0$, `closedLoopRobot` has
total terminal projection. -/
theorem closedLoopRobot_isTotalFin
    (S : Type) [Fintype S] (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z)
    (b : ℝ) (hb : 0 ≤ b) (c_sens : ℝ) (hc : 0 < c_sens)
    (f : _root_.Circle → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ)
    {ε : ℝ≥0} (hε : 0 < ε) :
    IsTotalMorph (closedLoopRobot S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε).fin :=
  EventSystem.loopTrace_isTotalFin
    ((Machine.isTotal_iff _).mp
      (delayedLoopRobot_isTotal S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ hε)).1
    hε (delayedLoopRobot_isEpsInertial S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε)

/-- Closed-loop Causal Trace Theorem (determinism): for every $\varepsilon > 0$,
`closedLoopRobot` has deterministic terminal projection. -/
theorem closedLoopRobot_isDeterministicFin
    (S : Type) [Fintype S] (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z)
    (b : ℝ) (hb : 0 ≤ b) (c_sens : ℝ) (hc : 0 < c_sens)
    (f : _root_.Circle → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ)
    {ε : ℝ≥0} (hε : 0 < ε) :
    IsDeterministicMorph
      (closedLoopRobot S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε).fin :=
  EventSystem.loopTrace_isDeterministicFin
    ((Machine.isDeterministic_iff _).mp
      (delayedLoopRobot_isDeterministic S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ hε)).1
    hε (delayedLoopRobot_isEpsInertial S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε)

/-- Closed-loop Causal Trace Theorem (unique trajectory extension): for every $\varepsilon > 0$,
every initial closed-loop fixed-point section $s_0$ at duration $0$ extends uniquely to a
closed-loop trajectory $s$ on $[0, \ell]$ for every $\ell \ge 0$. -/
theorem closedLoopRobot_existsUnique_section
    (S : Type) [Fintype S] (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z)
    (b : ℝ) (hb : 0 ≤ b) (c_sens : ℝ) (hc : 0 < c_sens)
    (f : _root_.Circle → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ)
    {ε : ℝ≥0} (hε : 0 < ε)
    (s₀ : (closedLoopRobot S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε).apex.obj.obj
      (op (IntervalCat.mk 0)))
    (ℓ : ℝ≥0) :
    ∃! s : (closedLoopRobot S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε).apex.obj.obj
        (op (IntervalCat.mk ℓ)),
      (closedLoopRobot S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε).apex.obj.map
        (IntervalHom.leftEnd ℓ).op s = s₀ :=
  EventSystem.loopTrace_existsUnique_section
    ((Machine.isTotal_iff _).mp
      (delayedLoopRobot_isTotal S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ hε)).1
    ((Machine.isDeterministic_iff _).mp
      (delayedLoopRobot_isDeterministic S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ hε)).1
    hε (delayedLoopRobot_isEpsInertial S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε) s₀ ℓ

/-- Closed-loop Causal Trace Theorem (totality) for `closedLoopRobotSubmap`. -/
theorem closedLoopRobotSubmap_isTotalFin
    (S : Type) [Fintype S] (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z)
    (b : ℝ) (hb : 0 ≤ b) (c_sens : ℝ) (hc : 0 < c_sens)
    (f : _root_.Circle → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ)
    {ε : ℝ≥0} (hε : 0 < ε) :
    IsTotalMorph
      (closedLoopRobotSubmap S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε).fin :=
  (Machine.isInputTotal_iff _).mp
    ((closedLoopRobotIsoSubmap S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ
        ε).isInputTotal_iff.mp
      ((Machine.isInputTotal_iff _).mpr
        (closedLoopRobot_isTotalFin S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ hε)))

/-- Closed-loop Causal Trace Theorem (determinism) for `closedLoopRobotSubmap`. -/
theorem closedLoopRobotSubmap_isDeterministicFin
    (S : Type) [Fintype S] (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z)
    (b : ℝ) (hb : 0 ≤ b) (c_sens : ℝ) (hc : 0 < c_sens)
    (f : _root_.Circle → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ)
    {ε : ℝ≥0} (hε : 0 < ε) :
    IsDeterministicMorph
      (closedLoopRobotSubmap S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε).fin :=
  (Machine.isInputDeterministic_iff _).mp
    ((closedLoopRobotIsoSubmap S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ
        ε).isInputDeterministic_iff.mp
      ((Machine.isInputDeterministic_iff _).mpr
        (closedLoopRobot_isDeterministicFin S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ hε)))

end ClosedLoopDefinition

/-! ### 2. Physical Component Accessors and Coupled Closed-Loop Trajectory Laws -/

section ClosedLoopPhysics

/-- Section of the closed-loop autonomous robot over duration `ℓ`. -/
abbrev ClosedLoopSection
    (S : Type) [Fintype S] (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z)
    (b : ℝ) (hb : 0 ≤ b) (c_sens : ℝ) (hc : 0 < c_sens)
    (f : _root_.Circle → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ) (ε ℓ : ℝ≥0) : Type :=
  (closedLoopRobot S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε).apex.obj.obj
    (op (IntervalCat.mk ℓ))

variable {S : Type} [Fintype S] {dir : S → _root_.Circle}
  {m : _root_.Circle → ℝ} {hm_lip : IsLipschitzFun m} {hm_pos : ∀ z : _root_.Circle, 0 < m z}
  {b : ℝ} {hb : 0 ≤ b} {c_sens : ℝ} {hc : 0 < c_sens}
  {f : _root_.Circle → ℝ} {a : ℝ} {ha : 0 < a} {κ : ℝ} {hκ : 0 < κ} {ε : ℝ≥0}

namespace ClosedLoopSection

/-- Underlying open-loop section `(B ; O ; C ; H)` of a closed-loop section. -/
def openSection {ℓ : ℝ≥0}
    (s : ClosedLoopSection S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε ℓ) :
    (openLoopRobot S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ).apex.obj.obj
      (op (IntervalCat.mk ℓ)) :=
  s.1.1.1

/-- Delayed feedback control stream of duration `ℓ + ε` carried by `delayMachine`. -/
def delayedControl {ℓ : ℝ≥0}
    (s : ClosedLoopSection S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε ℓ) :
    EventStream ℝ (ℓ + ε) :=
  s.1.1.2

/-- Body-dynamics section `B` inside a closed-loop section. -/
def bodySection {ℓ : ℝ≥0}
    (s : ClosedLoopSection S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε ℓ) :
    (bodyDynamics b hb).apex.obj.obj (op (IntervalCat.mk ℓ)) :=
  s.openSection.1.1.1.1

/-- ZOH reconstructor section of the body dynamics. -/
def bodyZoh {ℓ : ℝ≥0}
    (s : ClosedLoopSection S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε ℓ) :
    ZohSection ℝ ℓ :=
  s.bodySection.1.1

/-- Saturated integrator section of the body dynamics. -/
def bodySat {ℓ : ℝ≥0}
    (s : ClosedLoopSection S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε ℓ) :
    SatBodySection ℓ :=
  s.bodySection.1.2

/-- Control event stream received at the body input over `[0, ℓ]`. -/
def controlInput {ℓ : ℝ≥0}
    (s : ClosedLoopSection S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε ℓ) :
    EventStream ℝ ℓ :=
  s.bodyZoh.input

/-- Robot heading trajectory $\theta : [0, \ell] \to \mathbb{R}$ (`b`-Lipschitz). -/
def pose {ℓ : ℝ≥0}
    (s : ClosedLoopSection S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε ℓ) :
    LipschitzStream ℝ ℓ :=
  (bodyDynamics b hb).fout.hom.app (op (IntervalCat.mk ℓ)) s.bodySection

/-- Observed-scene section `O` inside a closed-loop section. -/
def observedSection {ℓ : ℝ≥0}
    (s : ClosedLoopSection S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε ℓ) :
    (observedScene S dir m hm_lip hm_pos).apex.obj.obj (op (IntervalCat.mk ℓ)) :=
  s.openSection.1.1.1.2

/-- Pixelwise strictly positive Lipschitz light field observed by the camera. -/
def lightField {ℓ : ℝ≥0}
    (s : ClosedLoopSection S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε ℓ) :
    ∀ _ : S, PosLipschitzStream ℓ :=
  (observedScene S dir m hm_lip hm_pos).fout.hom.app (op (IntervalCat.mk ℓ)) s.observedSection

/-- Event-camera section `C` inside a closed-loop section. -/
def cameraSection {ℓ : ℝ≥0}
    (s : ClosedLoopSection S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε ℓ) :
    (eventCamera S c_sens hc).apex.obj.obj (op (IntervalCat.mk ℓ)) :=
  s.openSection.1.2.1.1

/-- Individual pixel section `s_px` for pixel `px : S`. -/
def pixelSection {ℓ : ℝ≥0}
    (s : ClosedLoopSection S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε ℓ)
    (px : S) : (pixelMachine c_sens hc).apex.obj.obj (op (IntervalCat.mk ℓ)) :=
  s.cameraSection px

/-- Multi-pixel camera output event stream of type `IndexedEventProd S Polarity`. -/
def cameraEvents {ℓ : ℝ≥0}
    (s : ClosedLoopSection S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε ℓ) :
    EventStream (IndexedEventProd S Polarity) ℓ :=
  (eventCamera S c_sens hc).fout.hom.app (op (IntervalCat.mk ℓ)) s.cameraSection

/-- Heading-regulator section `H` inside a closed-loop section. -/
def regulatorSection {ℓ : ℝ≥0}
    (s : ClosedLoopSection S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε ℓ) :
    RegulatorSection S Polarity ℓ :=
  s.openSection.1.2.1.2

/-- Control event stream emitted by the heading regulator over `[0, ℓ]`. -/
def regulatorOut {ℓ : ℝ≥0}
    (s : ClosedLoopSection S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε ℓ) :
    EventStream ℝ ℓ :=
  (headingRegulator S Polarity (fun px ↦ f (dir px)) a ha κ hκ).fout.hom.app
    (op (IntervalCat.mk ℓ)) s.regulatorSection

end ClosedLoopSection

private lemma eventStream_val_eq_of_eq_cl {A : Type} {ℓ : ℝ≥0} {e₁ e₂ : EventStream A ℓ}
    (h : e₁ = e₂) {t : ℝ} (h₁ : t ∈ e₁.timestamps) (h₂ : t ∈ e₂.timestamps) :
    e₁.val t h₁ = e₂.val t h₂ := by
  subst h; rfl

/-- Coupled body dynamics along any closed-loop section: ZOH actuator reconstruction, saturated
integral law, interior derivative away from control events, and `b`-Lipschitz continuity. -/
theorem closedLoopRobot_body_ode {ℓ : ℝ≥0}
    (s : ClosedLoopSection S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε ℓ) :
    (∀ t : IntervalSubtype ℓ, s.bodySat.input.1 t = zohFun s.bodyZoh.init s.controlInput t) ∧
      s.pose.1 (intervalZero ℓ) = s.bodySat.init ∧
      (∀ t : IntervalSubtype ℓ,
        s.pose.1 t =
          s.bodySat.init + ∫ τ in (0 : ℝ)..t.1, sat b (s.bodySat.input.1 (intervalClamp ℓ τ))) ∧
      (∀ {t₀ : IntervalSubtype ℓ}, t₀.1 ∈ Set.Ioo (0 : ℝ) (ℓ : ℝ) →
        t₀.1 ∉ s.controlInput.timestamps →
        HasDerivAt (fun t ↦ s.pose.1 (intervalClamp ℓ t)) (sat b (s.bodySat.input.1 t₀)) t₀.1) ∧
      LipschitzWith ⟨b, hb⟩ s.pose.1 :=
  ⟨(bodyDynamics_satisfies_ode b hb s.bodySection).1,
   (bodyDynamics_satisfies_ode b hb s.bodySection).2.1,
   (bodyDynamics_satisfies_ode b hb s.bodySection).2.2.1,
   (bodyDynamics_satisfies_ode b hb s.bodySection).2.2.2,
   bodyDynamics_fout_lipschitzWith b hb _ s.bodySection⟩

/-- Coupled pixel light-intensity law along any closed-loop section: every pixel `px : S`
observes `m (Circle.exp (s.pose t) * dir px)`. -/
theorem closedLoopRobot_pixel_intensity {ℓ : ℝ≥0}
    (s : ClosedLoopSection S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε ℓ)
    (px : S) (t : IntervalSubtype ℓ) :
    (s.lightField px).1 t = m (_root_.Circle.exp (s.pose.1 t) * dir px) := by
  have hobs : s.pose = s.observedSection.1.1 := s.openSection.1.1.2
  change ((observedScene S dir m hm_lip hm_pos).fout.hom.app _ s.observedSection px).1 t = _
  rw [observedScene_fout_app_apply, hobs]

/-- Coupled event-camera law along any closed-loop section: the camera input matches the
observed light field, `s.cameraEvents` merges the pixel streams, and firing at `t` on pixel `px`
occurs iff `t` is a threshold crossing for `s.pixelSection px`. -/
theorem closedLoopRobot_camera_events {ℓ : ℝ≥0}
    (s : ClosedLoopSection S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε ℓ) :
    (∀ px : S, (s.pixelSection px).1.1.1.1 = s.lightField px) ∧
      s.cameraEvents = EventStream.mergePi
        (fun px ↦ (pixelMachine c_sens hc).fout.hom.app (op (IntervalCat.mk ℓ))
          (s.pixelSection px)) ∧
      (∀ t : ℝ, t ∈ s.cameraEvents.timestamps ↔
        ∃ px : S, t ∈ ((pixelMachine c_sens hc).fout.hom.app (op (IntervalCat.mk ℓ))
          (s.pixelSection px)).timestamps) := by
  have hcam : s.lightField = (eventCamera S c_sens hc).fin.hom.app _ s.cameraSection :=
    s.openSection.2
  refine ⟨fun px ↦ ?_, ?_, ?_⟩
  · exact (congrFun hcam px).symm
  · exact eventPiIsoIndexed_hom_app S Polarity (op (IntervalCat.mk ℓ))
      (fun px ↦ (pixelMachine c_sens hc).fout.hom.app _ (s.pixelSection px))
  · intro t
    let fpx : ∀ _ : S, EventStream Polarity ℓ :=
      fun px ↦ (pixelMachine c_sens hc).fout.hom.app (op (IntervalCat.mk ℓ)) (s.pixelSection px)
    have hm := eventPiIsoIndexed_hom_app S Polarity (op (IntervalCat.mk ℓ)) fpx
    change t ∈ ((eventPiIsoIndexed S Polarity).hom.hom.app (op (IntervalCat.mk ℓ))
      fpx).timestamps ↔ ∃ px : S, t ∈ (fpx px).timestamps
    rw [hm, EventStream.mem_mergePi_timestamps]

/-- Coupled heading-regulator law along any closed-loop section: the regulator receives
`s.cameraEvents`, emits at the exact camera timestamps, and updates its control output via
`regulatorStepUpd` and `regulatorRunState`. -/
theorem closedLoopRobot_regulator_output {ℓ : ℝ≥0}
    (s : ClosedLoopSection S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε ℓ) :
    s.regulatorSection.input = s.cameraEvents ∧
      s.regulatorOut = regulatorOutputStream (fun px ↦ f (dir px)) a ha κ hκ
        s.regulatorSection.init s.cameraEvents ∧
      (∀ {t : ℝ} (ht_reg : t ∈ s.regulatorOut.timestamps) (ht_cam : t ∈ s.cameraEvents.timestamps),
        s.regulatorOut.val t ht_reg =
          (regulatorStepUpd (fun px ↦ f (dir px)) ⟨a, ha⟩ ⟨κ, hκ⟩ (s.cameraEvents.val t ht_cam) t
            (regulatorRunState (fun px ↦ f (dir px)) a ha κ hκ s.regulatorSection.init
              s.cameraEvents t)).2) := by
  have hcr : s.cameraEvents = s.regulatorSection.input := s.openSection.1.2.2
  refine ⟨hcr.symm, ?_, ?_⟩
  · change regulatorOutputStream (fun px ↦ f (dir px)) a ha κ hκ s.regulatorSection.init
        s.regulatorSection.input = _
    rw [← hcr]
  · intro t ht_reg ht_cam
    have ht_in : t ∈ s.regulatorSection.input.timestamps := hcr ▸ ht_cam
    have hval := regulatorOutputStream_val (fun px ↦ f (dir px)) a ha κ hκ s.regulatorSection.init
      s.regulatorSection.input t (ht' := ht_reg) ht_in
    have hval_in : s.regulatorSection.input.val t ht_in = s.cameraEvents.val t ht_cam :=
      eventStream_val_eq_of_eq_cl hcr.symm ht_in ht_cam
    have hrun_in : regulatorRunState (fun px ↦ f (dir px)) a ha κ hκ s.regulatorSection.init
          s.regulatorSection.input t =
        regulatorRunState (fun px ↦ f (dir px)) a ha κ hκ s.regulatorSection.init
          s.cameraEvents t := by
      rw [hcr]
    rw [hval_in, hrun_in] at hval
    exact hval

/-- Coupled feedback-delay law along any closed-loop section: the body control input equals
`s.delayedControl|_{[0, ℓ]}`, the regulator output equals `s.delayedControl|_{[ε, ℓ + ε]}`,
for all `0 ≤ t` with `t + ε ≤ ℓ` the delayed command arriving at `t + ε` equals the regulator
output emitted at `t`, and on `[0, ε)` the control input preserves the pre-loop buffer
`s.delayedControl`. -/
theorem closedLoopRobot_feedback_delay {ℓ : ℝ≥0}
    (s : ClosedLoopSection S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ ε ℓ) :
    s.controlInput = s.delayedControl.restrict (ℓ' := ℓ) 0 (by simp) ∧
      s.regulatorOut = s.delayedControl.restrict (ℓ' := ℓ) ε (by simp [add_comm]) ∧
      (∀ {t : ℝ}, 0 ≤ t → t + (ε : ℝ) ≤ (ℓ : ℝ) →
        (t + (ε : ℝ) ∈ s.controlInput.timestamps ↔ t ∈ s.regulatorOut.timestamps) ∧
        ∀ (h_in : t + (ε : ℝ) ∈ s.controlInput.timestamps)
          (h_out : t ∈ s.regulatorOut.timestamps),
          s.controlInput.val (t + (ε : ℝ)) h_in = s.regulatorOut.val t h_out) ∧
      (∀ {t : ℝ}, t ≤ (ℓ : ℝ) →
        (t ∈ s.controlInput.timestamps ↔ t ∈ s.delayedControl.timestamps ∧ 0 ≤ t) ∧
        ∀ (h_in : t ∈ s.controlInput.timestamps) (h_del : t ∈ s.delayedControl.timestamps),
          s.controlInput.val t h_in = s.delayedControl.val t h_del) := by
  have hfin : s.controlInput = s.delayedControl.restrict (ℓ' := ℓ) 0 (by simp) := by
    have hs2 : s.controlInput =
        (eventPresheaf ℝ).map (IntervalHom.leftIncl ℓ ε).op s.delayedControl := s.2
    exact hs2.trans (eventPresheaf_map_apply ℝ (IntervalHom.leftIncl ℓ ε).op s.delayedControl)
  have hfout : s.regulatorOut = s.delayedControl.restrict (ℓ' := ℓ) ε (by simp [add_comm]) := by
    have hs12 : s.regulatorOut =
        (eventPresheaf ℝ).map (IntervalHom.mk' ε (by simp [add_comm])).op s.delayedControl := s.1.2
    exact hs12.trans
      (eventPresheaf_map_apply ℝ (IntervalHom.mk' ε (by simp [add_comm])).op s.delayedControl)
  refine ⟨hfin, hfout, fun {t} ht0 htℓ ↦ ?_, fun {t} htℓ ↦ ?_⟩
  · have hiff : t + (ε : ℝ) ∈ s.controlInput.timestamps ↔ t ∈ s.regulatorOut.timestamps := by
      rw [hfin, hfout, EventStream.mem_restrict_timestamps, EventStream.mem_restrict_timestamps]
      simp only [Set.mem_Icc, NNReal.coe_zero, add_zero]
      constructor
      · rintro ⟨_, hmem⟩
        exact ⟨⟨ht0, by linarith [ε.coe_nonneg]⟩, hmem⟩
      · rintro ⟨_, hmem⟩
        exact ⟨⟨by linarith [ε.coe_nonneg], htℓ⟩, hmem⟩
    refine ⟨hiff, fun h_in h_out ↦ ?_⟩
    have h_in' : t + (ε : ℝ) ∈ (s.delayedControl.restrict (ℓ' := ℓ) 0 (by simp)).timestamps :=
      hfin ▸ h_in
    have h_out' : t ∈ (s.delayedControl.restrict (ℓ' := ℓ) ε (by simp [add_comm])).timestamps :=
      hfout ▸ h_out
    have hv_in : s.controlInput.val (t + (ε : ℝ)) h_in =
        s.delayedControl.val ((t + (ε : ℝ)) + ((0 : ℝ≥0) : ℝ))
          ((EventStream.mem_restrict_timestamps 0 (by simp) s.delayedControl _).mp h_in').2 :=
      (eventStream_val_eq_of_eq_cl hfin h_in h_in').trans
        (EventStream.restrict_val 0 (by simp) s.delayedControl (t + (ε : ℝ)) h_in')
    have hv_out : s.regulatorOut.val t h_out =
        s.delayedControl.val (t + (ε : ℝ))
          ((EventStream.mem_restrict_timestamps ε (by simp [add_comm])
            s.delayedControl t).mp h_out').2 :=
      (eventStream_val_eq_of_eq_cl hfout h_out h_out').trans
        (EventStream.restrict_val ε (by simp [add_comm]) s.delayedControl t h_out')
    rw [hv_in, hv_out]
    exact s.delayedControl.val_congr (by simp)
  · have hiff : t ∈ s.controlInput.timestamps ↔ t ∈ s.delayedControl.timestamps ∧ 0 ≤ t := by
      rw [hfin, EventStream.mem_restrict_timestamps]
      simp only [Set.mem_Icc, NNReal.coe_zero, add_zero]
      exact ⟨fun ⟨⟨ht0, _⟩, hm⟩ ↦ ⟨hm, ht0⟩, fun ⟨hm, ht0⟩ ↦ ⟨⟨ht0, htℓ⟩, hm⟩⟩
    refine ⟨hiff, fun h_in h_del ↦ ?_⟩
    have h_in' : t ∈ (s.delayedControl.restrict (ℓ' := ℓ) 0 (by simp)).timestamps := hfin ▸ h_in
    have hv_in : s.controlInput.val t h_in =
        s.delayedControl.val (t + ((0 : ℝ≥0) : ℝ))
          ((EventStream.mem_restrict_timestamps 0 (by simp) s.delayedControl t).mp h_in').2 :=
      (eventStream_val_eq_of_eq_cl hfin h_in h_in').trans
        (EventStream.restrict_val 0 (by simp) s.delayedControl t h_in')
    rw [hv_in]
    exact s.delayedControl.val_congr (by simp)

end ClosedLoopPhysics

/-! ### 3. Non-Vacuous Joint Closed-Loop Robot Witness -/

section NonVacuousClosedLoop

/-- Concrete end-to-end closed-loop witness on `S := Fin 2`, `dir := ![1, -1]`, smooth positive
Lipschitz reflectance `m(z) = 2 + Re(z)`, contrast sensitivity `C = 1 / 10`, strictly positive
estimator `f(z) = 2 + Re(z)`, feedback delay `ε = 1`, and horizon `ℓ = 1`, verifying totality,
determinism, unique trajectory extension of `s₀`, active body rotation (`θ(0) = 0, θ(1) = 1`),
a pixel brightness crossing event, negative regulator control emission, and delayed arrival at
`t₀ + 1` in the feedback buffer. -/
theorem closedLoopRobot_nonvacuous_example :
    ∃ (dir : Fin 2 → _root_.Circle) (m : _root_.Circle → ℝ)
      (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z)
      (f : _root_.Circle → ℝ)
      (s₀ : (closedLoopRobot (Fin 2) dir m hm_lip hm_pos 1 zero_le_one (1 / 10)
        (by norm_num) f 1 zero_lt_one 1 zero_lt_one 1).apex.obj.obj (op (IntervalCat.mk 0))),
      let R := closedLoopRobot (Fin 2) dir m hm_lip hm_pos 1 zero_le_one (1 / 10)
        (by norm_num) f 1 zero_lt_one 1 zero_lt_one 1
      IsTotalMorph R.fin ∧ IsDeterministicMorph R.fin ∧
        ∃ s : ClosedLoopSection (Fin 2) dir m hm_lip hm_pos 1 zero_le_one (1 / 10)
            (by norm_num) f 1 zero_lt_one 1 zero_lt_one 1 1,
          (R.apex.obj.map (IntervalHom.leftEnd 1).op s = s₀ ∧
            ∀ s', R.apex.obj.map (IntervalHom.leftEnd 1).op s' = s₀ → s' = s) ∧
          s.pose.1 (intervalZero 1) = 0 ∧
          s.pose.1 (intervalEnd 1) = 1 ∧
          s.cameraEvents.timestamps.Nonempty ∧
          ∃ (t₀ : ℝ) (ht_reg : t₀ ∈ s.regulatorOut.timestamps)
            (ht_del : t₀ + 1 ∈ s.delayedControl.timestamps),
            s.regulatorOut.val t₀ ht_reg < 0 ∧
            s.delayedControl.val (t₀ + 1) ht_del = s.regulatorOut.val t₀ ht_reg := by
  let dir : Fin 2 → _root_.Circle := ![1, -1]
  let m : _root_.Circle → ℝ := fun z ↦ 2 + (z : ℂ).re
  have hm_pos : ∀ z : _root_.Circle, 0 < m z := fun z ↦ by
    have hre : |(z : ℂ).re| ≤ 1 := by
      simpa [_root_.Circle.norm_coe] using Complex.abs_re_le_norm (z : ℂ)
    linarith [(abs_le.mp hre).1]
  have hm_lip : IsLipschitzFun m := (isLipschitzFun_iff _).mpr
    ⟨1, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
      change dist (2 + (z₁ : ℂ).re) (2 + (z₂ : ℂ).re) ≤
        ((1 : ℝ≥0) : ℝ) * dist (z₁ : ℂ) (z₂ : ℂ)
      rw [NNReal.coe_one, one_mul, Real.dist_eq, add_sub_add_left_eq_sub, dist_eq_norm,
        ← Complex.sub_re]
      exact Complex.abs_re_le_norm _⟩
  let zoh : ZohSection ℝ 1 := ⟨1, EventStream.empty ℝ 1⟩
  let u : MeasurableStream ℝ 1 := measurableReconstructor.fout.hom.app (op (IntervalCat.mk 1)) zoh
  let sat : SatBodySection 1 := ⟨0, u⟩
  let db : (bodyDynamics 1 zero_le_one).apex.obj.obj (op (IntervalCat.mk 1)) := ⟨(zoh, sat), rfl⟩
  let θ : LipschitzStream ℝ 1 :=
    (bodyDynamics 1 zero_le_one).fout.hom.app (op (IntervalCat.mk 1)) db
  let dobs : (observedScene (Fin 2) dir m hm_lip hm_pos).apex.obj.obj (op (IntervalCat.mk 1)) :=
    ⟨(θ, fun _ ↦ θ), rfl⟩
  let dbo : ((bodyDynamics 1 zero_le_one).comp
      (observedScene (Fin 2) dir m hm_lip hm_pos)).apex.obj.obj (op (IntervalCat.mk 1)) :=
    ⟨(db, dobs), rfl⟩
  let I : ∀ _ : Fin 2, PosLipschitzStream 1 :=
    (observedScene (Fin 2) dir m hm_lip hm_pos).fout.hom.app (op (IntervalCat.mk 1)) dobs
  let L0 : LipschitzStream ℝ 1 := posLipschitzLog.hom.app (op (IntervalCat.mk 1)) (I 0)
  let a0 (px : Fin 2) : ℝ :=
    (posLipschitzLog.hom.app (op (IntervalCat.mk 1)) (I px)).1 (intervalZero 1)
  let dcam : (eventCamera (Fin 2) (1 / 10) (by norm_num)).apex.obj.obj (op (IntervalCat.mk 1)) :=
    fun px ↦ mkPixelSection (1 / 10) (by norm_num) (I px) (a0 px) (a0 px, .neg)
  let ev : EventStream (IndexedEventProd (Fin 2) Polarity) 1 :=
    (eventCamera (Fin 2) (1 / 10) (by norm_num)).fout.hom.app (op (IntervalCat.mk 1)) dcam
  let dreg : RegulatorSection (Fin 2) Polarity 1 := ⟨(0, 0), ev⟩
  let dch : ((eventCamera (Fin 2) (1 / 10) (by norm_num)).comp
      (headingRegulator (Fin 2) Polarity (fun px ↦ m (dir px)) 1 zero_lt_one 1
        zero_lt_one)).apex.obj.obj
      (op (IntervalCat.mk 1)) := ⟨(dcam, dreg), rfl⟩
  have hbo_ch : ((bodyDynamics 1 zero_le_one).comp
        (observedScene (Fin 2) dir m hm_lip hm_pos)).fout.hom.app (op (IntervalCat.mk 1)) dbo =
      ((eventCamera (Fin 2) (1 / 10) (by norm_num)).comp
        (headingRegulator (Fin 2) Polarity (fun px ↦ m (dir px)) 1 zero_lt_one 1
          zero_lt_one)).fin.hom.app
        (op (IntervalCat.mk 1)) dch := by
    funext px
    change I px = (pixelMachine (1 / 10) (by norm_num)).fin.hom.app _ (dcam px)
    rw [pixelMachine_fin_app, mkPixelSection_input]
  let dopen : (openLoopRobot (Fin 2) dir m hm_lip hm_pos 1 zero_le_one (1 / 10)
      (by norm_num) m 1 zero_lt_one 1 zero_lt_one).apex.obj.obj (op (IntervalCat.mk 1)) :=
    ⟨(dbo, dch), hbo_ch⟩
  let regOut : EventStream ℝ 1 :=
    (headingRegulator (Fin 2) Polarity (fun px ↦ m (dir px)) 1 zero_lt_one 1
      zero_lt_one).fout.hom.app
      (op (IntervalCat.mk 1)) dreg
  have h0_not_reg : (0 : ℝ) ∉ regOut.timestamps := by
    intro h0
    dsimp [regOut] at h0
    rw [headingRegulator_fout_app, regulatorOutputStream_timestamps] at h0
    let dcam' : ∀ _ : Fin 2, (pixelMachine (1 / 10) (by norm_num)).apex.obj.obj
        (op (IntervalCat.mk 1)) := dcam
    let fpx : ∀ _ : Fin 2, EventStream Polarity 1 := fun px ↦
      (pixelMachine (1 / 10) (by norm_num)).fout.hom.app (op (IntervalCat.mk 1)) (dcam' px)
    have hev : dreg.input = EventStream.mergePi fpx :=
      eventPiIsoIndexed_hom_app (Fin 2) Polarity (op (IntervalCat.mk 1)) fpx
    rw [hev, EventStream.mem_mergePi_timestamps] at h0
    obtain ⟨px, hpx⟩ := h0
    let Lpx : LipschitzStream ℝ 1 := posLipschitzLog.hom.app (op (IntervalCat.mk 1)) (I px)
    have hpx_eq : (fpx px).timestamps =
        (levelCrossingEvent (1 / 10) (by norm_num) Lpx (a0 px)).timestamps :=
      (pixelMachine_fout_app_timestamps (1 / 10) (by norm_num) (op (IntervalCat.mk 1))
        (dcam' px)).trans
        (congrArg EventStream.timestamps
          (mkPixelSection_ddsInput (1 / 10) (by norm_num) (I px) (a0 px) (a0 px, .neg)))
    rw [hpx_eq, mem_levelCrossingEvent_timestamps] at hpx
    obtain ⟨u0, hu0_mem, hu0_val⟩ := hpx
    have hsp := levelCrossingList_spec (1 / 10) (by norm_num) Lpx (a0 px)
    rw [isLevelCrossingList_def] at hsp
    obtain ⟨k, hk, hku⟩ := List.mem_iff_getElem.mp hu0_mem
    have hk0 : k = 0 := by
      by_contra hkne
      have hpos := Nat.pos_of_ne_zero hkne
      have hlt : (levelCrossingList (1 / 10) (by norm_num) Lpx (a0 px))[0] <
          (levelCrossingList (1 / 10) (by norm_num) Lpx (a0 px))[k] :=
        (List.pairwise_iff_getElem.mp hsp.1) 0 k (Nat.lt_trans hpos hk) hk hpos
      have hlt_coe : ((levelCrossingList (1 / 10) (by norm_num) Lpx (a0 px))[0]).1 <
          ((levelCrossingList (1 / 10) (by norm_num) Lpx (a0 px))[k]).1 := hlt
      have h0le : (0 : ℝ) ≤ (levelCrossingList (1 / 10) (by norm_num) Lpx (a0 px))[0].1 :=
        (levelCrossingList (1 / 10) (by norm_num) Lpx (a0 px))[0].2.1
      rw [hku] at hlt_coe
      linarith [show (u0 : ℝ) = 0 from hu0_val]
    subst hk0
    obtain ⟨t₁, _, hts⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hk)
    rw [hts] at hsp
    have hu0_eq : t₁ = intervalZero 1 := by
      have h0eq : (levelCrossingList (1 / 10) (by norm_num) Lpx (a0 px))[0] = t₁ :=
        Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans (by rw [hts]; rfl))
      rw [h0eq] at hku
      exact Subtype.ext (by rw [hku, hu0_val, intervalZero_val])
    have hhead : (1 / 10 : ℝ) ≤ dist (Lpx.1 (intervalZero 1)) (a0 px) :=
      hu0_eq ▸ hsp.2.1.1
    change (1 / 10 : ℝ) ≤ dist (Lpx.1 (intervalZero 1)) (Lpx.1 (intervalZero 1)) at hhead
    rw [dist_self] at hhead
    linarith
  have hcompat : (eventPresheaf ℝ).Compatible (EventStream.empty ℝ 1) regOut := by
    rw [eventPresheaf_compatible_iff]
    refine ⟨?_, fun h1 _ ↦ ?_⟩
    · simp [EventStream.empty_timestamps, h0_not_reg]
    · rw [EventStream.empty_timestamps] at h1
      exact absurd h1 (Finset.notMem_empty _)
  let del : EventStream ℝ (1 + 1) := (EventStream.empty ℝ 1).glue regOut hcompat
  have hdel_r : del.restrict (ℓ' := 1) 1 (by simp) = regOut :=
    (EventStream.empty ℝ 1).glue_restrict_right regOut hcompat
  have hdel_l : del.restrict (ℓ' := 1) 0 (by simp) = EventStream.empty ℝ 1 :=
    (EventStream.empty ℝ 1).glue_restrict_left regOut hcompat
  have hs_eq : (openLoopRobot (Fin 2) dir m hm_lip hm_pos 1 zero_le_one (1 / 10)
        (by norm_num) m 1 zero_lt_one 1 zero_lt_one).fout.hom.app (op (IntervalCat.mk 1)) dopen =
      (delayMachine (eventSheaf ℝ) 1).fin.hom.app (op (IntervalCat.mk 1)) del := by
    change regOut = (eventPresheaf ℝ).map
      (IntervalHom.mk' (ℓ' := 1) (ℓ := 1 + 1) 1 (by simp)).op del
    rw [eventPresheaf_map_apply ℝ
      (IntervalHom.mk' (ℓ' := 1) (ℓ := 1 + 1) 1 (by simp)).op del]
    exact hdel_r.symm
  have hs_loop : (delayedLoopRobot (Fin 2) dir m hm_lip hm_pos 1 zero_le_one (1 / 10)
        (by norm_num) m 1 zero_lt_one 1 zero_lt_one 1).fin.hom.app (op (IntervalCat.mk 1))
        ⟨(dopen, del), hs_eq⟩ =
      (delayedLoopRobot (Fin 2) dir m hm_lip hm_pos 1 zero_le_one (1 / 10)
        (by norm_num) m 1 zero_lt_one 1 zero_lt_one 1).fout.hom.app (op (IntervalCat.mk 1))
        ⟨(dopen, del), hs_eq⟩ := by
    change EventStream.empty ℝ 1 = (eventPresheaf ℝ).map (IntervalHom.leftIncl 1 1).op del
    rw [eventPresheaf_map_apply ℝ (IntervalHom.leftIncl 1 1).op del]
    exact hdel_l.symm
  let s : ClosedLoopSection (Fin 2) dir m hm_lip hm_pos 1 zero_le_one (1 / 10)
      (by norm_num) m 1 zero_lt_one 1 zero_lt_one 1 1 :=
    ⟨⟨(dopen, del), hs_eq⟩, hs_loop⟩
  let R := closedLoopRobot (Fin 2) dir m hm_lip hm_pos 1 zero_le_one (1 / 10)
    (by norm_num) m 1 zero_lt_one 1 zero_lt_one 1
  let s₀ : R.apex.obj.obj (op (IntervalCat.mk 0)) := R.apex.obj.map (IntervalHom.leftEnd 1).op s
  have hu_one : ∀ τ : IntervalSubtype 1, u.1 τ = 1 := fun τ ↦ by
    change zohFun (1 : ℝ) (EventStream.empty ℝ 1) τ = 1
    exact (zohFun_piecewise_eq (1 : ℝ) (EventStream.empty ℝ 1) τ).1 fun r hr ↦
      (Finset.notMem_empty r (EventStream.empty_timestamps ℝ 1 ▸ hr)).elim
  have hθ : ∀ t : IntervalSubtype 1, θ.1 t = t.1 := fun t ↦ by
    change sat.traj 1 t = t.1
    rw [SatBodySection.traj_def]
    simp only [sat, zero_add]
    have hint : (fun τ ↦ Papers.arxiv_2005_04715.sat 1 (u.1 (intervalClamp 1 τ))) =
        fun _ ↦ (1 : ℝ) := funext fun τ ↦ by
      rw [hu_one _, sat_eq_self ⟨by norm_num, le_rfl⟩]
    rw [hint, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have hcam_ne : s.cameraEvents.timestamps.Nonempty := by
    have hL0_zero : L0.1 (intervalZero 1) = Real.log 3 := by
      dsimp [L0]; rw [posLipschitzLog_app_apply]
      dsimp [I]; rw [observedScene_fout_app_apply, hθ (intervalZero 1), intervalZero_val,
        _root_.Circle.exp_zero, one_mul]
      norm_num [m, dir]
    have hL0_end : L0.1 (intervalEnd 1) = Real.log (2 + Real.cos 1) := by
      dsimp [L0]; rw [posLipschitzLog_app_apply]
      dsimp [I]; rw [observedScene_fout_app_apply, hθ (intervalEnd 1), intervalEnd_val,
        NNReal.coe_one, show dir 0 = 1 from rfl, mul_one,
        show m (_root_.Circle.exp 1) = 2 + Real.cos 1 from by
          dsimp [m]; rw [← Complex.ofReal_one, Complex.exp_ofReal_mul_I_re]]
    have hcos_le : Real.cos 1 ≤ 7 / 10 := by
      have hsin := Real.sin_gt_sub_cube (show (0 : ℝ) < 1 / 2 by norm_num)
      have hsin_sq : (23 / 48 : ℝ) ^ 2 ≤ (Real.sin (1 / 2)) ^ 2 := by
        have h1 : (23 / 48 : ℝ) < Real.sin (1 / 2) := by linarith
        nlinarith [h1]
      have hcos2 : Real.cos 1 = 1 - 2 * (Real.sin (1 / 2)) ^ 2 := by
        have h1 := Real.cos_two_mul (1 / 2 : ℝ)
        have h2 := Real.sin_sq_add_cos_sq (1 / 2 : ℝ)
        rw [show (2 : ℝ) * (1 / 2) = 1 by ring] at h1
        linarith
      linarith
    have hlog_bound : L0.1 (intervalEnd 1) < Real.log 3 - 1 / 10 := by
      have hexp_gt : (9 / 10 : ℝ) < Real.exp (-1 / 10) := by
        linarith [Real.add_one_lt_exp (show (-1 / 10 : ℝ) ≠ 0 by norm_num)]
      have h_inv : (Real.exp (1 / 10))⁻¹ = Real.exp (-1 / 10) := by
        rw [show (-1 / 10 : ℝ) = -(1 / 10) by ring, Real.exp_neg]
      have h2cos_lt : 2 + Real.cos 1 < Real.exp (Real.log 3 - 1 / 10) := by
        rw [Real.exp_sub, Real.exp_log (by norm_num), div_eq_mul_inv, h_inv]
        nlinarith [hcos_le, hexp_gt]
      rw [hL0_end, Real.log_lt_iff_lt_exp (by linarith [Real.neg_one_le_cos 1])]
      exact h2cos_lt
    have hne_list : levelCrossingList (1 / 10) (by norm_num) L0 (a0 0) ≠ [] := by
      intro hnil
      have hsp := levelCrossingList_spec (1 / 10) (by norm_num) L0 (a0 0)
      rw [isLevelCrossingList_def, hnil] at hsp
      have hlt := hsp.2.1 (intervalEnd 1)
      have ha0_eq : a0 0 = Real.log 3 := hL0_zero
      rw [ha0_eq, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (by linarith [hlog_bound]))] at hlt
      linarith [hlog_bound]
    obtain ⟨t₁, _, hts⟩ := List.exists_cons_of_ne_nil hne_list
    refine ⟨t₁.1, ?_⟩
    rw [(closedLoopRobot_camera_events s).2.2]
    refine ⟨0, ?_⟩
    have hts_eq : ((pixelMachine (1 / 10) (by norm_num)).fout.hom.app (op (IntervalCat.mk 1))
        (dcam 0)).timestamps = (levelCrossingEvent (1 / 10) (by norm_num) L0 (a0 0)).timestamps :=
      (pixelMachine_fout_app_timestamps _ _ _ _).trans
        (congrArg EventStream.timestamps
          (mkPixelSection_ddsInput _ _ (I 0) (a0 0) (a0 0, .neg)))
    change t₁.1 ∈ ((pixelMachine (1 / 10) (by norm_num)).fout.hom.app (op (IntervalCat.mk 1))
      (dcam 0)).timestamps
    rw [hts_eq, mem_levelCrossingEvent_timestamps]
    exact ⟨t₁, by rw [hts]; exact List.mem_cons_self, rfl⟩
  refine ⟨dir, m, hm_lip, hm_pos, m, s₀,
    closedLoopRobot_isTotalFin (Fin 2) dir m hm_lip hm_pos 1 zero_le_one (1 / 10)
      (by norm_num) m 1 zero_lt_one 1 zero_lt_one zero_lt_one,
    closedLoopRobot_isDeterministicFin (Fin 2) dir m hm_lip hm_pos 1 zero_le_one (1 / 10)
      (by norm_num) m 1 zero_lt_one 1 zero_lt_one zero_lt_one,
    s, ?_, hθ (intervalZero 1), hθ (intervalEnd 1), hcam_ne, ?_⟩
  · refine ⟨rfl, fun s' hs' ↦ ?_⟩
    obtain ⟨_, _, huniq⟩ := closedLoopRobot_existsUnique_section (Fin 2) dir m hm_lip hm_pos 1
      zero_le_one (1 / 10) (by norm_num) m 1 zero_lt_one 1 zero_lt_one zero_lt_one s₀ 1
    exact (huniq s' hs').trans (huniq s rfl).symm
  · let t₀ : ℝ := s.cameraEvents.timestamps.min' hcam_ne
    have ht₀_cam : t₀ ∈ s.cameraEvents.timestamps := Finset.min'_mem _ hcam_ne
    have ht₀_reg : t₀ ∈ s.regulatorOut.timestamps := by
      have hrout := (closedLoopRobot_regulator_output s).2.1
      rw [hrout, regulatorOutputStream_timestamps]
      exact ht₀_cam
    have hdelay := (closedLoopRobot_feedback_delay s).2.1
    have ht₀_del : t₀ + 1 ∈ s.delayedControl.timestamps := by
      have h_res : t₀ ∈ (s.delayedControl.restrict (ℓ' := 1) 1 (by simp)).timestamps :=
        hdelay ▸ ht₀_reg
      exact ((EventStream.mem_restrict_timestamps 1 (by simp) s.delayedControl t₀).mp h_res).2
    refine ⟨t₀, ht₀_reg, ht₀_del, ?_, ?_⟩
    · have hfilt : s.cameraEvents.timestamps.filter (· < t₀) = ∅ := by
        ext r
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hr
        exact not_lt_of_ge (Finset.min'_le _ _ hr)
      have hrun : regulatorRunState (fun px ↦ m (dir px)) 1 zero_lt_one 1 zero_lt_one
          s.regulatorSection.init s.cameraEvents t₀ = s.regulatorSection.init := by
        rw [regulatorRunState_def, hfilt, Finset.sort_empty, List.foldl_nil]
      have hlaw := (closedLoopRobot_regulator_output s).2.2 ht₀_reg ht₀_cam
      rw [hlaw, hrun, regulatorStepUpd_snd]
      change ∑ px ∈ (s.cameraEvents.val t₀ ht₀_cam).support,
        (Real.exp (-1 * (t₀ - 0)) * 0 - (1 / 1) * m (dir px)) < 0
      have hpos : 0 < ∑ px ∈ (s.cameraEvents.val t₀ ht₀_cam).support, m (dir px) :=
        Finset.sum_pos (fun px _ ↦ hm_pos (dir px)) (s.cameraEvents.val t₀ ht₀_cam).nonempty
      have hsum : (∑ px ∈ (s.cameraEvents.val t₀ ht₀_cam).support,
          (Real.exp (-1 * (t₀ - 0)) * 0 - (1 / 1) * m (dir px))) =
          - ∑ px ∈ (s.cameraEvents.val t₀ ht₀_cam).support, m (dir px) := by
        simp [Finset.sum_neg_distrib]
      linarith
    · change s.delayedControl.val (t₀ + 1) ht₀_del = s.regulatorOut.val t₀ ht₀_reg
      have h_res : t₀ ∈ (s.delayedControl.restrict (ℓ' := 1) 1 (by simp)).timestamps :=
        hdelay ▸ ht₀_reg
      have hval_out : s.regulatorOut.val t₀ ht₀_reg =
          (s.delayedControl.restrict (ℓ' := 1) 1 (by simp)).val t₀ h_res :=
        eventStream_val_eq_of_eq_cl hdelay ht₀_reg h_res
      rw [hval_out, EventStream.restrict_val]
      exact s.delayedControl.val_congr (by norm_num)

end NonVacuousClosedLoop

end Papers.arxiv_2005_04715
