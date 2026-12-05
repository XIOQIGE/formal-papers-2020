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

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Open-Loop Neuromorphic Robotic Chain and Non-Inertiality

This module formalizes the open-loop series composition $B \fatsemi O \fatsemi C \fatsemi H$
from Section 4.2.4 and Figure 4 (, `chapters/40_examples.tex` lines 202–210)
of G. Zardini, D. I. Spivak, A. Censi, and E. Frazzoli, *A Compositional Sheaf-Theoretic Framework
for Event-Based Systems (Extended Version)* (`arXiv:2005.04715v1`), under standard Lean axioms.

It composes the four physical subsystems — body dynamics $B$ (`bodyDynamics`), observed scene $O$
(`observedScene`), event camera $C$ (`eventCamera` / `eventCameraSubmap`), and optomotor heading
regulator $H$ (`headingRegulator` / `headingRegulatorSubmap`) — into `openLoopRobot`, establishes
span isomorphisms with the `NonemptySubmap` presentation (`cameraRegulatorIsoSubmap`,
`openLoopRobotIsoSubmap`), proves input-totality and input-determinism, and proves that the
undelayed open-loop chain is genuinely non-inertial (`openLoopRobot_not_isInertial`), showing that
composition with `delayMachine (eventSheaf ℝ) ε` before taking the closed-loop trace is
mathematically necessary.

## Main declarations

* `Papers.arxiv_2005_04715.cameraRegulatorIsoSubmap`,
  `Papers.arxiv_2005_04715.openLoopRobot`,
  `Papers.arxiv_2005_04715.openLoopRobotSubmap`,
  `Papers.arxiv_2005_04715.openLoopRobotIsoSubmap`: open-loop series composition
  $B \fatsemi O \fatsemi C \fatsemi H$ on `IndexedEventProd` and `NonemptySubmap`, input-totality,
  and input-determinism.
* `Papers.arxiv_2005_04715.openLoopRobot_not_isInertial`: proof that $B \fatsemi O \fatsemi C
  \fatsemi H$ is not $\varepsilon$-inertial for any $\varepsilon > 0$, establishing the necessity of
  the feedback delay machine.

## Source correspondence

* Section 4.2.4, Figure 4 and closed-loop trace Remark
  (`chapters/40_examples.tex` lines 42–53, 202–210): `openLoopRobot`, `openLoopRobotSubmap`,
  `openLoopRobot_isInputTotal`, `openLoopRobot_isInputDeterministic`, and
  `openLoopRobot_not_isInertial`.

## Formalization Notes

None (see `ClosedLoopRobot.lean` for the $\mathrm{Del}^{\mathbb{R}}_\varepsilon$ /
$\mathrm{Tr}^{\mathbb{R}}$ notational convention).
-/

public section

noncomputable section

open scoped NNReal Topology

namespace Papers.arxiv_2005_04715

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory Opposite intervalIntegral MeasureTheory

/-! ### 1. Open-Loop Robotic Chain $B \fatsemi O \fatsemi C \fatsemi H$ -/

section OpenLoopChain

private lemma eventCameraSubmap_fout_app (S : Type) [Fintype S] (c_sens : ℝ) (hc : 0 < c_sens)
    (x : IntervalCatᵒᵖ) (p : (eventCamera S c_sens hc).apex.obj.obj x) :
    (eventCameraSubmap S c_sens hc).fout.hom.app x p =
      ((eventCamera S c_sens hc).fout.hom.app x p).map
        (IndexedEventProd.equivNonemptySubmap S Polarity) := by
  have hpi : (eventPiIso S Polarity).hom =
      (eventPiIsoIndexed S Polarity).hom ≫
        eventMap (IndexedEventProd.equivNonemptySubmap S Polarity) :=
    eventPiIso_hom S Polarity
  have hsub : (eventCameraSubmap S c_sens hc).fout =
      (eventCameraPi S c_sens hc).fout ≫ (eventPiIso S Polarity).hom := rfl
  have h1 : (eventCameraSubmap S c_sens hc).fout =
      (eventCamera S c_sens hc).fout ≫
        eventMap (IndexedEventProd.equivNonemptySubmap S Polarity) := by
    rw [hsub, hpi]
    exact (Category.assoc _ _ _).symm
  exact (congrArg (fun m ↦ m.hom.app x p) h1).trans (eventMap_app _ x _)

/-- Span isomorphism between `eventCamera ≫ headingRegulator` (over `IndexedEventProd S Polarity`)
and `eventCameraSubmap ≫ headingRegulatorSubmap` (over `NonemptySubmap S Polarity`). -/
def cameraRegulatorIsoSubmap (S : Type) [Fintype S] (c_sens : ℝ) (hc : 0 < c_sens)
    (est : S → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ) :
    Machine.Iso
      ((eventCamera S c_sens hc).comp (headingRegulator S Polarity est a ha κ hκ))
      ((eventCameraSubmap S c_sens hc).comp
        (headingRegulatorSubmap S Polarity est a ha κ hκ)) where
  iso := IntSheaf.isoMk
    { hom :=
        { app := fun _ ↦ ↾fun p ↦
            ⟨p.1, by
              let p₁ : (eventCamera S c_sens hc).apex.obj.obj _ := p.1.1
              let p₂ : RegulatorSection S Polarity _ := p.1.2
              have hp : (eventCamera S c_sens hc).fout.hom.app _ p₁ =
                  (headingRegulator S Polarity est a ha κ hκ).fin.hom.app _ p₂ := p.2
              change (eventCameraSubmap S c_sens hc).fout.hom.app _ p₁ =
                (headingRegulatorSubmap S Polarity est a ha κ hκ).fin.hom.app _ p₂
              rw [eventCameraSubmap_fout_app, headingRegulatorSubmap_fin_app, hp,
                headingRegulator_fin_app]⟩
          naturality := fun _ _ _ ↦ by ext p; rfl }
      inv :=
        { app := fun _ ↦ ↾fun p ↦
            ⟨p.1, by
              let e := IndexedEventProd.equivNonemptySubmap S Polarity
              let p₁ : (eventCamera S c_sens hc).apex.obj.obj _ := p.1.1
              let p₂ : RegulatorSection S Polarity _ := p.1.2
              let out : EventStream (IndexedEventProd S Polarity) _ :=
                (eventCamera S c_sens hc).fout.hom.app _ p₁
              have h : out.map e = p₂.input.map e := by
                have hp : (eventCameraSubmap S c_sens hc).fout.hom.app _ p₁ =
                    (headingRegulatorSubmap S Polarity est a ha κ hκ).fin.hom.app _ p₂ := p.2
                rwa [eventCameraSubmap_fout_app, headingRegulatorSubmap_fin_app] at hp
              have h1 := congrArg (EventStream.map e.symm) h
              rw [EventStream.map_comp, EventStream.map_comp,
                show (e.symm ∘ e : IndexedEventProd S Polarity → IndexedEventProd S Polarity) =
                  _root_.id from funext e.left_inv,
                EventStream.map_id, EventStream.map_id] at h1
              exact h1⟩
          naturality := fun _ _ _ ↦ by ext p; rfl }
      hom_inv_id := by ext _ _; rfl
      inv_hom_id := by ext _ _; rfl }
  fin_comp := by ext _ _; rfl
  fout_comp := by ext _ _; rfl

/-- Open-loop robotic chain $B \fatsemi O \fatsemi C \fatsemi H$ as an `(ℝ, ℝ)`-event-based
system over `IndexedEventProd S Polarity`. -/
@[expose] noncomputable def openLoopRobot
    (S : Type) [Fintype S] (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z)
    (b : ℝ) (hb : 0 ≤ b) (c_sens : ℝ) (hc : 0 < c_sens)
    (f : _root_.Circle → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ) :
    EventSystem ℝ ℝ :=
  ((bodyDynamics b hb).comp (observedScene S dir m hm_lip hm_pos)).comp
    ((eventCamera S c_sens hc).comp
      (headingRegulator S Polarity (fun s ↦ f (dir s)) a ha κ hκ))

/-- Subset-map presentation of the open-loop robotic chain $B \fatsemi O \fatsemi C \fatsemi H$
over `NonemptySubmap S Polarity` ($\bigodot_{s \in \mathcal{S}} Q$). -/
@[expose] noncomputable def openLoopRobotSubmap
    (S : Type) [Fintype S] (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z)
    (b : ℝ) (hb : 0 ≤ b) (c_sens : ℝ) (hc : 0 < c_sens)
    (f : _root_.Circle → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ) :
    EventSystem ℝ ℝ :=
  ((bodyDynamics b hb).comp (observedScene S dir m hm_lip hm_pos)).comp
    ((eventCameraSubmap S c_sens hc).comp
      (headingRegulatorSubmap S Polarity (fun s ↦ f (dir s)) a ha κ hκ))

/-- Explicit span isomorphism between `openLoopRobot` and `openLoopRobotSubmap`. -/
def openLoopRobotIsoSubmap
    (S : Type) [Fintype S] (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z)
    (b : ℝ) (hb : 0 ≤ b) (c_sens : ℝ) (hc : 0 < c_sens)
    (f : _root_.Circle → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ) :
    Machine.Iso
      (openLoopRobot S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ)
      (openLoopRobotSubmap S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ) :=
  Machine.compCongrIso
    (Machine.Iso.refl ((bodyDynamics b hb).comp (observedScene S dir m hm_lip hm_pos)))
    (cameraRegulatorIsoSubmap S c_sens hc (fun s ↦ f (dir s)) a ha κ hκ)

@[simp] lemma openLoopRobot_fin_app
    (S : Type) [Fintype S] (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z)
    (b : ℝ) (hb : 0 ≤ b) (c_sens : ℝ) (hc : 0 < c_sens)
    (f : _root_.Circle → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ) (x : IntervalCatᵒᵖ)
    (d : (openLoopRobot S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ).apex.obj.obj x) :
    (openLoopRobot S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ).fin.hom.app x d =
      d.1.1.1.1.1.1.input := by
  rfl

@[simp] lemma openLoopRobot_fout_app
    (S : Type) [Fintype S] (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z)
    (b : ℝ) (hb : 0 ≤ b) (c_sens : ℝ) (hc : 0 < c_sens)
    (f : _root_.Circle → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ) (x : IntervalCatᵒᵖ)
    (d : (openLoopRobot S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ).apex.obj.obj x) :
    (openLoopRobot S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ).fout.hom.app x d =
      regulatorOutputStream (fun s ↦ f (dir s)) a ha κ hκ
        d.1.2.1.2.init d.1.2.1.2.input := by
  rfl

/-- `openLoopRobot` is input-total. -/
theorem openLoopRobot_isInputTotal
    (S : Type) [Fintype S] (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z)
    (b : ℝ) (hb : 0 ≤ b) (c_sens : ℝ) (hc : 0 < c_sens)
    (f : _root_.Circle → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ) :
    (openLoopRobot S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ).IsInputTotal :=
  ((bodyDynamics_isInputTotal b hb).comp
    (observedScene_isInputTotal S dir m hm_lip hm_pos)).comp
    ((eventCamera_isInputTotal S c_sens hc).comp
      (headingRegulator_isInputTotal S Polarity (fun s ↦ f (dir s)) a ha κ hκ))

/-- `openLoopRobot` is input-deterministic. -/
theorem openLoopRobot_isInputDeterministic
    (S : Type) [Fintype S] (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z)
    (b : ℝ) (hb : 0 ≤ b) (c_sens : ℝ) (hc : 0 < c_sens)
    (f : _root_.Circle → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ) :
    (openLoopRobot S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ).IsInputDeterministic :=
  ((bodyDynamics_isInputDeterministic b hb).comp
    (observedScene_isInputDeterministic S dir m hm_lip hm_pos)).comp
    ((eventCamera_isInputDeterministic S c_sens hc).comp
      (headingRegulator_isInputDeterministic S Polarity (fun s ↦ f (dir s)) a ha κ hκ))

/-- `openLoopRobotSubmap` is input-total. -/
theorem openLoopRobotSubmap_isInputTotal
    (S : Type) [Fintype S] (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z)
    (b : ℝ) (hb : 0 ≤ b) (c_sens : ℝ) (hc : 0 < c_sens)
    (f : _root_.Circle → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ) :
    (openLoopRobotSubmap S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ).IsInputTotal :=
  (openLoopRobotIsoSubmap S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ).isInputTotal_iff.mp
    (openLoopRobot_isInputTotal S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ)

/-- `openLoopRobotSubmap` is input-deterministic. -/
theorem openLoopRobotSubmap_isInputDeterministic
    (S : Type) [Fintype S] (dir : S → _root_.Circle)
    (m : _root_.Circle → ℝ) (hm_lip : IsLipschitzFun m) (hm_pos : ∀ z : _root_.Circle, 0 < m z)
    (b : ℝ) (hb : 0 ≤ b) (c_sens : ℝ) (hc : 0 < c_sens)
    (f : _root_.Circle → ℝ) (a : ℝ) (ha : 0 < a) (κ : ℝ) (hκ : 0 < κ) :
    (openLoopRobotSubmap S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ).IsInputDeterministic :=
  (openLoopRobotIsoSubmap S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ
    ).isInputDeterministic_iff.mp
    (openLoopRobot_isInputDeterministic S dir m hm_lip hm_pos b hb c_sens hc f a ha κ hκ)

end OpenLoopChain

/-! ### 2. Mathematical Necessity of the Feedback Delay Machine -/

section OpenLoopNotInertial

private lemma satBody_traj_const_zero (ℓ : ℝ≥0) :
    let zoh : ZohSection ℝ ℓ := ⟨0, EventStream.empty ℝ ℓ⟩
    let u : MeasurableStream ℝ ℓ := measurableReconstructor.fout.hom.app (op (IntervalCat.mk ℓ)) zoh
    let sat : SatBodySection ℓ := ⟨0, u⟩
    ∀ t : IntervalSubtype ℓ, sat.traj 1 t = 0 := by
  intro zoh u sat t
  have hu : ∀ τ : IntervalSubtype ℓ, u.1 τ = 0 := fun τ ↦ by
    change zohFun (0 : ℝ) (EventStream.empty ℝ ℓ) τ = 0
    exact (zohFun_piecewise_eq (0 : ℝ) (EventStream.empty ℝ ℓ) τ).1 fun s hs ↦
      (Finset.notMem_empty s (EventStream.empty_timestamps ℝ ℓ ▸ hs)).elim
  have hint : (fun τ ↦ Papers.arxiv_2005_04715.sat 1 (u.1 (intervalClamp ℓ τ))) =
      fun _ ↦ (0 : ℝ) := funext fun τ ↦ by
    rw [hu _, sat_eq_self ⟨by norm_num, by norm_num⟩]
  rw [SatBodySection.traj_def, hint]
  simp [sat]

private lemma satBody_traj_step_end {ℓ : ℝ≥0} (t₀ : ℝ)
    (ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) (ℓ : ℝ)) :
    let zoh : ZohSection ℝ ℓ := ⟨0, EventStream.singleton t₀ ht₀_mem 1⟩
    let u : MeasurableStream ℝ ℓ :=
      measurableReconstructor.fout.hom.app (op (IntervalCat.mk ℓ)) zoh
    let sat : SatBodySection ℓ := ⟨0, u⟩
    sat.traj 1 (intervalEnd ℓ) = (ℓ : ℝ) - t₀ := by
  intro zoh u sat
  let e := EventStream.singleton (ℓ := ℓ) t₀ ht₀_mem (1 : ℝ)
  have hu_lt : ∀ {τ : IntervalSubtype ℓ}, τ.1 < t₀ → u.1 τ = 0 := fun {τ} hτ ↦ by
    change zohFun (0 : ℝ) e τ = 0
    exact (zohFun_piecewise_eq (0 : ℝ) e τ).1 fun s hs ↦ by
      rw [EventStream.mem_singleton_timestamps] at hs
      linarith
  have hu_ge : ∀ {τ : IntervalSubtype ℓ}, t₀ ≤ τ.1 → u.1 τ = 1 := fun {τ} hτ ↦ by
    change zohFun (0 : ℝ) e τ = 1
    have hfilt : e.timestamps.filter (· ≤ τ.1) = {t₀} := by
      ext s
      simp only [e, EventStream.mem_singleton_timestamps, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hs, _⟩ ↦ hs, fun hs ↦ ⟨hs, hs ▸ hτ⟩⟩
    have hne : (e.timestamps.filter (· ≤ τ.1)).Nonempty := by
      rw [hfilt]; exact ⟨t₀, Finset.mem_singleton_self t₀⟩
    rw [zohFun_def]
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hne)]
    have hmax : (e.timestamps.filter (· ≤ τ.1)).max' hne = t₀ := by
      rw [Finset.max'_eq_iff]
      exact ⟨by rw [hfilt]; exact Finset.mem_singleton_self t₀,
        fun x hx ↦ by rw [hfilt] at hx; exact (Finset.mem_singleton.mp hx).le⟩
    have ht₀_e : t₀ ∈ e.timestamps := by simp [e]
    rw [e.val_congr (h₂ := ht₀_e) hmax]
    change (EventStream.singleton t₀ ht₀_mem (1 : ℝ)).val t₀ ht₀_e = 1
    exact EventStream.singleton_val t₀ ht₀_mem 1 t₀ ht₀_e
  rw [SatBodySection.traj_def]
  simp only [sat, intervalEnd_val, zero_add]
  have hsplit := (integral_add_adjacent_intervals
    (intervalIntegrable_sat_comp zero_le_one u 0 t₀)
    (intervalIntegrable_sat_comp zero_le_one u t₀ (ℓ : ℝ))).symm
  rw [hsplit]
  have hI1 : ∫ τ in (0 : ℝ)..t₀,
      Papers.arxiv_2005_04715.sat 1 (u.1 (intervalClamp ℓ τ)) = 0 := by
    have hae_ne : ∀ᵐ τ : ℝ ∂volume, τ ≠ t₀ := by
      rw [ae_iff]
      simp [measure_singleton]
    have hae : ∀ᵐ τ ∂volume,
        τ ∈ Set.uIoc 0 t₀ → Papers.arxiv_2005_04715.sat 1 (u.1 (intervalClamp ℓ τ)) = 0 := by
      filter_upwards [hae_ne] with τ hne hτ
      rw [Set.uIoc_of_le ht₀_mem.1, Set.mem_Ioc] at hτ
      have hclamp : intervalClamp ℓ τ = ⟨τ, hτ.1.le, le_trans hτ.2 ht₀_mem.2⟩ :=
        intervalClamp_of_mem ⟨hτ.1.le, le_trans hτ.2 ht₀_mem.2⟩
      rw [hclamp, hu_lt (lt_of_le_of_ne hτ.2 hne), sat_eq_self ⟨by norm_num, by norm_num⟩]
    rw [integral_congr_ae hae, intervalIntegral.integral_zero]
  have hI2 : ∫ τ in t₀..(ℓ : ℝ),
      Papers.arxiv_2005_04715.sat 1 (u.1 (intervalClamp ℓ τ)) = (ℓ : ℝ) - t₀ := by
    have hcongr : ∀ τ ∈ Set.uIcc t₀ (ℓ : ℝ),
        Papers.arxiv_2005_04715.sat 1 (u.1 (intervalClamp ℓ τ)) = 1 := by
      intro τ hτ
      rw [Set.uIcc_of_le ht₀_mem.2, Set.mem_Icc] at hτ
      have hclamp : intervalClamp ℓ τ = ⟨τ, le_trans ht₀_mem.1 hτ.1, hτ.2⟩ :=
        intervalClamp_of_mem ⟨le_trans ht₀_mem.1 hτ.1, hτ.2⟩
      rw [hclamp, hu_ge hτ.1, sat_eq_self ⟨by norm_num, by norm_num⟩]
    rw [integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [hI1, hI2, zero_add]

private lemma circle_exp_mul_pi_div_two_re (θ : ℝ) :
    ((_root_.Circle.exp θ * _root_.Circle.exp (Real.pi / 2) : _root_.Circle) : ℂ).re =
      -Real.sin θ := by
  rw [← _root_.Circle.exp_add, _root_.Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Real.cos_add_pi_div_two]

/-- Non-inertiality of the undelayed open-loop chain: with unit circle reflectance
`m z = 2 + Re(z)`, pixel direction `exp (π / 2)`, unit actuator saturation `b = 1`, unit contrast
threshold `C = 1`, and unit regulator gains, `openLoopRobot` fails $\varepsilon$-inertiality for
every $\varepsilon > 0$. Hence composition with `delayMachine (eventSheaf ℝ) ε` before taking the
closed-loop trace is strictly necessary. -/
theorem openLoopRobot_not_isInertial :
    let dir : Fin 1 → _root_.Circle := fun _ ↦ _root_.Circle.exp (Real.pi / 2)
    let m : _root_.Circle → ℝ := fun z ↦ 2 + (z : ℂ).re
    have hm_lip : IsLipschitzFun m := (isLipschitzFun_iff _).mpr
      ⟨1, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
        change dist (2 + (z₁ : ℂ).re) (2 + (z₂ : ℂ).re) ≤
          ((1 : ℝ≥0) : ℝ) * dist (z₁ : ℂ) (z₂ : ℂ)
        rw [NNReal.coe_one, one_mul, Real.dist_eq, add_sub_add_left_eq_sub, dist_eq_norm,
          ← Complex.sub_re]
        exact Complex.abs_re_le_norm _⟩
    have hm_pos : ∀ z : _root_.Circle, 0 < m z := fun z ↦ by
      have hre : |(z : ℂ).re| ≤ 1 := by
        simpa [_root_.Circle.norm_coe] using Complex.abs_re_le_norm (z : ℂ)
      linarith [(abs_le.mp hre).1]
    ¬ (openLoopRobot (Fin 1) dir m hm_lip hm_pos 1 zero_le_one 1 zero_lt_one
      (fun _ ↦ 1) 1 zero_lt_one 1 zero_lt_one).IsInertial := by
  intro dir m hm_lip hm_pos hInert
  rw [Machine.isInertial_iff, isInertialMorph_iff] at hInert
  obtain ⟨ε, hε, hinert⟩ := hInert
  rw [isEpsInertialMorph_def] at hinert
  obtain ⟨pBar, hpBar⟩ := hinert
  let δ : ℝ := min ((ε : ℝ) / 2) (1 / 2)
  have hε_pos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (by norm_num)
  have hδ_lt : δ < (ε : ℝ) := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  let t₀ : ℝ := (ε : ℝ) - δ
  have ht₀_pos : 0 < t₀ := sub_pos.mpr hδ_lt
  have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) (ε : ℝ) := ⟨ht₀_pos.le, by linarith⟩
  have ht₀_mem' : t₀ ∈ Set.Icc (0 : ℝ) ((0 + ε : ℝ≥0) : ℝ) :=
    ⟨ht₀_pos.le, by simpa [zero_add] using ht₀_mem.2⟩
  let e₁ : EventStream ℝ (0 + ε) := EventStream.empty ℝ (0 + ε)
  let e₂ : EventStream ℝ (0 + ε) := EventStream.singleton t₀ ht₀_mem' 1
  have hsin_pos : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ_pos (lt_of_le_of_lt hδ_half (by linarith [Real.two_le_pi]))
  have hsin_le : Real.sin δ ≤ 1 / 2 := by
    have := Real.sin_le hδ_pos.le
    linarith [hδ_half]
  have hy_pos : 0 < 2 - Real.sin δ := by linarith
  have hy_lt : 2 - Real.sin δ < 2 := by linarith
  have hlog_lt : Real.log (2 - Real.sin δ) < Real.log 2 := Real.log_lt_log hy_pos hy_lt
  have hlog_ge : 0 ≤ Real.log (2 - Real.sin δ) := Real.log_nonneg (by linarith)
  have hlog2_lt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  let Δ : ℝ := (Real.log 2 - Real.log (2 - Real.sin δ)) / 2
  have hΔ_pos : 0 < Δ := half_pos (sub_pos.mpr hlog_lt)
  have hΔ_lt : Δ < 1 / 2 := by dsimp [Δ]; linarith
  let a₀ : ℝ := Real.log 2 + 1 - Δ
  let mkSec : ZohSection ℝ (0 + ε) →
      (openLoopRobot (Fin 1) dir m hm_lip hm_pos 1 zero_le_one 1 zero_lt_one
        (fun _ ↦ 1) 1 zero_lt_one 1 zero_lt_one).apex.obj.obj
        (op (IntervalCat.mk (0 + ε))) := fun zoh ↦
    let u : MeasurableStream ℝ (0 + ε) :=
      measurableReconstructor.fout.hom.app (op (IntervalCat.mk (0 + ε))) zoh
    let sat : SatBodySection (0 + ε) := ⟨0, u⟩
    let db : (bodyDynamics 1 zero_le_one).apex.obj.obj (op (IntervalCat.mk (0 + ε))) :=
      ⟨(zoh, sat), rfl⟩
    let θ : LipschitzStream ℝ (0 + ε) :=
      (bodyDynamics 1 zero_le_one).fout.hom.app (op (IntervalCat.mk (0 + ε))) db
    let dobs : (observedScene (Fin 1) dir m hm_lip hm_pos).apex.obj.obj
        (op (IntervalCat.mk (0 + ε))) := ⟨(θ, fun _ ↦ θ), rfl⟩
    let dbo : ((bodyDynamics 1 zero_le_one).comp
        (observedScene (Fin 1) dir m hm_lip hm_pos)).apex.obj.obj
        (op (IntervalCat.mk (0 + ε))) := ⟨(db, dobs), rfl⟩
    let I : ∀ _ : Fin 1, PosLipschitzStream (0 + ε) :=
      (observedScene (Fin 1) dir m hm_lip hm_pos).fout.hom.app (op (IntervalCat.mk (0 + ε))) dobs
    let dcam : (eventCamera (Fin 1) 1 zero_lt_one).apex.obj.obj (op (IntervalCat.mk (0 + ε))) :=
      fun s ↦ mkPixelSection 1 zero_lt_one (I s) a₀ (a₀, .neg)
    let ev : EventStream (IndexedEventProd (Fin 1) Polarity) (0 + ε) :=
      (eventCamera (Fin 1) 1 zero_lt_one).fout.hom.app (op (IntervalCat.mk (0 + ε))) dcam
    let dreg : RegulatorSection (Fin 1) Polarity (0 + ε) := ⟨(0, 0), ev⟩
    let dch : ((eventCamera (Fin 1) 1 zero_lt_one).comp
        (headingRegulator (Fin 1) Polarity (fun s ↦ (fun _ : _root_.Circle ↦ (1 : ℝ)) (dir s))
          1 zero_lt_one 1 zero_lt_one)).apex.obj.obj (op (IntervalCat.mk (0 + ε))) :=
      ⟨(dcam, dreg), rfl⟩
    have hbo_ch : ((bodyDynamics 1 zero_le_one).comp
          (observedScene (Fin 1) dir m hm_lip hm_pos)).fout.hom.app
          (op (IntervalCat.mk (0 + ε))) dbo =
        ((eventCamera (Fin 1) 1 zero_lt_one).comp
          (headingRegulator (Fin 1) Polarity (fun s ↦ (fun _ : _root_.Circle ↦ (1 : ℝ)) (dir s))
            1 zero_lt_one 1 zero_lt_one)).fin.hom.app (op (IntervalCat.mk (0 + ε))) dch := by
      funext s
      change I s = (pixelMachine 1 zero_lt_one).fin.hom.app _ (dcam s)
      rw [pixelMachine_fin_app, mkPixelSection_input]
    ⟨(dbo, dch), hbo_ch⟩
  let zoh₁ : ZohSection ℝ (0 + ε) := ⟨0, e₁⟩
  let zoh₂ : ZohSection ℝ (0 + ε) := ⟨0, e₂⟩
  let d₁ : (openLoopRobot (Fin 1) dir m hm_lip hm_pos 1 zero_le_one 1 zero_lt_one
      (fun _ ↦ 1) 1 zero_lt_one 1 zero_lt_one).apex.obj.obj (op (IntervalCat.mk (0 + ε))) :=
    mkSec zoh₁
  let d₂ : (openLoopRobot (Fin 1) dir m hm_lip hm_pos 1 zero_le_one 1 zero_lt_one
      (fun _ ↦ 1) 1 zero_lt_one 1 zero_lt_one).apex.obj.obj (op (IntervalCat.mk (0 + ε))) :=
    mkSec zoh₂
  have hzoh_restr : (zohPresheaf ℝ).map (IntervalHom.leftIncl 0 ε).op zoh₁ =
      (zohPresheaf ℝ).map (IntervalHom.leftIncl 0 ε).op zoh₂ := by
    change zohRestrict (IntervalHom.phase (IntervalHom.leftIncl 0 ε))
        (IntervalHom.le (IntervalHom.leftIncl 0 ε)) zoh₁ =
      zohRestrict (IntervalHom.phase (IntervalHom.leftIncl 0 ε))
        (IntervalHom.le (IntervalHom.leftIncl 0 ε)) zoh₂
    apply ZohSection.ext
    · rw [zohRestrict_init, zohRestrict_init, IntervalHom.leftIncl_phase, NNReal.coe_zero,
        zohLastBefore_of_le_zero _ _ le_rfl, zohLastBefore_of_le_zero _ _ le_rfl]
    · rw [zohRestrict_input, zohRestrict_input]
      change e₁.restrict 0 (by simp) = e₂.restrict 0 (by simp)
      have h1 : e₁.restrict (ℓ' := 0) 0 (by simp) = EventStream.empty ℝ 0 :=
        EventStream.restrict_empty 0 (by simp)
      have h2 : e₂.restrict (ℓ' := 0) 0 (by simp) = EventStream.empty ℝ 0 := by
        rw [EventStream.eq_empty_iff]; ext t
        simp only [EventStream.mem_restrict_timestamps, NNReal.coe_zero, add_zero,
          Finset.notMem_empty, iff_false, not_and]
        intro htIcc hm
        have ht : t ∈ (EventStream.singleton (ℓ := 0 + ε) t₀ ht₀_mem' (1 : ℝ)).timestamps := hm
        rw [EventStream.mem_singleton_timestamps] at ht; linarith [htIcc.2]
      exact h1.trans h2.symm
  have hmap_eq : (openLoopRobot (Fin 1) dir m hm_lip hm_pos 1 zero_le_one 1 zero_lt_one
        (fun _ ↦ 1) 1 zero_lt_one 1 zero_lt_one).apex.obj.map
        (IntervalHom.leftIncl 0 ε).op d₁ =
      (openLoopRobot (Fin 1) dir m hm_lip hm_pos 1 zero_le_one 1 zero_lt_one
        (fun _ ↦ 1) 1 zero_lt_one 1 zero_lt_one).apex.obj.map
        (IntervalHom.leftIncl 0 ε).op d₂ := by
    have hsat_restr : (satBodySheaf 1 zero_le_one).obj.map (IntervalHom.leftIncl 0 ε).op
          d₁.1.1.1.1.1.2 =
        (satBodySheaf 1 zero_le_one).obj.map (IntervalHom.leftIncl 0 ε).op
          d₂.1.1.1.1.1.2 := by
      let sb₁ : SatBodySection (0 + ε) := d₁.1.1.1.1.1.2
      let sb₂ : SatBodySection (0 + ε) := d₂.1.1.1.1.1.2
      change (satBodyPresheaf 1 zero_le_one).map (IntervalHom.leftIncl 0 ε).op sb₁ =
        (satBodyPresheaf 1 zero_le_one).map (IntervalHom.leftIncl 0 ε).op sb₂
      apply SatBodySection.ext
      · rw [satBodyPresheaf_map_init, satBodyPresheaf_map_init,
          show ((IntervalHom.leftIncl 0 ε).op.unop.phase : ℝ) = 0 from rfl]
        simp only [intervalIntegral.integral_same, add_zero]
        rfl
      · rw [satBodyPresheaf_map_input, satBodyPresheaf_map_input]
        let z₁' : measurableReconstructor.apex.obj.obj (op (IntervalCat.mk (0 + ε))) := zoh₁
        let z₂' : measurableReconstructor.apex.obj.obj (op (IntervalCat.mk (0 + ε))) := zoh₂
        have hlink₁ : sb₁.input = measurableReconstructor.fout.hom.app
            (op (IntervalCat.mk (0 + ε))) z₁' := d₁.1.1.1.1.2.symm
        have hlink₂ : sb₂.input = measurableReconstructor.fout.hom.app
            (op (IntervalCat.mk (0 + ε))) z₂' := d₂.1.1.1.1.2.symm
        rw [hlink₁, hlink₂]
        have hn1 := ConcreteCategory.congr_hom
          (measurableReconstructor.fout.hom.naturality (IntervalHom.leftIncl 0 ε).op).symm z₁'
        have hn2 := ConcreteCategory.congr_hom
          (measurableReconstructor.fout.hom.naturality (IntervalHom.leftIncl 0 ε).op).symm z₂'
        dsimp at hn1 hn2 ⊢
        change (measurableStreamSheaf ℝ).obj.map (IntervalHom.leftIncl 0 ε).op
            (measurableReconstructor.fout.hom.app (op (IntervalCat.mk (0 + ε))) z₁') =
          (measurableStreamSheaf ℝ).obj.map (IntervalHom.leftIncl 0 ε).op
            (measurableReconstructor.fout.hom.app (op (IntervalCat.mk (0 + ε))) z₂')
        rw [hn1, hn2]
        exact congrArg (measurableReconstructor.fout.hom.app (op (IntervalCat.mk 0))) hzoh_restr
    have hdb_restr : (bodyDynamics 1 zero_le_one).apex.obj.map (IntervalHom.leftIncl 0 ε).op
          d₁.1.1.1.1 =
        (bodyDynamics 1 zero_le_one).apex.obj.map (IntervalHom.leftIncl 0 ε).op d₂.1.1.1.1 :=
      Subtype.ext (_root_.Prod.ext hzoh_restr hsat_restr)
    have hθ_restr : (lipschitzSheaf ℝ).obj.map (IntervalHom.leftIncl 0 ε).op
          ((bodyDynamics 1 zero_le_one).fout.hom.app _ d₁.1.1.1.1) =
        (lipschitzSheaf ℝ).obj.map (IntervalHom.leftIncl 0 ε).op
          ((bodyDynamics 1 zero_le_one).fout.hom.app _ d₂.1.1.1.1) := by
      have hn1 := ConcreteCategory.congr_hom
        ((bodyDynamics 1 zero_le_one).fout.hom.naturality (IntervalHom.leftIncl 0 ε).op).symm
        d₁.1.1.1.1
      have hn2 := ConcreteCategory.congr_hom
        ((bodyDynamics 1 zero_le_one).fout.hom.naturality (IntervalHom.leftIncl 0 ε).op).symm
        d₂.1.1.1.1
      dsimp at hn1 hn2; rw [hn1, hn2, hdb_restr]
    have hdobs_restr : (observedScene (Fin 1) dir m hm_lip hm_pos).apex.obj.map
          (IntervalHom.leftIncl 0 ε).op d₁.1.1.1.2 =
        (observedScene (Fin 1) dir m hm_lip hm_pos).apex.obj.map
          (IntervalHom.leftIncl 0 ε).op d₂.1.1.1.2 :=
      Subtype.ext (_root_.Prod.ext hθ_restr (funext fun _ ↦ hθ_restr))
    have hI_restr : (IntSheaf.piSheaf (fun _ : Fin 1 ↦ posLipschitzSheaf)).obj.map
          (IntervalHom.leftIncl 0 ε).op
          ((observedScene (Fin 1) dir m hm_lip hm_pos).fout.hom.app _ d₁.1.1.1.2) =
        (IntSheaf.piSheaf (fun _ : Fin 1 ↦ posLipschitzSheaf)).obj.map
          (IntervalHom.leftIncl 0 ε).op
          ((observedScene (Fin 1) dir m hm_lip hm_pos).fout.hom.app _ d₂.1.1.1.2) := by
      have hn1 := ConcreteCategory.congr_hom
        ((observedScene (Fin 1) dir m hm_lip hm_pos).fout.hom.naturality
          (IntervalHom.leftIncl 0 ε).op).symm d₁.1.1.1.2
      have hn2 := ConcreteCategory.congr_hom
        ((observedScene (Fin 1) dir m hm_lip hm_pos).fout.hom.naturality
          (IntervalHom.leftIncl 0 ε).op).symm d₂.1.1.1.2
      dsimp at hn1 hn2; rw [hn1, hn2, hdobs_restr]
    have hdcam_restr : (eventCamera (Fin 1) 1 zero_lt_one).apex.obj.map
          (IntervalHom.leftIncl 0 ε).op d₁.1.2.1.1 =
        (eventCamera (Fin 1) 1 zero_lt_one).apex.obj.map
          (IntervalHom.leftIncl 0 ε).op d₂.1.2.1.1 := by
      funext s
      let pl₁ : posLipschitzSheaf.obj.obj (op (IntervalCat.mk (0 + ε))) :=
        (d₁.1.2.1.1 s).1.1.1.1
      let pl₂ : posLipschitzSheaf.obj.obj (op (IntervalCat.mk (0 + ε))) :=
        (d₂.1.2.1.1 s).1.1.1.1
      let lc₁ : LevelCrossingSection ℝ (0 + ε) := (d₁.1.2.1.1 s).1.1.1.2
      let lc₂ : LevelCrossingSection ℝ (0 + ε) := (d₂.1.2.1.1 s).1.1.1.2
      have hIs : posLipschitzSheaf.obj.map (IntervalHom.leftIncl 0 ε).op
            ((observedScene (Fin 1) dir m hm_lip hm_pos).fout.hom.app _ d₁.1.1.1.2 s) =
          posLipschitzSheaf.obj.map (IntervalHom.leftIncl 0 ε).op
            ((observedScene (Fin 1) dir m hm_lip hm_pos).fout.hom.app _ d₂.1.1.1.2 s) :=
        congrFun hI_restr s
      have hI_eq₁ : pl₁ =
          (observedScene (Fin 1) dir m hm_lip hm_pos).fout.hom.app _ d₁.1.1.1.2 s :=
        (congrFun d₁.2 s).symm
      have hI_eq₂ : pl₂ =
          (observedScene (Fin 1) dir m hm_lip hm_pos).fout.hom.app _ d₂.1.1.1.2 s :=
        (congrFun d₂.2 s).symm
      have hI_pix : posLipschitzSheaf.obj.map (IntervalHom.leftIncl 0 ε).op pl₁ =
          posLipschitzSheaf.obj.map (IntervalHom.leftIncl 0 ε).op pl₂ := by
        rw [hI_eq₁, hI_eq₂]; exact hIs
      have hLs : (levelCrossingSampler 1 zero_lt_one ℝ).apex.obj.map
            (IntervalHom.leftIncl 0 ε).op lc₁ =
          (levelCrossingSampler 1 zero_lt_one ℝ).apex.obj.map
            (IntervalHom.leftIncl 0 ε).op lc₂ := by
        change (levelCrossingPresheaf 1 zero_lt_one ℝ).map (IntervalHom.leftIncl 0 ε).op lc₁ =
          (levelCrossingPresheaf 1 zero_lt_one ℝ).map (IntervalHom.leftIncl 0 ε).op lc₂
        apply LevelCrossingSection.ext
        · change (levelCrossingRestrict 1 zero_lt_one
              (IntervalHom.phase (IntervalHom.leftIncl 0 ε))
              (IntervalHom.le (IntervalHom.leftIncl 0 ε)) lc₁).stream =
            (levelCrossingRestrict 1 zero_lt_one
              (IntervalHom.phase (IntervalHom.leftIncl 0 ε))
              (IntervalHom.le (IntervalHom.leftIncl 0 ε)) lc₂).stream
          rw [levelCrossingRestrict_stream, levelCrossingRestrict_stream]
          change (lipschitzSheaf ℝ).obj.map (IntervalHom.leftIncl 0 ε).op lc₁.stream =
            (lipschitzSheaf ℝ).obj.map (IntervalHom.leftIncl 0 ε).op lc₂.stream
          have hlog₁ : lc₁.stream = posLipschitzLog.hom.app (op (IntervalCat.mk (0 + ε))) pl₁ :=
            (d₁.1.2.1.1 s).1.1.2.symm
          have hlog₂ : lc₂.stream = posLipschitzLog.hom.app (op (IntervalCat.mk (0 + ε))) pl₂ :=
            (d₂.1.2.1.1 s).1.1.2.symm
          rw [hlog₁, hlog₂]
          have hn1 := ConcreteCategory.congr_hom
            (posLipschitzLog.hom.naturality (IntervalHom.leftIncl 0 ε).op).symm pl₁
          have hn2 := ConcreteCategory.congr_hom
            (posLipschitzLog.hom.naturality (IntervalHom.leftIncl 0 ε).op).symm pl₂
          dsimp at hn1 hn2 ⊢; rw [hn1, hn2, hI_pix]
        · change (levelCrossingRestrict 1 zero_lt_one
              (IntervalHom.phase (IntervalHom.leftIncl 0 ε))
              (IntervalHom.le (IntervalHom.leftIncl 0 ε)) lc₁).ref =
            (levelCrossingRestrict 1 zero_lt_one
              (IntervalHom.phase (IntervalHom.leftIncl 0 ε))
              (IntervalHom.le (IntervalHom.leftIncl 0 ε)) lc₂).ref
          rw [levelCrossingRestrict_ref, levelCrossingRestrict_ref, IntervalHom.leftIncl_phase,
            NNReal.coe_zero, levelCrossingLastRef_of_le_zero _ _ _ _ le_rfl,
            levelCrossingLastRef_of_le_zero _ _ _ _ le_rfl]
          exact (mkPixelSection_samplerRef 1 zero_lt_one _ a₀ (a₀, .neg)).trans
            (mkPixelSection_samplerRef 1 zero_lt_one _ a₀ (a₀, .neg)).symm
      have hds_restr : (pixelPolarityMachine 1).apex.obj.map (IntervalHom.leftIncl 0 ε).op
            (d₁.1.2.1.1 s).1.2 =
          (pixelPolarityMachine 1).apex.obj.map (IntervalHom.leftIncl 0 ε).op
            (d₂.1.2.1.1 s).1.2 := by
        let ds₁ : DdsSection ℝ (ℝ × Polarity) (0 + ε) := (d₁.1.2.1.1 s).1.2
        let ds₂ : DdsSection ℝ (ℝ × Polarity) (0 + ε) := (d₂.1.2.1.1 s).1.2
        change (ddsPresheaf (pixelPolarityDds 1)).map (IntervalHom.leftIncl 0 ε).op ds₁ =
          (ddsPresheaf (pixelPolarityDds 1)).map (IntervalHom.leftIncl 0 ε).op ds₂
        apply DdsSection.ext
        · rw [ddsPresheaf_map_apply, ddsPresheaf_map_apply, ddsRestrict_init, ddsRestrict_init,
            show ((IntervalHom.leftIncl 0 ε).op.unop.phase : ℝ) = 0 from rfl,
            ddsRunState_zero, ddsRunState_zero]
          exact (mkPixelSection_ddsInit 1 zero_lt_one _ a₀ (a₀, .neg)).trans
            (mkPixelSection_ddsInit 1 zero_lt_one _ a₀ (a₀, .neg)).symm
        · rw [ddsPresheaf_map_apply, ddsPresheaf_map_apply, ddsRestrict_input, ddsRestrict_input,
            ← eventPresheaf_map_apply, ← eventPresheaf_map_apply]
          let lc₁' : (levelCrossingSampler 1 zero_lt_one ℝ).apex.obj.obj
              (op (IntervalCat.mk (0 + ε))) := lc₁
          let lc₂' : (levelCrossingSampler 1 zero_lt_one ℝ).apex.obj.obj
              (op (IntervalCat.mk (0 + ε))) := lc₂
          have hlink₁ : ds₁.input = (levelCrossingSampler 1 zero_lt_one ℝ).fout.hom.app
              (op (IntervalCat.mk (0 + ε))) lc₁' := (d₁.1.2.1.1 s).2.symm
          have hlink₂ : ds₂.input = (levelCrossingSampler 1 zero_lt_one ℝ).fout.hom.app
              (op (IntervalCat.mk (0 + ε))) lc₂' := (d₂.1.2.1.1 s).2.symm
          rw [hlink₁, hlink₂]
          have hn1 := ConcreteCategory.congr_hom
            ((levelCrossingSampler 1 zero_lt_one ℝ).fout.hom.naturality
              (IntervalHom.leftIncl 0 ε).op).symm lc₁'
          have hn2 := ConcreteCategory.congr_hom
            ((levelCrossingSampler 1 zero_lt_one ℝ).fout.hom.naturality
              (IntervalHom.leftIncl 0 ε).op).symm lc₂'
          dsimp at hn1 hn2 ⊢
          change (eventSheaf ℝ).obj.map (IntervalHom.leftIncl 0 ε).op
              ((levelCrossingSampler 1 zero_lt_one ℝ).fout.hom.app
                (op (IntervalCat.mk (0 + ε))) lc₁') =
            (eventSheaf ℝ).obj.map (IntervalHom.leftIncl 0 ε).op
              ((levelCrossingSampler 1 zero_lt_one ℝ).fout.hom.app
                (op (IntervalCat.mk (0 + ε))) lc₂')
          rw [hn1, hn2]
          exact congrArg ((levelCrossingSampler 1 zero_lt_one ℝ).fout.hom.app
            (op (IntervalCat.mk 0))) hLs
      exact Subtype.ext (_root_.Prod.ext (Subtype.ext (_root_.Prod.ext hI_pix hLs)) hds_restr)
    have hdreg_restr : (headingRegulator (Fin 1) Polarity
            (fun s ↦ (fun _ : _root_.Circle ↦ (1 : ℝ)) (dir s))
            1 zero_lt_one 1 zero_lt_one).apex.obj.map
          (IntervalHom.leftIncl 0 ε).op d₁.1.2.1.2 =
        (headingRegulator (Fin 1) Polarity
            (fun s ↦ (fun _ : _root_.Circle ↦ (1 : ℝ)) (dir s))
            1 zero_lt_one 1 zero_lt_one).apex.obj.map
          (IntervalHom.leftIncl 0 ε).op d₂.1.2.1.2 := by
      let dr₁ : RegulatorSection (Fin 1) Polarity (0 + ε) := d₁.1.2.1.2
      let dr₂ : RegulatorSection (Fin 1) Polarity (0 + ε) := d₂.1.2.1.2
      change (regulatorPresheaf (Fin 1) Polarity
            (fun s ↦ (fun _ : _root_.Circle ↦ (1 : ℝ)) (dir s))
            1 zero_lt_one 1 zero_lt_one).map
          (IntervalHom.leftIncl 0 ε).op dr₁ =
        (regulatorPresheaf (Fin 1) Polarity
            (fun s ↦ (fun _ : _root_.Circle ↦ (1 : ℝ)) (dir s))
            1 zero_lt_one 1 zero_lt_one).map
          (IntervalHom.leftIncl 0 ε).op dr₂
      apply RegulatorSection.ext
      · rw [regulatorPresheaf_map_apply, regulatorPresheaf_map_apply, regulatorRestrict_init,
          regulatorRestrict_init,
          show ((IntervalHom.leftIncl 0 ε).op.unop.phase : ℝ) = 0 from rfl,
          regulatorRunState_zero, regulatorRunState_zero]
      · rw [regulatorPresheaf_map_apply, regulatorPresheaf_map_apply, regulatorRestrict_input,
          regulatorRestrict_input, ← eventPresheaf_map_apply, ← eventPresheaf_map_apply]
        have hlink₁ : dr₁.input = (eventCamera (Fin 1) 1 zero_lt_one).fout.hom.app
            (op (IntervalCat.mk (0 + ε))) d₁.1.2.1.1 := d₁.1.2.2.symm
        have hlink₂ : dr₂.input = (eventCamera (Fin 1) 1 zero_lt_one).fout.hom.app
            (op (IntervalCat.mk (0 + ε))) d₂.1.2.1.1 := d₂.1.2.2.symm
        rw [hlink₁, hlink₂]
        have hn1 := ConcreteCategory.congr_hom
          ((eventCamera (Fin 1) 1 zero_lt_one).fout.hom.naturality
            (IntervalHom.leftIncl 0 ε).op).symm d₁.1.2.1.1
        have hn2 := ConcreteCategory.congr_hom
          ((eventCamera (Fin 1) 1 zero_lt_one).fout.hom.naturality
            (IntervalHom.leftIncl 0 ε).op).symm d₂.1.2.1.1
        dsimp at hn1 hn2 ⊢
        change (eventSheaf (IndexedEventProd (Fin 1) Polarity)).obj.map
            (IntervalHom.leftIncl 0 ε).op ((eventCamera (Fin 1) 1 zero_lt_one).fout.hom.app
              (op (IntervalCat.mk (0 + ε))) d₁.1.2.1.1) =
          (eventSheaf (IndexedEventProd (Fin 1) Polarity)).obj.map
            (IntervalHom.leftIncl 0 ε).op ((eventCamera (Fin 1) 1 zero_lt_one).fout.hom.app
              (op (IntervalCat.mk (0 + ε))) d₂.1.2.1.1)
        rw [hn1, hn2, hdcam_restr]
    exact Subtype.ext (_root_.Prod.ext
      (Subtype.ext (_root_.Prod.ext hdb_restr hdobs_restr))
      (Subtype.ext (_root_.Prod.ext hdcam_restr hdreg_restr)))
  have hout := IsEpsInertialMorph.app_add_eq_of_le hpBar (ℓ := 0) (δ := ε) le_rfl d₁
  have hout' := IsEpsInertialMorph.app_add_eq_of_le hpBar (ℓ := 0) (δ := ε) le_rfl d₂
  rw [hmap_eq] at hout
  have hfout_eq : (openLoopRobot (Fin 1) dir m hm_lip hm_pos 1 zero_le_one 1 zero_lt_one
        (fun _ ↦ 1) 1 zero_lt_one 1 zero_lt_one).fout.hom.app
        (op (IntervalCat.mk (0 + ε))) d₁ =
      (openLoopRobot (Fin 1) dir m hm_lip hm_pos 1 zero_le_one 1 zero_lt_one
        (fun _ ↦ 1) 1 zero_lt_one 1 zero_lt_one).fout.hom.app
        (op (IntervalCat.mk (0 + ε))) d₂ :=
    hout.trans hout'.symm
  have hts_eq : ((openLoopRobot (Fin 1) dir m hm_lip hm_pos 1 zero_le_one 1 zero_lt_one
        (fun _ ↦ 1) 1 zero_lt_one 1 zero_lt_one).fout.hom.app
        (op (IntervalCat.mk (0 + ε))) d₁).timestamps =
      ((openLoopRobot (Fin 1) dir m hm_lip hm_pos 1 zero_le_one 1 zero_lt_one
        (fun _ ↦ 1) 1 zero_lt_one 1 zero_lt_one).fout.hom.app
        (op (IntervalCat.mk (0 + ε))) d₂).timestamps :=
    congrArg EventStream.timestamps hfout_eq
  let I₁ : PosLipschitzStream (0 + ε) :=
    (observedScene (Fin 1) dir m hm_lip hm_pos).fout.hom.app (op (IntervalCat.mk (0 + ε)))
      d₁.1.1.1.2 0
  let I₂ : PosLipschitzStream (0 + ε) :=
    (observedScene (Fin 1) dir m hm_lip hm_pos).fout.hom.app (op (IntervalCat.mk (0 + ε)))
      d₂.1.1.1.2 0
  let L₁ : LipschitzStream ℝ (0 + ε) := posLipschitzLog.hom.app (op (IntervalCat.mk (0 + ε))) I₁
  let L₂ : LipschitzStream ℝ (0 + ε) := posLipschitzLog.hom.app (op (IntervalCat.mk (0 + ε))) I₂
  have hL₁_eq : ∀ t : IntervalSubtype (0 + ε), L₁.1 t = Real.log 2 := fun t ↦ by
    dsimp [L₁]; rw [posLipschitzLog_app_apply]; dsimp [I₁]; rw [observedScene_fout_app_apply]
    have hobs₁ : (bodyDynamics 1 zero_le_one).fout.hom.app (op (IntervalCat.mk (0 + ε)))
        d₁.1.1.1.1 = d₁.1.1.1.2.1.1 := d₁.1.1.2
    rw [← hobs₁, bodyDynamics_fout_apply]
    have hθ : d₁.1.1.1.1.1.2.traj 1 t = 0 := satBody_traj_const_zero (0 + ε) t
    rw [hθ, _root_.Circle.exp_zero, one_mul]
    simp only [m, dir, _root_.Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two,
      add_zero]
  have hL₂_end : L₂.1 (intervalEnd (0 + ε)) = Real.log (2 - Real.sin δ) := by
    dsimp [L₂]; rw [posLipschitzLog_app_apply]; dsimp [I₂]; rw [observedScene_fout_app_apply]
    have hobs₂ : (bodyDynamics 1 zero_le_one).fout.hom.app (op (IntervalCat.mk (0 + ε)))
        d₂.1.1.1.1 = d₂.1.1.1.2.1.1 := d₂.1.1.2
    rw [← hobs₂, bodyDynamics_fout_apply]
    have hθ : d₂.1.1.1.1.1.2.traj 1 (intervalEnd (0 + ε)) = δ :=
      (satBody_traj_step_end (ℓ := 0 + ε) t₀ ht₀_mem').trans (by dsimp [t₀]; ring)
    rw [hθ]; simp only [m, dir, circle_exp_mul_pi_div_two_re]; ring_nf
  have hts₁_empty : ((openLoopRobot (Fin 1) dir m hm_lip hm_pos 1 zero_le_one 1 zero_lt_one
        (fun _ ↦ 1) 1 zero_lt_one 1 zero_lt_one).fout.hom.app
        (op (IntervalCat.mk (0 + ε))) d₁).timestamps = ∅ := by
    have hcr₁ : (eventCamera (Fin 1) 1 zero_lt_one).fout.hom.app (op (IntervalCat.mk (0 + ε)))
        d₁.1.2.1.1 = d₁.1.2.1.2.input := d₁.1.2.2
    rw [openLoopRobot_fout_app, regulatorOutputStream_timestamps, ← hcr₁]
    let dcam₁ : ∀ _ : Fin 1, (pixelMachine 1 zero_lt_one).apex.obj.obj
        (op (IntervalCat.mk (0 + ε))) := d₁.1.2.1.1
    let fpx₁ : ∀ _ : Fin 1, EventStream Polarity (0 + ε) := fun s ↦
      (pixelMachine 1 zero_lt_one).fout.hom.app (op (IntervalCat.mk (0 + ε))) (dcam₁ s)
    have hev₁ : (eventCamera (Fin 1) 1 zero_lt_one).fout.hom.app (op (IntervalCat.mk (0 + ε)))
        d₁.1.2.1.1 = EventStream.mergePi fpx₁ :=
      eventPiIsoIndexed_hom_app (Fin 1) Polarity (op (IntervalCat.mk (0 + ε))) fpx₁
    rw [hev₁]
    ext t
    simp only [EventStream.mem_mergePi_timestamps, Finset.notMem_empty, iff_false, not_exists]
    intro s hs; fin_cases s
    change t ∈ (fpx₁ 0).timestamps at hs
    have hts_eq₁ : (fpx₁ 0).timestamps = (levelCrossingEvent 1 zero_lt_one L₁ a₀).timestamps :=
      (pixelMachine_fout_app_timestamps 1 zero_lt_one (op (IntervalCat.mk (0 + ε)))
        (dcam₁ 0)).trans
        (congrArg EventStream.timestamps (mkPixelSection_ddsInput 1 zero_lt_one I₁ a₀ (a₀, .neg)))
    rw [hts_eq₁, mem_levelCrossingEvent_timestamps] at hs
    obtain ⟨u, hu, _⟩ := hs
    have hsp := levelCrossingList_spec 1 zero_lt_one L₁ a₀
    rw [isLevelCrossingList_def] at hsp
    rcases hlist : levelCrossingList 1 zero_lt_one L₁ a₀ with _ | ⟨t₁, _⟩
    · rw [hlist] at hu; simp at hu
    · rw [hlist] at hsp
      have hdist : dist (L₁.1 t₁) a₀ < 1 := by
        rw [hL₁_eq t₁, Real.dist_eq]; dsimp [a₀]
        rw [show Real.log 2 - (Real.log 2 + 1 - Δ) = -(1 - Δ) by ring, abs_neg,
          abs_of_nonneg (by linarith)]
        linarith
      linarith [hsp.2.1.1]
  have hts₂_ne : ((openLoopRobot (Fin 1) dir m hm_lip hm_pos 1 zero_le_one 1 zero_lt_one
        (fun _ ↦ 1) 1 zero_lt_one 1 zero_lt_one).fout.hom.app
        (op (IntervalCat.mk (0 + ε))) d₂).timestamps.Nonempty := by
    have hne_list : levelCrossingList 1 zero_lt_one L₂ a₀ ≠ [] := by
      intro hnil
      have hsp := levelCrossingList_spec 1 zero_lt_one L₂ a₀
      rw [isLevelCrossingList_def, hnil] at hsp
      have hlt := hsp.2.1 (intervalEnd (0 + ε))
      rw [hL₂_end, Real.dist_eq] at hlt
      have habs : 1 + Δ ≤ |Real.log (2 - Real.sin δ) - a₀| := by
        dsimp [a₀]
        rw [show Real.log (2 - Real.sin δ) - (Real.log 2 + 1 - Δ) = -(1 + Δ) by ring, abs_neg,
          abs_of_nonneg (by linarith)]
      linarith
    obtain ⟨t₁, rest, hts⟩ := List.exists_cons_of_ne_nil hne_list
    refine ⟨t₁.1, ?_⟩
    have hcr₂ : (eventCamera (Fin 1) 1 zero_lt_one).fout.hom.app (op (IntervalCat.mk (0 + ε)))
        d₂.1.2.1.1 = d₂.1.2.1.2.input := d₂.1.2.2
    rw [openLoopRobot_fout_app, regulatorOutputStream_timestamps, ← hcr₂]
    let dcam₂ : ∀ _ : Fin 1, (pixelMachine 1 zero_lt_one).apex.obj.obj
        (op (IntervalCat.mk (0 + ε))) := d₂.1.2.1.1
    let fpx₂ : ∀ _ : Fin 1, EventStream Polarity (0 + ε) := fun s ↦
      (pixelMachine 1 zero_lt_one).fout.hom.app (op (IntervalCat.mk (0 + ε))) (dcam₂ s)
    have hev₂ : (eventCamera (Fin 1) 1 zero_lt_one).fout.hom.app (op (IntervalCat.mk (0 + ε)))
        d₂.1.2.1.1 = EventStream.mergePi fpx₂ :=
      eventPiIsoIndexed_hom_app (Fin 1) Polarity (op (IntervalCat.mk (0 + ε))) fpx₂
    rw [hev₂, EventStream.mem_mergePi_timestamps]
    refine ⟨0, ?_⟩
    have hts_eq₂ : (fpx₂ 0).timestamps = (levelCrossingEvent 1 zero_lt_one L₂ a₀).timestamps :=
      (pixelMachine_fout_app_timestamps 1 zero_lt_one (op (IntervalCat.mk (0 + ε)))
        (dcam₂ 0)).trans
        (congrArg EventStream.timestamps (mkPixelSection_ddsInput 1 zero_lt_one I₂ a₀ (a₀, .neg)))
    rw [hts_eq₂, mem_levelCrossingEvent_timestamps]
    exact ⟨t₁, by rw [hts]; exact List.mem_cons_self, rfl⟩
  rw [← hts_eq, hts₁_empty] at hts₂_ne
  exact Finset.not_nonempty_empty hts₂_ne

end OpenLoopNotInertial

end Papers.arxiv_2005_04715
