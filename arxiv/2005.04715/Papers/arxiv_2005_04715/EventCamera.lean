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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2005_04715.EventMonoidal
public import Papers.arxiv_2005_04715.EventSystems
public import Papers.arxiv_2005_04715.PositiveLipschitz
public import Papers.arxiv_2005_04715.Samplers

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Event-Camera Pixel and Event Camera Machines

This module formalizes the event generation model, single event-camera pixel $P_C = P_1 \fatsemi
P_2 \fatsemi P_3$, and multi-pixel event camera $\prod_{s \in \mathcal{S}} P_C$ from Sections 4.1
and 4.2.1 of
G. Zardini, D. I. Spivak, A. Censi, and E. Frazzoli, *A Compositional Sheaf-Theoretic Framework for
Event-Based Systems (Extended Version)* (`arXiv:2005.04715v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2005_04715.Polarity`: pixel polarity alphabet $Q = \{-1, +1\}$ with integer and
  real embeddings.
* `Papers.arxiv_2005_04715.pixelLogMachine`,
  `Papers.arxiv_2005_04715.pixelPolarityDds`,
  `Papers.arxiv_2005_04715.pixelPolarityMachine`,
  `Papers.arxiv_2005_04715.pixelMachine`,
  `Papers.arxiv_2005_04715.mkPixelSection`: pixel stages $P_1, P_2, P_3$, composite pixel
  machine $P_C$, totality/determinism, and errata witnesses
  `pixelDds_nnreal_fails_negative_log`, `naivePixelUpd_overlap_and_subthreshold`, and
  `pixelPolarity_moore_vs_mealy_diff`.
* `Papers.arxiv_2005_04715.pixelMachine_event_generation_law`,
  `Papers.arxiv_2005_04715.pixelMachine_exp_crossing_example`,
  `Papers.arxiv_2005_04715.eventCamera_exp_crossing_example`: exact event-generation threshold
  law ($\Delta L = pC$, $|\Delta L| = C$) and concrete exponential brightness crossing witnesses.
* `Papers.arxiv_2005_04715.eventCameraPi`,
  `Papers.arxiv_2005_04715.eventCamera`,
  `Papers.arxiv_2005_04715.eventCameraSubmap`: product event camera over finite pixel sets $S$,
  transported to `IndexedEventProd S Polarity` and `NonemptySubmap S Polarity`.

## Source correspondence

* Section 4.1, Event Generation Model (`chapters/40_examples.tex` lines 23–37; `img/dvsb.png`,
  `img/dvsc.png`): `Polarity`, `pixelMachine_event_generation_law`,
  `pixelMachine_exp_crossing_example`.
* Section 4.2.1, Definitions  and
  (`chapters/40_examples.tex` lines 55–95): `pixelLogMachine`, `pixelPolarityDds`,
  `pixelPolarityMachine`, `pixelMachine`, `mkPixelSection`, `eventCameraPi`, `eventCamera`,
  `eventCameraSubmap`, totality and determinism theorems.

## Formalization Notes

* Event Generation Model (`chapters/40_examples.tex` line 36): prints $|\Delta L(s, t)| = pC$,
  which fails for $p = -1$ ($C > 0$, `eventGeneration_abs_ne_neg_polarity`); the true law is
  $\Delta L(s, t) = pC$ and $|\Delta L(s, t)| = C$ (`pixelMachine_event_generation_law`).
*  (`chapters/40_examples.tex` lines 60–78): (1) $P_1$ outputs $\log(I)$ on
  strictly positive Lipschitz streams (`posLipschitzSheaf`), since `log` fails at $0$
  (`log_nnreal_not_continuous`) and $P_3$ state uses `ℝ × Polarity` rather than `ℝ≥0 × Polarity`
  (`pixelDds_nnreal_fails_negative_log`); (2) the second branch of `f^{upd}` prints `r' - r ≤ C`
  instead of `r' - r ≤ -C` (`naivePixelUpd_overlap_and_subthreshold`); (3) $P_3$ must be Mealy so
  the fired event carries the post-crossing polarity (`pixelPolarity_moore_vs_mealy_diff`).

## Notational conventions

*  (`chapters/40_examples.tex` line 89, `chapters/tikz/40_closed_loop.tex`
  line 14): the source writes the camera input sheaf as
  $\mathsf{LCont}_{\bigodot_{s \in \mathcal{S}} \mathbb{R}_{\ge 0}}$, whereas taking the product
  $\prod_{s \in \mathcal{S}} P_C$ gives the product input sheaf
  $\prod_{s \in \mathcal{S}} \mathsf{LCont}_{>0}$ matching the output of `observedScene`, while the
  event output uses the strong monoidal isomorphism
  $\prod_{s \in \mathcal{S}} \mathrm{Ev}_Q \cong \mathrm{Ev}_{\bigodot_{s \in \mathcal{S}} Q}$.
-/

public section

open scoped NNReal

namespace Papers.arxiv_2005_04715

open CategoryTheory CategoryTheory.Limits Opposite

/-! ### 1. Polarity Carrier -/

section PolarityCarrier

/-- Polarity of an event-camera pixel event, representing $Q = \{-1, +1\}$. -/
inductive Polarity : Type
  /-- Negative (OFF) brightness-change polarity $-1$. -/
  | neg : Polarity
  /-- Positive (ON) brightness-change polarity $+1$. -/
  | pos : Polarity
  deriving DecidableEq, Repr

namespace Polarity

/-- Bijection between `Polarity` and `Bool` (`false ↦ .neg`, `true ↦ .pos`). -/
def equivBool : Polarity ≃ Bool where
  toFun | .neg => false | .pos => true
  invFun | false => .neg | true => .pos
  left_inv q := by cases q <;> rfl
  right_inv b := by cases b <;> rfl

instance instFintype : Fintype Polarity :=
  Fintype.ofEquiv Bool equivBool.symm

/-- Embeds `Polarity` into `ℤ` via `.neg ↦ -1` and `.pos ↦ 1`. -/
def toInt : Polarity → ℤ
  | .neg => -1
  | .pos => 1

lemma toInt_def (q : Polarity) :
    q.toInt = match q with | .neg => -1 | .pos => 1 := by
  cases q <;> rfl

@[simp] lemma toInt_neg : Polarity.neg.toInt = -1 := by rfl
@[simp] lemma toInt_pos : Polarity.pos.toInt = 1 := by rfl

lemma toInt_injective : Function.Injective Polarity.toInt := by
  intro q₁ q₂ h
  cases q₁ <;> cases q₂
  · rfl
  · simp at h
  · simp at h
  · rfl

/-- Embeds `Polarity` into `ℝ` via `.neg ↦ -1` and `.pos ↦ 1`. -/
noncomputable def toReal (q : Polarity) : ℝ := (q.toInt : ℝ)

lemma toReal_def (q : Polarity) : q.toReal = (q.toInt : ℝ) := by rfl

@[simp] lemma toReal_neg : Polarity.neg.toReal = -1 := by simp [toReal]
@[simp] lemma toReal_pos : Polarity.pos.toReal = 1 := by simp [toReal]

lemma toReal_injective : Function.Injective Polarity.toReal := by
  intro q₁ q₂ h
  cases q₁ <;> cases q₂
  · rfl
  · simp at h; linarith
  · simp at h; linarith
  · rfl

/-- Canonical bijection between `Polarity` and `{ q : ℤ // q = -1 ∨ q = 1 }`. -/
def equivIntSubset : Polarity ≃ { q : ℤ // q = -1 ∨ q = 1 } where
  toFun q := ⟨q.toInt, by cases q <;> simp⟩
  invFun z := if z.1 = -1 then .neg else .pos
  left_inv q := by cases q <;> rfl
  right_inv z := by rcases z with ⟨q, rfl | rfl⟩ <;> rfl

lemma equivIntSubset_def :
    equivIntSubset =
      { toFun := fun q ↦ ⟨q.toInt, by cases q <;> simp⟩
        invFun := fun z ↦ if z.1 = -1 then .neg else .pos
        left_inv := fun q ↦ by cases q <;> rfl
        right_inv := fun z ↦ by rcases z with ⟨q, rfl | rfl⟩ <;> rfl } := by rfl

@[simp] lemma equivIntSubset_neg : equivIntSubset .neg = ⟨-1, Or.inl rfl⟩ := by rfl
@[simp] lemma equivIntSubset_pos : equivIntSubset .pos = ⟨1, Or.inr rfl⟩ := by rfl

@[simp] lemma equivIntSubset_symm_neg :
    equivIntSubset.symm ⟨-1, Or.inl rfl⟩ = .neg := by rfl
@[simp] lemma equivIntSubset_symm_pos :
    equivIntSubset.symm ⟨1, Or.inr rfl⟩ = .pos := by rfl

lemma card_eq_two : Fintype.card Polarity = 2 := by
  rw [Fintype.card_congr equivBool, Fintype.card_bool]

end Polarity

end PolarityCarrier

/-! ### 2. Pixel Stage $P_1$: Logarithm on Positive Lipschitz Streams -/

section PixelStageP1

/-- Stage $P_1$ of the event-camera pixel: computes pointwise logarithm
`log ∘ I` on strictly positive Lipschitz light-intensity streams
$\mathsf{LCont}_{>0} \to \mathsf{LCont}_{\mathbb{R}}$. -/
@[expose] noncomputable def pixelLogMachine :
    Machine posLipschitzSheaf (lipschitzSheaf ℝ) where
  apex := posLipschitzSheaf
  fin := 𝟙 posLipschitzSheaf
  fout := posLipschitzLog

lemma pixelLogMachine_def :
    pixelLogMachine = ⟨posLipschitzSheaf, 𝟙 posLipschitzSheaf, posLipschitzLog⟩ := rfl

lemma pixelLogMachine_apex : pixelLogMachine.apex = posLipschitzSheaf := rfl

@[simp] lemma pixelLogMachine_fin : pixelLogMachine.fin = 𝟙 posLipschitzSheaf := rfl

@[simp] lemma pixelLogMachine_fout : pixelLogMachine.fout = posLipschitzLog := rfl

/-- Stage $P_1$ (`pixelLogMachine`) is input-total. -/
theorem pixelLogMachine_isInputTotal : pixelLogMachine.IsInputTotal := by
  rw [Machine.isInputTotal_iff, pixelLogMachine_fin]
  exact isTotalMorph_id posLipschitzSheaf

/-- Stage $P_1$ (`pixelLogMachine`) is input-deterministic. -/
theorem pixelLogMachine_isInputDeterministic : pixelLogMachine.IsInputDeterministic := by
  rw [Machine.isInputDeterministic_iff, pixelLogMachine_fin]
  exact isDeterministicMorph_id posLipschitzSheaf

end PixelStageP1

/-! ### 3. Pixel Stage $P_3$: Polarity DDS, Mealy Machine, and Errata Witnesses -/

section PixelStageP3

/-- The threshold-crossing polarity discrete dynamical system with contrast sensitivity `C`,
storing real log-brightness and polarity `(r, q) : ℝ × Polarity`. -/
noncomputable def pixelPolarityDds (C : ℝ≥0) :
    DiscreteDynamicalSystem ℝ Polarity (ℝ × Polarity) where
  upd x :=
    if (C : ℝ) ≤ x.1 - x.2.1 then (x.1, .pos)
    else if x.1 - x.2.1 ≤ -(C : ℝ) then (x.1, .neg)
    else x.2
  rdt s := s.2

lemma pixelPolarityDds_def (C : ℝ≥0) :
    pixelPolarityDds C =
      { upd := fun x ↦
          if (C : ℝ) ≤ x.1 - x.2.1 then (x.1, .pos)
          else if x.1 - x.2.1 ≤ -(C : ℝ) then (x.1, .neg)
          else x.2
        rdt := fun s ↦ s.2 } := by rfl

@[simp] lemma pixelPolarityDds_rdt (C : ℝ≥0) (r : ℝ) (q : Polarity) :
    (pixelPolarityDds C).rdt (r, q) = q := by rfl

lemma pixelPolarityDds_upd_pos {C : ℝ≥0} {r' r : ℝ} (q : Polarity) (h : (C : ℝ) ≤ r' - r) :
    (pixelPolarityDds C).upd (r', (r, q)) = (r', .pos) := by
  rw [pixelPolarityDds_def]; dsimp only
  exact ite_eq_left_iff.mpr fun hn ↦ (hn h).elim

lemma pixelPolarityDds_upd_neg {C : ℝ≥0} {r' r : ℝ} (q : Polarity)
    (h1 : ¬ ((C : ℝ) ≤ r' - r)) (h2 : r' - r ≤ -(C : ℝ)) :
    (pixelPolarityDds C).upd (r', (r, q)) = (r', .neg) := by
  rw [pixelPolarityDds_def]; dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim, ite_eq_left_iff.mpr fun hn ↦ (hn h2).elim]

lemma pixelPolarityDds_upd_noop {C : ℝ≥0} {r' r : ℝ} (q : Polarity)
    (h1 : ¬ ((C : ℝ) ≤ r' - r)) (h2 : ¬ (r' - r ≤ -(C : ℝ))) :
    (pixelPolarityDds C).upd (r', (r, q)) = (r, q) := by
  rw [pixelPolarityDds_def]; dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim, ite_eq_right_iff.mpr fun h ↦ (h2 h).elim]

/-- Stage $P_3$ of the event-camera pixel: the Mealy event-based system
`ddsMealyMachine (pixelPolarityDds C)` so output polarities reflect each incoming threshold
crossing immediately. -/
@[expose] noncomputable def pixelPolarityMachine (C : ℝ≥0) : EventSystem ℝ Polarity :=
  ddsMealyMachine (pixelPolarityDds C)

lemma pixelPolarityMachine_def (C : ℝ≥0) :
    pixelPolarityMachine C = ddsMealyMachine (pixelPolarityDds C) := rfl

lemma pixelPolarityMachine_apex (C : ℝ≥0) :
    (pixelPolarityMachine C).apex = ddsSheaf (pixelPolarityDds C) := rfl

@[simp] lemma pixelPolarityMachine_fin_app (C : ℝ≥0) (x : IntervalCatᵒᵖ)
    (d : DdsSection ℝ (ℝ × Polarity) x.unop.length) :
    (pixelPolarityMachine C).fin.hom.app x d = d.input := rfl

@[simp] lemma pixelPolarityMachine_fout_app_timestamps (C : ℝ≥0) (x : IntervalCatᵒᵖ)
    (d : DdsSection ℝ (ℝ × Polarity) x.unop.length) :
    ((pixelPolarityMachine C).fout.hom.app x d).timestamps = d.input.timestamps := rfl

lemma pixelPolarityMachine_fout_app_val (C : ℝ≥0) (x : IntervalCatᵒᵖ)
    (d : DdsSection ℝ (ℝ × Polarity) x.unop.length) (t : ℝ)
    (ht : t ∈ ((pixelPolarityMachine C).fout.hom.app x d).timestamps) :
    ((pixelPolarityMachine C).fout.hom.app x d).val t ht =
      ((pixelPolarityDds C).upd
        (d.input.val t ht, ddsRunState (pixelPolarityDds C) d.init d.input t)).2 := by rfl

/-- Stage $P_3$ (`pixelPolarityMachine C`) is input-total. -/
theorem pixelPolarityMachine_isInputTotal (C : ℝ≥0) :
    (pixelPolarityMachine C).IsInputTotal :=
  ddsMealyMachine_isInputTotal (pixelPolarityDds C)

/-- Stage $P_3$ (`pixelPolarityMachine C`) is input-deterministic. -/
theorem pixelPolarityMachine_isInputDeterministic (C : ℝ≥0) :
    (pixelPolarityMachine C).IsInputDeterministic :=
  ddsMealyMachine_isInputDeterministic (pixelPolarityDds C)

/-- Erratum witness for : a positive light-intensity stream `I` with
`0 < I < 1` (specifically `I(t) = exp (-1)`) has strictly negative brightness `Real.log (I(0)) < 0`,
so the DDS state component storing previous brightness cannot have type `ℝ≥0`. -/
theorem pixelDds_nnreal_fails_negative_log :
    ∃ (I : PosLipschitzStream 1),
      (∀ t, 0 < I.1 t ∧ I.1 t < 1) ∧
      Real.log (I.1 (intervalZero 1)) < 0 ∧
      ¬ ∃ r : ℝ≥0, (r : ℝ) = Real.log (I.1 (intervalZero 1)) := by
  let I : PosLipschitzStream 1 := PosLipschitzStream.const (Real.exp (-1)) (Real.exp_pos (-1)) 1
  have hI : ∀ t, I.1 t = Real.exp (-1) := fun t ↦ PosLipschitzStream.const_apply _ _ 1 t
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hlog : Real.log (I.1 (intervalZero 1)) = -1 := by
    rw [hI, Real.log_exp]
  refine ⟨I, fun t ↦ ⟨by rw [hI]; exact Real.exp_pos (-1), by rw [hI]; exact hexp_lt⟩,
    by linarith, ?_⟩
  rintro ⟨r, hr⟩
  linarith [r.coe_nonneg]

/-- Literal piecewise update from  using `r' - r ≤ C` instead of
`r' - r ≤ -C` for polarity `.neg`. -/
noncomputable def naivePixelUpd (C : ℝ) (x : ℝ × (ℝ × Polarity)) : ℝ × Polarity :=
  if C ≤ x.1 - x.2.1 then (x.1, .pos)
  else if x.1 - x.2.1 ≤ C then (x.1, .neg)
  else x.2

lemma naivePixelUpd_def (C : ℝ) (x : ℝ × (ℝ × Polarity)) :
    naivePixelUpd C x =
      if C ≤ x.1 - x.2.1 then (x.1, .pos)
      else if x.1 - x.2.1 ≤ C then (x.1, .neg)
      else x.2 := by rfl

/-- Erratum witness for : for `C > 0`, the literal second branch `r' - r ≤ C`
overlaps with `r' - r ≥ C` at `r' = r + C` and misclassifies zero change `r' = r` as `.neg`,
whereas `pixelPolarityDds ⟨C, hC.le⟩` preserves `(r, q)` at `r' = r` and keeps branches disjoint.
-/
theorem naivePixelUpd_overlap_and_subthreshold {C : ℝ} (hC : 0 < C) (r : ℝ) (q : Polarity) :
    (C ≤ (r + C) - r ∧ (r + C) - r ≤ C) ∧
    (naivePixelUpd C (r, (r, q)) = (r, .neg)) ∧
    ((pixelPolarityDds ⟨C, hC.le⟩).upd (r, (r, q)) = (r, q)) ∧
    (∀ r' : ℝ, C ≤ r' - r → ¬ (r' - r ≤ -C)) := by
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_, fun r' hge hle ↦ by linarith⟩
  · rw [naivePixelUpd_def]; dsimp only
    rw [sub_self, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hC),
      ite_eq_left_iff.mpr fun hn ↦ absurd hC.le hn]
  · exact pixelPolarityDds_upd_noop q
      (by change ¬ (C ≤ r - r); linarith) (by change ¬ (r - r ≤ -C); linarith)

private lemma eventStream_val_eq_of_eq {A : Type*} {ℓ : ℝ≥0} {e₁ e₂ : EventStream A ℓ}
    (h : e₁ = e₂) {t : ℝ} (h₁ : t ∈ e₁.timestamps) (h₂ : t ∈ e₂.timestamps) :
    e₁.val t h₁ = e₂.val t h₂ := by
  subst h; rfl

/-- Erratum witness for : at a threshold crossing `r₀ + C` from initial
state `(r₀, .neg)`, the Moore DDS machine `ddsMachine` outputs the stale pre-update polarity
`.neg`, whereas the Mealy DDS machine `pixelPolarityMachine C` outputs the post-update polarity
`.pos`. -/
theorem pixelPolarity_moore_vs_mealy_diff (C : ℝ≥0) (r₀ : ℝ) :
    let e : EventStream ℝ 1 :=
      EventStream.singleton 1 (Set.mem_Icc.mpr ⟨zero_le_one, le_rfl⟩) (r₀ + (C : ℝ))
    let d : DdsSection ℝ (ℝ × Polarity) 1 := ⟨(r₀, .neg), e⟩
    (∃ h1 : (1 : ℝ) ∈ ((ddsMachine (pixelPolarityDds C)).fout.hom.app
          (op (IntervalCat.mk 1)) d).timestamps,
        ((ddsMachine (pixelPolarityDds C)).fout.hom.app
          (op (IntervalCat.mk 1)) d).val 1 h1 = .neg) ∧
    (∃ h1 : (1 : ℝ) ∈ ((pixelPolarityMachine C).fout.hom.app
          (op (IntervalCat.mk 1)) d).timestamps,
        ((pixelPolarityMachine C).fout.hom.app
          (op (IntervalCat.mk 1)) d).val 1 h1 = .pos) := by
  intro e d
  have h1e : (1 : ℝ) ∈ e.timestamps := by simp [e]
  have hrun : ddsRunState (pixelPolarityDds C) (r₀, .neg) e 1 = (r₀, .neg) := by
    have hempty : e.timestamps.filter (· < (1 : ℝ)) = ∅ := by
      ext t
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
      intro ht
      rw [EventStream.mem_singleton_timestamps] at ht
      exact ht.symm.le
    rw [ddsRunState_def, hempty, Finset.sort_empty, List.foldl_nil]
  have h1_moore : (1 : ℝ) ∈ ((ddsMachine (pixelPolarityDds C)).fout.hom.app
      (op (IntervalCat.mk 1)) d).timestamps := by
    rw [ddsMachine_fout_app, EventStream.map_timestamps, ddsStateStream_timestamps]
    exact h1e
  have h1_mealy : (1 : ℝ) ∈ ((pixelPolarityMachine C).fout.hom.app
      (op (IntervalCat.mk 1)) d).timestamps := by
    rw [pixelPolarityMachine_fout_app_timestamps]
    exact h1e
  refine ⟨⟨h1_moore, ?_⟩, ⟨h1_mealy, ?_⟩⟩
  · have hm_map : (1 : ℝ) ∈
        ((ddsStateStream (pixelPolarityDds C) d.init d.input).map
          (pixelPolarityDds C).rdt).timestamps := by
      rw [EventStream.map_timestamps, ddsStateStream_timestamps]
      exact h1e
    have hm_st : (1 : ℝ) ∈ (ddsStateStream (pixelPolarityDds C) d.init d.input).timestamps := by
      rw [ddsStateStream_timestamps]
      exact h1e
    have h_eq := eventStream_val_eq_of_eq
      (ddsMachine_fout_app (pixelPolarityDds C) (op (IntervalCat.mk 1)) d) h1_moore hm_map
    exact (h_eq.trans (eventStream_val_eq_of_eq (EventStream.map_def _ _) hm_map hm_st)).trans
      (by
        change (pixelPolarityDds C).rdt
          ((ddsStateStream (pixelPolarityDds C) d.init d.input).val 1 hm_st) = .neg
        rw [ddsStateStream_val]
        change (pixelPolarityDds C).rdt (ddsRunState (pixelPolarityDds C) (r₀, .neg) e 1) = .neg
        rw [hrun, pixelPolarityDds_rdt])
  · rw [pixelPolarityMachine_fout_app_val]
    have hval : d.input.val 1 h1_mealy = r₀ + (C : ℝ) :=
      (eventStream_val_eq_of_eq (show d.input = e from rfl) h1_mealy h1e).trans
        (EventStream.singleton_val _ _ _ _ _)
    rw [hval, show d.init = (r₀, .neg) from rfl, hrun,
      pixelPolarityDds_upd_pos .neg (by linarith)]

end PixelStageP3

/-! ### 4. Single Event-Camera Pixel Machine $P_C = P_1 \fatsemi P_2 \fatsemi P_3$ -/

section SinglePixelMachine

/-- The single event-camera pixel machine $P_C = P_1 \fatsemi P_2 \fatsemi P_3$ with contrast
sensitivity `C > 0`. -/
@[expose] noncomputable def pixelMachine (C : ℝ) (hC : 0 < C) :
    Machine posLipschitzSheaf (eventSheaf Polarity) :=
  (pixelLogMachine.comp (levelCrossingSampler C hC ℝ)).comp
    (pixelPolarityMachine ⟨C, hC.le⟩)

lemma pixelMachine_def (C : ℝ) (hC : 0 < C) :
    pixelMachine C hC =
      (pixelLogMachine.comp (levelCrossingSampler C hC ℝ)).comp
        (pixelPolarityMachine ⟨C, hC.le⟩) := rfl

lemma pixelMachine_apex (C : ℝ) (hC : 0 < C) :
    (pixelMachine C hC).apex =
      IntSheaf.pullbackSheaf
        (pixelLogMachine.comp (levelCrossingSampler C hC ℝ)).fout
        (pixelPolarityMachine ⟨C, hC.le⟩).fin := rfl

@[simp] lemma pixelMachine_fin_app (C : ℝ) (hC : 0 < C) (x : IntervalCatᵒᵖ)
    (s : (pixelMachine C hC).apex.obj.obj x) :
    (pixelMachine C hC).fin.hom.app x s = s.1.1.1.1 := rfl

@[simp] lemma pixelMachine_fout_app_timestamps (C : ℝ) (hC : 0 < C) (x : IntervalCatᵒᵖ)
    (s : (pixelMachine C hC).apex.obj.obj x) :
    ((pixelMachine C hC).fout.hom.app x s).timestamps = s.1.2.input.timestamps := rfl

lemma pixelMachine_fout_app_val (C : ℝ) (hC : 0 < C) (x : IntervalCatᵒᵖ)
    (s : (pixelMachine C hC).apex.obj.obj x) (t : ℝ)
    (ht : t ∈ ((pixelMachine C hC).fout.hom.app x s).timestamps) :
    ((pixelMachine C hC).fout.hom.app x s).val t ht =
      ((pixelPolarityDds ⟨C, hC.le⟩).upd
        (s.1.2.input.val t ht,
          ddsRunState (pixelPolarityDds ⟨C, hC.le⟩) s.1.2.init s.1.2.input t)).2 := by
  rfl

/-- Canonical section constructor for `(pixelMachine C hC).apex` over duration `ℓ`, combining a
strictly positive input stream `I`, level-crossing initial reference `a₀`, and DDS initial state
`init`. -/
noncomputable def mkPixelSection (C : ℝ) (hC : 0 < C) {ℓ : ℝ≥0} (I : PosLipschitzStream ℓ)
    (a₀ : ℝ) (init : ℝ × Polarity) :
    (pixelMachine C hC).apex.obj.obj (op (IntervalCat.mk ℓ)) :=
  let logI : LipschitzStream ℝ ℓ := posLipschitzLog.hom.app (op (IntervalCat.mk ℓ)) I
  ⟨(⟨(I, ⟨logI, a₀⟩), rfl⟩, ⟨init, levelCrossingEvent C hC logI a₀⟩), rfl⟩

@[simp] lemma mkPixelSection_input (C : ℝ) (hC : 0 < C) {ℓ : ℝ≥0} (I : PosLipschitzStream ℓ)
    (a₀ : ℝ) (init : ℝ × Polarity) :
    (mkPixelSection C hC I a₀ init).1.1.1.1 = I := by rfl

@[simp] lemma mkPixelSection_samplerRef (C : ℝ) (hC : 0 < C) {ℓ : ℝ≥0}
    (I : PosLipschitzStream ℓ) (a₀ : ℝ) (init : ℝ × Polarity) :
    (mkPixelSection C hC I a₀ init).1.1.1.2.ref = a₀ := by rfl

@[simp] lemma mkPixelSection_ddsInit (C : ℝ) (hC : 0 < C) {ℓ : ℝ≥0}
    (I : PosLipschitzStream ℓ) (a₀ : ℝ) (init : ℝ × Polarity) :
    (mkPixelSection C hC I a₀ init).1.2.init = init := by rfl

@[simp] lemma mkPixelSection_ddsInput (C : ℝ) (hC : 0 < C) {ℓ : ℝ≥0}
    (I : PosLipschitzStream ℓ) (a₀ : ℝ) (init : ℝ × Polarity) :
    (mkPixelSection C hC I a₀ init).1.2.input =
      levelCrossingEvent C hC (posLipschitzLog.hom.app (op (IntervalCat.mk ℓ)) I) a₀ := by rfl

/-- The single event-camera pixel `pixelMachine C hC` is input-total. -/
theorem pixelMachine_isInputTotal (C : ℝ) (hC : 0 < C) :
    (pixelMachine C hC).IsInputTotal :=
  Machine.IsInputTotal.comp
    (Machine.IsInputTotal.comp pixelLogMachine_isInputTotal
      (levelCrossingSampler_isInputTotal C hC ℝ))
    (pixelPolarityMachine_isInputTotal ⟨C, hC.le⟩)

/-- The single event-camera pixel `pixelMachine C hC` is input-deterministic. -/
theorem pixelMachine_isInputDeterministic (C : ℝ) (hC : 0 < C) :
    (pixelMachine C hC).IsInputDeterministic :=
  Machine.IsInputDeterministic.comp
    (Machine.IsInputDeterministic.comp pixelLogMachine_isInputDeterministic
      (levelCrossingSampler_isInputDeterministic C hC ℝ))
    (pixelPolarityMachine_isInputDeterministic ⟨C, hC.le⟩)

private lemma upd_fst_eq_of_le_dist {C : ℝ≥0} {r' r : ℝ} (q : Polarity)
    (h : (C : ℝ) ≤ dist r' r) :
    ((pixelPolarityDds C).upd (r', (r, q))).1 = r' := by
  rw [Real.dist_eq] at h
  rcases le_or_gt (C : ℝ) (r' - r) with hpos | hneg
  · rw [pixelPolarityDds_upd_pos q hpos]
  · have hle : r' - r ≤ -(C : ℝ) := by
      rcases lt_or_ge (r' - r) 0 with hlt0 | hge0
      · rw [abs_of_neg hlt0] at h; linarith
      · rw [abs_of_nonneg hge0] at h; linarith
    rw [pixelPolarityDds_upd_neg q (not_le_of_gt hneg) hle]

private lemma ddsRunState_pixelPolarity_fst_at_idx {C : ℝ} (hC : 0 < C) {ℓ : ℝ≥0}
    (c : LipschitzStream ℝ ℓ) (a₀ : ℝ) (q₀ : Polarity)
    (hval : ∀ (u : IntervalSubtype ℓ), u ∈ levelCrossingList C hC c a₀ →
      ∀ hu : u.1 ∈ (levelCrossingEvent C hC c a₀).timestamps,
        (levelCrossingEvent C hC c a₀).val u.1 hu = c.1 u) :
    ∀ (k : ℕ) (hk : k < (levelCrossingList C hC c a₀).length),
      (ddsRunState (pixelPolarityDds ⟨C, hC.le⟩) (a₀, q₀) (levelCrossingEvent C hC c a₀)
        (levelCrossingList C hC c a₀)[k].1).1 =
        match k with | 0 => a₀ | i + 1 => c.1 (levelCrossingList C hC c a₀)[i] := by
  let e := levelCrossingEvent C hC c a₀
  let ts := levelCrossingList C hC c a₀
  have hspec := levelCrossingList_spec C hC c a₀
  rw [isLevelCrossingList_def] at hspec
  rcases hspec with ⟨hpw, hhead, hstep, _⟩
  have hmap_pw : (ts.map Subtype.val).Pairwise (· < ·) :=
    List.pairwise_map.mpr hpw
  have hnodup : (ts.map Subtype.val).Nodup := hmap_pw.imp (fun h ↦ ne_of_lt h)
  have hle_pw : (ts.map Subtype.val).Pairwise (· ≤ ·) := hmap_pw.imp (fun h ↦ le_of_lt h)
  have hfin : (ts.map Subtype.val).toFinset = e.timestamps := by
    ext x
    simp only [List.mem_toFinset, List.mem_map, e, ts, mem_levelCrossingEvent_timestamps]
  have hsort : e.timestamps.sort (· ≤ ·) = ts.map Subtype.val := by
    rw [← hfin]
    exact (List.toFinset_sort (· ≤ ·) hnodup).mpr hle_pw
  intro k
  induction k with
  | zero =>
    intro hk
    have hempty : e.timestamps.filter (· < ts[0].1) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
      intro hx
      obtain ⟨u, hu, rfl⟩ := (mem_levelCrossingEvent_timestamps hC c a₀ x).mp hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · exact le_rfl
      · exact ((List.pairwise_iff_getElem.mp hpw) 0 j hk hj hjpos).le
    rw [ddsRunState_def, hempty, Finset.sort_empty, List.foldl_nil]
  | succ i ih =>
    intro hk
    have hi_lt : i < ts.length := Nat.lt_of_succ_lt hk
    have h1 : i < (e.timestamps.sort (· ≤ ·)).length := by simpa [hsort] using hi_lt
    have h2 : i + 1 < (e.timestamps.sort (· ≤ ·)).length := by simpa [hsort] using hk
    have hsucc := ddsRunState_succ (pixelPolarityDds ⟨C, hC.le⟩) (a₀, q₀) e i h1 h2
    dsimp only at hsucc
    have heq_i : (e.timestamps.sort (· ≤ ·))[i] = ts[i].1 := by simp [hsort]
    have heq_i1 : (e.timestamps.sort (· ≤ ·))[i + 1] = ts[i + 1].1 := by simp [hsort]
    have hmem_i : ts[i].1 ∈ e.timestamps :=
      (mem_levelCrossingEvent_timestamps hC c a₀ ts[i].1).mpr
        ⟨ts[i], List.getElem_mem hi_lt, rfl⟩
    have hrun_eq : ddsRunState (pixelPolarityDds ⟨C, hC.le⟩) (a₀, q₀) e ts[i + 1].1 =
        (pixelPolarityDds ⟨C, hC.le⟩).upd
          (c.1 ts[i], ddsRunState (pixelPolarityDds ⟨C, hC.le⟩) (a₀, q₀) e ts[i].1) := by
      rw [heq_i1] at hsucc
      rw [hsucc]
      congr 2
      · rw [e.val_congr heq_i]
        exact hval ts[i] (List.getElem_mem hi_lt) hmem_i
      · rw [heq_i]
    rw [hrun_eq]
    refine upd_fst_eq_of_le_dist _ ?_
    rw [ih hi_lt]
    cases i with
    | zero =>
      obtain ⟨t₀, rest, hts⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hi_lt)
      have ht₀ : ts[0] = t₀ :=
        Option.some.inj ((List.getElem?_eq_getElem hi_lt).symm.trans (by rw [hts]; rfl))
      have hhead' : C ≤ dist (c.1 t₀) a₀ ∧ ∀ t < t₀, dist (c.1 t) a₀ < C := by
        change match t₀ :: rest with
          | [] => ∀ t, dist (c.1 t) a₀ < C
          | t₁ :: _ => C ≤ dist (c.1 t₁) a₀ ∧ ∀ t < t₁, dist (c.1 t) a₀ < C
        rw [← hts]
        exact hhead
      rw [ht₀]
      exact hhead'.1
    | succ j => exact (hstep j hi_lt).1

private lemma filter_lt_getLast_of_pairwise {ℓ : ℝ≥0} {ts : List (IntervalSubtype ℓ)}
    (hpw : ts.Pairwise (· < ·)) (k : ℕ) (hk : k < ts.length) :
    (ts.filter (fun v ↦ decide (v.1 < ts[k].1))).getLast? =
      match k with | 0 => none | i + 1 => some ts[i] := by
  have hmono : ∀ ⦃i j : ℕ⦄ (hi : i < ts.length) (hj : j < ts.length), i < j → ts[i] < ts[j] :=
    fun _ _ hi hj hij ↦ (List.pairwise_iff_getElem.mp hpw) _ _ hi hj hij
  have htake : ts.take k = (ts.take k).filter (fun v ↦ decide (v.1 < ts[k].1)) := by
    refine (List.filter_eq_self.mpr fun v hv ↦ ?_).symm
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    have hjk : j < k := by rw [List.length_take] at hj; omega
    have hj_len : j < ts.length := Nat.lt_trans hjk hk
    rw [List.getElem_take]
    exact decide_eq_true (hmono hj_len hk hjk)
  have hdrop : (ts.drop k).filter (fun v ↦ decide (v.1 < ts[k].1)) = [] := by
    refine List.filter_eq_nil_iff.mpr fun v hv hlt ↦ ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    rw [List.getElem_drop] at hlt
    have hkj : k + j < ts.length := by rw [List.length_drop] at hj; omega
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp at hlt
    · exact not_lt_of_gt (hmono hk hkj (by omega)) (of_decide_eq_true hlt)
  have hfilt : ts.filter (fun v ↦ decide (v.1 < ts[k].1)) = ts.take k := by
    conv_lhs =>
      arg 2; rw [← List.take_append_drop k ts]
    rw [List.filter_append, hdrop, List.append_nil, ← htake]
  rw [hfilt]
  cases k with
  | zero => simp
  | succ i =>
    have hi : i < ts.length := Nat.lt_of_succ_lt hk
    rw [List.take_succ_eq_append_getElem hi, List.getLast?_append_of_ne_nil _ (by simp)]
    simp

private lemma dist_eq_of_first_crossing {C : ℝ} {ℓ : ℝ≥0} (c : LipschitzStream ℝ ℓ) (ref : ℝ)
    {t_prev u : IntervalSubtype ℓ} (hlt : t_prev < u) (hstart : dist (c.1 t_prev) ref < C)
    (hend : C ≤ dist (c.1 u) ref)
    (hmin : ∀ v : IntervalSubtype ℓ, t_prev ≤ v → v < u → dist (c.1 v) ref < C) :
    dist (c.1 u) ref = C := by
  let clamp : ℝ → IntervalSubtype ℓ := fun x ↦
    ⟨max 0 (min (ℓ : ℝ) x), le_max_left _ _, max_le ℓ.coe_nonneg (min_le_left _ _)⟩
  have hclamp_cont : Continuous clamp :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  have hclamp_eq : ∀ {x : ℝ}, 0 ≤ x → x ≤ (ℓ : ℝ) → (clamp x).1 = x := fun hx0 hxℓ ↦ by
    dsimp [clamp]
    rw [min_eq_right hxℓ, max_eq_right hx0]
  let g : ℝ → ℝ := fun x ↦ dist (c.1 (clamp x)) ref
  have hg_cont : ContinuousOn g (Set.Icc t_prev.1 u.1) :=
    ((c.continuous.comp hclamp_cont).dist continuous_const).continuousOn
  have hg_start : g t_prev.1 = dist (c.1 t_prev) ref := by
    dsimp [g]
    exact congrArg (fun z ↦ dist (c.1 z) ref) (Subtype.ext (hclamp_eq t_prev.2.1 t_prev.2.2))
  have hg_end : g u.1 = dist (c.1 u) ref := by
    dsimp [g]
    exact congrArg (fun z ↦ dist (c.1 z) ref) (Subtype.ext (hclamp_eq u.2.1 u.2.2))
  have hmem : C ∈ Set.Icc (g t_prev.1) (g u.1) := ⟨hg_start ▸ hstart.le, hg_end ▸ hend⟩
  obtain ⟨x, hxIcc, hxg⟩ := intermediate_value_Icc hlt.le hg_cont hmem
  have hx0 : 0 ≤ x := le_trans t_prev.2.1 hxIcc.1
  have hxℓ : x ≤ (ℓ : ℝ) := le_trans hxIcc.2 u.2.2
  let v : IntervalSubtype ℓ := ⟨x, hx0, hxℓ⟩
  have hgv : dist (c.1 v) ref = C := by
    have hv_eq : clamp x = v := Subtype.ext (hclamp_eq hx0 hxℓ)
    simpa [g, hv_eq] using hxg
  have hxu : x = u.1 := by
    refine le_antisymm hxIcc.2 ?_
    by_contra hlt_x
    push Not at hlt_x
    have hbad := hmin v hxIcc.1 hlt_x
    linarith
  have hvu : v = u := Subtype.ext hxu
  exact hvu ▸ hgv

private lemma levelCrossing_mem_step_spec {C : ℝ} (hC : 0 < C) {ℓ : ℝ≥0}
    (c : LipschitzStream ℝ ℓ) (a₀ : ℝ) {k : ℕ}
    (hk : k < (levelCrossingList C hC c a₀).length) :
    let ts := levelCrossingList C hC c a₀
    let ref_prev := levelCrossingLastRef C hC c a₀ ts[k].1
    C ≤ dist (c.1 ts[k]) ref_prev ∧
    ((0 < ts[k].1 ∨ dist (c.1 (intervalZero ℓ)) a₀ < C) →
      0 < ts[k].1 ∧ dist (c.1 ts[k]) ref_prev = C) := by
  let ts := levelCrossingList C hC c a₀
  have hspec := levelCrossingList_spec C hC c a₀
  rw [isLevelCrossingList_def] at hspec
  rcases hspec with ⟨hpw, hhead, hstep, _⟩
  have href : levelCrossingLastRef C hC c a₀ ts[k].1 =
      match k with | 0 => a₀ | i + 1 => c.1 ts[i] := by
    rw [levelCrossingLastRef_def, filter_lt_getLast_of_pairwise hpw k hk]
    cases k <;> rfl
  change C ≤ dist (c.1 ts[k]) (levelCrossingLastRef C hC c a₀ ts[k].1) ∧
    ((0 < ts[k].1 ∨ dist (c.1 (intervalZero ℓ)) a₀ < C) →
      0 < ts[k].1 ∧ dist (c.1 ts[k]) (levelCrossingLastRef C hC c a₀ ts[k].1) = C)
  rw [href]
  cases k with
  | zero =>
    obtain ⟨t₀, rest, hts⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hk)
    have ht₀ : ts[0] = t₀ :=
      Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans (by rw [hts]; rfl))
    have hhead' : C ≤ dist (c.1 t₀) a₀ ∧ ∀ t < t₀, dist (c.1 t) a₀ < C := by
      change match t₀ :: rest with
        | [] => ∀ t, dist (c.1 t) a₀ < C
        | t₁ :: _ => C ≤ dist (c.1 t₁) a₀ ∧ ∀ t < t₁, dist (c.1 t) a₀ < C
      rw [← hts]
      exact hhead
    rw [ht₀]
    refine ⟨hhead'.1, fun hor ↦ ?_⟩
    have hu0 : 0 < t₀.1 := by
      rcases hor with hpos | hinit
      · exact hpos
      · by_contra hle
        push Not at hle
        have hzero : t₀ = intervalZero ℓ := Subtype.ext (le_antisymm hle t₀.2.1)
        have h0 := hhead'.1
        rw [hzero] at h0
        linarith
    have hlt0 : intervalZero ℓ < t₀ := hu0
    exact ⟨hu0, dist_eq_of_first_crossing c a₀ hlt0 (hhead'.2 _ hlt0) hhead'.1
      fun v _ hvu ↦ hhead'.2 v hvu⟩
  | succ i =>
    have hstep_i := hstep i hk
    have hi_lt : ts[i] < ts[i + 1] :=
      (List.pairwise_iff_getElem.mp hpw) i (i + 1) (Nat.lt_of_succ_lt hk) hk (Nat.lt_succ_self i)
    have hstart : dist (c.1 ts[i]) (c.1 ts[i]) < C := by simpa using hC
    have hu0 : 0 < ts[i + 1].1 := lt_of_le_of_lt ts[i].2.1 hi_lt
    exact ⟨hstep_i.1, fun _ ↦ ⟨hu0, dist_eq_of_first_crossing c (c.1 ts[i]) hi_lt hstart
      hstep_i.1 hstep_i.2⟩⟩

end SinglePixelMachine

/-! ### 5. Event Camera Product Machine $\prod_{s \in \mathcal{S}} P_C$ -/

section EventCameraMachine

/-- Raw `S`-indexed product event-camera machine $\prod_{s \in \mathcal{S}} P_C$ on sheaves. -/
@[expose] noncomputable def eventCameraPi (S : Type) (C : ℝ) (hC : 0 < C) :
    Machine (IntSheaf.piSheaf (fun _ : S ↦ posLipschitzSheaf))
      (IntSheaf.piSheaf (fun _ : S ↦ eventSheaf Polarity)) :=
  Machine.pi (fun _ : S ↦ pixelMachine C hC)

lemma eventCameraPi_def (S : Type) (C : ℝ) (hC : 0 < C) :
    eventCameraPi S C hC = Machine.pi (fun _ : S ↦ pixelMachine C hC) := rfl

lemma eventCameraPi_apex (S : Type) (C : ℝ) (hC : 0 < C) :
    (eventCameraPi S C hC).apex =
      IntSheaf.piSheaf (fun _ : S ↦ (pixelMachine C hC).apex) := rfl

@[simp] lemma eventCameraPi_fin_app (S : Type) (C : ℝ) (hC : 0 < C) (x : IntervalCatᵒᵖ)
    (p : (eventCameraPi S C hC).apex.obj.obj x) (s : S) :
    ((eventCameraPi S C hC).fin.hom.app x p) s = (pixelMachine C hC).fin.hom.app x (p s) := rfl

@[simp] lemma eventCameraPi_fout_app (S : Type) (C : ℝ) (hC : 0 < C) (x : IntervalCatᵒᵖ)
    (p : (eventCameraPi S C hC).apex.obj.obj x) (s : S) :
    ((eventCameraPi S C hC).fout.hom.app x p) s = (pixelMachine C hC).fout.hom.app x (p s) := rfl

/-- The indexed product event camera `eventCameraPi S C hC` is input-total. -/
theorem eventCameraPi_isInputTotal (S : Type) (C : ℝ) (hC : 0 < C) :
    (eventCameraPi S C hC).IsInputTotal :=
  Machine.pi_isInputTotal (fun _ ↦ pixelMachine_isInputTotal C hC)

/-- The indexed product event camera `eventCameraPi S C hC` is input-deterministic. -/
theorem eventCameraPi_isInputDeterministic (S : Type) (C : ℝ) (hC : 0 < C) :
    (eventCameraPi S C hC).IsInputDeterministic :=
  Machine.pi_isInputDeterministic (fun _ ↦ pixelMachine_isInputDeterministic C hC)

/-- The finite-pixel event camera machine, transporting the output of
`eventCameraPi S C hC` along `eventPiIsoIndexed S Polarity` into
`eventSheaf (IndexedEventProd S Polarity)`. -/
@[expose] noncomputable def eventCamera (S : Type) [Fintype S] (C : ℝ) (hC : 0 < C) :
    Machine (IntSheaf.piSheaf (fun _ : S ↦ posLipschitzSheaf))
      (eventSheaf (IndexedEventProd S Polarity)) where
  apex := (eventCameraPi S C hC).apex
  fin := (eventCameraPi S C hC).fin
  fout := (eventCameraPi S C hC).fout ≫ (eventPiIsoIndexed S Polarity).hom

lemma eventCamera_def (S : Type) [Fintype S] (C : ℝ) (hC : 0 < C) :
    eventCamera S C hC =
      { apex := (eventCameraPi S C hC).apex
        fin := (eventCameraPi S C hC).fin
        fout := (eventCameraPi S C hC).fout ≫ (eventPiIsoIndexed S Polarity).hom } := rfl

lemma eventCamera_apex (S : Type) [Fintype S] (C : ℝ) (hC : 0 < C) :
    (eventCamera S C hC).apex = (eventCameraPi S C hC).apex := rfl

@[simp] lemma eventCamera_fin_app (S : Type) [Fintype S] (C : ℝ) (hC : 0 < C) (x : IntervalCatᵒᵖ)
    (p : (eventCamera S C hC).apex.obj.obj x) (s : S) :
    ((eventCamera S C hC).fin.hom.app x p) s = (pixelMachine C hC).fin.hom.app x (p s) := rfl

/-- The event camera `eventCamera S C hC` is input-total. -/
theorem eventCamera_isInputTotal (S : Type) [Fintype S] (C : ℝ) (hC : 0 < C) :
    (eventCamera S C hC).IsInputTotal := by
  rw [Machine.isInputTotal_iff]
  exact (Machine.isInputTotal_iff (eventCameraPi S C hC)).mp
    (eventCameraPi_isInputTotal S C hC)

/-- The event camera `eventCamera S C hC` is input-deterministic. -/
theorem eventCamera_isInputDeterministic (S : Type) [Fintype S] (C : ℝ) (hC : 0 < C) :
    (eventCamera S C hC).IsInputDeterministic := by
  rw [Machine.isInputDeterministic_iff]
  exact (Machine.isInputDeterministic_iff (eventCameraPi S C hC)).mp
    (eventCameraPi_isInputDeterministic S C hC)

/-- The finite-pixel event camera transported along `eventPiIso S Polarity` into the subset-map
event sheaf `eventSheaf (NonemptySubmap S Polarity)`. -/
@[expose] noncomputable def eventCameraSubmap (S : Type) [Fintype S] (C : ℝ) (hC : 0 < C) :
    Machine (IntSheaf.piSheaf (fun _ : S ↦ posLipschitzSheaf))
      (eventSheaf (NonemptySubmap S Polarity)) where
  apex := (eventCameraPi S C hC).apex
  fin := (eventCameraPi S C hC).fin
  fout := (eventCameraPi S C hC).fout ≫ (eventPiIso S Polarity).hom

lemma eventCameraSubmap_def (S : Type) [Fintype S] (C : ℝ) (hC : 0 < C) :
    eventCameraSubmap S C hC =
      { apex := (eventCameraPi S C hC).apex
        fin := (eventCameraPi S C hC).fin
        fout := (eventCameraPi S C hC).fout ≫ (eventPiIso S Polarity).hom } := rfl

lemma eventCameraSubmap_apex (S : Type) [Fintype S] (C : ℝ) (hC : 0 < C) :
    (eventCameraSubmap S C hC).apex = (eventCameraPi S C hC).apex := rfl

@[simp] lemma eventCameraSubmap_fin_app (S : Type) [Fintype S] (C : ℝ) (hC : 0 < C)
    (x : IntervalCatᵒᵖ) (p : (eventCameraSubmap S C hC).apex.obj.obj x) (s : S) :
    ((eventCameraSubmap S C hC).fin.hom.app x p) s = (pixelMachine C hC).fin.hom.app x (p s) :=
  rfl

/-- The subset-map event camera `eventCameraSubmap S C hC` is input-total. -/
theorem eventCameraSubmap_isInputTotal (S : Type) [Fintype S] (C : ℝ) (hC : 0 < C) :
    (eventCameraSubmap S C hC).IsInputTotal := by
  rw [Machine.isInputTotal_iff]
  exact (Machine.isInputTotal_iff (eventCameraPi S C hC)).mp
    (eventCameraPi_isInputTotal S C hC)

/-- The subset-map event camera `eventCameraSubmap S C hC` is input-deterministic. -/
theorem eventCameraSubmap_isInputDeterministic (S : Type) [Fintype S] (C : ℝ) (hC : 0 < C) :
    (eventCameraSubmap S C hC).IsInputDeterministic := by
  rw [Machine.isInputDeterministic_iff]
  exact (Machine.isInputDeterministic_iff (eventCameraPi S C hC)).mp
    (eventCameraPi_isInputDeterministic S C hC)

private lemma isLipschitzFun_exp_mul (k : ℝ) :
    IsLipschitzFun (fun t : IntervalSubtype 1 ↦ Real.exp (k * t.1)) := by
  let M : ℝ := |k| * Real.exp (|k|)
  have hM0 : 0 ≤ M := mul_nonneg (abs_nonneg k) (Real.exp_pos _).le
  refine (isLipschitzFun_iff_exists_real _).mpr ⟨M, hM0, fun s t ↦ ?_⟩
  rcases le_total s.1 t.1 with hst | hts
  · have hderiv : ∀ x ∈ Set.Icc s.1 t.1,
        HasDerivWithinAt (fun y : ℝ ↦ Real.exp (k * y)) (Real.exp (k * x) * (k * 1))
          (Set.Icc s.1 t.1) x := fun x _ ↦
      ((Real.hasDerivAt_exp (k * x)).comp x ((hasDerivAt_id x).const_mul k)).hasDerivWithinAt
    have hbound : ∀ x ∈ Set.Ico s.1 t.1, ‖Real.exp (k * x) * (k * 1)‖ ≤ M := fun x hx ↦ by
      have hx0 : 0 ≤ x := le_trans s.2.1 hx.1
      have hx1 : x ≤ 1 := le_trans hx.2.le t.2.2
      have hkx : k * x ≤ |k| := by
        calc k * x ≤ |k * x| := le_abs_self _
          _ = |k| * |x| := abs_mul k x
          _ = |k| * x := by rw [abs_of_nonneg hx0]
          _ ≤ |k| * 1 := mul_le_mul_of_nonneg_left hx1 (abs_nonneg k)
          _ = |k| := mul_one _
      rw [mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        mul_comm (Real.exp (k * x)) |k|]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hkx) (abs_nonneg k)
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound t.1
      (Set.right_mem_Icc.mpr hst)
    rw [Real.norm_eq_abs, abs_sub_comm] at hmv
    have hdist : dist s t = t.1 - s.1 := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    simpa [Real.dist_eq, hdist] using hmv
  · have hderiv : ∀ x ∈ Set.Icc t.1 s.1,
        HasDerivWithinAt (fun y : ℝ ↦ Real.exp (k * y)) (Real.exp (k * x) * (k * 1))
          (Set.Icc t.1 s.1) x := fun x _ ↦
      ((Real.hasDerivAt_exp (k * x)).comp x ((hasDerivAt_id x).const_mul k)).hasDerivWithinAt
    have hbound : ∀ x ∈ Set.Ico t.1 s.1, ‖Real.exp (k * x) * (k * 1)‖ ≤ M := fun x hx ↦ by
      have hx0 : 0 ≤ x := le_trans t.2.1 hx.1
      have hx1 : x ≤ 1 := le_trans hx.2.le s.2.2
      have hkx : k * x ≤ |k| := by
        calc k * x ≤ |k * x| := le_abs_self _
          _ = |k| * |x| := abs_mul k x
          _ = |k| * x := by rw [abs_of_nonneg hx0]
          _ ≤ |k| * 1 := mul_le_mul_of_nonneg_left hx1 (abs_nonneg k)
          _ = |k| := mul_one _
      rw [mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        mul_comm (Real.exp (k * x)) |k|]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hkx) (abs_nonneg k)
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound s.1
      (Set.right_mem_Icc.mpr hts)
    rw [Real.norm_eq_abs] at hmv
    have hdist : dist s t = s.1 - t.1 := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]
    simpa [Real.dist_eq, hdist] using hmv

/-- Exact Event Generation Law (`chapters/40_examples.tex` lines 32–36) for a single pixel
`pixelMachine C hC`: at every `k`-th threshold crossing `t := ts[k]` with prior reference `ref`
and brightness step `ΔL := Real.log (I.1 t) - ref`, the emitted polarity `p` is `.pos` iff
`C ≤ ΔL` and `.neg` iff `ΔL ≤ -C`, and whenever `0 < t.1 ∨ dist (log (I(0))) a₀ < C` (in
particular when `a₀ = Real.log (I.1 (intervalZero ℓ))`), `ΔL = p.toReal * C` and `|ΔL| = C`. -/
theorem pixelMachine_event_generation_law {C : ℝ} (hC : 0 < C) {ℓ : ℝ≥0}
    (I : PosLipschitzStream ℓ) (a₀ : ℝ) (q₀ : Polarity) {k : ℕ}
    (hk : k < (levelCrossingList C hC
      (posLipschitzLog.hom.app (op (IntervalCat.mk ℓ)) I) a₀).length) :
    let L : LipschitzStream ℝ ℓ := posLipschitzLog.hom.app (op (IntervalCat.mk ℓ)) I
    let t := (levelCrossingList C hC L a₀)[k]
    let ref := levelCrossingLastRef C hC L a₀ t.1
    let ΔL := Real.log (I.1 t) - ref
    let s := mkPixelSection C hC I a₀ (a₀, q₀)
    let out := (pixelMachine C hC).fout.hom.app (op (IntervalCat.mk ℓ)) s
    ∃ ht : t.1 ∈ out.timestamps,
      let p := out.val t.1 ht
      C ≤ |ΔL| ∧ (p = .pos ↔ C ≤ ΔL) ∧ (p = .neg ↔ ΔL ≤ -C) ∧
      ((0 < t.1 ∨ dist (L.1 (intervalZero ℓ)) a₀ < C) →
        0 < t.1 ∧ ΔL = p.toReal * C ∧ |ΔL| = C) := by
  intro L t ref ΔL s out
  have ht_lc : t.1 ∈ (levelCrossingEvent C hC L a₀).timestamps :=
    (mem_levelCrossingEvent_timestamps hC L a₀ t.1).mpr ⟨t, List.getElem_mem hk, rfl⟩
  have ht : t.1 ∈ out.timestamps := ht_lc
  refine ⟨ht, ?_⟩
  intro p
  have hspec := levelCrossingList_spec C hC L a₀
  rw [isLevelCrossingList_def C L a₀ _] at hspec
  have hval_lc : ∀ (u : IntervalSubtype ℓ), u ∈ levelCrossingList C hC L a₀ →
      ∀ hu : u.1 ∈ (levelCrossingEvent C hC L a₀).timestamps,
        (levelCrossingEvent C hC L a₀).val u.1 hu = L.1 u := fun u _ hu ↦
    (levelCrossingEvent_val hC L a₀ hu).trans (congrArg L.1 (Subtype.ext rfl))
  have hrun_fst : (ddsRunState (pixelPolarityDds ⟨C, hC.le⟩) (a₀, q₀)
      (levelCrossingEvent C hC L a₀) t.1).1 = ref := by
    rw [show ref = levelCrossingLastRef C hC L a₀ t.1 from rfl, levelCrossingLastRef_def,
      filter_lt_getLast_of_pairwise hspec.1 k hk]
    have hrun := ddsRunState_pixelPolarity_fst_at_idx hC L a₀ q₀ hval_lc k hk
    dsimp only [t]
    cases k with
    | zero => exact hrun
    | succ i => dsimp only at hrun ⊢; exact hrun
  have hs_in : s.1.2.input = levelCrossingEvent C hC L a₀ :=
    mkPixelSection_ddsInput C hC I a₀ (a₀, q₀)
  have hs_init : s.1.2.init = (a₀, q₀) := mkPixelSection_ddsInit C hC I a₀ (a₀, q₀)
  have ht_in : t.1 ∈ s.1.2.input.timestamps := ht
  have hval_s : s.1.2.input.val t.1 ht_in = L.1 t :=
    (eventStream_val_eq_of_eq hs_in ht_in ht_lc).trans
      (hval_lc t (List.getElem_mem hk) ht_lc)
  have hp_eq : p = ((pixelPolarityDds ⟨C, hC.le⟩).upd (L.1 t, (ref,
      (ddsRunState (pixelPolarityDds ⟨C, hC.le⟩) (a₀, q₀)
        (levelCrossingEvent C hC L a₀) t.1).2))).2 := by
    change ((pixelMachine C hC).fout.hom.app (op (IntervalCat.mk ℓ)) s).val t.1 ht = _
    rw [pixelMachine_fout_app_val C hC (op (IntervalCat.mk ℓ)) s t.1 ht]
    change ((pixelPolarityDds ⟨C, hC.le⟩).upd (s.1.2.input.val t.1 ht_in,
      ddsRunState (pixelPolarityDds ⟨C, hC.le⟩) s.1.2.init s.1.2.input t.1)).2 = _
    rw [hval_s, hs_init, hs_in]
    exact congrArg (fun z ↦ ((pixelPolarityDds ⟨C, hC.le⟩).upd (L.1 t, z)).2)
      (_root_.Prod.ext hrun_fst rfl)
  have hL_t : L.1 t = Real.log (I.1 t) := posLipschitzLog_app_apply (op (IntervalCat.mk ℓ)) I t
  have hΔL : L.1 t - ref = ΔL := by rw [hL_t]
  have hstep := levelCrossing_mem_step_spec hC L a₀ hk
  have hge : C ≤ |ΔL| := by
    rw [← hΔL, ← Real.dist_eq]
    exact hstep.1
  have hpos_iff : p = .pos ↔ C ≤ ΔL := by
    rw [hp_eq]
    rcases le_or_gt C ΔL with h1 | h1
    · have h1' : ((⟨C, hC.le⟩ : ℝ≥0) : ℝ) ≤ L.1 t - ref := hΔL ▸ h1
      rw [pixelPolarityDds_upd_pos _ h1']
      exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
    · have h2 : ΔL ≤ -C := by
        rcases lt_or_ge ΔL 0 with hlt | hge0
        · rw [abs_of_neg hlt] at hge; linarith
        · rw [abs_of_nonneg hge0] at hge; linarith
      have h1' : ¬ ((⟨C, hC.le⟩ : ℝ≥0) : ℝ) ≤ L.1 t - ref := hΔL ▸ not_le_of_gt h1
      have h2' : L.1 t - ref ≤ -((⟨C, hC.le⟩ : ℝ≥0) : ℝ) := hΔL ▸ h2
      rw [pixelPolarityDds_upd_neg _ h1' h2']
      constructor
      · intro h; cases h
      · intro h; linarith
  have hneg_iff : p = .neg ↔ ΔL ≤ -C := by
    rw [hp_eq]
    rcases le_or_gt C ΔL with h1 | h1
    · have h1' : ((⟨C, hC.le⟩ : ℝ≥0) : ℝ) ≤ L.1 t - ref := hΔL ▸ h1
      rw [pixelPolarityDds_upd_pos _ h1']
      constructor
      · intro h; cases h
      · intro h; linarith
    · have h2 : ΔL ≤ -C := by
        rcases lt_or_ge ΔL 0 with hlt | hge0
        · rw [abs_of_neg hlt] at hge; linarith
        · rw [abs_of_nonneg hge0] at hge; linarith
      have h1' : ¬ ((⟨C, hC.le⟩ : ℝ≥0) : ℝ) ≤ L.1 t - ref := hΔL ▸ not_le_of_gt h1
      have h2' : L.1 t - ref ≤ -((⟨C, hC.le⟩ : ℝ≥0) : ℝ) := hΔL ▸ h2
      rw [pixelPolarityDds_upd_neg _ h1' h2']
      exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
  refine ⟨hge, hpos_iff, hneg_iff, fun hor ↦ ?_⟩
  obtain ⟨ht0, hdist_eq⟩ := hstep.2 hor
  have habs : |ΔL| = C := by
    rw [← hΔL, ← Real.dist_eq]
    exact hdist_eq
  refine ⟨ht0, ?_, habs⟩
  rcases h : p with _ | _
  · have hle : ΔL ≤ -C := hneg_iff.mp h
    rw [abs_of_neg (by linarith : ΔL < 0)] at habs
    simp [Polarity.toReal_neg]; linarith
  · have hge' : C ≤ ΔL := hpos_iff.mp h
    rw [abs_of_nonneg (by linarith : 0 ≤ ΔL)] at habs
    simp [Polarity.toReal_pos]; linarith

/-- Sign erratum witness (`chapters/40_examples.tex` line 36): when a negative-polarity event
fires with `C > 0` and `|ΔL| = C`, one has `ΔL = Polarity.neg.toReal * C = -C` whereas
`|ΔL| ≠ Polarity.neg.toReal * C`. -/
theorem eventGeneration_abs_ne_neg_polarity {C ΔL : ℝ} (hC : 0 < C) (habs : |ΔL| = C) :
    |ΔL| ≠ Polarity.neg.toReal * C := by
  rw [habs, Polarity.toReal_neg]
  linarith

/-- Concrete non-vacuous single-pixel exponential crossing witnesses (`I(t) = exp (2t)` firing
`.pos` at `t = 1/2` and `I(t) = exp (-2t)` firing `.neg` at `t = 1/2` for `C = 1`). -/
theorem pixelMachine_exp_crossing_example :
    ∃ (I_pos I_neg : PosLipschitzStream 1)
      (hpos : (1 / 2 : ℝ) ∈ ((pixelMachine 1 zero_lt_one).fout.hom.app
        (op (IntervalCat.mk 1)) (mkPixelSection 1 zero_lt_one I_pos 0 (0, .neg))).timestamps)
      (hneg : (1 / 2 : ℝ) ∈ ((pixelMachine 1 zero_lt_one).fout.hom.app
        (op (IntervalCat.mk 1)) (mkPixelSection 1 zero_lt_one I_neg 0 (0, .pos))).timestamps),
      ((pixelMachine 1 zero_lt_one).fout.hom.app (op (IntervalCat.mk 1))
        (mkPixelSection 1 zero_lt_one I_pos 0 (0, .neg))).val (1 / 2) hpos = .pos ∧
      ((pixelMachine 1 zero_lt_one).fout.hom.app (op (IntervalCat.mk 1))
        (mkPixelSection 1 zero_lt_one I_neg 0 (0, .pos))).val (1 / 2) hneg = .neg := by
  let I_pos : PosLipschitzStream 1 :=
    ⟨fun t ↦ Real.exp ((2 : ℝ) * t.1), ⟨fun _ ↦ Real.exp_pos _, isLipschitzFun_exp_mul 2⟩⟩
  let I_neg : PosLipschitzStream 1 :=
    ⟨fun t ↦ Real.exp ((-2 : ℝ) * t.1), ⟨fun _ ↦ Real.exp_pos _, isLipschitzFun_exp_mul (-2)⟩⟩
  let L_pos : LipschitzStream ℝ 1 := posLipschitzLog.hom.app (op (IntervalCat.mk 1)) I_pos
  let L_neg : LipschitzStream ℝ 1 := posLipschitzLog.hom.app (op (IntervalCat.mk 1)) I_neg
  have hL_pos : ∀ t : IntervalSubtype 1, L_pos.1 t = 2 * t.1 := fun t ↦ by
    dsimp [L_pos]; rw [posLipschitzLog_app_apply]; exact Real.log_exp _
  have hL_neg : ∀ t : IntervalSubtype 1, L_neg.1 t = -2 * t.1 := fun t ↦ by
    dsimp [L_neg]; rw [posLipschitzLog_app_apply]; exact Real.log_exp _
  have hne_pos : levelCrossingList 1 zero_lt_one L_pos 0 ≠ [] := by
    intro hnil
    have hsp := levelCrossingList_spec 1 zero_lt_one L_pos 0
    rw [isLevelCrossingList_def 1 L_pos 0 _, hnil] at hsp
    have hlt := hsp.2.1 (intervalEnd 1)
    rw [hL_pos, intervalEnd_val, NNReal.coe_one, Real.dist_eq, sub_zero] at hlt
    norm_num at hlt
  have hne_neg : levelCrossingList 1 zero_lt_one L_neg 0 ≠ [] := by
    intro hnil
    have hsp := levelCrossingList_spec 1 zero_lt_one L_neg 0
    rw [isLevelCrossingList_def 1 L_neg 0 _, hnil] at hsp
    have hlt := hsp.2.1 (intervalEnd 1)
    rw [hL_neg, intervalEnd_val, NNReal.coe_one, Real.dist_eq, sub_zero] at hlt
    norm_num at hlt
  have hk_pos : 0 < (levelCrossingList 1 zero_lt_one L_pos 0).length :=
    List.length_pos_of_ne_nil hne_pos
  have hk_neg : 0 < (levelCrossingList 1 zero_lt_one L_neg 0).length :=
    List.length_pos_of_ne_nil hne_neg
  obtain ⟨ht_pos, _, _, _, hlaw_pos⟩ :=
    pixelMachine_event_generation_law zero_lt_one I_pos 0 .neg hk_pos
  obtain ⟨ht_neg, _, _, _, hlaw_neg⟩ :=
    pixelMachine_event_generation_law zero_lt_one I_neg 0 .pos hk_neg
  have href_pos : levelCrossingLastRef 1 zero_lt_one L_pos 0
      (levelCrossingList 1 zero_lt_one L_pos 0)[0].1 = 0 := by
    have hsp := levelCrossingList_spec 1 zero_lt_one L_pos 0
    rw [isLevelCrossingList_def 1 L_pos 0 _] at hsp
    rw [levelCrossingLastRef_def, filter_lt_getLast_of_pairwise hsp.1 0 hk_pos]
  have href_neg : levelCrossingLastRef 1 zero_lt_one L_neg 0
      (levelCrossingList 1 zero_lt_one L_neg 0)[0].1 = 0 := by
    have hsp := levelCrossingList_spec 1 zero_lt_one L_neg 0
    rw [isLevelCrossingList_def 1 L_neg 0 _] at hsp
    rw [levelCrossingLastRef_def, filter_lt_getLast_of_pairwise hsp.1 0 hk_neg]
  have hzero_pos : dist (L_pos.1 (intervalZero 1)) 0 < 1 := by
    rw [hL_pos, intervalZero_val]; norm_num
  have hzero_neg : dist (L_neg.1 (intervalZero 1)) 0 < 1 := by
    rw [hL_neg, intervalZero_val]; norm_num
  obtain ⟨ht0_pos, hΔ_pos, _⟩ := hlaw_pos (Or.inr hzero_pos)
  obtain ⟨ht0_neg, hΔ_neg, _⟩ := hlaw_neg (Or.inr hzero_neg)
  have hlog_pos : Real.log (I_pos.1 (levelCrossingList 1 zero_lt_one L_pos 0)[0]) =
      (2 : ℝ) * (levelCrossingList 1 zero_lt_one L_pos 0)[0].1 := by
    dsimp [I_pos]; exact Real.log_exp _
  have hlog_neg : Real.log (I_neg.1 (levelCrossingList 1 zero_lt_one L_neg 0)[0]) =
      (-2 : ℝ) * (levelCrossingList 1 zero_lt_one L_neg 0)[0].1 := by
    dsimp [I_neg]; exact Real.log_exp _
  rw [href_pos, hlog_pos, sub_zero] at hΔ_pos
  rw [href_neg, hlog_neg, sub_zero] at hΔ_neg
  have hp_pos : ((pixelMachine 1 zero_lt_one).fout.hom.app (op (IntervalCat.mk 1))
      (mkPixelSection 1 zero_lt_one I_pos 0 (0, .neg))).val
      (levelCrossingList 1 zero_lt_one L_pos 0)[0].1 ht_pos = .pos := by
    cases h : ((pixelMachine 1 zero_lt_one).fout.hom.app (op (IntervalCat.mk 1))
        (mkPixelSection 1 zero_lt_one I_pos 0 (0, .neg))).val
        (levelCrossingList 1 zero_lt_one L_pos 0)[0].1 ht_pos with
    | neg => rw [h, Polarity.toReal_neg] at hΔ_pos; norm_num at hΔ_pos; linarith [ht0_pos]
    | pos => rfl
  have hp_neg : ((pixelMachine 1 zero_lt_one).fout.hom.app (op (IntervalCat.mk 1))
      (mkPixelSection 1 zero_lt_one I_neg 0 (0, .pos))).val
      (levelCrossingList 1 zero_lt_one L_neg 0)[0].1 ht_neg = .neg := by
    cases h : ((pixelMachine 1 zero_lt_one).fout.hom.app (op (IntervalCat.mk 1))
        (mkPixelSection 1 zero_lt_one I_neg 0 (0, .pos))).val
        (levelCrossingList 1 zero_lt_one L_neg 0)[0].1 ht_neg with
    | pos => rw [h, Polarity.toReal_pos] at hΔ_neg; norm_num at hΔ_neg; linarith [ht0_neg]
    | neg => rfl
  rw [hp_pos, Polarity.toReal_pos, mul_one] at hΔ_pos
  rw [hp_neg, Polarity.toReal_neg, mul_one] at hΔ_neg
  norm_num at hΔ_pos hΔ_neg
  have ht_eq_pos : (levelCrossingList 1 zero_lt_one L_pos 0)[0].1 = 1 / 2 := by linarith
  have ht_eq_neg : (levelCrossingList 1 zero_lt_one L_neg 0)[0].1 = 1 / 2 := by linarith
  have hpos_half : (1 / 2 : ℝ) ∈ ((pixelMachine 1 zero_lt_one).fout.hom.app
      (op (IntervalCat.mk 1)) (mkPixelSection 1 zero_lt_one I_pos 0 (0, .neg))).timestamps :=
    ht_eq_pos ▸ ht_pos
  have hneg_half : (1 / 2 : ℝ) ∈ ((pixelMachine 1 zero_lt_one).fout.hom.app
      (op (IntervalCat.mk 1)) (mkPixelSection 1 zero_lt_one I_neg 0 (0, .pos))).timestamps :=
    ht_eq_neg ▸ ht_neg
  refine ⟨I_pos, I_neg, hpos_half, hneg_half, ?_, ?_⟩
  · have hcong := EventStream.val_congr
      ((pixelMachine 1 zero_lt_one).fout.hom.app (op (IntervalCat.mk 1))
        (mkPixelSection 1 zero_lt_one I_pos 0 (0, .neg)))
      (h₁ := hpos_half) (h₂ := ht_pos) ht_eq_pos.symm
    exact hcong.trans hp_pos
  · have hcong := EventStream.val_congr
      ((pixelMachine 1 zero_lt_one).fout.hom.app (op (IntervalCat.mk 1))
        (mkPixelSection 1 zero_lt_one I_neg 0 (0, .pos)))
      (h₁ := hneg_half) (h₂ := ht_neg) ht_eq_neg.symm
    exact hcong.trans hp_neg

private lemma indexedEventProd_val_eq_of_eq {S Q : Type} {p₁ p₂ : IndexedEventProd S Q}
    (h : p₁ = p₂) {s : S} (h₁ : s ∈ p₁.support) (h₂ : s ∈ p₂.support) :
    p₁.val s h₁ = p₂.val s h₂ := by
  subst h; rfl

/-- Simultaneous multi-pixel event witness on `eventCamera (Fin 2) 1 zero_lt_one`: pixel `0`
(`exp (2t)`) fires `.pos` and pixel `1` (`exp (-2t)`) fires `.neg` simultaneously at `t = 1/2`.
-/
theorem eventCamera_exp_crossing_example :
    ∃ s : (eventCamera (Fin 2) 1 zero_lt_one).apex.obj.obj (op (IntervalCat.mk 1)),
      let out := (eventCamera (Fin 2) 1 zero_lt_one).fout.hom.app (op (IntervalCat.mk 1)) s
      ∃ ht : (1 / 2 : ℝ) ∈ out.timestamps,
        (out.val (1 / 2) ht).support = Finset.univ ∧
        ∃ h0 : (0 : Fin 2) ∈ (out.val (1 / 2) ht).support,
          ∃ h1 : (1 : Fin 2) ∈ (out.val (1 / 2) ht).support,
            (out.val (1 / 2) ht).val 0 h0 = .pos ∧
            (out.val (1 / 2) ht).val 1 h1 = .neg := by
  obtain ⟨I_pos, I_neg, hpos, hneg, hp_pos, hp_neg⟩ := pixelMachine_exp_crossing_example
  let s' : ∀ _ : Fin 2, (pixelMachine 1 zero_lt_one).apex.obj.obj (op (IntervalCat.mk 1)) :=
    fun i ↦ if i = 0 then mkPixelSection 1 zero_lt_one I_pos 0 (0, .neg)
      else mkPixelSection 1 zero_lt_one I_neg 0 (0, .pos)
  let s : (eventCamera (Fin 2) 1 zero_lt_one).apex.obj.obj (op (IntervalCat.mk 1)) := s'
  let fpx : ∀ _ : Fin 2, EventStream Polarity 1 :=
    fun i ↦ (pixelMachine 1 zero_lt_one).fout.hom.app (op (IntervalCat.mk 1)) (s' i)
  let out : EventStream (IndexedEventProd (Fin 2) Polarity) 1 :=
    (eventCamera (Fin 2) 1 zero_lt_one).fout.hom.app (op (IntervalCat.mk 1)) s
  have hout_eq : out = EventStream.mergePi fpx :=
    eventPiIsoIndexed_hom_app (Fin 2) Polarity (op (IntervalCat.mk 1)) fpx
  have hmem0 : (1 / 2 : ℝ) ∈ (fpx 0).timestamps := by simpa [fpx, s'] using hpos
  have hmem1 : (1 / 2 : ℝ) ∈ (fpx 1).timestamps := by simpa [fpx, s'] using hneg
  have ht_merge : (1 / 2 : ℝ) ∈ (EventStream.mergePi fpx).timestamps :=
    (EventStream.mem_mergePi_timestamps fpx (1 / 2)).mpr ⟨0, hmem0⟩
  have ht : (1 / 2 : ℝ) ∈ out.timestamps := hout_eq ▸ ht_merge
  have hout_val : out.val (1 / 2) ht = (EventStream.mergePi fpx).val (1 / 2) ht_merge :=
    eventStream_val_eq_of_eq hout_eq ht ht_merge
  have hsupp : (out.val (1 / 2) ht).support = Finset.univ := by
    rw [hout_val, EventStream.mergePi_val_support]
    ext i
    fin_cases i
    · exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem0⟩⟩
    · exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem1⟩⟩
  have h0 : (0 : Fin 2) ∈ (out.val (1 / 2) ht).support := hsupp ▸ Finset.mem_univ 0
  have h1 : (1 : Fin 2) ∈ (out.val (1 / 2) ht).support := hsupp ▸ Finset.mem_univ 1
  have h0m : (0 : Fin 2) ∈ ((EventStream.mergePi fpx).val (1 / 2) ht_merge).support := by
    rw [← hout_val]; exact h0
  have h1m : (1 : Fin 2) ∈ ((EventStream.mergePi fpx).val (1 / 2) ht_merge).support := by
    rw [← hout_val]; exact h1
  refine ⟨s, ht, hsupp, h0, h1, ?_, ?_⟩
  · have hval0 := indexedEventProd_val_eq_of_eq hout_val h0 h0m
    rw [hval0, EventStream.mergePi_val_apply fpx (1 / 2) ht_merge 0 h0m hmem0]
    simpa [fpx, s'] using hp_pos
  · have hval1 := indexedEventProd_val_eq_of_eq hout_val h1 h1m
    rw [hval1, EventStream.mergePi_val_apply fpx (1 / 2) ht_merge 1 h1m hmem1]
    simpa [fpx, s'] using hp_neg

end EventCameraMachine

end Papers.arxiv_2005_04715
