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

public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Papers.arxiv_2005_04715.EventStream
public import Papers.arxiv_2005_04715.PositiveLipschitz

import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Samplers and Reconstructors

Period-$d$ sampler, $L$-level-crossing sampler, and zero-order-hold (ZOH) reconstructor from
Section 3 of Zardini–Spivak–Censi–Frazzoli (`arXiv:2005.04715v1`), under standard Lean axioms.

## Main declarations

* Period-$d$ sampler: `periodSamplerEvent`, `periodSampler`,
  `periodSampler_isInputTotal`, `periodSampler_isInputDeterministic`,
  `periodSampler_not_isInertial_real`, `periodSampler_natural`, `isClockTickSet_empty_of_nonpos`.
* $L$-level-crossing sampler: `levelCrossing_nonpos_all_ge`,
  `IsLevelCrossingList`, `isLevelCrossingList_unique`, `levelCrossingList`,
  `levelCrossingList_spec`, `levelCrossingLastRef`, `levelCrossingList_restrict`,
  `LevelCrossingSection`, `levelCrossingPresheaf`, `levelCrossingSheaf`, `levelCrossingSampler`,
  `levelCrossingSampler_isInputTotal`, `levelCrossingSampler_isInputDeterministic`,
  `levelCrossingSampler_not_isInertial_real`, `naiveLevelCrossingEvent`,
  `naiveLevelCrossing_not_natural`.
* ZOH reconstructor: `zohFun`,
  `zohFun_piecewise_eq`, `reconstructor_index_erratum_witness`, `zohFun_measurable`,
  `zohLastBefore`, `zohFun_restrict`, `ZohSection`, `zohPresheaf`, `zohSheaf`, `reconstructor`,
  `reconstructorTrivial`, `zohMap`, `rawMap`, `reconstructor_natural`,
  `reconstructor_not_continuous_real`, `reconstructor_isInputTotal`,
  `reconstructor_isInputDeterministic`.

## Source correspondence

* Section 3, Definition  (`chapters/30_event.tex` lines 148–163):
  `periodSamplerEvent`, `periodSampler`, `periodSampler_isInputTotal`,
  `periodSampler_isInputDeterministic`, `periodSampler_not_isInertial_real`,
  `periodSampler_natural`, `isClockTickSet_empty_of_nonpos`.
* Section 3, Definition  (`chapters/30_event.tex` lines 165–184):
  `levelCrossing_nonpos_all_ge`, `IsLevelCrossingList`, `isLevelCrossingList_unique`,
  `levelCrossingList`, `levelCrossingList_spec`, `levelCrossingLastRef`,
  `levelCrossingList_restrict`, `LevelCrossingSection`, `levelCrossingPresheaf`,
  `levelCrossingSheaf`, `levelCrossingSampler`, `levelCrossingSampler_isInputTotal`,
  `levelCrossingSampler_isInputDeterministic`, `levelCrossingSampler_not_isInertial_real`,
  `naiveLevelCrossingEvent`, `naiveLevelCrossing_not_natural`.
* Section 3, Definition  (`chapters/30_event.tex` lines 186–210):
  `zohFun`, `zohFun_piecewise_eq`, `reconstructor_index_erratum_witness`, `zohFun_measurable`,
  `zohLastBefore`, `zohFun_restrict`, `ZohSection`, `zohPresheaf`, `zohSheaf`, `reconstructor`,
  `reconstructorTrivial`, `reconstructor_natural`, `reconstructor_not_continuous_real`,
  `reconstructor_isInputTotal`, `reconstructor_isInputDeterministic`.

## Formalization Notes

* : $d \le 0$ admits no tick set (`isClockTickSet_empty_of_nonpos`).
* : $L \le 0$ triggers everywhere (`levelCrossing_nonpos_all_ge`);
  constant $a_0$ fails naturality (`naiveLevelCrossing_not_natural`).
* : $i \in \{2, \dots, n - 1\}$ omits $[s_1, s_2)$
  (`reconstructor_index_erratum_witness`).
-/

public section
noncomputable section
open scoped NNReal Topology
namespace Papers.arxiv_2005_04715
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory Opposite

private lemma eventStream_val_eq_of_eq {A : Type*} {ℓ : ℝ≥0} {e₁ e₂ : EventStream A ℓ}
    (h : e₁ = e₂) {t : ℝ} (h₁ : t ∈ e₁.timestamps) (h₂ : t ∈ e₂.timestamps) :
    e₁.val t h₁ = e₂.val t h₂ := by subst h; rfl

/-! ### 1. Period-$d$ Sampler -/
section PeriodDSampler
universe u

/-- Output event stream of the period-$d$ sampler at phase `θ` and continuous stream `a`. -/
def periodSamplerEvent {A : Type u} [TopologicalSpace A] {d : ℝ} (hd : 0 < d) {ℓ : ℝ≥0}
    (θ : AddCircle d) (a : C(IntervalSubtype ℓ, A)) : EventStream A ℓ where
  timestamps := clockTicks d hd ℓ θ
  timestamps_mem t ht := ((mem_clockTicks_iff hd ℓ θ t).mp ht).1
  val t ht := a ⟨t, ((mem_clockTicks_iff hd ℓ θ t).mp ht).1⟩

lemma periodSamplerEvent_def {A : Type u} [TopologicalSpace A] {d : ℝ} (hd : 0 < d) {ℓ : ℝ≥0}
    (θ : AddCircle d) (a : C(IntervalSubtype ℓ, A)) : periodSamplerEvent hd θ a =
      ⟨clockTicks d hd ℓ θ, fun t ht ↦ ((mem_clockTicks_iff hd ℓ θ t).mp ht).1,
        fun t ht ↦ a ⟨t, ((mem_clockTicks_iff hd ℓ θ t).mp ht).1⟩⟩ := by rfl
@[simp] lemma periodSamplerEvent_timestamps {A : Type u} [TopologicalSpace A] {d : ℝ}
    (hd : 0 < d) {ℓ : ℝ≥0} (θ : AddCircle d) (a : C(IntervalSubtype ℓ, A)) :
    (periodSamplerEvent hd θ a).timestamps = clockTicks d hd ℓ θ := by rfl
@[simp] lemma periodSamplerEvent_val {A : Type u} [TopologicalSpace A] {d : ℝ} (hd : 0 < d)
    {ℓ : ℝ≥0} (θ : AddCircle d) (a : C(IntervalSubtype ℓ, A)) {t : ℝ}
    (ht : t ∈ (periodSamplerEvent hd θ a).timestamps) : (periodSamplerEvent hd θ a).val t ht =
      a ⟨t, ((mem_clockTicks_iff hd ℓ θ t).mp (by simpa using ht)).1⟩ := by rfl

private lemma periodSamplerEvent_restrict {A : Type u} [TopologicalSpace A] {d : ℝ} (hd : 0 < d)
    {ℓ ℓ' : ℝ≥0} (α : ℝ≥0) (hα : α + ℓ' ≤ ℓ) (θ : AddCircle d) (a : C(IntervalSubtype ℓ, A)) :
    periodSamplerEvent hd (θ - ((α : ℝ) : AddCircle d))
        (a.comp ⟨intervalIncl α hα, continuous_intervalIncl α hα⟩) =
      (periodSamplerEvent hd θ a).restrict α hα := by
  ext t h₁ h₂
  · simp only [periodSamplerEvent_timestamps, mem_clockTicks_iff,
      EventStream.mem_restrict_timestamps, Set.mem_Icc, AddCircle.coe_add]
    have hα' : (α : ℝ) + (ℓ' : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hα
    exact ⟨fun ⟨⟨ht0, htℓ'⟩, hθ⟩ ↦ ⟨⟨ht0, htℓ'⟩,
        ⟨⟨add_nonneg ht0 α.coe_nonneg, by linarith⟩, eq_sub_iff_add_eq.mp hθ⟩⟩,
      fun ⟨⟨ht0, htℓ'⟩, ⟨_, hθ⟩⟩ ↦ ⟨⟨ht0, htℓ'⟩, eq_sub_iff_add_eq.mpr hθ⟩⟩
  · simp only [periodSamplerEvent_val, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      EventStream.restrict_val]
    exact congrArg (⇑a) (Subtype.ext (add_comm (α : ℝ) t))

/-- The period-$d$ sampler machine. -/
@[expose] def periodSampler (A : Type u) [TopologicalSpace A] {d : ℝ} (hd : 0 < d) :
    Machine (contSheaf.{u} A) (eventSheaf.{u} A) where
  apex := clockSheaf.{u} d ⊗ contSheaf.{u} A
  fin := snd (clockSheaf.{u} d) (contSheaf.{u} A)
  fout := IntSheaf.homMk
    { app := fun _ ↦ ↾fun p ↦ periodSamplerEvent hd p.1.down p.2
      naturality := fun _ _ f ↦ by
        apply ConcreteCategory.hom_ext; intro p
        exact (periodSamplerEvent_restrict hd (IntervalHom.phase f.unop)
          (IntervalHom.le f.unop) p.1.down p.2).trans
          (eventPresheaf_map_apply A f (periodSamplerEvent hd p.1.down p.2)).symm }

lemma periodSampler_def (A : Type u) [TopologicalSpace A] {d : ℝ} (hd : 0 < d) :
    periodSampler A hd = ⟨clockSheaf.{u} d ⊗ contSheaf.{u} A,
      snd (clockSheaf.{u} d) (contSheaf.{u} A), (periodSampler A hd).fout⟩ := rfl
lemma periodSampler_apex (A : Type u) [TopologicalSpace A] {d : ℝ} (hd : 0 < d) :
    (periodSampler.{u} A hd).apex = clockSheaf.{u} d ⊗ contSheaf.{u} A := rfl
@[simp] lemma periodSampler_fin (A : Type u) [TopologicalSpace A] {d : ℝ} (hd : 0 < d) :
    (periodSampler.{u} A hd).fin = snd (clockSheaf.{u} d) (contSheaf.{u} A) := rfl
@[simp] lemma periodSampler_fout_app (A : Type u) [TopologicalSpace A] {d : ℝ} (hd : 0 < d)
    (x : IntervalCatᵒᵖ) (p : (clockSheaf.{u} d ⊗ contSheaf.{u} A).obj.obj x) :
    (periodSampler.{u} A hd).fout.hom.app x p = periodSamplerEvent hd p.1.down p.2 := rfl

/-- The period-$d$ sampler is input-total. -/
theorem periodSampler_isInputTotal (A : Type u) [TopologicalSpace A] {d : ℝ} (hd : 0 < d) :
    (periodSampler.{u} A hd).IsInputTotal := by
  rw [Machine.isInputTotal_iff, isTotalMorph_iff_forall_length]; intro ℓ ε s a' ha'
  refine ⟨(s.1, a'), _root_.Prod.ext (ULift.ext ?_) ha', rfl⟩
  change s.1.down - (((IntervalHom.leftIncl ℓ ε).phase : ℝ) : AddCircle d) = s.1.down; simp

/-- The period-$d$ sampler is input-deterministic. -/
theorem periodSampler_isInputDeterministic (A : Type u) [TopologicalSpace A] {d : ℝ}
    (hd : 0 < d) : (periodSampler.{u} A hd).IsInputDeterministic := by
  rw [Machine.isInputDeterministic_iff, isDeterministicMorph_iff_forall_length]
  intro ℓ ε s₁ s₂ hl hr
  have h1 := congrArg Prod.fst hl
  change ULift.up (s₁.1.down - (((IntervalHom.leftIncl ℓ ε).phase : ℝ) : AddCircle d)) =
    ULift.up (s₂.1.down - (((IntervalHom.leftIncl ℓ ε).phase : ℝ) : AddCircle d)) at h1
  simp only [IntervalHom.leftIncl_phase, NNReal.coe_zero, AddCircle.coe_zero, sub_zero] at h1
  exact _root_.Prod.ext (ULift.ext (congrArg ULift.down h1)) hr

/-- The period-$1$ sampler on `ℝ` is not inertial. -/
theorem periodSampler_not_isInertial_real : ¬ (periodSampler.{0} ℝ zero_lt_one).IsInertial := by
  rw [Machine.isInertial_iff, isInertialMorph_iff]; rintro ⟨ε, hε, hinert⟩
  rw [isEpsInertialMorph_iff] at hinert; obtain ⟨pBar, hpBar⟩ := hinert
  let θ : ULift.{0} (AddCircle (1 : ℝ)) := ULift.up ((ε : ℝ) : AddCircle (1 : ℝ))
  let a₁ : C(IntervalSubtype (0 + ε), ℝ) := ContinuousMap.const _ 0
  let a₂ : C(IntervalSubtype (0 + ε), ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  let s₁ : (periodSampler.{0} ℝ zero_lt_one).apex.obj.obj (op (IntervalCat.mk (0 + ε))) :=
    (θ, a₁)
  let s₂ : (periodSampler.{0} ℝ zero_lt_one).apex.obj.obj (op (IntervalCat.mk (0 + ε))) :=
    (θ, a₂)
  have hagree : (periodSampler.{0} ℝ zero_lt_one).apex.obj.map (IntervalHom.leftIncl 0 ε).op s₁ =
      (periodSampler.{0} ℝ zero_lt_one).apex.obj.map (IntervalHom.leftIncl 0 ε).op s₂ := by
    refine _root_.Prod.ext rfl (ContinuousMap.ext fun t ↦ ?_)
    change a₁ (intervalIncl 0 (by simp) t) = a₂ (intervalIncl 0 (by simp) t)
    rw [intervalZero_eq_zero (t := t)]; change (0 : ℝ) = (0 : ℝ≥0) + (0 : ℝ); simp
  have hout := IsEpsInertialMorph.app_add_eq_of_le hpBar (ℓ := 0) (δ := ε) le_rfl s₁
  have hout' := IsEpsInertialMorph.app_add_eq_of_le hpBar (ℓ := 0) (δ := ε) le_rfl s₂
  rw [hagree] at hout
  have hmem : (ε : ℝ) ∈ (periodSamplerEvent zero_lt_one θ.down a₁).timestamps :=
    (mem_clockTicks_iff zero_lt_one (0 + ε) θ.down (ε : ℝ)).mpr ⟨⟨ε.coe_nonneg, by simp⟩, rfl⟩
  have hval := eventStream_val_eq_of_eq (hout.trans hout'.symm) hmem hmem
  change (0 : ℝ) = (ε : ℝ) at hval; exact (NNReal.coe_pos.mpr hε).ne hval

/-- Naturality of the period-$d$ sampler with respect to continuous maps `f : C(A, B)`. -/
theorem periodSampler_natural {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    {d : ℝ} (hd : 0 < d) (f : C(A, B)) : (periodSampler.{u} A hd).fout ≫ eventMap f =
      (𝟙 (clockSheaf.{u} d) ⊗ₘ contMap f) ≫ (periodSampler.{u} B hd).fout := by
  apply IntSheaf.hom_ext; intro ℓ; apply ConcreteCategory.hom_ext; intro p
  let a : C(IntervalSubtype ℓ, A) := p.2
  let b : C(IntervalSubtype ℓ, B) := (contMap f).hom.app (op (IntervalCat.mk ℓ)) a
  have hb : b = f.comp a := contMap_app f (op (IntervalCat.mk ℓ)) a
  change (periodSamplerEvent hd p.1.down a).map f = periodSamplerEvent hd p.1.down b
  rw [hb]; ext t h₁ h₂
  · simp
  · have ht : t ∈ (periodSamplerEvent hd p.1.down a).timestamps := by simpa using h₁
    exact (eventStream_val_eq_of_eq (EventStream.map_def (⇑f) _) h₁ ht).trans rfl

/-- Erratum witness for : no period-$d$ tick set exists when `d ≤ 0`. -/
theorem isClockTickSet_empty_of_nonpos {d : ℝ} (hd : d ≤ 0) (ℓ : ℝ≥0) (φ : Finset ℝ) :
    ¬ IsClockTickSet d ℓ φ := by
  rw [isClockTickSet_def]; rintro ⟨θ, hθ0, hθd, _⟩; linarith

end PeriodDSampler

/-! ### 2. $L$-Level-Crossing Sampler -/
section LevelCrossingSampler
universe u

/-- Erratum witness for : when `L ≤ 0`, every `t : IntervalSubtype ℓ`
satisfies `L ≤ dist (c.1 t) a₀`. -/
theorem levelCrossing_nonpos_all_ge {L : ℝ} (hL : L ≤ 0) {A : Type u} [PseudoMetricSpace A]
    {ℓ : ℝ≥0} (c : LipschitzStream A ℓ) (a₀ : A) (t : IntervalSubtype ℓ) :
    L ≤ dist (c.1 t) a₀ := le_trans hL dist_nonneg

private def IsLevelCrossingTail {A : Type u} [PseudoMetricSpace A] (L : ℝ) {ℓ : ℝ≥0}
    (c : LipschitzStream A ℓ) : IntervalSubtype ℓ → List (IntervalSubtype ℓ) → Prop
  | t, [] => ∀ s : IntervalSubtype ℓ, t ≤ s → dist (c.1 s) (c.1 t) < L
  | t, t' :: rest => t < t' ∧ L ≤ dist (c.1 t') (c.1 t) ∧
      (∀ s : IntervalSubtype ℓ, t ≤ s → s < t' → dist (c.1 s) (c.1 t) < L) ∧
      IsLevelCrossingTail L c t' rest

private lemma isLevelCrossingTail_unique {A : Type u} [PseudoMetricSpace A] {L : ℝ} {ℓ : ℝ≥0}
    {c : LipschitzStream A ℓ} {t : IntervalSubtype ℓ} {xs ys : List (IntervalSubtype ℓ)}
    (hx : IsLevelCrossingTail L c t xs) (hy : IsLevelCrossingTail L c t ys) : xs = ys := by
  induction xs generalizing t ys with
  | nil => cases ys with
    | nil => rfl | cons y _ => exact False.elim (not_le_of_gt (hx y hy.1.le) hy.2.1)
  | cons x xs' ih => cases ys with
    | nil => exact False.elim (not_le_of_gt (hy x hx.1.le) hx.2.1)
    | cons y ys' =>
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · exact False.elim (not_le_of_gt (hy.2.2.1 x hx.1.le hxy) hx.2.1)
      · exact congrArg (x :: ·) (ih hx.2.2.2 hy.2.2.2)
      · exact False.elim (not_le_of_gt (hx.2.2.1 y hy.1.le hyx) hy.2.1)

/-- Unique specification of the $L$-level-crossing timestamp list of `(c, a₀)` on `[0, ℓ]`. -/
def IsLevelCrossingList (L : ℝ) {A : Type u} [PseudoMetricSpace A] {ℓ : ℝ≥0}
    (c : LipschitzStream A ℓ) (a₀ : A) (ts : List (IntervalSubtype ℓ)) : Prop :=
  ts.Pairwise (· < ·) ∧ (match ts with
    | [] => ∀ t, dist (c.1 t) a₀ < L
    | t₁ :: _ => L ≤ dist (c.1 t₁) a₀ ∧ ∀ t, t < t₁ → dist (c.1 t) a₀ < L) ∧
  (∀ (i : ℕ) (h : i + 1 < ts.length), L ≤ dist (c.1 ts[i + 1]) (c.1 ts[i]) ∧
    ∀ t, ts[i] ≤ t → t < ts[i + 1] → dist (c.1 t) (c.1 ts[i]) < L) ∧
  (∀ tₙ ∈ ts.getLast?, ∀ t, tₙ ≤ t → dist (c.1 t) (c.1 tₙ) < L)

lemma isLevelCrossingList_def (L : ℝ) {A : Type u} [PseudoMetricSpace A] {ℓ : ℝ≥0}
    (c : LipschitzStream A ℓ) (a₀ : A) (ts : List (IntervalSubtype ℓ)) :
    IsLevelCrossingList L c a₀ ts = (ts.Pairwise (· < ·) ∧ (match ts with
      | [] => ∀ t, dist (c.1 t) a₀ < L
      | t₁ :: _ => L ≤ dist (c.1 t₁) a₀ ∧ ∀ t, t < t₁ → dist (c.1 t) a₀ < L) ∧
      (∀ (i : ℕ) (h : i + 1 < ts.length), L ≤ dist (c.1 ts[i + 1]) (c.1 ts[i]) ∧
        ∀ t, ts[i] ≤ t → t < ts[i + 1] → dist (c.1 t) (c.1 ts[i]) < L) ∧
      (∀ tₙ ∈ ts.getLast?, ∀ t, tₙ ≤ t → dist (c.1 t) (c.1 tₙ) < L)) := by rfl

private lemma isLevelCrossingTail_iff {A : Type u} [PseudoMetricSpace A] {L : ℝ} {ℓ : ℝ≥0}
    {c : LipschitzStream A ℓ} (t : IntervalSubtype ℓ) (rest : List (IntervalSubtype ℓ)) :
    IsLevelCrossingTail L c t rest ↔ (t :: rest).Pairwise (· < ·) ∧
      (∀ (i : ℕ) (h : i + 1 < (t :: rest).length),
        L ≤ dist (c.1 (t :: rest)[i + 1]) (c.1 (t :: rest)[i]) ∧
        ∀ s, (t :: rest)[i] ≤ s → s < (t :: rest)[i + 1] →
          dist (c.1 s) (c.1 (t :: rest)[i]) < L) ∧
      (∀ tₙ ∈ (t :: rest).getLast?, ∀ s, tₙ ≤ s → dist (c.1 s) (c.1 tₙ) < L) := by
  induction rest generalizing t with
  | nil => simp [IsLevelCrossingTail]
  | cons t' rest' ih =>
    refine ⟨fun ⟨hlt, hge, hseg, htail⟩ ↦ ?_, fun ⟨hpw, hstep, hlast⟩ ↦ ?_⟩
    · obtain ⟨hpw, hstep, hlast⟩ := (ih t').mp htail
      refine ⟨List.pairwise_cons.mpr ⟨fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ hlt)
          (fun hx' ↦ lt_trans hlt ((List.pairwise_cons.mp hpw).1 x hx')), hpw⟩,
        fun | 0, _ => ⟨hge, hseg⟩ | k + 1, hk => hstep k (by simp at hk ⊢; omega),
        by simpa [List.getLast?_cons_cons] using hlast⟩
    · have hpw' := List.pairwise_cons.mp hpw; have h0 := hstep 0 (by simp)
      exact ⟨hpw'.1 t' List.mem_cons_self, h0.1, h0.2, (ih t').mpr ⟨hpw'.2,
        fun i hi ↦ hstep (i + 1) (Nat.succ_lt_succ hi),
        by simpa [List.getLast?_cons_cons] using hlast⟩⟩

private lemma isLevelCrossingList_iff_tail {A : Type u} [PseudoMetricSpace A] {L : ℝ} {ℓ : ℝ≥0}
    {c : LipschitzStream A ℓ} {a₀ : A} (ts : List (IntervalSubtype ℓ)) :
    IsLevelCrossingList L c a₀ ts ↔ match ts with
      | [] => ∀ t, dist (c.1 t) a₀ < L
      | t₁ :: rest => L ≤ dist (c.1 t₁) a₀ ∧ (∀ t, t < t₁ → dist (c.1 t) a₀ < L) ∧
          IsLevelCrossingTail L c t₁ rest := by
  cases ts with
  | nil => simp [isLevelCrossingList_def]
  | cons t₁ rest => rw [isLevelCrossingList_def]; dsimp only; rw [isLevelCrossingTail_iff]; tauto

/-- Uniqueness of the $L$-level-crossing list satisfying `IsLevelCrossingList`. -/
theorem isLevelCrossingList_unique {L : ℝ} {A : Type u} [PseudoMetricSpace A] {ℓ : ℝ≥0}
    {c : LipschitzStream A ℓ} {a₀ : A} {ts₁ ts₂ : List (IntervalSubtype ℓ)}
    (h₁ : IsLevelCrossingList L c a₀ ts₁) (h₂ : IsLevelCrossingList L c a₀ ts₂) : ts₁ = ts₂ := by
  rw [isLevelCrossingList_iff_tail] at h₁ h₂
  cases ts₁ with
  | nil => cases ts₂ with | nil => rfl | cons t₂ _ => exact False.elim (not_le_of_gt (h₁ t₂) h₂.1)
  | cons t₁ rest₁ => cases ts₂ with
    | nil => exact False.elim (not_le_of_gt (h₂ t₁) h₁.1)
    | cons t₂ rest₂ =>
      rcases lt_trichotomy t₁ t₂ with h12 | rfl | h21
      · exact False.elim (not_le_of_gt (h₂.2.1 t₁ h12) h₁.1)
      · exact congrArg (t₁ :: ·) (isLevelCrossingTail_unique h₁.2.2 h₂.2.2)
      · exact False.elim (not_le_of_gt (h₁.2.1 t₂ h21) h₂.1)

private lemma exists_min_crossing {ℓ : ℝ≥0} {g : IntervalSubtype ℓ → ℝ} (hg : Continuous g)
    (tMin L : ℝ) (hne : ∃ t : IntervalSubtype ℓ, tMin ≤ t.1 ∧ L ≤ g t) : ∃ t₀ : IntervalSubtype ℓ,
      tMin ≤ t₀.1 ∧ L ≤ g t₀ ∧ ∀ t : IntervalSubtype ℓ, tMin ≤ t.1 → t < t₀ → g t < L := by
  let E : Set (IntervalSubtype ℓ) := { t | tMin ≤ t.1 ∧ L ≤ g t }
  have hS : IsCompact (Subtype.val '' E) := ((isCompact_iff_isCompact_univ.mp
    (isCompact_intervalSet ℓ)).of_isClosed_subset ((isClosed_Ici.preimage
      continuous_subtype_val).inter (isClosed_Ici.preimage hg)) (Set.subset_univ _)).image
      continuous_subtype_val
  obtain ⟨t₁, ht₁⟩ := hne
  have hB : BddBelow (Subtype.val '' E) := ⟨0, by rintro _ ⟨t, _, rfl⟩; exact t.2.1⟩
  obtain ⟨t₀, ht₀, _⟩ := hS.isClosed.csInf_mem ⟨t₁.1, t₁, ht₁, rfl⟩ hB
  refine ⟨t₀, ht₀.1, ht₀.2, fun t htMin hlt ↦ ?_⟩; by_contra hnot; push Not at hnot
  linarith [csInf_le hB ⟨t, ⟨htMin, hnot⟩, rfl⟩, show t.1 < t₀.1 from hlt]

private lemma min_crossing_step {A : Type u} [PseudoMetricSpace A] {L δ : ℝ} {ℓ : ℝ≥0}
    {c : LipschitzStream A ℓ} (hstep : ∀ u v : IntervalSubtype ℓ, L ≤ dist (c.1 u) (c.1 v) →
      δ ≤ dist u v) (curr t₀ : IntervalSubtype ℓ) (h1 : curr.1 ≤ t₀.1)
    (h2 : L ≤ dist (c.1 t₀) (c.1 curr)) : δ ≤ t₀.1 - curr.1 := by
  have hd : dist t₀ curr = t₀.1 - curr.1 := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)]
  linarith [hstep t₀ curr h2]

private noncomputable def levelCrossingTail (L : ℝ) {A : Type u} [PseudoMetricSpace A]
    {ℓ : ℝ≥0} (c : LipschitzStream A ℓ) (δ : ℝ) (hδ : 0 < δ)
    (hstep : ∀ t₁ t₂ : IntervalSubtype ℓ, L ≤ dist (c.1 t₁) (c.1 t₂) → δ ≤ dist t₁ t₂) :
    ∀ (fuel : ℕ) (curr : IntervalSubtype ℓ), (ℓ : ℝ) - curr.1 < (fuel : ℝ) * δ →
      List (IntervalSubtype ℓ)
  | 0, curr, hrem => False.elim (by simp at hrem; linarith [curr.2.2])
  | fuel + 1, curr, hrem =>
    have := Classical.propDecidable
    if hne : ∃ t : IntervalSubtype ℓ, curr.1 ≤ t.1 ∧ L ≤ dist (c.1 t) (c.1 curr) then
      let hc := exists_min_crossing (c.continuous.dist continuous_const) curr.1 L hne
      have hdiff := min_crossing_step hstep curr hc.choose hc.choose_spec.1 hc.choose_spec.2.1
      hc.choose :: levelCrossingTail L c δ hδ hstep fuel hc.choose
        (by push_cast at hrem; linarith)
    else []

private lemma levelCrossingTail_spec (L : ℝ) {A : Type u} [PseudoMetricSpace A] {ℓ : ℝ≥0}
    (c : LipschitzStream A ℓ) (δ : ℝ) (hδ : 0 < δ)
    (hstep : ∀ t₁ t₂ : IntervalSubtype ℓ, L ≤ dist (c.1 t₁) (c.1 t₂) → δ ≤ dist t₁ t₂)
    (fuel : ℕ) (curr : IntervalSubtype ℓ) (hrem : (ℓ : ℝ) - curr.1 < (fuel : ℝ) * δ) :
    IsLevelCrossingTail L c curr (levelCrossingTail L c δ hδ hstep fuel curr hrem) := by
  induction fuel generalizing curr with
  | zero => exact False.elim (by simp at hrem; linarith [curr.2.2])
  | succ fuel ih =>
    dsimp only [levelCrossingTail]; split_ifs with hne
    · set hc := exists_min_crossing (c.continuous.dist continuous_const) curr.1 L hne
      have hs := hc.choose_spec
      have hdiff := min_crossing_step hstep curr hc.choose hs.1 hs.2.1
      exact ⟨show curr < hc.choose from by change curr.1 < hc.choose.1; linarith,
        hs.2.1, fun s hcs hsn ↦ hs.2.2 s hcs hsn, ih hc.choose _⟩
    · intro s hcs; by_contra hnot; push Not at hnot; exact hne ⟨s, hcs, hnot⟩

/-- Constructs the unique strictly increasing list of $L$-level-crossing times of `(c, a₀)` on
`[0, ℓ]` for `L > 0`, terminating via the Lipschitz step bound `tᵢ₊₁ - tᵢ ≥ L / K'`. -/
noncomputable def levelCrossingList (L : ℝ) (hL : 0 < L) {A : Type u} [PseudoMetricSpace A]
    {ℓ : ℝ≥0} (c : LipschitzStream A ℓ) (a₀ : A) : List (IntervalSubtype ℓ) :=
  have := Classical.propDecidable
  if hne : ∃ t : IntervalSubtype ℓ, (0 : ℝ) ≤ t.1 ∧ L ≤ dist (c.1 t) a₀ then
    let hc := exists_min_crossing (c.continuous.dist continuous_const) 0 L hne
    let K : ℝ≥0 := ((isLipschitzFun_iff _).mp c.isLipschitz).choose
    have hK : LipschitzWith K c.1 := ((isLipschitzFun_iff _).mp c.isLipschitz).choose_spec
    let K' : ℝ := max (K : ℝ) 1
    have hK' : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let δ : ℝ := L / K'; have hδ : 0 < δ := div_pos hL hK'
    have hstep : ∀ u v : IntervalSubtype ℓ, L ≤ dist (c.1 u) (c.1 v) → δ ≤ dist u v :=
      fun u v huv ↦ (div_le_iff₀' hK').mpr (by
        have h1 := lipschitzWith_iff_dist_le_mul.mp hK u v
        have h2 := mul_le_mul_of_nonneg_right (le_max_left (K : ℝ) 1)
          (dist_nonneg (x := u) (y := v))
        linarith)
    let fuel : ℕ := Nat.floor ((ℓ : ℝ) / δ) + 1
    have hrem : (ℓ : ℝ) - hc.choose.1 < (fuel : ℝ) * δ := by
      have hfl : (ℓ : ℝ) / δ < (fuel : ℝ) := by
        dsimp [fuel]; push_cast; exact Nat.lt_floor_add_one _
      linarith [(div_lt_iff₀ hδ).mp hfl, hc.choose.2.1]
    hc.choose :: levelCrossingTail L c δ hδ hstep fuel hc.choose hrem
  else []

/-- `levelCrossingList L hL c a₀` satisfies `IsLevelCrossingList L c a₀`. -/
theorem levelCrossingList_spec (L : ℝ) (hL : 0 < L) {A : Type u} [PseudoMetricSpace A]
    {ℓ : ℝ≥0} (c : LipschitzStream A ℓ) (a₀ : A) :
    IsLevelCrossingList L c a₀ (levelCrossingList L hL c a₀) := by
  rw [isLevelCrossingList_iff_tail]; dsimp only [levelCrossingList]; split_ifs with hne
  · set hc := exists_min_crossing (c.continuous.dist continuous_const) 0 L hne
    exact ⟨hc.choose_spec.2.1, fun t hlt ↦ hc.choose_spec.2.2 t t.2.1 hlt,
      levelCrossingTail_spec L c _ _ _ _ hc.choose _⟩
  · intro t; by_contra hnot; push Not at hnot; exact hne ⟨t, t.2.1, hnot⟩

/-- Reference state just before `a`: `c.1 t_k` at the last crossing strictly before `a`, or `a₀`
if no crossing occurs strictly before `a`. -/
noncomputable def levelCrossingLastRef (L : ℝ) (hL : 0 < L) {A : Type u} [PseudoMetricSpace A]
    {ℓ : ℝ≥0} (c : LipschitzStream A ℓ) (a₀ : A) (a : ℝ) : A :=
  match ((levelCrossingList L hL c a₀).filter (fun t ↦ t.1 < a)).getLast? with
  | some t => c.1 t | none => a₀

lemma levelCrossingLastRef_def (L : ℝ) (hL : 0 < L) {A : Type u} [PseudoMetricSpace A]
    {ℓ : ℝ≥0} (c : LipschitzStream A ℓ) (a₀ : A) (a : ℝ) : levelCrossingLastRef L hL c a₀ a =
      match ((levelCrossingList L hL c a₀).filter (fun t ↦ t.1 < a)).getLast? with
      | some t => c.1 t | none => a₀ := by rfl

@[simp] lemma levelCrossingLastRef_of_le_zero (L : ℝ) (hL : 0 < L) {A : Type u}
    [PseudoMetricSpace A] {ℓ : ℝ≥0} (c : LipschitzStream A ℓ) (a₀ : A) {a : ℝ} (ha : a ≤ 0) :
    levelCrossingLastRef L hL c a₀ a = a₀ := by
  have hfilt : (levelCrossingList L hL c a₀).filter (fun t ↦ t.1 < a) = [] :=
    List.filter_eq_nil_iff.mpr fun t _ ht ↦ by simp at ht; linarith [t.2.1]
  rw [levelCrossingLastRef_def, hfilt, List.getLast?_nil]

private def shiftSub {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (t : IntervalSubtype ℓ)
    (h : (a : ℝ) ≤ t.1 ∧ t.1 ≤ (a : ℝ) + (ℓ' : ℝ)) : IntervalSubtype ℓ' :=
  ⟨t.1 - (a : ℝ), sub_nonneg.mpr h.1, sub_le_iff_le_add'.mpr h.2⟩

@[simp] private lemma shiftSub_val {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (t : IntervalSubtype ℓ)
    (h : (a : ℝ) ≤ t.1 ∧ t.1 ≤ (a : ℝ) + (ℓ' : ℝ)) : (shiftSub a t h).1 = t.1 - (a : ℝ) := rfl

@[simp] private lemma intervalIncl_shiftSub {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ)
    (t : IntervalSubtype ℓ) (h : (a : ℝ) ≤ t.1 ∧ t.1 ≤ (a : ℝ) + (ℓ' : ℝ)) :
    intervalIncl a ha (shiftSub a t h) = t := by ext; simp

/-- Filters a timestamp list in `[0, ℓ]` to `[a, a + ℓ']` and shifts by `-a` into `[0, ℓ']`. -/
noncomputable def restrictIntervalList {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (_ha : a + ℓ' ≤ ℓ)
    (ts : List (IntervalSubtype ℓ)) : List (IntervalSubtype ℓ') :=
  have := Classical.propDecidable
  ts.filterMap fun t ↦ if h : (a : ℝ) ≤ t.1 ∧ t.1 ≤ (a : ℝ) + (ℓ' : ℝ) then
    some (shiftSub a t h) else none

private lemma restrictIntervalList_eq_nil {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ)
    {L : List (IntervalSubtype ℓ)} (h : ∀ t ∈ L, ¬ ((a : ℝ) ≤ t.1 ∧ t.1 ≤ (a : ℝ) + (ℓ' : ℝ))) :
    restrictIntervalList a ha L = [] := by
  dsimp only [restrictIntervalList]; rw [List.filterMap_eq_nil_iff]; intro t ht
  exact dite_eq_right_of_eq_false (eq_false (h t ht))

private lemma restrictIntervalList_append {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ)
    (xs ys : List (IntervalSubtype ℓ)) :
    restrictIntervalList a ha (xs ++ ys) =
      restrictIntervalList a ha xs ++ restrictIntervalList a ha ys := List.filterMap_append

private lemma mem_restrictIntervalList_iff {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ)
    (ts : List (IntervalSubtype ℓ)) (t' : IntervalSubtype ℓ') :
    t' ∈ restrictIntervalList a ha ts ↔ intervalIncl a ha t' ∈ ts := by
  simp only [restrictIntervalList, List.mem_filterMap]; constructor
  · rintro ⟨t, ht, hite⟩; split_ifs at hite with h
    · cases hite; convert ht; ext; simp
  · intro h; refine ⟨intervalIncl a ha t', h, ?_⟩
    rw [dite_eq_left_of_eq_true (eq_true ⟨by simp [t'.2.1], by simp [t'.2.2]⟩)]
    congr 1; ext; simp

private lemma list_filter_split {α : Type*} {R : α → α → Prop} {P : α → Bool}
    (hmono : ∀ ⦃x y⦄, R x y → P y = true → P x = true) :
    ∀ {L : List α}, L.Pairwise R → L = L.filter P ++ L.filter (fun x ↦ !P x)
  | [], _ => rfl
  | x :: xs, hpw => by
    have hpw' := List.pairwise_cons.mp hpw
    cases hx : P x
    · have hnil : xs.filter P = [] := List.filter_eq_nil_iff.mpr fun y hy hPy ↦
        False.elim (by have := hmono (hpw'.1 y hy) hPy; simp [hx] at this)
      have hrest : xs.filter (fun y ↦ !P y) = xs := List.filter_eq_self.mpr fun y hy ↦ by
        cases hPy : P y
        · rfl
        · exact False.elim (by have := hmono (hpw'.1 y hy) hPy; simp [hx] at this)
      simp only [List.filter, hx, Bool.not_false, hnil, hrest, List.nil_append]
    · simp only [List.filter, hx, Bool.not_true, List.cons_append]
      exact congrArg (x :: ·) (list_filter_split hmono hpw'.2)

private lemma isLevelCrossingTail_split {L : ℝ} {A : Type u} [PseudoMetricSpace A] {ℓ : ℝ≥0}
    {c : LipschitzStream A ℓ} {a : ℝ} :
    ∀ (pref rest : List (IntervalSubtype ℓ)) (p : IntervalSubtype ℓ),
      p.1 < a → (∀ t ∈ pref, t.1 < a) → (∀ t ∈ rest, a ≤ t.1) →
      IsLevelCrossingTail L c p (pref ++ rest) →
      match rest with
      | [] => ∀ t : IntervalSubtype ℓ, a ≤ t.1 → dist (c.1 t) (c.1 (pref.getLast?.getD p)) < L
      | t₁ :: rest' => L ≤ dist (c.1 t₁) (c.1 (pref.getLast?.getD p)) ∧
          (∀ t : IntervalSubtype ℓ, a ≤ t.1 → t < t₁ →
            dist (c.1 t) (c.1 (pref.getLast?.getD p)) < L) ∧ IsLevelCrossingTail L c t₁ rest'
  | [], [], p, _, _, _, ht => fun t hat ↦ ht t (by change p.1 ≤ t.1; linarith)
  | [], _ :: _, p, _, _, _, ht =>
    ⟨ht.2.1, fun t _ ht₁ ↦ ht.2.2.1 t (by change p.1 ≤ t.1; linarith) ht₁, ht.2.2.2⟩
  | x :: pref', rest, p, _, hp, hr, ht => by
    have hget : (x :: pref').getLast?.getD p = pref'.getLast?.getD x := by
      cases pref' with
      | nil => rfl
      | cons y ys =>
        rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil y ys)]; rfl
    rw [hget]
    exact isLevelCrossingTail_split pref' rest x (hp x List.mem_cons_self)
      (fun t h ↦ hp t (List.mem_cons_of_mem x h)) hr ht.2.2.2

private lemma isLevelCrossingTail_restrict {L : ℝ} {A : Type u} [PseudoMetricSpace A]
    {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ) (c : LipschitzStream A ℓ)
    (suff : List (IntervalSubtype ℓ)) (hsuff : ∀ t ∈ suff, (a : ℝ) + (ℓ' : ℝ) < t.1) :
    ∀ (midTail : List (IntervalSubtype ℓ)) (t : IntervalSubtype ℓ)
      (ht : (a : ℝ) ≤ t.1 ∧ t.1 ≤ (a : ℝ) + (ℓ' : ℝ)),
      (∀ u ∈ midTail, (a : ℝ) ≤ u.1 ∧ u.1 ≤ (a : ℝ) + (ℓ' : ℝ)) →
      IsLevelCrossingTail L c t (midTail ++ suff) →
      IsLevelCrossingTail L ((lipschitzSheaf A).obj.map (IntervalHom.mk' a ha).op c)
        (shiftSub a t ht) (restrictIntervalList a ha midTail)
  | [], t, ht, _, htail => by
    change IsLevelCrossingTail _ _ _ []; intro s' hs'
    have hincl : t ≤ intervalIncl a ha s' := by
      change t.1 ≤ (a : ℝ) + s'.1; have : t.1 - (a : ℝ) ≤ s'.1 := hs'; linarith
    change dist (c.1 (intervalIncl a ha s')) (c.1 (intervalIncl a ha (shiftSub a t ht))) < L
    rw [intervalIncl_shiftSub]; cases suff with
    | nil => exact htail (intervalIncl a ha s') hincl
    | cons s₀ _ =>
      have hs₀ := hsuff s₀ List.mem_cons_self
      exact htail.2.2.1 (intervalIncl a ha s') hincl
        (show intervalIncl a ha s' < s₀ from by change (a : ℝ) + s'.1 < s₀.1; linarith [s'.2.2])
  | t₂ :: midTail', t, ht, hmid, htail => by
    have ht₂ := hmid t₂ List.mem_cons_self
    have hcons : restrictIntervalList a ha (t₂ :: midTail') =
        shiftSub a t₂ ht₂ :: restrictIntervalList a ha midTail' := by
      dsimp only [restrictIntervalList]; rw [List.filterMap_cons]; split_ifs; rfl
    rw [hcons]
    refine ⟨by change t.1 - (a : ℝ) < t₂.1 - (a : ℝ); linarith [show t.1 < t₂.1 from htail.1],
      ?_, fun s' hts' hs't₂ ↦ ?_, isLevelCrossingTail_restrict a ha c suff hsuff midTail' t₂ ht₂
        (fun u hu ↦ hmid u (List.mem_cons_of_mem t₂ hu)) htail.2.2.2⟩
    · change L ≤ dist (c.1 (intervalIncl a ha (shiftSub a t₂ ht₂)))
        (c.1 (intervalIncl a ha (shiftSub a t ht)))
      rw [intervalIncl_shiftSub, intervalIncl_shiftSub]; exact htail.2.1
    · change dist (c.1 (intervalIncl a ha s')) (c.1 (intervalIncl a ha (shiftSub a t ht))) < L
      rw [intervalIncl_shiftSub]
      exact htail.2.2.1 (intervalIncl a ha s')
        (show t ≤ intervalIncl a ha s' from by
          change t.1 ≤ (a : ℝ) + s'.1; have : t.1 - (a : ℝ) ≤ s'.1 := hts'; linarith)
        (show intervalIncl a ha s' < t₂ from by
          change (a : ℝ) + s'.1 < t₂.1; have : s'.1 < t₂.1 - (a : ℝ) := hs't₂; linarith)

/-- Shifting and restricting `levelCrossingList L hL c a₀` to `[a, a + ℓ']` agrees with
recomputing `levelCrossingList` on the restricted Lipschitz stream from `levelCrossingLastRef`. -/
theorem levelCrossingList_restrict (L : ℝ) (hL : 0 < L) {A : Type u} [PseudoMetricSpace A]
    {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ) (c : LipschitzStream A ℓ) (a₀ : A) :
    levelCrossingList L hL ((lipschitzSheaf A).obj.map (IntervalHom.mk' a ha).op c)
        (levelCrossingLastRef L hL c a₀ (a : ℝ)) =
      restrictIntervalList a ha (levelCrossingList L hL c a₀) := by
  let ts := levelCrossingList L hL c a₀
  let c' : LipschitzStream A ℓ' := (lipschitzSheaf A).obj.map (IntervalHom.mk' a ha).op c
  apply isLevelCrossingList_unique (levelCrossingList_spec L hL c' _)
  rw [isLevelCrossingList_iff_tail]
  have hspec := levelCrossingList_spec L hL c a₀
  have hpw : ts.Pairwise (· < ·) := (isLevelCrossingList_def L c a₀ ts ▸ hspec).1
  let P₁ : IntervalSubtype ℓ → Bool := fun t ↦ decide (t.1 < (a : ℝ))
  let P₂ : IntervalSubtype ℓ → Bool := fun t ↦ decide (t.1 ≤ (a : ℝ) + (ℓ' : ℝ))
  let pref := ts.filter P₁; let rest := ts.filter (fun t ↦ !P₁ t)
  let mid := rest.filter P₂; let suff := rest.filter (fun t ↦ !P₂ t)
  have hpref_lt : ∀ t ∈ pref, t.1 < (a : ℝ) :=
    fun t ht ↦ of_decide_eq_true (List.mem_filter.mp ht).2
  have hmid_mem : ∀ t ∈ mid, (a : ℝ) ≤ t.1 ∧ t.1 ≤ (a : ℝ) + (ℓ' : ℝ) := fun t ht ↦
    ⟨le_of_not_gt (of_decide_eq_false (by simpa [P₁] using
        (List.mem_filter.mp (List.mem_filter.mp ht).1).2)),
      of_decide_eq_true (by simpa [P₂] using (List.mem_filter.mp ht).2)⟩
  have hsuff_gt : ∀ t ∈ suff, (a : ℝ) + (ℓ' : ℝ) < t.1 := fun t ht ↦
    lt_of_not_ge (of_decide_eq_false (by simpa [P₂] using (List.mem_filter.mp ht).2))
  have hts_eq : ts = pref ++ (mid ++ suff) := by
    have h1 := list_filter_split (R := (· < ·)) (P := P₁)
      (fun _ _ hxy hpy ↦ decide_eq_true (lt_trans hxy (of_decide_eq_true hpy))) hpw
    have hpw_rest : rest.Pairwise (· < ·) := hpw.sublist List.filter_sublist
    have h2 := list_filter_split (R := (· < ·)) (P := P₂)
      (fun _ _ hxy hpy ↦ decide_eq_true (le_trans hxy.le (of_decide_eq_true hpy))) hpw_rest
    exact h1.trans (congrArg (pref ++ ·) h2)
  rw [show restrictIntervalList a ha ts = restrictIntervalList a ha mid by
    rw [hts_eq, restrictIntervalList_append, restrictIntervalList_append,
      restrictIntervalList_eq_nil a ha (fun t ht h ↦ not_lt_of_ge h.1 (hpref_lt t ht)),
      restrictIntervalList_eq_nil a ha (fun t ht h ↦ not_lt_of_ge h.2 (hsuff_gt t ht)),
      List.nil_append, List.append_nil]]
  change IsLevelCrossingList L c a₀ ts at hspec; rw [hts_eq] at hspec
  have hdrop : match mid ++ suff with
      | [] => ∀ t : IntervalSubtype ℓ, (a : ℝ) ≤ t.1 →
          dist (c.1 t) (levelCrossingLastRef L hL c a₀ (a : ℝ)) < L
      | t₁ :: rest' => L ≤ dist (c.1 t₁) (levelCrossingLastRef L hL c a₀ (a : ℝ)) ∧
          (∀ t : IntervalSubtype ℓ, (a : ℝ) ≤ t.1 → t < t₁ →
            dist (c.1 t) (levelCrossingLastRef L hL c a₀ (a : ℝ)) < L) ∧
          IsLevelCrossingTail L c t₁ rest' := by
    rw [levelCrossingLastRef_def, show ts.filter (fun t ↦ t.1 < (a : ℝ)) = pref from rfl]
    cases hp : pref with
    | nil =>
      rw [hp, List.nil_append, isLevelCrossingList_iff_tail] at hspec
      cases hms : mid ++ suff with
      | nil => rw [hms] at hspec; exact fun t _ ↦ hspec t
      | cons _ _ => rw [hms] at hspec; exact ⟨hspec.1, fun t _ ↦ hspec.2.1 t, hspec.2.2⟩
    | cons p₀ pref' =>
      have hget : (p₀ :: pref').getLast? = some (pref'.getLast?.getD p₀) := by
        cases pref' with
        | nil => rfl
        | cons y ys =>
          rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil y ys)]; rfl
      rw [hget]; dsimp only; rw [hp, List.cons_append, isLevelCrossingList_iff_tail] at hspec
      exact isLevelCrossingTail_split pref' (mid ++ suff) p₀
        (hpref_lt p₀ (by rw [hp]; simp)) (fun t ht ↦ hpref_lt t (by rw [hp]; simp [ht]))
        (fun t ht ↦ (List.mem_append.mp ht).elim (fun hm ↦ (hmid_mem t hm).1)
          (fun hs ↦ by linarith [hsuff_gt t hs, ℓ'.coe_nonneg])) hspec.2.2
  cases hmid_case : mid with
  | nil =>
    rw [show restrictIntervalList a ha ([] : List (IntervalSubtype ℓ)) = [] from rfl]; dsimp only
    intro s'; have hsi : (a : ℝ) ≤ (intervalIncl a ha s').1 := by
      simp only [intervalIncl_val, le_add_iff_nonneg_right]; exact s'.2.1
    change dist (c.1 (intervalIncl a ha s')) _ < L; rw [hmid_case, List.nil_append] at hdrop
    cases hsuff_case : suff with
    | nil => rw [hsuff_case] at hdrop; exact hdrop (intervalIncl a ha s') hsi
    | cons s₀ _ =>
      rw [hsuff_case] at hdrop; have hs₀ := hsuff_gt s₀ (by rw [hsuff_case]; simp)
      exact hdrop.2.1 (intervalIncl a ha s') hsi (show intervalIncl a ha s' < s₀ from by
        change (intervalIncl a ha s').1 < s₀.1; rw [intervalIncl_val]; linarith [s'.2.2])
  | cons m₀ midTail =>
    have hm₀ := hmid_mem m₀ (by rw [hmid_case]; simp)
    have hcons : restrictIntervalList a ha (m₀ :: midTail) =
        shiftSub a m₀ hm₀ :: restrictIntervalList a ha midTail := by
      dsimp only [restrictIntervalList]; rw [List.filterMap_cons]; split_ifs; rfl
    rw [hcons]; rw [hmid_case, List.cons_append] at hdrop
    refine ⟨(by
        change L ≤ dist (c.1 (intervalIncl a ha (shiftSub a m₀ hm₀))) _
        rw [intervalIncl_shiftSub]; exact hdrop.1),
      fun s' hs'm₀ ↦ by
        change dist (c.1 (intervalIncl a ha s')) _ < L
        exact hdrop.2.1 (intervalIncl a ha s')
          (by simp only [intervalIncl_val, le_add_iff_nonneg_right]; exact s'.2.1)
          (show intervalIncl a ha s' < m₀ from by
            change (a : ℝ) + s'.1 < m₀.1; have : s'.1 < m₀.1 - (a : ℝ) := hs'm₀; linarith),
      isLevelCrossingTail_restrict a ha c suff hsuff_gt midTail m₀ hm₀
        (fun u hu ↦ hmid_mem u (by rw [hmid_case]; exact List.mem_cons_of_mem m₀ hu)) hdrop.2.2⟩

private lemma restrictIntervalList_filter_lt_map {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ)
    (b : ℝ) (hb : b ≤ (ℓ' : ℝ)) : ∀ ts : List (IntervalSubtype ℓ),
    ((restrictIntervalList a ha ts).filter (fun t' ↦ t'.1 < b)).map (intervalIncl a ha) =
      ts.filter (fun t ↦ (a : ℝ) ≤ t.1 ∧ t.1 < (a : ℝ) + b)
  | [] => rfl
  | t :: ts => by
    have ih := restrictIntervalList_filter_lt_map a ha b hb ts
    dsimp only [restrictIntervalList] at ih ⊢; rw [List.filterMap_cons]
    by_cases h1 : (a : ℝ) ≤ t.1 ∧ t.1 ≤ (a : ℝ) + (ℓ' : ℝ)
    · rw [dite_eq_left_of_eq_true (eq_true h1), List.filter_cons, List.filter_cons]
      by_cases h2 : t.1 - (a : ℝ) < b
      · have h2' : (a : ℝ) ≤ t.1 ∧ t.1 < (a : ℝ) + b := ⟨h1.1, by linarith⟩
        rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn (decide_eq_true
            (show (shiftSub a t h1).1 < b from h2)))),
          ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn (decide_eq_true h2'))),
          List.map_cons, intervalIncl_shiftSub, ih]
      · have h2' : ¬ ((a : ℝ) ≤ t.1 ∧ t.1 < (a : ℝ) + b) := fun ⟨_, hlt⟩ ↦ h2 (by linarith)
        rw [ite_eq_right_iff.mpr (fun ht ↦ False.elim (h2 (show (shiftSub a t h1).1 < b from
            of_decide_eq_true ht))),
          ite_eq_right_iff.mpr (fun ht ↦ False.elim (h2' (of_decide_eq_true ht))), ih]
    · rw [dite_eq_right_of_eq_false (eq_false h1), List.filter_cons]
      have h2' : ¬ ((a : ℝ) ≤ t.1 ∧ t.1 < (a : ℝ) + b) := fun ⟨ha0, hlt⟩ ↦ h1 ⟨ha0, by linarith⟩
      rw [ite_eq_right_iff.mpr (fun ht ↦ False.elim (h2' (of_decide_eq_true ht))), ih]

private lemma filter_lt_add_split {ℓ : ℝ≥0} (a : ℝ≥0) (b : ℝ) (hb : 0 ≤ b) :
    ∀ {ts : List (IntervalSubtype ℓ)}, ts.Pairwise (· < ·) →
      ts.filter (fun t ↦ t.1 < (a : ℝ) + b) =
        ts.filter (fun t ↦ t.1 < (a : ℝ)) ++
          ts.filter (fun t ↦ (a : ℝ) ≤ t.1 ∧ t.1 < (a : ℝ) + b)
  | [], _ => rfl
  | t :: ts, hpw => by
    have hpw' := List.pairwise_cons.mp hpw
    have ih := filter_lt_add_split a b hb hpw'.2
    rcases lt_or_ge t.1 (a : ℝ) with hta | hat
    · have htb : t.1 < (a : ℝ) + b := by linarith
      simp [hta, htb, ih]
    · have hnil : ts.filter (fun u ↦ u.1 < (a : ℝ)) = [] := List.filter_eq_nil_iff.mpr fun u hu
        hlt ↦ by linarith [show t.1 < u.1 from hpw'.1 u hu, of_decide_eq_true hlt]
      by_cases htb : t.1 < (a : ℝ) + b
      · have hbt : (a : ℝ) ≤ t.1 ∧ t.1 < (a : ℝ) + b := ⟨hat, htb⟩
        simp [not_lt_of_ge hat, htb, hbt, hnil, ih]
      · simp [not_lt_of_ge hat, htb, hnil, ih]

private lemma levelCrossingLastRef_restrict (L : ℝ) (hL : 0 < L) {A : Type u}
    [PseudoMetricSpace A] {ℓ ℓ' ℓ'' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ) (b : ℝ≥0)
    (hb : b + ℓ'' ≤ ℓ') (c : LipschitzStream A ℓ) (a₀ : A) :
    levelCrossingLastRef L hL ((lipschitzSheaf A).obj.map (IntervalHom.mk' a ha).op c)
        (levelCrossingLastRef L hL c a₀ (a : ℝ)) (b : ℝ) =
      levelCrossingLastRef L hL c a₀ ((b : ℝ) + (a : ℝ)) := by
  let ts := levelCrossingList L hL c a₀
  have hpw := (isLevelCrossingList_def L c a₀ ts ▸ levelCrossingList_spec L hL c a₀).1
  have hbℓ' : (b : ℝ) ≤ (ℓ' : ℝ) := by
    have : (b : ℝ) + (ℓ'' : ℝ) ≤ (ℓ' : ℝ) := by exact_mod_cast hb
    linarith [ℓ''.coe_nonneg]
  let c' : LipschitzStream A ℓ' := (lipschitzSheaf A).obj.map (IntervalHom.mk' a ha).op c
  set L₁ := (restrictIntervalList a ha ts).filter (fun t' ↦ t'.1 < (b : ℝ))
  set B := ts.filter (fun t ↦ (a : ℝ) ≤ t.1 ∧ t.1 < (a : ℝ) + (b : ℝ))
  have hmap : L₁.map (intervalIncl a ha) = B :=
    restrictIntervalList_filter_lt_map a ha (b : ℝ) hbℓ' ts
  have hsplit : ts.filter (fun t ↦ t.1 < (a : ℝ) + (b : ℝ)) =
      ts.filter (fun t ↦ t.1 < (a : ℝ)) ++ B :=
    filter_lt_add_split a (b : ℝ) b.coe_nonneg hpw
  change levelCrossingLastRef L hL c' (levelCrossingLastRef L hL c a₀ (a : ℝ)) (b : ℝ) =
    levelCrossingLastRef L hL c a₀ ((b : ℝ) + (a : ℝ))
  rw [levelCrossingLastRef_def L hL c' _ (b : ℝ), levelCrossingList_restrict L hL a ha c a₀]
  conv_rhs => rw [levelCrossingLastRef_def, add_comm (b : ℝ) (a : ℝ), hsplit]
  change (match L₁.getLast? with | some t => c'.1 t | none => _) = _
  cases hlast : L₁.getLast? with
  | none =>
    have hL₁ : L₁ = [] := List.getLast?_eq_none_iff.mp hlast
    have hB : B = [] := by rw [← hmap, hL₁, List.map_nil]
    rw [hB, List.append_nil]; rfl
  | some t'ₙ =>
    have hL₁ne : L₁ ≠ [] := by intro h; simp [h] at hlast
    have hBne : B ≠ [] := fun h ↦ hL₁ne (by rw [h, List.map_eq_nil_iff] at hmap; exact hmap)
    have hgl : (ts.filter (fun t ↦ t.1 < (a : ℝ)) ++ B).getLast? =
        some (intervalIncl a ha t'ₙ) := by
      rw [List.getLast?_append_of_ne_nil _ hBne, ← hmap, List.getLast?_map, hlast]; rfl
    rw [hgl]; exact lipschitzPresheaf_map_apply A (IntervalHom.mk' a ha).op c t'ₙ

private lemma levelCrossingLastRef_glue_left (L : ℝ) (hL : 0 < L) {A : Type u}
    [PseudoMetricSpace A] {ℓ ℓ' : ℝ≥0} (c₁ : LipschitzStream A ℓ) (c₂ : LipschitzStream A ℓ')
    (hcomp : (lipschitzSheaf A).obj.Compatible c₁ c₂) (a₀ : A) :
    levelCrossingLastRef L hL ((lipschitzSheaf A).glue hcomp) a₀ (ℓ : ℝ) =
      levelCrossingLastRef L hL c₁ a₀ (ℓ : ℝ) := by
  let q : LipschitzStream A (ℓ + ℓ') := (lipschitzSheaf A).glue hcomp
  let q0 : LipschitzStream A ℓ :=
    (lipschitzSheaf A).obj.map (IntervalHom.mk' 0 (by simp : (0 : ℝ≥0) + ℓ ≤ ℓ + ℓ')).op q
  have h0 : q0 = c₁ := (lipschitzSheaf A).glue_left hcomp
  have h := levelCrossingLastRef_restrict L hL (ℓ := ℓ + ℓ') (ℓ' := ℓ) (ℓ'' := 0)
    0 (by simp) ℓ (by simp) q a₀
  rw [NNReal.coe_zero, levelCrossingLastRef_of_le_zero L hL q a₀ le_rfl, add_zero] at h
  change levelCrossingLastRef L hL q0 a₀ (ℓ : ℝ) = levelCrossingLastRef L hL q a₀ (ℓ : ℝ) at h
  rw [h0] at h; exact h.symm

/-- A length-`ℓ` section of the level-crossing presheaf, pairing `stream` with `ref : A`. -/
@[ext] structure LevelCrossingSection (A : Type u) [PseudoMetricSpace A] (ℓ : ℝ≥0) : Type u where
  /-- The Lipschitz continuous input stream over `[0, ℓ]`. -/
  stream : LipschitzStream A ℓ
  /-- The reference value carried from prior crossings into `t = 0`. -/
  ref : A

/-- Phase-shifted restriction of a `LevelCrossingSection A ℓ` along `Ph_a : ⟨ℓ'⟩ ⟶ ⟨ℓ⟩`. -/
noncomputable def levelCrossingRestrict (L : ℝ) (hL : 0 < L) {A : Type u} [PseudoMetricSpace A]
    {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ) (s : LevelCrossingSection A ℓ) :
    LevelCrossingSection A ℓ' where
  stream := (lipschitzSheaf A).obj.map (IntervalHom.mk' a ha).op s.stream
  ref := levelCrossingLastRef L hL s.stream s.ref (a : ℝ)

@[simp] lemma levelCrossingRestrict_stream (L : ℝ) (hL : 0 < L) {A : Type u}
    [PseudoMetricSpace A] {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ)
    (s : LevelCrossingSection A ℓ) : (levelCrossingRestrict L hL a ha s).stream =
      (lipschitzSheaf A).obj.map (IntervalHom.mk' a ha).op s.stream := by rfl
@[simp] lemma levelCrossingRestrict_ref (L : ℝ) (hL : 0 < L) {A : Type u} [PseudoMetricSpace A]
    {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ) (s : LevelCrossingSection A ℓ) :
    (levelCrossingRestrict L hL a ha s).ref =
      levelCrossingLastRef L hL s.stream s.ref (a : ℝ) := by rfl

/-- The `IntervalCat`-presheaf of level-crossing sections `LevelCrossingSection A ℓ`. -/
@[expose] noncomputable def levelCrossingPresheaf (L : ℝ) (hL : 0 < L) (A : Type u)
    [PseudoMetricSpace A] : IntPresheaf.{u} where
  obj x := LevelCrossingSection A x.unop.length
  map f := ↾fun s ↦
    levelCrossingRestrict L hL (IntervalHom.phase f.unop) (IntervalHom.le f.unop) s
  map_id _ := by
    apply ConcreteCategory.hom_ext; intro s; apply LevelCrossingSection.ext
    · exact congrArg (fun k ↦ k s.stream) ((lipschitzSheaf A).obj.map_id _)
    · simp
  map_comp f g := by
    apply ConcreteCategory.hom_ext; intro s; apply LevelCrossingSection.ext
    · exact congrArg (fun k ↦ k s.stream) ((lipschitzSheaf A).obj.map_comp f g)
    · simp only [types_comp_apply, unop_comp, IntervalHom.comp_phase_cat]
      exact (levelCrossingLastRef_restrict L hL (IntervalHom.phase f.unop) (IntervalHom.le f.unop)
        (IntervalHom.phase g.unop) (IntervalHom.le g.unop) s.stream s.ref).symm

/-- `levelCrossingPresheaf L hL A` satisfies the `IntervalCat`-sheaf gluing property. -/
instance instIsIntSheafLevelCrossingPresheaf (L : ℝ) (hL : 0 < L) (A : Type u)
    [PseudoMetricSpace A] : IsIntSheaf (levelCrossingPresheaf L hL A) where
  existsUnique_glue {ℓ ℓ' p₁ p₂} hcompat := by
    let p₁' : LevelCrossingSection A ℓ := p₁; let p₂' : LevelCrossingSection A ℓ' := p₂
    have hcompat_sec :
        levelCrossingRestrict L hL ℓ (le_of_eq (add_zero ℓ)) p₁' =
          levelCrossingRestrict L hL 0 (by simp) p₂' := hcompat
    have href : levelCrossingLastRef L hL p₁'.stream p₁'.ref (ℓ : ℝ) = p₂'.ref := by
      simpa [levelCrossingRestrict] using congrArg LevelCrossingSection.ref hcompat_sec
    have hcompL : (lipschitzSheaf A).obj.Compatible p₁'.stream p₂'.stream :=
      congrArg LevelCrossingSection.stream hcompat_sec
    let q : LevelCrossingSection A (ℓ + ℓ') := ⟨(lipschitzSheaf A).glue hcompL, p₁'.ref⟩
    refine ⟨q, ⟨?_, ?_⟩, fun q' ⟨hq'l, hq'r⟩ ↦ ?_⟩
    · apply LevelCrossingSection.ext ((lipschitzSheaf A).glue_left hcompL)
      change levelCrossingLastRef L hL q.stream p₁'.ref ((0 : ℝ≥0) : ℝ) = p₁'.ref
      rw [NNReal.coe_zero, levelCrossingLastRef_of_le_zero _ _ _ _ le_rfl]
    · apply LevelCrossingSection.ext ((lipschitzSheaf A).glue_right hcompL)
      change levelCrossingLastRef L hL ((lipschitzSheaf A).glue hcompL) p₁'.ref (ℓ : ℝ) = p₂'.ref
      exact (levelCrossingLastRef_glue_left L hL p₁'.stream p₂'.stream hcompL p₁'.ref).trans href
    · let q'' : LevelCrossingSection A (ℓ + ℓ') := q'
      have href' : q''.ref = p₁'.ref := by
        have h := congrArg LevelCrossingSection.ref hq'l
        change levelCrossingLastRef L hL q''.stream q''.ref ((0 : ℝ≥0) : ℝ) = p₁'.ref at h
        rwa [NNReal.coe_zero, levelCrossingLastRef_of_le_zero _ _ _ _ le_rfl] at h
      exact LevelCrossingSection.ext ((lipschitzSheaf A).glue_unique hcompL
        (congrArg LevelCrossingSection.stream hq'l) (congrArg LevelCrossingSection.stream hq'r))
        href'

/-- The `IntervalCat`-sheaf of $L$-level-crossing sampler behaviors.
-/
@[expose] noncomputable def levelCrossingSheaf (L : ℝ) (hL : 0 < L) (A : Type u)
    [PseudoMetricSpace A] : IntSheaf.{u} := IntSheaf.mk (levelCrossingPresheaf L hL A)

/-- Output event stream of the $L$-level-crossing sampler on `(c, a₀)`. -/
noncomputable def levelCrossingEvent (L : ℝ) (hL : 0 < L) {A : Type u} [PseudoMetricSpace A]
    {ℓ : ℝ≥0} (c : LipschitzStream A ℓ) (a₀ : A) : EventStream A ℓ where
  timestamps := ((levelCrossingList L hL c a₀).map Subtype.val).toFinset
  timestamps_mem t ht := by
    simp only [List.mem_toFinset, List.mem_map] at ht; obtain ⟨u, _, rfl⟩ := ht; exact u.2
  val t ht := c.1 ⟨t, by
    simp only [List.mem_toFinset, List.mem_map] at ht; obtain ⟨u, _, rfl⟩ := ht; exact u.2⟩

@[simp] lemma mem_levelCrossingEvent_timestamps {L : ℝ} (hL : 0 < L) {A : Type u}
    [PseudoMetricSpace A] {ℓ : ℝ≥0} (c : LipschitzStream A ℓ) (a₀ : A) (t : ℝ) :
    t ∈ (levelCrossingEvent L hL c a₀).timestamps ↔
      ∃ u ∈ levelCrossingList L hL c a₀, u.1 = t := by simp [levelCrossingEvent]

@[simp] lemma levelCrossingEvent_val {L : ℝ} (hL : 0 < L) {A : Type u} [PseudoMetricSpace A]
    {ℓ : ℝ≥0} (c : LipschitzStream A ℓ) (a₀ : A) {t : ℝ}
    (ht : t ∈ (levelCrossingEvent L hL c a₀).timestamps) :
    (levelCrossingEvent L hL c a₀).val t ht =
      c.1 ⟨t, (levelCrossingEvent L hL c a₀).timestamps_mem t ht⟩ := by rfl

/-- The $L$-level-crossing sampler machine. -/
@[expose] noncomputable def levelCrossingSampler (L : ℝ) (hL : 0 < L) (A : Type u)
    [PseudoMetricSpace A] : Machine (lipschitzSheaf.{u} A) (eventSheaf.{u} A) where
  apex := levelCrossingSheaf L hL A
  fin := IntSheaf.homMk
    { app := fun _ ↦ ↾LevelCrossingSection.stream
      naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl }
  fout := IntSheaf.homMk
    { app := fun _ ↦ ↾fun s ↦ levelCrossingEvent L hL s.stream s.ref
      naturality := fun _ _ f ↦ by
        apply ConcreteCategory.hom_ext; intro s
        let s' : LevelCrossingSection A _ := s
        let a := IntervalHom.phase f.unop; let ha := IntervalHom.le f.unop
        let c' : LipschitzStream A _ := (lipschitzSheaf A).obj.map f s'.stream
        have hres :
            levelCrossingList L hL c' (levelCrossingLastRef L hL s'.stream s'.ref (a : ℝ)) =
              restrictIntervalList a ha (levelCrossingList L hL s'.stream s'.ref) :=
          levelCrossingList_restrict L hL a ha s'.stream s'.ref
        have h : levelCrossingEvent L hL c'
              (levelCrossingLastRef L hL s'.stream s'.ref (a : ℝ)) =
            (levelCrossingEvent L hL s'.stream s'.ref).restrict a ha := by
          ext t h₁ h₂
          · rw [mem_levelCrossingEvent_timestamps, EventStream.mem_restrict_timestamps,
              mem_levelCrossingEvent_timestamps, hres]
            refine ⟨?_, ?_⟩
            · rintro ⟨u', hu', rfl⟩
              exact ⟨u'.2, ⟨intervalIncl a ha u', (mem_restrictIntervalList_iff a ha _ u').mp hu',
                by simp [add_comm]⟩⟩
            · rintro ⟨htIcc, ⟨u, hu, hu_eq⟩⟩
              refine ⟨⟨t, htIcc⟩, (mem_restrictIntervalList_iff a ha _ ⟨t, htIcc⟩).mpr ?_, rfl⟩
              exact (show intervalIncl a ha ⟨t, htIcc⟩ = u by ext; simp [hu_eq, add_comm]) ▸ hu
          · simp only [levelCrossingEvent, EventStream.restrict_val]
            exact congrArg s'.stream.1 (Subtype.ext (by simp [a, add_comm]))
        exact h.trans (eventPresheaf_map_apply A f _).symm }

lemma levelCrossingSampler_def (L : ℝ) (hL : 0 < L) (A : Type u) [PseudoMetricSpace A] :
    levelCrossingSampler L hL A = ⟨levelCrossingSheaf L hL A,
      (levelCrossingSampler L hL A).fin, (levelCrossingSampler L hL A).fout⟩ := rfl
lemma levelCrossingSampler_apex (L : ℝ) (hL : 0 < L) (A : Type u)
    [PseudoMetricSpace A] : (levelCrossingSampler L hL A).apex = levelCrossingSheaf L hL A := rfl
@[simp] lemma levelCrossingSampler_fin_app (L : ℝ) (hL : 0 < L) (A : Type u)
    [PseudoMetricSpace A] (x : IntervalCatᵒᵖ) (s : LevelCrossingSection A x.unop.length) :
    (levelCrossingSampler L hL A).fin.hom.app x s = s.stream := rfl
@[simp] lemma levelCrossingSampler_fout_app_timestamps (L : ℝ) (hL : 0 < L) (A : Type u)
    [PseudoMetricSpace A] (x : IntervalCatᵒᵖ) (s : LevelCrossingSection A x.unop.length) :
    ((levelCrossingSampler L hL A).fout.hom.app x s).timestamps =
      ((levelCrossingList L hL s.stream s.ref).map Subtype.val).toFinset := by rfl

/-- The $L$-level-crossing sampler is input-total. -/
theorem levelCrossingSampler_isInputTotal (L : ℝ) (hL : 0 < L) (A : Type u)
    [PseudoMetricSpace A] : (levelCrossingSampler L hL A).IsInputTotal := by
  rw [Machine.isInputTotal_iff, isTotalMorph_iff_forall_length]
  intro ℓ ε s a' ha'; let s' : LevelCrossingSection A ℓ := s
  let a'' : LipschitzStream A (ℓ + ε) := a'
  refine ⟨⟨a'', s'.ref⟩, LevelCrossingSection.ext ha' ?_, rfl⟩
  change levelCrossingLastRef L hL a'' s'.ref ((0 : ℝ≥0) : ℝ) = s'.ref
  rw [NNReal.coe_zero, levelCrossingLastRef_of_le_zero _ _ _ _ le_rfl]

/-- The $L$-level-crossing sampler is input-deterministic. -/
theorem levelCrossingSampler_isInputDeterministic (L : ℝ) (hL : 0 < L) (A : Type u)
    [PseudoMetricSpace A] : (levelCrossingSampler L hL A).IsInputDeterministic := by
  rw [Machine.isInputDeterministic_iff, isDeterministicMorph_iff_forall_length]
  intro ℓ ε s₁ s₂ hl hr
  let s₁' : LevelCrossingSection A (ℓ + ε) := s₁; let s₂' : LevelCrossingSection A (ℓ + ε) := s₂
  have href : s₁'.ref = s₂'.ref := by
    have h := congrArg LevelCrossingSection.ref hl
    change levelCrossingLastRef L hL s₁'.stream s₁'.ref ((0 : ℝ≥0) : ℝ) =
      levelCrossingLastRef L hL s₂'.stream s₂'.ref ((0 : ℝ≥0) : ℝ) at h
    simpa using h
  exact LevelCrossingSection.ext hr href

/-- The $1$-level-crossing sampler on `ℝ` is not inertial. -/
theorem levelCrossingSampler_not_isInertial_real :
    ¬ (levelCrossingSampler.{0} 1 zero_lt_one ℝ).IsInertial := by
  rw [Machine.isInertial_iff, isInertialMorph_iff]; rintro ⟨ε, hε, hinert⟩
  rw [isEpsInertialMorph_iff] at hinert; obtain ⟨pBar, hpBar⟩ := hinert
  let c₁ : LipschitzStream ℝ (0 + ε) := ⟨fun _ ↦ 0, IsLipschitzFun.const 0⟩
  let c₂ : LipschitzStream ℝ (0 + ε) :=
    ⟨fun t ↦ (1 / (ε : ℝ)) * t.1, (isLipschitzFun_iff _).mpr
      ⟨⟨1 / (ε : ℝ), by positivity⟩, lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ by
        simp only [Subtype.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (ε : ℝ))]; rfl⟩⟩
  let s₁ : LevelCrossingSection ℝ (0 + ε) := ⟨c₁, 0⟩
  let s₂ : LevelCrossingSection ℝ (0 + ε) := ⟨c₂, 0⟩
  have hagree : (levelCrossingSampler.{0} 1 zero_lt_one ℝ).apex.obj.map
      (IntervalHom.leftIncl 0 ε).op s₁ = (levelCrossingSampler.{0} 1 zero_lt_one ℝ).apex.obj.map
        (IntervalHom.leftIncl 0 ε).op s₂ := by
    refine LevelCrossingSection.ext (LipschitzStream.ext fun t ↦ ?_) (by
      change levelCrossingLastRef 1 zero_lt_one c₁ 0 ((0 : ℝ≥0) : ℝ) =
        levelCrossingLastRef 1 zero_lt_one c₂ 0 ((0 : ℝ≥0) : ℝ); simp)
    rw [intervalZero_eq_zero (t := t)]
    change (0 : ℝ) = (1 / (ε : ℝ)) * ((0 : ℝ≥0) + (0 : ℝ)); simp
  have hout := IsEpsInertialMorph.app_add_eq_of_le hpBar (ℓ := 0) (δ := ε) le_rfl s₁
  have hout' := IsEpsInertialMorph.app_add_eq_of_le hpBar (ℓ := 0) (δ := ε) le_rfl s₂
  rw [hagree] at hout
  have hc₁_nil : levelCrossingList 1 zero_lt_one c₁ 0 = [] :=
    isLevelCrossingList_unique (levelCrossingList_spec 1 zero_lt_one c₁ 0)
      ((isLevelCrossingList_iff_tail []).mpr fun t ↦ by simp [c₁])
  have hc₂_end : levelCrossingList 1 zero_lt_one c₂ 0 = [intervalEnd (0 + ε)] := by
    refine isLevelCrossingList_unique (levelCrossingList_spec 1 zero_lt_one c₂ 0) ?_
    rw [isLevelCrossingList_iff_tail]; have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    refine ⟨by simp [c₂, hε_pos.ne'], fun t hlt ↦ ?_, fun s hs ↦ ?_⟩
    · have hlt' : t.1 < (ε : ℝ) := by simpa using (show t.1 < ((0 + ε : ℝ≥0) : ℝ) from hlt)
      have h1 : (1 / (ε : ℝ)) * t.1 < 1 := by
        rw [one_div, inv_mul_lt_iff₀ hε_pos, mul_one]; exact hlt'
      simp only [c₂, Real.dist_eq, sub_zero]
      rw [abs_of_nonneg (mul_nonneg (by positivity) t.2.1)]; exact h1
    · have hs_eq : s = intervalEnd (0 + ε) := le_antisymm s.2.2 hs; subst hs_eq; simp
  have hts := congrArg EventStream.timestamps (hout.trans hout'.symm)
  simp only [levelCrossingSampler_fout_app_timestamps, s₁, s₂, hc₁_nil, hc₂_end] at hts
  simp at hts

/-- Literal level-crossing output map taking an unpropagated reference state `a₀`. -/
noncomputable def naiveLevelCrossingEvent (L : ℝ) (hL : 0 < L) {A : Type u}
    [PseudoMetricSpace A] {ℓ : ℝ≥0} (c : LipschitzStream A ℓ) (a₀ : A) : EventStream A ℓ :=
  levelCrossingEvent L hL c a₀

lemma naiveLevelCrossingEvent_timestamps (L : ℝ) (hL : 0 < L) {A : Type u} [PseudoMetricSpace A]
    {ℓ : ℝ≥0} (c : LipschitzStream A ℓ) (a₀ : A) (t : ℝ) :
    t ∈ (naiveLevelCrossingEvent L hL c a₀).timestamps ↔
      ∃ u ∈ levelCrossingList L hL c a₀, u.1 = t := mem_levelCrossingEvent_timestamps hL c a₀ t

/-- Erratum witness for : holding `a₀` constant across interval
restrictions fails naturality along `Ph_{3/2} : ⟨1/2⟩ ⟶ ⟨2⟩` on `c(t) = t` with `L = 1`. -/
theorem naiveLevelCrossing_not_natural : ∃ (c : LipschitzStream ℝ 2) (a₀ : ℝ)
      (f : IntervalCat.mk ((1 : ℝ≥0) / 2) ⟶ IntervalCat.mk 2), f.phase = (3 : ℝ≥0) / 2 ∧
      naiveLevelCrossingEvent 1 zero_lt_one ((lipschitzSheaf ℝ).obj.map f.op c) a₀ ≠
        (eventSheaf ℝ).obj.map f.op (naiveLevelCrossingEvent 1 zero_lt_one c a₀) := by
  let c : LipschitzStream ℝ 2 := ⟨fun t ↦ t.1, (isLipschitzFun_iff _).mpr
    ⟨1, lipschitzWith_iff_dist_le_mul.mpr fun _ _ ↦ by simp [Subtype.dist_eq, Real.dist_eq]⟩⟩
  let f : IntervalCat.mk ((1 : ℝ≥0) / 2) ⟶ IntervalCat.mk 2 :=
    IntervalHom.mk' ((3 : ℝ≥0) / 2) (by norm_num)
  refine ⟨c, 0, f, rfl, fun heq ↦ ?_⟩
  let t1 : IntervalSubtype 2 := ⟨1, by norm_num, by norm_num⟩
  let t2 : IntervalSubtype 2 := ⟨2, by norm_num, by norm_num⟩
  have hc_list : levelCrossingList 1 zero_lt_one c 0 = [t1, t2] := by
    refine isLevelCrossingList_unique (levelCrossingList_spec 1 zero_lt_one c 0) ?_
    rw [isLevelCrossingList_iff_tail]
    refine ⟨by simp [c, t1], fun t hlt ↦ by
        have ht1 : t.1 < 1 := hlt; simp [c, abs_of_nonneg t.2.1, ht1],
      ⟨by change (1 : ℝ) < 2; norm_num, by norm_num [c, t1, t2, Real.dist_eq],
        fun s hs1 hs2 ↦ by
          have hs1' : 1 ≤ s.1 := hs1; have hs2' : s.1 < 2 := hs2
          simp only [c, t1, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs1')]; linarith,
        fun s hs2 ↦ by have hs_eq : s.1 = 2 := le_antisymm s.2.2 hs2; simp [c, t2, hs_eq]⟩⟩
  let c' : LipschitzStream ℝ ((1 : ℝ≥0) / 2) := (lipschitzSheaf ℝ).obj.map f.op c
  have hc'_app : ∀ s : IntervalSubtype ((1 : ℝ≥0) / 2), (c'.1 s : ℝ) = (3 : ℝ) / 2 + s.1 :=
    fun s ↦ (lipschitzPresheaf_map_apply ℝ f.op c s).trans (by dsimp only [c, f]; simp)
  have hc'_list : levelCrossingList 1 zero_lt_one c' 0 = [intervalZero ((1 : ℝ≥0) / 2)] := by
    refine isLevelCrossingList_unique (levelCrossingList_spec 1 zero_lt_one c' 0) ?_
    rw [isLevelCrossingList_iff_tail]
    refine ⟨by rw [Real.dist_eq, hc'_app]; simp; norm_num,
      fun t hlt ↦ False.elim (not_le_of_gt (show t.1 < 0 from hlt) t.2.1), fun s _ ↦ by
        rw [Real.dist_eq, hc'_app, hc'_app]; simp only [intervalZero_val]
        rw [show (3 : ℝ) / 2 + s.1 - (3 / 2 + 0) = s.1 by ring, abs_of_nonneg s.2.1]
        have : s.1 ≤ 1 / 2 := by simpa using s.2.2
        linarith⟩
  have hmem0 : (0 : ℝ) ∈ (naiveLevelCrossingEvent 1 zero_lt_one c' 0).timestamps := by
    rw [naiveLevelCrossingEvent_timestamps, hc'_list]
    exact ⟨intervalZero _, List.mem_singleton.mpr rfl, rfl⟩
  have hmem1 : (0 : ℝ) ∈
      ((eventPresheaf ℝ).map f.op (naiveLevelCrossingEvent 1 zero_lt_one c 0)).timestamps :=
    heq ▸ hmem0
  rw [eventPresheaf_map_apply, EventStream.mem_restrict_timestamps,
    naiveLevelCrossingEvent_timestamps, hc_list] at hmem1
  rcases hmem1.2 with ⟨u, hu, hu_eq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl <;> norm_num [t1, t2, f] at hu_eq

end LevelCrossingSampler

/-! ### 3. Zero-Order-Hold Reconstructor -/
section Reconstructor
universe u

/-- Zero-order-hold (ZOH) piecewise constant reconstruction `zohFun a₀ e : [0, ℓ] → A`. -/
noncomputable def zohFun {A : Type u} {ℓ : ℝ≥0} (a₀ : A) (e : EventStream A ℓ)
    (t : IntervalSubtype ℓ) : A :=
  let past := e.timestamps.filter (· ≤ t.1)
  if h : past.Nonempty then
    e.val (past.max' h) (Finset.mem_filter.mp (Finset.max'_mem _ h)).1
  else a₀

lemma zohFun_def {A : Type u} {ℓ : ℝ≥0} (a₀ : A) (e : EventStream A ℓ) (t : IntervalSubtype ℓ) :
    zohFun a₀ e t = let past := e.timestamps.filter (· ≤ t.1)
      if h : past.Nonempty then
        e.val (past.max' h) (Finset.mem_filter.mp (Finset.max'_mem _ h)).1
      else a₀ := by rfl

private lemma sort_pairwise_lt (T : Finset ℝ) : (T.sort (· ≤ ·)).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]; intro i j hi hj hij
  exact lt_of_le_of_ne ((List.pairwise_iff_getElem.mp (T.pairwise_sort (· ≤ ·))) i j hi hj hij)
    ((List.pairwise_iff_getElem.mp (T.sort_nodup (· ≤ ·))) i j hi hj hij)

private lemma zohFun_eq_val_of_sort_idx {A : Type u} {ℓ : ℝ≥0} (a₀ : A) (e : EventStream A ℓ)
    (t : IntervalSubtype ℓ) (j : ℕ) (hj : j < (e.timestamps.sort (· ≤ ·)).length)
    (hle : (e.timestamps.sort (· ≤ ·))[j] ≤ t.1)
    (hmax : ∀ k (hk : k < (e.timestamps.sort (· ≤ ·)).length),
      (e.timestamps.sort (· ≤ ·))[k] ≤ t.1 → k ≤ j) :
    zohFun a₀ e t = e.val (e.timestamps.sort (· ≤ ·))[j]
      ((e.timestamps.mem_sort (· ≤ ·)).mp (List.getElem_mem hj)) := by
  set s := (e.timestamps.sort (· ≤ ·))[j]
  have hs : s ∈ e.timestamps := (e.timestamps.mem_sort (· ≤ ·)).mp (List.getElem_mem hj)
  have hne : (e.timestamps.filter (· ≤ t.1)).Nonempty := ⟨s, Finset.mem_filter.mpr ⟨hs, hle⟩⟩
  have hmeq : (e.timestamps.filter (· ≤ t.1)).max' hne = s :=
    (Finset.max'_eq_iff _ hne _).mpr ⟨Finset.mem_filter.mpr ⟨hs, hle⟩, fun x hx ↦ by
      obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp
        ((e.timestamps.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mp hx).1)
      rw [← hkeq]
      rcases eq_or_lt_of_le (hmax k hk (hkeq ▸ (Finset.mem_filter.mp hx).2)) with rfl | hlt
      · exact le_rfl
      · exact ((List.pairwise_iff_getElem.mp (sort_pairwise_lt e.timestamps)) k j hk hj hlt).le⟩
  rw [zohFun_def]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true hne)]; exact e.val_congr hmeq

/-- Piecewise characterization of `zohFun a₀ e` across the sorted timestamp list
`L = e.timestamps.sort (· ≤ ·)`, covering all `i ∈ {0, ..., L.length - 2}`. -/
theorem zohFun_piecewise_eq {A : Type u} {ℓ : ℝ≥0} (a₀ : A) (e : EventStream A ℓ)
    (t : IntervalSubtype ℓ) : let L := e.timestamps.sort (· ≤ ·)
    ((∀ s ∈ e.timestamps, t.1 < s) → zohFun a₀ e t = a₀) ∧
    (∀ (i : ℕ) (hi : i + 1 < L.length), L[i] ≤ t.1 → t.1 < L[i + 1] →
      zohFun a₀ e t = e.val L[i] ((e.timestamps.mem_sort (· ≤ ·)).mp
        (List.getElem_mem (Nat.lt_of_succ_lt hi)))) ∧
    (∀ (hne : 0 < L.length), L[L.length - 1] ≤ t.1 →
      zohFun a₀ e t = e.val L[L.length - 1] ((e.timestamps.mem_sort (· ≤ ·)).mp
        (List.getElem_mem (Nat.sub_lt hne zero_lt_one)))) := by
  intro L
  refine ⟨fun hlt ↦ ?_, fun i hi hli hti1 ↦ zohFun_eq_val_of_sort_idx a₀ e t i
      (Nat.lt_of_succ_lt hi) hli fun k hk hkt ↦ ?_,
    fun hne hlast ↦ zohFun_eq_val_of_sort_idx a₀ e t (L.length - 1) (Nat.sub_lt hne zero_lt_one)
      hlast fun k hk _ ↦ Nat.le_sub_one_of_lt hk⟩
  · have hemp : ¬ (e.timestamps.filter (· ≤ t.1)).Nonempty :=
      fun ⟨s, hs⟩ ↦ not_le_of_gt (hlt s (Finset.mem_filter.mp hs).1) (Finset.mem_filter.mp hs).2
    rw [zohFun_def]; dsimp only; exact dite_eq_right_of_eq_false (eq_false hemp)
  · by_contra hlt_k; push Not at hlt_k
    have hle_i1 : L[i + 1] ≤ L[k] := (eq_or_lt_of_le (Nat.succ_le_of_lt hlt_k)).elim
      (fun h ↦ by subst h; exact le_rfl)
      fun h ↦ ((List.pairwise_iff_getElem.mp (sort_pairwise_lt e.timestamps))
        (i + 1) k hi hk h).le
    linarith

/-- Erratum witness for : on a 2-event stream (`s₁ = 1, s₂ = 2`,
`ℓ = 2`) at `t = 3/2`, the literal restriction `i ∈ {2, ..., n - 1}` is empty, leaving `[s₁, s₂)`
unassigned, whereas `zohFun` assigns `e.val 1`. -/
theorem reconstructor_index_erratum_witness :
    ∃ (e : EventStream ℝ 2) (t : IntervalSubtype 2) (h1 : (1 : ℝ) ∈ e.timestamps),
      e.timestamps.sort (· ≤ ·) = [1, 2] ∧ t.1 = 3 / 2 ∧ ¬ (0 ≤ t.1 ∧ t.1 < 1) ∧
      (∀ i : ℕ, ¬ (2 ≤ i ∧ i + 1 ≤ (e.timestamps.sort (· ≤ ·)).length)) ∧
      ¬ (2 ≤ t.1 ∧ t.1 ≤ 2) ∧ zohFun (0 : ℝ) e t = e.val 1 h1 := by
  let e : EventStream ℝ 2 :=
    { timestamps := {1, 2}, timestamps_mem := fun s hs ↦ by
        rcases Finset.mem_insert.mp hs with rfl | hs
        · simp [Set.mem_Icc]
        · rw [Finset.mem_singleton.mp hs]; simp [Set.mem_Icc]
      val := fun s _ ↦ s * 10 }
  let t : IntervalSubtype 2 := ⟨3 / 2, by norm_num, by norm_num⟩
  have h1 : (1 : ℝ) ∈ e.timestamps := by simp [e]
  have hL : e.timestamps.sort (· ≤ ·) = [1, 2] := by
    have hfin : ([1, 2] : List ℝ).toFinset = e.timestamps := by ext x; simp [e]
    rw [← hfin]; exact (List.toFinset_sort (· ≤ ·) (by simp)).mpr (by simp)
  refine ⟨e, t, h1, hL, rfl, by norm_num [t], fun i ⟨hi2, hi1⟩ ↦ by simp [hL] at hi1; omega,
    by norm_num [t], ((zohFun_piecewise_eq (0 : ℝ) e t).2.1 0 (by rw [hL]; simp)
      (by simp [hL, t]; norm_num) (by simp [hL, t]; norm_num)).trans (e.val_congr (by simp [hL]))⟩

private noncomputable def zohStep {A : Type u} {ℓ : ℝ≥0} (v : ℝ → A) (a₀ : A) :
    List ℝ → IntervalSubtype ℓ → A
  | [], _ => a₀
  | s :: rest, t => if s ≤ t.1 then v s else zohStep v a₀ rest t

private lemma zohStep_measurable {A : Type u} [MeasurableSpace A] {ℓ : ℝ≥0} (v : ℝ → A)
    (a₀ : A) : ∀ L : List ℝ, Measurable (zohStep (ℓ := ℓ) v a₀ L)
  | [] => measurable_const
  | _ :: rest => Measurable.ite (measurableSet_Ici.preimage measurable_subtype_coe)
      measurable_const (zohStep_measurable v a₀ rest)

private lemma zohStep_lt {A : Type u} {ℓ : ℝ≥0} (v : ℝ → A) (a₀ : A) (t : IntervalSubtype ℓ) :
    ∀ {L : List ℝ}, (∀ x ∈ L, t.1 < x) → zohStep v a₀ L t = a₀
  | [], _ => rfl
  | s :: rest, h => by
    rw [zohStep, ite_eq_right_iff.mpr fun hn ↦
      False.elim (not_le_of_gt (h s List.mem_cons_self) hn)]
    exact zohStep_lt v a₀ t fun x hx ↦ h x (List.mem_cons_of_mem s hx)

private lemma zohStep_max {A : Type u} {ℓ : ℝ≥0} (v : ℝ → A) (a₀ : A) (t : IntervalSubtype ℓ) :
    ∀ {L : List ℝ}, L.Pairwise (· > ·) → ∀ x ∈ L, x ≤ t.1 → (∀ y ∈ L, y ≤ t.1 → y ≤ x) →
      zohStep v a₀ L t = v x
  | [], _, _, hx, _, _ => (List.not_mem_nil hx).elim
  | s :: rest, hpw, x, hx, hxt, hmax => by
    have hpw' := List.pairwise_cons.mp hpw
    rcases List.mem_cons.mp hx with rfl | hxr
    · rw [zohStep, ite_eq_left_iff.mpr (fun hn ↦ (hn hxt).elim)]
    · have hns : ¬ s ≤ t.1 := fun hst ↦
        not_le_of_gt (hpw'.1 x hxr) (hmax s List.mem_cons_self hst)
      rw [zohStep, ite_eq_right_iff.mpr (fun hn ↦ (hns hn).elim)]
      exact zohStep_max v a₀ t hpw'.2 x hxr hxt fun y hy ↦ hmax y (List.mem_cons_of_mem s hy)

/-- For ANY measurable space `A`, `zohFun a₀ e : IntervalSubtype ℓ → A` is measurable. -/
theorem zohFun_measurable {A : Type u} [MeasurableSpace A] {ℓ : ℝ≥0} (a₀ : A)
    (e : EventStream A ℓ) : Measurable (zohFun a₀ e) := by
  let v : ℝ → A := fun s ↦ if hs : s ∈ e.timestamps then e.val s hs else a₀
  let L : List ℝ := (e.timestamps.sort (· ≤ ·)).reverse
  have hpw : L.Pairwise (· > ·) := by
    simpa [L, List.pairwise_reverse] using sort_pairwise_lt e.timestamps
  have heq : zohFun a₀ e = zohStep v a₀ L := by
    funext t; rw [zohFun_def]; dsimp only
    by_cases h : (e.timestamps.filter (· ≤ t.1)).Nonempty
    · rw [dite_eq_left_of_eq_true (eq_true h)]
      set m := (e.timestamps.filter (· ≤ t.1)).max' h
      have hm_mem := Finset.mem_filter.mp (Finset.max'_mem _ h)
      rw [zohStep_max v a₀ t hpw m (by simpa [L] using hm_mem.1) hm_mem.2 fun y hy hyt ↦
        Finset.le_max' _ y (Finset.mem_filter.mpr ⟨by simpa [L] using hy, hyt⟩)]
      dsimp only [v]; rw [dite_eq_left_of_eq_true (eq_true hm_mem.1)]
    · rw [dite_eq_right_of_eq_false (eq_false h), zohStep_lt v a₀ t fun x hx ↦ by
        by_contra hle; push Not at hle
        exact h ⟨x, Finset.mem_filter.mpr ⟨by simpa [L] using hx, hle⟩⟩]
  rw [heq]; exact zohStep_measurable v a₀ L

/-- The last event value strictly before `a` (or `a₀` if no timestamp satisfies `s < a`). -/
noncomputable def zohLastBefore {A : Type u} {ℓ : ℝ≥0} (a₀ : A) (e : EventStream A ℓ)
    (a : ℝ) : A :=
  let prev := e.timestamps.filter (· < a)
  if h : prev.Nonempty then
    e.val (prev.max' h) (Finset.mem_filter.mp (Finset.max'_mem _ h)).1
  else a₀

lemma zohLastBefore_def {A : Type u} {ℓ : ℝ≥0} (a₀ : A) (e : EventStream A ℓ) (a : ℝ) :
    zohLastBefore a₀ e a = let prev := e.timestamps.filter (· < a)
      if h : prev.Nonempty then
        e.val (prev.max' h) (Finset.mem_filter.mp (Finset.max'_mem _ h)).1
      else a₀ := by rfl

@[simp] lemma zohLastBefore_of_le_zero {A : Type u} {ℓ : ℝ≥0} (a₀ : A) (e : EventStream A ℓ)
    {a : ℝ} (ha : a ≤ 0) : zohLastBefore a₀ e a = a₀ := by
  have hemp : ¬ (e.timestamps.filter (· < a)).Nonempty := fun ⟨s, hs⟩ ↦ by
    linarith [e.zero_le_of_mem (Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2]
  rw [zohLastBefore_def]; dsimp only; exact dite_eq_right_of_eq_false (eq_false hemp)

private lemma zoh_eval_shift_eq {A : Type u} {ℓ ℓ' : ℝ≥0} (a₀ : A) (e : EventStream A ℓ)
    (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ) (P Q : ℝ → Prop) [DecidablePred P] [DecidablePred Q]
    (hlow : ∀ s, s < (a : ℝ) → P s) (hhi : ∀ s, P s → s ≤ (a : ℝ) + (ℓ' : ℝ))
    (hshift : ∀ u : ℝ, 0 ≤ u → u ≤ (ℓ' : ℝ) → (Q u ↔ P (u + (a : ℝ)))) :
    (if h : ((e.restrict a ha).timestamps.filter Q).Nonempty then
        (e.restrict a ha).val (((e.restrict a ha).timestamps.filter Q).max' h)
          (Finset.mem_filter.mp (Finset.max'_mem _ h)).1
      else zohLastBefore a₀ e (a : ℝ)) =
    (if h : (e.timestamps.filter P).Nonempty then
        e.val ((e.timestamps.filter P).max' h) (Finset.mem_filter.mp (Finset.max'_mem _ h)).1
      else a₀) := by
  let p₁ := (e.restrict a ha).timestamps.filter Q; let p₂ := e.timestamps.filter P
  by_cases h₁ : p₁.Nonempty
  · have hbd : ∀ u ∈ p₁, u + (a : ℝ) ∈ p₂ := fun u hu ↦ by
      obtain ⟨hu_r, huQ⟩ := Finset.mem_filter.mp hu
      obtain ⟨huIcc, hua⟩ := (EventStream.mem_restrict_timestamps a ha e u).mp hu_r
      exact Finset.mem_filter.mpr ⟨hua, (hshift u huIcc.1 huIcc.2).mp huQ⟩
    have h₂ : p₂.Nonempty := ⟨p₁.max' h₁ + (a : ℝ), hbd _ (Finset.max'_mem _ h₁)⟩
    have hmax : p₂.max' h₂ = p₁.max' h₁ + (a : ℝ) := by
      refine (Finset.max'_eq_iff _ h₂ _).mpr ⟨hbd _ (Finset.max'_mem _ h₁), fun s hs ↦ ?_⟩
      obtain ⟨hs_e, hsP⟩ := Finset.mem_filter.mp hs
      rcases lt_or_ge s (a : ℝ) with hsa | has
      · linarith [((EventStream.mem_restrict_timestamps a ha e (p₁.max' h₁)).mp
          (Finset.mem_filter.mp (Finset.max'_mem _ h₁)).1).1.1]
      · have hs_le : s - (a : ℝ) ≤ (ℓ' : ℝ) := sub_le_iff_le_add'.mpr (by linarith [hhi s hsP])
        have hs₁ : s - (a : ℝ) ∈ p₁ := Finset.mem_filter.mpr
          ⟨(EventStream.mem_restrict_timestamps a ha e (s - (a : ℝ))).mpr
            ⟨⟨sub_nonneg.mpr has, hs_le⟩, by simpa [sub_add_cancel] using hs_e⟩,
            (hshift (s - (a : ℝ)) (sub_nonneg.mpr has) hs_le).mpr
              (by simpa [sub_add_cancel] using hsP)⟩
        linarith [Finset.le_max' p₁ (s - (a : ℝ)) hs₁]
    rw [dite_eq_left_of_eq_true (eq_true h₁), dite_eq_left_of_eq_true (eq_true h₂),
      EventStream.restrict_val]
    exact (e.val_congr hmax).symm
  · have hlow' : p₂ = e.timestamps.filter (· < (a : ℝ)) := by
      ext s; simp only [p₂, Finset.mem_filter]
      refine ⟨fun ⟨hs, hsP⟩ ↦ ⟨hs, ?_⟩, fun ⟨hs, hsa⟩ ↦ ⟨hs, hlow s hsa⟩⟩
      by_contra hge; push Not at hge
      have hs_le : s - (a : ℝ) ≤ (ℓ' : ℝ) := sub_le_iff_le_add'.mpr (by linarith [hhi s hsP])
      exact h₁ ⟨s - (a : ℝ), Finset.mem_filter.mpr
        ⟨(EventStream.mem_restrict_timestamps a ha e (s - (a : ℝ))).mpr
          ⟨⟨sub_nonneg.mpr hge, hs_le⟩, by simpa [sub_add_cancel] using hs⟩,
          (hshift (s - (a : ℝ)) (sub_nonneg.mpr hge) hs_le).mpr
            (by simpa [sub_add_cancel] using hsP)⟩⟩
    rw [dite_eq_right_of_eq_false (eq_false h₁), zohLastBefore_def]; dsimp only
    by_cases h₂ : p₂.Nonempty
    · have h₂' : (e.timestamps.filter (· < (a : ℝ))).Nonempty := hlow' ▸ h₂
      rw [dite_eq_left_of_eq_true (eq_true h₂), dite_eq_left_of_eq_true (eq_true h₂')]
      have hm : (e.timestamps.filter (· < (a : ℝ))).max' h₂' = p₂.max' h₂ := by simp_rw [hlow']
      exact e.val_congr hm
    · have h₂' : ¬ (e.timestamps.filter (· < (a : ℝ))).Nonempty := hlow' ▸ h₂
      rw [dite_eq_right_of_eq_false (eq_false h₂), dite_eq_right_of_eq_false (eq_false h₂')]

/-- Phase-shifted restriction law for ZOH reconstruction. -/
theorem zohFun_restrict {A : Type u} {ℓ ℓ' : ℝ≥0} (a₀ : A) (e : EventStream A ℓ)
    (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ) (t' : IntervalSubtype ℓ') :
    zohFun (zohLastBefore a₀ e (a : ℝ)) (e.restrict a ha) t' =
      zohFun a₀ e (intervalIncl a ha t') := by
  rw [zohFun_def, zohFun_def]; dsimp only; rw [intervalIncl_val]
  exact zoh_eval_shift_eq a₀ e a ha (· ≤ (a : ℝ) + t'.1) (· ≤ t'.1)
    (fun _ _ ↦ by linarith [t'.2.1]) (fun _ hs ↦ by linarith [t'.2.2])
    (fun _ _ _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)

private lemma zohLastBefore_restrict {A : Type u} {ℓ ℓ' ℓ'' : ℝ≥0} (a₀ : A) (e : EventStream A ℓ)
    (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ) (b : ℝ≥0) (hb : b + ℓ'' ≤ ℓ') :
    zohLastBefore (zohLastBefore a₀ e (a : ℝ)) (e.restrict a ha) (b : ℝ) =
      zohLastBefore a₀ e ((b : ℝ) + (a : ℝ)) := by
  have hbℓ' : (b : ℝ) ≤ (ℓ' : ℝ) := by
    have : (b : ℝ) + (ℓ'' : ℝ) ≤ (ℓ' : ℝ) := by exact_mod_cast hb
    linarith [ℓ''.coe_nonneg]
  rw [zohLastBefore_def, zohLastBefore_def]; dsimp only; rw [add_comm (b : ℝ) (a : ℝ)]
  exact zoh_eval_shift_eq a₀ e a ha (· < (a : ℝ) + (b : ℝ)) (· < (b : ℝ))
    (fun _ _ ↦ by linarith [b.coe_nonneg]) (fun _ hs ↦ by linarith)
    (fun _ _ _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)

private lemma zohLastBefore_glue_left {A : Type u} {ℓ ℓ' : ℝ≥0} (a₀ : A) (e₁ : EventStream A ℓ)
    (e₂ : EventStream A ℓ') (hcompat : (eventPresheaf A).Compatible e₁ e₂) :
    zohLastBefore a₀ (e₁.glue e₂ hcompat) (ℓ : ℝ) = zohLastBefore a₀ e₁ (ℓ : ℝ) := by
  have h := zohLastBefore_restrict a₀ (e₁.glue e₂ hcompat) 0 (by simp : (0 : ℝ≥0) + ℓ ≤ ℓ + ℓ')
    ℓ (by simp : ℓ + 0 ≤ ℓ)
  rw [NNReal.coe_zero, zohLastBefore_of_le_zero _ _ le_rfl,
    e₁.glue_restrict_left e₂ hcompat, add_zero] at h
  exact h.symm

/-- A length-`ℓ` section of the reconstructor state sheaf, pairing `init : A` with `input`. -/
@[ext] structure ZohSection (A : Type u) (ℓ : ℝ≥0) : Type u where
  /-- The held value entering `[0, ℓ]` just before `t = 0`. -/
  init : A
  /-- The input event stream over `[0, ℓ]`. -/
  input : EventStream A ℓ

/-- Phase-shifted restriction of a `ZohSection A ℓ` along `Ph_a : ⟨ℓ'⟩ ⟶ ⟨ℓ⟩`. -/
noncomputable def zohRestrict {A : Type u} {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ)
    (s : ZohSection A ℓ) : ZohSection A ℓ' where
  init := zohLastBefore s.init s.input (a : ℝ)
  input := s.input.restrict a ha

@[simp] lemma zohRestrict_init {A : Type u} {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ)
    (s : ZohSection A ℓ) :
    (zohRestrict a ha s).init = zohLastBefore s.init s.input (a : ℝ) := by rfl
@[simp] lemma zohRestrict_input {A : Type u} {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ)
    (s : ZohSection A ℓ) : (zohRestrict a ha s).input = s.input.restrict a ha := by rfl

/-- The `IntervalCat`-presheaf of ZOH reconstructor sections `ZohSection A ℓ`. -/
@[expose] noncomputable def zohPresheaf (A : Type u) : IntPresheaf.{u} where
  obj x := ZohSection A x.unop.length
  map f := ↾fun s ↦ zohRestrict (IntervalHom.phase f.unop) (IntervalHom.le f.unop) s
  map_id _ := by
    apply ConcreteCategory.hom_ext; intro s; apply ZohSection.ext
    · simp
    · exact EventStream.restrict_zero_self _ s.input
  map_comp f g := by
    apply ConcreteCategory.hom_ext; intro s; apply ZohSection.ext
    · simp only [types_comp_apply, unop_comp, IntervalHom.comp_phase_cat]
      exact (zohLastBefore_restrict s.init s.input (IntervalHom.phase f.unop)
        (IntervalHom.le f.unop) (IntervalHom.phase g.unop) (IntervalHom.le g.unop)).symm
    · exact (EventStream.restrict_restrict _ _ _ _ s.input).symm

/-- `zohPresheaf A` satisfies the `IntervalCat`-sheaf gluing property. -/
instance instIsIntSheafZohPresheaf (A : Type u) : IsIntSheaf (zohPresheaf A) where
  existsUnique_glue {ℓ ℓ' p₁ p₂} hcompat := by
    let p₁' : ZohSection A ℓ := p₁; let p₂' : ZohSection A ℓ' := p₂
    have hcompat_sec :
        zohRestrict ℓ (le_of_eq (add_zero ℓ)) p₁' = zohRestrict 0 (by simp) p₂' := hcompat
    have hinit : zohLastBefore p₁'.init p₁'.input (ℓ : ℝ) = p₂'.init := by
      simpa [zohRestrict] using congrArg ZohSection.init hcompat_sec
    have hcompE : (eventPresheaf A).Compatible p₁'.input p₂'.input :=
      (eventPresheaf_map_apply A (IntervalHom.rightEnd ℓ).op p₁'.input).trans
        ((congrArg ZohSection.input hcompat_sec).trans
          (eventPresheaf_map_apply A (IntervalHom.leftEnd ℓ').op p₂'.input).symm)
    let q : ZohSection A (ℓ + ℓ') := ⟨p₁'.init, p₁'.input.glue p₂'.input hcompE⟩
    refine ⟨q, ⟨?_, ?_⟩, fun q' ⟨hq'l, hq'r⟩ ↦ ?_⟩
    · apply ZohSection.ext
      · change zohLastBefore p₁'.init (p₁'.input.glue p₂'.input hcompE) ((0 : ℝ≥0) : ℝ) = p₁'.init
        rw [NNReal.coe_zero, zohLastBefore_of_le_zero _ _ le_rfl]
      · change (p₁'.input.glue p₂'.input hcompE).restrict 0 (by simp) = p₁'.input; simp
    · apply ZohSection.ext
      · change zohLastBefore p₁'.init (p₁'.input.glue p₂'.input hcompE) (ℓ : ℝ) = p₂'.init
        exact (zohLastBefore_glue_left p₁'.init p₁'.input p₂'.input hcompE).trans hinit
      · change (p₁'.input.glue p₂'.input hcompE).restrict ℓ (by simp) = p₂'.input; simp
    · let q'' : ZohSection A (ℓ + ℓ') := q'
      have hinit' : q''.init = p₁'.init := by
        have h := congrArg ZohSection.init hq'l
        change zohLastBefore q''.init q''.input ((0 : ℝ≥0) : ℝ) = p₁'.init at h
        rwa [NNReal.coe_zero, zohLastBefore_of_le_zero _ _ le_rfl] at h
      have hl : (eventSheaf A).obj.map (IntervalHom.leftIncl ℓ ℓ').op q''.input = p₁'.input :=
        show (eventPresheaf A).map (IntervalHom.leftIncl ℓ ℓ').op q''.input = p₁'.input from
          (eventPresheaf_map_apply A (IntervalHom.leftIncl ℓ ℓ').op q''.input).trans
            (congrArg ZohSection.input hq'l)
      have hr : (eventSheaf A).obj.map (IntervalHom.rightIncl ℓ ℓ').op q''.input = p₂'.input :=
        show (eventPresheaf A).map (IntervalHom.rightIncl ℓ ℓ').op q''.input = p₂'.input from
          (eventPresheaf_map_apply A (IntervalHom.rightIncl ℓ ℓ').op q''.input).trans
            (congrArg ZohSection.input hq'r)
      have hglue_eq : p₁'.input.glue p₂'.input hcompE = (eventSheaf A).glue hcompE :=
        (eventSheaf A).glue_unique hcompE
          ((eventPresheaf_map_apply A _ _).trans (p₁'.input.glue_restrict_left p₂'.input hcompE))
          ((eventPresheaf_map_apply A _ _).trans (p₁'.input.glue_restrict_right p₂'.input hcompE))
      exact ZohSection.ext hinit' (((eventSheaf A).glue_unique hcompE hl hr).trans hglue_eq.symm)

/-- The `IntervalCat`-sheaf of ZOH reconstructor sections. -/
@[expose] noncomputable def zohSheaf (A : Type u) : IntSheaf.{u} := IntSheaf.mk (zohPresheaf A)

/-- The ZOH reconstructor machine into `rawStreamSheaf A`. -/
@[expose] noncomputable def reconstructor (A : Type u) :
    Machine (eventSheaf.{u} A) (rawStreamSheaf.{u} A) where
  apex := zohSheaf A
  fin := IntSheaf.homMk
    { app := fun _ ↦ ↾ZohSection.input
      naturality := fun _ _ f ↦ by
        apply ConcreteCategory.hom_ext; intro s
        exact (eventPresheaf_map_apply A f s.input).symm }
  fout := IntSheaf.homMk
    { app := fun _ ↦ ↾fun s ↦ zohFun s.init s.input
      naturality := fun _ _ f ↦ by
        apply ConcreteCategory.hom_ext; intro s; funext t'
        exact zohFun_restrict s.init s.input (IntervalHom.phase f.unop)
          (IntervalHom.le f.unop) t' }

/-- Codiscrete ZOH reconstructor machine. -/
@[expose] noncomputable def reconstructorTrivial (A : Type u) :
    Machine (eventSheaf.{u} A) (contSheaf.{u} (TopCat.trivial.obj A)) where
  apex := zohSheaf A
  fin := (reconstructor A).fin
  fout := (reconstructor A).fout ≫ (contTrivialIsoRawStream A).inv

lemma reconstructor_def (A : Type u) : reconstructor A =
    ⟨zohSheaf A, (reconstructor A).fin, (reconstructor A).fout⟩ := rfl
@[simp] lemma reconstructor_fin_app (A : Type u) (x : IntervalCatᵒᵖ)
    (s : ZohSection A x.unop.length) : (reconstructor A).fin.hom.app x s = s.input := rfl
@[simp] lemma reconstructor_fout_app (A : Type u) (x : IntervalCatᵒᵖ)
    (s : ZohSection A x.unop.length) :
    (reconstructor A).fout.hom.app x s = zohFun s.init s.input := rfl
@[simp] lemma reconstructorTrivial_fout_app_apply (A : Type u) (x : IntervalCatᵒᵖ)
    (s : ZohSection A x.unop.length) (t : IntervalSubtype x.unop.length) :
    (DFunLike.coe (F := C(IntervalSubtype x.unop.length, TopCat.trivial.obj A))
      ((reconstructorTrivial A).fout.hom.app x s)) t = zohFun s.init s.input t :=
  contTrivialIsoRawStream_inv_app_apply A x ((reconstructor A).fout.hom.app x s) t

private lemma zohFilter_map_eq {A B : Type u} {ℓ : ℝ≥0} (f : A → B) (a₀ : A)
    (e : EventStream A ℓ) (P : ℝ → Prop) [DecidablePred P] :
    f (if h : (e.timestamps.filter P).Nonempty then
        e.val ((e.timestamps.filter P).max' h) (Finset.mem_filter.mp (Finset.max'_mem _ h)).1
      else a₀) =
    (if h' : ((e.map f).timestamps.filter P).Nonempty then
        (e.map f).val (((e.map f).timestamps.filter P).max' h')
          (Finset.mem_filter.mp (Finset.max'_mem _ h')).1
      else f a₀) := by
  have hfilt : (e.map f).timestamps.filter P = e.timestamps.filter P := by
    rw [EventStream.map_timestamps]
  by_cases h : (e.timestamps.filter P).Nonempty
  · have h' : ((e.map f).timestamps.filter P).Nonempty := hfilt ▸ h
    rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h')]
    have hm : ((e.map f).timestamps.filter P).max' h' = (e.timestamps.filter P).max' h := by
      simp_rw [hfilt]
    have hmem : (e.timestamps.filter P).max' h ∈ e.timestamps :=
      (Finset.mem_filter.mp (Finset.max'_mem _ h)).1
    have hmem' : (e.timestamps.filter P).max' h ∈ (e.map f).timestamps :=
      (EventStream.map_timestamps f e).symm ▸ hmem
    rw [(e.map f).val_congr (h₂ := hmem') hm]
    exact (congrArg f (e.val_congr rfl)).trans
      (eventStream_val_eq_of_eq (EventStream.map_def f e) hmem' hmem).symm
  · have h' : ¬ ((e.map f).timestamps.filter P).Nonempty := hfilt ▸ h
    rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]

/-- Functorial postcomposition on `zohSheaf` along `f : A → B`. -/
noncomputable def zohMap {A B : Type u} (f : A → B) : zohSheaf A ⟶ zohSheaf B :=
  IntSheaf.homMk
    { app := fun _ ↦ ↾fun s ↦ ⟨f s.init, s.input.map f⟩
      naturality := fun _ _ u ↦ by
        apply ConcreteCategory.hom_ext; intro s; apply ZohSection.ext
        · change f (zohLastBefore s.init s.input (IntervalHom.phase u.unop : ℝ)) =
            zohLastBefore (f s.init) (s.input.map f) (IntervalHom.phase u.unop : ℝ)
          rw [zohLastBefore_def, zohLastBefore_def]; dsimp only
          exact zohFilter_map_eq f s.init s.input (· < (IntervalHom.phase u.unop : ℝ))
        · change (s.input.restrict _ _).map f = (s.input.map f).restrict _ _
          exact EventStream.map_restrict f _ _ s.input }

/-- Functorial postcomposition on `rawStreamSheaf` along `f : A → B`. -/
def rawMap {A B : Type u} (f : A → B) : rawStreamSheaf A ⟶ rawStreamSheaf B :=
  IntSheaf.homMk
    { app := fun _ ↦ ↾fun s t ↦ f (s t)
      naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl }

/-- Naturality of the ZOH reconstructor (`zohFun` commutes with any `f : A → B`, together with the
naturality square in `IntSheaf`). -/
theorem reconstructor_natural {A B : Type u} (f : A → B) :
    (∀ {ℓ : ℝ≥0} (a₀ : A) (e : EventStream A ℓ) (t : IntervalSubtype ℓ),
      f (zohFun a₀ e t) = zohFun (f a₀) (e.map f) t) ∧
    (zohMap f ≫ (reconstructor B).fout = (reconstructor A).fout ≫ rawMap f) := by
  have hfun : ∀ {ℓ : ℝ≥0} (a₀ : A) (e : EventStream A ℓ) (t : IntervalSubtype ℓ),
      f (zohFun a₀ e t) = zohFun (f a₀) (e.map f) t := fun a₀ e t ↦ by
    rw [zohFun_def, zohFun_def]; exact zohFilter_map_eq f a₀ e (· ≤ t.1)
  refine ⟨hfun, ?_⟩
  apply IntSheaf.hom_ext; intro ℓ; apply ConcreteCategory.hom_ext; intro s; funext t
  exact (hfun s.init s.input t).symm

/-- In the standard Euclidean topology on `ℝ`, a ZOH reconstructed stream is not continuous in
general: `singleton (1/2) 1` on `[0, 1]` jumps from `0` to `1` at `t = 1/2`. -/
theorem reconstructor_not_continuous_real :
    ∃ (e : EventStream ℝ 1), ¬ Continuous (zohFun (0 : ℝ) e) := by
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ) := ⟨by norm_num, by norm_num⟩
  let e : EventStream ℝ 1 := EventStream.singleton (1 / 2) ht (1 : ℝ)
  refine ⟨e, fun hcont ↦ ?_⟩
  let t₀ : IntervalSubtype 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp (hcont.continuousAt (x := t₀)) (1 / 2) (by norm_num)
  let δ' : ℝ := min (δ / 2) (1 / 4)
  have hδ' : 0 < δ' := lt_min (by positivity) (by norm_num)
  let t' : IntervalSubtype 1 := ⟨1 / 2 - δ', by
    have : δ' ≤ 1 / 4 := min_le_right _ _; linarith, by
    rw [NNReal.coe_one]; linarith⟩
  have hdist : dist t' t₀ < δ := by
    rw [Subtype.dist_eq, Real.dist_eq, show t'.1 - t₀.1 = -δ' by simp [t', t₀],
      abs_neg, abs_of_pos hδ']
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hz₀ : zohFun (0 : ℝ) e t₀ = 1 := by
    rw [zohFun_def]; dsimp only
    rw [dite_eq_left_of_eq_true (eq_true ⟨1 / 2, Finset.mem_filter.mpr
      ⟨by simp [e], by norm_num [t₀]⟩⟩)]
    simp [e]
  have hz' : zohFun (0 : ℝ) e t' = 0 := (zohFun_piecewise_eq (0 : ℝ) e t').1 fun s hs ↦ by
    rw [EventStream.mem_singleton_timestamps] at hs; subst hs
    change 1 / 2 - δ' < 1 / 2; linarith
  have hbad := hball hdist; rw [hz', hz₀, Real.dist_eq] at hbad; norm_num at hbad

/-- The ZOH reconstructor is input-total. -/
theorem reconstructor_isInputTotal (A : Type u) : (reconstructor.{u} A).IsInputTotal := by
  rw [Machine.isInputTotal_iff, isTotalMorph_iff_forall_length]
  intro ℓ ε s a' ha'; let s' : ZohSection A ℓ := s; let a'' : EventStream A (ℓ + ε) := a'
  refine ⟨⟨s'.init, a''⟩, ZohSection.ext ?_
    ((eventPresheaf_map_apply A (IntervalHom.leftIncl ℓ ε).op a'').symm.trans ha'), rfl⟩
  change zohLastBefore s'.init a'' ((0 : ℝ≥0) : ℝ) = s'.init
  rw [NNReal.coe_zero, zohLastBefore_of_le_zero _ _ le_rfl]

/-- The ZOH reconstructor is input-deterministic. -/
theorem reconstructor_isInputDeterministic (A : Type u) :
    (reconstructor.{u} A).IsInputDeterministic := by
  rw [Machine.isInputDeterministic_iff, isDeterministicMorph_iff_forall_length]
  intro ℓ ε s₁ s₂ hl hr
  let s₁' : ZohSection A (ℓ + ε) := s₁; let s₂' : ZohSection A (ℓ + ε) := s₂
  have hinit : s₁'.init = s₂'.init := by
    have h := congrArg ZohSection.init hl
    change zohLastBefore s₁'.init s₁'.input ((0 : ℝ≥0) : ℝ) =
      zohLastBefore s₂'.init s₂'.input ((0 : ℝ≥0) : ℝ) at h
    simpa using h
  exact ZohSection.ext hinit hr

end Reconstructor

end Papers.arxiv_2005_04715
