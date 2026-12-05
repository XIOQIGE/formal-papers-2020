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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2005_04715.LipschitzStreams
public import TauCeti.Dynamics.Flow.TimeDependent

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Continuous Dynamics, $C^1$ Streams, and Saturated Body Integrator

Formalizes 1-jet $C^1$ streams `c1Sheaf`, continuous dynamical systems (`ex:cds`), measurable
streams `measurableStreamSheaf`, and the saturated body integrator (`def:body`) from Chapters 2
and 4 (`20_background.tex` 90–107, `40_examples.tex` 149–172) of Zardini–Spivak–Censi–Frazzoli
(`arXiv:2005.04715v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2005_04715.intervalClamp`: projection clamp from `ℝ` onto `[0, ℓ]` preserving
  Lipschitz and integral shift laws.
* `Papers.arxiv_2005_04715.NaiveC1Stream`,
  `Papers.arxiv_2005_04715.not_isIntSheaf_naiveC1Presheaf`: un-anchored $C^1$ presheaf
  counterexample proving that omitting endpoint derivatives breaks sheaf gluing.
* `Papers.arxiv_2005_04715.C1Section`, `Papers.arxiv_2005_04715.c1Sheaf`,
  `Papers.arxiv_2005_04715.c1ToCont`: 1-jet $C^1$ stream sheaf tracking value and derivative at
  endpoints and its subsheaf inclusion into `contSheaf`.
* `Papers.arxiv_2005_04715.ContinuousDynamicalSystem`,
  `Papers.arxiv_2005_04715.cdsSheaf`, `Papers.arxiv_2005_04715.cdsMachine`,
  `Papers.arxiv_2005_04715.blowup_cds_not_total`: time-dependent ODE CDS machines using
  `TauCeti.Dynamics.Flow.TimeDependent`, together with a superlinear finite-time blowup
  counterexample showing global boundedness/Lipschitz regularity is necessary for totality.
* `Papers.arxiv_2005_04715.MeasurableStream`,
  `Papers.arxiv_2005_04715.measurableStreamSheaf`,
  `Papers.arxiv_2005_04715.sat`, `Papers.arxiv_2005_04715.sat_not_differentiableAt`,
  `Papers.arxiv_2005_04715.satBodySheaf`,
  `Papers.arxiv_2005_04715.satBodyMachine`: Carathéodory measurable stream sheaf, actuator
  saturation `sat b`, non-differentiability witness at `±b`, and saturated body integrator machine.

## Source correspondence

* Section 2, Example  (`chapters/20_background.tex` lines 90–107): `C1Section`,
  `c1Sheaf`, `ContinuousDynamicalSystem`, `cdsSheaf`, `cdsMachine`, `blowup_cds_not_total`.
* Section 4.2.3, Definition  (`chapters/40_examples.tex` lines 149–173):
  `MeasurableStream`, `measurableStreamSheaf`, `sat`, `sat_not_differentiableAt`, `satBodySheaf`,
  `satBodyMachine`, `satBodyMachine_hasDerivAt_of_continuousAt`.

## Formalization Notes

*  (`chapters/20_background.tex` lines 90–107): (1) bare $C^1$ streams without
  1-jet endpoint derivatives fail sheaf gluing (`not_isIntSheaf_naiveC1Presheaf`); (2) arbitrary
  smooth vector fields need not admit global solutions on `[0, ℓ]` (`blowup_cds_not_total`).
*  (`chapters/40_examples.tex` lines 155–169): actuator saturation `sat b` is
  Lipschitz (`1`-Lipschitz) rather than $C^1$ (`sat_not_differentiableAt`), so `satBodyMachine`
  accepts Carathéodory measurable controls and outputs `b`-Lipschitz pose trajectories.
-/

public section
noncomputable section
open scoped NNReal Topology
namespace Papers.arxiv_2005_04715
open CategoryTheory CategoryTheory.Limits Opposite intervalIntegral
open IntervalHom (phase leftIncl rightIncl leftIncl_phase rightIncl_phase)
open MeasureTheory (volume IntegrableOn)
universe u v w

/-! ### 1. Interval Clamp and Integral Shift Helpers -/
/-- Clamps `t : ℝ` into `IntervalSubtype ℓ = [0, ℓ]`. -/
def intervalClamp (ℓ : ℝ≥0) (t : ℝ) : IntervalSubtype ℓ := Set.projIcc 0 (ℓ : ℝ) ℓ.coe_nonneg t
lemma intervalClamp_def (ℓ : ℝ≥0) :
    intervalClamp ℓ = Set.projIcc 0 (ℓ : ℝ) ℓ.coe_nonneg := by rfl
@[simp] lemma intervalClamp_of_mem {ℓ : ℝ≥0} {t : ℝ} (ht : t ∈ IntervalSet ℓ) :
    intervalClamp ℓ t = ⟨t, ht⟩ := Set.projIcc_of_mem ℓ.coe_nonneg ht
lemma intervalClamp_of_le {ℓ : ℝ≥0} {t : ℝ} (ht : t ≤ 0) :
    intervalClamp ℓ t = intervalZero ℓ := Set.projIcc_of_le_left ℓ.coe_nonneg ht
@[simp] lemma continuous_intervalClamp (ℓ : ℝ≥0) :
    Continuous (intervalClamp ℓ) := continuous_projIcc (h := ℓ.coe_nonneg)
@[simp] lemma lipschitzWith_intervalClamp (ℓ : ℝ≥0) :
    LipschitzWith 1 (intervalClamp ℓ) := LipschitzWith.projIcc ℓ.coe_nonneg
lemma measurable_intervalClamp (ℓ : ℝ≥0) :
    Measurable (intervalClamp ℓ) := (continuous_intervalClamp ℓ).measurable
lemma intervalClamp_add_of_mem {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ) {τ : ℝ}
    (hτ : τ ∈ IntervalSet ℓ') :
    intervalClamp ℓ ((a : ℝ) + τ) = intervalIncl a ha (intervalClamp ℓ' τ) := by
  have ha' : (a : ℝ) + (ℓ' : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast ha
  rw [intervalClamp_of_mem ⟨add_nonneg a.coe_nonneg hτ.1, by linarith [hτ.2]⟩,
    intervalClamp_of_mem hτ]; ext; simp
lemma intervalIntegral_incl_clamp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ) (g : IntervalSubtype ℓ → E) {u : ℝ}
    (hu : u ∈ IntervalSet ℓ') : ∫ τ in (0 : ℝ)..u, g (intervalIncl a ha (intervalClamp ℓ' τ)) =
      ∫ τ in (a : ℝ)..((a : ℝ) + u), g (intervalClamp ℓ τ) := by
  have hsh := integral_comp_add_left (fun τ ↦ g (intervalClamp ℓ τ)) (a : ℝ) (a := 0) (b := u)
  rw [add_zero] at hsh; refine (integral_congr fun τ hτ ↦ ?_).trans hsh
  rw [Set.uIcc_of_le hu.1] at hτ; rw [intervalClamp_add_of_mem a ha ⟨hτ.1, hτ.2.trans hu.2⟩]

/-! ### 2. Naive $C^1$ Presheaf and Gluing Erratum -/
section NaiveC1
/-- Functions on `[0, ℓ]` extending to a $C^1$ function on `ℝ`. -/
@[expose] def NaiveC1Stream (A : Type u) [NormedAddCommGroup A] [NormedSpace ℝ A] (ℓ : ℝ≥0) :
    Type u := { f : IntervalSubtype ℓ → A // ∃ F : ℝ → A, ContDiff ℝ 1 F ∧ ∀ t, F t.1 = f t }
@[ext] lemma NaiveC1Stream.ext {A : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A] {ℓ : ℝ≥0}
    {p q : NaiveC1Stream A ℓ} (h : ∀ t, p.1 t = q.1 t) : p = q := Subtype.ext (funext h)
variable (A : Type u) [NormedAddCommGroup A] [NormedSpace ℝ A]
/-- Naive presheaf of $C^1$ functions on `[0, ℓ]` without tracking endpoint derivatives. -/
@[expose] def naiveC1Presheaf : IntPresheaf.{u} where
  obj x := NaiveC1Stream A x.unop.length
  map f := ↾fun s ↦ ⟨fun t ↦ s.1 (intervalIncl (phase f.unop) (IntervalHom.le f.unop) t),
    s.2.elim fun F ⟨hF, hFeq⟩ ↦ ⟨fun τ ↦ F ((phase f.unop : ℝ) + τ),
      hF.comp (contDiff_const.add contDiff_id),
      fun t ↦ hFeq (intervalIncl (phase f.unop) (IntervalHom.le f.unop) t)⟩⟩
  map_id _ := by
    ext (s : NaiveC1Stream A _) t; refine congrArg s.1 (Subtype.ext ?_)
    rw [intervalIncl_val, unop_id, IntervalHom.id_phase_cat, NNReal.coe_zero, zero_add]
  map_comp f g := ConcreteCategory.hom_ext _ _ fun s ↦ NaiveC1Stream.ext fun t ↦
    congrArg s.1 (intervalIncl_comp _ (IntervalHom.le f.unop) _ (IntervalHom.le g.unop) t).symm
@[simp] lemma naiveC1Presheaf_map_apply {x y : IntervalCatᵒᵖ} (f : x ⟶ y)
    (s : NaiveC1Stream A x.unop.length) (t : IntervalSubtype y.unop.length) :
    ((naiveC1Presheaf A).map f s).1 t =
      s.1 (intervalIncl (phase f.unop) (IntervalHom.le f.unop) t) := by rfl
@[simp] lemma naiveC1Presheaf_compatible_iff {ℓ ℓ' : ℝ≥0} (p : NaiveC1Stream A ℓ)
    (p' : NaiveC1Stream A ℓ') :
    (naiveC1Presheaf A).Compatible p p' ↔ p.1 (intervalEnd ℓ) = p'.1 (intervalZero ℓ') :=
  interval_compatible_iff (P := naiveC1Presheaf A) (fun {ℓ₀} s t ↦ (s : NaiveC1Stream A ℓ₀).1 t)
    (fun h ↦ NaiveC1Stream.ext fun t ↦ by rw [intervalZero_eq_zero (t := t)]; exact h)
    (fun _ _ _ ↦ rfl) p p'
private lemma slope_eq_const_contra {F : ℝ → ℝ} {c : ℝ} (hF : HasDerivAt F (deriv F c) c)
    {u v : ℕ → ℝ} (hul : Filter.Tendsto u Filter.atTop (𝓝 c)) (hu : ∀ n, u n ≠ c)
    (hvl : Filter.Tendsto v Filter.atTop (𝓝 c)) (hv : ∀ n, v n ≠ c)
    (hu0 : ∀ n, slope F c (u n) = 0) (hv1 : ∀ n, slope F c (v n) = 1) : False :=
  zero_ne_one ((tendsto_nhds_unique tendsto_const_nhds (((hasDerivAt_iff_tendsto_slope.mp hF).comp
    (tendsto_nhdsWithin_iff.mpr ⟨hul, Filter.Eventually.of_forall hu⟩)).congr hu0)).trans
    (tendsto_nhds_unique tendsto_const_nhds (((hasDerivAt_iff_tendsto_slope.mp hF).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hvl, Filter.Eventually.of_forall hv⟩)).congr hv1)).symm)
private lemma tendsto_inv_add_two : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2))
    Filter.atTop (𝓝 0) := tendsto_const_nhds.div_atTop
  (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
/-- Erratum witness: `naiveC1Presheaf ℝ` is not an `IntCat`-sheaf. -/
theorem not_isIntSheaf_naiveC1Presheaf : ¬ IsIntSheaf (naiveC1Presheaf ℝ) := by
  intro hsh
  let p₁ : NaiveC1Stream ℝ 1 := ⟨fun _ ↦ 0, fun _ ↦ 0, contDiff_const, fun _ ↦ rfl⟩
  let p₂ : NaiveC1Stream ℝ 1 := ⟨fun t ↦ t.1, fun τ ↦ τ, contDiff_id, fun _ ↦ rfl⟩
  obtain ⟨q, ⟨hql, hqr⟩, _⟩ :=
    hsh.existsUnique_glue ((naiveC1Presheaf_compatible_iff ℝ p₁ p₂).mpr rfl)
  obtain ⟨F, hF, hFeq⟩ := q.2; let q₀ : NaiveC1Stream ℝ (1 + 1) := q
  have hL {u : ℝ} (hu : u ∈ IntervalSet 1) : F u = 0 := by
    simpa [intervalIncl_val, leftIncl_phase] using
      (hFeq (intervalIncl (phase (leftIncl 1 1)) (IntervalHom.le _) ⟨u, hu⟩)).trans
        ((naiveC1Presheaf_map_apply ℝ (leftIncl 1 1).op q₀ ⟨u, hu⟩).symm.trans
          (congrArg (fun s : NaiveC1Stream ℝ 1 ↦ s.1 ⟨u, hu⟩) hql))
  have hR {u : ℝ} (hu : u ∈ IntervalSet 1) : F (1 + u) = u := by
    simpa [intervalIncl_val, rightIncl_phase] using
      (hFeq (intervalIncl (phase (rightIncl 1 1)) (IntervalHom.le _) ⟨u, hu⟩)).trans
        ((naiveC1Presheaf_map_apply ℝ (rightIncl 1 1).op q₀ ⟨u, hu⟩).symm.trans
          (congrArg (fun s : NaiveC1Stream ℝ 1 ↦ s.1 ⟨u, hu⟩) hqr))
  let h : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hp (n) : 0 < h n := by positivity
  have hl (n) : h n ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  refine slope_eq_const_contra (hF.differentiable one_ne_zero 1).hasDerivAt
    (by simpa [h] using tendsto_const_nhds.sub tendsto_inv_add_two)
    (fun n ↦ (sub_lt_self 1 (hp n)).ne)
    (by simpa [h] using tendsto_const_nhds.add tendsto_inv_add_two)
    (fun n ↦ (lt_add_of_pos_right 1 (hp n)).ne')
    (fun n ↦ by rw [slope_def_field, hL ⟨sub_nonneg.mpr (hl n), sub_le_self 1 (hp n).le⟩,
      hL ⟨zero_le_one, le_rfl⟩, sub_self, zero_div])
    (fun n ↦ by rw [slope_def_field, hR ⟨(hp n).le, hl n⟩, hL ⟨zero_le_one, le_rfl⟩,
      sub_zero, add_sub_cancel_left, div_self (hp n).ne'])
end NaiveC1

/-! ### 3. Faithful 1-Jet $C^1$ Sheaf (`c1Sheaf`) -/
section C1Sheaf
/-- A 1-jet $C^1$ section on `[0, ℓ]` storing `val`, continuous `vel`, and FTC relation. -/
@[ext] structure C1Section (A : Type u) [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    (ℓ : ℝ≥0) : Type u where
  /-- Position trajectory on `[0, ℓ]`. -/ val : IntervalSubtype ℓ → A
  /-- Velocity trajectory on `[0, ℓ]`. -/ vel : IntervalSubtype ℓ → A
  /-- Continuity of the velocity component. -/ continuous_vel : Continuous vel
  /-- FTC relation between `val` and `vel`. -/ integral_eq : ∀ t : IntervalSubtype ℓ,
    val t = val (intervalZero ℓ) + ∫ τ in (0 : ℝ)..t.1, vel (intervalClamp ℓ τ)
section C1API
variable {A : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A] {ℓ : ℝ≥0}
lemma C1Section.ext_apply {s₁ s₂ : C1Section A ℓ} (hv : ∀ t, s₁.val t = s₂.val t)
    (hd : ∀ t, s₁.vel t = s₂.vel t) : s₁ = s₂ := C1Section.ext (funext hv) (funext hd)
private def C1Section.extendVal (s : C1Section A ℓ) (t : ℝ) : A :=
  s.val (intervalZero ℓ) + ∫ τ in (0 : ℝ)..t, s.vel (intervalClamp ℓ τ)
private lemma C1Section.hasStrictDerivAt_extendVal (s : C1Section A ℓ) (t : ℝ) :
    HasStrictDerivAt s.extendVal (s.vel (intervalClamp ℓ t)) t :=
  ((s.continuous_vel.comp (continuous_intervalClamp ℓ)).integral_hasStrictDerivAt 0 t).const_add _
private lemma C1Section.extendVal_of_mem (s : C1Section A ℓ) {t : ℝ} (ht : t ∈ IntervalSet ℓ) :
    s.extendVal t = s.val ⟨t, ht⟩ := (s.integral_eq ⟨t, ht⟩).symm
/-- Every `C1Section` satisfies `HasDerivWithinAt` on `IntervalSet ℓ` with derivative `s.vel`. -/
lemma C1Section.hasDerivWithinAt (s : C1Section A ℓ) {t : ℝ} (ht : t ∈ IntervalSet ℓ) :
    HasDerivWithinAt (fun τ ↦ s.val (intervalClamp ℓ τ)) (s.vel ⟨t, ht⟩) (IntervalSet ℓ) t :=
  ((s.hasStrictDerivAt_extendVal t).hasDerivAt.hasDerivWithinAt.congr
    (fun _ hτ ↦ by rw [intervalClamp_of_mem hτ, s.extendVal_of_mem hτ])
    (by rw [intervalClamp_of_mem ht, s.extendVal_of_mem ht])).congr_deriv
    (by rw [intervalClamp_of_mem ht])
lemma C1Section.continuous_val (s : C1Section A ℓ) : Continuous s.val := by
  rw [show s.val = fun t : IntervalSubtype ℓ ↦ s.extendVal t.1 from
    funext fun t ↦ (s.extendVal_of_mem t.2).symm]
  exact (continuous_iff_continuousAt.mpr fun t ↦
    (s.hasStrictDerivAt_extendVal t).hasDerivAt.continuousAt).comp continuous_subtype_val
/-- For `0 < ℓ`, the velocity `s.vel` of a `C1Section` is uniquely determined by `s.val`. -/
theorem C1Section.vel_unique_of_pos (hℓ : 0 < ℓ) {s₁ s₂ : C1Section A ℓ}
    (hval : s₁.val = s₂.val) : s₁.vel = s₂.vel := funext fun t ↦
  UniqueDiffWithinAt.eq_deriv (IntervalSet ℓ) (uniqueDiffOn_Icc (NNReal.coe_pos.mpr hℓ) t.1 t.2)
    (hval ▸ s₁.hasDerivWithinAt t.2) (s₂.hasDerivWithinAt t.2)
/-- Every `C1Section` position trajectory `s.val` is Lipschitz continuous. -/
theorem C1Section.isLipschitzFun (s : C1Section A ℓ) : IsLipschitzFun s.val := by
  obtain ⟨C, hC⟩ := (isCompact_iff_isCompact_univ.mp
    (isCompact_intervalSet ℓ)).exists_bound_of_continuousOn s.continuous_vel.continuousOn
  refine (isLipschitzFun_iff _).mpr ⟨⟨max C 0, le_max_right C 0⟩,
    lipschitzWith_iff_dist_le_mul.mpr fun t₁ t₂ ↦ ?_⟩
  have hi (u v : ℝ) : IntervalIntegrable (fun τ ↦ s.vel (intervalClamp ℓ τ)) volume u v :=
    (s.continuous_vel.comp (continuous_intervalClamp ℓ)).intervalIntegrable u v
  rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq, show s.val t₁ - s.val t₂ = ∫ τ in t₂.1..t₁.1,
    s.vel (intervalClamp ℓ τ) from by rw [s.integral_eq t₁, s.integral_eq t₂,
      add_sub_add_left_eq_sub, integral_interval_sub_left (hi 0 _) (hi 0 _)]]
  exact norm_integral_le_of_norm_le_const fun τ _ ↦
    (hC (intervalClamp ℓ τ) (Set.mem_univ _)).trans (le_max_left C 0)
end C1API
section C1PresheafSection
variable (A : Type u) [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
/-- The presheaf of 1-jet $C^1$ sections `c1Presheaf A`. -/
@[expose] def c1Presheaf : IntPresheaf.{u} where
  obj x := C1Section A x.unop.length
  map {x y} f := ↾fun s ↦
    { val := fun t ↦ s.val (intervalIncl (phase f.unop) (IntervalHom.le f.unop) t)
      vel := fun t ↦ s.vel (intervalIncl (phase f.unop) (IntervalHom.le f.unop) t)
      continuous_vel := s.continuous_vel.comp (continuous_intervalIncl _ _)
      integral_eq := fun t ↦ by
        have hi (u v : ℝ) : IntervalIntegrable (fun τ ↦ s.vel (intervalClamp x.unop.length τ))
            volume u v :=
          (s.continuous_vel.comp (continuous_intervalClamp _)).intervalIntegrable u v
        have h1 := s.integral_eq (intervalIncl (phase f.unop) (IntervalHom.le f.unop) t)
        have h0 := s.integral_eq (intervalIncl (phase f.unop) (IntervalHom.le f.unop)
          (intervalZero y.unop.length))
        simp only [intervalIncl_val, intervalZero_val, add_zero] at h1 h0
        rw [intervalIntegral_incl_clamp _ _ s.vel t.2, h1, h0, add_assoc]
        exact congrArg (_ + ·) (integral_add_adjacent_intervals (hi 0 _) (hi _ _)).symm }
  map_id x := ConcreteCategory.hom_ext _ _ fun s ↦ by
    dsimp; have hid (t : IntervalSubtype x.unop.length) :
        intervalIncl (phase (𝟙 x).unop) (IntervalHom.le (𝟙 x).unop) t = t := Subtype.ext
      (by rw [intervalIncl_val, unop_id, IntervalHom.id_phase_cat, NNReal.coe_zero, zero_add])
    exact C1Section.ext_apply (fun t ↦ congrArg s.val (hid t)) (fun t ↦ congrArg s.vel (hid t))
  map_comp f g := ConcreteCategory.hom_ext _ _ fun s ↦ C1Section.ext_apply
    (fun t ↦ congrArg s.val (intervalIncl_comp _ _ _ _ t).symm)
    (fun t ↦ congrArg s.vel (intervalIncl_comp _ _ _ _ t).symm)
@[simp] lemma c1Presheaf_map_val {x y : IntervalCatᵒᵖ} (f : x ⟶ y)
    (s : C1Section A x.unop.length) (t : IntervalSubtype y.unop.length) : ((c1Presheaf A).map f
      s).val t = s.val (intervalIncl (phase f.unop) (IntervalHom.le f.unop) t) := by rfl
@[simp] lemma c1Presheaf_map_vel {x y : IntervalCatᵒᵖ} (f : x ⟶ y)
    (s : C1Section A x.unop.length) (t : IntervalSubtype y.unop.length) : ((c1Presheaf A).map f
      s).vel t = s.vel (intervalIncl (phase f.unop) (IntervalHom.le f.unop) t) := by rfl
@[simp] lemma c1Presheaf_compatible_iff {ℓ ℓ' : ℝ≥0} (p : C1Section A ℓ) (p' : C1Section A ℓ') :
    (c1Presheaf A).Compatible p p' ↔ p.val (intervalEnd ℓ) = p'.val (intervalZero ℓ') ∧
      p.vel (intervalEnd ℓ) = p'.vel (intervalZero ℓ') :=
  (interval_compatible_iff (P := c1Presheaf A)
    (fun {ℓ₀} s t ↦ ((s : C1Section A ℓ₀).val t, (s : C1Section A ℓ₀).vel t))
    (fun h ↦ C1Section.ext_apply
      (fun t ↦ by rw [intervalZero_eq_zero (t := t)]; exact congrArg Prod.fst h)
      (fun t ↦ by rw [intervalZero_eq_zero (t := t)]; exact congrArg Prod.snd h))
    (fun _ _ _ ↦ rfl) p p').trans Prod.ext_iff
private lemma c1_glue_integral_eq {ℓ ℓ' : ℝ≥0} (p₀ : C1Section A ℓ) (p₀' : C1Section A ℓ')
    (hvc : p₀.val (intervalEnd ℓ) = p₀'.val (intervalZero ℓ'))
    (hdc : p₀.vel (intervalEnd ℓ) = p₀'.vel (intervalZero ℓ')) (t : IntervalSubtype (ℓ + ℓ')) :
    intervalGlueFun p₀.val p₀'.val t = intervalGlueFun p₀.val p₀'.val (intervalZero (ℓ + ℓ')) +
      ∫ τ in (0 : ℝ)..t.1, intervalGlueFun p₀.vel p₀'.vel (intervalClamp (ℓ + ℓ') τ) := by
  have hv0 : intervalGlueFun p₀.val p₀'.val (intervalZero (ℓ + ℓ')) = p₀.val (intervalZero ℓ) :=
    by rw [intervalGlueFun_of_le ℓ.coe_nonneg]; congr 1; ext; simp
  have hli {u : ℝ} (hu : u ∈ IntervalSet ℓ) : ∫ τ in (0 : ℝ)..u, intervalGlueFun p₀.vel p₀'.vel
      (intervalClamp (ℓ + ℓ') τ) = ∫ τ in (0 : ℝ)..u, p₀.vel (intervalClamp ℓ τ) := by
    simpa [intervalGlueFun_leftIncl] using (intervalIntegral_incl_clamp 0
      (by simp : (0 : ℝ≥0) + ℓ ≤ ℓ + ℓ') (intervalGlueFun p₀.vel p₀'.vel) hu).symm
  rw [hv0]; rcases le_total t.1 (ℓ : ℝ) with ht | ht
  · rw [intervalGlueFun_of_le ht, hli ⟨t.2.1, ht⟩]
    simpa [min_eq_left ht] using p₀.integral_eq (intervalLeftProj ℓ ℓ' t)
  · have hri := intervalIntegral_incl_clamp ℓ (le_rfl : ℓ + ℓ' ≤ ℓ + ℓ')
      (intervalGlueFun p₀.vel p₀'.vel) ⟨sub_nonneg.mpr ht,
        sub_le_iff_le_add'.mpr (by have := t.2.2; push_cast at this; linarith)⟩
    simp only [add_sub_cancel, intervalGlueFun_rightIncl _ _ hdc] at hri
    have hi (u v : ℝ) : IntervalIntegrable
        (fun τ ↦ intervalGlueFun p₀.vel p₀'.vel (intervalClamp (ℓ + ℓ') τ)) volume u v :=
      ((continuous_intervalGlueFun p₀.continuous_vel p₀'.continuous_vel hdc).comp
        (continuous_intervalClamp _)).intervalIntegrable u v
    have hpe := p₀.integral_eq (intervalEnd ℓ)
    have hpt := p₀'.integral_eq (intervalRightProj ℓ ℓ' t)
    simp only [intervalEnd_val, intervalRightProj_val, max_eq_left (sub_nonneg.mpr ht)] at hpe hpt
    rw [intervalGlueFun_of_ge hvc ht, ← integral_add_adjacent_intervals (hi 0 _) (hi _ _),
      hli ⟨ℓ.coe_nonneg, le_rfl⟩, ← hri, hpt, ← hvc, hpe, add_assoc]
/-- Compatible 1-jet $C^1$ sections glue uniquely on `[0, ℓ + ℓ']`. -/
instance instIsIntSheafC1Presheaf : IsIntSheaf (c1Presheaf A) where
  existsUnique_glue {ℓ ℓ' p p'} hcompat := by
    let p₀ : C1Section A ℓ := p; let p₀' : C1Section A ℓ' := p'
    obtain ⟨hvc, hdc⟩ := (c1Presheaf_compatible_iff A p₀ p₀').mp hcompat
    refine ⟨⟨intervalGlueFun p₀.val p₀'.val, intervalGlueFun p₀.vel p₀'.vel,
      continuous_intervalGlueFun p₀.continuous_vel p₀'.continuous_vel hdc,
      c1_glue_integral_eq A p₀ p₀' hvc hdc⟩, ⟨C1Section.ext_apply (intervalGlueFun_leftIncl p₀.val
      p₀'.val) (intervalGlueFun_leftIncl p₀.vel p₀'.vel), C1Section.ext_apply
      (intervalGlueFun_rightIncl p₀.val p₀'.val hvc) (intervalGlueFun_rightIncl p₀.vel p₀'.vel
      hdc)⟩, fun q ⟨hql, hqr⟩ ↦ C1Section.ext (intervalGlueFun_unique p₀.val p₀'.val q.val
      (fun s ↦ congrArg (·.val s) hql) (fun s ↦ congrArg (·.val s) hqr)) (intervalGlueFun_unique
      p₀.vel p₀'.vel q.vel (fun s ↦ congrArg (·.vel s) hql) (fun s ↦ congrArg (·.vel s) hqr))⟩
/-- The $\mathsf{Int}$-sheaf $\mathsf{C}^1_A$ of 1-jet continuously differentiable streams. -/
@[expose] def c1Sheaf : IntSheaf.{u} := IntSheaf.mk (c1Presheaf A)
@[simp] lemma c1Sheaf_obj_obj (x : IntervalCatᵒᵖ) :
    (c1Sheaf A).obj.obj x = C1Section A x.unop.length := by rfl
/-- Canonical morphism $\mathsf{C}^1_A \to \mathsf{LCont}_A$ forgetting velocity. -/
def c1ToLipschitz : c1Sheaf A ⟶ lipschitzSheaf A :=
  IntSheaf.homMk ⟨fun _ ↦ ↾fun (s : C1Section A _) ↦ ⟨s.val, s.isLipschitzFun⟩,
    fun ⦃_ _⦄ _ ↦ by ext (s : C1Section A _); exact Subtype.ext rfl⟩
lemma c1ToLipschitz_def : c1ToLipschitz A = IntSheaf.homMk (S := c1Sheaf A)
    (T := lipschitzSheaf A) ⟨fun _ ↦ ↾fun (s : C1Section A _) ↦ ⟨s.val, s.isLipschitzFun⟩,
      fun ⦃_ _⦄ _ ↦ by ext (s : C1Section A _); exact Subtype.ext rfl⟩ := by rfl
@[simp] lemma c1ToLipschitz_app_val (x : IntervalCatᵒᵖ) (s : C1Section A x.unop.length)
    (t : IntervalSubtype x.unop.length) : ((c1ToLipschitz A).hom.app x s).1 t = s.val t := by rfl
/-- Canonical morphism $\mathsf{C}^1_A \to \mathsf{Cont}_A$ forgetting velocity & Lipschitz. -/
def c1ToCont : c1Sheaf A ⟶ contSheaf A := c1ToLipschitz A ≫ lipschitzToCont A
lemma c1ToCont_def : c1ToCont A = c1ToLipschitz A ≫ lipschitzToCont A := by rfl
@[simp] lemma c1ToCont_app (x : IntervalCatᵒᵖ) (s : C1Section A x.unop.length) :
    (c1ToCont A).hom.app x s = ⟨s.val, s.isLipschitzFun.continuous⟩ := by
  rw [c1ToCont_def]; exact ContinuousMap.ext fun t ↦
    (lipschitzToCont_app_apply A x _ t).trans (c1ToLipschitz_app_val A x s t)
end C1PresheafSection
end C1Sheaf

/-! ### 4. Continuous Dynamical Systems (`ex:cds`) -/
section ContinuousDynamicalSystems
/-- A continuous dynamical system with `dyn : S × A → S` and `rdt : S → B`. -/
structure ContinuousDynamicalSystem (A : Type u) (B : Type v) (S : Type w) :
    Type (max u v w) where
  /-- State dynamics vector field `dyn (s, a)`. -/ dyn : S × A → S
  /-- Readout map `rdt s`. -/ rdt : S → B
/-- Smooth non-Lipschitz vector field $\dot{s} = s^2$ witnessing finite-time blowup. -/
def blowupCds : ContinuousDynamicalSystem ℝ ℝ ℝ := ⟨fun p ↦ p.1 ^ 2, id⟩
lemma blowupCds_contDiff : ContDiff ℝ ⊤ blowupCds.dyn ∧ ContDiff ℝ ⊤ blowupCds.rdt :=
  ⟨contDiff_fst.pow 2, contDiff_id⟩
/-- Erratum witness: $\dot{s} = s^2$ without global Lipschitz bound fails totality on `[0, 1]`. -/
theorem blowup_cds_not_total :
    ¬ ∃ s : ℝ → ℝ, ContinuousOn s (Set.Icc 0 1) ∧ s 0 = 1 ∧
      ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt s (blowupCds.dyn (s t, 0)) (Set.Ici t) t := by
  rintro ⟨s, hs_cont, hs0, hs'⟩; let w : ℝ → ℝ := fun t ↦ (1 - t) * s t - 1
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hs_cont
  have hw_cont : ContinuousOn w (Set.Icc 0 1) :=
    ((continuous_const.sub continuous_id).continuousOn.mul hs_cont).sub continuousOn_const
  have hw_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt w (s t * w t) (Set.Ici t) t :=
    fun t ht ↦ ((((hasDerivAt_id t).const_sub 1).hasDerivWithinAt.mul
      (hs' t ht)).sub_const 1).congr_deriv (by dsimp [blowupCds, w]; ring)
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖s t * w t‖ ≤ max K 0 * ‖w t‖ := fun t ht ↦ by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right
      ((hK t (Set.Ico_subset_Icc_self ht)).trans (le_max_left K 0)) (norm_nonneg _)
  have hw1 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hw_cont hw_deriv
    (by dsimp [w]; rw [hs0]; ring) hbound 1 ⟨zero_le_one, le_rfl⟩
  dsimp [w] at hw1; norm_num at hw1
/-- Sections of the CDS state sheaf over `[0, ℓ]`: `init : S` and `input : C1Section A ℓ`. -/
@[ext] structure CdsSection (A S : Type u) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] (ℓ : ℝ≥0) : Type u where
  /-- Initial state `s(0) : S`. -/ init : S
  /-- Input $C^1$ stream on `[0, ℓ]`. -/ input : C1Section A ℓ
private lemma incl_leftIncl_zero (ℓ ℓ' : ℝ≥0) : intervalIncl (phase (leftIncl ℓ ℓ'))
    (IntervalHom.le (leftIncl ℓ ℓ')) (intervalZero ℓ) = intervalZero (ℓ + ℓ') := by ext; simp
private lemma incl_rightIncl_zero (ℓ ℓ' : ℝ≥0) : intervalIncl (phase (rightIncl ℓ ℓ').op.unop)
    (IntervalHom.le (rightIncl ℓ ℓ').op.unop) (intervalZero ℓ') =
    intervalIncl (phase (leftIncl ℓ ℓ')) (IntervalHom.le (leftIncl ℓ ℓ')) (intervalEnd ℓ) := by
  ext; simp
section GlobalCdsRun
variable {A B S : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup S]
private def cdsField (cds : ContinuousDynamicalSystem A B S) {ℓ : ℝ≥0} (a : C1Section A ℓ)
    (t : ℝ) (s : S) : S := cds.dyn (s, a.val (intervalClamp ℓ t))
private lemma lipschitzWith_cdsSuspension (cds : ContinuousDynamicalSystem A B S) {Kdyn : ℝ≥0}
    (hlip : LipschitzWith Kdyn cds.dyn) {ℓ : ℝ≥0} (a : C1Section A ℓ) :
    ∃ K : ℝ≥0, LipschitzWith K (TauCeti.timeDependentSuspension (cdsField cds a)) := by
  obtain ⟨Ka, hKa⟩ := (isLipschitzFun_iff _).mp a.isLipschitzFun
  have hF : LipschitzWith (max 0 (Kdyn * max 1 (Ka * 1 * 1)))
      (fun p : ℝ × S ↦ ((1 : ℝ), cdsField cds a p.1 p.2)) := (LipschitzWith.const 1).prodMk
    (hlip.comp (LipschitzWith.prod_snd.prodMk
      ((hKa.comp (lipschitzWith_intervalClamp ℓ)).comp LipschitzWith.prod_fst)))
  exact ⟨_, by rwa [show TauCeti.timeDependentSuspension (cdsField cds a) = fun p ↦
    (1, cdsField cds a p.1 p.2) from funext fun p ↦ TauCeti.timeDependentSuspension_apply _ _ _]⟩
variable [NormedSpace ℝ S] [CompleteSpace S]
  (cds : ContinuousDynamicalSystem A B S) {Kdyn : ℝ≥0} (hlip : LipschitzWith Kdyn cds.dyn)
private def cdsFlow {ℓ : ℝ≥0} (a : C1Section A ℓ) (τ : ℝ) (init : S) : S :=
  TauCeti.timeDependentFlow (cdsField cds a)
    (lipschitzWith_cdsSuspension cds hlip a).choose_spec 0 τ init
private lemma cdsFlow_cont {ℓ : ℝ≥0} (a : C1Section A ℓ) {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} (hf : Continuous f) (init : S) : Continuous (fun τ ↦ cdsFlow cds hlip a (f τ)
      init) := (TauCeti.continuous_timeDependentFlow (cdsField cds a) _).comp
  ((continuous_const.prodMk hf).prodMk continuous_const)
/-- Unique state trajectory solving $\dot{s} = f^{\mathrm{dyn}}(s, a)$, $s(0) = \mathrm{init}$. -/
def cdsRunState (init : S) {ℓ : ℝ≥0} (a : C1Section A ℓ) (t : IntervalSubtype ℓ) : S :=
  cdsFlow cds hlip a t.1 init
@[simp] lemma cdsRunState_zero (init : S) {ℓ : ℝ≥0} (a : C1Section A ℓ) :
    cdsRunState cds hlip init a (intervalZero ℓ) = init := by simp [cdsRunState, cdsFlow]
private lemma cdsRunState_hasDerivAt_aux (init : S) {ℓ : ℝ≥0} (a : C1Section A ℓ) (τ : ℝ) :
    HasDerivAt (fun u ↦ cdsFlow cds hlip a u init) (cds.dyn (cdsFlow cds hlip a τ init,
      a.val (intervalClamp ℓ τ))) τ :=
  TauCeti.hasDerivAt_timeDependentFlow (cdsField cds a) _ 0 τ init
lemma cdsRunState_continuous (init : S) {ℓ : ℝ≥0} (a : C1Section A ℓ) :
    Continuous (cdsRunState cds hlip init a) := cdsFlow_cont cds hlip a continuous_subtype_val init
private lemma cdsRunState_eq_of_ode (init : S) {ℓ : ℝ≥0} (a : C1Section A ℓ) {g : ℝ → S}
    (hg_cont : Continuous g) (hg0 : g 0 = init) (hg_deriv : ∀ τ ∈ Set.Ico (0 : ℝ) ℓ,
      HasDerivWithinAt g (cds.dyn (g τ, a.val (intervalClamp ℓ τ))) (Set.Ici τ) τ)
    (t : IntervalSubtype ℓ) : g t.1 = cdsRunState cds hlip init a t := by
  have hvloc (τ) : LipschitzWith Kdyn (fun x ↦ cds.dyn (x, a.val (intervalClamp ℓ τ))) :=
    lipschitzWith_iff_dist_le_mul.mpr fun s₁ s₂ ↦ by
      simpa using lipschitzWith_iff_dist_le_mul.mp hlip
        (s₁, a.val (intervalClamp ℓ τ)) (s₂, a.val (intervalClamp ℓ τ))
  have hdist := dist_le_of_trajectories_ODE hvloc hg_cont.continuousOn hg_deriv
    (cdsFlow_cont cds hlip a continuous_id init).continuousOn
    (fun τ _ ↦ (cdsRunState_hasDerivAt_aux cds hlip init a τ).hasDerivWithinAt)
    (show dist (g 0) (cdsFlow cds hlip a 0 init) ≤ 0 by simp [cdsFlow, hg0]) t.1 t.2
  rwa [zero_mul, dist_le_zero] at hdist
/-- Semigroup restriction law for `cdsRunState`, proved via `dist_le_of_trajectories_ODE`. -/
lemma cdsRunState_restrict (init : S) {ℓ ℓ' : ℝ≥0} (f : IntervalCat.mk ℓ' ⟶ IntervalCat.mk ℓ)
    (a : C1Section A ℓ) (t : IntervalSubtype ℓ') :
    cdsRunState cds hlip init a (intervalIncl (phase f) (IntervalHom.le f) t) =
      cdsRunState cds hlip (cdsRunState cds hlip init a (intervalIncl (phase f)
        (IntervalHom.le f) (intervalZero ℓ'))) ((c1Presheaf A).map f.op a) t :=
  cdsRunState_eq_of_ode cds hlip _ ((c1Presheaf A).map f.op a)
    (g := fun τ ↦ cdsFlow cds hlip a ((phase f : ℝ) + τ) init)
    (cdsFlow_cont cds hlip a (continuous_const.add continuous_id) init)
    (by simp [cdsRunState, cdsFlow]) (fun τ hτ ↦ by
      have hd := (cdsRunState_hasDerivAt_aux cds hlip init a
        ((phase f : ℝ) + τ)).comp_const_add (phase f : ℝ) τ
      rw [intervalClamp_add_of_mem (phase f) (IntervalHom.le f) ⟨hτ.1, hτ.2.le⟩] at hd
      exact hd.hasDerivWithinAt) t
/-- Uniqueness of solutions to $\dot{s} = f^{\mathrm{dyn}}(s, a)$, $s(0) = \mathrm{init}$. -/
theorem cdsRunState_unique (init : S) {ℓ : ℝ≥0} (a : C1Section A ℓ) {s' : C1Section S ℓ}
    (hs0 : s'.val (intervalZero ℓ) = init)
    (hsvel : ∀ t : IntervalSubtype ℓ, s'.vel t = cds.dyn (s'.val t, a.val t))
    (t : IntervalSubtype ℓ) : s'.val t = cdsRunState cds hlip init a t := by
  have heq := cdsRunState_eq_of_ode cds hlip init a (g := fun τ ↦ s'.val (intervalClamp ℓ τ))
    (s'.continuous_val.comp (continuous_intervalClamp ℓ)) (by rw [intervalClamp_of_le le_rfl, hs0])
    (fun τ hτ ↦ by
      have hτ' : τ ∈ IntervalSet ℓ := ⟨hτ.1, hτ.2.le⟩
      have hd0 := s'.hasDerivWithinAt hτ'; rw [hsvel ⟨τ, hτ'⟩] at hd0
      exact (show HasDerivWithinAt (fun u ↦ s'.val (intervalClamp ℓ u)) (cds.dyn (s'.val
          (intervalClamp ℓ τ), a.val (intervalClamp ℓ τ))) (IntervalSet ℓ) τ by
        simpa only [intervalClamp_of_mem hτ'] using hd0).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ico_mem_nhdsGE hτ.2) fun z hz ↦ ⟨hτ.1.trans hz.1, hz.2.le⟩)) t
  rwa [intervalClamp_of_mem t.2] at heq
/-- State trajectory of a `CdsSection` packaged as a `C1Section S ℓ`. -/
def cdsStateC1 {ℓ : ℝ≥0} (d : CdsSection A S ℓ) : C1Section S ℓ where
  val := cdsRunState cds hlip d.init d.input
  vel t := cds.dyn (cdsRunState cds hlip d.init d.input t, d.input.val t)
  continuous_vel := hlip.continuous.comp
    ((cdsRunState_continuous cds hlip d.init d.input).prodMk d.input.continuous_val)
  integral_eq t := by
    have heq := TauCeti.timeDependentFlow_eq_integral (cdsField cds d.input)
      (lipschitzWith_cdsSuspension cds hlip d.input).choose_spec 0 t.1 d.init
    rw [cdsRunState_zero]; change cdsFlow cds hlip d.input t.1 d.init = d.init + ∫ τ in (0 : ℝ)..
      t.1, cds.dyn (cdsRunState cds hlip d.init d.input (intervalClamp ℓ τ), d.input.val _)
    dsimp only [cdsFlow]; rw [heq]; congr 1; refine integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le t.2.1] at hτ
    simp [cdsField, cdsRunState, cdsFlow, intervalClamp_of_mem ⟨hτ.1, hτ.2.trans t.2.2⟩]
@[simp] lemma cdsStateC1_val {ℓ : ℝ≥0} (d : CdsSection A S ℓ) (t : IntervalSubtype ℓ) :
    (cdsStateC1 cds hlip d).val t = cdsRunState cds hlip d.init d.input t := by rfl
@[simp] lemma cdsStateC1_vel {ℓ : ℝ≥0} (d : CdsSection A S ℓ) (t : IntervalSubtype ℓ) :
    (cdsStateC1 cds hlip d).vel t = cds.dyn (cdsRunState cds hlip d.init d.input t,
      d.input.val t) := by rfl
/-- The presheaf of CDS behaviors over `IntCat`. -/
@[expose] def cdsPresheaf : IntPresheaf.{u} where
  obj x := CdsSection A S x.unop.length
  map f := ↾fun d ↦
    { init := cdsRunState cds hlip d.init d.input (intervalIncl (phase f.unop)
        (IntervalHom.le f.unop) (intervalZero _))
      input := (c1Presheaf A).map f d.input }
  map_id x := ConcreteCategory.hom_ext _ _ fun d ↦ by
    dsimp; have hid : intervalIncl (phase (𝟙 x.unop)) (IntervalHom.le (𝟙 x.unop)) (intervalZero _)
        = intervalZero x.unop.length :=
      Subtype.ext (by rw [intervalIncl_val, IntervalHom.id_phase_cat, NNReal.coe_zero, zero_add])
    exact CdsSection.ext ((congrArg (cdsRunState cds hlip d.init d.input)
        (by simpa [unop_id] using hid)).trans (cdsRunState_zero cds hlip d.init d.input))
      (ConcreteCategory.congr_hom ((c1Presheaf A).map_id x) d.input)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun d ↦ CdsSection.ext (by
    rw [show intervalIncl (phase (f ≫ g).unop) (IntervalHom.le (f ≫ g).unop) (intervalZero _) =
      intervalIncl (phase f.unop) (IntervalHom.le f.unop) (intervalIncl (phase g.unop)
        (IntervalHom.le g.unop) (intervalZero _)) from by ext; simp [add_comm]]
    exact cdsRunState_restrict cds hlip d.init f.unop d.input _)
    (ConcreteCategory.congr_hom ((c1Presheaf A).map_comp f g) d.input)
@[simp] lemma cdsPresheaf_map_init {x y : IntervalCatᵒᵖ} (f : x ⟶ y)
    (d : CdsSection A S x.unop.length) : ((cdsPresheaf cds hlip).map f d).init = cdsRunState cds
      hlip d.init d.input (intervalIncl (phase f.unop) (IntervalHom.le f.unop)
      (intervalZero y.unop.length)) := by rfl
@[simp] lemma cdsPresheaf_map_input {x y : IntervalCatᵒᵖ} (f : x ⟶ y)
    (d : CdsSection A S x.unop.length) :
    ((cdsPresheaf cds hlip).map f d).input = (c1Presheaf A).map f d.input := by rfl
private lemma cdsPresheaf_leftIncl_init {ℓ ε : ℝ≥0} (d : CdsSection A S (ℓ + ε)) :
    ((cdsPresheaf cds hlip).map (leftIncl ℓ ε).op d).init = d.init := by
  rw [cdsPresheaf_map_init, Quiver.Hom.unop_op, incl_leftIncl_zero, cdsRunState_zero]
lemma cdsPresheaf_compatible_iff {ℓ ℓ' : ℝ≥0} (p : CdsSection A S ℓ) (p' : CdsSection A S ℓ') :
    (cdsPresheaf cds hlip).Compatible p p' ↔ cdsRunState cds hlip p.init p.input (intervalEnd ℓ) =
      p'.init ∧ (c1Presheaf A).Compatible p.input p'.input := by
  have he : intervalIncl (phase (IntervalHom.rightEnd ℓ)) (IntervalHom.le _) (intervalZero 0) =
      intervalEnd ℓ := by ext; simp
  have hz : intervalIncl (phase (IntervalHom.leftEnd ℓ')) (IntervalHom.le _) (intervalZero 0) =
      intervalZero ℓ' := by ext; simp
  refine ⟨fun h ↦ ?_, fun ⟨hs, ha⟩ ↦ (IntPresheaf.compatible_def (cdsPresheaf cds hlip) p p').mpr
    (CdsSection.ext (by rw [cdsPresheaf_map_init, cdsPresheaf_map_init, Quiver.Hom.unop_op,
        Quiver.Hom.unop_op, he, hz, cdsRunState_zero, hs])
      ((IntPresheaf.compatible_def (c1Presheaf A) p.input p'.input).mp ha))⟩
  have h' := (IntPresheaf.compatible_def (cdsPresheaf cds hlip) p p').mp h
  have hi := congrArg CdsSection.init h'
  rw [cdsPresheaf_map_init, cdsPresheaf_map_init, Quiver.Hom.unop_op, Quiver.Hom.unop_op, he, hz,
    cdsRunState_zero] at hi
  exact ⟨hi, (IntPresheaf.compatible_def (c1Presheaf A) p.input p'.input).mpr
    (congrArg CdsSection.input h')⟩
/-- Left gluing identity for `cdsRunState` along `[0, ℓ] ↪ [0, ℓ + ℓ']`. -/
lemma cdsRunState_glue_left {ℓ ℓ' : ℝ≥0} (init : S) {p : C1Section A ℓ} {p' : C1Section A ℓ'}
    (hcompat : (c1Presheaf A).Compatible p p') (t : IntervalSubtype ℓ) :
    cdsRunState cds hlip init ((c1Sheaf A).glue hcompat) (intervalIncl (phase (leftIncl ℓ ℓ'))
      (IntervalHom.le (leftIncl ℓ ℓ')) t) = cdsRunState cds hlip init p t :=
  (cdsRunState_restrict cds hlip init (leftIncl ℓ ℓ') ((c1Sheaf A).glue hcompat) t).trans
    (congrArg₂ (fun s a ↦ cdsRunState cds hlip s a t)
      (by rw [incl_leftIncl_zero]; exact cdsRunState_zero cds hlip init _)
      ((c1Sheaf A).glue_left hcompat))
/-- Right gluing identity for `cdsRunState` along `[0, ℓ'] ↪ [0, ℓ + ℓ']`. -/
lemma cdsRunState_glue_right {ℓ ℓ' : ℝ≥0} (init : S) {p : C1Section A ℓ} {p' : C1Section A ℓ'}
    (hcompat : (c1Presheaf A).Compatible p p') (t : IntervalSubtype ℓ') :
    cdsRunState cds hlip init ((c1Sheaf A).glue hcompat) (intervalIncl (phase (rightIncl ℓ ℓ'))
      (IntervalHom.le (rightIncl ℓ ℓ')) t) =
      cdsRunState cds hlip (cdsRunState cds hlip init p (intervalEnd ℓ)) p' t :=
  (cdsRunState_restrict cds hlip init (rightIncl ℓ ℓ') ((c1Sheaf A).glue hcompat) t).trans
    (congrArg₂ (fun s a ↦ cdsRunState cds hlip s a t)
      (by rw [show intervalIncl (phase (rightIncl ℓ ℓ')) (IntervalHom.le _) (intervalZero ℓ') =
            intervalIncl (phase (leftIncl ℓ ℓ')) (IntervalHom.le _) (intervalEnd ℓ) from
            incl_rightIncl_zero ℓ ℓ']; exact cdsRunState_glue_left cds hlip init hcompat _)
      ((c1Sheaf A).glue_right hcompat))
/-- Compatible CDS sections glue uniquely on `[0, ℓ + ℓ']`. -/
instance instIsIntSheafCdsPresheaf : IsIntSheaf (cdsPresheaf cds hlip) where
  existsUnique_glue {ℓ ℓ' p p'} hcompat := by
    let p₀ : CdsSection A S ℓ := p; let p₀' : CdsSection A S ℓ' := p'
    obtain ⟨hs_c, ha_c⟩ := (cdsPresheaf_compatible_iff cds hlip p₀ p₀').mp hcompat
    let a_glue : C1Section A (ℓ + ℓ') := (c1Sheaf A).glue ha_c
    refine ⟨⟨p₀.init, a_glue⟩, ⟨CdsSection.ext (cdsPresheaf_leftIncl_init cds hlip _)
        ((c1Sheaf A).glue_left ha_c), CdsSection.ext ?_ ((c1Sheaf A).glue_right ha_c)⟩,
      fun q ⟨hql, hqr⟩ ↦ CdsSection.ext ((cdsPresheaf_leftIncl_init cds hlip q).symm.trans
        (congrArg CdsSection.init hql)) ((c1Sheaf A).glue_unique ha_c (congrArg (·.input) hql)
        (congrArg (·.input) hqr))⟩
    change cdsRunState cds hlip p₀.init a_glue _ = p₀'.init
    rw [incl_rightIncl_zero, cdsRunState_glue_left cds hlip p₀.init ha_c (intervalEnd ℓ), hs_c]
/-- The $\mathsf{Int}$-sheaf `cdsSheaf cds hlip` of trajectories of a globally Lipschitz CDS. -/
@[expose] def cdsSheaf : IntSheaf.{u} := IntSheaf.mk (cdsPresheaf cds hlip)
@[simp] lemma cdsSheaf_obj_obj (x : IntervalCatᵒᵖ) :
    (cdsSheaf cds hlip).obj.obj x = CdsSection A S x.unop.length := by rfl
section GlobalCdsMachine
variable [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
/-- Readout output trajectory $b = f^{\mathrm{rdt}}(s)$ of a `CdsSection` as a `C1Section B ℓ`. -/
def cdsOutputC1 (hrdt : ContDiff ℝ 1 cds.rdt) {ℓ : ℝ≥0} (d : CdsSection A S ℓ) : C1Section B ℓ :=
  let s := cdsStateC1 cds hlip d
  { val := fun t ↦ cds.rdt (s.val t)
    vel := fun t ↦ fderiv ℝ cds.rdt (s.val t) (s.vel t)
    continuous_vel :=
      ((contDiff_one_iff_fderiv.mp hrdt).2.comp s.continuous_val).clm_apply s.continuous_vel
    integral_eq := fun t ↦ by
      have hd := contDiff_one_iff_fderiv.mp hrdt
      have hint := integral_eq_sub_of_hasDerivAt (fun τ _ ↦ (hd.1 (s.extendVal τ)).hasFDerivAt
          |>.comp_hasDerivAt τ (s.hasStrictDerivAt_extendVal τ).hasDerivAt)
        (((hd.2.comp (continuous_iff_continuousAt.mpr fun τ ↦ (s.hasStrictDerivAt_extendVal
          τ).hasDerivAt.continuousAt)).clm_apply (s.continuous_vel.comp
          (continuous_intervalClamp ℓ))).intervalIntegrable 0 t.1)
      rw [integral_congr (g := fun τ ↦ fderiv ℝ cds.rdt (s.extendVal τ)
          (s.vel (intervalClamp ℓ τ))) fun τ hτ ↦ by
            rw [Set.uIcc_of_le t.2.1] at hτ
            have hm : τ ∈ IntervalSet ℓ := ⟨hτ.1, hτ.2.trans t.2.2⟩
            dsimp only; rw [intervalClamp_of_mem hm, ← s.extendVal_of_mem hm], hint]
      dsimp [Function.comp]; rw [s.extendVal_of_mem t.2,
        show (0 : ℝ) = (intervalZero ℓ).1 from rfl, s.extendVal_of_mem (intervalZero ℓ).2]; abel }
@[simp] lemma cdsOutputC1_val (hrdt : ContDiff ℝ 1 cds.rdt) {ℓ : ℝ≥0} (d : CdsSection A S ℓ)
    (t : IntervalSubtype ℓ) :
    (cdsOutputC1 cds hlip hrdt d).val t = cds.rdt ((cdsStateC1 cds hlip d).val t) := by rfl
@[simp] lemma cdsOutputC1_vel (hrdt : ContDiff ℝ 1 cds.rdt) {ℓ : ℝ≥0} (d : CdsSection A S ℓ)
    (t : IntervalSubtype ℓ) : (cdsOutputC1 cds hlip hrdt d).vel t = fderiv ℝ cds.rdt
      ((cdsStateC1 cds hlip d).val t) ((cdsStateC1 cds hlip d).vel t) := by rfl
/-- The `(c1Sheaf A, c1Sheaf B)`-machine of a globally Lipschitz CDS with $C^1$ readout. -/
@[expose] def cdsMachine (hrdt : ContDiff ℝ 1 cds.rdt) : Machine (c1Sheaf A) (c1Sheaf B) where
  apex := cdsSheaf cds hlip
  fin := IntSheaf.homMk ⟨fun _ ↦ ↾fun (d : CdsSection A S _) ↦ d.input,
    fun ⦃_ _⦄ _ ↦ by ext (d : CdsSection A S _); rfl⟩
  fout := IntSheaf.homMk ⟨fun _ ↦ ↾fun (d : CdsSection A S _) ↦ cdsOutputC1 cds hlip hrdt d,
    fun ⦃_ _⦄ f ↦ by
      ext (d : CdsSection A S _); let d' : CdsSection A S _ := (cdsPresheaf cds hlip).map f d
      have hst (t) : cdsRunState cds hlip d'.init d'.input t = cdsRunState cds hlip d.init
          d.input (intervalIncl (phase f.unop) (IntervalHom.le f.unop) t) :=
        (cdsRunState_restrict cds hlip d.init f.unop d.input t).symm
      change cdsOutputC1 cds hlip hrdt d' = (c1Presheaf B).map f (cdsOutputC1 cds hlip hrdt d)
      apply C1Section.ext_apply <;> intro t
      · simp only [cdsOutputC1_val, cdsStateC1_val, c1Presheaf_map_val]; exact congrArg _ (hst t)
      · simp only [cdsOutputC1_vel, cdsStateC1_val, cdsStateC1_vel, c1Presheaf_map_vel]
        rw [hst t]; rfl⟩
@[simp] lemma cdsMachine_apex (hrdt : ContDiff ℝ 1 cds.rdt) :
    (cdsMachine cds hlip hrdt).apex = cdsSheaf cds hlip := by rfl
@[simp] lemma cdsMachine_fin_app (hrdt : ContDiff ℝ 1 cds.rdt) (x : IntervalCatᵒᵖ)
    (d : CdsSection A S x.unop.length) :
    ((cdsMachine cds hlip hrdt).fin.hom.app x d : C1Section A x.unop.length) = d.input := by rfl
@[simp] lemma cdsMachine_fout_app (hrdt : ContDiff ℝ 1 cds.rdt) (x : IntervalCatᵒᵖ)
    (d : CdsSection A S x.unop.length) : ((cdsMachine cds hlip hrdt).fout.hom.app x d :
      C1Section B x.unop.length) = cdsOutputC1 cds hlip hrdt d := by rfl
/-- `cdsMachine` is input-total for any globally Lipschitz CDS with $C^1$ readout. -/
theorem cdsMachine_isInputTotal (hrdt : ContDiff ℝ 1 cds.rdt) :
    (cdsMachine cds hlip hrdt).IsInputTotal := by
  rw [Machine.isInputTotal_def, isTotalMorph_iff_forall_length]
  intro ℓ ε d a' ha'; let d₀ : CdsSection A S ℓ := d; let a'₀ : C1Section A (ℓ + ε) := a'
  exact ⟨(⟨d₀.init, a'₀⟩ : CdsSection A S (ℓ + ε)),
    CdsSection.ext (cdsPresheaf_leftIncl_init cds hlip _) ha', rfl⟩
/-- `cdsMachine` is input-deterministic for any globally Lipschitz CDS with $C^1$ readout. -/
theorem cdsMachine_isInputDeterministic (hrdt : ContDiff ℝ 1 cds.rdt) :
    (cdsMachine cds hlip hrdt).IsInputDeterministic := by
  rw [Machine.isInputDeterministic_def, isDeterministicMorph_iff_forall_length]
  intro ℓ ε d₁ d₂ hl ha; exact CdsSection.ext ((cdsPresheaf_leftIncl_init cds hlip d₁).symm.trans
    ((congrArg CdsSection.init hl).trans (cdsPresheaf_leftIncl_init cds hlip d₂))) ha
/-- Every section `d` of `cdsMachine` satisfies $\dot{s} = f^{\mathrm{dyn}}(s, a)$,
$s(0) = d.\mathrm{init}$, and $b = f^{\mathrm{rdt}}(s)$. -/
theorem cdsMachine_satisfies_ode_readout (hrdt : ContDiff ℝ 1 cds.rdt) {ℓ : ℝ≥0}
    (d : CdsSection A S ℓ) :
    let s := cdsStateC1 cds hlip d
    let b : C1Section B ℓ := (cdsMachine cds hlip hrdt).fout.hom.app (op (IntervalCat.mk ℓ)) d
    s.val (intervalZero ℓ) = d.init ∧
      (∀ t : IntervalSubtype ℓ, s.vel t = cds.dyn (s.val t, d.input.val t)) ∧
      (∀ {t : ℝ} (ht : t ∈ IntervalSet ℓ), HasDerivWithinAt (fun τ ↦ s.val (intervalClamp ℓ τ))
        (cds.dyn (s.val ⟨t, ht⟩, d.input.val ⟨t, ht⟩)) (IntervalSet ℓ) t) ∧
      (∀ t : IntervalSubtype ℓ, b.val t = cds.rdt (s.val t)) :=
  ⟨cdsRunState_zero cds hlip d.init d.input, fun _ ↦ rfl,
    fun ht ↦ (cdsStateC1 cds hlip d).hasDerivWithinAt ht, fun _ ↦ rfl⟩
end GlobalCdsMachine
end GlobalCdsRun
private def dampedLinearDyn :
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ e.symm ![-(e p.1 0) + e p.1 1 + e p.2 0, -(e p.1 0) - e p.1 1 + e p.2 1]
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp [e] <;> ring
      map_smul' := fun r p ↦ by ext i; fin_cases i <;> simp [e] <;> ring }
/-- Nontrivial 2D damped coupled linear CDS on `EuclideanSpace ℝ (Fin 2)`. -/
def dampedCoupledCds : ContinuousDynamicalSystem (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  dyn := dampedLinearDyn; rdt := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
/-- Non-vacuous 2D Euclidean instantiation of `cdsMachine` with nontrivial state evolution. -/
theorem cds_euclidean_example :
    ∃ (M : Machine (c1Sheaf (EuclideanSpace ℝ (Fin 2))) (c1Sheaf (EuclideanSpace ℝ (Fin 2)))),
      M.IsInputTotal ∧ M.IsInputDeterministic ∧ ∃ (d : M.apex.obj.obj (op (IntervalCat.mk 1))),
        ((M.fout.hom.app (op (IntervalCat.mk 1)) d :
          C1Section (EuclideanSpace ℝ (Fin 2)) 1).vel (intervalZero 1)) ≠ 0 := by
  have hlip : LipschitzWith ‖dampedLinearDyn‖₊ dampedCoupledCds.dyn :=
    dampedLinearDyn.lipschitzWith
  have hrdt : ContDiff ℝ 1 dampedCoupledCds.rdt :=
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).contDiff
  let s0 : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  let d : CdsSection (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨s0, ⟨fun _ ↦ 0, fun _ ↦ 0, continuous_const, fun _ ↦ by simp⟩⟩
  refine ⟨cdsMachine dampedCoupledCds hlip hrdt, cdsMachine_isInputTotal _ hlip hrdt,
    cdsMachine_isInputDeterministic _ hlip hrdt, d, fun hz ↦ ?_⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ (EuclideanSpace.equiv (Fin 2) ℝ) v 0) hz
  rw [cdsMachine_fout_app, cdsOutputC1_vel, cdsStateC1_val, cdsStateC1_vel,
    cdsRunState_zero] at h0
  simp [dampedCoupledCds, dampedLinearDyn, s0, d] at h0
end ContinuousDynamicalSystems

/-! ### 5. Measurable Streams and Saturated Body Integrator (`satBodyMachine`) -/
section MeasurableAndSatBody
/-- Measurable streams `IntervalSubtype ℓ → A`. -/
@[expose] def MeasurableStream (A : Type u) [MeasurableSpace A] (ℓ : ℝ≥0) : Type u :=
  { f : IntervalSubtype ℓ → A // Measurable f }
@[ext] lemma MeasurableStream.ext {A : Type u} [MeasurableSpace A] {ℓ : ℝ≥0}
    {p q : MeasurableStream A ℓ} (h : ∀ t, p.1 t = q.1 t) : p = q := Subtype.ext (funext h)
section MeasurablePresheafSection
variable (A : Type u) [MeasurableSpace A]
/-- The presheaf of measurable streams `measurablePresheaf A`. -/
@[expose] def measurablePresheaf : IntPresheaf.{u} where
  obj x := MeasurableStream A x.unop.length
  map f := ↾fun s ↦ ⟨fun t ↦ s.1 (intervalIncl (phase f.unop) (IntervalHom.le f.unop) t),
    s.2.comp (continuous_intervalIncl _ _).measurable⟩
  map_id _ := by
    ext (s : MeasurableStream A _) t; refine congrArg s.1 (Subtype.ext ?_)
    rw [intervalIncl_val, unop_id, IntervalHom.id_phase_cat, NNReal.coe_zero, zero_add]
  map_comp f g := ConcreteCategory.hom_ext _ _ fun s ↦ MeasurableStream.ext fun t ↦
    congrArg s.1 (intervalIncl_comp _ (IntervalHom.le f.unop) _ (IntervalHom.le g.unop) t).symm
@[simp] lemma measurablePresheaf_map_apply {x y : IntervalCatᵒᵖ} (f : x ⟶ y)
    (s : MeasurableStream A x.unop.length) (t : IntervalSubtype y.unop.length) :
    ((measurablePresheaf A).map f s).1 t =
      s.1 (intervalIncl (phase f.unop) (IntervalHom.le f.unop) t) := by rfl
@[simp] lemma measurablePresheaf_compatible_iff {ℓ ℓ' : ℝ≥0}
    (p : MeasurableStream A ℓ) (p' : MeasurableStream A ℓ') :
    (measurablePresheaf A).Compatible p p' ↔ p.1 (intervalEnd ℓ) = p'.1 (intervalZero ℓ') :=
  interval_compatible_iff (P := measurablePresheaf A)
    (fun {ℓ₀} s t ↦ (s : MeasurableStream A ℓ₀).1 t)
    (fun h ↦ MeasurableStream.ext fun t ↦ by rw [intervalZero_eq_zero (t := t)]; exact h)
    (fun _ _ _ ↦ rfl) p p'
/-- Compatible measurable streams glue uniquely via `Measurable.ite`. -/
instance instIsIntSheafMeasurablePresheaf : IsIntSheaf (measurablePresheaf A) where
  existsUnique_glue {ℓ ℓ' p p'} hcompat := by
    let p₀ : MeasurableStream A ℓ := p; let p₀' : MeasurableStream A ℓ' := p'
    have hc := (measurablePresheaf_compatible_iff A p₀ p₀').mp hcompat
    refine ⟨⟨intervalGlueFun p₀.1 p₀'.1, Measurable.ite
      (isClosed_Iic.preimage continuous_subtype_val).measurableSet
      (p₀.2.comp (continuous_intervalLeftProj ℓ ℓ').measurable)
      (p₀'.2.comp (continuous_intervalRightProj ℓ ℓ').measurable)⟩,
      ⟨MeasurableStream.ext (intervalGlueFun_leftIncl p₀.1 p₀'.1),
        MeasurableStream.ext (intervalGlueFun_rightIncl p₀.1 p₀'.1 hc)⟩,
      fun q ⟨hql, hqr⟩ ↦ MeasurableStream.ext fun t ↦ congrFun (intervalGlueFun_unique p₀.1 p₀'.1
        (q : MeasurableStream A (ℓ + ℓ')).1 (fun s ↦ congrArg (·.1 s) hql)
        (fun s ↦ congrArg (·.1 s) hqr)) t⟩
/-- The $\mathsf{Int}$-sheaf `measurableStreamSheaf A` of measurable streams. -/
@[expose] def measurableStreamSheaf : IntSheaf.{u} := IntSheaf.mk (measurablePresheaf A)
@[simp] lemma measurableStreamSheaf_obj_obj (x : IntervalCatᵒᵖ) :
    (measurableStreamSheaf A).obj.obj x = MeasurableStream A x.unop.length := by rfl
/-- Canonical monomorphism $\mathsf{Meas}_A \hookrightarrow \mathsf{Raw}_A$. -/
def measurableToRaw : measurableStreamSheaf A ⟶ rawStreamSheaf A :=
  IntSheaf.homMk ⟨fun _ ↦ ↾fun (s : MeasurableStream A _) ↦ s.1,
    fun ⦃_ _⦄ _ ↦ by ext (s : MeasurableStream A _); rfl⟩
@[simp] lemma measurableToRaw_app_apply (x : IntervalCatᵒᵖ) (s : MeasurableStream A x.unop.length)
    (t : IntervalSubtype x.unop.length) :
    ((measurableToRaw A).hom.app x s : IntervalSubtype x.unop.length → A) t = s.1 t := by rfl
/-- `measurableToRaw A` is injective on sections over every interval. -/
theorem measurableToRaw_injective (x : IntervalCatᵒᵖ) :
    Function.Injective ((measurableToRaw A).hom.app x) := fun _ _ h ↦ Subtype.ext h
instance : Mono (measurableToRaw A) where
  right_cancellation {_ _ _} h := by
    apply IntSheaf.hom_ext; intro ℓ; ext z
    exact measurableToRaw_injective A _ (congrArg (fun m ↦ m.hom.app _ z) h)
end MeasurablePresheafSection
/-- Actuator saturation function $\mathsf{sat}_b(r) = \max(-b, \min(b, r))$. -/
def sat (b r : ℝ) : ℝ := max (-b) (min b r)
lemma sat_def (b : ℝ) : sat b = fun r ↦ max (-b) (min b r) := by rfl
@[simp] lemma sat_apply (b r : ℝ) : sat b r = max (-b) (min b r) := by rfl
lemma sat_mem_Icc {b : ℝ} (hb : 0 ≤ b) (r : ℝ) : sat b r ∈ Set.Icc (-b) b :=
  ⟨le_max_left _ _, max_le (neg_le_self hb) (min_le_left _ _)⟩
lemma abs_sat_le {b : ℝ} (hb : 0 ≤ b) (r : ℝ) : |sat b r| ≤ b := abs_le.mpr (sat_mem_Icc hb r)
lemma lipschitzWith_sat (b : ℝ) : LipschitzWith 1 (sat b) :=
  show LipschitzWith 1 (fun r ↦ max (-b) (min b r)) from
    (LipschitzWith.id.const_min b).const_max (-b)
lemma continuous_sat (b : ℝ) : Continuous (sat b) := (lipschitzWith_sat b).continuous
lemma sat_eq_self {b r : ℝ} (hr : r ∈ Set.Icc (-b) b) : sat b r = r := by
  rw [sat_apply, min_eq_right hr.2, max_eq_right hr.1]
/-- For `b > 0`, `sat b` is not differentiable at `b` (hence not $C^1$). -/
theorem sat_not_differentiableAt {b : ℝ} (hb : 0 < b) : ¬ DifferentiableAt ℝ (sat b) b := by
  intro hd; have hp1 (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  have hpb (n : ℕ) : (0 : ℝ) < b / ((n : ℝ) + 2) := by positivity
  have hlim : Filter.Tendsto (fun n : ℕ ↦ b - b / ((n : ℝ) + 2)) Filter.atTop (𝓝 b) := by
    simpa [div_eq_mul_inv, mul_comm] using tendsto_const_nhds.sub (tendsto_inv_add_two.mul_const b)
  refine slope_eq_const_contra hd.hasDerivAt
    (by simpa using tendsto_const_nhds.add tendsto_inv_add_two)
    (fun n ↦ (lt_add_of_pos_right b (hp1 n)).ne') hlim (fun n ↦ (sub_lt_self b (hpb n)).ne)
    (fun n ↦ by rw [slope_def_field, sat_apply, min_eq_left (le_add_of_nonneg_right (hp1 n).le),
      max_eq_right (neg_le_self hb.le), sat_eq_self ⟨by linarith, le_rfl⟩, sub_self, zero_div])
    (fun n ↦ by rw [slope_def_field, sat_eq_self ⟨by linarith [div_le_self hb.le (by linarith :
      (1 : ℝ) ≤ (n : ℝ) + 2)], sub_le_self b (hpb n).le⟩, sat_eq_self ⟨by linarith, le_rfl⟩,
      div_self (sub_ne_zero.mpr (sub_lt_self b (hpb n)).ne)])
lemma intervalIntegrable_sat_comp {b : ℝ} (hb : 0 ≤ b) {ℓ : ℝ≥0} (u : MeasurableStream ℝ ℓ)
    (t₁ t₂ : ℝ) : IntervalIntegrable (fun τ ↦ sat b (u.1 (intervalClamp ℓ τ))) volume t₁ t₂ :=
  (intervalIntegrable_iff).mpr (IntegrableOn.of_bound (by simp [Set.uIoc, Real.volume_Ioc,
      ENNReal.ofReal_lt_top]) ((continuous_sat b).measurable.comp (u.2.comp
      (measurable_intervalClamp ℓ))).aestronglyMeasurable b (Filter.Eventually.of_forall fun τ ↦ by
    simpa only [Real.norm_eq_abs] using abs_sat_le hb (u.1 (intervalClamp ℓ τ))))
/-- Section of the saturated body integrator over `[0, ℓ]`. -/
@[ext] structure SatBodySection (ℓ : ℝ≥0) : Type where
  /-- Initial orientation `θ(0) : ℝ`. -/ init : ℝ
  /-- Measurable control input stream on `[0, ℓ]`. -/ input : MeasurableStream ℝ ℓ
/-- Trajectory $\theta(t) = \theta(0) + \int_0^t \mathsf{sat}_b(u(\tau))\,\mathrm{d}\tau$. -/
def SatBodySection.traj (b : ℝ) {ℓ : ℝ≥0} (d : SatBodySection ℓ) (t : IntervalSubtype ℓ) : ℝ :=
  d.init + ∫ τ in (0 : ℝ)..t.1, sat b (d.input.1 (intervalClamp ℓ τ))
lemma SatBodySection.traj_def (b : ℝ) {ℓ : ℝ≥0} (d : SatBodySection ℓ) (t : IntervalSubtype ℓ) :
    d.traj b t = d.init + ∫ τ in (0 : ℝ)..t.1, sat b (d.input.1 (intervalClamp ℓ τ)) := by rfl
@[simp] lemma SatBodySection.traj_zero (b : ℝ) {ℓ : ℝ≥0} (d : SatBodySection ℓ) :
    d.traj b (intervalZero ℓ) = d.init := by simp [SatBodySection.traj]
/-- Output trajectory `d.traj b` is `b`-Lipschitz. -/
theorem SatBodySection.lipschitzWith_traj {b : ℝ} (hb : 0 ≤ b) {ℓ : ℝ≥0} (d : SatBodySection ℓ) :
    LipschitzWith ⟨b, hb⟩ (d.traj b) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun t₁ t₂ ↦ ?_
  rw [Real.dist_eq, show d.traj b t₁ - d.traj b t₂ = ∫ τ in t₂.1..t₁.1,
    sat b (d.input.1 (intervalClamp ℓ τ)) from by
      simp only [SatBodySection.traj, add_sub_add_left_eq_sub]
      exact integral_interval_sub_left (intervalIntegrable_sat_comp hb d.input 0 _)
        (intervalIntegrable_sat_comp hb d.input 0 _), Subtype.dist_eq, Real.dist_eq,
    ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (a := t₂.1) (b := t₁.1) (C := b) fun τ _ ↦ by
    simpa only [Real.norm_eq_abs] using abs_sat_le hb (d.input.1 (intervalClamp ℓ τ))
lemma SatBodySection.isLipschitzFun_traj {b : ℝ} (hb : 0 ≤ b) {ℓ : ℝ≥0} (d : SatBodySection ℓ) :
    IsLipschitzFun (d.traj b) := (isLipschitzFun_iff _).mpr ⟨⟨b, hb⟩, d.lipschitzWith_traj hb⟩
section SatBodyPresheafSection
variable (b : ℝ) (hb : 0 ≤ b)
/-- The presheaf of saturated body integrator trajectories. -/
@[expose] def satBodyPresheaf : IntPresheaf.{0} where
  obj x := SatBodySection x.unop.length
  map f := ↾fun d ↦
    { init := d.init + ∫ τ in (0 : ℝ)..(phase f.unop : ℝ), sat b (d.input.1 (intervalClamp _ τ))
      input := (measurablePresheaf ℝ).map f d.input }
  map_id x := ConcreteCategory.hom_ext _ _ fun d ↦ by
    dsimp; exact SatBodySection.ext (by simp)
      (ConcreteCategory.congr_hom ((measurablePresheaf ℝ).map_id x) d.input)
  map_comp {x y z} f g := ConcreteCategory.hom_ext _ _ fun d ↦ SatBodySection.ext (by
    have hc := intervalIntegral_incl_clamp (phase f.unop) (IntervalHom.le f.unop)
      (fun s ↦ sat b (d.input.1 s)) ⟨(phase g.unop).coe_nonneg, (le_add_of_nonneg_right
        z.unop.length.coe_nonneg).trans (by exact_mod_cast IntervalHom.le g.unop)⟩
    change d.init + ∫ τ in (0 : ℝ)..(phase (f ≫ g).unop : ℝ), sat b (d.input.1 (intervalClamp
        x.unop.length τ)) = (d.init + ∫ τ in (0 : ℝ)..(phase f.unop : ℝ), sat b (d.input.1
        (intervalClamp x.unop.length τ))) + ∫ τ in (0 : ℝ)..(phase g.unop : ℝ), sat b
        (((measurablePresheaf ℝ).map f d.input).1 (intervalClamp y.unop.length τ))
    simp only [measurablePresheaf_map_apply]
    rw [hc, add_assoc, integral_add_adjacent_intervals
      (intervalIntegrable_sat_comp hb d.input 0 _) (intervalIntegrable_sat_comp hb d.input _ _)]
    simp [IntervalHom.comp_phase_cat, add_comm])
    (ConcreteCategory.congr_hom ((measurablePresheaf ℝ).map_comp f g) d.input)
lemma satBodyPresheaf_map_init {x y : IntervalCatᵒᵖ} (f : x ⟶ y)
    (d : SatBodySection x.unop.length) : ((satBodyPresheaf b hb).map f d).init = d.init +
      ∫ τ in (0 : ℝ)..(phase f.unop : ℝ),
        sat b (d.input.1 (intervalClamp x.unop.length τ)) := by rfl
@[simp] lemma satBodyPresheaf_map_input {x y : IntervalCatᵒᵖ} (f : x ⟶ y)
    (d : SatBodySection x.unop.length) :
    ((satBodyPresheaf b hb).map f d).input = (measurablePresheaf ℝ).map f d.input := by rfl
private lemma satBodyPresheaf_leftIncl_init {ℓ ε : ℝ≥0} (d : SatBodySection (ℓ + ε)) :
    ((satBodyPresheaf b hb).map (leftIncl ℓ ε).op d).init = d.init := by
  rw [satBodyPresheaf_map_init]; simp
lemma satBodyPresheaf_map_traj {x y : IntervalCatᵒᵖ} (f : x ⟶ y)
    (d : SatBodySection x.unop.length) (t : IntervalSubtype y.unop.length) :
    ((satBodyPresheaf b hb).map f d).traj b t =
      d.traj b (intervalIncl (phase f.unop) (IntervalHom.le f.unop) t) := by
  have hc := intervalIntegral_incl_clamp (phase f.unop) (IntervalHom.le f.unop)
    (fun s ↦ sat b (d.input.1 s)) t.2
  simp only [SatBodySection.traj, satBodyPresheaf_map_init, satBodyPresheaf_map_input,
    measurablePresheaf_map_apply, hc, intervalIncl_val, add_assoc]
  rw [integral_add_adjacent_intervals
    (intervalIntegrable_sat_comp hb d.input 0 _) (intervalIntegrable_sat_comp hb d.input _ _)]
lemma satBodyPresheaf_compatible_iff {ℓ ℓ' : ℝ≥0} (p : SatBodySection ℓ)
    (p' : SatBodySection ℓ') : (satBodyPresheaf b hb).Compatible p p' ↔ p.traj b (intervalEnd ℓ)
      = p'.init ∧ (measurablePresheaf ℝ).Compatible p.input p'.input := by
  refine ⟨fun h ↦ ?_, fun ⟨ht, hu⟩ ↦ (IntPresheaf.compatible_def (satBodyPresheaf b hb) p p').mpr
    (SatBodySection.ext (by simpa [SatBodySection.traj, satBodyPresheaf_map_init] using ht)
      ((IntPresheaf.compatible_def (measurablePresheaf ℝ) p.input p'.input).mp hu))⟩
  have h' := (IntPresheaf.compatible_def (satBodyPresheaf b hb) p p').mp h
  exact ⟨by simpa [SatBodySection.traj, satBodyPresheaf_map_init] using
      congrArg SatBodySection.init h',
    (IntPresheaf.compatible_def (measurablePresheaf ℝ) p.input p'.input).mpr
      (congrArg SatBodySection.input h')⟩
/-- Compatible saturated body sections glue uniquely on `[0, ℓ + ℓ']`. -/
instance instIsIntSheafSatBodyPresheaf : IsIntSheaf (satBodyPresheaf b hb) where
  existsUnique_glue {ℓ ℓ' p p'} hcompat := by
    let p₀ : SatBodySection ℓ := p; let p₀' : SatBodySection ℓ' := p'
    obtain ⟨ht_c, ha_c⟩ := (satBodyPresheaf_compatible_iff b hb p₀ p₀').mp hcompat
    let u_glue : MeasurableStream ℝ (ℓ + ℓ') := (measurableStreamSheaf ℝ).glue ha_c
    refine ⟨⟨p₀.init, u_glue⟩, ⟨SatBodySection.ext (satBodyPresheaf_leftIncl_init b hb _)
        ((measurableStreamSheaf ℝ).glue_left ha_c), SatBodySection.ext ?_
        ((measurableStreamSheaf ℝ).glue_right ha_c)⟩, fun q ⟨hql, hqr⟩ ↦ SatBodySection.ext
        ((satBodyPresheaf_leftIncl_init b hb q).symm.trans (congrArg SatBodySection.init hql))
        ((measurableStreamSheaf ℝ).glue_unique ha_c (congrArg (·.input) hql)
          (congrArg (·.input) hqr))⟩
    have hgl (t : IntervalSubtype ℓ) : u_glue.1 (intervalIncl (phase (leftIncl ℓ ℓ'))
        (IntervalHom.le _) t) = p₀.input.1 t :=
      congrArg (fun m : MeasurableStream ℝ ℓ ↦ m.1 t) ((measurableStreamSheaf ℝ).glue_left ha_c)
    have hc := intervalIntegral_incl_clamp (phase (leftIncl ℓ ℓ'))
      (IntervalHom.le (leftIncl ℓ ℓ')) (fun s ↦ sat b (u_glue.1 s)) ⟨ℓ.coe_nonneg, le_rfl⟩
    simp_rw [hgl] at hc; rw [leftIncl_phase, NNReal.coe_zero, zero_add] at hc
    change p₀.init + ∫ τ in (0 : ℝ)..(ℓ : ℝ), sat b (u_glue.1 (intervalClamp (ℓ + ℓ') τ)) =
      p₀'.init; rw [← hc]; exact ht_c
/-- The $\mathsf{Int}$-sheaf `satBodySheaf b hb` of saturated body integrator trajectories. -/
@[expose] def satBodySheaf : IntSheaf.{0} := IntSheaf.mk (satBodyPresheaf b hb)
@[simp] lemma satBodySheaf_obj_obj (x : IntervalCatᵒᵖ) :
    (satBodySheaf b hb).obj.obj x = SatBodySection x.unop.length := by rfl
/-- Saturated body integrator machine `(measurableStreamSheaf ℝ, lipschitzSheaf ℝ)`. -/
@[expose] def satBodyMachine : Machine (measurableStreamSheaf ℝ) (lipschitzSheaf ℝ) where
  apex := satBodySheaf b hb
  fin := IntSheaf.homMk ⟨fun _ ↦ ↾fun (d : SatBodySection _) ↦ d.input,
    fun ⦃_ _⦄ _ ↦ by ext (d : SatBodySection _); rfl⟩
  fout := IntSheaf.homMk ⟨fun _ ↦ ↾fun (d : SatBodySection _) ↦ ⟨d.traj b,
      d.isLipschitzFun_traj hb⟩, fun ⦃_ _⦄ f ↦ by
    ext (d : SatBodySection _)
    exact LipschitzStream.ext fun t ↦ satBodyPresheaf_map_traj b hb f d t⟩
@[simp] lemma satBodyMachine_apex : (satBodyMachine b hb).apex = satBodySheaf b hb := by rfl
@[simp] lemma satBodyMachine_fin_app (x : IntervalCatᵒᵖ) (d : SatBodySection x.unop.length) :
    ((satBodyMachine b hb).fin.hom.app x d : MeasurableStream ℝ x.unop.length) = d.input := by rfl
@[simp] lemma satBodyMachine_fout_apply (x : IntervalCatᵒᵖ) (d : SatBodySection x.unop.length)
    (t : IntervalSubtype x.unop.length) :
    ((satBodyMachine b hb).fout.hom.app x d).1 t = d.traj b t := by rfl
/-- Every output section of `satBodyMachine b hb` is `b`-Lipschitz. -/
theorem satBodyMachine_fout_lipschitzWith (x : IntervalCatᵒᵖ) (d : SatBodySection x.unop.length) :
    LipschitzWith ⟨b, hb⟩ ((satBodyMachine b hb).fout.hom.app x d).1 := d.lipschitzWith_traj hb
/-- `satBodyMachine b hb` is input-total. -/
theorem satBodyMachine_isInputTotal : (satBodyMachine b hb).IsInputTotal := by
  rw [Machine.isInputTotal_def, isTotalMorph_iff_forall_length]
  intro ℓ ε d u' hu'; let d₀ : SatBodySection ℓ := d; let u'₀ : MeasurableStream ℝ (ℓ + ε) := u'
  exact ⟨(⟨d₀.init, u'₀⟩ : SatBodySection (ℓ + ε)),
    SatBodySection.ext (satBodyPresheaf_leftIncl_init b hb _) hu', rfl⟩
/-- `satBodyMachine b hb` is input-deterministic. -/
theorem satBodyMachine_isInputDeterministic : (satBodyMachine b hb).IsInputDeterministic := by
  rw [Machine.isInputDeterministic_def, isDeterministicMorph_iff_forall_length]
  intro ℓ ε d₁ d₂ hl hu
  exact SatBodySection.ext ((satBodyPresheaf_leftIncl_init b hb d₁).symm.trans
    ((congrArg SatBodySection.init hl).trans (satBodyPresheaf_leftIncl_init b hb d₂))) hu
end SatBodyPresheafSection
/-- At any continuity point `t₀ ∈ (0, ℓ)` of `d.input.1`, `satBodyMachine` output has derivative
`sat b (d.input.1 t₀)`. -/
theorem satBodyMachine_hasDerivAt_of_continuousAt (b : ℝ) (hb : 0 ≤ b) {ℓ : ℝ≥0}
    (d : SatBodySection ℓ) {t₀ : IntervalSubtype ℓ} (ht₀_int : t₀.1 ∈ Set.Ioo (0 : ℝ) (ℓ : ℝ))
    (hcont : ContinuousAt d.input.1 t₀) :
    HasDerivAt (fun t ↦ d.traj b (intervalClamp ℓ t)) (sat b (d.input.1 t₀)) t₀.1 := by
  let g : ℝ → ℝ := fun τ ↦ sat b (d.input.1 (intervalClamp ℓ τ))
  have hd_int := (integral_hasDerivAt_right (intervalIntegrable_sat_comp hb d.input 0 t₀.1)
    (((continuous_sat b).measurable.comp (d.input.2.comp
      (measurable_intervalClamp ℓ))).stronglyMeasurable.stronglyMeasurableAtFilter)
    ((continuous_sat b).continuousAt.comp ((by rwa [intervalClamp_of_mem t₀.2] : ContinuousAt
      d.input.1 (intervalClamp ℓ t₀.1)).comp (continuous_intervalClamp ℓ).continuousAt))).const_add
    d.init
  have hcongr : (fun t ↦ d.traj b (intervalClamp ℓ t)) =ᶠ[𝓝 t₀.1]
      fun t ↦ d.init + ∫ τ in (0 : ℝ)..t, g τ := by
    filter_upwards [Icc_mem_nhds ht₀_int.1 ht₀_int.2] with t ht
    simp [SatBodySection.traj, g, intervalClamp_of_mem ht]
  simpa [g, intervalClamp_of_mem t₀.2] using hd_int.congr_of_eventuallyEq hcongr
end MeasurableAndSatBody
end Papers.arxiv_2005_04715
