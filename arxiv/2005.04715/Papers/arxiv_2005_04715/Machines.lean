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

public import Papers.arxiv_2005_04715.IntervalSheaf
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.Compact

/-!
# Period-$d$ Clocks, Machines, Operations, and the Category $\mathsf{Mach}$

This module formalizes the closed time-interval domain $\tilde{\ell} = [0, \ell]$, the period-$d$
clock example, machines as spans in $\widetilde{\mathsf{Int}}$, series composition via pullback,
parallel and indexed products, feedback and closed-loop traces via equalizers, and the quotient
category $\mathsf{Mach}$ from Chapters 2–4 and Appendix A.1 of G. Zardini, D. I. Spivak, A. Censi,
and E. Frazzoli, *A Compositional Sheaf-Theoretic Framework for Event-Based Systems (Extended
Version)* (`arXiv:2005.04715v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2005_04715.IntervalSet`, `Papers.arxiv_2005_04715.IntervalSubtype`,
  `Papers.arxiv_2005_04715.intervalIncl`: closed time intervals $\tilde{\ell} = [0, \ell]$ and
  phase-shifted inclusions $t \mapsto a + t$.
* `Papers.arxiv_2005_04715.IsClockTickSet`, `Papers.arxiv_2005_04715.ClockTickSet`,
  `Papers.arxiv_2005_04715.clockTickPresheaf`, `Papers.arxiv_2005_04715.clockSheaf`,
  `Papers.arxiv_2005_04715.clockTicks`: both the literal period-$d$ tick-set presheaf and the
  canonical phase-tracked period-$d$ clock sheaf $\mathsf{Clock}_d$, together with sorted-tick
  characterization, tick-count bounds, and counterexamples to unshifted restriction and bare
  tick-set gluing.
* `Papers.arxiv_2005_04715.Machine`, `Papers.arxiv_2005_04715.Machine.id`,
  `Papers.arxiv_2005_04715.Machine.comp`, `Papers.arxiv_2005_04715.Machine.prod`,
  `Papers.arxiv_2005_04715.Machine.pi`, `Papers.arxiv_2005_04715.Machine.trace`,
  `Papers.arxiv_2005_04715.Machine.loopTrace`, `Papers.arxiv_2005_04715.MachCat`: machines as
  spans in $\widetilde{\mathsf{Int}}$, span morphisms and isomorphisms, series composition via
  pullback, parallel and indexed products, feedback trace, closed-loop trace, and the quotient
  category $\mathsf{Mach}$.

## Source correspondence

* Section 2, Definition  (`20_background.tex` lines 13–25):
  `IntervalSet`, `IntervalSubtype`, `intervalIncl`.
* Section 2, Example (Period-$d$ clock) (`20_background.tex` lines 66–72) and Section 3,
  Definition  (`30_event.tex` lines 148–163): `IsClockTickSet`,
  `ClockTickSet`, `clockTickRestrict`, `clockTickPresheaf`, `isClockTickSet_iff_sorted`,
  `clockTickSet_card_bounds`, `clockTickSet_div_sub_one_le_card`, `clockTickSet_card_gt_div`,
  `clock_unshifted_subinterval_not_subset`, `not_isIntSheaf_clockTickPresheaf`, `clockPresheaf`,
  `clockSheaf`, `clockPhaseRep`, `clockTicks`, `clockToTickPresheaf`, `clockTicks_bijective_of_le`.
* Section 2, Definitions  and  (`20_background.tex`
  lines 74–82, 121–127): `Machine`, `Machine.homPair`, `Machine.ofHomPair`, `Machine.Hom`,
  `Machine.Iso`, `Machine.Equiv`, `Machine.id`, `Machine.comp`, `Machine.compPullbackIso`,
  `Machine.idCompIso`, `Machine.compIdIso`, `Machine.assocIso`, `Machine.compCongrIso`.
* Section 3, Definitions  and  (`30_event.tex` lines
  247–269) and Section 4, Definition  and closed-loop Remark
  (`40_examples.tex` lines 87–90, 202–210): `Machine.prod`, `Machine.pi`, `Machine.trace`,
  `Machine.unitLeft`, `Machine.loopTrace`, `Machine.loopTraceIsoTrace`.
* Appendix A.1, Discussion  (`60_appendix.tex` lines 353–356): `MachCat`,
  `MachCat.instCategory` (see `ContinuousStreams.lean` for the `InputTotalDetMachCat` subcategory
  and the  vs  erratum witnesses).

## Formalization Notes

* Period-$d$ clock: (1) unshifted restriction $\phi \cap \tilde{\ell}'$ along $\mathrm{Ph}_a$
  ($a > 0$) fails to land in $\tilde{\ell}'$, so restriction translates timestamps by $-a$
  (`clock_unshifted_subinterval_not_subset`, `clockTickRestrict`); (2) on closed intervals
  $[0, \ell]$ the upper tick bound is $\ell / d + 1$ rather than $\ell / d$ (for $d = 1, \ell = 1$,
  $\phi = \{0, 1\}$ has $2 > 1 / 1$ ticks, `clockTickSet_card_gt_div`); (3) storing only tick
  subsets loses phase when $\ell < d$ (in particular at $\ell = 0$), so the bare tick-subset
  presheaf is not an $\mathsf{Int}$-sheaf (`not_isIntSheaf_clockTickPresheaf`), whereas tracking
  phase in $\mathbb{R} / d\mathbb{Z}$ yields the genuine sheaf `clockSheaf` agreeing bijectively
  with tick subsets for $\ell \ge d$ (`clockTicks_bijective_of_le`).
-/

public section

noncomputable section

open scoped NNReal

namespace Papers.arxiv_2005_04715

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory Opposite Set

section IntervalDomain

/-- The closed time interval $\tilde{\ell} = [0, \ell] \subseteq \mathbb{R}$. -/
abbrev IntervalSet (ℓ : ℝ≥0) : Set ℝ := Set.Icc (0 : ℝ) (ℓ : ℝ)

/-- Untagged definitional unfolding of `IntervalSet`. -/
lemma intervalSet_def (ℓ : ℝ≥0) : IntervalSet ℓ = Set.Icc (0 : ℝ) (ℓ : ℝ) := by rfl

lemma mem_intervalSet_iff {ℓ : ℝ≥0} {t : ℝ} : t ∈ IntervalSet ℓ ↔ 0 ≤ t ∧ t ≤ (ℓ : ℝ) := Iff.rfl

/-- The subtype carrier $\tilde{\ell} = \{ t \in \mathbb{R} \mid 0 \le t \le \ell \}$. -/
abbrev IntervalSubtype (ℓ : ℝ≥0) : Type := ↥(IntervalSet ℓ)

/-- Left endpoint $0 \in \tilde{\ell}$. -/
@[expose] def intervalZero (ℓ : ℝ≥0) : IntervalSubtype ℓ := ⟨0, le_rfl, ℓ.coe_nonneg⟩

/-- Right endpoint $\ell \in \tilde{\ell}$. -/
@[expose] def intervalEnd (ℓ : ℝ≥0) : IntervalSubtype ℓ := ⟨ℓ, ℓ.coe_nonneg, le_rfl⟩

@[simp] lemma intervalZero_val (ℓ : ℝ≥0) : (intervalZero ℓ : ℝ) = 0 := by rfl
@[simp] lemma intervalEnd_val (ℓ : ℝ≥0) : (intervalEnd ℓ : ℝ) = (ℓ : ℝ) := by rfl

/-- Every closed interval $\tilde{\ell} = [0, \ell]$ is nonempty. -/
lemma intervalSet_nonempty (ℓ : ℝ≥0) : (IntervalSet ℓ).Nonempty := ⟨0, le_rfl, ℓ.coe_nonneg⟩

/-- Every closed interval $\tilde{\ell} = [0, \ell]$ is compact. -/
lemma isCompact_intervalSet (ℓ : ℝ≥0) : IsCompact (IntervalSet ℓ) := isCompact_Icc

/-- Every closed interval $\tilde{\ell} = [0, \ell]$ is convex. -/
lemma convex_intervalSet (ℓ : ℝ≥0) : Convex ℝ (IntervalSet ℓ) := convex_Icc 0 (ℓ : ℝ)

/-- Phase-shifted inclusion $\tilde{\ell}' \to \tilde{\ell}$, $t \mapsto a + t$, associated to a
morphism $\mathrm{Ph}_a : \ell' \to \ell$ with $a + \ell' \le \ell$. -/
@[expose] def intervalIncl {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ) (t : IntervalSubtype ℓ') :
    IntervalSubtype ℓ :=
  ⟨(a : ℝ) + t.1, add_nonneg a.coe_nonneg t.2.1, by
    have ha' : (a : ℝ) + (ℓ' : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast ha
    linarith [t.2.2]⟩

@[simp] lemma intervalIncl_val {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ) (t : IntervalSubtype ℓ') :
    (intervalIncl a ha t : ℝ) = (a : ℝ) + t.1 := by rfl

/-- Zero-phase inclusion $\mathrm{Ph}_0 : \tilde{\ell} \to \tilde{\ell}$ is the identity. -/
lemma intervalIncl_zero {ℓ : ℝ≥0} (ha : (0 : ℝ≥0) + ℓ ≤ ℓ) (t : IntervalSubtype ℓ) :
    intervalIncl 0 ha t = t := by ext; simp

/-- Composition of phase-shifted inclusions adds phases. -/
lemma intervalIncl_comp {ℓ ℓ' ℓ'' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ)
    (b : ℝ≥0) (hb : b + ℓ'' ≤ ℓ') (t : IntervalSubtype ℓ'') :
    intervalIncl a ha (intervalIncl b hb t) =
      intervalIncl (b + a) (by
        calc b + a + ℓ'' = a + (b + ℓ'') := by abel
          _ ≤ a + ℓ' := add_le_add_right hb a
          _ ≤ ℓ := ha) t := by ext; simp; ring

/-- Phase-shifted interval inclusion is continuous. -/
lemma continuous_intervalIncl {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ) :
    Continuous (intervalIncl a ha) :=
  Continuous.subtype_mk (continuous_const.add continuous_subtype_val) _

/-- Phase-shifted interval inclusion is $1$-Lipschitz (an isometric embedding). -/
lemma lipschitzWith_intervalIncl {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ) :
    LipschitzWith 1 (intervalIncl a ha) := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  simp only [Subtype.dist_eq, intervalIncl_val, Real.dist_eq, NNReal.coe_one, one_mul]
  have hsub : (a : ℝ) + s.1 - ((a : ℝ) + t.1) = s.1 - t.1 := by ring
  rw [hsub]

end IntervalDomain

section PeriodDClock

universe u

/-- A finite set of timestamps $\phi \subseteq [0, \ell]$ is a valid period-$d$ tick set when
there is a phase $\theta \in [0, d)$ such that $\phi = \{t \in [0, \ell] \mid \exists k \in
\mathbb{Z},\, t = \theta + k d\}$. -/
def IsClockTickSet (d : ℝ) (ℓ : ℝ≥0) (φ : Finset ℝ) : Prop :=
  ∃ θ : ℝ, 0 ≤ θ ∧ θ < d ∧
    ∀ t : ℝ, t ∈ φ ↔ (t ∈ IntervalSet ℓ ∧ ∃ k : ℤ, t = θ + (k : ℝ) * d)

/-- Untagged definitional unfolding of `IsClockTickSet`. -/
lemma isClockTickSet_def (d : ℝ) (ℓ : ℝ≥0) (φ : Finset ℝ) :
    IsClockTickSet d ℓ φ =
      (∃ θ : ℝ, 0 ≤ θ ∧ θ < d ∧
        ∀ t : ℝ, t ∈ φ ↔ (t ∈ IntervalSet ℓ ∧ ∃ k : ℤ, t = θ + (k : ℝ) * d)) := by rfl

@[simp, grind =]
lemma isClockTickSet_iff (d : ℝ) (ℓ : ℝ≥0) (φ : Finset ℝ) :
    IsClockTickSet d ℓ φ ↔
      ∃ θ : ℝ, 0 ≤ θ ∧ θ < d ∧
        ∀ t : ℝ, t ∈ φ ↔ (0 ≤ t ∧ t ≤ (ℓ : ℝ)) ∧ ∃ k : ℤ, t = θ + (k : ℝ) * d := by
  rfl

/-- Type of period-$d$ tick sets over $[0, \ell]$. -/
abbrev ClockTickSet (d : ℝ) (ℓ : ℝ≥0) : Type := { φ : Finset ℝ // IsClockTickSet d ℓ φ }

/-- Untagged definitional unfolding of `ClockTickSet`. -/
lemma clockTickSet_def (d : ℝ) (ℓ : ℝ≥0) :
    ClockTickSet d ℓ = { φ : Finset ℝ // IsClockTickSet d ℓ φ } := rfl

private lemma int_mul_nonpos_or_ge {d : ℝ} (hd : 0 < d) (k : ℤ) :
    (k : ℝ) * d ≤ -d ∨ 0 ≤ (k : ℝ) * d := by
  rcases le_or_gt k (-1) with hk | hk
  · left
    have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast hk
    nlinarith
  · right
    have hk0 : (0 : ℤ) ≤ k := by omega
    have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
    nlinarith

private lemma int_mul_add_mem_Icc_iff {d θ : ℝ} {ℓ : ℝ≥0} {n : ℕ}
    (hd : 0 < d) (hθ0 : 0 ≤ θ) (hθd : θ < d)
    (hn_le : θ + (n : ℝ) * d ≤ (ℓ : ℝ)) (hn_gt : (ℓ : ℝ) - (θ + (n : ℝ) * d) < d) (k : ℤ) :
    θ + (k : ℝ) * d ∈ IntervalSet ℓ ↔ (0 : ℤ) ≤ k ∧ k ≤ (n : ℤ) := by
  simp only [mem_intervalSet_iff]
  constructor
  · rintro ⟨h0, hℓ⟩
    refine ⟨?_, ?_⟩
    · by_contra hk
      push Not at hk
      have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
      nlinarith
    · by_contra hkn
      push Not at hkn
      have hkn' : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hkn
      nlinarith
  · rintro ⟨hk0, hkn⟩
    have hk0' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
    have hkn' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    exact ⟨by nlinarith, by nlinarith⟩

private lemma exists_shift_mod (d : ℝ) (hd : 0 < d) (x : ℝ) :
    ∃ (θ' : ℝ) (m : ℤ), 0 ≤ θ' ∧ θ' < d ∧ x = θ' + (m : ℝ) * d := by
  let k : ℤ := ⌊x / d⌋
  refine ⟨x - (k : ℝ) * d, k, ?_, ?_, by ring⟩
  · have := (le_div_iff₀ hd).mp (Int.floor_le (x / d)); linarith
  · have := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (x / d)); linarith

private lemma isClockTickSet_restrict (d : ℝ) (hd : 0 < d) {ℓ ℓ' : ℝ≥0}
    (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ) {φ : Finset ℝ} (hφ : IsClockTickSet d ℓ φ) :
    IsClockTickSet d ℓ'
      ((φ.filter (fun t ↦ (a : ℝ) ≤ t ∧ t ≤ (a : ℝ) + (ℓ' : ℝ))).image
        (fun t ↦ t - (a : ℝ))) := by
  rw [isClockTickSet_def] at hφ ⊢
  obtain ⟨θ, hθ0, hθd, hmem⟩ := hφ
  obtain ⟨θ', m, hθ'0, hθ'd, hshift⟩ := exists_shift_mod d hd (θ - (a : ℝ))
  refine ⟨θ', hθ'0, hθ'd, fun t' ↦ ?_⟩
  simp only [Finset.mem_image, Finset.mem_filter, hmem, mem_intervalSet_iff]
  constructor
  · rintro ⟨t, ⟨⟨⟨ht0, htℓ⟩, k, rfl⟩, hat, hat'⟩, rfl⟩
    refine ⟨⟨by linarith, by linarith⟩, k + m, ?_⟩
    push_cast
    linarith
  · rintro ⟨⟨ht'0, ht'ℓ'⟩, k', rfl⟩
    have ha' : (a : ℝ) + (ℓ' : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast ha
    refine ⟨(a : ℝ) + (θ' + (k' : ℝ) * d), ⟨⟨⟨by linarith [a.coe_nonneg], by linarith⟩,
      k' - m, by push_cast; linarith⟩, by linarith, by linarith⟩, by ring⟩

/-- Shifted restriction of a period-$d$ tick set along $\mathrm{Ph}_a : \ell' \to \ell$, sending
$\phi$ to $\{t - a \mid t \in \phi \cap [a, a + \ell']\}$. -/
def clockTickRestrict {d : ℝ} (hd : 0 < d) {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ)
    (φ : ClockTickSet d ℓ) : ClockTickSet d ℓ' :=
  ⟨(φ.1.filter (fun t ↦ (a : ℝ) ≤ t ∧ t ≤ (a : ℝ) + (ℓ' : ℝ))).image (fun t ↦ t - (a : ℝ)),
    isClockTickSet_restrict d hd a ha φ.2⟩

@[simp]
lemma mem_clockTickRestrict_iff {d : ℝ} (hd : 0 < d) {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ)
    (φ : ClockTickSet d ℓ) (t' : ℝ) :
    t' ∈ (clockTickRestrict hd a ha φ).1 ↔
      ((a : ℝ) + t' ∈ φ.1 ∧ 0 ≤ t' ∧ t' ≤ (ℓ' : ℝ)) := by
  simp only [clockTickRestrict, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨t, ⟨htφ, hat, hat'⟩, rfl⟩
    exact ⟨by convert htφ using 1; ring, by linarith, by linarith⟩
  · rintro ⟨hmem, ht'0, ht'ℓ'⟩
    exact ⟨(a : ℝ) + t', ⟨hmem, by linarith, by linarith⟩, by ring⟩

/-- The literal period-$d$ tick-set presheaf $\mathsf{Clock}^{\mathrm{tick}}_d :
\mathsf{Int}^{\mathrm{op}} \to \mathbf{Type}\,u$ with translated restriction maps. -/
@[expose]
def clockTickPresheaf (d : ℝ) (hd : 0 < d) : IntPresheaf.{u} where
  obj x := ULift.{u} (ClockTickSet d x.unop.length)
  map {x y} f := ↾fun (φ : ULift.{u} (ClockTickSet d x.unop.length)) ↦
    ULift.up.{u}
      (clockTickRestrict (ℓ := x.unop.length) (ℓ' := y.unop.length) hd
        (IntervalHom.phase f.unop) (IntervalHom.le f.unop) φ.down)
  map_id _ := by
    ext φ t'
    simp only [unop_id, IntervalHom.id_phase_cat, TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply,
      TypeCat.Fun.coe_mk, mem_clockTickRestrict_iff, NNReal.coe_zero, zero_add, id_apply,
      and_iff_left_iff_imp]
    intro ht'
    have hφ := φ.down.2
    rw [isClockTickSet_def] at hφ
    obtain ⟨_, _, _, hmem⟩ := hφ
    exact ((hmem t').mp ht').1
  map_comp {_ y z} f g := by
    ext φ t'
    simp only [unop_comp, IntervalHom.comp_phase_cat, TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply,
      TypeCat.Fun.coe_mk, mem_clockTickRestrict_iff, NNReal.coe_add, comp_apply]
    have hg : (IntervalHom.phase g.unop : ℝ) + (z.unop.length : ℝ) ≤ (y.unop.length : ℝ) := by
      exact_mod_cast IntervalHom.le g.unop
    constructor
    · rintro ⟨hmem, ht'0, ht'ℓ''⟩
      exact ⟨⟨by convert hmem using 1; ring,
        add_nonneg (IntervalHom.phase g.unop).coe_nonneg ht'0, by linarith⟩, ht'0, ht'ℓ''⟩
    · rintro ⟨⟨hmem, _, _⟩, ht'0, ht'ℓ''⟩
      exact ⟨by convert hmem using 1; ring, ht'0, ht'ℓ''⟩

@[simp] lemma clockTickPresheaf_obj (d : ℝ) (hd : 0 < d) (x : IntervalCatᵒᵖ) :
    (clockTickPresheaf.{u} d hd).obj x = ULift.{u} (ClockTickSet d x.unop.length) := by rfl

@[simp] lemma clockTickPresheaf_map_down (d : ℝ) (hd : 0 < d) {x y : IntervalCatᵒᵖ} (f : x ⟶ y)
    (φ : (clockTickPresheaf.{u} d hd).obj x) :
    ((clockTickPresheaf.{u} d hd).map f φ).down =
      clockTickRestrict hd (IntervalHom.phase f.unop) (IntervalHom.le f.unop) φ.down := by
  rfl

/-- Characterization of `IsClockTickSet` in terms of the sorted enumeration of ticks:
either $\phi = \emptyset$ and $\ell < d$, or $\phi = \{t_0 < \cdots < t_n\} \subseteq [0, \ell]$
with $t_0 < d$, $\ell - t_n < d$, and $t_{i+1} - t_i = d$ for all $i$. -/
theorem isClockTickSet_iff_sorted {d : ℝ} (hd : 0 < d) (ℓ : ℝ≥0) (φ : Finset ℝ) :
    IsClockTickSet d ℓ φ ↔
      (φ = ∅ ∧ (ℓ : ℝ) < d) ∨
      ∃ (n : ℕ) (t : Fin (n + 1) → ℝ),
        (∀ i : Fin (n + 1), t i ∈ IntervalSet ℓ) ∧
        t ⟨0, Nat.zero_lt_succ n⟩ < d ∧
        (ℓ : ℝ) - t ⟨n, Nat.lt_succ_self n⟩ < d ∧
        (∀ i : Fin n, t i.succ - t i.castSucc = d) ∧
        φ = Finset.univ.image t := by
  rw [isClockTickSet_def]
  constructor
  · rintro ⟨θ, hθ0, hθd, hmem⟩
    by_cases hℓθ : (ℓ : ℝ) < θ
    · left
      refine ⟨?_, lt_of_lt_of_le hℓθ hθd.le⟩
      ext x
      simp only [Finset.notMem_empty, iff_false, hmem, mem_intervalSet_iff, not_and]
      rintro ⟨hx0, hxℓ⟩ ⟨k, rfl⟩
      rcases int_mul_nonpos_or_ge hd k with hk | hk <;> linarith
    · push Not at hℓθ
      right
      let n : ℕ := Int.toNat ⌊((ℓ : ℝ) - θ) / d⌋
      have hfl0 : (0 : ℤ) ≤ ⌊((ℓ : ℝ) - θ) / d⌋ :=
        Int.floor_nonneg.mpr (div_nonneg (by linarith) hd.le)
      have hn_cast : (n : ℝ) = (⌊((ℓ : ℝ) - θ) / d⌋ : ℤ) := by
        exact_mod_cast Int.toNat_of_nonneg hfl0
      let t : Fin (n + 1) → ℝ := fun i ↦ θ + (i : ℝ) * d
      have hn_le : θ + (n : ℝ) * d ≤ (ℓ : ℝ) := by
        have := (le_div_iff₀ hd).mp (Int.floor_le (((ℓ : ℝ) - θ) / d))
        rw [hn_cast]
        linarith
      have hn_gt : (ℓ : ℝ) - (θ + (n : ℝ) * d) < d := by
        have := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (((ℓ : ℝ) - θ) / d))
        rw [hn_cast]
        linarith
      have hdom := int_mul_add_mem_Icc_iff hd hθ0 hθd hn_le hn_gt
      refine ⟨n, t, fun i ↦ (hdom (i : ℤ)).mpr
          ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ i.2⟩,
        by dsimp [t]; simpa using hθd, hn_gt,
        fun i ↦ by dsimp [t, Fin.succ, Fin.castSucc]; push_cast; ring, ?_⟩
      ext x
      simp only [hmem, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hx, k, rfl⟩
        obtain ⟨hk0, hkn⟩ := (hdom k).mp hx
        let kNat : ℕ := Int.toNat k
        have hkNat_cast : (kNat : ℤ) = k := Int.toNat_of_nonneg hk0
        have hkNat_lt : kNat < n + 1 := by
          have : (kNat : ℤ) ≤ (n : ℤ) := by rw [hkNat_cast]; exact hkn
          exact Nat.lt_succ_of_le (Int.ofNat_le.mp this)
        refine ⟨⟨kNat, hkNat_lt⟩, ?_⟩
        dsimp [t]
        have : (kNat : ℝ) = (k : ℝ) := by exact_mod_cast hkNat_cast
        rw [this]
      · rintro ⟨i, rfl⟩
        exact ⟨(hdom (i : ℤ)).mpr ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ i.2⟩,
          (i : ℤ), by dsimp [t]; push_cast; ring⟩
  · rintro (⟨rfl, hℓd⟩ | ⟨n, t, htIcc, ht0, htn, hstep, rfl⟩)
    · refine ⟨((ℓ : ℝ) + d) / 2, by positivity, by linarith [ℓ.coe_nonneg], fun x ↦ ?_⟩
      simp only [Finset.notMem_empty, false_iff, mem_intervalSet_iff, not_and]
      rintro ⟨hx0, hxℓ⟩ ⟨k, rfl⟩
      rcases int_mul_nonpos_or_ge hd k with hk | hk <;> linarith
    · have ht_form : ∀ m : ℕ, (hm : m < n + 1) →
          t ⟨m, hm⟩ = t ⟨0, Nat.zero_lt_succ n⟩ + (m : ℝ) * d := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          have hst := hstep ⟨m, Nat.lt_of_succ_lt_succ hm⟩
          simp only [Fin.succ_mk, Fin.castSucc_mk] at hst
          have hih := ih (Nat.lt_succ_of_lt (Nat.lt_of_succ_lt_succ hm))
          push_cast
          linarith
      have hn_le : t ⟨0, Nat.zero_lt_succ n⟩ + (n : ℝ) * d ≤ (ℓ : ℝ) := by
        rw [← ht_form n (Nat.lt_succ_self n)]
        exact (htIcc ⟨n, Nat.lt_succ_self n⟩).2
      have hn_gt : (ℓ : ℝ) - (t ⟨0, Nat.zero_lt_succ n⟩ + (n : ℝ) * d) < d := by
        rw [← ht_form n (Nat.lt_succ_self n)]
        exact htn
      have hdom := int_mul_add_mem_Icc_iff hd (htIcc ⟨0, Nat.zero_lt_succ n⟩).1 ht0 hn_le hn_gt
      refine ⟨t ⟨0, Nat.zero_lt_succ n⟩, (htIcc ⟨0, Nat.zero_lt_succ n⟩).1, ht0, fun x ↦ ?_⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨htIcc i, (i : ℤ), by rw [ht_form i.1 i.2]; push_cast; ring⟩
      · rintro ⟨hx, k, rfl⟩
        obtain ⟨hk0, hkn⟩ := (hdom k).mp hx
        let kNat : ℕ := Int.toNat k
        have hkNat_cast : (kNat : ℤ) = k := Int.toNat_of_nonneg hk0
        have hkNat_lt : kNat < n + 1 := by
          have : (kNat : ℤ) ≤ (n : ℤ) := by rw [hkNat_cast]; exact hkn
          exact Nat.lt_succ_of_le (Int.ofNat_le.mp this)
        refine ⟨⟨kNat, hkNat_lt⟩, ?_⟩
        rw [ht_form kNat hkNat_lt]
        have : (kNat : ℝ) = (k : ℝ) := by exact_mod_cast hkNat_cast
        rw [this]

/-- Sharp tick-count bounds for a period-$d$ tick set over $[0, \ell]$:
$(\ell / d) - 1 < |\phi| \le (\ell / d) + 1$. -/
theorem clockTickSet_card_bounds {d : ℝ} (hd : 0 < d) (ℓ : ℝ≥0) (φ : ClockTickSet d ℓ) :
    (ℓ : ℝ) / d - 1 < (φ.1.card : ℝ) ∧ (φ.1.card : ℝ) ≤ (ℓ : ℝ) / d + 1 := by
  rcases (isClockTickSet_iff_sorted hd ℓ φ.1).mp φ.2 with
    ⟨hφ_empty, hℓd⟩ | ⟨n, t, htIcc, ht0, htn, hstep, hφ_img⟩
  · rw [hφ_empty]
    simp only [Finset.card_empty, Nat.cast_zero]
    exact ⟨by rw [sub_lt_iff_lt_add, zero_add, div_lt_one hd]; exact hℓd, by positivity⟩
  · rw [hφ_img]
    have ht_strict : StrictMono t := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by linarith [hstep i]
    have hcard : (Finset.univ.image t).card = n + 1 := by
      rw [Finset.card_image_of_injective _ ht_strict.injective, Finset.card_univ, Fintype.card_fin]
    have ht_form : ∀ m : ℕ, (hm : m < n + 1) →
        t ⟨m, hm⟩ = t ⟨0, Nat.zero_lt_succ n⟩ + (m : ℝ) * d := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hst := hstep ⟨m, Nat.lt_of_succ_lt_succ hm⟩
        simp only [Fin.succ_mk, Fin.castSucc_mk] at hst
        have hih := ih (Nat.lt_succ_of_lt (Nat.lt_of_succ_lt_succ hm))
        push_cast
        linarith
    have htn_eq := ht_form n (Nat.lt_succ_self n)
    have ht0_nn : 0 ≤ t ⟨0, Nat.zero_lt_succ n⟩ := (htIcc ⟨0, Nat.zero_lt_succ n⟩).1
    have htn_le : t ⟨n, Nat.lt_succ_self n⟩ ≤ (ℓ : ℝ) := (htIcc ⟨n, Nat.lt_succ_self n⟩).2
    rw [hcard]
    push_cast
    exact ⟨by rw [sub_lt_iff_lt_add, div_lt_iff₀ hd]; nlinarith,
      by have := (le_div_iff₀ hd).mpr (show (n : ℝ) * d ≤ (ℓ : ℝ) by linarith); linarith⟩

/-- Lower tick-count bound $(\ell / d) - 1 \le |\phi|$ for any period-$d$ tick set over
$[0, \ell]$. -/
theorem clockTickSet_div_sub_one_le_card {d : ℝ} (hd : 0 < d) (ℓ : ℝ≥0) (φ : ClockTickSet d ℓ) :
    (ℓ : ℝ) / d - 1 ≤ (φ.1.card : ℝ) :=
  (clockTickSet_card_bounds hd ℓ φ).1.le

/-- Concrete witness showing that on closed intervals $[0, \ell]$, the tick count $|\phi|$ can
exceed $\ell / d$: for $d = 1$ and $\ell = 1$, $\phi = \{0, 1\} \in \mathsf{Clock}_1(1)$ has
$|\phi| = 2 > 1 / 1$. -/
theorem clockTickSet_card_gt_div :
    ∃ (d : ℝ) (_ : 0 < d) (ℓ : ℝ≥0) (φ : ClockTickSet d ℓ),
      (ℓ : ℝ) / d < (φ.1.card : ℝ) := by
  have hφ : IsClockTickSet 1 1 {0, 1} := by
    rw [isClockTickSet_iff_sorted zero_lt_one]
    right
    refine ⟨1, ![0, 1], fun i ↦ ?_, by norm_num, by norm_num, fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp
    · fin_cases i; norm_num
    · ext x; simp [Fin.exists_fin_two, eq_comm]
  refine ⟨1, zero_lt_one, 1, ⟨{0, 1}, hφ⟩, ?_⟩
  have h01 : (0 : ℝ) ∉ ({1} : Finset ℝ) := by simp
  simp [Finset.card_insert_of_notMem h01]

/-- Unshifted intersection $\phi \cap [a, a + \ell']$ does not lie in $\tilde{\ell}' = [0, \ell']$
when $a > 0$: for $d = 1, \ell = 2, \ell' = 1, a = 1$, $\phi = \{1 / 2, 3 / 2\} \in
\mathsf{Clock}_1(2)$ has $3 / 2 \in \phi \cap [1, 2]$ with $3 / 2 \notin [0, 1]$. -/
theorem clock_unshifted_subinterval_not_subset :
    ∃ (φ : ClockTickSet 1 2),
      ∃ t ∈ φ.1.filter (fun s : ℝ ↦ (1 : ℝ) ≤ s ∧ s ≤ 2), t ∉ IntervalSet 1 := by
  have hφ : IsClockTickSet 1 2 {1 / 2, 3 / 2} := by
    rw [isClockTickSet_iff_sorted zero_lt_one]
    right
    refine ⟨1, ![1 / 2, 3 / 2], fun i ↦ ?_, by norm_num, by norm_num, fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp <;> norm_num
    · fin_cases i; norm_num
    · ext x; simp [Fin.exists_fin_two, eq_comm]
  refine ⟨⟨{1 / 2, 3 / 2}, hφ⟩, 3 / 2, ?_, ?_⟩ <;> simp <;> norm_num

/-- The bare tick-set presheaf `clockTickPresheaf` is not an $\mathsf{Int}$-sheaf: over
$\ell = \ell' = d / 3$, two tick sets $\{d / 6\}$ and $\{d / 6\}$ both restrict to $\emptyset$ at
the boundary point $0$, yet have no gluing in $\mathsf{Clock}^{\mathrm{tick}}_d(2d / 3)$. -/
theorem not_isIntSheaf_clockTickPresheaf (d : ℝ) (hd : 0 < d) :
    ¬ IsIntSheaf (clockTickPresheaf.{u} d hd) := by
  intro hsh
  let ℓ : ℝ≥0 := ⟨d / 3, by positivity⟩
  have hℓ_val : (ℓ : ℝ) = d / 3 := rfl
  have htick : IsClockTickSet d ℓ {d / 6} := by
    rw [isClockTickSet_iff_sorted hd]
    right
    refine ⟨0, fun _ ↦ d / 6,
      fun _ ↦ ⟨by positivity, by rw [hℓ_val]; linarith⟩,
      by linarith, by rw [hℓ_val]; linarith,
      fun i ↦ Fin.elim0 i, by ext x; simp⟩
  let p : (clockTickPresheaf.{u} d hd).obj (op (IntervalCat.mk ℓ)) :=
    ULift.up.{u} ⟨{d / 6}, htick⟩
  have hcompat : (clockTickPresheaf.{u} d hd).Compatible p p := by
    rw [IntPresheaf.compatible_def]
    apply ULift.ext
    rw [clockTickPresheaf_map_down, clockTickPresheaf_map_down]
    apply Subtype.ext
    ext t
    rw [mem_clockTickRestrict_iff, mem_clockTickRestrict_iff]
    have hr : IntervalHom.phase (IntervalHom.rightEnd ℓ) = ℓ := IntervalHom.rightEnd_phase ℓ
    have hl : IntervalHom.phase (IntervalHom.leftEnd ℓ) = 0 := IntervalHom.leftEnd_phase ℓ
    dsimp only [Quiver.Hom.unop_op]
    rw [hr, hl]
    simp only [p, Finset.mem_singleton, hℓ_val, NNReal.coe_zero]
    constructor <;> (rintro ⟨_, _, _⟩; linarith)
  obtain ⟨q, ⟨hql, hqr⟩, _⟩ := hsh.existsUnique_glue hcompat
  have hm1 : d / 6 ∈ (ULift.down q).1 := by
    have h1 : d / 6 ∈
        ((clockTickPresheaf.{u} d hd).map (IntervalHom.leftIncl ℓ ℓ).op q).down.1 := by
      rw [hql]; exact Finset.mem_singleton_self (d / 6)
    rw [clockTickPresheaf_map_down, mem_clockTickRestrict_iff] at h1
    simpa using h1.1
  have hm2 : d / 2 ∈ (ULift.down q).1 := by
    have h2 : d / 6 ∈
        ((clockTickPresheaf.{u} d hd).map (IntervalHom.rightIncl ℓ ℓ).op q).down.1 := by
      rw [hqr]; exact Finset.mem_singleton_self (d / 6)
    rw [clockTickPresheaf_map_down, mem_clockTickRestrict_iff] at h2
    have h2' := h2.1
    rw [Quiver.Hom.unop_op, IntervalHom.rightIncl_phase, hℓ_val] at h2'
    convert h2' using 1; ring
  have hq := (ULift.down q).2
  rw [isClockTickSet_def] at hq
  obtain ⟨_, _, _, hqmem⟩ := hq
  obtain ⟨_, k₁, hk₁⟩ := (hqmem (d / 6)).mp hm1
  obtain ⟨_, k₂, hk₂⟩ := (hqmem (d / 2)).mp hm2
  have hk_eq : ((k₂ - k₁ : ℤ) : ℝ) = 1 / 3 :=
    mul_right_cancel₀ hd.ne' (by push_cast; linarith)
  rcases le_or_gt (k₂ - k₁) 0 with hk | hk
  · have : ((k₂ - k₁ : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hk
    linarith
  · have : (1 : ℝ) ≤ ((k₂ - k₁ : ℤ) : ℝ) := by exact_mod_cast hk
    linarith

/-- The phase-tracked period-$d$ clock presheaf $\mathsf{Clock}_d$, whose sections on $[0, \ell]$
are initial phases $\theta \in \mathbb{R} / d\mathbb{Z}$ (`AddCircle d`) and whose restriction
along $\mathrm{Ph}_a$ shifts the phase by $-a$. -/
@[expose]
def clockPresheaf (d : ℝ) : IntPresheaf.{u} where
  obj _ := ULift.{u} (AddCircle d)
  map f := ↾fun (θ : ULift.{u} (AddCircle d)) ↦
    ULift.up.{u} (θ.down - ((f.unop.phase : ℝ) : AddCircle d))
  map_id _ := by ext ⟨θ⟩; simp
  map_comp f g := by
    ext ⟨θ⟩
    simp [sub_sub, add_comm]

@[simp] lemma clockPresheaf_map_down (d : ℝ) {x y : IntervalCatᵒᵖ} (f : x ⟶ y)
    (θ : (clockPresheaf.{u} d).obj x) :
    ((clockPresheaf.{u} d).map f θ).down = θ.down - ((f.unop.phase : ℝ) : AddCircle d) := by
  rfl

/-- The phase-tracked period-$d$ clock presheaf is an $\mathsf{Int}$-sheaf. -/
instance instIsIntSheafClockPresheaf (d : ℝ) : IsIntSheaf (clockPresheaf.{u} d) where
  existsUnique_glue {ℓ ℓ' p p'} hcompat := by
    have hc : p.down - ((ℓ : ℝ) : AddCircle d) = p'.down := by
      have h0 : ((clockPresheaf.{u} d).map (IntervalHom.rightEnd ℓ).op p).down =
          ((clockPresheaf.{u} d).map (IntervalHom.leftEnd ℓ').op p').down :=
        congrArg ULift.down hcompat
      simpa using h0
    let q₀ : (clockPresheaf.{u} d).obj (op (IntervalCat.mk (ℓ + ℓ'))) := ULift.up.{u} p.down
    refine ⟨q₀, ⟨?_, ?_⟩, fun q ⟨hql, _⟩ ↦ ?_⟩
    · apply ULift.ext
      have : ((clockPresheaf.{u} d).map (IntervalHom.leftIncl ℓ ℓ').op q₀).down = p.down := by
        rw [clockPresheaf_map_down]; simp [q₀]
      exact this
    · apply ULift.ext
      have : ((clockPresheaf.{u} d).map (IntervalHom.rightIncl ℓ ℓ').op q₀).down = p'.down := by
        rw [clockPresheaf_map_down]; simpa [q₀] using hc
      exact this
    · apply ULift.ext
      have h0 : ((clockPresheaf.{u} d).map (IntervalHom.leftIncl ℓ ℓ').op q).down = p.down :=
        congrArg ULift.down hql
      rw [clockPresheaf_map_down] at h0
      simpa [q₀] using h0

/-- The period-$d$ clock $\mathsf{Int}$-sheaf $\mathsf{Clock}_d \in \widetilde{\mathsf{Int}}$. -/
@[expose] def clockSheaf (d : ℝ) : IntSheaf.{u} := IntSheaf.mk (clockPresheaf.{u} d)

@[simp] lemma clockSheaf_obj_obj (d : ℝ) (x : IntervalCatᵒᵖ) :
    (clockSheaf.{u} d).obj.obj x = ULift.{u} (AddCircle d) := by rfl

@[simp] lemma clockSheaf_obj_map (d : ℝ) {x y : IntervalCatᵒᵖ} (f : x ⟶ y)
    (θ : ULift.{u} (AddCircle d)) :
    (clockSheaf.{u} d).obj.map f θ = ULift.up (θ.down - ((f.unop.phase : ℝ) : AddCircle d)) := by
  rfl

private lemma exists_unique_phase_Ico {d : ℝ} (hd : 0 < d) (θ : AddCircle d) :
    ∃! θ₀ : ℝ, θ₀ ∈ Set.Ico (0 : ℝ) d ∧ (θ₀ : AddCircle d) = θ := by
  have : Fact (0 < d) := ⟨hd⟩
  obtain ⟨θ₀, hθ₀, rfl⟩ := AddCircle.eq_coe_Ico (p := d) θ
  refine ⟨θ₀, ⟨hθ₀, rfl⟩, fun y ⟨hy, hy_eq⟩ ↦ ?_⟩
  have h0 : θ₀ ∈ Set.Ico (0 : ℝ) (0 + d) := by simpa only [zero_add] using hθ₀
  have hy' : y ∈ Set.Ico (0 : ℝ) (0 + d) := by simpa only [zero_add] using hy
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hy' h0).mp hy_eq

/-- Unique representative $\theta_0 \in [0, d)$ of a clock phase $\theta \in
\mathbb{R} / d\mathbb{Z}$. -/
def clockPhaseRep {d : ℝ} (hd : 0 < d) (θ : AddCircle d) : ℝ :=
  (exists_unique_phase_Ico hd θ).exists.choose

/-- `clockPhaseRep` lies in the half-open fundamental domain $[0, d)$. -/
lemma clockPhaseRep_mem_Ico {d : ℝ} (hd : 0 < d) (θ : AddCircle d) :
    clockPhaseRep hd θ ∈ Set.Ico (0 : ℝ) d :=
  (exists_unique_phase_Ico hd θ).exists.choose_spec.1

@[simp] lemma coe_clockPhaseRep {d : ℝ} (hd : 0 < d) (θ : AddCircle d) :
    ((clockPhaseRep hd θ : ℝ) : AddCircle d) = θ :=
  (exists_unique_phase_Ico hd θ).exists.choose_spec.2

/-- The finite set of tick times $\{t \in [0, \ell] \mid (t : \mathbb{R} / d\mathbb{Z}) = \theta\}$
determined by a phase $\theta \in \mathbb{R} / d\mathbb{Z}$ for $d > 0$. -/
def clockTicks (d : ℝ) (hd : 0 < d) (ℓ : ℝ≥0) (θ : AddCircle d) : Finset ℝ :=
  let θ₀ := clockPhaseRep hd θ
  if (ℓ : ℝ) < θ₀ then ∅
  else
    let m : ℕ := Int.toNat ⌊((ℓ : ℝ) - θ₀) / d⌋
    (Finset.range (m + 1)).image (fun k : ℕ ↦ θ₀ + (k : ℝ) * d)

/-- Membership in `clockTicks` characterizes timestamps in $[0, \ell]$ congruent to $\theta$
modulo $d$. -/
lemma mem_clockTicks_iff {d : ℝ} (hd : 0 < d) (ℓ : ℝ≥0) (θ : AddCircle d) (t : ℝ) :
    t ∈ clockTicks d hd ℓ θ ↔ (t ∈ IntervalSet ℓ ∧ (t : AddCircle d) = θ) := by
  let θ₀ := clockPhaseRep hd θ
  have hθ₀_mem := clockPhaseRep_mem_Ico hd θ
  have harith : (t ∈ IntervalSet ℓ ∧ (t : AddCircle d) = θ) ↔
      (t ∈ IntervalSet ℓ ∧ ∃ k : ℤ, t = θ₀ + (k : ℝ) * d) := by
    refine and_congr_right fun _ ↦ ?_
    have hcoe : ((θ₀ : ℝ) : AddCircle d) = θ := coe_clockPhaseRep hd θ
    rw [← hcoe, QuotientAddGroup.eq_iff_sub_mem]
    simp only [AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩⟩
  rw [harith]
  dsimp only [clockTicks]
  split_ifs with hℓθ
  · simp only [Finset.notMem_empty, false_iff, mem_intervalSet_iff, not_and]
    rintro ⟨ht0, htℓ⟩ ⟨k, rfl⟩
    rcases int_mul_nonpos_or_ge hd k with hk | hk <;> linarith [hθ₀_mem.1, hθ₀_mem.2]
  · push Not at hℓθ
    let m : ℕ := Int.toNat ⌊((ℓ : ℝ) - θ₀) / d⌋
    have hm0 : (0 : ℤ) ≤ ⌊((ℓ : ℝ) - θ₀) / d⌋ :=
      Int.floor_nonneg.mpr (div_nonneg (by linarith) hd.le)
    have hm_int : (m : ℤ) = ⌊((ℓ : ℝ) - θ₀) / d⌋ := Int.toNat_of_nonneg hm0
    have hm_real : (m : ℝ) = (⌊((ℓ : ℝ) - θ₀) / d⌋ : ℤ) := by exact_mod_cast hm_int
    have hn_le : θ₀ + (m : ℝ) * d ≤ (ℓ : ℝ) := by
      have := (le_div_iff₀ hd).mp (Int.floor_le (((ℓ : ℝ) - θ₀) / d))
      rw [hm_real]
      linarith
    have hn_gt : (ℓ : ℝ) - (θ₀ + (m : ℝ) * d) < d := by
      have := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (((ℓ : ℝ) - θ₀) / d))
      rw [hm_real]
      linarith
    have hdom := int_mul_add_mem_Icc_iff hd hθ₀_mem.1 hθ₀_mem.2 hn_le hn_gt
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hk_le : (k : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.le_of_lt_succ hk
      exact ⟨by simpa using (hdom (k : ℤ)).mpr ⟨Nat.cast_nonneg _, hk_le⟩,
        (k : ℤ), by push_cast; ring⟩
    · rintro ⟨hx, k, rfl⟩
      obtain ⟨hk0, hkm⟩ := (hdom k).mp hx
      have hk_lt : Int.toNat k < m + 1 := by
        have : (Int.toNat k : ℤ) ≤ (m : ℤ) := by rw [Int.toNat_of_nonneg hk0]; exact hkm
        exact Nat.lt_succ_of_le (Int.ofNat_le.mp this)
      refine ⟨Int.toNat k, hk_lt, ?_⟩
      have hk_cast : ((Int.toNat k : ℕ) : ℝ) = (k : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hk0
      rw [hk_cast]

/-- Every `clockTicks` set is a valid period-$d$ tick set. -/
lemma clockTicks_isClockTickSet (d : ℝ) (hd : 0 < d) (ℓ : ℝ≥0) (θ : AddCircle d) :
    IsClockTickSet d ℓ (clockTicks d hd ℓ θ) := by
  rw [isClockTickSet_def]
  let θ₀ := clockPhaseRep hd θ
  have hcoe : ((θ₀ : ℝ) : AddCircle d) = θ := coe_clockPhaseRep hd θ
  refine ⟨θ₀, (clockPhaseRep_mem_Ico hd θ).1, (clockPhaseRep_mem_Ico hd θ).2,
    fun t ↦ ?_⟩
  rw [mem_clockTicks_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [← hcoe, QuotientAddGroup.eq_iff_sub_mem]
  simp only [AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩⟩

/-- Natural transformation extracting the finite period-$d$ tick set from a clock phase. -/
@[expose] def clockToTickPresheaf (d : ℝ) (hd : 0 < d) :
    (clockSheaf.{u} d).obj ⟶ clockTickPresheaf.{u} d hd where
  app x := TypeCat.ofHom (X := (clockSheaf.{u} d).obj.obj x)
    (Y := (clockTickPresheaf.{u} d hd).obj x) fun θ ↦
      ULift.up.{u} (⟨clockTicks d hd x.unop.length θ.down,
        clockTicks_isClockTickSet d hd x.unop.length θ.down⟩ : ClockTickSet d x.unop.length)
  naturality ⦃x y⦄ f := by
    ext θ
    apply ULift.ext
    ext t'
    change t' ∈ clockTicks d hd y.unop.length (θ.down - ((f.unop.phase : ℝ) : AddCircle d)) ↔
      t' ∈ (clockTickRestrict hd (IntervalHom.phase f.unop) (IntervalHom.le f.unop)
        ⟨clockTicks d hd x.unop.length θ.down,
          clockTicks_isClockTickSet d hd x.unop.length θ.down⟩).1
    simp only [mem_clockTickRestrict_iff, mem_clockTicks_iff, mem_intervalSet_iff,
      AddCircle.coe_add]
    constructor
    · rintro ⟨⟨ht'0, ht'ℓ'⟩, heq⟩
      have ha : (IntervalHom.phase f.unop : ℝ) + (y.unop.length : ℝ) ≤ (x.unop.length : ℝ) := by
        exact_mod_cast IntervalHom.le f.unop
      exact ⟨⟨⟨add_nonneg (IntervalHom.phase f.unop).coe_nonneg ht'0, by linarith⟩,
        by rw [add_comm, ← eq_sub_iff_add_eq]; exact heq⟩, ht'0, ht'ℓ'⟩
    · rintro ⟨⟨_, htℓ⟩, ht'0, ht'ℓ'⟩
      exact ⟨⟨ht'0, ht'ℓ'⟩, by rw [eq_sub_iff_add_eq, add_comm]; exact htℓ⟩

/-- On any duration $\ell \ge d$, `clockTicks` is a bijection between phases
$\mathbb{R} / d\mathbb{Z}$ and period-$d$ tick subsets `ClockTickSet d ℓ`. -/
theorem clockTicks_bijective_of_le {d : ℝ} (hd : 0 < d) {ℓ : ℝ≥0} (hdℓ : d ≤ (ℓ : ℝ)) :
    Function.Bijective (fun θ : AddCircle d ↦
      (⟨clockTicks d hd ℓ θ, clockTicks_isClockTickSet d hd ℓ θ⟩ : ClockTickSet d ℓ)) := by
  constructor
  · intro θ₁ θ₂ heq
    have hmem₁ : clockPhaseRep hd θ₁ ∈ clockTicks d hd ℓ θ₁ := by
      rw [mem_clockTicks_iff]
      have hrep := clockPhaseRep_mem_Ico hd θ₁
      exact ⟨⟨hrep.1, le_trans hrep.2.le hdℓ⟩, coe_clockPhaseRep hd θ₁⟩
    have hticks_eq : clockTicks d hd ℓ θ₁ = clockTicks d hd ℓ θ₂ := congrArg Subtype.val heq
    rw [hticks_eq, mem_clockTicks_iff] at hmem₁
    exact (coe_clockPhaseRep hd θ₁).symm.trans hmem₁.2
  · rintro ⟨φ, hφ⟩
    rw [isClockTickSet_def] at hφ
    obtain ⟨θ₀, _, _, hmem⟩ := hφ
    refine ⟨(θ₀ : AddCircle d), Subtype.ext ?_⟩
    ext t
    rw [mem_clockTicks_iff, hmem]
    refine and_congr_right fun _ ↦ ?_
    rw [QuotientAddGroup.eq_iff_sub_mem]
    simp only [AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩⟩

end PeriodDClock

section Machines

universe u

private lemma app_congr_mach {S T : IntSheaf.{u}} {f g : S ⟶ T} (h : f = g)
    (x : IntervalCatᵒᵖ) (s : S.obj.obj x) :
    f.hom.app x s = g.hom.app x s :=
  congrArg (fun m ↦ m.hom.app x s) h

/-- An $(A, B)$-machine is a span $A \xleftarrow{f^{\mathrm{in}}} C \xrightarrow{f^{\mathrm{out}}}
B$ in $\widetilde{\mathsf{Int}}$. -/
structure Machine (A B : IntSheaf.{u}) : Type (u + 1) where
  /-- The state sheaf $C$ of internal consistent behaviors. -/
  apex : IntSheaf.{u}
  /-- The input projection $f^{\mathrm{in}} : C \to A$. -/
  fin : apex ⟶ A
  /-- The output projection $f^{\mathrm{out}} : C \to B$. -/
  fout : apex ⟶ B

namespace Machine

/-- Bundles $(f^{\mathrm{in}}, f^{\mathrm{out}})$ into a single morphism $C \to A \otimes B$. -/
@[expose] def homPair {A B : IntSheaf.{u}} (M : Machine A B) : M.apex ⟶ A ⊗ B :=
  CartesianMonoidalCategory.lift M.fin M.fout

/-- Constructs an $(A, B)$-machine from a state sheaf $C$ and a morphism $f : C \to A \otimes B$. -/
@[expose] def ofHomPair {A B C : IntSheaf.{u}} (f : C ⟶ A ⊗ B) : Machine A B where
  apex := C
  fin := f ≫ fst A B
  fout := f ≫ snd A B

@[simp] lemma ofHomPair_apex {A B C : IntSheaf.{u}} (f : C ⟶ A ⊗ B) :
    (ofHomPair f).apex = C := by rfl
@[simp] lemma ofHomPair_fin {A B C : IntSheaf.{u}} (f : C ⟶ A ⊗ B) :
    (ofHomPair f).fin = f ≫ fst A B := by rfl
@[simp] lemma ofHomPair_fout {A B C : IntSheaf.{u}} (f : C ⟶ A ⊗ B) :
    (ofHomPair f).fout = f ≫ snd A B := by rfl
@[simp] lemma homPair_fst {A B : IntSheaf.{u}} (M : Machine A B) :
    M.homPair ≫ fst A B = M.fin := lift_fst M.fin M.fout
@[simp] lemma homPair_snd {A B : IntSheaf.{u}} (M : Machine A B) :
    M.homPair ≫ snd A B = M.fout := lift_snd M.fin M.fout
@[simp] lemma ofHomPair_homPair {A B : IntSheaf.{u}} (M : Machine A B) :
    ofHomPair M.homPair = M := by cases M; simp [ofHomPair, homPair]
@[simp] lemma homPair_ofHomPair {A B C : IntSheaf.{u}} (f : C ⟶ A ⊗ B) :
    (ofHomPair f).homPair = f := by simp [ofHomPair, homPair]

/-- A morphism of $(A, B)$-machines (a span morphism commuting with $f^{\mathrm{in}}$ and
$f^{\mathrm{out}}$). -/
@[ext]
structure Hom {A B : IntSheaf.{u}} (M M' : Machine A B) : Type (u + 1) where
  /-- Underlying morphism between state sheaves. -/
  hom : M.apex ⟶ M'.apex
  /-- Compatibility with input projections. -/
  fin_comp : hom ≫ M'.fin = M.fin := by cat_disch
  /-- Compatibility with output projections. -/
  fout_comp : hom ≫ M'.fout = M.fout := by cat_disch

attribute [reassoc (attr := simp)] Hom.fin_comp Hom.fout_comp

/-- Category of $(A, B)$-machines with span morphisms. -/
instance instCategory (A B : IntSheaf.{u}) : Category (Machine A B) where
  Hom := Hom
  id M := ⟨𝟙 M.apex, Category.id_comp M.fin, Category.id_comp M.fout⟩
  comp f g := ⟨f.hom ≫ g.hom, by simp, by simp⟩
  id_comp f := by ext; simp
  comp_id f := by ext; simp
  assoc f g h := by ext; simp

@[ext] lemma Hom.hom_ext {A B : IntSheaf.{u}} {M M' : Machine A B} {f g : M ⟶ M'}
    (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp] lemma hom_id_hom {A B : IntSheaf.{u}} (M : Machine A B) :
    (𝟙 M : M ⟶ M).hom = 𝟙 M.apex := by rfl
@[simp] lemma hom_comp_hom {A B : IntSheaf.{u}} {M₁ M₂ M₃ : Machine A B}
    (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) : (f ≫ g).hom = f.hom ≫ g.hom := by rfl

/-- An isomorphism of $(A, B)$-machines (a span isomorphism commuting with $f^{\mathrm{in}}$ and
$f^{\mathrm{out}}$). -/
@[ext]
structure Iso {A B : IntSheaf.{u}} (M M' : Machine A B) : Type (u + 1) where
  /-- Underlying isomorphism between state sheaves. -/
  iso : M.apex ≅ M'.apex
  /-- Compatibility with input projections. -/
  fin_comp : iso.hom ≫ M'.fin = M.fin := by cat_disch
  /-- Compatibility with output projections. -/
  fout_comp : iso.hom ≫ M'.fout = M.fout := by cat_disch

attribute [reassoc (attr := simp)] Iso.fin_comp Iso.fout_comp

/-- Identity span isomorphism on a machine `M`. -/
@[expose] def Iso.refl {A B : IntSheaf.{u}} (M : Machine A B) : Machine.Iso M M where
  iso := CategoryTheory.Iso.refl M.apex
  fin_comp := Category.id_comp M.fin
  fout_comp := Category.id_comp M.fout

/-- Inverse of a span isomorphism of machines. -/
@[expose] def Iso.symm {A B : IntSheaf.{u}} {M M' : Machine A B} (e : Machine.Iso M M') :
    Machine.Iso M' M where
  iso := e.iso.symm
  fin_comp := by rw [CategoryTheory.Iso.symm_hom, ← e.fin_comp, e.iso.inv_hom_id_assoc]
  fout_comp := by rw [CategoryTheory.Iso.symm_hom, ← e.fout_comp, e.iso.inv_hom_id_assoc]

/-- Composition of span isomorphisms of machines. -/
@[expose] def Iso.trans {A B : IntSheaf.{u}} {M₁ M₂ M₃ : Machine A B}
    (e₁ : Machine.Iso M₁ M₂) (e₂ : Machine.Iso M₂ M₃) : Machine.Iso M₁ M₃ where
  iso := e₁.iso ≪≫ e₂.iso
  fin_comp := by simp
  fout_comp := by simp

@[simp, reassoc] lemma Iso.inv_fin_comp {A B : IntSheaf.{u}} {M M' : Machine A B}
    (e : Machine.Iso M M') : e.iso.inv ≫ M.fin = M'.fin :=
  e.symm.fin_comp

@[simp, reassoc] lemma Iso.inv_fout_comp {A B : IntSheaf.{u}} {M M' : Machine A B}
    (e : Machine.Iso M M') : e.iso.inv ≫ M.fout = M'.fout :=
  e.symm.fout_comp

/-- Converts a `Machine.Iso` into a categorical isomorphism in `Machine A B`. -/
@[expose] def Iso.toCatIso {A B : IntSheaf.{u}} {M M' : Machine A B} (e : Machine.Iso M M') :
    M ≅ M' where
  hom := ⟨e.iso.hom, e.fin_comp, e.fout_comp⟩
  inv := ⟨e.iso.inv, e.inv_fin_comp, e.inv_fout_comp⟩
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

/-- Equivalence relation identifying isomorphic $(A, B)$-machines. -/
@[expose] def Equiv {A B : IntSheaf.{u}} (M M' : Machine A B) : Prop := Nonempty (Machine.Iso M M')

/-- Untagged definitional unfolding of `Machine.Equiv`. -/
lemma equiv_def {A B : IntSheaf.{u}} (M M' : Machine A B) :
    Equiv M M' = Nonempty (Machine.Iso M M') := by rfl

/-- Setoid of $(A, B)$-machines up to span isomorphism. -/
instance instSetoid (A B : IntSheaf.{u}) : Setoid (Machine A B) where
  r := Equiv
  iseqv :=
    { refl := fun M ↦ ⟨Iso.refl M⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- The identity $(A, A)$-machine $(A, \mathrm{id}_A, \mathrm{id}_A)$. -/
@[expose] def id (A : IntSheaf.{u}) : Machine A A where
  apex := A
  fin := 𝟙 A
  fout := 𝟙 A

@[simp] lemma id_apex (A : IntSheaf.{u}) : (Machine.id A).apex = A := by rfl
@[simp] lemma id_fin (A : IntSheaf.{u}) : (Machine.id A).fin = 𝟙 A := by rfl
@[simp] lemma id_fout (A : IntSheaf.{u}) : (Machine.id A).fout = 𝟙 A := by rfl

/-- Series composition of machines via pullback, modeled on `IntSheaf.pullbackSheaf`. -/
@[expose] def comp {A B C : IntSheaf.{u}} (M₁ : Machine A B) (M₂ : Machine B C) : Machine A C where
  apex := IntSheaf.pullbackSheaf M₁.fout M₂.fin
  fin := IntSheaf.pullbackSheafFst M₁.fout M₂.fin ≫ M₁.fin
  fout := IntSheaf.pullbackSheafSnd M₁.fout M₂.fin ≫ M₂.fout

@[simp] lemma comp_apex {A B C : IntSheaf.{u}} (M₁ : Machine A B) (M₂ : Machine B C) :
    (M₁.comp M₂).apex = IntSheaf.pullbackSheaf M₁.fout M₂.fin := by rfl
@[simp] lemma comp_fin {A B C : IntSheaf.{u}} (M₁ : Machine A B) (M₂ : Machine B C) :
    (M₁.comp M₂).fin = IntSheaf.pullbackSheafFst M₁.fout M₂.fin ≫ M₁.fin := by rfl
@[simp] lemma comp_fout {A B C : IntSheaf.{u}} (M₁ : Machine A B) (M₂ : Machine B C) :
    (M₁.comp M₂).fout = IntSheaf.pullbackSheafSnd M₁.fout M₂.fin ≫ M₂.fout := by rfl

/-- Canonical isomorphism between `M₁.comp M₂` and the categorical pullback machine. -/
def compPullbackIso {A B C : IntSheaf.{u}} (M₁ : Machine A B) (M₂ : Machine B C) :
    Machine.Iso (M₁.comp M₂)
      ⟨pullback M₁.fout M₂.fin, pullback.fst M₁.fout M₂.fin ≫ M₁.fin,
        pullback.snd M₁.fout M₂.fin ≫ M₂.fout⟩ where
  iso := (IntSheaf.pullbackIsoPullbackSheaf M₁.fout M₂.fin).symm
  fin_comp := by
    dsimp [comp]
    rw [IntSheaf.pullbackIsoPullbackSheaf_inv_fst_assoc]
  fout_comp := by
    dsimp [comp]
    rw [IntSheaf.pullbackIsoPullbackSheaf_inv_snd_assoc]

/-- Left unitor isomorphism `(Machine.id A).comp M ≅ M`. -/
def idCompIso {A B : IntSheaf.{u}} (M : Machine A B) :
    Machine.Iso ((Machine.id A).comp M) M where
  iso := IntSheaf.isoMk
    { hom :=
        { app := fun _ ↦ ↾fun p ↦ p.1.2
          naturality := fun {_ _} _ ↦ by ext p; rfl }
      inv :=
        { app := fun x ↦ ↾fun c ↦ ⟨(M.fin.hom.app x c, c), rfl⟩
          naturality := fun {x y} u ↦ by
            ext c
            apply Subtype.ext
            have hn := ConcreteCategory.congr_hom (M.fin.hom.naturality u) c
            dsimp at hn ⊢
            exact _root_.Prod.ext hn rfl }
      hom_inv_id := by
        ext _ p
        apply Subtype.ext
        have hp : p.1.1 = M.fin.hom.app _ p.1.2 := p.2
        dsimp
        exact _root_.Prod.ext hp.symm rfl
      inv_hom_id := by ext _ _; rfl }
  fin_comp := by ext ℓ p; exact p.2.symm
  fout_comp := by ext ℓ p; rfl

/-- Right unitor isomorphism `M.comp (Machine.id B) ≅ M`. -/
def compIdIso {A B : IntSheaf.{u}} (M : Machine A B) :
    Machine.Iso (M.comp (Machine.id B)) M where
  iso := IntSheaf.isoMk
    { hom :=
        { app := fun _ ↦ ↾fun p ↦ p.1.1
          naturality := fun {_ _} _ ↦ by ext p; rfl }
      inv :=
        { app := fun x ↦ ↾fun c ↦ ⟨(c, M.fout.hom.app x c), rfl⟩
          naturality := fun {x y} u ↦ by
            ext c
            apply Subtype.ext
            have hn := ConcreteCategory.congr_hom (M.fout.hom.naturality u) c
            dsimp at hn ⊢
            exact _root_.Prod.ext rfl hn }
      hom_inv_id := by
        ext _ p
        apply Subtype.ext
        have hp : M.fout.hom.app _ p.1.1 = p.1.2 := p.2
        dsimp
        exact _root_.Prod.ext rfl hp
      inv_hom_id := by ext _ _; rfl }
  fin_comp := by ext ℓ p; rfl
  fout_comp := by ext ℓ p; exact p.2

/-- Associator isomorphism `(M₁.comp M₂).comp M₃ ≅ M₁.comp (M₂.comp M₃)`. -/
def assocIso {A B C D : IntSheaf.{u}}
    (M₁ : Machine A B) (M₂ : Machine B C) (M₃ : Machine C D) :
    Machine.Iso ((M₁.comp M₂).comp M₃) (M₁.comp (M₂.comp M₃)) where
  iso := IntSheaf.isoMk
    { hom :=
        { app := fun _ ↦ ↾fun p ↦ ⟨(p.1.1.1.1, ⟨(p.1.1.1.2, p.1.2), p.2⟩), p.1.1.2⟩
          naturality := fun {_ _} _ ↦ by ext p; rfl }
      inv :=
        { app := fun _ ↦ ↾fun q ↦ ⟨(⟨(q.1.1, q.1.2.1.1), q.2⟩, q.1.2.1.2), q.1.2.2⟩
          naturality := fun {_ _} _ ↦ by ext q; rfl }
      hom_inv_id := by ext _ _; rfl
      inv_hom_id := by ext _ _; rfl }
  fin_comp := by ext ℓ p; rfl
  fout_comp := by ext ℓ p; rfl

/-- Congruence of machine composition under span isomorphisms. -/
def compCongrIso {A B C : IntSheaf.{u}}
    {M₁ M₁' : Machine A B} {M₂ M₂' : Machine B C}
    (e₁ : Machine.Iso M₁ M₁') (e₂ : Machine.Iso M₂ M₂') :
    Machine.Iso (M₁.comp M₂) (M₁'.comp M₂') where
  iso := IntSheaf.isoMk
    { hom :=
        { app := fun x ↦ ↾fun p ↦
            ⟨(e₁.iso.hom.hom.app x p.1.1, e₂.iso.hom.hom.app x p.1.2),
              (app_congr_mach e₁.fout_comp x p.1.1).trans
                (p.2.trans (app_congr_mach e₂.fin_comp x p.1.2).symm)⟩
          naturality := fun {x y} u ↦ by
            ext p
            apply Subtype.ext
            have h1 := ConcreteCategory.congr_hom (e₁.iso.hom.hom.naturality u) p.1.1
            have h2 := ConcreteCategory.congr_hom (e₂.iso.hom.hom.naturality u) p.1.2
            dsimp at h1 h2 ⊢
            exact _root_.Prod.ext h1 h2 }
      inv :=
        { app := fun x ↦ ↾fun q ↦
            ⟨(e₁.iso.inv.hom.app x q.1.1, e₂.iso.inv.hom.app x q.1.2),
              (app_congr_mach e₁.inv_fout_comp x q.1.1).trans
                (q.2.trans (app_congr_mach e₂.inv_fin_comp x q.1.2).symm)⟩
          naturality := fun {x y} u ↦ by
            ext q
            apply Subtype.ext
            have h1 := ConcreteCategory.congr_hom (e₁.iso.inv.hom.naturality u) q.1.1
            have h2 := ConcreteCategory.congr_hom (e₂.iso.inv.hom.naturality u) q.1.2
            dsimp at h1 h2 ⊢
            exact _root_.Prod.ext h1 h2 }
      hom_inv_id := by
        ext _ p
        apply Subtype.ext
        exact _root_.Prod.ext
          (app_congr_mach e₁.iso.hom_inv_id _ p.1.1) (app_congr_mach e₂.iso.hom_inv_id _ p.1.2)
      inv_hom_id := by
        ext _ q
        apply Subtype.ext
        exact _root_.Prod.ext
          (app_congr_mach e₁.iso.inv_hom_id _ q.1.1) (app_congr_mach e₂.iso.inv_hom_id _ q.1.2) }
  fin_comp := by ext ℓ p; exact app_congr_mach e₁.fin_comp _ p.1.1
  fout_comp := by ext ℓ p; exact app_congr_mach e₂.fout_comp _ p.1.2

/-- Parallel tensor product of two machines. -/
@[expose] def prod {A B C D : IntSheaf.{u}} (M₁ : Machine A B) (M₂ : Machine C D) :
    Machine (A ⊗ C) (B ⊗ D) where
  apex := M₁.apex ⊗ M₂.apex
  fin := M₁.fin ⊗ₘ M₂.fin
  fout := M₁.fout ⊗ₘ M₂.fout

@[simp] lemma prod_apex {A B C D : IntSheaf.{u}} (M₁ : Machine A B) (M₂ : Machine C D) :
    (M₁.prod M₂).apex = (M₁.apex ⊗ M₂.apex) := by rfl
@[simp] lemma prod_fin {A B C D : IntSheaf.{u}} (M₁ : Machine A B) (M₂ : Machine C D) :
    (M₁.prod M₂).fin = (M₁.fin ⊗ₘ M₂.fin) := by rfl
@[simp] lemma prod_fout {A B C D : IntSheaf.{u}} (M₁ : Machine A B) (M₂ : Machine C D) :
    (M₁.prod M₂).fout = (M₁.fout ⊗ₘ M₂.fout) := by rfl

/-- Congruence of parallel tensor product under span isomorphisms. -/
def prodCongrIso {A B C D : IntSheaf.{u}}
    {M₁ M₁' : Machine A B} {M₂ M₂' : Machine C D}
    (e₁ : Machine.Iso M₁ M₁') (e₂ : Machine.Iso M₂ M₂') :
    Machine.Iso (M₁.prod M₂) (M₁'.prod M₂') where
  iso := tensorIso e₁.iso e₂.iso
  fin_comp := by
    apply IntSheaf.hom_ext
    intro ℓ
    apply ConcreteCategory.hom_ext
    intro p
    exact _root_.Prod.ext (app_congr_mach e₁.fin_comp _ p.1) (app_congr_mach e₂.fin_comp _ p.2)
  fout_comp := by
    apply IntSheaf.hom_ext
    intro ℓ
    apply ConcreteCategory.hom_ext
    intro p
    exact _root_.Prod.ext (app_congr_mach e₁.fout_comp _ p.1) (app_congr_mach e₂.fout_comp _ p.2)

/-- Indexed product of a family of machines over an arbitrary index type $\iota$. -/
@[expose] def pi {ι : Type u} {A B : ι → IntSheaf.{u}} (M : ∀ i : ι, Machine (A i) (B i)) :
    Machine (IntSheaf.piSheaf A) (IntSheaf.piSheaf B) where
  apex := IntSheaf.piSheaf (fun i ↦ (M i).apex)
  fin := IntSheaf.homMk
    { app := fun x ↦ ↾fun p i ↦ (M i).fin.hom.app x (p i)
      naturality := fun {x y} u ↦ by
        ext p; funext i
        exact ConcreteCategory.congr_hom ((M i).fin.hom.naturality u) (p i) }
  fout := IntSheaf.homMk
    { app := fun x ↦ ↾fun p i ↦ (M i).fout.hom.app x (p i)
      naturality := fun {x y} u ↦ by
        ext p; funext i
        exact ConcreteCategory.congr_hom ((M i).fout.hom.naturality u) (p i) }

@[simp] lemma pi_apex {ι : Type u} {A B : ι → IntSheaf.{u}} (M : ∀ i : ι, Machine (A i) (B i)) :
    (Machine.pi M).apex = IntSheaf.piSheaf (fun i ↦ (M i).apex) := by rfl
@[simp] lemma pi_fin_app {ι : Type u} {A B : ι → IntSheaf.{u}} (M : ∀ i : ι, Machine (A i) (B i))
    (x : IntervalCatᵒᵖ) (p : ∀ i : ι, (M i).apex.obj.obj x) (i : ι) :
    ((Machine.pi M).fin.hom.app x p) i = (M i).fin.hom.app x (p i) := by rfl
@[simp] lemma pi_fout_app {ι : Type u} {A B : ι → IntSheaf.{u}} (M : ∀ i : ι, Machine (A i) (B i))
    (x : IntervalCatᵒᵖ) (p : ∀ i : ι, (M i).apex.obj.obj x) (i : ι) :
    ((Machine.pi M).fout.hom.app x p) i = (M i).fout.hom.app x (p i) := by rfl

/-- Feedback trace of an $(A \otimes C, B \otimes C)$-machine via equalizer on the feedback wire
$C$. -/
@[expose] def trace {A B C : IntSheaf.{u}} (M : Machine (A ⊗ C) (B ⊗ C)) : Machine A B where
  apex := IntSheaf.equalizerSheaf (M.fin ≫ snd A C) (M.fout ≫ snd B C)
  fin := IntSheaf.equalizerSheafIncl (M.fin ≫ snd A C) (M.fout ≫ snd B C) ≫ M.fin ≫ fst A C
  fout := IntSheaf.equalizerSheafIncl (M.fin ≫ snd A C) (M.fout ≫ snd B C) ≫ M.fout ≫ fst B C

@[simp] lemma trace_apex {A B C : IntSheaf.{u}} (M : Machine (A ⊗ C) (B ⊗ C)) :
    M.trace.apex = IntSheaf.equalizerSheaf (M.fin ≫ snd A C) (M.fout ≫ snd B C) := by rfl
@[simp] lemma trace_fin {A B C : IntSheaf.{u}} (M : Machine (A ⊗ C) (B ⊗ C)) :
    M.trace.fin =
      IntSheaf.equalizerSheafIncl (M.fin ≫ snd A C) (M.fout ≫ snd B C) ≫ M.fin ≫ fst A C := by rfl
@[simp] lemma trace_fout {A B C : IntSheaf.{u}} (M : Machine (A ⊗ C) (B ⊗ C)) :
    M.trace.fout =
      IntSheaf.equalizerSheafIncl (M.fin ≫ snd A C) (M.fout ≫ snd B C) ≫ M.fout ≫ fst B C := by rfl

/-- Congruence of feedback trace under span isomorphisms. -/
def traceCongrIso {A B C : IntSheaf.{u}} {M M' : Machine (A ⊗ C) (B ⊗ C)}
    (e : Machine.Iso M M') : Machine.Iso M.trace M'.trace where
  iso := IntSheaf.isoMk
    { hom :=
        { app := fun x ↦ ↾fun d ↦
            ⟨e.iso.hom.hom.app x d.1, by
              have h1 : e.iso.hom ≫ M'.fin ≫ snd A C = M.fin ≫ snd A C := by simp
              have h2 : e.iso.hom ≫ M'.fout ≫ snd B C = M.fout ≫ snd B C := by simp
              exact (app_congr_mach h1 x d.1).trans (d.2.trans (app_congr_mach h2 x d.1).symm)⟩
          naturality := fun {x y} u ↦ by
            ext d
            apply Subtype.ext
            exact ConcreteCategory.congr_hom (e.iso.hom.hom.naturality u) d.1 }
      inv :=
        { app := fun x ↦ ↾fun d ↦
            ⟨e.iso.inv.hom.app x d.1, by
              have h1 : e.iso.inv ≫ M.fin ≫ snd A C = M'.fin ≫ snd A C := by
                rw [← Category.assoc, e.inv_fin_comp]
              have h2 : e.iso.inv ≫ M.fout ≫ snd B C = M'.fout ≫ snd B C := by
                rw [← Category.assoc, e.inv_fout_comp]
              exact (app_congr_mach h1 x d.1).trans (d.2.trans (app_congr_mach h2 x d.1).symm)⟩
          naturality := fun {x y} u ↦ by
            ext d
            apply Subtype.ext
            exact ConcreteCategory.congr_hom (e.iso.inv.hom.naturality u) d.1 }
      hom_inv_id := by
        ext _ d; apply Subtype.ext; exact app_congr_mach e.iso.hom_inv_id _ d.1
      inv_hom_id := by
        ext _ d; apply Subtype.ext; exact app_congr_mach e.iso.inv_hom_id _ d.1 }
  fin_comp := by
    ext ℓ d
    have h1 : e.iso.hom ≫ M'.fin ≫ fst A C = M.fin ≫ fst A C := by simp
    exact app_congr_mach h1 _ d.1
  fout_comp := by
    ext ℓ d
    have h2 : e.iso.hom ≫ M'.fout ≫ fst B C = M.fout ≫ fst B C := by simp
    exact app_congr_mach h2 _ d.1

/-- Views a $(C, C)$-machine as a $(\mathbf{1} \otimes C, \mathbf{1} \otimes C)$-machine via
inverse left unitors so that `Machine.trace` closes the entire $C$ wire. -/
@[expose] def unitLeft {C : IntSheaf.{u}} (M : Machine C C) :
    Machine (𝟙_ IntSheaf.{u} ⊗ C) (𝟙_ IntSheaf.{u} ⊗ C) where
  apex := M.apex
  fin := M.fin ≫ (λ_ C).inv
  fout := M.fout ≫ (λ_ C).inv

@[simp] lemma unitLeft_apex {C : IntSheaf.{u}} (M : Machine C C) :
    M.unitLeft.apex = M.apex := by rfl
@[simp] lemma unitLeft_fin {C : IntSheaf.{u}} (M : Machine C C) :
    M.unitLeft.fin = M.fin ≫ (λ_ C).inv := by rfl
@[simp] lemma unitLeft_fout {C : IntSheaf.{u}} (M : Machine C C) :
    M.unitLeft.fout = M.fout ≫ (λ_ C).inv := by rfl

/-- Closed-loop trace $\mathrm{Tr}^C(M) : (\mathbf{1}, \mathbf{1})$ of an endomachine
$M : \mathrm{Machine}\,C\,C$, whose state sheaf is the equalizer $\{d \in M.\mathrm{apex} \mid
f^{\mathrm{in}}(d) = f^{\mathrm{out}}(d)\}$ with terminal input and output projections. -/
@[expose] def loopTrace {C : IntSheaf.{u}} (M : Machine C C) :
    Machine (𝟙_ IntSheaf.{u}) (𝟙_ IntSheaf.{u}) where
  apex := IntSheaf.equalizerSheaf M.fin M.fout
  fin := toUnit (IntSheaf.equalizerSheaf M.fin M.fout)
  fout := toUnit (IntSheaf.equalizerSheaf M.fin M.fout)

@[simp] lemma loopTrace_apex {C : IntSheaf.{u}} (M : Machine C C) :
    M.loopTrace.apex = IntSheaf.equalizerSheaf M.fin M.fout := by rfl
@[simp] lemma loopTrace_fin {C : IntSheaf.{u}} (M : Machine C C) :
    M.loopTrace.fin = toUnit (IntSheaf.equalizerSheaf M.fin M.fout) := by rfl
@[simp] lemma loopTrace_fout {C : IntSheaf.{u}} (M : Machine C C) :
    M.loopTrace.fout = toUnit (IntSheaf.equalizerSheaf M.fin M.fout) := by rfl

/-- Explicit span isomorphism between the direct closed-loop trace `M.loopTrace` and the general
feedback trace `M.unitLeft.trace` on `𝟙_ IntSheaf ⊗ C`. -/
def loopTraceIsoTrace {C : IntSheaf.{u}} (M : Machine C C) :
    Machine.Iso M.loopTrace M.unitLeft.trace where
  iso := IntSheaf.isoMk
    { hom :=
        { app := fun _ ↦ ↾fun d ↦ ⟨d.1, d.2⟩
          naturality := fun {_ _} _ ↦ by ext d; rfl }
      inv :=
        { app := fun _ ↦ ↾fun d ↦ ⟨d.1, d.2⟩
          naturality := fun {_ _} _ ↦ by ext d; rfl }
      hom_inv_id := by ext _ _; rfl
      inv_hom_id := by ext _ _; rfl }
  fin_comp := by ext ℓ d; rfl
  fout_comp := by ext ℓ d; rfl

end Machine

/-- The category $\mathsf{Mach}$, whose objects are $\mathsf{Int}$-sheaves and whose morphisms are
span-isomorphism classes of machines. -/
structure MachCat : Type (u + 1) where
  /-- The underlying $\mathsf{Int}$-sheaf object. -/
  sheaf : IntSheaf.{u}

/-- Category structure on `MachCat` induced by pullback composition of machines. -/
instance MachCat.instCategory : Category MachCat.{u} where
  Hom A B := Quotient (Machine.instSetoid A.sheaf B.sheaf)
  id A := Quotient.mk _ (Machine.id A.sheaf)
  comp := Quotient.map₂ Machine.comp fun _ _ ⟨e₁⟩ _ _ ⟨e₂⟩ ↦ ⟨Machine.compCongrIso e₁ e₂⟩
  id_comp f := Quotient.inductionOn f fun M ↦ Quotient.sound ⟨Machine.idCompIso M⟩
  comp_id f := Quotient.inductionOn f fun M ↦ Quotient.sound ⟨Machine.compIdIso M⟩
  assoc f g h := Quotient.inductionOn₃ f g h fun M₁ M₂ M₃ ↦
    Quotient.sound ⟨Machine.assocIso M₁ M₂ M₃⟩

end Machines

end Papers.arxiv_2005_04715
