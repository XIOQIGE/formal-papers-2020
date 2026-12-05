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

public import Mathlib.Topology.Category.TopCat.Adjunctions
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Papers.arxiv_2005_04715.Causality

import Mathlib.Basic.Real.Basic
import Mathlib.Topology.ContinuousOn

/-!
# Continuous Streams, Codiscrete Topology, and Raw Function Streams

This module formalizes interval gluing helpers, continuous streams $\mathsf{Cont}_A$, and
codiscrete / raw streams $\mathsf{Cont}_{\hat{S}} \cong \mathsf{Raw}_S$ from Section 3 and
Appendix A.1 of G. Zardini, D. I. Spivak, A. Censi, and E. Frazzoli, *A Compositional
Sheaf-Theoretic Framework for Event-Based Systems (Extended Version)* (`arXiv:2005.04715v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2005_04715.intervalLeftProj`, `Papers.arxiv_2005_04715.intervalRightProj`,
  `Papers.arxiv_2005_04715.intervalGlueFun`: interval gluing primitives on `[0, ℓ + ℓ']` reused
  across stream sheaves.
* `Papers.arxiv_2005_04715.contPresheaf`, `Papers.arxiv_2005_04715.instIsIntSheafContPresheaf`,
  `Papers.arxiv_2005_04715.contSheaf`, `Papers.arxiv_2005_04715.contMap`,
  `Papers.arxiv_2005_04715.contFunctor`, `Papers.arxiv_2005_04715.contProdIso`,
  `Papers.arxiv_2005_04715.contPiIso`,
  `Papers.arxiv_2005_04715.not_isInertial_id_contSheaf_real`,
  `Papers.arxiv_2005_04715.naiveAdvanceMachine_not_isInertial_contSheaf_real`: the
  continuous-stream $\mathsf{Int}$-sheaf $\mathsf{Cont}_A$, functor
  $\mathsf{Cont} : \mathsf{Top} \to \widetilde{\mathsf{Int}}$, product isomorphisms, and
  non-inertiality of `Machine.id` and `naiveAdvanceMachine` on `contSheaf ℝ`.
* `Papers.arxiv_2005_04715.rawPresheaf`, `Papers.arxiv_2005_04715.instIsIntSheafRawPresheaf`,
  `Papers.arxiv_2005_04715.rawStreamSheaf`,
  `Papers.arxiv_2005_04715.contTrivialIsoRawStream`,
  `Papers.arxiv_2005_04715.codiscreteContinuousEquiv`,
  `Papers.arxiv_2005_04715.intervalCodiscreteEquiv`: codiscrete topological spaces via
  `TopCat.trivial` and `TopCat.adj₂`, raw function streams, and the isomorphism
  $\mathsf{Cont}_{\hat{S}} \cong \mathsf{Raw}_S$.

## Source correspondence

* Section 3, Definition  (`chapters/30_event.tex` lines 116–121):
  `contPresheaf`, `instIsIntSheafContPresheaf`, `contSheaf`, `contMap`, `contFunctor`,
  `contProdIso`, `contPiIso`, `not_isInertial_id_contSheaf_real`,
  `naiveAdvanceMachine_not_isInertial_contSheaf_real`.
* Section 3, Example (Codiscrete topology) and Appendix A.1 Definitions (`chapters/30_event.tex`
  lines 135–145; `chapters/60_appendix.tex` lines 359–377): `rawPresheaf`,
  `instIsIntSheafRawPresheaf`, `rawStreamSheaf`, `contTrivialIsoRawStream`,
  `codiscreteContinuousEquiv`, `intervalCodiscreteEquiv`.

## Formalization Notes

None (see `Causality.lean` for $\mathrm{Del}^A_\varepsilon$ delay orientation).
-/

public section

noncomputable section

open scoped NNReal Topology

namespace Papers.arxiv_2005_04715

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory Opposite

/-! ### 1. Interval Gluing Helpers -/

section IntervalGluing

universe u

private lemma intervalIncl_rightEnd (ℓ : ℝ≥0)
    (h : IntervalHom.phase (IntervalHom.rightEnd ℓ) + (IntervalCat.mk 0).length ≤
      (IntervalCat.mk ℓ).length) :
    intervalIncl (IntervalHom.phase (IntervalHom.rightEnd ℓ)) h (intervalZero 0) =
      intervalEnd ℓ := by
  ext; simp

private lemma intervalIncl_leftEnd (ℓ' : ℝ≥0)
    (h : IntervalHom.phase (IntervalHom.leftEnd ℓ') + (IntervalCat.mk 0).length ≤
      (IntervalCat.mk ℓ').length) :
    intervalIncl (IntervalHom.phase (IntervalHom.leftEnd ℓ')) h (intervalZero 0) =
      intervalZero ℓ' := by
  ext; simp

/-- Every element of the degenerate zero-length interval `IntervalSubtype 0` equals
`intervalZero 0`. -/
lemma intervalZero_eq_zero {t : IntervalSubtype 0} : t = intervalZero 0 := by
  ext
  exact le_antisymm t.2.2 t.2.1

/-- Endpoint criterion for presheaf section compatibility when sections are uniquely determined by
evaluation on `IntervalSubtype ℓ`. -/
lemma interval_compatible_iff {P : IntPresheaf.{u}} {α : Type*}
    (eval : ∀ {ℓ : ℝ≥0}, P.obj (op (IntervalCat.mk ℓ)) → IntervalSubtype ℓ → α)
    (hext0 : ∀ {p q : P.obj (op (IntervalCat.mk 0))},
      eval p (intervalZero 0) = eval q (intervalZero 0) → p = q)
    (hres : ∀ {ℓ ℓ' : ℝ≥0} (f : IntervalCat.mk ℓ' ⟶ IntervalCat.mk ℓ)
      (p : P.obj (op (IntervalCat.mk ℓ))) (t : IntervalSubtype ℓ'),
      eval (P.map f.op p) t = eval p (intervalIncl (IntervalHom.phase f) (IntervalHom.le f) t))
    {ℓ ℓ' : ℝ≥0} (p : P.obj (op (IntervalCat.mk ℓ))) (p' : P.obj (op (IntervalCat.mk ℓ'))) :
    P.Compatible p p' ↔ eval p (intervalEnd ℓ) = eval p' (intervalZero ℓ') := by
  rw [IntPresheaf.compatible_def]
  refine ⟨fun h ↦ ?_, fun h ↦ hext0 ?_⟩
  · have h0 := congrArg (fun q ↦ eval q (intervalZero 0)) h
    simpa only [hres, intervalIncl_rightEnd, intervalIncl_leftEnd] using h0
  · simpa only [hres, intervalIncl_rightEnd, intervalIncl_leftEnd] using h

/-- Clamping projection `[0, ℓ + ℓ'] → [0, ℓ]`, `t ↦ min t ℓ`. -/
@[expose] def intervalLeftProj (ℓ ℓ' : ℝ≥0) (t : IntervalSubtype (ℓ + ℓ')) :
    IntervalSubtype ℓ :=
  ⟨min t.1 (ℓ : ℝ), le_min t.2.1 ℓ.coe_nonneg, min_le_right t.1 (ℓ : ℝ)⟩

@[simp]
lemma intervalLeftProj_val (ℓ ℓ' : ℝ≥0) (t : IntervalSubtype (ℓ + ℓ')) :
    (intervalLeftProj ℓ ℓ' t : ℝ) = min t.1 (ℓ : ℝ) := by rfl

/-- Shifted clamping projection `[0, ℓ + ℓ'] → [0, ℓ']`, `t ↦ max (t - ℓ) 0`. -/
@[expose] def intervalRightProj (ℓ ℓ' : ℝ≥0) (t : IntervalSubtype (ℓ + ℓ')) :
    IntervalSubtype ℓ' :=
  ⟨max (t.1 - (ℓ : ℝ)) 0, le_max_right _ _,
    max_le (sub_le_iff_le_add'.mpr (by have := t.2.2; push_cast at this; linarith))
      ℓ'.coe_nonneg⟩

@[simp]
lemma intervalRightProj_val (ℓ ℓ' : ℝ≥0) (t : IntervalSubtype (ℓ + ℓ')) :
    (intervalRightProj ℓ ℓ' t : ℝ) = max (t.1 - (ℓ : ℝ)) 0 := by rfl

lemma lipschitzWith_intervalLeftProj (ℓ ℓ' : ℝ≥0) :
    LipschitzWith 1 (intervalLeftProj ℓ ℓ') :=
  ((LipschitzWith.subtype_val (IntervalSet (ℓ + ℓ'))).min_const (ℓ : ℝ)).subtype_mk _

lemma lipschitzWith_intervalRightProj (ℓ ℓ' : ℝ≥0) :
    LipschitzWith 1 (intervalRightProj ℓ ℓ') := by
  have hsub : LipschitzWith 1 (fun t : IntervalSubtype (ℓ + ℓ') ↦ t.1 - (ℓ : ℝ)) := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun s t ↦ ?_
    simp only [Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    have heq : s.1 - (ℓ : ℝ) - (t.1 - (ℓ : ℝ)) = s.1 - t.1 := by ring
    rw [heq]
  exact (hsub.max_const 0).subtype_mk _

lemma continuous_intervalLeftProj (ℓ ℓ' : ℝ≥0) :
    Continuous (intervalLeftProj ℓ ℓ') :=
  (lipschitzWith_intervalLeftProj ℓ ℓ').continuous

lemma continuous_intervalRightProj (ℓ ℓ' : ℝ≥0) :
    Continuous (intervalRightProj ℓ ℓ') :=
  (lipschitzWith_intervalRightProj ℓ ℓ').continuous

lemma intervalLeftProj_leftIncl {ℓ ℓ' : ℝ≥0} (t : IntervalSubtype ℓ) :
    intervalLeftProj ℓ ℓ' (intervalIncl (ℓ := ℓ + ℓ') 0 (by simp) t) = t := by
  ext
  simp only [intervalLeftProj, intervalIncl_val, NNReal.coe_zero, zero_add]
  exact min_eq_left t.2.2

lemma intervalRightProj_rightIncl {ℓ ℓ' : ℝ≥0} (t : IntervalSubtype ℓ') :
    intervalRightProj ℓ ℓ' (intervalIncl (ℓ := ℓ + ℓ') ℓ (by simp) t) = t := by
  ext
  simp only [intervalRightProj, intervalIncl_val, add_sub_cancel_left]
  exact max_eq_left t.2.1

lemma intervalLeftProj_of_ge {ℓ ℓ' : ℝ≥0} {t : IntervalSubtype (ℓ + ℓ')}
    (ht : (ℓ : ℝ) ≤ t.1) : intervalLeftProj ℓ ℓ' t = intervalEnd ℓ := by
  ext
  exact min_eq_right ht

lemma intervalRightProj_of_le {ℓ ℓ' : ℝ≥0} {t : IntervalSubtype (ℓ + ℓ')}
    (ht : t.1 ≤ (ℓ : ℝ)) : intervalRightProj ℓ ℓ' t = intervalZero ℓ' := by
  ext
  exact max_eq_right (sub_nonpos.mpr ht)

/-- Piecewise glued function on `[0, ℓ + ℓ']` formed from `p : [0, ℓ] → α` and
`p' : [0, ℓ'] → α`. -/
@[expose] def intervalGlueFun {α : Type u} {ℓ ℓ' : ℝ≥0}
    (p : IntervalSubtype ℓ → α) (p' : IntervalSubtype ℓ' → α)
    (t : IntervalSubtype (ℓ + ℓ')) : α :=
  if t.1 ≤ (ℓ : ℝ) then p (intervalLeftProj ℓ ℓ' t) else p' (intervalRightProj ℓ ℓ' t)

lemma intervalGlueFun_of_le {α : Type u} {ℓ ℓ' : ℝ≥0}
    {p : IntervalSubtype ℓ → α} {p' : IntervalSubtype ℓ' → α}
    {t : IntervalSubtype (ℓ + ℓ')} (ht : t.1 ≤ (ℓ : ℝ)) :
    intervalGlueFun p p' t = p (intervalLeftProj ℓ ℓ' t) :=
  ite_eq_left_iff.mpr fun hnot ↦ (hnot ht).elim

lemma intervalGlueFun_of_ge {α : Type u} {ℓ ℓ' : ℝ≥0}
    {p : IntervalSubtype ℓ → α} {p' : IntervalSubtype ℓ' → α}
    (hcompat : p (intervalEnd ℓ) = p' (intervalZero ℓ'))
    {t : IntervalSubtype (ℓ + ℓ')} (ht : (ℓ : ℝ) ≤ t.1) :
    intervalGlueFun p p' t = p' (intervalRightProj ℓ ℓ' t) := by
  dsimp only [intervalGlueFun]
  split_ifs with hle
  · rw [intervalLeftProj_of_ge ht, intervalRightProj_of_le hle, hcompat]
  · rfl

lemma intervalGlueFun_leftIncl {α : Type u} {ℓ ℓ' : ℝ≥0}
    (p : IntervalSubtype ℓ → α) (p' : IntervalSubtype ℓ' → α) (t : IntervalSubtype ℓ) :
    intervalGlueFun p p' (intervalIncl (ℓ := ℓ + ℓ') 0 (by simp) t) = p t := by
  have hle : (intervalIncl (ℓ := ℓ + ℓ') 0 (by simp) t : ℝ) ≤ (ℓ : ℝ) := by
    simp only [intervalIncl_val, NNReal.coe_zero, zero_add]
    exact t.2.2
  rw [intervalGlueFun_of_le hle, intervalLeftProj_leftIncl]

lemma intervalGlueFun_rightIncl {α : Type u} {ℓ ℓ' : ℝ≥0}
    (p : IntervalSubtype ℓ → α) (p' : IntervalSubtype ℓ' → α)
    (hcompat : p (intervalEnd ℓ) = p' (intervalZero ℓ')) (t : IntervalSubtype ℓ') :
    intervalGlueFun p p' (intervalIncl (ℓ := ℓ + ℓ') ℓ (by simp) t) = p' t := by
  have hge : (ℓ : ℝ) ≤ (intervalIncl (ℓ := ℓ + ℓ') ℓ (by simp) t : ℝ) := by
    simp only [intervalIncl_val]
    linarith [t.2.1]
  rw [intervalGlueFun_of_ge hcompat hge, intervalRightProj_rightIncl]

lemma intervalGlueFun_unique {α : Type u} {ℓ ℓ' : ℝ≥0}
    (p : IntervalSubtype ℓ → α) (p' : IntervalSubtype ℓ' → α)
    (q : IntervalSubtype (ℓ + ℓ') → α)
    (hl : ∀ t : IntervalSubtype ℓ, q (intervalIncl (ℓ := ℓ + ℓ') 0 (by simp) t) = p t)
    (hr : ∀ t : IntervalSubtype ℓ', q (intervalIncl (ℓ := ℓ + ℓ') ℓ (by simp) t) = p' t) :
    q = intervalGlueFun p p' := by
  funext t
  by_cases hle : t.1 ≤ (ℓ : ℝ)
  · let t₁ : IntervalSubtype ℓ := ⟨t.1, t.2.1, hle⟩
    have hinc : intervalIncl (ℓ := ℓ + ℓ') 0 (by simp) t₁ = t := by ext; simp [t₁]
    have hpr : intervalLeftProj ℓ ℓ' t = t₁ := by ext; simp [t₁, intervalLeftProj, hle]
    rw [intervalGlueFun_of_le hle, hpr, ← hl t₁, hinc]
  · have hgt : (ℓ : ℝ) < t.1 := lt_of_not_ge hle
    let t₂ : IntervalSubtype ℓ' :=
      ⟨t.1 - (ℓ : ℝ), sub_nonneg.mpr hgt.le,
        sub_le_iff_le_add'.mpr (by have := t.2.2; push_cast at this; linarith)⟩
    have hinc : intervalIncl (ℓ := ℓ + ℓ') ℓ (by simp) t₂ = t := by ext; simp [t₂]
    have hpr : intervalRightProj ℓ ℓ' t = t₂ := by
      ext; simp [t₂, intervalRightProj, sub_nonneg.mpr hgt.le]
    have hcompat_vac : intervalGlueFun p p' t = p' (intervalRightProj ℓ ℓ' t) := by
      dsimp only [intervalGlueFun]
      exact ite_eq_right_iff.mpr fun h ↦ (hle h).elim
    rw [hcompat_vac, hpr, ← hr t₂, hinc]

lemma continuous_intervalGlueFun {α : Type u} [TopologicalSpace α] {ℓ ℓ' : ℝ≥0}
    {p : IntervalSubtype ℓ → α} {p' : IntervalSubtype ℓ' → α}
    (hp : Continuous p) (hp' : Continuous p')
    (hcompat : p (intervalEnd ℓ) = p' (intervalZero ℓ')) :
    Continuous (intervalGlueFun p p') := by
  let S₁ : Set (IntervalSubtype (ℓ + ℓ')) := { t | t.1 ≤ (ℓ : ℝ) }
  let S₂ : Set (IntervalSubtype (ℓ + ℓ')) := { t | (ℓ : ℝ) ≤ t.1 }
  have hS₁ : ContinuousOn (intervalGlueFun p p') S₁ :=
    (hp.comp (continuous_intervalLeftProj ℓ ℓ')).continuousOn.congr
      (fun _ ht ↦ intervalGlueFun_of_le ht)
  have hS₂ : ContinuousOn (intervalGlueFun p p') S₂ :=
    (hp'.comp (continuous_intervalRightProj ℓ ℓ')).continuousOn.congr
      (fun _ ht ↦ intervalGlueFun_of_ge hcompat ht)
  have huniv : S₁ ∪ S₂ = Set.univ :=
    Set.eq_univ_of_forall fun t ↦ le_total t.1 (ℓ : ℝ)
  exact continuousOn_univ.mp
    (huniv ▸ hS₁.union_of_isClosed hS₂
      (isClosed_Iic.preimage continuous_subtype_val)
      (isClosed_Ici.preimage continuous_subtype_val))

end IntervalGluing

/-! ### 2. Continuous Streams (`Cont_A`) -/

section ContinuousStreams

universe u

/-- The continuous-stream presheaf `contPresheaf A`, assigning
`C(IntervalSubtype ℓ, A)` to duration `ℓ` and restricting along `Ph_a`. -/
@[expose] def contPresheaf (A : Type u) [TopologicalSpace A] : IntPresheaf.{u} where
  obj x := C(IntervalSubtype x.unop.length, A)
  map {x y} f :=
    ↾fun s ↦ s.comp ⟨intervalIncl (IntervalHom.phase f.unop) (IntervalHom.le f.unop),
      continuous_intervalIncl (IntervalHom.phase f.unop) (IntervalHom.le f.unop)⟩
  map_id x := by
    ext (s : C(IntervalSubtype x.unop.length, A)) t
    exact congrArg (⇑s) (Subtype.ext (by
      dsimp only [ContinuousMap.coe_mk]
      rw [intervalIncl_val, unop_id, IntervalHom.id_phase_cat, NNReal.coe_zero, zero_add]))
  map_comp f g := ConcreteCategory.hom_ext _ _ fun s ↦ ContinuousMap.ext fun t ↦
    congrArg s (intervalIncl_comp (IntervalHom.phase f.unop) (IntervalHom.le f.unop)
      (IntervalHom.phase g.unop) (IntervalHom.le g.unop) t).symm

lemma contPresheaf_obj (A : Type u) [TopologicalSpace A] (x : IntervalCatᵒᵖ) :
    (contPresheaf A).obj x = C(IntervalSubtype x.unop.length, A) := by rfl

@[simp]
lemma contPresheaf_map (A : Type u) [TopologicalSpace A] {x y : IntervalCatᵒᵖ}
    (f : x ⟶ y) (s : C(IntervalSubtype x.unop.length, A)) :
    (contPresheaf A).map f s =
      s.comp ⟨intervalIncl (IntervalHom.phase f.unop) (IntervalHom.le f.unop),
        continuous_intervalIncl (IntervalHom.phase f.unop) (IntervalHom.le f.unop)⟩ := by rfl

lemma contPresheaf_map_apply (A : Type u) [TopologicalSpace A] {x y : IntervalCatᵒᵖ}
    (f : x ⟶ y) (s : C(IntervalSubtype x.unop.length, A))
    (t : IntervalSubtype y.unop.length) :
    (DFunLike.coe (F := C(IntervalSubtype y.unop.length, A))
      ((contPresheaf A).map f s)) t =
      s (intervalIncl (IntervalHom.phase f.unop) (IntervalHom.le f.unop) t) := by rfl

@[simp]
lemma contPresheaf_compatible_iff (A : Type u) [TopologicalSpace A] {ℓ ℓ' : ℝ≥0}
    (p : C(IntervalSubtype ℓ, A)) (p' : C(IntervalSubtype ℓ', A)) :
    (contPresheaf A).Compatible p p' ↔ p (intervalEnd ℓ) = p' (intervalZero ℓ') :=
  interval_compatible_iff (P := contPresheaf A)
    (fun {ℓ₀} s t ↦ let s' : C(IntervalSubtype ℓ₀, A) := s; s' t)
    (fun h ↦ ContinuousMap.ext fun t ↦ by rw [intervalZero_eq_zero (t := t)]; exact h)
    (fun _ _ _ ↦ rfl) p p'

/-- Continuous streams on `[0, ℓ]` and `[0, ℓ']` agreeing at `ℓ` and `0` glue uniquely to a
continuous stream on `[0, ℓ + ℓ']`. -/
instance instIsIntSheafContPresheaf (A : Type u) [TopologicalSpace A] :
    IsIntSheaf (contPresheaf A) where
  existsUnique_glue {ℓ ℓ' p p'} hcompat := by
    let p₀ : C(IntervalSubtype ℓ, A) := p
    let p₀' : C(IntervalSubtype ℓ', A) := p'
    have hc : p₀ (intervalEnd ℓ) = p₀' (intervalZero ℓ') :=
      (contPresheaf_compatible_iff A p₀ p₀').mp hcompat
    refine ⟨⟨intervalGlueFun p₀ p₀', continuous_intervalGlueFun p₀.2 p₀'.2 hc⟩,
      ⟨ContinuousMap.ext (intervalGlueFun_leftIncl p₀ p₀'),
        ContinuousMap.ext (intervalGlueFun_rightIncl p₀ p₀' hc)⟩,
      fun q ⟨hql, hqr⟩ ↦ by
        let q₀ : C(IntervalSubtype (ℓ + ℓ'), A) := q
        exact ContinuousMap.ext fun t ↦ congrFun (intervalGlueFun_unique p₀ p₀' (⇑q₀)
          (fun s ↦ congrArg (fun f : C(IntervalSubtype ℓ, A) ↦ f s) hql)
          (fun s ↦ congrArg (fun f : C(IntervalSubtype ℓ', A) ↦ f s) hqr)) t⟩

/-- The $\mathsf{Int}$-sheaf $\mathsf{Cont}_A$ of continuous streams of type `A`. -/
@[expose] def contSheaf (A : Type u) [TopologicalSpace A] : IntSheaf.{u} :=
  IntSheaf.mk (contPresheaf A)

lemma contSheaf_def (A : Type u) [TopologicalSpace A] :
    contSheaf A = IntSheaf.mk (contPresheaf A) := by rfl

lemma contSheaf_obj (A : Type u) [TopologicalSpace A] :
    (contSheaf A).obj = contPresheaf A := by rfl

@[simp]
lemma contSheaf_obj_obj (A : Type u) [TopologicalSpace A] (x : IntervalCatᵒᵖ) :
    (contSheaf A).obj.obj x = C(IntervalSubtype x.unop.length, A) := by rfl

/-- Postcomposition morphism $\mathsf{Cont}_f : \mathsf{Cont}_A \to \mathsf{Cont}_B$ induced by a
continuous map `f : C(A, B)`. -/
def contMap {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) :
    contSheaf A ⟶ contSheaf B :=
  IntSheaf.homMk
    { app := fun x ↦ TypeCat.ofHom (X := (contSheaf A).obj.obj x)
        (Y := (contSheaf B).obj.obj x) fun (s : C(IntervalSubtype x.unop.length, A)) ↦ f.comp s
      naturality := fun _ _ _ ↦ by
        ext (s : C(IntervalSubtype _, A))
        exact ContinuousMap.ext fun _ ↦ rfl }

lemma contMap_def {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) :
    contMap f =
      IntSheaf.homMk
        { app := fun x ↦ TypeCat.ofHom (X := (contSheaf A).obj.obj x)
            (Y := (contSheaf B).obj.obj x)
            fun (s : C(IntervalSubtype x.unop.length, A)) ↦ f.comp s
          naturality := fun _ _ _ ↦ by
            ext (s : C(IntervalSubtype _, A))
            exact ContinuousMap.ext fun _ ↦ rfl } := by rfl

@[simp]
lemma contMap_app {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (x : IntervalCatᵒᵖ) (s : C(IntervalSubtype x.unop.length, A)) :
    (contMap f).hom.app x s = f.comp s := by rfl

lemma contMap_app_apply {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (x : IntervalCatᵒᵖ) (s : C(IntervalSubtype x.unop.length, A))
    (t : IntervalSubtype x.unop.length) :
    (DFunLike.coe (F := C(IntervalSubtype x.unop.length, B))
      ((contMap f).hom.app x s)) t = f (s t) := by rfl

@[simp]
lemma contMap_id (A : Type u) [TopologicalSpace A] :
    contMap (ContinuousMap.id A) = 𝟙 (contSheaf A) := by
  apply IntSheaf.hom_ext; intro ℓ
  ext (s : C(IntervalSubtype ℓ, A))
  exact ContinuousMap.ext fun _ ↦ rfl

lemma contMap_comp {A B C : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (f : C(A, B)) (g : C(B, C)) :
    contMap (g.comp f) = contMap f ≫ contMap g := by
  apply IntSheaf.hom_ext; intro ℓ
  ext (s : C(IntervalSubtype ℓ, A))
  exact ContinuousMap.ext fun _ ↦ rfl

/-- The functor $\mathsf{Cont} : \mathsf{Top} \to \widetilde{\mathsf{Int}}$ assigning
`contSheaf X` to each topological space `X`. -/
@[expose] def contFunctor : TopCat.{u} ⥤ IntSheaf.{u} where
  obj X := contSheaf X
  map f := contMap f.hom
  map_id _ := contMap_id _
  map_comp f g := contMap_comp f.hom g.hom

lemma contFunctor_def :
    contFunctor.{u} =
      { obj := fun X ↦ contSheaf X
        map := fun f ↦ contMap f.hom
        map_id := fun _ ↦ contMap_id _
        map_comp := fun f g ↦ contMap_comp f.hom g.hom } := by rfl

@[simp]
lemma contFunctor_obj (X : TopCat.{u}) : contFunctor.obj X = contSheaf X := by rfl

@[simp]
lemma contFunctor_map {X Y : TopCat.{u}} (f : X ⟶ Y) :
    contFunctor.map f = contMap f.hom := by rfl

/-- Natural isomorphism
$\mathsf{Cont}_A \otimes \mathsf{Cont}_B \cong \mathsf{Cont}_{A \times B}$. -/
def contProdIso (A B : Type u) [TopologicalSpace A] [TopologicalSpace B] :
    contSheaf A ⊗ contSheaf B ≅ contSheaf (A × B) where
  hom := IntSheaf.homMk
    { app := fun x ↦ TypeCat.ofHom (X := (contSheaf A ⊗ contSheaf B).obj.obj x)
        (Y := (contSheaf (A × B)).obj.obj x)
        fun (p : C(IntervalSubtype x.unop.length, A) × C(IntervalSubtype x.unop.length, B)) ↦
          p.1.prodMk p.2
      naturality := fun _ _ _ ↦ by
        ext (p : C(IntervalSubtype _, A) × C(IntervalSubtype _, B))
        exact ContinuousMap.ext fun _ ↦ rfl }
  inv := IntSheaf.homMk
    { app := fun x ↦ TypeCat.ofHom (X := (contSheaf (A × B)).obj.obj x)
        (Y := (contSheaf A ⊗ contSheaf B).obj.obj x)
        fun (s : C(IntervalSubtype x.unop.length, A × B)) ↦
          (ContinuousMap.fst.comp s, ContinuousMap.snd.comp s)
      naturality := fun _ _ _ ↦ by
        ext (s : C(IntervalSubtype _, A × B))
        exact _root_.Prod.ext (ContinuousMap.ext fun _ ↦ rfl) (ContinuousMap.ext fun _ ↦ rfl) }
  hom_inv_id := by
    apply IntSheaf.hom_ext; intro ℓ
    ext (p : C(IntervalSubtype ℓ, A) × C(IntervalSubtype ℓ, B))
    exact _root_.Prod.ext (ContinuousMap.ext fun _ ↦ rfl) (ContinuousMap.ext fun _ ↦ rfl)
  inv_hom_id := by
    apply IntSheaf.hom_ext; intro ℓ
    ext (s : C(IntervalSubtype ℓ, A × B))
    exact ContinuousMap.ext fun _ ↦ rfl

@[simp]
lemma contProdIso_hom_app (A B : Type u) [TopologicalSpace A] [TopologicalSpace B]
    (x : IntervalCatᵒᵖ)
    (p : C(IntervalSubtype x.unop.length, A) × C(IntervalSubtype x.unop.length, B)) :
    (contProdIso A B).hom.hom.app x p = p.1.prodMk p.2 := by rfl

lemma contProdIso_hom_app_apply (A B : Type u) [TopologicalSpace A] [TopologicalSpace B]
    (x : IntervalCatᵒᵖ)
    (p : C(IntervalSubtype x.unop.length, A) × C(IntervalSubtype x.unop.length, B))
    (t : IntervalSubtype x.unop.length) :
    (DFunLike.coe (F := C(IntervalSubtype x.unop.length, A × B))
      ((contProdIso A B).hom.hom.app x p)) t = (p.1 t, p.2 t) := by rfl

@[simp]
lemma contProdIso_inv_app_apply (A B : Type u) [TopologicalSpace A] [TopologicalSpace B]
    (x : IntervalCatᵒᵖ) (s : C(IntervalSubtype x.unop.length, A × B)) :
    (contProdIso A B).inv.hom.app x s =
      (ContinuousMap.fst.comp s, ContinuousMap.snd.comp s) := by rfl

/-- Indexed product isomorphism
$\prod_{i \in \iota} \mathsf{Cont}_{F(i)} \cong \mathsf{Cont}_{\prod_{i \in \iota} F(i)}$. -/
def contPiIso {ι : Type u} (F : ι → Type u) [∀ i, TopologicalSpace (F i)] :
    IntSheaf.piSheaf (fun i ↦ contSheaf (F i)) ≅ contSheaf (∀ i, F i) where
  hom := IntSheaf.homMk
    { app := fun x ↦ TypeCat.ofHom
        (X := (IntSheaf.piSheaf (fun i ↦ contSheaf (F i))).obj.obj x)
        (Y := (contSheaf (∀ i, F i)).obj.obj x)
        fun (p : ∀ i, C(IntervalSubtype x.unop.length, F i)) ↦ ContinuousMap.pi p
      naturality := fun _ _ _ ↦ by
        ext (p : ∀ i, C(IntervalSubtype _, F i))
        exact ContinuousMap.ext fun _ ↦ rfl }
  inv := IntSheaf.homMk
    { app := fun x ↦ TypeCat.ofHom
        (X := (contSheaf (∀ i, F i)).obj.obj x)
        (Y := (IntSheaf.piSheaf (fun i ↦ contSheaf (F i))).obj.obj x)
        fun (s : C(IntervalSubtype x.unop.length, ∀ i, F i)) i ↦ (ContinuousMap.eval i).comp s
      naturality := fun _ _ _ ↦ by
        ext (s : C(IntervalSubtype _, ∀ i, F i))
        funext i
        exact ContinuousMap.ext fun _ ↦ rfl }
  hom_inv_id := by
    apply IntSheaf.hom_ext; intro ℓ
    ext (p : ∀ i, C(IntervalSubtype ℓ, F i))
    funext i
    exact ContinuousMap.ext fun _ ↦ rfl
  inv_hom_id := by
    apply IntSheaf.hom_ext; intro ℓ
    ext (s : C(IntervalSubtype ℓ, ∀ i, F i))
    exact ContinuousMap.ext fun _ ↦ rfl

@[simp]
lemma contPiIso_hom_app {ι : Type u} (F : ι → Type u) [∀ i, TopologicalSpace (F i)]
    (x : IntervalCatᵒᵖ) (p : ∀ i, C(IntervalSubtype x.unop.length, F i)) :
    (contPiIso F).hom.hom.app x p = ContinuousMap.pi p := by rfl

lemma contPiIso_hom_app_apply {ι : Type u} (F : ι → Type u) [∀ i, TopologicalSpace (F i)]
    (x : IntervalCatᵒᵖ) (p : ∀ i, C(IntervalSubtype x.unop.length, F i))
    (t : IntervalSubtype x.unop.length) (i : ι) :
    (DFunLike.coe (F := C(IntervalSubtype x.unop.length, ∀ i, F i))
      ((contPiIso F).hom.hom.app x p)) t i = p i t := by rfl

@[simp]
lemma contPiIso_inv_app {ι : Type u} (F : ι → Type u) [∀ i, TopologicalSpace (F i)]
    (x : IntervalCatᵒᵖ) (s : C(IntervalSubtype x.unop.length, ∀ i, F i)) (i : ι) :
    (contPiIso F).inv.hom.app x s i = (ContinuousMap.eval i).comp s := by rfl

lemma contPiIso_inv_app_apply {ι : Type u} (F : ι → Type u) [∀ i, TopologicalSpace (F i)]
    (x : IntervalCatᵒᵖ) (s : C(IntervalSubtype x.unop.length, ∀ i, F i)) (i : ι)
    (t : IntervalSubtype x.unop.length) :
    (DFunLike.coe (F := C(IntervalSubtype x.unop.length, F i))
      ((contPiIso F).inv.hom.app x s i)) t = s t i := by rfl

/-- Categorical product isomorphism
$(\prod_{i} \mathsf{Cont}_{F(i)}) \cong \mathsf{Cont}_{\prod_{i} F(i)}$. -/
def contPiLimitIso {ι : Type u} (F : ι → Type u) [∀ i, TopologicalSpace (F i)] :
    (∏ᶜ fun i ↦ contSheaf (F i)) ≅ contSheaf (∀ i, F i) :=
  IntSheaf.piIsoPiSheaf (fun i ↦ contSheaf (F i)) ≪≫ contPiIso F

/-- The identity machine on `contSheaf ℝ` is not inertial. -/
theorem not_isInertial_id_contSheaf_real :
    ¬ (Machine.id (contSheaf.{0} ℝ)).IsInertial := by
  apply Machine.not_isInertial_id_of_exists_ne
  intro ε hε
  let a₁ : C(IntervalSubtype ε, ℝ) := ContinuousMap.const _ 0
  let a₂ : C(IntervalSubtype ε, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨a₁, a₂, ?_, ?_⟩
  · intro heq
    have hval := congrArg (fun s : C(IntervalSubtype ε, ℝ) ↦ s (intervalEnd ε)) heq
    change (0 : ℝ) = (ε : ℝ) at hval
    exact (NNReal.coe_pos.mpr hε).ne hval
  · apply ContinuousMap.ext
    intro t
    rw [intervalZero_eq_zero (t := t)]
    change (0 : ℝ) = (0 : ℝ≥0) + (0 : ℝ)
    simp

/-- The unswapped $\varepsilon$-advance machine on `contSheaf ℝ` is not inertial for any
$\varepsilon > 0$. -/
theorem naiveAdvanceMachine_not_isInertial_contSheaf_real {ε : ℝ≥0} (hε : 0 < ε) :
    ¬ (naiveAdvanceMachine (contSheaf.{0} ℝ) ε).IsInertial := by
  rw [Machine.isInertial_def, isInertialMorph_def]
  rintro ⟨δ₀, hδ₀, hp₀⟩
  let δ : ℝ≥0 := min δ₀ ε
  have hδ : 0 < δ := lt_min hδ₀ hε
  have hp : IsEpsInertialMorph δ (naiveAdvanceMachine (contSheaf.{0} ℝ) ε).fout :=
    hp₀.mono (min_le_left δ₀ ε)
  rw [isEpsInertialMorph_def] at hp
  obtain ⟨pBar, hpBar⟩ := hp
  let D := (extFunctor ε).obj (contSheaf.{0} ℝ)
  let d₁ : C(IntervalSubtype ((0 + δ) + ε), ℝ) := ContinuousMap.const _ 0
  let d₂ : C(IntervalSubtype ((0 + δ) + ε), ℝ) :=
    ⟨fun t ↦ max (t.1 - (ε : ℝ)) 0,
      (continuous_subtype_val.sub continuous_const).max continuous_const⟩
  have hagree :
      D.obj.map (IntervalHom.leftIncl 0 δ).op d₁ =
        D.obj.map (IntervalHom.leftIncl 0 δ).op d₂ := by
    apply ContinuousMap.ext
    intro s
    change (0 : ℝ) = max ((0 + s.1) - (ε : ℝ)) 0
    have hs : s.1 ≤ (ε : ℝ) := by
      have hs' := s.2.2
      simpa using hs'
    symm
    exact max_eq_right (by linarith)
  have hout := IsEpsInertialMorph.app_add_eq_of_le (D := D) (Y := contSheaf.{0} ℝ)
    hpBar (ℓ := 0) (δ := δ) le_rfl d₁
  have hout' := IsEpsInertialMorph.app_add_eq_of_le (D := D) (Y := contSheaf.{0} ℝ)
    hpBar (ℓ := 0) (δ := δ) le_rfl d₂
  rw [hagree] at hout
  have heq_out :
      (extShift ε (contSheaf.{0} ℝ)).hom.app (op (IntervalCat.mk (0 + δ))) d₁ =
        (extShift ε (contSheaf.{0} ℝ)).hom.app (op (IntervalCat.mk (0 + δ))) d₂ :=
    hout.trans hout'.symm
  have hend :=
    congrArg (fun s : C(IntervalSubtype (0 + δ), ℝ) ↦ s (intervalEnd (0 + δ))) heq_out
  change (0 : ℝ) = max (((ε : ℝ) + ((0 + δ : ℝ≥0) : ℝ)) - (ε : ℝ)) 0 at hend
  simp only [zero_add, add_sub_cancel_left] at hend
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
  rw [max_eq_left hδ_pos.le] at hend
  exact hδ_pos.ne hend

end ContinuousStreams

/-! ### 3. Codiscrete Topology and Raw Streams -/

section CodiscreteAndRawStreams

universe u

/-- The presheaf `rawPresheaf S` of arbitrary (unconstrained) functions `IntervalSubtype ℓ → S`. -/
@[expose] def rawPresheaf (S : Type u) : IntPresheaf.{u} where
  obj x := IntervalSubtype x.unop.length → S
  map f := ↾fun s t ↦ s (intervalIncl (IntervalHom.phase f.unop) (IntervalHom.le f.unop) t)
  map_id x := by
    ext s t
    exact congrArg s (Subtype.ext (by
      rw [intervalIncl_val, unop_id, IntervalHom.id_phase_cat, NNReal.coe_zero, zero_add]))
  map_comp f g := ConcreteCategory.hom_ext _ _ fun s ↦ funext fun t ↦
    congrArg s (intervalIncl_comp (IntervalHom.phase f.unop) (IntervalHom.le f.unop)
      (IntervalHom.phase g.unop) (IntervalHom.le g.unop) t).symm

lemma rawPresheaf_obj (S : Type u) (x : IntervalCatᵒᵖ) :
    (rawPresheaf S).obj x = (IntervalSubtype x.unop.length → S) := by rfl

@[simp]
lemma rawPresheaf_map_apply (S : Type u) {x y : IntervalCatᵒᵖ} (f : x ⟶ y)
    (s : IntervalSubtype x.unop.length → S) (t : IntervalSubtype y.unop.length) :
    ((rawPresheaf S).map f s : IntervalSubtype y.unop.length → S) t =
      s (intervalIncl (IntervalHom.phase f.unop) (IntervalHom.le f.unop) t) := by rfl

@[simp]
lemma rawPresheaf_compatible_iff (S : Type u) {ℓ ℓ' : ℝ≥0}
    (p : IntervalSubtype ℓ → S) (p' : IntervalSubtype ℓ' → S) :
    (rawPresheaf S).Compatible p p' ↔ p (intervalEnd ℓ) = p' (intervalZero ℓ') :=
  interval_compatible_iff (P := rawPresheaf S)
    (fun {ℓ₀} s t ↦ (s : IntervalSubtype ℓ₀ → S) t)
    (fun h ↦ funext fun t ↦ by rw [intervalZero_eq_zero (t := t)]; exact h)
    (fun _ _ _ ↦ rfl) p p'

/-- Arbitrary functions on `[0, ℓ]` and `[0, ℓ']` agreeing at `ℓ` and `0` glue uniquely to a
function on `[0, ℓ + ℓ']`. -/
instance instIsIntSheafRawPresheaf (S : Type u) : IsIntSheaf (rawPresheaf S) where
  existsUnique_glue {ℓ ℓ' p p'} hcompat := by
    let p₀ : IntervalSubtype ℓ → S := p
    let p₀' : IntervalSubtype ℓ' → S := p'
    have hc : p₀ (intervalEnd ℓ) = p₀' (intervalZero ℓ') :=
      (rawPresheaf_compatible_iff S p₀ p₀').mp hcompat
    refine ⟨intervalGlueFun p₀ p₀',
      ⟨funext (intervalGlueFun_leftIncl p₀ p₀'), funext (intervalGlueFun_rightIncl p₀ p₀' hc)⟩,
      fun q ⟨hql, hqr⟩ ↦ intervalGlueFun_unique p₀ p₀' q (congrFun hql) (congrFun hqr)⟩

/-- The $\mathsf{Int}$-sheaf `rawStreamSheaf S` of arbitrary streams `IntervalSubtype ℓ → S`. -/
@[expose] def rawStreamSheaf (S : Type u) : IntSheaf.{u} :=
  IntSheaf.mk (rawPresheaf S)

lemma rawStreamSheaf_def (S : Type u) :
    rawStreamSheaf S = IntSheaf.mk (rawPresheaf S) := by rfl

@[simp]
lemma rawStreamSheaf_obj_obj (S : Type u) (x : IntervalCatᵒᵖ) :
    (rawStreamSheaf S).obj.obj x = (IntervalSubtype x.unop.length → S) := by rfl

/-- Canonical isomorphism $\mathsf{Cont}_{\hat{S}} \cong \mathsf{Raw}_S$ identifying continuous
streams valued in the codiscrete space `TopCat.trivial.obj S` with arbitrary functions into `S`. -/
def contTrivialIsoRawStream (S : Type u) :
    contSheaf (TopCat.trivial.obj S) ≅ rawStreamSheaf S where
  hom := IntSheaf.homMk
    { app := fun x ↦ TypeCat.ofHom (X := (contSheaf (TopCat.trivial.obj S)).obj.obj x)
        (Y := (rawStreamSheaf S).obj.obj x)
        fun (s : C(IntervalSubtype x.unop.length, TopCat.trivial.obj S)) t ↦ s t
      naturality := fun _ _ _ ↦ by
        ext (s : C(IntervalSubtype _, TopCat.trivial.obj S))
        funext t
        rfl }
  inv := IntSheaf.homMk
    { app := fun x ↦ TypeCat.ofHom (X := (rawStreamSheaf S).obj.obj x)
        (Y := (contSheaf (TopCat.trivial.obj S)).obj.obj x)
        fun (f : IntervalSubtype x.unop.length → S) ↦
          (⟨f, continuous_top⟩ : C(IntervalSubtype x.unop.length, TopCat.trivial.obj S))
      naturality := fun _ _ _ ↦ by
        ext (f : IntervalSubtype _ → S)
        exact ContinuousMap.ext fun _ ↦ rfl }
  hom_inv_id := by
    apply IntSheaf.hom_ext; intro ℓ
    ext (s : C(IntervalSubtype ℓ, TopCat.trivial.obj S))
    exact ContinuousMap.ext fun _ ↦ rfl
  inv_hom_id := by
    apply IntSheaf.hom_ext; intro ℓ
    ext (f : IntervalSubtype ℓ → S)
    rfl

@[simp]
lemma contTrivialIsoRawStream_hom_app_apply (S : Type u) (x : IntervalCatᵒᵖ)
    (s : C(IntervalSubtype x.unop.length, TopCat.trivial.obj S))
    (t : IntervalSubtype x.unop.length) :
    ((contTrivialIsoRawStream S).hom.hom.app x s : IntervalSubtype x.unop.length → S) t =
      s t := by rfl

@[simp]
lemma contTrivialIsoRawStream_inv_app (S : Type u) (x : IntervalCatᵒᵖ)
    (f : IntervalSubtype x.unop.length → S) :
    (contTrivialIsoRawStream S).inv.hom.app x f =
      (⟨f, continuous_top⟩ : C(IntervalSubtype x.unop.length, TopCat.trivial.obj S)) := by rfl

lemma contTrivialIsoRawStream_inv_app_apply (S : Type u) (x : IntervalCatᵒᵖ)
    (f : IntervalSubtype x.unop.length → S) (t : IntervalSubtype x.unop.length) :
    (DFunLike.coe (F := C(IntervalSubtype x.unop.length, TopCat.trivial.obj S))
      ((contTrivialIsoRawStream S).inv.hom.app x f)) t = f t := by rfl

/-- Adjunction equivalence `(X ⟶ TopCat.trivial.obj S) ≃ ((forget TopCat).obj X ⟶ S)`
exhibiting the codiscrete functor `TopCat.trivial` as right adjoint to `forget TopCat`. -/
def codiscreteContinuousEquiv (X : TopCat.{u}) (S : Type u) :
    (X ⟶ TopCat.trivial.obj S) ≃ ((forget TopCat.{u}).obj X ⟶ S) :=
  (TopCat.adj₂.homEquiv X S).symm

lemma codiscreteContinuousEquiv_def (X : TopCat.{u}) (S : Type u) :
    codiscreteContinuousEquiv X S = (TopCat.adj₂.homEquiv X S).symm := by rfl

@[simp]
lemma codiscreteContinuousEquiv_symm_apply (X : TopCat.{u}) (S : Type u)
    (g : (forget TopCat.{u}).obj X ⟶ S) (x : X) :
    ((codiscreteContinuousEquiv X S).symm g) x = g x := by
  rw [codiscreteContinuousEquiv_def, Equiv.symm_symm, Adjunction.homEquiv_unit]
  rfl

@[simp]
lemma codiscreteContinuousEquiv_apply (X : TopCat.{u}) (S : Type u)
    (f : X ⟶ TopCat.trivial.obj S) (x : X) :
    (codiscreteContinuousEquiv X S f) x = f x := by
  have h := (codiscreteContinuousEquiv_symm_apply X S (codiscreteContinuousEquiv X S f) x).symm
  rwa [(codiscreteContinuousEquiv X S).symm_apply_apply f] at h

/-- Specialization of the codiscrete adjunction to `IntervalSubtype ℓ`: continuous maps into
`TopCat.trivial.obj S` are in bijection with arbitrary functions `IntervalSubtype ℓ → S`. -/
def intervalCodiscreteEquiv (ℓ : ℝ≥0) (S : Type u) :
    C(IntervalSubtype ℓ, TopCat.trivial.obj S) ≃ (IntervalSubtype ℓ → S) where
  toFun s := fun t ↦ s t
  invFun f := ⟨f, continuous_top⟩
  left_inv s := by ext t; rfl
  right_inv f := rfl

@[simp]
lemma intervalCodiscreteEquiv_apply (ℓ : ℝ≥0) (S : Type u)
    (s : C(IntervalSubtype ℓ, TopCat.trivial.obj S)) (t : IntervalSubtype ℓ) :
    intervalCodiscreteEquiv ℓ S s t = s t := by rfl

@[simp]
lemma intervalCodiscreteEquiv_symm_apply (ℓ : ℝ≥0) (S : Type u)
    (f : IntervalSubtype ℓ → S) (t : IntervalSubtype ℓ) :
    (intervalCodiscreteEquiv ℓ S).symm f t = f t := by rfl

lemma intervalCodiscreteEquiv_eq_codiscreteContinuousEquiv (ℓ : ℝ≥0) (S : Type)
    (s : C(IntervalSubtype ℓ, TopCat.trivial.obj S)) (t : IntervalSubtype ℓ) :
    intervalCodiscreteEquiv ℓ S s t =
      (codiscreteContinuousEquiv (TopCat.of (IntervalSubtype ℓ)) S
        (TopCat.ofHom (X := IntervalSubtype ℓ) (Y := TopCat.trivial.obj S) s)) t := by
  rw [codiscreteContinuousEquiv_apply]
  rfl

end CodiscreteAndRawStreams

/-! ### 4. Subcategory of Input-Total Deterministic Machines and  Erratum -/

section MachSubcategoryAndTraceErrata

universe u

/-- Predicate on morphisms of `MachCat` asserting that representative machines are input-total
and input-deterministic (well-defined on span-isomorphism classes). -/
def MachCat.IsInputTotalDet {A B : MachCat.{u}} (f : A ⟶ B) : Prop :=
  Quotient.liftOn f (fun M ↦ M.IsInputTotal ∧ M.IsInputDeterministic) fun _ _ ⟨e⟩ ↦
    propext (and_congr e.isInputTotal_iff e.isInputDeterministic_iff)

lemma MachCat.isInputTotalDet_mk {A B : MachCat.{u}} (M : Machine A.sheaf B.sheaf) :
    MachCat.IsInputTotalDet (A := A) (B := B) (Quotient.mk _ M) ↔
      M.IsInputTotal ∧ M.IsInputDeterministic := Iff.rfl

/-- Identity morphisms in `MachCat` are input-total and input-deterministic. -/
lemma MachCat.isInputTotalDet_id (A : MachCat.{u}) :
    MachCat.IsInputTotalDet (𝟙 A) :=
  ⟨Machine.id_isInputTotal A.sheaf, Machine.id_isInputDeterministic A.sheaf⟩

/-- `MachCat.IsInputTotalDet` is closed under composition in `MachCat`. -/
lemma MachCat.isInputTotalDet_comp {A B C : MachCat.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : MachCat.IsInputTotalDet f) (hg : MachCat.IsInputTotalDet g) :
    MachCat.IsInputTotalDet (f ≫ g) := by
  induction f using Quotient.inductionOn with
  | h M₁ =>
    induction g using Quotient.inductionOn with
    | h M₂ =>
      exact ⟨hf.1.comp hg.1, hf.2.comp hg.2⟩

/-- The wide subcategory of `MachCat` whose morphisms are span-isomorphism classes of input-total
and input-deterministic machines (repairing , `chapters/60_appendix.tex`
lines 353–356). -/
structure InputTotalDetMachCat : Type (u + 1) where
  /-- The underlying $\mathsf{Int}$-sheaf object. -/
  sheaf : IntSheaf.{u}

/-- Category structure on `InputTotalDetMachCat` inherited from `MachCat`. -/
instance InputTotalDetMachCat.instCategory : Category InputTotalDetMachCat.{u} where
  Hom A B := { f : MachCat.mk A.sheaf ⟶ MachCat.mk B.sheaf // MachCat.IsInputTotalDet f }
  id A := ⟨𝟙 (MachCat.mk A.sheaf), MachCat.isInputTotalDet_id (MachCat.mk A.sheaf)⟩
  comp f g := ⟨f.1 ≫ g.1, MachCat.isInputTotalDet_comp f.2 g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- Faithful inclusion functor embedding `InputTotalDetMachCat` as a wide subcategory of
`MachCat`. -/
def inputTotalDetMachCatInclusion : InputTotalDetMachCat.{u} ⥤ MachCat.{u} where
  obj A := MachCat.mk A.sheaf
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

instance inputTotalDetMachCatInclusion_faithful :
    inputTotalDetMachCatInclusion.{u}.Faithful where
  map_injective h := Subtype.ext h

/-- Erratum witness for  (`chapters/60_appendix.tex` lines 353–356) vs
 (`chapters/60_appendix.tex` lines 344–351): under
(which requires inertial $f^{\mathrm{out}}$), `Machine.id (contSheaf ℝ)` is neither total nor
deterministic, so -total/deterministic machines lack identities and do not
form a subcategory of `MachCat`. -/
theorem not_isTotal_and_not_isDeterministic_id_contSheaf_real :
    ¬ (Machine.id (contSheaf.{0} ℝ)).IsTotal ∧
      ¬ (Machine.id (contSheaf.{0} ℝ)).IsDeterministic :=
  ⟨fun h ↦ not_isInertial_id_contSheaf_real ((Machine.isTotal_iff _).mp h).2,
   fun h ↦ not_isInertial_id_contSheaf_real ((Machine.isDeterministic_iff _).mp h).2⟩

/-- Witness that `InputTotalDetMachCat` is not closed under `Machine.trace` (loss of
input-determinism): the identity machine on `contSheaf ℝ ⊗ contSheaf ℝ` is input-total and
input-deterministic, yet its feedback trace is not input-deterministic. -/
theorem not_isInputDeterministic_trace_id_contSheaf_real :
    (Machine.id (contSheaf.{0} ℝ ⊗ contSheaf.{0} ℝ)).IsInputTotal ∧
      (Machine.id (contSheaf.{0} ℝ ⊗ contSheaf.{0} ℝ)).IsInputDeterministic ∧
      ¬ (Machine.id (contSheaf.{0} ℝ ⊗ contSheaf.{0} ℝ)).trace.IsInputDeterministic := by
  refine ⟨Machine.id_isInputTotal _, Machine.id_isInputDeterministic _, fun hdet ↦ ?_⟩
  rw [Machine.isInputDeterministic_def, isDeterministicMorph_iff_forall_length] at hdet
  let z : C(IntervalSubtype (0 + 1 : ℝ≥0), ℝ) := ContinuousMap.const _ 0
  let idf : C(IntervalSubtype (0 + 1 : ℝ≥0), ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  let s₁ : (Machine.id (contSheaf.{0} ℝ ⊗ contSheaf.{0} ℝ)).trace.apex.obj.obj
      (op (IntervalCat.mk (0 + 1))) := ⟨(z, z), rfl⟩
  let s₂ : (Machine.id (contSheaf.{0} ℝ ⊗ contSheaf.{0} ℝ)).trace.apex.obj.obj
      (op (IntervalCat.mk (0 + 1))) := ⟨(z, idf), rfl⟩
  have heq : s₁ = s₂ := hdet 0 1 s₁ s₂ (by
    apply Subtype.ext
    apply _root_.Prod.ext
    · rfl
    · apply ContinuousMap.ext
      intro t
      rw [intervalZero_eq_zero (t := t)]
      change (0 : ℝ) = (0 : ℝ≥0) + (0 : ℝ)
      simp) rfl
  have hval := congrArg
    (fun s : (Machine.id (contSheaf.{0} ℝ ⊗ contSheaf.{0} ℝ)).trace.apex.obj.obj
      (op (IntervalCat.mk (0 + 1))) ↦
      (show C(IntervalSubtype (0 + 1 : ℝ≥0), ℝ) from s.1.2) (intervalEnd (0 + 1))) heq
  change (0 : ℝ) = ((0 + 1 : ℝ≥0) : ℝ) at hval
  simp at hval

/-- Additive-feedback continuous machine on `contSheaf ℝ ⊗ contSheaf ℝ` with `fin = id` and
`fout (a, c) = (a, c + a)`. -/
def addFeedbackContMachine :
    Machine (contSheaf.{0} ℝ ⊗ contSheaf.{0} ℝ) (contSheaf.{0} ℝ ⊗ contSheaf.{0} ℝ) where
  apex := contSheaf.{0} ℝ ⊗ contSheaf.{0} ℝ
  fin := 𝟙 (contSheaf.{0} ℝ ⊗ contSheaf.{0} ℝ)
  fout := IntSheaf.homMk
    { app := fun x ↦ ↾fun (p : C(IntervalSubtype x.unop.length, ℝ) ×
          C(IntervalSubtype x.unop.length, ℝ)) ↦
        (p.1, (⟨fun t ↦ p.2 t + p.1 t, p.2.continuous.add p.1.continuous⟩ :
          C(IntervalSubtype x.unop.length, ℝ)))
      naturality := fun {_ _} _ ↦ by ext p; rfl }

/-- Witness that `InputTotalDetMachCat` is not closed under `Machine.trace` (loss of
input-totality): `addFeedbackContMachine` is input-total and input-deterministic, yet its
feedback trace forces the external input to vanish identically and therefore fails
input-totality. -/
theorem not_isInputTotal_trace_addFeedbackContMachine :
    addFeedbackContMachine.IsInputTotal ∧
      addFeedbackContMachine.IsInputDeterministic ∧
      ¬ addFeedbackContMachine.trace.IsInputTotal := by
  refine ⟨(Machine.isInputTotal_iff _).mpr (isTotalMorph_id _),
    (Machine.isInputDeterministic_iff _).mpr (isDeterministicMorph_id _), fun htot ↦ ?_⟩
  rw [Machine.isInputTotal_def, isTotalMorph_iff_forall_length] at htot
  let z₀ : C(IntervalSubtype 0, ℝ) := ContinuousMap.const _ 0
  let s₀ : addFeedbackContMachine.trace.apex.obj.obj (op (IntervalCat.mk 0)) :=
    ⟨(z₀, z₀), by
      apply ContinuousMap.ext
      intro t
      change (0 : ℝ) = (0 : ℝ) + (0 : ℝ)
      simp⟩
  let a₁ : C(IntervalSubtype (0 + 1 : ℝ≥0), ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcompat :
      (contSheaf.{0} ℝ).obj.map (IntervalHom.leftIncl 0 1).op a₁ =
        addFeedbackContMachine.trace.fin.hom.app (op (IntervalCat.mk 0)) s₀ := by
    apply ContinuousMap.ext
    intro t
    rw [intervalZero_eq_zero (t := t)]
    change ((0 : ℝ≥0) : ℝ) + (0 : ℝ) = (0 : ℝ)
    simp
  obtain ⟨s₁, _, hfin⟩ := htot 0 1 s₀ a₁ hcompat
  let f₁ : C(IntervalSubtype (0 + 1 : ℝ≥0), ℝ) := s₁.1.1
  let f₂ : C(IntervalSubtype (0 + 1 : ℝ≥0), ℝ) := s₁.1.2
  have h1 := congrArg (fun f : C(IntervalSubtype (0 + 1 : ℝ≥0), ℝ) ↦ f (intervalEnd (0 + 1))) s₁.2
  have h2 := congrArg (fun f : C(IntervalSubtype (0 + 1 : ℝ≥0), ℝ) ↦ f (intervalEnd (0 + 1))) hfin
  change f₂ (intervalEnd (0 + 1)) = f₂ (intervalEnd (0 + 1)) + f₁ (intervalEnd (0 + 1)) at h1
  change f₁ (intervalEnd (0 + 1)) = ((0 + 1 : ℝ≥0) : ℝ) at h2
  rw [h2] at h1
  simp at h1

end MachSubcategoryAndTraceErrata

end Papers.arxiv_2005_04715
