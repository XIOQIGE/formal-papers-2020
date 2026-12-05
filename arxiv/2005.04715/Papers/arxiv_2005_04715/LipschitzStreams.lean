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

public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Papers.arxiv_2005_04715.ContinuousStreams

import Mathlib.Basic.Real.Basic

/-!
# Lipschitz Continuous Functions and Streams ($\mathsf{LCont}_A$)

This module formalizes Lipschitz continuous functions, the $\mathsf{Int}$-sheaf
$\mathsf{LCont}_A$ of Lipschitz continuous streams, its subsheaf inclusion into
$\mathsf{Cont}_A$, functoriality under Lipschitz maps, and binary/finite product isomorphisms
from Section 3 and Appendix A.1 of G. Zardini, D. I. Spivak, A. Censi, and E. Frazzoli, *A
Compositional Sheaf-Theoretic Framework for Event-Based Systems (Extended Version)*
(`arXiv:2005.04715v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2005_04715.IsLipschitzFun`, `Papers.arxiv_2005_04715.LipschitzStream`:
  Lipschitz continuous functions between pseudometric spaces and length-`ℓ` Lipschitz streams.
* `Papers.arxiv_2005_04715.lipschitzPresheaf`,
  `Papers.arxiv_2005_04715.instIsIntSheafLipschitzPresheaf`,
  `Papers.arxiv_2005_04715.lipschitzSheaf`: the $\mathsf{Int}$-sheaf $\mathsf{LCont}_A$ of
  Lipschitz continuous streams.
* `Papers.arxiv_2005_04715.lipschitzToCont`,
  `Papers.arxiv_2005_04715.lipschitzToCont_injective`,
  `Papers.arxiv_2005_04715.lipschitzMap`, `Papers.arxiv_2005_04715.lipschitzProdIso`,
  `Papers.arxiv_2005_04715.lipschitzDepPiIso`, `Papers.arxiv_2005_04715.lipschitzPiIso`,
  `Papers.arxiv_2005_04715.lipschitzPiLimitIso`: subsheaf monomorphism into $\mathsf{Cont}_A$,
  functorial postcomposition, and binary/finite product isomorphisms.

## Source correspondence

* Section 3, Definition (Lipschitz continuous function) and Remark (Lipschitz continuous stream),
  and Appendix A.1 Definition (Metric space) (`chapters/30_event.tex` lines 122–133;
  `chapters/60_appendix.tex` lines 379–387): `IsLipschitzFun`, `isLipschitzFun_iff_exists_real`,
  `LipschitzStream`, `lipschitzPresheaf`, `instIsIntSheafLipschitzPresheaf`, `lipschitzSheaf`,
  `lipschitzToCont`, `lipschitzToCont_injective`, `lipschitzMap`, `lipschitzProdIso`,
  `lipschitzDepPiIso`, `lipschitzPiIso`, `lipschitzPiLimitIso`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped NNReal

namespace Papers.arxiv_2005_04715

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory Opposite

/-! ### 1. Lipschitz Continuous Functions and Streams (`LCont_A`) -/

section LipschitzStreams

universe u v

/-- A function `f : A → B` between pseudometric spaces is Lipschitz continuous if there exists
`K : ℝ≥0` such that `LipschitzWith K f`. -/
def IsLipschitzFun {A : Type u} {B : Type v} [PseudoMetricSpace A] [PseudoMetricSpace B]
    (f : A → B) : Prop :=
  ∃ K : ℝ≥0, LipschitzWith K f

lemma isLipschitzFun_def {A : Type u} {B : Type v} [PseudoMetricSpace A] [PseudoMetricSpace B]
    (f : A → B) :
    IsLipschitzFun f = (∃ K : ℝ≥0, LipschitzWith K f) := by rfl

@[simp, grind =]
lemma isLipschitzFun_iff {A : Type u} {B : Type v} [PseudoMetricSpace A] [PseudoMetricSpace B]
    (f : A → B) :
    IsLipschitzFun f ↔ ∃ K : ℝ≥0, LipschitzWith K f := Iff.rfl

/-- Characterization of `IsLipschitzFun` matching the textbook metric inequality
`∃ K ≥ 0, ∀ a₁ a₂, dist (f a₁) (f a₂) ≤ K * dist a₁ a₂`. -/
theorem isLipschitzFun_iff_exists_real {A : Type u} {B : Type v}
    [PseudoMetricSpace A] [PseudoMetricSpace B] (f : A → B) :
    IsLipschitzFun f ↔ ∃ K : ℝ, 0 ≤ K ∧ ∀ a₁ a₂ : A, dist (f a₁) (f a₂) ≤ K * dist a₁ a₂ := by
  constructor
  · rintro ⟨K, hK⟩
    exact ⟨(K : ℝ), K.coe_nonneg, fun a₁ a₂ ↦ lipschitzWith_iff_dist_le_mul.mp hK a₁ a₂⟩
  · rintro ⟨K, hK0, hdist⟩
    exact ⟨⟨K, hK0⟩, lipschitzWith_iff_dist_le_mul.mpr hdist⟩

lemma IsLipschitzFun.continuous {A : Type u} {B : Type v}
    [PseudoMetricSpace A] [PseudoMetricSpace B] {f : A → B} (hf : IsLipschitzFun f) :
    Continuous f := by
  obtain ⟨K, hK⟩ := hf
  exact hK.continuous

lemma IsLipschitzFun.id (A : Type u) [PseudoMetricSpace A] :
    IsLipschitzFun (_root_.id : A → A) :=
  ⟨1, LipschitzWith.id⟩

lemma IsLipschitzFun.const {A : Type u} {B : Type v}
    [PseudoMetricSpace A] [PseudoMetricSpace B] (b : B) :
    IsLipschitzFun (fun _ : A ↦ b) :=
  ⟨0, LipschitzWith.const b⟩

lemma IsLipschitzFun.comp {A : Type u} {B : Type v} {C : Type*}
    [PseudoMetricSpace A] [PseudoMetricSpace B] [PseudoMetricSpace C]
    {g : B → C} {f : A → B} (hg : IsLipschitzFun g) (hf : IsLipschitzFun f) :
    IsLipschitzFun (g ∘ f) := by
  obtain ⟨Kg, hKg⟩ := hg
  obtain ⟨Kf, hKf⟩ := hf
  exact ⟨Kg * Kf, hKg.comp hKf⟩

lemma IsLipschitzFun.prodMk {A : Type u} {B : Type v} {C : Type*}
    [PseudoMetricSpace A] [PseudoMetricSpace B] [PseudoMetricSpace C]
    {f : A → B} {g : A → C} (hf : IsLipschitzFun f) (hg : IsLipschitzFun g) :
    IsLipschitzFun (fun a ↦ (f a, g a)) := by
  obtain ⟨Kf, hKf⟩ := hf
  obtain ⟨Kg, hKg⟩ := hg
  exact ⟨max Kf Kg, hKf.prodMk hKg⟩

lemma IsLipschitzFun.fst {A : Type u} {B : Type v}
    [PseudoMetricSpace A] [PseudoMetricSpace B] :
    IsLipschitzFun (Prod.fst : A × B → A) :=
  ⟨1, LipschitzWith.prod_fst⟩

lemma IsLipschitzFun.snd {A : Type u} {B : Type v}
    [PseudoMetricSpace A] [PseudoMetricSpace B] :
    IsLipschitzFun (Prod.snd : A × B → B) :=
  ⟨1, LipschitzWith.prod_snd⟩

lemma IsLipschitzFun.eval {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, PseudoMetricSpace (F i)] (i : ι) :
    IsLipschitzFun (Function.eval i : (∀ j, F j) → F i) :=
  ⟨1, LipschitzWith.eval i⟩

lemma IsLipschitzFun.pi {ι : Type*} [Fintype ι] {A : Type*} [PseudoMetricSpace A]
    {F : ι → Type*} [∀ i, PseudoMetricSpace (F i)] {f : ∀ i, A → F i}
    (hf : ∀ i, IsLipschitzFun (f i)) :
    IsLipschitzFun (fun a i ↦ f i a) := by
  let K : ι → ℝ≥0 := fun i ↦ (hf i).choose
  have hK : ∀ i, LipschitzWith (K i) (f i) := fun i ↦ (hf i).choose_spec
  refine ⟨Finset.univ.sup K, lipschitzWith_iff_dist_le_mul.mpr fun a₁ a₂ ↦ ?_⟩
  rw [dist_pi_le_iff (mul_nonneg (Finset.univ.sup K).coe_nonneg dist_nonneg)]
  intro i
  calc dist (f i a₁) (f i a₂)
    _ ≤ (K i : ℝ) * dist a₁ a₂ := lipschitzWith_iff_dist_le_mul.mp (hK i) a₁ a₂
    _ ≤ ((Finset.univ.sup K : ℝ≥0) : ℝ) * dist a₁ a₂ :=
        mul_le_mul_of_nonneg_right
          (NNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ i))) dist_nonneg

/-- A length-`ℓ` Lipschitz stream of type `A` is a Lipschitz function `IntervalSubtype ℓ → A`. -/
@[expose] def LipschitzStream (A : Type u) [PseudoMetricSpace A] (ℓ : ℝ≥0) : Type u :=
  { f : IntervalSubtype ℓ → A // IsLipschitzFun f }

lemma lipschitzStream_def (A : Type u) [PseudoMetricSpace A] (ℓ : ℝ≥0) :
    LipschitzStream A ℓ = { f : IntervalSubtype ℓ → A // IsLipschitzFun f } := by rfl

namespace LipschitzStream

@[ext]
lemma ext {A : Type u} [PseudoMetricSpace A] {ℓ : ℝ≥0} {f g : LipschitzStream A ℓ}
    (h : ∀ t, f.1 t = g.1 t) : f = g :=
  Subtype.ext (funext h)

@[simp]
lemma mk_val {A : Type u} [PseudoMetricSpace A] {ℓ : ℝ≥0}
    (f : IntervalSubtype ℓ → A) (hf : IsLipschitzFun f) :
    (⟨f, hf⟩ : LipschitzStream A ℓ).1 = f := by rfl

@[simp]
lemma val_mk {A : Type u} [PseudoMetricSpace A] {ℓ : ℝ≥0} (f : LipschitzStream A ℓ) :
    (⟨f.1, f.2⟩ : LipschitzStream A ℓ) = f := by rfl

lemma isLipschitz {A : Type u} [PseudoMetricSpace A] {ℓ : ℝ≥0} (f : LipschitzStream A ℓ) :
    IsLipschitzFun f.1 :=
  f.2

lemma continuous {A : Type u} [PseudoMetricSpace A] {ℓ : ℝ≥0} (f : LipschitzStream A ℓ) :
    Continuous f.1 :=
  f.2.continuous

/-- Views a Lipschitz stream as a bundled continuous map `C(IntervalSubtype ℓ, A)`. -/
def toContinuousMap {A : Type u} [PseudoMetricSpace A] {ℓ : ℝ≥0} (f : LipschitzStream A ℓ) :
    C(IntervalSubtype ℓ, A) :=
  ⟨f.1, f.continuous⟩

@[simp]
lemma toContinuousMap_apply {A : Type u} [PseudoMetricSpace A] {ℓ : ℝ≥0}
    (f : LipschitzStream A ℓ) (t : IntervalSubtype ℓ) :
    f.toContinuousMap t = f.1 t := by rfl

end LipschitzStream

private lemma lipschitzWith_intervalGlueFun {A : Type u} [PseudoMetricSpace A] {ℓ ℓ' : ℝ≥0}
    {K₁ K₂ : ℝ≥0} {p : IntervalSubtype ℓ → A} {p' : IntervalSubtype ℓ' → A}
    (hp : LipschitzWith K₁ p) (hp' : LipschitzWith K₂ p')
    (hcompat : p (intervalEnd ℓ) = p' (intervalZero ℓ')) :
    LipschitzWith (max K₁ K₂) (intervalGlueFun p p') := by
  let K : ℝ≥0 := max K₁ K₂
  have hK₁ : (K₁ : ℝ) ≤ (K : ℝ) := NNReal.coe_le_coe.mpr (le_max_left K₁ K₂)
  have hK₂ : (K₂ : ℝ) ≤ (K : ℝ) := NNReal.coe_le_coe.mpr (le_max_right K₁ K₂)
  refine lipschitzWith_iff_dist_le_mul.mpr fun s t ↦ ?_
  have hmid_case :
      ∀ {u v : IntervalSubtype (ℓ + ℓ')}, u.1 ≤ (ℓ : ℝ) → (ℓ : ℝ) ≤ v.1 →
        dist (intervalGlueFun p p' u) (intervalGlueFun p p' v) ≤ (K : ℝ) * dist u v := by
    intro u v hu hv
    let m : IntervalSubtype (ℓ + ℓ') :=
      ⟨(ℓ : ℝ), ℓ.coe_nonneg, by
        have : (ℓ : ℝ) ≤ (ℓ : ℝ) + (ℓ' : ℝ) := le_add_of_nonneg_right ℓ'.coe_nonneg
        exact_mod_cast this⟩
    have hm_le : m.1 ≤ (ℓ : ℝ) := le_rfl
    have hm_ge : (ℓ : ℝ) ≤ m.1 := le_rfl
    have hgu : intervalGlueFun p p' u = p (intervalLeftProj ℓ ℓ' u) := intervalGlueFun_of_le hu
    have hgv : intervalGlueFun p p' v = p' (intervalRightProj ℓ ℓ' v) :=
      intervalGlueFun_of_ge hcompat hv
    have hgm_l : intervalGlueFun p p' m = p (intervalLeftProj ℓ ℓ' m) :=
      intervalGlueFun_of_le hm_le
    have hgm_r : intervalGlueFun p p' m = p' (intervalRightProj ℓ ℓ' m) :=
      intervalGlueFun_of_ge hcompat hm_ge
    have hd_um : dist (intervalLeftProj ℓ ℓ' u) (intervalLeftProj ℓ ℓ' m) = (ℓ : ℝ) - u.1 := by
      simp only [Subtype.dist_eq, Real.dist_eq, intervalLeftProj_val, m, min_eq_left hu, min_self]
      exact (abs_of_nonpos (sub_nonpos.mpr hu)).trans (neg_sub u.1 (ℓ : ℝ))
    have hd_mv : dist (intervalRightProj ℓ ℓ' m) (intervalRightProj ℓ ℓ' v) = v.1 - (ℓ : ℝ) := by
      simp only [Subtype.dist_eq, Real.dist_eq, intervalRightProj_val, m, sub_self, max_self,
        max_eq_left (sub_nonneg.mpr hv), zero_sub, abs_neg]
      exact abs_of_nonneg (sub_nonneg.mpr hv)
    have hd_uv : dist u v = v.1 - u.1 := by
      simp only [Subtype.dist_eq, Real.dist_eq]
      exact (abs_of_nonpos (sub_nonpos.mpr (hu.trans hv))).trans (neg_sub u.1 v.1)
    calc dist (intervalGlueFun p p' u) (intervalGlueFun p p' v)
      _ ≤ dist (intervalGlueFun p p' u) (intervalGlueFun p p' m) +
            dist (intervalGlueFun p p' m) (intervalGlueFun p p' v) := dist_triangle _ _ _
      _ = dist (p (intervalLeftProj ℓ ℓ' u)) (p (intervalLeftProj ℓ ℓ' m)) +
            dist (p' (intervalRightProj ℓ ℓ' m)) (p' (intervalRightProj ℓ ℓ' v)) := by
            rw [hgu, hgv]
            exact congrArg₂ (· + ·) (congrArg _ hgm_l) (congrArg (dist · _) hgm_r)
      _ ≤ (K₁ : ℝ) * dist (intervalLeftProj ℓ ℓ' u) (intervalLeftProj ℓ ℓ' m) +
            (K₂ : ℝ) * dist (intervalRightProj ℓ ℓ' m) (intervalRightProj ℓ ℓ' v) :=
            add_le_add (lipschitzWith_iff_dist_le_mul.mp hp _ _)
              (lipschitzWith_iff_dist_le_mul.mp hp' _ _)
      _ = (K₁ : ℝ) * ((ℓ : ℝ) - u.1) + (K₂ : ℝ) * (v.1 - (ℓ : ℝ)) := by rw [hd_um, hd_mv]
      _ ≤ (K : ℝ) * ((ℓ : ℝ) - u.1) + (K : ℝ) * (v.1 - (ℓ : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_right hK₁ (sub_nonneg.mpr hu))
              (mul_le_mul_of_nonneg_right hK₂ (sub_nonneg.mpr hv))
      _ = (K : ℝ) * (v.1 - u.1) := by ring
      _ = (K : ℝ) * dist u v := by rw [hd_uv]
  rcases le_total s.1 (ℓ : ℝ) with hs | hs <;> rcases le_total t.1 (ℓ : ℝ) with ht | ht
  · rw [intervalGlueFun_of_le hs, intervalGlueFun_of_le ht]
    calc dist (p (intervalLeftProj ℓ ℓ' s)) (p (intervalLeftProj ℓ ℓ' t))
      _ ≤ (K₁ : ℝ) * dist (intervalLeftProj ℓ ℓ' s) (intervalLeftProj ℓ ℓ' t) :=
          lipschitzWith_iff_dist_le_mul.mp hp _ _
      _ ≤ (K₁ : ℝ) * (1 * dist s t) :=
          mul_le_mul_of_nonneg_left
            (lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_intervalLeftProj ℓ ℓ') s t)
            K₁.coe_nonneg
      _ = (K₁ : ℝ) * dist s t := by ring
      _ ≤ (K : ℝ) * dist s t := mul_le_mul_of_nonneg_right hK₁ dist_nonneg
  · exact hmid_case hs ht
  · rw [dist_comm, dist_comm s t]
    exact hmid_case ht hs
  · rw [intervalGlueFun_of_ge hcompat hs, intervalGlueFun_of_ge hcompat ht]
    calc dist (p' (intervalRightProj ℓ ℓ' s)) (p' (intervalRightProj ℓ ℓ' t))
      _ ≤ (K₂ : ℝ) * dist (intervalRightProj ℓ ℓ' s) (intervalRightProj ℓ ℓ' t) :=
          lipschitzWith_iff_dist_le_mul.mp hp' _ _
      _ ≤ (K₂ : ℝ) * (1 * dist s t) :=
          mul_le_mul_of_nonneg_left
            (lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_intervalRightProj ℓ ℓ') s t)
            K₂.coe_nonneg
      _ = (K₂ : ℝ) * dist s t := by ring
      _ ≤ (K : ℝ) * dist s t := mul_le_mul_of_nonneg_right hK₂ dist_nonneg

/-- Pointwise gluing preserves Lipschitz continuity when endpoints match. -/
lemma isLipschitzFun_intervalGlueFun {A : Type u} [PseudoMetricSpace A] {ℓ ℓ' : ℝ≥0}
    {p : IntervalSubtype ℓ → A} {p' : IntervalSubtype ℓ' → A}
    (hp : IsLipschitzFun p) (hp' : IsLipschitzFun p')
    (hcompat : p (intervalEnd ℓ) = p' (intervalZero ℓ')) :
    IsLipschitzFun (intervalGlueFun p p') := by
  obtain ⟨K₁, hK₁⟩ := hp
  obtain ⟨K₂, hK₂⟩ := hp'
  exact ⟨max K₁ K₂, lipschitzWith_intervalGlueFun hK₁ hK₂ hcompat⟩

/-- The Lipschitz stream presheaf `lipschitzPresheaf A` assigning `LipschitzStream A ℓ` to
duration `ℓ`. -/
@[expose] def lipschitzPresheaf (A : Type u) [PseudoMetricSpace A] : IntPresheaf.{u} where
  obj x := LipschitzStream A x.unop.length
  map f :=
    ↾fun s ↦
      ⟨fun t ↦ s.1 (intervalIncl (IntervalHom.phase f.unop) (IntervalHom.le f.unop) t),
        s.2.comp ((isLipschitzFun_iff _).mpr
          ⟨1, lipschitzWith_intervalIncl (IntervalHom.phase f.unop) (IntervalHom.le f.unop)⟩)⟩
  map_id x := by
    ext (s : LipschitzStream A x.unop.length) t
    exact congrArg s.1 (Subtype.ext (by
      rw [intervalIncl_val, unop_id, IntervalHom.id_phase_cat, NNReal.coe_zero, zero_add]))
  map_comp f g := ConcreteCategory.hom_ext _ _ fun s ↦ LipschitzStream.ext fun t ↦
    congrArg s.1 (intervalIncl_comp (IntervalHom.phase f.unop) (IntervalHom.le f.unop)
      (IntervalHom.phase g.unop) (IntervalHom.le g.unop) t).symm

lemma lipschitzPresheaf_obj (A : Type u) [PseudoMetricSpace A] (x : IntervalCatᵒᵖ) :
    (lipschitzPresheaf A).obj x = LipschitzStream A x.unop.length := by rfl

@[simp]
lemma lipschitzPresheaf_map_apply (A : Type u) [PseudoMetricSpace A] {x y : IntervalCatᵒᵖ}
    (f : x ⟶ y) (s : LipschitzStream A x.unop.length) (t : IntervalSubtype y.unop.length) :
    ((lipschitzPresheaf A).map f s).1 t =
      s.1 (intervalIncl (IntervalHom.phase f.unop) (IntervalHom.le f.unop) t) := by rfl

@[simp]
lemma lipschitzPresheaf_compatible_iff (A : Type u) [PseudoMetricSpace A] {ℓ ℓ' : ℝ≥0}
    (p : LipschitzStream A ℓ) (p' : LipschitzStream A ℓ') :
    (lipschitzPresheaf A).Compatible p p' ↔ p.1 (intervalEnd ℓ) = p'.1 (intervalZero ℓ') :=
  interval_compatible_iff (P := lipschitzPresheaf A)
    (fun {ℓ₀} s t ↦ (s : LipschitzStream A ℓ₀).1 t)
    (fun h ↦ LipschitzStream.ext fun t ↦ by rw [intervalZero_eq_zero (t := t)]; exact h)
    (fun _ _ _ ↦ rfl) p p'

/-- Compatible Lipschitz streams on `[0, ℓ]` and `[0, ℓ']` glue uniquely to a Lipschitz stream
on `[0, ℓ + ℓ']`. -/
instance instIsIntSheafLipschitzPresheaf (A : Type u) [PseudoMetricSpace A] :
    IsIntSheaf (lipschitzPresheaf A) where
  existsUnique_glue {ℓ ℓ' p p'} hcompat := by
    let p₀ : LipschitzStream A ℓ := p
    let p₀' : LipschitzStream A ℓ' := p'
    have hc : p₀.1 (intervalEnd ℓ) = p₀'.1 (intervalZero ℓ') :=
      (lipschitzPresheaf_compatible_iff A p₀ p₀').mp hcompat
    refine ⟨⟨intervalGlueFun p₀.1 p₀'.1, isLipschitzFun_intervalGlueFun p₀.2 p₀'.2 hc⟩,
      ⟨LipschitzStream.ext (intervalGlueFun_leftIncl p₀.1 p₀'.1),
        LipschitzStream.ext (intervalGlueFun_rightIncl p₀.1 p₀'.1 hc)⟩,
      fun q ⟨hql, hqr⟩ ↦ LipschitzStream.ext fun t ↦ congrFun (intervalGlueFun_unique p₀.1 p₀'.1
        (q : LipschitzStream A (ℓ + ℓ')).1
        (fun s ↦ congrArg (fun f : LipschitzStream A ℓ ↦ f.1 s) hql)
        (fun s ↦ congrArg (fun f : LipschitzStream A ℓ' ↦ f.1 s) hqr)) t⟩

/-- The $\mathsf{Int}$-sheaf $\mathsf{LCont}_A$ of Lipschitz continuous streams of type `A`. -/
@[expose] def lipschitzSheaf (A : Type u) [PseudoMetricSpace A] : IntSheaf.{u} :=
  IntSheaf.mk (lipschitzPresheaf A)

lemma lipschitzSheaf_def (A : Type u) [PseudoMetricSpace A] :
    lipschitzSheaf A = IntSheaf.mk (lipschitzPresheaf A) := by rfl

lemma lipschitzSheaf_obj (A : Type u) [PseudoMetricSpace A] :
    (lipschitzSheaf A).obj = lipschitzPresheaf A := by rfl

@[simp]
lemma lipschitzSheaf_obj_obj (A : Type u) [PseudoMetricSpace A] (x : IntervalCatᵒᵖ) :
    (lipschitzSheaf A).obj.obj x = LipschitzStream A x.unop.length := by rfl

/-- Canonical inclusion morphism $\mathsf{LCont}_A \hookrightarrow \mathsf{Cont}_A$ viewing every
Lipschitz stream as a continuous stream. -/
def lipschitzToCont (A : Type u) [PseudoMetricSpace A] :
    lipschitzSheaf A ⟶ contSheaf A :=
  IntSheaf.homMk
    { app := fun x ↦ TypeCat.ofHom (X := (lipschitzSheaf A).obj.obj x)
        (Y := (contSheaf A).obj.obj x)
        fun (s : LipschitzStream A x.unop.length) ↦ s.toContinuousMap
      naturality := fun _ _ _ ↦ by
        ext (s : LipschitzStream A _)
        exact ContinuousMap.ext fun _ ↦ rfl }

lemma lipschitzToCont_def (A : Type u) [PseudoMetricSpace A] :
    lipschitzToCont A =
      IntSheaf.homMk
        { app := fun x ↦ TypeCat.ofHom (X := (lipschitzSheaf A).obj.obj x)
            (Y := (contSheaf A).obj.obj x)
            fun (s : LipschitzStream A x.unop.length) ↦ s.toContinuousMap
          naturality := fun _ _ _ ↦ by
            ext (s : LipschitzStream A _)
            exact ContinuousMap.ext fun _ ↦ rfl } := by rfl

@[simp]
lemma lipschitzToCont_app (A : Type u) [PseudoMetricSpace A] (x : IntervalCatᵒᵖ)
    (s : LipschitzStream A x.unop.length) :
    (lipschitzToCont A).hom.app x s = s.toContinuousMap := by rfl

lemma lipschitzToCont_app_apply (A : Type u) [PseudoMetricSpace A] (x : IntervalCatᵒᵖ)
    (s : LipschitzStream A x.unop.length) (t : IntervalSubtype x.unop.length) :
    (DFunLike.coe (F := C(IntervalSubtype x.unop.length, A))
      ((lipschitzToCont A).hom.app x s)) t = s.1 t := by rfl

/-- `lipschitzToCont A` is injective on every section type, exhibiting `lipschitzSheaf A` as a
subsheaf of `contSheaf A`. -/
theorem lipschitzToCont_injective (A : Type u) [PseudoMetricSpace A] (x : IntervalCatᵒᵖ) :
    Function.Injective ((lipschitzToCont A).hom.app x) := by
  intro s₁ s₂ h
  exact Subtype.ext (funext fun t ↦
    congrArg (fun f : C(IntervalSubtype x.unop.length, A) ↦ f t) h)

instance (A : Type u) [PseudoMetricSpace A] : Mono (lipschitzToCont A) where
  right_cancellation {Z} f g h := by
    apply IntSheaf.hom_ext; intro ℓ
    ext z
    exact lipschitzToCont_injective A _ (congrArg (fun m ↦ m.hom.app _ z) h)

/-- Postcomposition morphism $\mathsf{LCont}_f : \mathsf{LCont}_A \to \mathsf{LCont}_B$ induced by
a Lipschitz function `f : A → B`. -/
def lipschitzMap {A B : Type u} [PseudoMetricSpace A] [PseudoMetricSpace B]
    {f : A → B} (hf : IsLipschitzFun f) :
    lipschitzSheaf A ⟶ lipschitzSheaf B :=
  IntSheaf.homMk
    { app := fun x ↦ TypeCat.ofHom (X := (lipschitzSheaf A).obj.obj x)
        (Y := (lipschitzSheaf B).obj.obj x)
        fun (s : LipschitzStream A x.unop.length) ↦ ⟨f ∘ s.1, hf.comp s.2⟩
      naturality := fun _ _ _ ↦ by
        ext (s : LipschitzStream A _)
        exact Subtype.ext rfl }

lemma lipschitzMap_def {A B : Type u} [PseudoMetricSpace A] [PseudoMetricSpace B]
    {f : A → B} (hf : IsLipschitzFun f) :
    lipschitzMap hf =
      IntSheaf.homMk
        { app := fun x ↦ TypeCat.ofHom (X := (lipschitzSheaf A).obj.obj x)
            (Y := (lipschitzSheaf B).obj.obj x)
            fun (s : LipschitzStream A x.unop.length) ↦ ⟨f ∘ s.1, hf.comp s.2⟩
          naturality := fun _ _ _ ↦ by
            ext (s : LipschitzStream A _)
            exact Subtype.ext rfl } := by rfl

@[simp]
lemma lipschitzMap_app_apply {A B : Type u} [PseudoMetricSpace A] [PseudoMetricSpace B]
    {f : A → B} (hf : IsLipschitzFun f) (x : IntervalCatᵒᵖ)
    (s : LipschitzStream A x.unop.length) (t : IntervalSubtype x.unop.length) :
    ((lipschitzMap hf).hom.app x s).1 t = f (s.1 t) := by rfl

@[simp]
lemma lipschitzMap_id (A : Type u) [PseudoMetricSpace A] :
    lipschitzMap (IsLipschitzFun.id A) = 𝟙 (lipschitzSheaf A) := by
  apply IntSheaf.hom_ext; intro ℓ
  ext (s : LipschitzStream A ℓ)
  exact Subtype.ext rfl

lemma lipschitzMap_comp {A B C : Type u} [PseudoMetricSpace A] [PseudoMetricSpace B]
    [PseudoMetricSpace C] {f : A → B} {g : B → C}
    (hf : IsLipschitzFun f) (hg : IsLipschitzFun g) :
    lipschitzMap (hg.comp hf) = lipschitzMap hf ≫ lipschitzMap hg := by
  apply IntSheaf.hom_ext; intro ℓ
  ext (s : LipschitzStream A ℓ)
  exact Subtype.ext rfl

/-- Natural isomorphism
$\mathsf{LCont}_A \otimes \mathsf{LCont}_B \cong \mathsf{LCont}_{A \times B}$. -/
def lipschitzProdIso (A B : Type u) [PseudoMetricSpace A] [PseudoMetricSpace B] :
    lipschitzSheaf A ⊗ lipschitzSheaf B ≅ lipschitzSheaf (A × B) where
  hom := IntSheaf.homMk
    { app := fun x ↦ TypeCat.ofHom (X := (lipschitzSheaf A ⊗ lipschitzSheaf B).obj.obj x)
        (Y := (lipschitzSheaf (A × B)).obj.obj x)
        fun (p : LipschitzStream A x.unop.length × LipschitzStream B x.unop.length) ↦
          ⟨fun t ↦ (p.1.1 t, p.2.1 t), p.1.2.prodMk p.2.2⟩
      naturality := fun _ _ _ ↦ by
        ext (p : LipschitzStream A _ × LipschitzStream B _)
        exact Subtype.ext rfl }
  inv := IntSheaf.homMk
    { app := fun x ↦ TypeCat.ofHom (X := (lipschitzSheaf (A × B)).obj.obj x)
        (Y := (lipschitzSheaf A ⊗ lipschitzSheaf B).obj.obj x)
        fun (s : LipschitzStream (A × B) x.unop.length) ↦
          (⟨Prod.fst ∘ s.1, IsLipschitzFun.fst.comp s.2⟩,
            ⟨Prod.snd ∘ s.1, IsLipschitzFun.snd.comp s.2⟩)
      naturality := fun _ _ _ ↦ by
        ext (s : LipschitzStream (A × B) _)
        exact _root_.Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
  hom_inv_id := by
    apply IntSheaf.hom_ext; intro ℓ
    ext (p : LipschitzStream A ℓ × LipschitzStream B ℓ)
    exact _root_.Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  inv_hom_id := by
    apply IntSheaf.hom_ext; intro ℓ
    ext (s : LipschitzStream (A × B) ℓ)
    exact Subtype.ext rfl

@[simp]
lemma lipschitzProdIso_hom_app_apply (A B : Type u) [PseudoMetricSpace A] [PseudoMetricSpace B]
    (x : IntervalCatᵒᵖ)
    (p : LipschitzStream A x.unop.length × LipschitzStream B x.unop.length)
    (t : IntervalSubtype x.unop.length) :
    ((lipschitzProdIso A B).hom.hom.app x p).1 t = (p.1.1 t, p.2.1 t) := by rfl

@[simp]
lemma lipschitzProdIso_inv_app_apply (A B : Type u) [PseudoMetricSpace A] [PseudoMetricSpace B]
    (x : IntervalCatᵒᵖ) (s : LipschitzStream (A × B) x.unop.length) :
    (lipschitzProdIso A B).inv.hom.app x s =
      (⟨Prod.fst ∘ s.1, IsLipschitzFun.fst.comp s.2⟩,
        ⟨Prod.snd ∘ s.1, IsLipschitzFun.snd.comp s.2⟩) := by rfl

/-- Finite dependent product isomorphism
$\prod_{i \in \iota} \mathsf{LCont}_{F(i)} \cong \mathsf{LCont}_{\prod_{i \in \iota} F(i)}$. -/
def lipschitzDepPiIso {ι : Type u} [Fintype ι] (F : ι → Type u) [∀ i, PseudoMetricSpace (F i)] :
    IntSheaf.piSheaf (fun i ↦ lipschitzSheaf (F i)) ≅ lipschitzSheaf (∀ i, F i) where
  hom := IntSheaf.homMk
    { app := fun x ↦ TypeCat.ofHom
        (X := (IntSheaf.piSheaf (fun i ↦ lipschitzSheaf (F i))).obj.obj x)
        (Y := (lipschitzSheaf (∀ i, F i)).obj.obj x)
        fun (p : ∀ i, LipschitzStream (F i) x.unop.length) ↦
          ⟨fun t i ↦ (p i).1 t, IsLipschitzFun.pi (fun i ↦ (p i).2)⟩
      naturality := fun _ _ _ ↦ by
        ext (p : ∀ i, LipschitzStream (F i) _)
        exact Subtype.ext rfl }
  inv := IntSheaf.homMk
    { app := fun x ↦ TypeCat.ofHom
        (X := (lipschitzSheaf (∀ i, F i)).obj.obj x)
        (Y := (IntSheaf.piSheaf (fun i ↦ lipschitzSheaf (F i))).obj.obj x)
        fun (s : LipschitzStream (∀ i, F i) x.unop.length) i ↦
          ⟨fun t ↦ s.1 t i, (IsLipschitzFun.eval i).comp s.2⟩
      naturality := fun _ _ _ ↦ by
        ext (s : LipschitzStream (∀ i, F i) _)
        funext i
        exact Subtype.ext rfl }
  hom_inv_id := by
    apply IntSheaf.hom_ext; intro ℓ
    ext (p : ∀ i, LipschitzStream (F i) ℓ)
    funext i
    exact Subtype.ext rfl
  inv_hom_id := by
    apply IntSheaf.hom_ext; intro ℓ
    ext (s : LipschitzStream (∀ i, F i) ℓ)
    exact Subtype.ext rfl

/-- Finite power isomorphism
$\prod_{i \in \iota} \mathsf{LCont}_A \cong \mathsf{LCont}_{A^\iota}$. -/
def lipschitzPiIso {ι : Type u} [Fintype ι] (A : Type u) [PseudoMetricSpace A] :
    IntSheaf.piSheaf (fun _ : ι ↦ lipschitzSheaf A) ≅ lipschitzSheaf (ι → A) :=
  lipschitzDepPiIso (fun _ : ι ↦ A)

@[simp]
lemma lipschitzPiIso_hom_app_apply {ι : Type u} [Fintype ι] (A : Type u) [PseudoMetricSpace A]
    (x : IntervalCatᵒᵖ) (p : ι → LipschitzStream A x.unop.length)
    (t : IntervalSubtype x.unop.length) (i : ι) :
    ((lipschitzPiIso A).hom.hom.app x p).1 t i = (p i).1 t := by rfl

@[simp]
lemma lipschitzPiIso_inv_app_apply {ι : Type u} [Fintype ι] (A : Type u) [PseudoMetricSpace A]
    (x : IntervalCatᵒᵖ) (s : LipschitzStream (ι → A) x.unop.length) (i : ι)
    (t : IntervalSubtype x.unop.length) :
    ((lipschitzPiIso A).inv.hom.app x s i).1 t = s.1 t i := by rfl

/-- Categorical finite product isomorphism
$(\prod_{i \in \iota} \mathsf{LCont}_A) \cong \mathsf{LCont}_{A^\iota}$. -/
def lipschitzPiLimitIso {ι : Type u} [Fintype ι] (A : Type u) [PseudoMetricSpace A] :
    (∏ᶜ fun _ : ι ↦ lipschitzSheaf A) ≅ lipschitzSheaf (ι → A) :=
  IntSheaf.piIsoPiSheaf (fun _ : ι ↦ lipschitzSheaf A) ≪≫ lipschitzPiIso A

end LipschitzStreams

end Papers.arxiv_2005_04715
