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
public import Papers.arxiv_2005_04715.LipschitzStreams

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Order.Compact

/-!
# Strictly Positive Lipschitz Streams and the Logarithm Sheaf Morphism

This module formalizes strictly positive Lipschitz streams `PosLipschitzStream`, the
$\mathsf{Int}$-sheaf `posLipschitzSheaf`, inclusions into `lipschitzSheaf ℝ≥0` and
`lipschitzSheaf ℝ`, the logarithm sheaf morphism `posLipschitzLog`, and the counterexample
`log_nnreal_not_continuous` for Definition  from Chapter 4 of G. Zardini,
D. I. Spivak, A. Censi, and E. Frazzoli, *A Compositional Sheaf-Theoretic Framework for
Event-Based Systems (Extended Version)* (`arXiv:2005.04715v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2005_04715.PosLipschitzStream`,
  `Papers.arxiv_2005_04715.posLipschitzPresheaf`,
  `Papers.arxiv_2005_04715.instIsIntSheafPosLipschitzPresheaf`,
  `Papers.arxiv_2005_04715.posLipschitzSheaf`: strictly positive Lipschitz streams
  $\mathsf{LCont}_{>0}$ and their $\mathsf{Int}$-sheaf structure.
* `Papers.arxiv_2005_04715.posLipschitzToNNReal`,
  `Papers.arxiv_2005_04715.posLipschitzToReal`,
  `Papers.arxiv_2005_04715.posLipschitzLog`,
  `Papers.arxiv_2005_04715.posLipschitzLog_injective`: canonical inclusions and the logarithm
  sheaf morphism $\log : \mathsf{LCont}_{>0} \to \mathsf{LCont}_{\mathbb{R}}$.
* `Papers.arxiv_2005_04715.nnrealIdStream`,
  `Papers.arxiv_2005_04715.log_nnreal_not_continuous`: counterexample showing `Real.log` fails to
  be continuous on all of $\mathsf{LCont}_{\mathbb{R}_{\ge 0}}$.

## Source correspondence

* Section 4.1 & 4.4, Definitions  and
  (`chapters/40_examples.tex` lines 58–81, 178–195): `PosLipschitzStream`,
  `posLipschitzPresheaf`, `instIsIntSheafPosLipschitzPresheaf`, `posLipschitzSheaf`,
  `posLipschitzToNNReal`, `posLipschitzToReal`, `posLipschitzLog`, `log_nnreal_not_continuous`.

## Formalization Notes

* In Definition  (`chapters/40_examples.tex` lines 60–67), the pixel stage
  $P_1$ is written as an $(\mathsf{LCont}_{\mathbb{R}_{\ge 0}}, \mathsf{LCont}_{\mathbb{R}})$
  machine with state sheaf $A(\ell) = \{a : \tilde{\ell} \to \mathbb{R} \mid a \text{ Lipschitz}\}$
  and $\mathrm{out}(a) = \log(a)$. Neither an unrestricted Lipschitz stream
  $a : \tilde{\ell} \to \mathbb{R}$ nor a non-negative Lipschitz stream
  $a : \tilde{\ell} \to \mathbb{R}_{\ge 0}$ has a continuous or Lipschitz logarithm at zeros:
  `nnrealIdStream` ($t \mapsto t$ on $[0, 1]$) is $1$-Lipschitz into $\mathbb{R}_{\ge 0}$, yet
  $t \mapsto \log(t)$ is discontinuous at $0$ (`log_nnreal_not_continuous`). Restricting to the
  subsheaf `posLipschitzSheaf` of strictly positive Lipschitz streams ($a(t) > 0$ on compact
  $[0, \ell]$) yields a well-defined sheaf morphism `posLipschitzLog : posLipschitzSheaf ⟶
  lipschitzSheaf ℝ` as well as inclusions into both `lipschitzSheaf ℝ≥0` and `lipschitzSheaf ℝ`.
-/

public section

noncomputable section

open scoped NNReal Topology

namespace Papers.arxiv_2005_04715

open CategoryTheory CategoryTheory.Limits Opposite

/-! ### 1. Positive Lipschitz Streams and the Logarithm Sheaf Morphism -/

section PositiveLipschitzStreams

/-- A length-`ℓ` strictly positive Lipschitz stream `f : IntervalSubtype ℓ → ℝ` with `f t > 0`
for all `t ∈ [0, ℓ]`. -/
@[expose] def PosLipschitzStream (ℓ : ℝ≥0) : Type :=
  { f : IntervalSubtype ℓ → ℝ // (∀ t, 0 < f t) ∧ IsLipschitzFun f }

lemma posLipschitzStream_def (ℓ : ℝ≥0) :
    PosLipschitzStream ℓ = { f : IntervalSubtype ℓ → ℝ // (∀ t, 0 < f t) ∧ IsLipschitzFun f } :=
  rfl

namespace PosLipschitzStream

@[ext]
lemma ext {ℓ : ℝ≥0} {f g : PosLipschitzStream ℓ} (h : ∀ t, f.1 t = g.1 t) : f = g :=
  Subtype.ext (funext h)

@[simp]
lemma mk_val {ℓ : ℝ≥0} (f : IntervalSubtype ℓ → ℝ) (hf : (∀ t, 0 < f t) ∧ IsLipschitzFun f) :
    (⟨f, hf⟩ : PosLipschitzStream ℓ).1 = f := by rfl

@[simp]
lemma val_mk {ℓ : ℝ≥0} (f : PosLipschitzStream ℓ) :
    (⟨f.1, f.2⟩ : PosLipschitzStream ℓ) = f := by rfl

lemma pos {ℓ : ℝ≥0} (f : PosLipschitzStream ℓ) (t : IntervalSubtype ℓ) : 0 < f.1 t :=
  f.2.1 t

lemma isLipschitz {ℓ : ℝ≥0} (f : PosLipschitzStream ℓ) : IsLipschitzFun f.1 :=
  f.2.2

lemma continuous {ℓ : ℝ≥0} (f : PosLipschitzStream ℓ) : Continuous f.1 :=
  f.2.2.continuous

/-- Constant strictly positive Lipschitz stream `t ↦ c` for `c > 0`. -/
def const (c : ℝ) (hc : 0 < c) (ℓ : ℝ≥0) : PosLipschitzStream ℓ :=
  ⟨fun _ ↦ c, ⟨fun _ ↦ hc, IsLipschitzFun.const c⟩⟩

@[simp]
lemma const_apply (c : ℝ) (hc : 0 < c) (ℓ : ℝ≥0) (t : IntervalSubtype ℓ) :
    (const c hc ℓ).1 t = c := by rfl

/-- Forgets strict positivity to view `f` as a real-valued Lipschitz stream. -/
def toLipschitzStream {ℓ : ℝ≥0} (f : PosLipschitzStream ℓ) : LipschitzStream ℝ ℓ :=
  ⟨f.1, f.2.2⟩

@[simp]
lemma toLipschitzStream_apply {ℓ : ℝ≥0} (f : PosLipschitzStream ℓ) (t : IntervalSubtype ℓ) :
    f.toLipschitzStream.1 t = f.1 t := by rfl

/-- Coerces a strictly positive Lipschitz stream into a non-negative Lipschitz stream. -/
def toNNRealLipschitzStream {ℓ : ℝ≥0} (f : PosLipschitzStream ℓ) : LipschitzStream ℝ≥0 ℓ :=
  let hlip := (isLipschitzFun_iff f.1).mp f.2.2
  ⟨fun t ↦ ⟨f.1 t, (f.2.1 t).le⟩, (isLipschitzFun_iff _).mpr ⟨hlip.choose, hlip.choose_spec⟩⟩

@[simp]
lemma toNNRealLipschitzStream_apply {ℓ : ℝ≥0} (f : PosLipschitzStream ℓ) (t : IntervalSubtype ℓ) :
    (f.toNNRealLipschitzStream.1 t : ℝ) = f.1 t := by rfl

end PosLipschitzStream

/-- The presheaf `posLipschitzPresheaf` of strictly positive Lipschitz streams. -/
@[expose] def posLipschitzPresheaf : IntPresheaf.{0} where
  obj x := PosLipschitzStream x.unop.length
  map f :=
    ↾fun s ↦
      ⟨fun t ↦ s.1 (intervalIncl (IntervalHom.phase f.unop) (IntervalHom.le f.unop) t),
        ⟨fun _ ↦ s.2.1 _,
          s.2.2.comp ((isLipschitzFun_iff _).mpr
            ⟨1, lipschitzWith_intervalIncl (IntervalHom.phase f.unop) (IntervalHom.le f.unop)⟩)⟩⟩
  map_id x := by
    ext (s : PosLipschitzStream x.unop.length) t
    exact congrArg s.1 (Subtype.ext (by
      rw [intervalIncl_val, unop_id, IntervalHom.id_phase_cat, NNReal.coe_zero, zero_add]))
  map_comp f g := ConcreteCategory.hom_ext _ _ fun s ↦ PosLipschitzStream.ext fun t ↦
    congrArg s.1 (intervalIncl_comp (IntervalHom.phase f.unop) (IntervalHom.le f.unop)
      (IntervalHom.phase g.unop) (IntervalHom.le g.unop) t).symm

lemma posLipschitzPresheaf_obj (x : IntervalCatᵒᵖ) :
    posLipschitzPresheaf.obj x = PosLipschitzStream x.unop.length := by rfl

@[simp]
lemma posLipschitzPresheaf_map_apply {x y : IntervalCatᵒᵖ} (f : x ⟶ y)
    (s : PosLipschitzStream x.unop.length) (t : IntervalSubtype y.unop.length) :
    (posLipschitzPresheaf.map f s).1 t =
      s.1 (intervalIncl (IntervalHom.phase f.unop) (IntervalHom.le f.unop) t) := by rfl

@[simp]
lemma posLipschitzPresheaf_compatible_iff {ℓ ℓ' : ℝ≥0}
    (p : PosLipschitzStream ℓ) (p' : PosLipschitzStream ℓ') :
    posLipschitzPresheaf.Compatible p p' ↔ p.1 (intervalEnd ℓ) = p'.1 (intervalZero ℓ') :=
  interval_compatible_iff (P := posLipschitzPresheaf)
    (fun {ℓ₀} s t ↦ (s : PosLipschitzStream ℓ₀).1 t)
    (fun h ↦ PosLipschitzStream.ext fun t ↦ by rw [intervalZero_eq_zero (t := t)]; exact h)
    (fun _ _ _ ↦ rfl) p p'

/-- Compatible strictly positive Lipschitz streams on `[0, ℓ]` and `[0, ℓ']` glue uniquely to a
strictly positive Lipschitz stream on `[0, ℓ + ℓ']`. -/
instance instIsIntSheafPosLipschitzPresheaf : IsIntSheaf posLipschitzPresheaf where
  existsUnique_glue {ℓ ℓ' p p'} hcompat := by
    let p₀ : PosLipschitzStream ℓ := p
    let p₀' : PosLipschitzStream ℓ' := p'
    have hc : p₀.1 (intervalEnd ℓ) = p₀'.1 (intervalZero ℓ') :=
      (posLipschitzPresheaf_compatible_iff p₀ p₀').mp hcompat
    have hpos : ∀ t : IntervalSubtype (ℓ + ℓ'), 0 < intervalGlueFun p₀.1 p₀'.1 t := by
      intro t
      by_cases hle : t.1 ≤ (ℓ : ℝ)
      · rw [intervalGlueFun_of_le hle]; exact p₀.2.1 _
      · rw [intervalGlueFun_of_ge hc (le_of_not_ge hle)]; exact p₀'.2.1 _
    refine ⟨⟨intervalGlueFun p₀.1 p₀'.1,
        ⟨hpos, isLipschitzFun_intervalGlueFun p₀.2.2 p₀'.2.2 hc⟩⟩,
      ⟨PosLipschitzStream.ext (intervalGlueFun_leftIncl p₀.1 p₀'.1),
        PosLipschitzStream.ext (intervalGlueFun_rightIncl p₀.1 p₀'.1 hc)⟩,
      fun q ⟨hql, hqr⟩ ↦ PosLipschitzStream.ext fun t ↦ congrFun (intervalGlueFun_unique p₀.1 p₀'.1
        (q : PosLipschitzStream (ℓ + ℓ')).1
        (fun s ↦ congrArg (fun f : PosLipschitzStream ℓ ↦ f.1 s) hql)
        (fun s ↦ congrArg (fun f : PosLipschitzStream ℓ' ↦ f.1 s) hqr)) t⟩

/-- The $\mathsf{Int}$-sheaf $\mathsf{LCont}_{>0}$ of strictly positive Lipschitz streams. -/
@[expose] def posLipschitzSheaf : IntSheaf.{0} :=
  IntSheaf.mk posLipschitzPresheaf

lemma posLipschitzSheaf_def :
    posLipschitzSheaf = IntSheaf.mk posLipschitzPresheaf := by rfl

lemma posLipschitzSheaf_obj :
    posLipschitzSheaf.obj = posLipschitzPresheaf := by rfl

@[simp]
lemma posLipschitzSheaf_obj_obj (x : IntervalCatᵒᵖ) :
    posLipschitzSheaf.obj.obj x = PosLipschitzStream x.unop.length := by rfl

/-- Canonical inclusion `posLipschitzSheaf ⟶ lipschitzSheaf ℝ≥0`. -/
def posLipschitzToNNReal : posLipschitzSheaf ⟶ lipschitzSheaf ℝ≥0 :=
  IntSheaf.homMk
    { app := fun x ↦ TypeCat.ofHom (X := posLipschitzSheaf.obj.obj x)
        (Y := (lipschitzSheaf ℝ≥0).obj.obj x)
        fun (s : PosLipschitzStream x.unop.length) ↦ s.toNNRealLipschitzStream
      naturality := fun _ _ _ ↦ by
        ext (s : PosLipschitzStream _)
        exact Subtype.ext rfl }

lemma posLipschitzToNNReal_def :
    posLipschitzToNNReal =
      IntSheaf.homMk
        { app := fun x ↦ TypeCat.ofHom (X := posLipschitzSheaf.obj.obj x)
            (Y := (lipschitzSheaf ℝ≥0).obj.obj x)
            fun (s : PosLipschitzStream x.unop.length) ↦ s.toNNRealLipschitzStream
          naturality := fun _ _ _ ↦ by
            ext (s : PosLipschitzStream _)
            exact Subtype.ext rfl } := by rfl

@[simp]
lemma posLipschitzToNNReal_app_apply (x : IntervalCatᵒᵖ) (s : PosLipschitzStream x.unop.length)
    (t : IntervalSubtype x.unop.length) :
    ((posLipschitzToNNReal.hom.app x s).1 t : ℝ) = s.1 t := by rfl

/-- Canonical inclusion `posLipschitzSheaf ⟶ lipschitzSheaf ℝ`. -/
def posLipschitzToReal : posLipschitzSheaf ⟶ lipschitzSheaf ℝ :=
  IntSheaf.homMk
    { app := fun x ↦ TypeCat.ofHom (X := posLipschitzSheaf.obj.obj x)
        (Y := (lipschitzSheaf ℝ).obj.obj x)
        fun (s : PosLipschitzStream x.unop.length) ↦ s.toLipschitzStream
      naturality := fun _ _ _ ↦ by
        ext (s : PosLipschitzStream _)
        exact Subtype.ext rfl }

lemma posLipschitzToReal_def :
    posLipschitzToReal =
      IntSheaf.homMk
        { app := fun x ↦ TypeCat.ofHom (X := posLipschitzSheaf.obj.obj x)
            (Y := (lipschitzSheaf ℝ).obj.obj x)
            fun (s : PosLipschitzStream x.unop.length) ↦ s.toLipschitzStream
          naturality := fun _ _ _ ↦ by
            ext (s : PosLipschitzStream _)
            exact Subtype.ext rfl } := by rfl

@[simp]
lemma posLipschitzToReal_app_apply (x : IntervalCatᵒᵖ) (s : PosLipschitzStream x.unop.length)
    (t : IntervalSubtype x.unop.length) :
    (posLipschitzToReal.hom.app x s).1 t = s.1 t := by rfl

theorem posLipschitzToNNReal_injective (x : IntervalCatᵒᵖ) :
    Function.Injective (posLipschitzToNNReal.hom.app x) := by
  intro s₁ s₂ h
  apply Subtype.ext; funext t
  exact congrArg Subtype.val
    (congrFun (congrArg (fun f : LipschitzStream ℝ≥0 x.unop.length ↦ f.1) h) t)

theorem posLipschitzToReal_injective (x : IntervalCatᵒᵖ) :
    Function.Injective (posLipschitzToReal.hom.app x) := by
  intro s₁ s₂ h
  apply Subtype.ext; funext t
  exact congrFun (congrArg (fun f : LipschitzStream ℝ x.unop.length ↦ f.1) h) t

private lemma abs_log_sub_log_le_of_le {m x y : ℝ} (hm : 0 < m) (hx : m ≤ x) (hxy : x ≤ y) :
    |Real.log y - Real.log x| ≤ m⁻¹ * (y - x) := by
  have hderiv : ∀ z ∈ Set.Icc x y, HasDerivWithinAt Real.log z⁻¹ (Set.Icc x y) z := by
    intro z hz
    have hz0 : z ≠ 0 := ne_of_gt (lt_of_lt_of_le hm (le_trans hx hz.1))
    exact (Real.hasDerivAt_log hz0).hasDerivWithinAt
  have hbound : ∀ z ∈ Set.Ico x y, ‖z⁻¹‖ ≤ m⁻¹ := by
    intro z hz
    have hz_pos : 0 < z := lt_of_lt_of_le hm (le_trans hx hz.1)
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz_pos)]
    exact inv_anti₀ hm (le_trans hx hz.1)
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound y
    (Set.right_mem_Icc.mpr hxy)
  rwa [Real.norm_eq_abs] at hmv

private lemma abs_log_sub_log_le {m x y : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    |Real.log x - Real.log y| ≤ m⁻¹ * |x - y| := by
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (Real.log x) (Real.log y), abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact abs_log_sub_log_le_of_le hm hx hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact abs_log_sub_log_le_of_le hm hy hyx

private lemma exists_pos_lower_bound {ℓ : ℝ≥0} (f : PosLipschitzStream ℓ) :
    ∃ m : ℝ, 0 < m ∧ ∀ t : IntervalSubtype ℓ, m ≤ f.1 t := by
  have hcomp : IsCompact (Set.univ : Set (IntervalSubtype ℓ)) :=
    isCompact_iff_isCompact_univ.mp (isCompact_intervalSet ℓ)
  have hne : (Set.univ : Set (IntervalSubtype ℓ)).Nonempty :=
    ⟨intervalZero ℓ, Set.mem_univ _⟩
  obtain ⟨t₀, _, ht₀⟩ := hcomp.exists_isMinOn hne f.continuous.continuousOn
  exact ⟨f.1 t₀, f.2.1 t₀, fun t ↦ ht₀ (Set.mem_univ t)⟩

/-- The pointwise logarithm of a strictly positive Lipschitz stream is Lipschitz continuous. -/
lemma isLipschitzFun_log_pos {ℓ : ℝ≥0} (f : PosLipschitzStream ℓ) :
    IsLipschitzFun (fun t ↦ Real.log (f.1 t)) := by
  obtain ⟨m, hm, hmin⟩ := exists_pos_lower_bound f
  obtain ⟨K, hK⟩ := (isLipschitzFun_iff _).mp f.2.2
  let K' : ℝ≥0 := ⟨m⁻¹, inv_nonneg.mpr hm.le⟩ * K
  have hK'_coe : ((K' : ℝ≥0) : ℝ) = m⁻¹ * (K : ℝ) := NNReal.coe_mul _ K
  refine (isLipschitzFun_iff _).mpr ⟨K', lipschitzWith_iff_dist_le_mul.mpr fun s t ↦ ?_⟩
  calc dist (Real.log (f.1 s)) (Real.log (f.1 t))
    _ = |Real.log (f.1 s) - Real.log (f.1 t)| := Real.dist_eq _ _
    _ ≤ m⁻¹ * |f.1 s - f.1 t| := abs_log_sub_log_le hm (hmin s) (hmin t)
    _ = m⁻¹ * dist (f.1 s) (f.1 t) := by rw [Real.dist_eq]
    _ ≤ m⁻¹ * ((K : ℝ) * dist s t) :=
        mul_le_mul_of_nonneg_left (lipschitzWith_iff_dist_le_mul.mp hK s t)
          (inv_nonneg.mpr hm.le)
    _ = ((K' : ℝ≥0) : ℝ) * dist s t := by
        rw [hK'_coe]
        ring

/-- The logarithm sheaf morphism $\log : \mathsf{LCont}_{>0} \to \mathsf{LCont}_{\mathbb{R}}$
sending `f` to `t ↦ Real.log (f.1 t)`. -/
def posLipschitzLog : posLipschitzSheaf ⟶ lipschitzSheaf ℝ :=
  IntSheaf.homMk
    { app := fun x ↦ TypeCat.ofHom (X := posLipschitzSheaf.obj.obj x)
        (Y := (lipschitzSheaf ℝ).obj.obj x)
        fun (s : PosLipschitzStream x.unop.length) ↦
          ⟨fun t ↦ Real.log (s.1 t), isLipschitzFun_log_pos s⟩
      naturality := fun _ _ _ ↦ by
        ext (s : PosLipschitzStream _)
        exact Subtype.ext rfl }

lemma posLipschitzLog_def :
    posLipschitzLog =
      IntSheaf.homMk
        { app := fun x ↦ TypeCat.ofHom (X := posLipschitzSheaf.obj.obj x)
            (Y := (lipschitzSheaf ℝ).obj.obj x)
            fun (s : PosLipschitzStream x.unop.length) ↦
              ⟨fun t ↦ Real.log (s.1 t), isLipschitzFun_log_pos s⟩
          naturality := fun _ _ _ ↦ by
            ext (s : PosLipschitzStream _)
            exact Subtype.ext rfl } := by rfl

@[simp]
lemma posLipschitzLog_app_apply (x : IntervalCatᵒᵖ) (s : PosLipschitzStream x.unop.length)
    (t : IntervalSubtype x.unop.length) :
    (posLipschitzLog.hom.app x s).1 t = Real.log (s.1 t) := by rfl

theorem posLipschitzLog_injective (x : IntervalCatᵒᵖ) :
    Function.Injective (posLipschitzLog.hom.app x) := by
  intro s₁ s₂ h
  apply Subtype.ext; funext t
  have hlog : Real.log ((s₁ : PosLipschitzStream x.unop.length).1 t) =
      Real.log ((s₂ : PosLipschitzStream x.unop.length).1 t) :=
    congrFun (congrArg (fun f : LipschitzStream ℝ x.unop.length ↦ f.1) h) t
  calc (s₁ : PosLipschitzStream x.unop.length).1 t
    _ = Real.exp (Real.log ((s₁ : PosLipschitzStream x.unop.length).1 t)) :=
        (Real.exp_log ((s₁ : PosLipschitzStream x.unop.length).2.1 t)).symm
    _ = Real.exp (Real.log ((s₂ : PosLipschitzStream x.unop.length).1 t)) := by rw [hlog]
    _ = (s₂ : PosLipschitzStream x.unop.length).1 t :=
        Real.exp_log ((s₂ : PosLipschitzStream x.unop.length).2.1 t)

/-- The canonical identity stream `t ↦ ⟨t.1, t.2.1⟩` in `LipschitzStream ℝ≥0 1`. -/
def nnrealIdStream : LipschitzStream ℝ≥0 1 :=
  ⟨fun t ↦ ⟨t.1, t.2.1⟩,
    (isLipschitzFun_iff _).mpr ⟨1, lipschitzWith_iff_dist_le_mul.mpr fun _ _ ↦ by
      simp only [Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
      exact le_rfl⟩⟩

@[simp]
lemma nnrealIdStream_apply (t : IntervalSubtype 1) :
    (nnrealIdStream.1 t : ℝ) = t.1 := by rfl

/-- Erratum counterexample for : although `nnrealIdStream` (`t ↦ t` on
`[0, 1]`) lies in `LipschitzStream ℝ≥0 1`, `t ↦ Real.log (nnrealIdStream.1 t : ℝ)` is not
continuous on `IntervalSubtype 1` (even under Lean's totalized `Real.log 0 = 0`, since
`Real.log (1 / (n + 2)) → -∞` as `n → ∞`). -/
theorem log_nnreal_not_continuous :
    ¬ Continuous (fun t : IntervalSubtype 1 ↦ Real.log (nnrealIdStream.1 t : ℝ)) := by
  intro hcont
  let u : ℕ → IntervalSubtype 1 := fun n ↦
    ⟨1 / ((n : ℝ) + 2), by positivity, by
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact (div_le_one (by positivity)).mpr h1⟩
  have hu_tendsto : Filter.Tendsto u Filter.atTop (𝓝 (intervalZero 1)) := by
    rw [tendsto_subtype_rng]
    have hnat : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hnat
  have hlog_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ Real.log (nnrealIdStream.1 (u n) : ℝ))
        Filter.atTop (𝓝 0) := by
    have h0 : Real.log (nnrealIdStream.1 (intervalZero 1) : ℝ) = 0 := Real.log_zero
    rw [← h0]
    exact (hcont.tendsto (intervalZero 1)).comp hu_tendsto
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hlog_tendsto 1 zero_lt_one)
  have hN3 := hN (N + 3) (Nat.le_add_right N 3)
  rw [Real.dist_eq, sub_zero] at hN3
  have hlog_eq :
      Real.log (nnrealIdStream.1 (u (N + 3)) : ℝ) = - Real.log (((N + 3 : ℕ) : ℝ) + 2) := by
    change Real.log (1 / (((N + 3 : ℕ) : ℝ) + 2)) = _
    rw [one_div, Real.log_inv]
  rw [hlog_eq, abs_neg] at hN3
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    rw [Real.exp_neg] at h1
    have hmul : Real.exp (1 / 2 : ℝ) * (1 / 2) ≤
        Real.exp (1 / 2 : ℝ) * (Real.exp (1 / 2 : ℝ))⁻¹ :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at hmul
    linarith
  have hexp_lt : Real.exp 1 < ((N + 3 : ℕ) : ℝ) + 2 := by
    have hexp1 : Real.exp 1 ≤ 4 := by
      have hadd : (1 : ℝ) = 1 / 2 + 1 / 2 := by norm_num
      rw [hadd, Real.exp_add]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have h1_lt : 1 < Real.log (((N + 3 : ℕ) : ℝ) + 2) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (((N + 3 : ℕ) : ℝ) + 2) := Real.log_lt_log (Real.exp_pos 1) hexp_lt
  have hle_abs : Real.log (((N + 3 : ℕ) : ℝ) + 2) ≤ |Real.log (((N + 3 : ℕ) : ℝ) + 2)| :=
    le_abs_self _
  linarith

end PositiveLipschitzStreams

end Papers.arxiv_2005_04715
