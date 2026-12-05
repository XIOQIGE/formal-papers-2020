module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serge Bouc, "Germs in a poset",
   arXiv:2012.05171 (v1), https://arxiv.org/abs/2012.05171v1. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Order.UpperLower.Principal

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Bounds.OrderIso

/-!
# Germs, Cogerms, and Germ Extensions in Posets

This module formalizes the foundational definitions and first structural lemmas of Section 2 of
Serge Bouc, *"Germs in a poset"* (`arXiv:2012.05171v1`), under standard Lean axioms. It introduces
germ pairs, germs, unique cogerms in finite posets, order-dual cogerm symmetry, separation
inequalities for distinct germs, lower cones, detection, and germ extensions.

## Main declarations

- `Papers.arxiv_2012_05171.IsGermPair`, `Papers.arxiv_2012_05171.IsGerm`,
  `Papers.arxiv_2012_05171.germSet`, `Papers.arxiv_2012_05171.isGermPair_iff_disjointUnion`:
  germ pairs $(u, v)$, germs $u$, the set $\mathrm{Grm}(U)$ of germs of a poset $U$, and the
  disjoint-interval partition characterization.
- `Papers.arxiv_2012_05171.existsUnique_cogerm`, `Papers.arxiv_2012_05171.cogerm`,
  `Papers.arxiv_2012_05171.cogerm_spec_and_unique`: existence, uniqueness, and specification of
  the cogerm $v \ge u$ of a germ $u$ in a finite poset $U$.
- `Papers.arxiv_2012_05171.isGerm_of_isLUB_isGLB`,
  `Papers.arxiv_2012_05171.cogerm_of_isLUB_isGLB`,
  `Papers.arxiv_2012_05171.isGerm_and_cogerm_self`: self-cogerm criterion when
  $u = \mathrm{Sup}_U ]\,.\,, u[_U$ and $u = \mathrm{Inf}_U ]u, \,.\,[_U$.
- `Papers.arxiv_2012_05171.isGerm_toDual_cogerm`,
  `Papers.arxiv_2012_05171.cogerm_toDual_cogerm`,
  `Papers.arxiv_2012_05171.germOrderIsoDual`, `Papers.arxiv_2012_05171.germDualEquiv`:
  order-dual cogerm involution and canonical bijection
  $\mathrm{Grm}(U) \simeq \mathrm{Grm}(U^{\mathrm{op}})$.
- `Papers.arxiv_2012_05171.cogerm_lt_of_lt`, `Papers.arxiv_2012_05171.lt_of_le_cogerm`,
  `Papers.arxiv_2012_05171.cogerm_chain_of_lt`,
  `Papers.arxiv_2012_05171.cogerm_chain_of_le_cogerm`: separation inequalities for distinct
  germs and their cogerms in a finite poset.
- `Papers.arxiv_2012_05171.lowerCone`, `Papers.arxiv_2012_05171.principalLowerIn`,
  `Papers.arxiv_2012_05171.Detects`, `Papers.arxiv_2012_05171.IsGermExtension`,
  `Papers.arxiv_2012_05171.IsGermExtension.detects`,
  `Papers.arxiv_2012_05171.detects_of_isGermExtension`: lower cones $U_{\le B}$ and $U_{\le s}$,
  detection of $S$ by $U$, germ extensions $S = U \cup \mathrm{Grm}(S)$, and detection of every
  finite germ extension by its base.

## Source correspondence

- `main.tex` (Section 2, lines 390–442, `arXiv:2012.05171v1`):
  - : `Papers.arxiv_2012_05171.IsGermPair`, `Papers.arxiv_2012_05171.IsGerm`,
    `Papers.arxiv_2012_05171.isGermPair_iff_disjointUnion`
  - Unlabelled Lemma (lines 408–410): `Papers.arxiv_2012_05171.existsUnique_cogerm`
  - : `Papers.arxiv_2012_05171.cogerm`, `Papers.arxiv_2012_05171.germSet`,
    `Papers.arxiv_2012_05171.cogerm_spec_and_unique`,
    `Papers.arxiv_2012_05171.mem_germSet_iff_exists_isGermPair`
  - : `Papers.arxiv_2012_05171.isGerm_of_isLUB_isGLB`,
    `Papers.arxiv_2012_05171.cogerm_of_isLUB_isGLB`,
    `Papers.arxiv_2012_05171.isGerm_and_cogerm_self`
  - : `Papers.arxiv_2012_05171.isGerm_toDual_cogerm`,
    `Papers.arxiv_2012_05171.cogerm_toDual_cogerm`,
    `Papers.arxiv_2012_05171.isGerm_toDual_cogerm_spec`,
    `Papers.arxiv_2012_05171.germOrderIsoDual`, `Papers.arxiv_2012_05171.germDualEquiv`,
    `Papers.arxiv_2012_05171.germDualEquiv_apply`,
    `Papers.arxiv_2012_05171.germDualEquiv_symm_apply`
  - : `Papers.arxiv_2012_05171.cogerm_lt_of_lt`,
    `Papers.arxiv_2012_05171.lt_of_le_cogerm`,
    `Papers.arxiv_2012_05171.cogerm_chain_of_lt`,
    `Papers.arxiv_2012_05171.cogerm_chain_of_le_cogerm`
  - Unlabelled Definition and Notation (lines 431–437): `Papers.arxiv_2012_05171.lowerCone`,
    `Papers.arxiv_2012_05171.principalLowerIn`, `Papers.arxiv_2012_05171.Detects`,
    `Papers.arxiv_2012_05171.detects_iff_subset`, `Papers.arxiv_2012_05171.IsGermExtension`,
    `Papers.arxiv_2012_05171.isGermExtension_iff_union`
  - : `Papers.arxiv_2012_05171.IsGermExtension.detects`,
    `Papers.arxiv_2012_05171.detects_of_isGermExtension`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_05171

open OrderDual Set

section GermDefs

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- A pair `(u, v)` in a partial order `P` is a germ pair if `u ≤ v`, `u = \mathrm{Sup}_P ]., u[`,
`v = \mathrm{Inf}_P ]v, .[`, `[u, .[ = [u, v] \sqcup ]v, .[`, `]., v] = ]., u[ \sqcup [u, v]`, and
`[u, v]` is totally ordered. -/
def IsGermPair (u v : P) : Prop :=
  u ≤ v ∧ IsLUB (Set.Iio u) u ∧ IsGLB (Set.Ioi v) v ∧
    (∀ w : P, u ≤ w → w ≤ v ∨ v < w) ∧
    (∀ w : P, w ≤ v → w < u ∨ u ≤ w) ∧
    IsChain (· ≤ ·) (Set.Icc u v)

/-- Definitional unfolding of `IsGermPair`. -/
theorem isGermPair_def (u v : P) :
    IsGermPair u v = (u ≤ v ∧ IsLUB (Set.Iio u) u ∧ IsGLB (Set.Ioi v) v ∧
      (∀ w : P, u ≤ w → w ≤ v ∨ v < w) ∧
      (∀ w : P, w ≤ v → w < u ∨ u ≤ w) ∧
      IsChain (· ≤ ·) (Set.Icc u v)) := by rfl

/-- Logical characterization of `IsGermPair`. -/
theorem isGermPair_iff {u v : P} :
    IsGermPair u v ↔ u ≤ v ∧ IsLUB (Set.Iio u) u ∧ IsGLB (Set.Ioi v) v ∧
      (∀ w : P, u ≤ w → w ≤ v ∨ v < w) ∧
      (∀ w : P, w ≤ v → w < u ∨ u ≤ w) ∧
      IsChain (· ≤ ·) (Set.Icc u v) := by rfl

/-- Characterization of `IsGermPair` using set-union interval identities. -/
theorem isGermPair_iff_set {u v : P} :
    IsGermPair u v ↔ u ≤ v ∧ IsLUB (Set.Iio u) u ∧ IsGLB (Set.Ioi v) v ∧
      Set.Ici u = Set.Icc u v ∪ Set.Ioi v ∧
      Set.Iic v = Set.Iio u ∪ Set.Icc u v ∧
      IsChain (· ≤ ·) (Set.Icc u v) := by
  rw [isGermPair_iff]
  refine and_congr_right fun huv ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have h1 : (∀ w : P, u ≤ w → w ≤ v ∨ v < w) ↔ Set.Ici u = Set.Icc u v ∪ Set.Ioi v := by
    refine ⟨fun h ↦ Set.ext fun w ↦ ⟨fun hw ↦ ?_, ?_⟩, fun h w hw ↦ ?_⟩
    · rcases h w hw with hwv | hvw
      · exact Or.inl ⟨hw, hwv⟩
      · exact Or.inr hvw
    · rintro (⟨hw, _⟩ | hvw)
      · exact hw
      · exact huv.trans hvw.le
    · have : w ∈ Set.Icc u v ∪ Set.Ioi v := h ▸ hw
      rcases this with ⟨_, hwv⟩ | hvw
      · exact Or.inl hwv
      · exact Or.inr hvw
  have h2 : (∀ w : P, w ≤ v → w < u ∨ u ≤ w) ↔ Set.Iic v = Set.Iio u ∪ Set.Icc u v := by
    refine ⟨fun h ↦ Set.ext fun w ↦ ⟨fun hw ↦ ?_, ?_⟩, fun h w hw ↦ ?_⟩
    · rcases h w hw with hwu | huw
      · exact Or.inl hwu
      · exact Or.inr ⟨huw, hw⟩
    · rintro (hwu | ⟨_, hw⟩)
      · exact hwu.le.trans huv
      · exact hw
    · have : w ∈ Set.Iio u ∪ Set.Icc u v := h ▸ hw
      rcases this with hwu | ⟨huw, _⟩
      · exact Or.inl hwu
      · exact Or.inr huw
  rw [h1, h2]

/-- Disjoint-union interval characterization of `IsGermPair`: `u ≤ v`, `u = \mathrm{Sup}_P ]., u[`,
`v = \mathrm{Inf}_P ]v, .[`, `[u, .[ = [u, v] \sqcup ]v, .[`, `]., v] = ]., u[ \sqcup [u, v]`, and
`[u, v]` is totally ordered. -/
theorem isGermPair_iff_disjointUnion {u v : P} :
    IsGermPair u v ↔ u ≤ v ∧ IsLUB (Set.Iio u) u ∧ IsGLB (Set.Ioi v) v ∧
      (Set.Ici u = Set.Icc u v ∪ Set.Ioi v ∧ Disjoint (Set.Icc u v) (Set.Ioi v)) ∧
      (Set.Iic v = Set.Iio u ∪ Set.Icc u v ∧ Disjoint (Set.Iio u) (Set.Icc u v)) ∧
      IsChain (· ≤ ·) (Set.Icc u v) := by
  rw [isGermPair_iff_set]
  refine ⟨fun ⟨huv, hSup, hInf, hIci, hIic, hChain⟩ ↦
    ⟨huv, hSup, hInf, ⟨hIci, Set.disjoint_left.mpr fun _ hx hy ↦ not_lt_of_ge hx.2 hy⟩,
      ⟨hIic, Set.disjoint_left.mpr fun _ hx hy ↦ not_lt_of_ge hy.1 hx⟩, hChain⟩,
    fun ⟨huv, hSup, hInf, hIci, hIic, hChain⟩ ↦
      ⟨huv, hSup, hInf, hIci.1, hIic.1, hChain⟩⟩

namespace IsGermPair

lemma le {u v : P} (h : IsGermPair u v) : u ≤ v := h.1

lemma isLUB_Iio {u v : P} (h : IsGermPair u v) : IsLUB (Set.Iio u) u := h.2.1

lemma isGLB_Ioi {u v : P} (h : IsGermPair u v) : IsGLB (Set.Ioi v) v := h.2.2.1

lemma le_or_gt_of_le {u v : P} (h : IsGermPair u v) {w : P} (hw : u ≤ w) :
    w ≤ v ∨ v < w := h.2.2.2.1 w hw

lemma lt_or_le_of_le {u v : P} (h : IsGermPair u v) {w : P} (hw : w ≤ v) :
    w < u ∨ u ≤ w := h.2.2.2.2.1 w hw

lemma isChain_Icc {u v : P} (h : IsGermPair u v) :
    IsChain (· ≤ ·) (Set.Icc u v) := h.2.2.2.2.2

lemma Ici_eq_Icc_union_Ioi {u v : P} (h : IsGermPair u v) :
    Set.Ici u = Set.Icc u v ∪ Set.Ioi v :=
  (isGermPair_iff_set.mp h).2.2.2.1

lemma Iic_eq_Iio_union_Icc {u v : P} (h : IsGermPair u v) :
    Set.Iic v = Set.Iio u ∪ Set.Icc u v :=
  (isGermPair_iff_set.mp h).2.2.2.2.1

lemma disjoint_Icc_Ioi {u v : P} (_ : IsGermPair u v) :
    Disjoint (Set.Icc u v) (Set.Ioi v) :=
  Set.disjoint_left.mpr fun _ hx hy ↦ not_lt_of_ge hx.2 hy

lemma disjoint_Iio_Icc {u v : P} (_ : IsGermPair u v) :
    Disjoint (Set.Iio u) (Set.Icc u v) :=
  Set.disjoint_left.mpr fun _ hx hy ↦ not_lt_of_ge hy.1 hx

end IsGermPair

/-- An element `u` of a partial order `P` is a germ if there exists `v : P` such that `(u, v)` is
a germ pair in `P`. -/
def IsGerm (u : P) : Prop := ∃ v : P, IsGermPair u v

/-- Definitional unfolding of `IsGerm`. -/
theorem isGerm_def (u : P) : IsGerm u = ∃ v : P, IsGermPair u v := by rfl

/-- Existential characterization of `IsGerm`. -/
theorem isGerm_iff {u : P} : IsGerm u ↔ ∃ v : P, IsGermPair u v := by rfl

lemma IsGerm.isLUB_Iio {u : P} (hu : IsGerm u) : IsLUB (Set.Iio u) u := by
  exact hu.choose_spec.isLUB_Iio

end GermDefs

section GermSetDef

variable (P : Type*) [PartialOrder P]

/-- The set `\mathrm{Grm}(P)` of all germs of a partial order `P`. -/
def germSet : Set P := {u : P | IsGerm u}

/-- Definitional unfolding of `germSet`. -/
theorem germSet_def : germSet P = {u : P | IsGerm u} := by rfl

end GermSetDef

section GermSymmetry

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

@[simp, grind =]
lemma mem_germSet_iff {u : P} : u ∈ germSet P ↔ IsGerm u := by rfl

/-- Characterization of membership in `\mathrm{Grm}(P)` via existence of a germ pair. -/
theorem mem_germSet_iff_exists_isGermPair {u : P} :
    u ∈ germSet P ↔ ∃ v : P, IsGermPair u v :=
  mem_germSet_iff.trans isGerm_iff

/-- Self-cogerm pair criterion: if `u = \mathrm{Sup}_P ]., u[` and `u = \mathrm{Inf}_P ]u, .[`,
then `(u, u)` is a germ pair in `P`. -/
lemma isGermPair_self_of_isLUB_isGLB {u : P}
    (hSup : IsLUB (Set.Iio u) u) (hInf : IsGLB (Set.Ioi u) u) :
    IsGermPair u u := by
  refine ⟨le_rfl, hSup, hInf, fun w hw ↦ hw.eq_or_lt.imp_left fun h ↦ h.symm.le,
    fun w hw ↦ hw.lt_or_eq.imp_right fun h ↦ h.symm.le, ?_⟩
  intro x hx y hy _
  rw [Set.Icc_self, Set.mem_singleton_iff] at hx hy
  subst hx hy
  exact Or.inl le_rfl

/-- Self-cogerm criterion: if `u = \mathrm{Sup}_P ]., u[` and `u = \mathrm{Inf}_P ]u, .[`, then
`u` is a germ of `P`. -/
theorem isGerm_of_isLUB_isGLB {u : P}
    (hSup : IsLUB (Set.Iio u) u) (hInf : IsGLB (Set.Ioi u) u) :
    IsGerm u :=
  ⟨u, isGermPair_self_of_isLUB_isGLB hSup hInf⟩

/-- Order-dual symmetry for germ pairs: `(toDual v, toDual u)` is a germ pair in `Pᵒᵈ` if and only
if `(u, v)` is a germ pair in `P`. -/
@[simp]
theorem isGermPair_toDual_iff {u v : P} :
    IsGermPair (toDual v) (toDual u) ↔ IsGermPair u v := by
  rw [isGermPair_iff, isGermPair_iff]
  have hLUB : IsLUB (Set.Iio (toDual v)) (toDual v) ↔ IsGLB (Set.Ioi v) v :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨fun x hx ↦ h1 hx, fun x hx ↦ h2 fun y hy ↦ hx hy⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun x hx ↦ h1 hx, fun x hx ↦ h2 fun y hy ↦ hx hy⟩⟩
  have hGLB : IsGLB (Set.Ioi (toDual u)) (toDual u) ↔ IsLUB (Set.Iio u) u :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨fun x hx ↦ h1 hx, fun x hx ↦ h2 fun y hy ↦ hx hy⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun x hx ↦ h1 hx, fun x hx ↦ h2 fun y hy ↦ hx hy⟩⟩
  have hPart1 : (∀ w : Pᵒᵈ, toDual v ≤ w → w ≤ toDual u ∨ toDual u < w) ↔
      (∀ w : P, w ≤ v → w < u ∨ u ≤ w) :=
    ⟨fun h w hw ↦ (h (toDual w) hw).symm, fun h w hw ↦ (h (ofDual w) hw).symm⟩
  have hPart2 : (∀ w : Pᵒᵈ, w ≤ toDual u → w < toDual v ∨ toDual v ≤ w) ↔
      (∀ w : P, u ≤ w → w ≤ v ∨ v < w) :=
    ⟨fun h w hw ↦ (h (toDual w) hw).symm, fun h w hw ↦ (h (ofDual w) hw).symm⟩
  have hChain : IsChain (· ≤ ·) (Set.Icc (toDual v) (toDual u)) ↔
      IsChain (· ≤ ·) (Set.Icc u v) := by
    refine ⟨fun h x hx y hy hxy ↦ ?_, fun h x hx y hy hxy ↦ ?_⟩
    · rcases h ⟨hy.2, hy.1⟩ ⟨hx.2, hx.1⟩ hxy.symm with h1 | h2
      · exact Or.inl h1
      · exact Or.inr h2
    · rcases h ⟨hy.2, hy.1⟩ ⟨hx.2, hx.1⟩ hxy.symm with h1 | h2
      · exact Or.inl h1
      · exact Or.inr h2
  rw [toDual_le_toDual, hLUB, hGLB, hPart1, hPart2, hChain]
  tauto

/-- Order-dual symmetry for germ pairs on `ofDual`. -/
@[simp]
theorem isGermPair_ofDual_iff {u v : Pᵒᵈ} :
    IsGermPair (ofDual v) (ofDual u) ↔ IsGermPair u v :=
  (isGermPair_toDual_iff (u := ofDual v) (v := ofDual u)).symm

/-- Order isomorphism invariance of `IsGermPair`. -/
@[simp]
theorem isGermPair_orderIso_iff (e : P ≃o Q) {u v : P} :
    IsGermPair (e u) (e v) ↔ IsGermPair u v := by
  rw [isGermPair_iff, isGermPair_iff]
  have hIio : e '' Set.Iio u = Set.Iio (e u) := by
    ext x
    simp only [Set.mem_image, Set.mem_Iio]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ e.lt_iff_lt.mpr hy,
      fun hx ↦ ⟨e.symm x, e.lt_iff_lt.mp (by simpa using hx), e.apply_symm_apply x⟩⟩
  have hIoi : e '' Set.Ioi v = Set.Ioi (e v) := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ e.lt_iff_lt.mpr hy,
      fun hx ↦ ⟨e.symm x, e.lt_iff_lt.mp (by simpa using hx), e.apply_symm_apply x⟩⟩
  have hIcc : e '' Set.Icc u v = Set.Icc (e u) (e v) := by
    ext x
    simp only [Set.mem_image, Set.mem_Icc]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨e.le_iff_le.mpr hy.1, e.le_iff_le.mpr hy.2⟩,
      fun hx ↦ ⟨e.symm x, ⟨e.le_iff_le.mp (by simpa using hx.1),
        e.le_iff_le.mp (by simpa using hx.2)⟩, e.apply_symm_apply x⟩⟩
  have hLUB : IsLUB (Set.Iio (e u)) (e u) ↔ IsLUB (Set.Iio u) u := by
    rw [← hIio]
    simpa using OrderIso.isLUB_image e (s := Set.Iio u) (x := e u)
  have hGLB : IsGLB (Set.Ioi (e v)) (e v) ↔ IsGLB (Set.Ioi v) v := by
    rw [← hIoi]
    simpa using OrderIso.isGLB_image e (s := Set.Ioi v) (x := e v)
  have hP1 : (∀ w : Q, e u ≤ w → w ≤ e v ∨ e v < w) ↔ (∀ w : P, u ≤ w → w ≤ v ∨ v < w) := by
    refine ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩
    · simpa using h (e w) (e.le_iff_le.mpr hw)
    · rcases h (e.symm w) (e.le_iff_le.mp (by simpa using hw)) with h1 | h2
      · have h1' := e.le_iff_le.mpr h1
        rw [e.apply_symm_apply] at h1'
        exact Or.inl h1'
      · have h2' := e.lt_iff_lt.mpr h2
        rw [e.apply_symm_apply] at h2'
        exact Or.inr h2'
  have hP2 : (∀ w : Q, w ≤ e v → w < e u ∨ e u ≤ w) ↔ (∀ w : P, w ≤ v → w < u ∨ u ≤ w) := by
    refine ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩
    · simpa using h (e w) (e.le_iff_le.mpr hw)
    · rcases h (e.symm w) (e.le_iff_le.mp (by simpa using hw)) with h1 | h2
      · have h1' := e.lt_iff_lt.mpr h1
        rw [e.apply_symm_apply] at h1'
        exact Or.inl h1'
      · have h2' := e.le_iff_le.mpr h2
        rw [e.apply_symm_apply] at h2'
        exact Or.inr h2'
  have hCh : IsChain (· ≤ ·) (Set.Icc (e u) (e v)) ↔ IsChain (· ≤ ·) (Set.Icc u v) := by
    rw [← hIcc]
    refine ⟨fun h x hx y hy hxy ↦ ?_, fun h x hx y hy hxy ↦ ?_⟩
    · rcases h (Set.mem_image_of_mem e hx) (Set.mem_image_of_mem e hy)
        (e.injective.ne hxy) with h1 | h2
      · exact Or.inl (e.le_iff_le.mp h1)
      · exact Or.inr (e.le_iff_le.mp h2)
    · rcases hx with ⟨x', hx', rfl⟩
      rcases hy with ⟨y', hy', rfl⟩
      rcases h hx' hy' fun h' ↦ hxy (congrArg e h') with h1 | h2
      · exact Or.inl (e.le_iff_le.mpr h1)
      · exact Or.inr (e.le_iff_le.mpr h2)
  rw [e.le_iff_le, hLUB, hGLB, hP1, hP2, hCh]

/-- Order isomorphism invariance of `IsGerm`. -/
@[simp]
theorem isGerm_orderIso_iff (e : P ≃o Q) {u : P} :
    IsGerm (e u) ↔ IsGerm u := by
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨e.symm v, ?_⟩, fun ⟨v, hv⟩ ↦ ⟨e v, (isGermPair_orderIso_iff e).mpr hv⟩⟩
  rw [← isGermPair_orderIso_iff e, e.apply_symm_apply]
  exact hv

/-- Image of `germSet` under an order isomorphism. -/
theorem germSet_image_orderIso (e : P ≃o Q) :
    e '' germSet P = germSet Q := by
  ext y
  simp only [Set.mem_image, mem_germSet_iff]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (isGerm_orderIso_iff e).mpr hx,
    fun hy ↦ ⟨e.symm y, (isGerm_orderIso_iff e).mp (by simpa using hy), e.apply_symm_apply y⟩⟩

end GermSymmetry

section Cogerm

variable {P : Type*} [PartialOrder P] [Finite P]

/-- In a finite poset `P`, every germ `u` has a unique cogerm `v ≥ u` forming a germ pair
`(u, v)`. -/
theorem existsUnique_cogerm {u : P} (hu : IsGerm u) : ∃! v : P, IsGermPair u v := by
  rcases hu with ⟨v, hv⟩
  refine ⟨v, hv, fun v' hv' ↦ ?_⟩
  have hle : ∀ a b : P, IsGermPair u a → IsGermPair u b → a ≤ b := by
    intro a b ha hb
    by_contra hab
    rcases ha.le_or_gt_of_le hb.le with hba | hba
    · have hba_lt : b < a := lt_of_le_of_ne hba fun h ↦ hab (h ▸ le_rfl)
      obtain ⟨w, hw, hwMin⟩ := wellFounded_lt.has_min (Set.Ioc b a) ⟨a, hba_lt, le_rfl⟩
      have hwLB : w ∈ lowerBounds (Set.Ioi b) := by
        intro x hx
        rcases ha.le_or_gt_of_le (hb.le.trans hx.le) with hxa | hxa
        · exact ha.isChain_Icc.le_of_not_gt
            ⟨hb.le.trans hx.le, hxa⟩ ⟨hb.le.trans hw.1.le, hw.2⟩
            fun hxw ↦ hwMin x ⟨hx, hxw.le.trans hw.2⟩ hxw
        · exact hw.2.trans hxa.le
      exact not_lt_of_ge (hb.isGLB_Ioi.2 hwLB) hw.1
    · exact hab hba.le
  exact le_antisymm (hle v' v hv' hv) (hle v v' hv hv')

/-- The unique cogerm `v ≥ u` of a germ `u` in a finite poset `P`. -/
noncomputable def cogerm {u : P} (hu : IsGerm u) : P :=
  Classical.choose (existsUnique_cogerm hu)

/-- Definitional unfolding of `cogerm`. -/
theorem cogerm_def {u : P} (hu : IsGerm u) :
    cogerm hu = Classical.choose (existsUnique_cogerm hu) := by rfl

/-- The pair `(u, cogerm hu)` is a germ pair in `P`. -/
theorem cogerm_spec {u : P} (hu : IsGerm u) : IsGermPair u (cogerm hu) := by
  exact (Classical.choose_spec (existsUnique_cogerm hu)).1

lemma le_cogerm {u : P} (hu : IsGerm u) : u ≤ cogerm hu :=
  (cogerm_spec hu).le

lemma isGLB_Ioi_cogerm {u : P} (hu : IsGerm u) : IsGLB (Set.Ioi (cogerm hu)) (cogerm hu) :=
  (cogerm_spec hu).isGLB_Ioi

lemma isChain_Icc_cogerm {u : P} (hu : IsGerm u) : IsChain (· ≤ ·) (Set.Icc u (cogerm hu)) :=
  (cogerm_spec hu).isChain_Icc

/-- Uniqueness characterization of `cogerm`: any `v` forming a germ pair with `u` equals
`cogerm hu`. -/
theorem cogerm_unique {u v : P} (hu : IsGerm u) (huv : IsGermPair u v) :
    v = cogerm hu := by
  exact (Classical.choose_spec (existsUnique_cogerm hu)).2 v huv

lemma cogerm_eq_iff {u v : P} (hu : IsGerm u) :
    cogerm hu = v ↔ IsGermPair u v :=
  ⟨fun h ↦ h ▸ cogerm_spec hu, fun h ↦ (cogerm_unique hu h).symm⟩

/-- Combined specification and uniqueness of `cogerm hu`: `u ≤ cogerm hu`, `(u, cogerm hu)` is a
germ pair, and any `v` forming a germ pair with `u` equals `cogerm hu`. -/
theorem cogerm_spec_and_unique {u : P} (hu : IsGerm u) :
    u ≤ cogerm hu ∧ IsGermPair u (cogerm hu) ∧ ∀ v : P, IsGermPair u v → v = cogerm hu :=
  ⟨le_cogerm hu, cogerm_spec hu, fun _ hv ↦ cogerm_unique hu hv⟩

/-- Order isomorphisms preserve cogerms in finite posets. -/
theorem cogerm_orderIso_apply {Q : Type*} [PartialOrder Q] [Finite Q]
    (e : P ≃o Q) {u : P} (hu : IsGerm u) :
    e (cogerm hu) = cogerm ((isGerm_orderIso_iff e).mpr hu) :=
  cogerm_unique ((isGerm_orderIso_iff e).mpr hu) ((isGermPair_orderIso_iff e).mpr (cogerm_spec hu))

/-- Self-cogerm value: if `u = \mathrm{Sup}_P ]., u[` and `u = \mathrm{Inf}_P ]u, .[`, then
`cogerm hu = u`. -/
theorem cogerm_of_isLUB_isGLB {u : P}
    (hSup : IsLUB (Set.Iio u) u) (hInf : IsGLB (Set.Ioi u) u)
    (hu : IsGerm u := isGerm_of_isLUB_isGLB hSup hInf) :
    cogerm hu = u :=
  (cogerm_unique hu (isGermPair_self_of_isLUB_isGLB hSup hInf)).symm

/-- Combined self-cogerm criterion: if `u = \mathrm{Sup}_P ]., u[` and `u = \mathrm{Inf}_P ]u, .[`
in a finite poset `P`, then `u` is a germ of `P` and `u` is its own cogerm. -/
theorem isGerm_and_cogerm_self {u : P}
    (hSup : IsLUB (Set.Iio u) u) (hInf : IsGLB (Set.Ioi u) u) :
    IsGerm u ∧ ∀ hu : IsGerm u, cogerm hu = u :=
  ⟨isGerm_of_isLUB_isGLB hSup hInf, fun hu ↦ cogerm_of_isLUB_isGLB hSup hInf hu⟩

/-- If `u` is a germ of a finite poset `P`, its cogerm `cogerm hu` is a germ of `Pᵒᵈ`. -/
theorem isGerm_toDual_cogerm {u : P} (hu : IsGerm u) :
    IsGerm (toDual (cogerm hu)) :=
  ⟨toDual u, isGermPair_toDual_iff.mpr (cogerm_spec hu)⟩

/-- The cogerm of `toDual (cogerm hu)` in `Pᵒᵈ` is `toDual u`. -/
@[simp]
theorem cogerm_toDual_cogerm {u : P} (hu : IsGerm u) :
    @cogerm Pᵒᵈ _ (Finite.of_equiv P toDual) _ (isGerm_toDual_cogerm hu) = toDual u := by
  have : Finite Pᵒᵈ := Finite.of_equiv P toDual
  exact (cogerm_unique (isGerm_toDual_cogerm hu) (isGermPair_toDual_iff.mpr (cogerm_spec hu))).symm

/-- Order-dual cogerm involution: if `u` is a germ of a finite poset `P`, then `toDual (cogerm hu)`
is a germ of `Pᵒᵈ` whose cogerm in `Pᵒᵈ` is `toDual u`. -/
theorem isGerm_toDual_cogerm_spec {u : P} (hu : IsGerm u) :
    ∃ hv : IsGerm (toDual (cogerm hu)),
      @cogerm Pᵒᵈ _ (Finite.of_equiv P toDual) _ hv = toDual u :=
  ⟨isGerm_toDual_cogerm hu, cogerm_toDual_cogerm hu⟩

/-- Order-dual equivalence between germs of `P` and germs of `Pᵒᵈ`. -/
@[simp]
theorem isGerm_toDual_iff {v : P} :
    IsGerm (toDual v) ↔ ∃ u : P, ∃ hu : IsGerm u, cogerm hu = v := by
  have : Finite Pᵒᵈ := Finite.of_equiv P toDual
  refine ⟨fun hv ↦ ⟨ofDual (cogerm hv), ⟨ofDual _, isGermPair_ofDual_iff.mpr (cogerm_spec hv)⟩,
    ?_⟩, ?_⟩
  · have hpair : IsGermPair (ofDual (cogerm hv)) v :=
      isGermPair_toDual_iff.mp (by simpa using cogerm_spec hv)
    exact (cogerm_unique ⟨ofDual _, isGermPair_ofDual_iff.mpr (cogerm_spec hv)⟩ hpair).symm
  · rintro ⟨u, hu, rfl⟩
    exact isGerm_toDual_cogerm hu

/-- Strict separation of cogerms: if `u < u'` are germs of a finite poset `P`, then
`cogerm hu < u'`. -/
theorem cogerm_lt_of_lt {u u' : P} (hu : IsGerm u) (hu' : IsGerm u') (hlt : u < u') :
    cogerm hu < u' := by
  set v := cogerm hu
  have huv : IsGermPair u v := cogerm_spec hu
  rcases huv.le_or_gt_of_le hlt.le with hu'v | hvu'
  · exfalso
    obtain ⟨w, hw, hwMax⟩ := wellFounded_gt.has_min (Set.Ico u u') ⟨u, le_rfl, hlt⟩
    have hwUB : w ∈ upperBounds (Set.Iio u') := by
      intro x hx
      rcases huv.lt_or_le_of_le (hx.le.trans hu'v) with hxu | hux
      · exact hxu.le.trans hw.1
      · exact huv.isChain_Icc.le_of_not_gt
          ⟨hw.1, hw.2.le.trans hu'v⟩ ⟨hux, hx.le.trans hu'v⟩
          fun hwx ↦ hwMax x ⟨hw.1.trans hwx.le, hx⟩ hwx
    exact not_lt_of_ge (hu'.isLUB_Iio.2 hwUB) hw.2
  · exact hvu'

/-- Strict ordering from cogerm bound: if `u' ≠ u` are distinct germs of a finite poset `P` and
`u' ≤ cogerm hu`, then `u' < u`. -/
theorem lt_of_le_cogerm {u u' : P} (hu : IsGerm u) (hu' : IsGerm u')
    (hne : u' ≠ u) (hle : u' ≤ cogerm hu) :
    u' < u := by
  rcases (cogerm_spec hu).lt_or_le_of_le hle with hu'u | huu'
  · exact hu'u
  · exfalso
    have hlt : u < u' := lt_of_le_of_ne huu' hne.symm
    exact not_lt_of_ge hle (cogerm_lt_of_lt hu hu' hlt)

/-- Separation chain for distinct germs (first case): if `u` and `u'` are germs of a finite poset
`P` with `u' > u`, then `cogerm hu' ≥ u' > cogerm hu ≥ u`. -/
theorem cogerm_chain_of_lt {u u' : P}
    (hu : IsGerm u) (hu' : IsGerm u') (hgt : u' > u) :
    cogerm hu' ≥ u' ∧ u' > cogerm hu ∧ cogerm hu ≥ u :=
  ⟨le_cogerm hu', cogerm_lt_of_lt hu hu' hgt, le_cogerm hu⟩

/-- Separation chain for distinct germs (second case): if `u ≠ u'` are distinct germs of a finite
poset `P` and `u' ≤ cogerm hu`, then `u' ≤ cogerm hu' < u ≤ cogerm hu`. -/
theorem cogerm_chain_of_le_cogerm {u u' : P}
    (hu : IsGerm u) (hu' : IsGerm u') (hne : u ≠ u') (hle : u' ≤ cogerm hu) :
    u' ≤ cogerm hu' ∧ cogerm hu' < u ∧ u ≤ cogerm hu := by
  have hlt : u' < u := lt_of_le_cogerm hu hu' hne.symm hle
  exact ⟨le_cogerm hu', cogerm_lt_of_lt hu' hu hlt, le_cogerm hu⟩

end Cogerm

section DualBijection

variable (P : Type*) [PartialOrder P] [Finite P]

/-- Canonical order isomorphism between `germSet P` and `(germSet Pᵒᵈ)ᵒᵈ` sending each germ to
its cogerm. -/
noncomputable def germOrderIsoDual :
    germSet P ≃o (germSet Pᵒᵈ)ᵒᵈ where
  toFun u :=
    have hu : IsGerm (u : P) := mem_germSet_iff.mp u.2
    toDual ⟨toDual (cogerm hu), mem_germSet_iff.mpr (isGerm_toDual_cogerm hu)⟩
  invFun v :=
    have : Finite Pᵒᵈ := Finite.of_equiv P toDual
    have hv : IsGerm ((ofDual v : germSet Pᵒᵈ) : Pᵒᵈ) := mem_germSet_iff.mp (ofDual v).2
    have hpair : IsGermPair (ofDual (cogerm hv)) (ofDual ((ofDual v : germSet Pᵒᵈ) : Pᵒᵈ)) :=
      isGermPair_toDual_iff.mp (by simpa using cogerm_spec hv)
    ⟨ofDual (cogerm hv), mem_germSet_iff.mpr ⟨_, hpair⟩⟩
  left_inv u := by
    ext
    have : Finite Pᵒᵈ := Finite.of_equiv P toDual
    have hu : IsGerm (u : P) := mem_germSet_iff.mp u.2
    change ofDual (cogerm (isGerm_toDual_cogerm hu)) = (u : P)
    rw [cogerm_toDual_cogerm]
    rfl
  right_inv v := by
    have : Finite Pᵒᵈ := Finite.of_equiv P toDual
    apply toDual.injective
    ext
    have hv : IsGerm ((ofDual v : germSet Pᵒᵈ) : Pᵒᵈ) := mem_germSet_iff.mp (ofDual v).2
    have hpair : IsGermPair (ofDual (cogerm hv)) (ofDual ((ofDual v : germSet Pᵒᵈ) : Pᵒᵈ)) :=
      isGermPair_toDual_iff.mp (by simpa using cogerm_spec hv)
    have huniq := cogerm_unique ⟨_, hpair⟩ hpair
    change toDual (cogerm ⟨_, hpair⟩) = ((ofDual v : germSet Pᵒᵈ) : Pᵒᵈ)
    rw [← huniq]
    rfl
  map_rel_iff' {u u'} := by
    have hu : IsGerm (u : P) := mem_germSet_iff.mp u.2
    have hu' : IsGerm (u' : P) := mem_germSet_iff.mp u'.2
    change cogerm hu ≤ cogerm hu' ↔ (u : P) ≤ (u' : P)
    refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
    · by_cases heq : (u : P) = (u' : P)
      · exact heq.le
      · exact (lt_of_le_cogerm hu' hu heq ((le_cogerm hu).trans hle)).le
    · by_cases heq : (u : P) = (u' : P)
      · have hsub : u = u' := Subtype.ext heq
        subst hsub
        exact le_rfl
      · exact (cogerm_lt_of_lt hu hu' (lt_of_le_of_ne hle heq)).le.trans (le_cogerm hu')

/-- Canonical bijection between `\mathrm{Grm}(P)` and `\mathrm{Grm}(Pᵒᵈ)` sending each germ to its
cogerm. -/
noncomputable def germDualEquiv :
    germSet P ≃ germSet Pᵒᵈ :=
  (germOrderIsoDual P).toEquiv.trans OrderDual.ofDual

end DualBijection

section DualBijectionSimp

variable {P : Type*} [PartialOrder P] [Finite P]

@[simp]
lemma coe_germOrderIsoDual_apply (u : germSet P) :
    ((ofDual (germOrderIsoDual P u) : germSet Pᵒᵈ) : Pᵒᵈ) =
      toDual (cogerm (mem_germSet_iff.mp u.2)) := by rfl

@[simp]
lemma coe_germOrderIsoDual_symm_apply (v : (germSet Pᵒᵈ)ᵒᵈ) :
    ((germOrderIsoDual P).symm v : P) =
      ofDual (@cogerm Pᵒᵈ _ (Finite.of_equiv P toDual) _
        (mem_germSet_iff.mp (ofDual v).2)) := by rfl

/-- Forward evaluation of `germDualEquiv`: `u ∈ \mathrm{Grm}(P)` maps to `toDual (cogerm hu)`. -/
@[simp]
theorem germDualEquiv_apply (u : germSet P) :
    ((germDualEquiv P u : germSet Pᵒᵈ) : Pᵒᵈ) =
      toDual (cogerm (mem_germSet_iff.mp u.2)) := by rfl

/-- Inverse evaluation of `germDualEquiv`: `v ∈ \mathrm{Grm}(Pᵒᵈ)` maps to `ofDual (cogerm hv)`. -/
@[simp]
theorem germDualEquiv_symm_apply (v : germSet Pᵒᵈ) :
    (((germDualEquiv P).symm v : germSet P) : P) =
      ofDual (@cogerm Pᵒᵈ _ (Finite.of_equiv P toDual) _
        (mem_germSet_iff.mp v.2)) := by rfl

end DualBijectionSimp

section GermExtensions

variable {S : Type*} [PartialOrder S]

/-- For subsets `U` and `B` of a poset `S`, `lowerCone U B` is the lower subset
`U_{\le B} = \{u ∈ U \mid ∀ b ∈ B, u ≤ b\}` of `U`. -/
def lowerCone (U B : Set S) : LowerSet U where
  carrier := {u : U | ∀ b ∈ B, (u : S) ≤ b}
  lower' _ _ hba ha b hb := le_trans hba (ha b hb)

/-- Definitional unfolding of the carrier of `lowerCone`. -/
theorem lowerCone_def (U B : Set S) :
    (lowerCone U B : Set U) = {u : U | ∀ b ∈ B, (u : S) ≤ b} := by rfl

@[simp, grind =]
lemma mem_lowerCone_iff {U B : Set S} {u : U} :
    u ∈ lowerCone U B ↔ ∀ b ∈ B, (u : S) ≤ b := by rfl

lemma lowerCone_antitone {U : Set S} : Antitone (lowerCone U) := by
  exact fun _ _ hSub _ hu b hb ↦ hu b (hSub hb)

@[simp]
lemma lowerCone_union {U B₁ B₂ : Set S} :
    lowerCone U (B₁ ∪ B₂) = lowerCone U B₁ ⊓ lowerCone U B₂ := by
  ext u
  simp only [SetLike.mem_coe, mem_lowerCone_iff, Set.mem_union, LowerSet.coe_inf,
    Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun b hb ↦ h b (Or.inl hb), fun b hb ↦ h b (Or.inr hb)⟩,
    fun ⟨h₁, h₂⟩ b hb ↦ hb.elim (h₁ b) (h₂ b)⟩

/-- For `U : Set S` and `s : S`, `principalLowerIn U s` is the lower subset
`U_{\le s} = \{u ∈ U \mid u ≤ s\}` of `U`. -/
def principalLowerIn (U : Set S) (s : S) : LowerSet U where
  carrier := {u : U | (u : S) ≤ s}
  lower' _ _ hba ha := le_trans hba ha

/-- Definitional unfolding of the carrier of `principalLowerIn`. -/
theorem principalLowerIn_def (U : Set S) (s : S) :
    (principalLowerIn U s : Set U) = {u : U | (u : S) ≤ s} := by rfl

@[simp, grind =]
lemma mem_principalLowerIn_iff {U : Set S} {s : S} {u : U} :
    u ∈ principalLowerIn U s ↔ (u : S) ≤ s := by rfl

lemma principalLowerIn_eq_lowerCone (U : Set S) (s : S) :
    principalLowerIn U s = lowerCone U {s} := by
  ext u
  simp

@[simp]
lemma principalLowerIn_coe {U : Set S} (u : U) :
    principalLowerIn U (u : S) = LowerSet.Iic u := by
  ext x
  rfl

@[mono]
lemma principalLowerIn_mono {U : Set S} : Monotone (principalLowerIn U) := by
  exact fun _ _ hst _ hu ↦ le_trans hu hst

/-- A subset `U` of a poset `S` detects `S` if `s ≤ t ↔ U_{\le s} ≤ U_{\le t}` for all `s, t : S`.
-/
def Detects (U : Set S) : Prop :=
  ∀ ⦃s t : S⦄, s ≤ t ↔ principalLowerIn U s ≤ principalLowerIn U t

/-- Definitional unfolding of `Detects`. -/
theorem detects_def (U : Set S) :
    Detects U = ∀ ⦃s t : S⦄, s ≤ t ↔ principalLowerIn U s ≤ principalLowerIn U t := by rfl

/-- Universal-quantifier characterization of `Detects`. -/
theorem detects_iff {U : Set S} :
    Detects U ↔ ∀ s t : S, s ≤ t ↔ principalLowerIn U s ≤ principalLowerIn U t := by rfl

/-- Ambient subset-inclusion characterization of `Detects`: `U` detects `S` iff `s ≤ t` is
equivalent to `{u ∈ U | u ≤ s} ⊆ {u ∈ U | u ≤ t}` for all `s, t : S`. -/
theorem detects_iff_subset {U : Set S} :
    Detects U ↔ ∀ s t : S, s ≤ t ↔ {u ∈ U | u ≤ s} ⊆ {u ∈ U | u ≤ t} := by
  rw [detects_iff]
  refine forall₂_congr fun s t ↦ iff_congr Iff.rfl ?_
  refine ⟨fun h u ⟨huU, hus⟩ ↦ ⟨huU, mem_principalLowerIn_iff.mp
    (h (a := ⟨u, huU⟩) (mem_principalLowerIn_iff.mpr hus))⟩,
    fun h u hus ↦ mem_principalLowerIn_iff.mpr
      (h ⟨u.2, mem_principalLowerIn_iff.mp hus⟩).2⟩

lemma Detects.le_iff {U : Set S} (hU : Detects U) {s t : S} :
    s ≤ t ↔ principalLowerIn U s ≤ principalLowerIn U t := by
  exact @hU s t

lemma Detects.ext {U : Set S} (hU : Detects U) {s t : S}
    (h : principalLowerIn U s = principalLowerIn U t) : s = t :=
  le_antisymm (hU.le_iff.mpr h.le) (hU.le_iff.mpr h.ge)

/-- A poset `S` is a germ extension of `U ⊆ S` if `S = U ∪ \mathrm{Grm}(S)`. -/
def IsGermExtension (U : Set S) : Prop :=
  ∀ s : S, s ∈ U ∨ IsGerm s

/-- Definitional unfolding of `IsGermExtension`. -/
theorem isGermExtension_def (U : Set S) :
    IsGermExtension U = ∀ s : S, s ∈ U ∨ IsGerm s := by rfl

/-- Pointwise characterization of `IsGermExtension`. -/
theorem isGermExtension_iff {U : Set S} :
    IsGermExtension U ↔ ∀ s : S, s ∈ U ∨ IsGerm s := by rfl

/-- Set-union characterization of `IsGermExtension`: `U ∪ germSet S = Set.univ`. -/
theorem isGermExtension_iff_union {U : Set S} :
    IsGermExtension U ↔ U ∪ germSet S = Set.univ := by
  rw [isGermExtension_iff, Set.eq_univ_iff_forall]
  simp [Set.mem_union]

/-- Every finite germ extension `S` of a subset `U ⊆ S` is detected by `U`. -/
theorem IsGermExtension.detects [Finite S] {U : Set S} (hExt : IsGermExtension U) :
    Detects U := by
  intro s t
  refine ⟨fun hst ↦ principalLowerIn_mono hst, fun hSub ↦ ?_⟩
  by_contra hst
  let omega : Set S := {x : S | principalLowerIn U x ≤ principalLowerIn U t ∧ ¬x ≤ t}
  obtain ⟨m, hm, hmMin⟩ := wellFounded_lt.has_min omega ⟨s, hSub, hst⟩
  rcases hExt m with hmU | hmGerm
  · have hmMem : (⟨m, hmU⟩ : U) ∈ principalLowerIn U m := le_rfl
    exact hm.2 (hm.1 hmMem)
  · have hmUB : t ∈ upperBounds (Set.Iio m) := by
      intro x hx
      by_contra hxt
      have hxOmega : x ∈ omega := ⟨(principalLowerIn_mono hx.le).trans hm.1, hxt⟩
      exact hmMin x hxOmega hx
    exact hm.2 (hmGerm.isLUB_Iio.2 hmUB)

/-- Standalone form of `IsGermExtension.detects`: if `S` is a finite germ extension of `U`, then
`U` detects `S`. -/
theorem detects_of_isGermExtension [Finite S] {U : Set S} (hExt : IsGermExtension U) :
    Detects U :=
  hExt.detects

end GermExtensions

end Papers.arxiv_2012_05171
