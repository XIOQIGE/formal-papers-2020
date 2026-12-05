module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Gvozdevsky, "Commutator lengths in
   general linear group over a skew-field", arXiv:2008.11773 (v3),
   https://arxiv.org/abs/2008.11773, DOI: https://doi.org/10.1007/s10958-022-05975-w. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2008_11773.LowerBound
public import Papers.arxiv_2008_11773.UpperBound
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable

import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Representation by a Single Commutator (Section 5)

Section 5 single-commutator corollaries, joint intended-domain instantiations, and the Section 3
constant-term witness of Pavel Gvozdevsky, *Commutator lengths in general linear group over a
skew-field* (`arXiv:2008.11773v3`):

1. **Necessary condition (Corollary 2)**: `corollary_necessary_sharp` (sharp bound
   `6 * n ^ 2 - 10 * n + 6`), `corollary_necessary` (paper bound `6 * n ^ 2 - 10 * n + 7`),
   and their `nonCentralElemGLWidth n D ≤ 1` forms `corollary_necessary_sharp_of_width` and
   `corollary_necessary_of_width`.
2. **Sufficient condition over `GL(n, D)` (Corollary 3)**: `corollary_sufficient_gl`,
   `nonCentralElemGLWidth_le_one_of_divUnitsCommutatorWidth_le`, and
   `exists_commutatorElement_gl_of_divUnitsCommutatorWidth_le`.
3. **Sufficient condition over `E(n, D)` (Corollary 4)**:
   `corollary_sufficient_elementary`, `nonCentralElemWidth_le_one_of_divUnitsCommutatorWidth_le`,
   and `exists_commutatorElement_elementary_of_divUnitsCommutatorWidth_le`.
4. **Stable elementary group `E(D)` (Corollary 5)**:
   `corollary_stable_elementary_single_commutator` and
   `isCommutatorProduct_one_stableElementarySubgroup`, proved via stabilization, Weyl conjugation,
   Lemma 10, and Lemma 11 without assuming finite commutator width `c < ⊤`.
5. **Joint intended-domain witnesses and constant-term discrepancy witness**:
   `quatReal_joint_main_theorems` (exact widths `c = C = C' = 1` and single-commutator
   surjectivity on `E(ℍ[ℝ])`) and `erratum_sKappa_kappaPow_finTwo_one` (`n = 2, d = 1`
   discrepancy `10 ≠ 11` for the displayed `s(κ^d)` formula on `main.tex` line 500).

## Source correspondence

Anchored to `main.tex` (`arXiv:2008.11773v3`, Section 5, lines 595–635; and Section 3, line 500
for the constant-term check).

## Formalization notes

`main.tex` line 500 displays `s(κ^d) = d(8n² - 13n + 8) - 2n² + 3n - 1` rather than the sharp
`- 2` (`erratum_sKappa_kappaPow_finTwo_one` exhibits `10 ≠ 11` at `n = 2, d = 1`); consequently
Corollary 2 states `6n² - 10n + 7` rather than the sharp `6n² - 10n + 6`. Both the paper bounds
(`corollary_necessary`) and sharp bounds (`corollary_necessary_sharp`) are proved; see `README.md`
(`## Formalization Notes`).
-/

public section

open scoped commutatorElement _root_.Quaternion

namespace Papers.arxiv_2008_11773

/-! ### 1. Necessary condition (Corollary 2) -/

section Necessary

private lemma divUnitsCommutatorWidth_zero_or_one_le {D : Type*} [DivisionRing D] :
    divUnitsCommutatorWidth D = 0 ∨ 1 ≤ divUnitsCommutatorWidth D := by
  cases h : divUnitsCommutatorWidth D with
  | top => exact Or.inr le_top
  | coe k =>
    rcases k with _ | k
    · exact Or.inl rfl
    · exact Or.inr (by exact_mod_cast Nat.succ_pos k)

/-- Equivalence between `divUnitsCommutatorWidth D ≤ m` and `Group.IsCommutatorProduct m ξ`
for all `ξ ∈ [Dˣ, Dˣ]`. -/
theorem divUnitsCommutatorWidth_le_coe_iff {D : Type*} [DivisionRing D] {m : ℕ} :
    divUnitsCommutatorWidth D ≤ (m : ℕ∞) ↔
      ∀ ξ ∈ _root_.commutator Dˣ, Group.IsCommutatorProduct m ξ := by
  rw [divUnitsCommutatorWidth_le_iff]
  exact ⟨fun h ξ hξ ↦ Group.commutatorLength_le_iff.mp (Nat.cast_le.mp (h ⟨ξ, hξ⟩)),
    fun h ξ ↦ Nat.cast_le.mpr (Group.commutatorLength_le_iff.mpr (h ξ.1 ξ.2))⟩

/-- If every non-central element of `E(n, D)` is a single commutator in `GL (Fin n) D`, then
`nonCentralElemGLWidth n D ≤ 1`. -/
theorem nonCentralElemGLWidth_le_one_of_forall_commutatorElement {n : ℕ} {D : Type*}
    [DivisionRing D]
    (hgl : ∀ (g : GL (Fin n) D) (hgE : g ∈ TauCeti.elementarySubgroup (Fin n) D),
      (⟨g, hgE⟩ : TauCeti.elementarySubgroup (Fin n) D) ∉
          Subgroup.center (TauCeti.elementarySubgroup (Fin n) D) →
        ∃ x y : GL (Fin n) D, ⁅x, y⁆ = g) :
    nonCentralElemGLWidth n D ≤ 1 := by
  rw [nonCentralElemGLWidth_le_iff]
  intro g hgE hnc
  obtain ⟨x, y, hxy⟩ := hgl g.1 hgE hnc
  have h1 : Group.IsCommutatorProduct 1 (g : GL (Fin n) D) :=
    Group.isCommutatorProduct_one_iff_mem_commutatorSet.mpr ⟨x, y, hxy⟩
  exact Nat.cast_le.mpr (Group.commutatorLength_le_of_isCommutatorProduct h1)

private lemma nat_sub_add_exact_sharp {n : ℕ} (hn : 2 ≤ n) :
    (8 * n ^ 2 - 13 * n + 8) - (2 * n ^ 2 - 3 * n + 2) = 6 * n ^ 2 - 10 * n + 6 := by
  have h1 : 13 * n ≤ 8 * n ^ 2 := by nlinarith
  have h2 : 3 * n ≤ 2 * n ^ 2 := by nlinarith
  have h3 : 10 * n ≤ 6 * n ^ 2 := by nlinarith
  have h4 : 2 * n ^ 2 - 3 * n + 2 ≤ 8 * n ^ 2 - 13 * n + 8 := by zify [h1, h2]; nlinarith
  zify [h1, h2, h3, h4]; ring

private lemma nat_sub_add_exact_paper {n : ℕ} (hn : 2 ≤ n) :
    (8 * n ^ 2 - 13 * n + 8) - (2 * n ^ 2 - 3 * n + 1) = 6 * n ^ 2 - 10 * n + 7 := by
  have h1 : 13 * n ≤ 8 * n ^ 2 := by nlinarith
  have h2 : 3 * n ≤ 2 * n ^ 2 := by nlinarith
  have h3 : 10 * n ≤ 6 * n ^ 2 := by nlinarith
  have h4 : 2 * n ^ 2 - 3 * n + 1 ≤ 8 * n ^ 2 - 13 * n + 8 := by zify [h1, h2]; nlinarith
  zify [h1, h2, h3, h4]; ring

/-- Sharp width form of **Corollary 2**: if `2 ≤ n` and
`nonCentralElemGLWidth n D ≤ 1`, then `divUnitsCommutatorWidth D ≤ 6n² - 10n + 6` and every
`ξ ∈ [Dˣ, Dˣ]` is a product of `6n² - 10n + 6` commutators in `Dˣ`. -/
theorem corollary_necessary_sharp_of_width {n : ℕ} {D : Type*} [DivisionRing D] (hn : 2 ≤ n)
    (hW : nonCentralElemGLWidth n D ≤ 1) :
    divUnitsCommutatorWidth D ≤ ((6 * n ^ 2 - 10 * n + 6 : ℕ) : ℕ∞) ∧
      ∀ ξ ∈ _root_.commutator Dˣ,
        Group.IsCommutatorProduct (6 * n ^ 2 - 10 * n + 6) ξ := by
  suffices hle : divUnitsCommutatorWidth D ≤ ((6 * n ^ 2 - 10 * n + 6 : ℕ) : ℕ∞) from
    ⟨hle, divUnitsCommutatorWidth_le_coe_iff.mp hle⟩
  rcases divUnitsCommutatorWidth_zero_or_one_le (D := D) with hc0 | hc1
  · rw [hc0]; exact bot_le
  · have hlow := corollary_lower_sharp hn hc1
    have hrhs : nonCentralElemGLWidth n D * ((8 * n ^ 2 - 13 * n + 8 : ℕ) : ℕ∞) ≤
        ((8 * n ^ 2 - 13 * n + 8 : ℕ) : ℕ∞) :=
      calc nonCentralElemGLWidth n D * ((8 * n ^ 2 - 13 * n + 8 : ℕ) : ℕ∞)
          ≤ 1 * ((8 * n ^ 2 - 13 * n + 8 : ℕ) : ℕ∞) := by gcongr
        _ = ((8 * n ^ 2 - 13 * n + 8 : ℕ) : ℕ∞) := one_mul _
    have hsum := hlow.trans hrhs
    cases hc : divUnitsCommutatorWidth D with
    | top =>
      rw [hc, top_add] at hsum
      exact absurd hsum (not_le_of_gt (WithTop.coe_lt_top _))
    | coe c₀ =>
      rw [hc] at hsum
      have hnat : c₀ + (2 * n ^ 2 - 3 * n + 2) ≤ 8 * n ^ 2 - 13 * n + 8 := by exact_mod_cast hsum
      have hsub : c₀ ≤ 6 * n ^ 2 - 10 * n + 6 := by rw [← nat_sub_add_exact_sharp hn]; omega
      exact_mod_cast hsub

/-- Sharp direct form of **Corollary 2**: if `2 ≤ n` and every non-central
element of `E(n, D)` is a single commutator in `GL(n, D)`, then `divUnitsCommutatorWidth D ≤
6n² - 10n + 6` and every `ξ ∈ [Dˣ, Dˣ]` is a product of `6n² - 10n + 6` commutators in `Dˣ`. -/
theorem corollary_necessary_sharp {n : ℕ} {D : Type*} [DivisionRing D] (hn : 2 ≤ n)
    (hgl : ∀ (g : GL (Fin n) D) (hgE : g ∈ TauCeti.elementarySubgroup (Fin n) D),
      (⟨g, hgE⟩ : TauCeti.elementarySubgroup (Fin n) D) ∉
          Subgroup.center (TauCeti.elementarySubgroup (Fin n) D) →
        ∃ x y : GL (Fin n) D, ⁅x, y⁆ = g) :
    divUnitsCommutatorWidth D ≤ ((6 * n ^ 2 - 10 * n + 6 : ℕ) : ℕ∞) ∧
      ∀ ξ ∈ _root_.commutator Dˣ,
        Group.IsCommutatorProduct (6 * n ^ 2 - 10 * n + 6) ξ :=
  corollary_necessary_sharp_of_width hn
    (nonCentralElemGLWidth_le_one_of_forall_commutatorElement hgl)

/-- Width form of **Corollary 2**: if `2 ≤ n` and
`nonCentralElemGLWidth n D ≤ 1`, then `divUnitsCommutatorWidth D ≤ 6n² - 10n + 7` and every
`ξ ∈ [Dˣ, Dˣ]` is a product of `6n² - 10n + 7` commutators in `Dˣ`. -/
theorem corollary_necessary_of_width {n : ℕ} {D : Type*} [DivisionRing D] (hn : 2 ≤ n)
    (hW : nonCentralElemGLWidth n D ≤ 1) :
    divUnitsCommutatorWidth D ≤ ((6 * n ^ 2 - 10 * n + 7 : ℕ) : ℕ∞) ∧
      ∀ ξ ∈ _root_.commutator Dˣ,
        Group.IsCommutatorProduct (6 * n ^ 2 - 10 * n + 7) ξ := by
  suffices hle : divUnitsCommutatorWidth D ≤ ((6 * n ^ 2 - 10 * n + 7 : ℕ) : ℕ∞) from
    ⟨hle, divUnitsCommutatorWidth_le_coe_iff.mp hle⟩
  rcases divUnitsCommutatorWidth_zero_or_one_le (D := D) with hc0 | hc1
  · rw [hc0]; exact bot_le
  · have hlow := corollary_lower hn hc1
    have hrhs : nonCentralElemGLWidth n D * ((8 * n ^ 2 - 13 * n + 8 : ℕ) : ℕ∞) ≤
        ((8 * n ^ 2 - 13 * n + 8 : ℕ) : ℕ∞) :=
      calc nonCentralElemGLWidth n D * ((8 * n ^ 2 - 13 * n + 8 : ℕ) : ℕ∞)
          ≤ 1 * ((8 * n ^ 2 - 13 * n + 8 : ℕ) : ℕ∞) := by gcongr
        _ = ((8 * n ^ 2 - 13 * n + 8 : ℕ) : ℕ∞) := one_mul _
    have hsum := hlow.trans hrhs
    cases hc : divUnitsCommutatorWidth D with
    | top =>
      rw [hc, top_add] at hsum
      exact absurd hsum (not_le_of_gt (WithTop.coe_lt_top _))
    | coe c₀ =>
      rw [hc] at hsum
      have hnat : c₀ + (2 * n ^ 2 - 3 * n + 1) ≤ 8 * n ^ 2 - 13 * n + 8 := by exact_mod_cast hsum
      have hsub : c₀ ≤ 6 * n ^ 2 - 10 * n + 7 := by rw [← nat_sub_add_exact_paper hn]; omega
      exact_mod_cast hsub

/-- **Corollary 2**: if `2 ≤ n` and every non-central element of `E(n, D)`
is a single commutator in `GL(n, D)`, then `divUnitsCommutatorWidth D ≤ 6n² - 10n + 7` and every
`ξ ∈ [Dˣ, Dˣ]` is a product of `6n² - 10n + 7` commutators in `Dˣ`. -/
theorem corollary_necessary {n : ℕ} {D : Type*} [DivisionRing D] (hn : 2 ≤ n)
    (hgl : ∀ (g : GL (Fin n) D) (hgE : g ∈ TauCeti.elementarySubgroup (Fin n) D),
      (⟨g, hgE⟩ : TauCeti.elementarySubgroup (Fin n) D) ∉
          Subgroup.center (TauCeti.elementarySubgroup (Fin n) D) →
        ∃ x y : GL (Fin n) D, ⁅x, y⁆ = g) :
    divUnitsCommutatorWidth D ≤ ((6 * n ^ 2 - 10 * n + 7 : ℕ) : ℕ∞) ∧
      ∀ ξ ∈ _root_.commutator Dˣ,
        Group.IsCommutatorProduct (6 * n ^ 2 - 10 * n + 7) ξ :=
  corollary_necessary_of_width hn (nonCentralElemGLWidth_le_one_of_forall_commutatorElement hgl)

end Necessary

/-! ### 2. Sufficient conditions (Corollaries 3 and 4) -/

section Sufficient

/-- Under `1 < dim_K D < ∞` and `2 ≤ n`, if `divUnitsCommutatorWidth D ≤ n`, then
`nonCentralElemGLWidth n D ≤ 1`. -/
theorem nonCentralElemGLWidth_le_one_of_divUnitsCommutatorWidth_le
    {K D : Type*} [Field K] [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D]
    [FiniteDimensional K D] (hdim : 1 < Module.finrank K D)
    {n : ℕ} (hn : 2 ≤ n) (hc : divUnitsCommutatorWidth D ≤ (n : ℕ∞)) :
    nonCentralElemGLWidth n D ≤ 1 := by
  have hup := theorem_upper_gl hdim hn hc
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rwa [div_self hne, Nat.ceil_one, Nat.cast_one] at hup

/-- Under `1 < dim_K D < ∞`, `2 ≤ n`, and `divUnitsCommutatorWidth D ≤ n`, every non-central
element of `E(n, D)` is a single commutator in `GL(n, D)`. -/
theorem exists_commutatorElement_gl_of_divUnitsCommutatorWidth_le
    {K D : Type*} [Field K] [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D]
    [FiniteDimensional K D] (hdim : 1 < Module.finrank K D)
    {n : ℕ} (hn : 2 ≤ n) (hc : divUnitsCommutatorWidth D ≤ (n : ℕ∞))
    {g : GL (Fin n) D} (hgE : g ∈ TauCeti.elementarySubgroup (Fin n) D)
    (hnc : (⟨g, hgE⟩ : TauCeti.elementarySubgroup (Fin n) D) ∉
      Subgroup.center (TauCeti.elementarySubgroup (Fin n) D)) :
    ∃ x y : GL (Fin n) D, ⁅x, y⁆ = g := by
  have hW := nonCentralElemGLWidth_le_one_of_divUnitsCommutatorWidth_le hdim hn hc
  have hE_eq_comm : _root_.commutator (GL (Fin n) D) = TauCeti.elementarySubgroup (Fin n) D :=
    Matrix.GeneralLinearGroup.commutator_eq_elementarySubgroup (by simpa using hn)
      (Or.inr (exists_ne_zero_and_ne_one_of_one_lt_finrank hdim))
  have hgC : g ∈ _root_.commutator (GL (Fin n) D) := hE_eq_comm ▸ hgE
  have hle : (Group.commutatorLength (⟨g, hgC⟩ : ↥(_root_.commutator (GL (Fin n) D))) : ℕ∞) ≤ 1 :=
    (le_nonCentralElemGLWidth (g := ⟨g, hgC⟩) hgE hnc).trans hW
  have hprod : Group.IsCommutatorProduct 1 g :=
    Group.commutatorLength_le_iff.mp (by exact_mod_cast hle)
  exact Group.isCommutatorProduct_one_iff_mem_commutatorSet.mp hprod

/-- **Corollary 3**: if `1 < dim_K D < ∞`, `2 ≤ n`, and every element
of `[Dˣ, Dˣ]` is a product of `n` commutators in `Dˣ`, then `nonCentralElemGLWidth n D ≤ 1` and
every non-central element of `E(n, D)` is a single commutator in `GL(n, D)`. -/
theorem corollary_sufficient_gl
    {K D : Type*} [Field K] [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D]
    [FiniteDimensional K D] (hdim : 1 < Module.finrank K D)
    {n : ℕ} (hn : 2 ≤ n)
    (hc : ∀ ξ ∈ _root_.commutator Dˣ, Group.IsCommutatorProduct n ξ) :
    nonCentralElemGLWidth n D ≤ 1 ∧
      ∀ (g : GL (Fin n) D) (hgE : g ∈ TauCeti.elementarySubgroup (Fin n) D),
        (⟨g, hgE⟩ : TauCeti.elementarySubgroup (Fin n) D) ∉
            Subgroup.center (TauCeti.elementarySubgroup (Fin n) D) →
          ∃ x y : GL (Fin n) D, ⁅x, y⁆ = g :=
  let hW := divUnitsCommutatorWidth_le_coe_iff.mpr hc
  ⟨nonCentralElemGLWidth_le_one_of_divUnitsCommutatorWidth_le hdim hn hW,
    fun _ hgE hnc ↦ exists_commutatorElement_gl_of_divUnitsCommutatorWidth_le hdim hn hW hgE hnc⟩

/-- Under `1 < dim_K D < ∞` and `3 ≤ n`, if `divUnitsCommutatorWidth D ≤ n - 2`, then
`nonCentralElemWidth n D ≤ 1`. -/
theorem nonCentralElemWidth_le_one_of_divUnitsCommutatorWidth_le
    {K D : Type*} [Field K] [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D]
    [FiniteDimensional K D] (hdim : 1 < Module.finrank K D)
    {n : ℕ} (hn : 3 ≤ n) (hc : divUnitsCommutatorWidth D ≤ ((n - 2 : ℕ) : ℕ∞)) :
    nonCentralElemWidth n D ≤ 1 := by
  have hup := theorem_upper_elementary hdim hn hc
  have hne : ((n - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rwa [div_self hne, Nat.ceil_one, Nat.cast_one] at hup

private lemma mem_commutator_elementarySubgroup_of_le {n : ℕ} {D : Type*} [DivisionRing D]
    (hn : 3 ≤ n) {g : GL (Fin n) D} (hgE : g ∈ TauCeti.elementarySubgroup (Fin n) D) :
    (⟨g, hgE⟩ : TauCeti.elementarySubgroup (Fin n) D) ∈
      _root_.commutator (TauCeti.elementarySubgroup (Fin n) D) := by
  have hx : g ∈ ⁅TauCeti.elementarySubgroup (Fin n) D, TauCeti.elementarySubgroup (Fin n) D⁆ := by
    rw [TauCeti.commutator_elementarySubgroup_self (n := Fin n) (by simpa using hn)]
    exact hgE
  have hmap : (_root_.commutator (TauCeti.elementarySubgroup (Fin n) D)).map
      (TauCeti.elementarySubgroup (Fin n) D).subtype =
      ⁅TauCeti.elementarySubgroup (Fin n) D, TauCeti.elementarySubgroup (Fin n) D⁆ := by
    change Subgroup.map _ ⁅(⊤ : Subgroup _), ⊤⁆ = _
    rw [Subgroup.map_commutator]; congr 1 <;> ext x <;> simp
  rw [← hmap, Subgroup.mem_map] at hx
  obtain ⟨y, hy, hyx⟩ := hx
  exact (Subtype.ext hyx : y = ⟨g, hgE⟩) ▸ hy

/-- Under `1 < dim_K D < ∞`, `3 ≤ n`, and `divUnitsCommutatorWidth D ≤ n - 2`, every non-central
element of `E(n, D)` is a single commutator of elements of `E(n, D)`. -/
theorem exists_commutatorElement_elementary_of_divUnitsCommutatorWidth_le
    {K D : Type*} [Field K] [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D]
    [FiniteDimensional K D] (hdim : 1 < Module.finrank K D)
    {n : ℕ} (hn : 3 ≤ n) (hc : divUnitsCommutatorWidth D ≤ ((n - 2 : ℕ) : ℕ∞))
    {g : GL (Fin n) D} (hgE : g ∈ TauCeti.elementarySubgroup (Fin n) D)
    (hnc : (⟨g, hgE⟩ : TauCeti.elementarySubgroup (Fin n) D) ∉
      Subgroup.center (TauCeti.elementarySubgroup (Fin n) D)) :
    ∃ x ∈ TauCeti.elementarySubgroup (Fin n) D,
      ∃ y ∈ TauCeti.elementarySubgroup (Fin n) D, ⁅x, y⁆ = g := by
  have hW := nonCentralElemWidth_le_one_of_divUnitsCommutatorWidth_le hdim hn hc
  have hgC := mem_commutator_elementarySubgroup_of_le hn hgE
  have hle : (Group.commutatorLength
      (⟨⟨g, hgE⟩, hgC⟩ : ↥(_root_.commutator (TauCeti.elementarySubgroup (Fin n) D))) : ℕ∞) ≤ 1 :=
    (le_nonCentralElemWidth (g := ⟨⟨g, hgE⟩, hgC⟩) hnc).trans hW
  have hprod : Group.IsCommutatorProduct 1 (⟨g, hgE⟩ : TauCeti.elementarySubgroup (Fin n) D) :=
    Group.commutatorLength_le_iff.mp (by exact_mod_cast hle)
  obtain ⟨x, y, hxy⟩ := Group.isCommutatorProduct_one_iff_mem_commutatorSet.mp hprod
  exact ⟨x.1, x.2, y.1, y.2, congrArg Subtype.val hxy⟩

/-- **Corollary 4**: if `1 < dim_K D < ∞`, `3 ≤ n`, and every element
of `[Dˣ, Dˣ]` is a product of `n - 2` commutators in `Dˣ`, then `nonCentralElemWidth n D ≤ 1`
and every non-central element of `E(n, D)` is a single commutator of elements of `E(n, D)`. -/
theorem corollary_sufficient_elementary
    {K D : Type*} [Field K] [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D]
    [FiniteDimensional K D] (hdim : 1 < Module.finrank K D)
    {n : ℕ} (hn : 3 ≤ n)
    (hc : ∀ ξ ∈ _root_.commutator Dˣ, Group.IsCommutatorProduct (n - 2) ξ) :
    nonCentralElemWidth n D ≤ 1 ∧
      ∀ (g : GL (Fin n) D) (hgE : g ∈ TauCeti.elementarySubgroup (Fin n) D),
        (⟨g, hgE⟩ : TauCeti.elementarySubgroup (Fin n) D) ∉
            Subgroup.center (TauCeti.elementarySubgroup (Fin n) D) →
          ∃ x ∈ TauCeti.elementarySubgroup (Fin n) D,
            ∃ y ∈ TauCeti.elementarySubgroup (Fin n) D, ⁅x, y⁆ = g :=
  let hW := divUnitsCommutatorWidth_le_coe_iff.mpr hc
  ⟨nonCentralElemWidth_le_one_of_divUnitsCommutatorWidth_le hdim hn hW,
    fun _ hgE hnc ↦
      exists_commutatorElement_elementary_of_divUnitsCommutatorWidth_le hdim hn hW hgE hnc⟩

end Sufficient

/-! ### 3. Stable elementary subgroup `E(D)` (Corollary 5, `main.tex` lines 623–635) -/

section StableElementary

private lemma stabilizeGL_mem_lowerUnitriangularGroup {m N : ℕ} {D : Type*} [DivisionRing D]
    (h : m ≤ N) {v : GL (Fin m) D} (hv : v ∈ Matrix.lowerUnitriangularGroup (Fin m) D) :
    TauCeti.stabilizeGL D h v ∈ Matrix.lowerUnitriangularGroup (Fin N) D := by
  have hv' := Matrix.LowerUnitriangularGroup.mem_iff.mp hv
  rw [Matrix.LowerUnitriangularGroup.mem_iff, Matrix.isLowerUnitriangular_def]
  refine ⟨fun p q hpq ↦ ?_, fun p ↦ ?_⟩
  · have hpq0 : p < q := hpq
    rw [TauCeti.coe_stabilizeGL_apply]
    split_ifs with hpq'
    · exact hv'.isLowerTriangular (Fin.mk_lt_mk.mpr hpq0)
    · exact Matrix.one_apply_ne hpq0.ne
  · rw [TauCeti.coe_stabilizeGL_apply]
    split_ifs
    · exact hv'.apply_diag _
    · exact Matrix.one_apply_eq p

private lemma stabilizeGL_mem_upperUnitriangularGroup {m N : ℕ} {D : Type*} [DivisionRing D]
    (h : m ≤ N) {u : GL (Fin m) D} (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin m) D) :
    TauCeti.stabilizeGL D h u ∈ TauCeti.upperUnitriangularGroup (Fin N) D := by
  have hu' := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
  refine ⟨fun p q hqp ↦ ?_, fun p ↦ ?_⟩
  · have hqp0 : q < p := hqp
    rw [TauCeti.coe_stabilizeGL_apply]
    split_ifs with hqp'
    · exact hu'.isUpperTriangular (Fin.mk_lt_mk.mpr hqp0)
    · exact Matrix.one_apply_ne hqp0.ne'
  · rw [TauCeti.coe_stabilizeGL_apply]
    split_ifs
    · exact hu'.apply_diag _
    · exact Matrix.one_apply_eq p

private lemma stabilizeGL_diagGL_last {m N : ℕ} {D : Type*} [DivisionRing D]
    (h : m ≤ N) (τ : Dˣ) :
    TauCeti.stabilizeGL D h (TauCeti.diagGL (fun i : Fin m ↦ if i.1 + 1 = m then τ else 1)) =
      TauCeti.diagGL (fun i : Fin N ↦ if i.1 + 1 = m then τ else 1) := by
  apply Units.ext; ext p q
  rw [TauCeti.coe_stabilizeGL_apply]
  split_ifs with hpq
  · rw [TauCeti.diagGL_apply, TauCeti.diagGL_apply]
    by_cases heq : p = q
    · subst heq; simp
    · have hne : (⟨p.1, hpq.1⟩ : Fin m) ≠ ⟨q.1, hpq.2⟩ := by
        intro e; exact heq (Fin.ext (by simpa [Fin.ext_iff] using e))
      simp [heq, hne]
  · rw [TauCeti.diagGL_apply]
    by_cases heq : p = q
    · subst heq
      simp only [Matrix.one_apply_eq, ite_true]
      have hite : (if p.1 + 1 = m then τ else 1) = 1 :=
        ite_eq_right_iff.mpr fun h1 ↦ absurd ⟨by omega, by omega⟩ hpq
      rw [hite, Units.val_one]
    · simp [Matrix.one_apply_ne heq, heq]

private lemma weylTransvection_one_inv {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    {i j : ι} (hij : i ≠ j) :
    (weylTransvection hij (1 : Rˣ))⁻¹ = weylTransvection hij (-1 : Rˣ) :=
  inv_eq_of_mul_eq_one_right (by rw [← hMat_eq_weylTransvection_mul hij (1 : Rˣ), hMat_one])

private lemma weylTransvection_one_entry {N : ℕ} {D : Type*} [Ring D]
    {i₀ i₁ : Fin N} (hi : i₀ ≠ i₁) (p k : Fin N) :
    (weylTransvection hi (1 : Dˣ) : Matrix (Fin N) (Fin N) D) p k =
      if k = Equiv.swap i₀ i₁ p then (if p = i₁ then -1 else 1) else 0 := by
  rw [weylTransvection_apply]
  simp only [Matrix.one_apply, Matrix.single_apply, Units.val_one, inv_one, Equiv.swap_apply_def]
  by_cases hp0 : p = i₀ <;> by_cases hp1 : p = i₁ <;> by_cases hk0 : k = i₀ <;>
    by_cases hk1 : k = i₁ <;> by_cases hkp : k = p <;> subst_vars <;> simp_all [eq_comm]

private lemma weylTransvection_neg_one_entry {N : ℕ} {D : Type*} [Ring D]
    {i₀ i₁ : Fin N} (hi : i₀ ≠ i₁) (k q : Fin N) :
    (weylTransvection hi (-1 : Dˣ) : Matrix (Fin N) (Fin N) D) k q =
      if k = Equiv.swap i₀ i₁ q then (if q = i₁ then -1 else 1) else 0 := by
  rw [weylTransvection_apply]
  simp only [Matrix.one_apply, Matrix.single_apply, Units.val_neg, Units.val_one, inv_neg, inv_one,
    Equiv.swap_apply_def]
  by_cases hq0 : q = i₀ <;> by_cases hq1 : q = i₁ <;> by_cases hk0 : k = i₀ <;>
    by_cases hk1 : k = i₁ <;> by_cases hkq : k = q <;> subst_vars <;> simp_all [eq_comm]

private lemma weylTransvection_one_conj_apply {N : ℕ} {D : Type*} [Ring D]
    {i₀ i₁ : Fin N} (hi : i₀ ≠ i₁) (g : GL (Fin N) D) (p q : Fin N) :
    ((weylTransvection hi (1 : Dˣ) * g * (weylTransvection hi (1 : Dˣ))⁻¹ : GL (Fin N) D) :
        Matrix (Fin N) (Fin N) D) p q =
      (if p = i₁ then -1 else 1) *
        (g : Matrix (Fin N) (Fin N) D) (Equiv.swap i₀ i₁ p) (Equiv.swap i₀ i₁ q) *
        (if q = i₁ then -1 else 1) := by
  have hL : ∀ (M : Matrix (Fin N) (Fin N) D) (q' : Fin N),
      (((weylTransvection hi (1 : Dˣ) : GL (Fin N) D) : Matrix (Fin N) (Fin N) D) * M) p q' =
        (if p = i₁ then -1 else 1) * M (Equiv.swap i₀ i₁ p) q' := fun M q' ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single (Equiv.swap i₀ i₁ p)]
    · rw [weylTransvection_one_entry hi, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · intro k _ hk
      rw [weylTransvection_one_entry hi, ite_eq_right_iff.mpr (fun h ↦ absurd h hk), zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hR : ∀ (M : Matrix (Fin N) (Fin N) D),
      (M * ((weylTransvection hi (-1 : Dˣ) : GL (Fin N) D) :
          Matrix (Fin N) (Fin N) D)) p q =
        M p (Equiv.swap i₀ i₁ q) * (if q = i₁ then -1 else 1) := fun M ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single (Equiv.swap i₀ i₁ q)]
    · rw [weylTransvection_neg_one_entry hi, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · intro k _ hk
      rw [weylTransvection_neg_one_entry hi, ite_eq_right_iff.mpr (fun h ↦ absurd h hk), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [weylTransvection_one_inv hi, Units.val_mul, Units.val_mul, hR, hL]

private lemma weylTransvection_one_conj_diagGL {N : ℕ} {D : Type*} [Ring D]
    {i₀ i₁ : Fin N} (hi : i₀ ≠ i₁) (t : Fin N → Dˣ) :
    weylTransvection hi (1 : Dˣ) * TauCeti.diagGL t * (weylTransvection hi (1 : Dˣ))⁻¹ =
      TauCeti.diagGL (t ∘ Equiv.swap i₀ i₁) := by
  apply Units.ext; ext p q
  rw [weylTransvection_one_conj_apply hi, TauCeti.diagGL_apply, TauCeti.diagGL_apply]
  by_cases hpq : p = q
  · subst hpq; simp only [ite_true, Function.comp_apply]; by_cases hp1 : p = i₁ <;> simp [hp1]
  · have hswap : Equiv.swap i₀ i₁ p ≠ Equiv.swap i₀ i₁ q :=
      fun h ↦ hpq ((Equiv.swap i₀ i₁).injective h)
    simp [hpq, hswap]

private lemma swap_lt_of_lt_of_stabilize {m N : ℕ} (hm : 1 ≤ m) (hlt : m < N)
    {p q : Fin N} (hpq : p < q)
    (hp_lt : (Equiv.swap (⟨m - 1, by omega⟩ : Fin N) ⟨N - 1, by omega⟩ p).1 < m)
    (hq_lt : (Equiv.swap (⟨m - 1, by omega⟩ : Fin N) ⟨N - 1, by omega⟩ q).1 < m) :
    Equiv.swap (⟨m - 1, by omega⟩ : Fin N) ⟨N - 1, by omega⟩ p <
      Equiv.swap (⟨m - 1, by omega⟩ : Fin N) ⟨N - 1, by omega⟩ q := by
  let i₀ : Fin N := ⟨m - 1, by omega⟩
  let i₁ : Fin N := ⟨N - 1, by omega⟩
  change Equiv.swap i₀ i₁ p < Equiv.swap i₀ i₁ q
  change (Equiv.swap i₀ i₁ p).1 < m at hp_lt
  change (Equiv.swap i₀ i₁ q).1 < m at hq_lt
  have hp_ne0 : p ≠ i₀ := fun h ↦ by
    rw [h, Equiv.swap_apply_left] at hp_lt; dsimp [i₁] at hp_lt; omega
  have hq_ne0 : q ≠ i₀ := fun h ↦ by
    rw [h, Equiv.swap_apply_left] at hq_lt; dsimp [i₁] at hq_lt; omega
  have hp_ne1 : p ≠ i₁ := fun h ↦ by
    have hv : p.1 = N - 1 := congrArg Fin.val h
    have hqN := q.2; have hpq' : p.1 < q.1 := hpq; omega
  rw [Equiv.swap_apply_of_ne_of_ne hp_ne0 hp_ne1] at hp_lt ⊢
  by_cases hq1 : q = i₁
  · rw [hq1, Equiv.swap_apply_right]
    have hp_ne_val : p.1 ≠ m - 1 := fun h ↦ hp_ne0 (Fin.ext h)
    change p.1 < m - 1; omega
  · rw [Equiv.swap_apply_of_ne_of_ne hq_ne0 hq1]; exact hpq

private lemma weylTransvection_one_conj_stabilizeGL_lower {m N : ℕ} {D : Type*} [DivisionRing D]
    (hm : 1 ≤ m) (hlt : m < N) {v : GL (Fin m) D}
    (hv : v ∈ Matrix.lowerUnitriangularGroup (Fin m) D) :
    let i₀ : Fin N := ⟨m - 1, by omega⟩
    let i₁ : Fin N := ⟨N - 1, by omega⟩
    let hi : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
    weylTransvection hi (1 : Dˣ) * TauCeti.stabilizeGL D (by omega : m ≤ N) v *
        (weylTransvection hi (1 : Dˣ))⁻¹ ∈
      Matrix.lowerUnitriangularGroup (Fin N) D := by
  intro i₀ i₁ hi
  have hv_tri := Matrix.LowerUnitriangularGroup.mem_iff.mp
    (stabilizeGL_mem_lowerUnitriangularGroup (by omega : m ≤ N) hv)
  rw [Matrix.LowerUnitriangularGroup.mem_iff, Matrix.isLowerUnitriangular_def]
  refine ⟨fun p q hpq ↦ ?_, fun p ↦ ?_⟩
  · have hpq' : p < q := hpq
    rw [weylTransvection_one_conj_apply hi]
    by_cases hcond : (Equiv.swap i₀ i₁ p).1 < m ∧ (Equiv.swap i₀ i₁ q).1 < m
    · have hsw : Equiv.swap i₀ i₁ p < Equiv.swap i₀ i₁ q :=
        swap_lt_of_lt_of_stabilize hm hlt hpq' hcond.1 hcond.2
      have h0 := hv_tri.isLowerTriangular (i := Equiv.swap i₀ i₁ p) (j := Equiv.swap i₀ i₁ q) hsw
      rw [h0, mul_zero, zero_mul]
    · rw [TauCeti.coe_stabilizeGL_apply, dite_eq_right_iff.mpr (fun h ↦ absurd h hcond),
        Matrix.one_apply_ne (fun h ↦ hpq'.ne ((Equiv.swap i₀ i₁).injective h)), mul_zero, zero_mul]
  · rw [weylTransvection_one_conj_apply hi, hv_tri.apply_diag, mul_one]
    by_cases hp1 : p = i₁ <;> simp [hp1]

private lemma weylTransvection_one_conj_stabilizeGL_upper {m N : ℕ} {D : Type*} [DivisionRing D]
    (hm : 1 ≤ m) (hlt : m < N) {u : GL (Fin m) D}
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin m) D) :
    let i₀ : Fin N := ⟨m - 1, by omega⟩
    let i₁ : Fin N := ⟨N - 1, by omega⟩
    let hi : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
    weylTransvection hi (1 : Dˣ) * TauCeti.stabilizeGL D (by omega : m ≤ N) u *
        (weylTransvection hi (1 : Dˣ))⁻¹ ∈
      TauCeti.upperUnitriangularGroup (Fin N) D := by
  intro i₀ i₁ hi
  have hu_tri := TauCeti.UpperUnitriangularGroup.mem_iff.mp
    (stabilizeGL_mem_upperUnitriangularGroup (by omega : m ≤ N) hu)
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
  refine ⟨fun p q hqp ↦ ?_, fun p ↦ ?_⟩
  · have hqp' : q < p := hqp
    rw [weylTransvection_one_conj_apply hi]
    by_cases hcond : (Equiv.swap i₀ i₁ p).1 < m ∧ (Equiv.swap i₀ i₁ q).1 < m
    · have hsw : Equiv.swap i₀ i₁ q < Equiv.swap i₀ i₁ p :=
        swap_lt_of_lt_of_stabilize hm hlt hqp' hcond.2 hcond.1
      have h0 := hu_tri.isUpperTriangular (i := Equiv.swap i₀ i₁ p) (j := Equiv.swap i₀ i₁ q) hsw
      rw [h0, mul_zero, zero_mul]
    · rw [TauCeti.coe_stabilizeGL_apply, dite_eq_right_iff.mpr (fun h ↦ absurd h hcond),
        Matrix.one_apply_ne (fun h ↦ hqp'.ne' ((Equiv.swap i₀ i₁).injective h)), mul_zero, zero_mul]
  · rw [weylTransvection_one_conj_apply hi, hu_tri.apply_diag, mul_one]
    by_cases hp1 : p = i₁ <;> simp [hp1]

private lemma prod_ofFn_ite_last {G : Type*} [Monoid G] :
    ∀ (n : ℕ) (_hn : 0 < n) (τ : G),
      (List.ofFn fun i : Fin n ↦ if i.1 + 1 = n then τ else 1).prod = τ
  | 0, hn, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, _, _ => by simp
  | n + 2, _, τ => by
    rw [List.ofFn_succ, List.prod_cons, ite_eq_right_iff.mpr (fun h ↦ by simp at h), one_mul]
    simpa only [Fin.val_succ, Nat.add_right_cancel_iff] using
      prod_ofFn_ite_last (n + 1) (Nat.succ_pos n) τ

private lemma sum_budget_fin (d N : ℕ) (hdN : d + 2 ≤ N) :
    (∑ i : Fin N, if i.1 < 2 then 0 else if i.1 < d + 2 then 1 else 0) = d := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ if k < 2 then 0 else if k < d + 2 then 1 else 0)]
  have hpoint : ∀ k : ℕ, (if k < 2 then (0 : ℕ) else if k < d + 2 then 1 else 0) =
      if k ∈ Finset.Ico 2 (d + 2) then 1 else 0 := fun k ↦ by
    simp only [Finset.mem_Ico]; split_ifs <;> omega
  simp_rw [hpoint, Finset.sum_boole, Nat.cast_id]
  have hinter : (Finset.range N).filter (· ∈ Finset.Ico 2 (d + 2)) = Finset.Ico 2 (d + 2) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hinter, Nat.card_Ico]; omega

/-- **Corollary 5 (stable `E(D)` corollary, `main.tex` lines 623–635)**: if `1 < dim_K D < ∞`,
then every element of the stable elementary subgroup `E(D)` is a single commutator of elements of
`E(D)` (without assuming `divUnitsCommutatorWidth D < ⊤`). -/
theorem corollary_stable_elementary_single_commutator
    {K D : Type*} [Field K] [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D]
    [FiniteDimensional K D] (hdim : 1 < Module.finrank K D)
    {g : TauCeti.StableGeneralLinearGroup D}
    (hg : g ∈ TauCeti.StableGeneralLinearGroup.elementarySubgroup D) :
    ∃ x ∈ TauCeti.StableGeneralLinearGroup.elementarySubgroup D,
      ∃ y ∈ TauCeti.StableGeneralLinearGroup.elementarySubgroup D, ⁅x, y⁆ = g := by
  by_cases hg1 : g = 1
  · exact ⟨1, one_mem _, 1, one_mem _, by simp [hg1]⟩
  · obtain ⟨n₀, g₀, hg₀E, hg₀_eq⟩ :=
      TauCeti.StableGeneralLinearGroup.mem_elementarySubgroup_iff.mp hg
    let n₁ : ℕ := max n₀ 3
    let g₁ : GL (Fin n₁) D := TauCeti.stabilizeGL D (le_max_left n₀ 3) g₀
    let n₂ : ℕ := n₁ + 1
    let g₂ : GL (Fin n₂) D := TauCeti.stabilizeGL D (Nat.le_succ n₁) g₁
    have hg₂_of : TauCeti.StableGeneralLinearGroup.of D n₂ g₂ = g := by
      dsimp only [g₂, g₁]
      rw [TauCeti.StableGeneralLinearGroup.of_stabilizeGL,
        TauCeti.StableGeneralLinearGroup.of_stabilizeGL, hg₀_eq]
    have hg₂E : g₂ ∈ TauCeti.elementarySubgroup (Fin n₂) D :=
      TauCeti.map_stabilizeGL_elementarySubgroup_le (Nat.le_succ n₁)
        ⟨g₁, TauCeti.map_stabilizeGL_elementarySubgroup_le (le_max_left n₀ 3)
          ⟨g₀, hg₀E, rfl⟩, rfl⟩
    have hg₂_notZ : g₂ ∉ Subgroup.center (GL (Fin n₂) D) := by
      intro hZ
      obtain ⟨_, hite⟩ := mem_center_and_eq_ite_of_mem_center_gl (by omega : 2 ≤ n₂) hZ
      let il : Fin n₂ := ⟨n₁, by omega⟩
      have hdiag : (g₂ : Matrix (Fin n₂) (Fin n₂) D) ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
        have h1 := hite il il; rw [ite_eq_left rfl] at h1; rw [← h1]
        change (TauCeti.stabilizeGL D (Nat.le_succ n₁) g₁ : Matrix (Fin n₂) (Fin n₂) D) il il = 1
        rw [TauCeti.coe_stabilizeGL_apply,
          dite_eq_right_iff.mpr (fun h ↦ by exfalso; dsimp [il] at h; omega), Matrix.one_apply_eq]
      have hg₂_one : g₂ = 1 := Units.ext (Matrix.ext fun p q ↦ by
        rw [hite p q, hdiag, Units.val_one, Matrix.one_apply])
      exact hg1 (by rw [← hg₂_of, hg₂_one, map_one])
    obtain ⟨γ₀, hγ₀E, v₀, hv₀, u₀, hu₀, τ, hfac₀⟩ :=
      exists_conj_elementary_eq_lower_mul_lastDiag_mul_upper (by omega : 2 ≤ n₂) hg₂_notZ
    let lastD₀ : Fin n₂ → Dˣ := fun i ↦ if i.1 + 1 = n₂ then τ else 1
    have hdiag_mem : TauCeti.diagGL lastD₀ ∈ TauCeti.elementarySubgroup (Fin n₂) D := by
      have heq : TauCeti.diagGL lastD₀ = v₀⁻¹ * (γ₀⁻¹ * g₂ * γ₀) * u₀⁻¹ :=
        calc TauCeti.diagGL lastD₀
            = v₀⁻¹ * (v₀ * TauCeti.diagGL lastD₀ * u₀) * u₀⁻¹ := by group
          _ = v₀⁻¹ * (γ₀⁻¹ * g₂ * γ₀) * u₀⁻¹ := by rw [← hfac₀]
      rw [heq]
      exact mul_mem (mul_mem (inv_mem (lowerUnitriangularGroup_le_elementarySubgroup n₂ D hv₀))
        (mul_mem (mul_mem (inv_mem hγ₀E) hg₂E) hγ₀E))
        (inv_mem (upperUnitriangularGroup_le_elementarySubgroup n₂ D hu₀))
    have hτ_comm : τ ∈ _root_.commutator Dˣ := by
      have hmem := (Matrix.GeneralLinearGroup.diagGL_fin_mem_elementarySubgroup_iff
        (by omega : 2 ≤ n₂) lastD₀).mp hdiag_mem
      rwa [prod_ofFn_ite_last n₂ (by omega) τ] at hmem
    obtain ⟨d, hτ_prod⟩ := Group.mem_commutator_iff_exists_isCommutatorProduct.mp hτ_comm
    let N : ℕ := max n₂ (d + 2)
    have hN_ge : n₂ ≤ N := le_max_left n₂ (d + 2)
    have hN_ge_d : d + 2 ≤ N := le_max_right n₂ (d + 2)
    let g₃ : GL (Fin N) D := TauCeti.stabilizeGL D hN_ge g₂
    have hg₃_of : TauCeti.StableGeneralLinearGroup.of D N g₃ = g := by
      dsimp only [g₃]; rw [TauCeti.StableGeneralLinearGroup.of_stabilizeGL, hg₂_of]
    have hstab_fac : ∃ γ₂ ∈ TauCeti.elementarySubgroup (Fin N) D,
        ∃ v₂ ∈ Matrix.lowerUnitriangularGroup (Fin N) D,
          ∃ u₂ ∈ TauCeti.upperUnitriangularGroup (Fin N) D,
            γ₂⁻¹ * g₃ * γ₂ =
              v₂ * TauCeti.diagGL (fun i : Fin N ↦ if i.1 + 1 = N then τ else 1) * u₂ := by
      let γ₁ := TauCeti.stabilizeGL D hN_ge γ₀
      have hγ₁E := TauCeti.map_stabilizeGL_elementarySubgroup_le hN_ge ⟨γ₀, hγ₀E, rfl⟩
      let v₁ := TauCeti.stabilizeGL D hN_ge v₀
      let u₁ := TauCeti.stabilizeGL D hN_ge u₀
      have hfac₁ : γ₁⁻¹ * g₃ * γ₁ =
          v₁ * TauCeti.diagGL (fun i : Fin N ↦ if i.1 + 1 = n₂ then τ else 1) * u₁ := by
        calc γ₁⁻¹ * g₃ * γ₁ = TauCeti.stabilizeGL D hN_ge (γ₀⁻¹ * g₂ * γ₀) := by
              simp [γ₁, g₃, map_mul, map_inv]
          _ = TauCeti.stabilizeGL D hN_ge (v₀ * TauCeti.diagGL lastD₀ * u₀) := by rw [hfac₀]
          _ = v₁ * TauCeti.diagGL (fun i : Fin N ↦ if i.1 + 1 = n₂ then τ else 1) * u₁ := by
              simp only [map_mul, v₁, u₁]; rw [stabilizeGL_diagGL_last hN_ge τ]
      rcases lt_or_eq_of_le hN_ge with hlt | heq
      · let i₀ : Fin N := ⟨n₂ - 1, by omega⟩
        let i₁ : Fin N := ⟨N - 1, by omega⟩
        have hi : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
        let w : GL (Fin N) D := weylTransvection hi (1 : Dˣ)
        have hwE := weylTransvection_mem_elementarySubgroup (ι := Fin N) (R := D) hi 1
        refine ⟨γ₁ * w⁻¹, mul_mem hγ₁E (inv_mem hwE),
          w * v₁ * w⁻¹, weylTransvection_one_conj_stabilizeGL_lower (by omega) hlt hv₀,
          w * u₁ * w⁻¹, weylTransvection_one_conj_stabilizeGL_upper (by omega) hlt hu₀, ?_⟩
        have hdiag_swap :
            w * TauCeti.diagGL (fun i : Fin N ↦ if i.1 + 1 = n₂ then τ else 1) * w⁻¹ =
              TauCeti.diagGL (fun i : Fin N ↦ if i.1 + 1 = N then τ else 1) := by
          rw [weylTransvection_one_conj_diagGL hi]; congr 1; funext i
          have hcond : (Equiv.swap i₀ i₁ i).1 + 1 = n₂ ↔ i.1 + 1 = N := by
            have h1 : (Equiv.swap i₀ i₁ i).1 + 1 = n₂ ↔ Equiv.swap i₀ i₁ i = i₀ := by
              simp only [Fin.ext_iff, i₀]; omega
            have h2 : i.1 + 1 = N ↔ i = i₁ := by simp only [Fin.ext_iff, i₁]; omega
            rw [h1, h2]; exact Equiv.swap_apply_eq_iff.trans (by simp [Equiv.swap_apply_left])
          simp only [Function.comp_apply, hcond]
        calc (γ₁ * w⁻¹)⁻¹ * g₃ * (γ₁ * w⁻¹) = w * (γ₁⁻¹ * g₃ * γ₁) * w⁻¹ := by group
          _ = (w * v₁ * w⁻¹) *
                (w * TauCeti.diagGL (fun i : Fin N ↦ if i.1 + 1 = n₂ then τ else 1) * w⁻¹) *
                (w * u₁ * w⁻¹) := by rw [hfac₁]; group
          _ = (w * v₁ * w⁻¹) *
                TauCeti.diagGL (fun i : Fin N ↦ if i.1 + 1 = N then τ else 1) *
                (w * u₁ * w⁻¹) := by rw [hdiag_swap]
      · refine ⟨γ₁, hγ₁E, v₁, stabilizeGL_mem_lowerUnitriangularGroup hN_ge hv₀,
          u₁, stabilizeGL_mem_upperUnitriangularGroup hN_ge hu₀, ?_⟩
        simpa [heq] using hfac₁
    obtain ⟨γ₂, hγ₂E, v₂, hv₂, u₂, hu₂, hfac₂⟩ := hstab_fac
    let budget : Fin N → ℕ := fun i ↦ if i.1 < 2 then 0 else if i.1 < d + 2 then 1 else 0
    obtain ⟨γ₃, hγ₃E, v₃, hv₃, u₃, hu₃, ε, hfac₃, hε⟩ :=
      exists_conj_elementary_eq_lower_mul_diag_mul_upper_of_lastDiag
        (by omega : 2 ≤ N) g₃ hγ₂E hv₂ hu₂ hfac₂ budget (sum_budget_fin d N hN_ge_d ▸ hτ_prod)
    have hε0 : ε ⟨0, by omega⟩ = 1 :=
      Group.isCommutatorProduct_zero_iff.mp (by simpa [budget] using hε ⟨0, by omega⟩)
    have hε1 : ε ⟨1, by omega⟩ = 1 :=
      Group.isCommutatorProduct_zero_iff.mp (by simpa [budget] using hε ⟨1, by omega⟩)
    have hε_one : ∀ i : Fin N, Group.IsCommutatorProduct 1 (ε i) := fun i ↦
      (hε i).mono (by dsimp only [budget]; split_ifs <;> omega)
    obtain ⟨x', hx'E, y', hy'E, hxy'⟩ :=
      exists_commutatorElement_mem_elementary_eq_of_lower_mul_diag_mul_upper
        hdim (by omega : 2 ≤ N) hv₃ hu₃ hε_one hε0 hε1
    have hg₃_eq : g₃ = ⁅γ₃ * x' * γ₃⁻¹, γ₃ * y' * γ₃⁻¹⁆ := by
      have h1 : g₃ = γ₃ * (v₃ * TauCeti.diagGL ε * u₃) * γ₃⁻¹ := by rw [← hfac₃]; group
      rw [h1, ← hxy', commutatorElement_def, commutatorElement_def]; group
    refine ⟨TauCeti.StableGeneralLinearGroup.of D N (γ₃ * x' * γ₃⁻¹),
      TauCeti.StableGeneralLinearGroup.of_mem_elementarySubgroup
        (mul_mem (mul_mem hγ₃E hx'E) (inv_mem hγ₃E)),
      TauCeti.StableGeneralLinearGroup.of D N (γ₃ * y' * γ₃⁻¹),
      TauCeti.StableGeneralLinearGroup.of_mem_elementarySubgroup
        (mul_mem (mul_mem hγ₃E hy'E) (inv_mem hγ₃E)), ?_⟩
    rw [← map_commutatorElement, ← hg₃_eq, hg₃_of]

/-- `Group.IsCommutatorProduct 1` formulation for the stable elementary subgroup `E(D)`: every
element of `E(D)` is a single commutator in `E(D)` whenever `1 < dim_K D < ∞`. -/
theorem isCommutatorProduct_one_stableElementarySubgroup
    {K D : Type*} [Field K] [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D]
    [FiniteDimensional K D] (hdim : 1 < Module.finrank K D)
    (g : TauCeti.StableGeneralLinearGroup.elementarySubgroup D) :
    Group.IsCommutatorProduct 1 g := by
  obtain ⟨x, hx, y, hy, hxy⟩ := corollary_stable_elementary_single_commutator hdim g.2
  exact Group.isCommutatorProduct_one_iff_mem_commutatorSet.mpr ⟨⟨x, hx⟩, ⟨y, hy⟩, Subtype.ext hxy⟩

end StableElementary

/-! ### 4. Joint intended-domain instantiations on `ℍ[ℝ]` and constant-term witness -/

section WitnessAndErratum

/-- Joint intended-domain instantiation of all Section 3–5 main results on `K = ℝ`, `D = ℍ[ℝ]`:
`divUnitsCommutatorWidth ℍ[ℝ] = 1`, `nonCentralElemGLWidth n ℍ[ℝ] = 1` for all `n ≥ 2`,
`nonCentralElemWidth n ℍ[ℝ] = 1` for all `n ≥ 3`, and every element of the stable elementary
subgroup `E(ℍ[ℝ])` is a single commutator in `E(ℍ[ℝ])`. -/
theorem quatReal_joint_main_theorems :
    divUnitsCommutatorWidth ℍ[ℝ] = 1 ∧
      (∀ n : ℕ, 2 ≤ n → nonCentralElemGLWidth n ℍ[ℝ] = 1) ∧
      (∀ n : ℕ, 3 ≤ n → nonCentralElemWidth n ℍ[ℝ] = 1) ∧
      (∀ g ∈ TauCeti.StableGeneralLinearGroup.elementarySubgroup ℍ[ℝ],
        ∃ x ∈ TauCeti.StableGeneralLinearGroup.elementarySubgroup ℍ[ℝ],
          ∃ y ∈ TauCeti.StableGeneralLinearGroup.elementarySubgroup ℍ[ℝ], ⁅x, y⁆ = g) := by
  have hc_eq : divUnitsCommutatorWidth ℍ[ℝ] = 1 := by
    rw [divUnitsCommutatorWidth_def, commutatorWidth_quaternion_real_units]
  refine ⟨hc_eq, fun n hn ↦ ?_, fun n hn ↦ ?_, fun _ hg ↦
    corollary_stable_elementary_single_commutator one_lt_finrank_real_quaternion hg⟩
  · have hξ : ∀ ξ ∈ _root_.commutator ℍ[ℝ]ˣ, Group.IsCommutatorProduct n ξ :=
      divUnitsCommutatorWidth_le_coe_iff.mp
        (hc_eq.le.trans (by exact_mod_cast (by omega : 1 ≤ n)))
    have hle := (corollary_sufficient_gl one_lt_finrank_real_quaternion hn hξ).1
    have hlow := corollary_lower (n := n) (D := ℍ[ℝ]) hn (hc_eq ▸ le_rfl)
    have hge : 1 ≤ nonCentralElemGLWidth n ℍ[ℝ] := by
      by_contra hlt
      have h0 : nonCentralElemGLWidth n ℍ[ℝ] = 0 := by
        cases hW : nonCentralElemGLWidth n ℍ[ℝ] with
        | top => rw [hW] at hlt; exact absurd le_top hlt
        | coe k =>
          rw [hW] at hlt
          have hk0 : k = 0 := by by_contra hne; exact hlt (by exact_mod_cast Nat.pos_of_ne_zero hne)
          simp [hk0]
      rw [h0, zero_mul, hc_eq] at hlow
      have hpos : (1 : ℕ∞) ≤ 1 + ((2 * n ^ 2 - 3 * n + 1 : ℕ) : ℕ∞) := le_self_add
      exact absurd (hpos.trans hlow) (by decide)
    exact le_antisymm hle hge
  · have hξ : ∀ ξ ∈ _root_.commutator ℍ[ℝ]ˣ, Group.IsCommutatorProduct (n - 2) ξ :=
      divUnitsCommutatorWidth_le_coe_iff.mp
        (hc_eq.le.trans (by exact_mod_cast (by omega : 1 ≤ n - 2)))
    have hle := (corollary_sufficient_elementary one_lt_finrank_real_quaternion hn hξ).1
    obtain ⟨hg2E, _, hg2EC, hg2_notZ⟩ :=
      commutatorElement_transvectionUnit_notMem_center (n := n) (R := ℍ[ℝ]) (by omega)
    let h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    let g2 := ⁅TauCeti.transvectionUnit h01 (1 : ℍ[ℝ]),
      TauCeti.transvectionUnit h01.symm (1 : ℍ[ℝ])⁆
    have hg2E_notZ : (⟨g2, hg2E⟩ : TauCeti.elementarySubgroup (Fin n) ℍ[ℝ]) ∉
        Subgroup.center (TauCeti.elementarySubgroup (Fin n) ℍ[ℝ]) := fun hZ ↦
      hg2_notZ ((center_elementarySubgroup_eq (by omega) ⟨g2, hg2E⟩).mp hZ)
    have hne1 : (⟨g2, hg2E⟩ : TauCeti.elementarySubgroup (Fin n) ℍ[ℝ]) ≠ 1 := by
      intro h1
      have hg2_one : g2 = 1 := congrArg Subtype.val h1
      have hmem : g2 ∈ Subgroup.center (GL (Fin n) ℍ[ℝ]) := by
        rw [hg2_one]; exact one_mem _
      exact hg2_notZ hmem
    have hlen_ge1 : 1 ≤ Group.commutatorLength
        (⟨⟨g2, hg2E⟩, hg2EC hg2E⟩ :
          ↥(_root_.commutator (TauCeti.elementarySubgroup (Fin n) ℍ[ℝ]))) :=
      Nat.pos_of_ne_zero fun hz ↦
        hne1 (congrArg Subtype.val (Group.commutatorLength_eq_zero_iff.mp hz))
    have hge : 1 ≤ nonCentralElemWidth n ℍ[ℝ] :=
      le_trans (by exact_mod_cast hlen_ge1) (le_nonCentralElemWidth hg2E_notZ)
    exact le_antisymm hle hge

/-- Witness for the constant-term discrepancy on `main.tex` line 500 (`arXiv:2008.11773v3`;
see `README.md` `## Formalization Notes`): at `n = 2, d = 1`, `sKappa (kappaPow 2 1) = 10`,
whereas `d * (8 * n ^ 2 - 13 * n + 8) - (2 * n ^ 2 - 3 * n + 1)` evaluates to `11`. -/
theorem erratum_sKappa_kappaPow_finTwo_one :
    sKappa (kappaPow 2 1) = 10 ∧
      1 * (8 * 2 ^ 2 - 13 * 2 + 8) - (2 * 2 ^ 2 - 3 * 2 + 1) = 11 ∧
      sKappa (kappaPow 2 1) ≠ 1 * (8 * 2 ^ 2 - 13 * 2 + 8) - (2 * 2 ^ 2 - 3 * 2 + 1) := by
  have hs : sKappa (kappaPow 2 1) = 10 := by
    rw [sKappa_kappaPow (by decide) (by decide)]; decide
  exact ⟨hs, by decide, by rw [hs]; decide⟩

end WitnessAndErratum

end Papers.arxiv_2008_11773
