module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Crespo, Salomón Rebollo-Perdomo,
   Jorge L. Zapata, "Addition theorems for Ck real functions and applications in ordinary
   differential equations", arXiv:2012.04168, https://arxiv.org/abs/2012.04168. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Function
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Direct Addition and Double-Angle Theorems for $C^k$ Real Functions

This module formalizes Section 1 Eq. (1), Section 2.1, and the opening of Section 3 of Crespo,
Rebollo-Perdomo, and Zapata (`arXiv:2012.04168v1`), establishing the existence, regularity, maximal
domain, and uniqueness of explicit addition formulas and double-angle formulas for $C^k$ real
functions with nowhere-vanishing derivative on an open interval.

## Main declarations

- `IsAdditionFormulaOn`, `IsImplicitAdditionFormulaOn`, `IsDoubleAngleFormulaOn`: explicit
  addition, implicit addition (Section 1 Eq. (1)), and double-angle relations.
- `additionDomain`, `directAdditionFormula`: the maximal addition domain $\mathcal{D}_I$ and
  canonical explicit addition formula $R(x, y) = \phi(\phi^{-1}(x) + \phi^{-1}(y))$.
- `doubleAngleDomain`, `directDoubleAngleFormula`: the diagonal double-angle domain and
  canonical double-angle formula $R(x) = \phi(2\phi^{-1}(x))$.
- `strictMonoOn_or_strictAntiOn_of_deriv_ne_zero`, `isOpen_image_of_deriv_ne_zero`,
  `contDiffOn_invFunOn_of_deriv_ne_zero`, `isOpen_additionDomain`: inverse function theorem
  and openness lemmas on an open interval $I$.
- `direct_addition_theorem`: Theorem 2.1 (existence and $C^k$ regularity of `directAdditionFormula`
  on `additionDomain`).
- `additionDomain_eq_empty_of_Ioo_pos`, `additionDomain_eq_empty_of_Ioo_neg`,
  `additionDomain_nonempty_of_zero_mem`: Remark 2.2 (emptiness and nonemptiness criteria).
- `mem_additionDomain_iff_of_injOn`, `directAdditionFormula_unique`,
  `directAdditionFormula_unique_of_strictMonoOn`,
  `directAdditionFormula_unique_of_strictAntiOn`,
  `directAdditionFormula_unique_of_deriv_ne_zero`,
  `additionDomain_subset_of_isAdditionFormulaOn`,
  `eqOn_directAdditionFormula_of_isAdditionFormulaOn`: Section 2.1 maximality and Remark 2.3
  global domain characterization and uniqueness on `additionDomain`.
- `direct_doubleAngle_theorem`, `direct_doubleAngle_theorem_of_additionDomain`: Corollary 3.1
  (existence and $C^k$ regularity of `directDoubleAngleFormula` on `doubleAngleDomain`).
- `exp_directAdditionFormula_eq`, `expMul_isImplicitAdditionFormulaOn`,
  `expMul_isAdditionFormulaOn`, `expMul_directAdditionFormula_eq`: concrete verification on
  `Real.exp` and `fun t ↦ Real.exp (a * t)` (`a ≠ 0`).

## Axioms

All results in this module rely only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2012_04168

/-! ### Core Definitions and API Lemmas -/

/-- A bivariate function `R : ℝ × ℝ → ℝ` is an explicit addition formula for `φ : ℝ → ℝ` on
`I : Set ℝ` with domain `D : Set (ℝ × ℝ)` if `(φ t, φ τ) ∈ D` and `R (φ t, φ τ) = φ (t + τ)`
whenever `t ∈ I`, `τ ∈ I`, and `t + τ ∈ I`. -/
def IsAdditionFormulaOn (φ : ℝ → ℝ) (I : Set ℝ) (D : Set (ℝ × ℝ)) (R : ℝ × ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ τ ∈ I, t + τ ∈ I → (φ t, φ τ) ∈ D ∧ R (φ t, φ τ) = φ (t + τ)

theorem isAdditionFormulaOn_def :
    IsAdditionFormulaOn = fun φ I D R ↦
      ∀ t ∈ I, ∀ τ ∈ I, t + τ ∈ I → (φ t, φ τ) ∈ D ∧ R (φ t, φ τ) = φ (t + τ) := by
  delta IsAdditionFormulaOn
  rfl

@[simp]
theorem isAdditionFormulaOn_iff (φ : ℝ → ℝ) (I : Set ℝ) (D : Set (ℝ × ℝ)) (R : ℝ × ℝ → ℝ) :
    IsAdditionFormulaOn φ I D R ↔
      ∀ t ∈ I, ∀ τ ∈ I, t + τ ∈ I → (φ t, φ τ) ∈ D ∧ R (φ t, φ τ) = φ (t + τ) := by
  rw [isAdditionFormulaOn_def]

/-- **Section 1, Eq. (1)**: A trivariate function `G : ℝ × ℝ × ℝ → ℝ` is an implicit addition
formula for `φ : ℝ → ℝ` on `I : Set ℝ` if `G (φ t, φ τ, φ (t + τ)) = 0` whenever `t ∈ I`,
`τ ∈ I`, and `t + τ ∈ I`. -/
def IsImplicitAdditionFormulaOn (φ : ℝ → ℝ) (I : Set ℝ) (G : ℝ × ℝ × ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ τ ∈ I, t + τ ∈ I → G (φ t, φ τ, φ (t + τ)) = 0

theorem isImplicitAdditionFormulaOn_def :
    IsImplicitAdditionFormulaOn = fun φ I G ↦
      ∀ t ∈ I, ∀ τ ∈ I, t + τ ∈ I → G (φ t, φ τ, φ (t + τ)) = 0 := by
  delta IsImplicitAdditionFormulaOn
  rfl

@[simp]
theorem isImplicitAdditionFormulaOn_iff (φ : ℝ → ℝ) (I : Set ℝ) (G : ℝ × ℝ × ℝ → ℝ) :
    IsImplicitAdditionFormulaOn φ I G ↔
      ∀ t ∈ I, ∀ τ ∈ I, t + τ ∈ I → G (φ t, φ τ, φ (t + τ)) = 0 := by
  rw [isImplicitAdditionFormulaOn_def]

/-- A univariate function `R : ℝ → ℝ` is a double-angle formula for `φ : ℝ → ℝ` on `I : Set ℝ`
with domain `U : Set ℝ` if `φ t ∈ U` and `R (φ t) = φ (2 * t)` whenever `t ∈ I` and
`2 * t ∈ I`. -/
def IsDoubleAngleFormulaOn (φ : ℝ → ℝ) (I : Set ℝ) (U : Set ℝ) (R : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, 2 * t ∈ I → φ t ∈ U ∧ R (φ t) = φ (2 * t)

theorem isDoubleAngleFormulaOn_def :
    IsDoubleAngleFormulaOn = fun φ I U R ↦
      ∀ t ∈ I, 2 * t ∈ I → φ t ∈ U ∧ R (φ t) = φ (2 * t) := by
  delta IsDoubleAngleFormulaOn
  rfl

@[simp]
theorem isDoubleAngleFormulaOn_iff (φ : ℝ → ℝ) (I : Set ℝ) (U : Set ℝ) (R : ℝ → ℝ) :
    IsDoubleAngleFormulaOn φ I U R ↔
      ∀ t ∈ I, 2 * t ∈ I → φ t ∈ U ∧ R (φ t) = φ (2 * t) := by
  rw [isDoubleAngleFormulaOn_def]

/-- The addition domain $\mathcal{D}_I$ of `φ : ℝ → ℝ` on `I : Set ℝ`, consisting of all pairs
`(φ t, φ τ)` where `t, τ, t + τ ∈ I`. -/
def additionDomain (φ : ℝ → ℝ) (I : Set ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ t ∈ I, ∃ τ ∈ I, φ t = p.1 ∧ φ τ = p.2 ∧ t + τ ∈ I}

theorem additionDomain_def :
    additionDomain = fun φ I ↦
      {p : ℝ × ℝ | ∃ t ∈ I, ∃ τ ∈ I, φ t = p.1 ∧ φ τ = p.2 ∧ t + τ ∈ I} := by
  delta additionDomain
  rfl

@[simp]
theorem mem_additionDomain_iff (φ : ℝ → ℝ) (I : Set ℝ) (p : ℝ × ℝ) :
    p ∈ additionDomain φ I ↔ ∃ t ∈ I, ∃ τ ∈ I, φ t = p.1 ∧ φ τ = p.2 ∧ t + τ ∈ I := by
  rw [additionDomain_def]
  rfl

/-- The canonical explicit addition formula $R(x, y) = \phi(\phi^{-1}(x) + \phi^{-1}(y))$
constructed using `Function.invFunOn φ I`. -/
noncomputable def directAdditionFormula (φ : ℝ → ℝ) (I : Set ℝ) : ℝ × ℝ → ℝ :=
  fun p ↦ φ (Function.invFunOn φ I p.1 + Function.invFunOn φ I p.2)

theorem directAdditionFormula_def :
    directAdditionFormula = fun φ I p ↦
      φ (Function.invFunOn φ I p.1 + Function.invFunOn φ I p.2) := by
  delta directAdditionFormula
  rfl

@[simp]
theorem directAdditionFormula_apply (φ : ℝ → ℝ) (I : Set ℝ) (p : ℝ × ℝ) :
    directAdditionFormula φ I p =
      φ (Function.invFunOn φ I p.1 + Function.invFunOn φ I p.2) := by
  rw [directAdditionFormula_def]

/-- The canonical double-angle formula $R(x) = \phi(2\phi^{-1}(x))$ obtained by restricting
`directAdditionFormula φ I` to the diagonal. -/
noncomputable def directDoubleAngleFormula (φ : ℝ → ℝ) (I : Set ℝ) : ℝ → ℝ :=
  fun x ↦ directAdditionFormula φ I (x, x)

theorem directDoubleAngleFormula_def :
    directDoubleAngleFormula = fun φ I x ↦ directAdditionFormula φ I (x, x) := by
  delta directDoubleAngleFormula
  rfl

theorem directDoubleAngleFormula_apply_pair (φ : ℝ → ℝ) (I : Set ℝ) (x : ℝ) :
    directDoubleAngleFormula φ I x = directAdditionFormula φ I (x, x) := by
  rw [directDoubleAngleFormula_def]

@[simp]
theorem directDoubleAngleFormula_apply (φ : ℝ → ℝ) (I : Set ℝ) (x : ℝ) :
    directDoubleAngleFormula φ I x =
      φ (Function.invFunOn φ I x + Function.invFunOn φ I x) := by
  rw [directDoubleAngleFormula_apply_pair, directAdditionFormula_apply]

/-- The diagonal double-angle domain $\{x \in \mathbb{R} \mid (x, x) \in \mathcal{D}_I\}$. -/
def doubleAngleDomain (φ : ℝ → ℝ) (I : Set ℝ) : Set ℝ :=
  {x : ℝ | (x, x) ∈ additionDomain φ I}

theorem doubleAngleDomain_def :
    doubleAngleDomain = fun φ I ↦ {x : ℝ | (x, x) ∈ additionDomain φ I} := by
  delta doubleAngleDomain
  rfl

theorem mem_doubleAngleDomain_iff_pair (φ : ℝ → ℝ) (I : Set ℝ) (x : ℝ) :
    x ∈ doubleAngleDomain φ I ↔ (x, x) ∈ additionDomain φ I := by
  rw [doubleAngleDomain_def]
  rfl

@[simp]
theorem mem_doubleAngleDomain_iff (φ : ℝ → ℝ) (I : Set ℝ) (x : ℝ) :
    x ∈ doubleAngleDomain φ I ↔ ∃ t ∈ I, ∃ τ ∈ I, φ t = x ∧ φ τ = x ∧ t + τ ∈ I := by
  rw [mem_doubleAngleDomain_iff_pair, mem_additionDomain_iff]

theorem mem_additionDomain_of_mem {φ : ℝ → ℝ} {I : Set ℝ} {t τ : ℝ}
    (ht : t ∈ I) (hτ : τ ∈ I) (htτ : t + τ ∈ I) :
    (φ t, φ τ) ∈ additionDomain φ I :=
  (mem_additionDomain_iff φ I (φ t, φ τ)).mpr ⟨t, ht, τ, hτ, rfl, rfl, htτ⟩

theorem mem_doubleAngleDomain_of_mem {φ : ℝ → ℝ} {I : Set ℝ} {t : ℝ}
    (ht : t ∈ I) (h2t : 2 * t ∈ I) :
    φ t ∈ doubleAngleDomain φ I :=
  (mem_doubleAngleDomain_iff φ I (φ t)).mpr
    ⟨t, ht, t, ht, rfl, rfl, by simpa [two_mul] using h2t⟩

/-- When `φ` is injective on `I`, `additionDomain φ I` coincides with the inverse-image
characterization `{(x, y) ∈ (φ '' I) ×ˢ (φ '' I) | invFunOn φ I x + invFunOn φ I y ∈ I}`. -/
theorem mem_additionDomain_iff_invFunOn {φ : ℝ → ℝ} {I : Set ℝ} (hinj : Set.InjOn φ I)
    (p : ℝ × ℝ) :
    p ∈ additionDomain φ I ↔
      p.1 ∈ φ '' I ∧ p.2 ∈ φ '' I ∧
        Function.invFunOn φ I p.1 + Function.invFunOn φ I p.2 ∈ I := by
  rw [mem_additionDomain_iff]
  constructor
  · rintro ⟨t, ht, τ, hτ, h1, h2, htτ⟩
    have hp1 : p.1 ∈ φ '' I := ⟨t, ht, h1⟩
    have hp2 : p.2 ∈ φ '' I := ⟨τ, hτ, h2⟩
    have inv1 : Function.invFunOn φ I p.1 = t :=
      hinj (Function.invFunOn_mem hp1) ht ((Function.invFunOn_eq hp1).trans h1.symm)
    have inv2 : Function.invFunOn φ I p.2 = τ :=
      hinj (Function.invFunOn_mem hp2) hτ ((Function.invFunOn_eq hp2).trans h2.symm)
    refine ⟨hp1, hp2, ?_⟩
    rwa [inv1, inv2]
  · rintro ⟨hp1, hp2, hsum⟩
    exact ⟨Function.invFunOn φ I p.1, Function.invFunOn_mem hp1,
      Function.invFunOn φ I p.2, Function.invFunOn_mem hp2,
      Function.invFunOn_eq hp1, Function.invFunOn_eq hp2, hsum⟩

/-- On an order-connected set `I`, `doubleAngleDomain φ I` is nonempty if and only if
`additionDomain φ I` is nonempty. -/
theorem doubleAngleDomain_nonempty_iff_additionDomain_nonempty {φ : ℝ → ℝ} {I : Set ℝ}
    (hI_conn : I.OrdConnected) :
    (doubleAngleDomain φ I).Nonempty ↔ (additionDomain φ I).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨(x, x), (mem_doubleAngleDomain_iff_pair φ I x).mp hx⟩
  · rintro ⟨p, hp⟩
    rcases (mem_additionDomain_iff φ I p).mp hp with ⟨t, ht, τ, hτ, _, _, htτ⟩
    by_cases hs_nonneg : 0 ≤ min t τ
    · set s := min t τ
      have hs : s ∈ I := by
        rcases le_total t τ with h | h
        · simpa [s, min_eq_left h] using ht
        · simpa [s, min_eq_right h] using hτ
      have hs1 : s ≤ t := min_le_left t τ
      have hs2 : s ≤ τ := min_le_right t τ
      have h2s : 2 * s ∈ I := hI_conn.out hs htτ ⟨by linarith, by linarith⟩
      exact ⟨φ s, mem_doubleAngleDomain_of_mem hs h2s⟩
    · push Not at hs_nonneg
      by_cases hM_nonneg : 0 ≤ max t τ
      · have hs : min t τ ∈ I := by
          rcases le_total t τ with h | h
          · simpa [min_eq_left h] using ht
          · simpa [min_eq_right h] using hτ
        have hM : max t τ ∈ I := by
          rcases le_total t τ with h | h
          · simpa [max_eq_right h] using hτ
          · simpa [max_eq_left h] using ht
        have h0 : (0 : ℝ) ∈ I := hI_conn.out hs hM ⟨le_of_lt hs_nonneg, hM_nonneg⟩
        exact ⟨φ 0, mem_doubleAngleDomain_of_mem h0 (by simpa using h0)⟩
      · push Not at hM_nonneg
        set M := max t τ
        have hM : M ∈ I := by
          rcases le_total t τ with h | h
          · simpa [M, max_eq_right h] using hτ
          · simpa [M, max_eq_left h] using ht
        have hM1 : t ≤ M := le_max_left t τ
        have hM2 : τ ≤ M := le_max_right t τ
        have h2M : 2 * M ∈ I := hI_conn.out htτ hM ⟨by linarith, by linarith⟩
        exact ⟨φ M, mem_doubleAngleDomain_of_mem hM h2M⟩

/-! ### Inverse Function Theorem and Openness Helpers -/

/-- On an order-connected open set `I : Set ℝ`, a continuous derivative that vanishes nowhere on
`I` has constant strict sign. -/
theorem deriv_pos_or_neg_of_deriv_ne_zero {φ : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : I.OrdConnected) {k : WithTop ℕ∞} (hk : 1 ≤ k)
    (hφ : ContDiffOn ℝ k φ I) (hφ' : ∀ t ∈ I, deriv φ t ≠ 0) :
    (∀ t ∈ I, 0 < deriv φ t) ∨ (∀ t ∈ I, deriv φ t < 0) := by
  by_cases hI_ne : I.Nonempty
  · have hderiv_cont : ContinuousOn (deriv φ) I :=
      (hφ.deriv_of_isOpen hI_open (by rwa [zero_add])).continuousOn
    rcases hI_ne with ⟨t₀, ht₀⟩
    rcases lt_or_gt_of_ne (hφ' t₀ ht₀) with hneg₀ | hpos₀
    · right
      intro t ht
      by_contra hnot
      push Not at hnot
      have hpos : 0 < deriv φ t := lt_of_le_of_ne hnot (Ne.symm (hφ' t ht))
      have hsub : Set.Icc (deriv φ t₀) (deriv φ t) ⊆ deriv φ '' I := by
        rcases le_total t₀ t with hle | hle
        · have hseg : Set.Icc t₀ t ⊆ I := hI_conn.out ht₀ ht
          exact (intermediate_value_Icc hle (hderiv_cont.mono hseg)).trans
            (Set.image_mono hseg)
        · have hseg : Set.Icc t t₀ ⊆ I := hI_conn.out ht ht₀
          exact (intermediate_value_Icc' hle (hderiv_cont.mono hseg)).trans
            (Set.image_mono hseg)
      rcases hsub ⟨le_of_lt hneg₀, le_of_lt hpos⟩ with ⟨s, hs, hs0⟩
      exact hφ' s hs hs0
    · left
      intro t ht
      by_contra hnot
      push Not at hnot
      have hneg : deriv φ t < 0 := lt_of_le_of_ne hnot (hφ' t ht)
      have hsub : Set.Icc (deriv φ t) (deriv φ t₀) ⊆ deriv φ '' I := by
        rcases le_total t t₀ with hle | hle
        · have hseg : Set.Icc t t₀ ⊆ I := hI_conn.out ht ht₀
          exact (intermediate_value_Icc hle (hderiv_cont.mono hseg)).trans
            (Set.image_mono hseg)
        · have hseg : Set.Icc t₀ t ⊆ I := hI_conn.out ht₀ ht
          exact (intermediate_value_Icc' hle (hderiv_cont.mono hseg)).trans
            (Set.image_mono hseg)
      rcases hsub ⟨le_of_lt hneg, le_of_lt hpos₀⟩ with ⟨s, hs, hs0⟩
      exact hφ' s hs hs0
  · left
    intro t ht
    exact False.elim (hI_ne ⟨t, ht⟩)

/-- A $C^k$ function ($k \ge 1$) with nowhere-vanishing derivative on an open interval `I` is
either strictly increasing or strictly decreasing on `I`. -/
theorem strictMonoOn_or_strictAntiOn_of_deriv_ne_zero {φ : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : I.OrdConnected) {k : WithTop ℕ∞} (hk : 1 ≤ k)
    (hφ : ContDiffOn ℝ k φ I) (hφ' : ∀ t ∈ I, deriv φ t ≠ 0) :
    StrictMonoOn φ I ∨ StrictAntiOn φ I := by
  have hint : interior I = I := hI_open.interior_eq
  rcases deriv_pos_or_neg_of_deriv_ne_zero hI_open hI_conn hk hφ hφ' with hpos | hneg
  · left
    exact strictMonoOn_of_deriv_pos hI_conn.convex hφ.continuousOn (by simpa [hint] using hpos)
  · right
    exact strictAntiOn_of_deriv_neg hI_conn.convex hφ.continuousOn (by simpa [hint] using hneg)

/-- A $C^k$ function ($k \ge 1$) with nowhere-vanishing derivative on an open interval `I` is
injective on `I`. -/
theorem injOn_of_deriv_ne_zero {φ : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : I.OrdConnected) {k : WithTop ℕ∞} (hk : 1 ≤ k)
    (hφ : ContDiffOn ℝ k φ I) (hφ' : ∀ t ∈ I, deriv φ t ≠ 0) :
    Set.InjOn φ I := by
  rcases strictMonoOn_or_strictAntiOn_of_deriv_ne_zero hI_open hI_conn hk hφ hφ' with hm | ha
  · exact hm.injOn
  · exact ha.injOn

private noncomputable def derivEquivOfNeZero {c : ℝ} (hc : c ≠ 0) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc)

private theorem hasFDerivAt_of_deriv_ne_zero {φ : ℝ → ℝ} {t : ℝ}
    (hdiff : DifferentiableAt ℝ φ t) {hc : deriv φ t ≠ 0} :
    HasFDerivAt φ ((derivEquivOfNeZero hc : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) t := by
  have hd : HasDerivAt φ (deriv φ t) t := hdiff.hasDerivAt
  convert hd.hasFDerivAt using 1
  ext
  simp [derivEquivOfNeZero, mul_comm]

/-- The image `φ '' I` of a $C^k$ function ($k \ge 1$) with nowhere-vanishing derivative on an
open set `I : Set ℝ` is open. -/
theorem isOpen_image_of_deriv_ne_zero {φ : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) {k : WithTop ℕ∞} (hk : 1 ≤ k)
    (hφ : ContDiffOn ℝ k φ I) (hφ' : ∀ t ∈ I, deriv φ t ≠ 0) :
    IsOpen (φ '' I) := by
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0] at hk
    exact not_le_of_gt (by decide : (0 : WithTop ℕ∞) < 1) hk
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨t, ht, rfl⟩
  have hφ_at : ContDiffAt ℝ k φ t := hφ.contDiffAt (hI_open.mem_nhds ht)
  have hdiff : DifferentiableAt ℝ φ t := hφ_at.differentiableAt (by positivity)
  have hf' := hasFDerivAt_of_deriv_ne_zero hdiff (hc := hφ' t ht)
  let e := hφ_at.toOpenPartialHomeomorph φ hf' hk0
  have ht_src : t ∈ e.source := hφ_at.mem_toOpenPartialHomeomorph_source hf' hk0
  have hyt_tgt : φ t ∈ e.target := hφ_at.image_mem_toOpenPartialHomeomorph_target hf' hk0
  have hU_open : IsOpen (e.source ∩ I) := e.open_source.inter hI_open
  have hV_open : IsOpen (e.target ∩ e.symm ⁻¹' (e.source ∩ I)) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hU_open
  have hyt_V : φ t ∈ e.target ∩ e.symm ⁻¹' (e.source ∩ I) := by
    refine ⟨hyt_tgt, ?_⟩
    change e.symm (φ t) ∈ e.source ∩ I
    have hsymm_eq : e.symm (φ t) = t := by
      have hcoe : e t = φ t := rfl
      rw [← hcoe]
      exact e.left_inv ht_src
    rw [hsymm_eq]
    exact ⟨ht_src, ht⟩
  refine Filter.mem_of_superset (hV_open.mem_nhds hyt_V) ?_
  rintro z ⟨hz_tgt, hz_pre⟩
  refine ⟨e.symm z, hz_pre.2, ?_⟩
  have hcoe : e (e.symm z) = φ (e.symm z) := rfl
  rw [← hcoe]
  exact e.right_inv hz_tgt

/-- At any `t ∈ I`, `Function.invFunOn φ I` is $C^k$ at `φ t`. -/
theorem contDiffAt_invFunOn_of_deriv_ne_zero {φ : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : I.OrdConnected) {k : WithTop ℕ∞} (hk : 1 ≤ k)
    (hφ : ContDiffOn ℝ k φ I) (hφ' : ∀ t ∈ I, deriv φ t ≠ 0) {t : ℝ} (ht : t ∈ I) :
    ContDiffAt ℝ k (Function.invFunOn φ I) (φ t) := by
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0] at hk
    exact not_le_of_gt (by decide : (0 : WithTop ℕ∞) < 1) hk
  have hinj : Set.InjOn φ I := injOn_of_deriv_ne_zero hI_open hI_conn hk hφ hφ'
  have hφ_at : ContDiffAt ℝ k φ t := hφ.contDiffAt (hI_open.mem_nhds ht)
  have hdiff : DifferentiableAt ℝ φ t := hφ_at.differentiableAt (by positivity)
  have hf' := hasFDerivAt_of_deriv_ne_zero hdiff (hc := hφ' t ht)
  let e := hφ_at.toOpenPartialHomeomorph φ hf' hk0
  have ht_src : t ∈ e.source := hφ_at.mem_toOpenPartialHomeomorph_source hf' hk0
  have hyt_tgt : φ t ∈ e.target := hφ_at.image_mem_toOpenPartialHomeomorph_target hf' hk0
  have hsymm_eq : e.symm (φ t) = t := by
    have hcoe : e t = φ t := rfl
    rw [← hcoe]
    exact e.left_inv ht_src
  have he_symm_cd : ContDiffAt ℝ k e.symm (φ t) := by
    refine e.contDiffAt_symm_deriv (hφ' t ht) hyt_tgt ?_ ?_
    · rw [hsymm_eq]
      exact hdiff.hasDerivAt
    · rw [hsymm_eq]
      exact hφ_at
  have hU_open : IsOpen (e.source ∩ I) := e.open_source.inter hI_open
  have hV_open : IsOpen (e.target ∩ e.symm ⁻¹' (e.source ∩ I)) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hU_open
  have hyt_V : φ t ∈ e.target ∩ e.symm ⁻¹' (e.source ∩ I) := by
    refine ⟨hyt_tgt, ?_⟩
    change e.symm (φ t) ∈ e.source ∩ I
    rw [hsymm_eq]
    exact ⟨ht_src, ht⟩
  refine he_symm_cd.congr_of_eventuallyEq ?_
  filter_upwards [hV_open.mem_nhds hyt_V] with z ⟨hz_tgt, hz_pre⟩
  have hcoe : e (e.symm z) = φ (e.symm z) := rfl
  have hφ_symm : φ (e.symm z) = z := by
    rw [← hcoe]
    exact e.right_inv hz_tgt
  have hz_im : z ∈ φ '' I := ⟨e.symm z, hz_pre.2, hφ_symm⟩
  exact hinj (Function.invFunOn_mem hz_im) hz_pre.2
    ((Function.invFunOn_eq hz_im).trans hφ_symm.symm)

/-- The inverse function theorem on an open interval `I`: `Function.invFunOn φ I` is $C^k$ on
`φ '' I`. -/
theorem contDiffOn_invFunOn_of_deriv_ne_zero {φ : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : I.OrdConnected) {k : WithTop ℕ∞} (hk : 1 ≤ k)
    (hφ : ContDiffOn ℝ k φ I) (hφ' : ∀ t ∈ I, deriv φ t ≠ 0) :
    ContDiffOn ℝ k (Function.invFunOn φ I) (φ '' I) := by
  rintro y ⟨t, ht, rfl⟩
  exact (contDiffAt_invFunOn_of_deriv_ne_zero hI_open hI_conn hk hφ hφ' ht).contDiffWithinAt

/-- The addition domain `additionDomain φ I` is open whenever `φ` is $C^k$ ($k \ge 1$) with
nowhere-vanishing derivative on an open interval `I`. -/
theorem isOpen_additionDomain {φ : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : I.OrdConnected) {k : WithTop ℕ∞} (hk : 1 ≤ k)
    (hφ : ContDiffOn ℝ k φ I) (hφ' : ∀ t ∈ I, deriv φ t ≠ 0) :
    IsOpen (additionDomain φ I) := by
  have hinj : Set.InjOn φ I := injOn_of_deriv_ne_zero hI_open hI_conn hk hφ hφ'
  have him_open : IsOpen (φ '' I) := isOpen_image_of_deriv_ne_zero hI_open hk hφ hφ'
  have hinv_cont : ContinuousOn (Function.invFunOn φ I) (φ '' I) :=
    (contDiffOn_invFunOn_of_deriv_ne_zero hI_open hI_conn hk hφ hφ').continuousOn
  have hχ_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ Function.invFunOn φ I p.1 + Function.invFunOn φ I p.2)
        ((φ '' I) ×ˢ (φ '' I)) :=
    (hinv_cont.comp continuous_fst.continuousOn
      (fun (_ : ℝ × ℝ) (hp : _ ∈ (φ '' I) ×ˢ (φ '' I)) ↦ hp.1)).add
      (hinv_cont.comp continuous_snd.continuousOn
        (fun (_ : ℝ × ℝ) (hp : _ ∈ (φ '' I) ×ˢ (φ '' I)) ↦ hp.2))
  have heq :
      additionDomain φ I =
        ((φ '' I) ×ˢ (φ '' I)) ∩
          (fun p : ℝ × ℝ ↦ Function.invFunOn φ I p.1 + Function.invFunOn φ I p.2) ⁻¹' I := by
    ext p
    rw [mem_additionDomain_iff_invFunOn hinj, Set.mem_inter_iff, Set.mem_prod, Set.mem_preimage,
      and_assoc]
  rw [heq]
  exact hχ_cont.isOpen_inter_preimage (him_open.prod him_open) hI_open

/-- `directAdditionFormula φ I` is $C^k$ on `additionDomain φ I`. -/
theorem contDiffOn_directAdditionFormula {φ : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : I.OrdConnected) {k : WithTop ℕ∞} (hk : 1 ≤ k)
    (hφ : ContDiffOn ℝ k φ I) (hφ' : ∀ t ∈ I, deriv φ t ≠ 0) :
    ContDiffOn ℝ k (directAdditionFormula φ I) (additionDomain φ I) := by
  have hinj : Set.InjOn φ I := injOn_of_deriv_ne_zero hI_open hI_conn hk hφ hφ'
  have hinv_cd : ContDiffOn ℝ k (Function.invFunOn φ I) (φ '' I) :=
    contDiffOn_invFunOn_of_deriv_ne_zero hI_open hI_conn hk hφ hφ'
  have h1 : ContDiffOn ℝ k (fun p : ℝ × ℝ ↦ Function.invFunOn φ I p.1) (additionDomain φ I) := by
    refine hinv_cd.comp contDiff_fst.contDiffOn ?_
    intro p hp
    exact ((mem_additionDomain_iff_invFunOn hinj p).mp hp).1
  have h2 : ContDiffOn ℝ k (fun p : ℝ × ℝ ↦ Function.invFunOn φ I p.2) (additionDomain φ I) := by
    refine hinv_cd.comp contDiff_snd.contDiffOn ?_
    intro p hp
    exact ((mem_additionDomain_iff_invFunOn hinj p).mp hp).2.1
  have hsum :
      ContDiffOn ℝ k (fun p : ℝ × ℝ ↦ Function.invFunOn φ I p.1 + Function.invFunOn φ I p.2)
        (additionDomain φ I) :=
    h1.add h2
  refine hφ.comp hsum ?_
  intro p hp
  exact ((mem_additionDomain_iff_invFunOn hinj p).mp hp).2.2

/-- `directAdditionFormula φ I` satisfies the explicit addition identity on `additionDomain φ I`
whenever `φ` is injective on `I`. -/
theorem isAdditionFormulaOn_directAdditionFormula {φ : ℝ → ℝ} {I : Set ℝ}
    (hinj : Set.InjOn φ I) :
    IsAdditionFormulaOn φ I (additionDomain φ I) (directAdditionFormula φ I) := by
  intro t ht τ hτ htτ
  refine ⟨mem_additionDomain_of_mem ht hτ htτ, ?_⟩
  have inv_t : Function.invFunOn φ I (φ t) = t :=
    hinj (Function.invFunOn_mem ⟨t, ht, rfl⟩) ht (Function.invFunOn_eq ⟨t, ht, rfl⟩)
  have inv_τ : Function.invFunOn φ I (φ τ) = τ :=
    hinj (Function.invFunOn_mem ⟨τ, hτ, rfl⟩) hτ (Function.invFunOn_eq ⟨τ, hτ, rfl⟩)
  simp [inv_t, inv_τ]

/-! ### Main Theorems and Remarks (Section 2.1 & Corollary 3.1) -/

/-- **Theorem 2.1**: Let `I` be a real open interval and
`φ : ℝ → ℝ` a $C^k$ function ($k \ge 1$) with nonempty addition domain `additionDomain φ I` and
nowhere-vanishing derivative on `I`. Then `additionDomain φ I` is open and
`directAdditionFormula φ I` is a $C^k$ explicit addition formula for `φ` on
`additionDomain φ I`. -/
theorem direct_addition_theorem {φ : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : I.OrdConnected) {k : WithTop ℕ∞} (hk : 1 ≤ k)
    (hφ : ContDiffOn ℝ k φ I) (hφ' : ∀ t ∈ I, deriv φ t ≠ 0)
    (_hD : (additionDomain φ I).Nonempty) :
    IsOpen (additionDomain φ I) ∧
      ContDiffOn ℝ k (directAdditionFormula φ I) (additionDomain φ I) ∧
      IsAdditionFormulaOn φ I (additionDomain φ I) (directAdditionFormula φ I) := by
  have hinj : Set.InjOn φ I := injOn_of_deriv_ne_zero hI_open hI_conn hk hφ hφ'
  exact ⟨isOpen_additionDomain hI_open hI_conn hk hφ hφ',
    contDiffOn_directAdditionFormula hI_open hI_conn hk hφ hφ',
    isAdditionFormulaOn_directAdditionFormula hinj⟩

/-- **Remark 2.2** (positive interval case): For `I = Set.Ioo a b` with `0 < a` and `b / 2 ≤ a`,
the addition domain `additionDomain φ I` is empty. -/
theorem additionDomain_eq_empty_of_Ioo_pos (φ : ℝ → ℝ) {a b : ℝ} (_ha : 0 < a) (hab : b / 2 ≤ a) :
    additionDomain φ (Set.Ioo a b) = ∅ := by
  ext p
  simp only [mem_additionDomain_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
  rintro ⟨t, ⟨hat, _⟩, τ, ⟨haτ, _⟩, _, _, _, htτb⟩
  linarith

/-- **Remark 2.2** (negative interval case): For `I = Set.Ioo a b` with `b < 0` and `b ≤ a / 2`,
the addition domain `additionDomain φ I` is empty. -/
theorem additionDomain_eq_empty_of_Ioo_neg (φ : ℝ → ℝ) {a b : ℝ} (_hb : b < 0) (hab : b ≤ a / 2) :
    additionDomain φ (Set.Ioo a b) = ∅ := by
  ext p
  simp only [mem_additionDomain_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
  rintro ⟨t, ⟨_, htb⟩, τ, ⟨_, hτb⟩, _, _, hatτ, _⟩
  linarith

/-- **Remark 2.2** (origin neighborhood case): Whenever `0 ∈ I`, `(φ 0, φ 0)` lies in
`additionDomain φ I`. -/
theorem mem_additionDomain_zero_of_zero_mem (φ : ℝ → ℝ) {I : Set ℝ} (h0 : 0 ∈ I) :
    (φ 0, φ 0) ∈ additionDomain φ I :=
  (mem_additionDomain_iff φ I (φ 0, φ 0)).mpr ⟨0, h0, 0, h0, rfl, rfl, by simpa using h0⟩

/-- **Remark 2.2** (nonemptiness when `0 ∈ I`): Whenever `0 ∈ I`, `additionDomain φ I` is
nonempty. -/
theorem additionDomain_nonempty_of_zero_mem (φ : ℝ → ℝ) {I : Set ℝ} (h0 : 0 ∈ I) :
    (additionDomain φ I).Nonempty :=
  ⟨(φ 0, φ 0), mem_additionDomain_zero_of_zero_mem φ h0⟩

/-- Whenever `0 ∈ I`, `φ 0` lies in `doubleAngleDomain φ I`. -/
theorem mem_doubleAngleDomain_zero_of_zero_mem (φ : ℝ → ℝ) {I : Set ℝ} (h0 : 0 ∈ I) :
    φ 0 ∈ doubleAngleDomain φ I :=
  (mem_doubleAngleDomain_iff_pair φ I (φ 0)).mpr (mem_additionDomain_zero_of_zero_mem φ h0)

/-- Whenever `0 ∈ I`, `doubleAngleDomain φ I` is nonempty. -/
theorem doubleAngleDomain_nonempty_of_zero_mem (φ : ℝ → ℝ) {I : Set ℝ} (h0 : 0 ∈ I) :
    (doubleAngleDomain φ I).Nonempty :=
  ⟨φ 0, mem_doubleAngleDomain_zero_of_zero_mem φ h0⟩

/-- **Remark 2.3** (global domain characterization for injective functions): When `Set.InjOn φ I`,
for `t ∈ I` and `τ ∈ I`, `(φ t, φ τ) ∈ additionDomain φ I` holds if and only if `t + τ ∈ I`. -/
theorem mem_additionDomain_iff_of_injOn {φ : ℝ → ℝ} {I : Set ℝ} (hinj : Set.InjOn φ I)
    {t τ : ℝ} (ht : t ∈ I) (hτ : τ ∈ I) :
    (φ t, φ τ) ∈ additionDomain φ I ↔ t + τ ∈ I := by
  rw [mem_additionDomain_iff]
  constructor
  · rintro ⟨t', ht', τ', hτ', h1, h2, htτ'⟩
    have heq1 : t' = t := hinj ht' ht h1
    have heq2 : τ' = τ := hinj hτ' hτ h2
    rwa [← heq1, ← heq2]
  · exact fun htτ ↦ ⟨t, ht, τ, hτ, rfl, rfl, htτ⟩

/-- Diagonal specialization of `mem_additionDomain_iff_of_injOn`: when `Set.InjOn φ I` and `t ∈ I`,
`φ t ∈ doubleAngleDomain φ I` holds if and only if `2 * t ∈ I`. -/
theorem mem_doubleAngleDomain_iff_of_injOn {φ : ℝ → ℝ} {I : Set ℝ} (hinj : Set.InjOn φ I)
    {t : ℝ} (ht : t ∈ I) :
    φ t ∈ doubleAngleDomain φ I ↔ 2 * t ∈ I := by
  rw [mem_doubleAngleDomain_iff_pair, mem_additionDomain_iff_of_injOn hinj ht ht, two_mul]

/-- **Section 2.1 (Maximality of `additionDomain φ I`)**: If `R` is an explicit addition formula
for `φ` on `I` with domain `D`, then `additionDomain φ I ⊆ D`. -/
theorem additionDomain_subset_of_isAdditionFormulaOn {φ : ℝ → ℝ} {I : Set ℝ}
    {D : Set (ℝ × ℝ)} {R : ℝ × ℝ → ℝ} (hR : IsAdditionFormulaOn φ I D R) :
    additionDomain φ I ⊆ D := by
  rintro p hp
  rcases (mem_additionDomain_iff φ I p).mp hp with ⟨t, ht, τ, hτ, h1, h2, htτ⟩
  have hp_eq : p = (φ t, φ τ) := Prod.ext h1.symm h2.symm
  rw [hp_eq]
  exact (hR t ht τ hτ htτ).1

/-- **Remark 2.3** (uniqueness on `additionDomain φ I` for injective `φ`): When `Set.InjOn φ I`,
any explicit addition formula `R` for `φ` on `I` with domain `additionDomain φ I` agrees with
`directAdditionFormula φ I` throughout `additionDomain φ I`. -/
theorem directAdditionFormula_unique {φ : ℝ → ℝ} {I : Set ℝ} (hinj : Set.InjOn φ I)
    {R : ℝ × ℝ → ℝ} (hR : IsAdditionFormulaOn φ I (additionDomain φ I) R)
    {p : ℝ × ℝ} (hp : p ∈ additionDomain φ I) :
    R p = directAdditionFormula φ I p := by
  rcases (mem_additionDomain_iff φ I p).mp hp with ⟨t, ht, τ, hτ, h1, h2, htτ⟩
  have hp_eq : p = (φ t, φ τ) := Prod.ext h1.symm h2.symm
  rw [hp_eq, (hR t ht τ hτ htτ).2,
    (isAdditionFormulaOn_directAdditionFormula hinj t ht τ hτ htτ).2]

/-- **Section 2.1 / Remark 2.3**: Whenever `Set.InjOn φ I`, any explicit addition formula `R` for
`φ` on `I` with arbitrary domain `D` agrees with `directAdditionFormula φ I` on
`additionDomain φ I`. -/
theorem eqOn_directAdditionFormula_of_isAdditionFormulaOn {φ : ℝ → ℝ} {I : Set ℝ}
    (hinj : Set.InjOn φ I) {D : Set (ℝ × ℝ)} {R : ℝ × ℝ → ℝ}
    (hR : IsAdditionFormulaOn φ I D R) :
    Set.EqOn R (directAdditionFormula φ I) (additionDomain φ I) := by
  intro p hp
  have hR_dom : IsAdditionFormulaOn φ I (additionDomain φ I) R := fun t ht τ hτ htτ ↦
    ⟨mem_additionDomain_of_mem ht hτ htτ, (hR t ht τ hτ htτ).2⟩
  exact directAdditionFormula_unique hinj hR_dom hp

/-- **Remark 2.3** (uniqueness for functions with non-vanishing derivative): If `φ` is $C^k$
($k \ge 1$) with nowhere-vanishing derivative on an open interval `I`, any explicit addition
formula `R` for `φ` on `I` with domain `additionDomain φ I` coincides with
`directAdditionFormula φ I` on `additionDomain φ I`. -/
theorem directAdditionFormula_unique_of_deriv_ne_zero {φ : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : I.OrdConnected) {k : WithTop ℕ∞} (hk : 1 ≤ k)
    (hφ : ContDiffOn ℝ k φ I) (hφ' : ∀ t ∈ I, deriv φ t ≠ 0)
    {R : ℝ × ℝ → ℝ} (hR : IsAdditionFormulaOn φ I (additionDomain φ I) R)
    {p : ℝ × ℝ} (hp : p ∈ additionDomain φ I) :
    R p = directAdditionFormula φ I p :=
  directAdditionFormula_unique (injOn_of_deriv_ne_zero hI_open hI_conn hk hφ hφ') hR hp

/-- **Remark 2.3** (uniqueness for strictly increasing functions): When `StrictMonoOn φ I`,
any explicit addition formula `R` for `φ` on `I` with domain `additionDomain φ I` agrees with
`directAdditionFormula φ I` throughout `additionDomain φ I`. -/
theorem directAdditionFormula_unique_of_strictMonoOn {φ : ℝ → ℝ} {I : Set ℝ}
    (hmono : StrictMonoOn φ I)
    {R : ℝ × ℝ → ℝ} (hR : IsAdditionFormulaOn φ I (additionDomain φ I) R)
    {p : ℝ × ℝ} (hp : p ∈ additionDomain φ I) :
    R p = directAdditionFormula φ I p :=
  directAdditionFormula_unique hmono.injOn hR hp

/-- **Remark 2.3** (uniqueness for strictly decreasing functions): When `StrictAntiOn φ I`,
any explicit addition formula `R` for `φ` on `I` with domain `additionDomain φ I` agrees with
`directAdditionFormula φ I` throughout `additionDomain φ I`. -/
theorem directAdditionFormula_unique_of_strictAntiOn {φ : ℝ → ℝ} {I : Set ℝ}
    (hanti : StrictAntiOn φ I)
    {R : ℝ × ℝ → ℝ} (hR : IsAdditionFormulaOn φ I (additionDomain φ I) R)
    {p : ℝ × ℝ} (hp : p ∈ additionDomain φ I) :
    R p = directAdditionFormula φ I p :=
  directAdditionFormula_unique hanti.injOn hR hp

/-- **Remark 2.3** (uniqueness of double-angle formula on `doubleAngleDomain φ I`): When
`Set.InjOn φ I`, any double-angle formula `R` for `φ` on `I` with domain `doubleAngleDomain φ I`
agrees with `directDoubleAngleFormula φ I` throughout `doubleAngleDomain φ I`. -/
theorem directDoubleAngleFormula_unique {φ : ℝ → ℝ} {I : Set ℝ} (hinj : Set.InjOn φ I)
    {R : ℝ → ℝ} (hR : IsDoubleAngleFormulaOn φ I (doubleAngleDomain φ I) R)
    {x : ℝ} (hx : x ∈ doubleAngleDomain φ I) :
    R x = directDoubleAngleFormula φ I x := by
  rcases (mem_doubleAngleDomain_iff φ I x).mp hx with ⟨t, ht, τ, hτ, h1, h2, htτ⟩
  have hτ_eq : τ = t := hinj hτ ht (h2.trans h1.symm)
  have h2t : 2 * t ∈ I := by
    rw [two_mul]
    rwa [hτ_eq] at htτ
  have inv_t : Function.invFunOn φ I (φ t) = t :=
    hinj (Function.invFunOn_mem ⟨t, ht, rfl⟩) ht (Function.invFunOn_eq ⟨t, ht, rfl⟩)
  rw [← h1, (hR t ht h2t).2, directDoubleAngleFormula_apply, inv_t, two_mul]

/-- The double-angle domain `doubleAngleDomain φ I` is open whenever `φ` is $C^k$ ($k \ge 1$)
with nowhere-vanishing derivative on an open interval `I`. -/
theorem isOpen_doubleAngleDomain {φ : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : I.OrdConnected) {k : WithTop ℕ∞} (hk : 1 ≤ k)
    (hφ : ContDiffOn ℝ k φ I) (hφ' : ∀ t ∈ I, deriv φ t ≠ 0) :
    IsOpen (doubleAngleDomain φ I) := by
  have hD_open : IsOpen (additionDomain φ I) :=
    isOpen_additionDomain hI_open hI_conn hk hφ hφ'
  exact hD_open.preimage (continuous_id.prodMk continuous_id)

/-- `directDoubleAngleFormula φ I` is $C^k$ on `doubleAngleDomain φ I`. -/
theorem contDiffOn_directDoubleAngleFormula {φ : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : I.OrdConnected) {k : WithTop ℕ∞} (hk : 1 ≤ k)
    (hφ : ContDiffOn ℝ k φ I) (hφ' : ∀ t ∈ I, deriv φ t ≠ 0) :
    ContDiffOn ℝ k (directDoubleAngleFormula φ I) (doubleAngleDomain φ I) := by
  have hR_cd : ContDiffOn ℝ k (directAdditionFormula φ I) (additionDomain φ I) :=
    contDiffOn_directAdditionFormula hI_open hI_conn hk hφ hφ'
  have hdiag : ContDiffOn ℝ k (fun x : ℝ ↦ (x, x)) (doubleAngleDomain φ I) :=
    (contDiff_id.prodMk contDiff_id).contDiffOn
  exact hR_cd.comp hdiag fun _ hx ↦ (mem_doubleAngleDomain_iff_pair φ I _).mp hx

/-- `directDoubleAngleFormula φ I` satisfies the double-angle identity on `doubleAngleDomain φ I`
whenever `φ` is injective on `I`. -/
theorem isDoubleAngleFormulaOn_directDoubleAngleFormula {φ : ℝ → ℝ} {I : Set ℝ}
    (hinj : Set.InjOn φ I) :
    IsDoubleAngleFormulaOn φ I (doubleAngleDomain φ I) (directDoubleAngleFormula φ I) := by
  intro t ht h2t
  refine ⟨mem_doubleAngleDomain_of_mem ht h2t, ?_⟩
  have hsum : t + t ∈ I := by simpa [two_mul] using h2t
  have h := (isAdditionFormulaOn_directAdditionFormula hinj t ht t ht hsum).2
  simpa [directDoubleAngleFormula_apply_pair, two_mul] using h

/-- **Corollary 3.1**: Let `I` be a real open interval and
`φ : ℝ → ℝ` a $C^k$ function ($k \ge 1$) with nonempty double-angle domain
`doubleAngleDomain φ I` and nowhere-vanishing derivative on `I`. Then `doubleAngleDomain φ I` is
open and `directDoubleAngleFormula φ I` is a $C^k$ double-angle formula for `φ` on
`doubleAngleDomain φ I`. -/
theorem direct_doubleAngle_theorem {φ : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : I.OrdConnected) {k : WithTop ℕ∞} (hk : 1 ≤ k)
    (hφ : ContDiffOn ℝ k φ I) (hφ' : ∀ t ∈ I, deriv φ t ≠ 0)
    (_hU : (doubleAngleDomain φ I).Nonempty) :
    IsOpen (doubleAngleDomain φ I) ∧
      ContDiffOn ℝ k (directDoubleAngleFormula φ I) (doubleAngleDomain φ I) ∧
      IsDoubleAngleFormulaOn φ I (doubleAngleDomain φ I) (directDoubleAngleFormula φ I) := by
  have hinj : Set.InjOn φ I := injOn_of_deriv_ne_zero hI_open hI_conn hk hφ hφ'
  exact ⟨isOpen_doubleAngleDomain hI_open hI_conn hk hφ hφ',
    contDiffOn_directDoubleAngleFormula hI_open hI_conn hk hφ hφ',
    isDoubleAngleFormulaOn_directDoubleAngleFormula hinj⟩

/-- **Corollary 3.1** (addition-domain hypothesis): Let `I` be
a real open interval and `φ : ℝ → ℝ` a $C^k$ function ($k \ge 1$) with nonempty addition domain
`additionDomain φ I` and nowhere-vanishing derivative on `I`. Then `doubleAngleDomain φ I` is
open and `directDoubleAngleFormula φ I` is a $C^k$ double-angle formula for `φ` on
`doubleAngleDomain φ I`. -/
theorem direct_doubleAngle_theorem_of_additionDomain {φ : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : I.OrdConnected) {k : WithTop ℕ∞} (hk : 1 ≤ k)
    (hφ : ContDiffOn ℝ k φ I) (hφ' : ∀ t ∈ I, deriv φ t ≠ 0)
    (hD : (additionDomain φ I).Nonempty) :
    IsOpen (doubleAngleDomain φ I) ∧
      ContDiffOn ℝ k (directDoubleAngleFormula φ I) (doubleAngleDomain φ I) ∧
      IsDoubleAngleFormulaOn φ I (doubleAngleDomain φ I) (directDoubleAngleFormula φ I) :=
  direct_doubleAngle_theorem hI_open hI_conn hk hφ hφ'
    ((doubleAngleDomain_nonempty_iff_additionDomain_nonempty hI_conn).mpr hD)

/-! ### Concrete Non-Vacuity Verification on `Real.exp` -/

/-- For `Real.exp` on `Set.univ`, the addition domain is the positive quadrant `(0, ∞) × (0, ∞)`. -/
theorem exp_additionDomain_eq_pos :
    additionDomain Real.exp Set.univ = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
  ext p
  simp only [mem_additionDomain_iff, Set.mem_univ, true_and, and_true, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, τ, h1, h2⟩
    rw [← h1, ← h2]
    exact ⟨Real.exp_pos t, Real.exp_pos τ⟩
  · rintro ⟨hp1, hp2⟩
    exact ⟨Real.log p.1, Real.log p.2, Real.exp_log hp1, Real.exp_log hp2⟩

/-- On the positive quadrant, `directAdditionFormula Real.exp Set.univ` recovers multiplication
`R(x, y) = x * y`. -/
theorem exp_directAdditionFormula_eq {p : ℝ × ℝ} (hp1 : 0 < p.1) (hp2 : 0 < p.2) :
    directAdditionFormula Real.exp Set.univ p = p.1 * p.2 := by
  have hinv1 : Function.invFunOn Real.exp Set.univ p.1 = Real.log p.1 := by
    have hex : ∃ t ∈ (Set.univ : Set ℝ), Real.exp t = p.1 :=
      ⟨Real.log p.1, Set.mem_univ _, Real.exp_log hp1⟩
    exact Real.exp_injective (Function.invFunOn_eq hex |>.trans (Real.exp_log hp1).symm)
  have hinv2 : Function.invFunOn Real.exp Set.univ p.2 = Real.log p.2 := by
    have hex : ∃ τ ∈ (Set.univ : Set ℝ), Real.exp τ = p.2 :=
      ⟨Real.log p.2, Set.mem_univ _, Real.exp_log hp2⟩
    exact Real.exp_injective (Function.invFunOn_eq hex |>.trans (Real.exp_log hp2).symm)
  rw [directAdditionFormula_apply, hinv1, hinv2, Real.exp_add,
    Real.exp_log hp1, Real.exp_log hp2]

/-- `Real.exp` satisfies `direct_addition_theorem` on `Set.univ` with `k = ⊤`, yielding the
classical multiplication law `exp (t + τ) = exp t * exp τ`. -/
theorem exp_isAdditionFormulaOn :
    IsAdditionFormulaOn Real.exp Set.univ (additionDomain Real.exp Set.univ)
      (directAdditionFormula Real.exp Set.univ) :=
  isAdditionFormulaOn_directAdditionFormula Real.exp_injective.injOn

/-- Concrete joint-hypothesis witness instantiating `direct_addition_theorem` and
`direct_doubleAngle_theorem_of_additionDomain` on `Real.exp` with `I = Set.univ` and `k = ⊤`. -/
theorem exp_satisfies_direct_addition_theorem :
    IsOpen (additionDomain Real.exp Set.univ) ∧
      ContDiffOn ℝ ⊤ (directAdditionFormula Real.exp Set.univ)
        (additionDomain Real.exp Set.univ) ∧
      IsAdditionFormulaOn Real.exp Set.univ (additionDomain Real.exp Set.univ)
        (directAdditionFormula Real.exp Set.univ) ∧
      IsOpen (doubleAngleDomain Real.exp Set.univ) ∧
      ContDiffOn ℝ ⊤ (directDoubleAngleFormula Real.exp Set.univ)
        (doubleAngleDomain Real.exp Set.univ) ∧
      IsDoubleAngleFormulaOn Real.exp Set.univ (doubleAngleDomain Real.exp Set.univ)
        (directDoubleAngleFormula Real.exp Set.univ) := by
  have hderiv : ∀ t ∈ (Set.univ : Set ℝ), deriv Real.exp t ≠ 0 := fun t _ ↦ by
    rw [Real.deriv_exp]
    exact Real.exp_ne_zero t
  have hD : (additionDomain Real.exp Set.univ).Nonempty :=
    additionDomain_nonempty_of_zero_mem Real.exp (Set.mem_univ 0)
  obtain ⟨h1, h2, h3⟩ := direct_addition_theorem isOpen_univ Set.ordConnected_univ
    (le_top : (1 : WithTop ℕ∞) ≤ ⊤) Real.contDiff_exp.contDiffOn hderiv hD
  obtain ⟨h4, h5, h6⟩ := direct_doubleAngle_theorem_of_additionDomain isOpen_univ
    Set.ordConnected_univ (le_top : (1 : WithTop ℕ∞) ≤ ⊤) Real.contDiff_exp.contDiffOn hderiv hD
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- On `(0, ∞)`, `directDoubleAngleFormula Real.exp Set.univ` recovers squaring `R(x) = x * x`. -/
theorem exp_directDoubleAngleFormula_eq {x : ℝ} (hx : 0 < x) :
    directDoubleAngleFormula Real.exp Set.univ x = x * x := by
  rw [directDoubleAngleFormula_apply_pair, exp_directAdditionFormula_eq hx hx]

/-- **Section 1, Eq. (1)**: For `a ≠ 0`, `fun p : ℝ × ℝ × ℝ ↦ p.2.2 - p.1 * p.2.1` is an
implicit addition formula for `fun t : ℝ ↦ Real.exp (a * t)` on `Set.univ`. -/
theorem expMul_isImplicitAdditionFormulaOn {a : ℝ} (_ha : a ≠ 0) :
    IsImplicitAdditionFormulaOn (fun t : ℝ ↦ Real.exp (a * t)) Set.univ
      (fun p : ℝ × ℝ × ℝ ↦ p.2.2 - p.1 * p.2.1) := by
  intro t _ τ _ _
  simp [mul_add, Real.exp_add]

/-- **Section 1, Eq. (1)**: For `a ≠ 0`, `fun t : ℝ ↦ Real.exp (a * t)` admits
`directAdditionFormula (fun t : ℝ ↦ Real.exp (a * t)) Set.univ` as an explicit addition formula
on `additionDomain (fun t : ℝ ↦ Real.exp (a * t)) Set.univ`. -/
theorem expMul_isAdditionFormulaOn {a : ℝ} (ha : a ≠ 0) :
    IsAdditionFormulaOn (fun t : ℝ ↦ Real.exp (a * t)) Set.univ
      (additionDomain (fun t : ℝ ↦ Real.exp (a * t)) Set.univ)
      (directAdditionFormula (fun t : ℝ ↦ Real.exp (a * t)) Set.univ) := by
  have hinj : Set.InjOn (fun t : ℝ ↦ Real.exp (a * t)) Set.univ := fun t _ τ _ h ↦
    mul_left_cancel₀ ha (Real.exp_injective h)
  exact isAdditionFormulaOn_directAdditionFormula hinj

/-- **Section 1, Eq. (1)**: On the positive quadrant `(0, ∞) × (0, ∞)`, the explicit addition
formula for `fun t : ℝ ↦ Real.exp (a * t)` (`a ≠ 0`) is `R(x, y) = x * y`. -/
theorem expMul_directAdditionFormula_eq {a : ℝ} (ha : a ≠ 0) {p : ℝ × ℝ}
    (hp1 : 0 < p.1) (hp2 : 0 < p.2) :
    directAdditionFormula (fun t : ℝ ↦ Real.exp (a * t)) Set.univ p = p.1 * p.2 := by
  have hinj : Function.Injective (fun t : ℝ ↦ Real.exp (a * t)) := fun t τ h ↦
    mul_left_cancel₀ ha (Real.exp_injective h)
  have hval1 : (fun t : ℝ ↦ Real.exp (a * t)) (Real.log p.1 / a) = p.1 := by
    dsimp
    rw [mul_div_cancel₀ _ ha, Real.exp_log hp1]
  have hval2 : (fun t : ℝ ↦ Real.exp (a * t)) (Real.log p.2 / a) = p.2 := by
    dsimp
    rw [mul_div_cancel₀ _ ha, Real.exp_log hp2]
  have hinv1 : Function.invFunOn (fun t : ℝ ↦ Real.exp (a * t)) Set.univ p.1 =
      Real.log p.1 / a := by
    have hex : ∃ t ∈ (Set.univ : Set ℝ), (fun t : ℝ ↦ Real.exp (a * t)) t = p.1 :=
      ⟨Real.log p.1 / a, Set.mem_univ _, hval1⟩
    exact hinj ((Function.invFunOn_eq hex).trans hval1.symm)
  have hinv2 : Function.invFunOn (fun t : ℝ ↦ Real.exp (a * t)) Set.univ p.2 =
      Real.log p.2 / a := by
    have hex : ∃ τ ∈ (Set.univ : Set ℝ), (fun t : ℝ ↦ Real.exp (a * t)) τ = p.2 :=
      ⟨Real.log p.2 / a, Set.mem_univ _, hval2⟩
    exact hinj ((Function.invFunOn_eq hex).trans hval2.symm)
  rw [directAdditionFormula_apply, hinv1, hinv2,
    show a * (Real.log p.1 / a + Real.log p.2 / a) = Real.log p.1 + Real.log p.2 by
      field_simp [ha],
    Real.exp_add, Real.exp_log hp1, Real.exp_log hp2]

end Papers.arxiv_2012_04168

end
