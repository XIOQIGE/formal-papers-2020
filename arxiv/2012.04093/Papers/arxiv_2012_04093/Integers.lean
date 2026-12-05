module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Diego Jaramillo, "Hyperoperations in
   exponential fields", arXiv:2012.04093, https://arxiv.org/abs/2012.04093. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04093.Defs
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Subsemiring.Defs
public import Mathlib.GroupTheory.Congruence.Basic
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup

import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grothendieck Integer Rings at Exponential Levels

This module constructs the level-`n` integer ring `ZSquare w₀ n` (`\mathbb{Z}_{n,\square}`)
from pairs of elements of `NatLevel w₀ n` modulo the additive congruence `zCongr w₀ n`,
establishes its additive abelian group, linear order, commutative ring, integral domain, and
strict ordered ring structures, defines the level-shift ring isomorphisms `stepESquare` and
`stepLSquare`, proves pairwise disjointness of the equivalence-class realizations across adjacent
levels, and bridges `ZSquare w₀ n` to `Algebra.GrothendieckAddGroup (NatLevel w₀ n)` and `ℤ`.
All results use standard Lean axioms.

## Main declarations

- `pairAdd`, `pairMul`, `vecE`, `vecL`: Pair operations and level shifts on
  `NatLevel w₀ n × NatLevel w₀ n`.
- `zCongr`, `ZSquare`, `mkZ`: Congruence `\stackrel{n}{\square}` and quotient
  `\mathbb{Z}_{n,\square}`.
- `invT`: Additive inversion `T_{n,\square}` (`mkZ x y ↦ mkZ y x`).
- `stepESquare`, `stepLSquare`, `stepESquareRingEquiv`: Level-shift ring isomorphisms
  `E_□` and `L_□`.
- `natCastSquare`, `natToZSquare`, `natSubsemiringSquare`: Canonical embedding of
  `\stackrel{n}{\mathbb{N}}` as a subsemiring `\mathbb{N}_{n,\square} ⊆ \mathbb{Z}_{n,\square}`.
- `zClassSet`, `zClassSet_ne_succ`: Set-theoretic equivalence-class disjointness across levels.
- `zSquareAddEquivGrothendieck`, `zSquareRingEquivInt`: Canonical isomorphisms to
  `Algebra.GrothendieckAddGroup (NatLevel w₀ n)` and `ℤ`.

## Source correspondence

- `5-fields.tex`: Definitions `def:goku`, `def:robin`, `def:peterpan`, `def:brexit`,
  Equation `eq:toby`, Propositions `prop:kamikaze`, `prop:kiev`, `prop:piscis`, and remarks.
- `6-fields.tex`: Definition `def:biontech`, Equations `eq:impala`, `eq:ties-argh`,
  Propositions `prop:aries`, `prop:mario`, `prop:luigi`, Theorem `th:taurus`, and remarks.
- Preprint: `arXiv:2012.04093` (Juan D. Jaramillo, *Hyperoperations in Exponential Fields*).

## Formalization Notes

None for the declarations in this module.
-/

public section

namespace Papers.arxiv_2012_04093

section NatLevelStepAPI

/-- `NatLevel.stepE` sends `0` at level `n` to `0` at level `n + 1`. -/
@[simp]
theorem NatLevel.stepE_zero (w₀ n : ℕ) : (0 : NatLevel w₀ n).stepE = 0 := by
  rw [← toNatLevel_zero, NatLevel.stepE_toNatLevel, toNatLevel_zero]

/-- `NatLevel.stepE` sends `1` at level `n` to `1` at level `n + 1`. -/
@[simp]
theorem NatLevel.stepE_one (w₀ n : ℕ) : (1 : NatLevel w₀ n).stepE = 1 := by
  rw [← toNatLevel_one, NatLevel.stepE_toNatLevel, toNatLevel_one]

/-- `NatLevel.stepE` preserves addition (`F_n` to `F_{n+1}`). -/
@[simp]
theorem NatLevel.stepE_add {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a b : NatLevel w₀ n) :
    (a + b).stepE = a.stepE + b.stepE := by
  ext
  rw [NatLevel.stepE_val, NatLevel.add_val, NatLevel.add_val, NatLevel.stepE_val,
    NatLevel.stepE_val, F_succ_E Fact.out n a.mem b.mem]

/-- `NatLevel.stepE` preserves multiplication (`F_{n+1}` to `F_{n+2}`). -/
@[simp]
theorem NatLevel.stepE_mul {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a b : NatLevel w₀ n) :
    (a * b).stepE = a.stepE * b.stepE := by
  ext
  rw [NatLevel.stepE_val, NatLevel.mul_val, NatLevel.mul_val, NatLevel.stepE_val,
    NatLevel.stepE_val, F_add_two, L_E Fact.out, L_E Fact.out]

theorem NatLevel.stepE_injective {w₀ n : ℕ} (hw : 2 ≤ w₀) :
    Function.Injective (NatLevel.stepE (w₀ := w₀) (n := n)) :=
  fun _ _ h ↦ by
    have h' := congrArg (NatLevel.stepL hw) h
    simpa only [NatLevel.stepL_stepE] using h'

theorem NatLevel.stepE_lt_iff {w₀ n : ℕ} (hw : 2 ≤ w₀) (a b : NatLevel w₀ n) :
    a.stepE < b.stepE ↔ a < b := by
  rw [NatLevel.lt_iff, NatLevel.stepE_val, NatLevel.stepE_val, NatLevel.lt_iff]
  exact (E_strictMono hw).lt_iff_lt

theorem NatLevel.stepE_le_iff {w₀ n : ℕ} (hw : 2 ≤ w₀) (a b : NatLevel w₀ n) :
    a.stepE ≤ b.stepE ↔ a ≤ b := by
  rw [NatLevel.le_iff, NatLevel.stepE_val, NatLevel.stepE_val, NatLevel.le_iff]
  exact (E_strictMono hw).le_iff_le

/-- `NatLevel.stepL` sends `0` at level `n + 1` to `0` at level `n`. -/
@[simp]
theorem NatLevel.stepL_zero {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) :
    (0 : NatLevel w₀ (n + 1)).stepL hw = 0 := by
  rw [← NatLevel.stepE_zero w₀ n, NatLevel.stepL_stepE]

/-- `NatLevel.stepL` sends `1` at level `n + 1` to `1` at level `n`. -/
@[simp]
theorem NatLevel.stepL_one {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) :
    (1 : NatLevel w₀ (n + 1)).stepL hw = 1 := by
  rw [← NatLevel.stepE_one w₀ n, NatLevel.stepL_stepE]

/-- `NatLevel.stepL` preserves addition (`F_{n+1}` to `F_n`). -/
@[simp]
theorem NatLevel.stepL_add {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a b : NatLevel w₀ (n + 1)) :
    (a + b).stepL Fact.out = a.stepL Fact.out + b.stepL Fact.out := by
  apply NatLevel.stepE_injective Fact.out
  rw [NatLevel.stepE_add, NatLevel.stepE_stepL, NatLevel.stepE_stepL, NatLevel.stepE_stepL]

/-- `NatLevel.stepL` preserves multiplication (`F_{n+2}` to `F_{n+1}`). -/
@[simp]
theorem NatLevel.stepL_mul {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a b : NatLevel w₀ (n + 1)) :
    (a * b).stepL Fact.out = a.stepL Fact.out * b.stepL Fact.out := by
  apply NatLevel.stepE_injective Fact.out
  rw [NatLevel.stepE_mul, NatLevel.stepE_stepL, NatLevel.stepE_stepL, NatLevel.stepE_stepL]

theorem NatLevel.stepL_lt_iff {w₀ : ℕ} (hw : 2 ≤ w₀) {n : ℕ} (a b : NatLevel w₀ (n + 1)) :
    a.stepL hw < b.stepL hw ↔ a < b := by
  rw [← NatLevel.stepE_lt_iff hw, NatLevel.stepE_stepL, NatLevel.stepE_stepL]

theorem NatLevel.stepL_le_iff {w₀ : ℕ} (hw : 2 ≤ w₀) {n : ℕ} (a b : NatLevel w₀ (n + 1)) :
    a.stepL hw ≤ b.stepL hw ↔ a ≤ b := by
  rw [← NatLevel.stepE_le_iff hw, NatLevel.stepE_stepL, NatLevel.stepE_stepL]

end NatLevelStepAPI

section PairOperations

/-- Componentwise pair addition `\oplus_n` on
`\stackrel{n}{\mathbb{N}} × \stackrel{n}{\mathbb{N}}` (`def:goku` at `n = 0`, extended to `n`). -/
def pairAdd {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a b : NatLevel w₀ n × NatLevel w₀ n) :
    NatLevel w₀ n × NatLevel w₀ n :=
  (a.1 + b.1, a.2 + b.2)

theorem pairAdd_def {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a b : NatLevel w₀ n × NatLevel w₀ n) :
    pairAdd a b = (a.1 + b.1, a.2 + b.2) := by rfl

@[simp]
theorem pairAdd_fst {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a b : NatLevel w₀ n × NatLevel w₀ n) :
    (pairAdd a b).1 = a.1 + b.1 := by rfl

@[simp]
theorem pairAdd_snd {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a b : NatLevel w₀ n × NatLevel w₀ n) :
    (pairAdd a b).2 = a.2 + b.2 := by rfl

theorem pairAdd_eq_add {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a b : NatLevel w₀ n × NatLevel w₀ n) :
    pairAdd a b = a + b := by rfl

theorem pairAdd_zero_val {w₀ : ℕ} [Fact (2 ≤ w₀)] (a b : NatLevel w₀ 0 × NatLevel w₀ 0) :
    (pairAdd a b).1.val = F w₀ 0 a.1.val b.1.val ∧
      (pairAdd a b).2.val = F w₀ 0 a.2.val b.2.val :=
  ⟨rfl, rfl⟩

/-- Componentwise pair exponential shift `\vec{E}` (`def:robin`). -/
def vecE {w₀ n : ℕ} (a : NatLevel w₀ n × NatLevel w₀ n) :
    NatLevel w₀ (n + 1) × NatLevel w₀ (n + 1) :=
  (a.1.stepE, a.2.stepE)

theorem vecE_def {w₀ n : ℕ} (a : NatLevel w₀ n × NatLevel w₀ n) :
    vecE a = (a.1.stepE, a.2.stepE) := by rfl

@[simp]
theorem vecE_fst {w₀ n : ℕ} (a : NatLevel w₀ n × NatLevel w₀ n) :
    (vecE a).1 = a.1.stepE := by rfl

@[simp]
theorem vecE_snd {w₀ n : ℕ} (a : NatLevel w₀ n × NatLevel w₀ n) :
    (vecE a).2 = a.2.stepE := by rfl

/-- Componentwise pair logarithmic shift `\vec{L}` (`def:robin`). -/
def vecL {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a : NatLevel w₀ (n + 1) × NatLevel w₀ (n + 1)) :
    NatLevel w₀ n × NatLevel w₀ n :=
  (a.1.stepL Fact.out, a.2.stepL Fact.out)

theorem vecL_def {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a : NatLevel w₀ (n + 1) × NatLevel w₀ (n + 1)) :
    vecL a = (a.1.stepL Fact.out, a.2.stepL Fact.out) := by rfl

@[simp]
theorem vecL_fst {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a : NatLevel w₀ (n + 1) × NatLevel w₀ (n + 1)) :
    (vecL a).1 = a.1.stepL Fact.out := by rfl

@[simp]
theorem vecL_snd {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a : NatLevel w₀ (n + 1) × NatLevel w₀ (n + 1)) :
    (vecL a).2 = a.2.stepL Fact.out := by rfl

@[simp]
theorem vecL_vecE {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a : NatLevel w₀ n × NatLevel w₀ n) :
    vecL (vecE a) = a := by
  ext <;> simp

@[simp]
theorem vecE_vecL {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a : NatLevel w₀ (n + 1) × NatLevel w₀ (n + 1)) :
    vecE (vecL a) = a := by
  ext <;> simp

theorem vecE_injective {w₀ n : ℕ} (hw : 2 ≤ w₀) :
    Function.Injective (vecE (w₀ := w₀) (n := n)) :=
  fun _ _ h ↦ Prod.ext (NatLevel.stepE_injective hw (congrArg Prod.fst h))
    (NatLevel.stepE_injective hw (congrArg Prod.snd h))

theorem vecE_pairAdd {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a b : NatLevel w₀ n × NatLevel w₀ n) :
    vecE (pairAdd a b) = pairAdd (vecE a) (vecE b) := by
  ext <;> simp

/-- Equation `eq:toby`: pair addition at level `n + 1` is `\vec{E}`-conjugate to level `n`. -/
theorem pairAdd_eq_vecE_vecL {w₀ n : ℕ} [Fact (2 ≤ w₀)]
    (a b : NatLevel w₀ (n + 1) × NatLevel w₀ (n + 1)) :
    pairAdd a b = vecE (pairAdd (vecL a) (vecL b)) := by
  ext <;> simp

/-- Inclusion of pairs from level `n + 1` into level `n`. -/
def pairCastPred {w₀ n : ℕ} (a : NatLevel w₀ (n + 1) × NatLevel w₀ (n + 1)) :
    NatLevel w₀ n × NatLevel w₀ n :=
  (a.1.castPred, a.2.castPred)

theorem pairCastPred_def {w₀ n : ℕ} (a : NatLevel w₀ (n + 1) × NatLevel w₀ (n + 1)) :
    pairCastPred a = (a.1.castPred, a.2.castPred) := by rfl

@[simp]
theorem pairCastPred_fst {w₀ n : ℕ} (a : NatLevel w₀ (n + 1) × NatLevel w₀ (n + 1)) :
    (pairCastPred a).1 = a.1.castPred := by rfl

@[simp]
theorem pairCastPred_snd {w₀ n : ℕ} (a : NatLevel w₀ (n + 1) × NatLevel w₀ (n + 1)) :
    (pairCastPred a).2 = a.2.castPred := by rfl

theorem pairCastPred_injective {w₀ n : ℕ} :
    Function.Injective (pairCastPred (w₀ := w₀) (n := n)) :=
  fun _ _ h ↦ Prod.ext (NatLevel.castPred_injective (congrArg Prod.fst h))
    (NatLevel.castPred_injective (congrArg Prod.snd h))

/-- Componentwise pair multiplication `\otimes_n` (`def:biontech`). -/
def pairMul {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a b : NatLevel w₀ n × NatLevel w₀ n) :
    NatLevel w₀ n × NatLevel w₀ n :=
  (a.1 * b.1 + a.2 * b.2, a.2 * b.1 + a.1 * b.2)

theorem pairMul_def {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a b : NatLevel w₀ n × NatLevel w₀ n) :
    pairMul a b = (a.1 * b.1 + a.2 * b.2, a.2 * b.1 + a.1 * b.2) := by rfl

@[simp]
theorem pairMul_fst {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a b : NatLevel w₀ n × NatLevel w₀ n) :
    (pairMul a b).1 = a.1 * b.1 + a.2 * b.2 := by rfl

@[simp]
theorem pairMul_snd {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a b : NatLevel w₀ n × NatLevel w₀ n) :
    (pairMul a b).2 = a.2 * b.1 + a.1 * b.2 := by rfl

theorem vecE_pairMul {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a b : NatLevel w₀ n × NatLevel w₀ n) :
    vecE (pairMul a b) = pairMul (vecE a) (vecE b) := by
  ext <;> simp

theorem pairMul_eq_vecE_vecL {w₀ n : ℕ} [Fact (2 ≤ w₀)]
    (a b : NatLevel w₀ (n + 1) × NatLevel w₀ (n + 1)) :
    pairMul a b = vecE (pairMul (vecL a) (vecL b)) := by
  ext <;> simp

end PairOperations

section GrothendieckCongruence

/-- Additive congruence `\stackrel{n}{\square}` on `NatLevel w₀ n × NatLevel w₀ n` defined by
`(x, y) \stackrel{n}{\square} (u, v) ↔ x + v = y + u`. -/
def zCongr (w₀ n : ℕ) [Fact (2 ≤ w₀)] : AddCon (NatLevel w₀ n × NatLevel w₀ n) where
  r a b := a.1 + b.2 = a.2 + b.1
  iseqv :=
    { refl := fun a ↦ add_comm a.1 a.2
      symm := fun {a b} h ↦ by rw [add_comm b.1 a.2, ← h, add_comm a.1 b.2]
      trans := fun {a b c} h₁ h₂ ↦ by
        have hsum : (a.1 + c.2) + (b.1 + b.2) = (a.2 + c.1) + (b.1 + b.2) := calc
          (a.1 + c.2) + (b.1 + b.2) = (a.1 + b.2) + (b.1 + c.2) := by ac_rfl
          _ = (a.2 + b.1) + (b.2 + c.1) := by rw [h₁, h₂]
          _ = (a.2 + c.1) + (b.1 + b.2) := by ac_rfl
        exact add_right_cancel hsum }
  add' := fun {a₁ a₂ b₁ b₂} ha hb ↦ calc
    (a₁.1 + b₁.1) + (a₂.2 + b₂.2) = (a₁.1 + a₂.2) + (b₁.1 + b₂.2) := by ac_rfl
    _ = (a₁.2 + a₂.1) + (b₁.2 + b₂.1) := by rw [ha, hb]
    _ = (a₁.2 + b₁.2) + (a₂.1 + b₂.1) := by ac_rfl

variable {w₀ n : ℕ} [Fact (2 ≤ w₀)]

@[simp]
theorem zCongr_apply (a b : NatLevel w₀ n × NatLevel w₀ n) :
    zCongr w₀ n a b ↔ a.1 + b.2 = a.2 + b.1 := by rfl

theorem zCongr_val_iff (a b : NatLevel w₀ n × NatLevel w₀ n) :
    zCongr w₀ n a b ↔ F w₀ n a.1.val b.2.val = F w₀ n a.2.val b.1.val := by
  rw [zCongr_apply, NatLevel.ext_iff, NatLevel.add_val, NatLevel.add_val]

theorem zCongr_swap {a b : NatLevel w₀ n × NatLevel w₀ n} (h : zCongr w₀ n a b) :
    zCongr w₀ n (a.2, a.1) (b.2, b.1) := by
  rw [zCongr_apply] at h ⊢
  exact h.symm

/-- Proposition `prop:kiev`: `\vec{E}` preserves and reflects `\stackrel{n}{\square}`. -/
theorem prop_kiev (x y u v : NatLevel w₀ n) :
    zCongr w₀ n (x, y) (u, v) ↔ zCongr w₀ (n + 1) (x.stepE, y.stepE) (u.stepE, v.stepE) := by
  simp only [zCongr_apply, ← NatLevel.stepE_add]
  exact ⟨fun h ↦ congrArg NatLevel.stepE h, fun h ↦ NatLevel.stepE_injective Fact.out h⟩

theorem zCongr_vecE_iff (a b : NatLevel w₀ n × NatLevel w₀ n) :
    zCongr w₀ n a b ↔ zCongr w₀ (n + 1) (vecE a) (vecE b) :=
  prop_kiev a.1 a.2 b.1 b.2

theorem zCongr_pairAdd {a₁ a₂ b₁ b₂ : NatLevel w₀ n × NatLevel w₀ n}
    (ha : zCongr w₀ n a₁ a₂) (hb : zCongr w₀ n b₁ b₂) :
    zCongr w₀ n (pairAdd a₁ b₁) (pairAdd a₂ b₂) :=
  (zCongr w₀ n).add' ha hb

/-- Proposition `eq:impala`: pair multiplication `pairMul` respects `zCongr w₀ n`. -/
theorem zCongr_pairMul {a₁ a₂ b₁ b₂ : NatLevel w₀ n × NatLevel w₀ n}
    (ha : zCongr w₀ n a₁ a₂) (hb : zCongr w₀ n b₁ b₂) :
    zCongr w₀ n (pairMul a₁ b₁) (pairMul a₂ b₂) := by
  rw [zCongr_apply] at ha hb ⊢
  simp only [pairMul_fst, pairMul_snd]
  have h₁ :
      a₁.1 * (b₁.1 + b₂.2) + a₁.2 * (b₁.2 + b₂.1) =
        a₁.1 * (b₁.2 + b₂.1) + a₁.2 * (b₁.1 + b₂.2) := by
    rw [hb]
  have h₂ :
      (a₁.1 + a₂.2) * b₂.1 + (a₁.2 + a₂.1) * b₂.2 =
        (a₁.2 + a₂.1) * b₂.1 + (a₁.1 + a₂.2) * b₂.2 := by
    rw [ha]
  have hcomb := congrArg₂ (· + ·) h₁ h₂
  have hsum :
      ((a₁.1 * b₁.1 + a₁.2 * b₁.2) + (a₂.2 * b₂.1 + a₂.1 * b₂.2)) +
          (a₁.1 * b₂.2 + a₁.2 * b₂.1 + a₁.1 * b₂.1 + a₁.2 * b₂.2) =
        ((a₁.2 * b₁.1 + a₁.1 * b₁.2) + (a₂.1 * b₂.1 + a₂.2 * b₂.2)) +
          (a₁.1 * b₂.2 + a₁.2 * b₂.1 + a₁.1 * b₂.1 + a₁.2 * b₂.2) := by
    calc
      ((a₁.1 * b₁.1 + a₁.2 * b₁.2) + (a₂.2 * b₂.1 + a₂.1 * b₂.2)) +
          (a₁.1 * b₂.2 + a₁.2 * b₂.1 + a₁.1 * b₂.1 + a₁.2 * b₂.2)
          = (a₁.1 * (b₁.1 + b₂.2) + a₁.2 * (b₁.2 + b₂.1)) +
              ((a₁.1 + a₂.2) * b₂.1 + (a₁.2 + a₂.1) * b₂.2) := by ring
      _ = (a₁.1 * (b₁.2 + b₂.1) + a₁.2 * (b₁.1 + b₂.2)) +
              ((a₁.2 + a₂.1) * b₂.1 + (a₁.1 + a₂.2) * b₂.2) := hcomb
      _ = ((a₁.2 * b₁.1 + a₁.1 * b₁.2) + (a₂.1 * b₂.1 + a₂.2 * b₂.2)) +
              (a₁.1 * b₂.2 + a₁.2 * b₂.1 + a₁.1 * b₂.1 + a₁.2 * b₂.2) := by ring
  exact add_right_cancel hsum

end GrothendieckCongruence

section ZSquareRingAndOrder

/-- Level-`n` integers
`\mathbb{Z}_{n,\square} = (\stackrel{n}{\mathbb{N}} × \stackrel{n}{\mathbb{N}})`
modulo `\stackrel{n}{\square}`. -/
def ZSquare (w₀ n : ℕ) [Fact (2 ≤ w₀)] : Type :=
  (zCongr w₀ n).Quotient

/-- Quotient constructor `[\![(x, y)]\!]_{n,\square}` in `ZSquare w₀ n`. -/
def mkZ {w₀ n : ℕ} [Fact (2 ≤ w₀)] (x y : NatLevel w₀ n) : ZSquare w₀ n :=
  Quotient.mk'' (x, y)

/-- Canonical embedding
`k_{n,\square} = [\![(\stackrel{n}{k}, \stackrel{n}{0})]\!]_{n,\square}`. -/
def natCastSquare (w₀ n : ℕ) [Fact (2 ≤ w₀)] (k : ℕ) : ZSquare w₀ n :=
  mkZ (toNatLevel w₀ n k) 0

variable {w₀ n : ℕ} [Fact (2 ≤ w₀)]

theorem natCastSquare_def (k : ℕ) :
    natCastSquare w₀ n k = mkZ (toNatLevel w₀ n k) 0 := by rfl

/-- Unary lift from pairs modulo `zCongr w₀ n` to any target type. -/
def ZSquare.lift {α : Sort*} (f : NatLevel w₀ n × NatLevel w₀ n → α)
    (hf : ∀ a b, zCongr w₀ n a b → f a = f b) : ZSquare w₀ n → α :=
  Quotient.lift f hf

@[simp]
theorem ZSquare.lift_mkZ {α : Sort*} (f : NatLevel w₀ n × NatLevel w₀ n → α)
    (hf : ∀ a b, zCongr w₀ n a b → f a = f b) (x y : NatLevel w₀ n) :
    ZSquare.lift f hf (mkZ x y) = f (x, y) := by rfl

/-- Binary lift from pairs modulo `zCongr w₀ n` to any target type. -/
def ZSquare.lift₂ {α : Sort*}
    (f : NatLevel w₀ n × NatLevel w₀ n → NatLevel w₀ n × NatLevel w₀ n → α)
    (hf : ∀ a₁ b₁ a₂ b₂, zCongr w₀ n a₁ a₂ → zCongr w₀ n b₁ b₂ → f a₁ b₁ = f a₂ b₂) :
    ZSquare w₀ n → ZSquare w₀ n → α :=
  Quotient.lift₂ f hf

@[simp]
theorem ZSquare.lift₂_mkZ {α : Sort*}
    (f : NatLevel w₀ n × NatLevel w₀ n → NatLevel w₀ n × NatLevel w₀ n → α)
    (hf : ∀ a₁ b₁ a₂ b₂, zCongr w₀ n a₁ a₂ → zCongr w₀ n b₁ b₂ → f a₁ b₁ = f a₂ b₂)
    (x y u v : NatLevel w₀ n) :
    ZSquare.lift₂ f hf (mkZ x y) (mkZ u v) = f (x, y) (u, v) := by rfl

/-- Binary quotient map on `ZSquare w₀ n`. -/
def ZSquare.map₂
    (f : NatLevel w₀ n × NatLevel w₀ n → NatLevel w₀ n × NatLevel w₀ n →
      NatLevel w₀ n × NatLevel w₀ n)
    (hf : ∀ a₁ a₂, zCongr w₀ n a₁ a₂ → ∀ b₁ b₂, zCongr w₀ n b₁ b₂ →
      zCongr w₀ n (f a₁ b₁) (f a₂ b₂)) :
    ZSquare w₀ n → ZSquare w₀ n → ZSquare w₀ n :=
  Quotient.map₂ f fun _ _ ha _ _ hb ↦ hf _ _ ha _ _ hb

@[simp]
theorem ZSquare.map₂_mkZ
    (f : NatLevel w₀ n × NatLevel w₀ n → NatLevel w₀ n × NatLevel w₀ n →
      NatLevel w₀ n × NatLevel w₀ n)
    (hf : ∀ a₁ a₂, zCongr w₀ n a₁ a₂ → ∀ b₁ b₂, zCongr w₀ n b₁ b₂ →
      zCongr w₀ n (f a₁ b₁) (f a₂ b₂))
    (x y u v : NatLevel w₀ n) :
    ZSquare.map₂ f hf (mkZ x y) (mkZ u v) = mkZ (f (x, y) (u, v)).1 (f (x, y) (u, v)).2 := by
  rfl

/-- Induction principle on `ZSquare w₀ n` using representative pairs `(x, y)`. -/
@[elab_as_elim]
theorem ZSquare.induction_on {C : ZSquare w₀ n → Prop} (q : ZSquare w₀ n)
    (h : ∀ x y : NatLevel w₀ n, C (mkZ x y)) : C q :=
  Quotient.inductionOn' q (fun p ↦ h p.1 p.2)

/-- Binary induction principle on `ZSquare w₀ n`. -/
@[elab_as_elim]
theorem ZSquare.induction_on₂ {C : ZSquare w₀ n → ZSquare w₀ n → Prop} (p q : ZSquare w₀ n)
    (h : ∀ x y u v : NatLevel w₀ n, C (mkZ x y) (mkZ u v)) : C p q :=
  Quotient.inductionOn₂' p q (fun a b ↦ h a.1 a.2 b.1 b.2)

/-- Ternary induction principle on `ZSquare w₀ n`. -/
@[elab_as_elim]
theorem ZSquare.induction_on₃ {C : ZSquare w₀ n → ZSquare w₀ n → ZSquare w₀ n → Prop}
    (p q r : ZSquare w₀ n)
    (h : ∀ x y u v s t : NatLevel w₀ n, C (mkZ x y) (mkZ u v) (mkZ s t)) : C p q r :=
  ZSquare.induction_on p fun x y ↦ ZSquare.induction_on₂ q r fun u v s t ↦ h x y u v s t

@[simp]
theorem mkZ_eq_iff (x y u v : NatLevel w₀ n) : mkZ x y = mkZ u v ↔ x + v = y + u :=
  Quotient.eq''

/-- Involution `T_{n,\square}` (`mkZ x y ↦ mkZ y x`) giving additive negation in
`ZSquare w₀ n`. -/
def invT : ZSquare w₀ n → ZSquare w₀ n :=
  Quotient.map' (fun a : NatLevel w₀ n × NatLevel w₀ n ↦ (a.2, a.1)) fun _ _ h ↦ zCongr_swap h

@[simp]
theorem invT_mkZ (x y : NatLevel w₀ n) : invT (mkZ x y) = mkZ y x := by rfl

@[simp]
theorem invT_invT (a : ZSquare w₀ n) : invT (invT a) = a := by
  induction a using ZSquare.induction_on with
  | _ x y => rw [invT_mkZ, invT_mkZ]

private theorem zSquare_add_assoc_aux (x y u v s t : NatLevel w₀ n) :
    mkZ ((x + u) + s) ((y + v) + t) = mkZ (x + (u + s)) (y + (v + t)) := by
  simp only [add_assoc]

private theorem zSquare_mul_assoc_aux (x y u v s t : NatLevel w₀ n) :
    mkZ ((x * u + y * v) * s + (y * u + x * v) * t)
        ((y * u + x * v) * s + (x * u + y * v) * t) =
      mkZ (x * (u * s + v * t) + y * (v * s + u * t))
        (y * (u * s + v * t) + x * (v * s + u * t)) := by
  rw [mkZ_eq_iff]
  ring

private theorem zSquare_left_distrib_aux (x y u v s t : NatLevel w₀ n) :
    mkZ (x * (u + s) + y * (v + t)) (y * (u + s) + x * (v + t)) =
      mkZ ((x * u + y * v) + (x * s + y * t)) ((y * u + x * v) + (y * s + x * t)) := by
  rw [mkZ_eq_iff]
  ring

private theorem zSquare_right_distrib_aux (x y u v s t : NatLevel w₀ n) :
    mkZ ((x + u) * s + (y + v) * t) ((y + v) * s + (x + u) * t) =
      mkZ ((x * s + y * t) + (u * s + v * t)) ((y * s + x * t) + (v * s + u * t)) := by
  rw [mkZ_eq_iff]
  ring

private theorem zSquare_mul_comm_aux (x y u v : NatLevel w₀ n) :
    mkZ (x * u + y * v) (y * u + x * v) = mkZ (u * x + v * y) (v * x + u * y) := by
  rw [mkZ_eq_iff]
  ring

/-- Proposition `prop:kamikaze`, Proposition `prop:luigi`, and Theorem `th:taurus`:
`ZSquare w₀ n` is a commutative ring with negation `-a = invT a`. -/
instance instCommRingZSquare : CommRing (ZSquare w₀ n) where
  add := ZSquare.map₂ pairAdd fun _ _ h₁ _ _ h₂ ↦ zCongr_pairAdd h₁ h₂
  add_assoc a b c := by
    induction a, b, c using ZSquare.induction_on₃ with
    | _ x y u v s t => exact zSquare_add_assoc_aux x y u v s t
  zero := mkZ 0 0
  zero_add a := by
    induction a using ZSquare.induction_on with
    | _ x y =>
      change mkZ (0 + x) (0 + y) = mkZ x y
      simp only [zero_add]
  add_zero a := by
    induction a using ZSquare.induction_on with
    | _ x y =>
      change mkZ (x + 0) (y + 0) = mkZ x y
      simp only [add_zero]
  nsmul :=
    let : Zero (ZSquare w₀ n) := ⟨mkZ 0 0⟩
    let : Add (ZSquare w₀ n) := ⟨ZSquare.map₂ pairAdd fun _ _ h₁ _ _ h₂ ↦ zCongr_pairAdd h₁ h₂⟩
    nsmulRec
  add_comm a b := by
    induction a, b using ZSquare.induction_on₂ with
    | _ x y u v =>
      change mkZ (x + u) (y + v) = mkZ (u + x) (v + y)
      simp only [add_comm]
  neg := invT
  sub a b :=
    ZSquare.map₂ pairAdd (fun _ _ h₁ _ _ h₂ ↦ zCongr_pairAdd h₁ h₂) a (invT b)
  sub_eq_add_neg _ _ := rfl
  zsmul :=
    let : Zero (ZSquare w₀ n) := ⟨mkZ 0 0⟩
    let : Add (ZSquare w₀ n) := ⟨ZSquare.map₂ pairAdd fun _ _ h₁ _ _ h₂ ↦ zCongr_pairAdd h₁ h₂⟩
    let : Neg (ZSquare w₀ n) := ⟨invT⟩
    zsmulRec
  neg_add_cancel a := by
    induction a using ZSquare.induction_on with
    | _ x y =>
      change mkZ (y + x) (x + y) = mkZ 0 0
      rw [mkZ_eq_iff]
      simp only [add_zero, add_comm]
  mul := ZSquare.map₂ pairMul fun _ _ h₁ _ _ h₂ ↦ zCongr_pairMul h₁ h₂
  one := mkZ 1 0
  mul_assoc a b c := by
    induction a, b, c using ZSquare.induction_on₃ with
    | _ x y u v s t => exact zSquare_mul_assoc_aux x y u v s t
  one_mul a := by
    induction a using ZSquare.induction_on with
    | _ x y =>
      change mkZ (1 * x + 0 * y) (0 * x + 1 * y) = mkZ x y
      simp
  mul_one a := by
    induction a using ZSquare.induction_on with
    | _ x y =>
      change mkZ (x * 1 + y * 0) (y * 1 + x * 0) = mkZ x y
      simp
  npow :=
    let : One (ZSquare w₀ n) := ⟨mkZ 1 0⟩
    let : Mul (ZSquare w₀ n) := ⟨ZSquare.map₂ pairMul fun _ _ h₁ _ _ h₂ ↦ zCongr_pairMul h₁ h₂⟩
    npowRec
  mul_comm a b := by
    induction a, b using ZSquare.induction_on₂ with
    | _ x y u v => exact zSquare_mul_comm_aux x y u v
  zero_mul a := by
    induction a using ZSquare.induction_on with
    | _ x y =>
      change mkZ (0 * x + 0 * y) (0 * x + 0 * y) = mkZ 0 0
      simp
  mul_zero a := by
    induction a using ZSquare.induction_on with
    | _ x y =>
      change mkZ (x * 0 + y * 0) (y * 0 + x * 0) = mkZ 0 0
      simp
  left_distrib a b c := by
    induction a, b, c using ZSquare.induction_on₃ with
    | _ x y u v s t => exact zSquare_left_distrib_aux x y u v s t
  right_distrib a b c := by
    induction a, b, c using ZSquare.induction_on₃ with
    | _ x y u v s t => exact zSquare_right_distrib_aux x y u v s t
  natCast := natCastSquare w₀ n
  natCast_zero := by
    change mkZ (toNatLevel w₀ n 0) 0 = mkZ 0 0
    simp
  natCast_succ k := by
    change mkZ (toNatLevel w₀ n (k + 1)) 0 = mkZ (toNatLevel w₀ n k + 1) (0 + 0)
    simp
  intCast z :=
    match z with
    | Int.ofNat k => natCastSquare w₀ n k
    | Int.negSucc k => invT (natCastSquare w₀ n (k + 1))
  intCast_ofNat _ := rfl
  intCast_negSucc _ := rfl

@[simp]
theorem mkZ_zero : mkZ (0 : NatLevel w₀ n) 0 = 0 := by rfl

@[simp]
theorem mkZ_one : mkZ (1 : NatLevel w₀ n) 0 = 1 := by rfl

@[simp]
theorem mkZ_add (x y u v : NatLevel w₀ n) : mkZ x y + mkZ u v = mkZ (x + u) (y + v) := by rfl

theorem neg_eq_invT (a : ZSquare w₀ n) : -a = invT a := by rfl

@[simp]
theorem mkZ_neg (x y : NatLevel w₀ n) : -mkZ x y = mkZ y x := by rfl

@[simp]
theorem mkZ_sub (x y u v : NatLevel w₀ n) :
    mkZ x y - mkZ u v = mkZ (x + v) (y + u) := by rfl

@[simp]
theorem mkZ_mul (x y u v : NatLevel w₀ n) :
    mkZ x y * mkZ u v = mkZ (x * u + y * v) (y * u + x * v) := by rfl

theorem mkZ_diag (x : NatLevel w₀ n) : mkZ x x = 0 := by
  rw [← mkZ_zero, mkZ_eq_iff]

/-- Congruence invariance of `≤` under `zCongr w₀ n`. -/
theorem zCongr_add_le_iff {a₁ b₁ a₂ b₂ : NatLevel w₀ n × NatLevel w₀ n}
    (ha : zCongr w₀ n a₁ a₂) (hb : zCongr w₀ n b₁ b₂) :
    a₁.1 + b₁.2 ≤ a₁.2 + b₁.1 ↔ a₂.1 + b₂.2 ≤ a₂.2 + b₂.1 := by
  rw [zCongr_apply] at ha hb
  have ha' := congrArg (ofNatLevel w₀ n) ha
  have hb' := congrArg (ofNatLevel w₀ n) hb
  rw [ofNatLevel_add, ofNatLevel_add] at ha' hb'
  simp only [← ofNatLevel_le_iff, ofNatLevel_add]
  omega

/-- Congruence invariance of `<` under `zCongr w₀ n` (`def:peterpan`). -/
theorem zCongr_add_lt_iff {a₁ b₁ a₂ b₂ : NatLevel w₀ n × NatLevel w₀ n}
    (ha : zCongr w₀ n a₁ a₂) (hb : zCongr w₀ n b₁ b₂) :
    a₁.1 + b₁.2 < a₁.2 + b₁.1 ↔ a₂.1 + b₂.2 < a₂.2 + b₂.1 := by
  rw [lt_iff_not_ge, lt_iff_not_ge, zCongr_add_le_iff (zCongr_swap ha) (zCongr_swap hb)]

/-- Congruence invariance of equality in `ZSquare w₀ n`. -/
theorem zCongr_add_eq_iff {a₁ b₁ a₂ b₂ : NatLevel w₀ n × NatLevel w₀ n}
    (ha : zCongr w₀ n a₁ a₂) (hb : zCongr w₀ n b₁ b₂) :
    a₁.1 + b₁.2 = a₁.2 + b₁.1 ↔ a₂.1 + b₂.2 = a₂.2 + b₂.1 := by
  simp only [le_antisymm_iff, zCongr_add_le_iff ha hb,
    zCongr_add_le_iff (zCongr_swap ha) (zCongr_swap hb)]

/-- Linear order on `ZSquare w₀ n` extending `def:peterpan`. -/
instance instLinearOrderZSquare : LinearOrder (ZSquare w₀ n) where
  le := ZSquare.lift₂ (fun a b ↦ a.1 + b.2 ≤ a.2 + b.1) fun _ _ _ _ ha hb ↦
    propext (zCongr_add_le_iff ha hb)
  lt := ZSquare.lift₂ (fun a b ↦ a.1 + b.2 < a.2 + b.1) fun _ _ _ _ ha hb ↦
    propext (zCongr_add_lt_iff ha hb)
  le_refl a := by
    induction a using ZSquare.induction_on with
    | _ x y =>
      change x + y ≤ y + x
      rw [add_comm y x]
  le_trans a b c := by
    induction a, b, c using ZSquare.induction_on₃ with
    | _ x y u v s t =>
      intro (h₁ : x + v ≤ y + u) (h₂ : u + t ≤ v + s)
      change x + t ≤ y + s
      have hsum : (x + t) + (u + v) ≤ (y + s) + (u + v) := calc
        (x + t) + (u + v) = (x + v) + (u + t) := by ac_rfl
        _ ≤ (y + u) + (v + s) := add_le_add h₁ h₂
        _ = (y + s) + (u + v) := by ac_rfl
      exact le_of_add_le_add_right hsum
  le_antisymm a b := by
    induction a, b using ZSquare.induction_on₂ with
    | _ x y u v =>
      intro (h₁ : x + v ≤ y + u) (h₂ : u + y ≤ v + x)
      rw [mkZ_eq_iff]
      exact le_antisymm h₁ (by simpa only [add_comm] using h₂)
  le_total a b := by
    induction a, b using ZSquare.induction_on₂ with
    | _ x y u v =>
      change x + v ≤ y + u ∨ u + y ≤ v + x
      rw [add_comm u y, add_comm v x]
      exact le_total (x + v) (y + u)
  lt_iff_le_not_ge a b := by
    induction a, b using ZSquare.induction_on₂ with
    | _ x y u v =>
      change x + v < y + u ↔ x + v ≤ y + u ∧ ¬u + y ≤ v + x
      rw [add_comm u y, add_comm v x]
      exact lt_iff_le_not_ge
  toDecidableLE a b :=
    let f : ZSquare w₀ n → ZSquare w₀ n → Bool :=
      ZSquare.lift₂ (fun p q ↦ decide (p.1 + q.2 ≤ p.2 + q.1)) fun _ _ _ _ ha hb ↦
        decide_eq_decide.mpr (zCongr_add_le_iff ha hb)
    decidable_of_iff (f a b = true) <| by
      dsimp only [f]
      induction a, b using ZSquare.induction_on₂ with
      | _ x y u v => exact decide_eq_true_iff
  toDecidableLT a b :=
    let f : ZSquare w₀ n → ZSquare w₀ n → Bool :=
      ZSquare.lift₂ (fun p q ↦ decide (p.1 + q.2 < p.2 + q.1)) fun _ _ _ _ ha hb ↦
        decide_eq_decide.mpr (zCongr_add_lt_iff ha hb)
    decidable_of_iff (f a b = true) <| by
      dsimp only [f]
      induction a, b using ZSquare.induction_on₂ with
      | _ x y u v => exact decide_eq_true_iff
  toDecidableEq a b :=
    let f : ZSquare w₀ n → ZSquare w₀ n → Bool :=
      ZSquare.lift₂ (fun p q ↦ decide (p.1 + q.2 = p.2 + q.1)) fun _ _ _ _ ha hb ↦
        decide_eq_decide.mpr (zCongr_add_eq_iff ha hb)
    decidable_of_iff (f a b = true) <| by
      dsimp only [f]
      induction a, b using ZSquare.induction_on₂ with
      | _ x y u v => exact decide_eq_true_iff.trans (mkZ_eq_iff x y u v).symm

@[simp]
theorem mkZ_le_iff (x y u v : NatLevel w₀ n) : mkZ x y ≤ mkZ u v ↔ x + v ≤ y + u := by rfl

/-- Definition `def:peterpan`: `mkZ x y < mkZ u v ↔ x + v < y + u`. -/
@[simp]
theorem mkZ_lt_iff (x y u v : NatLevel w₀ n) : mkZ x y < mkZ u v ↔ x + v < y + u := by rfl

theorem mkZ_lt_iff_val (x y u v : NatLevel w₀ n) :
    mkZ x y < mkZ u v ↔ F w₀ n x.val v.val < F w₀ n y.val u.val := by
  rw [mkZ_lt_iff, NatLevel.lt_iff, NatLevel.add_val, NatLevel.add_val]

theorem natCastSquare_eq_natCast (k : ℕ) : natCastSquare w₀ n k = (k : ZSquare w₀ n) := by rfl

@[simp]
theorem natCastSquare_zero : natCastSquare w₀ n 0 = 0 := by
  rw [natCastSquare_def, toNatLevel_zero, mkZ_zero]

@[simp]
theorem natCastSquare_one : natCastSquare w₀ n 1 = 1 := by
  rw [natCastSquare_def, toNatLevel_one, mkZ_one]

@[simp]
theorem natCastSquare_add (j k : ℕ) :
    natCastSquare w₀ n (j + k) = natCastSquare w₀ n j + natCastSquare w₀ n k := by
  simp only [natCastSquare_def, toNatLevel_add, mkZ_add, add_zero]

@[simp]
theorem natCastSquare_mul (j k : ℕ) :
    natCastSquare w₀ n (j * k) = natCastSquare w₀ n j * natCastSquare w₀ n k := by
  simp only [natCastSquare_def, toNatLevel_mul, mkZ_mul, mul_zero, zero_mul, add_zero]

/-- Remark (`5-fields.tex`): every element of `ZSquare w₀ n` is a difference of elements in
`N_{n,□}`. -/
theorem zSquare_eq_nat_sub (a : ZSquare w₀ n) :
    ∃ x y : NatLevel w₀ n, a = mkZ x 0 - mkZ y 0 := by
  induction a using ZSquare.induction_on with
  | _ x y => exact ⟨x, y, by simp⟩

/-- Level-raising map `E_□ : ZSquare w₀ n → ZSquare w₀ (n + 1)` (`def:brexit`). -/
def stepESquare : ZSquare w₀ n → ZSquare w₀ (n + 1) :=
  Quotient.map' vecE fun _ _ h ↦ (zCongr_vecE_iff _ _).mp h

/-- Level-lowering map `L_□ : ZSquare w₀ (n + 1) → ZSquare w₀ n` (`def:brexit`). -/
def stepLSquare : ZSquare w₀ (n + 1) → ZSquare w₀ n :=
  Quotient.map' vecL fun a b h ↦ by
    change zCongr w₀ n (vecL a) (vecL b)
    rw [zCongr_vecE_iff, vecE_vecL, vecE_vecL]
    exact h

@[simp]
theorem stepESquare_mkZ (x y : NatLevel w₀ n) :
    stepESquare (mkZ x y) = mkZ x.stepE y.stepE := by rfl

@[simp]
theorem stepLSquare_mkZ (x y : NatLevel w₀ (n + 1)) :
    stepLSquare (mkZ x y) = mkZ (x.stepL Fact.out) (y.stepL Fact.out) := by rfl

@[simp]
theorem stepLSquare_stepESquare (a : ZSquare w₀ n) :
    stepLSquare (stepESquare a) = a := by
  induction a using ZSquare.induction_on with
  | _ x y => simp

@[simp]
theorem stepESquare_stepLSquare (a : ZSquare w₀ (n + 1)) :
    stepESquare (stepLSquare a) = a := by
  induction a using ZSquare.induction_on with
  | _ x y => simp

theorem stepESquare_injective : Function.Injective (stepESquare (w₀ := w₀) (n := n)) :=
  Function.LeftInverse.injective stepLSquare_stepESquare

theorem stepESquare_surjective : Function.Surjective (stepESquare (w₀ := w₀) (n := n)) :=
  Function.RightInverse.surjective stepESquare_stepLSquare

theorem stepESquare_bijective : Function.Bijective (stepESquare (w₀ := w₀) (n := n)) :=
  ⟨stepESquare_injective, stepESquare_surjective⟩

theorem stepLSquare_injective : Function.Injective (stepLSquare (w₀ := w₀) (n := n)) :=
  Function.LeftInverse.injective stepESquare_stepLSquare

theorem stepLSquare_surjective : Function.Surjective (stepLSquare (w₀ := w₀) (n := n)) :=
  Function.RightInverse.surjective stepLSquare_stepESquare

@[simp]
theorem stepESquare_zero : stepESquare (0 : ZSquare w₀ n) = 0 := by
  rw [← mkZ_zero, stepESquare_mkZ, NatLevel.stepE_zero, mkZ_zero]

@[simp]
theorem stepESquare_one : stepESquare (1 : ZSquare w₀ n) = 1 := by
  rw [← mkZ_one, stepESquare_mkZ, NatLevel.stepE_one, NatLevel.stepE_zero, mkZ_one]

@[simp]
theorem stepESquare_neg (a : ZSquare w₀ n) : stepESquare (-a) = -stepESquare a := by
  induction a using ZSquare.induction_on with
  | _ x y => simp

@[simp]
theorem stepESquare_add (a b : ZSquare w₀ n) :
    stepESquare (a + b) = stepESquare a + stepESquare b := by
  induction a, b using ZSquare.induction_on₂ with
  | _ x y u v => simp

@[simp]
theorem stepESquare_sub (a b : ZSquare w₀ n) :
    stepESquare (a - b) = stepESquare a - stepESquare b := by
  induction a, b using ZSquare.induction_on₂ with
  | _ x y u v => simp

@[simp]
theorem stepESquare_mul (a b : ZSquare w₀ n) :
    stepESquare (a * b) = stepESquare a * stepESquare b := by
  induction a, b using ZSquare.induction_on₂ with
  | _ x y u v => simp

@[simp]
theorem stepLSquare_zero : stepLSquare (0 : ZSquare w₀ (n + 1)) = 0 := by
  rw [← mkZ_zero, stepLSquare_mkZ, NatLevel.stepL_zero, mkZ_zero]

@[simp]
theorem stepLSquare_one : stepLSquare (1 : ZSquare w₀ (n + 1)) = 1 := by
  rw [← mkZ_one, stepLSquare_mkZ, NatLevel.stepL_one, NatLevel.stepL_zero, mkZ_one]

@[simp]
theorem stepLSquare_neg (a : ZSquare w₀ (n + 1)) : stepLSquare (-a) = -stepLSquare a := by
  induction a using ZSquare.induction_on with
  | _ x y => simp

@[simp]
theorem stepLSquare_add (a b : ZSquare w₀ (n + 1)) :
    stepLSquare (a + b) = stepLSquare a + stepLSquare b := by
  induction a, b using ZSquare.induction_on₂ with
  | _ x y u v => simp

@[simp]
theorem stepLSquare_sub (a b : ZSquare w₀ (n + 1)) :
    stepLSquare (a - b) = stepLSquare a - stepLSquare b := by
  induction a, b using ZSquare.induction_on₂ with
  | _ x y u v => simp

@[simp]
theorem stepLSquare_mul (a b : ZSquare w₀ (n + 1)) :
    stepLSquare (a * b) = stepLSquare a * stepLSquare b := by
  induction a, b using ZSquare.induction_on₂ with
  | _ x y u v => simp

@[simp]
theorem stepESquare_lt_iff (a b : ZSquare w₀ n) :
    stepESquare a < stepESquare b ↔ a < b := by
  induction a, b using ZSquare.induction_on₂ with
  | _ x y u v =>
    simp only [stepESquare_mkZ, mkZ_lt_iff, ← NatLevel.stepE_add,
      NatLevel.stepE_lt_iff Fact.out]

@[simp]
theorem stepESquare_le_iff (a b : ZSquare w₀ n) :
    stepESquare a ≤ stepESquare b ↔ a ≤ b := by
  induction a, b using ZSquare.induction_on₂ with
  | _ x y u v =>
    simp only [stepESquare_mkZ, mkZ_le_iff, ← NatLevel.stepE_add,
      NatLevel.stepE_le_iff Fact.out]

@[simp]
theorem stepLSquare_lt_iff (a b : ZSquare w₀ (n + 1)) :
    stepLSquare a < stepLSquare b ↔ a < b := by
  rw [← stepESquare_lt_iff, stepESquare_stepLSquare, stepESquare_stepLSquare]

@[simp]
theorem stepLSquare_le_iff (a b : ZSquare w₀ (n + 1)) :
    stepLSquare a ≤ stepLSquare b ↔ a ≤ b := by
  rw [← stepESquare_le_iff, stepESquare_stepLSquare, stepESquare_stepLSquare]

/-- Proposition `prop:piscis`: addition at level `n + 1` conjugates via `E_□` and `L_□`. -/
theorem prop_piscis (a b : ZSquare w₀ (n + 1)) :
    a + b = stepESquare (stepLSquare a + stepLSquare b) := by
  rw [stepESquare_add, stepESquare_stepLSquare, stepESquare_stepLSquare]

/-- Proposition `prop:aries`: multiplication at level `n + 1` conjugates via `E_□` and `L_□`. -/
theorem prop_aries (a b : ZSquare w₀ (n + 1)) :
    a * b = stepESquare (stepLSquare a * stepLSquare b) := by
  rw [stepESquare_mul, stepESquare_stepLSquare, stepESquare_stepLSquare]

/-- Equation `eq:ties-argh` (part 2): `invT` distributes over addition. -/
theorem invT_add (a b : ZSquare w₀ n) : invT a + invT b = invT (a + b) := by
  induction a, b using ZSquare.induction_on₂ with
  | _ x y u v => simp

/-- Equation `eq:ties-argh` (part 3a): `invT` factors on the left of multiplication. -/
theorem invT_mul_left (a b : ZSquare w₀ n) : invT a * b = invT (a * b) := by
  induction a, b using ZSquare.induction_on₂ with
  | _ x y u v => simp only [invT_mkZ, mkZ_mul]

/-- Equation `eq:ties-argh` (part 3b): `invT` factors on the right of multiplication. -/
theorem invT_mul_right (a b : ZSquare w₀ n) : a * invT b = invT (a * b) := by
  induction a, b using ZSquare.induction_on₂ with
  | _ x y u v =>
    simp only [invT_mkZ, mkZ_mul]
    congr 1 <;> ring

/-- Equation `eq:ties-argh` (part 4): product of two `invT` images equals the product. -/
theorem invT_mul_invT (a b : ZSquare w₀ n) : invT a * invT b = a * b := by
  rw [invT_mul_left, invT_mul_right, invT_invT]

/-- Remark (`6-fields.tex`): `invT a = (invT 1) * a`. -/
theorem invT_eq_invT_one_mul (a : ZSquare w₀ n) : invT a = invT 1 * a := by
  rw [← neg_eq_invT, ← neg_eq_invT, neg_one_mul]

instance instNontrivialZSquare : Nontrivial (ZSquare w₀ n) := by
  refine ⟨⟨0, 1, ?_⟩⟩
  rw [← mkZ_zero, ← mkZ_one]
  intro h
  rw [mkZ_eq_iff, add_zero, zero_add] at h
  exact zero_ne_one h

private theorem natLevel_exists_add_of_lt {x y : NatLevel w₀ n} (h : x < y) :
    ∃ d : NatLevel w₀ n, 0 < d ∧ x + d = y := by
  have hx := (ofNatLevel_lt_iff x y).mpr h
  refine ⟨toNatLevel w₀ n (ofNatLevel w₀ n y - ofNatLevel w₀ n x), ?_, ?_⟩
  · rw [← toNatLevel_zero, toNatLevel_lt_iff]
    omega
  · apply ofNatLevel_injective
    rw [ofNatLevel_add, ofNatLevel_toNatLevel Fact.out]
    omega

/-- Theorem `th:taurus` (strict ordered ring part): `ZSquare w₀ n` is a strict ordered ring. -/
instance instIsStrictOrderedRingZSquare : IsStrictOrderedRing (ZSquare w₀ n) :=
  let : IsOrderedAddMonoid (ZSquare w₀ n) :=
    { add_le_add_left := fun a b hab c ↦ by
        induction a, b, c using ZSquare.induction_on₃ with
        | _ x y u v s t =>
          rw [mkZ_le_iff] at hab
          rw [mkZ_add, mkZ_add, mkZ_le_iff]
          simpa only [add_assoc, add_left_comm, add_comm] using add_le_add_left hab (s + t) }
  let : ZeroLEOneClass (ZSquare w₀ n) := ⟨by rw [← mkZ_zero, ← mkZ_one, mkZ_le_iff]; simp⟩
  IsStrictOrderedRing.of_mul_pos fun a b ha hb ↦ by
    induction a, b using ZSquare.induction_on₂ with
    | _ x y u v =>
      simp only [← mkZ_zero, mkZ_lt_iff, zero_add] at ha hb
      obtain ⟨p, hp, rfl⟩ := natLevel_exists_add_of_lt ha
      obtain ⟨q, hq, rfl⟩ := natLevel_exists_add_of_lt hb
      simp only [← mkZ_zero, mkZ_mul, mkZ_lt_iff, zero_add]
      have hpq : 0 < p * q := mul_pos hp hq
      have hrhs :
          (y + p) * (v + q) + y * v = (y * (v + q) + (y + p) * v) + p * q := by
        ring
      rw [hrhs]
      exact lt_add_of_pos_right _ hpq

/-- Theorem `th:taurus` (integral domain part): `ZSquare w₀ n` is an integral domain. -/
instance instIsDomainZSquare : IsDomain (ZSquare w₀ n) :=
  IsStrictOrderedRing.isDomain

/-- Zero-product characterization used in the proof of Theorem `th:taurus`. -/
theorem natLevel_mul_eq_zero_iff_pair (x y u v : NatLevel w₀ n) :
    x * u + y * v = 0 ∧ y * u + x * v = 0 ↔ (x = 0 ∧ y = 0) ∨ (u = 0 ∧ v = 0) := by
  have hzero : ∀ a : NatLevel w₀ n, a = 0 ↔ ofNatLevel w₀ n a = 0 := by
    intro a
    rw [← ofNatLevel_zero (w₀ := w₀) (n := n), ofNatLevel_injective.eq_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    have h₁' := congrArg (ofNatLevel w₀ n) h₁
    have h₂' := congrArg (ofNatLevel w₀ n) h₂
    simp only [ofNatLevel_add, ofNatLevel_mul, ofNatLevel_zero,
      Nat.add_eq_zero_iff, Nat.mul_eq_zero] at h₁' h₂'
    simp only [hzero]
    tauto
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp only [zero_mul, add_zero, and_self]
    · simp only [mul_zero, add_zero, and_self]

end ZSquareRingAndOrder

section NatSubsemiringSquare

/-- Canonical ring homomorphism `natToZSquare : NatLevel w₀ n →+* ZSquare w₀ n`. -/
def natToZSquare (w₀ n : ℕ) [Fact (2 ≤ w₀)] : NatLevel w₀ n →+* ZSquare w₀ n where
  toFun x := mkZ x 0
  map_one' := mkZ_one
  map_mul' x y := by simp
  map_zero' := mkZ_zero
  map_add' x y := by simp

@[simp]
theorem natToZSquare_apply {w₀ n : ℕ} [Fact (2 ≤ w₀)] (x : NatLevel w₀ n) :
    natToZSquare w₀ n x = mkZ x 0 := by rfl

theorem natToZSquare_injective {w₀ n : ℕ} [Fact (2 ≤ w₀)] :
    Function.Injective (natToZSquare w₀ n) := by
  intro x y h
  simpa only [natToZSquare_apply, mkZ_eq_iff, add_zero, zero_add] using h

/-- Image subsemiring `\mathbb{N}_{n,\square} ⊆ \mathbb{Z}_{n,\square}` of `NatLevel w₀ n`
(Proposition `prop:mario`). -/
def natSubsemiringSquare (w₀ n : ℕ) [Fact (2 ≤ w₀)] : Subsemiring (ZSquare w₀ n) where
  carrier := Set.range (natToZSquare w₀ n)
  mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x * y, map_mul _ x y⟩
  one_mem' := ⟨1, map_one _⟩
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add _ x y⟩
  zero_mem' := ⟨0, map_zero _⟩

@[simp]
theorem mem_natSubsemiringSquare {w₀ n : ℕ} [Fact (2 ≤ w₀)] (z : ZSquare w₀ n) :
    z ∈ natSubsemiringSquare w₀ n ↔ ∃ x : NatLevel w₀ n, mkZ x 0 = z :=
  Iff.rfl

/-- Underlying additive submonoid of `\mathbb{N}_{n,\square}`. -/
def natAddSubmonoidSquare (w₀ n : ℕ) [Fact (2 ≤ w₀)] : AddSubmonoid (ZSquare w₀ n) :=
  (natSubsemiringSquare w₀ n).toAddSubmonoid

@[simp]
theorem mem_natAddSubmonoidSquare {w₀ n : ℕ} [Fact (2 ≤ w₀)] (z : ZSquare w₀ n) :
    z ∈ natAddSubmonoidSquare w₀ n ↔ ∃ x : NatLevel w₀ n, mkZ x 0 = z :=
  Iff.rfl

/-- Proposition `prop:mario`: `\mathbb{N}_{n,\square}` is a commutative semiring, isomorphic to
`NatLevel w₀ n`. -/
noncomputable def natLevelRingEquivSquare (w₀ n : ℕ) [Fact (2 ≤ w₀)] :
    NatLevel w₀ n ≃+* natSubsemiringSquare w₀ n where
  toFun x := ⟨mkZ x 0, ⟨x, rfl⟩⟩
  invFun z := Classical.choose z.2
  left_inv x := natToZSquare_injective (Classical.choose_spec (⟨x, rfl⟩ :
    mkZ x 0 ∈ natSubsemiringSquare w₀ n))
  right_inv z := Subtype.ext (Classical.choose_spec z.2)
  map_mul' x y := Subtype.ext (map_mul (natToZSquare w₀ n) x y)
  map_add' x y := Subtype.ext (map_add (natToZSquare w₀ n) x y)

@[simp]
theorem natLevelRingEquivSquare_apply {w₀ n : ℕ} [Fact (2 ≤ w₀)] (x : NatLevel w₀ n) :
    (natLevelRingEquivSquare w₀ n x : ZSquare w₀ n) = mkZ x 0 := by rfl

theorem zSquare_eq_sub_mem_natSubsemiringSquare {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a : ZSquare w₀ n) :
    ∃ u ∈ natSubsemiringSquare w₀ n, ∃ v ∈ natSubsemiringSquare w₀ n, a = u + invT v := by
  obtain ⟨x, y, rfl⟩ := zSquare_eq_nat_sub a
  exact ⟨mkZ x 0, ⟨x, rfl⟩, mkZ y 0, ⟨y, rfl⟩, by rw [sub_eq_add_neg, neg_eq_invT]⟩

end NatSubsemiringSquare

section Disjointness

/-- Set-theoretic equivalence class `[\![(x, y)]\!]_{n,\square} ⊆ \mathbb{N} × \mathbb{N}`
of pairs `(a, b) ∈ natLevelSet w₀ n × natLevelSet w₀ n` congruent to `(x, y)`. -/
def zClassSet (w₀ n : ℕ) [Fact (2 ≤ w₀)] (x y : NatLevel w₀ n) : Set (ℕ × ℕ) :=
  { p | ∃ (ha : p.1 ∈ natLevelSet w₀ n) (hb : p.2 ∈ natLevelSet w₀ n),
    zCongr w₀ n (⟨p.1, ha⟩, ⟨p.2, hb⟩) (x, y) }

section DisjointnessLemmas

variable {w₀ n : ℕ} [Fact (2 ≤ w₀)]

@[simp]
theorem mem_zClassSet_iff (x y : NatLevel w₀ n) (p : ℕ × ℕ) :
    p ∈ zClassSet w₀ n x y ↔
      ∃ (ha : p.1 ∈ natLevelSet w₀ n) (hb : p.2 ∈ natLevelSet w₀ n),
        zCongr w₀ n (⟨p.1, ha⟩, ⟨p.2, hb⟩) (x, y) :=
  Iff.rfl

theorem zClassSet_eq_iff (x₁ y₁ x₂ y₂ : NatLevel w₀ n) :
    zClassSet w₀ n x₁ y₁ = zClassSet w₀ n x₂ y₂ ↔ mkZ x₁ y₁ = mkZ x₂ y₂ := by
  constructor
  · intro h
    have hmem : (x₁.val, y₁.val) ∈ zClassSet w₀ n x₂ y₂ := by
      rw [← h]
      exact ⟨x₁.mem, y₁.mem, (zCongr w₀ n).refl (x₁, y₁)⟩
    rcases hmem with ⟨_, _, hcongr⟩
    exact (mkZ_eq_iff x₁ y₁ x₂ y₂).mpr hcongr
  · intro h
    have hcongr : zCongr w₀ n (x₁, y₁) (x₂, y₂) := (mkZ_eq_iff x₁ y₁ x₂ y₂).mp h
    ext p
    simp only [mem_zClassSet_iff]
    constructor
    · rintro ⟨ha, hb, hp⟩
      exact ⟨ha, hb, (zCongr w₀ n).trans hp hcongr⟩
    · rintro ⟨ha, hb, hp⟩
      exact ⟨ha, hb, (zCongr w₀ n).trans hp ((zCongr w₀ n).symm hcongr)⟩

theorem exists_zero_coord_mem_zClassSet (x y : NatLevel w₀ n) :
    ∃ p ∈ zClassSet w₀ n x y, p.1 = (0 : NatLevel w₀ n).val ∨ p.2 = (0 : NatLevel w₀ n).val := by
  rcases le_total x y with hxy | hyx
  · have h' : ofNatLevel w₀ n x ≤ ofNatLevel w₀ n y := (ofNatLevel_le_iff x y).mpr hxy
    let d := toNatLevel w₀ n (ofNatLevel w₀ n y - ofNatLevel w₀ n x)
    have hxd : x + d = y := by
      apply ofNatLevel_injective
      rw [ofNatLevel_add, ofNatLevel_toNatLevel Fact.out]
      omega
    refine ⟨((0 : NatLevel w₀ n).val, d.val), ⟨(0 : NatLevel w₀ n).mem, d.mem, ?_⟩, Or.inl rfl⟩
    rw [zCongr_apply]
    dsimp only
    rw [zero_add, add_comm d x, hxd]
  · have h' : ofNatLevel w₀ n y ≤ ofNatLevel w₀ n x := (ofNatLevel_le_iff y x).mpr hyx
    let d := toNatLevel w₀ n (ofNatLevel w₀ n x - ofNatLevel w₀ n y)
    have hyd : y + d = x := by
      apply ofNatLevel_injective
      rw [ofNatLevel_add, ofNatLevel_toNatLevel Fact.out]
      omega
    refine ⟨(d.val, (0 : NatLevel w₀ n).val), ⟨d.mem, (0 : NatLevel w₀ n).mem, ?_⟩, Or.inr rfl⟩
    rw [zCongr_apply]
    dsimp only
    have h0 : (⟨(0 : NatLevel w₀ n).val, (0 : NatLevel w₀ n).mem⟩ : NatLevel w₀ n) = 0 :=
      NatLevel.ext rfl
    have hd : (⟨d.val, d.mem⟩ : NatLevel w₀ n) = d := NatLevel.ext rfl
    rw [h0, hd, add_comm d y, hyd, zero_add]

/-- Remark (`6-fields.tex`): `\mathbb{Z}_{n,\square}` and `\mathbb{Z}_{n+1,\square}` have no
equivalence classes in common (`\mathbb{Z}_{n,\square} ∩ \mathbb{Z}_{n+1,\square} = ∅`). -/
theorem zClassSet_ne_succ (x₁ y₁ : NatLevel w₀ n) (x₂ y₂ : NatLevel w₀ (n + 1)) :
    zClassSet w₀ n x₁ y₁ ≠ zClassSet w₀ (n + 1) x₂ y₂ := by
  intro heq
  obtain ⟨p, hp, hp0⟩ := exists_zero_coord_mem_zClassSet x₁ y₁
  rw [heq] at hp
  rcases hp with ⟨hp1, hp2, _⟩
  have hnot : (0 : NatLevel w₀ n).val ∉ natLevelSet w₀ (n + 1) := by
    rw [NatLevel.zero_val]
    exact iterate_E_zero_notMem_succ Fact.out n
  rcases hp0 with h0 | h0 <;> exact hnot (h0 ▸ ‹_›)

end DisjointnessLemmas

theorem zClassSet_range_disjoint (w₀ n : ℕ) [Fact (2 ≤ w₀)] :
    Disjoint
      (Set.range fun p : NatLevel w₀ n × NatLevel w₀ n ↦ zClassSet w₀ n p.1 p.2)
      (Set.range fun p : NatLevel w₀ (n + 1) × NatLevel w₀ (n + 1) ↦
        zClassSet w₀ (n + 1) p.1 p.2) := by
  rw [Set.disjoint_left]
  rintro S ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩
  exact zClassSet_ne_succ x₁ y₁ x₂ y₂ (h₁.trans h₂.symm)

theorem zClassSet_range_inter_empty (w₀ n : ℕ) [Fact (2 ≤ w₀)] :
    (Set.range fun p : NatLevel w₀ n × NatLevel w₀ n ↦ zClassSet w₀ n p.1 p.2) ∩
      (Set.range fun p : NatLevel w₀ (n + 1) × NatLevel w₀ (n + 1) ↦
        zClassSet w₀ (n + 1) p.1 p.2) = ∅ :=
  Set.disjoint_iff_inter_eq_empty.mp (zClassSet_range_disjoint w₀ n)

end Disjointness

section Bridges

private theorem grothendieck_lift_of {w₀ n : ℕ} [Fact (2 ≤ w₀)]
    (f : NatLevel w₀ n →+ ZSquare w₀ n) (x : NatLevel w₀ n) :
    Algebra.GrothendieckAddGroup.lift f (Algebra.GrothendieckAddGroup.of x) = f x :=
  DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply f) x

/-- Canonical additive equivalence
`ZSquare w₀ n ≃+ Algebra.GrothendieckAddGroup (NatLevel w₀ n)`. -/
noncomputable def zSquareAddEquivGrothendieck (w₀ n : ℕ) [Fact (2 ≤ w₀)] :
    ZSquare w₀ n ≃+ Algebra.GrothendieckAddGroup (NatLevel w₀ n) where
  toFun := ZSquare.lift
    (fun a ↦ Algebra.GrothendieckAddGroup.of a.1 - Algebra.GrothendieckAddGroup.of a.2)
    fun a b hab ↦ by
      rw [zCongr_apply] at hab
      rw [sub_eq_sub_iff_add_eq_add, ← map_add, ← map_add, hab, add_comm]
  invFun := Algebra.GrothendieckAddGroup.lift (natToZSquare w₀ n).toAddMonoidHom
  left_inv a := by
    induction a using ZSquare.induction_on with
    | _ x y =>
      rw [ZSquare.lift_mkZ, map_sub, grothendieck_lift_of, grothendieck_lift_of]
      simp
  right_inv g := by
    induction g using AddLocalization.ind with
    | _ p =>
      rcases p with ⟨x, ⟨y, hy⟩⟩
      have hmk : AddLocalization.mk x ⟨y, hy⟩ =
          Algebra.GrothendieckAddGroup.of x - Algebra.GrothendieckAddGroup.of y := by
        change AddLocalization.mk x ⟨y, hy⟩ =
          AddLocalization.mk x ⟨0, AddSubmonoid.mem_top 0⟩ -
            AddLocalization.mk y ⟨0, AddSubmonoid.mem_top 0⟩
        simp
      rw [hmk, map_sub, grothendieck_lift_of, grothendieck_lift_of]
      change ZSquare.lift _ _ (mkZ x 0 - mkZ y 0) = _
      rw [mkZ_sub, add_zero, zero_add, ZSquare.lift_mkZ]
  map_add' a b := by
    induction a, b using ZSquare.induction_on₂ with
    | _ x y u v =>
      rw [mkZ_add, ZSquare.lift_mkZ, ZSquare.lift_mkZ, ZSquare.lift_mkZ]
      simp only [map_add, sub_eq_add_neg, neg_add]
      ac_rfl

@[simp]
theorem zSquareAddEquivGrothendieck_mkZ {w₀ n : ℕ} [Fact (2 ≤ w₀)] (x y : NatLevel w₀ n) :
    zSquareAddEquivGrothendieck w₀ n (mkZ x y) =
      Algebra.GrothendieckAddGroup.of x - Algebra.GrothendieckAddGroup.of y := by rfl

theorem zSquareAddEquivGrothendieck_symm_of {w₀ n : ℕ} [Fact (2 ≤ w₀)] (x : NatLevel w₀ n) :
    (zSquareAddEquivGrothendieck w₀ n).symm (Algebra.GrothendieckAddGroup.of x) = mkZ x 0 := by
  change Algebra.GrothendieckAddGroup.lift (natToZSquare w₀ n).toAddMonoidHom
    (Algebra.GrothendieckAddGroup.of x) = mkZ x 0
  rw [grothendieck_lift_of]
  rfl

/-- Canonical ring isomorphism `ZSquare w₀ n ≃+* ℤ`. -/
def zSquareRingEquivInt (w₀ n : ℕ) [Fact (2 ≤ w₀)] : ZSquare w₀ n ≃+* ℤ where
  toFun := ZSquare.lift
    (fun a ↦ (ofNatLevel w₀ n a.1 : ℤ) - (ofNatLevel w₀ n a.2 : ℤ))
    fun a b hab ↦ by
      rw [zCongr_apply] at hab
      have h := congrArg (ofNatLevel w₀ n) hab
      rw [ofNatLevel_add, ofNatLevel_add] at h
      omega
  invFun z :=
    match z with
    | Int.ofNat m => mkZ (toNatLevel w₀ n m) 0
    | Int.negSucc m => mkZ 0 (toNatLevel w₀ n (m + 1))
  left_inv a := by
    induction a using ZSquare.induction_on with
    | _ x y =>
      rw [ZSquare.lift_mkZ]
      rcases le_or_gt (ofNatLevel w₀ n y) (ofNatLevel w₀ n x) with h | h
      · have hdiff : (ofNatLevel w₀ n x : ℤ) - (ofNatLevel w₀ n y : ℤ) =
            Int.ofNat (ofNatLevel w₀ n x - ofNatLevel w₀ n y) := by
          rw [Int.ofNat_eq_natCast]
          omega
        rw [hdiff, mkZ_eq_iff, zero_add]
        apply ofNatLevel_injective
        rw [ofNatLevel_add, ofNatLevel_toNatLevel Fact.out]
        omega
      · obtain ⟨d, hd⟩ : ∃ d : ℕ, ofNatLevel w₀ n y = ofNatLevel w₀ n x + (d + 1) :=
          ⟨ofNatLevel w₀ n y - ofNatLevel w₀ n x - 1, by omega⟩
        have hdiff : (ofNatLevel w₀ n x : ℤ) - (ofNatLevel w₀ n y : ℤ) = Int.negSucc d := by
          rw [Int.negSucc_eq]
          omega
        rw [hdiff, mkZ_eq_iff, zero_add]
        apply ofNatLevel_injective
        rw [ofNatLevel_add, ofNatLevel_toNatLevel Fact.out, hd, add_comm]
  right_inv z := by
    cases z with
    | ofNat m =>
      rw [ZSquare.lift_mkZ, ofNatLevel_toNatLevel Fact.out, ofNatLevel_zero, Int.ofNat_eq_natCast]
      omega
    | negSucc m =>
      rw [ZSquare.lift_mkZ, ofNatLevel_zero, ofNatLevel_toNatLevel Fact.out, Int.negSucc_eq]
      omega
  map_mul' a b := by
    induction a, b using ZSquare.induction_on₂ with
    | _ x y u v =>
      simp only [ZSquare.lift_mkZ, mkZ_mul]
      rw [ofNatLevel_add, ofNatLevel_add, ofNatLevel_mul, ofNatLevel_mul,
        ofNatLevel_mul, ofNatLevel_mul]
      push_cast
      ring
  map_add' a b := by
    induction a, b using ZSquare.induction_on₂ with
    | _ x y u v =>
      simp only [ZSquare.lift_mkZ, mkZ_add]
      rw [ofNatLevel_add, ofNatLevel_add]
      push_cast
      ring

@[simp]
theorem zSquareRingEquivInt_mkZ {w₀ n : ℕ} [Fact (2 ≤ w₀)] (x y : NatLevel w₀ n) :
    zSquareRingEquivInt w₀ n (mkZ x y) =
      (ofNatLevel w₀ n x : ℤ) - (ofNatLevel w₀ n y : ℤ) := by rfl

theorem zSquareRingEquivInt_symm_natCast {w₀ n : ℕ} [Fact (2 ≤ w₀)] (k : ℕ) :
    (zSquareRingEquivInt w₀ n).symm k = natCastSquare w₀ n k := by rfl

theorem zSquare_lt_iff_int {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a b : ZSquare w₀ n) :
    a < b ↔ zSquareRingEquivInt w₀ n a < zSquareRingEquivInt w₀ n b := by
  induction a, b using ZSquare.induction_on₂ with
  | _ x y u v =>
    rw [mkZ_lt_iff, zSquareRingEquivInt_mkZ, zSquareRingEquivInt_mkZ, ← ofNatLevel_lt_iff (x + v),
      ofNatLevel_add, ofNatLevel_add]
    omega

theorem zSquare_le_iff_int {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a b : ZSquare w₀ n) :
    a ≤ b ↔ zSquareRingEquivInt w₀ n a ≤ zSquareRingEquivInt w₀ n b := by
  induction a, b using ZSquare.induction_on₂ with
  | _ x y u v =>
    rw [mkZ_le_iff, zSquareRingEquivInt_mkZ, zSquareRingEquivInt_mkZ, ← ofNatLevel_le_iff (x + v),
      ofNatLevel_add, ofNatLevel_add]
    omega

theorem zSquareRingEquivInt_strictMono {w₀ n : ℕ} [Fact (2 ≤ w₀)] :
    StrictMono (zSquareRingEquivInt w₀ n) :=
  fun _ _ h ↦ (zSquare_lt_iff_int _ _).mp h

/-- Level-shift ring isomorphism `stepESquareRingEquiv : ZSquare w₀ n ≃+* ZSquare w₀ (n + 1)`. -/
def stepESquareRingEquiv (w₀ n : ℕ) [Fact (2 ≤ w₀)] :
    ZSquare w₀ n ≃+* ZSquare w₀ (n + 1) where
  toFun := stepESquare
  invFun := stepLSquare
  left_inv := stepLSquare_stepESquare
  right_inv := stepESquare_stepLSquare
  map_mul' := stepESquare_mul
  map_add' := stepESquare_add

@[simp]
theorem stepESquareRingEquiv_apply {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a : ZSquare w₀ n) :
    stepESquareRingEquiv w₀ n a = stepESquare a := by rfl

@[simp]
theorem stepESquareRingEquiv_symm_apply {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a : ZSquare w₀ (n + 1)) :
    (stepESquareRingEquiv w₀ n).symm a = stepLSquare a := by rfl

end Bridges

end Papers.arxiv_2012_04093
