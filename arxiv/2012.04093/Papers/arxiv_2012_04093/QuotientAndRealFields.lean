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

public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.CauSeq.Basic
public import Mathlib.Algebra.Order.CauSeq.Completion
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Papers.arxiv_2012_04093.Defs
public import Papers.arxiv_2012_04093.Integers

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quotient Fields and Cauchy Real Completions at Exponential Levels

This module constructs the level-`n` rational field `QBox w₀ n` (`\mathbb{Q}_{n,\boxtimes}`)
from pairs in `ZSquare w₀ n × ZSquareNZ w₀ n` modulo the cross-relation `qSetoid w₀ n`,
establishes its `Field`, `LinearOrder`, and `IsStrictOrderedRing` structures together with the
level-shift isomorphisms `stepEBox` and `stepLBox`, embeds `\mathbb{N}_{n,\boxtimes}` and
`\mathbb{Z}_{n,\boxtimes}`, proves `IsFractionRing (ZSquare w₀ n) (QBox w₀ n)` alongside
canonical ring and order isomorphisms to `FractionRing (ZSquare w₀ n)` and `ℚ`, and builds the
Cauchy completion `RBox w₀ n` (`\mathbb{R}_{n,\boxtimes}`) isomorphic to `ℝ`. All results use
standard Lean axioms.

## Main declarations

- `ZSquareNZ`, `pairMulQ`, `pairAddQ`, `vecESquare`, `vecLSquare`: Pair operations and level
  shifts on `ZSquare w₀ n × ZSquareNZ w₀ n`, with `prop_river` and `prop_boca`.
- `qSetoid`, `QBox`, `mkQ`: Cross-relation `\stackrel{n}{\boxtimes}` (`prop:gomez`) and quotient
  field `\mathbb{Q}_{n,\boxtimes}`.
- `invAddQ`, `invMulQ`, `QBoxNZ`, `kalimanTZero`, `kalimanT`: Additive and multiplicative
  inverses and the involution `T_{n,\boxtimes}` (`def:kaliman`).
- `zSquareToQBox`, `instIsFractionRingQBox`, `qBoxRingEquivFractionRing`, `qBoxRingEquivRat`:
  Canonical fraction-field and `ℚ` isomorphisms.
- `instLinearOrderQBox`, `instIsStrictOrderedRingQBox`, `qBox_exists_pos_den`: Ordered field
  structure (`def:neverland`).
- `prop_odesa`, `stepEBox`, `stepLBox`, `stepEBoxRingEquiv`: Level-shift field isomorphisms
  `E_\boxtimes` and `L_\boxtimes` (`def:trump`).
- `qAbs`, `qDist`, `RBox`, `stepERealBox`, `rBoxRingEquivReal`, `qBoxUniformExtend`: Absolute
  value, metric, Cauchy completion `\mathbb{R}_{n,\boxtimes}`, isomorphism to `ℝ`, and
  Lipschitz/uniform function extensions.

## Source correspondence

- `7-fields.tex`: Definitions `def:akira`, `def:batman`, `def:kaliman`, `def:neverland`,
  `def:trump`, Equations `eq:thomas`, `eq:jorge`, Propositions `prop:river`, `prop:boca`,
  `prop:gomez`, `prop:odesa`, field theorem, level-conjugation proposition, and remarks.
- `8-fields.tex`: Equation `eq:absval`, metric `d_{n,\boxtimes}`, Cauchy completion
  `\mathbb{R}_{n,\boxtimes}`, equivalence characterization, and continuous extensions.
- Preprint: `arXiv:2012.04093` (Juan D. Jaramillo, *Hyperoperations in Exponential Fields*).

## Formalization Notes

None for the declarations in this module.
-/

public section

namespace Papers.arxiv_2012_04093

section PairOperationsQ

/-- Nonzero elements `\mathbb{Z}_{n,\square}^* = \mathbb{Z}_{n,\square} \setminus \{0\}`. -/
abbrev ZSquareNZ (w₀ n : ℕ) [Fact (2 ≤ w₀)] : Type := {y : ZSquare w₀ n // y ≠ 0}

/-- Multiplicative commutative monoid structure on `\mathbb{Z}_{n,\square}^*`. -/
@[instance_reducible]
def zSquareNZCommMonoid (w₀ n : ℕ) [Fact (2 ≤ w₀)] : CommMonoid (ZSquareNZ w₀ n) where
  mul a b := ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one := ⟨1, one_ne_zero⟩
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  mul_comm a b := Subtype.ext (mul_comm a.1 b.1)
  npow :=
    let : One (ZSquareNZ w₀ n) := ⟨⟨1, one_ne_zero⟩⟩
    let : Mul (ZSquareNZ w₀ n) := ⟨fun a b ↦ ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩⟩
    npowRec

/-- Pair multiplication `\otimes'_n` on `ZSquare w₀ n × ZSquareNZ w₀ n` (`def:akira`). -/
def pairMulQ {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a b : ZSquare w₀ n × ZSquareNZ w₀ n) :
    ZSquare w₀ n × ZSquareNZ w₀ n :=
  (a.1 * b.1, ⟨a.2.1 * b.2.1, mul_ne_zero a.2.2 b.2.2⟩)

theorem pairMulQ_def {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a b : ZSquare w₀ n × ZSquareNZ w₀ n) :
    pairMulQ a b = (a.1 * b.1, ⟨a.2.1 * b.2.1, mul_ne_zero a.2.2 b.2.2⟩) := by rfl
@[simp] theorem pairMulQ_fst {w₀ n : ℕ} [Fact (2 ≤ w₀)]
    (a b : ZSquare w₀ n × ZSquareNZ w₀ n) : (pairMulQ a b).1 = a.1 * b.1 := by rfl
@[simp] theorem pairMulQ_snd_val {w₀ n : ℕ} [Fact (2 ≤ w₀)]
    (a b : ZSquare w₀ n × ZSquareNZ w₀ n) : (pairMulQ a b).2.1 = a.2.1 * b.2.1 := by rfl

/-- Level-raising map `E_\square` restricted to nonzero elements `ZSquareNZ w₀ n`. -/
def stepESquareNZ {w₀ n : ℕ} [Fact (2 ≤ w₀)] (y : ZSquareNZ w₀ n) : ZSquareNZ w₀ (n + 1) :=
  ⟨stepESquare y.1, fun h ↦ y.2 (stepESquare_injective (h.trans stepESquare_zero.symm))⟩

@[simp] theorem stepESquareNZ_val {w₀ n : ℕ} [Fact (2 ≤ w₀)] (y : ZSquareNZ w₀ n) :
    (stepESquareNZ y).1 = stepESquare y.1 := by rfl

/-- Level-lowering map `L_\square` restricted to nonzero elements `ZSquareNZ w₀ (n + 1)`. -/
def stepLSquareNZ {w₀ n : ℕ} [Fact (2 ≤ w₀)] (y : ZSquareNZ w₀ (n + 1)) : ZSquareNZ w₀ n :=
  ⟨stepLSquare y.1, fun h ↦ y.2 (stepLSquare_injective (h.trans stepLSquare_zero.symm))⟩

@[simp] theorem stepLSquareNZ_val {w₀ n : ℕ} [Fact (2 ≤ w₀)] (y : ZSquareNZ w₀ (n + 1)) :
    (stepLSquareNZ y).1 = stepLSquare y.1 := by rfl
@[simp] theorem stepLSquareNZ_stepESquareNZ {w₀ n : ℕ} [Fact (2 ≤ w₀)] (y : ZSquareNZ w₀ n) :
    stepLSquareNZ (stepESquareNZ y) = y := Subtype.ext (stepLSquare_stepESquare y.1)
@[simp] theorem stepESquareNZ_stepLSquareNZ {w₀ n : ℕ} [Fact (2 ≤ w₀)]
    (y : ZSquareNZ w₀ (n + 1)) : stepESquareNZ (stepLSquareNZ y) = y :=
  Subtype.ext (stepESquare_stepLSquare y.1)

/-- Componentwise pair exponential shift `\vec{E}_\square` (`def:batman`). -/
def vecESquare {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a : ZSquare w₀ n × ZSquareNZ w₀ n) :
    ZSquare w₀ (n + 1) × ZSquareNZ w₀ (n + 1) :=
  (stepESquare a.1, stepESquareNZ a.2)

@[simp] theorem vecESquare_fst {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a : ZSquare w₀ n × ZSquareNZ w₀ n) :
    (vecESquare a).1 = stepESquare a.1 := by rfl
@[simp] theorem vecESquare_snd {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a : ZSquare w₀ n × ZSquareNZ w₀ n) :
    (vecESquare a).2 = stepESquareNZ a.2 := by rfl

/-- Componentwise pair logarithmic shift `\vec{L}_\square` (`def:batman`). -/
def vecLSquare {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a : ZSquare w₀ (n + 1) × ZSquareNZ w₀ (n + 1)) :
    ZSquare w₀ n × ZSquareNZ w₀ n :=
  (stepLSquare a.1, stepLSquareNZ a.2)

@[simp] theorem vecLSquare_fst {w₀ n : ℕ} [Fact (2 ≤ w₀)]
    (a : ZSquare w₀ (n + 1) × ZSquareNZ w₀ (n + 1)) :
    (vecLSquare a).1 = stepLSquare a.1 := by rfl
@[simp] theorem vecLSquare_snd {w₀ n : ℕ} [Fact (2 ≤ w₀)]
    (a : ZSquare w₀ (n + 1) × ZSquareNZ w₀ (n + 1)) :
    (vecLSquare a).2 = stepLSquareNZ a.2 := by rfl
@[simp] theorem vecLSquare_vecESquare {w₀ n : ℕ} [Fact (2 ≤ w₀)]
    (a : ZSquare w₀ n × ZSquareNZ w₀ n) : vecLSquare (vecESquare a) = a := by ext <;> simp
@[simp] theorem vecESquare_vecLSquare {w₀ n : ℕ} [Fact (2 ≤ w₀)]
    (a : ZSquare w₀ (n + 1) × ZSquareNZ w₀ (n + 1)) :
    vecESquare (vecLSquare a) = a := by ext <;> simp

theorem vecESquare_injective {w₀ n : ℕ} [Fact (2 ≤ w₀)] :
    Function.Injective (vecESquare (w₀ := w₀) (n := n)) :=
  Function.LeftInverse.injective vecLSquare_vecESquare
theorem vecESquare_surjective {w₀ n : ℕ} [Fact (2 ≤ w₀)] :
    Function.Surjective (vecESquare (w₀ := w₀) (n := n)) :=
  Function.RightInverse.surjective vecESquare_vecLSquare
theorem vecESquare_pairMulQ {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a b : ZSquare w₀ n × ZSquareNZ w₀ n) :
    vecESquare (pairMulQ a b) = pairMulQ (vecESquare a) (vecESquare b) := by ext <;> simp

/-- Equation `eq:thomas`: pair multiplication at level `n + 1` conjugates via `\vec{E}_\square`
and `\vec{L}_\square`. -/
theorem pairMulQ_eq_vecESquare_vecLSquare {w₀ n : ℕ} [Fact (2 ≤ w₀)]
    (a b : ZSquare w₀ (n + 1) × ZSquareNZ w₀ (n + 1)) :
    pairMulQ a b = vecESquare (pairMulQ (vecLSquare a) (vecLSquare b)) := by ext <;> simp

/-- Pair addition `\oplus'_n` on `ZSquare w₀ n × ZSquareNZ w₀ n`. -/
def pairAddQ {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a b : ZSquare w₀ n × ZSquareNZ w₀ n) :
    ZSquare w₀ n × ZSquareNZ w₀ n :=
  (a.1 * b.2.1 + a.2.1 * b.1, ⟨a.2.1 * b.2.1, mul_ne_zero a.2.2 b.2.2⟩)

theorem pairAddQ_def {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a b : ZSquare w₀ n × ZSquareNZ w₀ n) :
    pairAddQ a b = (a.1 * b.2.1 + a.2.1 * b.1, ⟨a.2.1 * b.2.1, mul_ne_zero a.2.2 b.2.2⟩) := by
  rfl
@[simp] theorem pairAddQ_fst {w₀ n : ℕ} [Fact (2 ≤ w₀)]
    (a b : ZSquare w₀ n × ZSquareNZ w₀ n) :
    (pairAddQ a b).1 = a.1 * b.2.1 + a.2.1 * b.1 := by rfl
@[simp] theorem pairAddQ_snd_val {w₀ n : ℕ} [Fact (2 ≤ w₀)]
    (a b : ZSquare w₀ n × ZSquareNZ w₀ n) : (pairAddQ a b).2.1 = a.2.1 * b.2.1 := by rfl
theorem vecESquare_pairAddQ {w₀ n : ℕ} [Fact (2 ≤ w₀)] (a b : ZSquare w₀ n × ZSquareNZ w₀ n) :
    vecESquare (pairAddQ a b) = pairAddQ (vecESquare a) (vecESquare b) := by ext <;> simp

section PairMonoidLaws

variable {w₀ n : ℕ} [Fact (2 ≤ w₀)]

theorem pairMulQ_one_mul (a : ZSquare w₀ n × ZSquareNZ w₀ n) :
    pairMulQ (1, ⟨1, one_ne_zero⟩) a = a := by ext <;> simp
theorem pairMulQ_mul_one (a : ZSquare w₀ n × ZSquareNZ w₀ n) :
    pairMulQ a (1, ⟨1, one_ne_zero⟩) = a := by ext <;> simp
theorem pairMulQ_mul_comm (a b : ZSquare w₀ n × ZSquareNZ w₀ n) :
    pairMulQ a b = pairMulQ b a := by ext <;> simp [mul_comm]
theorem pairMulQ_mul_assoc (a b c : ZSquare w₀ n × ZSquareNZ w₀ n) :
    pairMulQ (pairMulQ a b) c = pairMulQ a (pairMulQ b c) := by ext <;> simp [mul_assoc]
theorem pairAddQ_zero_add (a : ZSquare w₀ n × ZSquareNZ w₀ n) :
    pairAddQ (0, ⟨1, one_ne_zero⟩) a = a := by ext <;> simp
theorem pairAddQ_add_zero (a : ZSquare w₀ n × ZSquareNZ w₀ n) :
    pairAddQ a (0, ⟨1, one_ne_zero⟩) = a := by ext <;> simp
theorem pairAddQ_add_comm (a b : ZSquare w₀ n × ZSquareNZ w₀ n) :
    pairAddQ a b = pairAddQ b a := by ext <;> simp [mul_comm, add_comm]
theorem pairAddQ_add_assoc (a b c : ZSquare w₀ n × ZSquareNZ w₀ n) :
    pairAddQ (pairAddQ a b) c = pairAddQ a (pairAddQ b c) := by
  ext <;> simp only [pairAddQ_fst, pairAddQ_snd_val] <;> ring

end PairMonoidLaws

/-- Proposition `prop:river`: `(ZSquare w₀ n × ZSquareNZ w₀ n, pairMulQ)` is a commutative
monoid. -/
@[instance_reducible]
def prop_river (w₀ n : ℕ) [Fact (2 ≤ w₀)] : CommMonoid (ZSquare w₀ n × ZSquareNZ w₀ n) where
  mul := pairMulQ
  mul_assoc := pairMulQ_mul_assoc
  one := (1, ⟨1, one_ne_zero⟩)
  one_mul := pairMulQ_one_mul
  mul_one := pairMulQ_mul_one
  mul_comm := pairMulQ_mul_comm
  npow :=
    let : One (ZSquare w₀ n × ZSquareNZ w₀ n) := ⟨(1, ⟨1, one_ne_zero⟩)⟩
    let : Mul (ZSquare w₀ n × ZSquareNZ w₀ n) := ⟨pairMulQ⟩
    npowRec

/-- Proposition `prop:boca`: `(ZSquare w₀ n × ZSquareNZ w₀ n, pairAddQ)` is a commutative
monoid. -/
@[instance_reducible]
def prop_boca (w₀ n : ℕ) [Fact (2 ≤ w₀)] : CommMonoid (ZSquare w₀ n × ZSquareNZ w₀ n) where
  mul := pairAddQ
  mul_assoc := pairAddQ_add_assoc
  one := (0, ⟨1, one_ne_zero⟩)
  one_mul := pairAddQ_zero_add
  mul_one := pairAddQ_add_zero
  mul_comm := pairAddQ_add_comm
  npow :=
    let : One (ZSquare w₀ n × ZSquareNZ w₀ n) := ⟨(0, ⟨1, one_ne_zero⟩)⟩
    let : Mul (ZSquare w₀ n × ZSquareNZ w₀ n) := ⟨pairAddQ⟩
    npowRec

end PairOperationsQ

section CrossRelation

/-- Cross-relation `\stackrel{n}{\boxtimes}` (`eq:jorge`, `prop:gomez`) on
`ZSquare w₀ n × ZSquareNZ w₀ n` given by `(x, y) ≈ (u, v) ↔ x * v = u * y`. -/
def qSetoid (w₀ n : ℕ) [Fact (2 ≤ w₀)] : Setoid (ZSquare w₀ n × ZSquareNZ w₀ n) where
  r a b := a.1 * b.2.1 = b.1 * a.2.1
  iseqv :=
    { refl := fun _ ↦ rfl
      symm := fun h ↦ h.symm
      trans := fun {a b c} h₁ h₂ ↦ by
        have hmul : (a.1 * c.2.1 - c.1 * a.2.1) * b.2.1 = 0 := by
          calc (a.1 * c.2.1 - c.1 * a.2.1) * b.2.1
              = (a.1 * b.2.1) * c.2.1 - a.2.1 * (c.1 * b.2.1) := by ring
            _ = (b.1 * a.2.1) * c.2.1 - a.2.1 * (b.1 * c.2.1) := by rw [h₁, ← h₂]
            _ = 0 := by ring
        exact (mul_eq_zero.mp hmul).elim sub_eq_zero.mp (fun hb ↦ absurd hb b.2.2) }

section CrossRelationLemmas

variable {w₀ n : ℕ} [Fact (2 ≤ w₀)]

@[simp] theorem qSetoid_apply (a b : ZSquare w₀ n × ZSquareNZ w₀ n) :
    qSetoid w₀ n a b ↔ a.1 * b.2.1 = b.1 * a.2.1 := by rfl

/-- Compatibility of `pairAddQ` with `qSetoid w₀ n` (`prop:gomez`). -/
theorem qRel_pairAddQ {a₁ a₂ b₁ b₂ : ZSquare w₀ n × ZSquareNZ w₀ n}
    (ha : qSetoid w₀ n a₁ a₂) (hb : qSetoid w₀ n b₁ b₂) :
    qSetoid w₀ n (pairAddQ a₁ b₁) (pairAddQ a₂ b₂) := by
  rw [qSetoid_apply] at ha hb ⊢
  simp only [pairAddQ_fst, pairAddQ_snd_val]
  calc (a₁.1 * b₁.2.1 + a₁.2.1 * b₁.1) * (a₂.2.1 * b₂.2.1)
      = (a₁.1 * a₂.2.1) * (b₁.2.1 * b₂.2.1) + (a₁.2.1 * a₂.2.1) * (b₁.1 * b₂.2.1) := by ring
    _ = (a₂.1 * a₁.2.1) * (b₁.2.1 * b₂.2.1) +
        (a₁.2.1 * a₂.2.1) * (b₂.1 * b₁.2.1) := by rw [ha, hb]
    _ = (a₂.1 * b₂.2.1 + a₂.2.1 * b₂.1) * (a₁.2.1 * b₁.2.1) := by ring

/-- Compatibility of `pairMulQ` with `qSetoid w₀ n` (`prop:gomez`). -/
theorem qRel_pairMulQ {a₁ a₂ b₁ b₂ : ZSquare w₀ n × ZSquareNZ w₀ n}
    (ha : qSetoid w₀ n a₁ a₂) (hb : qSetoid w₀ n b₁ b₂) :
    qSetoid w₀ n (pairMulQ a₁ b₁) (pairMulQ a₂ b₂) := by
  rw [qSetoid_apply] at ha hb ⊢
  simp only [pairMulQ_fst, pairMulQ_snd_val]
  calc (a₁.1 * b₁.1) * (a₂.2.1 * b₂.2.1) = (a₁.1 * a₂.2.1) * (b₁.1 * b₂.2.1) := by ring
    _ = (a₂.1 * a₁.2.1) * (b₂.1 * b₁.2.1) := by rw [ha, hb]
    _ = (a₂.1 * b₂.1) * (a₁.2.1 * b₁.2.1) := by ring

/-- Remark (`7-fields.tex`): negation on the left preserves `qSetoid w₀ n`. -/
theorem qRel_neg_left {x u : ZSquare w₀ n} {y v : ZSquareNZ w₀ n}
    (h : qSetoid w₀ n (x, y) (u, v)) : qSetoid w₀ n (-x, y) (-u, v) := by
  rw [qSetoid_apply] at h ⊢; dsimp only; rw [neg_mul, neg_mul, h]

/-- Remark (`7-fields.tex`): swapping nonzero components preserves `qSetoid w₀ n`. -/
theorem qRel_swap {x u : ZSquare w₀ n} {y v : ZSquareNZ w₀ n}
    (hx : x ≠ 0) (hu : u ≠ 0) (h : qSetoid w₀ n (x, y) (u, v)) :
    qSetoid w₀ n (y.1, ⟨x, hx⟩) (v.1, ⟨u, hu⟩) := by
  rw [qSetoid_apply] at h ⊢; dsimp only at h ⊢; rw [mul_comm y.1 u, mul_comm v.1 x, h]

end CrossRelationLemmas

end CrossRelation

section QBoxField

/-- Level-`n` rational field `\mathbb{Q}_{n,\boxtimes}` constructed as
`(ZSquare w₀ n × ZSquareNZ w₀ n) / qSetoid w₀ n`. -/
def QBox (w₀ n : ℕ) [Fact (2 ≤ w₀)] : Type := Quotient (qSetoid w₀ n)

/-- Quotient constructor `[\![(x, y)]\!]_{n,\boxtimes}` in `QBox w₀ n`. -/
def mkQ {w₀ n : ℕ} [Fact (2 ≤ w₀)] (x : ZSquare w₀ n) (y : ZSquareNZ w₀ n) : QBox w₀ n :=
  Quotient.mk (qSetoid w₀ n) (x, y)

section QBoxFieldBody

variable {w₀ n : ℕ} [Fact (2 ≤ w₀)]

/-- Unary lift from `ZSquare w₀ n × ZSquareNZ w₀ n` modulo `qSetoid w₀ n`. -/
def QBox.lift {α : Sort*} (f : ZSquare w₀ n × ZSquareNZ w₀ n → α)
    (hf : ∀ a b, qSetoid w₀ n a b → f a = f b) : QBox w₀ n → α := Quotient.lift f hf
@[simp] theorem QBox.lift_mkQ {α : Sort*} (f : ZSquare w₀ n × ZSquareNZ w₀ n → α)
    (hf : ∀ a b, qSetoid w₀ n a b → f a = f b) (x : ZSquare w₀ n) (y : ZSquareNZ w₀ n) :
    QBox.lift f hf (mkQ x y) = f (x, y) := by rfl

/-- Binary lift from pairs modulo `qSetoid w₀ n`. -/
def QBox.lift₂ {α : Sort*}
    (f : ZSquare w₀ n × ZSquareNZ w₀ n → ZSquare w₀ n × ZSquareNZ w₀ n → α)
    (hf : ∀ a₁ b₁ a₂ b₂, qSetoid w₀ n a₁ a₂ → qSetoid w₀ n b₁ b₂ → f a₁ b₁ = f a₂ b₂) :
    QBox w₀ n → QBox w₀ n → α := Quotient.lift₂ f hf
@[simp] theorem QBox.lift₂_mkQ {α : Sort*}
    (f : ZSquare w₀ n × ZSquareNZ w₀ n → ZSquare w₀ n × ZSquareNZ w₀ n → α)
    (hf : ∀ a₁ b₁ a₂ b₂, qSetoid w₀ n a₁ a₂ → qSetoid w₀ n b₁ b₂ → f a₁ b₁ = f a₂ b₂)
    (x u : ZSquare w₀ n) (y v : ZSquareNZ w₀ n) :
    QBox.lift₂ f hf (mkQ x y) (mkQ u v) = f (x, y) (u, v) := by rfl

/-- Unary quotient map on `QBox w₀ n`. -/
def QBox.map (f : ZSquare w₀ n × ZSquareNZ w₀ n → ZSquare w₀ n × ZSquareNZ w₀ n)
    (hf : ∀ a b, qSetoid w₀ n a b → qSetoid w₀ n (f a) (f b)) : QBox w₀ n → QBox w₀ n :=
  Quotient.map f hf

/-- Binary quotient map on `QBox w₀ n`. -/
def QBox.map₂
    (f : ZSquare w₀ n × ZSquareNZ w₀ n → ZSquare w₀ n × ZSquareNZ w₀ n →
      ZSquare w₀ n × ZSquareNZ w₀ n)
    (hf : ∀ a₁ a₂, qSetoid w₀ n a₁ a₂ → ∀ b₁ b₂, qSetoid w₀ n b₁ b₂ →
      qSetoid w₀ n (f a₁ b₁) (f a₂ b₂)) : QBox w₀ n → QBox w₀ n → QBox w₀ n :=
  Quotient.map₂ f fun _ _ ha _ _ hb ↦ hf _ _ ha _ _ hb

/-- Induction principle on `QBox w₀ n` using representative pairs `(x, y)`. -/
@[elab_as_elim] theorem QBox.induction_on {C : QBox w₀ n → Prop} (q : QBox w₀ n)
    (h : ∀ (x : ZSquare w₀ n) (y : ZSquareNZ w₀ n), C (mkQ x y)) : C q :=
  Quotient.inductionOn q (fun p ↦ h p.1 p.2)
/-- Binary induction principle on `QBox w₀ n`. -/
@[elab_as_elim] theorem QBox.induction_on₂ {C : QBox w₀ n → QBox w₀ n → Prop} (p q : QBox w₀ n)
    (h : ∀ (x u : ZSquare w₀ n) (y v : ZSquareNZ w₀ n), C (mkQ x y) (mkQ u v)) : C p q :=
  Quotient.inductionOn₂ p q (fun a b ↦ h a.1 b.1 a.2 b.2)
/-- Ternary induction principle on `QBox w₀ n`. -/
@[elab_as_elim] theorem QBox.induction_on₃ {C : QBox w₀ n → QBox w₀ n → QBox w₀ n → Prop}
    (p q r : QBox w₀ n) (h : ∀ (x u s : ZSquare w₀ n) (y v t : ZSquareNZ w₀ n),
      C (mkQ x y) (mkQ u v) (mkQ s t)) : C p q r :=
  QBox.induction_on p fun x y ↦ QBox.induction_on₂ q r fun u s v t ↦ h x u s y v t

@[simp] theorem mkQ_eq_iff (x : ZSquare w₀ n) (y : ZSquareNZ w₀ n)
    (u : ZSquare w₀ n) (v : ZSquareNZ w₀ n) : mkQ x y = mkQ u v ↔ x * v.1 = u * y.1 := Quotient.eq

/-- Additive inversion `invAddQ` sending `mkQ x y` to `mkQ (-x) y`. -/
def invAddQ : QBox w₀ n → QBox w₀ n :=
  QBox.map (fun a ↦ (-a.1, a.2)) fun _ _ h ↦ qRel_neg_left h

@[simp] theorem invAddQ_mkQ (x : ZSquare w₀ n) (y : ZSquareNZ w₀ n) :
    invAddQ (mkQ x y) = mkQ (-x) y := by rfl
theorem invAddQ_mkQ_right (x : ZSquare w₀ n) (y : ZSquareNZ w₀ n) :
    invAddQ (mkQ x y) = mkQ x ⟨-y.1, neg_ne_zero.mpr y.2⟩ := by
  rw [invAddQ_mkQ, mkQ_eq_iff]; dsimp only; ring

private noncomputable def qInvRaw (a : ZSquare w₀ n × ZSquareNZ w₀ n) : QBox w₀ n := by
  classical exact if h : a.1 = 0 then mkQ 0 ⟨1, one_ne_zero⟩ else mkQ a.2.1 ⟨a.1, h⟩

private theorem qInvRaw_eq_of_rel (a b : ZSquare w₀ n × ZSquareNZ w₀ n)
    (hab : qSetoid w₀ n a b) : qInvRaw a = qInvRaw b := by
  classical
  rw [qSetoid_apply] at hab
  have hzero : a.1 = 0 ↔ b.1 = 0 := ⟨
    fun ha ↦ (mul_eq_zero.mp (by simpa [ha] using hab.symm)).resolve_right a.2.2,
    fun hb ↦ (mul_eq_zero.mp (by simpa [hb] using hab)).resolve_right b.2.2⟩
  by_cases ha : a.1 = 0
  · simp [qInvRaw, ha, hzero.mp ha]
  · have hb : b.1 ≠ 0 := fun h ↦ ha (hzero.mpr h)
    simp only [qInvRaw, ha, ↓reduceDIte, hb]; exact Quotient.sound (qRel_swap ha hb hab)

/-- Multiplicative inversion `invMulQ` on `QBox w₀ n` (`mkQ x y ↦ mkQ y x` for `x ≠ 0`,
and `0 ↦ 0`). -/
noncomputable def invMulQ : QBox w₀ n → QBox w₀ n := QBox.lift qInvRaw qInvRaw_eq_of_rel

theorem invMulQ_zero_mkQ (y : ZSquareNZ w₀ n) :
    invMulQ (mkQ (0 : ZSquare w₀ n) y) = mkQ 0 ⟨1, one_ne_zero⟩ := by
  classical change qInvRaw (0, y) = _; simp [qInvRaw]
theorem invMulQ_mkQ_of_ne_zero {x : ZSquare w₀ n} (hx : x ≠ 0) (y : ZSquareNZ w₀ n) :
    invMulQ (mkQ x y) = mkQ y.1 ⟨x, hx⟩ := by
  classical change qInvRaw (x, y) = _; simp [qInvRaw, hx]

private theorem qSound {a b : ZSquare w₀ n × ZSquareNZ w₀ n} (h : a.1 * b.2.1 = b.1 * a.2.1) :
    Quotient.mk (qSetoid w₀ n) a = Quotient.mk (qSetoid w₀ n) b := Quotient.sound h

/-- Commutative ring structure on `\mathbb{Q}_{n,\boxtimes}`. -/
instance instCommRingQBox : CommRing (QBox w₀ n) where
  add := QBox.map₂ pairAddQ fun _ _ ha _ _ hb ↦ qRel_pairAddQ ha hb
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c fun _ _ _ ↦
      congrArg (Quotient.mk _) (pairAddQ_add_assoc _ _ _)
  zero := mkQ 0 ⟨1, one_ne_zero⟩
  zero_add a := by
    refine Quotient.inductionOn a fun _ ↦ congrArg (Quotient.mk _) (pairAddQ_zero_add _)
  add_zero a := by
    refine Quotient.inductionOn a fun _ ↦ congrArg (Quotient.mk _) (pairAddQ_add_zero _)
  nsmul :=
    let : Zero (QBox w₀ n) := ⟨mkQ 0 ⟨1, one_ne_zero⟩⟩
    let : Add (QBox w₀ n) := ⟨QBox.map₂ pairAddQ fun _ _ ha _ _ hb ↦ qRel_pairAddQ ha hb⟩
    nsmulRec
  add_comm a b := by
    refine Quotient.inductionOn₂ a b fun _ _ ↦ congrArg (Quotient.mk _) (pairAddQ_add_comm _ _)
  neg := invAddQ
  sub a b := QBox.map₂ pairAddQ (fun _ _ ha _ _ hb ↦ qRel_pairAddQ ha hb) a (invAddQ b)
  sub_eq_add_neg _ _ := by rfl
  zsmul :=
    let : Zero (QBox w₀ n) := ⟨mkQ 0 ⟨1, one_ne_zero⟩⟩
    let : Add (QBox w₀ n) := ⟨QBox.map₂ pairAddQ fun _ _ ha _ _ hb ↦ qRel_pairAddQ ha hb⟩
    let : Neg (QBox w₀ n) := ⟨invAddQ⟩
    zsmulRec
  neg_add_cancel a := by
    refine Quotient.inductionOn a fun _ ↦ qSound ?_
    simp only [pairAddQ_fst, pairAddQ_snd_val]; ring
  mul := QBox.map₂ pairMulQ fun _ _ ha _ _ hb ↦ qRel_pairMulQ ha hb
  one := mkQ 1 ⟨1, one_ne_zero⟩
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c fun _ _ _ ↦
      congrArg (Quotient.mk _) (pairMulQ_mul_assoc _ _ _)
  one_mul a := by
    refine Quotient.inductionOn a fun _ ↦ congrArg (Quotient.mk _) (pairMulQ_one_mul _)
  mul_one a := by
    refine Quotient.inductionOn a fun _ ↦ congrArg (Quotient.mk _) (pairMulQ_mul_one _)
  npow :=
    let : One (QBox w₀ n) := ⟨mkQ 1 ⟨1, one_ne_zero⟩⟩
    let : Mul (QBox w₀ n) := ⟨QBox.map₂ pairMulQ fun _ _ ha _ _ hb ↦ qRel_pairMulQ ha hb⟩
    npowRec
  mul_comm a b := by
    refine Quotient.inductionOn₂ a b fun _ _ ↦ congrArg (Quotient.mk _) (pairMulQ_mul_comm _ _)
  zero_mul a := by
    refine Quotient.inductionOn a fun _ ↦ qSound ?_
    simp only [pairMulQ_fst, pairMulQ_snd_val]; ring
  mul_zero a := by
    refine Quotient.inductionOn a fun _ ↦ qSound ?_
    simp only [pairMulQ_fst, pairMulQ_snd_val]; ring
  left_distrib a b c := by
    refine Quotient.inductionOn₃ a b c fun _ _ _ ↦ qSound ?_
    simp only [pairMulQ_fst, pairMulQ_snd_val, pairAddQ_fst, pairAddQ_snd_val]; ring
  right_distrib a b c := by
    refine Quotient.inductionOn₃ a b c fun _ _ _ ↦ qSound ?_
    simp only [pairMulQ_fst, pairMulQ_snd_val, pairAddQ_fst, pairAddQ_snd_val]; ring

@[simp] theorem mkQ_zero_left (y : ZSquareNZ w₀ n) : mkQ (0 : ZSquare w₀ n) y = 0 := by
  change mkQ 0 y = mkQ 0 ⟨1, one_ne_zero⟩; rw [mkQ_eq_iff]; simp
theorem mkQ_zero : mkQ (0 : ZSquare w₀ n) ⟨1, one_ne_zero⟩ = 0 := by rfl
@[simp] theorem mkQ_self (y : ZSquareNZ w₀ n) : mkQ y.1 y = 1 := by
  change mkQ y.1 y = mkQ 1 ⟨1, one_ne_zero⟩; rw [mkQ_eq_iff]; simp
theorem mkQ_one : mkQ (1 : ZSquare w₀ n) ⟨1, one_ne_zero⟩ = 1 := by rfl
@[simp] theorem mkQ_add (x u : ZSquare w₀ n) (y v : ZSquareNZ w₀ n) :
    mkQ x y + mkQ u v = mkQ (x * v.1 + y.1 * u) ⟨y.1 * v.1, mul_ne_zero y.2 v.2⟩ := by rfl
theorem invAddQ_eq_neg (q : QBox w₀ n) : invAddQ q = -q := by rfl
@[simp] theorem mkQ_neg (x : ZSquare w₀ n) (y : ZSquareNZ w₀ n) : -mkQ x y = mkQ (-x) y := by rfl
@[simp] theorem mkQ_mul (x u : ZSquare w₀ n) (y v : ZSquareNZ w₀ n) :
    mkQ x y * mkQ u v = mkQ (x * u) ⟨y.1 * v.1, mul_ne_zero y.2 v.2⟩ := by rfl
@[simp] theorem mkQ_eq_zero_iff (x : ZSquare w₀ n) (y : ZSquareNZ w₀ n) :
    mkQ x y = 0 ↔ x = 0 := by
  change mkQ x y = mkQ 0 ⟨1, one_ne_zero⟩ ↔ x = 0; rw [mkQ_eq_iff]; simp

instance instNontrivialQBox : Nontrivial (QBox w₀ n) := by
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  rw [← mkQ_zero, ← mkQ_one, mkQ_eq_iff] at h
  simp only [zero_mul, one_mul] at h; exact zero_ne_one h

/-- Theorem (`7-fields.tex` L183–224): `\mathbb{Q}_{n,\boxtimes}` is a commutative field. -/
noncomputable instance instFieldQBox : Field (QBox w₀ n) where
  inv := invMulQ
  inv_zero := invMulQ_zero_mkQ ⟨1, one_ne_zero⟩
  mul_inv_cancel a ha := by
    induction a using QBox.induction_on with
    | _ x y =>
      have hx : x ≠ 0 := fun h ↦ ha (by rw [h, mkQ_zero_left])
      rw [invMulQ_mkQ_of_ne_zero hx y, mkQ_mul]
      change mkQ (x * y.1) ⟨y.1 * x, mul_ne_zero y.2 hx⟩ = 1
      rw [← mkQ_one, mkQ_eq_iff]; dsimp only; ring
  nnqsmul := _
  qsmul := _

theorem invMulQ_eq_inv (q : QBox w₀ n) : invMulQ q = q⁻¹ := by rfl
@[simp] theorem mkQ_inv_of_ne_zero {x : ZSquare w₀ n} (hx : x ≠ 0) (y : ZSquareNZ w₀ n) :
    (mkQ x y)⁻¹ = mkQ y.1 ⟨x, hx⟩ := invMulQ_mkQ_of_ne_zero hx y

end QBoxFieldBody

/-- Nonzero elements `\mathbb{Q}_{n,\boxtimes}^* = \mathbb{Q}_{n,\boxtimes} \setminus \{0\}`. -/
abbrev QBoxNZ (w₀ n : ℕ) [Fact (2 ≤ w₀)] : Type := {q : QBox w₀ n // q ≠ 0}

/-- Involution `T_{0,\boxtimes} : \mathbb{Q}_{0,\boxtimes} \to \mathbb{Q}_{0,\boxtimes}`
(`def:kaliman`). -/
def kalimanTZero (w₀ : ℕ) [Fact (2 ≤ w₀)] : QBox w₀ 0 → QBox w₀ 0 := invAddQ

@[simp] theorem kalimanTZero_apply (w₀ : ℕ) [Fact (2 ≤ w₀)] (q : QBox w₀ 0) :
    kalimanTZero w₀ q = -q := by rfl
theorem kalimanTZero_mkQ (w₀ : ℕ) [Fact (2 ≤ w₀)] (x : ZSquare w₀ 0) (y : ZSquareNZ w₀ 0) :
    kalimanTZero w₀ (mkQ x y) = mkQ (-x) y := by rfl
theorem kalimanTZero_invol (w₀ : ℕ) [Fact (2 ≤ w₀)] (q : QBox w₀ 0) :
    kalimanTZero w₀ (kalimanTZero w₀ q) = q := neg_neg q

/-- Involution `T_{n+1,\boxtimes}` on
`\mathbb{Q}_{n,\boxtimes}^* \oplus \mathbb{Q}_{n+1,\boxtimes}` (`def:kaliman`). -/
noncomputable def kalimanT {w₀ n : ℕ} [Fact (2 ≤ w₀)] :
    QBoxNZ w₀ n ⊕ QBox w₀ (n + 1) → QBoxNZ w₀ n ⊕ QBox w₀ (n + 1)
  | Sum.inl q => Sum.inl ⟨q.1⁻¹, inv_ne_zero q.2⟩
  | Sum.inr q => Sum.inr (-q)

@[simp] theorem kalimanT_inl {w₀ n : ℕ} [Fact (2 ≤ w₀)] (q : QBoxNZ w₀ n) :
    kalimanT (Sum.inl q : QBoxNZ w₀ n ⊕ QBox w₀ (n + 1)) =
      Sum.inl ⟨q.1⁻¹, inv_ne_zero q.2⟩ := by rfl
@[simp] theorem kalimanT_inr {w₀ n : ℕ} [Fact (2 ≤ w₀)] (q : QBox w₀ (n + 1)) :
    kalimanT (Sum.inr q : QBoxNZ w₀ n ⊕ QBox w₀ (n + 1)) = Sum.inr (-q) := by rfl
theorem kalimanT_inl_mkQ {w₀ n : ℕ} [Fact (2 ≤ w₀)] {x : ZSquare w₀ n} (hx : x ≠ 0)
    (y : ZSquareNZ w₀ n) :
    kalimanT (Sum.inl ⟨mkQ x y, by simp [hx]⟩ : QBoxNZ w₀ n ⊕ QBox w₀ (n + 1)) =
      Sum.inl ⟨mkQ y.1 ⟨x, hx⟩, by simp [y.2]⟩ := by
  apply congrArg Sum.inl; ext; simp [mkQ_inv_of_ne_zero hx y]
theorem kalimanT_inr_mkQ {w₀ n : ℕ} [Fact (2 ≤ w₀)]
    (x : ZSquare w₀ (n + 1)) (y : ZSquareNZ w₀ (n + 1)) :
    kalimanT (Sum.inr (mkQ x y) : QBoxNZ w₀ n ⊕ QBox w₀ (n + 1)) = Sum.inr (mkQ (-x) y) := by
  simp
theorem kalimanT_invol {w₀ n : ℕ} [Fact (2 ≤ w₀)] (z : QBoxNZ w₀ n ⊕ QBox w₀ (n + 1)) :
    kalimanT (kalimanT z) = z := by
  cases z <;> simp

end QBoxField

section FractionRingAndRatBridges

/-- Canonical ring homomorphism `zSquareToQBox : ZSquare w₀ n →+* QBox w₀ n` sending
`x` to `mkQ x 1`. -/
def zSquareToQBox (w₀ n : ℕ) [Fact (2 ≤ w₀)] : ZSquare w₀ n →+* QBox w₀ n where
  toFun x := mkQ x ⟨1, one_ne_zero⟩
  map_one' := mkQ_one
  map_mul' x y := by simp
  map_zero' := mkQ_zero
  map_add' x y := by simp

section FractionRingLemmas
variable {w₀ n : ℕ} [Fact (2 ≤ w₀)]

@[simp] theorem zSquareToQBox_apply (x : ZSquare w₀ n) :
    zSquareToQBox w₀ n x = mkQ x ⟨1, one_ne_zero⟩ := by rfl
theorem zSquareToQBox_injective : Function.Injective (zSquareToQBox w₀ n) := by
  intro x y h; simpa [zSquareToQBox_apply, mkQ_eq_iff] using h
theorem mkQ_eq_div_zSquareToQBox (x : ZSquare w₀ n) (y : ZSquareNZ w₀ n) :
    mkQ x y = zSquareToQBox w₀ n x / zSquareToQBox w₀ n y.1 := by
  rw [div_eq_mul_inv, zSquareToQBox_apply, zSquareToQBox_apply, mkQ_inv_of_ne_zero y.2, mkQ_mul]
  change mkQ x y = mkQ (x * 1) ⟨1 * y.1, mul_ne_zero one_ne_zero y.2⟩
  rw [mkQ_eq_iff]; dsimp only; ring

noncomputable instance instAlgebraZSquareQBox : Algebra (ZSquare w₀ n) (QBox w₀ n) :=
  RingHom.toAlgebra (zSquareToQBox w₀ n)

@[simp] theorem algebraMap_zSquare_qBox (x : ZSquare w₀ n) :
    algebraMap (ZSquare w₀ n) (QBox w₀ n) x = zSquareToQBox w₀ n x := by rfl

/-- `QBox w₀ n` is the field of fractions of `ZSquare w₀ n`. -/
instance instIsFractionRingQBox : IsFractionRing (ZSquare w₀ n) (QBox w₀ n) :=
  have : FaithfulSMul (ZSquare w₀ n) (QBox w₀ n) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr zSquareToQBox_injective
  IsFractionRing.of_field (R := ZSquare w₀ n) (K := QBox w₀ n) fun q ↦ by
    induction q using QBox.induction_on with
    | _ x y => exact ⟨x, y.1, mkQ_eq_div_zSquareToQBox x y⟩

end FractionRingLemmas

/-- Canonical ring isomorphism `QBox w₀ n ≃+* FractionRing (ZSquare w₀ n)`. -/
noncomputable def qBoxRingEquivFractionRing (w₀ n : ℕ) [Fact (2 ≤ w₀)] :
    QBox w₀ n ≃+* FractionRing (ZSquare w₀ n) :=
  IsFractionRing.ringEquivOfRingEquiv (RingEquiv.refl (ZSquare w₀ n))

/-- Canonical ring isomorphism `QBox w₀ n ≃+* ℚ` lifting `zSquareRingEquivInt w₀ n`. -/
noncomputable def qBoxRingEquivRat (w₀ n : ℕ) [Fact (2 ≤ w₀)] : QBox w₀ n ≃+* ℚ :=
  IsFractionRing.ringEquivOfRingEquiv (zSquareRingEquivInt w₀ n)

section RatBridgeLemmas
variable {w₀ n : ℕ} [Fact (2 ≤ w₀)]

theorem qBoxRingEquivRat_zSquareToQBox (x : ZSquare w₀ n) :
    qBoxRingEquivRat w₀ n (zSquareToQBox w₀ n x) = (zSquareRingEquivInt w₀ n x : ℚ) := by
  change IsFractionRing.ringEquivOfRingEquiv (zSquareRingEquivInt w₀ n)
    (algebraMap (ZSquare w₀ n) (QBox w₀ n) x) = algebraMap ℤ ℚ (zSquareRingEquivInt w₀ n x)
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (zSquareRingEquivInt w₀ n) x

theorem qBoxRingEquivRat_mkQ (x : ZSquare w₀ n) (y : ZSquareNZ w₀ n) :
    qBoxRingEquivRat w₀ n (mkQ x y) =
      (zSquareRingEquivInt w₀ n x : ℚ) / (zSquareRingEquivInt w₀ n y.1 : ℚ) := by
  rw [mkQ_eq_div_zSquareToQBox, map_div₀, qBoxRingEquivRat_zSquareToQBox,
    qBoxRingEquivRat_zSquareToQBox]

end RatBridgeLemmas

end FractionRingAndRatBridges

section QBoxOrder

/-- Positive integer subcollection
`\mathbb{Z}^+_{n,\square} = \mathbb{N}_{n,\square} \setminus \{0\}`. -/
def zSquarePos (w₀ n : ℕ) [Fact (2 ≤ w₀)] : Set (ZSquare w₀ n) :=
  {y | y ∈ natSubsemiringSquare w₀ n ∧ y ≠ 0}

section QBoxOrderBody
variable {w₀ n : ℕ} [Fact (2 ≤ w₀)]

/-- Linear order on `\mathbb{Q}_{n,\boxtimes}` (`def:neverland`). -/
noncomputable instance instLinearOrderQBox : LinearOrder (QBox w₀ n) :=
  LinearOrder.lift' (qBoxRingEquivRat w₀ n) (qBoxRingEquivRat w₀ n).injective

theorem qBox_le_iff_rat (a b : QBox w₀ n) :
    a ≤ b ↔ qBoxRingEquivRat w₀ n a ≤ qBoxRingEquivRat w₀ n b := by rfl
theorem qBox_lt_iff_rat (a b : QBox w₀ n) :
    a < b ↔ qBoxRingEquivRat w₀ n a < qBoxRingEquivRat w₀ n b := by rfl
theorem qBoxRingEquivRat_strictMono : StrictMono (qBoxRingEquivRat w₀ n) :=
  fun _ _ h ↦ (qBox_lt_iff_rat _ _).mp h

/-- Strict ordered ring structure on `\mathbb{Q}_{n,\boxtimes}`. -/
instance instIsStrictOrderedRingQBox : IsStrictOrderedRing (QBox w₀ n) :=
  Function.Injective.isStrictOrderedRing (qBoxRingEquivRat w₀ n)
    (map_zero _) (map_one _) (map_add _) (map_mul _)
    (fun {a b} ↦ (qBox_le_iff_rat a b).symm) (fun {a b} ↦ (qBox_lt_iff_rat a b).symm)

@[simp] theorem mem_zSquarePos_iff (y : ZSquare w₀ n) :
    y ∈ zSquarePos w₀ n ↔ y ∈ natSubsemiringSquare w₀ n ∧ y ≠ 0 := by rfl

theorem mem_zSquarePos_iff_pos (y : ZSquare w₀ n) : y ∈ zSquarePos w₀ n ↔ 0 < y := by
  constructor
  · rintro ⟨hy, hk⟩
    rcases (mem_natSubsemiringSquare _).mp hy with ⟨k, rfl⟩
    rw [← mkZ_zero, mkZ_lt_iff, zero_add, zero_add]
    have hle : (0 : NatLevel w₀ n) ≤ k := by
      rw [← toNatLevel_ofNatLevel Fact.out n k, ← toNatLevel_zero, toNatLevel_le_iff]
      exact Nat.zero_le _
    exact lt_of_le_of_ne hle fun h0 ↦ hk (by rw [← h0, mkZ_zero])
  · intro hy
    induction y using ZSquare.induction_on with
    | _ u v =>
      rw [← mkZ_zero, mkZ_lt_iff, zero_add, zero_add] at hy
      have hu := (ofNatLevel_lt_iff v u).mpr hy
      let d : NatLevel w₀ n := toNatLevel w₀ n (ofNatLevel w₀ n u - ofNatLevel w₀ n v)
      have hvd : v + d = u := by
        apply ofNatLevel_injective; rw [ofNatLevel_add, ofNatLevel_toNatLevel Fact.out]; omega
      have huv : mkZ u v = mkZ d 0 := by rw [mkZ_eq_iff, add_zero, hvd]
      refine ⟨(mem_natSubsemiringSquare _).mpr ⟨d, huv.symm⟩, fun h0 ↦ ?_⟩
      rw [huv, ← mkZ_zero, mkZ_eq_iff, add_zero, zero_add] at h0
      have hd : ofNatLevel w₀ n d = ofNatLevel w₀ n u - ofNatLevel w₀ n v :=
        ofNatLevel_toNatLevel Fact.out _ _
      rw [h0, ofNatLevel_zero] at hd; omega

/-- Remark (`7-fields.tex` L225–227): every element of `QBox w₀ n` has a representative with
positive denominator in `\mathbb{Z}^+_{n,\square}`. -/
theorem qBox_exists_pos_den (q : QBox w₀ n) :
    ∃ (x : ZSquare w₀ n) (y : ZSquareNZ w₀ n),
      0 < y.1 ∧ y.1 ∈ zSquarePos w₀ n ∧ q = mkQ x y := by
  induction q using QBox.induction_on with
  | _ u v =>
    rcases lt_or_gt_of_ne v.2 with hv | hv
    · refine ⟨-u, ⟨-v.1, neg_ne_zero.mpr v.2⟩, neg_pos.mpr hv,
        (mem_zSquarePos_iff_pos _).mpr (neg_pos.mpr hv), ?_⟩
      rw [mkQ_eq_iff]; dsimp only; ring
    · exact ⟨u, v, hv, (mem_zSquarePos_iff_pos _).mpr hv, rfl⟩

/-- Definition `def:neverland`: ordering on positive-denominator representatives in
`QBox w₀ n`. -/
theorem mkQ_lt_iff_of_pos {x u : ZSquare w₀ n} {y v : ZSquareNZ w₀ n}
    (hy : 0 < y.1) (hv : 0 < v.1) : mkQ x y < mkQ u v ↔ x * v.1 < y.1 * u := by
  rw [qBox_lt_iff_rat, qBoxRingEquivRat_mkQ, qBoxRingEquivRat_mkQ]
  have hy_int : (0 : ℤ) < zSquareRingEquivInt w₀ n y.1 := by
    simpa only [map_zero] using (zSquare_lt_iff_int 0 y.1).mp hy
  have hv_int : (0 : ℤ) < zSquareRingEquivInt w₀ n v.1 := by
    simpa only [map_zero] using (zSquare_lt_iff_int 0 v.1).mp hv
  rw [div_lt_div_iff₀ (Int.cast_pos.mpr hy_int) (Int.cast_pos.mpr hv_int),
    zSquare_lt_iff_int, map_mul, map_mul, mul_comm (zSquareRingEquivInt w₀ n y.1) _]
  exact_mod_cast Iff.rfl

theorem mkQ_le_iff_of_pos {x u : ZSquare w₀ n} {y v : ZSquareNZ w₀ n}
    (hy : 0 < y.1) (hv : 0 < v.1) : mkQ x y ≤ mkQ u v ↔ x * v.1 ≤ y.1 * u := by
  simp only [le_iff_lt_or_eq, mkQ_lt_iff_of_pos hy hv, mkQ_eq_iff, mul_comm y.1 u]
theorem zSquareToQBox_lt_iff (x y : ZSquare w₀ n) :
    zSquareToQBox w₀ n x < zSquareToQBox w₀ n y ↔ x < y := by
  rw [zSquareToQBox_apply, zSquareToQBox_apply, mkQ_lt_iff_of_pos zero_lt_one zero_lt_one,
    mul_one, one_mul]
theorem zSquareToQBox_le_iff (x y : ZSquare w₀ n) :
    zSquareToQBox w₀ n x ≤ zSquareToQBox w₀ n y ↔ x ≤ y := by
  rw [zSquareToQBox_apply, zSquareToQBox_apply, mkQ_le_iff_of_pos zero_lt_one zero_lt_one,
    mul_one, one_mul]
theorem zSquareToQBox_strictMono : StrictMono (zSquareToQBox w₀ n) :=
  fun _ _ h ↦ (zSquareToQBox_lt_iff _ _).mpr h

end QBoxOrderBody

end QBoxOrder

section QBoxLevelShiftAndSubstructures

section StepMaps
variable {w₀ n : ℕ} [Fact (2 ≤ w₀)]

/-- Proposition `prop:odesa`: `\vec{E}_\square` preserves and reflects
`\stackrel{n}{\boxtimes}`. -/
theorem prop_odesa (a b : ZSquare w₀ n × ZSquareNZ w₀ n) :
    qSetoid w₀ n a b ↔ qSetoid w₀ (n + 1) (vecESquare a) (vecESquare b) := by
  simp only [qSetoid_apply, vecESquare_fst, vecESquare_snd, stepESquareNZ_val, ← stepESquare_mul]
  exact ⟨fun h ↦ congrArg stepESquare h, fun h ↦ stepESquare_injective h⟩

/-- Level-raising field isomorphism `E_\boxtimes : QBox w₀ n → QBox w₀ (n + 1)` (`def:trump`). -/
def stepEBox : QBox w₀ n → QBox w₀ (n + 1) :=
  Quotient.map vecESquare fun _ _ h ↦ (prop_odesa _ _).mp h

/-- Level-lowering field isomorphism `L_\boxtimes : QBox w₀ (n + 1) → QBox w₀ n` (`def:trump`). -/
def stepLBox : QBox w₀ (n + 1) → QBox w₀ n :=
  Quotient.map vecLSquare fun a b h ↦ by
    change qSetoid w₀ n (vecLSquare a) (vecLSquare b)
    rw [prop_odesa, vecESquare_vecLSquare, vecESquare_vecLSquare]; exact h

@[simp] theorem stepEBox_mkQ (x : ZSquare w₀ n) (y : ZSquareNZ w₀ n) :
    stepEBox (mkQ x y) = mkQ (stepESquare x) (stepESquareNZ y) := by rfl
@[simp] theorem stepLBox_mkQ (x : ZSquare w₀ (n + 1)) (y : ZSquareNZ w₀ (n + 1)) :
    stepLBox (mkQ x y) = mkQ (stepLSquare x) (stepLSquareNZ y) := by rfl
@[simp] theorem stepLBox_stepEBox (a : QBox w₀ n) : stepLBox (stepEBox a) = a := by
  induction a using QBox.induction_on with | _ x y => simp
@[simp] theorem stepEBox_stepLBox (a : QBox w₀ (n + 1)) : stepEBox (stepLBox a) = a := by
  induction a using QBox.induction_on with | _ x y => simp

theorem stepEBox_injective : Function.Injective (stepEBox (w₀ := w₀) (n := n)) :=
  Function.LeftInverse.injective stepLBox_stepEBox
theorem stepEBox_surjective : Function.Surjective (stepEBox (w₀ := w₀) (n := n)) :=
  Function.RightInverse.surjective stepEBox_stepLBox
theorem stepLBox_injective : Function.Injective (stepLBox (w₀ := w₀) (n := n)) :=
  Function.LeftInverse.injective stepEBox_stepLBox
theorem stepLBox_surjective : Function.Surjective (stepLBox (w₀ := w₀) (n := n)) :=
  Function.RightInverse.surjective stepLBox_stepEBox

@[simp] theorem stepEBox_zero : stepEBox (0 : QBox w₀ n) = 0 := by
  rw [← mkQ_zero, stepEBox_mkQ, stepESquare_zero, mkQ_zero_left]
@[simp] theorem stepEBox_one : stepEBox (1 : QBox w₀ n) = 1 := by
  rw [← mkQ_one, stepEBox_mkQ, stepESquare_one]
  change mkQ (1 : ZSquare w₀ (n + 1)) ⟨stepESquare 1, _⟩ = 1
  simp only [stepESquare_one]; exact mkQ_one
@[simp] theorem stepEBox_neg (a : QBox w₀ n) : stepEBox (-a) = -stepEBox a := by
  induction a using QBox.induction_on with | _ x y => simp
@[simp] theorem stepEBox_add (a b : QBox w₀ n) : stepEBox (a + b) = stepEBox a + stepEBox b := by
  induction a, b using QBox.induction_on₂ with
  | _ x u y v => simp only [mkQ_add, stepEBox_mkQ]; rw [mkQ_eq_iff]; simp
@[simp] theorem stepEBox_sub (a b : QBox w₀ n) : stepEBox (a - b) = stepEBox a - stepEBox b := by
  rw [sub_eq_add_neg, stepEBox_add, stepEBox_neg, ← sub_eq_add_neg]
@[simp] theorem stepEBox_mul (a b : QBox w₀ n) : stepEBox (a * b) = stepEBox a * stepEBox b := by
  induction a, b using QBox.induction_on₂ with
  | _ x u y v => simp only [mkQ_mul, stepEBox_mkQ]; rw [mkQ_eq_iff]; simp
@[simp] theorem stepEBox_inv (a : QBox w₀ n) : stepEBox a⁻¹ = (stepEBox a)⁻¹ := by
  induction a using QBox.induction_on with
  | _ x y =>
    by_cases hx : x = 0
    · subst hx; simp [inv_zero]
    · have hEx : stepESquare x ≠ 0 :=
        fun h ↦ hx (stepESquare_injective (h.trans stepESquare_zero.symm))
      rw [mkQ_inv_of_ne_zero hx y, stepEBox_mkQ, stepEBox_mkQ, mkQ_inv_of_ne_zero hEx, mkQ_eq_iff]
      simp
@[simp] theorem stepEBox_div (a b : QBox w₀ n) : stepEBox (a / b) = stepEBox a / stepEBox b := by
  rw [div_eq_mul_inv, stepEBox_mul, stepEBox_inv, ← div_eq_mul_inv]

end StepMaps

/-- Level-shift ring isomorphism `stepEBoxRingEquiv : QBox w₀ n ≃+* QBox w₀ (n + 1)`. -/
def stepEBoxRingEquiv (w₀ n : ℕ) [Fact (2 ≤ w₀)] : QBox w₀ n ≃+* QBox w₀ (n + 1) where
  toFun := stepEBox
  invFun := stepLBox
  left_inv := stepLBox_stepEBox
  right_inv := stepEBox_stepLBox
  map_mul' := stepEBox_mul
  map_add' := stepEBox_add

section StepMapProps

variable {w₀ n : ℕ} [Fact (2 ≤ w₀)]

@[simp] theorem stepEBoxRingEquiv_apply (a : QBox w₀ n) :
    stepEBoxRingEquiv w₀ n a = stepEBox a := by rfl
@[simp] theorem stepEBoxRingEquiv_symm_apply (a : QBox w₀ (n + 1)) :
    (stepEBoxRingEquiv w₀ n).symm a = stepLBox a := by rfl
@[simp] theorem stepLBox_zero : stepLBox (0 : QBox w₀ (n + 1)) = 0 :=
  (stepEBoxRingEquiv w₀ n).symm.map_zero
@[simp] theorem stepLBox_one : stepLBox (1 : QBox w₀ (n + 1)) = 1 :=
  (stepEBoxRingEquiv w₀ n).symm.map_one
@[simp] theorem stepLBox_neg (a : QBox w₀ (n + 1)) : stepLBox (-a) = -stepLBox a :=
  (stepEBoxRingEquiv w₀ n).symm.map_neg a
@[simp] theorem stepLBox_add (a b : QBox w₀ (n + 1)) :
    stepLBox (a + b) = stepLBox a + stepLBox b := (stepEBoxRingEquiv w₀ n).symm.map_add a b
@[simp] theorem stepLBox_sub (a b : QBox w₀ (n + 1)) :
    stepLBox (a - b) = stepLBox a - stepLBox b := (stepEBoxRingEquiv w₀ n).symm.map_sub a b
@[simp] theorem stepLBox_mul (a b : QBox w₀ (n + 1)) :
    stepLBox (a * b) = stepLBox a * stepLBox b := (stepEBoxRingEquiv w₀ n).symm.map_mul a b
@[simp] theorem stepLBox_inv (a : QBox w₀ (n + 1)) : stepLBox a⁻¹ = (stepLBox a)⁻¹ :=
  map_inv₀ (stepEBoxRingEquiv w₀ n).symm a
@[simp] theorem stepLBox_div (a b : QBox w₀ (n + 1)) :
    stepLBox (a / b) = stepLBox a / stepLBox b := map_div₀ (stepEBoxRingEquiv w₀ n).symm a b

@[simp] theorem stepEBox_lt_iff (a b : QBox w₀ n) : stepEBox a < stepEBox b ↔ a < b := by
  obtain ⟨x, y, hy, _, rfl⟩ := qBox_exists_pos_den a
  obtain ⟨u, v, hv, _, rfl⟩ := qBox_exists_pos_den b
  have hy' : 0 < (stepESquareNZ y).1 := by
    rw [stepESquareNZ_val, ← stepESquare_zero, stepESquare_lt_iff]; exact hy
  have hv' : 0 < (stepESquareNZ v).1 := by
    rw [stepESquareNZ_val, ← stepESquare_zero, stepESquare_lt_iff]; exact hv
  rw [stepEBox_mkQ, stepEBox_mkQ, mkQ_lt_iff_of_pos hy' hv', mkQ_lt_iff_of_pos hy hv,
    stepESquareNZ_val, stepESquareNZ_val, ← stepESquare_mul, ← stepESquare_mul,
    stepESquare_lt_iff]

@[simp] theorem stepEBox_le_iff (a b : QBox w₀ n) : stepEBox a ≤ stepEBox b ↔ a ≤ b := by
  simp only [le_iff_lt_or_eq, stepEBox_lt_iff, stepEBox_injective.eq_iff]
@[simp] theorem stepLBox_lt_iff (a b : QBox w₀ (n + 1)) : stepLBox a < stepLBox b ↔ a < b := by
  rw [← stepEBox_lt_iff, stepEBox_stepLBox, stepEBox_stepLBox]
@[simp] theorem stepLBox_le_iff (a b : QBox w₀ (n + 1)) : stepLBox a ≤ stepLBox b ↔ a ≤ b := by
  rw [← stepEBox_le_iff, stepEBox_stepLBox, stepEBox_stepLBox]
theorem stepEBox_strictMono : StrictMono (stepEBox (w₀ := w₀) (n := n)) :=
  fun _ _ h ↦ (stepEBox_lt_iff _ _).mpr h
theorem stepEBoxRingEquiv_strictMono : StrictMono (stepEBoxRingEquiv w₀ n) :=
  fun _ _ h ↦ (stepEBox_lt_iff _ _).mpr h

/-- Proposition (`7-fields.tex` L259–291): multiplication at level `n + 1` conjugates via
`E_\boxtimes` and `L_\boxtimes`. -/
theorem qBox_mul_eq_stepEBox_stepLBox (a b : QBox w₀ (n + 1)) :
    a * b = stepEBox (stepLBox a * stepLBox b) := by
  rw [stepEBox_mul, stepEBox_stepLBox, stepEBox_stepLBox]

/-- Proposition (`7-fields.tex` L259–291): addition at level `n + 1` conjugates via
`E_\boxtimes` and `L_\boxtimes`. -/
theorem qBox_add_eq_stepEBox_stepLBox (a b : QBox w₀ (n + 1)) :
    a + b = stepEBox (stepLBox a + stepLBox b) := by
  rw [stepEBox_add, stepEBox_stepLBox, stepEBox_stepLBox]

end StepMapProps

/-- Set-theoretic equivalence class `[\![(x, y)]\!]_{n,\boxtimes}` realized as a set of pairs of
`ZSquare` equivalence classes (`zClassSet`). -/
def qClassSet (w₀ n : ℕ) [Fact (2 ≤ w₀)] (x : ZSquare w₀ n) (y : ZSquareNZ w₀ n) :
    Set (Set (ℕ × ℕ) × Set (ℕ × ℕ)) :=
  { p | ∃ (u₁ u₂ v₁ v₂ : NatLevel w₀ n) (hvy : mkZ v₁ v₂ ≠ 0),
    p.1 = zClassSet w₀ n u₁ u₂ ∧ p.2 = zClassSet w₀ n v₁ v₂ ∧
      qSetoid w₀ n (mkZ u₁ u₂, ⟨mkZ v₁ v₂, hvy⟩) (x, y) }

private theorem qClassSet_nonempty {w₀ n : ℕ} [Fact (2 ≤ w₀)]
    (x : ZSquare w₀ n) (y : ZSquareNZ w₀ n) : (qClassSet w₀ n x y).Nonempty := by
  induction x using ZSquare.induction_on with
  | _ u₁ u₂ =>
    obtain ⟨v₁, v₂, hvy_eq⟩ : ∃ v₁ v₂ : NatLevel w₀ n, y.1 = mkZ v₁ v₂ := by
      obtain ⟨a, b, hab⟩ := zSquare_eq_nat_sub y.1
      exact ⟨a, b, by simpa using hab⟩
    have hvy : mkZ v₁ v₂ ≠ 0 := by rw [← hvy_eq]; exact y.2
    refine ⟨(zClassSet w₀ n u₁ u₂, zClassSet w₀ n v₁ v₂), u₁, u₂, v₁, v₂, hvy, rfl, rfl, ?_⟩
    have hy' : (⟨mkZ v₁ v₂, hvy⟩ : ZSquareNZ w₀ n) = y := Subtype.ext hvy_eq.symm
    rw [hy']

/-- Remark (`7-fields.tex` L256–258): `\mathbb{Q}_{n,\boxtimes}` and `\mathbb{Q}_{n+1,\boxtimes}`
have no equivalence classes in common. -/
theorem qClassSet_ne_succ {w₀ n : ℕ} [Fact (2 ≤ w₀)] (x₁ : ZSquare w₀ n) (y₁ : ZSquareNZ w₀ n)
    (x₂ : ZSquare w₀ (n + 1)) (y₂ : ZSquareNZ w₀ (n + 1)) :
    qClassSet w₀ n x₁ y₁ ≠ qClassSet w₀ (n + 1) x₂ y₂ := by
  intro heq
  obtain ⟨p, hp⟩ := qClassSet_nonempty x₁ y₁
  have hp' : p ∈ qClassSet w₀ (n + 1) x₂ y₂ := by rwa [← heq]
  rcases hp with ⟨u₁, u₂, _, _, _, hp1, _⟩
  rcases hp' with ⟨w₁, w₂, _, _, _, hp1', _⟩
  exact zClassSet_ne_succ u₁ u₂ w₁ w₂ (hp1.symm.trans hp1')

theorem qClassSet_range_disjoint (w₀ n : ℕ) [Fact (2 ≤ w₀)] :
    Disjoint
      (Set.range fun p : ZSquare w₀ n × ZSquareNZ w₀ n ↦ qClassSet w₀ n p.1 p.2)
      (Set.range fun p : ZSquare w₀ (n + 1) × ZSquareNZ w₀ (n + 1) ↦
        qClassSet w₀ (n + 1) p.1 p.2) := by
  rw [Set.disjoint_left]; rintro S ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩
  exact qClassSet_ne_succ x₁ y₁ x₂ y₂ (h₁.trans h₂.symm)

theorem qClassSet_range_inter_empty (w₀ n : ℕ) [Fact (2 ≤ w₀)] :
    (Set.range fun p : ZSquare w₀ n × ZSquareNZ w₀ n ↦ qClassSet w₀ n p.1 p.2) ∩
      (Set.range fun p : ZSquare w₀ (n + 1) × ZSquareNZ w₀ (n + 1) ↦
        qClassSet w₀ (n + 1) p.1 p.2) = ∅ :=
  Set.disjoint_iff_inter_eq_empty.mp (qClassSet_range_disjoint w₀ n)

/-- Canonical semiring homomorphism `natToQBox : NatLevel w₀ n →+* QBox w₀ n`. -/
noncomputable def natToQBox (w₀ n : ℕ) [Fact (2 ≤ w₀)] : NatLevel w₀ n →+* QBox w₀ n :=
  (zSquareToQBox w₀ n).comp (natToZSquare w₀ n)

/-- Embedded semiring `\mathbb{N}_{n,\boxtimes} ⊆ \mathbb{Q}_{n,\boxtimes}`. -/
noncomputable def natSubsemiringBox (w₀ n : ℕ) [Fact (2 ≤ w₀)] : Subsemiring (QBox w₀ n) where
  carrier := Set.range (natToQBox w₀ n)
  mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x * y, map_mul _ x y⟩
  one_mem' := ⟨1, map_one _⟩
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add _ x y⟩
  zero_mem' := ⟨0, map_zero _⟩

/-- Embedded ring `\mathbb{Z}_{n,\boxtimes} ⊆ \mathbb{Q}_{n,\boxtimes}`. -/
noncomputable def zSubringBox (w₀ n : ℕ) [Fact (2 ≤ w₀)] : Subring (QBox w₀ n) where
  carrier := Set.range (zSquareToQBox w₀ n)
  mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x * y, map_mul _ x y⟩
  one_mem' := ⟨1, map_one _⟩
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add _ x y⟩
  zero_mem' := ⟨0, map_zero _⟩
  neg_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨-x, map_neg _ x⟩

/-- Embedded nonzero integer subset `\mathbb{Z}_{n,\boxtimes}^* ⊆ \mathbb{Q}_{n,\boxtimes}`. -/
@[expose] def zBoxNZSet (w₀ n : ℕ) [Fact (2 ≤ w₀)] : Set (QBox w₀ n) :=
  {q | q ∈ zSubringBox w₀ n ∧ q ≠ 0}

section SubstructureLemmas

variable {w₀ n : ℕ} [Fact (2 ≤ w₀)]

@[simp] theorem natToQBox_apply (x : NatLevel w₀ n) :
    natToQBox w₀ n x = mkQ (mkZ x 0) ⟨1, one_ne_zero⟩ := by
  rw [natToQBox, RingHom.comp_apply, natToZSquare_apply, zSquareToQBox_apply]
@[simp] theorem mem_natSubsemiringBox (q : QBox w₀ n) :
    q ∈ natSubsemiringBox w₀ n ↔ ∃ x : NatLevel w₀ n, mkQ (mkZ x 0) ⟨1, one_ne_zero⟩ = q := by
  change (∃ x : NatLevel w₀ n, natToQBox w₀ n x = q) ↔ _; simp only [natToQBox_apply]
@[simp] theorem mem_zSubringBox (q : QBox w₀ n) :
    q ∈ zSubringBox w₀ n ↔ ∃ x : ZSquare w₀ n, mkQ x ⟨1, one_ne_zero⟩ = q := by rfl
@[simp] theorem mem_zBoxNZSet_iff (q : QBox w₀ n) :
    q ∈ zBoxNZSet w₀ n ↔ ∃ y : ZSquareNZ w₀ n, mkQ y.1 ⟨1, one_ne_zero⟩ = q := by
  constructor
  · rintro ⟨⟨x, rfl⟩, hx⟩; exact ⟨⟨x, fun h ↦ hx (by simp [h])⟩, rfl⟩
  · rintro ⟨y, rfl⟩; exact ⟨⟨y.1, rfl⟩, by simp [y.2]⟩

/-- Remark (`7-fields.tex` L295–297): every element of `QBox w₀ n` can be written as `a * b⁻¹`
with `a ∈ \mathbb{Z}_{n,\boxtimes}` and `b ∈ \mathbb{Z}_{n,\boxtimes}^*`. -/
theorem qBox_eq_mul_inv (q : QBox w₀ n) :
    ∃ a ∈ zSubringBox w₀ n, ∃ b ∈ zBoxNZSet w₀ n, q = a * b⁻¹ := by
  induction q using QBox.induction_on with
  | _ x y =>
    refine ⟨zSquareToQBox w₀ n x, ⟨x, rfl⟩, zSquareToQBox w₀ n y.1,
      (mem_zBoxNZSet_iff _).mpr ⟨y, rfl⟩, ?_⟩
    rw [← div_eq_mul_inv, ← mkQ_eq_div_zSquareToQBox]

theorem qBox_eq_mul_kalimanT (q : QBox w₀ n) :
    ∃ a ∈ zSubringBox w₀ n, ∃ (b : QBox w₀ n) (hb : b ∈ zBoxNZSet w₀ n),
      q = a * match kalimanT (Sum.inl ⟨b, hb.2⟩ : QBoxNZ w₀ n ⊕ QBox w₀ (n + 1)) with
        | Sum.inl c => c.1
        | Sum.inr _ => 0 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := qBox_eq_mul_inv q
  exact ⟨a, ha, b, hb, by simp [kalimanT_inl]⟩

end SubstructureLemmas

end QBoxLevelShiftAndSubstructures

section RealCompletion

section AbsAndDist

variable {w₀ n : ℕ} [Fact (2 ≤ w₀)]

/-- Absolute value `|\cdot|_{n,\boxtimes}` on `\mathbb{Q}_{n,\boxtimes}` (`eq:absval`). -/
noncomputable def qAbs (a : QBox w₀ n) : QBox w₀ n := if a < 0 then -a else a

theorem qAbs_def (a : QBox w₀ n) : qAbs a = if a < 0 then -a else a := by rfl
theorem qAbs_of_neg {a : QBox w₀ n} (ha : a < 0) : qAbs a = -a := by
  rw [qAbs_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd ha h
theorem qAbs_zero : qAbs (0 : QBox w₀ n) = 0 := by
  rw [qAbs_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)
theorem qAbs_of_pos {a : QBox w₀ n} (ha : 0 < a) : qAbs a = a := by
  rw [qAbs_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd ha (not_lt.mpr h.le)

@[simp] theorem qAbs_eq_abs (a : QBox w₀ n) : qAbs a = abs a := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [qAbs_of_neg h, abs_of_neg h]
  · rw [qAbs_zero, abs_zero]
  · rw [qAbs_of_pos h, abs_of_pos h]

theorem qBox_abs_isAbsoluteValue : IsAbsoluteValue (abs : QBox w₀ n → QBox w₀ n) := inferInstance
theorem qAbs_isAbsoluteValue : IsAbsoluteValue (qAbs (w₀ := w₀) (n := n)) := by
  have heq : (qAbs (w₀ := w₀) (n := n)) = abs := funext qAbs_eq_abs
  rw [heq]; exact qBox_abs_isAbsoluteValue

/-- Metric `d_{n,\boxtimes}(a, b) = |a - b|_{n,\boxtimes}` on `QBox w₀ n` (`8-fields.tex`). -/
noncomputable def qDist (a b : QBox w₀ n) : QBox w₀ n := qAbs (a - b)

theorem qDist_def (a b : QBox w₀ n) : qDist a b = qAbs (a - b) := by rfl
@[simp] theorem qDist_eq_abs_sub (a b : QBox w₀ n) : qDist a b = abs (a - b) := by
  rw [qDist_def, qAbs_eq_abs]
theorem qDist_nonneg (a b : QBox w₀ n) : 0 ≤ qDist a b := by
  rw [qDist_eq_abs_sub]; exact abs_nonneg _
theorem qDist_eq_zero (a b : QBox w₀ n) : qDist a b = 0 ↔ a = b := by
  rw [qDist_eq_abs_sub, abs_eq_zero, sub_eq_zero]
theorem qDist_comm (a b : QBox w₀ n) : qDist a b = qDist b a := by
  rw [qDist_eq_abs_sub, qDist_eq_abs_sub, abs_sub_comm]
theorem qDist_triangle (a b c : QBox w₀ n) : qDist a c ≤ qDist a b + qDist b c := by
  simp only [qDist_eq_abs_sub]; exact abs_sub_le a b c

end AbsAndDist

/-- Level-`n` real field `\mathbb{R}_{n,\boxtimes}` as the Cauchy completion of
`(QBox w₀ n, abs)` (`8-fields.tex`). -/
abbrev RBox (w₀ n : ℕ) [Fact (2 ≤ w₀)] : Type :=
  CauSeq.Completion.Cauchy (abs : QBox w₀ n → QBox w₀ n)

section RBoxBasics

variable {w₀ n : ℕ} [Fact (2 ≤ w₀)]

/-- Induction principle on `RBox w₀ n` using representative Cauchy sequences. -/
@[elab_as_elim] theorem RBox.induction_on {C : RBox w₀ n → Prop} (x : RBox w₀ n)
    (h : ∀ s : CauSeq (QBox w₀ n) abs, C (CauSeq.Completion.mk s)) : C x :=
  Quotient.inductionOn x h

/-- Equivalence characterization in `RBox w₀ n` (`8-fields.tex` L17). -/
theorem rBox_mk_eq_iff (f g : CauSeq (QBox w₀ n) abs) :
    (CauSeq.Completion.mk f : RBox w₀ n) = CauSeq.Completion.mk g ↔ CauSeq.LimZero (f - g) :=
  CauSeq.Completion.mk_eq

theorem rBox_mk_eq_iff_qDist (f g : CauSeq (QBox w₀ n) abs) :
    (CauSeq.Completion.mk f : RBox w₀ n) = CauSeq.Completion.mk g ↔
      ∀ ε : QBox w₀ n, 0 < ε → ∃ i : ℕ, ∀ j ≥ i, qDist (f j) (g j) < ε := by
  rw [rBox_mk_eq_iff]; simp only [CauSeq.LimZero, sub_apply, qDist_eq_abs_sub]

end RBoxBasics

private theorem ringEquiv_map_abs {β₁ β₂ : Type*}
    [Field β₁] [LinearOrder β₁] [IsStrictOrderedRing β₁]
    [Field β₂] [LinearOrder β₂] [IsStrictOrderedRing β₂]
    (e : β₁ ≃+* β₂) (he : StrictMono e) (x : β₁) : e (abs x) = abs (e x) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (by simpa only [map_zero] using he.monotone hx)]
  · rw [abs_of_nonpos hx, map_neg, abs_of_nonpos (by simpa only [map_zero] using he.monotone hx)]

/-- Pushforward of a `CauSeq` along a strictly monotone ring isomorphism. -/
def mapCauSeqOfStrictMono {β₁ β₂ : Type*}
    [Field β₁] [LinearOrder β₁] [IsStrictOrderedRing β₁]
    [Field β₂] [LinearOrder β₂] [IsStrictOrderedRing β₂]
    (e : β₁ ≃+* β₂) (he : StrictMono e) (f : CauSeq β₁ abs) : CauSeq β₂ abs :=
  ⟨fun i ↦ e (f i), fun ε hε ↦ by
    have hδ : 0 < e.symm ε := by
      simpa only [← he.lt_iff_lt, RingEquiv.apply_symm_apply, map_zero] using hε
    obtain ⟨i, hi⟩ := f.cauchy hδ
    refine ⟨i, fun j hj ↦ ?_⟩
    rw [← map_sub, ← ringEquiv_map_abs e he]
    simpa only [RingEquiv.apply_symm_apply] using he (hi j hj)⟩

@[simp] theorem mapCauSeqOfStrictMono_apply {β₁ β₂ : Type*}
    [Field β₁] [LinearOrder β₁] [IsStrictOrderedRing β₁]
    [Field β₂] [LinearOrder β₂] [IsStrictOrderedRing β₂]
    (e : β₁ ≃+* β₂) (he : StrictMono e) (f : CauSeq β₁ abs) (i : ℕ) :
    mapCauSeqOfStrictMono e he f i = e (f i) := by rfl

private theorem mapCauSeqOfStrictMono_limZero {β₁ β₂ : Type*}
    [Field β₁] [LinearOrder β₁] [IsStrictOrderedRing β₁]
    [Field β₂] [LinearOrder β₂] [IsStrictOrderedRing β₂]
    (e : β₁ ≃+* β₂) (he : StrictMono e) {f g : CauSeq β₁ abs} (hfg : CauSeq.LimZero (f - g)) :
    CauSeq.LimZero (mapCauSeqOfStrictMono e he f - mapCauSeqOfStrictMono e he g) := by
  intro ε hε
  have hδ : 0 < e.symm ε := by
    simpa only [← he.lt_iff_lt, RingEquiv.apply_symm_apply, map_zero] using hε
  obtain ⟨i, hi⟩ := hfg (e.symm ε) hδ
  refine ⟨i, fun j hj ↦ ?_⟩
  change abs (e (f j) - e (g j)) < ε
  rw [← map_sub, ← ringEquiv_map_abs e he]
  simpa only [sub_apply, RingEquiv.apply_symm_apply] using he (hi j hj)

private noncomputable def cauchyEquivOfStrictMonoRingEquiv {β₁ β₂ : Type*}
    [Field β₁] [LinearOrder β₁] [IsStrictOrderedRing β₁]
    [Field β₂] [LinearOrder β₂] [IsStrictOrderedRing β₂]
    (e : β₁ ≃+* β₂) (he : StrictMono e) :
    CauSeq.Completion.Cauchy (abs : β₁ → β₁) ≃+*
      CauSeq.Completion.Cauchy (abs : β₂ → β₂) :=
  let heInv : StrictMono e.symm := fun a b hab ↦ by
    rw [← he.lt_iff_lt, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]; exact hab
  { toFun := Quotient.map (mapCauSeqOfStrictMono e he)
      fun _ _ h ↦ mapCauSeqOfStrictMono_limZero e he h
    invFun := Quotient.map (mapCauSeqOfStrictMono e.symm heInv)
      fun _ _ h ↦ mapCauSeqOfStrictMono_limZero e.symm heInv h
    left_inv := fun x ↦ Quotient.inductionOn x fun f ↦
      congrArg CauSeq.Completion.mk (CauSeq.ext fun i ↦ e.symm_apply_apply (f i))
    right_inv := fun x ↦ Quotient.inductionOn x fun f ↦
      congrArg CauSeq.Completion.mk (CauSeq.ext fun i ↦ e.apply_symm_apply (f i))
    map_mul' := fun x y ↦ Quotient.inductionOn₂ x y fun f g ↦ by
      change CauSeq.Completion.mk _ = CauSeq.Completion.mk _ * CauSeq.Completion.mk _
      rw [CauSeq.Completion.mk_mul]
      exact congrArg CauSeq.Completion.mk (CauSeq.ext fun i ↦ map_mul e (f i) (g i))
    map_add' := fun x y ↦ Quotient.inductionOn₂ x y fun f g ↦ by
      change CauSeq.Completion.mk _ = CauSeq.Completion.mk _ + CauSeq.Completion.mk _
      rw [CauSeq.Completion.mk_add]
      exact congrArg CauSeq.Completion.mk (CauSeq.ext fun i ↦ map_add e (f i) (g i)) }

/-- Level-shift field isomorphism `stepERealBox : RBox w₀ n ≃+* RBox w₀ (n + 1)` extending
`stepEBox`. -/
noncomputable def stepERealBox (w₀ n : ℕ) [Fact (2 ≤ w₀)] :
    RBox w₀ n ≃+* RBox w₀ (n + 1) :=
  cauchyEquivOfStrictMonoRingEquiv (stepEBoxRingEquiv w₀ n) stepEBoxRingEquiv_strictMono

/-- Canonical ring isomorphism `rBoxRingEquivReal : RBox w₀ n ≃+* ℝ` lifting
`qBoxRingEquivRat`. -/
noncomputable def rBoxRingEquivReal (w₀ n : ℕ) [Fact (2 ≤ w₀)] : RBox w₀ n ≃+* ℝ :=
  (cauchyEquivOfStrictMonoRingEquiv (qBoxRingEquivRat w₀ n) qBoxRingEquivRat_strictMono).trans
    Real.ringEquivCauchy.symm

section RBoxExtensionAndBridge

variable {w₀ n : ℕ} [Fact (2 ≤ w₀)]

theorem stepERealBox_mk (f : CauSeq (QBox w₀ n) abs) :
    stepERealBox w₀ n (CauSeq.Completion.mk f) =
      CauSeq.Completion.mk
        (mapCauSeqOfStrictMono (stepEBoxRingEquiv w₀ n) stepEBoxRingEquiv_strictMono f) := by
  rfl
@[simp] theorem stepERealBox_ofRat (q : QBox w₀ n) :
    stepERealBox w₀ n (CauSeq.Completion.ofRat q) = CauSeq.Completion.ofRat (stepEBox q) := by
  rfl
@[simp] theorem rBoxRingEquivReal_ofRat (q : QBox w₀ n) :
    rBoxRingEquivReal w₀ n (CauSeq.Completion.ofRat q) = (qBoxRingEquivRat w₀ n q : ℝ) := by
  change Real.ringEquivCauchy.symm (CauSeq.Completion.ofRat (qBoxRingEquivRat w₀ n q)) = _
  rw [CauSeq.Completion.ofRat_rat]; apply Real.ringEquivCauchy.injective; simp
theorem rBoxRingEquivReal_mk (f : CauSeq (QBox w₀ n) abs) :
    rBoxRingEquivReal w₀ n (CauSeq.Completion.mk f) =
      Real.mk (mapCauSeqOfStrictMono (qBoxRingEquivRat w₀ n) qBoxRingEquivRat_strictMono f) := by
  rfl

/-- Uniform continuity predicate on `QBox w₀ n → QBox w₀ m` with respect to `qDist`. -/
def QBoxUniformContinuous {m : ℕ} (f : QBox w₀ n → QBox w₀ m) : Prop :=
  ∀ ε : QBox w₀ m, 0 < ε →
    ∃ δ : QBox w₀ n, 0 < δ ∧ ∀ a b : QBox w₀ n, qDist a b < δ → qDist (f a) (f b) < ε

theorem qBoxUniformContinuous_of_lipschitz (f : QBox w₀ n → QBox w₀ n)
    (hL : ∃ K : QBox w₀ n, 0 < K ∧ ∀ a b : QBox w₀ n, qDist (f a) (f b) ≤ K * qDist a b) :
    QBoxUniformContinuous f := by
  rcases hL with ⟨K, hK, hlip⟩; intro ε hε
  refine ⟨ε / K, div_pos hε hK, fun a b hab ↦ ?_⟩
  calc qDist (f a) (f b) ≤ K * qDist a b := hlip a b
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hab hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

/-- Pushforward of a `CauSeq` along a uniformly continuous function `QBox w₀ n → QBox w₀ m`. -/
noncomputable def mapCauSeqUniform {m : ℕ} (f : QBox w₀ n → QBox w₀ m)
    (hf : QBoxUniformContinuous f) (s : CauSeq (QBox w₀ n) abs) : CauSeq (QBox w₀ m) abs :=
  ⟨fun k ↦ f (s k), fun ε hε ↦ by
    obtain ⟨δ, hδ, H⟩ := hf ε hε; obtain ⟨i, hi⟩ := s.cauchy hδ
    refine ⟨i, fun j hj ↦ ?_⟩
    rw [← qDist_eq_abs_sub]; exact H _ _ (by rw [qDist_eq_abs_sub]; exact hi j hj)⟩

@[simp] theorem mapCauSeqUniform_apply {m : ℕ} (f : QBox w₀ n → QBox w₀ m)
    (hf : QBoxUniformContinuous f) (s : CauSeq (QBox w₀ n) abs) (k : ℕ) :
    mapCauSeqUniform f hf s k = f (s k) := by rfl

/-- Canonical extension of any uniformly continuous function `f : QBox w₀ n → QBox w₀ m` to
`RBox w₀ n → RBox w₀ m` (`8-fields.tex` L19). -/
noncomputable def qBoxUniformExtend {m : ℕ} (f : QBox w₀ n → QBox w₀ m)
    (hf : QBoxUniformContinuous f) : RBox w₀ n → RBox w₀ m :=
  Quotient.lift (fun s ↦ CauSeq.Completion.mk (mapCauSeqUniform f hf s))
    fun s t hst ↦ (rBox_mk_eq_iff_qDist (n := m) _ _).mpr fun ε hε ↦ by
      obtain ⟨δ, hδ, H⟩ := hf ε hε; obtain ⟨i, hi⟩ := hst δ hδ
      exact ⟨i, fun j hj ↦ H _ _ (by rw [qDist_eq_abs_sub]; exact hi j hj)⟩

theorem qBoxUniformExtend_mk {m : ℕ} (f : QBox w₀ n → QBox w₀ m)
    (hf : QBoxUniformContinuous f) (s : CauSeq (QBox w₀ n) abs) :
    qBoxUniformExtend f hf (CauSeq.Completion.mk s) =
      CauSeq.Completion.mk (mapCauSeqUniform f hf s) := by rfl
@[simp] theorem qBoxUniformExtend_ofRat {m : ℕ} (f : QBox w₀ n → QBox w₀ m)
    (hf : QBoxUniformContinuous f) (q : QBox w₀ n) :
    qBoxUniformExtend f hf (CauSeq.Completion.ofRat q) = CauSeq.Completion.ofRat (f q) := by rfl

/-- Cauchy-continuity predicate on `QBox w₀ n → QBox w₀ m`: preserves Cauchy sequences and
Cauchy equivalence classes (`8-fields.tex` L19). -/
@[expose] def QBoxCauchyContinuous {m : ℕ} (f : QBox w₀ n → QBox w₀ m) : Prop :=
  (∀ s : CauSeq (QBox w₀ n) abs, IsCauSeq abs (fun k ↦ f (s k))) ∧
    ∀ s t : CauSeq (QBox w₀ n) abs,
      (∀ ε : QBox w₀ n, 0 < ε → ∃ i : ℕ, ∀ j ≥ i, qDist (s j) (t j) < ε) →
      ∀ ε : QBox w₀ m, 0 < ε → ∃ i : ℕ, ∀ j ≥ i, qDist (f (s j)) (f (t j)) < ε

theorem QBoxUniformContinuous.cauchyContinuous {m : ℕ} {f : QBox w₀ n → QBox w₀ m}
    (hf : QBoxUniformContinuous f) : QBoxCauchyContinuous f := by
  refine ⟨fun s ↦ (mapCauSeqUniform f hf s).2, fun s t hst ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, H⟩ := hf ε hε
  obtain ⟨i, hi⟩ := hst δ hδ
  exact ⟨i, fun j hj ↦ H _ _ (hi j hj)⟩

/-- Canonical extension of any Cauchy-continuous function `f : QBox w₀ n → QBox w₀ m` to
`RBox w₀ n → RBox w₀ m` (`8-fields.tex` L19). -/
noncomputable def qBoxCauchyExtend {m : ℕ} (f : QBox w₀ n → QBox w₀ m)
    (hf : QBoxCauchyContinuous f) : RBox w₀ n → RBox w₀ m :=
  Quotient.lift (fun s ↦ CauSeq.Completion.mk ⟨fun k ↦ f (s k), hf.1 s⟩)
    fun s t hst ↦ (rBox_mk_eq_iff_qDist (n := m) _ _).mpr
      (hf.2 s t ((rBox_mk_eq_iff_qDist s t).mp (Quotient.sound hst)))

theorem qBoxCauchyExtend_mk {m : ℕ} (f : QBox w₀ n → QBox w₀ m)
    (hf : QBoxCauchyContinuous f) (s : CauSeq (QBox w₀ n) abs) :
    qBoxCauchyExtend f hf (CauSeq.Completion.mk s) =
      CauSeq.Completion.mk ⟨fun k ↦ f (s k), hf.1 s⟩ := by rfl

@[simp] theorem qBoxCauchyExtend_ofRat {m : ℕ} (f : QBox w₀ n → QBox w₀ m)
    (hf : QBoxCauchyContinuous f) (q : QBox w₀ n) :
    qBoxCauchyExtend f hf (CauSeq.Completion.ofRat q) = CauSeq.Completion.ofRat (f q) := by rfl

theorem stepEBox_uniformContinuous :
    QBoxUniformContinuous (stepEBox (w₀ := w₀) (n := n)) := fun ε hε ↦ by
  refine ⟨stepLBox ε, by rw [← stepLBox_zero, stepLBox_lt_iff]; exact hε, fun a b hab ↦ ?_⟩
  rw [qDist_eq_abs_sub, ← stepEBox_sub]
  have hlt : abs (a - b) < stepLBox ε := by rwa [← qDist_eq_abs_sub]
  rw [← stepEBox_lt_iff, stepEBox_stepLBox] at hlt
  have habs : abs (stepEBox (a - b)) = stepEBox (abs (a - b)) :=
    (ringEquiv_map_abs (stepEBoxRingEquiv w₀ n) stepEBoxRingEquiv_strictMono (a - b)).symm
  rwa [habs]

theorem stepERealBox_eq_qBoxUniformExtend (x : RBox w₀ n) :
    stepERealBox w₀ n x = qBoxUniformExtend stepEBox stepEBox_uniformContinuous x := by
  induction x using RBox.induction_on with
  | _ s => rw [stepERealBox_mk, qBoxUniformExtend_mk]; rfl

theorem neg_uniformContinuous : QBoxUniformContinuous (fun a : QBox w₀ n ↦ -a) :=
  qBoxUniformContinuous_of_lipschitz _ ⟨1, zero_lt_one, fun a b ↦ by
    simp only [one_mul, qDist_eq_abs_sub, neg_sub_neg, abs_sub_comm]; exact le_rfl⟩

theorem rBox_neg_eq_qBoxUniformExtend (x : RBox w₀ n) :
    -x = qBoxUniformExtend (fun a : QBox w₀ n ↦ -a) neg_uniformContinuous x := by
  induction x using RBox.induction_on with | _ s => rw [CauSeq.Completion.mk_neg]; rfl

theorem rBox_mk_add (f g : CauSeq (QBox w₀ n) abs) :
    (CauSeq.Completion.mk f : RBox w₀ n) + CauSeq.Completion.mk g =
      CauSeq.Completion.mk (f + g) := (CauSeq.Completion.mk_add f g).symm
theorem rBox_mk_mul (f g : CauSeq (QBox w₀ n) abs) :
    (CauSeq.Completion.mk f : RBox w₀ n) * CauSeq.Completion.mk g =
      CauSeq.Completion.mk (f * g) := (CauSeq.Completion.mk_mul f g).symm
theorem rBox_mk_neg (f : CauSeq (QBox w₀ n) abs) :
    -(CauSeq.Completion.mk f : RBox w₀ n) = CauSeq.Completion.mk (-f) :=
  (CauSeq.Completion.mk_neg f).symm
theorem rBox_mk_inv {f : CauSeq (QBox w₀ n) abs} (hf : ¬CauSeq.LimZero f) :
    (CauSeq.Completion.mk f : RBox w₀ n)⁻¹ = CauSeq.Completion.mk (CauSeq.inv f hf) :=
  CauSeq.Completion.inv_mk hf

end RBoxExtensionAndBridge

end RealCompletion

end Papers.arxiv_2012_04093
