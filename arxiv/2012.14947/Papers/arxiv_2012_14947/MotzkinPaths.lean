module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac DeJager, Madeleine Naquin, Frank
   Seidl, Paul Drube, "Colored Motzkin Paths of Higher Order", arXiv:2012.14947,
   https://arxiv.org/abs/2012.14947. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma

/-!
# Order-$\ell$ and $(\vec{\alpha}, \vec{\beta})$-Colored Motzkin Paths: Core Types

This module defines order-$\ell$ Motzkin steps, height-sensitive step colorings, path validity
predicates weakly above $y = 0$, the finite path types $\mathcal{M}_{n,m}^\ell$ and
$\mathcal{M}_{n,m}^\ell(\vec{\alpha}, \vec{\beta})$, and their enumerators
$M_{n,m}^\ell$, $M_{n,m}^\ell(\vec{\alpha}, \vec{\beta})$, and $M_{n,m}(\alpha, \beta)$.

## Main declarations

- `MotzkinStep`, `MotzkinStep.delta`, `MotzkinStep.numColors`: step set
  $\{U = (1, 1), D_0 = (1, 0), \dots, D_\ell = (1, -\ell)\}$ and height-sensitive color counts.
- `ColoredStep`, `validOrderMotzkinFrom`, `validColoredMotzkinFrom`, `coloredEndHeight`:
  step sequences, validity predicates weakly above $y = 0$, and endpoint height.
- `OrderMotzkinPath`, `ColoredMotzkinPath`, `orderMotzkinCount`, `coloredMotzkinCount`,
  `classicalColoredMotzkinCount`: finite path types and cardinalities $M_{n,m}^\ell$,
  $M_{n,m}^\ell(\vec{\alpha}, \vec{\beta})$, and $M_{n,m}(\alpha, \beta)$.

## Source correspondence

Compiled source `main.tex` (`arXiv:2012.14947`):
- Section : `classicalColoredMotzkinCount`.
- Section : `MotzkinStep`, `ColoredStep`,
  `OrderMotzkinPath`, `ColoredMotzkinPath`, `orderMotzkinCount`, `coloredMotzkinCount`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_14947

open Finset

/-! ### Steps, Height Validity, and Colorings -/

/-- Steps of an order-`ℓ` Motzkin path: `up` represents $U = (1, 1)$ and `down i`
(`i : Fin (ℓ + 1)`) represents $D_i = (1, -i)$ for $0 \le i \le \ell$. -/
inductive MotzkinStep (ℓ : ℕ) : Type
  | up : MotzkinStep ℓ
  | down (i : Fin (ℓ + 1)) : MotzkinStep ℓ
  deriving DecidableEq, Repr

namespace MotzkinStep

/-- Equivalence between `MotzkinStep ℓ` and `Unit ⊕ Fin (ℓ + 1)`. -/
def equivSum (ℓ : ℕ) : MotzkinStep ℓ ≃ Unit ⊕ Fin (ℓ + 1) where
  toFun
    | .up => Sum.inl ()
    | .down i => Sum.inr i
  invFun
    | Sum.inl () => .up
    | Sum.inr i => .down i
  left_inv s := by cases s <;> rfl
  right_inv x := by rcases x with ⟨⟩ | i <;> rfl

instance instFintype (ℓ : ℕ) : Fintype (MotzkinStep ℓ) :=
  Fintype.ofEquiv (Unit ⊕ Fin (ℓ + 1)) (equivSum ℓ).symm

/-- The vertical displacement of a `MotzkinStep ℓ`. -/
@[expose] def delta {ℓ : ℕ} : MotzkinStep ℓ → ℤ
  | .up => 1
  | .down i => -(i.val : ℤ)

@[simp]
theorem delta_up (ℓ : ℕ) : (MotzkinStep.up (ℓ := ℓ)).delta = 1 := rfl

@[simp]
theorem delta_down {ℓ : ℕ} (i : Fin (ℓ + 1)) : (MotzkinStep.down i).delta = -(i.val : ℤ) := rfl

/-- The number of allowable colors for a step `s : MotzkinStep ℓ` whose right endpoint has height
`h : ℕ`, given color-count tuples `α β : Fin ℓ → ℕ`. Up steps and maximal down steps $D_\ell$
have `1` trivial color; $D_i$ ($0 \le i < \ell$) has `α i` colors at `h = 0` and `β i` colors at
`h > 0`. -/
@[expose] def numColors {ℓ : ℕ} (α β : Fin ℓ → ℕ) (s : MotzkinStep ℓ) (h : ℕ) : ℕ :=
  match s with
  | .up => 1
  | .down i =>
    if hi : i.val < ℓ then
      if h = 0 then α ⟨i.val, hi⟩ else β ⟨i.val, hi⟩
    else 1

@[simp]
theorem numColors_up {ℓ : ℕ} (α β : Fin ℓ → ℕ) (h : ℕ) :
    numColors α β .up h = 1 := rfl

/-- Defining formula for `numColors` on a down step. -/
theorem numColors_down_def {ℓ : ℕ} (α β : Fin ℓ → ℕ) (i : Fin (ℓ + 1)) (h : ℕ) :
    numColors α β (.down i) h =
      if hi : i.val < ℓ then
        if h = 0 then α ⟨i.val, hi⟩ else β ⟨i.val, hi⟩
      else 1 :=
  rfl

/-- `numColors` on a down step `i` with `i.val < ℓ`. -/
theorem numColors_down_of_lt {ℓ : ℕ} (α β : Fin ℓ → ℕ) {i : Fin (ℓ + 1)} (hi : i.val < ℓ)
    (h : ℕ) :
    numColors α β (.down i) h = if h = 0 then α ⟨i.val, hi⟩ else β ⟨i.val, hi⟩ := by
  simp [numColors_down_def, hi]

/-- `numColors` on a down step `i` with `¬ i.val < ℓ` (i.e. $D_\ell$). -/
theorem numColors_down_of_ge {ℓ : ℕ} (α β : Fin ℓ → ℕ) {i : Fin (ℓ + 1)} (hi : ¬ i.val < ℓ)
    (h : ℕ) :
    numColors α β (.down i) h = 1 := by
  simp [numColors_down_def, hi]

@[simp]
theorem numColors_down_last {ℓ : ℕ} (α β : Fin ℓ → ℕ) (h : ℕ) :
    numColors α β (.down (Fin.last ℓ)) h = 1 := by
  simp [numColors_down_def]

theorem numColors_down_castSucc_zero {ℓ : ℕ} (α β : Fin ℓ → ℕ) (i : Fin ℓ) :
    numColors α β (.down i.castSucc) 0 = α i := by
  simp [numColors_down_def]

theorem numColors_down_castSucc_of_pos {ℓ : ℕ} (α β : Fin ℓ → ℕ) (i : Fin ℓ) {h : ℕ}
    (hh : 0 < h) :
    numColors α β (.down i.castSucc) h = β i := by
  simp [numColors_down_def, Nat.ne_of_gt hh]

end MotzkinStep

/-- Colored step of an order-`ℓ` Motzkin path: `up` is uncolored, and `down i c` carries a
color index `c : ℕ` (constrained by `c < numColors α β (.down i) h` in valid paths). -/
inductive ColoredStep (ℓ : ℕ) : Type
  | up : ColoredStep ℓ
  | down (i : Fin (ℓ + 1)) (color : ℕ) : ColoredStep ℓ
  deriving DecidableEq, Repr

namespace ColoredStep

/-- Forget the color tag of a `ColoredStep ℓ`. -/
@[expose] def toMotzkinStep {ℓ : ℕ} : ColoredStep ℓ → MotzkinStep ℓ
  | .up => .up
  | .down i _ => .down i

@[simp]
theorem toMotzkinStep_up (ℓ : ℕ) : (ColoredStep.up (ℓ := ℓ)).toMotzkinStep = .up := rfl

@[simp]
theorem toMotzkinStep_down {ℓ : ℕ} (i : Fin (ℓ + 1)) (c : ℕ) :
    (ColoredStep.down i c).toMotzkinStep = .down i := rfl

end ColoredStep

/-- `validOrderMotzkinFrom y m steps` holds when an uncolored walk starting at height `y : ℕ`
with step sequence `steps` stays weakly above `0` at every vertex and ends at height `m : ℕ`. -/
@[expose] def validOrderMotzkinFrom {ℓ : ℕ} : ℕ → ℕ → List (MotzkinStep ℓ) → Prop
  | y, m, [] => y = m
  | y, m, .up :: rest => validOrderMotzkinFrom (y + 1) m rest
  | y, m, .down i :: rest => i.val ≤ y ∧ validOrderMotzkinFrom (y - i.val) m rest

instance instDecidableValidOrderMotzkinFrom {ℓ : ℕ} :
    ∀ (y m : ℕ) (steps : List (MotzkinStep ℓ)), Decidable (validOrderMotzkinFrom y m steps)
  | y, m, [] => inferInstanceAs (Decidable (y = m))
  | y, m, .up :: rest => instDecidableValidOrderMotzkinFrom (y + 1) m rest
  | y, m, .down i :: rest =>
    @instDecidableAnd _ _ (inferInstanceAs (Decidable (i.val ≤ y)))
      (instDecidableValidOrderMotzkinFrom (y - i.val) m rest)

@[simp]
theorem validOrderMotzkinFrom_nil {ℓ : ℕ} (y m : ℕ) :
    validOrderMotzkinFrom (ℓ := ℓ) y m [] ↔ y = m := Iff.rfl

@[simp]
theorem validOrderMotzkinFrom_cons_up {ℓ : ℕ} (y m : ℕ) (rest : List (MotzkinStep ℓ)) :
    validOrderMotzkinFrom y m (.up :: rest) ↔ validOrderMotzkinFrom (y + 1) m rest := Iff.rfl

@[simp]
theorem validOrderMotzkinFrom_cons_down {ℓ : ℕ} (y m : ℕ) (i : Fin (ℓ + 1))
    (rest : List (MotzkinStep ℓ)) :
    validOrderMotzkinFrom y m (.down i :: rest) ↔
      i.val ≤ y ∧ validOrderMotzkinFrom (y - i.val) m rest := Iff.rfl

/-- `validColoredMotzkinFrom α β y m steps` holds when a colored walk starting at height `y : ℕ`
with step sequence `steps` stays weakly above `0`, respects the `(α, β)` color bounds at every
step, and ends at height `m : ℕ`. -/
@[expose] def validColoredMotzkinFrom {ℓ : ℕ} (α β : Fin ℓ → ℕ) :
    ℕ → ℕ → List (ColoredStep ℓ) → Prop
  | y, m, [] => y = m
  | y, m, .up :: rest => validColoredMotzkinFrom α β (y + 1) m rest
  | y, m, .down i c :: rest =>
    i.val ≤ y ∧ c < (MotzkinStep.down i).numColors α β (y - i.val) ∧
      validColoredMotzkinFrom α β (y - i.val) m rest

instance instDecidableValidColoredMotzkinFrom {ℓ : ℕ} (α β : Fin ℓ → ℕ) :
    ∀ (y m : ℕ) (steps : List (ColoredStep ℓ)), Decidable (validColoredMotzkinFrom α β y m steps)
  | y, m, [] => inferInstanceAs (Decidable (y = m))
  | y, m, .up :: rest => instDecidableValidColoredMotzkinFrom α β (y + 1) m rest
  | y, m, .down i c :: rest =>
    @instDecidableAnd _ _ (inferInstanceAs (Decidable (i.val ≤ y)))
      (@instDecidableAnd _ _
        (inferInstanceAs (Decidable (c < (MotzkinStep.down i).numColors α β (y - i.val))))
        (instDecidableValidColoredMotzkinFrom α β (y - i.val) m rest))

@[simp]
theorem validColoredMotzkinFrom_nil {ℓ : ℕ} (α β : Fin ℓ → ℕ) (y m : ℕ) :
    validColoredMotzkinFrom α β y m [] ↔ y = m := Iff.rfl

@[simp]
theorem validColoredMotzkinFrom_cons_up {ℓ : ℕ} (α β : Fin ℓ → ℕ) (y m : ℕ)
    (rest : List (ColoredStep ℓ)) :
    validColoredMotzkinFrom α β y m (.up :: rest) ↔
      validColoredMotzkinFrom α β (y + 1) m rest := Iff.rfl

@[simp]
theorem validColoredMotzkinFrom_cons_down {ℓ : ℕ} (α β : Fin ℓ → ℕ) (y m : ℕ)
    (i : Fin (ℓ + 1)) (c : ℕ) (rest : List (ColoredStep ℓ)) :
    validColoredMotzkinFrom α β y m (.down i c :: rest) ↔
      i.val ≤ y ∧ c < (MotzkinStep.down i).numColors α β (y - i.val) ∧
        validColoredMotzkinFrom α β (y - i.val) m rest := Iff.rfl

/-- Endpoint height of a colored step sequence starting at height `y : ℕ`. -/
@[expose] def coloredEndHeight {ℓ : ℕ} : ℕ → List (ColoredStep ℓ) → ℕ
  | y, [] => y
  | y, .up :: rest => coloredEndHeight (y + 1) rest
  | y, .down i _ :: rest => coloredEndHeight (y - i.val) rest

@[simp]
theorem coloredEndHeight_nil {ℓ : ℕ} (y : ℕ) :
    coloredEndHeight (ℓ := ℓ) y [] = y := rfl

@[simp]
theorem coloredEndHeight_cons_up {ℓ : ℕ} (y : ℕ) (rest : List (ColoredStep ℓ)) :
    coloredEndHeight y (.up :: rest) = coloredEndHeight (y + 1) rest := rfl

@[simp]
theorem coloredEndHeight_cons_down {ℓ : ℕ} (y : ℕ) (i : Fin (ℓ + 1)) (c : ℕ)
    (rest : List (ColoredStep ℓ)) :
    coloredEndHeight y (.down i c :: rest) = coloredEndHeight (y - i.val) rest := rfl

/-- If `validColoredMotzkinFrom α β y m steps` holds, then `coloredEndHeight y steps = m`. -/
theorem coloredEndHeight_eq_of_valid {ℓ : ℕ} (α β : Fin ℓ → ℕ)
    (steps : List (ColoredStep ℓ)) :
    ∀ {y m : ℕ}, validColoredMotzkinFrom α β y m steps → coloredEndHeight y steps = m := by
  induction steps with
  | nil => intro y m h; exact h
  | cons s rest ih =>
    intro y m h
    cases s with
    | up => exact ih h
    | down i c => exact ih h.2.2

/-- Height bound along any valid colored walk: if `validColoredMotzkinFrom α β y m steps` holds,
then `m ≤ y + steps.length`. -/
theorem le_add_length_of_validColoredMotzkinFrom {ℓ : ℕ} (α β : Fin ℓ → ℕ)
    (steps : List (ColoredStep ℓ)) :
    ∀ {y m : ℕ}, validColoredMotzkinFrom α β y m steps → m ≤ y + steps.length := by
  induction steps with
  | nil =>
    intro y m h
    simp only [validColoredMotzkinFrom_nil] at h
    omega
  | cons s rest ih =>
    intro y m h
    cases s with
    | up =>
      have h1 := ih h
      simp only [List.length_cons]
      omega
    | down i c =>
      have h1 := ih h.2.2
      simp only [List.length_cons]
      omega

/-- Constructive concatenation criterion for `validColoredMotzkinFrom`. -/
theorem validColoredMotzkinFrom_append_iff {ℓ : ℕ} (α β : Fin ℓ → ℕ)
    (p q : List (ColoredStep ℓ)) :
    ∀ {y m : ℕ}, validColoredMotzkinFrom α β y m (p ++ q) ↔
      validColoredMotzkinFrom α β y (coloredEndHeight y p) p ∧
        validColoredMotzkinFrom α β (coloredEndHeight y p) m q := by
  induction p with
  | nil =>
    intro y m
    simp
  | cons s p ih =>
    intro y m
    cases s with
    | up =>
      simpa [List.cons_append] using ih (y := y + 1) (m := m)
    | down i c =>
      simp only [List.cons_append, validColoredMotzkinFrom_cons_down, coloredEndHeight_cons_down]
      rw [ih (y := y - i.val) (m := m)]
      exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2, h3⟩, h4⟩,
        fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Uniform upper bound on valid color indices for `(α, β)`. -/
def colorBound {ℓ : ℕ} (α β : Fin ℓ → ℕ) : ℕ :=
  1 + (∑ i : Fin ℓ, α i) + (∑ i : Fin ℓ, β i)

theorem numColors_le_colorBound {ℓ : ℕ} (α β : Fin ℓ → ℕ) (s : MotzkinStep ℓ) (h : ℕ) :
    s.numColors α β h ≤ colorBound α β := by
  cases s with
  | up =>
    simp only [MotzkinStep.numColors_up, colorBound]
    omega
  | down i =>
    simp only [MotzkinStep.numColors_down_def, colorBound]
    split_ifs with hi hh
    · have hle : α ⟨i.val, hi⟩ ≤ ∑ j : Fin ℓ, α j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
      omega
    · have hle : β ⟨i.val, hi⟩ ≤ ∑ j : Fin ℓ, β j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
      omega
    · omega

/-- Bounded colored step type used for `Fintype` enumeration. -/
abbrev BoundedColoredStep (ℓ : ℕ) (α β : Fin ℓ → ℕ) : Type :=
  Unit ⊕ Fin (ℓ + 1) × Fin (colorBound α β)

/-- Embed a bounded colored step into `ColoredStep ℓ`. -/
@[expose] def boundedToColoredStep {ℓ : ℕ} {α β : Fin ℓ → ℕ} :
    BoundedColoredStep ℓ α β → ColoredStep ℓ
  | Sum.inl () => .up
  | Sum.inr ⟨i, c⟩ => .down i c.val

private theorem exists_bounded_list_of_valid {ℓ : ℕ} (α β : Fin ℓ → ℕ)
    (steps : List (ColoredStep ℓ)) :
    ∀ {y m : ℕ}, validColoredMotzkinFrom α β y m steps →
      ∃ bs : List (BoundedColoredStep ℓ α β), bs.map boundedToColoredStep = steps := by
  induction steps with
  | nil =>
    intro _ _ _
    exact ⟨[], rfl⟩
  | cons s rest ih =>
    intro y m h
    cases s with
    | up =>
      obtain ⟨bs, hbs⟩ := ih h
      exact ⟨Sum.inl () :: bs, by simp [boundedToColoredStep, hbs]⟩
    | down i c =>
      have hc : c < colorBound α β :=
        lt_of_lt_of_le h.2.1 (numColors_le_colorBound α β (.down i) (y - i.val))
      obtain ⟨bs, hbs⟩ := ih h.2.2
      exact ⟨Sum.inr ⟨i, ⟨c, hc⟩⟩ :: bs, by simp [boundedToColoredStep, hbs]⟩

private theorem boundedToColoredStep_injective {ℓ : ℕ} {α β : Fin ℓ → ℕ} :
    Function.Injective (boundedToColoredStep (ℓ := ℓ) (α := α) (β := β)) := by
  intro a b h
  rcases a with ⟨⟩ | ⟨i₁, c₁⟩ <;> rcases b with ⟨⟩ | ⟨i₂, c₂⟩ <;>
    simp only [boundedToColoredStep, reduceCtorEq, ColoredStep.down.injEq] at h
  · rfl
  · obtain ⟨rfl, hc⟩ := h
    rw [Fin.ext hc]

/-! ### Order-`ℓ` and `(α, β)`-Colored Motzkin Paths -/

/-- An uncolored **order-`ℓ` Motzkin path** of length `n` and height `m`: an integer lattice path
from `(0, 0)` to `(n, m)` using steps $\{U, D_0, \dots, D_\ell\}$ remaining weakly above $y = 0$. -/
@[ext]
structure OrderMotzkinPath (ℓ n m : ℕ) where
  /-- The sequence of `n` steps. -/
  steps : List (MotzkinStep ℓ)
  /-- The path has length `n`. -/
  length_steps : steps.length = n
  /-- The path starts at height `0`, stays weakly above `0`, and ends at height `m`. -/
  valid : validOrderMotzkinFrom 0 m steps
  deriving DecidableEq

namespace OrderMotzkinPath

/-- Equivalence embedding `OrderMotzkinPath ℓ n m` into valid length-`n` vectors of steps. -/
def equivSubtypeVector (ℓ n m : ℕ) :
    OrderMotzkinPath ℓ n m ≃
      { v : List.Vector (MotzkinStep ℓ) n // validOrderMotzkinFrom 0 m v.toList } where
  toFun p := ⟨⟨p.steps, p.length_steps⟩, p.valid⟩
  invFun v := ⟨v.1.toList, v.1.2, v.2⟩
  left_inv p := by cases p; rfl
  right_inv v := by rcases v with ⟨⟨_, _⟩, _⟩; rfl

instance instFintype (ℓ n m : ℕ) : Fintype (OrderMotzkinPath ℓ n m) :=
  Fintype.ofEquiv _ (equivSubtypeVector ℓ n m).symm

end OrderMotzkinPath

/-- An **`(α, β)`-colored Motzkin path** of order `ℓ`, length `n`, and height `m`: an order-`ℓ`
Motzkin path equipped with a valid `(α, β)`-coloring. -/
@[ext]
structure ColoredMotzkinPath (ℓ : ℕ) (α β : Fin ℓ → ℕ) (n m : ℕ) where
  /-- The sequence of `n` colored steps. -/
  steps : List (ColoredStep ℓ)
  /-- The path has length `n`. -/
  length_steps : steps.length = n
  /-- The path starts at `(0, 0)`, stays weakly above `0`, respects `(α, β)`, and ends at `m`. -/
  valid : validColoredMotzkinFrom α β 0 m steps
  deriving DecidableEq

namespace ColoredMotzkinPath

/-- Underlying uncolored order-`ℓ` Motzkin path obtained by erasing color labels. -/
def toOrderMotzkinPath {ℓ : ℕ} {α β : Fin ℓ → ℕ} {n m : ℕ}
    (P : ColoredMotzkinPath ℓ α β n m) : OrderMotzkinPath ℓ n m where
  steps := P.steps.map ColoredStep.toMotzkinStep
  length_steps := by simp [P.length_steps]
  valid := by
    suffices h : ∀ (y : ℕ) (s : List (ColoredStep ℓ)),
        validColoredMotzkinFrom α β y m s →
          validOrderMotzkinFrom y m (s.map ColoredStep.toMotzkinStep) from h 0 P.steps P.valid
    intro y s
    induction s generalizing y with
    | nil => intro h; exact h
    | cons st rest ih =>
      intro h
      cases st with
      | up => exact ih (y + 1) h
      | down i c => exact ⟨h.1, ih (y - i.val) h.2.2⟩

/-- Equivalence between `ColoredMotzkinPath ℓ α β n m` and bounded colored step vectors. -/
noncomputable def equivSubtypeVector (ℓ : ℕ) (α β : Fin ℓ → ℕ) (n m : ℕ) :
    ColoredMotzkinPath ℓ α β n m ≃
      { v : List.Vector (BoundedColoredStep ℓ α β) n //
        validColoredMotzkinFrom α β 0 m (v.toList.map boundedToColoredStep) } where
  toFun P :=
    let h := exists_bounded_list_of_valid α β P.steps P.valid
    let bs := Classical.choose h
    have hbs : List.map boundedToColoredStep bs = P.steps := Classical.choose_spec h
    ⟨⟨bs, by
        have hlen := congrArg List.length hbs
        rw [List.length_map, P.length_steps] at hlen
        exact hlen⟩,
      hbs.symm ▸ P.valid⟩
  invFun v := ⟨v.1.toList.map boundedToColoredStep, by simp, v.2⟩
  left_inv P := by
    ext1
    exact Classical.choose_spec (exists_bounded_list_of_valid α β P.steps P.valid)
  right_inv v := by
    apply Subtype.ext
    apply Subtype.ext
    have hspec := Classical.choose_spec
      (exists_bounded_list_of_valid α β (v.1.toList.map boundedToColoredStep) v.2)
    exact List.map_injective_iff.mpr boundedToColoredStep_injective hspec

noncomputable instance instFintype (ℓ : ℕ) (α β : Fin ℓ → ℕ) (n m : ℕ) :
    Fintype (ColoredMotzkinPath ℓ α β n m) :=
  Fintype.ofEquiv _ (equivSubtypeVector ℓ α β n m).symm

end ColoredMotzkinPath

/-- The number $M_{n,m}^\ell$ of uncolored order-`ℓ` Motzkin paths of length `n` and height `m`. -/
def orderMotzkinCount (ℓ n m : ℕ) : ℕ :=
  Fintype.card (OrderMotzkinPath ℓ n m)

/-- Defining formula for `orderMotzkinCount`. -/
theorem orderMotzkinCount_def (ℓ n m : ℕ) :
    orderMotzkinCount ℓ n m = Fintype.card (OrderMotzkinPath ℓ n m) := by
  unfold orderMotzkinCount
  rfl

/-- The number $M_{n,m}^\ell(\vec{\alpha}, \vec{\beta})$ of `(α, β)`-colored order-`ℓ` Motzkin
paths of length `n` and height `m`. -/
noncomputable def coloredMotzkinCount (ℓ : ℕ) (α β : Fin ℓ → ℕ) (n m : ℕ) : ℕ :=
  Fintype.card (ColoredMotzkinPath ℓ α β n m)

/-- Defining formula for `coloredMotzkinCount`. -/
theorem coloredMotzkinCount_def (ℓ : ℕ) (α β : Fin ℓ → ℕ) (n m : ℕ) :
    coloredMotzkinCount ℓ α β n m = Fintype.card (ColoredMotzkinPath ℓ α β n m) := by
  unfold coloredMotzkinCount
  rfl

/-- The classical order-`1` `(α, β)`-colored Motzkin number $M_{n,m}(\alpha, \beta)$. -/
noncomputable def classicalColoredMotzkinCount (a b n m : ℕ) : ℕ :=
  coloredMotzkinCount 1 (fun _ ↦ a) (fun _ ↦ b) n m

/-- Defining formula for `classicalColoredMotzkinCount`. -/
theorem classicalColoredMotzkinCount_def (a b n m : ℕ) :
    classicalColoredMotzkinCount a b n m = coloredMotzkinCount 1 (fun _ ↦ a) (fun _ ↦ b) n m := by
  unfold classicalColoredMotzkinCount
  rfl

end Papers.arxiv_2012_14947
