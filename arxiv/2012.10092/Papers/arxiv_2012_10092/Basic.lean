module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noriki Fujisato, Yuto Nakashima, Shunsuke
   Inenaga, Hideo Bannai, Masayuki Takeda, "The Parameterized Suffix Tray", arXiv:2012.10092,
   https://arxiv.org/abs/2012.10092. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Lex
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fintype

/-!
# Parameterized Strings, Matching, and Previous Encoding (`arXiv:2012.10092`, Section 2)

This module formalizes Definitions 1–3 of Fujisato, Nakashima, Inenaga, Bannai, and Takeda,
*"The Parameterized Suffix Tray"* (`arXiv:2012.10092`): parameterized alphabets (`PSym`),
parameterized matching (`PMatch`), the Parameterized Pattern Matching problem (`IsPPMOccurrence`),
and Baker's previous encoding (`prevEncode`), together with Baker's equivalence theorem and
constant-time suffix `prev` random access.

Throughout, `α` denotes the parameterized alphabet `Π` and `β` denotes the static alphabet `Σ`.

## Main definitions

* `Papers.arxiv_2012_10092.PSym`: disjoint union `Π ∪ Σ` with `param x < static c`.
* `Papers.arxiv_2012_10092.HasEndMarker`: standing assumption that text `T` ends with a unique
  lexicographically largest static end-marker `$`.
* `Papers.arxiv_2012_10092.PMatch`: parameterized matching `x ≈ y` (Definition 1,
  `main.tex:248-251`).
* `Papers.arxiv_2012_10092.IsPPMOccurrence`: PPM occurrences (Definition 2, `main.tex:255-257`).
* `Papers.arxiv_2012_10092.PrevSym` and `prevEncode`: previous encoding `prev(w)` (Definition 3,
  `main.tex:263-274`).

## Main results

* `Papers.arxiv_2012_10092.prevEncode_eq_iff_pmatch`: `prev(x) = prev(y) ↔ x ≈ y`
  (`main.tex:287`).
* `Papers.arxiv_2012_10092.prevEncode_drop_getElem`: constant-time computation of
  `(prev(T[i:]))[k]` from `prev(T)[i + k]`.
* `Papers.arxiv_2012_10092.not_prevEncode_drop_prefix_of_ne`: prefix-freeness of `prev`-encoded
  suffixes of a `$`-terminated text `T`.
* `Papers.arxiv_2012_10092.isPPMOccurrence_iff_prevEncode_prefix`: characterization of PPM
  occurrences via prefixes of `prev`-encoded suffixes.
-/

public section

namespace Papers.arxiv_2012_10092

/-! ## Alphabets and Parameterized Symbols -/

/-- A symbol over disjoint parameterized alphabet `α` (`Π`) and static alphabet `β` (`Σ`).
Every parameterized symbol is lexicographically smaller than every static symbol. -/
inductive PSym (α β : Type*) where
  /-- A parameterized symbol from `Π`. -/
  | param (x : α) : PSym α β
  /-- A static symbol from `Σ`. -/
  | static (c : β) : PSym α β
  deriving Repr

namespace PSym

variable {α β : Type*}

instance instDecidableEq [DecidableEq α] [DecidableEq β] : DecidableEq (PSym α β)
  | .param x, .param y =>
    if h : x = y then isTrue (congrArg param h) else isFalse (fun heq => h (param.inj heq))
  | .param _, .static _ => isFalse (fun h => by cases h)
  | .static _, .param _ => isFalse (fun h => by cases h)
  | .static c₁, .static c₂ =>
    if h : c₁ = c₂ then isTrue (congrArg static h) else isFalse (fun heq => h (static.inj heq))

/-- Whether a p-symbol belongs to the parameterized alphabet `Π`. -/
@[expose] def isParam : PSym α β → Bool
  | .param _ => true
  | .static _ => false

/-- Whether a p-symbol belongs to the static alphabet `Σ`. -/
@[expose] def isStatic : PSym α β → Bool
  | .param _ => false
  | .static _ => true

/-- Lift a permutation of `Π` to a bijection on `PSym α β` fixing `Σ` pointwise. -/
@[expose] def rename (g : Equiv.Perm α) : Equiv.Perm (PSym α β) where
  toFun
    | .param x => .param (g x)
    | .static c => .static c
  invFun
    | .param x => .param (g.symm x)
    | .static c => .static c
  left_inv s := by cases s <;> simp
  right_inv s := by cases s <;> simp

@[simp] theorem rename_param (g : Equiv.Perm α) (x : α) :
    rename (β := β) g (.param x) = .param (g x) := rfl

@[simp] theorem rename_static (g : Equiv.Perm α) (c : β) :
    rename g (.static c) = .static c := rfl

/-- Ordering relation on `PSym α β` with `param x < static c`. -/
@[expose] def le [LE α] [LE β] : PSym α β → PSym α β → Prop
  | .param x, .param y => x ≤ y
  | .param _, .static _ => True
  | .static _, .param _ => False
  | .static c₁, .static c₂ => c₁ ≤ c₂

/-- Strict ordering relation on `PSym α β` with `param x < static c`. -/
@[expose] def lt [LT α] [LT β] : PSym α β → PSym α β → Prop
  | .param x, .param y => x < y
  | .param _, .static _ => True
  | .static _, .param _ => False
  | .static c₁, .static c₂ => c₁ < c₂

instance instLE [LE α] [LE β] : LE (PSym α β) := ⟨PSym.le⟩
instance instLT [LT α] [LT β] : LT (PSym α β) := ⟨PSym.lt⟩

instance instDecidableLE [LE α] [LE β] [DecidableRel (α := α) (· ≤ ·)]
    [DecidableRel (α := β) (· ≤ ·)] : DecidableRel (α := PSym α β) (· ≤ ·)
  | .param x, .param y => inferInstanceAs (Decidable (x ≤ y))
  | .param _, .static _ => isTrue trivial
  | .static _, .param _ => isFalse id
  | .static c₁, .static c₂ => inferInstanceAs (Decidable (c₁ ≤ c₂))

instance instDecidableLT [LT α] [LT β] [DecidableRel (α := α) (· < ·)]
    [DecidableRel (α := β) (· < ·)] : DecidableRel (α := PSym α β) (· < ·)
  | .param x, .param y => inferInstanceAs (Decidable (x < y))
  | .param _, .static _ => isTrue trivial
  | .static _, .param _ => isFalse id
  | .static c₁, .static c₂ => inferInstanceAs (Decidable (c₁ < c₂))

instance instLinearOrder [LinearOrder α] [LinearOrder β] : LinearOrder (PSym α β) where
  le_refl a := by cases a <;> exact le_refl _
  le_trans a b c hab hbc := by
    match a, b, c with
    | .param _, .param _, .param _ => exact le_trans hab hbc
    | .param _, .param _, .static _ => trivial
    | .param _, .static _, .param _ => exact hbc.elim
    | .param _, .static _, .static _ => trivial
    | .static _, .param _, .param _ => exact hab.elim
    | .static _, .param _, .static _ => exact hab.elim
    | .static _, .static _, .param _ => exact hbc.elim
    | .static _, .static _, .static _ => exact le_trans hab hbc
  lt_iff_le_not_ge a b := by
    match a, b with
    | .param _, .param _ => exact lt_iff_le_not_ge
    | .param _, .static _ => exact ⟨fun _ => ⟨trivial, id⟩, fun _ => trivial⟩
    | .static _, .param _ => exact ⟨fun h => h.elim, fun h => h.1⟩
    | .static _, .static _ => exact lt_iff_le_not_ge
  le_antisymm a b hab hba := by
    match a, b with
    | .param _, .param _ => exact congrArg param (le_antisymm hab hba)
    | .param _, .static _ => exact hba.elim
    | .static _, .param _ => exact hab.elim
    | .static _, .static _ => exact congrArg static (le_antisymm hab hba)
  le_total a b := by
    match a, b with
    | .param _, .param _ => exact le_total _ _
    | .param _, .static _ => exact Or.inl trivial
    | .static _, .param _ => exact Or.inr trivial
    | .static _, .static _ => exact le_total _ _
  toDecidableLE := inferInstance
  toDecidableLT := inferInstance
  toDecidableEq := inferInstance

@[simp] theorem param_le_param_iff [LinearOrder α] [LinearOrder β] {x y : α} :
    (PSym.param x : PSym α β) ≤ .param y ↔ x ≤ y := Iff.rfl

@[simp] theorem param_lt_param_iff [LinearOrder α] [LinearOrder β] {x y : α} :
    (PSym.param x : PSym α β) < .param y ↔ x < y := Iff.rfl

@[simp] theorem static_le_static_iff [LinearOrder α] [LinearOrder β] {c₁ c₂ : β} :
    (PSym.static c₁ : PSym α β) ≤ .static c₂ ↔ c₁ ≤ c₂ := Iff.rfl

@[simp] theorem static_lt_static_iff [LinearOrder α] [LinearOrder β] {c₁ c₂ : β} :
    (PSym.static c₁ : PSym α β) < .static c₂ ↔ c₁ < c₂ := Iff.rfl

@[simp] theorem param_lt_static [LinearOrder α] [LinearOrder β] (x : α) (c : β) :
    PSym.param x < PSym.static c := trivial

@[simp] theorem param_le_static [LinearOrder α] [LinearOrder β] (x : α) (c : β) :
    PSym.param x ≤ PSym.static c := trivial

@[simp] theorem not_static_le_param [LinearOrder α] [LinearOrder β] (c : β) (x : α) :
    ¬ (PSym.static c ≤ PSym.param x) := id

end PSym

/-! ## Standing End-Marker Convention -/

/-- Standing assumption (`main.tex:261`): the text `T` ends with a special end-marker `$ ∈ Σ`
which is lexicographically largest in `Σ` (hence in `Π ∪ Σ`) and occurs nowhere else in `T`. -/
structure HasEndMarker {α β : Type*} [LinearOrder β] (T : List (PSym α β)) (dollar : β) :
    Prop where
  /-- `$` is lexicographically largest among static characters. -/
  dollar_max : ∀ c : β, c ≤ dollar
  /-- `T` has positive length. -/
  nonempty : 0 < T.length
  /-- The final character of `T` is `$`. -/
  last_eq : T[T.length - 1]'(Nat.sub_lt nonempty Nat.zero_lt_one) = .static dollar
  /-- `$` occurs at no position strictly before `T.length - 1`. -/
  unique_at_end : ∀ (i : ℕ) (hi : i < T.length - 1),
    T[i]'(Nat.lt_of_lt_of_le hi (Nat.sub_le _ _)) ≠ .static dollar

/-! ## Definition 1: Parameterized Match (`main.tex:248-251`) -/

/-- Two p-strings `x` and `y` of equal length parameterized-match (`x ≈ y`) iff there is a
bijection `f` on `Σ ∪ Π` fixing `Σ` pointwise such that `x[i] = f (y[i])` for all positions
(Definition 1, `main.tex:248-251`). -/
def PMatch {α β : Type*} (x y : List (PSym α β)) : Prop :=
  ∃ f : Equiv.Perm (PSym α β), (∀ c : β, f (.static c) = .static c) ∧ x = y.map f

section PMatchProps

variable {α β : Type*}

/-- `PMatch x y` unfolded as an equivalence without `@[simp]`. -/
theorem pmatch_iff {x y : List (PSym α β)} :
    PMatch x y ↔ ∃ f : Equiv.Perm (PSym α β), (∀ c : β, f (.static c) = .static c) ∧ x = y.map f :=
  Iff.rfl

/-- Every bijection on `Σ ∪ Π` fixing `Σ` pointwise restricts to a bijection on `Π`. -/
theorem pmatch_iff_perm_param {x y : List (PSym α β)} :
    PMatch x y ↔ ∃ g : Equiv.Perm α, x = y.map (PSym.rename g) := by
  constructor
  · rintro ⟨f, hfix, rfl⟩
    have hparam : ∀ p : α, ∃ q : α, f (.param p) = .param q := fun p => by
      cases hp : f (.param p) with
      | param q => exact ⟨q, rfl⟩
      | static c =>
        have : (PSym.param p : PSym α β) = .static c := f.injective (hp.trans (hfix c).symm)
        cases this
    have hparam_inv : ∀ p : α, ∃ q : α, f.symm (.param p) = .param q := fun p => by
      cases hp : f.symm (.param p) with
      | param q => exact ⟨q, rfl⟩
      | static c =>
        have h1 : f (.static c) = .param p := by rw [← hp, f.apply_symm_apply]
        rw [hfix c] at h1
        cases h1
    choose g hg using hparam
    choose ginv hginv using hparam_inv
    let e : Equiv.Perm α :=
      { toFun := g
        invFun := ginv
        left_inv := fun p => by
          have h1 : (PSym.param (ginv (g p)) : PSym α β) = .param p := by
            rw [← hginv, ← hg, f.symm_apply_apply]
          exact PSym.param.inj h1
        right_inv := fun p => by
          have h1 : (PSym.param (g (ginv p)) : PSym α β) = .param p := by
            rw [← hg, ← hginv, f.apply_symm_apply]
          exact PSym.param.inj h1 }
    refine ⟨e, ?_⟩
    congr 1
    funext s
    cases s with
    | param p => exact hg p
    | static c => exact hfix c
  · rintro ⟨g, hxy⟩
    exact ⟨PSym.rename g, fun _ => rfl, hxy⟩

theorem PMatch.refl (x : List (PSym α β)) : PMatch x x :=
  ⟨Equiv.refl _, fun _ => rfl, by simp⟩

theorem PMatch.symm {x y : List (PSym α β)} (h : PMatch x y) : PMatch y x := by
  rcases h with ⟨f, hfix, rfl⟩
  refine ⟨f.symm, fun c => ?_, ?_⟩
  · exact f.injective (by rw [f.apply_symm_apply, hfix c])
  · simp [List.map_map]

theorem PMatch.trans {x y z : List (PSym α β)} (hxy : PMatch x y) (hyz : PMatch y z) :
    PMatch x z := by
  rcases hxy with ⟨f, hfixf, rfl⟩
  rcases hyz with ⟨g, hfixg, rfl⟩
  refine ⟨g.trans f, fun c => ?_, ?_⟩
  · simp [hfixg, hfixf]
  · simp [List.map_map]

theorem PMatch.length_eq {x y : List (PSym α β)} (h : PMatch x y) : x.length = y.length := by
  rcases h with ⟨_, _, rfl⟩
  simp

theorem PMatch.take {x y : List (PSym α β)} (h : PMatch x y) (k : ℕ) :
    PMatch (x.take k) (y.take k) := by
  rcases h with ⟨f, hfix, rfl⟩
  exact ⟨f, hfix, List.map_take.symm⟩

theorem PMatch.drop {x y : List (PSym α β)} (h : PMatch x y) (k : ℕ) :
    PMatch (x.drop k) (y.drop k) := by
  rcases h with ⟨f, hfix, rfl⟩
  exact ⟨f, hfix, List.map_drop.symm⟩

end PMatchProps

/-! ## Definition 2: Parameterized Pattern Matching (`main.tex:255-257`) -/

/-- Position `i` (0-indexed) is a parameterized occurrence (p-beginning position) of pattern `P`
in text `T` (Definition 2, `main.tex:255-257`). -/
def IsPPMOccurrence {α β : Type*} (T P : List (PSym α β)) (i : ℕ) : Prop :=
  i + P.length ≤ T.length ∧ PMatch ((T.drop i).take P.length) P

/-- The set of all 0-indexed p-beginning positions of `P` in `T`. -/
def ppmPositionSet {α β : Type*} (T P : List (PSym α β)) : Set ℕ :=
  {i | IsPPMOccurrence T P i}

/-! ## Definition 3: Previous Encoding (`main.tex:263-274`) -/

/-- Output alphabet `ℕ ∪ Σ` of the previous encoding `prev(w)`.
All nonnegative integer distances are lexicographically smaller than all static symbols,
matching Figure 2 (`main.tex:324-345`). -/
inductive PrevSym (β : Type*) where
  /-- Distance `0` (first occurrence of a parameterized symbol) or `i - j` (previous distance). -/
  | dist (d : ℕ) : PrevSym β
  /-- Static character preserved verbatim. -/
  | static (c : β) : PrevSym β
  deriving Repr

namespace PrevSym

variable {β : Type*}

instance instDecidableEq [DecidableEq β] : DecidableEq (PrevSym β)
  | .dist d₁, .dist d₂ =>
    if h : d₁ = d₂ then isTrue (congrArg dist h) else isFalse (fun heq => h (dist.inj heq))
  | .dist _, .static _ => isFalse (fun h => by cases h)
  | .static _, .dist _ => isFalse (fun h => by cases h)
  | .static c₁, .static c₂ =>
    if h : c₁ = c₂ then isTrue (congrArg static h) else isFalse (fun heq => h (static.inj heq))

/-- Ordering relation on `PrevSym β` with `dist d < static c`. -/
@[expose] def le [LE β] : PrevSym β → PrevSym β → Prop
  | .dist d₁, .dist d₂ => d₁ ≤ d₂
  | .dist _, .static _ => True
  | .static _, .dist _ => False
  | .static c₁, .static c₂ => c₁ ≤ c₂

/-- Strict ordering relation on `PrevSym β` with `dist d < static c`. -/
@[expose] def lt [LT β] : PrevSym β → PrevSym β → Prop
  | .dist d₁, .dist d₂ => d₁ < d₂
  | .dist _, .static _ => True
  | .static _, .dist _ => False
  | .static c₁, .static c₂ => c₁ < c₂

instance instLE [LE β] : LE (PrevSym β) := ⟨PrevSym.le⟩
instance instLT [LT β] : LT (PrevSym β) := ⟨PrevSym.lt⟩

instance instDecidableLE [LE β] [DecidableRel (α := β) (· ≤ ·)] :
    DecidableRel (α := PrevSym β) (· ≤ ·)
  | .dist d₁, .dist d₂ => inferInstanceAs (Decidable (d₁ ≤ d₂))
  | .dist _, .static _ => isTrue trivial
  | .static _, .dist _ => isFalse id
  | .static c₁, .static c₂ => inferInstanceAs (Decidable (c₁ ≤ c₂))

instance instDecidableLT [LT β] [DecidableRel (α := β) (· < ·)] :
    DecidableRel (α := PrevSym β) (· < ·)
  | .dist d₁, .dist d₂ => inferInstanceAs (Decidable (d₁ < d₂))
  | .dist _, .static _ => isTrue trivial
  | .static _, .dist _ => isFalse id
  | .static c₁, .static c₂ => inferInstanceAs (Decidable (c₁ < c₂))

instance instLinearOrder [LinearOrder β] : LinearOrder (PrevSym β) where
  le_refl a := by cases a with | dist d => exact Nat.le_refl d | static c => exact le_refl c
  le_trans a b c hab hbc := by
    match a, b, c with
    | .dist _, .dist _, .dist _ => exact Nat.le_trans hab hbc
    | .dist _, .dist _, .static _ => trivial
    | .dist _, .static _, .dist _ => exact hbc.elim
    | .dist _, .static _, .static _ => trivial
    | .static _, .dist _, .dist _ => exact hab.elim
    | .static _, .dist _, .static _ => exact hab.elim
    | .static _, .static _, .dist _ => exact hbc.elim
    | .static _, .static _, .static _ => exact le_trans hab hbc
  lt_iff_le_not_ge a b := by
    match a, b with
    | .dist d₁, .dist d₂ => change d₁ < d₂ ↔ d₁ ≤ d₂ ∧ ¬ d₂ ≤ d₁; omega
    | .dist _, .static _ => exact ⟨fun _ => ⟨trivial, id⟩, fun _ => trivial⟩
    | .static _, .dist _ => exact ⟨fun h => h.elim, fun h => h.1⟩
    | .static _, .static _ => exact lt_iff_le_not_ge
  le_antisymm a b hab hba := by
    match a, b with
    | .dist _, .dist _ => exact congrArg dist (Nat.le_antisymm hab hba)
    | .dist _, .static _ => exact hba.elim
    | .static _, .dist _ => exact hab.elim
    | .static _, .static _ => exact congrArg static (le_antisymm hab hba)
  le_total a b := by
    match a, b with
    | .dist _, .dist _ => exact Nat.le_total _ _
    | .dist _, .static _ => exact Or.inl trivial
    | .static _, .dist _ => exact Or.inr trivial
    | .static _, .static _ => exact le_total _ _
  toDecidableLE := inferInstance
  toDecidableLT := inferInstance
  toDecidableEq := inferInstance

@[simp] theorem dist_le_dist_iff [LinearOrder β] {d₁ d₂ : ℕ} :
    (PrevSym.dist d₁ : PrevSym β) ≤ .dist d₂ ↔ d₁ ≤ d₂ := Iff.rfl

@[simp] theorem dist_lt_dist_iff [LinearOrder β] {d₁ d₂ : ℕ} :
    (PrevSym.dist d₁ : PrevSym β) < .dist d₂ ↔ d₁ < d₂ := Iff.rfl

@[simp] theorem static_le_static_iff [LinearOrder β] {c₁ c₂ : β} :
    (PrevSym.static c₁ : PrevSym β) ≤ .static c₂ ↔ c₁ ≤ c₂ := Iff.rfl

@[simp] theorem static_lt_static_iff [LinearOrder β] {c₁ c₂ : β} :
    (PrevSym.static c₁ : PrevSym β) < .static c₂ ↔ c₁ < c₂ := Iff.rfl

@[simp] theorem dist_lt_static [LinearOrder β] (d : ℕ) (c : β) :
    PrevSym.dist d < PrevSym.static c := trivial

end PrevSym

section FinsetPermHelper

/-- Extending a bijection between two finite subsets of `γ` of equal cardinality to an
`Equiv.Perm γ` supported on their union. -/
theorem exists_perm_extending_finset_equiv {γ : Type*}
    {S T : Finset γ} (e : S ≃ T) :
    ∃ g : Equiv.Perm γ, ∀ x (hx : x ∈ S), g x = (e ⟨x, hx⟩).1 := by
  classical
  have hST : S.card = T.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  have hcard : ((S ∪ T) \ S).card = ((S ∪ T) \ T).card := by
    rw [Finset.card_sdiff_of_subset Finset.subset_union_left,
      Finset.card_sdiff_of_subset Finset.subset_union_right, hST]
  let e' : ↥((S ∪ T) \ S) ≃ ↥((S ∪ T) \ T) :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hcard)
  let toF : γ → γ := fun x =>
    if hS : x ∈ S then (e ⟨x, hS⟩).1
    else if hU : x ∈ (S ∪ T) \ S then (e' ⟨x, hU⟩).1
    else x
  let invF : γ → γ := fun y =>
    if hT : y ∈ T then (e.symm ⟨y, hT⟩).1
    else if hU : y ∈ (S ∪ T) \ T then (e'.symm ⟨y, hU⟩).1
    else y
  refine ⟨{
    toFun := toF
    invFun := invF
    left_inv := fun x => by
      dsimp only [toF, invF]
      by_cases hS : x ∈ S
      · rw [dite_eq_left_of_eq_true (eq_true hS),
          dite_eq_left_of_eq_true (eq_true (e ⟨x, hS⟩).2)]
        exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hS⟩)
      · rw [dite_eq_right_of_eq_false (eq_false hS)]
        by_cases hU : x ∈ (S ∪ T) \ S
        · rw [dite_eq_left_of_eq_true (eq_true hU)]
          have hU' : (e' ⟨x, hU⟩).1 ∈ (S ∪ T) \ T := (e' ⟨x, hU⟩).2
          have hnotT : (e' ⟨x, hU⟩).1 ∉ T := (Finset.mem_sdiff.mp hU').2
          rw [dite_eq_right_of_eq_false (eq_false hnotT),
            dite_eq_left_of_eq_true (eq_true hU')]
          exact congrArg Subtype.val (e'.symm_apply_apply ⟨x, hU⟩)
        · rw [dite_eq_right_of_eq_false (eq_false hU)]
          have hnotU : x ∉ S ∪ T := fun h => hU (Finset.mem_sdiff.mpr ⟨h, hS⟩)
          have hnotT : x ∉ T := fun h => hnotU (Finset.mem_union_right S h)
          have hnotUT : x ∉ (S ∪ T) \ T := fun h => hnotU (Finset.mem_sdiff.mp h).1
          rw [dite_eq_right_of_eq_false (eq_false hnotT),
            dite_eq_right_of_eq_false (eq_false hnotUT)]
    right_inv := fun y => by
      dsimp only [toF, invF]
      by_cases hT : y ∈ T
      · rw [dite_eq_left_of_eq_true (eq_true hT),
          dite_eq_left_of_eq_true (eq_true (e.symm ⟨y, hT⟩).2)]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hT⟩)
      · rw [dite_eq_right_of_eq_false (eq_false hT)]
        by_cases hU : y ∈ (S ∪ T) \ T
        · rw [dite_eq_left_of_eq_true (eq_true hU)]
          have hU' : (e'.symm ⟨y, hU⟩).1 ∈ (S ∪ T) \ S := (e'.symm ⟨y, hU⟩).2
          have hnotS : (e'.symm ⟨y, hU⟩).1 ∉ S := (Finset.mem_sdiff.mp hU').2
          rw [dite_eq_right_of_eq_false (eq_false hnotS),
            dite_eq_left_of_eq_true (eq_true hU')]
          exact congrArg Subtype.val (e'.apply_symm_apply ⟨y, hU⟩)
        · rw [dite_eq_right_of_eq_false (eq_false hU)]
          have hnotU : y ∉ S ∪ T := fun h => hU (Finset.mem_sdiff.mpr ⟨h, hT⟩)
          have hnotS : y ∉ S := fun h => hnotU (Finset.mem_union_left T h)
          have hnotUS : y ∉ (S ∪ T) \ S := fun h => hnotU (Finset.mem_sdiff.mp h).1
          rw [dite_eq_right_of_eq_false (eq_false hnotS),
            dite_eq_right_of_eq_false (eq_false hnotUS)]
  }, fun x hx => by
    change toF x = (e ⟨x, hx⟩).1
    dsimp only [toF]
    rw [dite_eq_left_of_eq_true (eq_true hx)]⟩

end FinsetPermHelper

section PrevEncode

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The largest index `j < k` such that `w[j] = .param x`, or `none` if none exists. -/
@[expose] def lastParamPosBefore (w : List (PSym α β)) (x : α) : ℕ → Option ℕ
  | 0 => none
  | k + 1 =>
    if hk : k < w.length then
      if w[k] = .param x then some k else lastParamPosBefore w x k
    else
      lastParamPosBefore w x k

@[simp] theorem lastParamPosBefore_zero (w : List (PSym α β)) (x : α) :
    lastParamPosBefore w x 0 = none := rfl

theorem lastParamPosBefore_succ_of_eq {w : List (PSym α β)} {x : α} {k : ℕ}
    (hk : k < w.length) (hwk : w[k] = .param x) :
    lastParamPosBefore w x (k + 1) = some k := by
  simp [lastParamPosBefore, hk, hwk]

theorem lastParamPosBefore_succ_of_ne {w : List (PSym α β)} {x : α} {k : ℕ}
    (hk : k < w.length) (hwk : w[k] ≠ .param x) :
    lastParamPosBefore w x (k + 1) = lastParamPosBefore w x k := by
  simp [lastParamPosBefore, hk, hwk]

theorem lastParamPosBefore_eq_none_iff {w : List (PSym α β)} {x : α} {k : ℕ} :
    lastParamPosBefore w x k = none ↔
      ∀ (j : ℕ), j < k → ∀ (hj : j < w.length), w[j] ≠ .param x := by
  induction k with
  | zero => simp [lastParamPosBefore]
  | succ k ih =>
    simp only [lastParamPosBefore]
    by_cases hk : k < w.length
    · simp only [hk, ↓reduceDIte]
      by_cases hwk : w[k] = .param x
      · simp only [hwk, ↓reduceIte, reduceCtorEq, false_iff, not_forall]
        exact ⟨k, Nat.lt_succ_self k, hk, not_not.mpr hwk⟩
      · simp only [hwk, ↓reduceIte, ih]
        refine ⟨fun h j hj hjl => ?_, fun h j hj hjl => h j (Nat.lt_succ_of_lt hj) hjl⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
        · exact h j hlt hjl
        · exact hwk
    · simp only [hk, ↓reduceDIte, ih]
      refine ⟨fun h j hj hjl => h j ?_ hjl, fun h j hj hjl => h j (Nat.lt_succ_of_lt hj) hjl⟩
      omega

theorem lastParamPosBefore_eq_some_iff {w : List (PSym α β)} {x : α} {k j : ℕ} :
    lastParamPosBefore w x k = some j ↔
      j < k ∧ ∃ (hj : j < w.length), w[j] = .param x ∧
        ∀ (m : ℕ), j < m → m < k → ∀ (hm : m < w.length), w[m] ≠ .param x := by
  induction k with
  | zero => simp [lastParamPosBefore]
  | succ k ih =>
    simp only [lastParamPosBefore]
    by_cases hk : k < w.length
    · simp only [hk, ↓reduceDIte]
      by_cases hwk : w[k] = .param x
      · simp only [hwk, ↓reduceIte, Option.some.injEq]
        constructor
        · rintro rfl
          exact ⟨Nat.lt_succ_self k, hk, hwk, fun m hm1 hm2 _ => by omega⟩
        · rintro ⟨hjk, _, _, hnone⟩
          by_contra hne
          exact hnone k (by omega) (Nat.lt_succ_self k) hk hwk
      · simp only [hwk, ↓reduceIte, ih]
        constructor
        · rintro ⟨hjk, hj, hwj, hnone⟩
          refine ⟨Nat.lt_succ_of_lt hjk, hj, hwj, fun m hm1 hm2 hml => ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm2) with hlt | rfl
          · exact hnone m hm1 hlt hml
          · exact hwk
        · rintro ⟨hjk, hj, hwj, hnone⟩
          have hlt : j < k := by
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hjk) with hlt | rfl
            · exact hlt
            · exact absurd hwj hwk
          exact ⟨hlt, hj, hwj, fun m hm1 hm2 hml => hnone m hm1 (Nat.lt_succ_of_lt hm2) hml⟩
    · simp only [hk, ↓reduceDIte, ih]
      constructor
      · rintro ⟨hjk, hj, hwj, hnone⟩
        exact ⟨Nat.lt_succ_of_lt hjk, hj, hwj, fun m hm1 hm2 hml => hnone m hm1 (by omega) hml⟩
      · rintro ⟨hjk, hj, hwj, hnone⟩
        exact ⟨by omega, hj, hwj, fun m hm1 hm2 hml => hnone m hm1 (Nat.lt_succ_of_lt hm2) hml⟩

theorem lastParamPosBefore_take {w : List (PSym α β)} {x : α} {k m : ℕ} (hkm : k ≤ m) :
    lastParamPosBefore (w.take m) x k = lastParamPosBefore w x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkm' : k < m := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hkm
    simp only [lastParamPosBefore, List.length_take, ih (Nat.le_of_lt hkm')]
    by_cases hk : k < w.length
    · have hk' : k < min m w.length := lt_min hkm' hk
      simp only [hk, hk', ↓reduceDIte, List.getElem_take]
    · have hk' : ¬ (k < min m w.length) := fun h => hk (lt_of_lt_of_le h (min_le_right _ _))
      simp only [hk, hk', ↓reduceDIte]

theorem lastParamPosBefore_map_rename {w : List (PSym α β)} (g : Equiv.Perm α) (x : α) (k : ℕ) :
    lastParamPosBefore (w.map (PSym.rename g)) (g x) k = lastParamPosBefore w x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [lastParamPosBefore, List.length_map, ih]
    by_cases hk : k < w.length
    · simp only [hk, ↓reduceDIte, List.getElem_map]
      cases hwk : w[k] with
      | param y =>
        simp only [PSym.rename_param, PSym.param.injEq, g.injective.eq_iff]
      | static c =>
        simp only [PSym.rename_static, reduceCtorEq, ↓reduceIte]
    · simp only [hk, ↓reduceDIte]

theorem lastParamPosBefore_drop (w : List (PSym α β)) (x : α) (i k : ℕ) :
    lastParamPosBefore (w.drop i) x k =
      match lastParamPosBefore w x (i + k) with
      | none => none
      | some j => if i ≤ j then some (j - i) else none := by
  induction k with
  | zero =>
    simp only [lastParamPosBefore, Nat.add_zero]
    cases h : lastParamPosBefore w x i with
    | none => rfl
    | some j =>
      have hji : j < i := (lastParamPosBefore_eq_some_iff.mp h).1
      have : ¬ (i ≤ j) := by omega
      simp [this]
  | succ k ih =>
    rw [show i + (k + 1) = (i + k) + 1 by omega]
    simp only [lastParamPosBefore, List.length_drop]
    by_cases hk : i + k < w.length
    · have hk' : k < w.length - i := by omega
      simp only [hk, hk', ↓reduceDIte, List.getElem_drop]
      by_cases hw : w[i + k] = .param x
      · simp only [hw, ↓reduceIte, Nat.le_add_right, Nat.add_sub_cancel_left]
      · simp only [hw, ↓reduceIte, ih]
    · have hk' : ¬ (k < w.length - i) := by omega
      simp only [hk, hk', ↓reduceDIte, ih]

/-- The `i`-th symbol of `prev(w)` (Definition 3, `main.tex:263-274`). -/
@[expose] def prevSymAt (w : List (PSym α β)) (i : ℕ) (hi : i < w.length) : PrevSym β :=
  match w[i] with
  | .static c => .static c
  | .param x =>
    match lastParamPosBefore w x i with
    | none => .dist 0
    | some j => .dist (i - j)

/-- The previous encoding `prev(w)` of a p-string `w` (Definition 3, `main.tex:263-274`). -/
@[expose] def prevEncode (w : List (PSym α β)) : List (PrevSym β) :=
  List.ofFn fun i : Fin w.length => prevSymAt w i.val i.isLt

theorem prevSymAt_static (w : List (PSym α β)) {i : ℕ} (hi : i < w.length) {c : β}
    (hc : w[i] = .static c) : prevSymAt w i hi = .static c := by
  simp [prevSymAt, hc]

theorem prevSymAt_param_none (w : List (PSym α β)) {i : ℕ} (hi : i < w.length) {x : α}
    (hx : w[i] = .param x) (hnone : lastParamPosBefore w x i = none) :
    prevSymAt w i hi = .dist 0 := by
  simp [prevSymAt, hx, hnone]

theorem prevSymAt_param_some (w : List (PSym α β)) {i : ℕ} (hi : i < w.length) {x : α}
    (hx : w[i] = .param x) {j : ℕ} (hsome : lastParamPosBefore w x i = some j) :
    prevSymAt w i hi = .dist (i - j) := by
  simp [prevSymAt, hx, hsome]

theorem eq_of_prevSymAt_eq_dist {w : List (PSym α β)} {i k : ℕ} (hi : i < w.length)
    (h : prevSymAt w i hi = .dist k) :
    ∃ x : α, w[i] = .param x ∧ k ≤ i ∧ (k = 0 ∨ (0 < k ∧ w[i - k]'(by omega) = .param x)) := by
  simp only [prevSymAt] at h
  cases hwi : w[i] with
  | static c => rw [hwi] at h; cases h
  | param x =>
    rw [hwi] at h
    dsimp only at h
    cases hlp : lastParamPosBefore w x i with
    | none =>
      rw [hlp] at h
      have hk0 : k = 0 := (PrevSym.dist.inj h).symm
      exact ⟨x, rfl, by omega, Or.inl hk0⟩
    | some j =>
      rw [hlp] at h
      obtain ⟨hjlt, hjlen, hwj, _⟩ := lastParamPosBefore_eq_some_iff.mp hlp
      have hk : k = i - j := (PrevSym.dist.inj h).symm
      have hj_eq : i - k = j := by omega
      exact ⟨x, rfl, by omega, Or.inr ⟨by omega, by simpa only [hj_eq] using hwj⟩⟩

@[simp] theorem length_prevEncode (w : List (PSym α β)) :
    (prevEncode w).length = w.length := by
  simp [prevEncode]

theorem getElem_prevEncode (w : List (PSym α β)) {i : ℕ} (hi : i < (prevEncode w).length) :
    (prevEncode w)[i] = prevSymAt w i (by simpa [length_prevEncode] using hi) := by
  simp [prevEncode]

@[simp] theorem prevEncode_nil : prevEncode (α := α) (β := β) [] = [] := by
  simp [prevEncode]

theorem prevEncode_take (w : List (PSym α β)) (k : ℕ) :
    prevEncode (w.take k) = (prevEncode w).take k := by
  apply List.ext_getElem
  · simp [length_prevEncode]
  · intro i hi₁ hi₂
    simp only [List.length_take, length_prevEncode] at hi₁ hi₂
    have hik : i < k := lt_of_lt_of_le hi₂ (min_le_left _ _)
    have hiw : i < w.length := lt_of_lt_of_le hi₂ (min_le_right _ _)
    rw [List.getElem_take, getElem_prevEncode, getElem_prevEncode]
    simp only [prevSymAt, List.getElem_take]
    cases hwi : w[i] with
    | static c => rfl
    | param x =>
      dsimp only
      rw [lastParamPosBefore_take (Nat.le_of_lt hik)]

theorem prevEncode_map_rename (w : List (PSym α β)) (g : Equiv.Perm α) :
    prevEncode (w.map (PSym.rename g)) = prevEncode w := by
  apply List.ext_getElem
  · simp [length_prevEncode]
  · intro i hi₁ hi₂
    simp only [length_prevEncode, List.length_map] at hi₁ hi₂
    rw [getElem_prevEncode, getElem_prevEncode]
    simp only [prevSymAt, List.getElem_map]
    cases hwi : w[i] with
    | static c => rfl
    | param x =>
      simp only [PSym.rename_param]
      rw [lastParamPosBefore_map_rename]

/-- Constant-time access to `(prev(T[i:]))[k]` from `prev(T)[i + k]`:
static symbols stay unchanged, and a distance `d` is kept iff `d ≤ k`, otherwise reset to `0`. -/
@[expose] def shiftPrevSym (k : ℕ) : PrevSym β → PrevSym β
  | .static c => .static c
  | .dist d => if d ≤ k then .dist d else .dist 0

theorem prevEncode_drop_getElem (T : List (PSym α β)) {i k : ℕ}
    (hik : i + k < T.length) :
    (prevEncode (T.drop i))[k]'(by rw [length_prevEncode, List.length_drop]; omega) =
      shiftPrevSym k ((prevEncode T)[i + k]'(by rw [length_prevEncode]; exact hik)) := by
  rw [getElem_prevEncode, getElem_prevEncode]
  simp only [prevSymAt, List.getElem_drop, shiftPrevSym]
  cases hTik : T[i + k] with
  | static c => rfl
  | param x =>
    dsimp only
    rw [lastParamPosBefore_drop]
    cases h : lastParamPosBefore T x (i + k) with
    | none => simp
    | some j =>
      have hjlt : j < i + k := (lastParamPosBefore_eq_some_iff.mp h).1
      by_cases hij : i ≤ j
      · have hle : i + k - j ≤ k := by omega
        have heq : k - (j - i) = i + k - j := by omega
        simp [hij, hle, heq]
      · have hgt : ¬ (i + k - j ≤ k) := by omega
        simp [hij, hgt]

/-- **Baker's theorem** (`main.tex:287`): two p-strings have equal previous encodings iff they
parameterized-match. -/
theorem prevEncode_eq_iff_pmatch {x y : List (PSym α β)} :
    prevEncode x = prevEncode y ↔ PMatch x y := by
  constructor
  · intro hprev
    have hlen : x.length = y.length := by
      have := congrArg List.length hprev
      simpa [length_prevEncode] using this
    have hpat : ∀ (i : ℕ) (hi : i < x.length),
        (∀ c, x[i] = .static c ↔ y[i]'(hlen ▸ hi) = .static c) ∧
        (∀ j (hj : j < i), x[i] = x[j] ↔ y[i]'(hlen ▸ hi) = y[j]'(by omega)) := by
      intro i
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        intro hi
        have hprev_i : prevSymAt x i hi = prevSymAt y i (hlen ▸ hi) := by
          have hget : (prevEncode x)[i]'(by rw [length_prevEncode]; exact hi) =
              (prevEncode y)[i]'(by rw [length_prevEncode]; omega) := by
            have := congrArg (fun l => l[i]?) hprev
            rw [List.getElem?_eq_getElem (by rw [length_prevEncode]; exact hi),
              List.getElem?_eq_getElem (by rw [length_prevEncode]; omega)] at this
            exact Option.some.inj this
          rw [getElem_prevEncode, getElem_prevEncode] at hget
          exact hget
        have hstatic : ∀ c, x[i] = .static c ↔ y[i]'(hlen ▸ hi) = .static c := by
          intro c
          cases hxi : x[i] <;> cases hyi : y[i]'(hlen ▸ hi) <;>
            simp only [prevSymAt, hxi, hyi] at hprev_i
          · simp
          · cases h1 : lastParamPosBefore x _ i <;> rw [h1] at hprev_i <;> cases hprev_i
          · cases h2 : lastParamPosBefore y _ i <;> rw [h2] at hprev_i <;> cases hprev_i
          · simp only [PrevSym.static.injEq] at hprev_i
            simp [hprev_i]
        refine ⟨hstatic, fun j hj => ?_⟩
        cases hxi : x[i] with
        | static c =>
          have hyi : y[i]'(hlen ▸ hi) = .static c := (hstatic c).mp hxi
          rw [hyi]
          have hxj_static := (ih j hj (by omega)).1 c
          constructor
          · intro h; exact (hxj_static.mp h.symm).symm
          · intro h; exact (hxj_static.mpr h.symm).symm
        | param px =>
          cases hyi : y[i]'(hlen ▸ hi) with
          | static c =>
            have := (hstatic c).mpr hyi
            rw [hxi] at this; cases this
          | param py =>
            simp only [prevSymAt, hxi, hyi] at hprev_i
            cases hlastx : lastParamPosBefore x px i with
            | none =>
              cases hlasty : lastParamPosBefore y py i with
              | none =>
                have hnx := lastParamPosBefore_eq_none_iff.mp hlastx j hj (by omega)
                have hny := lastParamPosBefore_eq_none_iff.mp hlasty j hj (by omega)
                exact iff_of_false (fun h => hnx h.symm) (fun h => hny h.symm)
              | some jy =>
                have hjylt : jy < i := (lastParamPosBefore_eq_some_iff.mp hlasty).1
                simp only [hlastx, hlasty, PrevSym.dist.injEq] at hprev_i
                omega
            | some jx =>
              cases hlasty : lastParamPosBefore y py i with
              | none =>
                have hjxlt : jx < i := (lastParamPosBefore_eq_some_iff.mp hlastx).1
                simp only [hlastx, hlasty, PrevSym.dist.injEq] at hprev_i
                omega
              | some jy =>
                obtain ⟨hjxlt, hjxlen, hwx, hnonex⟩ := lastParamPosBefore_eq_some_iff.mp hlastx
                obtain ⟨hjylt, hjylen, hwy, hnoney⟩ := lastParamPosBefore_eq_some_iff.mp hlasty
                simp only [hlastx, hlasty, PrevSym.dist.injEq] at hprev_i
                have hjxy : jx = jy := by omega
                subst hjxy
                rcases lt_trichotomy j jx with hlt | rfl | hgt
                · have ihj := (ih jx hjxlt (by omega)).2 j hlt
                  rw [hwx, hwy] at ihj
                  exact ihj
                · exact iff_of_true hwx.symm hwy.symm
                · exact iff_of_false
                    (fun h => hnonex j hgt hj (by omega) h.symm)
                    (fun h => hnoney j hgt hj (by omega) h.symm)
    have heq_iff : ∀ (i j : ℕ) (hi : i < x.length) (hj : j < x.length),
        x[i] = x[j] ↔ y[i]'(hlen ▸ hi) = y[j]'(hlen ▸ hj) := by
      intro i j hi hj
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · exact (hpat i hi).2 j hlt
      · exact iff_of_true rfl rfl
      · simpa only [eq_comm] using (hpat j hj).2 i hgt
    let Sy : Finset α := (List.finRange y.length).filterMap (fun i =>
      match y[i.val] with | .param p => some p | .static _ => none) |>.toFinset
    let Sx : Finset α := (List.finRange x.length).filterMap (fun i =>
      match x[i.val] with | .param p => some p | .static _ => none) |>.toFinset
    have hmemSy : ∀ p : α, p ∈ Sy ↔ ∃ (i : ℕ) (hi : i < x.length),
        y[i]'(hlen ▸ hi) = .param p := by
      intro p
      simp only [Sy, List.mem_toFinset, List.mem_filterMap, List.mem_finRange, true_and]
      constructor
      · rintro ⟨⟨i, hi⟩, h⟩
        cases hyi : y[i] with
        | param q =>
          simp only [hyi, Option.some.injEq] at h
          subst h; exact ⟨i, hlen.symm ▸ hi, hyi⟩
        | static c => simp [hyi] at h
      · rintro ⟨i, hi, hyi⟩
        exact ⟨⟨i, hlen ▸ hi⟩, by simp [hyi]⟩
    have hmemSx : ∀ p : α, p ∈ Sx ↔ ∃ (i : ℕ) (hi : i < x.length), x[i] = .param p := by
      intro p
      simp only [Sx, List.mem_toFinset, List.mem_filterMap, List.mem_finRange, true_and]
      constructor
      · rintro ⟨⟨i, hi⟩, h⟩
        cases hxi : x[i] with
        | param q =>
          simp only [hxi, Option.some.injEq] at h
          subst h; exact ⟨i, hi, hxi⟩
        | static c => simp [hxi] at h
      · rintro ⟨i, hi, hxi⟩
        exact ⟨⟨i, hi⟩, by simp [hxi]⟩
    have hmapY : ∀ p : Sy, ∃ q : Sx, ∃ (i : ℕ) (hi : i < x.length),
        y[i]'(hlen ▸ hi) = .param p.1 ∧ x[i] = .param q.1 := by
      rintro ⟨p, hp⟩
      obtain ⟨i, hi, hyi⟩ := (hmemSy p).mp hp
      cases hxi : x[i] with
      | static c =>
        have := (hpat i hi).1 c |>.mp hxi
        rw [hyi] at this; cases this
      | param q =>
        exact ⟨⟨q, (hmemSx q).mpr ⟨i, hi, hxi⟩⟩, i, hi, hyi, hxi⟩
    have hmapX : ∀ q : Sx, ∃ p : Sy, ∃ (i : ℕ) (hi : i < x.length),
        y[i]'(hlen ▸ hi) = .param p.1 ∧ x[i] = .param q.1 := by
      rintro ⟨q, hq⟩
      obtain ⟨i, hi, hxi⟩ := (hmemSx q).mp hq
      cases hyi : y[i]'(hlen ▸ hi) with
      | static c =>
        have := (hpat i hi).1 c |>.mpr hyi
        rw [hxi] at this; cases this
      | param p =>
        exact ⟨⟨p, (hmemSy p).mpr ⟨i, hi, hyi⟩⟩, i, hi, hyi, hxi⟩
    choose fto hfto using hmapY
    choose finv hfinv using hmapX
    let e : Sy ≃ Sx :=
      { toFun := fto
        invFun := finv
        left_inv := fun p => by
          obtain ⟨i, hi, hyi, hxi⟩ := hfto p
          obtain ⟨j, hj, hyj, hxj⟩ := hfinv (fto p)
          have : y[i]'(hlen ▸ hi) = y[j]'(hlen ▸ hj) := (heq_iff i j hi hj).mp (hxi.trans hxj.symm)
          rw [hyi, hyj] at this
          exact Subtype.ext (PSym.param.inj this).symm
        right_inv := fun q => by
          obtain ⟨i, hi, hyi, hxi⟩ := hfinv q
          obtain ⟨j, hj, hyj, hxj⟩ := hfto (finv q)
          have : x[i] = x[j] := (heq_iff i j hi hj).mpr (hyi.trans hyj.symm)
          rw [hxi, hxj] at this
          exact Subtype.ext (PSym.param.inj this).symm }
    obtain ⟨g, hg⟩ := exists_perm_extending_finset_equiv e
    rw [pmatch_iff_perm_param]
    refine ⟨g, List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ => ?_⟩
    rw [List.getElem_map]
    cases hyi : y[i]'(by simpa using hi₂) with
    | static c =>
      rw [PSym.rename_static]
      exact (hpat i hi₁).1 c |>.mpr hyi
    | param p =>
      rw [PSym.rename_param]
      have hp : p ∈ Sy := (hmemSy p).mpr ⟨i, hi₁, hyi⟩
      rw [hg p hp]
      obtain ⟨j, hj, hyj, hxj⟩ := hfto ⟨p, hp⟩
      have : x[i] = x[j] := (heq_iff i j hi₁ hj).mpr (hyi.trans hyj.symm)
      exact this.trans hxj
  · intro hpm
    obtain ⟨g, rfl⟩ := pmatch_iff_perm_param.mp hpm
    exact prevEncode_map_rename y g

/-- Under the standing end-marker assumption, the `prev`-encoded suffixes of `T` are prefix-free:
no suffix's `prev` encoding is a prefix of a distinct suffix's `prev` encoding. -/
theorem not_prevEncode_drop_prefix_of_ne [LinearOrder β] {T : List (PSym α β)} {dollar : β}
    (hend : HasEndMarker T dollar) {i j : ℕ} (hi : i < T.length) (hj : j < T.length)
    (hij : i ≠ j) :
    ¬ (prevEncode (T.drop i) <+: prevEncode (T.drop j)) := by
  intro hpref
  have hlen : (prevEncode (T.drop i)).length ≤ (prevEncode (T.drop j)).length :=
    hpref.length_le
  simp only [length_prevEncode, List.length_drop] at hlen
  have hpos : T.length - 1 - i < (prevEncode (T.drop i)).length := by
    simp only [length_prevEncode, List.length_drop]; omega
  have hget := hpref.getElem hpos
  have hi_idx : i + (T.length - 1 - i) = T.length - 1 := by omega
  have hj_idx : j + (T.length - 1 - i) < T.length - 1 := by omega
  rw [getElem_prevEncode, getElem_prevEncode] at hget
  simp only [prevSymAt, List.getElem_drop, hi_idx, hend.last_eq] at hget
  have hne := hend.unique_at_end (j + (T.length - 1 - i)) hj_idx
  cases hTj : T[j + (T.length - 1 - i)]'(by omega) with
  | param x =>
    cases hlast : lastParamPosBefore (T.drop j) x (T.length - 1 - i) <;>
      simp [hTj, hlast] at hget
  | static c =>
    simp only [hTj, PrevSym.static.injEq] at hget
    exact hne (by rw [hTj, hget])

/-- Characterization of PPM occurrences via prefixes of `prev`-encoded suffixes. -/
theorem isPPMOccurrence_iff_prevEncode_prefix {T P : List (PSym α β)} {i : ℕ}
    (hP : 0 < P.length) :
    IsPPMOccurrence T P i ↔ i < T.length ∧ prevEncode P <+: prevEncode (T.drop i) := by
  constructor
  · rintro ⟨hle, hpm⟩
    refine ⟨by omega, ?_⟩
    rw [List.prefix_iff_eq_take, ← prevEncode_take, length_prevEncode]
    exact (prevEncode_eq_iff_pmatch.mpr hpm).symm
  · rintro ⟨hi, hpref⟩
    have hlen : P.length ≤ T.length - i := by
      have := hpref.length_le
      simpa only [length_prevEncode, List.length_drop] using this
    refine ⟨by omega, prevEncode_eq_iff_pmatch.mp ?_⟩
    rw [prevEncode_take]
    rw [List.prefix_iff_eq_take, length_prevEncode] at hpref
    exact hpref.symm

end PrevEncode

end Papers.arxiv_2012_10092
