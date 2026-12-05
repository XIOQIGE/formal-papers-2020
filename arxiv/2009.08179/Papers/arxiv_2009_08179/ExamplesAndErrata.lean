/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. K. Sen, S. K. Maity, Sumanta Das, "The
   endomorphism semiring of a commutative inverse semigroup", arXiv:2009.08179v1,
   https://arxiv.org/abs/2009.08179v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
module

public import Papers.arxiv_2009_08179.MonolithAndSimplicity
public import Papers.arxiv_2009_08179.MonoidHemiring
public import Mathlib.Data.ZMod.Basic

/-!
# Examples, Counterexamples, and Joint Non-Vacuity Witnesses

Formalization of Example 2.4 (`arXiv:2009.08179v1`, Section 2), explicit counterexamples on
genuine commutative inverse semigroups/monoids for the four formalization notes in
`arXiv:2009.08179v1`, and joint non-vacuity witnesses verifying that all hypotheses of
Theorems 2.12, 3.1, 3.4, and 4.6 are simultaneously satisfied on nontrivial commutative inverse
semigroups and monoids.

## Main declarations

- `Papers.arxiv_2009_08179.Ex24Semigroup`: the direct product `(ℤ₃, ·) × ({0, 1}, ·)` from
  Example 2.4, its 4 idempotents, its 9 listed endomorphisms `ex24End1`–`ex24End9`, and a 10th
  endomorphism `ex24End10(x, y) = (x², 0)` agreeing with `ex24End7` on all idempotents.
- `Papers.arxiv_2009_08179.IntMinSemigroup`: `(ℤ, min)` showing Definition 2.9 without the
  diagonal fails reflexivity at `1`.
- `Papers.arxiv_2009_08179.not_isSimpleAlgebra_monolithSubsemiring_unit`: `G = Unit`
  (`|E(G)| = 1`) showing Section 3 simplicity requires `|E(G)| ≥ 2`.
- `Papers.arxiv_2009_08179.ZMod2WithTop`: `ℤ₂ ∪ {∞}` showing Lemma 4.2's `τ_{0,∞}` fails to be
  infinite in `End_0(G)` when `0` has nontrivial units.
- `Papers.arxiv_2009_08179.BoolSemilat`: two-element Boolean semilattice `(Bool, ||, false)`
  jointly satisfying all main theorems of Sections 2, 3, and 4.

## Source correspondence

- `main.tex` (`arXiv:2009.08179v1`):
  - Example 2.4 (lines 107–131): `Ex24Semigroup`, `ex24_not_isSeparatedByIdempotents`.
  - Definition 2.9 (lines 164–170): `unrepairedConL_not_refl_intMin`.
  - Theorem 3.1, Corollaries 3.2–3.3, Theorem 3.4 (lines 219–245):
    `not_isSimpleAlgebra_monolithSubsemiring_unit`,
    `not_isSimpleAlgebra_idemSemigroupEnd_unit`.
  - Lemma 4.2 (lines 265, 322–336):
    `not_isInfiniteElem_zeroStepEnd_zmod2WithTop`.
-/

public section

namespace Papers.arxiv_2009_08179

open scoped Papers.arxiv_2009_08179

/-! ### 1. Example 2.4 and Counterexample to Its Enumeration and Separation Claim -/

/-- Additive carrier for `(ℤ₃, ·) × ({0, 1}, ·)` from Example 2.4 (`main.tex`, lines 107–108). -/
@[ext]
structure Ex24Semigroup where
  /-- First coordinate in `(ℤ₃, ·)`. -/
  fst : ZMod 3
  /-- Second coordinate in `({0, 1}, ·)`. -/
  snd : Bool
  deriving DecidableEq

namespace Ex24Semigroup

instance : Add Ex24Semigroup where
  add a b := ⟨a.fst * b.fst, a.snd && b.snd⟩

instance : Neg Ex24Semigroup where
  neg a := a

instance : Sub Ex24Semigroup where
  sub a b := a + -b

instance : AddInverseSemigroup Ex24Semigroup where
  add_assoc a b c := by
    ext
    · exact mul_assoc a.fst b.fst c.fst
    · exact Bool.and_assoc a.snd b.snd c.snd
  sub_eq_add_neg _ _ := rfl
  neg_neg _ := rfl
  neg_add_rev a b := by
    ext
    · exact mul_comm a.fst b.fst
    · exact Bool.and_comm a.snd b.snd
  add_neg_add_self a := by
    rcases a with ⟨x, y⟩
    fin_cases x <;> cases y <;> decide
  add_comm_of_idempotent {a b} _ _ := by
    ext
    · exact mul_comm a.fst b.fst
    · exact Bool.and_comm a.snd b.snd

instance : Std.Commutative (α := Ex24Semigroup) (· + ·) where
  comm a b := by
    ext
    · exact mul_comm a.fst b.fst
    · exact Bool.and_comm a.snd b.snd

/-- The 4 idempotents of `Ex24Semigroup`: `(0, false), (0, true), (1, false), (1, true)`. -/
lemma mem_idempotents_iff (e : Ex24Semigroup) :
    e ∈ AddInverseSemigroup.idempotents Ex24Semigroup ↔
      e ∈ ({⟨0, false⟩, ⟨0, true⟩, ⟨1, false⟩, ⟨1, true⟩} : Set Ex24Semigroup) := by
  change e + e = e ↔ _
  rcases e with ⟨x, y⟩
  fin_cases x <;> cases y <;> decide

/-- Endomorphism `f₁(x, y) = (0, 0)` in Example 2.4. -/
def ex24End1 : SemigroupEnd Ex24Semigroup :=
  SemigroupEnd.mk' (fun _ ↦ ⟨0, false⟩) fun _ _ ↦ rfl

/-- Endomorphism `f₂(x, y) = (0, 1)` in Example 2.4. -/
def ex24End2 : SemigroupEnd Ex24Semigroup :=
  SemigroupEnd.mk' (fun _ ↦ ⟨0, true⟩) fun _ _ ↦ rfl

/-- Endomorphism `f₃(x, y) = (1, 0)` in Example 2.4. -/
def ex24End3 : SemigroupEnd Ex24Semigroup :=
  SemigroupEnd.mk' (fun _ ↦ ⟨1, false⟩) fun _ _ ↦ rfl

/-- Endomorphism `f₄(x, y) = (1, 1)` in Example 2.4. -/
def ex24End4 : SemigroupEnd Ex24Semigroup :=
  SemigroupEnd.mk' (fun _ ↦ ⟨1, true⟩) fun _ _ ↦ rfl

/-- Endomorphism `f₅(x, y) = (0, y)` in Example 2.4. -/
def ex24End5 : SemigroupEnd Ex24Semigroup :=
  SemigroupEnd.mk' (fun p ↦ ⟨0, p.snd⟩) fun _ _ ↦ rfl

/-- Endomorphism `f₆(x, y) = (1, y)` in Example 2.4. -/
def ex24End6 : SemigroupEnd Ex24Semigroup :=
  SemigroupEnd.mk' (fun p ↦ ⟨1, p.snd⟩) fun _ _ ↦ rfl

/-- Endomorphism `f₇(x, y) = (x, 0)` in Example 2.4. -/
def ex24End7 : SemigroupEnd Ex24Semigroup :=
  SemigroupEnd.mk' (fun p ↦ ⟨p.fst, false⟩) fun _ _ ↦ rfl

/-- Endomorphism `f₈(x, y) = (x, 1)` in Example 2.4. -/
def ex24End8 : SemigroupEnd Ex24Semigroup :=
  SemigroupEnd.mk' (fun p ↦ ⟨p.fst, true⟩) fun _ _ ↦ rfl

/-- Endomorphism `f₉(x, y) = (x, y)` in Example 2.4. -/
def ex24End9 : SemigroupEnd Ex24Semigroup :=
  SemigroupEnd.mk' (fun p ↦ p) fun _ _ ↦ rfl

/-- Tenth endomorphism `g(x, y) = (x², 0)` omitted from the 9-element list in Example 2.4. -/
def ex24End10 : SemigroupEnd Ex24Semigroup :=
  SemigroupEnd.mk' (fun p ↦ ⟨p.fst * p.fst, false⟩) fun a b ↦ by
    ext
    · change (a.fst * b.fst) * (a.fst * b.fst) = (a.fst * a.fst) * (b.fst * b.fst)
      exact mul_mul_mul_comm a.fst b.fst a.fst b.fst
    · rfl

/-- `ex24End10` is distinct from all 9 endomorphisms `f₁`–`f₉` listed in Example 2.4. -/
theorem ex24End10_not_mem_listed :
    ex24End10 ∉ ({ex24End1, ex24End2, ex24End3, ex24End4, ex24End5,
      ex24End6, ex24End7, ex24End8, ex24End9} : Set (SemigroupEnd Ex24Semigroup)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro (h | h | h | h | h | h | h | h | h)
  · exact absurd (congrArg (fun f ↦ (f ⟨1, false⟩).fst) h) (by decide)
  · exact absurd (congrArg (fun f ↦ (f ⟨1, false⟩).fst) h) (by decide)
  · exact absurd (congrArg (fun f ↦ (f ⟨0, false⟩).fst) h) (by decide)
  · exact absurd (congrArg (fun f ↦ (f ⟨0, false⟩).fst) h) (by decide)
  · exact absurd (congrArg (fun f ↦ (f ⟨1, false⟩).fst) h) (by decide)
  · exact absurd (congrArg (fun f ↦ (f ⟨0, false⟩).fst) h) (by decide)
  · exact absurd (congrArg (fun f ↦ (f ⟨2, false⟩).fst) h) (by decide)
  · exact absurd (congrArg (fun f ↦ (f ⟨2, false⟩).fst) h) (by decide)
  · exact absurd (congrArg (fun f ↦ (f ⟨2, false⟩).fst) h) (by decide)

/-- `ex24End10` and `ex24End7` are distinct endomorphisms that agree on every idempotent of
`Ex24Semigroup`, refuting Example 2.4's claim that every `≥ 2`-element subset of `End(G)` is
separated by idempotents. -/
theorem ex24_not_isSeparatedByIdempotents :
    ¬ IsSeparatedByIdempotents ({ex24End7, ex24End10} : Set (SemigroupEnd Ex24Semigroup)) := by
  rintro ⟨_, hsep⟩
  have hne : ex24End7 ≠ ex24End10 := fun h ↦
    absurd (congrArg (fun f ↦ (f ⟨2, false⟩).fst) h) (by decide)
  rcases hsep (Set.mem_insert ex24End7 _)
    (Set.mem_insert_of_mem _ (Set.mem_singleton ex24End10)) hne with ⟨e, he, hfe⟩
  rw [mem_idempotents_iff] at he
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with rfl | rfl | rfl | rfl <;> exact hfe rfl

end Ex24Semigroup

/-! ### 2. Counterexample to Definition 2.9 Without the Diagonal -/

/-- The unrepaired relation `R_L^{raw}` of Definition 2.9 (`main.tex`, lines 164–170), which omits
the diagonal `f = g`. -/
def UnrepairedConL (G : Type*) [AddInverseSemigroup G] [Std.Commutative (α := G) (· + ·)]
    (f g : SemigroupEnd G) : Prop :=
  (∃ a : G, ∀ x : G, QuasiLE a (f x)) ∧ (∃ b : G, ∀ x : G, QuasiLE b (g x))

/-- Additive semilattice `(ℤ, min)` with `-a = a`. -/
@[ext]
structure IntMinSemigroup where
  /-- Underlying integer. -/
  val : ℤ

namespace IntMinSemigroup

instance : Add IntMinSemigroup where
  add a b := ⟨min a.val b.val⟩

instance : Neg IntMinSemigroup where
  neg a := a

instance : Sub IntMinSemigroup where
  sub a b := a + -b

instance : AddInverseSemigroup IntMinSemigroup where
  add_assoc a b c := by ext; exact min_assoc a.val b.val c.val
  sub_eq_add_neg _ _ := rfl
  neg_neg _ := rfl
  neg_add_rev a b := by ext; exact min_comm a.val b.val
  add_neg_add_self a := by
    ext
    change min (min a.val a.val) a.val = a.val
    simp
  add_comm_of_idempotent {a b} _ _ := by ext; exact min_comm a.val b.val

instance : Std.Commutative (α := IntMinSemigroup) (· + ·) where
  comm a b := by ext; exact min_comm a.val b.val

/-- Definition 2.9 without the diagonal fails reflexivity at `1 : SemigroupEnd IntMinSemigroup`
because `(ℤ, min)` has no `≤_q`-lower bound. -/
theorem unrepairedConL_not_refl_intMin :
    ¬ UnrepairedConL IntMinSemigroup (1 : SemigroupEnd IntMinSemigroup) 1 := by
  rintro ⟨⟨a, ha⟩, _⟩
  let y : IntMinSemigroup := ⟨a.val + 1⟩
  have h : (a + -a) + (y + -y) = y + -y := quasiLE_iff_idem.mp (ha y)
  have hval := congrArg IntMinSemigroup.val h
  change min (min a.val a.val) (min (a.val + 1) (a.val + 1)) = min (a.val + 1) (a.val + 1) at hval
  simp only [min_self] at hval
  have hle : a.val + 1 ≤ a.val := min_eq_right_iff.mp hval
  omega

end IntMinSemigroup

/-! ### 3. Counterexample to Section 3 When `|E(G)| = 1` -/

/-- Local additive inverse semigroup structure on the trivial monoid `Unit`. -/
local instance : AddInverseSemigroup Unit where
  sub_eq_add_neg _ _ := rfl
  neg_neg _ := rfl
  neg_add_rev _ _ := rfl
  add_neg_add_self _ := rfl
  add_comm_of_idempotent _ _ := rfl

local instance : Std.Commutative (α := Unit) (· + ·) where
  comm _ _ := rfl

/-- When `G = Unit` (`|E(G)| = 1`), `M_G` is a singleton and therefore not simple, showing that
Theorem 3.4 requires `|E(G)| ≥ 2`. -/
theorem not_isSimpleAlgebra_monolithSubsemiring_unit :
    ¬ IsSimpleAlgebra (monolithSubsemiring Unit) := by
  rintro ⟨hN, _⟩
  rcases exists_pair_ne (monolithSubsemiring Unit) with ⟨f, g, hne⟩
  apply hne
  ext ⟨⟩

/-- When `G = Unit` (`|E(G)| = 1`), `End(E(G))` is a singleton and therefore not simple, showing
that Theorem 3.1 and Corollaries 3.2–3.3 require `|E(G)| ≥ 2`. -/
theorem not_isSimpleAlgebra_idemSemigroupEnd_unit :
    ¬ IsSimpleAlgebra (SemigroupEnd (AddInverseSemigroup.idempotents Unit)) := by
  rintro ⟨hN, _⟩
  rcases exists_pair_ne (SemigroupEnd (AddInverseSemigroup.idempotents Unit)) with ⟨f, g, hne⟩
  apply hne
  ext ⟨⟨⟩, _⟩

/-! ### 4. Counterexample to Lemma 4.2's Last Claim When `0` Has Nontrivial Units -/

/-- The commutative inverse monoid `ℤ₂ ∪ {∞}`, modeled as a wrapper around `Option (ZMod 2)` with
`⟨some 0⟩` as identity `0`, `⟨some 1⟩` as an order-`2` unit, and `⟨none⟩` as absorbing element
`∞`. -/
@[ext]
structure ZMod2WithTop where
  /-- Underlying value in `ℤ₂ ∪ {∞}`, where `none` represents `∞`. -/
  val : Option (ZMod 2)
  deriving DecidableEq

namespace ZMod2WithTop

/-- Addition on `ℤ₂ ∪ {∞}` with `⟨none⟩` absorbing. -/
def addOp : ZMod2WithTop → ZMod2WithTop → ZMod2WithTop
  | ⟨some a⟩, ⟨some b⟩ => ⟨some (a + b)⟩
  | _, _ => ⟨none⟩

instance : Add ZMod2WithTop where
  add := addOp

instance : Zero ZMod2WithTop where
  zero := ⟨some 0⟩

instance : Neg ZMod2WithTop where
  neg x := x

instance : Sub ZMod2WithTop where
  sub a b := a + -b

private lemma add_some (a b : ZMod 2) :
    (⟨some a⟩ : ZMod2WithTop) + ⟨some b⟩ = ⟨some (a + b)⟩ := rfl

private lemma add_none_left (x : ZMod2WithTop) :
    (⟨none⟩ : ZMod2WithTop) + x = ⟨none⟩ := by
  rcases x with _ | _ <;> rfl

private lemma add_none_right (x : ZMod2WithTop) :
    x + (⟨none⟩ : ZMod2WithTop) = ⟨none⟩ := by
  rcases x with _ | _ <;> rfl

instance : AddInverseSemigroup ZMod2WithTop where
  add_assoc a b c := by
    rcases a with _ | a
    · simp only [add_none_left]
    · rcases b with _ | b
      · simp only [add_none_right, add_none_left]
      · rcases c with _ | c
        · simp only [add_none_right]
        · simp only [add_some, add_assoc]
  sub_eq_add_neg _ _ := rfl
  neg_neg _ := rfl
  neg_add_rev a b := by
    change a + b = b + a
    rcases a with _ | a
    · simp only [add_none_left, add_none_right]
    · rcases b with _ | b
      · simp only [add_none_right, add_none_left]
      · simp only [add_some, add_comm]
  add_neg_add_self a := by
    rcases a with ⟨_ | x⟩
    · rfl
    · fin_cases x <;> decide
  add_comm_of_idempotent {a b} _ _ := by
    rcases a with _ | a
    · simp only [add_none_left, add_none_right]
    · rcases b with _ | b
      · simp only [add_none_right, add_none_left]
      · simp only [add_some, add_comm]

instance : Std.Commutative (α := ZMod2WithTop) (· + ·) where
  comm a b := by
    rcases a with _ | a
    · simp only [add_none_left, add_none_right]
    · rcases b with _ | b
      · simp only [add_none_right, add_none_left]
      · simp only [add_some, add_comm]

instance : Std.LawfulIdentity (α := ZMod2WithTop) (· + ·) 0 where
  left_id a := by
    rcases a with _ | a
    · rfl
    · change (⟨some 0⟩ : ZMod2WithTop) + ⟨some a⟩ = ⟨some a⟩
      simp only [add_some, zero_add]
  right_id a := by
    rcases a with _ | a
    · rfl
    · change (⟨some a⟩ : ZMod2WithTop) + ⟨some 0⟩ = ⟨some a⟩
      simp only [add_some, add_zero]

/-- `⟨none⟩` is an additive absorbing element of `ZMod2WithTop`. -/
lemma isAbsorbingElem_top : IsAbsorbingElem ZMod2WithTop ⟨none⟩ := by
  intro x
  rcases x with _ | _ <;> exact ⟨rfl, rfl⟩

/-- Counterexample to Lemma 4.2 (lines 265, 322–336): in `End_0(ℤ₂ ∪ {∞})`, `τ_{0,∞}` is not an
infinite element because `1 + (-1) = 0 ≤_q 0` gives `(1 + τ_{0,∞})(1) = 1 ≠ 0 = τ_{0,∞}(1)`. -/
theorem not_isInfiniteElem_zeroStepEnd_zmod2WithTop :
    ¬ IsInfiniteElem (zeroStepEnd (0 : ZMod2WithTop) ⟨none⟩) := by
  rw [isInfiniteElem_zeroStepEnd_iff isAbsorbingElem_top]
  push Not
  exact ⟨⟨some 1⟩, rfl, by decide⟩

end ZMod2WithTop

/-! ### 5. Joint Non-Vacuity Witness on a Nontrivial Semilattice Monoid -/

/-- The two-element Boolean semilattice `(Bool, ||, false)` with absorbing top element `true`. -/
@[ext]
structure BoolSemilat where
  /-- Underlying Boolean value. -/
  val : Bool
  deriving DecidableEq

namespace BoolSemilat

instance : Add BoolSemilat where
  add a b := ⟨a.val || b.val⟩

instance : Zero BoolSemilat where
  zero := ⟨false⟩

instance : Neg BoolSemilat where
  neg a := a

instance : Sub BoolSemilat where
  sub a b := a + -b

instance : AddInverseSemigroup BoolSemilat where
  add_assoc a b c := by ext; exact Bool.or_assoc a.val b.val c.val
  sub_eq_add_neg _ _ := rfl
  neg_neg _ := rfl
  neg_add_rev a b := by ext; exact Bool.or_comm a.val b.val
  add_neg_add_self a := by
    cases a with
    | mk b => cases b <;> rfl
  add_comm_of_idempotent {a b} _ _ := by ext; exact Bool.or_comm a.val b.val

instance : Std.Commutative (α := BoolSemilat) (· + ·) where
  comm a b := by ext; exact Bool.or_comm a.val b.val

instance : Std.LawfulIdentity (α := BoolSemilat) (· + ·) 0 where
  left_id a := by ext; exact Bool.false_or a.val
  right_id a := by ext; exact Bool.or_false a.val

/-- Every element of `BoolSemilat` is an idempotent, and `⟨false⟩ ≠ ⟨true⟩`. -/
lemma idempotents_nontrivial : (AddInverseSemigroup.idempotents BoolSemilat).Nontrivial :=
  ⟨⟨false⟩, rfl, ⟨true⟩, rfl, by decide⟩

/-- `⟨true⟩` is an absorbing element of `BoolSemilat`. -/
lemma isAbsorbingElem_true : IsAbsorbingElem BoolSemilat ⟨true⟩ := by
  intro x
  cases x with
  | mk b => cases b <;> exact ⟨rfl, rfl⟩

/-- `End(BoolSemilat)` is separated by idempotents (since every element is idempotent). -/
lemma isSeparatedByIdempotents_univ :
    IsSeparatedByIdempotents (Set.univ : Set (SemigroupEnd BoolSemilat)) := by
  refine ⟨⟨1, trivial, constEnd ⟨false⟩, trivial, fun h ↦ ?_⟩, fun f g _ _ hfg ↦ ?_⟩
  · exact absurd (congrArg (fun φ ↦ φ ⟨true⟩) h) (by decide)
  · by_contra hall
    push Not at hall
    apply hfg
    ext x
    exact congrArg BoolSemilat.val (hall x (by cases x with | mk b => cases b <;> rfl))

/-- Joint non-vacuity verification: on `BoolSemilat`, `End(G)` is subdirectly irreducible,
`M_G` is simple, `End(E(G))` is simple, and `End_0(G)` is congruence-simple. -/
theorem boolSemilat_joint_main_theorems :
    IsSubdirectlyIrreducible (SemigroupEnd BoolSemilat) ∧
    IsSimpleAlgebra (monolithSubsemiring BoolSemilat) ∧
    IsSimpleAlgebra (SemigroupEnd (AddInverseSemigroup.idempotents BoolSemilat)) ∧
    IsSimpleAlgebra (AddMonoid.End BoolSemilat) := by
  refine ⟨isSubdirectlyIrreducible_semigroupEnd idempotents_nontrivial
      isSeparatedByIdempotents_univ,
    isSimpleAlgebra_monolithSubsemiring idempotents_nontrivial, ?_, ?_⟩
  · rw [isSimpleAlgebra_idemSemigroupEnd_iff idempotents_nontrivial]
    refine ⟨⟨⟨⟨false⟩, rfl⟩, fun e ↦ ?_⟩, ⟨⟨true⟩, rfl⟩, fun e ↦ ?_⟩
    · rcases e with ⟨⟨b⟩, _⟩; cases b <;> rfl
    · rcases e with ⟨⟨b⟩, _⟩; cases b <;> rfl
  · refine isSimpleAlgebra_addMonoidEnd idempotents_nontrivial isAbsorbingElem_true ?_
    refine ⟨⟨toSemigroupEnd 1, ⟨1, rfl⟩, toSemigroupEnd 0, ⟨0, rfl⟩, fun h ↦ ?_⟩, ?_⟩
    · exact absurd (congrArg (fun φ ↦ φ ⟨true⟩) h) (by decide)
    · rintro _ _ ⟨φ, rfl⟩ ⟨ψ, rfl⟩ hne
      by_contra hall
      push Not at hall
      apply hne
      ext x
      exact congrArg BoolSemilat.val (hall x (by cases x with | mk b => cases b <;> rfl))

end BoolSemilat

end Papers.arxiv_2009_08179
