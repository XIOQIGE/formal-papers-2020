module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanija Mitrovic, Mahouton Norbert
   Hounkonnou, Marian Alexandru Baroni, "Theory of constructive semigroups with apartness --
   foundations, development and practice", arXiv:2008.11008 (v1),
   https://arxiv.org/abs/2008.11008v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2008_11008.Defs
public import Papers.arxiv_2008_11008.SemigroupsWithApartness
public import Papers.arxiv_2008_11008.SetQSP
public import Papers.arxiv_2008_11008.SetsWithApartness

import PaperLib.Meta.Linter.ForbidAxioms

/-!
# Concrete Examples and Non-Vacuity Witnesses

This module formalizes all six finite examples from Sections 3.1 and 3.2 of
Melanija Mitrović, Mahouton Norbert Hounkonnou, and Marian Alexandru Baroni,
*Theory of Constructive Semigroups with Apartness -- Foundations, Development and Practice*
(`arXiv:2008.11008v1`), together with the non-tightness witness for the transformation semigroup
`SEEndo` and intended-domain non-vacuity checks for the main quotient and isomorphism theorems.

All theorems and lemmas in this module are proved constructively without `Classical.choice`
(`@[constructive_zf]`).

## Main declarations

* `ThreeElem`, `threeApart`, `ex11_apartCompl_ssubset`, `ex11_not_isQDSubset` (`Example ex11`).
* `ex1Rel`, `ex1_relApartCompl_ssubset` (`Example ex1`).
* `cex1Rel2`, `cex1_part1`, `cex1_part2` (`Example cex-1`).
* `FiveElem`, `fiveApart`, `fiveTau`, `bhm_e3` (`Example bhm-e3`).
* `FiveElem.instSemigroup`, `ex_bhm1`, `ex2_not_complementPositive` (`Examples ex-bhm1`, `ex2`).
* `ThreeSemilattice`, `pcq1Apart`, `pcq1Tau`, `pcq1_example` (`Example pcq-1`).
* `seEndoApart_not_tight`: non-tightness of the apartness on `SEEndo` (Section 3.2).
* `nonvacuity_semigroup_qsp_and_iso`: joint non-vacuity witness for `cmrth3`, `mhb-c1`, and
  `cmrth4` on the 5-element semigroup with non-tight apartness (`FiveElem`).

## Source correspondence

* `8941-final.tex` (`arXiv:2008.11008v1`):
  - `Example ` (lines 1164--1169) and lines 1285--1287:
    `ex11_apartCompl_ssubset`, `ex11_not_isQDSubset`.
  - `Example ` (lines 1309--1315): `ex1_relApartCompl_ssubset`.
  - `Example ` (lines 1412--1428): `cex1_part1`, `cex1_part2`.
  - `Example ` (lines 1521--1533): `bhm_e3`.
  - Line 1879--1880 (non-tightness of `SEEndo` apartness): `seEndoApart_not_tight`.
  - `Example ` (lines 1967--1987) and `Example ` (lines 2010--2014):
    `ex_bhm1`, `ex2_not_complementPositive`.
  - `Example ` (lines 2017--2044): `pcq1_example`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2008_11008

/-! ### Examples `ex11`, `ex1`, and `cex-1` on `S = {a, b, c}` -/

/-- Three-element carrier `{a, b, c}` used in Examples `ex11`, `ex1`, and `cex-1`. -/
inductive ThreeElem : Type
  | a
  | b
  | c
  deriving DecidableEq

/-- Non-tight apartness on `ThreeElem`: `{(a, c), (c, a), (b, c), (c, b)}`. -/
def threeApart (x y : ThreeElem) : Prop :=
  (x = .c ∧ y ≠ .c) ∨ (x ≠ .c ∧ y = .c)

@[constructive_zf]
theorem threeApart_def (x y : ThreeElem) :
    threeApart x y = ((x = .c ∧ y ≠ .c) ∨ (x ≠ .c ∧ y = .c)) := by
  rw [threeApart]

@[simp, constructive_zf]
theorem threeApart_iff {x y : ThreeElem} :
    threeApart x y ↔ (x = .c ∧ y ≠ .c) ∨ (x ≠ .c ∧ y = .c) :=
  Iff.rfl

/-- `threeApart` is an apartness on `ThreeElem`. -/
@[constructive_zf]
theorem isApartness_threeApart : IsApartness threeApart where
  irrefl x h := by cases x <;> simp at h
  symm x y h := by cases x <;> cases y <;> simp at h ⊢
  cotrans x z h y := by cases x <;> cases y <;> cases z <;> simp at h ⊢

/-- `threeApart` is not tight: `a` and `b` are neither apart nor equal. -/
@[constructive_zf]
theorem not_tight_threeApart : ¬ IsTightApartness threeApart := by
  intro h
  have hab : ThreeElem.a = ThreeElem.b := h.tight (by simp)
  cases hab

/-- Example `ex11` (first part): for `Y = {a}` in `(ThreeElem, threeApart)`, the apartness
complement `~Y = {c}` is a proper subset of the logical complement `Yᶜ = {b, c}`. -/
@[constructive_zf]
theorem ex11_apartCompl_ssubset :
    apartCompl threeApart ({ThreeElem.a} : Set ThreeElem) = {ThreeElem.c} ∧
      ({ThreeElem.a} : Set ThreeElem)ᶜ = {ThreeElem.b, ThreeElem.c} ∧
      apartCompl threeApart ({ThreeElem.a} : Set ThreeElem) ⊆ ({ThreeElem.a} : Set ThreeElem)ᶜ ∧
      ¬ ({ThreeElem.a} : Set ThreeElem)ᶜ ⊆
        apartCompl threeApart ({ThreeElem.a} : Set ThreeElem) := by
  have h1 : apartCompl threeApart ({ThreeElem.a} : Set ThreeElem) = {ThreeElem.c} := by
    ext x
    cases x <;> simp
  have h2 : ({ThreeElem.a} : Set ThreeElem)ᶜ = {ThreeElem.b, ThreeElem.c} := by
    ext x
    cases x <;> simp
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h1, h2]
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    simp [hx]
  · rw [h1, h2]
    intro hsub
    have hb : ThreeElem.b ∈ ({ThreeElem.b, ThreeElem.c} : Set ThreeElem) := by simp
    have := hsub hb
    simp at this

/-- Example `ex11` (lines 1285--1287): `Y = {a}` is not a qd-subset of `(ThreeElem, threeApart)`. -/
@[constructive_zf]
theorem ex11_not_isQDSubset : ¬ IsQDSubset threeApart ({ThreeElem.a} : Set ThreeElem) := by
  intro hqd
  rcases isQDSubset_iff.mp hqd .b .a (Set.mem_singleton _) with h1 | h2
  · simp at h1
  · simp at h2

/-- Relation `α = {(a, c), (c, a)}` on `ThreeElem` from Examples `ex1` and `cex-1`(1). -/
def ex1Rel (x y : ThreeElem) : Prop :=
  (x = .a ∧ y = .c) ∨ (x = .c ∧ y = .a)

@[constructive_zf]
theorem ex1Rel_def (x y : ThreeElem) :
    ex1Rel x y = ((x = .a ∧ y = .c) ∨ (x = .c ∧ y = .a)) := by
  rw [ex1Rel]

@[simp, constructive_zf]
theorem ex1Rel_iff {x y : ThreeElem} :
    ex1Rel x y ↔ (x = .a ∧ y = .c) ∨ (x = .c ∧ y = .a) :=
  Iff.rfl

/-- Example `ex1`: for `α = {(a, c), (c, a)}`, `~α = {(a,a), (b,b), (c,c), (a,b), (b,a)}` is a
proper subset of `¬α` (witnessed by `(b, c) ∈ ¬α \ ~α`). -/
@[constructive_zf]
theorem ex1_relApartCompl_ssubset :
    (∀ x y : ThreeElem,
      relApartCompl threeApart ex1Rel x y ↔
        (x = .a ∧ y = .a) ∨ (x = .b ∧ y = .b) ∨ (x = .c ∧ y = .c) ∨
        (x = .a ∧ y = .b) ∨ (x = .b ∧ y = .a)) ∧
    relGraph (relApartCompl threeApart ex1Rel) ⊆ (relGraph ex1Rel)ᶜ ∧
    ¬ (relGraph ex1Rel)ᶜ ⊆ relGraph (relApartCompl threeApart ex1Rel) := by
  have hchar : ∀ x y : ThreeElem,
      relApartCompl threeApart ex1Rel x y ↔
        (x = .a ∧ y = .a) ∨ (x = .b ∧ y = .b) ∨ (x = .c ∧ y = .c) ∨
        (x = .a ∧ y = .b) ∨ (x = .b ∧ y = .a) := by
    intro x y
    rw [relApartCompl_iff]
    constructor
    · intro h
      cases x <;> cases y
      · simp
      · simp
      · exfalso
        have hbad := h .a .c (Or.inl ⟨rfl, rfl⟩)
        simp at hbad
      · simp
      · simp
      · exfalso
        have hbad := h .a .c (Or.inl ⟨rfl, rfl⟩)
        simp at hbad
      · exfalso
        have hbad := h .c .a (Or.inr ⟨rfl, rfl⟩)
        simp at hbad
      · exfalso
        have hbad := h .c .a (Or.inr ⟨rfl, rfl⟩)
        simp at hbad
      · simp
    · intro h u v huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases x <;> cases y <;> simp at h ⊢
      · cases x <;> cases y <;> simp at h ⊢
  refine ⟨hchar, ?_, ?_⟩
  · intro ⟨x, y⟩ hxy
    simp only [mem_relGraph_iff, Set.mem_compl_iff] at hxy ⊢
    intro hal
    have := (relApartCompl_iff.mp hxy) x y hal
    exact this.elim (isApartness_threeApart.irrefl x) (isApartness_threeApart.irrefl y)
  · intro hsub
    have hbc : (ThreeElem.b, ThreeElem.c) ∈ (relGraph ex1Rel)ᶜ := by simp
    have hsim := hsub hbc
    rw [mem_relGraph_iff, hchar] at hsim
    simp at hsim

/-- Example `cex-1`(1): `α = {(a, c), (c, a)}` is strongly irreflexive and symmetric, not
co-transitive, yet its apartness complement `~α` is transitive. -/
@[constructive_zf]
theorem cex1_part1 :
    IsStronglyIrrefl threeApart ex1Rel ∧
    (∀ x y : ThreeElem, ex1Rel x y → ex1Rel y x) ∧
    ¬ IsCoTransitive ex1Rel ∧
    (∀ x y z : ThreeElem,
      relApartCompl threeApart ex1Rel x y →
      relApartCompl threeApart ex1Rel y z →
      relApartCompl threeApart ex1Rel x z) := by
  have hchar := ex1_relApartCompl_ssubset.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isStronglyIrrefl_iff]
    intro x y h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · intro x y h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  · intro hcotr
    have h := isCoTransitive_iff.mp hcotr (Or.inl ⟨rfl, rfl⟩ : ex1Rel .a .c) .b
    simp at h
  · intro x y z hxy hyz
    rw [hchar] at hxy hyz ⊢
    cases x <;> cases y <;> cases z <;> simp at hxy hyz ⊢

/-- Non-symmetric relation `α₂ = {(a, c), (c, a), (b, c)}` from Example `cex-1`(2). -/
def cex1Rel2 (x y : ThreeElem) : Prop :=
  (x = .a ∧ y = .c) ∨ (x = .c ∧ y = .a) ∨ (x = .b ∧ y = .c)

@[constructive_zf]
theorem cex1Rel2_def (x y : ThreeElem) :
    cex1Rel2 x y = ((x = .a ∧ y = .c) ∨ (x = .c ∧ y = .a) ∨ (x = .b ∧ y = .c)) := by
  rw [cex1Rel2]

@[simp, constructive_zf]
theorem cex1Rel2_iff {x y : ThreeElem} :
    cex1Rel2 x y ↔ (x = .a ∧ y = .c) ∨ (x = .c ∧ y = .a) ∨ (x = .b ∧ y = .c) :=
  Iff.rfl

/-- Example `cex-1`(2): `α₂ = {(a, c), (c, a), (b, c)}` is strongly irreflexive, non-symmetric,
not co-transitive, yet its apartness complement `~α₂` equals
`{(a,a), (b,b), (c,c), (a,b), (b,a)}` and is transitive. -/
@[constructive_zf]
theorem cex1_part2 :
    IsStronglyIrrefl threeApart cex1Rel2 ∧
    ¬ (∀ x y : ThreeElem, cex1Rel2 x y → cex1Rel2 y x) ∧
    ¬ IsCoTransitive cex1Rel2 ∧
    (∀ x y : ThreeElem,
      relApartCompl threeApart cex1Rel2 x y ↔
        (x = .a ∧ y = .a) ∨ (x = .b ∧ y = .b) ∨ (x = .c ∧ y = .c) ∨
        (x = .a ∧ y = .b) ∨ (x = .b ∧ y = .a)) ∧
    (∀ x y z : ThreeElem,
      relApartCompl threeApart cex1Rel2 x y →
      relApartCompl threeApart cex1Rel2 y z →
      relApartCompl threeApart cex1Rel2 x z) := by
  have hchar : ∀ x y : ThreeElem,
      relApartCompl threeApart cex1Rel2 x y ↔
        (x = .a ∧ y = .a) ∨ (x = .b ∧ y = .b) ∨ (x = .c ∧ y = .c) ∨
        (x = .a ∧ y = .b) ∨ (x = .b ∧ y = .a) := by
    intro x y
    rw [relApartCompl_iff]
    constructor
    · intro h
      cases x <;> cases y
      · simp
      · simp
      · exfalso
        have hbad := h .a .c (Or.inl ⟨rfl, rfl⟩)
        simp at hbad
      · simp
      · simp
      · exfalso
        have hbad := h .a .c (Or.inl ⟨rfl, rfl⟩)
        simp at hbad
      · exfalso
        have hbad := h .c .a (Or.inr (Or.inl ⟨rfl, rfl⟩))
        simp at hbad
      · exfalso
        have hbad := h .c .a (Or.inr (Or.inl ⟨rfl, rfl⟩))
        simp at hbad
      · simp
    · intro h u v huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases x <;> cases y <;> simp at h ⊢
      · cases x <;> cases y <;> simp at h ⊢
      · cases x <;> cases y <;> simp at h ⊢
  refine ⟨?_, ?_, ?_, hchar, ?_⟩
  · rw [isStronglyIrrefl_iff]
    intro x y h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · intro hsym
    have := hsym .b .c (Or.inr (Or.inr ⟨rfl, rfl⟩))
    simp at this
  · intro hcotr
    have h := isCoTransitive_iff.mp hcotr (Or.inr (Or.inl ⟨rfl, rfl⟩) : cex1Rel2 .c .a) .b
    simp at h
  · intro x y z hxy hyz
    rw [hchar] at hxy hyz ⊢
    cases x <;> cases y <;> cases z <;> simp at hxy hyz ⊢

/-! ### Examples `bhm-e3`, `ex-bhm1`, and `ex2` on `S = {a, b, c, d, e}` -/

/-- Five-element carrier `{a, b, c, d, e}` used in Examples `bhm-e3`, `ex-bhm1`, and `ex2`. -/
inductive FiveElem : Type
  | a
  | b
  | c
  | d
  | e
  deriving DecidableEq

/-- Rank map `a, b ↦ 0; c ↦ 1; d ↦ 2; e ↦ 3` identifying the weak-equality classes of `FiveElem`. -/
def FiveElem.rank : FiveElem → ℕ
  | .a => 0
  | .b => 0
  | .c => 1
  | .d => 2
  | .e => 3

/-- Non-tight apartness on `FiveElem`: `(S × S) \ (Δ_S ∪ {(a, b), (b, a)})`. -/
def fiveApart (x y : FiveElem) : Prop :=
  x.rank ≠ y.rank

@[constructive_zf]
theorem fiveApart_def (x y : FiveElem) : fiveApart x y = (x.rank ≠ y.rank) := by
  rw [fiveApart]

@[simp, constructive_zf]
theorem fiveApart_iff {x y : FiveElem} : fiveApart x y ↔ x.rank ≠ y.rank :=
  Iff.rfl

/-- `fiveApart` is an apartness on `FiveElem`. -/
@[constructive_zf]
theorem isApartness_fiveApart : IsApartness fiveApart where
  irrefl x h := h rfl
  symm _ _ h := h.symm
  cotrans x z h y := by
    simp only [fiveApart_iff] at h ⊢
    by_cases hxy : x.rank = y.rank
    · exact Or.inr (hxy ▸ h)
    · exact Or.inl hxy

/-- Co-quasiorder `τ = {(c,a),(c,b),(d,a),(d,b),(d,c),(e,a),(e,b),(e,c),(e,d)}` on `FiveElem`. -/
def fiveTau (x y : FiveElem) : Prop :=
  y.rank < x.rank

@[constructive_zf]
theorem fiveTau_def (x y : FiveElem) : fiveTau x y = (y.rank < x.rank) := by
  rw [fiveTau]

@[simp, constructive_zf]
theorem fiveTau_iff {x y : FiveElem} : fiveTau x y ↔ y.rank < x.rank :=
  Iff.rfl

/-- Example `bhm-e3`: `fiveTau` is a co-quasiorder on `(FiveElem, fiveApart)`, its left classes are
`aτ = bτ = ∅`, `cτ = {a, b}`, `dτ = {a, b, c}`, `eτ = {a, b, c, d}`, and all left classes are
sd-subsets of `FiveElem`. -/
@[constructive_zf]
theorem bhm_e3 :
    IsCoQuasiorder fiveApart fiveTau ∧
    leftClass fiveTau .a = ∅ ∧
    leftClass fiveTau .b = ∅ ∧
    leftClass fiveTau .c = {.a, .b} ∧
    leftClass fiveTau .d = {.a, .b, .c} ∧
    leftClass fiveTau .e = {.a, .b, .c, .d} ∧
    ∀ x : FiveElem, IsSDSubset fiveApart (leftClass fiveTau x) := by
  have hcoq : IsCoQuasiorder fiveApart fiveTau := by
    refine isCoQuasiorder_iff.mpr ⟨?_, ?_⟩
    · exact isStronglyIrrefl_iff.mpr fun x y h ↦ fiveApart_iff.mpr (Nat.ne_of_gt h)
    · exact isCoTransitive_iff.mpr fun x y h z ↦ by
        rcases Nat.lt_or_ge z.rank x.rank with hzx | hxz
        · exact Or.inl hzx
        · exact Or.inr (Nat.lt_of_lt_of_le h hxz)
  refine ⟨hcoq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext y; rw [mem_leftClass_iff, fiveTau_iff, Set.mem_empty_iff_false]; cases y <;> decide
  · ext y; rw [mem_leftClass_iff, fiveTau_iff, Set.mem_empty_iff_false]; cases y <;> decide
  · ext y
    rw [mem_leftClass_iff, fiveTau_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    cases y <;> decide
  · ext y
    rw [mem_leftClass_iff, fiveTau_iff, Set.mem_insert_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    cases y <;> decide
  · ext y
    rw [mem_leftClass_iff, fiveTau_iff, Set.mem_insert_iff, Set.mem_insert_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    cases y <;> decide
  · intro x
    rw [isSDSubset_iff]
    intro z
    rcases Nat.lt_or_ge z.rank x.rank with hlt | hge
    · exact Or.inl (mem_leftClass_iff.mpr hlt)
    · refine Or.inr (mem_apartCompl_iff.mpr fun y hy ↦ fiveApart_iff.mpr ?_)
      have hy' : y.rank < x.rank := fiveTau_iff.mp (mem_leftClass_iff.mp hy)
      exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hy' hge)

/-- Multiplication table from Example `ex-bhm1` on `FiveElem`. -/
def fiveMul : FiveElem → FiveElem → FiveElem
  | .a, .a | .a, .b | .b, .a | .b, .b => .b
  | .c, .c | .c, .e | .e, .c | .e, .e => .c
  | _, _ => .d

/-- `FiveElem` with multiplication `fiveMul` is a semigroup. -/
instance FiveElem.instSemigroup : Semigroup FiveElem where
  mul := fiveMul
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl

/-- Example `ex-bhm1`: `(FiveElem, fiveApart, fiveMul)` is a semigroup with non-tight apartness
and `fiveTau` is a co-quasiorder on it. -/
@[constructive_zf]
theorem ex_bhm1 :
    IsSemigroupApartness fiveApart ∧
    ¬ IsTightApartness fiveApart ∧
    IsCoQuasiorder fiveApart fiveTau := by
  have hsemi : IsSemigroupApartness fiveApart :=
    { toIsApartness := isApartness_fiveApart
      mul_se := by
        intro u v x y h
        cases u <;> cases v <;> cases x <;> cases y <;>
          simp [HMul.hMul, Mul.mul, fiveMul, FiveElem.rank] at h ⊢ }
  refine ⟨hsemi, ?_, bhm_e3.1⟩
  intro ht
  have : FiveElem.a = FiveElem.b := ht.tight (by simp [FiveElem.rank])
  cases this

/-- Example `ex2`: `fiveTau` on `FiveElem` is not complement positive because `(e, e * a) = (e, d)`
belongs to `fiveTau`. -/
@[constructive_zf]
theorem ex2_not_complementPositive :
    FiveElem.e * FiveElem.a = FiveElem.d ∧
    fiveTau FiveElem.e (FiveElem.e * FiveElem.a) ∧
    ¬ IsComplementPositive fiveApart fiveTau := by
  have hmul : FiveElem.e * FiveElem.a = FiveElem.d := rfl
  have hmem : fiveTau FiveElem.e (FiveElem.e * FiveElem.a) := by
    rw [hmul, fiveTau_iff]
    decide
  refine ⟨hmul, hmem, fun hcp ↦ ?_⟩
  have hsim := (isComplementPositive_iff.mp hcp FiveElem.e FiveElem.a).1
  have hap := relApartCompl_iff.mp hsim FiveElem.e (FiveElem.e * FiveElem.a) hmem
  exact hap.elim (isApartness_fiveApart.irrefl _) (isApartness_fiveApart.irrefl _)

/-! ### Example `pcq-1`: three-element semilattice -/

/-- Three-element semilattice `{a, b, c}` from Example `pcq-1`. -/
inductive ThreeSemilattice : Type
  | a
  | b
  | c
  deriving DecidableEq

/-- Semilattice multiplication on `ThreeSemilattice` (`a * a = a`, `b * b = b`, all other products
equal `c`). -/
def threeSemilatticeMul : ThreeSemilattice → ThreeSemilattice → ThreeSemilattice
  | .a, .a => .a
  | .b, .b => .b
  | _, _ => .c

/-- `ThreeSemilattice` is a semigroup. -/
instance ThreeSemilattice.instSemigroup : Semigroup ThreeSemilattice where
  mul := threeSemilatticeMul
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl

/-- Tight discrete apartness on `ThreeSemilattice`: `x ≠ y`. -/
def pcq1Apart (x y : ThreeSemilattice) : Prop :=
  x ≠ y

@[constructive_zf]
theorem pcq1Apart_def (x y : ThreeSemilattice) : pcq1Apart x y = (x ≠ y) := by
  rw [pcq1Apart]

@[simp, constructive_zf]
theorem pcq1Apart_iff {x y : ThreeSemilattice} : pcq1Apart x y ↔ x ≠ y :=
  Iff.rfl

/-- `pcq1Apart` is a tight semigroup apartness on `ThreeSemilattice`. -/
@[constructive_zf]
theorem isSemigroupApartness_pcq1Apart :
    IsSemigroupApartness pcq1Apart ∧ IsTightApartness pcq1Apart := by
  have hap : IsApartness pcq1Apart :=
    { irrefl := fun _ h ↦ h rfl
      symm := fun _ _ h ↦ h.symm
      cotrans := fun x z h y ↦ by
        simp only [pcq1Apart_iff] at h ⊢
        by_cases hxy : x = y
        · exact Or.inr (hxy ▸ h)
        · exact Or.inl hxy }
  have hsemi : IsSemigroupApartness pcq1Apart :=
    { toIsApartness := hap
      mul_se := by
        intro u v x y h
        cases u <;> cases v <;> cases x <;> cases y <;>
          simp [HMul.hMul, Mul.mul, threeSemilatticeMul] at h ⊢ }
  have htight : IsTightApartness pcq1Apart :=
    { toIsApartness := hap
      tight := by
        intro x y h
        cases x <;> cases y <;> simp at h ⊢ }
  exact ⟨hsemi, htight⟩

/-- Relation `τ = {(a, b), (c, a), (c, b)}` on `ThreeSemilattice` from Example `pcq-1`. -/
def pcq1Tau (x y : ThreeSemilattice) : Prop :=
  (x = .a ∧ y = .b) ∨ (x = .c ∧ y = .a) ∨ (x = .c ∧ y = .b)

@[constructive_zf]
theorem pcq1Tau_def (x y : ThreeSemilattice) :
    pcq1Tau x y = ((x = .a ∧ y = .b) ∨ (x = .c ∧ y = .a) ∨ (x = .c ∧ y = .b)) := by
  rw [pcq1Tau]

@[simp, constructive_zf]
theorem pcq1Tau_iff {x y : ThreeSemilattice} :
    pcq1Tau x y ↔ (x = .a ∧ y = .b) ∨ (x = .c ∧ y = .a) ∨ (x = .c ∧ y = .b) :=
  Iff.rfl

/-- Example `pcq-1`: `pcq1Tau` is a complement positive co-quasiorder on `ThreeSemilattice` that
has neither the constructive cm-property nor the complement cm-property. -/
@[constructive_zf]
theorem pcq1_example :
    IsCoQuasiorder pcq1Apart pcq1Tau ∧
    IsComplementPositive pcq1Apart pcq1Tau ∧
    ¬ HasConstructiveCM pcq1Tau ∧
    ¬ HasComplementCM pcq1Apart pcq1Tau := by
  have hcoq : IsCoQuasiorder pcq1Apart pcq1Tau := by
    refine isCoQuasiorder_iff.mpr ⟨?_, ?_⟩
    · refine isStronglyIrrefl_iff.mpr fun x y h ↦ ?_
      cases x <;> cases y <;> simp at h ⊢
    · refine isCoTransitive_iff.mpr fun x y h z ↦ ?_
      cases x <;> cases y <;> cases z <;> simp at h ⊢
  have hcp : IsComplementPositive pcq1Apart pcq1Tau := by
    rw [isComplementPositive_iff]
    intro x y
    constructor <;> rw [relApartCompl_iff] <;> intro u v huv
    · cases x <;> cases y <;> cases u <;> cases v <;>
        simp [HMul.hMul, Mul.mul, threeSemilatticeMul] at huv ⊢
    · cases x <;> cases y <;> cases u <;> cases v <;>
        simp [HMul.hMul, Mul.mul, threeSemilatticeMul] at huv ⊢
  refine ⟨hcoq, hcp, ?_, ?_⟩
  · intro hcm
    have h := hasConstructiveCM_iff.mp hcm .a .b .a (by
      change pcq1Tau .c .a
      simp)
    simp at h
  · intro hccm
    have haa : relApartCompl pcq1Apart pcq1Tau .a .a := by
      rw [relApartCompl_iff]
      intro u v huv
      cases u <;> cases v <;> simp at huv ⊢
    have hba : relApartCompl pcq1Apart pcq1Tau .b .a := by
      rw [relApartCompl_iff]
      intro u v huv
      cases u <;> cases v <;> simp at huv ⊢
    have hca : relApartCompl pcq1Apart pcq1Tau (.a * .b) .a :=
      hasComplementCM_iff.mp hccm .a .b .a haa hba
    have hbad := relApartCompl_iff.mp hca .c .a (by simp)
    change pcq1Apart .c .c ∨ pcq1Apart .a .a at hbad
    simp at hbad

/-! ### Non-tightness of `SEEndo` apartness and joint non-vacuity checks -/

/-- Section 3.2 (line 1879--1880): the apartness `seEndoApart` on `SEEndo A ap` need not be tight
(witnessed on `(ThreeElem, threeApart)` by the constant maps `a` and `b`). -/
@[constructive_zf]
theorem seEndoApart_not_tight : ¬ IsTightApartness (seEndoApart threeApart) := by
  intro ht
  let fA : SEEndo ThreeElem threeApart :=
    ⟨fun _ ↦ .a, isSEMap_iff.mpr fun _ _ h ↦ False.elim (isApartness_threeApart.irrefl .a h)⟩
  let fB : SEEndo ThreeElem threeApart :=
    ⟨fun _ ↦ .b, isSEMap_iff.mpr fun _ _ h ↦ False.elim (isApartness_threeApart.irrefl .b h)⟩
  have hnot : ¬ seEndoApart threeApart fA fB := by
    intro h
    rcases seEndoApart_iff.mp h with ⟨x, hx⟩
    change threeApart .a .b at hx
    simp at hx
  have heq : fA = fB := ht.tight hnot
  have hval : ThreeElem.a = ThreeElem.b := congrArg (fun f : SEEndo ThreeElem threeApart ↦ f .a) heq
  cases hval

/-- Joint non-vacuity witness for Theorems `cmrth3`, `mhb-c1`, and `cmrth4` on a genuine
non-degenerate semigroup with non-tight apartness: the apartness `fiveApart` on `FiveElem` is a
non-trivial co-congruence, its apartness complement is a proper congruence `μ` identifying `a` and
`b` while separating `a` and `c`, `fiveApart` defines a semigroup apartness `apQ` on `μ.Quotient`,
and `cmrth4_iii` yields an apartness isomorphism for `μ.mkMulHom`. -/
@[constructive_zf]
theorem nonvacuity_semigroup_qsp_and_iso :
    IsCoCongruence fiveApart fiveApart ∧
    ∃ (μ : Con FiveElem) (apQ : μ.Quotient → μ.Quotient → Prop)
      (hapQ : IsSemigroupApartness apQ),
      μ FiveElem.a FiveElem.b ∧
      ¬ μ FiveElem.a FiveElem.c ∧
      (∀ x y : FiveElem, apQ (x : μ.Quotient) (y : μ.Quotient) ↔ fiveApart x y) ∧
      ∃ (hf : IsSEMap fiveApart apQ μ.mkMulHom),
        let _ : IsSemigroupApartness apQ := hapQ
        let apKer :=
          semigroupQuotientApartness (Con.ker μ.mkMulHom) (coker apQ μ.mkMulHom)
            (isCoCongruence_coker (apT := apQ) hf) (disjoint_ker_coker (apT := apQ) μ.mkMulHom)
        IsApartnessIso apKer apQ (semigroupKerLift μ.mkMulHom) := by
  let _ : IsSemigroupApartness fiveApart := ex_bhm1.1
  have hcc : IsCoCongruence fiveApart fiveApart := by
    refine isCoCongruence_iff.mpr ⟨isCoEquivalence_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · exact isCoQuasiorder_iff.mpr
        ⟨isStronglyIrrefl_iff.mpr fun _ _ h ↦ h,
         isCoTransitive_iff.mpr fun _ _ h z ↦ isApartness_fiveApart.cotrans h z⟩
    · exact fun _ _ h ↦ isApartness_fiveApart.symm h
    · exact isCoCompatible_iff.mpr fun _ _ _ _ h ↦ ex_bhm1.1.mul_se h
  let μ : Con FiveElem := coCongruenceCon fiveApart hcc
  have hqsp : DefinesSemigroupApartnessOnQuotient μ fiveApart := (mhb_c1 fiveApart hcc).2
  rcases definesSemigroupApartnessOnQuotient_iff.mp hqsp with ⟨apQ, hapQ, hiff⟩
  let _ : IsSemigroupApartness apQ := hapQ
  have hse : IsSEMap fiveApart apQ μ.mkMulHom :=
    isSEMap_iff.mpr fun x y h ↦ (hiff x y).mp h
  have hsurj : Function.Surjective μ.mkMulHom := fun q ↦ Con.induction_on q fun x ↦ ⟨x, rfl⟩
  refine ⟨hcc, μ, apQ, hapQ, ?_, ?_, hiff, hse, cmrth4_iii hse hsurj⟩
  · rw [coCongruenceCon_iff, relApartCompl_iff]
    intro u v huv
    simp only [fiveApart_iff] at huv ⊢
    by_cases hau : FiveElem.a.rank = u.rank
    · exact Or.inr (by rw [show FiveElem.b.rank = FiveElem.a.rank from rfl, hau]; exact huv)
    · exact Or.inl hau
  · rw [coCongruenceCon_iff]
    intro h
    have := relApartCompl_iff.mp h FiveElem.a FiveElem.c (by simp [FiveElem.rank])
    exact this.elim (isApartness_fiveApart.irrefl _) (isApartness_fiveApart.irrefl _)

end Papers.arxiv_2008_11008

end
