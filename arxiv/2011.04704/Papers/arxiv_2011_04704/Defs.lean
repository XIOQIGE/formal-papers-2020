module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uli Fahrenberg, Christian Johansen, Georg
   Struth, Krzysztof Ziemiánski, "Domain Semirings United", arXiv:2011.04704,
   https://arxiv.org/abs/2011.04704. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Kleene
public import Mathlib.Algebra.Order.Quantale
public import Mathlib.Order.BooleanAlgebra.Defs
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.GaloisConnection.Defs
public import Mathlib.Order.Interval.Set.Defs

/-!
# Core Definitions for "Domain Semirings United"

This module defines the algebraic structures studied in Uli Fahrenberg, Christian Johansen,
Georg Struth, and Krzysztof Ziemiánski, *Domain Semirings United* (`arXiv:2011.04704`):
subidentities, test dioids, full dioids, test dioids with predomain and domain, domain semirings,
antidomain semirings, boolean monoids, unital quantales, boolean quantales, and domain quantales.

## Main definitions

* `Papers.arxiv_2011_04704.subidentities`: the set $S_1 = \{x \in S \mid x \le 1\}$ of
  subidentities in an idempotent semiring (dioid).
* `Papers.arxiv_2011_04704.domSet`: the set $S_d = \{x \in S \mid d(x) = x\}$ of fixpoints of
  a map $d : S \to S$.
* `Papers.arxiv_2011_04704.maxTestSet`: the set of two-sided complemented subidentities in a
  dioid.
* `Papers.arxiv_2011_04704.IsTestAlgebra`: predicate for a boolean subalgebra $B \subseteq S_1$
  forming a test dioid $(S, B)$ (Section 2, Definition 2.1).
* `Papers.arxiv_2011_04704.IsFullDioid`: predicate for a full dioid whose subidentities $S_1$
  form a boolean algebra with $+$ as sup and $\cdot$ as inf (Section 2).
* `Papers.arxiv_2011_04704.IsTestDioidWithPredomain` and
  `Papers.arxiv_2011_04704.IsTestDioidWithDomain`: test dioids equipped with a predomain or
  domain operation (Section 2, Definition 2.4).
* `Papers.arxiv_2011_04704.IsDomainSemiring`: one-sorted domain semiring axioms (d1)–(d5) on a
  semiring (Section 2, Definition 2.8).
* `Papers.arxiv_2011_04704.IsAntidomainSemiring`: antidomain semiring axioms on a semiring
  (Section 2, Definition 2.12).
* `Papers.arxiv_2011_04704.BooleanMonoid`, `Papers.arxiv_2011_04704.UnitalQuantale`,
  `Papers.arxiv_2011_04704.BooleanQuantale`, and `Papers.arxiv_2011_04704.IsDomainQuantale`:
  the concrete algebraic classes from Sections 4–5.
-/

public section

namespace Papers.arxiv_2011_04704

universe u

/-- The set $S_1 = \{x \in S \mid x \le 1\}$ of subidentities in a dioid `S`. -/
def subidentities (S : Type u) [IdemSemiring S] : Set S :=
  Set.Iic (1 : S)

/-- The set $S_d = \{x \in S \mid d(x) = x\}$ of fixpoints of a map `d : S → S`. -/
def domSet {α : Type u} (d : α → α) : Set α :=
  {x : α | d x = x}

/-- Membership in `domSet d` is `d x = x`. -/
@[simp]
theorem mem_domSet {α : Type u} {d : α → α} {x : α} : x ∈ domSet d ↔ d x = x :=
  Iff.rfl

/-- Predicate stating that a dioid `S` is *full* (`main.tex:188-190`): `S₁` is a boolean algebra
bounded by `0` and `1`, with `+` as sup and `*` as inf. -/
structure IsFullDioid (S : Type u) [IdemSemiring S] : Prop where
  /-- `S₁` carries a `BooleanAlgebra` structure with `≤`, `+` as sup, `*` as inf, `0` as bot,
  and `1` as top. -/
  exists_booleanAlgebra :
    ∃ inst : BooleanAlgebra (subidentities S),
      (∀ p q : subidentities S, @LE.le _ inst.toLE p q ↔ p.1 ≤ q.1) ∧
      (∀ p q : subidentities S, (@Max.max _ inst.toMax p q).1 = p.1 + q.1) ∧
      (∀ p q : subidentities S, (@Min.min _ inst.toMin p q).1 = p.1 * q.1) ∧
      (@Bot.bot _ inst.toBot).1 = 0 ∧
      (@Top.top _ inst.toTop).1 = 1

/-- A subidentity `p ≤ 1` is two-sided complemented in `S₁` if there exists `q ≤ 1` such that
`p + q = 1`, `p * q = 0`, and `q * p = 0`. -/
def IsComplementedSubid {S : Type u} [IdemSemiring S] (p : S) : Prop :=
  p ≤ 1 ∧ ∃ q : S, q ≤ 1 ∧ p + q = 1 ∧ p * q = 0 ∧ q * p = 0

/-- The set of all two-sided complemented subidentities in a dioid `S`. -/
def maxTestSet (S : Type u) [IdemSemiring S] : Set S :=
  {p : S | IsComplementedSubid p}

section Dioids

variable {S : Type u} [IdemSemiring S]

/-- In every idempotent semiring (dioid), the additive identity `0` equals the bottom element `⊥`.
-/
theorem zero_eq_bot : (0 : S) = ⊥ := by
  apply le_antisymm
  · exact add_eq_right_iff_le.mp (zero_add (⊥ : S))
  · exact bot_le

/-- In every idempotent semiring (dioid), every element is above `0`. -/
theorem zero_le' (x : S) : (0 : S) ≤ x := by
  rw [zero_eq_bot]
  exact bot_le

/-- In every idempotent semiring (dioid), `x ≤ 0` iff `x = 0`. -/
theorem le_zero_iff' {x : S} : x ≤ (0 : S) ↔ x = 0 :=
  ⟨fun h ↦ le_antisymm h (zero_le' x), fun h ↦ h ▸ le_rfl⟩

/-- Membership in `subidentities S` is `x ≤ 1`. -/
@[simp]
theorem mem_subidentities {x : S} : x ∈ subidentities S ↔ x ≤ 1 :=
  Iff.rfl

/-- `0` is a subidentity. -/
theorem zero_mem_subidentities : (0 : S) ∈ subidentities S :=
  zero_le' 1

/-- `1` is a subidentity. -/
theorem one_mem_subidentities : (1 : S) ∈ subidentities S :=
  le_rfl

/-- Subidentities are closed under addition. -/
theorem add_mem_subidentities {p q : S} (hp : p ∈ subidentities S) (hq : q ∈ subidentities S) :
    p + q ∈ subidentities S :=
  add_le hp hq

/-- Subidentities are closed under multiplication. -/
theorem mul_mem_subidentities {p q : S} (hp : p ∈ subidentities S) (hq : q ∈ subidentities S) :
    p * q ∈ subidentities S := by
  have h1 : p * q ≤ (1 : S) * 1 := mul_le_mul' hp hq
  simpa using h1

/-- Characterization of `IsComplementedSubid`. -/
theorem isComplementedSubid_iff {p : S} :
    IsComplementedSubid p ↔ p ≤ 1 ∧ ∃ q : S, q ≤ 1 ∧ p + q = 1 ∧ p * q = 0 ∧ q * p = 0 :=
  Iff.rfl

/-- Membership characterization for `maxTestSet S`. -/
theorem mem_maxTestSet {p : S} : p ∈ maxTestSet S ↔ IsComplementedSubid p :=
  Iff.rfl

/-- Predicate stating that `(S, B)` is a *test dioid* (`main.tex:192-197`, Definition 2.1):
`B ⊆ S₁` is a boolean subalgebra of `S₁` with least element `0`, greatest element `1`, in which
`+` coincides with join, and that is closed under multiplication. -/
structure IsTestAlgebra (B : Set S) : Prop where
  /-- Every test lies below `1`. -/
  subset_subid : ∀ ⦃p : S⦄, p ∈ B → p ≤ 1
  /-- `0` belongs to `B`. -/
  zero_mem : (0 : S) ∈ B
  /-- `1` belongs to `B`. -/
  one_mem : (1 : S) ∈ B
  /-- `B` is closed under addition. -/
  add_mem : ∀ ⦃p q : S⦄, p ∈ B → q ∈ B → p + q ∈ B
  /-- `B` is closed under multiplication. -/
  mul_mem : ∀ ⦃p q : S⦄, p ∈ B → q ∈ B → p * q ∈ B
  /-- `B` carries a `BooleanAlgebra` structure compatible with `≤`, `+`, `0`, and `1`. -/
  exists_booleanAlgebra :
    ∃ inst : BooleanAlgebra B,
      (∀ p q : B, @LE.le B inst.toLE p q ↔ p.1 ≤ q.1) ∧
      (∀ p q : B, (@Max.max B inst.toMax p q).1 = p.1 + q.1) ∧
      (@Bot.bot B inst.toBot).1 = 0 ∧
      (@Top.top B inst.toTop).1 = 1

/-- The least left absorption property `\eqref{eq:lla}` on a subset `B ⊆ S`:
`d x ≤ p ↔ x ≤ p * x` for all `x ∈ S` and `p ∈ B`. -/
def SatisfiesLLA (B : Set S) (d : S → S) : Prop :=
  ∀ x : S, ∀ p ∈ B, d x ≤ p ↔ x ≤ p * x

/-- Characterization of `SatisfiesLLA`. -/
theorem satisfiesLLA_iff {B : Set S} {d : S → S} :
    SatisfiesLLA B d ↔ ∀ x : S, ∀ p ∈ B, d x ≤ p ↔ x ≤ p * x :=
  Iff.rfl

/-- The domain adjunction `\eqref{eq:d-adj}` on a bounded dioid and subset `B ⊆ S`:
`d x ≤ p ↔ x ≤ p * ⊤` for all `x ∈ S` and `p ∈ B`. -/
def SatisfiesDAdj [OrderTop S] (B : Set S) (d : S → S) : Prop :=
  ∀ x : S, ∀ p ∈ B, d x ≤ p ↔ x ≤ p * ⊤

/-- Characterization of `SatisfiesDAdj`. -/
theorem satisfiesDAdj_iff [OrderTop S] {B : Set S} {d : S → S} :
    SatisfiesDAdj B d ↔ ∀ x : S, ∀ p ∈ B, d x ≤ p ↔ x ≤ p * ⊤ :=
  Iff.rfl

/-- A *test dioid with predomain* (`main.tex:213-219`, Definition 2.4):
a test dioid `(S, B)` with `d : S → S` mapping into `B` such that `x ≤ d x * x` and
`d (p * x) ≤ p` for all `x ∈ S` and `p ∈ B`. -/
structure IsTestDioidWithPredomain (B : Set S) (d : S → S) : Prop where
  /-- `B` is a test algebra of `S`. -/
  isTestAlgebra : IsTestAlgebra B
  /-- `d` maps `S` into `B`. -/
  dom_mem : ∀ x : S, d x ∈ B
  /-- First predomain axiom: `x ≤ d x * x`. -/
  le_dom_mul : ∀ x : S, x ≤ d x * x
  /-- Second predomain axiom: `d (p * x) ≤ p` for all `p ∈ B`. -/
  dom_mul_le : ∀ ⦃p : S⦄, p ∈ B → ∀ x : S, d (p * x) ≤ p

/-- A *test dioid with domain* (`main.tex:220-225`, Definition 2.4):
a test dioid with predomain satisfying locality `d (x * d y) ≤ d (x * y)`. -/
structure IsTestDioidWithDomain (B : Set S) (d : S → S) : Prop
    extends IsTestDioidWithPredomain B d where
  /-- Locality axiom: `d (x * d y) ≤ d (x * y)`. -/
  locality : ∀ x y : S, d (x * d y) ≤ d (x * y)

end Dioids

section SemiringAxioms

variable {S : Type u} [Semiring S]

/-- A *domain semiring* (`main.tex:274-285`, Definition 2.8): a semiring `S` with `d : S → S`
satisfying axioms (d1)–(d5), with `a ≤ b` interpreted as `a + b = b` as for dioids. -/
structure IsDomainSemiring (d : S → S) : Prop where
  /-- Axiom (d1): `x ≤ d x * x`, i.e. `x + d x * x = d x * x`. -/
  add_dom_mul : ∀ x : S, x + d x * x = d x * x
  /-- Axiom (d2): `d (x * d y) = d (x * y)`. -/
  dom_mul_dom : ∀ x y : S, d (x * d y) = d (x * y)
  /-- Axiom (d3): `d x ≤ 1`, i.e. `d x + 1 = 1`. -/
  dom_add_one : ∀ x : S, d x + 1 = 1
  /-- Axiom (d4): `d 0 = 0`. -/
  dom_zero : d 0 = 0
  /-- Axiom (d5): `d (x + y) = d x + d y`. -/
  dom_add : ∀ x y : S, d (x + y) = d x + d y

/-- In every domain semiring, `d 1 = 1` (`main.tex:288-290`). -/
theorem IsDomainSemiring.dom_one {d : S → S} (hd : IsDomainSemiring d) : d 1 = 1 := by
  have h1 : 1 + d 1 = d 1 := by simpa using hd.add_dom_mul 1
  have h2 : d 1 + 1 = 1 := hd.dom_add_one 1
  rw [← h1, add_comm, h2]

/-- Every domain semiring has idempotent addition (`main.tex:287-291`). -/
theorem IsDomainSemiring.add_idem {d : S → S} (hd : IsDomainSemiring d) (x : S) : x + x = x := by
  have h11 : (1 : S) + 1 = 1 := by
    calc (1 : S) + 1 = 1 + d 1 := by rw [hd.dom_one]
      _ = d 1 + 1 := add_comm 1 (d 1)
      _ = 1 := hd.dom_add_one 1
  calc x + x = x * 1 + x * 1 := by rw [mul_one]
    _ = x * (1 + 1) := (mul_add x 1 1).symm
    _ = x * 1 := by rw [h11]
    _ = x := mul_one x

/-- Every domain semiring induces an `IdemSemiring` (dioid) structure (`main.tex:287-292`). -/
@[expose, instance_reducible]
def IsDomainSemiring.toIdemSemiring {d : S → S} (hd : IsDomainSemiring d) : IdemSemiring S :=
  IdemSemiring.ofSemiring hd.add_idem

/-- Characterization of `IsDomainSemiring` on an `IdemSemiring` using the dioid partial order `≤`.
-/
theorem isDomainSemiring_iff {T : Type u} [IdemSemiring T] {d : T → T} :
    IsDomainSemiring d ↔
      (∀ x : T, x ≤ d x * x) ∧
      (∀ x y : T, d (x * d y) = d (x * y)) ∧
      (∀ x : T, d x ≤ 1) ∧
      d 0 = 0 ∧
      (∀ x y : T, d (x + y) = d x + d y) := by
  constructor
  · intro hd
    exact ⟨fun x ↦ add_eq_right_iff_le.mp (hd.add_dom_mul x), hd.dom_mul_dom,
      fun x ↦ add_eq_right_iff_le.mp (hd.dom_add_one x), hd.dom_zero, hd.dom_add⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨fun x ↦ add_eq_right_iff_le.mpr (h1 x), h2,
      fun x ↦ add_eq_right_iff_le.mpr (h3 x), h4, h5⟩

/-- An *antidomain semiring* (`main.tex:339-347`, Definition 2.12): a semiring
`S` with `ad : S → S` satisfying `ad x * x = 0`, `ad x + ad (ad x) = 1`, and
`ad (x * y) ≤ ad (x * ad (ad y))`. -/
structure IsAntidomainSemiring (ad : S → S) : Prop where
  /-- First antidomain axiom: `ad x * x = 0`. -/
  ad_mul_self : ∀ x : S, ad x * x = 0
  /-- Second antidomain axiom: `ad x + ad (ad x) = 1`. -/
  ad_add_ad_ad : ∀ x : S, ad x + ad (ad x) = 1
  /-- Third antidomain axiom: `ad (x * y) ≤ ad (x * ad (ad y))`. -/
  ad_mul_le : ∀ x y : S, ad (x * y) + ad (x * ad (ad y)) = ad (x * ad (ad y))

/-- In every antidomain semiring, `ad 1 = 0`. -/
theorem IsAntidomainSemiring.ad_one {ad : S → S} (had : IsAntidomainSemiring ad) : ad 1 = 0 := by
  simpa using had.ad_mul_self 1

/-- In every antidomain semiring, `ad 0 = 1`. -/
theorem IsAntidomainSemiring.ad_zero {ad : S → S} (had : IsAntidomainSemiring ad) : ad 0 = 1 := by
  have h := had.ad_add_ad_ad 1
  rw [had.ad_one, zero_add] at h
  exact h

/-- Every antidomain semiring has idempotent addition. -/
theorem IsAntidomainSemiring.add_idem {ad : S → S} (had : IsAntidomainSemiring ad) (x : S) :
    x + x = x := by
  have h11 : (1 : S) + 1 = 1 := by
    have h := had.ad_mul_le 1 0
    rw [mul_zero, had.ad_zero, had.ad_one, mul_zero, had.ad_zero] at h
    exact h
  calc x + x = x * 1 + x * 1 := by rw [mul_one]
    _ = x * (1 + 1) := (mul_add x 1 1).symm
    _ = x * 1 := by rw [h11]
    _ = x := mul_one x

/-- Every antidomain semiring induces an `IdemSemiring` (dioid) structure. -/
@[expose, instance_reducible]
def IsAntidomainSemiring.toIdemSemiring {ad : S → S} (had : IsAntidomainSemiring ad) :
    IdemSemiring S :=
  IdemSemiring.ofSemiring had.add_idem

/-- Characterization of `IsAntidomainSemiring` on an `IdemSemiring` using the dioid partial order.
-/
theorem isAntidomainSemiring_iff {T : Type u} [IdemSemiring T] {ad : T → T} :
    IsAntidomainSemiring ad ↔
      (∀ x : T, ad x * x = 0) ∧
      (∀ x : T, ad x + ad (ad x) = 1) ∧
      (∀ x y : T, ad (x * y) ≤ ad (x * ad (ad y))) := by
  constructor
  · intro had
    exact ⟨had.ad_mul_self, had.ad_add_ad_ad,
      fun x y ↦ add_eq_right_iff_le.mp (had.ad_mul_le x y)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun x y ↦ add_eq_right_iff_le.mpr (h3 x y)⟩

end SemiringAxioms

section BooleanMonoidsAndQuantales

/-- A *boolean monoid* (`main.tex:521-528`): a structure `(S, +, ⊓, ·, ᶜ, 0, 1, ⊤)` that is both
a semiring and a boolean algebra sharing `+ = ⊔` and `0 = ⊥`. -/
class BooleanMonoid (S : Type u) extends IdemSemiring S, BooleanAlgebra S

/-- Construct a `BooleanMonoid` from a `Semiring` and a `BooleanAlgebra` whose addition equals
join (`main.tex:521-524`). -/
@[expose, instance_reducible]
def BooleanMonoid.ofSemiringBooleanAlgebra {S : Type u} [Semiring S] [BooleanAlgebra S]
    (hadd : ∀ a b : S, a + b = a ⊔ b) : BooleanMonoid S where
  add_eq_sup := hadd

/-- A *unital quantale* (`main.tex:542-548`): a complete lattice `(Q, ≤)` and a monoid `(Q, ·, 1)`
such that multiplication distributes over arbitrary suprema in both arguments (yielding an
idempotent semiring with `+ = ⊔` and `0 = ⊥`). -/
class UnitalQuantale (Q : Type u) extends IdemSemiring Q, CompleteLattice Q, IsQuantale Q

/-- Construct a `UnitalQuantale` from a `Monoid`, a `CompleteLattice`, and `IsQuantale`, setting
`+ := ⊔` and `0 := ⊥` (`main.tex:542-548`). -/
@[expose, instance_reducible]
def UnitalQuantale.ofMonoidCompleteLattice {Q : Type u} [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] : UnitalQuantale Q where
  add := (· ⊔ ·)
  zero := ⊥
  add_assoc := sup_assoc
  zero_add := bot_sup_eq
  add_zero := sup_bot_eq
  add_comm := sup_comm
  nsmul := fun n x ↦ if n = 0 then ⊥ else x
  nsmul_zero := fun _ ↦ rfl
  nsmul_succ := fun n x ↦ by
    cases n with
    | zero => exact (bot_sup_eq x).symm
    | succ k => exact (sup_idem x).symm
  left_distrib := fun _ _ _ ↦ Quantale.mul_sup_distrib
  right_distrib := fun _ _ _ ↦ Quantale.sup_mul_distrib
  zero_mul := fun _ ↦ Quantale.bot_mul
  mul_zero := fun _ ↦ Quantale.mul_bot
  add_eq_sup := fun _ _ ↦ rfl
  mul_sSup_distrib := IsQuantale.mul_sSup_distrib
  sSup_mul_distrib := IsQuantale.sSup_mul_distrib

/-- A *boolean quantale* (`main.tex:550-558`): a unital quantale whose complete lattice is a
boolean algebra (hence also a `BooleanMonoid` and a `CompleteBooleanAlgebra`). -/
class BooleanQuantale (Q : Type u) extends
    UnitalQuantale Q, BooleanMonoid Q, CompleteBooleanAlgebra Q

/-- Construct a `BooleanQuantale` from a `Monoid`, a `CompleteBooleanAlgebra`, and `IsQuantale`,
setting `+ := ⊔` and `0 := ⊥` (`main.tex:550`). -/
@[expose, instance_reducible]
def BooleanQuantale.ofMonoidCompleteBooleanAlgebra {Q : Type u} [Monoid Q]
    [CompleteBooleanAlgebra Q] [IsQuantale Q] : BooleanQuantale Q where
  __ := UnitalQuantale.ofMonoidCompleteLattice (Q := Q)
  __ := (inferInstance : CompleteBooleanAlgebra Q)

/-- A *domain quantale* (`main.tex:591-594`, Definition 5.1): a quantale that is also a domain
semiring. -/
abbrev IsDomainQuantale {Q : Type u} [UnitalQuantale Q] (d : Q → Q) : Prop :=
  IsDomainSemiring d

end BooleanMonoidsAndQuantales

end Papers.arxiv_2011_04704
