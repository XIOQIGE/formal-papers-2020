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

public import Mathlib.Basic.Rel
public import Mathlib.Combinatorics.Quiver.Path
public import Papers.arxiv_2011_04704.DomainQuantales

import Mathlib.Order.BooleanAlgebra.Basic

/-!
# Concrete Models, Examples, and Counterexamples ("Domain Semirings United")

This module formalizes every concrete model, example, counterexample, and non-vacuity witness
from Uli Fahrenberg, Christian Johansen, Georg Struth, and Krzysztof Ziemiánski,
*Domain Semirings United* (`arXiv:2011.04704`):

## Main definitions and results

* **Binary relations model** (`RelQuantale`, `main.tex:130-134, 231-233, 294-295, 386-390,
  632-642, 678-679`): `BooleanQuantale`, `IsDomainQuantale`, `IsAntidomainSemiring`,
  `IsTestDioidWithDomain`, the relation-algebraic identity `d(R) = 1 ⊓ R * ⊤`, the empty-inf
  counterexample for Lemma 5.2(3), and non-degenerate non-commutative joint non-vacuity.
* **Directed-graph finite path model** (`PathQuantale`, `main.tex:134-149, 231-233, 294-295,
  386-390, 678-692`): `BooleanQuantale`, `IsDomainQuantale`, `IsAntidomainSemiring`,
  `IsTestDioidWithDomain`, and proof that `d(P) = 1 ⊓ P * ⊤` fails for every nonempty set of
  paths of length `> 1` (i.e. with at least one edge).
* **Three-element chain examples** (`LatticeDioid`, `Chain3`, Examples 2.10 & 2.15,
  `main.tex:303-307, 375-384`): showing that
  `S_d = S₁` does not imply `S_d` is boolean (and vice versa).
* **Locality counterexample** (`LocalityEx`, Example 3.6,
  `main.tex:502-510, 657-661`): a 4-element boolean quantale (hence full test dioid) where the
  unique adjunction predomain satisfies `\eqref{eq:lla}` and `\eqref{eq:d-adj}` yet violates
  locality, so no domain semiring operation exists on it.
* **Weakness of `d(x) = 1 ⊓ x * ⊤`** (`RelIdWeakEx`, `main.tex:671-676`): a 4-element boolean
  quantale where `d(x) := 1 ⊓ x * ⊤` violates `(d1)` (`d(a) * a < a`).
* **Suprema non-coincidence** (`OmegaPlusTwo`, `main.tex:646-648`): an infinite domain quantale
  where `sSup_Q (d '' X) ∉ Q_d`, witnessing that suprema in `Q_d` need not coincide with suprema
  in `Q`.
-/

public section

namespace Papers.arxiv_2011_04704

universe u

/-! ### Model 1: Binary Relations (`SetRel α α`) -/

section RelationModel

/-- The quantale of binary relations over a type `α`, wrapping Mathlib's `SetRel α α`
(`main.tex:130-134`). -/
@[ext]
structure RelQuantale (α : Type u) where
  /-- The underlying binary relation in `SetRel α α`. -/
  toRel : SetRel α α

namespace RelQuantale

variable {α : Type u}

instance : CompleteBooleanAlgebra (RelQuantale α) where
  le R S := R.toRel ≤ S.toRel
  lt R S := R.toRel < S.toRel
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := RelQuantale.ext (le_antisymm h1 h2)
  sup R S := ⟨R.toRel ⊔ S.toRel⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf R S := ⟨R.toRel ⊓ S.toRel⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  le_sup_inf _ _ _ := le_sup_inf
  top := ⟨⊤⟩
  le_top _ := le_top
  bot := ⟨⊥⟩
  bot_le _ := bot_le
  sSup 𝒮 := ⟨sSup (toRel '' 𝒮)⟩
  isLUB_sSup 𝒮 := ⟨fun R hR ↦ le_sSup (a := R.toRel) (s := toRel '' 𝒮) ⟨R, hR, rfl⟩,
    fun _ hU ↦ sSup_le (s := toRel '' 𝒮) fun _ ⟨_, hR, hEq⟩ ↦ hEq ▸ hU hR⟩
  sInf 𝒮 := ⟨sInf (toRel '' 𝒮)⟩
  isGLB_sInf 𝒮 := ⟨fun R hR ↦ sInf_le (a := R.toRel) (s := toRel '' 𝒮) ⟨R, hR, rfl⟩,
    fun _ hL ↦ le_sInf (s := toRel '' 𝒮) fun _ ⟨_, hR, hEq⟩ ↦ hEq ▸ hL hR⟩
  compl R := ⟨R.toRelᶜ⟩
  sdiff R S := ⟨R.toRel \ S.toRel⟩
  himp R S := ⟨R.toRel ⇨ S.toRel⟩
  inf_compl_le_bot R := (inf_compl_eq_bot (a := R.toRel)).le
  top_le_sup_compl R := (sup_compl_eq_top (x := R.toRel)).ge
  sdiff_eq R S := RelQuantale.ext (sdiff_eq (x := R.toRel) (y := S.toRel))
  himp_eq R S := RelQuantale.ext (himp_eq (x := R.toRel) (y := S.toRel))

instance : Monoid (RelQuantale α) where
  one := ⟨SetRel.id⟩
  mul R S := ⟨R.toRel.comp S.toRel⟩
  mul_assoc R S T := RelQuantale.ext (SetRel.comp_assoc R.toRel S.toRel T.toRel)
  one_mul R := RelQuantale.ext (SetRel.id_comp R.toRel)
  mul_one R := RelQuantale.ext (SetRel.comp_id R.toRel)

instance : IsQuantale (RelQuantale α) where
  mul_sSup_distrib R 𝒮 := by
    apply RelQuantale.ext
    change R.toRel.comp (⋃₀ (toRel '' 𝒮) : SetRel α α) = (⨆ T ∈ 𝒮, R * T).toRel
    rw [SetRel.comp_sUnion]
    ext p
    constructor
    · simp only [Set.mem_iUnion, Set.mem_image]
      rintro ⟨_, ⟨T, hT, rfl⟩, hp⟩
      have hle : R * T ≤ ⨆ U ∈ 𝒮, R * U := le_iSup₂_of_le T hT le_rfl
      exact hle hp
    · intro hp
      have hle : (⨆ T ∈ 𝒮, R * T) ≤ ⟨⋃ T ∈ toRel '' 𝒮, R.toRel.comp T⟩ := by
        refine iSup₂_le fun T hT ↦ ?_
        intro q hq
        exact Set.mem_iUnion₂.mpr ⟨T.toRel, ⟨T, hT, rfl⟩, hq⟩
      exact hle hp
  sSup_mul_distrib 𝒮 R := by
    apply RelQuantale.ext
    change SetRel.comp (⋃₀ (toRel '' 𝒮) : SetRel α α) R.toRel = (⨆ T ∈ 𝒮, T * R).toRel
    rw [SetRel.sUnion_comp]
    ext p
    constructor
    · simp only [Set.mem_iUnion, Set.mem_image]
      rintro ⟨_, ⟨T, hT, rfl⟩, hp⟩
      have hle : T * R ≤ ⨆ U ∈ 𝒮, U * R := le_iSup₂_of_le T hT le_rfl
      exact hle hp
    · intro hp
      have hle : (⨆ T ∈ 𝒮, T * R) ≤ ⟨⋃ T ∈ toRel '' 𝒮, T.comp R.toRel⟩ := by
        refine iSup₂_le fun T hT ↦ ?_
        intro q hq
        exact Set.mem_iUnion₂.mpr ⟨T.toRel, ⟨T, hT, rfl⟩, hq⟩
      exact hle hp

instance : BooleanQuantale (RelQuantale α) :=
  BooleanQuantale.ofMonoidCompleteBooleanAlgebra

/-- Relational domain `d(R) = {(x, x) | ∃ y, (x, y) ∈ R}` (`main.tex:132-133`). -/
def relDom (R : RelQuantale α) : RelQuantale α :=
  ⟨{p : α × α | p.1 = p.2 ∧ ∃ y : α, (p.1, y) ∈ R.toRel}⟩

/-- Relational antidomain `ad(R) = {(x, x) | ∀ y, (x, y) ∉ R}` (`main.tex:133-134`). -/
def relAntidom (R : RelQuantale α) : RelQuantale α :=
  ⟨{p : α × α | p.1 = p.2 ∧ ∀ y : α, (p.1, y) ∉ R.toRel}⟩

/-- Membership characterization for `relDom`. -/
theorem mem_relDom {R : RelQuantale α} {x y : α} :
    (x, y) ∈ (relDom R).toRel ↔ x = y ∧ ∃ z : α, (x, z) ∈ R.toRel :=
  Iff.rfl

/-- Membership characterization for `relAntidom`. -/
theorem mem_relAntidom {R : RelQuantale α} {x y : α} :
    (x, y) ∈ (relAntidom R).toRel ↔ x = y ∧ ∀ z : α, (x, z) ∉ R.toRel :=
  Iff.rfl

/-- Binary relations with `relDom` form a domain quantale (`main.tex:294-295, 678`). -/
theorem relDom_isDomainQuantale : IsDomainQuantale (relDom (α := α)) := by
  refine isDomainSemiring_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R ⟨x, y⟩ hxy
    exact ⟨x, ⟨rfl, y, hxy⟩, hxy⟩
  · intro R S
    apply RelQuantale.ext
    ext ⟨x, y⟩
    simp only [mem_relDom]
    constructor
    · rintro ⟨rfl, z, w, hxw, hzw⟩
      obtain ⟨rfl, u, hwu⟩ := mem_relDom.mp hzw
      exact ⟨rfl, u, w, hxw, hwu⟩
    · rintro ⟨rfl, u, w, hxw, hwu⟩
      exact ⟨rfl, w, w, hxw, rfl, u, hwu⟩
  · intro R ⟨x, y⟩ h
    exact h.1
  · apply RelQuantale.ext
    ext ⟨x, y⟩
    rw [zero_eq_bot, mem_relDom]
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ h.elim⟩
  · intro R S
    apply RelQuantale.ext
    ext ⟨x, y⟩
    simp only [add_eq_sup, mem_relDom]
    change (x = y ∧ ∃ z, (x, z) ∈ R.toRel ∨ (x, z) ∈ S.toRel) ↔
      (x = y ∧ ∃ z, (x, z) ∈ R.toRel) ∨ (x = y ∧ ∃ z, (x, z) ∈ S.toRel)
    constructor
    · rintro ⟨rfl, z, h | h⟩
      · exact Or.inl ⟨rfl, z, h⟩
      · exact Or.inr ⟨rfl, z, h⟩
    · rintro (⟨rfl, z, h⟩ | ⟨rfl, z, h⟩)
      · exact ⟨rfl, z, Or.inl h⟩
      · exact ⟨rfl, z, Or.inr h⟩

/-- Binary relations with `relDom` form a full test dioid with domain (`main.tex:231-233`). -/
theorem relDom_isTestDioidWithDomain :
    IsTestDioidWithDomain (subidentities (RelQuantale α)) (relDom (α := α)) :=
  (booleanQuantale_domain_iff_domainSemiring (relDom (α := α))).mpr relDom_isDomainQuantale

/-- Binary relations with `relAntidom` form an antidomain semiring (`main.tex:386-390`). -/
theorem relAntidom_isAntidomainSemiring : IsAntidomainSemiring (relAntidom (α := α)) := by
  classical
  rw [isAntidomainSemiring_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro R
    apply RelQuantale.ext
    ext ⟨x, y⟩
    rw [zero_eq_bot]
    change (∃ z, (x, z) ∈ (relAntidom R).toRel ∧ (z, y) ∈ R.toRel) ↔ False
    simp only [mem_relAntidom, iff_false, not_exists, not_and]
    rintro z ⟨rfl, h⟩ hxy
    exact h y hxy
  · intro R
    apply RelQuantale.ext
    ext ⟨x, y⟩
    rw [add_eq_sup]
    change ((x = y ∧ ∀ z, (x, z) ∉ R.toRel) ∨
      (x = y ∧ ∀ z, ¬(x = z ∧ ∀ w, (x, w) ∉ R.toRel))) ↔ x = y
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · rintro rfl
      by_cases h : ∀ z, (x, z) ∉ R.toRel
      · exact Or.inl ⟨rfl, h⟩
      · refine Or.inr ⟨rfl, ?_⟩
        rintro z ⟨rfl, hz⟩
        exact h hz
  · intro R S ⟨x, y⟩ h
    obtain ⟨hxy, hnot⟩ := mem_relAntidom.mp h
    subst hxy
    refine ⟨rfl, ?_⟩
    rintro z ⟨w, hxw, hwu⟩
    obtain ⟨rfl, hnot2⟩ := mem_relAntidom.mp hwu
    have hex : ∃ u, (w, u) ∈ S.toRel := by
      by_contra hnone
      push Not at hnone
      exact hnot2 w ⟨rfl, hnone⟩
    obtain ⟨u, hwu'⟩ := hex
    exact hnot u ⟨w, hxw, hwu'⟩

/-- In the quantale of binary relations, `d(R) = 1 ⊓ R * ⊤` holds (`main.tex:678-679`). -/
theorem relDom_eq_one_inf_mul_top (R : RelQuantale α) : relDom R = 1 ⊓ (R * ⊤) := by
  apply RelQuantale.ext
  ext ⟨x, y⟩
  change (x = y ∧ ∃ z, (x, z) ∈ R.toRel) ↔
    x = y ∧ ∃ z, (x, z) ∈ R.toRel ∧ (z, y) ∈ (Set.univ : Set (α × α))
  simp

/-- Counterexample for `Y = ∅` in Lemma 5.2(3) (`main.tex:632-642`): in `RelQuantale Bool`,
taking `R = {(false, false)}` gives `d(R) = R` and
`d(R) * sInf ∅ ≠ sInf ((d(R) * ·) '' ∅)`. -/
theorem relQuantale_dom_mul_sInf_empty_ne :
    let R : RelQuantale Bool := ⟨{(false, false)}⟩
    relDom R = R ∧
      relDom R * sInf (∅ : Set (RelQuantale Bool)) ≠
        sInf ((fun Y : RelQuantale Bool ↦ relDom R * Y) '' (∅ : Set (RelQuantale Bool))) := by
  intro R
  have hdom : relDom R = R := by
    apply RelQuantale.ext
    ext ⟨x, y⟩
    simp only [R, mem_relDom, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, z, rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, false, rfl, rfl⟩
  refine ⟨hdom, ?_⟩
  rw [hdom, Set.image_empty, sInf_empty]
  intro hEq
  have hmem : (true, true) ∈ (R * (⊤ : RelQuantale Bool)).toRel := by
    rw [hEq]
    exact Set.mem_univ _
  obtain ⟨z, hz, _⟩ := hmem
  have hfalse : (true, z) = (false, false) := hz
  have : true = false := congrArg Prod.fst hfalse
  exact Bool.noConfusion this

/-- Joint non-vacuity witness on a non-commutative, nontrivial boolean quantale
(`RelQuantale Bool`): exhibits simultaneous inhabitation of `BooleanQuantale` (hence
`UnitalQuantale`, `BooleanMonoid`, `IsFullDioid`), `IsDomainQuantale`, `IsTestDioidWithDomain`,
and `IsAntidomainSemiring` with non-commutative multiplication and `1 < ⊤`. -/
theorem relQuantale_joint_nonvacuity :
    IsFullDioid (RelQuantale Bool) ∧
      IsDomainQuantale (relDom (α := Bool)) ∧
      IsTestDioidWithDomain (subidentities (RelQuantale Bool)) (relDom (α := Bool)) ∧
      IsAntidomainSemiring (relAntidom (α := Bool)) ∧
      (1 : RelQuantale Bool) < ⊤ ∧
      ∃ R S : RelQuantale Bool, R * S ≠ S * R := by
  refine ⟨BooleanMonoid.isFullDioid (RelQuantale Bool), relDom_isDomainQuantale,
    relDom_isTestDioidWithDomain, relAntidom_isAntidomainSemiring, ?_, ?_⟩
  · refine lt_of_le_of_ne le_top ?_
    intro hEq
    have hmem : (false, true) ∈ (1 : RelQuantale Bool).toRel := by
      rw [hEq]
      exact Set.mem_univ _
    exact Bool.noConfusion hmem
  · refine ⟨⟨{(false, true)}⟩, ⟨{(true, true)}⟩, ?_⟩
    intro hEq
    have hmem :
        (false, true) ∈ (⟨{(false, true)}⟩ * ⟨{(true, true)}⟩ : RelQuantale Bool).toRel :=
      ⟨true, rfl, rfl⟩
    rw [hEq] at hmem
    obtain ⟨z, hz1, _⟩ := hmem
    have : false = true := congrArg Prod.fst hz1
    exact Bool.noConfusion this

end RelQuantale

end RelationModel

/-! ### Model 2: Finite Paths over a Directed Graph (`Quiver.Path`) -/

section PathModel

/-- A finite path in a directed graph (quiver) `V` (`main.tex:134-149`), recording its source,
target, and underlying `Quiver.Path`. -/
structure DigraphPath (V : Type u) [Quiver V] where
  /-- Source vertex of the path. -/
  src : V
  /-- Target vertex of the path. -/
  tgt : V
  /-- The underlying finite path from `src` to `tgt`. -/
  path : Quiver.Path src tgt

/-- The quantale of sets of finite paths over a directed graph `V` (`main.tex:134-149`). -/
@[ext]
structure PathQuantale (V : Type u) [Quiver V] where
  /-- The underlying set of finite paths. -/
  toSet : Set (DigraphPath V)

namespace PathQuantale

variable {V : Type u} [Quiver V]

instance : CompleteBooleanAlgebra (PathQuantale V) where
  le P Q := P.toSet ≤ Q.toSet
  lt P Q := P.toSet < Q.toSet
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := PathQuantale.ext (le_antisymm h1 h2)
  sup P Q := ⟨P.toSet ⊔ Q.toSet⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf P Q := ⟨P.toSet ⊓ Q.toSet⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  le_sup_inf _ _ _ := le_sup_inf
  top := ⟨⊤⟩
  le_top _ := le_top
  bot := ⟨⊥⟩
  bot_le _ := bot_le
  sSup 𝒮 := ⟨sSup (toSet '' 𝒮)⟩
  isLUB_sSup 𝒮 := ⟨fun P hP ↦ le_sSup (a := P.toSet) (s := toSet '' 𝒮) ⟨P, hP, rfl⟩,
    fun _ hU ↦ sSup_le (s := toSet '' 𝒮) fun _ ⟨_, hP, hEq⟩ ↦ hEq ▸ hU hP⟩
  sInf 𝒮 := ⟨sInf (toSet '' 𝒮)⟩
  isGLB_sInf 𝒮 := ⟨fun P hP ↦ sInf_le (a := P.toSet) (s := toSet '' 𝒮) ⟨P, hP, rfl⟩,
    fun _ hL ↦ le_sInf (s := toSet '' 𝒮) fun _ ⟨_, hP, hEq⟩ ↦ hEq ▸ hL hP⟩
  compl P := ⟨P.toSetᶜ⟩
  sdiff P Q := ⟨P.toSet \ Q.toSet⟩
  himp P Q := ⟨P.toSet ⇨ Q.toSet⟩
  inf_compl_le_bot P := (inf_compl_eq_bot (a := P.toSet)).le
  top_le_sup_compl P := (sup_compl_eq_top (x := P.toSet)).ge
  sdiff_eq P Q := PathQuantale.ext (sdiff_eq (x := P.toSet) (y := Q.toSet))
  himp_eq P Q := PathQuantale.ext (himp_eq (x := P.toSet) (y := Q.toSet))

instance : Monoid (PathQuantale V) where
  one := ⟨{r : DigraphPath V | ∃ v : V, r = ⟨v, v, Quiver.Path.nil⟩}⟩
  mul P Q :=
    ⟨{r : DigraphPath V |
      ∃ (v : V) (p : Quiver.Path r.src v) (q : Quiver.Path v r.tgt),
        ⟨r.src, v, p⟩ ∈ P.toSet ∧ ⟨v, r.tgt, q⟩ ∈ Q.toSet ∧ p.comp q = r.path}⟩
  mul_assoc P Q R := by
    apply PathQuantale.ext
    ext ⟨u, w, r⟩
    constructor
    · rintro ⟨v₂, pq, p₃, ⟨v₁, p₁, p₂, hp₁, hp₂, hpq⟩, hp₃, hr⟩
      exact ⟨v₁, p₁, p₂.comp p₃, hp₁, ⟨v₂, p₂, p₃, hp₂, hp₃, rfl⟩, by
        dsimp only at hpq hr ⊢
        rw [← Quiver.Path.comp_assoc, hpq, hr]⟩
    · rintro ⟨v₁, p₁, qr, hp₁, ⟨v₂, p₂, p₃, hp₂, hp₃, hqr⟩, hr⟩
      exact ⟨v₂, p₁.comp p₂, p₃, ⟨v₁, p₁, p₂, hp₁, hp₂, rfl⟩, hp₃, by
        dsimp only at hqr hr ⊢
        rw [Quiver.Path.comp_assoc, hqr, hr]⟩
  one_mul P := by
    apply PathQuantale.ext
    ext ⟨u, w, r⟩
    constructor
    · rintro ⟨v, p, q, ⟨a, hEq⟩, hq, hcomp⟩
      cases hEq
      have hr : q = r := by simpa [Quiver.Path.nil_comp] using hcomp
      exact hr ▸ hq
    · intro hr
      exact ⟨u, Quiver.Path.nil, r, ⟨u, rfl⟩, hr, Quiver.Path.nil_comp r⟩
  mul_one P := by
    apply PathQuantale.ext
    ext ⟨u, w, r⟩
    constructor
    · rintro ⟨v, p, q, hp, ⟨a, hEq⟩, hcomp⟩
      cases hEq
      have hr : p = r := by simpa [Quiver.Path.comp_nil] using hcomp
      exact hr ▸ hp
    · intro hr
      exact ⟨w, r, Quiver.Path.nil, hr, ⟨w, rfl⟩, Quiver.Path.comp_nil r⟩

instance : IsQuantale (PathQuantale V) where
  mul_sSup_distrib P 𝒮 := by
    apply PathQuantale.ext
    ext ⟨u, w, r⟩
    constructor
    · rintro ⟨v, p, q, hp, hq, hcomp⟩
      obtain ⟨_, ⟨Q, hQ, rfl⟩, hqQ⟩ := hq
      have hle : P * Q ≤ ⨆ T ∈ 𝒮, P * T := le_iSup₂_of_le Q hQ le_rfl
      exact hle ⟨v, p, q, hp, hqQ, hcomp⟩
    · intro hr
      have hle : (⨆ T ∈ 𝒮, P * T) ≤ P * sSup 𝒮 := by
        refine iSup₂_le fun Q hQ ↦ ?_
        rintro ⟨a, b, s⟩ ⟨v, p, q, hp, hq, hcomp⟩
        exact ⟨v, p, q, hp, ⟨Q.toSet, ⟨Q, hQ, rfl⟩, hq⟩, hcomp⟩
      exact hle hr
  sSup_mul_distrib 𝒮 Q := by
    apply PathQuantale.ext
    ext ⟨u, w, r⟩
    constructor
    · rintro ⟨v, p, q, hp, hq, hcomp⟩
      obtain ⟨_, ⟨P, hP, rfl⟩, hpP⟩ := hp
      have hle : P * Q ≤ ⨆ T ∈ 𝒮, T * Q := le_iSup₂_of_le P hP le_rfl
      exact hle ⟨v, p, q, hpP, hq, hcomp⟩
    · intro hr
      have hle : (⨆ T ∈ 𝒮, T * Q) ≤ sSup 𝒮 * Q := by
        refine iSup₂_le fun P hP ↦ ?_
        rintro ⟨a, b, s⟩ ⟨v, p, q, hp, hq, hcomp⟩
        exact ⟨v, p, q, ⟨P.toSet, ⟨P, hP, rfl⟩, hp⟩, hq, hcomp⟩
      exact hle hr

instance : BooleanQuantale (PathQuantale V) :=
  BooleanQuantale.ofMonoidCompleteBooleanAlgebra

/-- Path domain `d(P) = {⟨v, v, nil⟩ | ∃ w (p : Path v w), ⟨v, w, p⟩ ∈ P}` (`main.tex:147`). -/
def pathDom (P : PathQuantale V) : PathQuantale V :=
  ⟨{r : DigraphPath V |
    ∃ (u v : V) (p : Quiver.Path u v), ⟨u, v, p⟩ ∈ P.toSet ∧ r = ⟨u, u, Quiver.Path.nil⟩}⟩

/-- Path antidomain `ad(P) = {⟨u, u, nil⟩ | ∀ v (p : Path u v), ⟨u, v, p⟩ ∉ P}`
(`main.tex:148-149`). -/
def pathAntidom (P : PathQuantale V) : PathQuantale V :=
  ⟨{r : DigraphPath V |
    ∃ u : V, (∀ (v : V) (p : Quiver.Path u v), ⟨u, v, p⟩ ∉ P.toSet) ∧
      r = ⟨u, u, Quiver.Path.nil⟩}⟩

/-- Sets of finite paths with `pathDom` form a domain quantale (`main.tex:294-295, 680`). -/
theorem pathDom_isDomainQuantale : IsDomainQuantale (pathDom (V := V)) := by
  refine isDomainSemiring_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro P ⟨u, w, r⟩ hr
    exact ⟨u, Quiver.Path.nil, r, ⟨u, w, r, hr, rfl⟩, hr, Quiver.Path.nil_comp r⟩
  · intro P Q
    apply PathQuantale.ext
    ext r
    constructor
    · rintro ⟨u, w, pq, ⟨v, p, q, hp, ⟨a, b, s, hs, hEq⟩, _⟩, rfl⟩
      cases hEq
      exact ⟨u, b, p.comp s, ⟨_, p, s, hp, hs, rfl⟩, rfl⟩
    · rintro ⟨u, b, ps, ⟨v, p, s, hp, hs, _⟩, rfl⟩
      exact ⟨u, v, p, ⟨v, p, Quiver.Path.nil, hp, ⟨v, b, s, hs, rfl⟩, Quiver.Path.comp_nil p⟩,
        rfl⟩
  · intro P r ⟨u, _, _, _, hr⟩
    exact ⟨u, hr⟩
  · apply PathQuantale.ext
    ext r
    rw [zero_eq_bot]
    change (∃ u v p, ⟨u, v, p⟩ ∈ (∅ : Set (DigraphPath V)) ∧ r = ⟨u, u, Quiver.Path.nil⟩) ↔ False
    simp
  · intro P Q
    apply PathQuantale.ext
    ext r
    rw [add_eq_sup]
    change (∃ u v p, (⟨u, v, p⟩ ∈ P.toSet ∨ ⟨u, v, p⟩ ∈ Q.toSet) ∧ r = ⟨u, u, Quiver.Path.nil⟩) ↔
      (∃ u v p, ⟨u, v, p⟩ ∈ P.toSet ∧ r = ⟨u, u, Quiver.Path.nil⟩) ∨
      (∃ u v p, ⟨u, v, p⟩ ∈ Q.toSet ∧ r = ⟨u, u, Quiver.Path.nil⟩)
    constructor
    · rintro ⟨u, v, p, h | h, hr⟩
      · exact Or.inl ⟨u, v, p, h, hr⟩
      · exact Or.inr ⟨u, v, p, h, hr⟩
    · rintro (⟨u, v, p, h, hr⟩ | ⟨u, v, p, h, hr⟩)
      · exact ⟨u, v, p, Or.inl h, hr⟩
      · exact ⟨u, v, p, Or.inr h, hr⟩

/-- Sets of finite paths with `pathDom` form a full test dioid with domain (`main.tex:231-233`). -/
theorem pathDom_isTestDioidWithDomain :
    IsTestDioidWithDomain (subidentities (PathQuantale V)) (pathDom (V := V)) :=
  (booleanQuantale_domain_iff_domainSemiring (pathDom (V := V))).mpr pathDom_isDomainQuantale

/-- Sets of finite paths with `pathAntidom` form an antidomain semiring (`main.tex:386-390`). -/
theorem pathAntidom_isAntidomainSemiring : IsAntidomainSemiring (pathAntidom (V := V)) := by
  classical
  rw [isAntidomainSemiring_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro P
    apply PathQuantale.ext
    ext ⟨u, w, r⟩
    rw [zero_eq_bot]
    change (∃ v p q, ⟨u, v, p⟩ ∈ (pathAntidom P).toSet ∧ ⟨v, w, q⟩ ∈ P.toSet ∧
      p.comp q = r) ↔ False
    simp only [iff_false, not_exists, not_and]
    rintro v p q ⟨a, hnot, hEq⟩ hq _
    cases hEq
    exact hnot w q hq
  · intro P
    apply PathQuantale.ext
    ext r
    rw [add_eq_sup]
    change (r ∈ (pathAntidom P).toSet ∨ r ∈ (pathAntidom (pathAntidom P)).toSet) ↔
      ∃ u : V, r = ⟨u, u, Quiver.Path.nil⟩
    constructor
    · rintro (⟨u, _, hr⟩ | ⟨u, _, hr⟩) <;> exact ⟨u, hr⟩
    · rintro ⟨u, rfl⟩
      by_cases h : ∀ (v : V) (p : Quiver.Path u v), ⟨u, v, p⟩ ∉ P.toSet
      · exact Or.inl ⟨u, h, rfl⟩
      · refine Or.inr ⟨u, ?_, rfl⟩
        rintro v p ⟨a, ha, hEq⟩
        cases hEq
        exact h ha
  · intro P Q r hr
    obtain ⟨u, hnot, rfl⟩ := hr
    refine ⟨u, ?_, rfl⟩
    rintro v pq ⟨w, p, q, hp, ⟨a, hnot2, hEq⟩, _⟩
    cases hEq
    have hex : ∃ (b : V) (s : Quiver.Path v b), ⟨v, b, s⟩ ∈ Q.toSet := by
      by_contra hnone
      push Not at hnone
      exact hnot2 v Quiver.Path.nil ⟨v, hnone, rfl⟩
    obtain ⟨b, s, hs⟩ := hex
    exact hnot b (p.comp s) ⟨v, p, s, hp, hs, rfl⟩

/-- `pathDom P = ⊥ ↔ P = ⊥` (`main.tex:685`). -/
theorem pathDom_eq_bot_iff (P : PathQuantale V) : pathDom P = ⊥ ↔ P = ⊥ := by
  constructor
  · intro h
    apply PathQuantale.ext
    ext ⟨u, v, p⟩
    change ⟨u, v, p⟩ ∈ P.toSet ↔ False
    simp only [iff_false]
    intro hp
    have hmem : ⟨u, u, Quiver.Path.nil⟩ ∈ (pathDom P).toSet := ⟨u, v, p, hp, rfl⟩
    rw [h] at hmem
    exact hmem
  · rintro rfl
    rw [← zero_eq_bot]
    exact pathDom_isDomainQuantale.dom_zero

/-- If every path in `P` has at least one edge (length `> 1` in vertices), then `1 ⊓ P * ⊤ = ⊥`
(`main.tex:683-684`). -/
theorem one_inf_mul_top_eq_bot_of_length_pos {P : PathQuantale V}
    (hlen : ∀ r ∈ P.toSet, 0 < r.path.length) :
    (1 : PathQuantale V) ⊓ (P * ⊤) = ⊥ := by
  apply PathQuantale.ext
  ext r
  change (r ∈ (1 : PathQuantale V).toSet ∧ r ∈ (P * ⊤).toSet) ↔ False
  simp only [iff_false, not_and]
  rintro ⟨v, rfl⟩ ⟨w, p, q, hp, _, hcomp⟩
  have hpos : 0 < p.length := hlen ⟨v, w, p⟩ hp
  have hzero : p.length + q.length = 0 := by
    have hlen_eq := congrArg Quiver.Path.length hcomp
    simpa [Quiver.Path.length_comp] using hlen_eq
  omega

/-- The relation-algebraic formula `d(P) = 1 ⊓ P * ⊤` is too restrictive (`main.tex:678-688`):
it fails for every nonempty set `P` of paths of edge-length `≥ 1` (vertex-length `> 1`). -/
theorem pathDom_ne_one_inf_mul_top {P : PathQuantale V} (hne : P ≠ ⊥)
    (hlen : ∀ r ∈ P.toSet, 0 < r.path.length) :
    pathDom P ≠ (1 : PathQuantale V) ⊓ (P * ⊤) := by
  rw [one_inf_mul_top_eq_bot_of_length_pos hlen]
  intro hEq
  exact hne ((pathDom_eq_bot_iff P).mp hEq)

/-- A concrete two-vertex directed graph with a single edge `false ⟶ true`. -/
structure TwoVertexDigraph where
  /-- Vertex label (`false` or `true`). -/
  vertex : Bool
deriving DecidableEq

instance : Quiver TwoVertexDigraph where
  Hom u v := PLift (u.vertex = false ∧ v.vertex = true)

/-- Concrete witness (`main.tex:678-688`): in the path quantale over `TwoVertexDigraph`, there
exists a path set `P` with `pathDom P ≠ 1 ⊓ (P * ⊤)`. -/
theorem exists_pathDom_ne_one_inf_mul_top :
    ∃ P : PathQuantale TwoVertexDigraph,
      pathDom P ≠ (1 : PathQuantale TwoVertexDigraph) ⊓ (P * ⊤) := by
  let e : (⟨false⟩ : TwoVertexDigraph) ⟶ ⟨true⟩ := PLift.up ⟨rfl, rfl⟩
  let P : PathQuantale TwoVertexDigraph := ⟨{⟨⟨false⟩, ⟨true⟩, e.toPath⟩}⟩
  refine ⟨P, pathDom_ne_one_inf_mul_top ?_ ?_⟩
  · intro hbot
    have hmem : (⟨⟨false⟩, ⟨true⟩, e.toPath⟩ : DigraphPath TwoVertexDigraph) ∈ P.toSet := rfl
    rw [hbot] at hmem
    exact hmem
  · intro r hr
    rcases hr with rfl
    simp [Quiver.Hom.toPath]

end PathQuantale

end PathModel

/-! ### Examples 2.10 & 2.15: Three-Element Distributive Lattice Dioid -/

section LatticeExamples

/-- A bounded distributive lattice `L` viewed as a dioid with `+ = ⊔`, `* = ⊓`, `0 = ⊥`, `1 = ⊤`
(`main.tex:303-307`). -/
@[ext]
structure LatticeDioid (L : Type u) where
  /-- The underlying lattice element. -/
  val : L

namespace LatticeDioid

instance {L : Type u} [DistribLattice L] [BoundedOrder L] : IdemSemiring (LatticeDioid L) where
  add x y := ⟨x.val ⊔ y.val⟩
  zero := ⟨⊥⟩
  add_assoc _ _ _ := LatticeDioid.ext (sup_assoc _ _ _)
  zero_add _ := LatticeDioid.ext (bot_sup_eq _)
  add_zero _ := LatticeDioid.ext (sup_bot_eq _)
  add_comm _ _ := LatticeDioid.ext (sup_comm _ _)
  nsmul n x := if n = 0 then ⟨⊥⟩ else x
  nsmul_zero _ := rfl
  nsmul_succ n x := by
    cases n with
    | zero => exact LatticeDioid.ext (bot_sup_eq x.val).symm
    | succ k => exact LatticeDioid.ext (sup_idem x.val).symm
  mul x y := ⟨x.val ⊓ y.val⟩
  one := ⟨⊤⟩
  mul_assoc _ _ _ := LatticeDioid.ext (inf_assoc _ _ _)
  one_mul _ := LatticeDioid.ext (top_inf_eq _)
  mul_one _ := LatticeDioid.ext (inf_top_eq _)
  left_distrib _ _ _ := LatticeDioid.ext (inf_sup_left _ _ _)
  right_distrib _ _ _ := LatticeDioid.ext (inf_sup_right _ _ _)
  zero_mul _ := LatticeDioid.ext (bot_inf_eq _)
  mul_zero _ := LatticeDioid.ext (inf_bot_eq _)
  le x y := x.val ≤ y.val
  lt x y := x.val < y.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := LatticeDioid.ext (le_antisymm h1 h2)
  sup x y := ⟨x.val ⊔ y.val⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  bot := ⟨⊥⟩
  bot_le _ := bot_le
  add_eq_sup _ _ := rfl

instance {L : Type u} [CompleteDistribLattice L] : CompleteLattice (LatticeDioid L) where
  le x y := x.val ≤ y.val
  lt x y := x.val < y.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := LatticeDioid.ext (le_antisymm h1 h2)
  sup x y := ⟨x.val ⊔ y.val⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf x y := ⟨x.val ⊓ y.val⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  top := ⟨⊤⟩
  le_top _ := le_top
  bot := ⟨⊥⟩
  bot_le _ := bot_le
  sSup S := ⟨sSup (val '' S)⟩
  isLUB_sSup _ := ⟨fun x hx ↦ le_sSup ⟨x, hx, rfl⟩,
    fun _ hu ↦ sSup_le fun _ ⟨_, hx, hEq⟩ ↦ hEq ▸ hu hx⟩
  sInf S := ⟨sInf (val '' S)⟩
  isGLB_sInf _ := ⟨fun x hx ↦ sInf_le ⟨x, hx, rfl⟩,
    fun _ hl ↦ le_sInf fun _ ⟨_, hx, hEq⟩ ↦ hEq ▸ hl hx⟩

instance {L : Type u} [CompleteDistribLattice L] : IsQuantale (LatticeDioid L) where
  mul_sSup_distrib x S := by
    apply LatticeDioid.ext
    change x.val ⊓ sSup (val '' S) = (⨆ y ∈ S, x * y).val
    rw [inf_sSup_eq]
    apply le_antisymm
    · refine iSup₂_le ?_
      rintro _ ⟨y, hy, rfl⟩
      exact le_iSup₂_of_le (f := fun y (_ : y ∈ S) ↦ x * y) y hy le_rfl
    · have hle : (⨆ y ∈ S, x * y) ≤ ⟨⨆ b ∈ val '' S, x.val ⊓ b⟩ := by
        refine iSup₂_le fun y hy ↦ ?_
        exact le_iSup₂_of_le y.val ⟨y, hy, rfl⟩ le_rfl
      exact hle
  sSup_mul_distrib S y := by
    apply LatticeDioid.ext
    change sSup (val '' S) ⊓ y.val = (⨆ x ∈ S, x * y).val
    rw [sSup_inf_eq]
    apply le_antisymm
    · refine iSup₂_le ?_
      rintro _ ⟨x, hx, rfl⟩
      exact le_iSup₂_of_le (f := fun x (_ : x ∈ S) ↦ x * y) x hx le_rfl
    · have hle : (⨆ x ∈ S, x * y) ≤ ⟨⨆ a ∈ val '' S, a ⊓ y.val⟩ := by
        refine iSup₂_le fun x hx ↦ ?_
        exact le_iSup₂_of_le x.val ⟨x, hx, rfl⟩ le_rfl
      exact hle

instance {L : Type u} [CompleteDistribLattice L] : UnitalQuantale (LatticeDioid L) where
  __ := (inferInstance : IdemSemiring (LatticeDioid L))
  __ := (inferInstance : CompleteLattice (LatticeDioid L))
  __ := (inferInstance : IsQuantale (LatticeDioid L))

end LatticeDioid

/-- The three-element chain `0 < a < 1` (`Fin 3`) as a lattice dioid
(`main.tex:303-307, 375-384`). -/
abbrev Chain3 : Type := LatticeDioid (Fin 3)

private theorem fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (x : Fin 3) :
    P x := by
  rcases x with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2

/-- Example 2.10 (`\label{ex:lattice1}`, `main.tex:303-307`): on the three-element chain
`0 < a < 1`, `d = id` is a domain semiring (and domain quantale) with `S_d = S₁ = univ`, yet
`S_d` is not a boolean algebra (and `Chain3` is not full). -/
theorem example_lattice1 :
    IsDomainQuantale (id : Chain3 → Chain3) ∧
      domSet (id : Chain3 → Chain3) = Set.univ ∧
      domSet (id : Chain3 → Chain3) = subidentities Chain3 ∧
      ¬ IsTestAlgebra (domSet (id : Chain3 → Chain3)) ∧
      ¬ IsFullDioid Chain3 := by
  have hdom : IsDomainQuantale (id : Chain3 → Chain3) := by
    refine isDomainSemiring_iff.mpr ⟨fun x ↦ le_of_eq (LatticeDioid.ext (inf_idem x.val)).symm,
      fun _ _ ↦ rfl, fun x ↦ le_top (a := x.val), rfl, fun _ _ ↦ rfl⟩
  have hdom_univ : domSet (id : Chain3 → Chain3) = Set.univ := by
    ext x; simp [mem_domSet]
  have hsub_univ : subidentities Chain3 = Set.univ := by
    ext x
    simp only [mem_subidentities, Set.mem_univ, iff_true]
    exact le_top (a := x.val)
  have hnotB : ¬ IsTestAlgebra (domSet (id : Chain3 → Chain3)) := by
    intro hB
    have hmem : (⟨1⟩ : Chain3) ∈ domSet (id : Chain3 → Chain3) := by rw [hdom_univ]; trivial
    obtain ⟨⟨q⟩, _, hadd, hmul, _⟩ := hB.exists_compl hmem
    have hadd' : (1 : Fin 3) ⊔ q = 2 := congrArg LatticeDioid.val hadd
    have hmul' : (1 : Fin 3) ⊓ q = 0 := congrArg LatticeDioid.val hmul
    refine fin3_cases (P := fun q : Fin 3 ↦ (1 : Fin 3) ⊔ q = 2 → (1 : Fin 3) ⊓ q = 0 → False)
      (by decide) (by decide) (by decide) q hadd' hmul'
  have hnotFull : ¬ IsFullDioid Chain3 := by
    intro hfull
    rw [hdom.isFullDioid_iff] at hfull
    exact hnotB hfull.1
  exact ⟨hdom, hdom_univ, hdom_univ.trans hsub_univ.symm, hnotB, hnotFull⟩

/-- Domain map of Example 2.15 (`\label{ex:lattice2}`, `main.tex:375-384`):
`0 ↦ 0, a ↦ 1, 1 ↦ 1`. -/
def chain3Dom (x : Chain3) : Chain3 :=
  if x.val = 0 then ⟨0⟩ else ⟨2⟩

/-- Antidomain map of Example 2.15 (`\label{ex:lattice2}`, `main.tex:375-384`):
`0 ↦ 1, a ↦ 0, 1 ↦ 0`. -/
def chain3Antidom (x : Chain3) : Chain3 :=
  if x.val = 0 then ⟨2⟩ else ⟨0⟩

/-- Example 2.15 (`\label{ex:lattice2}`, `main.tex:375-384`): on `0 < a < 1`, `chain3Dom` defines
a domain quantale, `chain3Antidom` defines the corresponding antidomain semiring,
`(Chain3, S_d, chain3Dom)` is a test dioid with domain, and `S_d = {0, 1} = maxTestSet Chain3` is
a strict subset of `S₁`. -/
theorem example_lattice2 :
    IsDomainQuantale chain3Dom ∧
      IsAntidomainSemiring chain3Antidom ∧
      IsTestDioidWithDomain (domSet chain3Dom) chain3Dom ∧
      domSet chain3Dom = ({0, 1} : Set Chain3) ∧
      domSet chain3Dom = maxTestSet Chain3 ∧
      domSet chain3Dom ⊂ subidentities Chain3 := by
  have had : IsAntidomainSemiring chain3Antidom := by
    rw [isAntidomainSemiring_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨x⟩
      refine fin3_cases (P := fun x : Fin 3 ↦ chain3Antidom ⟨x⟩ * ⟨x⟩ = 0) ?_ ?_ ?_ x <;>
        exact LatticeDioid.ext (by decide)
    · rintro ⟨x⟩
      refine fin3_cases
        (P := fun x : Fin 3 ↦ chain3Antidom ⟨x⟩ + chain3Antidom (chain3Antidom ⟨x⟩) = 1)
        ?_ ?_ ?_ x <;> exact LatticeDioid.ext (by decide)
    · rintro ⟨x⟩ ⟨y⟩
      refine fin3_cases (P := fun x : Fin 3 ↦
          chain3Antidom (⟨x⟩ * ⟨y⟩) ≤ chain3Antidom (⟨x⟩ * chain3Antidom (chain3Antidom ⟨y⟩)))
        ?_ ?_ ?_ x <;>
      refine fin3_cases (P := fun y : Fin 3 ↦
          chain3Antidom (_ * ⟨y⟩) ≤ chain3Antidom (_ * chain3Antidom (chain3Antidom ⟨y⟩)))
        ?_ ?_ ?_ y <;>
      exact Fin.le_def.mpr (by decide)
  have hcomp : chain3Antidom ∘ chain3Antidom = chain3Dom := by
    funext ⟨x⟩
    refine fin3_cases (P := fun x : Fin 3 ↦ chain3Antidom (chain3Antidom ⟨x⟩) = chain3Dom ⟨x⟩)
      ?_ ?_ ?_ x <;> exact LatticeDioid.ext (by decide)
  have htd : IsTestDioidWithDomain (domSet chain3Dom) chain3Dom := by
    rw [← hcomp]
    exact had.toTestDioidWithDomain
  have hdom : IsDomainQuantale chain3Dom := htd.toDomainSemiring.1
  have hset : domSet chain3Dom = ({0, 1} : Set Chain3) := by
    ext ⟨x⟩
    rw [mem_domSet]
    refine fin3_cases
      (P := fun x : Fin 3 ↦ chain3Dom ⟨x⟩ = ⟨x⟩ ↔ (⟨x⟩ : Chain3) ∈ ({0, 1} : Set Chain3))
      ?_ ?_ ?_ x
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ rfl⟩
    · constructor
      · intro h; exact absurd (congrArg LatticeDioid.val h) (by decide)
      · rintro (h | h) <;> exact absurd (congrArg LatticeDioid.val h) (by decide)
    · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ rfl⟩
  have hmax : domSet chain3Dom = maxTestSet Chain3 := htd.testAlgebra_eq_maxTestSet
  have hssub : domSet chain3Dom ⊂ subidentities Chain3 := by
    refine ⟨hdom.domSet_subset_subidentities, ?_⟩
    intro hsub
    have hmem : (⟨1⟩ : Chain3) ∈ domSet chain3Dom :=
      hsub (mem_subidentities.mpr (le_top (a := (1 : Fin 3))))
    rw [hset] at hmem
    rcases hmem with h0 | h1
    · exact absurd (congrArg LatticeDioid.val h0) (by decide)
    · exact absurd (congrArg LatticeDioid.val h1) (by decide)
  exact ⟨hdom, had, htd, hset, hmax, hssub⟩

end LatticeExamples

/-! ### Example 3.6: Full Test Dioid / Boolean Quantale Failing Locality -/

section LocalityExample

/-- The 4-element boolean quantale `{0, 1, a, ⊤}` from Example 3.6 (`\label{ex:locality}`,
`main.tex:502-510, 657-661`), represented on `Bool × Bool` with `0 = (false, false)`,
`1 = (true, false)`, `a = (false, true)`, `⊤ = (true, true)`, and multiplication
`(x₁, x₂) * (y₁, y₂) = (x₁ ∧ y₁, (x₁ ∧ y₂) ∨ (x₂ ∧ y₁))` (dual numbers over `Bool`). -/
@[ext]
structure LocalityEx where
  /-- Pair of booleans representing the element in the 4-element boolean algebra. -/
  toPair : Bool × Bool
deriving DecidableEq

namespace LocalityEx

/-- The element `a` of Example 3.6 (`main.tex:503`). -/
def elemA : LocalityEx := ⟨(false, true)⟩

instance : BooleanAlgebra LocalityEx where
  le x y := x.toPair ≤ y.toPair
  lt x y := x.toPair < y.toPair
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := LocalityEx.ext (le_antisymm h1 h2)
  sup x y := ⟨x.toPair ⊔ y.toPair⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf x y := ⟨x.toPair ⊓ y.toPair⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  le_sup_inf _ _ _ := le_sup_inf
  top := ⟨(true, true)⟩
  le_top _ := ⟨Bool.le_true _, Bool.le_true _⟩
  bot := ⟨(false, false)⟩
  bot_le _ := ⟨Bool.false_le _, Bool.false_le _⟩
  compl x := ⟨x.toPairᶜ⟩
  sdiff x y := ⟨x.toPair \ y.toPair⟩
  himp x y := ⟨x.toPair ⇨ y.toPair⟩
  inf_compl_le_bot x := (inf_compl_eq_bot (a := x.toPair)).le
  top_le_sup_compl x := (sup_compl_eq_top (x := x.toPair)).ge
  sdiff_eq x y := LocalityEx.ext (sdiff_eq (x := x.toPair) (y := y.toPair))
  himp_eq x y := LocalityEx.ext (himp_eq (x := x.toPair) (y := y.toPair))

instance : DecidableLE LocalityEx :=
  fun x y ↦ inferInstanceAs (Decidable (x.toPair ≤ y.toPair))

instance : DecidableLT LocalityEx :=
  fun x y ↦ decidable_of_iff (x.toPair ≤ y.toPair ∧ ¬ y.toPair ≤ x.toPair) lt_iff_le_not_ge.symm

instance : Semiring LocalityEx where
  add x y := ⟨x.toPair ⊔ y.toPair⟩
  zero := ⟨(false, false)⟩
  add_assoc _ _ _ := LocalityEx.ext (sup_assoc _ _ _)
  zero_add _ := LocalityEx.ext (bot_sup_eq _)
  add_zero _ := LocalityEx.ext (sup_bot_eq _)
  add_comm _ _ := LocalityEx.ext (sup_comm _ _)
  nsmul n x := if n = 0 then ⟨(false, false)⟩ else x
  nsmul_zero _ := rfl
  nsmul_succ n x := by
    cases n with
    | zero => exact LocalityEx.ext (bot_sup_eq x.toPair).symm
    | succ k => exact LocalityEx.ext (sup_idem x.toPair).symm
  one := ⟨(true, false)⟩
  mul x y :=
    ⟨(x.toPair.1 && y.toPair.1, (x.toPair.1 && y.toPair.2) || (x.toPair.2 && y.toPair.1))⟩
  mul_assoc := by
    rintro ⟨⟨x1, x2⟩⟩ ⟨⟨y1, y2⟩⟩ ⟨⟨z1, z2⟩⟩
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases z1 <;> cases z2 <;> rfl
  one_mul := by
    rintro ⟨⟨x1, x2⟩⟩
    cases x1 <;> cases x2 <;> rfl
  mul_one := by
    rintro ⟨⟨x1, x2⟩⟩
    cases x1 <;> cases x2 <;> rfl
  left_distrib := by
    rintro ⟨⟨x1, x2⟩⟩ ⟨⟨y1, y2⟩⟩ ⟨⟨z1, z2⟩⟩
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases z1 <;> cases z2 <;> rfl
  right_distrib := by
    rintro ⟨⟨x1, x2⟩⟩ ⟨⟨y1, y2⟩⟩ ⟨⟨z1, z2⟩⟩
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases z1 <;> cases z2 <;> rfl
  zero_mul := by
    rintro ⟨⟨x1, x2⟩⟩
    cases x1 <;> cases x2 <;> rfl
  mul_zero := by
    rintro ⟨⟨x1, x2⟩⟩
    cases x1 <;> cases x2 <;> rfl

instance : BooleanMonoid LocalityEx :=
  BooleanMonoid.ofSemiringBooleanAlgebra fun _ _ ↦ rfl

instance : Fintype LocalityEx where
  elems := {⟨(false, false)⟩, ⟨(false, true)⟩, ⟨(true, false)⟩, ⟨(true, true)⟩}
  complete := by
    rintro ⟨⟨x1, x2⟩⟩
    cases x1 <;> cases x2 <;> decide

noncomputable instance : BooleanQuantale LocalityEx :=
  BooleanMonoid.toBooleanQuantaleOfFintype LocalityEx

/-- The predomain map of Example 3.6 (`main.tex:506-507`): `0 ↦ 0` and every other element to `1`.
-/
def localityDom (x : LocalityEx) : LocalityEx :=
  if x = 0 then 0 else 1

/-- Example 3.6 (`\label{ex:locality}`, `main.tex:502-510, 657-661`): `LocalityEx` is a boolean
quantale (hence full test dioid) where `1` and `a` are incomparable, `a * a = 0`,
`a * ⊤ = a`, `⊤ * a = a`, `⊤ * ⊤ = ⊤`, `localityDom` equals `adjPredomain` and satisfies
`\eqref{eq:lla}` and `\eqref{eq:d-adj}`, yet violates locality (`d(a * d(a)) = 1 > 0 = d(a * a)`),
so no domain semiring operation exists on `LocalityEx`. -/
theorem example_locality :
    ¬ (elemA ≤ (1 : LocalityEx)) ∧
      ¬ ((1 : LocalityEx) ≤ elemA) ∧
      elemA * elemA = 0 ∧
      elemA * ⊤ = elemA ∧
      ⊤ * elemA = elemA ∧
      (⊤ : LocalityEx) * ⊤ = ⊤ ∧
      SatisfiesLLA (subidentities LocalityEx) localityDom ∧
      SatisfiesDAdj (subidentities LocalityEx) localityDom ∧
      IsTestDioidWithPredomain (subidentities LocalityEx) localityDom ∧
      localityDom = BooleanQuantale.adjPredomain ∧
      localityDom (elemA * localityDom elemA) = 1 ∧
      localityDom (elemA * elemA) = 0 ∧
      ¬ (localityDom (elemA * localityDom elemA) ≤ localityDom (elemA * elemA)) ∧
      ∀ d : LocalityEx → LocalityEx, ¬ IsDomainSemiring d := by
  have hlla : SatisfiesLLA (subidentities LocalityEx) localityDom := by
    rw [satisfiesLLA_iff]
    rintro ⟨⟨x1, x2⟩⟩ ⟨⟨p1, p2⟩⟩ hp
    have hp1 : (p1, p2) ≤ (true, false) := mem_subidentities.mp hp
    cases x1 <;> cases x2 <;> cases p1 <;> cases p2 <;>
      first | (exfalso; exact absurd hp1 (by decide)) | exact (by decide)
  have hpre : IsTestDioidWithPredomain (subidentities LocalityEx) localityDom :=
    (fullDioid_of_lla_isTestDioidWithPredomain (BooleanMonoid.isFullDioid LocalityEx) hlla).1
  have hadj : SatisfiesDAdj (subidentities LocalityEx) localityDom := hpre.dAdj
  have heq_adj : localityDom = BooleanQuantale.adjPredomain :=
    funext fun x ↦ BooleanQuantale.eq_adjPredomain_of_dAdj hadj x
  have hfail : ¬ (localityDom (elemA * localityDom elemA) ≤ localityDom (elemA * elemA)) := by
    decide
  have hnodom : ∀ d : LocalityEx → LocalityEx, ¬ IsDomainSemiring d := by
    intro d hd
    have htd : IsTestDioidWithDomain (subidentities LocalityEx) d :=
      (booleanQuantale_domain_iff_domainSemiring d).mpr hd
    have hd_eq : d = localityDom := by
      funext x
      rw [BooleanQuantale.eq_adjPredomain_of_dAdj htd.toIsTestDioidWithPredomain.dAdj x, ← heq_adj]
    rw [hd_eq] at htd
    exact hfail (htd.locality elemA elemA)
  refine ⟨by decide, by decide, rfl, rfl, rfl, rfl, hlla, hadj, hpre, heq_adj,
    rfl, rfl, hfail, hnodom⟩

end LocalityEx

end LocalityExample

/-! ### Section 5: Weakness of the Relation-Algebraic Identity `d(x) = 1 ⊓ x * ⊤` -/

section RelIdWeakExample

/-- The 4-element boolean quantale `{⊥, 1, a, ⊤}` from Section 5 (`main.tex:671-676`), with
`a * a = a * ⊤ = ⊤ * a = a` and `⊤ * ⊤ = ⊤`, represented on `Bool × Bool`. -/
@[ext]
structure RelIdWeakEx where
  /-- Pair of booleans representing the element in the 4-element boolean algebra. -/
  toPair : Bool × Bool
deriving DecidableEq

namespace RelIdWeakEx

/-- The element `a` of the counterexample (`main.tex:671-674`). -/
def elemA : RelIdWeakEx := ⟨(false, true)⟩

instance : BooleanAlgebra RelIdWeakEx where
  le x y := x.toPair ≤ y.toPair
  lt x y := x.toPair < y.toPair
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := RelIdWeakEx.ext (le_antisymm h1 h2)
  sup x y := ⟨x.toPair ⊔ y.toPair⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf x y := ⟨x.toPair ⊓ y.toPair⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  le_sup_inf _ _ _ := le_sup_inf
  top := ⟨(true, true)⟩
  le_top _ := ⟨Bool.le_true _, Bool.le_true _⟩
  bot := ⟨(false, false)⟩
  bot_le _ := ⟨Bool.false_le _, Bool.false_le _⟩
  compl x := ⟨x.toPairᶜ⟩
  sdiff x y := ⟨x.toPair \ y.toPair⟩
  himp x y := ⟨x.toPair ⇨ y.toPair⟩
  inf_compl_le_bot x := (inf_compl_eq_bot (a := x.toPair)).le
  top_le_sup_compl x := (sup_compl_eq_top (x := x.toPair)).ge
  sdiff_eq x y := RelIdWeakEx.ext (sdiff_eq (x := x.toPair) (y := y.toPair))
  himp_eq x y := RelIdWeakEx.ext (himp_eq (x := x.toPair) (y := y.toPair))

instance : DecidableLE RelIdWeakEx :=
  fun x y ↦ inferInstanceAs (Decidable (x.toPair ≤ y.toPair))

instance : DecidableLT RelIdWeakEx :=
  fun x y ↦ decidable_of_iff (x.toPair ≤ y.toPair ∧ ¬ y.toPair ≤ x.toPair) lt_iff_le_not_ge.symm

instance : Semiring RelIdWeakEx where
  add x y := ⟨x.toPair ⊔ y.toPair⟩
  zero := ⟨(false, false)⟩
  add_assoc _ _ _ := RelIdWeakEx.ext (sup_assoc _ _ _)
  zero_add _ := RelIdWeakEx.ext (bot_sup_eq _)
  add_zero _ := RelIdWeakEx.ext (sup_bot_eq _)
  add_comm _ _ := RelIdWeakEx.ext (sup_comm _ _)
  nsmul n x := if n = 0 then ⟨(false, false)⟩ else x
  nsmul_zero _ := rfl
  nsmul_succ n x := by
    cases n with
    | zero => exact RelIdWeakEx.ext (bot_sup_eq x.toPair).symm
    | succ k => exact RelIdWeakEx.ext (sup_idem x.toPair).symm
  one := ⟨(true, false)⟩
  mul x y :=
    ⟨(x.toPair.1 && y.toPair.1,
      (x.toPair.1 && y.toPair.2) || (x.toPair.2 && y.toPair.1) || (x.toPair.2 && y.toPair.2))⟩
  mul_assoc := by
    rintro ⟨⟨x1, x2⟩⟩ ⟨⟨y1, y2⟩⟩ ⟨⟨z1, z2⟩⟩
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases z1 <;> cases z2 <;> rfl
  one_mul := by
    rintro ⟨⟨x1, x2⟩⟩
    cases x1 <;> cases x2 <;> rfl
  mul_one := by
    rintro ⟨⟨x1, x2⟩⟩
    cases x1 <;> cases x2 <;> rfl
  left_distrib := by
    rintro ⟨⟨x1, x2⟩⟩ ⟨⟨y1, y2⟩⟩ ⟨⟨z1, z2⟩⟩
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases z1 <;> cases z2 <;> rfl
  right_distrib := by
    rintro ⟨⟨x1, x2⟩⟩ ⟨⟨y1, y2⟩⟩ ⟨⟨z1, z2⟩⟩
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases z1 <;> cases z2 <;> rfl
  zero_mul := by
    rintro ⟨⟨x1, x2⟩⟩
    cases x1 <;> cases x2 <;> rfl
  mul_zero := by
    rintro ⟨⟨x1, x2⟩⟩
    cases x1 <;> cases x2 <;> rfl

instance : BooleanMonoid RelIdWeakEx :=
  BooleanMonoid.ofSemiringBooleanAlgebra fun _ _ ↦ rfl

instance : Fintype RelIdWeakEx where
  elems := {⟨(false, false)⟩, ⟨(false, true)⟩, ⟨(true, false)⟩, ⟨(true, true)⟩}
  complete := by
    rintro ⟨⟨x1, x2⟩⟩
    cases x1 <;> cases x2 <;> decide

noncomputable instance : BooleanQuantale RelIdWeakEx :=
  BooleanMonoid.toBooleanQuantaleOfFintype RelIdWeakEx

/-- The candidate relation-algebraic domain map `x ↦ 1 ⊓ x * ⊤` (`main.tex:667, 673`). -/
noncomputable def relIdCandidate (x : RelIdWeakEx) : RelIdWeakEx :=
  1 ⊓ (x * ⊤)

/-- Section 5 counterexample (`main.tex:671-676`): the identity `d(x) = 1 ⊓ x * ⊤` is too weak to
imply `d(x) * x = x` even in boolean quantales: `relIdCandidate a = ⊥` and
`relIdCandidate a * a = ⊥ < a`, so `relIdCandidate` is not a domain semiring operation. -/
theorem example_relId_too_weak :
    ¬ (elemA ≤ (1 : RelIdWeakEx)) ∧
      ¬ ((1 : RelIdWeakEx) ≤ elemA) ∧
      elemA * elemA = elemA ∧
      elemA * ⊤ = elemA ∧
      ⊤ * elemA = elemA ∧
      (⊤ : RelIdWeakEx) * ⊤ = ⊤ ∧
      relIdCandidate elemA = ⊥ ∧
      relIdCandidate elemA * elemA < elemA ∧
      ¬ IsDomainSemiring relIdCandidate := by
  have hcand : relIdCandidate elemA = ⊥ := rfl
  have hlt : relIdCandidate elemA * elemA < elemA := by
    rw [hcand]
    exact lt_iff_le_not_ge.mpr ⟨by decide, by decide⟩
  have hnotdom : ¬ IsDomainSemiring relIdCandidate := by
    intro hd
    have hle : elemA ≤ relIdCandidate elemA * elemA := hd.le_dom_mul elemA
    exact not_lt_of_ge hle hlt
  exact ⟨by decide, by decide, rfl, rfl, rfl, rfl, hcand, hlt, hnotdom⟩

end RelIdWeakEx

end RelIdWeakExample

/-! ### Section 5: Non-Coincidence of Suprema in `Q` and `Q_d` -/

section SupNonCoincidence

/-- The complete linear order `0 < 1 < 2 < ... < ω < ⊤` (ordinal `ω + 2`), used to witness that
suprema in `Q_d` need not coincide with suprema in `Q` (`main.tex:646-648`). -/
inductive OmegaPlusTwo : Type
  | fin (n : ℕ)
  | omega
  | top
deriving DecidableEq

namespace OmegaPlusTwo

/-- Ordering relation on `OmegaPlusTwo` (`0 < 1 < 2 < ... < ω < ⊤`). -/
@[expose]
def leRel : OmegaPlusTwo → OmegaPlusTwo → Prop
  | fin m, fin n => m ≤ n
  | fin _, omega => True
  | fin _, top => True
  | omega, fin _ => False
  | omega, omega => True
  | omega, top => True
  | top, fin _ => False
  | top, omega => False
  | top, top => True

instance instDecidableLeRel : DecidableRel leRel
  | fin m, fin n => inferInstanceAs (Decidable (m ≤ n))
  | fin _, omega => isTrue trivial
  | fin _, top => isTrue trivial
  | omega, fin _ => isFalse id
  | omega, omega => isTrue trivial
  | omega, top => isTrue trivial
  | top, fin _ => isFalse id
  | top, omega => isFalse id
  | top, top => isTrue trivial

instance : LinearOrder OmegaPlusTwo where
  le := leRel
  le_refl x := by
    cases x with
    | fin n => exact Nat.le_refl n
    | omega => trivial
    | top => trivial
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z
    · exact Nat.le_trans hxy hyz
    · trivial
    · trivial
    · exact False.elim hyz
    · trivial
    · trivial
    · exact False.elim hyz
    · exact False.elim hyz
    · trivial
    · exact False.elim hxy
    · exact False.elim hxy
    · exact False.elim hxy
    · exact False.elim hyz
    · trivial
    · trivial
    · exact False.elim hyz
    · exact False.elim hyz
    · trivial
    · exact False.elim hxy
    · exact False.elim hxy
    · exact False.elim hxy
    · exact False.elim hxy
    · exact False.elim hxy
    · exact False.elim hxy
    · exact False.elim hyz
    · exact False.elim hyz
    · trivial
  le_antisymm x y hxy hyx := by
    cases x <;> cases y
    · exact congrArg fin (Nat.le_antisymm hxy hyx)
    · exact False.elim hyx
    · exact False.elim hyx
    · exact False.elim hxy
    · rfl
    · exact False.elim hyx
    · exact False.elim hxy
    · exact False.elim hxy
    · rfl
  le_total x y := by
    cases x <;> cases y
    · exact Nat.le_total _ _
    · exact Or.inl trivial
    · exact Or.inl trivial
    · exact Or.inr trivial
    · exact Or.inl trivial
    · exact Or.inl trivial
    · exact Or.inr trivial
    · exact Or.inr trivial
    · exact Or.inl trivial
  toDecidableLE := instDecidableLeRel

/-- Infimum of a subset of `OmegaPlusTwo` using well-ordering of `ℕ`. -/
noncomputable def omegaInf (S : Set OmegaPlusTwo) : OmegaPlusTwo := by
  classical
  exact if h : ∃ n : ℕ, OmegaPlusTwo.fin n ∈ S then OmegaPlusTwo.fin (Nat.find h)
    else if OmegaPlusTwo.omega ∈ S then OmegaPlusTwo.omega
    else OmegaPlusTwo.top

/-- `omegaInf S` is the greatest lower bound of `S` in `OmegaPlusTwo`. -/
theorem isGLB_omegaInf (S : Set OmegaPlusTwo) : IsGLB S (omegaInf S) := by
  classical
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [omegaInf]
    split_ifs with h1 h2
    · cases x with
      | fin n => exact Nat.find_min' h1 hx
      | omega => trivial
      | top => trivial
    · cases x with
      | fin n => exact absurd ⟨n, hx⟩ h1
      | omega => trivial
      | top => trivial
    · cases x with
      | fin n => exact absurd ⟨n, hx⟩ h1
      | omega => exact absurd hx h2
      | top => trivial
  · intro y hy
    simp only [omegaInf]
    split_ifs with h1 h2
    · exact hy (Nat.find_spec h1)
    · exact hy h2
    · cases y <;> trivial

noncomputable instance : CompleteLinearOrder OmegaPlusTwo where
  __ := (inferInstance : LinearOrder OmegaPlusTwo)
  __ := (inferInstance : LinearOrder OmegaPlusTwo).toLattice
  top := OmegaPlusTwo.top
  le_top x := by cases x <;> trivial
  bot := OmegaPlusTwo.fin 0
  bot_le x := by
    cases x with
    | fin n => exact Nat.zero_le n
    | omega => trivial
    | top => trivial
  sInf := omegaInf
  isGLB_sInf := isGLB_omegaInf
  sSup S := omegaInf {u : OmegaPlusTwo | ∀ x ∈ S, x ≤ u}
  isLUB_sSup S := ⟨fun x hx ↦ (isGLB_omegaInf _).2 fun _ hu ↦ hu x hx,
    fun u hu ↦ (isGLB_omegaInf _).1 hu⟩
  himp x y := if x ≤ y then OmegaPlusTwo.top else y
  compl x := if x ≤ OmegaPlusTwo.fin 0 then OmegaPlusTwo.top else OmegaPlusTwo.fin 0
  le_himp_iff a b c := by
    by_cases h : b ≤ c
    · simp only [h, ↓reduceIte]
      constructor
      · intro _; exact inf_le_right.trans h
      · intro _; cases a <;> trivial
    · simp only [h, ↓reduceIte]
      constructor
      · intro hac; exact le_trans inf_le_left hac
      · intro hmin
        cases le_total a b with
        | inl hab => exact (inf_eq_left.mpr hab) ▸ hmin
        | inr hba =>
          have hbc : b ≤ c := (inf_eq_right.mpr hba) ▸ hmin
          exact absurd hbc h
  himp_bot _ := rfl
  sdiff x y := if x ≤ y then OmegaPlusTwo.fin 0 else x
  hnot x := if OmegaPlusTwo.top ≤ x then OmegaPlusTwo.fin 0 else OmegaPlusTwo.top
  sdiff_le_iff a b c := by
    by_cases h : a ≤ b
    · simp only [h, ↓reduceIte]
      constructor
      · intro _; exact le_trans h le_sup_left
      · intro _
        cases c with
        | fin n => exact Nat.zero_le n
        | omega => trivial
        | top => trivial
    · simp only [h, ↓reduceIte]
      have hba : b < a := lt_of_not_ge h
      constructor
      · intro hac; exact le_trans hac le_sup_right
      · intro hle
        cases le_total b c with
        | inl hbc => exact (sup_eq_right.mpr hbc) ▸ hle
        | inr hcb =>
          have hab : a ≤ b := (sup_eq_left.mpr hcb) ▸ hle
          exact absurd hab (not_le_of_gt hba)
  top_sdiff _ := rfl

/-- Domain map on `LatticeDioid OmegaPlusTwo`: `fin n ↦ fin n`, `omega ↦ top`, `top ↦ top`. -/
def omegaDom (x : LatticeDioid OmegaPlusTwo) : LatticeDioid OmegaPlusTwo :=
  match x.val with
  | OmegaPlusTwo.fin n => ⟨OmegaPlusTwo.fin n⟩
  | OmegaPlusTwo.omega => ⟨OmegaPlusTwo.top⟩
  | OmegaPlusTwo.top => ⟨OmegaPlusTwo.top⟩

/-- `LatticeDioid OmegaPlusTwo` with `omegaDom` is a domain quantale in which the ambient sup
`sSup_Q (d '' X)` of `X = {fin n | n : ℕ}` equals `omega ∉ Q_d`, so `d (sSup_Q X) ≠ sSup_Q (d '' X)`
and suprema in `Q_d` strictly differ from suprema in `Q` (`main.tex:646-648`). -/
theorem omegaDom_sup_noncoincidence :
    ∃ (hd : IsDomainQuantale omegaDom),
      let X : Set (LatticeDioid OmegaPlusTwo) := {x | ∃ n : ℕ, x = ⟨OmegaPlusTwo.fin n⟩}
      sSup X = ⟨OmegaPlusTwo.omega⟩ ∧
      omegaDom '' X = X ∧
      omegaDom (sSup X) = ⟨OmegaPlusTwo.top⟩ ∧
      omegaDom (sSup (omegaDom '' X)) ≠ sSup (omegaDom '' X) ∧
      (let _ : CompleteLattice (domSet omegaDom) := hd.domSetCompleteLattice
       (sSup (hd.domToDomSet '' X)).1 ≠ sSup (omegaDom '' X)) := by
  have hmono : Monotone omegaDom := by
    rintro ⟨x⟩ ⟨y⟩ hxy
    cases x <;> cases y
    · exact hxy
    · trivial
    · trivial
    · exact False.elim hxy
    · trivial
    · trivial
    · exact False.elim hxy
    · exact False.elim hxy
    · trivial
  have hdom : IsDomainQuantale omegaDom := by
    refine isDomainSemiring_iff.mpr ⟨?_, ?_, ?_, rfl, ?_⟩
    · rintro ⟨x⟩
      cases x with
      | fin n => exact le_of_eq (LatticeDioid.ext (inf_idem _)).symm
      | omega => exact le_of_eq (LatticeDioid.ext (top_inf_eq _)).symm
      | top => exact le_of_eq (LatticeDioid.ext (top_inf_eq _)).symm
    · rintro ⟨x⟩ ⟨y⟩
      change omegaDom ⟨x ⊓ (omegaDom ⟨y⟩).val⟩ = omegaDom ⟨x ⊓ y⟩
      cases x <;> cases y
      · rfl
      · rename_i m
        have h1 : OmegaPlusTwo.fin m ≤ OmegaPlusTwo.omega := trivial
        have h2 : OmegaPlusTwo.fin m ≤ OmegaPlusTwo.top := trivial
        change omegaDom ⟨OmegaPlusTwo.fin m ⊓ OmegaPlusTwo.top⟩ =
          omegaDom ⟨OmegaPlusTwo.fin m ⊓ OmegaPlusTwo.omega⟩
        rw [inf_eq_left.mpr h2, inf_eq_left.mpr h1]
      · rfl
      · rfl
      · have h1 : OmegaPlusTwo.omega ≤ OmegaPlusTwo.top := trivial
        change omegaDom ⟨OmegaPlusTwo.omega ⊓ OmegaPlusTwo.top⟩ =
          omegaDom ⟨OmegaPlusTwo.omega ⊓ OmegaPlusTwo.omega⟩
        rw [inf_eq_left.mpr h1, inf_idem]
      · rfl
      · rfl
      · have h1 : OmegaPlusTwo.omega ≤ OmegaPlusTwo.top := trivial
        change omegaDom ⟨OmegaPlusTwo.top ⊓ OmegaPlusTwo.top⟩ =
          omegaDom ⟨OmegaPlusTwo.top ⊓ OmegaPlusTwo.omega⟩
        rw [inf_idem, inf_eq_right.mpr h1]
        rfl
      · rfl
    · rintro ⟨x⟩
      cases x <;> trivial
    · rintro ⟨x⟩ ⟨y⟩
      apply LatticeDioid.ext
      change (omegaDom ⟨x ⊔ y⟩).val = (omegaDom ⟨x⟩).val ⊔ (omegaDom ⟨y⟩).val
      cases le_total x y with
      | inl hxy =>
        have hm : (omegaDom ⟨x⟩).val ≤ (omegaDom ⟨y⟩).val := hmono hxy
        rw [sup_eq_right.mpr hxy, sup_eq_right.mpr hm]
      | inr hyx =>
        have hm : (omegaDom ⟨y⟩).val ≤ (omegaDom ⟨x⟩).val := hmono hyx
        rw [sup_eq_left.mpr hyx, sup_eq_left.mpr hm]
  refine ⟨hdom, ?_⟩
  dsimp only
  set X : Set (LatticeDioid OmegaPlusTwo) := {x | ∃ n : ℕ, x = ⟨OmegaPlusTwo.fin n⟩}
  have hsSupX : sSup X = ⟨OmegaPlusTwo.omega⟩ := by
    apply le_antisymm
    · refine sSup_le ?_
      rintro _ ⟨n, rfl⟩
      trivial
    · have hmem : OmegaPlusTwo.omega ∈
          {u : OmegaPlusTwo | ∀ x ∈ LatticeDioid.val '' X, x ≤ u} := by
        rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
        trivial
      have hnotfin : ¬ ∃ m : ℕ,
          OmegaPlusTwo.fin m ∈ {u : OmegaPlusTwo | ∀ x ∈ LatticeDioid.val '' X, x ≤ u} := by
        rintro ⟨m, hm⟩
        have hle : OmegaPlusTwo.fin (m + 1) ≤ OmegaPlusTwo.fin m :=
          hm (OmegaPlusTwo.fin (m + 1)) ⟨⟨OmegaPlusTwo.fin (m + 1)⟩, ⟨m + 1, rfl⟩, rfl⟩
        exact Nat.not_succ_le_self m hle
      change OmegaPlusTwo.omega ≤ omegaInf {u : OmegaPlusTwo | ∀ x ∈ LatticeDioid.val '' X, x ≤ u}
      classical
      simp only [omegaInf, hnotfin, ↓reduceDIte, hmem, ↓reduceIte]
      trivial
  have himg : omegaDom '' X = X := by
    ext x
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨⟨OmegaPlusTwo.fin n⟩, ⟨n, rfl⟩, rfl⟩
  have hdSup : omegaDom (sSup X) = ⟨OmegaPlusTwo.top⟩ := by
    rw [hsSupX]; rfl
  have hne : omegaDom (sSup (omegaDom '' X)) ≠ sSup (omegaDom '' X) := by
    rw [himg, hdSup, hsSupX]
    intro hEq
    exact OmegaPlusTwo.noConfusion (congrArg LatticeDioid.val hEq)
  refine ⟨hsSupX, himg, hdSup, hne, ?_⟩
  let _ : CompleteLattice (domSet omegaDom) := hdom.domSetCompleteLattice
  have hEq := congrArg Subtype.val (hdom.dom_sSup_domSet X)
  rw [← hEq, hdom.domToDomSet_val, himg, hdSup, hsSupX]
  intro hEq2
  exact OmegaPlusTwo.noConfusion (congrArg LatticeDioid.val hEq2)

end OmegaPlusTwo

end SupNonCoincidence

end Papers.arxiv_2011_04704
