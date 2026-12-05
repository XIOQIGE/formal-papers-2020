module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Miska, "A note on $p$-adic denseness
   of quotients of values of quadratic forms", arXiv:2011.05415,
   https://arxiv.org/abs/2011.05415. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Papers.arxiv_2011_05415.Defs
public import TauCeti.FieldTheory.SquareClassGroup.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Representation
import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.LowRank
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic
import TauCeti.NumberTheory.LocalField.QuadraticForm.Binary
import TauCeti.NumberTheory.LocalField.QuadraticForm.HilbertSymbolForm
import TauCeti.NumberTheory.LocalField.QuadraticForm.Representation
import TauCeti.NumberTheory.LocalField.SquareClass
import TauCeti.NumberTheory.LocalField.Squares
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.PrincipalUnits
import TauCeti.NumberTheory.Padics.SerreSigns

/-!
# Anisotropic $p$-Adic Ratio Sets and Binary Isotropy (`arXiv:2011.05415`)

Algebraic core for Piotr Miska, *A note on $p$-adic denseness of quotients of values of quadratic
forms* (`arXiv:2011.05415`), using standard Lean axioms.

This module proves the two algebraic engines behind the classification of $p$-adic ratio sets of
nonsingular quadratic forms:

1. **Square-class group counting and anisotropic ratio sets**:
   * Cardinality of `TauCeti.SquareClassGroup ℚ_[p]` (`4` for `p ≠ 2`, `8` for `p = 2`).
   * Equivalence between `ratioSet (Set.range Q) = Set.univ` and the sumset of represented square
     classes covering `TauCeti.SquareClassGroup ℚ_[p]`.
   * Case-by-case classification for nonsingular anisotropic `Q` over `ℚ_[p]`:
     - `n = 1`: `ratioSet (Set.range Q) = {x | IsSquare x} ≠ Set.univ`.
     - `n = 2`: `representedSquareClasses Q` is a coset of a hyperplane of cardinality `2` (for
       `p ≠ 2`) or `4` (for `p = 2`), so its sumset omits a square class and
       `ratioSet (Set.range Q) ≠ Set.univ`; we also include the combinatorial sumset bound for
       `4`-element subsets of an `8`-element `ZMod 2`-vector space.
     - `n ≥ 3`: `Q` represents strictly more than half of all square classes (`3/4` or `7/8` for
       `n = 3`, all square classes for `n ≥ 4`), so by the translate-intersection pigeonhole
       argument `ratioSet (Set.range Q) = Set.univ`.
2. **Binary isotropy and explicit $p$-adic squareness criteria**:
   * Over any field `K` with `Invertible (2 : K)`, a nondegenerate binary quadratic form `Q` is
     isotropic if and only if `binaryDiscr Q` is a square in `K`.
   * Explicit $p$-adic squareness characterizations in `ℚ_[p]` (both for nonzero `D : ℚ_[p]` and
     nonzero integers `D : ℤ`) in terms of valuation parity, the Legendre symbol for `p > 2`, and
     congruence modulo `8` for `p = 2`.

## Source correspondence

* Section 1 (`main.tex`, lines 73–79) and Section 2 (lines 133–171):
  * Square-class group orders (line 142): `natCard_squareClassGroup_padic_of_ne_two`,
    `natCard_squareClassGroup_padic_two`.
  * Algebraic engine for Lemma 4 (lines 135–159): `representedSquareClasses`,
    `ratioSet_range_eq_univ_iff_representedSquareClasses`, `ratioSet_range_fin_one_eq_isSquare`,
    `ratioSet_range_fin_one_ne_univ`, `exists_notMem_add_of_card_eq_four_of_card_eq_eight`,
    `natCard_representedSquareClasses_fin_two_of_ne_two`,
    `natCard_representedSquareClasses_fin_two_padic_two`,
    `ratioSet_range_fin_two_ne_univ_of_anisotropic`,
    `ratioSet_range_eq_univ_of_three_le_of_anisotropic`,
    `ratioSet_range_eq_univ_iff_three_le_of_anisotropic`.
  * Binary isotropy and $p$-adic squareness criteria (lines 74–78, 161–165, 169–171):
    `not_anisotropic_fin_two_iff_isSquare_binaryDiscr`, `isSquare_padic_iff_of_eq`,
    `isSquare_padic_iff`, `isSquare_intCast_padic_iff`.
-/

public section

namespace Papers.arxiv_2011_05415

/-! ### Square-class group cardinality and represented square classes -/

section SquareClasses

private lemma add_self_eq_zero_zmod_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    x + x = 0 := by
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  calc
    x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := (add_smul (1 : ZMod 2) 1 x).symm
    _ = 0 := by rw [h2, zero_smul]

private lemma neg_eq_self_zmod_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    -x = x :=
  neg_eq_iff_add_eq_zero.mpr (add_self_eq_zero_zmod_two x)

private lemma add_eq_zero_iff_eq_zmod_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {x y : V} : x + y = 0 ↔ x = y := by
  rw [add_eq_zero_iff_eq_neg, neg_eq_self_zmod_two]

private lemma squareClass_inv {K : Type*} [Field K] (u : Kˣ) :
    TauCeti.squareClass u⁻¹ = TauCeti.squareClass u := by
  rw [← add_eq_zero_iff_eq_zmod_two, ← TauCeti.squareClass_mul, inv_mul_cancel,
    TauCeti.squareClass_one]

/-- The set of square classes in `ℚ_[p]ˣ / (ℚ_[p]ˣ)²` represented by a quadratic form `Q` over
`ℚ_[p]`. -/
def representedSquareClasses {p : ℕ} [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℚ_[p] (Fin n → ℚ_[p])) : Set (TauCeti.SquareClassGroup ℚ_[p]) :=
  {c | ∃ a : ℚ_[p]ˣ, TauCeti.squareClass a = c ∧ a ∈ Q.unitValueSet}

/-- Definitional expansion of `representedSquareClasses`. -/
theorem representedSquareClasses_def {p : ℕ} [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℚ_[p] (Fin n → ℚ_[p])) :
    representedSquareClasses Q =
      {c | ∃ a : ℚ_[p]ˣ, TauCeti.squareClass a = c ∧ a ∈ Q.unitValueSet} := by
  rfl

/-- Membership characterization for `representedSquareClasses`. -/
@[simp, grind =]
theorem mem_representedSquareClasses {p : ℕ} [Fact p.Prime] {n : ℕ}
    {Q : QuadraticForm ℚ_[p] (Fin n → ℚ_[p])} {c : TauCeti.SquareClassGroup ℚ_[p]} :
    c ∈ representedSquareClasses Q ↔
      ∃ a : ℚ_[p]ˣ, TauCeti.squareClass a = c ∧ a ∈ Q.unitValueSet :=
  Iff.rfl

/-- The square class of a unit `a : ℚ_[p]ˣ` is represented by `Q` if and only if `a` belongs to
`Q.unitValueSet`. -/
theorem squareClass_mem_representedSquareClasses_iff {p : ℕ} [Fact p.Prime] {n : ℕ}
    {Q : QuadraticForm ℚ_[p] (Fin n → ℚ_[p])} {a : ℚ_[p]ˣ} :
    TauCeti.squareClass a ∈ representedSquareClasses Q ↔ a ∈ Q.unitValueSet := by
  constructor
  · rintro ⟨b, hba, hb⟩
    rw [TauCeti.squareClass_eq_iff_isSquare_mul] at hba
    rcases hba with ⟨r, hr⟩
    have ha : a = b * (b⁻¹ * r) ^ 2 := by
      rw [sq]
      calc
        a = (b * b⁻¹) * a := by simp
        _ = b⁻¹ * (b * a) := by ac_rfl
        _ = b⁻¹ * (r * r) := by rw [hr]
        _ = (b * b⁻¹) * b⁻¹ * (r * r) := by simp
        _ = b * (b⁻¹ * r * (b⁻¹ * r)) := by ac_rfl
    rw [ha, QuadraticMap.mem_unitValueSet_mul_sq_iff]
    exact hb
  · intro ha
    exact ⟨a, rfl, ha⟩

/-- For every odd prime `p`, the square-class group of `ℚ_[p]` has cardinality `4`. -/
theorem natCard_squareClassGroup_padic_of_ne_two (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    Nat.card (TauCeti.SquareClassGroup ℚ_[p]) = 4 :=
  TauCeti.natCard_squareClassGroup_of_isUnit_two (Padic.isUnit_two_integerRing hp)

/-- The square-class group of `ℚ_[2]` has cardinality `8`. -/
theorem natCard_squareClassGroup_padic_two :
    Nat.card (TauCeti.SquareClassGroup ℚ_[2]) = 8 := by
  have h2 : (2 : ℚ_[2]) ≠ 0 := two_ne_zero
  rw [TauCeti.natCard_squareClassGroup h2, Padic.natCard_residueField 2,
    Padic.natCastValuation_self 2]
  norm_num

private lemma finite_squareClassGroup_padic (p : ℕ) [Fact p.Prime] :
    Finite (TauCeti.SquareClassGroup ℚ_[p]) := by
  refine Nat.finite_of_card_ne_zero ?_
  by_cases hp : p = 2
  · subst hp
    rw [natCard_squareClassGroup_padic_two]
    decide
  · rw [natCard_squareClassGroup_padic_of_ne_two p hp]
    decide

private lemma four_le_natCard_squareClassGroup_padic (p : ℕ) [Fact p.Prime] :
    4 ≤ Nat.card (TauCeti.SquareClassGroup ℚ_[p]) := by
  by_cases hp : p = 2
  · subst hp
    rw [natCard_squareClassGroup_padic_two]
    decide
  · rw [natCard_squareClassGroup_padic_of_ne_two p hp]

/-- The ratio set of `Set.range Q` equals all of `ℚ_[p]` if and only if every square class in
`ℚ_[p]ˣ / (ℚ_[p]ˣ)²` is the sum of two represented square classes of `Q`. -/
theorem ratioSet_range_eq_univ_iff_representedSquareClasses {p : ℕ} [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℚ_[p] (Fin n → ℚ_[p])) :
    ratioSet (Set.range Q) = Set.univ ↔
      ∀ c : TauCeti.SquareClassGroup ℚ_[p],
        ∃ c₁ ∈ representedSquareClasses Q, ∃ c₂ ∈ representedSquareClasses Q, c = c₁ + c₂ := by
  constructor
  · intro h c
    let u : ℚ_[p]ˣ := Additive.toMul (Quotient.out c)
    have hu : TauCeti.squareClass u = c := TauCeti.squareClass_toMul_out c
    have hmem : (u : ℚ_[p]) ∈ ratioSet (Set.range Q) := by
      rw [h]
      exact Set.mem_univ _
    rcases (mem_ratioSet.mp hmem) with ⟨a, ha, b, hb, hb0, hab⟩
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, zero_div] at hab
      exact u.ne_zero hab
    let ua : ℚ_[p]ˣ := Units.mk0 a ha0
    let ub : ℚ_[p]ˣ := Units.mk0 b hb0
    have hua : ua ∈ Q.unitValueSet := by
      rw [QuadraticMap.mem_unitValueSet, QuadraticMap.represents_iff]
      exact ha
    have hub : ub ∈ Q.unitValueSet := by
      rw [QuadraticMap.mem_unitValueSet, QuadraticMap.represents_iff]
      exact hb
    have hu_eq : u = ua * ub⁻¹ := by
      apply Units.ext
      simpa [ua, ub, div_eq_mul_inv] using hab
    refine ⟨TauCeti.squareClass ua, ⟨ua, rfl, hua⟩, TauCeti.squareClass ub, ⟨ub, rfl, hub⟩, ?_⟩
    rw [← hu, hu_eq, TauCeti.squareClass_mul, squareClass_inv]
  · intro h
    ext x
    simp only [Set.mem_univ, iff_true]
    by_cases hx0 : x = 0
    · subst hx0
      rcases h 0 with ⟨_, ⟨a, rfl, ha⟩, _, _, _⟩
      rw [zero_mem_ratioSet_iff]
      refine ⟨⟨0, Q.map_zero⟩, (a : ℚ_[p]), ?_, a.ne_zero⟩
      rwa [← QuadraticMap.represents_iff, ← QuadraticMap.mem_unitValueSet]
    · let ux : ℚ_[p]ˣ := Units.mk0 x hx0
      rcases h (TauCeti.squareClass ux) with ⟨_, ⟨a₁, rfl, ha₁⟩, _, ⟨a₂, rfl, ha₂⟩, hsum⟩
      have hprod : TauCeti.squareClass (ux * a₂ * a₁⁻¹) = 0 := by
        rw [TauCeti.squareClass_mul, TauCeti.squareClass_mul, squareClass_inv, hsum]
        calc
          TauCeti.squareClass a₁ + TauCeti.squareClass a₂ + TauCeti.squareClass a₂ +
              TauCeti.squareClass a₁
            = (TauCeti.squareClass a₁ + TauCeti.squareClass a₁) +
                (TauCeti.squareClass a₂ + TauCeti.squareClass a₂) := by abel
          _ = 0 := by simp [add_self_eq_zero_zmod_two]
      rw [TauCeti.squareClass_eq_zero_iff] at hprod
      rcases hprod with ⟨r, hr⟩
      have hux : ux = (a₁ * r ^ 2) * a₂⁻¹ := by
        rw [sq, ← hr]
        calc
          ux = (a₁ * a₁⁻¹) * ux * (a₂ * a₂⁻¹) := by simp
          _ = a₁ * (ux * a₂ * a₁⁻¹) * a₂⁻¹ := by ac_rfl
      have ha₁r : a₁ * r ^ 2 ∈ Q.unitValueSet :=
        (QuadraticMap.mem_unitValueSet_mul_sq_iff Q a₁ r).mpr ha₁
      have ha₁r_range : ((a₁ * r ^ 2 : ℚ_[p]ˣ) : ℚ_[p]) ∈ Set.range Q := by
        rwa [← QuadraticMap.represents_iff, ← QuadraticMap.mem_unitValueSet]
      have ha₂_range : (a₂ : ℚ_[p]) ∈ Set.range Q := by
        rwa [← QuadraticMap.represents_iff, ← QuadraticMap.mem_unitValueSet]
      have hx_eq : x = ((a₁ * r ^ 2 : ℚ_[p]ˣ) : ℚ_[p]) / (a₂ : ℚ_[p]) := by
        have hval := congrArg (Units.val : ℚ_[p]ˣ → ℚ_[p]) hux
        simpa [ux, div_eq_mul_inv] using hval
      rw [hx_eq]
      exact div_mem_ratioSet ha₁r_range ha₂_range a₂.ne_zero

end SquareClasses

/-! ### Case-by-case classification for nonsingular anisotropic `Q` over `ℚ_[p]` -/

section AnisotropicCases

/-- For a nondegenerate unary quadratic form `Q` over `ℚ_[p]`, the ratio set of `Set.range Q`
equals the set of squares in `ℚ_[p]`. -/
theorem ratioSet_range_fin_one_eq_isSquare {p : ℕ} [Fact p.Prime]
    {Q : QuadraticForm ℚ_[p] (Fin 1 → ℚ_[p])} (hQ : Q.Nondegenerate) :
    ratioSet (Set.range Q) = {x : ℚ_[p] | IsSquare x} := by
  let e : Fin 1 → ℚ_[p] := Pi.single 0 1
  have hQ_apply : ∀ v : Fin 1 → ℚ_[p], Q v = Q e * v 0 ^ 2 := by
    intro v
    have hv : v = v 0 • e := by
      ext i
      fin_cases i
      simp [e]
    conv_lhs => rw [hv]
    rw [Q.map_smul, smul_eq_mul, sq, mul_comm]
  have hQe : Q e ≠ 0 := by
    intro h0
    have hrad : e ∈ Q.radical := by
      refine ⟨h0, LinearMap.ext fun y ↦ ?_⟩
      rw [QuadraticMap.polarBilin_apply_apply, LinearMap.zero_apply, QuadraticMap.polar,
        hQ_apply (e + y), hQ_apply e, hQ_apply y, h0]
      simp
    rw [hQ.radical_eq_bot, Submodule.mem_bot] at hrad
    have h1 : e 0 = 0 := congrFun hrad 0
    simp [e] at h1
  ext x
  simp only [mem_ratioSet, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, hv0, rfl⟩
    rw [hQ_apply u, hQ_apply v]
    have hv : v 0 ≠ 0 := by
      intro h0
      exact hv0 (by rw [hQ_apply v, h0, zero_pow two_ne_zero, mul_zero])
    refine ⟨u 0 / v 0, ?_⟩
    field_simp [hQe, hv]
  · rintro ⟨r, rfl⟩
    refine ⟨Q (r • e), ⟨r • e, rfl⟩, Q e, ⟨e, rfl⟩, hQe, ?_⟩
    rw [Q.map_smul, smul_eq_mul, mul_div_cancel_right₀ _ hQe]

/-- The ratio set of `Set.range Q` for a nondegenerate unary quadratic form over `ℚ_[p]` is never
all of `ℚ_[p]`. -/
theorem ratioSet_range_fin_one_ne_univ {p : ℕ} [Fact p.Prime]
    {Q : QuadraticForm ℚ_[p] (Fin 1 → ℚ_[p])} (hQ : Q.Nondegenerate) :
    ratioSet (Set.range Q) ≠ Set.univ := by
  rw [ratioSet_range_fin_one_eq_isSquare hQ]
  intro h
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hsq : IsSquare (p : ℚ_[p]) := by
    have : (p : ℚ_[p]) ∈ ({x : ℚ_[p] | IsSquare x} : Set ℚ_[p]) := by
      rw [h]
      exact Set.mem_univ _
    exact this
  have hsqU : IsSquare (Units.mk0 (p : ℚ_[p]) hp0) :=
    Units.isSquare_coe_iff.mp hsq
  exact TauCeti.not_isSquare_of_isUniformizer (TauCeti.Padic.isUniformizer_natCast_self p) hsqU

/-- In a `ZMod 2`-vector space of cardinality `8`, the sumset of any `4`-element subset omits at
least one element. -/
theorem exists_notMem_add_of_card_eq_four_of_card_eq_eight
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (hV : Fintype.card V = 8) (S : Finset V) (hS : S.card = 4) :
    ∃ c : V, ∀ x ∈ S, ∀ y ∈ S, c ≠ x + y := by
  classical
  let T : Finset V := insert (0 : V) ((S.powersetCard 2).image fun t ↦ ∑ z ∈ t, z)
  have hT_card : T.card ≤ 7 := by
    have h1 : T.card ≤ ((S.powersetCard 2).image fun t ↦ ∑ z ∈ t, z).card + 1 :=
      Finset.card_insert_le _ _
    have h2 : ((S.powersetCard 2).image fun t ↦ ∑ z ∈ t, z).card ≤ (S.powersetCard 2).card :=
      Finset.card_image_le
    have h3 : (S.powersetCard 2).card = S.card.choose 2 := Finset.card_powersetCard 2 S
    have h42 : Nat.choose 4 2 = 6 := by decide
    rw [hS, h42] at h3
    omega
  have hT_ne : T ≠ Finset.univ := by
    intro h
    have hcard : T.card = 8 := by rw [h, Finset.card_univ, hV]
    omega
  obtain ⟨c, hc⟩ : ∃ c : V, c ∉ T := by
    by_contra hall
    push Not at hall
    exact hT_ne (Finset.eq_univ_iff_forall.mpr hall)
  refine ⟨c, fun x hx y hy hxy ↦ hc ?_⟩
  subst hxy
  by_cases hxy_eq : x = y
  · subst hxy_eq
    rw [add_self_eq_zero_zmod_two]
    exact Finset.mem_insert_self 0 _
  · refine Finset.mem_insert_of_mem ?_
    refine Finset.mem_image.mpr ⟨{x, y}, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair hxy_eq⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · exact Finset.sum_pair hxy_eq

private lemma exists_surj_functional_fiber_fin_two {p : ℕ} [Fact p.Prime]
    {Q : QuadraticForm ℚ_[p] (Fin 2 → ℚ_[p])} (hQ : Q.Nondegenerate) (hani : Q.Anisotropic) :
    ∃ (φ : TauCeti.SquareClassGroup ℚ_[p] →ₗ[ZMod 2] ZMod 2) (ε : ZMod 2)
      (x₀ : TauCeti.SquareClassGroup ℚ_[p]),
      φ x₀ = 1 ∧
        ∀ x : TauCeti.SquareClassGroup ℚ_[p], x ∈ representedSquareClasses Q ↔ φ x = ε := by
  set d : TauCeti.SquareClassGroup ℚ_[p] :=
    TauCeti.squareClass (-1 : ℚ_[p]ˣ) + TauCeti.RegularFormClass.discr (TauCeti.formClass Q hQ)
  have hd : d ≠ 0 := by
    intro h0
    have hdiscr : TauCeti.RegularFormClass.discr (TauCeti.formClass Q hQ) =
        TauCeti.squareClass (-1 : ℚ_[p]ˣ) :=
      (add_eq_zero_iff_eq_zmod_two.mp h0).symm
    have hiso : ¬ Q.Anisotropic :=
      (QuadraticForm.not_anisotropic_iff_discr_eq_neg_one_of_finrank_eq_two Q hQ (by simp)).mpr
        hdiscr
    exact hiso hani
  let φ : TauCeti.SquareClassGroup ℚ_[p] →ₗ[ZMod 2] ZMod 2 :=
    (TauCeti.hilbertSymbolForm ℚ_[p]).flip d
  have hφ_apply : ∀ x, φ x = TauCeti.hilbertSymbolForm ℚ_[p] x d := fun _ ↦ rfl
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : TauCeti.SquareClassGroup ℚ_[p], φ x₀ = 1 := by
    obtain ⟨y, hy⟩ := TauCeti.exists_hilbertSymbolOnSquareClasses_eq_neg_one hd
    refine ⟨y, ?_⟩
    rw [hφ_apply, TauCeti.isSymm_hilbertSymbolForm.eq y d,
      TauCeti.hilbertSymbolForm_eq_one_iff]
    exact hy
  set h := TauCeti.RegularFormClass.localHasse (TauCeti.formClass Q hQ)
  let ε : ZMod 2 := if h = 1 then 0 else 1
  refine ⟨φ, ε, x₀, hx₀, fun x ↦ ?_⟩
  let u : ℚ_[p]ˣ := Additive.toMul (Quotient.out x)
  have hu : TauCeti.squareClass u = x := TauCeti.squareClass_toMul_out x
  rw [← hu, squareClass_mem_representedSquareClasses_iff,
    QuadraticForm.mem_unitValueSet_iff_hilbertSymbol_eq_localHasse_of_finrank_eq_two Q hQ
      (by simp) u, hu, hφ_apply]
  change TauCeti.hilbertSymbolOnSquareClasses x d = h ↔ TauCeti.hilbertSymbolForm ℚ_[p] x d = ε
  rcases Int.units_eq_one_or h with h1 | hneg1
  · have hε : ε = 0 := by simp [ε, h1]
    rw [h1, hε, TauCeti.hilbertSymbolForm_eq_zero_iff]
  · have hne1 : h ≠ 1 := by rw [hneg1]; decide
    have hε : ε = 1 := by simp [ε, hne1]
    rw [hneg1, hε, TauCeti.hilbertSymbolForm_eq_one_iff]

private lemma two_mul_natCard_representedSquareClasses_fin_two {p : ℕ} [Fact p.Prime]
    {Q : QuadraticForm ℚ_[p] (Fin 2 → ℚ_[p])} (hQ : Q.Nondegenerate) (hani : Q.Anisotropic) :
    2 * Nat.card (representedSquareClasses Q) = Nat.card (TauCeti.SquareClassGroup ℚ_[p]) := by
  obtain ⟨φ, ε, x₀, hx₀, hmem⟩ := exists_surj_functional_fiber_fin_two hQ hani
  let e : (representedSquareClasses Q) × ZMod 2 ≃ TauCeti.SquareClassGroup ℚ_[p] :=
    { toFun := fun p ↦ p.1.1 + p.2 • x₀
      invFun := fun v ↦
        (⟨v + (φ v + ε) • x₀, (hmem _).mpr <| by
            rw [map_add, map_smul, hx₀, smul_eq_mul, mul_one]
            calc
              φ v + (φ v + ε) = (φ v + φ v) + ε := by abel
              _ = ε := by simp [add_self_eq_zero_zmod_two]⟩,
          φ v + ε)
      left_inv := by
        rintro ⟨⟨v, hv⟩, t⟩
        have hfv : φ v = ε := (hmem v).mp hv
        have ht : φ (v + t • x₀) + ε = t := by
          rw [map_add, map_smul, hfv, hx₀, smul_eq_mul, mul_one]
          calc
            ε + t + ε = (ε + ε) + t := by abel
            _ = t := by simp [add_self_eq_zero_zmod_two]
        refine Prod.ext (Subtype.ext ?_) ht
        dsimp only
        rw [ht]
        calc
          v + t • x₀ + t • x₀ = v + (t • x₀ + t • x₀) := by abel
          _ = v := by rw [add_self_eq_zero_zmod_two]; abel
      right_inv := by
        intro v
        dsimp only
        calc
          v + (φ v + ε) • x₀ + (φ v + ε) • x₀ =
              v + ((φ v + ε) • x₀ + (φ v + ε) • x₀) := by abel
          _ = v := by rw [add_self_eq_zero_zmod_two]; abel }
  have hcard := Nat.card_congr e
  rw [Nat.card_prod, Nat.card_zmod 2, mul_comm] at hcard
  exact hcard

/-- For an odd prime `p`, a nondegenerate anisotropic binary quadratic form over `ℚ_[p]` represents
exactly `2` square classes. -/
theorem natCard_representedSquareClasses_fin_two_of_ne_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {Q : QuadraticForm ℚ_[p] (Fin 2 → ℚ_[p])} (hQ : Q.Nondegenerate) (hani : Q.Anisotropic) :
    Nat.card (representedSquareClasses Q) = 2 := by
  have h := two_mul_natCard_representedSquareClasses_fin_two hQ hani
  rw [natCard_squareClassGroup_padic_of_ne_two p hp] at h
  omega

/-- A nondegenerate anisotropic binary quadratic form over `ℚ_[2]` represents exactly `4` square
classes. -/
theorem natCard_representedSquareClasses_fin_two_padic_two
    {Q : QuadraticForm ℚ_[2] (Fin 2 → ℚ_[2])} (hQ : Q.Nondegenerate) (hani : Q.Anisotropic) :
    Nat.card (representedSquareClasses Q) = 4 := by
  have h := two_mul_natCard_representedSquareClasses_fin_two hQ hani
  rw [natCard_squareClassGroup_padic_two] at h
  omega

/-- The ratio set of `Set.range Q` for a nondegenerate anisotropic binary quadratic form over
`ℚ_[p]` is never all of `ℚ_[p]`. -/
theorem ratioSet_range_fin_two_ne_univ_of_anisotropic {p : ℕ} [Fact p.Prime]
    {Q : QuadraticForm ℚ_[p] (Fin 2 → ℚ_[p])} (hQ : Q.Nondegenerate) (hani : Q.Anisotropic) :
    ratioSet (Set.range Q) ≠ Set.univ := by
  intro hall
  rw [ratioSet_range_eq_univ_iff_representedSquareClasses] at hall
  obtain ⟨φ, ε, x₀, hx₀, hmem⟩ := exists_surj_functional_fiber_fin_two hQ hani
  rcases hall x₀ with ⟨c₁, hc₁, c₂, hc₂, hx₀_eq⟩
  have h0 : φ x₀ = 0 := by
    rw [hx₀_eq, map_add, (hmem c₁).mp hc₁, (hmem c₂).mp hc₂, add_self_eq_zero_zmod_two]
  rw [hx₀] at h0
  exact one_ne_zero h0

private lemma exists_add_of_card_lt_two_mul {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] {S : Finset V} (hS : Fintype.card V < 2 * S.card) (c : V) :
    ∃ c₁ ∈ S, ∃ c₂ ∈ S, c = c₁ + c₂ := by
  classical
  let Sc : Finset V := S.image (c + ·)
  have hSc_card : Sc.card = S.card :=
    Finset.card_image_of_injective S (add_right_injective c)
  have hnot_disj : ¬ Disjoint S Sc := by
    intro hdisj
    have hunion : (S ∪ Sc).card = S.card + Sc.card := Finset.card_union_of_disjoint hdisj
    have hle : (S ∪ Sc).card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  obtain ⟨b₀, hb₀S, hb₀Sc⟩ := Finset.not_disjoint_iff.mp hnot_disj
  obtain ⟨c₀, hc₀S, hcb⟩ := Finset.mem_image.mp hb₀Sc
  refine ⟨b₀, hb₀S, c₀, hc₀S, ?_⟩
  calc
    c = c + (c₀ + c₀) := by rw [add_self_eq_zero_zmod_two, add_zero]
    _ = (c + c₀) + c₀ := (add_assoc c c₀ c₀).symm
    _ = b₀ + c₀ := by rw [hcb]

/-- For a nondegenerate anisotropic quadratic form `Q` in `n ≥ 3` variables over `ℚ_[p]`, the ratio
set of `Set.range Q` is all of `ℚ_[p]`. -/
theorem ratioSet_range_eq_univ_of_three_le_of_anisotropic {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hn : 3 ≤ n) {Q : QuadraticForm ℚ_[p] (Fin n → ℚ_[p])} (hQ : Q.Nondegenerate)
    (hani : Q.Anisotropic) :
    ratioSet (Set.range Q) = Set.univ := by
  classical
  have : Finite (TauCeti.SquareClassGroup ℚ_[p]) := finite_squareClassGroup_padic p
  let : Fintype (TauCeti.SquareClassGroup ℚ_[p]) := Fintype.ofFinite _
  have h4 : 4 ≤ Fintype.card (TauCeti.SquareClassGroup ℚ_[p]) := by
    rw [← Nat.card_eq_fintype_card]
    exact four_le_natCard_squareClassGroup_padic p
  rw [ratioSet_range_eq_univ_iff_representedSquareClasses]
  let S : Finset (TauCeti.SquareClassGroup ℚ_[p]) :=
    Finset.univ.filter (· ∈ representedSquareClasses Q)
  have hS_mem : ∀ c, c ∈ S ↔ c ∈ representedSquareClasses Q := by
    intro c
    simp [S]
  have hS_big : Fintype.card (TauCeti.SquareClassGroup ℚ_[p]) < 2 * S.card := by
    rcases eq_or_lt_of_le hn with rfl | hgt
    · let c₀ : TauCeti.SquareClassGroup ℚ_[p] :=
        TauCeti.squareClass (-1 : ℚ_[p]ˣ) +
          TauCeti.RegularFormClass.discr (TauCeti.formClass Q hQ)
      have hS_eq : S = Finset.univ.erase c₀ := by
        ext c
        simp only [hS_mem, Finset.mem_erase, Finset.mem_univ, and_true]
        let u : ℚ_[p]ˣ := Additive.toMul (Quotient.out c)
        have hu : TauCeti.squareClass u = c := TauCeti.squareClass_toMul_out c
        rw [← hu, squareClass_mem_representedSquareClasses_iff]
        have hnot :=
          QuadraticForm.notMem_unitValueSet_iff_anisotropic_and_squareClass_eq_of_finrank_eq_three
            Q hQ (by simp) u
        constructor
        · intro hmem hc
          exact (hnot.mpr ⟨hani, hc⟩) hmem
        · intro hne
          by_contra hnm
          exact hne (hnot.mp hnm).2
      rw [hS_eq, Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ]
      omega
    · have hS_eq : S = Finset.univ := by
        ext c
        simp only [hS_mem, Finset.mem_univ, iff_true]
        let u : ℚ_[p]ˣ := Additive.toMul (Quotient.out c)
        have hu : TauCeti.squareClass u = c := TauCeti.squareClass_toMul_out c
        rw [← hu, squareClass_mem_representedSquareClasses_iff]
        have h4n : 4 ≤ Module.finrank ℚ_[p] (Fin n → ℚ_[p]) := by
          rw [Module.finrank_fin_fun]
          omega
        exact QuadraticForm.mem_unitValueSet_of_four_le_finrank Q hQ h4n u
      rw [hS_eq, Finset.card_univ]
      omega
  intro c
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := exists_add_of_card_lt_two_mul hS_big c
  exact ⟨c₁, (hS_mem c₁).mp hc₁, c₂, (hS_mem c₂).mp hc₂, rfl⟩

/-- A nondegenerate anisotropic quadratic form `Q` in `n` variables over `ℚ_[p]` has full ratio set
`ratioSet (Set.range Q) = Set.univ` if and only if `3 ≤ n`. -/
theorem ratioSet_range_eq_univ_iff_three_le_of_anisotropic {p : ℕ} [Fact p.Prime] {n : ℕ}
    {Q : QuadraticForm ℚ_[p] (Fin n → ℚ_[p])} (hQ : Q.Nondegenerate) (hani : Q.Anisotropic) :
    ratioSet (Set.range Q) = Set.univ ↔ 3 ≤ n := by
  constructor
  · intro h
    by_contra hlt
    have hn : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hn with rfl | rfl | rfl
    · have hrange : Set.range Q = {(0 : ℚ_[p])} := by
        ext x
        simp only [Set.mem_range, Set.mem_singleton_iff]
        constructor
        · rintro ⟨v, rfl⟩
          have hv : v = 0 := Subsingleton.elim v 0
          rw [hv, Q.map_zero]
        · rintro rfl
          exact ⟨0, Q.map_zero⟩
      rw [hrange, ratioSet_singleton_zero] at h
      exact Set.empty_ne_univ h
    · exact ratioSet_range_fin_one_ne_univ hQ h
    · exact ratioSet_range_fin_two_ne_univ_of_anisotropic hQ hani h
  · intro hn
    exact ratioSet_range_eq_univ_of_three_le_of_anisotropic hn hQ hani

end AnisotropicCases

/-! ### Binary isotropy and explicit $p$-adic squareness criteria -/

section BinaryIsotropyAndSquares

/-- Over a field `K` in which `2` is invertible, a nondegenerate binary quadratic form `Q` is
isotropic if and only if `binaryDiscr Q` is a square in `K`. -/
theorem not_anisotropic_fin_two_iff_isSquare_binaryDiscr
    {K : Type*} [Field K] [Invertible (2 : K)]
    {Q : QuadraticForm K (Fin 2 → K)} (hQ : Q.Nondegenerate) :
    ¬ Q.Anisotropic ↔ IsSquare (binaryDiscr Q) := by
  have h2ne : (2 : K) ≠ 0 := by
    intro h0
    have hmul := congrArg (· * ⅟(2 : K)) h0
    rw [mul_invOf_self, zero_mul] at hmul
    exact one_ne_zero hmul
  have : NeZero (2 : K) := ⟨h2ne⟩
  have hD : binaryDiscr Q ≠ 0 := (nondegenerate_fin_two_iff_binaryDiscr_ne_zero Q).mp hQ
  have hdet : Q.discr (Pi.basisFun K (Fin 2)) = -(⅟(2 : K)) ^ 2 * binaryDiscr Q := by
    have hpi0 : Pi.single (0 : Fin 2) (1 : K) = ![1, 0] := by
      ext i
      fin_cases i <;> simp
    have hpi1 : Pi.single (1 : Fin 2) (1 : K) = ![0, 1] := by
      ext i
      fin_cases i <;> simp
    have h00 : Q.toMatrix' 0 0 = Q ![1, 0] := by
      simp [QuadraticForm.toMatrix', LinearMap.toMatrix₂'_apply, hpi0,
        QuadraticMap.associated_eq_self_apply]
    have h11 : Q.toMatrix' 1 1 = Q ![0, 1] := by
      simp [QuadraticForm.toMatrix', LinearMap.toMatrix₂'_apply, hpi1,
        QuadraticMap.associated_eq_self_apply]
    have h01 : Q.toMatrix' 0 1 = ⅟(2 : K) * QuadraticMap.polar Q ![1, 0] ![0, 1] := by
      simp only [QuadraticForm.toMatrix', LinearMap.toMatrix₂'_apply,
        QuadraticMap.coe_associatedHom, hpi0, hpi1]
      change ⅟(2 : K) * QuadraticMap.polar Q ![1, 0] ![0, 1] = _
      rfl
    have h10 : Q.toMatrix' 1 0 = ⅟(2 : K) * QuadraticMap.polar Q ![1, 0] ![0, 1] := by
      simp only [QuadraticForm.toMatrix', LinearMap.toMatrix₂'_apply,
        QuadraticMap.coe_associatedHom, hpi0, hpi1]
      change ⅟(2 : K) * QuadraticMap.polar Q ![0, 1] ![1, 0] = _
      rw [QuadraticMap.polar_comm]
    rw [QuadraticForm.discr, QuadraticForm.toMatrix_eq_toMatrix', Matrix.det_fin_two, h00, h11,
      h01, h10, binaryDiscr_def]
    have h2 : (2 : K) * ⅟(2 : K) = 1 := mul_invOf_self (2 : K)
    linear_combination -Q ![1, 0] * Q ![0, 1] * (2 * ⅟(2 : K) + 1) * h2
  let uD : Kˣ := Units.mk0 (binaryDiscr Q) hD
  let u2 : Kˣ := unitOfInvertible (2 : K)
  let uDet : Kˣ := (-1 : Kˣ) * (u2⁻¹) ^ 2 * uD
  have huDet : (uDet : K) = Q.discr (Pi.basisFun K (Fin 2)) := by
    rw [hdet]
    simp only [uDet, u2, uD, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      Units.val_mk0, Units.val_inv_eq_inv_val, val_unitOfInvertible, invOf_eq_inv]
    ring
  rw [QuadraticForm.not_anisotropic_iff_discr_eq_neg_one_of_finrank_eq_two Q hQ (by simp),
    TauCeti.discr_formClass_eq_squareClass Q hQ (Pi.basisFun K (Fin 2)) huDet,
    TauCeti.squareClass_eq_iff_isSquare_mul]
  have hmul : uDet * (-1 : Kˣ) = (u2⁻¹) ^ 2 * uD := by
    apply Units.ext
    simp only [uDet, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    ring
  rw [hmul, ← Units.isSquare_coe_iff]
  change IsSquare ((u2⁻¹ : Kˣ) ^ 2 * uD : K) ↔ IsSquare (binaryDiscr Q)
  simp only [uD, Units.val_mk0]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨(u2 : K) * r, ?_⟩
    calc
      binaryDiscr Q = ((u2 : K) * (u2⁻¹ : Kˣ)) ^ 2 * binaryDiscr Q := by simp
      _ = (u2 : K) ^ 2 * ((u2⁻¹ : Kˣ) ^ 2 * binaryDiscr Q) := by ring
      _ = (u2 : K) ^ 2 * (r * r) := by rw [hr]
      _ = ((u2 : K) * r) * ((u2 : K) * r) := by ring
  · rintro ⟨r, hr⟩
    refine ⟨(u2⁻¹ : Kˣ) * r, ?_⟩
    rw [hr]
    ring

private lemma isSquare_padicIntUnit_iff_legendreSym {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (u : ℤ_[p]ˣ) :
    IsSquare ((u : ℤ_[p]) : ℚ_[p]) ↔ legendreSym p (PadicInt.toZMod (u : ℤ_[p])).val = 1 := by
  let O := Valuation.integer (ValuativeRel.valuation ℚ_[p])
  let uO : Oˣ := Units.map ((Padic.integerRingEquiv p).symm : ℤ_[p] →* O) u
  have hcoe : (Units.map (Subring.subtype O : O →* ℚ_[p]) uO : ℚ_[p]) = ((u : ℤ_[p]) : ℚ_[p]) := by
    simp [uO, O, Padic.coe_integerRingEquiv_symm_apply]
  rw [← hcoe, Units.isSquare_coe_iff,
    TauCeti.isSquare_unitsMap_subtype_iff (Padic.isUnit_two_integerRing hp) uO]
  let E : IsLocalRing.ResidueField O ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv (Padic.integerRingEquiv p)).trans PadicInt.residueField
  have hE : E (IsLocalRing.residue O (uO : O)) = PadicInt.toZMod (u : ℤ_[p]) := by
    simp [E, uO, O, PadicInt.toZMod_eq_residueField_comp_residue]
  rw [← Units.isSquare_coe_iff]
  have hres :
      (Units.map (IsLocalRing.residue O : O →* IsLocalRing.ResidueField O) uO :
          IsLocalRing.ResidueField O) = IsLocalRing.residue O (uO : O) := rfl
  rw [hres]
  have hEsq :
      IsSquare (IsLocalRing.residue O (uO : O)) ↔ IsSquare (PadicInt.toZMod (u : ℤ_[p])) := by
    rw [← hE]
    exact ⟨fun h ↦ h.map E, fun h ↦ by simpa using h.map E.symm⟩
  rw [hEsq]
  have hu_ne : (PadicInt.toZMod (u : ℤ_[p]) : ZMod p) ≠ 0 := by
    have hunit : IsUnit (PadicInt.toZMod (u : ℤ_[p])) := u.isUnit.map PadicInt.toZMod
    exact hunit.ne_zero
  have hval_cast :
      (((PadicInt.toZMod (u : ℤ_[p])).val : ℕ) : ZMod p) = PadicInt.toZMod (u : ℤ_[p]) :=
    ZMod.natCast_zmod_val _
  rw [legendreSym.eq_one_iff' p (by rwa [hval_cast]), hval_cast]

/-- Explicit $p$-adic squareness criterion for a nonzero `D : ℚ_[p]` given its unit factorization
`D = p ^ D.valuation * u`. -/
theorem isSquare_padic_iff_of_eq {p : ℕ} [Fact p.Prime] {D : ℚ_[p]} (hD : D ≠ 0)
    {u : ℤ_[p]ˣ} (hu : D = (p : ℚ_[p]) ^ D.valuation * (u : ℚ_[p])) :
    IsSquare D ↔
      2 ∣ D.valuation ∧
      (2 < p → legendreSym p (PadicInt.toZMod (u : ℤ_[p])).val = 1) ∧
      (p = 2 → PadicInt.toZModPow 3 (u : ℤ_[p]) = 1) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hu0 : ((u : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
    intro h0
    exact hD (by rw [hu, h0, mul_zero])
  let π : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) hp0
  let w : ℚ_[p]ˣ := Units.mk0 ((u : ℤ_[p]) : ℚ_[p]) hu0
  have hDu : Units.mk0 D hD = π ^ D.valuation * w := by
    apply Units.ext
    simpa [π, w] using hu
  have hw_even : Even (TauCeti.normalizedValuation ℚ_[p] w).toAdd := by
    rw [Padic.toAdd_normalizedValuation_eq_zero_of_coe_eq (a := w) (u := u) rfl]
    exact Even.zero
  have hsplit : IsSquare D ↔ 2 ∣ D.valuation ∧ IsSquare ((u : ℤ_[p]) : ℚ_[p]) := by
    conv_lhs => rw [← Units.val_mk0 hD]
    rw [Units.isSquare_coe_iff, hDu,
      TauCeti.isSquare_zpow_mul_iff (TauCeti.Padic.isUniformizer_natCast_self p) hw_even,
      even_iff_two_dvd, ← Units.isSquare_coe_iff]
    rfl
  rw [hsplit]
  have hp2_or : p = 2 ∨ 2 < p := by
    have := (Fact.out : p.Prime).two_le
    omega
  rcases hp2_or with rfl | hgt
  · rw [TauCeti.isSquare_coe_iff_mem_unitsPrincipal_three u,
      TauCeti.mem_unitsPrincipal_iff_toZModPow]
    simp
  · have hne2 : p ≠ 2 := hgt.ne'
    rw [isSquare_padicIntUnit_iff_legendreSym hne2 u]
    simp [hgt, hne2]

/-- Explicit $p$-adic squareness criterion for a nonzero `p`-adic number `D : ℚ_[p]`. -/
theorem isSquare_padic_iff {p : ℕ} [Fact p.Prime] {D : ℚ_[p]} (hD : D ≠ 0) :
    IsSquare D ↔
      2 ∣ D.valuation ∧
      ∃ u : ℤ_[p]ˣ, D = (p : ℚ_[p]) ^ D.valuation * (u : ℚ_[p]) ∧
        (2 < p → legendreSym p (PadicInt.toZMod (u : ℤ_[p])).val = 1) ∧
        (p = 2 → PadicInt.toZModPow 3 (u : ℤ_[p]) = 1) := by
  constructor
  · intro hsq
    obtain ⟨u, hu⟩ := Padic.exists_eq_zpow_valuation_mul hD
    have h := (isSquare_padic_iff_of_eq hD hu).mp hsq
    exact ⟨h.1, u, hu, h.2.1, h.2.2⟩
  · rintro ⟨hdvd, u, hu, hodd, h2⟩
    exact (isSquare_padic_iff_of_eq hD hu).mpr ⟨hdvd, hodd, h2⟩

/-- Explicit $p$-adic squareness criterion for a nonzero integer `D : ℤ` viewed in `ℚ_[p]`. -/
theorem isSquare_intCast_padic_iff {p : ℕ} [Fact p.Prime] {D : ℤ} (hD : D ≠ 0) :
    IsSquare (D : ℚ_[p]) ↔
      2 ∣ padicValInt p D ∧
      (2 < p → legendreSym p (D / (p : ℤ) ^ padicValInt p D) = 1) ∧
      (p = 2 → (D / (p : ℤ) ^ padicValInt p D) ≡ 1 [ZMOD 8]) := by
  set v : ℕ := padicValInt p D
  set m : ℤ := D / (p : ℤ) ^ v
  have hdvd : (p : ℤ) ^ v ∣ D := padicValInt_dvd D
  have hDm : (p : ℤ) ^ v * m = D := Int.mul_ediv_cancel' hdvd
  have hm : ¬ (p : ℤ) ∣ m := by
    rintro ⟨k, hk⟩
    have hsucc : (p : ℤ) ^ (v + 1) ∣ D := by
      refine ⟨k, ?_⟩
      rw [pow_succ, mul_assoc, ← hk, hDm]
    have hle : v + 1 ≤ padicValInt p D :=
      ((padicValInt_dvd_iff (v + 1) D).mp hsucc).resolve_left hD
    omega
  let u : ℤ_[p]ˣ := (PadicInt.isUnit_intCast_iff.mpr hm).unit
  have hu_coe : (u : ℤ_[p]) = (m : ℤ_[p]) := rfl
  have hval : (D : ℚ_[p]).valuation = (v : ℤ) := Padic.valuation_intCast D
  have hu_eq : (D : ℚ_[p]) = (p : ℚ_[p]) ^ (D : ℚ_[p]).valuation * (u : ℚ_[p]) := by
    rw [hval, zpow_natCast, hu_coe, PadicInt.coe_intCast]
    have hcast : ((p : ℤ) ^ v * m : ℤ) = D := hDm
    exact_mod_cast hcast.symm
  rw [isSquare_padic_iff_of_eq (Int.cast_ne_zero.mpr hD) hu_eq, hval]
  have hdvd_iff : (2 : ℤ) ∣ (v : ℤ) ↔ 2 ∣ v := by exact_mod_cast Int.ofNat_dvd
  have htoZMod : PadicInt.toZMod (u : ℤ_[p]) = (m : ZMod p) := by
    rw [hu_coe, map_intCast]
  have hleg_eq : legendreSym p (PadicInt.toZMod (u : ℤ_[p])).val = legendreSym p m := by
    simp only [legendreSym, htoZMod, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hmod8 : p = 2 → (PadicInt.toZModPow 3 (u : ℤ_[p]) = 1 ↔ m ≡ 1 [ZMOD 8]) := by
    rintro rfl
    have hpow : PadicInt.toZModPow 3 (u : ℤ_[2]) = (m : ZMod (2 ^ 3)) := by
      rw [hu_coe, map_intCast]
    rw [hpow]
    change (m : ZMod 8) = ((1 : ℤ) : ZMod 8) ↔ m ≡ 1 [ZMOD (8 : ℕ)]
    exact ZMod.intCast_eq_intCast_iff m 1 8
  constructor
  · rintro ⟨h1, hodd, h2⟩
    refine ⟨hdvd_iff.mp h1, fun hgt ↦ hleg_eq ▸ hodd hgt, fun hp2 ↦ (hmod8 hp2).mp (h2 hp2)⟩
  · rintro ⟨h1, hodd, h2⟩
    refine ⟨hdvd_iff.mpr h1, fun hgt ↦ hleg_eq.symm ▸ hodd hgt, fun hp2 ↦ (hmod8 hp2).mpr (h2 hp2)⟩

end BinaryIsotropyAndSquares

end Papers.arxiv_2011_05415
