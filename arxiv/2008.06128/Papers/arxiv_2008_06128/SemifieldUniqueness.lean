module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "The Pelletier-Ressayre
   hidden symmetry for Littlewood-Richardson coefficients", arXiv:2008.06128,
   https://arxiv.org/abs/2008.06128, DOI: https://doi.org/10.5070/c61055382. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2008_06128.SemifieldInvolution

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Uniqueness of the Birational Semifield Involution and the Birational R-Matrix

Complete, `sorry`-free Lean 4 (`v4.36.0-rc2`, `module` system) formalization under standard Lean
axioms of Subsections 5.2 and 5.3 of Darij Grinberg, *The Pelletier--Ressayre hidden symmetry for
Littlewood--Richardson coefficients* (`lrhspr.tex`).

## Main declarations (in `Papers.arxiv_2008_06128.BirationalInvolution`)

* **Uniqueness predicates and tropical counterexamples**:
  `SatisfiesStepInvariants`, `satisfiesStepInvariants_iff`, `satisfiesStepInvariants_self`,
  `satisfiesStepInvariants_semifieldInvolution`, `SatisfiesStepInvariantsNat`,
  `satisfiesStepInvariantsNat_iff`, `SatisfiesStepInvariants.toNat`,
  `SatisfiesProdInvariant`, `satisfiesProdInvariant_iff`,
  `satisfiesProdInvariant_semifieldInvolution`, `example_unique_c_minTropical`,
  `example_unique_bc_minTropical`.
* **Uniqueness theorems over domain-embeddable semifields and `ℚ≥0ˣ`**:
  `eq_self_or_semifieldInvolution_of_satisfiesStepInvariants`,
  `eq_self_or_semifieldInvolution_qplus_of_satisfiesStepInvariants`,
  `eq_semifieldInvolution_qplus_of_stepInvariants_and_prod`.
* **Birational R-matrix connection and gauge equivariance**:
  `birationalRMatrixKappa`, `birationalRMatrixKappa_def`,
  `birationalRMatrixKappa_eq_semifieldT`, `birationalRMatrix`, `birationalRMatrix_def`,
  `birationalRMatrix_fst_apply`, `birationalRMatrix_snd_apply`, `tupleMul`, `tupleMul_def`,
  `tupleMul_apply`, `tupleMul_eq_mul`, `tupleDiv`, `tupleDiv_def`, `tupleDiv_apply`,
  `tupleDiv_eq_div`, `semifieldInvolution_eq_birationalRMatrix`,
  `semifieldInvolution_eq_mul_birationalRMatrix_div`, `semifieldInvolution_gauge`,
  `birationalRMatrix_gauge`, `exists_qplus_birationalRMatrix_gauge_nontrivial`.

## Source correspondence

Corresponds to Subsections 5.2 and 5.3
of `lrhspr.tex`:
* `eq.quest.f.unique.c`: `SatisfiesStepInvariants`.
* `eq.quest.f.unique.b`: `SatisfiesProdInvariant`.
* Example in §5.2 after `quest.unique.c`: `example_unique_c_minTropical`.
* `prop.unique.c.Qplus`:
  `eq_self_or_semifieldInvolution_of_satisfiesStepInvariants`,
  `eq_self_or_semifieldInvolution_qplus_of_satisfiesStepInvariants`.
* Example in §5.2 after `quest.f.unique`: `example_unique_bc_minTropical`.
* `prop.unique.bc.Qplus`: `SatisfiesStepInvariantsNat`,
  `eq_semifieldInvolution_qplus_of_stepInvariants_and_prod`.
* `def.eta`: `birationalRMatrixKappa`, `birationalRMatrix`.
* `def.n-tup-frac`: `tupleMul`, `tupleDiv`.
* `thm.eta-f1`: `semifieldInvolution_eq_birationalRMatrix`,
  `semifieldInvolution_eq_mul_birationalRMatrix_div`.
* `prop.fu-gauge`: `semifieldInvolution_gauge`.
* `prop.eta-gauge`: `birationalRMatrix_gauge`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2008_06128.BirationalInvolution

section UniquenessPredicates

/-- Cyclic step-invariant equations relating `x` and `y` relative to `u` across all `i : ℤ`:
`(u_i + x_i)(u_{i+1}⁻¹ + x_{i+1}⁻¹) = (u_i + y_i)(u_{i+1}⁻¹ + y_{i+1}⁻¹)`. -/
def SatisfiesStepInvariants {n : ℕ} [NeZero n] {K : Type*}
    [TauCeti.CoefficientSemifield K] (u x y : Fin n → K) : Prop :=
  ∀ i : ℤ,
    (periodicEntry u i + periodicEntry x i) *
        ((periodicEntry u (i + 1))⁻¹ + (periodicEntry x (i + 1))⁻¹) =
      (periodicEntry u i + periodicEntry y i) *
        ((periodicEntry u (i + 1))⁻¹ + (periodicEntry y (i + 1))⁻¹)

/-- Characterization of `SatisfiesStepInvariants`. -/
@[simp, grind =]
theorem satisfiesStepInvariants_iff {n : ℕ} [NeZero n] {K : Type*}
    [TauCeti.CoefficientSemifield K] (u x y : Fin n → K) :
    SatisfiesStepInvariants u x y ↔
      ∀ i : ℤ,
        (periodicEntry u i + periodicEntry x i) *
            ((periodicEntry u (i + 1))⁻¹ + (periodicEntry x (i + 1))⁻¹) =
          (periodicEntry u i + periodicEntry y i) *
            ((periodicEntry u (i + 1))⁻¹ + (periodicEntry y (i + 1))⁻¹) :=
  Iff.rfl

/-- Every tuple `x` trivially satisfies the step invariants with respect to itself. -/
theorem satisfiesStepInvariants_self {n : ℕ} [NeZero n] {K : Type*}
    [TauCeti.CoefficientSemifield K] (u x : Fin n → K) :
    SatisfiesStepInvariants u x x :=
  fun _ ↦ rfl

/-- The birational involution `semifieldInvolution u x` satisfies the step invariants relative
to `u` and `x`. -/
theorem satisfiesStepInvariants_semifieldInvolution {n : ℕ} [NeZero n] {K : Type*}
    [TauCeti.CoefficientSemifield K] (u x : Fin n → K) :
    SatisfiesStepInvariants u x (semifieldInvolution u x) :=
  semifieldInvolution_step_invariant u x

/-- Adjacent non-cyclic step-invariant equations for `i` with `i + 1 < n`:
`(u i + x i) * ((u ⟨i + 1, hi⟩)⁻¹ + (x ⟨i + 1, hi⟩)⁻¹) =`
`(u i + y i) * ((u ⟨i + 1, hi⟩)⁻¹ + (y ⟨i + 1, hi⟩)⁻¹)`. -/
def SatisfiesStepInvariantsNat {n : ℕ} {K : Type*} [TauCeti.CoefficientSemifield K]
    (u x y : Fin n → K) : Prop :=
  ∀ (i : Fin n) (hi : (i : ℕ) + 1 < n),
    (u i + x i) * ((u ⟨(i : ℕ) + 1, hi⟩)⁻¹ + (x ⟨(i : ℕ) + 1, hi⟩)⁻¹) =
      (u i + y i) * ((u ⟨(i : ℕ) + 1, hi⟩)⁻¹ + (y ⟨(i : ℕ) + 1, hi⟩)⁻¹)

/-- Characterization of `SatisfiesStepInvariantsNat`. -/
@[simp, grind =]
theorem satisfiesStepInvariantsNat_iff {n : ℕ} {K : Type*} [TauCeti.CoefficientSemifield K]
    (u x y : Fin n → K) :
    SatisfiesStepInvariantsNat u x y ↔
      ∀ (i : Fin n) (hi : (i : ℕ) + 1 < n),
        (u i + x i) * ((u ⟨(i : ℕ) + 1, hi⟩)⁻¹ + (x ⟨(i : ℕ) + 1, hi⟩)⁻¹) =
          (u i + y i) * ((u ⟨(i : ℕ) + 1, hi⟩)⁻¹ + (y ⟨(i : ℕ) + 1, hi⟩)⁻¹) :=
  Iff.rfl

/-- Cyclic step invariants restrict to the adjacent step invariants on `{0, …, n - 2}`. -/
theorem SatisfiesStepInvariants.toNat {n : ℕ} [NeZero n] {K : Type*}
    [TauCeti.CoefficientSemifield K] {u x y : Fin n → K}
    (h : SatisfiesStepInvariants u x y) :
    SatisfiesStepInvariantsNat u x y := by
  intro i hi
  have h1 := h (i : ℕ)
  have hcoe : ((i : ℕ) : ℤ) + 1 = ((⟨(i : ℕ) + 1, hi⟩ : Fin n) : ℕ) := by
    push_cast
    rfl
  rw [periodicEntry_fin, periodicEntry_fin, periodicEntry_fin, hcoe,
    periodicEntry_fin, periodicEntry_fin, periodicEntry_fin] at h1
  exact h1

/-- Product invariant `(∏ i, y i) * (∏ i, x i) = (∏ i, u i) ^ 2`. -/
def SatisfiesProdInvariant {n : ℕ} {K : Type*} [TauCeti.CoefficientSemifield K]
    (u x y : Fin n → K) : Prop :=
  (∏ i : Fin n, y i) * (∏ i : Fin n, x i) = (∏ i : Fin n, u i) ^ 2

/-- Characterization of `SatisfiesProdInvariant`. -/
@[simp, grind =]
theorem satisfiesProdInvariant_iff {n : ℕ} {K : Type*} [TauCeti.CoefficientSemifield K]
    (u x y : Fin n → K) :
    SatisfiesProdInvariant u x y ↔
      (∏ i : Fin n, y i) * (∏ i : Fin n, x i) = (∏ i : Fin n, u i) ^ 2 :=
  Iff.rfl

/-- The birational involution `semifieldInvolution u x` satisfies the product invariant relative
to `u` and `x`. -/
theorem satisfiesProdInvariant_semifieldInvolution {n : ℕ} [NeZero n] {K : Type*}
    [TauCeti.CoefficientSemifield K] (u x : Fin n → K) :
    SatisfiesProdInvariant u x (semifieldInvolution u x) :=
  prod_semifieldInvolution_mul u x

end UniquenessPredicates

section TropicalCounterexamples

private lemma periodicEntry_mod_fin {n : ℕ} [NeZero n] {K : Type*} (a : Fin n → K) (i : ℤ) :
    let k : Fin n := ⟨Int.natMod i n, Int.natMod_lt (NeZero.ne n)⟩
    periodicEntry a i = a k ∧ periodicEntry a (i + 1) = periodicEntry a ((k : ℤ) + 1) := by
  have hn : (0 : ℤ) < n := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hmod : ((Int.natMod i n : ℕ) : ℤ) = i % n := by
    rw [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg i hn.ne')]
  refine ⟨?_, ?_⟩
  · rw [← periodicEntry_mod a i,
      ← periodicEntry_fin a ⟨Int.natMod i n, Int.natMod_lt (NeZero.ne n)⟩]
    exact periodicEntry_eq_of_mod_eq a (by simp [hmod])
  · refine periodicEntry_eq_of_mod_eq a ?_
    rw [Int.add_emod, Int.add_emod ((Int.natMod i n : ℕ) : ℤ), hmod, Int.emod_emod]

/-- Tropical counterexample showing that the step invariants alone do not force `y = f_u x` or
`y = x` over `MinTropical ℤ`: for any `k ≤ g` in `ℕ`, `u = (0, 0, g)`, `x = (1, 2, 0)`, and
`y_k = (k + 1, 2, k)` give an injective family of `g + 1` solutions to `SatisfiesStepInvariants`. -/
theorem example_unique_c_minTropical (k g : ℕ) (hk : k ≤ g) :
    let u : Fin 3 → MinTropical ℤ :=
      ![MinTropical.trop 0, MinTropical.trop 0, MinTropical.trop (g : ℤ)]
    let x : Fin 3 → MinTropical ℤ :=
      ![MinTropical.trop 1, MinTropical.trop 2, MinTropical.trop 0]
    let y : ℕ → Fin 3 → MinTropical ℤ := fun m ↦
      ![MinTropical.trop (m + 1 : ℤ), MinTropical.trop 2, MinTropical.trop (m : ℤ)]
    SatisfiesStepInvariants u x (y k) ∧ Function.Injective y := by
  intro u x y
  refine ⟨fun i ↦ ?_, fun m₁ m₂ hm ↦ ?_⟩
  · obtain ⟨hu0, hu1⟩ := periodicEntry_mod_fin u i
    obtain ⟨hx0, hx1⟩ := periodicEntry_mod_fin x i
    obtain ⟨hy0, hy1⟩ := periodicEntry_mod_fin (y k) i
    rw [hu0, hu1, hx0, hx1, hy0, hy1]
    have hpe : ∀ (a : Fin 3 → MinTropical ℤ),
        periodicEntry a 3 = a 0 ∧ periodicEntry a 1 = a 1 ∧ periodicEntry a 2 = a 2 := by
      intro a
      refine ⟨?_, periodicEntry_fin a 1, periodicEntry_fin a 2⟩
      rw [← periodicEntry_fin a 0]
      exact periodicEntry_eq_of_mod_eq a rfl
    obtain ⟨hu3, hu1', hu2'⟩ := hpe u
    obtain ⟨hx3, hx1', hx2'⟩ := hpe x
    obtain ⟨hy3, hy1', hy2'⟩ := hpe (y k)
    have hcheck : ∀ idx : Fin 3,
        (u idx + x idx) * ((periodicEntry u ((idx : ℤ) + 1))⁻¹ +
            (periodicEntry x ((idx : ℤ) + 1))⁻¹) =
          (u idx + y k idx) * ((periodicEntry u ((idx : ℤ) + 1))⁻¹ +
            (periodicEntry (y k) ((idx : ℤ) + 1))⁻¹) := by
      intro idx
      fin_cases idx
      · change (u 0 + x 0) * ((periodicEntry u 1)⁻¹ + (periodicEntry x 1)⁻¹) =
            (u 0 + y k 0) * ((periodicEntry u 1)⁻¹ + (periodicEntry (y k) 1)⁻¹)
        rw [hu1', hx1', hy1']
        apply MinTropical.untrop_injective
        simp [u, x, y]
        omega
      · change (u 1 + x 1) * ((periodicEntry u 2)⁻¹ + (periodicEntry x 2)⁻¹) =
            (u 1 + y k 1) * ((periodicEntry u 2)⁻¹ + (periodicEntry (y k) 2)⁻¹)
        rw [hu2', hx2', hy2']
        apply MinTropical.untrop_injective
        simp only [MinTropical.untrop_mul, MinTropical.untrop_add, MinTropical.untrop_inv,
          MinTropical.untrop_trop, u, x, y, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        omega
      · change (u 2 + x 2) * ((periodicEntry u 3)⁻¹ + (periodicEntry x 3)⁻¹) =
            (u 2 + y k 2) * ((periodicEntry u 3)⁻¹ + (periodicEntry (y k) 3)⁻¹)
        rw [hu3, hx3, hy3]
        apply MinTropical.untrop_injective
        simp only [MinTropical.untrop_mul, MinTropical.untrop_add, MinTropical.untrop_inv,
          MinTropical.untrop_trop, u, x, y, Matrix.cons_val_zero, Matrix.cons_val]
        omega
    exact hcheck ⟨Int.natMod i 3, Int.natMod_lt (by decide)⟩
  · have h2 := congrArg (fun f : Fin 3 → MinTropical ℤ ↦ (f 2).untrop) hm
    simp only [y, Matrix.cons_val, MinTropical.untrop_trop] at h2
    omega

/-- Tropical counterexample showing that the step and product invariants together still do not force
`y = f_u x` over `MinTropical ℤ`: for `n = 4`, `u = (2, 1, 1, 0)` and `x = (1, 1, 1, 1)`, both
`x` and `y = (2, 2, 0, 0)` satisfy `SatisfiesStepInvariants` and `SatisfiesProdInvariant`, with
`x ≠ y`. -/
theorem example_unique_bc_minTropical :
    let u : Fin 4 → MinTropical ℤ :=
      ![MinTropical.trop 2, MinTropical.trop 1, MinTropical.trop 1, MinTropical.trop 0]
    let x : Fin 4 → MinTropical ℤ :=
      ![MinTropical.trop 1, MinTropical.trop 1, MinTropical.trop 1, MinTropical.trop 1]
    let y : Fin 4 → MinTropical ℤ :=
      ![MinTropical.trop 2, MinTropical.trop 2, MinTropical.trop 0, MinTropical.trop 0]
    (SatisfiesStepInvariants u x x ∧ SatisfiesProdInvariant u x x) ∧
      (SatisfiesStepInvariants u x y ∧ SatisfiesProdInvariant u x y) ∧
      x ≠ y := by
  intro u x y
  have hxstep : SatisfiesStepInvariants u x x := satisfiesStepInvariants_self u x
  have hxprod : SatisfiesProdInvariant u x x := by
    apply MinTropical.untrop_injective
    simp [u, x, Fin.prod_univ_four]
  have hystep : SatisfiesStepInvariants u x y := by
    intro i
    obtain ⟨hu0, hu1⟩ := periodicEntry_mod_fin u i
    obtain ⟨hx0, hx1⟩ := periodicEntry_mod_fin x i
    obtain ⟨hy0, hy1⟩ := periodicEntry_mod_fin y i
    rw [hu0, hu1, hx0, hx1, hy0, hy1]
    have hpe : ∀ (a : Fin 4 → MinTropical ℤ),
        periodicEntry a 4 = a 0 ∧ periodicEntry a 1 = a 1 ∧
          periodicEntry a 2 = a 2 ∧ periodicEntry a 3 = a 3 := by
      intro a
      refine ⟨?_, periodicEntry_fin a 1, periodicEntry_fin a 2, periodicEntry_fin a 3⟩
      rw [← periodicEntry_fin a 0]
      exact periodicEntry_eq_of_mod_eq a rfl
    obtain ⟨hu4, hu1', hu2', hu3'⟩ := hpe u
    obtain ⟨hx4, hx1', hx2', hx3'⟩ := hpe x
    obtain ⟨hy4, hy1', hy2', hy3'⟩ := hpe y
    have hcheck : ∀ idx : Fin 4,
        (u idx + x idx) * ((periodicEntry u ((idx : ℤ) + 1))⁻¹ +
            (periodicEntry x ((idx : ℤ) + 1))⁻¹) =
          (u idx + y idx) * ((periodicEntry u ((idx : ℤ) + 1))⁻¹ +
            (periodicEntry y ((idx : ℤ) + 1))⁻¹) := by
      intro idx
      fin_cases idx
      · change (u 0 + x 0) * ((periodicEntry u 1)⁻¹ + (periodicEntry x 1)⁻¹) =
            (u 0 + y 0) * ((periodicEntry u 1)⁻¹ + (periodicEntry y 1)⁻¹)
        rw [hu1', hx1', hy1']
        apply MinTropical.untrop_injective
        simp [u, x, y]
      · change (u 1 + x 1) * ((periodicEntry u 2)⁻¹ + (periodicEntry x 2)⁻¹) =
            (u 1 + y 1) * ((periodicEntry u 2)⁻¹ + (periodicEntry y 2)⁻¹)
        rw [hu2', hx2', hy2']
        apply MinTropical.untrop_injective
        simp [u, x, y]
      · change (u 2 + x 2) * ((periodicEntry u 3)⁻¹ + (periodicEntry x 3)⁻¹) =
            (u 2 + y 2) * ((periodicEntry u 3)⁻¹ + (periodicEntry y 3)⁻¹)
        rw [hu3', hx3', hy3']
        apply MinTropical.untrop_injective
        simp [u, x, y]
      · change (u 3 + x 3) * ((periodicEntry u 4)⁻¹ + (periodicEntry x 4)⁻¹) =
            (u 3 + y 3) * ((periodicEntry u 4)⁻¹ + (periodicEntry y 4)⁻¹)
        rw [hu4, hx4, hy4]
        apply MinTropical.untrop_injective
        simp [u, x, y]
    exact hcheck ⟨Int.natMod i 4, Int.natMod_lt (by decide)⟩
  have hyprod : SatisfiesProdInvariant u x y := by
    apply MinTropical.untrop_injective
    simp [u, x, y, Fin.prod_univ_four]
  have hne : x ≠ y := by
    intro h
    have h0 := congrArg (fun f : Fin 4 → MinTropical ℤ ↦ (f 0).untrop) h
    simp [x, y] at h0
  exact ⟨⟨hxstep, hxprod⟩, ⟨hystep, hyprod⟩, hne⟩

end TropicalCounterexamples

section DomainUniqueness

private lemma hom_field_ne_zero {K F : Type*} [TauCeti.CoefficientSemifield K] [Field F]
    (ψ : K →* F) (a : K) : ψ a ≠ 0 := by
  intro h
  have h1 : ψ a * ψ a⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

private lemma hom_field_inv {K F : Type*} [TauCeti.CoefficientSemifield K] [Field F]
    (ψ : K →* F) (a : K) : ψ a⁻¹ = (ψ a)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (by rw [← map_mul, mul_inv_cancel, map_one])).symm

private lemma hom_field_div {K F : Type*} [TauCeti.CoefficientSemifield K] [Field F]
    (ψ : K →* F) (a b : K) : ψ (a / b) = ψ a / ψ b := by
  rw [div_eq_mul_inv, map_mul, hom_field_inv, div_eq_mul_inv]

private lemma semifieldT_one_eval {n : ℕ} [NeZero n] {K : Type*}
    [TauCeti.CoefficientSemifield K] (u x : Fin n → K) (j : ℤ) :
    semifieldT u x 1 j = periodicEntry u (j + 1) + periodicEntry x (j + 1) := by
  rw [semifieldT_def, sumUpTo_succ, sumUpTo_zero]
  simp [Finset.range_one]

private lemma semifieldT_two_neg_one_eval {n : ℕ} [NeZero n] {K : Type*}
    [TauCeti.CoefficientSemifield K] (u x : Fin n → K) :
    semifieldT u x 2 (-1) =
      periodicEntry u 0 * periodicEntry u 1 +
        periodicEntry x 0 * periodicEntry u 1 +
        periodicEntry x 0 * periodicEntry x 1 := by
  rw [semifieldT_def, sumUpTo_succ, sumUpTo_succ, sumUpTo_zero]
  simp [show Finset.Ico 0 2 = {0, 1} from rfl,
    show Finset.Ico 1 2 = {1} from rfl, show Finset.range 2 = {0, 1} from rfl,
    Finset.prod_insert]

private lemma semifieldT_add_two_neg_one_eval {n : ℕ} [NeZero n] {K : Type*}
    [TauCeti.CoefficientSemifield K] (u x : Fin n → K) (m : ℕ) :
    semifieldT u x (m + 2) (-1) =
      (periodicEntry u 0 + periodicEntry x 0) *
          (∏ i ∈ Finset.Ico 1 (m + 2), periodicEntry u i) +
        periodicEntry x 0 * periodicEntry x 1 * semifieldT u x m 1 := by
  rw [semifieldT_def, sumUpTo_succ', sumUpTo_succ']
  have hsh0 : ∀ a : ℤ, (-1 : ℤ) + 1 + a = a := fun a ↦ by ring
  simp_rw [hsh0, Finset.prod_range_zero, one_mul, zero_add, Finset.prod_range_one,
    Nat.cast_zero, Nat.Ico_zero_eq_range]
  have hterm0 : (∏ i ∈ Finset.range (m + 2), periodicEntry u i) =
      periodicEntry u 0 * ∏ i ∈ Finset.Ico 1 (m + 2), periodicEntry u i := by
    rw [← Nat.Ico_zero_eq_range,
      Finset.prod_eq_prod_Ico_succ_bot (Nat.zero_lt_succ _)]
    simp [Nat.succ_eq_add_one]
  rw [hterm0]
  rw [← add_assoc, ← add_mul (periodicEntry u 0) (periodicEntry x 0)]
  congr 1
  rw [semifieldT_def, mul_sumUpTo]
  refine sumUpTo_congr fun k _ ↦ ?_
  have hx : (∏ i ∈ Finset.range (k + 2), periodicEntry x i) =
      periodicEntry x 0 * periodicEntry x 1 *
        ∏ i ∈ Finset.range k, periodicEntry x (1 + 1 + i) := by
    rw [Finset.prod_range_succ', Finset.prod_range_succ']
    have h0 : periodicEntry x ((0 : ℕ) : ℤ) = periodicEntry x 0 := rfl
    have h1 : periodicEntry x (((0 + 1 : ℕ) : ℤ)) = periodicEntry x 1 := rfl
    have hrest : (∏ i ∈ Finset.range k, periodicEntry x ((i + 1 + 1 : ℕ) : ℤ)) =
        ∏ i ∈ Finset.range k, periodicEntry x (1 + 1 + i) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      push_cast
      ring_nf
    rw [h0, h1, hrest]
    apply Additive.ofMul.injective
    simp only [ofMul_mul]
    abel
  have hu : (∏ i ∈ Finset.Ico (k + 1 + 1) (m + 2), periodicEntry u i) =
      ∏ i ∈ Finset.Ico k m, periodicEntry u (1 + 1 + i) := by
    rw [← Finset.prod_Ico_add', ← Finset.prod_Ico_add']
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    push_cast
    ring_nf
  rw [hx, hu, mul_assoc]

private def fieldTInt {n : ℕ} [NeZero n] {K F : Type*}
    [TauCeti.CoefficientSemifield K] [Field F] (ψ : K →* F) (u x : Fin n → K)
    (r j : ℤ) : F :=
  if 0 ≤ r then ψ (semifieldT u x r.toNat j) else 0

private lemma fieldTInt_neg_one {n : ℕ} [NeZero n] {K F : Type*}
    [TauCeti.CoefficientSemifield K] [Field F] (ψ : K →* F) (u x : Fin n → K) (j : ℤ) :
    fieldTInt ψ u x (-1) j = 0 := by
  simp [fieldTInt]

private lemma fieldTInt_nat {n : ℕ} [NeZero n] {K F : Type*}
    [TauCeti.CoefficientSemifield K] [Field F] (ψ : K →* F) (u x : Fin n → K)
    (r : ℕ) (j : ℤ) :
    fieldTInt ψ u x r j = ψ (semifieldT u x r j) := by
  simp [fieldTInt]

private lemma field_claim1_step {n : ℕ} [NeZero n] {K F : Type*}
    [TauCeti.CoefficientSemifield K] [Field F] (ψ : K →* F)
    (hadd : ∀ a b : K, ψ (a + b) = ψ a + ψ b) (u x : Fin n → K) :
    let U : ℤ → F := fun i ↦ ψ (periodicEntry u i)
    let X : ℤ → F := fun i ↦ ψ (periodicEntry x i)
    ∀ p k : ℤ, p ≤ k →
      U (k - 1) * X k * fieldTInt ψ u x (k - 1 - p) (p - 1) +
          fieldTInt ψ u x (k + 1 - p) (p - 1) =
        (U k + X k) * fieldTInt ψ u x (k - p) (p - 1) := by
  intro U X p k hpk
  by_cases hkp : k = p
  · subst hkp
    have h1 : k - 1 - k = -1 := by ring
    have h2 : k + 1 - k = 1 := by ring
    have h3 : k - k = 0 := by ring
    have h4 : k - (1 : ℤ) + 1 = k := by ring
    rw [h1, h2, h3, fieldTInt_neg_one, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, fieldTInt_nat,
      show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, fieldTInt_nat,
      semifieldT_zero, map_one, semifieldT_one_eval, hadd]
    simp only [U, X, Nat.cast_one, sub_add_cancel]
    ring
  · have hpk1 : p + 1 ≤ k := by omega
    set m : ℕ := (k - p - 1).toNat
    have hm_int : (m : ℤ) = k - p - 1 := Int.toNat_of_nonneg (by omega)
    have hkm1 : k - 1 - p = m := by omega
    have hk0 : k - p = ((m + 1 : ℕ) : ℤ) := by push_cast; omega
    have hk1 : k + 1 - p = ((m + 2 : ℕ) : ℤ) := by push_cast; omega
    have hd1 := congrArg ψ (periodicEntry_u_mul_semifieldT_add_prod u x m (p - 1))
    have hd2 := congrArg ψ (periodicEntry_u_mul_semifieldT_add_prod u x (m + 1) (p - 1))
    rw [hadd, map_mul, map_prod] at hd1 hd2
    have hu1 : (p - 1) + (m : ℤ) + 1 = k - 1 := by omega
    have hu2 : (p - 1) + ((m + 1 : ℕ) : ℤ) + 1 = k := by push_cast; omega
    have hpx1 : (∏ i ∈ Finset.range (m + 1), ψ (periodicEntry x (p - 1 + 1 + i))) =
        ∏ i ∈ Finset.range (m + 1), X (p + i) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi : p - 1 + 1 + (i : ℤ) = p + i := by ring
      rw [hi]
    have hpx2 : (∏ i ∈ Finset.range (m + 1 + 1), ψ (periodicEntry x (p - 1 + 1 + i))) =
        (∏ i ∈ Finset.range (m + 1), X (p + i)) * X k := by
      rw [Finset.prod_range_succ, ← hpx1]
      congr 1
      have hi : p - 1 + 1 + ((m + 1 : ℕ) : ℤ) = k := by push_cast; omega
      rw [hi]
    rw [hu1] at hd1
    rw [hu2] at hd2
    rw [hkm1, hk0, hk1, fieldTInt_nat, fieldTInt_nat, fieldTInt_nat]
    set P : F := ∏ i ∈ Finset.range (m + 1), X (p + i)
    have hd1' : U (k - 1) * ψ (semifieldT u x m (p - 1)) + P =
        ψ (semifieldT u x (m + 1) (p - 1)) := by
      simpa [U, P, hpx1] using hd1
    have hd2' : U k * ψ (semifieldT u x (m + 1) (p - 1)) + P * X k =
        ψ (semifieldT u x (m + 2) (p - 1)) := by
      dsimp only [U, X, P] at *
      rw [← hpx2]
      exact hd2
    linear_combination X k * hd1' - hd2'

private lemma field_claim3_and_determine {n : ℕ} [NeZero n] {K F : Type*}
    [TauCeti.CoefficientSemifield K] [Field F] (ψ : K →* F)
    (hadd : ∀ a b : K, ψ (a + b) = ψ a + ψ b)
    (u x y : Fin n → K) (hy : SatisfiesStepInvariants u x y) :
    let U : ℤ → F := fun i ↦ ψ (periodicEntry u i)
    let X : ℤ → F := fun i ↦ ψ (periodicEntry x i)
    let Y : ℤ → F := fun i ↦ ψ (periodicEntry y i)
    let w : ℤ → F := fun k ↦
      fieldTInt ψ u x k (-1) - X 1 * Y 0 * fieldTInt ψ u x (k - 2) 1
    (∀ k : ℕ, 1 ≤ k →
      (∀ j : ℕ, 1 ≤ j → j ≤ k + 1 → ∃ w' : K, w j = ψ w') ∧
        (2 ≤ k → Y k = U (k - 1) * U k * X k * w (k - 1) / w (k + 1))) ∧
    (w 2 ≠ 0 ∧ Y 1 = U 1 * X 1 * (U 0 + Y 0) / w 2) := by
  intro U X Y w
  have hU_ne : ∀ i : ℤ, U i ≠ 0 := fun i ↦ hom_field_ne_zero ψ _
  have hX_ne : ∀ i : ℤ, X i ≠ 0 := fun i ↦ hom_field_ne_zero ψ _
  have hY_ne : ∀ i : ℤ, Y i ≠ 0 := fun i ↦ hom_field_ne_zero ψ _
  have hUX_ne : ∀ i : ℤ, U i + X i ≠ 0 := by
    intro i
    rw [← hadd]
    exact hom_field_ne_zero ψ _
  have hstepF : ∀ i : ℤ,
      (U i + X i) * ((U (i + 1))⁻¹ + (X (i + 1))⁻¹) =
        (U i + Y i) * ((U (i + 1))⁻¹ + (Y (i + 1))⁻¹) := by
    intro i
    have h := congrArg ψ (hy i)
    simp only [map_mul, hadd, hom_field_inv] at h
    exact h
  have hc1 := field_claim1_step ψ hadd u x
  have hc2 : ∀ k : ℤ, 2 ≤ k →
      U (k - 1) * X k * w (k - 1) + w (k + 1) = (U k + X k) * w k := by
    intro k hk
    have ha := hc1 0 k (by omega)
    have hb := hc1 2 k hk
    simp only [sub_zero] at ha
    rw [show (0 : ℤ) - 1 = -1 by ring] at ha
    rw [show (2 : ℤ) - 1 = 1 by ring] at hb
    have hkm12 : k - 1 - 2 = (k - 1) - 2 := by ring
    have hkp12 : k + 1 - 2 = (k + 1) - 2 := by ring
    rw [hkm12, hkp12] at hb
    dsimp only [w]
    linear_combination ha - X 1 * Y 0 * hb
  have hw1_eq : w 1 = U 0 + X 0 := by
    dsimp only [w]
    rw [show (1 : ℤ) - 2 = -1 by ring, fieldTInt_neg_one, mul_zero, sub_zero,
      show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, fieldTInt_nat, semifieldT_one_eval, hadd]
    simp only [U, X, Nat.cast_one, neg_add_cancel]
  have hw1_img : ∃ w' : K, w 1 = ψ w' := by
    refine ⟨periodicEntry u 0 + periodicEntry x 0, ?_⟩
    rw [hw1_eq, hadd]
  have hw2_eq : w 2 = U 0 * U 1 + X 0 * U 1 + X 0 * X 1 - X 1 * Y 0 := by
    dsimp only [w]
    rw [show (2 : ℤ) - 2 = ((0 : ℕ) : ℤ) by ring, fieldTInt_nat,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, fieldTInt_nat,
      semifieldT_two_neg_one_eval, semifieldT_zero, map_one, hadd, hadd, map_mul, map_mul,
      map_mul]
    simp only [U, X, mul_one]
  have hw2Y1 : w 2 * Y 1 = U 1 * X 1 * (U 0 + Y 0) := by
    have h0 := hstepF 0
    simp only [zero_add] at h0
    have h0' : (U 0 + X 0) * (X 1 + U 1) * Y 1 = (U 0 + Y 0) * (Y 1 + U 1) * X 1 := by
      calc (U 0 + X 0) * (X 1 + U 1) * Y 1
          = (U 0 + X 0) * ((U 1)⁻¹ + (X 1)⁻¹) * (U 1 * X 1 * Y 1) := by
            field_simp [hU_ne 1, hX_ne 1, hY_ne 1]
        _ = (U 0 + Y 0) * ((U 1)⁻¹ + (Y 1)⁻¹) * (U 1 * X 1 * Y 1) := by rw [h0]
        _ = (U 0 + Y 0) * (Y 1 + U 1) * X 1 := by
            field_simp [hU_ne 1, hX_ne 1, hY_ne 1]
    rw [hw2_eq]
    linear_combination h0'
  have hw2_img : ∃ w' : K, w 2 = ψ w' := by
    refine ⟨periodicEntry u 1 * periodicEntry x 1 *
        (periodicEntry u 0 + periodicEntry y 0) / periodicEntry y 1, ?_⟩
    rw [hom_field_div, map_mul, map_mul, hadd]
    exact eq_div_of_mul_eq (hY_ne 1) hw2Y1
  have hw2_ne : w 2 ≠ 0 := by
    obtain ⟨w2', hw2'⟩ := hw2_img
    rw [hw2']
    exact hom_field_ne_zero ψ w2'
  have hY1_eq : Y 1 = U 1 * X 1 * (U 0 + Y 0) / w 2 :=
    eq_div_of_mul_eq hw2_ne (by rw [mul_comm]; exact hw2Y1)
  have hUY1 : U 1 + Y 1 = U 1 * (U 0 + X 0) * (U 1 + X 1) / w 2 := by
    rw [hY1_eq]
    field_simp [hw2_ne]
    rw [hw2_eq]
    ring
  have hw3Y2 : w 3 * Y 2 = U 1 * U 2 * X 2 * w 1 := by
    have hc2_2 := hc2 2 le_rfl
    have h1 := hstepF 1
    simp only [show (1 : ℤ) + 1 = 2 by ring] at h1
    rw [hUY1] at h1
    have hw3_eq : w 3 = (U 2 + X 2) * w 2 - U 1 * X 2 * w 1 := by
      rw [show (2 : ℤ) - 1 = 1 by ring, show (2 : ℤ) + 1 = 3 by ring] at hc2_2
      linear_combination hc2_2
    have h1' : w 2 * (X 2 + U 2) * Y 2 = U 1 * w 1 * X 2 * (Y 2 + U 2) := by
      have hmul := congrArg (· * (U 2 * X 2 * Y 2 * w 2)) h1
      have hl : (U 1 + X 1) * ((U 2)⁻¹ + (X 2)⁻¹) * (U 2 * X 2 * Y 2 * w 2) =
          (U 1 + X 1) * (w 2 * (X 2 + U 2) * Y 2) := by
        field_simp [hU_ne 2, hX_ne 2, hY_ne 2, hw2_ne]
      have hr : U 1 * (U 0 + X 0) * (U 1 + X 1) / w 2 * ((U 2)⁻¹ + (Y 2)⁻¹) *
            (U 2 * X 2 * Y 2 * w 2) =
          (U 1 + X 1) * (U 1 * w 1 * X 2 * (Y 2 + U 2)) := by
        rw [hw1_eq]
        field_simp [hU_ne 2, hX_ne 2, hY_ne 2, hw2_ne]
      rw [hl, hr] at hmul
      exact mul_left_cancel₀ (hUX_ne 1) hmul
    rw [hw3_eq]
    linear_combination h1'
  have hw3_img : ∃ w' : K, w 3 = ψ w' := by
    obtain ⟨w1', hw1'⟩ := hw1_img
    refine ⟨periodicEntry u 1 * periodicEntry u 2 * periodicEntry x 2 * w1' /
        periodicEntry y 2, ?_⟩
    rw [hom_field_div, map_mul, map_mul, map_mul, ← hw1']
    exact eq_div_of_mul_eq (hY_ne 2) hw3Y2
  have hw3_ne : w 3 ≠ 0 := by
    obtain ⟨w3', hw3'⟩ := hw3_img
    rw [hw3']
    exact hom_field_ne_zero ψ w3'
  have hY2_eq : Y 2 = U 1 * U 2 * X 2 * w 1 / w 3 :=
    eq_div_of_mul_eq hw3_ne (by rw [mul_comm]; exact hw3Y2)
  have hclaim3 : ∀ k : ℕ, 1 ≤ k →
      (∀ j : ℕ, 1 ≤ j → j ≤ k + 1 → ∃ w' : K, w j = ψ w') ∧
        (2 ≤ k → Y k = U (k - 1) * U k * X k * w (k - 1) / w (k + 1)) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨fun j hj1 hj2 ↦ ?_, fun hk2 ↦ by omega⟩
        have hj12 : j = 1 ∨ j = 2 := by omega
        rcases hj12 with rfl | rfl
        · exact hw1_img
        · exact hw2_img
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        obtain ⟨ih_img, ih_Y⟩ := ih hk1
        by_cases hk2 : k = 1
        · subst hk2
          refine ⟨fun j hj1 hj3 ↦ ?_, fun _ ↦ by simpa using hY2_eq⟩
          have hj123 : j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases hj123 with rfl | rfl | rfl
          · exact hw1_img
          · exact hw2_img
          · exact hw3_img
        · have hk_ge2 : 2 ≤ k := by omega
          have hYk := ih_Y hk_ge2
          obtain ⟨wk', hwk'⟩ := ih_img k hk1 (by omega)
          obtain ⟨wkp1', hwkp1'⟩ := ih_img (k + 1) (by omega) le_rfl
          have hwk_ne : w k ≠ 0 := by
            rw [hwk']
            exact hom_field_ne_zero ψ wk'
          have hwkp1_ne : w (k + 1) ≠ 0 := by
            have heq : w ((k + 1 : ℕ) : ℤ) = ψ wkp1' := hwkp1'
            push_cast at heq
            rw [heq]
            exact hom_field_ne_zero ψ wkp1'
          have hcc := hc2 k (by exact_mod_cast hk_ge2)
          have hUYk : U k + Y k = U k * (U k + X k) * w k / w (k + 1) := by
            rw [hYk]
            field_simp [hwkp1_ne]
            linear_combination U k * hcc
          have hcc1 := hc2 (k + 1) (by exact_mod_cast (by omega : 2 ≤ k + 1))
          have hst := hstepF k
          rw [hUYk] at hst
          have hwkp2_eq : w (k + 2) =
              (U (k + 1) + X (k + 1)) * w (k + 1) - U k * X (k + 1) * w k := by
            rw [show (k : ℤ) + 1 - 1 = k by ring,
              show (k : ℤ) + 1 + 1 = k + 2 by ring] at hcc1
            linear_combination hcc1
          have hst' : w (k + 1) * (X (k + 1) + U (k + 1)) * Y (k + 1) =
              U k * w k * X (k + 1) * (Y (k + 1) + U (k + 1)) := by
            have hmul := congrArg (· * (U (k + 1) * X (k + 1) * Y (k + 1) * w (k + 1))) hst
            have hl : (U k + X k) * ((U (k + 1))⁻¹ + (X (k + 1))⁻¹) *
                  (U (k + 1) * X (k + 1) * Y (k + 1) * w (k + 1)) =
                (U k + X k) * (w (k + 1) * (X (k + 1) + U (k + 1)) * Y (k + 1)) := by
              field_simp [hU_ne (k + 1), hX_ne (k + 1), hY_ne (k + 1), hwkp1_ne]
            have hr : U k * (U k + X k) * w k / w (k + 1) *
                  ((U (k + 1))⁻¹ + (Y (k + 1))⁻¹) *
                  (U (k + 1) * X (k + 1) * Y (k + 1) * w (k + 1)) =
                (U k + X k) * (U k * w k * X (k + 1) * (Y (k + 1) + U (k + 1))) := by
              field_simp [hU_ne (k + 1), hX_ne (k + 1), hY_ne (k + 1), hwkp1_ne]
            rw [hl, hr] at hmul
            exact mul_left_cancel₀ (hUX_ne k) hmul
          have hwkp2_mul : w (k + 2) * Y (k + 1) = U k * U (k + 1) * X (k + 1) * w k := by
            rw [hwkp2_eq]
            linear_combination hst'
          have hwkp2_img : ∃ w' : K, w ((k + 2 : ℕ) : ℤ) = ψ w' := by
            refine ⟨periodicEntry u k * periodicEntry u (k + 1) *
                periodicEntry x (k + 1) * wk' / periodicEntry y (k + 1), ?_⟩
            push_cast
            rw [hom_field_div, map_mul, map_mul, map_mul, ← hwk']
            exact eq_div_of_mul_eq (hY_ne (k + 1)) hwkp2_mul
          have hwkp2_ne : w (k + 2) ≠ 0 := by
            obtain ⟨wkp2', hwkp2'⟩ := hwkp2_img
            push_cast at hwkp2'
            rw [hwkp2']
            exact hom_field_ne_zero ψ wkp2'
          refine ⟨fun j hj1 hj_le ↦ ?_, fun _ ↦ ?_⟩
          · by_cases htop : j = k + 2
            · subst htop
              exact hwkp2_img
            · exact ih_img j hj1 (by omega)
          · push_cast
            rw [show (k : ℤ) + 1 - 1 = k by ring, show (k : ℤ) + 1 + 1 = k + 2 by ring]
            exact eq_div_of_mul_eq hwkp2_ne (by rw [mul_comm]; exact hwkp2_mul)
  exact ⟨hclaim3, hw2_ne, hY1_eq⟩

private lemma eq_of_satisfiesStepInvariants_of_zero_eq {n : ℕ} [NeZero n] {K F : Type*}
    [TauCeti.CoefficientSemifield K] [Field F] (ψ : K →* F)
    (hadd : ∀ a b : K, ψ (a + b) = ψ a + ψ b) (hinj : Function.Injective ψ)
    (u x y z : Fin n → K) (hy : SatisfiesStepInvariants u x y)
    (hz : SatisfiesStepInvariants u x z) (h0 : y 0 = z 0) :
    y = z := by
  by_cases hn1 : n = 1
  · subst hn1
    ext i
    fin_cases i
    exact h0
  · have hn2 : 2 ≤ n := by have := Nat.pos_of_ne_zero (NeZero.ne n); omega
    obtain ⟨hy3, hyw2_ne, hyY1⟩ := field_claim3_and_determine ψ hadd u x y hy
    obtain ⟨hz3, hzw2_ne, hzY1⟩ := field_claim3_and_determine ψ hadd u x z hz
    have h0z : ψ (periodicEntry y 0) = ψ (periodicEntry z 0) := by
      have h0fin : (0 : ℤ) = ((0 : Fin n) : ℕ) := rfl
      rw [h0fin, periodicEntry_fin, periodicEntry_fin, h0]
    ext i
    apply hinj
    rcases lt_trichotomy (i : ℕ) 1 with hi0 | hi1 | hi2
    · have hi_eq : i = 0 := Fin.ext (Nat.lt_one_iff.mp hi0)
      subst hi_eq
      rw [h0]
    · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
      have h1_y := hyY1
      have h1_z := hzY1
      dsimp only at h1_y h1_z
      rw [h0z] at h1_y
      have hpe : periodicEntry y 1 = y i ∧ periodicEntry z 1 = z i := by
        simpa [hi_eq] using
          ⟨periodicEntry_fin y ⟨1, by omega⟩, periodicEntry_fin z ⟨1, by omega⟩⟩
      rw [← hpe.1, ← hpe.2, h1_y, h1_z]
    · have hiy := (hy3 (i : ℕ) (by omega)).2 hi2
      have hiz := (hz3 (i : ℕ) (by omega)).2 hi2
      dsimp only at hiy hiz
      rw [h0z] at hiy
      rw [← periodicEntry_fin y i, ← periodicEntry_fin z i, hiy, hiz]

private lemma eq_self_or_semifieldInvolution_of_field {n : ℕ} [NeZero n] {K F : Type*}
    [TauCeti.CoefficientSemifield K] [Field F] (ψ : K →* F)
    (hadd : ∀ a b : K, ψ (a + b) = ψ a + ψ b) (hinj : Function.Injective ψ)
    (u x y : Fin n → K) (hy : SatisfiesStepInvariants u x y) :
    y = semifieldInvolution u x ∨ y = x := by
  let U : ℤ → F := fun i ↦ ψ (periodicEntry u i)
  let X : ℤ → F := fun i ↦ ψ (periodicEntry x i)
  let Y : ℤ → F := fun i ↦ ψ (periodicEntry y i)
  have hU_ne : ∀ i : ℤ, U i ≠ 0 := fun i ↦ hom_field_ne_zero ψ _
  have hX_ne : ∀ i : ℤ, X i ≠ 0 := fun i ↦ hom_field_ne_zero ψ _
  have hY_ne : ∀ i : ℤ, Y i ≠ 0 := fun i ↦ hom_field_ne_zero ψ _
  by_cases hn1 : n = 1
  · subst hn1
    have hpe : ∀ (a : Fin 1 → K) (j : ℤ), periodicEntry a j = a 0 := by
      intro a j
      rw [← periodicEntry_fin a 0]
      exact periodicEntry_eq_of_mod_eq a (by simp)
    have h0 := congrArg ψ (hy 0)
    simp_rw [hpe] at h0
    simp only [map_mul, hadd, hom_field_inv] at h0
    have hU0 : U 0 = ψ (u 0) := congrArg ψ (hpe u 0)
    have hX0 : X 0 = ψ (x 0) := congrArg ψ (hpe x 0)
    have hY0 : Y 0 = ψ (y 0) := congrArg ψ (hpe y 0)
    rw [← hU0, ← hX0, ← hY0] at h0
    have hmul := congrArg (· * (U 0 * X 0 * Y 0)) h0
    have hfact : (X 0 - Y 0) * (X 0 * Y 0 - U 0 ^ 2) = 0 := by
      have hl : (U 0 + X 0) * ((U 0)⁻¹ + (X 0)⁻¹) * (U 0 * X 0 * Y 0) =
          (U 0 + X 0) ^ 2 * Y 0 := by
        field_simp [hU_ne 0, hX_ne 0, hY_ne 0]
        ring
      have hr : (U 0 + Y 0) * ((U 0)⁻¹ + (Y 0)⁻¹) * (U 0 * X 0 * Y 0) =
          (U 0 + Y 0) ^ 2 * X 0 := by
        field_simp [hU_ne 0, hX_ne 0, hY_ne 0]
        ring
      rw [hl, hr] at hmul
      linear_combination hmul
    rcases mul_eq_zero.mp hfact with hxy | hinv
    · right
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      apply hinj
      rw [← hX0, ← hY0]
      exact (sub_eq_zero.mp hxy).symm
    · left
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      apply hinj
      rw [semifieldInvolution_apply]
      simp only [Nat.sub_self, semifieldT_zero, mul_one, hpe]
      rw [hom_field_div, map_mul, ← hU0, ← hX0, ← hY0]
      exact eq_div_of_mul_eq (hX_ne 0) (by linear_combination hinv)
  · have hn2 : 2 ≤ n := by have := Nat.pos_of_ne_zero (NeZero.ne n); omega
    obtain ⟨hclaim3, _, _⟩ := field_claim3_and_determine ψ hadd u x y hy
    let w : ℤ → F := fun k ↦
      fieldTInt ψ u x k (-1) - X 1 * Y 0 * fieldTInt ψ u x (k - 2) 1
    have hclaim4 : ∀ k : ℕ, 1 ≤ k →
        fieldTInt ψ u x k (-1) = (U 0 + X 0) * (∏ i ∈ Finset.Ico 1 k, U i) +
          X 0 * X 1 * fieldTInt ψ u x (k - 2) 1 := by
      intro k hk
      by_cases hk1 : k = 1
      · subst hk1
        rw [show ((1 : ℕ) : ℤ) - 2 = -1 by ring, fieldTInt_neg_one, fieldTInt_nat,
          semifieldT_one_eval, hadd, Finset.Ico_self, Finset.prod_empty, mul_one, mul_zero,
          add_zero]
        simp [U, X]
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
        subst hm
        have hk2 : ((m + 2 : ℕ) : ℤ) - 2 = (m : ℕ) := by push_cast; ring
        rw [fieldTInt_nat, hk2, fieldTInt_nat]
        have hev := congrArg ψ (semifieldT_add_two_neg_one_eval u x m)
        rw [hadd, map_mul, map_mul, map_mul, hadd, map_prod] at hev
        exact hev
    obtain ⟨_, hyn_imp⟩ := hclaim3 n (by omega)
    have hyn := hyn_imp hn2
    have hw_img_np1 := (hclaim3 n (by omega)).1 (n + 1) (by omega) le_rfl
    obtain ⟨wnp1', hwnp1'⟩ := hw_img_np1
    have hwnp1_ne : w (n + 1) ≠ 0 := by
      have heq : w ((n + 1 : ℕ) : ℤ) = ψ wnp1' := hwnp1'
      push_cast at heq
      rw [heq]
      exact hom_field_ne_zero ψ wnp1'
    have hwnm1 : X 0 * X 1 * w (n - 1) =
        X 1 * ((X 0 - Y 0) * fieldTInt ψ u x (n - 1) (-1) +
          Y 0 * (U 0 + X 0) * ∏ i ∈ Finset.Ico 1 (n - 1), U i) := by
      have hc4 := hclaim4 (n - 1) (by omega)
      have hnm1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      rw [hnm1] at hc4
      dsimp only [w]
      linear_combination X 1 * Y 0 * hc4
    have hXnwnm1 : X n * w (n - 1) =
        (X 0 - Y 0) * fieldTInt ψ u x (n - 1) (-1) +
          Y 0 * (U 0 + X 0) * ∏ i ∈ Finset.Ico 1 (n - 1), U i := by
      have hXn0 : X n = X 0 := by
        simp only [X]
        rw [← zero_add (n : ℤ), periodicEntry_add_nat]
      rw [hXn0]
      apply mul_left_cancel₀ (hX_ne 1)
      calc X 1 * (X 0 * w (n - 1)) = X 0 * X 1 * w (n - 1) := by ring
        _ = X 1 * ((X 0 - Y 0) * fieldTInt ψ u x (n - 1) (-1) +
              Y 0 * (U 0 + X 0) * ∏ i ∈ Finset.Ico 1 (n - 1), U i) := hwnm1
    have hprod_U : U (n - 1) * U n * ∏ i ∈ Finset.Ico 1 (n - 1), U i =
        ∏ i ∈ Finset.Ico 1 (n + 1), U i := by
      have h1 : ∏ i ∈ Finset.Ico 1 n, U i =
          (∏ i ∈ Finset.Ico 1 (n - 1), U i) * U (n - 1) := by
        have hlt : 1 ≤ n - 1 := by omega
        have heq : Finset.Ico 1 n = Finset.Ico 1 ((n - 1) + 1) := by congr 1; omega
        rw [heq, Finset.prod_Ico_succ_top hlt]
        congr 1
        have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
        rw [hcast]
      have h2 : ∏ i ∈ Finset.Ico 1 (n + 1), U i =
          (∏ i ∈ Finset.Ico 1 n, U i) * U n := by
        rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ n)]
      rw [h2, h1]
      ring
    have hnum : U (n - 1) * U n * X n * w (n - 1) =
        U (n - 1) * U 0 * (X 0 - Y 0) * fieldTInt ψ u x (n - 1) (-1) +
          Y 0 * (U 0 + X 0) * ∏ i ∈ Finset.Ico 1 (n + 1), U i := by
      have hUn0 : U n = U 0 := by
        simp only [U]
        rw [← zero_add (n : ℤ), periodicEntry_add_nat]
      rw [mul_assoc (U (n - 1) * U n), hXnwnm1, mul_add]
      congr 1
      · rw [hUn0]
        ring
      · rw [← hprod_U]
        ring
    have hden : w (n + 1) =
        (U 0 + X 0) * (∏ i ∈ Finset.Ico 1 (n + 1), U i) +
          X 1 * (X 0 - Y 0) * fieldTInt ψ u x (n - 1) 1 := by
      have hc4 := hclaim4 (n + 1) (by omega)
      push_cast at hc4
      rw [show (n : ℤ) + 1 - 2 = (n : ℤ) - 1 by ring] at hc4
      dsimp only [w]
      rw [show (n : ℤ) + 1 - 2 = (n : ℤ) - 1 by ring]
      linear_combination hc4
    have hYn0 : Y n = Y 0 := by
      simp only [Y]
      rw [← zero_add (n : ℤ), periodicEntry_add_nat]
    have hyn' : Y 0 * w (n + 1) = U (n - 1) * U n * X n * w (n - 1) := by
      have h1 := hyn
      change Y n = U (n - 1) * U n * X n * w (n - 1) / w (n + 1) at h1
      rw [hYn0] at h1
      rw [h1, div_mul_cancel₀ _ hwnp1_ne]
    rw [hnum, hden] at hyn'
    have hfact : (X 0 - Y 0) *
        (U (n - 1) * U 0 * fieldTInt ψ u x (n - 1) (-1) -
          Y 0 * X 1 * fieldTInt ψ u x (n - 1) 1) = 0 := by
      linear_combination -hyn'
    have hpe0 : ∀ a : Fin n → K, periodicEntry a 0 = a 0 := by
      intro a
      have ha := periodicEntry_fin a 0
      rwa [Fin.val_zero, Nat.cast_zero] at ha
    have hy0_cases : y 0 = semifieldInvolution u x 0 ∨ y 0 = x 0 := by
      rcases mul_eq_zero.mp hfact with hxy | hinv
      · right
        apply hinj
        have hY0 : Y 0 = ψ (y 0) := congrArg ψ (hpe0 y)
        have hX0 : X 0 = ψ (x 0) := congrArg ψ (hpe0 x)
        rw [← hY0, ← hX0]
        exact (sub_eq_zero.mp hxy).symm
      · left
        apply hinj
        have hY0 : Y 0 = ψ (y 0) := congrArg ψ (hpe0 y)
        have hU0 : U 0 = ψ (u 0) := congrArg ψ (hpe0 u)
        have hUm1 : U (n - 1) = U (-1) := by
          simp only [U]
          exact congrArg ψ (periodicEntry_eq_of_mod_eq u (by simp))
        have ht0 : fieldTInt ψ u x (n - 1) (-1) = ψ (semifieldT u x (n - 1) (-1)) := by
          rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, fieldTInt_nat]
        have ht1 : fieldTInt ψ u x (n - 1) 1 = ψ (semifieldT u x (n - 1) 1) := by
          rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, fieldTInt_nat]
        have hinv' : Y 0 * (X 1 * fieldTInt ψ u x (n - 1) 1) =
            U 0 * (U (-1) * fieldTInt ψ u x (n - 1) (-1)) := by
          rw [← hUm1]
          linear_combination -hinv
        have hden_ne : X 1 * fieldTInt ψ u x (n - 1) 1 ≠ 0 := by
          rw [ht1]
          exact mul_ne_zero (hX_ne 1) (hom_field_ne_zero ψ _)
        rw [semifieldInvolution_apply, Fin.val_zero, Nat.cast_zero, zero_sub, zero_add,
          hom_field_div, map_mul, map_mul, map_mul, ← hY0, ← hU0, ← ht0, ← ht1]
        exact eq_div_of_mul_eq hden_ne hinv'
    rcases hy0_cases with h0 | h0
    · left
      exact eq_of_satisfiesStepInvariants_of_zero_eq ψ hadd hinj u x y
        (semifieldInvolution u x) hy (satisfiesStepInvariants_semifieldInvolution u x) h0
    · right
      exact eq_of_satisfiesStepInvariants_of_zero_eq ψ hadd hinj u x y x hy
        (satisfiesStepInvariants_self u x) h0

/-- **Uniqueness under step invariants over domain-embeddable semifields**:
if a coefficient semifield `K` embeds into an integral domain `L` via an additive multiplicative
homomorphism `φ : K →* L`, then the only solutions `y : Fin n → K` to
`SatisfiesStepInvariants u x y` are `y = semifieldInvolution u x` and `y = x`. -/
theorem eq_self_or_semifieldInvolution_of_satisfiesStepInvariants {n : ℕ} [NeZero n]
    {K L : Type*} [TauCeti.CoefficientSemifield K] [CommRing L] [IsDomain L]
    (φ : K →* L) (hadd : ∀ a b : K, φ (a + b) = φ a + φ b) (hinj : Function.Injective φ)
    (u x y : Fin n → K) (h : SatisfiesStepInvariants u x y) :
    y = semifieldInvolution u x ∨ y = x := by
  let ψ : K →* FractionRing L := (algebraMap L (FractionRing L)).toMonoidHom.comp φ
  have hψadd : ∀ a b : K, ψ (a + b) = ψ a + ψ b := by
    intro a b
    simp [ψ, hadd]
  have hψinj : Function.Injective ψ :=
    (IsFractionRing.injective L (FractionRing L)).comp hinj
  exact eq_self_or_semifieldInvolution_of_field ψ hψadd hψinj u x y h

/-- Specialization of `eq_self_or_semifieldInvolution_of_satisfiesStepInvariants` to `ℚ≥0ˣ`:
the only solutions `y : Fin n → ℚ≥0ˣ` to `SatisfiesStepInvariants u x y` are
`y = semifieldInvolution u x` and `y = x`. -/
theorem eq_self_or_semifieldInvolution_qplus_of_satisfiesStepInvariants {n : ℕ} [NeZero n]
    (u x y : Fin n → ℚ≥0ˣ) (h : SatisfiesStepInvariants u x y) :
    y = semifieldInvolution u x ∨ y = x := by
  let φ : ℚ≥0ˣ →* ℚ := (NNRat.castHom ℚ).toMonoidHom.comp (Units.coeHom ℚ≥0)
  have hadd : ∀ a b : ℚ≥0ˣ, φ (a + b) = φ a + φ b := by
    intro a b
    simp [φ, Units.val_add_of_subsingleton_addUnits]
  have hinj : Function.Injective φ :=
    NNRat.cast_injective.comp Units.val_injective
  exact eq_self_or_semifieldInvolution_of_satisfiesStepInvariants φ hadd hinj u x y h

private lemma qplus_mono_of_stepInvariants {n : ℕ} [NeZero n]
    (u a b : Fin n → ℚ≥0ˣ)
    (hstep : ∀ (i : Fin n) (hi : (i : ℕ) + 1 < n),
      (u i + a i) * ((u ⟨(i : ℕ) + 1, hi⟩)⁻¹ + (a ⟨(i : ℕ) + 1, hi⟩)⁻¹) =
        (u i + b i) * ((u ⟨(i : ℕ) + 1, hi⟩)⁻¹ + (b ⟨(i : ℕ) + 1, hi⟩)⁻¹))
    (h0 : (a ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ : ℚ≥0) ≤
      (b ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ : ℚ≥0)) :
    ∀ i : Fin n, (a i : ℚ≥0) ≤ (b i : ℚ≥0) := by
  have hrec : ∀ k : ℕ, ∀ hk : k < n, (a ⟨k, hk⟩ : ℚ≥0) ≤ (b ⟨k, hk⟩ : ℚ≥0) := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact h0
    | succ k ih =>
      intro hk1
      have hk : k < n := Nat.lt_of_succ_lt hk1
      have hak : (a ⟨k, hk⟩ : ℚ≥0) ≤ (b ⟨k, hk⟩ : ℚ≥0) := ih hk
      have heq := congrArg (fun z : ℚ≥0ˣ ↦ (z : ℚ≥0)) (hstep ⟨k, hk⟩ hk1)
      simp only [Units.val_mul, Units.val_add_of_subsingleton_addUnits,
        Units.val_inv_eq_inv_val] at heq
      set ui : ℚ≥0 := (u ⟨k, hk⟩ : ℚ≥0)
      set ai : ℚ≥0 := (a ⟨k, hk⟩ : ℚ≥0)
      set bi : ℚ≥0 := (b ⟨k, hk⟩ : ℚ≥0)
      set uj : ℚ≥0 := (u ⟨k + 1, hk1⟩ : ℚ≥0)
      set aj : ℚ≥0 := (a ⟨k + 1, hk1⟩ : ℚ≥0)
      set bj : ℚ≥0 := (b ⟨k + 1, hk1⟩ : ℚ≥0)
      have hui_pos : 0 < ui := Units.zero_lt _
      have haj_pos : 0 < aj := Units.zero_lt _
      have hbj_pos : 0 < bj := Units.zero_lt _
      have hua_pos : 0 < ui + ai := add_pos_of_pos_of_nonneg hui_pos (Units.zero_lt _).le
      have hle_sum : ui + ai ≤ ui + bi := add_le_add le_rfl hak
      have hinv_nonneg : 0 ≤ uj⁻¹ + bj⁻¹ :=
        add_nonneg (inv_nonneg.mpr (Units.zero_lt _).le) (inv_nonneg.mpr hbj_pos.le)
      have hmul_le : (ui + ai) * (uj⁻¹ + bj⁻¹) ≤ (ui + ai) * (uj⁻¹ + aj⁻¹) := by
        calc (ui + ai) * (uj⁻¹ + bj⁻¹)
            ≤ (ui + bi) * (uj⁻¹ + bj⁻¹) :=
              mul_le_mul_of_nonneg_right hle_sum hinv_nonneg
          _ = (ui + ai) * (uj⁻¹ + aj⁻¹) := heq.symm
      have hinv_le : uj⁻¹ + bj⁻¹ ≤ uj⁻¹ + aj⁻¹ := le_of_mul_le_mul_left hmul_le hua_pos
      have hinv_le' : bj⁻¹ ≤ aj⁻¹ := (add_le_add_iff_left uj⁻¹).mp hinv_le
      exact (inv_le_inv₀ hbj_pos haj_pos).mp hinv_le'
  intro i
  exact hrec i.1 i.2

private lemma qplus_prod_pos {ι : Type*} (s : Finset ι) (f : ι → ℚ≥0ˣ) :
    0 < ∏ j ∈ s, (f j : ℚ≥0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_pos (Units.zero_lt _) ih

private lemma qplus_prod_le_prod {ι : Type*} (s : Finset ι) (a b : ι → ℚ≥0ˣ)
    (hle : ∀ j ∈ s, (a j : ℚ≥0) ≤ (b j : ℚ≥0)) :
    (∏ j ∈ s, (a j : ℚ≥0)) ≤ ∏ j ∈ s, (b j : ℚ≥0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    exact mul_le_mul' (hle x (Finset.mem_insert_self x s))
      (ih fun j hj ↦ hle j (Finset.mem_insert_of_mem hj))

private lemma qplus_eq_of_le_of_prod_eq {n : ℕ} (a b : Fin n → ℚ≥0ˣ)
    (hle : ∀ i : Fin n, (a i : ℚ≥0) ≤ (b i : ℚ≥0))
    (hprod : (∏ i : Fin n, a i) = ∏ i : Fin n, b i) :
    a = b := by
  classical
  have hprod_val : (∏ i : Fin n, (a i : ℚ≥0)) = ∏ i : Fin n, (b i : ℚ≥0) := by
    simpa [Units.coeHom_apply, map_prod] using congrArg (fun z : ℚ≥0ˣ ↦ (z : ℚ≥0)) hprod
  funext i
  apply Units.ext
  by_contra hne
  have hlt : (a i : ℚ≥0) < (b i : ℚ≥0) := lt_of_le_of_ne (hle i) hne
  have hrest_le : (∏ j ∈ Finset.univ.erase i, (a j : ℚ≥0)) ≤
      ∏ j ∈ Finset.univ.erase i, (b j : ℚ≥0) :=
    qplus_prod_le_prod (Finset.univ.erase i) a b fun j _ ↦ hle j
  have hrest_pos : 0 < ∏ j ∈ Finset.univ.erase i, (a j : ℚ≥0) :=
    qplus_prod_pos (Finset.univ.erase i) a
  have hsplit_a : (∏ j : Fin n, (a j : ℚ≥0)) =
      (a i : ℚ≥0) * ∏ j ∈ Finset.univ.erase i, (a j : ℚ≥0) :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ (a j : ℚ≥0)) (Finset.mem_univ i)).symm
  have hsplit_b : (∏ j : Fin n, (b j : ℚ≥0)) =
      (b i : ℚ≥0) * ∏ j ∈ Finset.univ.erase i, (b j : ℚ≥0) :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ (b j : ℚ≥0)) (Finset.mem_univ i)).symm
  have hlt_prod : (∏ j : Fin n, (a j : ℚ≥0)) < ∏ j : Fin n, (b j : ℚ≥0) := by
    rw [hsplit_a, hsplit_b]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt hrest_pos)
      (mul_le_mul_of_nonneg_left hrest_le (Units.zero_lt _).le)
  exact hlt_prod.ne hprod_val

/-- **Uniqueness under step and product invariants over `ℚ≥0ˣ`**:
if `u x y : Fin n → ℚ≥0ˣ` satisfy the non-cyclic adjacent step invariants
`SatisfiesStepInvariantsNat` and the product invariant `SatisfiesProdInvariant`, then
`y = semifieldInvolution u x`. -/
theorem eq_semifieldInvolution_qplus_of_stepInvariants_and_prod {n : ℕ} [NeZero n]
    (u x y : Fin n → ℚ≥0ˣ)
    (hstep : SatisfiesStepInvariantsNat u x y)
    (hprod : SatisfiesProdInvariant u x y) :
    y = semifieldInvolution u x := by
  let z := semifieldInvolution u x
  have hzstep : SatisfiesStepInvariantsNat u x z :=
    (satisfiesStepInvariants_semifieldInvolution u x).toNat
  have hzprod : SatisfiesProdInvariant u x z :=
    satisfiesProdInvariant_semifieldInvolution u x
  have hstep_zy : ∀ (i : Fin n) (hi : (i : ℕ) + 1 < n),
      (u i + z i) * ((u ⟨(i : ℕ) + 1, hi⟩)⁻¹ + (z ⟨(i : ℕ) + 1, hi⟩)⁻¹) =
        (u i + y i) * ((u ⟨(i : ℕ) + 1, hi⟩)⁻¹ + (y ⟨(i : ℕ) + 1, hi⟩)⁻¹) :=
    fun i hi ↦ (hzstep i hi).symm.trans (hstep i hi)
  have hstep_yz : ∀ (i : Fin n) (hi : (i : ℕ) + 1 < n),
      (u i + y i) * ((u ⟨(i : ℕ) + 1, hi⟩)⁻¹ + (y ⟨(i : ℕ) + 1, hi⟩)⁻¹) =
        (u i + z i) * ((u ⟨(i : ℕ) + 1, hi⟩)⁻¹ + (z ⟨(i : ℕ) + 1, hi⟩)⁻¹) :=
    fun i hi ↦ (hstep_zy i hi).symm
  have hprod_zy : (∏ i : Fin n, z i) = ∏ i : Fin n, y i := by
    have h1 : (∏ i : Fin n, z i) * (∏ i : Fin n, x i) =
        (∏ i : Fin n, y i) * (∏ i : Fin n, x i) :=
      hzprod.trans hprod.symm
    exact mul_right_cancel h1
  let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  rcases le_total (z i0 : ℚ≥0) (y i0 : ℚ≥0) with hzy | hyz
  · have hle := qplus_mono_of_stepInvariants u z y hstep_zy hzy
    exact (qplus_eq_of_le_of_prod_eq z y hle hprod_zy).symm
  · have hle := qplus_mono_of_stepInvariants u y z hstep_yz hyz
    exact qplus_eq_of_le_of_prod_eq y z hle hprod_zy.symm

end DomainUniqueness

section TupleOps

/-- Entrywise product of two `n`-tuples `a b : Fin n → K`. -/
def tupleMul {n : ℕ} {K : Type*} [Mul K] (a b : Fin n → K) : Fin n → K :=
  fun i ↦ a i * b i

/-- Definitional unfolding of `tupleMul`. -/
theorem tupleMul_def {n : ℕ} {K : Type*} [Mul K] (a b : Fin n → K) :
    tupleMul a b = fun i ↦ a i * b i :=
  rfl

/-- Entrywise evaluation of `tupleMul`. -/
theorem tupleMul_apply {n : ℕ} {K : Type*} [Mul K] (a b : Fin n → K) (i : Fin n) :
    tupleMul a b i = a i * b i :=
  rfl

/-- Identification of `tupleMul` with pointwise multiplication on `Fin n → K`. -/
@[simp]
theorem tupleMul_eq_mul {n : ℕ} {K : Type*} [Mul K] (a b : Fin n → K) :
    tupleMul a b = a * b :=
  rfl

/-- Entrywise quotient of two `n`-tuples `a b : Fin n → K`. -/
def tupleDiv {n : ℕ} {K : Type*} [Div K] (a b : Fin n → K) : Fin n → K :=
  fun i ↦ a i / b i

/-- Definitional unfolding of `tupleDiv`. -/
theorem tupleDiv_def {n : ℕ} {K : Type*} [Div K] (a b : Fin n → K) :
    tupleDiv a b = fun i ↦ a i / b i :=
  rfl

/-- Entrywise evaluation of `tupleDiv`. -/
theorem tupleDiv_apply {n : ℕ} {K : Type*} [Div K] (a b : Fin n → K) (i : Fin n) :
    tupleDiv a b i = a i / b i :=
  rfl

/-- Identification of `tupleDiv` with pointwise division on `Fin n → K`. -/
@[simp]
theorem tupleDiv_eq_div {n : ℕ} {K : Type*} [Div K] (a b : Fin n → K) :
    tupleDiv a b = a / b :=
  rfl

end TupleOps

section BirationalRMatrix

variable {n : ℕ} [NeZero n] {K : Type*} [TauCeti.CoefficientSemifield K]

/-- Auxiliary polynomial/tropical sum `κ_i(a, b)` in the birational R-matrix:
`∑_{k=0}^{n-1} (∏_{p=0}^{k-1} b_{i+1+p}) (∏_{p=k}^{n-2} a_{i+1+p})`. -/
def birationalRMatrixKappa (a b : Fin n → K) (i : ℤ) : K :=
  sumUpTo (fun k ↦
    (∏ p ∈ Finset.range k, periodicEntry b (i + 1 + p)) *
      (∏ p ∈ Finset.Ico k (n - 1), periodicEntry a (i + 1 + p))) (n - 1)

/-- Definitional unfolding of `birationalRMatrixKappa`. -/
theorem birationalRMatrixKappa_def (a b : Fin n → K) (i : ℤ) :
    birationalRMatrixKappa a b i =
      sumUpTo (fun k ↦
        (∏ p ∈ Finset.range k, periodicEntry b (i + 1 + p)) *
          (∏ p ∈ Finset.Ico k (n - 1), periodicEntry a (i + 1 + p))) (n - 1) :=
  rfl

/-- Identification of `birationalRMatrixKappa a b i` with `semifieldT a b (n - 1) i`. -/
theorem birationalRMatrixKappa_eq_semifieldT (a b : Fin n → K) (i : ℤ) :
    birationalRMatrixKappa a b i = semifieldT a b (n - 1) i :=
  rfl

/-- Periodicity of `birationalRMatrixKappa a b i` modulo `n` in `i`. -/
theorem birationalRMatrixKappa_mod (a b : Fin n → K) {i j : ℤ} (h : i % n = j % n) :
    birationalRMatrixKappa a b i = birationalRMatrixKappa a b j :=
  semifieldT_mod a b (n - 1) h

/-- Shifting `i` by `n` leaves `birationalRMatrixKappa a b i` invariant. -/
@[simp, grind =]
theorem birationalRMatrixKappa_add_nat (a b : Fin n → K) (i : ℤ) :
    birationalRMatrixKappa a b (i + n) = birationalRMatrixKappa a b i :=
  semifieldT_add_nat a b (n - 1) i

/-- The birational R-matrix `η : K^n × K^n → K^n × K^n`, sending `(a, b)` to `(a', b')` with
`a'_i = a_{i-1} κ_{i-1}(a, b) / κ_i(a, b)` and `b'_i = b_{i+1} κ_{i+1}(a, b) / κ_i(a, b)`. -/
def birationalRMatrix (a b : Fin n → K) : (Fin n → K) × (Fin n → K) :=
  (fun i : Fin n ↦
    periodicEntry a ((i : ℕ) - 1) * birationalRMatrixKappa a b ((i : ℕ) - 1) /
      birationalRMatrixKappa a b (i : ℕ),
   fun i : Fin n ↦
    periodicEntry b ((i : ℕ) + 1) * birationalRMatrixKappa a b ((i : ℕ) + 1) /
      birationalRMatrixKappa a b (i : ℕ))

/-- Definitional unfolding of `birationalRMatrix`. -/
theorem birationalRMatrix_def (a b : Fin n → K) :
    birationalRMatrix a b =
      (fun i : Fin n ↦
        periodicEntry a ((i : ℕ) - 1) * birationalRMatrixKappa a b ((i : ℕ) - 1) /
          birationalRMatrixKappa a b (i : ℕ),
       fun i : Fin n ↦
        periodicEntry b ((i : ℕ) + 1) * birationalRMatrixKappa a b ((i : ℕ) + 1) /
          birationalRMatrixKappa a b (i : ℕ)) :=
  rfl

/-- Component evaluation of the first output tuple of `birationalRMatrix`. -/
@[simp, grind =]
theorem birationalRMatrix_fst_apply (a b : Fin n → K) (i : Fin n) :
    (birationalRMatrix a b).1 i =
      periodicEntry a ((i : ℕ) - 1) * birationalRMatrixKappa a b ((i : ℕ) - 1) /
        birationalRMatrixKappa a b (i : ℕ) :=
  rfl

/-- Component evaluation of the second output tuple of `birationalRMatrix`. -/
@[simp, grind =]
theorem birationalRMatrix_snd_apply (a b : Fin n → K) (i : Fin n) :
    (birationalRMatrix a b).2 i =
      periodicEntry b ((i : ℕ) + 1) * birationalRMatrixKappa a b ((i : ℕ) + 1) /
        birationalRMatrixKappa a b (i : ℕ) :=
  rfl

/-- **Birational R-matrix formula for `f_u`**: if `(a', b') = η(u, x)`, then
`semifieldInvolution u x = tupleMul u (tupleDiv a' b')`. -/
theorem semifieldInvolution_eq_birationalRMatrix (u x : Fin n → K) :
    semifieldInvolution u x =
      tupleMul u (tupleDiv (birationalRMatrix u x).1 (birationalRMatrix u x).2) := by
  ext i
  rw [semifieldInvolution_apply, tupleMul_apply, tupleDiv_apply,
    birationalRMatrix_fst_apply, birationalRMatrix_snd_apply,
    birationalRMatrixKappa_eq_semifieldT, birationalRMatrixKappa_eq_semifieldT,
    birationalRMatrixKappa_eq_semifieldT]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div]
  abel

/-- Pointwise-operator form of `semifieldInvolution_eq_birationalRMatrix`:
`semifieldInvolution u x = u * ((birationalRMatrix u x).1 / (birationalRMatrix u x).2)`. -/
theorem semifieldInvolution_eq_mul_birationalRMatrix_div (u x : Fin n → K) :
    semifieldInvolution u x =
      u * ((birationalRMatrix u x).1 / (birationalRMatrix u x).2) := by
  simpa using semifieldInvolution_eq_birationalRMatrix u x

private lemma periodicEntry_mul_eq (a b : Fin n → K) (j : ℤ) :
    periodicEntry (a * b) j = periodicEntry a j * periodicEntry b j := by
  obtain ⟨ha, _⟩ := periodicEntry_mod_fin a j
  obtain ⟨hb, _⟩ := periodicEntry_mod_fin b j
  obtain ⟨hab, _⟩ := periodicEntry_mod_fin (a * b) j
  rw [hab, ha, hb, Pi.mul_apply]

private lemma periodicEntry_mul_prod_range_pred_eq_prod (g : Fin n → K) (j : ℤ) :
    periodicEntry g j * (∏ p ∈ Finset.range (n - 1), periodicEntry g (j + 1 + p)) =
      ∏ q : Fin n, g q := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [← prod_periodicEntry_eq g (j - 1)]
  have hrange : Finset.range n = Finset.range ((n - 1) + 1) := congrArg Finset.range (by omega)
  rw [hrange, Finset.prod_range_succ']
  have h0 : j - 1 + 1 + ((0 : ℕ) : ℤ) = j := by ring
  have hrest : (∏ p ∈ Finset.range (n - 1), periodicEntry g (j - 1 + 1 + (p + 1 : ℕ))) =
      ∏ p ∈ Finset.range (n - 1), periodicEntry g (j + 1 + p) := by
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    push_cast
    ring_nf
  rw [h0, hrest, mul_comm]

private lemma birationalRMatrixKappa_gauge (g a b : Fin n → K) (i : ℤ) :
    birationalRMatrixKappa (g * a) (g * b) i =
      (∏ p ∈ Finset.range (n - 1), periodicEntry g (i + 1 + p)) *
        birationalRMatrixKappa a b i := by
  rw [birationalRMatrixKappa_def, birationalRMatrixKappa_def, mul_sumUpTo]
  refine sumUpTo_congr fun k hk ↦ ?_
  have hb : (∏ p ∈ Finset.range k, periodicEntry (g * b) (i + 1 + p)) =
      (∏ p ∈ Finset.range k, periodicEntry g (i + 1 + p)) *
        (∏ p ∈ Finset.range k, periodicEntry b (i + 1 + p)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ ↦ periodicEntry_mul_eq g b _
  have ha : (∏ p ∈ Finset.Ico k (n - 1), periodicEntry (g * a) (i + 1 + p)) =
      (∏ p ∈ Finset.Ico k (n - 1), periodicEntry g (i + 1 + p)) *
        (∏ p ∈ Finset.Ico k (n - 1), periodicEntry a (i + 1 + p)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ ↦ periodicEntry_mul_eq g a _
  have hg : (∏ p ∈ Finset.range k, periodicEntry g (i + 1 + p)) *
        (∏ p ∈ Finset.Ico k (n - 1), periodicEntry g (i + 1 + p)) =
      ∏ p ∈ Finset.range (n - 1), periodicEntry g (i + 1 + p) := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
    exact Finset.prod_Ico_consecutive (fun p ↦ periodicEntry g (i + 1 + p)) (Nat.zero_le k) hk
  rw [hb, ha]
  calc (∏ p ∈ Finset.range k, periodicEntry g (i + 1 + p)) *
          (∏ p ∈ Finset.range k, periodicEntry b (i + 1 + p)) *
          ((∏ p ∈ Finset.Ico k (n - 1), periodicEntry g (i + 1 + p)) *
            (∏ p ∈ Finset.Ico k (n - 1), periodicEntry a (i + 1 + p)))
      = ((∏ p ∈ Finset.range k, periodicEntry g (i + 1 + p)) *
            (∏ p ∈ Finset.Ico k (n - 1), periodicEntry g (i + 1 + p))) *
          ((∏ p ∈ Finset.range k, periodicEntry b (i + 1 + p)) *
            (∏ p ∈ Finset.Ico k (n - 1), periodicEntry a (i + 1 + p))) := by
        apply Additive.ofMul.injective
        simp only [ofMul_mul]
        abel
    _ = (∏ p ∈ Finset.range (n - 1), periodicEntry g (i + 1 + p)) *
          ((∏ p ∈ Finset.range k, periodicEntry b (i + 1 + p)) *
            (∏ p ∈ Finset.Ico k (n - 1), periodicEntry a (i + 1 + p))) := by
        rw [hg]

/-- **Gauge equivariance of the birational R-matrix**:
`birationalRMatrix (g * a) (g * b) =`
`(g * (birationalRMatrix a b).1, g * (birationalRMatrix a b).2)`. -/
theorem birationalRMatrix_gauge (g a b : Fin n → K) :
    birationalRMatrix (g * a) (g * b) =
      (g * (birationalRMatrix a b).1, g * (birationalRMatrix a b).2) := by
  ext i
  · dsimp only
    rw [birationalRMatrix_fst_apply, Pi.mul_apply, birationalRMatrix_fst_apply,
      periodicEntry_mul_eq, birationalRMatrixKappa_gauge, birationalRMatrixKappa_gauge]
    have hnum : periodicEntry g ((i : ℕ) - 1) *
        (∏ p ∈ Finset.range (n - 1), periodicEntry g ((i : ℕ) - 1 + 1 + p)) =
        ∏ q : Fin n, g q :=
      periodicEntry_mul_prod_range_pred_eq_prod g ((i : ℕ) - 1)
    have hden : g i * (∏ p ∈ Finset.range (n - 1), periodicEntry g ((i : ℕ) + 1 + p)) =
        ∏ q : Fin n, g q := by
      have hi := periodicEntry_mul_prod_range_pred_eq_prod g (i : ℕ)
      rwa [periodicEntry_fin] at hi
    set Gm1 := ∏ p ∈ Finset.range (n - 1), periodicEntry g ((i : ℕ) - 1 + 1 + p)
    set G0 := ∏ p ∈ Finset.range (n - 1), periodicEntry g ((i : ℕ) + 1 + p)
    have hG : periodicEntry g ((i : ℕ) - 1) * Gm1 = g i * G0 := hnum.trans hden.symm
    calc (periodicEntry g ((i : ℕ) - 1) * periodicEntry a ((i : ℕ) - 1)) *
            (Gm1 * birationalRMatrixKappa a b ((i : ℕ) - 1)) /
            (G0 * birationalRMatrixKappa a b (i : ℕ))
        = (periodicEntry g ((i : ℕ) - 1) * Gm1) *
            (periodicEntry a ((i : ℕ) - 1) * birationalRMatrixKappa a b ((i : ℕ) - 1)) /
            (G0 * birationalRMatrixKappa a b (i : ℕ)) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_div]
          abel
      _ = (g i * G0) *
            (periodicEntry a ((i : ℕ) - 1) * birationalRMatrixKappa a b ((i : ℕ) - 1)) /
            (G0 * birationalRMatrixKappa a b (i : ℕ)) := by rw [hG]
      _ = g i * (periodicEntry a ((i : ℕ) - 1) * birationalRMatrixKappa a b ((i : ℕ) - 1) /
            birationalRMatrixKappa a b (i : ℕ)) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_div]
          abel
  · dsimp only
    rw [birationalRMatrix_snd_apply, Pi.mul_apply, birationalRMatrix_snd_apply,
      periodicEntry_mul_eq, birationalRMatrixKappa_gauge, birationalRMatrixKappa_gauge]
    have hnum : periodicEntry g ((i : ℕ) + 1) *
        (∏ p ∈ Finset.range (n - 1), periodicEntry g ((i : ℕ) + 1 + 1 + p)) =
        ∏ q : Fin n, g q :=
      periodicEntry_mul_prod_range_pred_eq_prod g ((i : ℕ) + 1)
    have hden : g i * (∏ p ∈ Finset.range (n - 1), periodicEntry g ((i : ℕ) + 1 + p)) =
        ∏ q : Fin n, g q := by
      have hi := periodicEntry_mul_prod_range_pred_eq_prod g (i : ℕ)
      rwa [periodicEntry_fin] at hi
    set Gp1 := ∏ p ∈ Finset.range (n - 1), periodicEntry g ((i : ℕ) + 1 + 1 + p)
    set G0 := ∏ p ∈ Finset.range (n - 1), periodicEntry g ((i : ℕ) + 1 + p)
    have hG : periodicEntry g ((i : ℕ) + 1) * Gp1 = g i * G0 := hnum.trans hden.symm
    calc (periodicEntry g ((i : ℕ) + 1) * periodicEntry b ((i : ℕ) + 1)) *
            (Gp1 * birationalRMatrixKappa a b ((i : ℕ) + 1)) /
            (G0 * birationalRMatrixKappa a b (i : ℕ))
        = (periodicEntry g ((i : ℕ) + 1) * Gp1) *
            (periodicEntry b ((i : ℕ) + 1) * birationalRMatrixKappa a b ((i : ℕ) + 1)) /
            (G0 * birationalRMatrixKappa a b (i : ℕ)) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_div]
          abel
      _ = (g i * G0) *
            (periodicEntry b ((i : ℕ) + 1) * birationalRMatrixKappa a b ((i : ℕ) + 1)) /
            (G0 * birationalRMatrixKappa a b (i : ℕ)) := by rw [hG]
      _ = g i * (periodicEntry b ((i : ℕ) + 1) * birationalRMatrixKappa a b ((i : ℕ) + 1) /
            birationalRMatrixKappa a b (i : ℕ)) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_div]
          abel

/-- **Gauge equivariance of `f_u`**:
`semifieldInvolution (g * u) (g * x) = g * semifieldInvolution u x`. -/
theorem semifieldInvolution_gauge (g u x : Fin n → K) :
    semifieldInvolution (g * u) (g * x) = g * semifieldInvolution u x := by
  rw [semifieldInvolution_eq_mul_birationalRMatrix_div, birationalRMatrix_gauge,
    semifieldInvolution_eq_mul_birationalRMatrix_div]
  ext i
  simp only [Pi.mul_apply, Pi.div_apply]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div]
  abel

end BirationalRMatrix

section ConcreteWitnesses

/-- Non-vacuity witness on `ℚ≥0ˣ` for `n = 3` demonstrating `birationalRMatrix`, the R-matrix
formula for `semifieldInvolution`, uniqueness under step and product invariants, and nontrivial
gauge equivariance. -/
theorem exists_qplus_birationalRMatrix_gauge_nontrivial :
    ∃ g u x : Fin 3 → ℚ≥0ˣ,
      birationalRMatrix u x ≠ (u, x) ∧
      semifieldInvolution u x =
        tupleMul u (tupleDiv (birationalRMatrix u x).1 (birationalRMatrix u x).2) ∧
      semifieldInvolution (g * u) (g * x) = g * semifieldInvolution u x ∧
      birationalRMatrix (g * u) (g * x) =
        (g * (birationalRMatrix u x).1, g * (birationalRMatrix u x).2) ∧
      semifieldInvolution (g * u) (g * x) ≠ semifieldInvolution u x ∧
      (∀ y : Fin 3 → ℚ≥0ˣ, SatisfiesStepInvariantsNat u x y → SatisfiesProdInvariant u x y →
        y = semifieldInvolution u x) := by
  let g : Fin 3 → ℚ≥0ˣ :=
    ![Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num), Units.mk0 5 (by norm_num)]
  let u : Fin 3 → ℚ≥0ˣ :=
    ![Units.mk0 1 one_ne_zero, Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num)]
  let x : Fin 3 → ℚ≥0ˣ :=
    ![Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num), Units.mk0 4 (by norm_num)]
  refine ⟨g, u, x, ?_, semifieldInvolution_eq_birationalRMatrix u x,
    semifieldInvolution_gauge g u x, birationalRMatrix_gauge g u x, ?_,
    fun y hstep hprod ↦ eq_semifieldInvolution_qplus_of_stepInvariants_and_prod u x y hstep hprod⟩
  · intro h
    have h0 := congrArg (fun p : (Fin 3 → ℚ≥0ˣ) × (Fin 3 → ℚ≥0ˣ) ↦ (p.1 0 : ℚ≥0)) h
    dsimp only at h0
    rw [birationalRMatrix_fst_apply] at h0
    have hpe : ∀ (a : Fin 3 → ℚ≥0ˣ),
        periodicEntry a (-1) = a 2 ∧ periodicEntry a 0 = a 0 ∧
        periodicEntry a 1 = a 1 ∧ periodicEntry a 2 = a 2 := by
      intro a
      refine ⟨?_, periodicEntry_fin a 0, periodicEntry_fin a 1, periodicEntry_fin a 2⟩
      rw [← periodicEntry_fin a 2]
      exact periodicEntry_eq_of_mod_eq a rfl
    obtain ⟨hum1, hu0, hu1, hu2⟩ := hpe u
    obtain ⟨_, hx0, hx1, hx2⟩ := hpe x
    have hk_m1 : birationalRMatrixKappa u x (-1) = u 0 * u 1 + x 0 * u 1 + x 0 * x 1 := by
      rw [birationalRMatrixKappa_def]
      change sumUpTo _ 2 = _
      rw [sumUpTo_succ, sumUpTo_succ, sumUpTo_zero]
      simp [show Finset.Ico 0 2 = {0, 1} from rfl,
        show Finset.Ico 1 2 = {1} from rfl, show Finset.range 2 = {0, 1} from rfl,
        Finset.prod_insert, hu0, hu1, hx0, hx1]
    have hk_0 : birationalRMatrixKappa u x 0 = u 1 * u 2 + x 1 * u 2 + x 1 * x 2 := by
      rw [birationalRMatrixKappa_def]
      change sumUpTo _ 2 = _
      rw [sumUpTo_succ, sumUpTo_succ, sumUpTo_zero]
      simp [show Finset.Ico 0 2 = {0, 1} from rfl,
        show Finset.Ico 1 2 = {1} from rfl, show Finset.range 2 = {0, 1} from rfl,
        Finset.prod_insert, hu1, hu2, hx1, hx2]
    rw [Fin.val_zero, Nat.cast_zero, zero_sub, hum1, hk_m1, hk_0] at h0
    simp [u, x] at h0
    norm_num at h0
  · intro h
    have h0 := congrArg (fun f : Fin 3 → ℚ≥0ˣ ↦ (f 0 : ℚ≥0)) h
    rw [semifieldInvolution_gauge, Pi.mul_apply, Units.val_mul] at h0
    have hne : ((g 0 : ℚ≥0ˣ) : ℚ≥0) ≠ 1 := by simp [g]
    have hmul : ((g 0 : ℚ≥0ˣ) : ℚ≥0) * ((semifieldInvolution u x 0 : ℚ≥0ˣ) : ℚ≥0) =
        1 * ((semifieldInvolution u x 0 : ℚ≥0ˣ) : ℚ≥0) := by
      simpa using h0
    exact hne (mul_right_cancel₀ (Units.zero_lt _).ne' hmul)

end ConcreteWitnesses

end Papers.arxiv_2008_06128.BirationalInvolution
