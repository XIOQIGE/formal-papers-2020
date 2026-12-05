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

public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Core Definitions, Ratio Sets, and Polynomial Bridge (`arXiv:2011.05415`)

Foundational definitions and algebraic bridges for Piotr Miska, *A note on $p$-adic denseness of
quotients of values of quadratic forms* (`arXiv:2011.05415`).

This module develops three components:

1. **Ratio sets (`ratioSet`)**: for a subset $A$ of a type equipped with division and zero,
   $R(A) = \{a / b : a, b \in A,\; b \neq 0\}$, together with monotonicity, behavior under
   division-ring homomorphisms, inversion and scaling closure, and compatibility between integer,
   rational, and $p$-adic casts.
2. **Characteristic-free coordinate base change (`mapFinRingHom`)**: explicit coordinate expansion
   of any quadratic form on `Fin n → R` in the standard basis and base change along an arbitrary
   ring homomorphism `φ : R →+* S` without assuming `2` is invertible, bridges to
   `QuadraticForm.toMatrix'` and `QuadraticMap.Nondegenerate` over fields, `ℤ`, `ℚ`, and `ℚ_[p]`,
   and the binary discriminant `binaryDiscr` ($b^2 - 4ac$).
3. **Homogeneous degree-`2` polynomial equivalence (`quadraticFormEquivHomogeneousMvPolynomial`)**:
   the `R`-linear isomorphism between `QuadraticForm R (Fin n → R)` and
   `MvPolynomial.homogeneousSubmodule (Fin n) R 2` valid over every commutative ring `R`
   (including `ℤ`), commuting with evaluation and ring homomorphisms.

## Main declarations

* `ratioSet`, `ratioSet_def`, `mem_ratioSet`, `div_mem_ratioSet`: quotient set
  $R(A) = \{a / b : a, b \in A,\; b \neq 0\}$ and membership API.
* `ratioSet_empty`, `ratioSet_singleton_zero`, `ratioSet_mono`, `ratioSet_image`,
  `zero_mem_ratioSet_iff`, `one_mem_ratioSet_of_ne_zero`, `subset_ratioSet_of_one_mem`,
  `inv_mem_ratioSet`, `mul_mem_ratioSet_of_forall_mul`, `mul_right_mem_ratioSet_of_forall_mul`,
  `mul_mem_ratioSet_of_mul_mem`, `ratioSet_image_intCast_padic`: algebraic and cast properties
  of ratio sets.
* `fin_apply_eq_sum`, `mapFinRingHom`, `mapFinRingHom_def`, `mapFinRingHom_apply`,
  `mapFinRingHom_comp_map`, `mapFinRingHom_pi_single`, `polar_mapFinRingHom_pi_single`,
  `polar_mapFinRingHom_comp`, `mapFinRingHom_id`, `mapFinRingHom_comp`: coordinate expansion and
  characteristic-free base change of quadratic forms on `Fin n → R`.
* `toMatrix'_mapFinRingHom`, `det_toMatrix'_mapFinRingHom`,
  `nondegenerate_iff_det_toMatrix'_ne_zero`, `nondegenerate_mapFinRingHom_iff`,
  `nondegenerate_int_iff_nondegenerate_rat`, `nondegenerate_int_iff_nondegenerate_padic`: Gram
  matrix base change and nondegeneracy equivalences across fields, `ℤ`, `ℚ`, and `ℚ_[p]`.
* `binaryDiscr`, `binaryDiscr_def`, `binaryDiscr_mapFinRingHom`, `fin_two_apply_eq`,
  `fin_two_coeffs_unique`, `nondegenerate_fin_two_iff_binaryDiscr_ne_zero`: discriminant
  $b^2 - 4ac$, coordinate uniqueness, and nondegeneracy criterion for binary quadratic forms.
* `toMvPolynomial`, `toMvPolynomial_def`, `mvPolyToQuadraticForm`, `mvPolyToQuadraticForm_def`,
  `toMvPolynomial_mvPolyToQuadraticForm`, `mvPolyToQuadraticForm_toMvPolynomial`,
  `quadraticFormEquivHomogeneousMvPolynomial`, `quadraticFormEquivHomogeneousMvPolynomial_def`,
  `quadraticFormEquivHomogeneousMvPolynomial_apply`,
  `quadraticFormEquivHomogeneousMvPolynomial_symm_apply`, `eval_toMvPolynomial`,
  `mvPolyToQuadraticForm_apply`, `toMvPolynomial_mapFinRingHom`,
  `mvPolyToQuadraticForm_fin_two_coeffs_unique`, `binaryDiscr_mvPolyToQuadraticForm_eq`:
  `R`-linear isomorphism between quadratic forms on `Fin n → R` and homogeneous degree-`2`
  multivariate polynomials over any commutative ring `R`.

## Source correspondence

* Section 1 (`main.tex`, lines 62–79):
  * Quotient/ratio set $R(A)$ (lines 64–65): `ratioSet` and its membership, image, scaling, and
    $p$-adic cast lemmas.
  * Quadratic forms as homogeneous degree-$2$ polynomials in $\mathcal{R}[X_1, \dots, X_n]$ and
    nonsingularity via determinant nonvanishing (line 62): `toMvPolynomial`,
    `mvPolyToQuadraticForm`, `quadraticFormEquivHomogeneousMvPolynomial`, `mapFinRingHom`,
    `nondegenerate_iff_det_toMatrix'_ne_zero`, `nondegenerate_int_iff_nondegenerate_rat`, and
    `nondegenerate_int_iff_nondegenerate_padic`.
  * Binary quadratic forms $Q = a X_1^2 + b X_1 X_2 + c X_2^2$ and discriminant $b^2 - 4ac$
    (lines 74–78, 161–165): `binaryDiscr`, `fin_two_apply_eq`, `fin_two_coeffs_unique`,
    `nondegenerate_fin_two_iff_binaryDiscr_ne_zero`,
    `mvPolyToQuadraticForm_fin_two_coeffs_unique`, and `binaryDiscr_mvPolyToQuadraticForm_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_05415

/-! ### Ratio sets -/

section RatioSetBasic

variable {K : Type*} [Div K] [Zero K]

/-- The ratio set (or quotient set) `{a / b | a ∈ A, b ∈ A, b ≠ 0}` of a subset `A : Set K`. -/
def ratioSet (A : Set K) : Set K :=
  {x | ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b}

/-- Definitional expansion of `ratioSet`. -/
theorem ratioSet_def (A : Set K) :
    ratioSet A = {x | ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b} := by
  rfl

/-- An element belongs to `ratioSet A` if and only if it equals `a / b` for some `a ∈ A` and
nonzero `b ∈ A`. -/
@[simp, grind =]
theorem mem_ratioSet {A : Set K} {x : K} :
    x ∈ ratioSet A ↔ ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b :=
  Iff.rfl

/-- If `a ∈ A` and `b ∈ A` with `b ≠ 0`, then `a / b ∈ ratioSet A`. -/
theorem div_mem_ratioSet {A : Set K} {a b : K} (ha : a ∈ A) (hb : b ∈ A) (hb0 : b ≠ 0) :
    a / b ∈ ratioSet A :=
  ⟨a, ha, b, hb, hb0, rfl⟩

/-- The ratio set of the empty set is empty. -/
@[simp, grind =]
theorem ratioSet_empty : ratioSet (∅ : Set K) = ∅ := by
  ext x
  simp

/-- The ratio set of `{0}` is empty because every denominator in `{0}` vanishes. -/
@[simp, grind =]
theorem ratioSet_singleton_zero : ratioSet ({(0 : K)} : Set K) = ∅ := by
  ext x
  simp

/-- `ratioSet` is monotone with respect to set inclusion. -/
@[gcongr]
theorem ratioSet_mono {A B : Set K} (h : A ⊆ B) : ratioSet A ⊆ ratioSet B := by
  rintro x ⟨a, ha, b, hb, hb0, rfl⟩
  exact ⟨a, h ha, b, h hb, hb0, rfl⟩

end RatioSetBasic

section RatioSetGroupWithZero

variable {K : Type*} [GroupWithZero K]

/-- Zero belongs to `ratioSet A` over a `GroupWithZero` if and only if `0 ∈ A` and `A` contains a
nonzero element. -/
theorem zero_mem_ratioSet_iff {A : Set K} :
    (0 : K) ∈ ratioSet A ↔ (0 : K) ∈ A ∧ ∃ b ∈ A, b ≠ 0 := by
  constructor
  · rintro ⟨a, ha, b, hb, hb0, h0⟩
    have ha0 : a = 0 := (div_eq_zero_iff.mp h0.symm).resolve_right hb0
    exact ⟨ha0 ▸ ha, b, hb, hb0⟩
  · rintro ⟨h0, b, hb, hb0⟩
    exact ⟨0, h0, b, hb, hb0, (zero_div b).symm⟩

/-- If `A` contains a nonzero element `a`, then `1 ∈ ratioSet A`. -/
theorem one_mem_ratioSet_of_ne_zero {A : Set K} {a : K} (ha : a ∈ A) (ha0 : a ≠ 0) :
    (1 : K) ∈ ratioSet A :=
  ⟨a, ha, a, ha, ha0, (div_self ha0).symm⟩

/-- Over a `GroupWithZero`, if `1 ∈ A`, then `A ⊆ ratioSet A`. -/
theorem subset_ratioSet_of_one_mem {A : Set K} (h1 : (1 : K) ∈ A) :
    A ⊆ ratioSet A :=
  fun a ha ↦ ⟨a, ha, 1, h1, one_ne_zero, (div_one a).symm⟩

/-- The ratio set of any subset of a `GroupWithZero` is closed under multiplicative inversion. -/
theorem inv_mem_ratioSet {A : Set K} {x : K} (hx : x ∈ ratioSet A) :
    x⁻¹ ∈ ratioSet A := by
  rcases hx with ⟨a, ha, b, hb, hb0, rfl⟩
  by_cases ha0 : a = 0
  · rw [ha0, zero_div, inv_zero]
    exact ⟨0, ha0 ▸ ha, b, hb, hb0, (zero_div b).symm⟩
  · rw [inv_div]
    exact ⟨b, hb, a, ha, ha0, rfl⟩

/-- If left multiplication by `c` preserves `A`, then left multiplication by `c` preserves
`ratioSet A`. -/
theorem mul_mem_ratioSet_of_forall_mul {A : Set K} {c x : K}
    (hc : ∀ a ∈ A, c * a ∈ A) (hx : x ∈ ratioSet A) :
    c * x ∈ ratioSet A := by
  rcases hx with ⟨a, ha, b, hb, hb0, rfl⟩
  exact ⟨c * a, hc a ha, b, hb, hb0, (mul_div_assoc c a b).symm⟩

end RatioSetGroupWithZero

section RatioSetCommGroupWithZero

variable {K : Type*} [CommGroupWithZero K]

/-- Over a `CommGroupWithZero`, if right multiplication by `c` preserves `A`, then right
multiplication by `c` preserves `ratioSet A`. -/
theorem mul_right_mem_ratioSet_of_forall_mul {A : Set K} {c x : K}
    (hc : ∀ a ∈ A, a * c ∈ A) (hx : x ∈ ratioSet A) :
    x * c ∈ ratioSet A := by
  rw [mul_comm]
  exact mul_mem_ratioSet_of_forall_mul (fun a ha ↦ by rw [mul_comm]; exact hc a ha) hx

/-- Over a `CommGroupWithZero`, if `A` is closed under multiplication, then `ratioSet A` is closed
under multiplication. -/
theorem mul_mem_ratioSet_of_mul_mem {A : Set K} {x y : K}
    (hA : ∀ a ∈ A, ∀ b ∈ A, a * b ∈ A) (hx : x ∈ ratioSet A) (hy : y ∈ ratioSet A) :
    x * y ∈ ratioSet A := by
  rcases hx with ⟨a₁, ha₁, b₁, hb₁, hb₁0, rfl⟩
  rcases hy with ⟨a₂, ha₂, b₂, hb₂, hb₂0, rfl⟩
  exact ⟨a₁ * a₂, hA a₁ ha₁ a₂ ha₂, b₁ * b₂, hA b₁ hb₁ b₂ hb₂, mul_ne_zero hb₁0 hb₂0,
    div_mul_div_comm a₁ b₁ a₂ b₂⟩

end RatioSetCommGroupWithZero

section RatioSetRingHom

/-- Every ring homomorphism between division rings commutes with forming ratio sets. -/
theorem ratioSet_image {F K : Type*} [DivisionRing F] [DivisionRing K]
    (φ : F →+* K) (A : Set F) :
    ratioSet (φ '' A) = φ '' ratioSet A := by
  ext y
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hb0, rfl⟩
    have hb0' : b ≠ 0 := fun h ↦ hb0 (by simp [h])
    exact ⟨a / b, ⟨a, ha, b, hb, hb0', rfl⟩, map_div₀ φ a b⟩
  · rintro ⟨_, ⟨a, ha, b, hb, hb0, rfl⟩, rfl⟩
    exact ⟨φ a, Set.mem_image_of_mem φ ha, φ b, Set.mem_image_of_mem φ hb,
      (map_ne_zero_iff φ φ.injective).mpr hb0, map_div₀ φ a b⟩

/-- The ratio set of an integer subset cast into `ℚ_[p]` equals the `ℚ → ℚ_[p]` cast image of its
rational ratio set. -/
theorem ratioSet_image_intCast_padic (p : ℕ) [Fact p.Prime] (A : Set ℤ) :
    ratioSet ((Int.cast : ℤ → ℚ_[p]) '' A) =
      (Rat.cast : ℚ → ℚ_[p]) '' ratioSet ((Int.cast : ℤ → ℚ) '' A) := by
  have hcast : (Int.cast : ℤ → ℚ_[p]) '' A =
      (Rat.castHom ℚ_[p]) '' ((Int.cast : ℤ → ℚ) '' A) := by
    ext x
    simp
  rw [hcast, ratioSet_image]
  simp

end RatioSetRingHom

/-! ### Coordinate expansion and base change of quadratic forms on `Fin n → R` -/

section CoordinateBaseChange

private lemma sum_smul_pi_single_eq {R : Type*} [Semiring R] {n : ℕ} (x : Fin n → R) :
    ∑ i : Fin n, x i • Pi.single i (1 : R) = x := by
  ext k
  simp [Pi.single_apply]

private lemma sum_finset_apply_eq {R : Type*} [CommRing R] {n : ℕ}
    (Q : QuadraticForm R (Fin n → R)) (x : Fin n → R) (s : Finset (Fin n)) :
    Q (∑ i ∈ s, x i • Pi.single i 1) =
      ∑ i ∈ s, Q (Pi.single i 1) * x i ^ 2 +
        ∑ i ∈ s, ∑ j ∈ s with i < j,
          QuadraticMap.polar Q (Pi.single i 1) (Pi.single j 1) * (x i * x j) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert m s hlt ih =>
    have hm : m ∉ s := fun hms ↦ lt_irrefl m (hlt m hms)
    rw [Finset.sum_insert hm, QuadraticMap.map_add Q, ih, Q.map_smul, smul_eq_mul, ← sq, mul_comm,
      Finset.sum_insert hm, Finset.sum_insert hm]
    have hfilter_m : ({j ∈ insert m s | m < j} : Finset (Fin n)) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | hjs) hmj
      · exact lt_irrefl j hmj
      · exact (lt_asymm hmj (hlt j hjs)).elim
    have hpolar_sum : QuadraticMap.polar Q (x m • Pi.single m 1) (∑ i ∈ s, x i • Pi.single i 1) =
        ∑ i ∈ s, QuadraticMap.polar Q (Pi.single i 1) (Pi.single m 1) * (x i * x m) := by
      rw [← QuadraticMap.polarBilin_apply_apply, map_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_smul_left,
        QuadraticMap.polar_smul_right, QuadraticMap.polar_comm Q (Pi.single m 1) (Pi.single i 1),
        smul_eq_mul, smul_eq_mul]
      ring
    have hinner : ∑ i ∈ s, ∑ j ∈ insert m s with i < j,
          QuadraticMap.polar Q (Pi.single i 1) (Pi.single j 1) * (x i * x j) =
        (∑ i ∈ s, QuadraticMap.polar Q (Pi.single i 1) (Pi.single m 1) * (x i * x m)) +
          ∑ i ∈ s, ∑ j ∈ s with i < j,
            QuadraticMap.polar Q (Pi.single i 1) (Pi.single j 1) * (x i * x j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i < m := hlt i hi
      have hfilt_i : ({j ∈ insert m s | i < j} : Finset (Fin n)) =
          insert m ({j ∈ s | i < j} : Finset (Fin n)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_insert]
        grind
      have hm_not : m ∉ ({j ∈ s | i < j} : Finset (Fin n)) := by
        simp [hm]
      rw [hfilt_i, Finset.sum_insert hm_not]
    rw [hfilter_m, Finset.sum_empty, zero_add, hpolar_sum, hinner]
    ring

/-- Coordinate expansion of a quadratic form `Q : QuadraticForm R (Fin n → R)` in the standard
basis `Pi.single i 1`, valid over any commutative ring `R` without invertibility of `2`. -/
theorem fin_apply_eq_sum {R : Type*} [CommRing R] {n : ℕ}
    (Q : QuadraticForm R (Fin n → R)) (x : Fin n → R) :
    Q x = ∑ i : Fin n, Q (Pi.single i 1) * x i ^ 2 +
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
        QuadraticMap.polar Q (Pi.single i 1) (Pi.single j 1) * (x i * x j) := by
  conv_lhs => rw [← sum_smul_pi_single_eq x]
  rw [sum_finset_apply_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp

/-- Characteristic-free base change of `Q : QuadraticForm R (Fin n → R)` along a ring homomorphism
`φ : R →+* S`, defined via its standard-basis coordinate expansion. -/
def mapFinRingHom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (Q : QuadraticForm R (Fin n → R)) : QuadraticForm S (Fin n → S) :=
  ∑ i : Fin n, φ (Q (Pi.single i 1)) • QuadraticMap.proj i i +
    ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
      φ (QuadraticMap.polar Q (Pi.single i 1) (Pi.single j 1)) • QuadraticMap.proj i j

/-- Definitional decomposition of `mapFinRingHom` as a linear combination of coordinate-product
forms `QuadraticMap.proj`. -/
theorem mapFinRingHom_def {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (Q : QuadraticForm R (Fin n → R)) :
    mapFinRingHom φ Q =
      ∑ i : Fin n, φ (Q (Pi.single i 1)) • QuadraticMap.proj i i +
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
          φ (QuadraticMap.polar Q (Pi.single i 1) (Pi.single j 1)) • QuadraticMap.proj i j := by
  rfl

/-- Pointwise evaluation formula for `mapFinRingHom`. -/
theorem mapFinRingHom_apply {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (Q : QuadraticForm R (Fin n → R)) (x : Fin n → S) :
    mapFinRingHom φ Q x =
      ∑ i : Fin n, φ (Q (Pi.single i 1)) * x i ^ 2 +
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
          φ (QuadraticMap.polar Q (Pi.single i 1) (Pi.single j 1)) * (x i * x j) := by
  simp [mapFinRingHom_def, sq]

/-- Evaluating `mapFinRingHom φ Q` on `φ ∘ x` equals `φ (Q x)`. -/
@[simp, grind =]
theorem mapFinRingHom_comp_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (Q : QuadraticForm R (Fin n → R)) (x : Fin n → R) :
    mapFinRingHom φ Q (φ ∘ x) = φ (Q x) := by
  rw [mapFinRingHom_apply, fin_apply_eq_sum Q x]
  simp [Function.comp_apply, map_add, map_sum, map_mul, map_pow]

/-- The polar form of `mapFinRingHom φ Q` on `(φ ∘ x, φ ∘ y)` equals `φ (polar Q x y)`. -/
@[simp, grind =]
theorem polar_mapFinRingHom_comp {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (Q : QuadraticForm R (Fin n → R)) (x y : Fin n → R) :
    QuadraticMap.polar (mapFinRingHom φ Q) (φ ∘ x) (φ ∘ y) = φ (QuadraticMap.polar Q x y) := by
  have hadd : (φ ∘ x) + (φ ∘ y) = φ ∘ (x + y) := by
    ext i
    simp
  simp only [QuadraticMap.polar, hadd, mapFinRingHom_comp_map, map_sub]

private lemma ringHom_comp_pi_single_one {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    {n : ℕ} (i : Fin n) :
    φ ∘ Pi.single i (1 : R) = Pi.single i (1 : S) := by
  ext k
  by_cases h : k = i <;> simp [h]

/-- Evaluating `mapFinRingHom φ Q` on the standard basis vector `Pi.single i 1` yields
`φ (Q (Pi.single i 1))`. -/
@[simp, grind =]
theorem mapFinRingHom_pi_single {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (Q : QuadraticForm R (Fin n → R)) (i : Fin n) :
    mapFinRingHom φ Q (Pi.single i 1) = φ (Q (Pi.single i 1)) := by
  rw [← ringHom_comp_pi_single_one φ i, mapFinRingHom_comp_map]

/-- The polar form of `mapFinRingHom φ Q` on standard basis vectors `Pi.single i 1` and
`Pi.single j 1` equals `φ (polar Q (Pi.single i 1) (Pi.single j 1))`. -/
@[simp, grind =]
theorem polar_mapFinRingHom_pi_single {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (Q : QuadraticForm R (Fin n → R)) (i j : Fin n) :
    QuadraticMap.polar (mapFinRingHom φ Q) (Pi.single i 1) (Pi.single j 1) =
      φ (QuadraticMap.polar Q (Pi.single i 1) (Pi.single j 1)) := by
  rw [← ringHom_comp_pi_single_one φ i, ← ringHom_comp_pi_single_one φ j,
    polar_mapFinRingHom_comp]

/-- Base change along the identity ring homomorphism is the identity on quadratic forms. -/
@[simp]
theorem mapFinRingHom_id {R : Type*} [CommRing R] {n : ℕ} (Q : QuadraticForm R (Fin n → R)) :
    mapFinRingHom (RingHom.id R) Q = Q := by
  ext x
  exact mapFinRingHom_comp_map (RingHom.id R) Q x

/-- Coordinate base change is functorial with respect to composition of ring homomorphisms. -/
theorem mapFinRingHom_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (ψ : S →+* T) (φ : R →+* S) {n : ℕ} (Q : QuadraticForm R (Fin n → R)) :
    mapFinRingHom ψ (mapFinRingHom φ Q) = mapFinRingHom (ψ.comp φ) Q := by
  ext x
  rw [mapFinRingHom_apply, mapFinRingHom_apply]
  simp

end CoordinateBaseChange

/-! ### Gram matrices and nondegeneracy bridges -/

section MatrixAndNondegeneracy

/-- When `2` is invertible in both `R` and `S`, the matrix of `mapFinRingHom φ Q` equals the
entrywise `φ`-image of `Q.toMatrix'`. -/
theorem toMatrix'_mapFinRingHom {R S : Type*} [CommRing R] [CommRing S]
    [Invertible (2 : R)] [Invertible (2 : S)] (φ : R →+* S) {n : ℕ}
    (Q : QuadraticForm R (Fin n → R)) :
    (mapFinRingHom φ Q).toMatrix' = Q.toMatrix'.map φ := by
  have hinv2 : φ (⅟(2 : R)) = ⅟(2 : S) := by
    symm
    apply invOf_eq_right_inv
    rw [← map_ofNat φ 2, ← map_mul, mul_invOf_self, map_one]
  ext i j
  simp only [QuadraticForm.toMatrix', LinearMap.toMatrix₂'_apply, Matrix.map_apply,
    QuadraticMap.coe_associatedHom, QuadraticMap.associated_apply, Module.End.smul_def,
    QuadraticMap.half_moduleEnd_apply_eq_half_smul, smul_eq_mul]
  change ⅟(2 : S) * QuadraticMap.polar (mapFinRingHom φ Q) (Pi.single i 1) (Pi.single j 1) =
    φ (⅟(2 : R) * QuadraticMap.polar Q (Pi.single i 1) (Pi.single j 1))
  rw [polar_mapFinRingHom_pi_single, map_mul, hinv2]

/-- When `2` is invertible in both `R` and `S`, the determinant of `(mapFinRingHom φ Q).toMatrix'`
equals `φ Q.toMatrix'.det`. -/
theorem det_toMatrix'_mapFinRingHom {R S : Type*} [CommRing R] [CommRing S]
    [Invertible (2 : R)] [Invertible (2 : S)] (φ : R →+* S) {n : ℕ}
    (Q : QuadraticForm R (Fin n → R)) :
    (mapFinRingHom φ Q).toMatrix'.det = φ Q.toMatrix'.det := by
  rw [toMatrix'_mapFinRingHom, ← RingHom.mapMatrix_apply, RingHom.map_det]

/-- Over a field `K` in which `2` is invertible, `Q : QuadraticForm K (Fin n → K)` is nondegenerate
if and only if `Q.toMatrix'.det ≠ 0`. -/
theorem nondegenerate_iff_det_toMatrix'_ne_zero {K : Type*} [Field K] [Invertible (2 : K)]
    {n : ℕ} (Q : QuadraticForm K (Fin n → K)) :
    Q.Nondegenerate ↔ Q.toMatrix'.det ≠ 0 := by
  rw [← QuadraticMap.nondegenerate_associated_iff,
    LinearMap.nondegenerate_iff_det_ne_zero (Pi.basisFun K (Fin n)),
    ← QuadraticForm.toMatrix, QuadraticForm.toMatrix_eq_toMatrix']

/-- Over fields in which `2` is invertible, coordinate base change along a field homomorphism
preserves and reflects nondegeneracy. -/
theorem nondegenerate_mapFinRingHom_iff {K L : Type*} [Field K] [Field L]
    [Invertible (2 : K)] [Invertible (2 : L)] (φ : K →+* L) {n : ℕ}
    (Q : QuadraticForm K (Fin n → K)) :
    (mapFinRingHom φ Q).Nondegenerate ↔ Q.Nondegenerate := by
  rw [nondegenerate_iff_det_toMatrix'_ne_zero, nondegenerate_iff_det_toMatrix'_ne_zero,
    det_toMatrix'_mapFinRingHom, map_ne_zero_iff φ φ.injective]

private lemma radical_eq_ker_polarBilin_of_neZero_two
    {R : Type*} [CommRing R] [NoZeroDivisors R] [NeZero (2 : R)] {n : ℕ}
    (Q : QuadraticForm R (Fin n → R)) :
    Q.radical = Q.polarBilin.ker := by
  refine le_antisymm Q.radical_le_ker_polarBilin fun x hx ↦ ?_
  rw [LinearMap.mem_ker] at hx
  have hself : 2 • Q x = 0 := by
    rw [← QuadraticMap.polar_self, ← QuadraticMap.polarBilin_apply_apply, hx,
      LinearMap.zero_apply]
  rw [nsmul_eq_mul, Nat.cast_ofNat, mul_eq_zero] at hself
  exact ⟨hself.resolve_left (NeZero.ne (2 : R)), hx⟩

private lemma nondegenerate_iff_det_polarMatrix_ne_zero
    {R : Type*} [CommRing R] [IsDomain R] [NeZero (2 : R)] {n : ℕ}
    (Q : QuadraticForm R (Fin n → R)) :
    Q.Nondegenerate ↔
      (LinearMap.toMatrix₂ (Pi.basisFun R (Fin n)) (Pi.basisFun R (Fin n))
        Q.polarBilin).det ≠ 0 := by
  have hker : Q.Nondegenerate ↔ Q.polarBilin.ker = ⊥ := by
    constructor
    · intro h
      rw [← radical_eq_ker_polarBilin_of_neZero_two, h.radical_eq_bot]
    · intro h
      refine ⟨by rw [radical_eq_ker_polarBilin_of_neZero_two, h], ?_⟩
      rw [h]
      simp
  rw [hker, ← LinearMap.separatingLeft_iff_ker_eq_bot,
    LinearMap.separatingLeft_iff_det_ne_zero (Pi.basisFun R (Fin n))]

private lemma toMatrix₂_polarBilin_mapFinRingHom
    {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (Q : QuadraticForm R (Fin n → R)) :
    LinearMap.toMatrix₂ (Pi.basisFun S (Fin n)) (Pi.basisFun S (Fin n))
        (mapFinRingHom φ Q).polarBilin =
      (LinearMap.toMatrix₂ (Pi.basisFun R (Fin n)) (Pi.basisFun R (Fin n)) Q.polarBilin).map φ := by
  ext i j
  simp [LinearMap.toMatrix₂_apply, Pi.basisFun_apply]

/-- An integral quadratic form on `Fin n → ℤ` is nondegenerate over `ℤ` if and only if its base
change to `ℚ` is nondegenerate. -/
theorem nondegenerate_int_iff_nondegenerate_rat {n : ℕ} (Q : QuadraticForm ℤ (Fin n → ℤ)) :
    Q.Nondegenerate ↔ (mapFinRingHom (Int.castRingHom ℚ) Q).Nondegenerate := by
  rw [nondegenerate_iff_det_polarMatrix_ne_zero, nondegenerate_iff_det_polarMatrix_ne_zero,
    toMatrix₂_polarBilin_mapFinRingHom, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    map_ne_zero_iff _ (Int.cast_injective (α := ℚ))]

/-- An integral quadratic form on `Fin n → ℤ` is nondegenerate over `ℤ` if and only if its base
change to `ℚ_[p]` is nondegenerate. -/
theorem nondegenerate_int_iff_nondegenerate_padic (p : ℕ) [Fact p.Prime] {n : ℕ}
    (Q : QuadraticForm ℤ (Fin n → ℤ)) :
    Q.Nondegenerate ↔ (mapFinRingHom (Int.castRingHom ℚ_[p]) Q).Nondegenerate := by
  rw [nondegenerate_iff_det_polarMatrix_ne_zero, nondegenerate_iff_det_polarMatrix_ne_zero,
    toMatrix₂_polarBilin_mapFinRingHom, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    map_ne_zero_iff _ (Int.cast_injective (α := ℚ_[p]))]

end MatrixAndNondegeneracy

/-! ### Binary quadratic forms (`Fin 2 → R`) -/

section Binary

private lemma pi_single_zero_fin_two {R : Type*} [Zero R] [One R] :
    Pi.single (0 : Fin 2) (1 : R) = ![1, 0] := by
  ext i
  fin_cases i <;> simp

private lemma pi_single_one_fin_two {R : Type*} [Zero R] [One R] :
    Pi.single (1 : Fin 2) (1 : R) = ![0, 1] := by
  ext i
  fin_cases i <;> simp

/-- The classical discriminant `b ^ 2 - 4 * a * c` of a binary quadratic form
`Q : QuadraticForm R (Fin 2 → R)` with `a = Q ![1, 0]`, `b = polar Q ![1, 0] ![0, 1]`, and
`c = Q ![0, 1]`. -/
def binaryDiscr {R : Type*} [CommRing R] (Q : QuadraticForm R (Fin 2 → R)) : R :=
  QuadraticMap.polar Q ![1, 0] ![0, 1] ^ 2 - 4 * Q ![1, 0] * Q ![0, 1]

/-- Definitional formula for `binaryDiscr`. -/
theorem binaryDiscr_def {R : Type*} [CommRing R] (Q : QuadraticForm R (Fin 2 → R)) :
    binaryDiscr Q =
      QuadraticMap.polar Q ![1, 0] ![0, 1] ^ 2 - 4 * Q ![1, 0] * Q ![0, 1] := by
  rfl

/-- Coordinate base change along `φ : R →+* S` maps `binaryDiscr` by `φ`. -/
@[simp, grind =]
theorem binaryDiscr_mapFinRingHom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (Q : QuadraticForm R (Fin 2 → R)) :
    binaryDiscr (mapFinRingHom φ Q) = φ (binaryDiscr Q) := by
  simp only [binaryDiscr_def, ← pi_single_zero_fin_two, ← pi_single_one_fin_two,
    mapFinRingHom_pi_single, polar_mapFinRingHom_pi_single, map_sub, map_pow, map_mul, map_ofNat]

/-- Explicit coordinate expansion `a * x 0 ^ 2 + b * x 0 * x 1 + c * x 1 ^ 2` of any binary
quadratic form `Q : QuadraticForm R (Fin 2 → R)`. -/
theorem fin_two_apply_eq {R : Type*} [CommRing R]
    (Q : QuadraticForm R (Fin 2 → R)) (x : Fin 2 → R) :
    Q x = Q ![1, 0] * x 0 ^ 2 + QuadraticMap.polar Q ![1, 0] ![0, 1] * x 0 * x 1 +
      Q ![0, 1] * x 1 ^ 2 := by
  have hIoi0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have hIoi1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  rw [fin_apply_eq_sum Q x, Fin.sum_univ_two, Fin.sum_univ_two, hIoi0, hIoi1,
    Finset.sum_singleton, Finset.sum_empty, pi_single_zero_fin_two, pi_single_one_fin_two]
  ring

/-- Uniqueness of the coefficients `a, b, c` in `Q x = a * x 0 ^ 2 + b * x 0 * x 1 + c * x 1 ^ 2`
for any binary quadratic form `Q : QuadraticForm R (Fin 2 → R)` over a commutative ring. -/
theorem fin_two_coeffs_unique {R : Type*} [CommRing R] (Q : QuadraticForm R (Fin 2 → R))
    {a b c : R} (hQ : ∀ x : Fin 2 → R, Q x = a * x 0 ^ 2 + b * x 0 * x 1 + c * x 1 ^ 2) :
    a = Q ![1, 0] ∧ b = QuadraticMap.polar Q ![1, 0] ![0, 1] ∧ c = Q ![0, 1] := by
  have ha : Q ![1, 0] = a := by
    simpa using hQ ![1, 0]
  have hc : Q ![0, 1] = c := by
    simpa using hQ ![0, 1]
  have hb : QuadraticMap.polar Q ![1, 0] ![0, 1] = b := by
    have hvec : (![1, 0] : Fin 2 → R) + ![0, 1] = ![1, 1] := by
      ext i
      fin_cases i <;> simp
    have h11 : Q ![1, 1] = a + b + c := by
      simpa [add_assoc] using hQ ![1, 1]
    rw [QuadraticMap.polar, hvec, h11, ha, hc]
    ring
  exact ⟨ha.symm, hb.symm, hc.symm⟩

/-- Over any integral domain in which `2 ≠ 0` (including `ℤ`, `ℚ`, `ℚ_[p]`, and any field with
`Invertible (2 : K)`), a binary quadratic form `Q : QuadraticForm R (Fin 2 → R)` is nondegenerate
if and only if `binaryDiscr Q ≠ 0`. -/
theorem nondegenerate_fin_two_iff_binaryDiscr_ne_zero
    {R : Type*} [CommRing R] [IsDomain R] [NeZero (2 : R)]
    (Q : QuadraticForm R (Fin 2 → R)) :
    Q.Nondegenerate ↔ binaryDiscr Q ≠ 0 := by
  rw [nondegenerate_iff_det_polarMatrix_ne_zero, Matrix.det_fin_two]
  have hdet : LinearMap.toMatrix₂ (Pi.basisFun R (Fin 2)) (Pi.basisFun R (Fin 2)) Q.polarBilin 0 0 *
        LinearMap.toMatrix₂ (Pi.basisFun R (Fin 2)) (Pi.basisFun R (Fin 2)) Q.polarBilin 1 1 -
      LinearMap.toMatrix₂ (Pi.basisFun R (Fin 2)) (Pi.basisFun R (Fin 2)) Q.polarBilin 0 1 *
        LinearMap.toMatrix₂ (Pi.basisFun R (Fin 2)) (Pi.basisFun R (Fin 2)) Q.polarBilin 1 0 =
      -binaryDiscr Q := by
    simp only [LinearMap.toMatrix₂_apply, Pi.basisFun_apply, QuadraticMap.polarBilin_apply_apply,
      QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat, pi_single_zero_fin_two,
      pi_single_one_fin_two, QuadraticMap.polar_comm Q ![0, 1] ![1, 0], binaryDiscr_def]
    ring
  rw [hdet, neg_ne_zero]

end Binary

/-! ### Equivalence with homogeneous degree-`2` multivariate polynomials -/

section PolynomialBridge

open MvPolynomial

/-- The `R`-linear map sending a quadratic form `Q : QuadraticForm R (Fin n → R)` to its
homogeneous degree-`2` polynomial representation in `MvPolynomial.homogeneousSubmodule (Fin n) R 2`.
-/
noncomputable def toMvPolynomial {R : Type*} [CommRing R] {n : ℕ} :
    QuadraticForm R (Fin n → R) →ₗ[R] MvPolynomial.homogeneousSubmodule (Fin n) R 2 where
  toFun Q :=
    ⟨∑ i : Fin n, C (Q (Pi.single i 1)) * X i ^ 2 +
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
        C (QuadraticMap.polar Q (Pi.single i 1) (Pi.single j 1)) * X i * X j, by
      rw [mem_homogeneousSubmodule]
      refine IsHomogeneous.add ?_ ?_
      · refine IsHomogeneous.sum _ _ 2 fun i _ ↦ ?_
        exact isHomogeneous_C_mul_X_pow (Q (Pi.single i 1)) i 2
      · refine IsHomogeneous.sum _ _ 2 fun i _ ↦ ?_
        refine IsHomogeneous.sum _ _ 2 fun j _ ↦ ?_
        exact ((isHomogeneous_X R i).C_mul _).mul (isHomogeneous_X R j)⟩
  map_add' Q₁ Q₂ := Subtype.ext <| by
    simp only [Submodule.coe_add, add_apply, FunLike.coe_add, QuadraticMap.polar_add, map_add,
      add_mul, Finset.sum_add_distrib]
    abel_nf
  map_smul' r Q := Subtype.ext <| by
    rw [SetLike.val_smul, Algebra.smul_def, algebraMap_eq]
    simp only [smul_apply, FunLike.coe_smul, QuadraticMap.polar_smul, smul_eq_mul, map_mul,
      RingHom.id_apply, mul_add, Finset.mul_sum, mul_assoc]

/-- Definitional formula for the underlying polynomial of `toMvPolynomial Q`. -/
theorem toMvPolynomial_def {R : Type*} [CommRing R] {n : ℕ} (Q : QuadraticForm R (Fin n → R)) :
    (toMvPolynomial Q : MvPolynomial (Fin n) R) =
      ∑ i : Fin n, C (Q (Pi.single i 1)) * X i ^ 2 +
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
          C (QuadraticMap.polar Q (Pi.single i 1) (Pi.single j 1)) * X i * X j := by
  rfl

/-- Evaluating `toMvPolynomial Q` at `x : Fin n → R` recovers `Q x`. -/
@[simp, grind =]
theorem eval_toMvPolynomial {R : Type*} [CommRing R] {n : ℕ}
    (Q : QuadraticForm R (Fin n → R)) (x : Fin n → R) :
    eval x (toMvPolynomial Q : MvPolynomial (Fin n) R) = Q x := by
  rw [toMvPolynomial_def, fin_apply_eq_sum Q x]
  simp [map_add, map_sum, mul_assoc]

/-- `toMvPolynomial` commutes with coordinate base change `mapFinRingHom` and `MvPolynomial.map`. -/
theorem toMvPolynomial_mapFinRingHom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (Q : QuadraticForm R (Fin n → R)) :
    (toMvPolynomial (mapFinRingHom φ Q) : MvPolynomial (Fin n) S) =
      MvPolynomial.map φ (toMvPolynomial Q : MvPolynomial (Fin n) R) := by
  rw [toMvPolynomial_def, toMvPolynomial_def]
  simp [map_add, map_sum, map_C, map_X, polar_mapFinRingHom_pi_single]

/-- The `R`-linear map converting a homogeneous degree-`2` multivariate polynomial
`P : MvPolynomial.homogeneousSubmodule (Fin n) R 2` into its associated quadratic form on
`Fin n → R`. -/
noncomputable def mvPolyToQuadraticForm {R : Type*} [CommRing R] {n : ℕ} :
    MvPolynomial.homogeneousSubmodule (Fin n) R 2 →ₗ[R] QuadraticForm R (Fin n → R) where
  toFun P :=
    ∑ i : Fin n, (P : MvPolynomial (Fin n) R).coeff (Finsupp.single i 2) • QuadraticMap.proj i i +
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
        (P : MvPolynomial (Fin n) R).coeff (Finsupp.single i 1 + Finsupp.single j 1) •
          QuadraticMap.proj i j
  map_add' P₁ P₂ := by
    simp only [Submodule.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul,
      Finset.sum_add_distrib]
    abel_nf
  map_smul' r P := by
    simp only [SetLike.val_smul, coeff_smul, smul_assoc, Finset.smul_sum, smul_add,
      RingHom.id_apply]

/-- Definitional expansion of `mvPolyToQuadraticForm`. -/
theorem mvPolyToQuadraticForm_def {R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial.homogeneousSubmodule (Fin n) R 2) :
    mvPolyToQuadraticForm P =
      ∑ i : Fin n,
          (P : MvPolynomial (Fin n) R).coeff (Finsupp.single i 2) • QuadraticMap.proj i i +
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
          (P : MvPolynomial (Fin n) R).coeff (Finsupp.single i 1 + Finsupp.single j 1) •
            QuadraticMap.proj i j := by
  rfl

private lemma degree_two_finsupp_eq {n : ℕ} (d : Fin n →₀ ℕ) (hd : d.degree = 2) :
    (∃ i : Fin n, d = Finsupp.single i 2) ∨
      ∃ i j : Fin n, i < j ∧ d = Finsupp.single i 1 + Finsupp.single j 1 := by
  obtain ⟨g, hgd, hg1⟩ := Finsupp.exists_le_degree_eq d 1 (by omega)
  obtain ⟨h, rfl⟩ := le_iff_exists_add.mp hgd
  have hh1 : h.degree = 1 := by
    rw [map_add, hg1] at hd
    omega
  obtain ⟨a, rfl⟩ : ∃ a : Fin n, Finsupp.single a 1 = g := by
    rw [← Set.mem_range, Finsupp.range_single_one]
    exact hg1
  obtain ⟨b, rfl⟩ : ∃ b : Fin n, Finsupp.single b 1 = h := by
    rw [← Set.mem_range, Finsupp.range_single_one]
    exact hh1
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact Or.inr ⟨a, b, hab, rfl⟩
  · exact Or.inl ⟨a, (Finsupp.single_add a 1 1).symm⟩
  · exact Or.inr ⟨b, a, hba, add_comm _ _⟩

private lemma single_two_ne_single_one_add_single_one {n : ℕ} (k i j : Fin n) (hij : i < j) :
    Finsupp.single k 2 ≠ Finsupp.single i 1 + Finsupp.single j 1 := by
  intro h
  have hi := congr($h i)
  simp only [Finsupp.single_apply, Finsupp.add_apply, ↓reduceIte, hij.ne'] at hi
  split_ifs at hi
  omega

private lemma single_one_add_single_one_inj {n : ℕ} {a b i j : Fin n}
    (hab : a < b) (hij : i < j)
    (h : Finsupp.single a (1 : ℕ) + Finsupp.single b 1 =
      Finsupp.single i 1 + Finsupp.single j 1) :
    a = i ∧ b = j := by
  have ha := congr($h a)
  have hb := congr($h b)
  simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, hab.ne', hab.ne] at ha hb
  by_cases hai : a = i
  · subst hai
    refine ⟨rfl, ?_⟩
    by_cases hbj : b = j
    · exact hbj
    · exfalso
      simp [hab.ne, Ne.symm hbj] at hb
  · have haj : a = j := by
      by_cases haj : a = j
      · exact haj
      · exfalso
        simp [Ne.symm hai, Ne.symm haj] at ha
    subst haj
    have hbi : b = i := by
      by_cases hbi : b = i
      · exact hbi
      · exfalso
        simp [Ne.symm hbi, hab.ne] at hb
    subst hbi
    exact (lt_asymm hab hij).elim

private lemma polar_proj_diag_pi_single_of_ne {R : Type*} [CommRing R] {n : ℕ}
    (k i j : Fin n) (hij : i ≠ j) :
    QuadraticMap.polar (QuadraticMap.proj (R := R) (A := R) k k)
        (Pi.single i (1 : R)) (Pi.single j (1 : R)) = 0 := by
  dsimp only [QuadraticMap.polar, QuadraticMap.proj_apply, Pi.add_apply]
  by_cases hik : k = i
  · subst hik
    simp [hij.symm]
  · by_cases hjk : k = j
    · subst hjk
      simp [hik]
    · simp [hik, hjk]

private lemma polar_proj_offDiag_pi_single {R : Type*} [CommRing R] {n : ℕ}
    {a b i j : Fin n} (hab : a < b) (hij : i < j) :
    QuadraticMap.polar (QuadraticMap.proj (R := R) (A := R) a b)
        (Pi.single i (1 : R)) (Pi.single j (1 : R)) =
      if a = i ∧ b = j then 1 else 0 := by
  dsimp only [QuadraticMap.polar, QuadraticMap.proj_apply, Pi.add_apply]
  by_cases hai : a = i
  · subst hai
    by_cases hbj : b = j
    · subst hbj
      simp [hab.ne, hab.ne']
    · simp [hab.ne', hbj]
  · have haj_or : a = j → b ≠ i := by
      rintro rfl rfl
      exact lt_asymm hab hij
    by_cases haj : a = j
    · subst haj
      simp [Ne.symm (haj_or rfl), hij.ne']
    · simp [Ne.symm haj, hai]

/-- Applying `toMvPolynomial` after `mvPolyToQuadraticForm` is the identity on
`MvPolynomial.homogeneousSubmodule (Fin n) R 2`. -/
@[simp]
theorem toMvPolynomial_mvPolyToQuadraticForm {R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial.homogeneousSubmodule (Fin n) R 2) :
    toMvPolynomial (mvPolyToQuadraticForm P) = P := by
  rcases P with ⟨p, hp⟩
  rw [mem_homogeneousSubmodule] at hp
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero =>
    exact (toMvPolynomial.comp mvPolyToQuadraticForm).map_zero
  | add f g hf hg ihf ihg =>
    have hf' : f ∈ MvPolynomial.homogeneousSubmodule (Fin n) R 2 := hf
    have hg' : g ∈ MvPolynomial.homogeneousSubmodule (Fin n) R 2 := hg
    exact ((toMvPolynomial.comp mvPolyToQuadraticForm).map_add
      ⟨f, hf'⟩ ⟨g, hg'⟩).trans (congrArg₂ (· + ·) (ihf hf') (ihg hg'))
  | monomial d r hd =>
    have hd' : d.degree = 2 := by
      rwa [Finsupp.degree_eq_weight_one]
    apply Subtype.ext
    rcases degree_two_finsupp_eq d hd' with ⟨k, rfl⟩ | ⟨a, b, hab, rfl⟩
    · have hQ : mvPolyToQuadraticForm
          ⟨monomial (Finsupp.single k 2) r, isHomogeneous_monomial r hd'⟩ =
          r • QuadraticMap.proj k k := by
        rw [mvPolyToQuadraticForm_def]
        have hoff : ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
            (monomial (Finsupp.single k 2) r).coeff (Finsupp.single i 1 + Finsupp.single j 1) •
              QuadraticMap.proj (R := R) (A := R) i j = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_Ioi] at hj
          rw [coeff_monomial, ite_eq_right (single_two_ne_single_one_add_single_one k i j hj),
            zero_smul]
        rw [hoff, add_zero, Finset.sum_eq_single k]
        · simp
        · intro i _ hik
          have hne : Finsupp.single k 2 ≠ Finsupp.single i 2 := by
            intro h
            exact hik ((Finsupp.single_left_inj (by decide : (2 : ℕ) ≠ 0)).mp h).symm
          rw [coeff_monomial, ite_eq_right hne, zero_smul]
        · simp
      rw [hQ, map_smul, SetLike.val_smul, toMvPolynomial_def]
      have hoff2 : ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
          C (QuadraticMap.polar (QuadraticMap.proj (R := R) (A := R) k k)
              (Pi.single i (1 : R)) (Pi.single j (1 : R))) * X i * X j = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_Ioi] at hj
        rw [polar_proj_diag_pi_single_of_ne k i j hj.ne, map_zero, zero_mul, zero_mul]
      rw [hoff2, add_zero, Finset.sum_eq_single k]
      · simp [X_pow_eq_monomial, smul_monomial]
      · intro i _ hik
        simp [Pi.single_eq_of_ne hik.symm]
      · simp
    · have hQ : mvPolyToQuadraticForm
          ⟨monomial (Finsupp.single a 1 + Finsupp.single b 1) r,
            isHomogeneous_monomial r hd'⟩ = r • QuadraticMap.proj a b := by
        rw [mvPolyToQuadraticForm_def]
        have hdiag : ∑ i : Fin n,
            (monomial (Finsupp.single a 1 + Finsupp.single b 1) r).coeff (Finsupp.single i 2) •
              QuadraticMap.proj (R := R) (A := R) i i = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [coeff_monomial,
            ite_eq_right (single_two_ne_single_one_add_single_one i a b hab).symm, zero_smul]
        rw [hdiag, zero_add, Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro j hj hjb
            rw [Finset.mem_Ioi] at hj
            have hne : Finsupp.single a 1 + Finsupp.single b 1 ≠
                Finsupp.single a 1 + Finsupp.single j 1 := by
              intro h
              exact hjb (single_one_add_single_one_inj hab hj h).2.symm
            rw [coeff_monomial, ite_eq_right hne, zero_smul]
          · intro hba
            exact (hba (Finset.mem_Ioi.mpr hab)).elim
        · intro i _ hia
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_Ioi] at hj
          have hne : Finsupp.single a 1 + Finsupp.single b 1 ≠
              Finsupp.single i 1 + Finsupp.single j 1 := by
            intro h
            exact hia (single_one_add_single_one_inj hab hj h).1.symm
          rw [coeff_monomial, ite_eq_right hne, zero_smul]
        · simp
      rw [hQ, map_smul, SetLike.val_smul, toMvPolynomial_def]
      have hdiag2 : ∑ i : Fin n,
          C (QuadraticMap.proj (R := R) (A := R) a b (Pi.single i (1 : R))) * X i ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [QuadraticMap.proj_apply]
        by_cases hai : a = i
        · subst hai
          simp [hab.ne]
        · simp [hai]
      rw [hdiag2, zero_add, Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · rw [polar_proj_offDiag_pi_single hab hab, ite_eq_left ⟨rfl, rfl⟩, map_one, one_mul]
          have hXa : (X a : MvPolynomial (Fin n) R) = monomial (Finsupp.single a 1) 1 := by
            simpa using (X_pow_eq_monomial (R := R) (n := a) (e := 1))
          have hXb : (X b : MvPolynomial (Fin n) R) = monomial (Finsupp.single b 1) 1 := by
            simpa using (X_pow_eq_monomial (R := R) (n := b) (e := 1))
          rw [hXa, hXb, monomial_mul_monomial, one_mul, smul_monomial, smul_eq_mul, mul_one]
        · intro j hj hjb
          rw [Finset.mem_Ioi] at hj
          rw [polar_proj_offDiag_pi_single hab hj, ite_eq_right (by grind), map_zero, zero_mul,
            zero_mul]
        · intro hba
          exact (hba (Finset.mem_Ioi.mpr hab)).elim
      · intro i _ hia
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_Ioi] at hj
        rw [polar_proj_offDiag_pi_single hab hj, ite_eq_right (by grind), map_zero, zero_mul,
          zero_mul]
      · simp

/-- Evaluating `mvPolyToQuadraticForm P` at `x : Fin n → R` equals polynomial evaluation
`MvPolynomial.eval x P`. -/
@[simp, grind =]
theorem mvPolyToQuadraticForm_apply {R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial.homogeneousSubmodule (Fin n) R 2) (x : Fin n → R) :
    mvPolyToQuadraticForm P x = eval x (P : MvPolynomial (Fin n) R) := by
  conv_rhs => rw [← toMvPolynomial_mvPolyToQuadraticForm P]
  exact (eval_toMvPolynomial (mvPolyToQuadraticForm P) x).symm

/-- Applying `mvPolyToQuadraticForm` after `toMvPolynomial` is the identity on
`QuadraticForm R (Fin n → R)`. -/
@[simp]
theorem mvPolyToQuadraticForm_toMvPolynomial {R : Type*} [CommRing R] {n : ℕ}
    (Q : QuadraticForm R (Fin n → R)) :
    mvPolyToQuadraticForm (toMvPolynomial Q) = Q := by
  ext x
  rw [mvPolyToQuadraticForm_apply, eval_toMvPolynomial]

/-- Coefficient uniqueness for a bivariate degree-`2` homogeneous polynomial
`P.1 = C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2` in terms of its associated quadratic form
`mvPolyToQuadraticForm P`. -/
theorem mvPolyToQuadraticForm_fin_two_coeffs_unique {R : Type*} [CommRing R]
    (P : MvPolynomial.homogeneousSubmodule (Fin 2) R 2) {a b c : R}
    (hP : (P : MvPolynomial (Fin 2) R) = C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2) :
    a = mvPolyToQuadraticForm P ![1, 0] ∧
      b = QuadraticMap.polar (mvPolyToQuadraticForm P) ![1, 0] ![0, 1] ∧
      c = mvPolyToQuadraticForm P ![0, 1] := by
  apply fin_two_coeffs_unique (mvPolyToQuadraticForm P)
  intro x
  rw [mvPolyToQuadraticForm_apply, hP]
  simp [mul_assoc]

/-- The binary discriminant of `mvPolyToQuadraticForm P` for
`P.1 = C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2` equals `b ^ 2 - 4 * a * c`. -/
theorem binaryDiscr_mvPolyToQuadraticForm_eq {R : Type*} [CommRing R]
    (P : MvPolynomial.homogeneousSubmodule (Fin 2) R 2) {a b c : R}
    (hP : (P : MvPolynomial (Fin 2) R) = C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2) :
    binaryDiscr (mvPolyToQuadraticForm P) = b ^ 2 - 4 * a * c := by
  rcases mvPolyToQuadraticForm_fin_two_coeffs_unique P hP with ⟨rfl, rfl, rfl⟩
  rfl

/-- Characteristic-free `R`-linear equivalence between quadratic forms on `Fin n → R` and
homogeneous degree-`2` multivariate polynomials in `n` variables over any commutative ring `R`. -/
noncomputable def quadraticFormEquivHomogeneousMvPolynomial (R : Type*) [CommRing R] (n : ℕ) :
    QuadraticForm R (Fin n → R) ≃ₗ[R] MvPolynomial.homogeneousSubmodule (Fin n) R 2 :=
  LinearEquiv.ofLinearMap
    toMvPolynomial
    mvPolyToQuadraticForm
    (LinearMap.ext toMvPolynomial_mvPolyToQuadraticForm)
    (LinearMap.ext mvPolyToQuadraticForm_toMvPolynomial)

/-- Definitional construction of `quadraticFormEquivHomogeneousMvPolynomial` from `toMvPolynomial`
and `mvPolyToQuadraticForm`. -/
theorem quadraticFormEquivHomogeneousMvPolynomial_def (R : Type*) [CommRing R] (n : ℕ) :
    quadraticFormEquivHomogeneousMvPolynomial R n =
      LinearEquiv.ofLinearMap
        toMvPolynomial
        mvPolyToQuadraticForm
        (LinearMap.ext toMvPolynomial_mvPolyToQuadraticForm)
        (LinearMap.ext mvPolyToQuadraticForm_toMvPolynomial) := by
  rfl

/-- Forward evaluation of `quadraticFormEquivHomogeneousMvPolynomial` equals `toMvPolynomial`. -/
@[simp, grind =]
theorem quadraticFormEquivHomogeneousMvPolynomial_apply {R : Type*} [CommRing R] {n : ℕ}
    (Q : QuadraticForm R (Fin n → R)) :
    quadraticFormEquivHomogeneousMvPolynomial R n Q = toMvPolynomial Q := by
  rfl

/-- Inverse evaluation of `quadraticFormEquivHomogeneousMvPolynomial` equals
`mvPolyToQuadraticForm`. -/
@[simp, grind =]
theorem quadraticFormEquivHomogeneousMvPolynomial_symm_apply {R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial.homogeneousSubmodule (Fin n) R 2) :
    (quadraticFormEquivHomogeneousMvPolynomial R n).symm P = mvPolyToQuadraticForm P := by
  rfl

end PolynomialBridge

end Papers.arxiv_2011_05415
