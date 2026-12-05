module

public import Papers.arxiv_2012_15121.GrassmannAdler
public import Papers.arxiv_2012_15121.GrassmannAdlerInvariants

/-!
# Parametric Yang--Baxter Property of the Grassmann-Extended Adler Map

This module formalizes the parametric set-theoretic Yang--Baxter equation for the
Grassmann-extended Adler map `S_{a,b} : V_n^{1,2} \times V_n^{1,2} \to V_n^{1,2} \times V_n^{1,2}`
over `\Gamma(n)` from Section 3 of P. Adamopoulou, S. Konstantinou-Rizos,
and G. Papamikos, "Integrable extensions of Adler's map via Grassmann algebras"
(`arXiv:2012.15121v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2012_15121.grassmannAdlerYBDomain`,
  `Papers.arxiv_2012_15121.mem_grassmannAdlerYBDomain_iff`: the non-degeneracy domain in
  `(V_n^{1,2})^3` for the parametric Yang--Baxter equation of `S_{a,b}`.
- `Papers.arxiv_2012_15121.bosonicEmbedState_mem_grassmannAdlerYBDomain_iff`,
  `Papers.arxiv_2012_15121.grassmannAdlerYBDomain_nonempty`: compatibility with
  `classicalAdlerYBDomain` in the bosonic limit and non-emptiness with arbitrary odd variables.
- `Papers.arxiv_2012_15121.grassmannAdlerMap_isParametricYangBaxter`: proof that `S_{a,b}`
  satisfies `S_{a,b}^{12} \circ S_{a,c}^{13} \circ S_{b,c}^{23} =
  S_{b,c}^{23} \circ S_{a,c}^{13} \circ S_{a,b}^{12}` on `grassmannAdlerYBDomain F n` over any
  field `F` of characteristic zero.
- `Papers.arxiv_2012_15121.grassmannAdlerPhaseYBDomain`,
  `Papers.arxiv_2012_15121.grassmannAdlerPhaseMap_isParametricYangBaxter`: the corresponding
  parametric Yang--Baxter theorem directly on `GrassmannPhaseSpace F n 1 2`.

## Source correspondence

- `main.tex` (`arXiv:2012.15121v1`, Section 3):
  - Parametric Yang--Baxter equation for `\eqref{map}`--`\eqref{map comp}`:
    `grassmannAdlerYBDomain`, `grassmannAdlerMap_isParametricYangBaxter`,
    `grassmannAdlerPhaseMap_isParametricYangBaxter`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_15121

/-! ### Non-degeneracy domain for the Grassmann Yang--Baxter equation -/

section Domain

/-- Non-degeneracy domain in `(V_n^{1,2})^3` for the parametric Yang--Baxter equation of the
Grassmann-extended Adler map `S_{a,b}`. -/
def grassmannAdlerYBDomain (F : Type*) [CommRing F] (n : ℕ) (a b c : F) :
    Set (GrassmannState12 F n × GrassmannState12 F n × GrassmannState12 F n) :=
  {t | IsUnit (t.1.1 + t.2.1.1) ∧ IsUnit (t.2.1.1 + t.2.2.1) ∧
    IsUnit ((t.1.1 + t.2.1.1) * (t.2.1.1 + t.2.2.1) +
      algebraMap F (GrassmannEven F n) (a - b)) ∧
    IsUnit ((t.1.1 + t.2.1.1) * (t.2.1.1 + t.2.2.1) -
      algebraMap F (GrassmannEven F n) (b - c))}

/-- Membership characterization for `grassmannAdlerYBDomain`. -/
@[simp]
theorem mem_grassmannAdlerYBDomain_iff {F : Type*} [CommRing F] {n : ℕ} {a b c : F}
    {t : GrassmannState12 F n × GrassmannState12 F n × GrassmannState12 F n} :
    t ∈ grassmannAdlerYBDomain F n a b c ↔
      IsUnit (t.1.1 + t.2.1.1) ∧ IsUnit (t.2.1.1 + t.2.2.1) ∧
        IsUnit ((t.1.1 + t.2.1.1) * (t.2.1.1 + t.2.2.1) +
          algebraMap F (GrassmannEven F n) (a - b)) ∧
        IsUnit ((t.1.1 + t.2.1.1) * (t.2.1.1 + t.2.2.1) -
          algebraMap F (GrassmannEven F n) (b - c)) := by
  rw [grassmannAdlerYBDomain, Set.mem_ofPred_eq]

/-- Non-degeneracy domain on `GrassmannPhaseSpace F n 1 2` (`V_n^{1,2}`) induced via
`grassmannState12Equiv`. -/
def grassmannAdlerPhaseYBDomain (F : Type*) [CommRing F] (n : ℕ) (a b c : F) :
    Set (GrassmannPhaseSpace F n 1 2 × GrassmannPhaseSpace F n 1 2 × GrassmannPhaseSpace F n 1 2) :=
  {t | ((grassmannState12Equiv F n).symm t.1, (grassmannState12Equiv F n).symm t.2.1,
    (grassmannState12Equiv F n).symm t.2.2) ∈ grassmannAdlerYBDomain F n a b c}

/-- Membership characterization for `grassmannAdlerPhaseYBDomain`. -/
@[simp]
theorem mem_grassmannAdlerPhaseYBDomain_iff {F : Type*} [CommRing F] {n : ℕ} {a b c : F}
    {t : GrassmannPhaseSpace F n 1 2 × GrassmannPhaseSpace F n 1 2 × GrassmannPhaseSpace F n 1 2} :
    t ∈ grassmannAdlerPhaseYBDomain F n a b c ↔
      ((grassmannState12Equiv F n).symm t.1, (grassmannState12Equiv F n).symm t.2.1,
        (grassmannState12Equiv F n).symm t.2.2) ∈ grassmannAdlerYBDomain F n a b c := by
  rw [grassmannAdlerPhaseYBDomain, Set.mem_ofPred_eq]

private theorem isUnit_algebraMap_grassmannEven_iff {F : Type*} [Field F] (n : ℕ) (r : F) :
    IsUnit (algebraMap F (GrassmannEven F n) r) ↔ r ≠ 0 := by
  constructor
  · rintro ⟨u, hu⟩ rfl
    have h1 : ((u : GrassmannEven F n) : ExteriorAlgebra F (Fin n → F)) *
        ((u.inv : GrassmannEven F n) : ExteriorAlgebra F (Fin n → F)) = 1 :=
      congrArg Subtype.val u.val_inv
    have h0 : ((u : GrassmannEven F n) : ExteriorAlgebra F (Fin n → F)) = 0 := by
      simpa using congrArg Subtype.val hu
    rw [h0, zero_mul] at h1
    have haug := congrArg (Superalgebra.exteriorAugmentation F (Fin n → F)) h1
    simp at haug
  · intro hr
    exact (IsUnit.mk0 r hr).map (algebraMap F (GrassmannEven F n))

/-- In the bosonic limit, `grassmannAdlerYBDomain` reduces to `classicalAdlerYBDomain`. -/
theorem bosonicEmbedState_mem_grassmannAdlerYBDomain_iff {F : Type*} [Field F] (n : ℕ)
    (a b c x y z : F) :
    (bosonicEmbedState F n x, bosonicEmbedState F n y, bosonicEmbedState F n z) ∈
        grassmannAdlerYBDomain F n a b c ↔
      (x, y, z) ∈ classicalAdlerYBDomain F a b c := by
  simp only [mem_grassmannAdlerYBDomain_iff, mem_classicalAdlerYBDomain_iff,
    bosonicEmbedState_apply, ← map_add, ← map_mul, ← map_sub,
    isUnit_algebraMap_grassmannEven_iff]

/-- Non-emptiness of `grassmannAdlerYBDomain F n a b c` whenever `(x, y, z)` lies in
`classicalAdlerYBDomain F a b c`, allowing arbitrary odd Grassmann components. -/
theorem grassmannAdlerYBDomain_nonempty {F : Type*} [Field F] (n : ℕ) {a b c x y z : F}
    (h : (x, y, z) ∈ classicalAdlerYBDomain F a b c)
    (χ₁ χ₂ ψ₁ ψ₂ φ₁ φ₂ : GrassmannOdd F n) :
    ((algebraMap F (GrassmannEven F n) x, χ₁, χ₂),
      (algebraMap F (GrassmannEven F n) y, ψ₁, ψ₂),
      (algebraMap F (GrassmannEven F n) z, φ₁, φ₂)) ∈ grassmannAdlerYBDomain F n a b c := by
  have hbos := (bosonicEmbedState_mem_grassmannAdlerYBDomain_iff n a b c x y z).mpr h
  simpa [bosonicEmbedState_apply] using hbos

end Domain

/-! ### Nilpotent 5-tuple calculus in `\Gamma(n)_0` -/

section NilpotentCalculus

private structure Nilp5 (R : Type*) where
  c0 : R
  c12 : R
  c23 : R
  c13 : R
  c123 : R

private def Nilp5.eval {R : Type*} [CommRing R] (e12 e23 e13 : R) (x : Nilp5 R) : R :=
  x.c0 + x.c12 * e12 + x.c23 * e23 + x.c13 * e13 + x.c123 * (e12 * e23)

private def Nilp5.add {R : Type*} [Add R] (x y : Nilp5 R) : Nilp5 R :=
  ⟨x.c0 + y.c0, x.c12 + y.c12, x.c23 + y.c23, x.c13 + y.c13, x.c123 + y.c123⟩

private def Nilp5.smul {R : Type*} [Mul R] (s : R) (x : Nilp5 R) : Nilp5 R :=
  ⟨s * x.c0, s * x.c12, s * x.c23, s * x.c13, s * x.c123⟩

private def Nilp5.mul {R : Type*} [CommRing R] (x y : Nilp5 R) : Nilp5 R :=
  ⟨x.c0 * y.c0,
   x.c0 * y.c12 + x.c12 * y.c0,
   x.c0 * y.c23 + x.c23 * y.c0,
   x.c0 * y.c13 + x.c13 * y.c0,
   x.c0 * y.c123 + x.c123 * y.c0 + x.c12 * y.c23 + x.c23 * y.c12⟩

private def Nilp5.invOfSub {R : Type*} [CommRing R] (bInv : R) (x : Nilp5 R) : Nilp5 R :=
  ⟨bInv,
   bInv ^ 2 * x.c12,
   bInv ^ 2 * x.c23,
   bInv ^ 2 * x.c13,
   bInv ^ 2 * x.c123 + 2 * bInv ^ 3 * x.c12 * x.c23⟩

private theorem Nilp5.eval_add {R : Type*} [CommRing R] (e12 e23 e13 : R) (x y : Nilp5 R) :
    (x.add y).eval e12 e23 e13 = x.eval e12 e23 e13 + y.eval e12 e23 e13 := by
  simp only [Nilp5.eval, Nilp5.add]
  ring

private theorem Nilp5.eval_smul {R : Type*} [CommRing R] (e12 e23 e13 s : R) (x : Nilp5 R) :
    (x.smul s).eval e12 e23 e13 = s * x.eval e12 e23 e13 := by
  simp only [Nilp5.eval, Nilp5.smul]
  ring

private theorem Nilp5.eval_mul {R : Type*} [CommRing R] {e12 e23 e13 : R}
    (h12 : e12 * e12 = 0) (h23 : e23 * e23 = 0) (h13 : e13 * e13 = 0)
    (h1213 : e12 * e13 = 0) (h1323 : e13 * e23 = 0) (x y : Nilp5 R) :
    (x.mul y).eval e12 e23 e13 = x.eval e12 e23 e13 * y.eval e12 e23 e13 := by
  dsimp only [Nilp5.eval, Nilp5.mul]
  linear_combination
    -(x.c12 * y.c12) * h12 - (x.c23 * y.c23) * h23 - (x.c13 * y.c13) * h13 -
    (x.c12 * y.c13 + x.c13 * y.c12) * h1213 - (x.c23 * y.c13 + x.c13 * y.c23) * h1323 -
    (x.c12 * y.c123 * e23 + x.c123 * y.c12 * e23) * h12 -
    (x.c23 * y.c123 * e12 + x.c123 * y.c23 * e12) * h23 -
    (x.c13 * y.c123 * e23 + x.c123 * y.c13 * e23) * h1213 -
    (x.c123 * y.c123 * e23 ^ 2) * h12

private theorem Nilp5.isUnit_and_ringInverse_sub {R : Type*} [CommRing R]
    {e12 e23 e13 b bInv : R}
    (h12 : e12 * e12 = 0) (h23 : e23 * e23 = 0) (h13 : e13 * e13 = 0)
    (h1213 : e12 * e13 = 0) (h1323 : e13 * e23 = 0)
    (hb : IsUnit b) (hbInv : bInv = Ring.inverse b) (x : Nilp5 R) :
    IsUnit (b - (x.c12 * e12 + x.c23 * e23 + x.c13 * e13 + x.c123 * (e12 * e23))) ∧
      Ring.inverse (b - (x.c12 * e12 + x.c23 * e23 + x.c13 * e13 + x.c123 * (e12 * e23))) =
        (Nilp5.invOfSub bInv x).eval e12 e23 e13 := by
  set n := x.c12 * e12 + x.c23 * e23 + x.c13 * e13 + x.c123 * (e12 * e23)
  have hn2 : n ^ 2 = (2 * x.c12 * x.c23) * (e12 * e23) := by
    dsimp only [n]
    linear_combination
      (x.c12 ^ 2) * h12 + (x.c23 ^ 2) * h23 + (x.c13 ^ 2) * h13 +
      (2 * x.c12 * x.c13) * h1213 + (2 * x.c23 * x.c13) * h1323 +
      (2 * x.c12 * x.c123 * e23) * h12 + (2 * x.c23 * x.c123 * e12) * h23 +
      (2 * x.c13 * x.c123 * e23) * h1213 + (x.c123 ^ 2 * e23 ^ 2) * h12
  have hn3 : n ^ 3 = 0 := by
    rw [pow_succ, hn2]
    dsimp only [n]
    linear_combination
      (2 * x.c12 ^ 2 * x.c23 * e23) * h12 +
      (2 * x.c12 * x.c23 ^ 2 * e12) * h23 +
      (2 * x.c12 * x.c23 * x.c13 * e23) * h1213 +
      (2 * x.c12 * x.c23 * x.c123 * e23 ^ 2) * h12
  obtain ⟨hu, hinv⟩ := isUnit_sub_of_pow_three_eq_zero hb hn3
  refine ⟨hu, ?_⟩
  rw [hinv, ← hbInv, hn2]
  dsimp only [n, Nilp5.eval, Nilp5.invOfSub]
  ring

private theorem isUnit_and_ringInverse_of_mul_eq_one {R : Type*} [CommRing R] {b bInv : R}
    (h : b * bInv = 1) : IsUnit b ∧ bInv = Ring.inverse b := by
  let u : Rˣ := ⟨b, bInv, h, (mul_comm _ _).trans h⟩
  refine ⟨⟨u, rfl⟩, ?_⟩
  have hu : (u : R) = b := rfl
  rw [← hu, Ring.inverse_unit]
  rfl

private theorem evenSmulOdd_e13_psi1 {F : Type*} [CommRing F] {n : ℕ}
    (χ₁ ψ₁ φ₂ : GrassmannOdd F n) :
    evenSmulOdd (grassmannOddMul χ₁ φ₂) ψ₁ = -evenSmulOdd (grassmannOddMul ψ₁ φ₂) χ₁ := by
  apply Subtype.ext
  simp only [evenSmulOdd_def, Submodule.coe_neg]
  rw [grassmannEven_comm (grassmannOddMul ψ₁ φ₂) χ₁]
  simp only [grassmannOddMul_def]
  calc ((χ₁ : ExteriorAlgebra F (Fin n → F)) * φ₂) * ψ₁
      = (χ₁ : ExteriorAlgebra F (Fin n → F)) *
          ((φ₂ : ExteriorAlgebra F (Fin n → F)) * ψ₁) := by rw [mul_assoc]
    _ = (χ₁ : ExteriorAlgebra F (Fin n → F)) *
          (-((ψ₁ : ExteriorAlgebra F (Fin n → F)) * φ₂)) := by
        rw [grassmannOdd_anticomm φ₂ ψ₁]
    _ = -((χ₁ : ExteriorAlgebra F (Fin n → F)) *
          ((ψ₁ : ExteriorAlgebra F (Fin n → F)) * φ₂)) := by rw [mul_neg]

private theorem evenSmulOdd_e13_psi2 {F : Type*} [CommRing F] {n : ℕ}
    (χ₁ ψ₂ φ₂ : GrassmannOdd F n) :
    evenSmulOdd (grassmannOddMul χ₁ φ₂) ψ₂ = -evenSmulOdd (grassmannOddMul χ₁ ψ₂) φ₂ := by
  apply Subtype.ext
  simp only [evenSmulOdd_def, grassmannOddMul_def, Submodule.coe_neg]
  calc ((χ₁ : ExteriorAlgebra F (Fin n → F)) * φ₂) * ψ₂
      = (χ₁ : ExteriorAlgebra F (Fin n → F)) *
          ((φ₂ : ExteriorAlgebra F (Fin n → F)) * ψ₂) := by rw [mul_assoc]
    _ = (χ₁ : ExteriorAlgebra F (Fin n → F)) *
          (-((ψ₂ : ExteriorAlgebra F (Fin n → F)) * φ₂)) := by
        rw [grassmannOdd_anticomm φ₂ ψ₂]
    _ = -(((χ₁ : ExteriorAlgebra F (Fin n → F)) * ψ₂) * φ₂) := by
        rw [mul_neg, ← mul_assoc]

private theorem nilp5_eval_smulOdd_chi1 {F : Type*} [Field F] [CharZero F] {n : ℕ}
    (χ₁ ψ₁ ψ₂ φ₂ : GrassmannOdd F n) (x : Nilp5 (GrassmannEven F n)) :
    evenSmulOdd
        (x.eval (grassmannOddMul χ₁ ψ₂) (grassmannOddMul ψ₁ φ₂) (grassmannOddMul χ₁ φ₂)) χ₁ =
      evenSmulOdd (x.c0 + x.c23 * grassmannOddMul ψ₁ φ₂) χ₁ := by
  dsimp only [Nilp5.eval]
  rw [mul_comm (grassmannOddMul χ₁ ψ₂) (grassmannOddMul ψ₁ φ₂)]
  simp only [evenSmulOdd_add_left, evenSmulOdd_mul, evenSmulOdd_grassmannOddMul_left,
    evenSmulOdd_zero_right, add_zero]

private theorem nilp5_eval_smulOdd_psi1 {F : Type*} [Field F] [CharZero F] {n : ℕ}
    (χ₁ ψ₁ ψ₂ φ₂ : GrassmannOdd F n) (x : Nilp5 (GrassmannEven F n)) :
    evenSmulOdd
        (x.eval (grassmannOddMul χ₁ ψ₂) (grassmannOddMul ψ₁ φ₂) (grassmannOddMul χ₁ φ₂)) ψ₁ =
      evenSmulOdd (x.c0 + x.c12 * grassmannOddMul χ₁ ψ₂) ψ₁ -
        evenSmulOdd (x.c13 * grassmannOddMul ψ₁ φ₂) χ₁ := by
  dsimp only [Nilp5.eval]
  have h13 := evenSmulOdd_e13_psi1 χ₁ ψ₁ φ₂
  simp only [evenSmulOdd_add_left, evenSmulOdd_mul, evenSmulOdd_grassmannOddMul_left,
    evenSmulOdd_zero_right, add_zero, h13, evenSmulOdd_neg_right]
  abel

private theorem nilp5_eval_smulOdd_psi2 {F : Type*} [Field F] [CharZero F] {n : ℕ}
    (χ₁ ψ₁ ψ₂ φ₂ : GrassmannOdd F n) (x : Nilp5 (GrassmannEven F n)) :
    evenSmulOdd
        (x.eval (grassmannOddMul χ₁ ψ₂) (grassmannOddMul ψ₁ φ₂) (grassmannOddMul χ₁ φ₂)) ψ₂ =
      evenSmulOdd (x.c0 + x.c23 * grassmannOddMul ψ₁ φ₂) ψ₂ -
        evenSmulOdd (x.c13 * grassmannOddMul χ₁ ψ₂) φ₂ := by
  dsimp only [Nilp5.eval]
  rw [mul_comm (grassmannOddMul χ₁ ψ₂) (grassmannOddMul ψ₁ φ₂)]
  have h13 := evenSmulOdd_e13_psi2 χ₁ ψ₂ φ₂
  simp only [evenSmulOdd_add_left, evenSmulOdd_mul, evenSmulOdd_grassmannOddMul_right,
    evenSmulOdd_zero_right, add_zero, h13, evenSmulOdd_neg_right]
  abel

private theorem nilp5_eval_smulOdd_phi2 {F : Type*} [Field F] [CharZero F] {n : ℕ}
    (χ₁ ψ₁ ψ₂ φ₂ : GrassmannOdd F n) (x : Nilp5 (GrassmannEven F n)) :
    evenSmulOdd
        (x.eval (grassmannOddMul χ₁ ψ₂) (grassmannOddMul ψ₁ φ₂) (grassmannOddMul χ₁ φ₂)) φ₂ =
      evenSmulOdd (x.c0 + x.c12 * grassmannOddMul χ₁ ψ₂) φ₂ := by
  dsimp only [Nilp5.eval]
  simp only [evenSmulOdd_add_left, evenSmulOdd_mul, evenSmulOdd_grassmannOddMul_right,
    evenSmulOdd_zero_right, add_zero]

end NilpotentCalculus

/-! ### Normal-form evaluation of the three-fold Yang--Baxter compositions -/

section CompositionNormalForms

private structure YBParams (R : Type*) where
  cab : R
  cbc : R
  cac : R
  s1 : R
  s2 : R
  u1 : R
  u2 : R
  P : R
  Q : R
  uP : R
  uQ : R

private noncomputable def mkYBParams {F : Type*} [CommRing F] {n : ℕ} (a b c : F)
    (x y z : GrassmannEven F n) : YBParams (GrassmannEven F n) :=
  let cab := algebraMap F (GrassmannEven F n) (a - b)
  let cbc := algebraMap F (GrassmannEven F n) (b - c)
  let cac := algebraMap F (GrassmannEven F n) (a - c)
  let s1 := x + y
  let s2 := y + z
  let P := s1 * s2 - cbc
  let Q := s1 * s2 + cab
  ⟨cab, cbc, cac, s1, s2, Ring.inverse s1, Ring.inverse s2, P, Q, Ring.inverse P, Ring.inverse Q⟩

private def lhsAl1 {R : Type*} [Ring R] (p : YBParams R) : Nilp5 R :=
  ⟨p.cbc * p.u2, 0, 0, 0, 0⟩

private def lhsDe1 {R : Type*} [Ring R] (p : YBParams R) : Nilp5 R :=
  ⟨p.cbc * p.u2, 0, p.cbc * p.u2 ^ 2, 0, 0⟩

private def lhsAl2 {R : Type*} [Ring R] (p : YBParams R) : Nilp5 R :=
  ⟨p.cac * p.s2 * p.uP, 0, p.cac * p.cbc * p.uP ^ 2, 0, 0⟩

private def lhsDe2 {R : Type*} [Ring R] (p : YBParams R) : Nilp5 R :=
  ⟨p.cac * p.s2 * p.uP, p.cac * p.s2 ^ 2 * p.uP ^ 2, p.cac * p.cbc * p.uP ^ 2,
   p.cac * p.cbc * p.s2 * p.uP ^ 2, 2 * p.cac * p.cbc * p.s2 * p.uP ^ 3⟩

private def lhsAl3 {R : Type*} [Ring R] (p : YBParams R) : Nilp5 R :=
  ⟨p.cab * p.u2 * p.uQ * p.P, -p.cab * p.cac * p.uQ ^ 2,
   -p.cab * p.cac * p.cbc * p.u2 ^ 2 * p.uQ ^ 2, -p.cab * p.cac * p.cbc * p.u2 * p.uQ ^ 2,
   -2 * p.cab * p.cac * p.cbc * p.u2 * p.uQ ^ 3⟩

private def lhsDe3 {R : Type*} [Ring R] (p : YBParams R) : Nilp5 R :=
  ⟨p.cab * p.u2 * p.uQ * p.P, -p.cab * p.cac * p.uQ ^ 2,
   p.cab * (p.u2 ^ 2 * p.uQ ^ 2 * p.P ^ 2 - p.cac * p.cbc * p.u2 ^ 2 * p.uQ ^ 2),
   -p.cab * p.cac * p.u2 * p.uQ ^ 2 * (p.cbc + p.P),
   -2 * p.cab * p.cac * p.u2 * p.uQ ^ 3 * (p.cbc + p.P)⟩

private def rhsBe1 {R : Type*} [Ring R] (p : YBParams R) : Nilp5 R :=
  ⟨p.cab * p.u1, 0, 0, 0, 0⟩

private def rhsEp1 {R : Type*} [Ring R] (p : YBParams R) : Nilp5 R :=
  ⟨p.cab * p.u1, p.cab * p.u1 ^ 2, 0, 0, 0⟩

private def rhsBe2 {R : Type*} [Ring R] (p : YBParams R) : Nilp5 R :=
  ⟨p.cac * p.s1 * p.uQ, -p.cab * p.cac * p.uQ ^ 2, 0, 0, 0⟩

private def rhsEp2 {R : Type*} [Ring R] (p : YBParams R) : Nilp5 R :=
  ⟨p.cac * p.s1 * p.uQ, -p.cab * p.cac * p.uQ ^ 2, p.cac * p.s1 ^ 2 * p.uQ ^ 2,
   -p.cab * p.cac * p.s1 * p.uQ ^ 2, -2 * p.cab * p.cac * p.s1 * p.uQ ^ 3⟩

private def rhsBe3 {R : Type*} [Ring R] (p : YBParams R) : Nilp5 R :=
  ⟨p.cbc * p.u1 * p.uP * p.Q, -p.cab * p.cac * p.cbc * p.u1 ^ 2 * p.uP ^ 2,
   p.cac * p.cbc * p.uP ^ 2, -p.cab * p.cac * p.cbc * p.u1 * p.uP ^ 2,
   -2 * p.cab * p.cac * p.cbc * p.u1 * p.uP ^ 3⟩

private def rhsEp3 {R : Type*} [Ring R] (p : YBParams R) : Nilp5 R :=
  ⟨p.cbc * p.u1 * p.uP * p.Q,
   p.cbc * (p.u1 ^ 2 * p.uP ^ 2 * p.Q ^ 2 - p.cab * p.cac * p.u1 ^ 2 * p.uP ^ 2),
   p.cac * p.cbc * p.uP ^ 2, p.cac * p.cbc * p.u1 * p.uP ^ 2 * (p.Q - p.cab),
   2 * p.cac * p.cbc * p.u1 * p.uP ^ 3 * (p.Q - p.cab)⟩

private theorem mkYBParams_rel {F : Type*} [CommRing F] {n : ℕ} (a b c : F)
    {x y z : GrassmannEven F n} (hs1 : IsUnit (x + y)) (hs2 : IsUnit (y + z))
    (hQ : IsUnit ((x + y) * (y + z) + algebraMap F (GrassmannEven F n) (a - b)))
    (hP : IsUnit ((x + y) * (y + z) - algebraMap F (GrassmannEven F n) (b - c))) :
    let p := mkYBParams a b c x y z
    p.s1 * p.u1 = 1 ∧ p.s2 * p.u2 = 1 ∧ p.P * p.uP = 1 ∧ p.Q * p.uQ = 1 ∧
      p.cac = p.cab + p.cbc := by
  refine ⟨Ring.mul_inverse_cancel _ hs1, Ring.mul_inverse_cancel _ hs2,
    Ring.mul_inverse_cancel _ hP, Ring.mul_inverse_cancel _ hQ, ?_⟩
  dsimp only [mkYBParams]
  rw [← map_add]
  congr 1
  ring

private theorem grassmannOddMul_nilp_rel {F : Type*} [Field F] [CharZero F] {n : ℕ}
    (χ₁ ψ₁ ψ₂ φ₂ : GrassmannOdd F n) :
    let e12 := grassmannOddMul χ₁ ψ₂
    let e23 := grassmannOddMul ψ₁ φ₂
    let e13 := grassmannOddMul χ₁ φ₂
    e12 * e12 = 0 ∧ e23 * e23 = 0 ∧ e13 * e13 = 0 ∧ e12 * e13 = 0 ∧ e13 * e23 = 0 :=
  ⟨by rw [← sq]; exact grassmannOddMul_sq χ₁ ψ₂,
   by rw [← sq]; exact grassmannOddMul_sq ψ₁ φ₂,
   by rw [← sq]; exact grassmannOddMul_sq χ₁ φ₂,
   grassmannOddMul_mul_grassmannOddMul_left χ₁ ψ₂ φ₂,
   grassmannOddMul_mul_grassmannOddMul_right χ₁ ψ₁ φ₂⟩

private theorem lhs_step_evals {F : Type*} [Field F] [CharZero F] {n : ℕ} (a b c : F)
    (p₁ p₂ p₃ : GrassmannState12 F n)
    (ht : (p₁, p₂, p₃) ∈ grassmannAdlerYBDomain F n a b c) :
    let p := mkYBParams a b c p₁.1 p₂.1 p₃.1
    let e12 := grassmannOddMul p₁.2.1 p₂.2.2
    let e23 := grassmannOddMul p₂.2.1 p₃.2.2
    let e13 := grassmannOddMul p₁.2.1 p₃.2.2
    let q₂ := (grassmannAdlerMap b c (p₂, p₃)).1
    let r₃ := (grassmannAdlerMap b c (p₂, p₃)).2
    let q₁ := (grassmannAdlerMap a c (p₁, r₃)).1
    IsUnit (p₁.1 + r₃.1) ∧ IsUnit (q₁.1 + q₂.1) ∧
      map12 (grassmannAdlerMap a b) (map13 (grassmannAdlerMap a c)
        (map23 (grassmannAdlerMap b c) (p₁, p₂, p₃))) =
      (((p₃.1 + (lhsDe1 p).eval e12 e23 e13 + (lhsDe3 p).eval e12 e23 e13,
          p₃.2.1 - evenSmulOdd (((lhsAl1 p).add (lhsAl3 p)).eval e12 e23 e13) p₂.2.1 +
            evenSmulOdd (((lhsAl3 p).mul (lhsAl2 p)).eval e12 e23 e13) p₁.2.1,
          p₃.2.2),
        (p₂.1 - (lhsDe1 p).eval e12 e23 e13 + (lhsDe2 p).eval e12 e23 e13 -
            (lhsDe3 p).eval e12 e23 e13,
          p₂.2.1 - evenSmulOdd ((lhsAl2 p).eval e12 e23 e13) p₁.2.1,
          p₂.2.2 + evenSmulOdd (((lhsAl1 p).add (lhsAl3 p)).eval e12 e23 e13) p₃.2.2),
        (p₁.1 - (lhsDe2 p).eval e12 e23 e13,
          p₁.2.1,
          p₁.2.2 + evenSmulOdd ((lhsAl2 p).eval e12 e23 e13) p₂.2.2 +
            evenSmulOdd (((lhsAl2 p).mul (lhsAl1 p)).eval e12 e23 e13) p₃.2.2))) := by
  rcases p₁ with ⟨x, χ₁, χ₂⟩
  rcases p₂ with ⟨y, ψ₁, ψ₂⟩
  rcases p₃ with ⟨z, φ₁, φ₂⟩
  rw [mem_grassmannAdlerYBDomain_iff] at ht
  rcases ht with ⟨hs1, hs2, hQ, hP⟩
  dsimp only
  set p := mkYBParams a b c x y z
  set e12 := grassmannOddMul χ₁ ψ₂
  set e23 := grassmannOddMul ψ₁ φ₂
  set e13 := grassmannOddMul χ₁ φ₂
  obtain ⟨h12, h23, h13, h1213, h1323⟩ := grassmannOddMul_nilp_rel χ₁ ψ₁ ψ₂ φ₂
  obtain ⟨hsu1, hsu2, hPuP, hQuQ, hcac⟩ := mkYBParams_rel a b c hs1 hs2 hQ hP
  have hP_def : p.P = p.s1 * p.s2 - p.cbc := rfl
  have hQ_def : p.Q = p.s1 * p.s2 + p.cab := rfl
  have hs1_def : p.s1 = x + y := rfl
  have hs2_def : p.s2 = y + z := rfl
  have hB2_mul : (p.u2 * p.P) * (p.s2 * p.uP) = 1 := by
    calc (p.u2 * p.P) * (p.s2 * p.uP) = (p.s2 * p.u2) * (p.P * p.uP) := by ring
      _ = 1 := by rw [hsu2, hPuP, mul_one]
  obtain ⟨hB2, hB2Inv⟩ := isUnit_and_ringInverse_of_mul_eq_one hB2_mul
  have hB3_mul : (p.s2 * p.uP * p.Q) * (p.u2 * p.uQ * p.P) = 1 := by
    calc (p.s2 * p.uP * p.Q) * (p.u2 * p.uQ * p.P)
        = (p.s2 * p.u2) * (p.P * p.uP) * (p.Q * p.uQ) := by ring
      _ = 1 := by rw [hsu2, hPuP, hQuQ, mul_one, mul_one]
  obtain ⟨hB3, hB3Inv⟩ := isUnit_and_ringInverse_of_mul_eq_one hB3_mul
  -- Step 1: S_{b,c}(p₂, p₃)
  have h_al1 : p.cbc * Ring.inverse (y + z) = (lhsAl1 p).eval e12 e23 e13 := by
    dsimp only [Nilp5.eval, lhsAl1]
    change p.cbc * p.u2 = p.cbc * p.u2 + 0 * e12 + 0 * e23 + 0 * e13 + 0 * (e12 * e23)
    ring
  have h_de1 : p.cbc * Ring.inverse (y + z - grassmannOddMul ψ₁ φ₂) =
      (lhsDe1 p).eval e12 e23 e13 := by
    have h := (Nilp5.isUnit_and_ringInverse_sub h12 h23 h13 h1213 h1323 hs2 rfl
      ⟨0, 0, 1, 0, 0⟩).2
    simp only [zero_mul, one_mul, zero_add, add_zero] at h
    rw [h]
    dsimp only [Nilp5.eval, Nilp5.invOfSub, lhsDe1]
    simp only [zero_mul, mul_zero, add_zero]
    change p.cbc * (p.u2 + p.u2 ^ 2 * 1 * e23) = p.cbc * p.u2 + p.cbc * p.u2 ^ 2 * e23
    ring
  -- Step 2: S_{a,c}(p₁, r₃)
  have hS2_eq : x + (y - (lhsDe1 p).eval e12 e23 e13) =
      p.u2 * p.P - (0 * e12 + (p.cbc * p.u2 ^ 2) * e23 + 0 * e13 + 0 * (e12 * e23)) := by
    dsimp only [Nilp5.eval, lhsDe1]
    linear_combination -hs1_def - p.u2 * hP_def - p.s1 * hsu2
  obtain ⟨hS2_unit, hS2_inv⟩ := Nilp5.isUnit_and_ringInverse_sub h12 h23 h13 h1213 h1323
    hB2 hB2Inv ⟨0, 0, p.cbc * p.u2 ^ 2, 0, 0⟩
  rw [← hS2_eq] at hS2_unit hS2_inv
  have h_al2 : p.cac * Ring.inverse (x + (y - (lhsDe1 p).eval e12 e23 e13)) =
      (lhsAl2 p).eval e12 e23 e13 := by
    rw [hS2_inv]
    dsimp only [Nilp5.eval, Nilp5.invOfSub, lhsAl2]
    linear_combination
      p.cac * p.cbc * p.uP ^ 2 * e23 * (p.s2 * p.u2 + 1) * hsu2
  have h_odd2 : grassmannOddMul χ₁ (ψ₂ + evenSmulOdd ((lhsAl1 p).eval e12 e23 e13) φ₂) =
      1 * e12 + 0 * e23 + (p.cbc * p.u2) * e13 + 0 * (e12 * e23) := by
    have hal1' : (lhsAl1 p).eval e12 e23 e13 = p.cbc * p.u2 := by
      dsimp only [Nilp5.eval, lhsAl1]; ring
    rw [hal1', grassmannOddMul_add_right, grassmannOddMul_evenSmulOdd_right]
    dsimp only [e12, e13]
    ring
  have hS2_odd_eq : (x + (y - (lhsDe1 p).eval e12 e23 e13)) -
      grassmannOddMul χ₁ (ψ₂ + evenSmulOdd ((lhsAl1 p).eval e12 e23 e13) φ₂) =
      p.u2 * p.P - (1 * e12 + (p.cbc * p.u2 ^ 2) * e23 + (p.cbc * p.u2) * e13 +
        0 * (e12 * e23)) := by
    rw [hS2_eq, h_odd2]
    ring
  obtain ⟨_, hS2_odd_inv⟩ := Nilp5.isUnit_and_ringInverse_sub h12 h23 h13 h1213 h1323
    hB2 hB2Inv ⟨0, 1, p.cbc * p.u2 ^ 2, p.cbc * p.u2, 0⟩
  rw [← hS2_odd_eq] at hS2_odd_inv
  have h_de2 : p.cac * Ring.inverse ((x + (y - (lhsDe1 p).eval e12 e23 e13)) -
      grassmannOddMul χ₁ (ψ₂ + evenSmulOdd ((lhsAl1 p).eval e12 e23 e13) φ₂)) =
      (lhsDe2 p).eval e12 e23 e13 := by
    rw [hS2_odd_inv]
    dsimp only [Nilp5.eval, Nilp5.invOfSub, lhsDe2]
    linear_combination
      p.cac * p.cbc * p.uP ^ 2 * e23 * (p.s2 * p.u2 + 1) * hsu2 +
      p.cac * p.cbc * p.s2 * p.uP ^ 2 * e13 * hsu2 +
      2 * p.cac * p.cbc * p.s2 * p.uP ^ 3 * (e12 * e23) * (p.s2 * p.u2 + 1) * hsu2
  -- Step 3: S_{a,b}(q₁, q₂)
  have hS3_eq : (y - (lhsDe1 p).eval e12 e23 e13 + (lhsDe2 p).eval e12 e23 e13) +
      (z + (lhsDe1 p).eval e12 e23 e13) =
      p.s2 * p.uP * p.Q - ((-(lhsDe2 p).c12) * e12 + (-(lhsDe2 p).c23) * e23 +
        (-(lhsDe2 p).c13) * e13 + (-(lhsDe2 p).c123) * (e12 * e23)) := by
    have hsum : (y - (lhsDe1 p).eval e12 e23 e13 + (lhsDe2 p).eval e12 e23 e13) +
        (z + (lhsDe1 p).eval e12 e23 e13) = p.s2 + (lhsDe2 p).eval e12 e23 e13 := by
      dsimp only [p, mkYBParams]; ring
    rw [hsum]
    dsimp only [Nilp5.eval, lhsDe2]
    linear_combination
      -p.s2 * p.uP * (hQ_def - hP_def - hcac) - p.s2 * hPuP
  obtain ⟨hS3_unit, hS3_inv⟩ := Nilp5.isUnit_and_ringInverse_sub h12 h23 h13 h1213 h1323
    hB3 hB3Inv ⟨0, -(lhsDe2 p).c12, -(lhsDe2 p).c23, -(lhsDe2 p).c13, -(lhsDe2 p).c123⟩
  rw [← hS3_eq] at hS3_unit hS3_inv
  have h_al3 : p.cab * Ring.inverse ((y - (lhsDe1 p).eval e12 e23 e13 +
      (lhsDe2 p).eval e12 e23 e13) + (z + (lhsDe1 p).eval e12 e23 e13)) =
      (lhsAl3 p).eval e12 e23 e13 := by
    rw [hS3_inv]
    dsimp only [Nilp5.eval, Nilp5.invOfSub, lhsAl3, lhsDe2]
    linear_combination
      -p.cab * p.cac * p.uQ ^ 2 * e12 * ((p.s2 * p.u2 + 1) * (p.P * p.uP) ^ 2 * hsu2 +
        (p.P * p.uP + 1) * hPuP) -
      p.cab * p.cac * p.cbc * p.u2 ^ 2 * p.uQ ^ 2 * e23 * (p.P * p.uP + 1) * hPuP -
      p.cab * p.cac * p.cbc * p.u2 * p.uQ ^ 2 * e13 * ((p.P * p.uP) ^ 2 * hsu2 +
        (p.P * p.uP + 1) * hPuP) -
      2 * p.cab * p.cac * p.cbc * p.u2 * p.uP * p.uQ ^ 3 * p.Q * (e12 * e23) *
        ((p.P * p.uP) ^ 2 * hsu2 + (p.P * p.uP + 1) * hPuP) +
      2 * p.cab * p.cac ^ 2 * p.cbc * p.u2 * p.uP * p.uQ ^ 3 * (e12 * e23) *
        ((p.s2 * p.u2 + 1) * (p.P * p.uP) ^ 3 * hsu2 +
          ((p.P * p.uP) ^ 2 + p.P * p.uP + 1) * hPuP) +
      2 * p.cab * p.cac * p.cbc * p.u2 * p.uQ ^ 3 * (e12 * e23) *
        (-p.uP * (hQ_def - hP_def - hcac) - hPuP) +
      2 * p.cab * p.cac * p.cbc * p.u2 ^ 2 * p.uQ ^ 2 * p.s2 * p.P ^ 2 * p.uP ^ 3 *
        (e12 * e23) * hQuQ
  have h_odd3 : grassmannOddMul (ψ₁ - evenSmulOdd ((lhsAl2 p).eval e12 e23 e13) χ₁) φ₂ =
      0 * e12 + 1 * e23 + (-(p.cac * p.s2 * p.uP)) * e13 + 0 * (e12 * e23) := by
    rw [grassmannOddMul_sub_left, grassmannOddMul_evenSmulOdd_left]
    dsimp only [Nilp5.eval, lhsAl2, e23, e13]
    linear_combination -(p.cac * p.cbc * p.uP ^ 2) * h1323
  have hS3_odd_eq : ((y - (lhsDe1 p).eval e12 e23 e13 + (lhsDe2 p).eval e12 e23 e13) +
      (z + (lhsDe1 p).eval e12 e23 e13)) -
      grassmannOddMul (ψ₁ - evenSmulOdd ((lhsAl2 p).eval e12 e23 e13) χ₁) φ₂ =
      p.s2 * p.uP * p.Q - ((-(lhsDe2 p).c12) * e12 + (-(lhsDe2 p).c23 + 1) * e23 +
        (-(lhsDe2 p).c13 - p.cac * p.s2 * p.uP) * e13 + (-(lhsDe2 p).c123) * (e12 * e23)) := by
    rw [hS3_eq, h_odd3]
    ring
  obtain ⟨_, hS3_odd_inv⟩ := Nilp5.isUnit_and_ringInverse_sub h12 h23 h13 h1213 h1323
    hB3 hB3Inv ⟨0, -(lhsDe2 p).c12, -(lhsDe2 p).c23 + 1,
      -(lhsDe2 p).c13 - p.cac * p.s2 * p.uP, -(lhsDe2 p).c123⟩
  rw [← hS3_odd_eq] at hS3_odd_inv
  have h_de3 : p.cab * Ring.inverse (((y - (lhsDe1 p).eval e12 e23 e13 +
      (lhsDe2 p).eval e12 e23 e13) + (z + (lhsDe1 p).eval e12 e23 e13)) -
      grassmannOddMul (ψ₁ - evenSmulOdd ((lhsAl2 p).eval e12 e23 e13) χ₁) φ₂) =
      (lhsDe3 p).eval e12 e23 e13 := by
    rw [hS3_odd_inv]
    dsimp only [Nilp5.eval, Nilp5.invOfSub, lhsDe3, lhsDe2]
    linear_combination
      -p.cab * p.cac * p.uQ ^ 2 * e12 * ((p.s2 * p.u2 + 1) * (p.P * p.uP) ^ 2 * hsu2 +
        (p.P * p.uP + 1) * hPuP) -
      p.cab * p.cac * p.cbc * p.u2 ^ 2 * p.uQ ^ 2 * e23 * (p.P * p.uP + 1) * hPuP -
      p.cab * p.cac * p.cbc * p.u2 * p.uQ ^ 2 * e13 * ((p.P * p.uP) ^ 2 * hsu2 +
        (p.P * p.uP + 1) * hPuP) -
      p.cab * p.cac * p.u2 * p.uQ ^ 2 * p.P * e13 * (p.P * p.uP * hsu2 + hPuP) -
      2 * p.cab * p.cac * p.cbc * p.u2 * p.uP * p.uQ ^ 3 * p.Q * (e12 * e23) *
        ((p.P * p.uP) ^ 2 * hsu2 + (p.P * p.uP + 1) * hPuP) +
      2 * p.cab * p.cac ^ 2 * p.cbc * p.u2 * p.uP * p.uQ ^ 3 * (e12 * e23) *
        ((p.s2 * p.u2 + 1) * (p.P * p.uP) ^ 3 * hsu2 +
          ((p.P * p.uP) ^ 2 + p.P * p.uP + 1) * hPuP) +
      2 * p.cab * p.cac * p.cbc * p.u2 * p.uQ ^ 3 * (e12 * e23) *
        (-p.uP * (hQ_def - hP_def - hcac) - hPuP) +
      2 * p.cab * p.cac * p.cbc * p.u2 ^ 2 * p.uQ ^ 2 * p.s2 * p.P ^ 2 * p.uP ^ 3 *
        (e12 * e23) * hQuQ -
      2 * p.cab * p.cac * p.u2 * p.uQ ^ 3 * p.P * (e12 * e23) *
        ((p.s2 * p.u2 + 1) * (p.P * p.uP) ^ 2 * hsu2 + (p.P * p.uP + 1) * hPuP)
  have h_step1 : grassmannAdlerMap b c ((y, ψ₁, ψ₂), (z, φ₁, φ₂)) =
      ((z + (lhsDe1 p).eval e12 e23 e13,
          φ₁ - evenSmulOdd ((lhsAl1 p).eval e12 e23 e13) ψ₁, φ₂),
       (y - (lhsDe1 p).eval e12 e23 e13,
          ψ₁, ψ₂ + evenSmulOdd ((lhsAl1 p).eval e12 e23 e13) φ₂)) := by
    rw [grassmannAdlerMap_def]; dsimp only
    change ((z + p.cbc * Ring.inverse (y + z - grassmannOddMul ψ₁ φ₂),
        φ₁ - evenSmulOdd (p.cbc * Ring.inverse (y + z)) ψ₁, φ₂),
      (y - p.cbc * Ring.inverse (y + z - grassmannOddMul ψ₁ φ₂),
        ψ₁, ψ₂ + evenSmulOdd (p.cbc * Ring.inverse (y + z)) φ₂)) = _
    rw [h_al1, h_de1]
  have h_step2 : grassmannAdlerMap a c ((x, χ₁, χ₂),
      (y - (lhsDe1 p).eval e12 e23 e13, ψ₁, ψ₂ + evenSmulOdd ((lhsAl1 p).eval e12 e23 e13) φ₂)) =
      ((y - (lhsDe1 p).eval e12 e23 e13 + (lhsDe2 p).eval e12 e23 e13,
          ψ₁ - evenSmulOdd ((lhsAl2 p).eval e12 e23 e13) χ₁,
          ψ₂ + evenSmulOdd ((lhsAl1 p).eval e12 e23 e13) φ₂),
       (x - (lhsDe2 p).eval e12 e23 e13,
          χ₁,
          χ₂ + evenSmulOdd ((lhsAl2 p).eval e12 e23 e13)
            (ψ₂ + evenSmulOdd ((lhsAl1 p).eval e12 e23 e13) φ₂))) := by
    rw [grassmannAdlerMap_def]; dsimp only
    change ((y - (lhsDe1 p).eval e12 e23 e13 +
        p.cac * Ring.inverse ((x + (y - (lhsDe1 p).eval e12 e23 e13)) -
          grassmannOddMul χ₁ (ψ₂ + evenSmulOdd ((lhsAl1 p).eval e12 e23 e13) φ₂)),
        ψ₁ - evenSmulOdd (p.cac * Ring.inverse (x + (y - (lhsDe1 p).eval e12 e23 e13))) χ₁,
        ψ₂ + evenSmulOdd ((lhsAl1 p).eval e12 e23 e13) φ₂),
      (x - p.cac * Ring.inverse ((x + (y - (lhsDe1 p).eval e12 e23 e13)) -
          grassmannOddMul χ₁ (ψ₂ + evenSmulOdd ((lhsAl1 p).eval e12 e23 e13) φ₂)),
        χ₁,
        χ₂ + evenSmulOdd (p.cac * Ring.inverse (x + (y - (lhsDe1 p).eval e12 e23 e13)))
          (ψ₂ + evenSmulOdd ((lhsAl1 p).eval e12 e23 e13) φ₂))) = _
    rw [h_al2, h_de2]
  refine ⟨?_, ?_, ?_⟩
  · rw [h_step1]
    exact hS2_unit
  · simp only [h_step1, h_step2]
    exact hS3_unit
  · simp only [map23_apply, map13_apply, map12_apply, h_step1, h_step2]
    rw [grassmannAdlerMap_def]; dsimp only
    change ((z + Nilp5.eval e12 e23 e13 (lhsDe1 p) +
          p.cab * Ring.inverse ((y - Nilp5.eval e12 e23 e13 (lhsDe1 p) +
            Nilp5.eval e12 e23 e13 (lhsDe2 p) + (z + Nilp5.eval e12 e23 e13 (lhsDe1 p))) -
            grassmannOddMul (ψ₁ - evenSmulOdd (Nilp5.eval e12 e23 e13 (lhsAl2 p)) χ₁) φ₂),
        φ₁ - evenSmulOdd (Nilp5.eval e12 e23 e13 (lhsAl1 p)) ψ₁ -
          evenSmulOdd (p.cab * Ring.inverse (y - Nilp5.eval e12 e23 e13 (lhsDe1 p) +
            Nilp5.eval e12 e23 e13 (lhsDe2 p) + (z + Nilp5.eval e12 e23 e13 (lhsDe1 p))))
            (ψ₁ - evenSmulOdd (Nilp5.eval e12 e23 e13 (lhsAl2 p)) χ₁),
        φ₂),
      (y - Nilp5.eval e12 e23 e13 (lhsDe1 p) + Nilp5.eval e12 e23 e13 (lhsDe2 p) -
          p.cab * Ring.inverse ((y - Nilp5.eval e12 e23 e13 (lhsDe1 p) +
            Nilp5.eval e12 e23 e13 (lhsDe2 p) + (z + Nilp5.eval e12 e23 e13 (lhsDe1 p))) -
            grassmannOddMul (ψ₁ - evenSmulOdd (Nilp5.eval e12 e23 e13 (lhsAl2 p)) χ₁) φ₂),
        ψ₁ - evenSmulOdd (Nilp5.eval e12 e23 e13 (lhsAl2 p)) χ₁,
        ψ₂ + evenSmulOdd (Nilp5.eval e12 e23 e13 (lhsAl1 p)) φ₂ +
          evenSmulOdd (p.cab * Ring.inverse (y - Nilp5.eval e12 e23 e13 (lhsDe1 p) +
            Nilp5.eval e12 e23 e13 (lhsDe2 p) + (z + Nilp5.eval e12 e23 e13 (lhsDe1 p))))
            φ₂),
      x - Nilp5.eval e12 e23 e13 (lhsDe2 p), χ₁,
      χ₂ + evenSmulOdd (Nilp5.eval e12 e23 e13 (lhsAl2 p))
        (ψ₂ + evenSmulOdd (Nilp5.eval e12 e23 e13 (lhsAl1 p)) φ₂)) = _
    rw [h_al3, h_de3]
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl))
      (Prod.ext (Prod.ext ?_ (Prod.ext rfl ?_)) (Prod.ext rfl (Prod.ext rfl ?_)))
    · ring
    · exact Subtype.ext (by
        dsimp only [e12, e23, e13]
        push_cast
        simp only [Nilp5.eval_add, Nilp5.eval_mul h12 h23 h13 h1213 h1323, evenSmulOdd_def]
        push_cast
        simp only [evenSmulOdd_def, mul_add, add_mul, mul_assoc, sub_eq_add_neg, mul_neg]
        abel)
    · ring
    · exact Subtype.ext (by
        dsimp only [e12, e23, e13]
        push_cast
        simp only [Nilp5.eval_add, evenSmulOdd_def]
        push_cast
        simp only [add_mul, add_assoc])
    · exact Subtype.ext (by
        dsimp only [e12, e23, e13]
        push_cast
        simp only [Nilp5.eval_mul h12 h23 h13 h1213 h1323, evenSmulOdd_def]
        push_cast
        simp only [evenSmulOdd_def, mul_add, mul_assoc, add_assoc])

private theorem rhs_step_evals {F : Type*} [Field F] [CharZero F] {n : ℕ} (a b c : F)
    (p₁ p₂ p₃ : GrassmannState12 F n)
    (ht : (p₁, p₂, p₃) ∈ grassmannAdlerYBDomain F n a b c) :
    let p := mkYBParams a b c p₁.1 p₂.1 p₃.1
    let e12 := grassmannOddMul p₁.2.1 p₂.2.2
    let e23 := grassmannOddMul p₂.2.1 p₃.2.2
    let e13 := grassmannOddMul p₁.2.1 p₃.2.2
    let p'₁ := (grassmannAdlerMap a b (p₁, p₂)).1
    let q'₂ := (grassmannAdlerMap a b (p₁, p₂)).2
    let r'₃ := (grassmannAdlerMap a c (p'₁, p₃)).2
    IsUnit (p'₁.1 + p₃.1) ∧ IsUnit (q'₂.1 + r'₃.1) ∧
      map23 (grassmannAdlerMap b c) (map13 (grassmannAdlerMap a c)
        (map12 (grassmannAdlerMap a b) (p₁, p₂, p₃))) =
      (((p₃.1 + (rhsEp2 p).eval e12 e23 e13,
          p₃.2.1 - evenSmulOdd ((rhsBe2 p).eval e12 e23 e13) p₂.2.1 +
            evenSmulOdd (((rhsBe2 p).mul (rhsBe1 p)).eval e12 e23 e13) p₁.2.1,
          p₃.2.2),
        (p₂.1 + (rhsEp1 p).eval e12 e23 e13 - (rhsEp2 p).eval e12 e23 e13 +
            (rhsEp3 p).eval e12 e23 e13,
          p₂.2.1 - evenSmulOdd (((rhsBe1 p).add (rhsBe3 p)).eval e12 e23 e13) p₁.2.1,
          p₂.2.2 + evenSmulOdd ((rhsBe2 p).eval e12 e23 e13) p₃.2.2),
        (p₁.1 - (rhsEp1 p).eval e12 e23 e13 - (rhsEp3 p).eval e12 e23 e13,
          p₁.2.1,
          p₁.2.2 + evenSmulOdd (((rhsBe1 p).add (rhsBe3 p)).eval e12 e23 e13) p₂.2.2 +
            evenSmulOdd (((rhsBe3 p).mul (rhsBe2 p)).eval e12 e23 e13) p₃.2.2))) := by
  rcases p₁ with ⟨x, χ₁, χ₂⟩
  rcases p₂ with ⟨y, ψ₁, ψ₂⟩
  rcases p₃ with ⟨z, φ₁, φ₂⟩
  rw [mem_grassmannAdlerYBDomain_iff] at ht
  rcases ht with ⟨hs1, hs2, hQ, hP⟩
  dsimp only
  set p := mkYBParams a b c x y z
  set e12 := grassmannOddMul χ₁ ψ₂
  set e23 := grassmannOddMul ψ₁ φ₂
  set e13 := grassmannOddMul χ₁ φ₂
  obtain ⟨h12, h23, h13, h1213, h1323⟩ := grassmannOddMul_nilp_rel χ₁ ψ₁ ψ₂ φ₂
  obtain ⟨hsu1, hsu2, hPuP, hQuQ, hcac⟩ := mkYBParams_rel a b c hs1 hs2 hQ hP
  have hP_def : p.P = p.s1 * p.s2 - p.cbc := rfl
  have hQ_def : p.Q = p.s1 * p.s2 + p.cab := rfl
  have hs1_def : p.s1 = x + y := rfl
  have hs2_def : p.s2 = y + z := rfl
  have hD2_mul : (p.u1 * p.Q) * (p.s1 * p.uQ) = 1 := by
    calc (p.u1 * p.Q) * (p.s1 * p.uQ) = (p.s1 * p.u1) * (p.Q * p.uQ) := by ring
      _ = 1 := by rw [hsu1, hQuQ, mul_one]
  obtain ⟨hD2, hD2Inv⟩ := isUnit_and_ringInverse_of_mul_eq_one hD2_mul
  have hD3_mul : (p.s1 * p.uQ * p.P) * (p.u1 * p.uP * p.Q) = 1 := by
    calc (p.s1 * p.uQ * p.P) * (p.u1 * p.uP * p.Q)
        = (p.s1 * p.u1) * (p.P * p.uP) * (p.Q * p.uQ) := by ring
      _ = 1 := by rw [hsu1, hPuP, hQuQ, mul_one, mul_one]
  obtain ⟨hD3, hD3Inv⟩ := isUnit_and_ringInverse_of_mul_eq_one hD3_mul
  -- Step 1: S_{a,b}(p₁, p₂)
  have h_be1 : p.cab * Ring.inverse (x + y) = (rhsBe1 p).eval e12 e23 e13 := by
    dsimp only [Nilp5.eval, rhsBe1]
    change p.cab * p.u1 = p.cab * p.u1 + 0 * e12 + 0 * e23 + 0 * e13 + 0 * (e12 * e23)
    ring
  have h_ep1 : p.cab * Ring.inverse (x + y - grassmannOddMul χ₁ ψ₂) =
      (rhsEp1 p).eval e12 e23 e13 := by
    have h := (Nilp5.isUnit_and_ringInverse_sub h12 h23 h13 h1213 h1323 hs1 rfl
      ⟨0, 1, 0, 0, 0⟩).2
    simp only [zero_mul, one_mul, add_zero] at h
    rw [h]
    dsimp only [Nilp5.eval, Nilp5.invOfSub, rhsEp1]
    simp only [zero_mul, mul_zero, add_zero]
    change p.cab * (p.u1 + p.u1 ^ 2 * 1 * e12) = p.cab * p.u1 + p.cab * p.u1 ^ 2 * e12
    ring
  -- Step 2: S_{a,c}(p'₁, p₃)
  have hT2_eq : y + (rhsEp1 p).eval e12 e23 e13 + z =
      p.u1 * p.Q - ((-p.cab * p.u1 ^ 2) * e12 + 0 * e23 + 0 * e13 + 0 * (e12 * e23)) := by
    dsimp only [Nilp5.eval, rhsEp1]
    linear_combination -hs2_def - p.u1 * hQ_def - p.s2 * hsu1
  obtain ⟨hT2_unit, hT2_inv⟩ := Nilp5.isUnit_and_ringInverse_sub h12 h23 h13 h1213 h1323
    hD2 hD2Inv ⟨0, -p.cab * p.u1 ^ 2, 0, 0, 0⟩
  rw [← hT2_eq] at hT2_unit hT2_inv
  have h_be2 : p.cac * Ring.inverse (y + (rhsEp1 p).eval e12 e23 e13 + z) =
      (rhsBe2 p).eval e12 e23 e13 := by
    rw [hT2_inv]
    dsimp only [Nilp5.eval, Nilp5.invOfSub, rhsBe2]
    linear_combination
      -p.cab * p.cac * p.uQ ^ 2 * e12 * (p.s1 * p.u1 + 1) * hsu1
  have h_odd2 : grassmannOddMul (ψ₁ - evenSmulOdd ((rhsBe1 p).eval e12 e23 e13) χ₁) φ₂ =
      0 * e12 + 1 * e23 + (-p.cab * p.u1) * e13 + 0 * (e12 * e23) := by
    have hbe1' : (rhsBe1 p).eval e12 e23 e13 = p.cab * p.u1 := by
      dsimp only [Nilp5.eval, rhsBe1]; ring
    rw [hbe1', grassmannOddMul_sub_left, grassmannOddMul_evenSmulOdd_left]
    dsimp only [e23, e13]
    ring
  have hT2_odd_eq : (y + (rhsEp1 p).eval e12 e23 e13 + z) -
      grassmannOddMul (ψ₁ - evenSmulOdd ((rhsBe1 p).eval e12 e23 e13) χ₁) φ₂ =
      p.u1 * p.Q - ((-p.cab * p.u1 ^ 2) * e12 + 1 * e23 + (-p.cab * p.u1) * e13 +
        0 * (e12 * e23)) := by
    rw [hT2_eq, h_odd2]
    ring
  obtain ⟨_, hT2_odd_inv⟩ := Nilp5.isUnit_and_ringInverse_sub h12 h23 h13 h1213 h1323
    hD2 hD2Inv ⟨0, -p.cab * p.u1 ^ 2, 1, -p.cab * p.u1, 0⟩
  rw [← hT2_odd_eq] at hT2_odd_inv
  have h_ep2 : p.cac * Ring.inverse ((y + (rhsEp1 p).eval e12 e23 e13 + z) -
      grassmannOddMul (ψ₁ - evenSmulOdd ((rhsBe1 p).eval e12 e23 e13) χ₁) φ₂) =
      (rhsEp2 p).eval e12 e23 e13 := by
    rw [hT2_odd_inv]
    dsimp only [Nilp5.eval, Nilp5.invOfSub, rhsEp2]
    linear_combination
      -p.cab * p.cac * p.uQ ^ 2 * e12 * (p.s1 * p.u1 + 1) * hsu1 -
      p.cab * p.cac * p.s1 * p.uQ ^ 2 * e13 * hsu1 -
      2 * p.cab * p.cac * p.s1 * p.uQ ^ 3 * (e12 * e23) * (p.s1 * p.u1 + 1) * hsu1
  -- Step 3: S_{b,c}(q'₂, r'₃)
  have hT3_eq : (x - (rhsEp1 p).eval e12 e23 e13) +
      (y + (rhsEp1 p).eval e12 e23 e13 - (rhsEp2 p).eval e12 e23 e13) =
      p.s1 * p.uQ * p.P - ((rhsEp2 p).c12 * e12 + (rhsEp2 p).c23 * e23 +
        (rhsEp2 p).c13 * e13 + (rhsEp2 p).c123 * (e12 * e23)) := by
    have hsum : (x - (rhsEp1 p).eval e12 e23 e13) +
        (y + (rhsEp1 p).eval e12 e23 e13 - (rhsEp2 p).eval e12 e23 e13) =
        p.s1 - (rhsEp2 p).eval e12 e23 e13 := by
      dsimp only [p, mkYBParams]; ring
    rw [hsum]
    dsimp only [Nilp5.eval, rhsEp2]
    linear_combination
      p.s1 * p.uQ * (hQ_def - hP_def - hcac) - p.s1 * hQuQ
  obtain ⟨hT3_unit, hT3_inv⟩ := Nilp5.isUnit_and_ringInverse_sub h12 h23 h13 h1213 h1323
    hD3 hD3Inv ⟨0, (rhsEp2 p).c12, (rhsEp2 p).c23, (rhsEp2 p).c13, (rhsEp2 p).c123⟩
  rw [← hT3_eq] at hT3_unit hT3_inv
  have h_be3 : p.cbc * Ring.inverse ((x - (rhsEp1 p).eval e12 e23 e13) +
      (y + (rhsEp1 p).eval e12 e23 e13 - (rhsEp2 p).eval e12 e23 e13)) =
      (rhsBe3 p).eval e12 e23 e13 := by
    rw [hT3_inv]
    dsimp only [Nilp5.eval, Nilp5.invOfSub, rhsBe3, rhsEp2]
    linear_combination
      -p.cab * p.cac * p.cbc * p.u1 ^ 2 * p.uP ^ 2 * e12 * (p.Q * p.uQ + 1) * hQuQ +
      p.cac * p.cbc * p.uP ^ 2 * e23 * ((p.s1 * p.u1 + 1) * (p.Q * p.uQ) ^ 2 * hsu1 +
        (p.Q * p.uQ + 1) * hQuQ) -
      p.cab * p.cac * p.cbc * p.u1 * p.uP ^ 2 * e13 * ((p.Q * p.uQ) ^ 2 * hsu1 +
        (p.Q * p.uQ + 1) * hQuQ) -
      2 * p.cab * p.cac * p.cbc * p.u1 * p.uP ^ 3 * p.P * p.uQ * (e12 * e23) *
        ((p.Q * p.uQ) ^ 2 * hsu1 + (p.Q * p.uQ + 1) * hQuQ) -
      2 * p.cab * p.cac ^ 2 * p.cbc * p.u1 * p.uP ^ 3 * p.uQ * (e12 * e23) *
        ((p.s1 * p.u1 + 1) * (p.Q * p.uQ) ^ 3 * hsu1 +
          ((p.Q * p.uQ) ^ 2 + p.Q * p.uQ + 1) * hQuQ) +
      2 * p.cab * p.cac * p.cbc * p.u1 * p.uP ^ 3 * (e12 * e23) *
        (p.uQ * (hQ_def - hP_def - hcac) - hQuQ) +
      2 * p.cbc * p.u1 ^ 2 * p.uP ^ 2 * p.Q ^ 2 * p.cab * p.cac * p.uQ ^ 3 * p.s1 *
        (e12 * e23) * hPuP
  have h_odd3 : grassmannOddMul χ₁ (ψ₂ + evenSmulOdd ((rhsBe2 p).eval e12 e23 e13) φ₂) =
      1 * e12 + 0 * e23 + (p.cac * p.s1 * p.uQ) * e13 + 0 * (e12 * e23) := by
    rw [grassmannOddMul_add_right, grassmannOddMul_evenSmulOdd_right]
    dsimp only [Nilp5.eval, rhsBe2, e12, e13]
    linear_combination -(p.cab * p.cac * p.uQ ^ 2) * h1213
  have hT3_odd_eq : ((x - (rhsEp1 p).eval e12 e23 e13) +
      (y + (rhsEp1 p).eval e12 e23 e13 - (rhsEp2 p).eval e12 e23 e13)) -
      grassmannOddMul χ₁ (ψ₂ + evenSmulOdd ((rhsBe2 p).eval e12 e23 e13) φ₂) =
      p.s1 * p.uQ * p.P - (((rhsEp2 p).c12 + 1) * e12 + (rhsEp2 p).c23 * e23 +
        ((rhsEp2 p).c13 + p.cac * p.s1 * p.uQ) * e13 + (rhsEp2 p).c123 * (e12 * e23)) := by
    rw [hT3_eq, h_odd3]
    ring
  obtain ⟨_, hT3_odd_inv⟩ := Nilp5.isUnit_and_ringInverse_sub h12 h23 h13 h1213 h1323
    hD3 hD3Inv ⟨0, (rhsEp2 p).c12 + 1, (rhsEp2 p).c23,
      (rhsEp2 p).c13 + p.cac * p.s1 * p.uQ, (rhsEp2 p).c123⟩
  rw [← hT3_odd_eq] at hT3_odd_inv
  have h_ep3 : p.cbc * Ring.inverse (((x - (rhsEp1 p).eval e12 e23 e13) +
      (y + (rhsEp1 p).eval e12 e23 e13 - (rhsEp2 p).eval e12 e23 e13)) -
      grassmannOddMul χ₁ (ψ₂ + evenSmulOdd ((rhsBe2 p).eval e12 e23 e13) φ₂)) =
      (rhsEp3 p).eval e12 e23 e13 := by
    rw [hT3_odd_inv]
    dsimp only [Nilp5.eval, Nilp5.invOfSub, rhsEp3, rhsEp2]
    linear_combination
      -p.cab * p.cac * p.cbc * p.u1 ^ 2 * p.uP ^ 2 * e12 * (p.Q * p.uQ + 1) * hQuQ +
      p.cac * p.cbc * p.uP ^ 2 * e23 * ((p.s1 * p.u1 + 1) * (p.Q * p.uQ) ^ 2 * hsu1 +
        (p.Q * p.uQ + 1) * hQuQ) -
      p.cab * p.cac * p.cbc * p.u1 * p.uP ^ 2 * e13 * ((p.Q * p.uQ) ^ 2 * hsu1 +
        (p.Q * p.uQ + 1) * hQuQ) +
      p.cac * p.cbc * p.u1 * p.uP ^ 2 * p.Q * e13 * (p.Q * p.uQ * hsu1 + hQuQ) -
      2 * p.cab * p.cac * p.cbc * p.u1 * p.uP ^ 3 * p.P * p.uQ * (e12 * e23) *
        ((p.Q * p.uQ) ^ 2 * hsu1 + (p.Q * p.uQ + 1) * hQuQ) -
      2 * p.cab * p.cac ^ 2 * p.cbc * p.u1 * p.uP ^ 3 * p.uQ * (e12 * e23) *
        ((p.s1 * p.u1 + 1) * (p.Q * p.uQ) ^ 3 * hsu1 +
          ((p.Q * p.uQ) ^ 2 + p.Q * p.uQ + 1) * hQuQ) +
      2 * p.cab * p.cac * p.cbc * p.u1 * p.uP ^ 3 * (e12 * e23) *
        (p.uQ * (hQ_def - hP_def - hcac) - hQuQ) +
      2 * p.cac * p.cbc * p.u1 * p.uP ^ 3 * p.Q * (e12 * e23) *
        ((p.s1 * p.u1 + 1) * (p.Q * p.uQ) ^ 2 * hsu1 + (p.Q * p.uQ + 1) * hQuQ) +
      2 * p.cbc * p.u1 ^ 2 * p.uP ^ 2 * p.Q ^ 2 * p.cab * p.cac * p.uQ ^ 3 * p.s1 *
        (e12 * e23) * hPuP
  have h_step1 : grassmannAdlerMap a b ((x, χ₁, χ₂), (y, ψ₁, ψ₂)) =
      ((y + (rhsEp1 p).eval e12 e23 e13,
          ψ₁ - evenSmulOdd ((rhsBe1 p).eval e12 e23 e13) χ₁, ψ₂),
       (x - (rhsEp1 p).eval e12 e23 e13,
          χ₁, χ₂ + evenSmulOdd ((rhsBe1 p).eval e12 e23 e13) ψ₂)) := by
    rw [grassmannAdlerMap_def]; dsimp only
    change ((y + p.cab * Ring.inverse (x + y - grassmannOddMul χ₁ ψ₂),
          ψ₁ - evenSmulOdd (p.cab * Ring.inverse (x + y)) χ₁, ψ₂),
        (x - p.cab * Ring.inverse (x + y - grassmannOddMul χ₁ ψ₂),
          χ₁, χ₂ + evenSmulOdd (p.cab * Ring.inverse (x + y)) ψ₂)) = _
    rw [h_be1, h_ep1]
  have h_step2 : grassmannAdlerMap a c
      ((y + (rhsEp1 p).eval e12 e23 e13, ψ₁ - evenSmulOdd ((rhsBe1 p).eval e12 e23 e13) χ₁, ψ₂),
       (z, φ₁, φ₂)) =
      ((z + (rhsEp2 p).eval e12 e23 e13,
          φ₁ - evenSmulOdd ((rhsBe2 p).eval e12 e23 e13)
            (ψ₁ - evenSmulOdd ((rhsBe1 p).eval e12 e23 e13) χ₁),
          φ₂),
       (y + (rhsEp1 p).eval e12 e23 e13 - (rhsEp2 p).eval e12 e23 e13,
          ψ₁ - evenSmulOdd ((rhsBe1 p).eval e12 e23 e13) χ₁,
          ψ₂ + evenSmulOdd ((rhsBe2 p).eval e12 e23 e13) φ₂)) := by
    rw [grassmannAdlerMap_def]; dsimp only
    change ((z + p.cac * Ring.inverse (y + (rhsEp1 p).eval e12 e23 e13 + z -
            grassmannOddMul (ψ₁ - evenSmulOdd ((rhsBe1 p).eval e12 e23 e13) χ₁) φ₂),
          φ₁ - evenSmulOdd (p.cac * Ring.inverse (y + (rhsEp1 p).eval e12 e23 e13 + z))
            (ψ₁ - evenSmulOdd ((rhsBe1 p).eval e12 e23 e13) χ₁),
          φ₂),
        (y + (rhsEp1 p).eval e12 e23 e13 - p.cac * Ring.inverse (y + (rhsEp1 p).eval e12 e23 e13 +
            z - grassmannOddMul (ψ₁ - evenSmulOdd ((rhsBe1 p).eval e12 e23 e13) χ₁) φ₂),
          ψ₁ - evenSmulOdd ((rhsBe1 p).eval e12 e23 e13) χ₁,
          ψ₂ + evenSmulOdd (p.cac * Ring.inverse (y + (rhsEp1 p).eval e12 e23 e13 + z)) φ₂)) = _
    rw [h_be2, h_ep2]
  refine ⟨?_, ?_, ?_⟩
  · rw [h_step1]
    exact hT2_unit
  · simp only [h_step1, h_step2]
    exact hT3_unit
  · simp only [map12_apply, map13_apply, map23_apply, h_step1, h_step2]
    rw [grassmannAdlerMap_def]; dsimp only
    change ((z + (rhsEp2 p).eval e12 e23 e13,
          φ₁ - evenSmulOdd ((rhsBe2 p).eval e12 e23 e13)
            (ψ₁ - evenSmulOdd ((rhsBe1 p).eval e12 e23 e13) χ₁),
          φ₂),
        ((y + (rhsEp1 p).eval e12 e23 e13 - (rhsEp2 p).eval e12 e23 e13 +
            p.cbc * Ring.inverse ((x - (rhsEp1 p).eval e12 e23 e13) +
              (y + (rhsEp1 p).eval e12 e23 e13 - (rhsEp2 p).eval e12 e23 e13) -
              grassmannOddMul χ₁ (ψ₂ + evenSmulOdd ((rhsBe2 p).eval e12 e23 e13) φ₂)),
          ψ₁ - evenSmulOdd ((rhsBe1 p).eval e12 e23 e13) χ₁ -
            evenSmulOdd (p.cbc * Ring.inverse ((x - (rhsEp1 p).eval e12 e23 e13) +
              (y + (rhsEp1 p).eval e12 e23 e13 - (rhsEp2 p).eval e12 e23 e13))) χ₁,
          ψ₂ + evenSmulOdd ((rhsBe2 p).eval e12 e23 e13) φ₂),
         (x - (rhsEp1 p).eval e12 e23 e13 -
            p.cbc * Ring.inverse ((x - (rhsEp1 p).eval e12 e23 e13) +
              (y + (rhsEp1 p).eval e12 e23 e13 - (rhsEp2 p).eval e12 e23 e13) -
              grassmannOddMul χ₁ (ψ₂ + evenSmulOdd ((rhsBe2 p).eval e12 e23 e13) φ₂)),
          χ₁,
          χ₂ + evenSmulOdd ((rhsBe1 p).eval e12 e23 e13) ψ₂ +
            evenSmulOdd (p.cbc * Ring.inverse ((x - (rhsEp1 p).eval e12 e23 e13) +
              (y + (rhsEp1 p).eval e12 e23 e13 - (rhsEp2 p).eval e12 e23 e13)))
              (ψ₂ + evenSmulOdd ((rhsBe2 p).eval e12 e23 e13) φ₂)))) = _
    dsimp only [e12, e23, e13] at *
    rw [h_be3, h_ep3]
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl))
      (Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) (Prod.ext rfl (Prod.ext rfl ?_)))
    · ring
    · exact Subtype.ext (by
        dsimp only [e12, e23, e13]
        push_cast
        simp only [Nilp5.eval_mul h12 h23 h13 h1213 h1323, evenSmulOdd_def]
        push_cast
        simp only [evenSmulOdd_def, mul_add, mul_assoc, sub_eq_add_neg, mul_neg]
        abel)
    · ring
    · exact Subtype.ext (by
        dsimp only [e12, e23, e13]
        push_cast
        simp only [Nilp5.eval_add, evenSmulOdd_def]
        push_cast
        simp only [add_mul, sub_eq_add_neg]
        abel)
    · exact Subtype.ext (by
        dsimp only [e12, e23, e13]
        push_cast
        simp only [Nilp5.eval_add, Nilp5.eval_mul h12 h23 h13 h1213 h1323, evenSmulOdd_def]
        push_cast
        simp only [evenSmulOdd_def, mul_add, add_mul, mul_assoc]
        abel)

end CompositionNormalForms

/-! ### Domain preservation and parametric Yang--Baxter theorems -/

section MainTheorems

/-- Every intermediate pair encountered along `S_{a,b}^{12} \circ S_{a,c}^{13} \circ S_{b,c}^{23}`
on `grassmannAdlerYBDomain F n a b c` lies in `grassmannAdlerDomain F n`. -/
theorem grassmannAdlerYBDomain_mem_domain_lhs {F : Type*} [Field F] [CharZero F] {n : ℕ}
    {a b c : F} {t : GrassmannState12 F n × GrassmannState12 F n × GrassmannState12 F n}
    (ht : t ∈ grassmannAdlerYBDomain F n a b c) :
    (t.2.1, t.2.2) ∈ grassmannAdlerDomain F n ∧
      ((map23 (grassmannAdlerMap b c) t).1,
        (map23 (grassmannAdlerMap b c) t).2.2) ∈ grassmannAdlerDomain F n ∧
      ((map13 (grassmannAdlerMap a c) (map23 (grassmannAdlerMap b c) t)).1,
        (map13 (grassmannAdlerMap a c) (map23 (grassmannAdlerMap b c) t)).2.1) ∈
        grassmannAdlerDomain F n := by
  rcases t with ⟨p₁, p₂, p₃⟩
  obtain ⟨_, hs2, _, _⟩ := mem_grassmannAdlerYBDomain_iff.mp ht
  obtain ⟨h2, h3, _⟩ := lhs_step_evals a b c p₁ p₂ p₃ ht
  refine ⟨mem_grassmannAdlerDomain_iff.mpr hs2, ?_, ?_⟩
  · simpa only [map23_apply, mem_grassmannAdlerDomain_iff] using h2
  · simpa only [map23_apply, map13_apply, mem_grassmannAdlerDomain_iff] using h3

/-- Every intermediate pair encountered along `S_{b,c}^{23} \circ S_{a,c}^{13} \circ S_{a,b}^{12}`
on `grassmannAdlerYBDomain F n a b c` lies in `grassmannAdlerDomain F n`. -/
theorem grassmannAdlerYBDomain_mem_domain_rhs {F : Type*} [Field F] [CharZero F] {n : ℕ}
    {a b c : F} {t : GrassmannState12 F n × GrassmannState12 F n × GrassmannState12 F n}
    (ht : t ∈ grassmannAdlerYBDomain F n a b c) :
    (t.1, t.2.1) ∈ grassmannAdlerDomain F n ∧
      ((map12 (grassmannAdlerMap a b) t).1,
        (map12 (grassmannAdlerMap a b) t).2.2) ∈ grassmannAdlerDomain F n ∧
      ((map13 (grassmannAdlerMap a c) (map12 (grassmannAdlerMap a b) t)).2.1,
        (map13 (grassmannAdlerMap a c) (map12 (grassmannAdlerMap a b) t)).2.2) ∈
        grassmannAdlerDomain F n := by
  rcases t with ⟨p₁, p₂, p₃⟩
  obtain ⟨hs1, _, _, _⟩ := mem_grassmannAdlerYBDomain_iff.mp ht
  obtain ⟨h2, h3, _⟩ := rhs_step_evals a b c p₁ p₂ p₃ ht
  refine ⟨mem_grassmannAdlerDomain_iff.mpr hs1, ?_, ?_⟩
  · simpa only [map12_apply, mem_grassmannAdlerDomain_iff] using h2
  · simpa only [map12_apply, map13_apply, mem_grassmannAdlerDomain_iff] using h3

private theorem grassmannAdlerPhaseMap_conj {F : Type*} [CommRing F] {n : ℕ} (a b : F)
    (p q : GrassmannPhaseSpace F n 1 2) :
    grassmannAdlerPhaseMap a b (p, q) =
      (grassmannState12Equiv F n (grassmannAdlerMap a b
        ((grassmannState12Equiv F n).symm p, (grassmannState12Equiv F n).symm q)).1,
       grassmannState12Equiv F n (grassmannAdlerMap a b
        ((grassmannState12Equiv F n).symm p, (grassmannState12Equiv F n).symm q)).2) := by
  rw [grassmannAdlerPhaseMap_apply, Equiv.prodCongr_apply, Equiv.prodCongr_apply,
    Prod.map_apply, Prod.map_apply]

/-- The Grassmann-extended Adler map `S_{a,b}` satisfies the parametric Yang--Baxter equation
`S_{a,b}^{12} \circ S_{a,c}^{13} \circ S_{b,c}^{23} =
S_{b,c}^{23} \circ S_{a,c}^{13} \circ S_{a,b}^{12}` on `grassmannAdlerYBDomain F n` over any
field `F` of characteristic zero. -/
theorem grassmannAdlerMap_isParametricYangBaxter (F : Type*) [Field F] [CharZero F] (n : ℕ) :
    IsParametricYangBaxterOn (fun a b ↦ grassmannAdlerMap (F := F) (n := n) a b)
      (grassmannAdlerYBDomain F n) := by
  rw [isParametricYangBaxterOn_iff]
  rintro a b c ⟨⟨x, χ₁, χ₂⟩, ⟨y, ψ₁, ψ₂⟩, ⟨z, φ₁, φ₂⟩⟩ ht
  obtain ⟨_, _, hlhs⟩ := lhs_step_evals a b c (x, χ₁, χ₂) (y, ψ₁, ψ₂) (z, φ₁, φ₂) ht
  obtain ⟨_, _, hrhs⟩ := rhs_step_evals a b c (x, χ₁, χ₂) (y, ψ₁, ψ₂) (z, φ₁, φ₂) ht
  rw [hlhs, hrhs]
  obtain ⟨hs1, hs2, hQ, hP⟩ := mem_grassmannAdlerYBDomain_iff.mp ht
  set p := mkYBParams a b c x y z
  set e12 := grassmannOddMul χ₁ ψ₂
  set e23 := grassmannOddMul ψ₁ φ₂
  set e13 := grassmannOddMul χ₁ φ₂
  obtain ⟨hsu1, hsu2, hPuP, hQuQ, hcac⟩ := mkYBParams_rel a b c hs1 hs2 hQ hP
  have hP_def : p.P = p.s1 * p.s2 - p.cbc := rfl
  have hQ_def : p.Q = p.s1 * p.s2 + p.cab := rfl
  have h_even1 : (lhsDe1 p).eval e12 e23 e13 + (lhsDe3 p).eval e12 e23 e13 =
      (rhsEp2 p).eval e12 e23 e13 := by
    dsimp only [Nilp5.eval, lhsDe1, lhsDe3, rhsEp2]
    calc _ = p.cbc * p.u2 * (p.Q * p.uQ) + p.cab * p.u2 * p.uQ * p.P -
            p.cab * p.cac * p.uQ ^ 2 * e12 +
            (p.cbc * p.u2 ^ 2 * (p.Q * p.uQ) ^ 2 + p.cab * p.u2 ^ 2 * p.uQ ^ 2 * p.P ^ 2 -
              p.cab * p.cac * p.cbc * p.u2 ^ 2 * p.uQ ^ 2) * e23 -
            p.cab * p.cac * p.u2 * p.uQ ^ 2 * (p.cbc + p.P) * e13 -
            2 * p.cab * p.cac * p.u2 * p.uQ ^ 3 * (p.cbc + p.P) * (e12 * e23) := by
          rw [hQuQ]; ring
      _ = p.cac * p.s1 * p.uQ * (p.s2 * p.u2) - p.cab * p.cac * p.uQ ^ 2 * e12 +
            p.cac * p.s1 ^ 2 * p.uQ ^ 2 * (p.s2 * p.u2) ^ 2 * e23 -
            p.cab * p.cac * p.s1 * p.uQ ^ 2 * (p.s2 * p.u2) * e13 -
            2 * p.cab * p.cac * p.s1 * p.uQ ^ 3 * (p.s2 * p.u2) * (e12 * e23) := by
          rw [hP_def, hQ_def, hcac]; ring
      _ = _ := by rw [hsu2]; ring
  have h_even3 : (lhsDe2 p).eval e12 e23 e13 =
      (rhsEp1 p).eval e12 e23 e13 + (rhsEp3 p).eval e12 e23 e13 := by
    dsimp only [Nilp5.eval, lhsDe2, rhsEp1, rhsEp3]
    calc _ = p.cac * p.s2 * p.uP * (p.s1 * p.u1) +
            p.cac * p.s2 ^ 2 * p.uP ^ 2 * (p.s1 * p.u1) ^ 2 * e12 +
            p.cac * p.cbc * p.uP ^ 2 * e23 +
            p.cac * p.cbc * p.s2 * p.uP ^ 2 * (p.s1 * p.u1) * e13 +
            2 * p.cac * p.cbc * p.s2 * p.uP ^ 3 * (p.s1 * p.u1) * (e12 * e23) := by
          rw [hsu1]; ring
      _ = p.cab * p.u1 * (p.P * p.uP) + p.cbc * p.u1 * p.uP * p.Q +
            (p.cab * p.u1 ^ 2 * (p.P * p.uP) ^ 2 + p.cbc * p.u1 ^ 2 * p.uP ^ 2 * p.Q ^ 2 -
              p.cab * p.cac * p.cbc * p.u1 ^ 2 * p.uP ^ 2) * e12 +
            p.cac * p.cbc * p.uP ^ 2 * e23 +
            p.cac * p.cbc * p.u1 * p.uP ^ 2 * (p.Q - p.cab) * e13 +
            2 * p.cac * p.cbc * p.u1 * p.uP ^ 3 * (p.Q - p.cab) * (e12 * e23) := by
          rw [hP_def, hQ_def, hcac]; ring
      _ = _ := by rw [hPuP]; ring
  have hc_al13 : ((lhsAl1 p).add (lhsAl3 p)).c0 + ((lhsAl1 p).add (lhsAl3 p)).c12 * e12 =
      (rhsBe2 p).c0 + (rhsBe2 p).c12 * e12 := by
    dsimp only [Nilp5.add, lhsAl1, lhsAl3, rhsBe2]
    linear_combination
      p.u2 * p.uQ * (p.cbc * hQ_def + p.cab * hP_def - p.s1 * p.s2 * hcac) +
      p.cac * p.s1 * p.uQ * (hsu2 - hQuQ) +
      (p.cac * p.s1 * p.uQ - p.cbc * p.u2) * hQuQ
  have h_odd1_slot1 :
      φ₁ - evenSmulOdd (((lhsAl1 p).add (lhsAl3 p)).eval e12 e23 e13) ψ₁ +
        evenSmulOdd (((lhsAl3 p).mul (lhsAl2 p)).eval e12 e23 e13) χ₁ =
      φ₁ - evenSmulOdd ((rhsBe2 p).eval e12 e23 e13) ψ₁ +
        evenSmulOdd (((rhsBe2 p).mul (rhsBe1 p)).eval e12 e23 e13) χ₁ := by
    rw [nilp5_eval_smulOdd_psi1 χ₁ ψ₁ ψ₂ φ₂ ((lhsAl1 p).add (lhsAl3 p)),
      nilp5_eval_smulOdd_chi1 χ₁ ψ₁ ψ₂ φ₂ ((lhsAl3 p).mul (lhsAl2 p)),
      nilp5_eval_smulOdd_psi1 χ₁ ψ₁ ψ₂ φ₂ (rhsBe2 p),
      nilp5_eval_smulOdd_chi1 χ₁ ψ₁ ψ₂ φ₂ ((rhsBe2 p).mul (rhsBe1 p))]
    have hc_chi : (((lhsAl1 p).add (lhsAl3 p)).c13 * e23) +
        (((lhsAl3 p).mul (lhsAl2 p)).c0 + ((lhsAl3 p).mul (lhsAl2 p)).c23 * e23) =
        ((rhsBe2 p).c13 * e23) +
          (((rhsBe2 p).mul (rhsBe1 p)).c0 + ((rhsBe2 p).mul (rhsBe1 p)).c23 * e23) := by
      dsimp only [Nilp5.add, Nilp5.mul, lhsAl1, lhsAl2, lhsAl3, rhsBe1, rhsBe2]
      have hl : ((0 + -p.cab * p.cac * p.cbc * p.u2 * p.uQ ^ 2) * e23) +
            (p.cab * p.u2 * p.uQ * p.P * (p.cac * p.s2 * p.uP) +
              (p.cab * p.u2 * p.uQ * p.P * (p.cac * p.cbc * p.uP ^ 2) +
                -p.cab * p.cac * p.cbc * p.u2 ^ 2 * p.uQ ^ 2 *
                  (p.cac * p.s2 * p.uP)) * e23) =
          p.cab * p.cac * p.uQ := by
        calc _ = p.cab * p.cac * p.uQ * (p.s2 * p.u2) * (p.P * p.uP) +
                p.cab * p.cac * p.cbc * p.u2 * p.uQ * e23 *
                  (-p.uQ + (p.P * p.uP) * p.uP - (p.s2 * p.u2) * p.uQ * p.uP * p.cac) := by ring
          _ = p.cab * p.cac * p.uQ +
                p.cab * p.cac * p.cbc * p.u2 * p.uQ * e23 *
                  (-p.uQ + p.uP - p.uQ * p.uP * p.cac) := by rw [hsu2, hPuP]; ring
          _ = p.cab * p.cac * p.uQ := by
              linear_combination
                p.cab * p.cac * p.cbc * p.u2 * p.uQ * e23 *
                  (p.uQ * hPuP - p.uP * hQuQ + p.uP * p.uQ * (hQ_def - hP_def - hcac))
      have hr : (0 * e23) + (p.cac * p.s1 * p.uQ * (p.cab * p.u1) +
          (p.cac * p.s1 * p.uQ * 0 + 0 * (p.cab * p.u1)) * e23) =
          p.cab * p.cac * p.uQ := by
        linear_combination p.cab * p.cac * p.uQ * hsu1
      exact hl.trans hr.symm
    have h2 := congrArg (fun c ↦ evenSmulOdd c χ₁) hc_chi
    simp only [evenSmulOdd_add_left] at h2
    rw [hc_al13]
    simp only [evenSmulOdd_add_left]
    dsimp only [e12, e23] at h2 ⊢
    calc _ = φ₁ - evenSmulOdd (rhsBe2 p).c0 ψ₁ -
            evenSmulOdd ((rhsBe2 p).c12 * grassmannOddMul χ₁ ψ₂) ψ₁ +
            (evenSmulOdd (((lhsAl1 p).add (lhsAl3 p)).c13 * grassmannOddMul ψ₁ φ₂) χ₁ +
              (evenSmulOdd ((lhsAl3 p).mul (lhsAl2 p)).c0 χ₁ +
                evenSmulOdd (((lhsAl3 p).mul (lhsAl2 p)).c23 *
                  grassmannOddMul ψ₁ φ₂) χ₁)) := by abel
      _ = φ₁ - evenSmulOdd (rhsBe2 p).c0 ψ₁ -
            evenSmulOdd ((rhsBe2 p).c12 * grassmannOddMul χ₁ ψ₂) ψ₁ +
            (evenSmulOdd ((rhsBe2 p).c13 * grassmannOddMul ψ₁ φ₂) χ₁ +
              (evenSmulOdd ((rhsBe2 p).mul (rhsBe1 p)).c0 χ₁ +
                evenSmulOdd (((rhsBe2 p).mul (rhsBe1 p)).c23 *
                  grassmannOddMul ψ₁ φ₂) χ₁)) := by rw [h2]
      _ = _ := by abel
  have hc_al2 : (lhsAl2 p).c0 + (lhsAl2 p).c23 * e23 =
      ((rhsBe1 p).add (rhsBe3 p)).c0 + ((rhsBe1 p).add (rhsBe3 p)).c23 * e23 := by
    dsimp only [Nilp5.add, lhsAl2, rhsBe1, rhsBe3]
    linear_combination
      -p.u1 * p.uP * (p.cab * hP_def + p.cbc * hQ_def - p.s1 * p.s2 * hcac) -
      p.cac * p.s2 * p.uP * (hsu1 - hPuP) +
      (p.cab * p.u1 - p.cac * p.s2 * p.uP) * hPuP
  have h_odd1_slot2 :
      ψ₁ - evenSmulOdd ((lhsAl2 p).eval e12 e23 e13) χ₁ =
      ψ₁ - evenSmulOdd (((rhsBe1 p).add (rhsBe3 p)).eval e12 e23 e13) χ₁ := by
    rw [nilp5_eval_smulOdd_chi1 χ₁ ψ₁ ψ₂ φ₂ (lhsAl2 p),
      nilp5_eval_smulOdd_chi1 χ₁ ψ₁ ψ₂ φ₂ ((rhsBe1 p).add (rhsBe3 p)), hc_al2]
  have h_odd2_slot2 :
      ψ₂ + evenSmulOdd (((lhsAl1 p).add (lhsAl3 p)).eval e12 e23 e13) φ₂ =
      ψ₂ + evenSmulOdd ((rhsBe2 p).eval e12 e23 e13) φ₂ := by
    rw [nilp5_eval_smulOdd_phi2 χ₁ ψ₁ ψ₂ φ₂ ((lhsAl1 p).add (lhsAl3 p)),
      nilp5_eval_smulOdd_phi2 χ₁ ψ₁ ψ₂ φ₂ (rhsBe2 p), hc_al13]
  have h_odd2_slot3 :
      χ₂ + evenSmulOdd ((lhsAl2 p).eval e12 e23 e13) ψ₂ +
        evenSmulOdd (((lhsAl2 p).mul (lhsAl1 p)).eval e12 e23 e13) φ₂ =
      χ₂ + evenSmulOdd (((rhsBe1 p).add (rhsBe3 p)).eval e12 e23 e13) ψ₂ +
        evenSmulOdd (((rhsBe3 p).mul (rhsBe2 p)).eval e12 e23 e13) φ₂ := by
    rw [nilp5_eval_smulOdd_psi2 χ₁ ψ₁ ψ₂ φ₂ (lhsAl2 p),
      nilp5_eval_smulOdd_phi2 χ₁ ψ₁ ψ₂ φ₂ ((lhsAl2 p).mul (lhsAl1 p)),
      nilp5_eval_smulOdd_psi2 χ₁ ψ₁ ψ₂ φ₂ ((rhsBe1 p).add (rhsBe3 p)),
      nilp5_eval_smulOdd_phi2 χ₁ ψ₁ ψ₂ φ₂ ((rhsBe3 p).mul (rhsBe2 p)), hc_al2]
    have hc_phi2 : -((lhsAl2 p).c13 * e12) +
        (((lhsAl2 p).mul (lhsAl1 p)).c0 + ((lhsAl2 p).mul (lhsAl1 p)).c12 * e12) =
        -(((rhsBe1 p).add (rhsBe3 p)).c13 * e12) +
          (((rhsBe3 p).mul (rhsBe2 p)).c0 + ((rhsBe3 p).mul (rhsBe2 p)).c12 * e12) := by
      dsimp only [Nilp5.add, Nilp5.mul, lhsAl1, lhsAl2, rhsBe1, rhsBe2, rhsBe3]
      have h1 : p.P + p.cac = p.Q := by linear_combination hP_def - hQ_def + hcac
      have hl : -(0 * e12) + (p.cac * p.s2 * p.uP * (p.cbc * p.u2) +
          (p.cac * p.s2 * p.uP * 0 + 0 * (p.cbc * p.u2)) * e12) = p.cac * p.cbc * p.uP := by
        linear_combination p.cac * p.cbc * p.uP * hsu2
      have hr : -((0 + -p.cab * p.cac * p.cbc * p.u1 * p.uP ^ 2) * e12) +
            (p.cbc * p.u1 * p.uP * p.Q * (p.cac * p.s1 * p.uQ) +
              (p.cbc * p.u1 * p.uP * p.Q * (-p.cab * p.cac * p.uQ ^ 2) +
                -p.cab * p.cac * p.cbc * p.u1 ^ 2 * p.uP ^ 2 *
                  (p.cac * p.s1 * p.uQ)) * e12) =
          p.cac * p.cbc * p.uP := by
        calc _ = p.cac * p.cbc * p.uP * (p.s1 * p.u1) * (p.Q * p.uQ) +
                p.cab * p.cac * p.cbc * p.u1 * p.uP * e12 *
                  (p.uP - p.uQ * (p.Q * p.uQ) -
                    (p.s1 * p.u1) * p.uP * p.uQ * p.cac) := by ring
          _ = p.cac * p.cbc * p.uP +
                p.cab * p.cac * p.cbc * p.u1 * p.uP * e12 *
                  (p.uP - p.uQ - p.uP * p.uQ * p.cac) := by rw [hsu1, hQuQ]; ring
          _ = p.cac * p.cbc * p.uP := by
              linear_combination
                p.cab * p.cac * p.cbc * p.u1 * p.uP * e12 *
                  (p.uQ * (p.uP * (hQ_def - hP_def - hcac) + hPuP) - p.uP * hQuQ)
      exact hl.trans hr.symm
    have h2 := congrArg (fun c ↦ evenSmulOdd c φ₂) hc_phi2
    simp only [evenSmulOdd_add_left, evenSmulOdd_neg_left] at h2
    simp only [evenSmulOdd_add_left]
    calc χ₂ + (evenSmulOdd ((rhsBe1 p).add (rhsBe3 p)).c0 ψ₂ +
            evenSmulOdd (((rhsBe1 p).add (rhsBe3 p)).c23 * e23) ψ₂ -
          evenSmulOdd ((lhsAl2 p).c13 * e12) φ₂) +
          (evenSmulOdd ((lhsAl2 p).mul (lhsAl1 p)).c0 φ₂ +
            evenSmulOdd (((lhsAl2 p).mul (lhsAl1 p)).c12 * e12) φ₂)
        = χ₂ + (evenSmulOdd ((rhsBe1 p).add (rhsBe3 p)).c0 ψ₂ +
            evenSmulOdd (((rhsBe1 p).add (rhsBe3 p)).c23 * e23) ψ₂) +
            (-evenSmulOdd ((lhsAl2 p).c13 * e12) φ₂ +
              (evenSmulOdd ((lhsAl2 p).mul (lhsAl1 p)).c0 φ₂ +
                evenSmulOdd (((lhsAl2 p).mul (lhsAl1 p)).c12 * e12) φ₂)) := by abel
      _ = χ₂ + (evenSmulOdd ((rhsBe1 p).add (rhsBe3 p)).c0 ψ₂ +
            evenSmulOdd (((rhsBe1 p).add (rhsBe3 p)).c23 * e23) ψ₂) +
            (-evenSmulOdd (((rhsBe1 p).add (rhsBe3 p)).c13 * e12) φ₂ +
              (evenSmulOdd ((rhsBe3 p).mul (rhsBe2 p)).c0 φ₂ +
                evenSmulOdd (((rhsBe3 p).mul (rhsBe2 p)).c12 * e12) φ₂)) := by rw [h2]
      _ = χ₂ + (evenSmulOdd ((rhsBe1 p).add (rhsBe3 p)).c0 ψ₂ +
            evenSmulOdd (((rhsBe1 p).add (rhsBe3 p)).c23 * e23) ψ₂ -
            evenSmulOdd (((rhsBe1 p).add (rhsBe3 p)).c13 * e12) φ₂) +
            (evenSmulOdd ((rhsBe3 p).mul (rhsBe2 p)).c0 φ₂ +
              evenSmulOdd (((rhsBe3 p).mul (rhsBe2 p)).c12 * e12) φ₂) := by abel
  refine Prod.ext (Prod.ext ?_ (Prod.ext h_odd1_slot1 rfl))
    (Prod.ext (Prod.ext ?_ (Prod.ext h_odd1_slot2 h_odd2_slot2))
      (Prod.ext ?_ (Prod.ext rfl h_odd2_slot3)))
  · linear_combination h_even1
  · linear_combination h_even3 - h_even1
  · linear_combination -h_even3

/-- The phase-space presentation `grassmannAdlerPhaseMap` on `GrassmannPhaseSpace F n 1 2`
(`V_n^{1,2}`) satisfies the parametric Yang--Baxter equation on `grassmannAdlerPhaseYBDomain`. -/
theorem grassmannAdlerPhaseMap_isParametricYangBaxter (F : Type*) [Field F] [CharZero F] (n : ℕ) :
    IsParametricYangBaxterOn (fun a b ↦ grassmannAdlerPhaseMap (F := F) (n := n) a b)
      (grassmannAdlerPhaseYBDomain F n) := by
  rw [isParametricYangBaxterOn_iff]
  rintro a b c ⟨p₁, p₂, p₃⟩ ht
  rw [mem_grassmannAdlerPhaseYBDomain_iff] at ht
  have hyb := (isParametricYangBaxterOn_iff _ _).mp
    (grassmannAdlerMap_isParametricYangBaxter F n) a b c
    ((grassmannState12Equiv F n).symm p₁,
      (grassmannState12Equiv F n).symm p₂,
      (grassmannState12Equiv F n).symm p₃) ht
  simp only [map12_apply, map23_apply, map13_apply, grassmannAdlerPhaseMap_conj,
    Equiv.symm_apply_apply, Prod.mk.injEq] at hyb ⊢
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg (grassmannState12Equiv F n) hyb.1
  · exact congrArg (grassmannState12Equiv F n) hyb.2.1
  · exact congrArg (grassmannState12Equiv F n) hyb.2.2

end MainTheorems

end Papers.arxiv_2012_15121
