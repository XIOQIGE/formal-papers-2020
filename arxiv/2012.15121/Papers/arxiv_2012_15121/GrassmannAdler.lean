module

public import Papers.arxiv_2012_15121.ClassicalAdler

/-!
# Grassmann-Extended Adler Map and Lax Supermatrix Refactorization

This module formalizes the Grassmann-extended Adler map `S_{a,b}`
(`\eqref{map}`--`\eqref{map comp}`) and its `(2 \mid 1) \times (2 \mid 1)` Lax supermatrix
refactorization (`\eqref{refact M}`--`\eqref{Lax}`) from Section 3 of
P. Adamopoulou, S. Konstantinou-Rizos, and G. Papamikos, "Integrable extensions of Adler's map via
Grassmann algebras" (`arXiv:2012.15121v1`).

## Main declarations

- `Papers.arxiv_2012_15121.evenSmulOdd`, `Papers.arxiv_2012_15121.evenSmulOdd_grassmannOddMul`:
  left scalar action of `\Gamma(n)_0` on `\Gamma(n)_1` and cubic anticommutation laws.
- `Papers.arxiv_2012_15121.grassmannAdlerMap`,
  `Papers.arxiv_2012_15121.grassmannAdlerPhaseMap`,
  `Papers.arxiv_2012_15121.grassmannAdlerDomain`: the Grassmann-extended Adler map
  `S_{a,b} : V_n^{1,2} \times V_n^{1,2} \to V_n^{1,2} \times V_n^{1,2}` and its non-degeneracy
  domain.
- `Papers.arxiv_2012_15121.adlerLaxSupermatrix`,
  `Papers.arxiv_2012_15121.adlerLaxMatrix`,
  `Papers.arxiv_2012_15121.grassmannSuperdet_adlerLaxSupermatrix`,
  `Papers.arxiv_2012_15121.isLaxRefactorizationOn_grassmannAdler`: the
  `(2 \mid 1) \times (2 \mid 1)` super-KdV Lax matrix `\mathcal{L}_a(x, \bm{\chi})`, constancy of
  its superdeterminant `\mathrm{sdet}(\mathcal{L}_a) = a - \lambda`, and the matrix
  refactorization identity.

## Source correspondence

- `main.tex` (`arXiv:2012.15121v1`, Section 3):
  - `\eqref{map}`, `\eqref{map comp}`: `grassmannAdlerMap`, `grassmannAdlerPhaseMap`.
  - `\eqref{refact M}`, `\eqref{Lax}`: `adlerLaxSupermatrix`,
    `grassmannSuperdet_adlerLaxSupermatrix`, `isLaxRefactorizationOn_grassmannAdler`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_15121

open PaperLib

/-! ### Even-by-odd scalar multiplication helpers in `\Gamma(n)` -/

section EvenOddHelpers

/-- Left multiplication of an odd element `\chi \in \Gamma(n)_1` by an even element
`c \in \Gamma(n)_0`, yielding an odd element `c \chi \in \Gamma(n)_1`. -/
def evenSmulOdd {F : Type*} [CommRing F] {n : ℕ} (c : GrassmannEven F n)
    (χ : GrassmannOdd F n) : GrassmannOdd F n :=
  ⟨(c : ExteriorAlgebra F (Fin n → F)) * χ, by
    simpa using SetLike.mul_mem_graded c.2 χ.2⟩

/-- Definitional unfolding of `evenSmulOdd`. -/
theorem evenSmulOdd_def {F : Type*} [CommRing F] {n : ℕ} (c : GrassmannEven F n)
    (χ : GrassmannOdd F n) :
    (evenSmulOdd c χ : ExteriorAlgebra F (Fin n → F)) =
      (c : ExteriorAlgebra F (Fin n → F)) * χ := by
  rw [evenSmulOdd]

@[simp]
theorem evenSmulOdd_zero_left {F : Type*} [CommRing F] {n : ℕ} (χ : GrassmannOdd F n) :
    evenSmulOdd (0 : GrassmannEven F n) χ = 0 :=
  Subtype.ext (by simp [evenSmulOdd_def])

@[simp]
theorem evenSmulOdd_zero_right {F : Type*} [CommRing F] {n : ℕ} (c : GrassmannEven F n) :
    evenSmulOdd c (0 : GrassmannOdd F n) = 0 :=
  Subtype.ext (by simp [evenSmulOdd_def])

@[simp]
theorem evenSmulOdd_one {F : Type*} [CommRing F] {n : ℕ} (χ : GrassmannOdd F n) :
    evenSmulOdd (1 : GrassmannEven F n) χ = χ :=
  Subtype.ext (by simp [evenSmulOdd_def])

@[simp]
theorem evenSmulOdd_neg_left {F : Type*} [CommRing F] {n : ℕ} (c : GrassmannEven F n)
    (χ : GrassmannOdd F n) :
    evenSmulOdd (-c) χ = -evenSmulOdd c χ :=
  Subtype.ext (by simp [evenSmulOdd_def])

@[simp]
theorem evenSmulOdd_neg_right {F : Type*} [CommRing F] {n : ℕ} (c : GrassmannEven F n)
    (χ : GrassmannOdd F n) :
    evenSmulOdd c (-χ) = -evenSmulOdd c χ :=
  Subtype.ext (by simp [evenSmulOdd_def])

theorem evenSmulOdd_add_left {F : Type*} [CommRing F] {n : ℕ} (c₁ c₂ : GrassmannEven F n)
    (χ : GrassmannOdd F n) :
    evenSmulOdd (c₁ + c₂) χ = evenSmulOdd c₁ χ + evenSmulOdd c₂ χ :=
  Subtype.ext (by simp [evenSmulOdd_def, add_mul])

theorem evenSmulOdd_sub_left {F : Type*} [CommRing F] {n : ℕ} (c₁ c₂ : GrassmannEven F n)
    (χ : GrassmannOdd F n) :
    evenSmulOdd (c₁ - c₂) χ = evenSmulOdd c₁ χ - evenSmulOdd c₂ χ :=
  Subtype.ext (by simp [evenSmulOdd_def, sub_mul])

theorem evenSmulOdd_add_right {F : Type*} [CommRing F] {n : ℕ} (c : GrassmannEven F n)
    (χ ψ : GrassmannOdd F n) :
    evenSmulOdd c (χ + ψ) = evenSmulOdd c χ + evenSmulOdd c ψ :=
  Subtype.ext (by simp [evenSmulOdd_def, mul_add])

theorem evenSmulOdd_sub_right {F : Type*} [CommRing F] {n : ℕ} (c : GrassmannEven F n)
    (χ ψ : GrassmannOdd F n) :
    evenSmulOdd c (χ - ψ) = evenSmulOdd c χ - evenSmulOdd c ψ :=
  Subtype.ext (by simp [evenSmulOdd_def, mul_sub])

theorem evenSmulOdd_mul {F : Type*} [CommRing F] {n : ℕ} (c₁ c₂ : GrassmannEven F n)
    (χ : GrassmannOdd F n) :
    evenSmulOdd (c₁ * c₂) χ = evenSmulOdd c₁ (evenSmulOdd c₂ χ) :=
  Subtype.ext (by simp [evenSmulOdd_def, mul_assoc])

/-- Cyclic associativity `(a * b) • c = (b * c) • a` for three odd elements in `\Gamma(n)`. -/
theorem evenSmulOdd_grassmannOddMul {F : Type*} [CommRing F] {n : ℕ}
    (a b c : GrassmannOdd F n) :
    evenSmulOdd (grassmannOddMul a b) c = evenSmulOdd (grassmannOddMul b c) a := by
  apply Subtype.ext
  simp only [evenSmulOdd_def, grassmannOddMul_def]
  calc ((a : ExteriorAlgebra F (Fin n → F)) * b) * c
      = (a : ExteriorAlgebra F (Fin n → F)) *
          (grassmannOddMul b c : ExteriorAlgebra F (Fin n → F)) := by
        rw [mul_assoc, grassmannOddMul_def]
    _ = (grassmannOddMul b c : ExteriorAlgebra F (Fin n → F)) * a :=
        (grassmannEven_comm (grassmannOddMul b c) a).symm
    _ = ((b : ExteriorAlgebra F (Fin n → F)) * c) * a := by
        rw [grassmannOddMul_def]

/-- Swap identity `(a * b) • c = -(a * c) • b` for three odd elements in `\Gamma(n)`. -/
theorem evenSmulOdd_grassmannOddMul_swap {F : Type*} [CommRing F] {n : ℕ}
    (a b c : GrassmannOdd F n) :
    evenSmulOdd (grassmannOddMul a b) c = -evenSmulOdd (grassmannOddMul a c) b := by
  calc evenSmulOdd (grassmannOddMul a b) c
      = evenSmulOdd (-grassmannOddMul b a) c := by rw [grassmannOddMul_comm a b]
    _ = -evenSmulOdd (grassmannOddMul b a) c := evenSmulOdd_neg_left _ _
    _ = -evenSmulOdd (grassmannOddMul a c) b := by rw [evenSmulOdd_grassmannOddMul b a c]

/-- Self-annihilation `(a * b) • a = 0` over a field of characteristic zero. -/
@[simp]
theorem evenSmulOdd_grassmannOddMul_left {F : Type*} [Field F] [CharZero F] {n : ℕ}
    (a b : GrassmannOdd F n) :
    evenSmulOdd (grassmannOddMul a b) a = 0 := by
  rw [evenSmulOdd_grassmannOddMul_swap a b a, grassmannOddMul_self, evenSmulOdd_zero_left, neg_zero]

/-- Self-annihilation `(a * b) • b = 0` over a field of characteristic zero. -/
@[simp]
theorem evenSmulOdd_grassmannOddMul_right {F : Type*} [Field F] [CharZero F] {n : ℕ}
    (a b : GrassmannOdd F n) :
    evenSmulOdd (grassmannOddMul a b) b = 0 := by
  rw [evenSmulOdd_grassmannOddMul a b b, grassmannOddMul_self, evenSmulOdd_zero_left]

@[simp]
theorem grassmannOddMul_zero_left {F : Type*} [CommRing F] {n : ℕ} (ψ : GrassmannOdd F n) :
    grassmannOddMul (0 : GrassmannOdd F n) ψ = 0 :=
  Subtype.ext (by simp [grassmannOddMul_def])

@[simp]
theorem grassmannOddMul_zero_right {F : Type*} [CommRing F] {n : ℕ} (χ : GrassmannOdd F n) :
    grassmannOddMul χ (0 : GrassmannOdd F n) = 0 :=
  Subtype.ext (by simp [grassmannOddMul_def])

@[simp]
theorem grassmannOddMul_neg_left {F : Type*} [CommRing F] {n : ℕ} (χ ψ : GrassmannOdd F n) :
    grassmannOddMul (-χ) ψ = -grassmannOddMul χ ψ :=
  Subtype.ext (by simp [grassmannOddMul_def])

@[simp]
theorem grassmannOddMul_neg_right {F : Type*} [CommRing F] {n : ℕ} (χ ψ : GrassmannOdd F n) :
    grassmannOddMul χ (-ψ) = -grassmannOddMul χ ψ :=
  Subtype.ext (by simp [grassmannOddMul_def])

theorem grassmannOddMul_add_left {F : Type*} [CommRing F] {n : ℕ} (χ₁ χ₂ ψ : GrassmannOdd F n) :
    grassmannOddMul (χ₁ + χ₂) ψ = grassmannOddMul χ₁ ψ + grassmannOddMul χ₂ ψ :=
  Subtype.ext (by simp [grassmannOddMul_def, add_mul])

theorem grassmannOddMul_sub_left {F : Type*} [CommRing F] {n : ℕ} (χ₁ χ₂ ψ : GrassmannOdd F n) :
    grassmannOddMul (χ₁ - χ₂) ψ = grassmannOddMul χ₁ ψ - grassmannOddMul χ₂ ψ :=
  Subtype.ext (by simp [grassmannOddMul_def, sub_mul])

theorem grassmannOddMul_add_right {F : Type*} [CommRing F] {n : ℕ} (χ ψ₁ ψ₂ : GrassmannOdd F n) :
    grassmannOddMul χ (ψ₁ + ψ₂) = grassmannOddMul χ ψ₁ + grassmannOddMul χ ψ₂ :=
  Subtype.ext (by simp [grassmannOddMul_def, mul_add])

theorem grassmannOddMul_sub_right {F : Type*} [CommRing F] {n : ℕ} (χ ψ₁ ψ₂ : GrassmannOdd F n) :
    grassmannOddMul χ (ψ₁ - ψ₂) = grassmannOddMul χ ψ₁ - grassmannOddMul χ ψ₂ :=
  Subtype.ext (by simp [grassmannOddMul_def, mul_sub])

@[simp]
theorem grassmannOddMul_evenSmulOdd_left {F : Type*} [CommRing F] {n : ℕ}
    (c : GrassmannEven F n) (χ ψ : GrassmannOdd F n) :
    grassmannOddMul (evenSmulOdd c χ) ψ = c * grassmannOddMul χ ψ :=
  Subtype.ext (by simp [grassmannOddMul_def, evenSmulOdd_def, mul_assoc])

@[simp]
theorem grassmannOddMul_evenSmulOdd_right {F : Type*} [CommRing F] {n : ℕ}
    (c : GrassmannEven F n) (χ ψ : GrassmannOdd F n) :
    grassmannOddMul χ (evenSmulOdd c ψ) = c * grassmannOddMul χ ψ :=
  Subtype.ext <| by
    simp only [grassmannOddMul_def, evenSmulOdd_def, SetLike.GradeZero.coe_mul]
    calc (χ : ExteriorAlgebra F (Fin n → F)) * ((c : ExteriorAlgebra F (Fin n → F)) * ψ)
        = ((χ : ExteriorAlgebra F (Fin n → F)) * c) * ψ := by rw [mul_assoc]
      _ = ((c : ExteriorAlgebra F (Fin n → F)) * χ) * ψ := by rw [grassmannEven_comm c χ]
      _ = (c : ExteriorAlgebra F (Fin n → F)) * (χ * ψ) := by rw [mul_assoc]

/-- The product of two odd products sharing a common left odd factor vanishes in `\Gamma(n)_0`. -/
theorem grassmannOddMul_mul_grassmannOddMul_left {F : Type*} [Field F] [CharZero F] {n : ℕ}
    (χ ψ φ : GrassmannOdd F n) :
    grassmannOddMul χ ψ * grassmannOddMul χ φ = 0 := by
  apply Subtype.ext
  simp only [SetLike.GradeZero.coe_mul, grassmannOddMul_def, ZeroMemClass.coe_zero]
  calc ((χ : ExteriorAlgebra F (Fin n → F)) * ψ) * ((χ : ExteriorAlgebra F (Fin n → F)) * φ)
      = (χ : ExteriorAlgebra F (Fin n → F)) * ((ψ : ExteriorAlgebra F (Fin n → F)) * χ) * φ := by
        simp only [mul_assoc]
    _ = (χ : ExteriorAlgebra F (Fin n → F)) *
          (-((χ : ExteriorAlgebra F (Fin n → F)) * ψ)) * φ := by
        rw [grassmannOdd_anticomm ψ χ]
    _ = -(((χ : ExteriorAlgebra F (Fin n → F)) * χ) * (ψ * φ)) := by
        simp only [mul_assoc, neg_mul, mul_neg]
    _ = 0 := by simp

/-- The product of two odd products sharing a common right odd factor vanishes in `\Gamma(n)_0`. -/
theorem grassmannOddMul_mul_grassmannOddMul_right {F : Type*} [Field F] [CharZero F] {n : ℕ}
    (χ ψ φ : GrassmannOdd F n) :
    grassmannOddMul χ φ * grassmannOddMul ψ φ = 0 := by
  rw [grassmannOddMul_comm χ φ, grassmannOddMul_comm ψ φ, neg_mul_neg]
  exact grassmannOddMul_mul_grassmannOddMul_left φ χ ψ

/-- The product of two odd products sharing a cross odd factor vanishes in `\Gamma(n)_0`. -/
theorem grassmannOddMul_mul_grassmannOddMul_cross {F : Type*} [Field F] [CharZero F] {n : ℕ}
    (χ ψ φ : GrassmannOdd F n) :
    grassmannOddMul χ ψ * grassmannOddMul ψ φ = 0 := by
  rw [grassmannOddMul_comm χ ψ, neg_mul]
  rw [grassmannOddMul_mul_grassmannOddMul_left ψ χ φ, neg_zero]

end EvenOddHelpers

/-! ### Grassmann-extended Adler map `S_{a,b}` on `V_n^{1,2} \times V_n^{1,2}` -/

section GrassmannAdlerMap

/-- Non-degeneracy domain `\{( (x, \chi), (y, \psi) ) \mid x + y \in (\Gamma(n)_0)^\times\}`
where `x + y` and `x + y - \chi_1 \psi_2` are invertible in `\Gamma(n)_0`. -/
def grassmannAdlerDomain (F : Type*) [CommRing F] (n : ℕ) :
    Set (GrassmannState12 F n × GrassmannState12 F n) :=
  {z | IsUnit (z.1.1 + z.2.1)}

/-- Membership characterization for `grassmannAdlerDomain`. -/
@[simp]
theorem mem_grassmannAdlerDomain_iff {F : Type*} [CommRing F] {n : ℕ}
    {z : GrassmannState12 F n × GrassmannState12 F n} :
    z ∈ grassmannAdlerDomain F n ↔ IsUnit (z.1.1 + z.2.1) := by
  rw [grassmannAdlerDomain, Set.mem_ofPred_eq]

/-- The Grassmann-extended Adler map `S_{a,b} : V_n^{1,2} \times V_n^{1,2} \to
V_n^{1,2} \times V_n^{1,2}` given by equations `\eqref{map}`--`\eqref{map comp}` of
`arXiv:2012.15121v1`. -/
noncomputable def grassmannAdlerMap {F : Type*} [CommRing F] {n : ℕ} (a b : F)
    (z : GrassmannState12 F n × GrassmannState12 F n) :
    GrassmannState12 F n × GrassmannState12 F n :=
  let x := z.1.1
  let χ₁ := z.1.2.1
  let χ₂ := z.1.2.2
  let y := z.2.1
  let ψ₁ := z.2.2.1
  let ψ₂ := z.2.2.2
  let c : GrassmannEven F n := algebraMap F (GrassmannEven F n) (a - b)
  let α : GrassmannEven F n := c * Ring.inverse (x + y)
  let δ : GrassmannEven F n := c * Ring.inverse (x + y - grassmannOddMul χ₁ ψ₂)
  ((y + δ, ψ₁ - evenSmulOdd α χ₁, ψ₂), (x - δ, χ₁, χ₂ + evenSmulOdd α ψ₂))

/-- Definitional unfolding of `grassmannAdlerMap`. -/
theorem grassmannAdlerMap_def {F : Type*} [CommRing F] {n : ℕ} (a b : F)
    (x y : GrassmannEven F n) (χ₁ χ₂ ψ₁ ψ₂ : GrassmannOdd F n) :
    grassmannAdlerMap a b ((x, χ₁, χ₂), (y, ψ₁, ψ₂)) =
      let c : GrassmannEven F n := algebraMap F (GrassmannEven F n) (a - b)
      let α : GrassmannEven F n := c * Ring.inverse (x + y)
      let δ : GrassmannEven F n := c * Ring.inverse (x + y - grassmannOddMul χ₁ ψ₂)
      ((y + δ, ψ₁ - evenSmulOdd α χ₁, ψ₂), (x - δ, χ₁, χ₂ + evenSmulOdd α ψ₂)) := by
  rw [grassmannAdlerMap]

/-- The Grassmann-extended Adler map expressed directly on `GrassmannPhaseSpace F n 1 2`. -/
noncomputable def grassmannAdlerPhaseMap {F : Type*} [CommRing F] {n : ℕ} (a b : F) :
    GrassmannPhaseSpace F n 1 2 × GrassmannPhaseSpace F n 1 2 →
      GrassmannPhaseSpace F n 1 2 × GrassmannPhaseSpace F n 1 2 :=
  (grassmannState12Equiv F n).prodCongr (grassmannState12Equiv F n) ∘
    grassmannAdlerMap a b ∘
    ((grassmannState12Equiv F n).symm.prodCongr (grassmannState12Equiv F n).symm)

/-- Evaluation of `grassmannAdlerPhaseMap`. -/
theorem grassmannAdlerPhaseMap_apply {F : Type*} [CommRing F] {n : ℕ} (a b : F)
    (p : GrassmannPhaseSpace F n 1 2 × GrassmannPhaseSpace F n 1 2) :
    grassmannAdlerPhaseMap a b p =
      ((grassmannState12Equiv F n).prodCongr (grassmannState12Equiv F n))
        (grassmannAdlerMap a b
          (((grassmannState12Equiv F n).symm.prodCongr (grassmannState12Equiv F n).symm) p)) := by
  rw [grassmannAdlerPhaseMap]
  rfl

/-- Key algebraic expansion `Ring.inverse (s - \chi \psi) = Ring.inverse s + Ring.inverse s ^ 2 *
\chi \psi` when `IsUnit s` in `\Gamma(n)_0`. -/
theorem ringInverse_sub_grassmannOddMul {F : Type*} [Field F] [CharZero F] {n : ℕ}
    {s : GrassmannEven F n} (hs : IsUnit s) (χ ψ : GrassmannOdd F n) :
    Ring.inverse (s - grassmannOddMul χ ψ) =
      Ring.inverse s + Ring.inverse s ^ 2 * grassmannOddMul χ ψ :=
  (isUnit_sub_of_sq_eq_zero hs (grassmannOddMul_sq χ ψ)).2

/-- `grassmannAdlerMap a b` preserves `grassmannAdlerDomain F n`. -/
theorem grassmannAdlerMap_mem_domain {F : Type*} [CommRing F] {n : ℕ} (a b : F)
    {z : GrassmannState12 F n × GrassmannState12 F n} (hz : z ∈ grassmannAdlerDomain F n) :
    grassmannAdlerMap a b z ∈ grassmannAdlerDomain F n := by
  rcases z with ⟨⟨x, χ₁, χ₂⟩, ⟨y, ψ₁, ψ₂⟩⟩
  simp only [mem_grassmannAdlerDomain_iff, grassmannAdlerMap_def] at hz ⊢
  have hsum : (y + algebraMap F (GrassmannEven F n) (a - b) *
      Ring.inverse (x + y - grassmannOddMul χ₁ ψ₂)) +
      (x - algebraMap F (GrassmannEven F n) (a - b) *
        Ring.inverse (x + y - grassmannOddMul χ₁ ψ₂)) = x + y := by ring
  rwa [hsum]

end GrassmannAdlerMap

/-! ### Lax matrix `\mathcal{L}_a(x, \bm{\chi})`, superdeterminant, and refactorization -/

section LaxMatrix

/-- The `(2 \mid 1) \times (2 \mid 1)` even block supermatrix Lax operator
`\mathcal{L}_a(x, \bm{\chi})` from `\eqref{Lax}` of `arXiv:2012.15121v1`. -/
def adlerLaxSupermatrix {F : Type*} [CommRing F] {n : ℕ} (a lam : F)
    (s : GrassmannState12 F n) : GrassmannBlockMatrix F n 2 1 where
  P := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => s.1
    | 0, 1 => 1
    | 1, 0 => s.1 ^ 2 + grassmannOddMul s.2.1 s.2.2 - algebraMap F (GrassmannEven F n) a +
        algebraMap F (GrassmannEven F n) lam
    | _, _ => s.1
  Q := Matrix.of fun i _ ↦ if i.1 = 0 then 0 else s.2.1
  R := Matrix.of fun _ j ↦ if j.1 = 0 then s.2.2 else 0
  S := Matrix.of fun _ _ ↦ 1

@[simp]
theorem adlerLaxSupermatrix_P_00 {F : Type*} [CommRing F] {n : ℕ} (a lam : F)
    (s : GrassmannState12 F n) :
    (adlerLaxSupermatrix a lam s).P 0 0 = s.1 := by
  rw [adlerLaxSupermatrix]; rfl

@[simp]
theorem adlerLaxSupermatrix_P_01 {F : Type*} [CommRing F] {n : ℕ} (a lam : F)
    (s : GrassmannState12 F n) :
    (adlerLaxSupermatrix a lam s).P 0 1 = 1 := by
  rw [adlerLaxSupermatrix]; rfl

@[simp]
theorem adlerLaxSupermatrix_P_10 {F : Type*} [CommRing F] {n : ℕ} (a lam : F)
    (s : GrassmannState12 F n) :
    (adlerLaxSupermatrix a lam s).P 1 0 =
      s.1 ^ 2 + grassmannOddMul s.2.1 s.2.2 - algebraMap F (GrassmannEven F n) a +
        algebraMap F (GrassmannEven F n) lam := by
  rw [adlerLaxSupermatrix]; rfl

@[simp]
theorem adlerLaxSupermatrix_P_11 {F : Type*} [CommRing F] {n : ℕ} (a lam : F)
    (s : GrassmannState12 F n) :
    (adlerLaxSupermatrix a lam s).P 1 1 = s.1 := by
  rw [adlerLaxSupermatrix]; rfl

@[simp]
theorem adlerLaxSupermatrix_Q_00 {F : Type*} [CommRing F] {n : ℕ} (a lam : F)
    (s : GrassmannState12 F n) :
    (adlerLaxSupermatrix a lam s).Q 0 0 = 0 := by
  rw [adlerLaxSupermatrix]; rfl

@[simp]
theorem adlerLaxSupermatrix_Q_10 {F : Type*} [CommRing F] {n : ℕ} (a lam : F)
    (s : GrassmannState12 F n) :
    (adlerLaxSupermatrix a lam s).Q 1 0 = s.2.1 := by
  rw [adlerLaxSupermatrix]; rfl

@[simp]
theorem adlerLaxSupermatrix_R_00 {F : Type*} [CommRing F] {n : ℕ} (a lam : F)
    (s : GrassmannState12 F n) :
    (adlerLaxSupermatrix a lam s).R 0 0 = s.2.2 := by
  rw [adlerLaxSupermatrix]; rfl

@[simp]
theorem adlerLaxSupermatrix_R_01 {F : Type*} [CommRing F] {n : ℕ} (a lam : F)
    (s : GrassmannState12 F n) :
    (adlerLaxSupermatrix a lam s).R 0 1 = 0 := by
  rw [adlerLaxSupermatrix]; rfl

@[simp]
theorem adlerLaxSupermatrix_S {F : Type*} [CommRing F] {n : ℕ} (a lam : F)
    (s : GrassmannState12 F n) :
    (adlerLaxSupermatrix a lam s).S = 1 := by
  rw [adlerLaxSupermatrix]
  ext i j; fin_cases i; fin_cases j; rfl

/-- The ambient `3 \times 3` Lax matrix over `\Gamma(n)`. -/
def adlerLaxMatrix {F : Type*} [CommRing F] {n : ℕ} (a lam : F)
    (s : GrassmannState12 F n) : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1)
      (ExteriorAlgebra F (Fin n → F)) :=
  (adlerLaxSupermatrix a lam s).toMatrix

/-- Definitional unfolding of `adlerLaxMatrix`. -/
theorem adlerLaxMatrix_def {F : Type*} [CommRing F] {n : ℕ} (a lam : F)
    (s : GrassmannState12 F n) :
    adlerLaxMatrix a lam s = (adlerLaxSupermatrix a lam s).toMatrix := by
  rw [adlerLaxMatrix]

/-- The Lax matrix `\mathcal{L}_a(x, \bm{\chi})` has constant superdeterminant `a - \lambda`,
independent of `(x, \chi_1, \chi_2)`. -/
theorem grassmannSuperdet_adlerLaxSupermatrix {F : Type*} [CommRing F] {n : ℕ}
    (a lam : F) (s : GrassmannState12 F n) :
    grassmannSuperdet (adlerLaxSupermatrix a lam s) =
      algebraMap F (GrassmannEven F n) (a - lam) := by
  rw [grassmannSuperdet_def]
  simp only [adlerLaxSupermatrix_S, inv_one, Matrix.det_one, Ring.inverse_one, mul_one,
    Superalgebra.evenOddMulRight_one_right]
  have hschur : (adlerLaxSupermatrix a lam s).P -
      Superalgebra.oddMulOdd (adlerLaxSupermatrix a lam s).Q (adlerLaxSupermatrix a lam s).R =
      Matrix.of fun i j : Fin 2 ↦
        match i.1, j.1 with
        | 0, 0 => s.1
        | 0, 1 => 1
        | 1, 0 => s.1 ^ 2 - algebraMap F (GrassmannEven F n) a +
            algebraMap F (GrassmannEven F n) lam
        | _, _ => s.1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Superalgebra.oddMulOdd_def, grassmannOddMul_def]
    abel
  rw [hschur, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, map_sub]
  ring

private theorem adlerLax_mul_P_zero_zero {F : Type*} [CommRing F] {n : ℕ}
    (a b lam : F) (x y : GrassmannEven F n) (χ₁ χ₂ ψ₁ ψ₂ : GrassmannOdd F n) :
    (adlerLaxSupermatrix a lam (x, χ₁, χ₂) * adlerLaxSupermatrix b lam (y, ψ₁, ψ₂)).P 0 0 =
      x * y + (y ^ 2 + grassmannOddMul ψ₁ ψ₂ - algebraMap F (GrassmannEven F n) b +
        algebraMap F (GrassmannEven F n) lam) := by
  apply Subtype.ext
  simp [Superalgebra.EvenSupermatrix.mul_P, Matrix.mul_apply, Fin.sum_univ_two,
    Superalgebra.oddMulOdd_def, grassmannOddMul_def]

private theorem adlerLax_mul_P_zero_one {F : Type*} [CommRing F] {n : ℕ}
    (a b lam : F) (x y : GrassmannEven F n) (χ₁ χ₂ ψ₁ ψ₂ : GrassmannOdd F n) :
    (adlerLaxSupermatrix a lam (x, χ₁, χ₂) * adlerLaxSupermatrix b lam (y, ψ₁, ψ₂)).P 0 1 =
      x + y := by
  apply Subtype.ext
  simp [Superalgebra.EvenSupermatrix.mul_P, Matrix.mul_apply, Fin.sum_univ_two,
    Superalgebra.oddMulOdd_def]

private theorem adlerLax_mul_P_one_zero {F : Type*} [CommRing F] {n : ℕ}
    (a b lam : F) (x y : GrassmannEven F n) (χ₁ χ₂ ψ₁ ψ₂ : GrassmannOdd F n) :
    (adlerLaxSupermatrix a lam (x, χ₁, χ₂) * adlerLaxSupermatrix b lam (y, ψ₁, ψ₂)).P 1 0 =
      (x ^ 2 + grassmannOddMul χ₁ χ₂ - algebraMap F (GrassmannEven F n) a +
        algebraMap F (GrassmannEven F n) lam) * y +
      x * (y ^ 2 + grassmannOddMul ψ₁ ψ₂ - algebraMap F (GrassmannEven F n) b +
        algebraMap F (GrassmannEven F n) lam) +
      grassmannOddMul χ₁ ψ₂ := by
  apply Subtype.ext
  simp [Superalgebra.EvenSupermatrix.mul_P, Matrix.mul_apply, Fin.sum_univ_two,
    Superalgebra.oddMulOdd_def, grassmannOddMul_def]

private theorem adlerLax_mul_P_one_one {F : Type*} [CommRing F] {n : ℕ}
    (a b lam : F) (x y : GrassmannEven F n) (χ₁ χ₂ ψ₁ ψ₂ : GrassmannOdd F n) :
    (adlerLaxSupermatrix a lam (x, χ₁, χ₂) * adlerLaxSupermatrix b lam (y, ψ₁, ψ₂)).P 1 1 =
      (x ^ 2 + grassmannOddMul χ₁ χ₂ - algebraMap F (GrassmannEven F n) a +
        algebraMap F (GrassmannEven F n) lam) + x * y := by
  apply Subtype.ext
  simp [Superalgebra.EvenSupermatrix.mul_P, Matrix.mul_apply, Fin.sum_univ_two,
    Superalgebra.oddMulOdd_def, grassmannOddMul_def]

/-- Matrix refactorization theorem (`\eqref{refact M}` of `arXiv:2012.15121v1`):
`\mathcal{L}_a(u, \bm{\xi}) \mathcal{L}_b(v, \bm{\eta}) =
\mathcal{L}_b(y, \bm{\psi}) \mathcal{L}_a(x, \bm{\chi})` on `grassmannAdlerDomain F n`. -/
theorem isLaxRefactorizationOn_grassmannAdler {F : Type*} [Field F] [CharZero F] (n : ℕ)
    (lam : F) :
    IsLaxRefactorizationOn (fun a b ↦ grassmannAdlerMap (F := F) (n := n) a b)
      (fun a ↦ adlerLaxSupermatrix a lam) (fun _ _ ↦ grassmannAdlerDomain F n) := by
  rw [isLaxRefactorizationOn_iff]
  intro a b ⟨x, χ₁, χ₂⟩ ⟨y, ψ₁, ψ₂⟩ hs
  rw [mem_grassmannAdlerDomain_iff] at hs
  rw [grassmannAdlerMap_def]
  dsimp only
  obtain ⟨c, hc_def⟩ : ∃ c, c = algebraMap F (GrassmannEven F n) (a - b) := ⟨_, rfl⟩
  obtain ⟨sInv, hsInv_def⟩ : ∃ sInv, sInv = Ring.inverse (x + y) := ⟨_, rfl⟩
  obtain ⟨α, hα_def⟩ : ∃ α, α = c * sInv := ⟨_, rfl⟩
  obtain ⟨η, hη_def⟩ : ∃ η, η = grassmannOddMul χ₁ ψ₂ := ⟨_, rfl⟩
  obtain ⟨δ, hδ_def⟩ : ∃ δ, δ = c * Ring.inverse (x + y - η) := ⟨_, rfl⟩
  rw [← hc_def, ← hsInv_def, ← hα_def, ← hη_def, ← hδ_def]
  have hs_mul : (x + y) * sInv = 1 := by
    rw [hsInv_def]; exact Ring.mul_inverse_cancel (x + y) hs
  have hδα : δ = α + c * sInv ^ 2 * η := by
    rw [hδ_def, hα_def, hsInv_def, hη_def, ringInverse_sub_grassmannOddMul hs χ₁ ψ₂]
    ring
  have hη2 : η * η = 0 := by rw [hη_def, ← sq]; exact grassmannOddMul_sq χ₁ ψ₂
  have hη_χ₁χ₂ : η * grassmannOddMul χ₁ χ₂ = 0 := by
    rw [hη_def]; exact grassmannOddMul_mul_grassmannOddMul_left χ₁ ψ₂ χ₂
  have hη_ψ₁ψ₂ : grassmannOddMul ψ₁ ψ₂ * η = 0 := by
    rw [hη_def]; exact grassmannOddMul_mul_grassmannOddMul_right ψ₁ χ₁ ψ₂
  have hα_s : (x + y) * α = c := by
    calc (x + y) * α = c * ((x + y) * sInv) := by rw [hα_def]; ring
      _ = c := by rw [hs_mul, mul_one]
  have hδ_s : (x + y) * δ = c + α * η := by
    rw [hδα]
    calc (x + y) * (α + c * sInv ^ 2 * η)
        = (x + y) * α + ((x + y) * sInv) * (c * sInv) * η := by ring
      _ = c + α * η := by rw [hα_s, hs_mul, hα_def, one_mul]
  have hδ_η : δ * η = α * η := by
    rw [hδα]
    calc (α + c * sInv ^ 2 * η) * η = α * η + c * sInv ^ 2 * (η * η) := by ring
      _ = α * η := by rw [hη2, mul_zero, add_zero]
  have hδ2_s : δ ^ 2 * (x + y) = δ * c + α ^ 2 * η := by
    calc δ ^ 2 * (x + y) = δ * ((x + y) * δ) := by ring
      _ = δ * (c + α * η) := by rw [hδ_s]
      _ = δ * c + α * (δ * η) := by ring
      _ = δ * c + α ^ 2 * η := by rw [hδ_η]; ring
  have hc : c = algebraMap F (GrassmannEven F n) a - algebraMap F (GrassmannEven F n) b := by
    rw [hc_def]; exact map_sub _ a b
  ext i j
  · fin_cases i <;> fin_cases j <;> apply congrArg Subtype.val
    · simp only [Fin.zero_eta, adlerLax_mul_P_zero_zero, grassmannOddMul_add_right,
        grassmannOddMul_evenSmulOdd_right, ← hη_def]
      linear_combination -hδ_s - hc
    · simp only [Fin.zero_eta, Fin.mk_one, adlerLax_mul_P_zero_one]
      ring
    · simp only [Fin.zero_eta, Fin.mk_one, adlerLax_mul_P_one_zero, grassmannOddMul_sub_left,
        grassmannOddMul_add_right, grassmannOddMul_evenSmulOdd_left,
        grassmannOddMul_evenSmulOdd_right, ← hη_def]
      have h1 : ((y + δ) ^ 2 + (grassmannOddMul ψ₁ ψ₂ - α * η) -
          algebraMap F (GrassmannEven F n) a + algebraMap F (GrassmannEven F n) lam) * (x - δ) +
          (y + δ) * ((x - δ) ^ 2 + (grassmannOddMul χ₁ χ₂ + α * η) -
          algebraMap F (GrassmannEven F n) b + algebraMap F (GrassmannEven F n) lam) +
          (grassmannOddMul ψ₁ χ₂ - α * grassmannOddMul χ₁ χ₂ +
            α * (grassmannOddMul ψ₁ ψ₂ - α * η)) =
          (y ^ 2 + grassmannOddMul ψ₁ ψ₂ - algebraMap F (GrassmannEven F n) b +
            algebraMap F (GrassmannEven F n) lam) * x +
          y * (x ^ 2 + grassmannOddMul χ₁ χ₂ - algebraMap F (GrassmannEven F n) a +
            algebraMap F (GrassmannEven F n) lam) +
          grassmannOddMul ψ₁ χ₂ +
          ((x - y) * ((x + y) * δ - (c + α * η)) - (δ ^ 2 * (x + y) - (δ * c + α ^ 2 * η)) -
          (δ - α) * grassmannOddMul ψ₁ ψ₂ + (δ - α) * grassmannOddMul χ₁ χ₂ +
          ((2 : GrassmannEven F n) * α) * (δ * η - α * η)) := by
        linear_combination (x - y - δ) * hc
      have hd1 : (δ - α) * grassmannOddMul ψ₁ ψ₂ = 0 := by
        rw [hδα]
        calc (α + c * sInv ^ 2 * η - α) * grassmannOddMul ψ₁ ψ₂
            = (c * sInv ^ 2) * (grassmannOddMul ψ₁ ψ₂ * η) := by ring
          _ = 0 := by rw [hη_ψ₁ψ₂, mul_zero]
      have hd2 : (δ - α) * grassmannOddMul χ₁ χ₂ = 0 := by
        rw [hδα]
        calc (α + c * sInv ^ 2 * η - α) * grassmannOddMul χ₁ χ₂
            = (c * sInv ^ 2) * (η * grassmannOddMul χ₁ χ₂) := by ring
          _ = 0 := by rw [hη_χ₁χ₂, mul_zero]
      have hz_rhs : (x - y) * ((x + y) * δ - (c + α * η)) -
          (δ ^ 2 * (x + y) - (δ * c + α ^ 2 * η)) -
          (δ - α) * grassmannOddMul ψ₁ ψ₂ + (δ - α) * grassmannOddMul χ₁ χ₂ +
          ((2 : GrassmannEven F n) * α) * (δ * η - α * η) = 0 := by
        rw [hδ_s, hδ2_s, hd1, hd2, hδ_η]
        ring
      rw [h1, hz_rhs, add_zero]
    · simp only [Fin.mk_one, adlerLax_mul_P_one_one, grassmannOddMul_sub_left,
        grassmannOddMul_evenSmulOdd_left, ← hη_def]
      linear_combination hδ_s + hc
  · fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Superalgebra.EvenSupermatrix.mul_Q,
        Matrix.add_apply, Superalgebra.evenOddMulLeft_def, Superalgebra.evenOddMulRight_def,
        Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one,
        adlerLaxSupermatrix_P_00, adlerLaxSupermatrix_P_01, adlerLaxSupermatrix_P_10,
        adlerLaxSupermatrix_P_11, adlerLaxSupermatrix_Q_00, adlerLaxSupermatrix_Q_10,
        adlerLaxSupermatrix_S, Matrix.one_apply_eq]
    · simp
    · simp only [Submodule.coe_sub, evenSmulOdd_def, Submodule.coe_add, ZeroMemClass.coe_zero,
        mul_zero, zero_add]
      have h1coe : ((1 : GrassmannEven F n) : ExteriorAlgebra F (Fin n → F)) = 1 := rfl
      rw [h1coe, mul_one, mul_one]
      have hδαχ : ((δ : ExteriorAlgebra F (Fin n → F)) - α) * χ₁ = 0 := by
        have hsub : δ - α = c * sInv ^ 2 * η := by rw [hδα]; ring
        have hcoe : (δ : ExteriorAlgebra F (Fin n → F)) - α =
            ((c * sInv ^ 2 : GrassmannEven F n) : ExteriorAlgebra F (Fin n → F)) *
              ((χ₁ : ExteriorAlgebra F (Fin n → F)) * ψ₂) := by
          simpa [hη_def, grassmannOddMul_def, mul_assoc] using congrArg Subtype.val hsub
        rw [hcoe, mul_assoc ((c * sInv ^ 2 : GrassmannEven F n) : ExteriorAlgebra F (Fin n → F)),
          mul_assoc (χ₁ : ExteriorAlgebra F (Fin n → F)),
          grassmannOdd_anticomm ψ₂ χ₁, mul_neg, ← mul_assoc,
          grassmannOdd_mul_self χ₁, zero_mul, neg_zero, mul_zero]
      rw [← sub_eq_zero]
      calc ((y : ExteriorAlgebra F (Fin n → F)) + δ) * χ₁ + (ψ₁ - α * χ₁) -
            ((y : ExteriorAlgebra F (Fin n → F)) * χ₁ + ψ₁)
          = ((δ : ExteriorAlgebra F (Fin n → F)) - α) * χ₁ := by
            rw [add_mul, sub_mul]; abel
        _ = 0 := hδαχ
  · fin_cases i; fin_cases j
    · simp only [Fin.zero_eta, Superalgebra.EvenSupermatrix.mul_R,
        Matrix.add_apply, Superalgebra.evenOddMulLeft_def, Superalgebra.evenOddMulRight_def,
        Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one,
        adlerLaxSupermatrix_P_00, adlerLaxSupermatrix_P_10,
        adlerLaxSupermatrix_R_00, adlerLaxSupermatrix_R_01,
        adlerLaxSupermatrix_S, Matrix.one_apply_eq,
        Submodule.coe_add, evenSmulOdd_def, Submodule.coe_sub, ZeroMemClass.coe_zero,
        zero_mul, add_zero]
      have h1coe : ((1 : GrassmannEven F n) : ExteriorAlgebra F (Fin n → F)) = 1 := rfl
      rw [h1coe, one_mul, one_mul]
      have hψδα : (ψ₂ : ExteriorAlgebra F (Fin n → F)) * (α - δ) = 0 := by
        have hsub : α - δ = -(c * sInv ^ 2 * η) := by rw [hδα]; ring
        have hcoe : (α : ExteriorAlgebra F (Fin n → F)) - δ =
            -((c * sInv ^ 2 : GrassmannEven F n) : ExteriorAlgebra F (Fin n → F)) *
              ((χ₁ : ExteriorAlgebra F (Fin n → F)) * ψ₂) := by
          simpa [hη_def, grassmannOddMul_def, mul_assoc] using congrArg Subtype.val hsub
        have hcomm : (ψ₂ : ExteriorAlgebra F (Fin n → F)) *
            ((c * sInv ^ 2 : GrassmannEven F n) : ExteriorAlgebra F (Fin n → F)) =
            ((c * sInv ^ 2 : GrassmannEven F n) : ExteriorAlgebra F (Fin n → F)) * ψ₂ :=
          (grassmannEven_comm (c * sInv ^ 2) ψ₂).symm
        rw [hcoe, neg_mul, mul_neg, ← mul_assoc (ψ₂ : ExteriorAlgebra F (Fin n → F)),
          hcomm,
          mul_assoc ((c * sInv ^ 2 : GrassmannEven F n) : ExteriorAlgebra F (Fin n → F)),
          ← mul_assoc (ψ₂ : ExteriorAlgebra F (Fin n → F)) χ₁ ψ₂,
          grassmannOdd_anticomm ψ₂ χ₁, neg_mul, mul_assoc, grassmannOdd_mul_self ψ₂,
          mul_zero, neg_zero, mul_zero, neg_zero]
      rw [← sub_eq_zero]
      calc (ψ₂ : ExteriorAlgebra F (Fin n → F)) * ((x : ExteriorAlgebra F (Fin n → F)) - δ) +
            (χ₂ + α * ψ₂) -
            ((ψ₂ : ExteriorAlgebra F (Fin n → F)) * x + χ₂)
          = ((ψ₂ : ExteriorAlgebra F (Fin n → F)) * x -
              (ψ₂ : ExteriorAlgebra F (Fin n → F)) * δ) +
              (χ₂ + (ψ₂ : ExteriorAlgebra F (Fin n → F)) * α) -
              ((ψ₂ : ExteriorAlgebra F (Fin n → F)) * x + χ₂) := by
            rw [mul_sub, grassmannEven_comm α ψ₂]
        _ = (ψ₂ : ExteriorAlgebra F (Fin n → F)) * α -
              (ψ₂ : ExteriorAlgebra F (Fin n → F)) * δ := by abel
        _ = (ψ₂ : ExteriorAlgebra F (Fin n → F)) *
              ((α : ExteriorAlgebra F (Fin n → F)) - δ) := by
            rw [mul_sub]
        _ = 0 := hψδα
    · simp
  · fin_cases i; fin_cases j
    simp [Superalgebra.EvenSupermatrix.mul_S, Superalgebra.oddMulOdd_def]

end LaxMatrix

end Papers.arxiv_2012_15121
