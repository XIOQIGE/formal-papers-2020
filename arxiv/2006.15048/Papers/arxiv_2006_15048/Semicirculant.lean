module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Moucouf, "Arbitrary positive
   powers of semicirculant and r-circulant matrices", arXiv:2006.15048 (v1),
   https://arxiv.org/abs/2006.15048. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.NatAbs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.LinearAlgebra.Matrix.SuperdiagonalShift

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Semicirculant, r-Circulant, and Infinite Semicirculant Matrix Foundations

Matrix and operator foundations for Mohammed Moucouf's *Arbitrary positive powers of
semicirculant and r-circulant matrices* (`arXiv:2006.15048v1`):

* Finite `r`-circulant matrices `rCirculant`, sequence-indexed `rCirculantSeq`, circulant matrices
  `circulantMat` (bridged to `Matrix.circulant`), and first-row `strip` extraction.
* Finite semicirculant matrices `semicirculant` (and `semicirculantSeq`), decomposed as
  polynomials in `TauCeti.superdiagonalShift`.
* Column-finite matrices `ColFinite I R` and infinite semicirculant matrices `infSemicirculant` in
  `ColFinite ℕ R`, the infinite Jordan shift `infJordanShift`, finite-to-infinite power
  compatibility, the subring `infSemicirculantSubring`, and the ring isomorphism
  `powerSeriesEquivInfSemicirculant` with `PowerSeries R`.
* The linear Hadamard floor-power operator `hadamardFloorPow`.
* The basic `r`-circulant permutation matrix `rCirculantShift`, its power reduction modulo `n`,
  and closure of `r`-circulant matrices under taking powers.

## Main declarations

* `rCirculant`, `rCirculantSeq`, `circulantMat`, `strip`.
* `semicirculant`, `semicirculantSeq`, `semicirculant_eq_sum_superdiagonalShift_pow`.
* `IsColFinite`, `ColFinite`, `infSemicirculant`, `infJordanShift`,
  `semicirculantSeq_pow_apply_eq_infSemicirculant_pow`, `infSemicirculantSubring`,
  `powerSeriesEquivInfSemicirculant`.
* `hadamardFloorPow`, `hadamardFloorPow_infSemicirculant`.
* `rCirculantShift`, `rCirculantShift_pow_self`, `rCirculantShift_pow_eq`,
  `rCirculant_eq_sum_shift_pow`, `rCirculant_pow_eq_rCirculant`.

## Source correspondence

* `main.tex` (`arXiv:2006.15048v1`):
  Section 1 (Eqs. (1.1), (1.3), and linear map `T_{n,r}`), Section 2, Section 3 (infinite
  semicirculant power bridge), and Section 4 (Eq. (4.1) and Remark 4.2(1)).
-/

@[expose] public section

namespace Papers.arxiv_2006_15048

section RCirculant

variable {R : Type*}

/-- An `n × n` `r`-circulant matrix over `R` determined by its first row `c : Fin n → R` and
parameter `r : R`. -/
def rCirculant [Mul R] (n : ℕ) (r : R) (c : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun (i j : Fin n) ↦
    if h : (i : ℕ) ≤ j then c ⟨j - i, by omega⟩ else r * c ⟨n + j - i, by omega⟩

theorem rCirculant_def [Mul R] (n : ℕ) (r : R) (c : Fin n → R) :
    rCirculant n r c = Matrix.of fun (i j : Fin n) ↦
      if h : (i : ℕ) ≤ j then c ⟨j - i, by omega⟩ else r * c ⟨n + j - i, by omega⟩ :=
  rfl

@[simp, grind =]
theorem rCirculant_apply [Mul R] (n : ℕ) (r : R) (c : Fin n → R) (i j : Fin n) :
    rCirculant n r c i j =
      if h : (i : ℕ) ≤ j then c ⟨j - i, by omega⟩ else r * c ⟨n + j - i, by omega⟩ :=
  rfl

@[simp]
theorem rCirculant_zero [MulZeroClass R] (n : ℕ) (r : R) :
    rCirculant n r (0 : Fin n → R) = 0 := by
  ext i j
  simp only [rCirculant_apply, Pi.zero_apply, mul_zero, dite_eq_ite, ite_self, Matrix.zero_apply]

theorem rCirculant_add [NonUnitalNonAssocSemiring R] (n : ℕ) (r : R) (c d : Fin n → R) :
    rCirculant n r (c + d) = rCirculant n r c + rCirculant n r d := by
  ext i j
  simp only [rCirculant_apply, Pi.add_apply, Matrix.add_apply]
  split_ifs <;> simp [mul_add]

theorem rCirculant_sub [NonUnitalNonAssocRing R] (n : ℕ) (r : R) (c d : Fin n → R) :
    rCirculant n r (c - d) = rCirculant n r c - rCirculant n r d := by
  ext i j
  simp only [rCirculant_apply, Pi.sub_apply, Matrix.sub_apply]
  split_ifs <;> simp [mul_sub]

theorem rCirculant_neg [NonUnitalNonAssocRing R] (n : ℕ) (r : R) (c : Fin n → R) :
    rCirculant n r (-c) = -rCirculant n r c := by
  ext i j
  simp only [rCirculant_apply, Pi.neg_apply, Matrix.neg_apply]
  split_ifs <;> simp

theorem rCirculant_smul [CommMonoid R] (n : ℕ) (r s : R) (c : Fin n → R) :
    rCirculant n r (s • c) = s • rCirculant n r c := by
  ext i j
  simp only [rCirculant_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · rfl
  · exact mul_left_comm r s _

theorem rCirculant_sum {ι : Type*} [NonUnitalNonAssocSemiring R] (n : ℕ) (r : R) (s : Finset ι)
    (f : ι → Fin n → R) :
    rCirculant n r (∑ x ∈ s, f x) = ∑ x ∈ s, rCirculant n r (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => simp [Finset.sum_insert hx, rCirculant_add, ih]

/-- For positive `n`, `rCirculant n r` is injective because the first row recovers `c`. -/
theorem rCirculant_injective [Mul R] (n : ℕ) [NeZero n] (r : R) :
    Function.Injective (rCirculant n r) := by
  intro c d h
  ext j
  have hij := congrFun (congrFun h ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩) j
  simpa [rCirculant_apply] using hij

/-- An `n × n` `r`-circulant matrix determined by the first `n` terms of a sequence `c : ℕ → R`. -/
def rCirculantSeq [Mul R] (n : ℕ) (r : R) (c : ℕ → R) : Matrix (Fin n) (Fin n) R :=
  rCirculant n r fun j ↦ c j.val

theorem rCirculantSeq_def [Mul R] (n : ℕ) (r : R) (c : ℕ → R) :
    rCirculantSeq n r c = rCirculant n r fun j ↦ c j.val :=
  rfl

@[simp, grind =]
theorem rCirculantSeq_apply [Mul R] (n : ℕ) (r : R) (c : ℕ → R) (i j : Fin n) :
    rCirculantSeq n r c i j =
      if (i : ℕ) ≤ j then c (j - i) else r * c (n + j - i) :=
  rfl

@[simp]
theorem rCirculantSeq_zero [MulZeroClass R] (n : ℕ) (r : R) :
    rCirculantSeq n r (0 : ℕ → R) = 0 :=
  rCirculant_zero n r

theorem rCirculantSeq_add [NonUnitalNonAssocSemiring R] (n : ℕ) (r : R) (c d : ℕ → R) :
    rCirculantSeq n r (c + d) = rCirculantSeq n r c + rCirculantSeq n r d :=
  rCirculant_add n r (fun j ↦ c j.val) (fun j ↦ d j.val)

theorem rCirculantSeq_smul [CommMonoid R] (n : ℕ) (r s : R) (c : ℕ → R) :
    rCirculantSeq n r (s • c) = s • rCirculantSeq n r c :=
  rCirculant_smul n r s (fun j ↦ c j.val)

theorem rCirculantSeq_sum {ι : Type*} [NonUnitalNonAssocSemiring R] (n : ℕ) (r : R) (s : Finset ι)
    (f : ι → ℕ → R) :
    rCirculantSeq n r (∑ x ∈ s, f x) = ∑ x ∈ s, rCirculantSeq n r (f x) := by
  ext i j
  simp only [rCirculantSeq_apply, Matrix.sum_apply, Finset.sum_apply]
  split_ifs <;> simp [Finset.mul_sum]

/-- If `c m = 0` for all `m < n`, then `rCirculantSeq n r c = 0`. -/
theorem rCirculantSeq_eq_zero_of_forall_eq_zero [MulZeroClass R] (n : ℕ) (r : R) {c : ℕ → R}
    (hc : ∀ m < n, c m = 0) : rCirculantSeq n r c = 0 := by
  rw [rCirculantSeq_def, show (fun j : Fin n ↦ c j.val) = 0 from funext fun j ↦ hc j.val j.isLt,
    rCirculant_zero]

/-- An `n × n` circulant matrix over `R` determined by its first row `c : Fin n → R`. -/
def circulantMat [Mul R] [One R] (n : ℕ) (c : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  rCirculant n 1 c

theorem circulantMat_def [Mul R] [One R] (n : ℕ) (c : Fin n → R) :
    circulantMat n c = rCirculant n 1 c :=
  rfl

@[simp, grind =]
theorem circulantMat_apply [MulOneClass R] (n : ℕ) (c : Fin n → R) (i j : Fin n) :
    circulantMat n c i j =
      if h : (i : ℕ) ≤ j then c ⟨j - i, by omega⟩ else c ⟨n + j - i, by omega⟩ := by
  simp only [circulantMat_def, rCirculant_apply, one_mul]

/-- `circulantMat n c` coincides with the transpose of Mathlib's `Matrix.circulant c`. -/
theorem circulantMat_eq_transpose_circulant [MulOneClass R] (n : ℕ) (c : Fin n → R) :
    circulantMat n c = Matrix.transpose (Matrix.circulant c) := by
  ext i j
  simp only [circulantMat_apply, Matrix.transpose_apply, Matrix.circulant_apply]
  split_ifs with h
  · congr 1
    ext
    exact (Fin.coe_sub_iff_le.mpr h).symm
  · have hlt : j < i := lt_of_not_ge h
    congr 1
    ext
    exact (Fin.coe_sub_iff_lt.mpr hlt).symm

/-- The `p`-th strip of an `n × n` matrix `M`, given by its first-row entry `M 0 p`. -/
def strip {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (p : Fin n) : R :=
  M ⟨0, Fin.pos p⟩ p

theorem strip_def {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (p : Fin n) :
    strip M p = M ⟨0, Fin.pos p⟩ p :=
  rfl

@[simp, grind =]
theorem strip_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (p : Fin n) :
    strip M p = M ⟨0, Fin.pos p⟩ p :=
  rfl

@[simp]
theorem strip_rCirculant [Mul R] (n : ℕ) (r : R) (c : Fin n → R) :
    strip (rCirculant n r c) = c := by
  ext p
  simp [strip_apply, rCirculant_apply]

@[simp]
theorem strip_rCirculantSeq [Mul R] (n : ℕ) (r : R) (c : ℕ → R) :
    strip (rCirculantSeq n r c) = fun p : Fin n ↦ c p.val :=
  strip_rCirculant n r fun j ↦ c j.val

theorem strip_add [Add R] {n : ℕ} (M N : Matrix (Fin n) (Fin n) R) :
    strip (M + N) = strip M + strip N :=
  rfl

theorem strip_smul {S : Type*} [SMul S R] {n : ℕ} (s : S) (M : Matrix (Fin n) (Fin n) R) :
    strip (s • M) = s • strip M :=
  rfl

theorem strip_sum {ι : Type*} [AddCommMonoid R] {n : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin n) (Fin n) R) :
    strip (∑ x ∈ s, f x) = ∑ x ∈ s, strip (f x) := by
  ext p
  simp only [strip_apply, Matrix.sum_apply, Finset.sum_apply]

end RCirculant

section Semicirculant

variable {R : Type*}

/-- An `n × n` upper-triangular Toeplitz (semicirculant) matrix over `R` determined by its first
row `a : Fin n → R`. -/
def semicirculant [Zero R] (n : ℕ) (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun (i j : Fin n) ↦ if h : (i : ℕ) ≤ j then a ⟨j - i, by omega⟩ else 0

theorem semicirculant_def [Zero R] (n : ℕ) (a : Fin n → R) :
    semicirculant n a =
      Matrix.of fun (i j : Fin n) ↦ if h : (i : ℕ) ≤ j then a ⟨j - i, by omega⟩ else 0 :=
  rfl

@[simp, grind =]
theorem semicirculant_apply [Zero R] (n : ℕ) (a : Fin n → R) (i j : Fin n) :
    semicirculant n a i j = if h : (i : ℕ) ≤ j then a ⟨j - i, by omega⟩ else 0 :=
  rfl

/-- A semicirculant matrix is a `0`-circulant matrix. -/
theorem semicirculant_eq_rCirculant_zero [MulZeroClass R] (n : ℕ) (a : Fin n → R) :
    semicirculant n a = rCirculant n 0 a := by
  ext i j
  simp only [semicirculant_apply, rCirculant_apply, zero_mul]

private theorem superdiagonalShift_pow_apply [Semiring R] (n m : ℕ) (i j : Fin n) :
    ((TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) R) ^ m) i j =
      if (j : ℕ) = i + m then 1 else 0 := by
  induction m generalizing i j with
  | zero =>
    simp only [pow_zero, add_zero, Matrix.one_apply, Fin.ext_iff, eq_comm]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, TauCeti.superdiagonalShift_apply]
    by_cases hij : (j : ℕ) = (i : ℕ) + (m + 1)
    · have hik : (i : ℕ) + m < n := by omega
      let k₀ : Fin n := ⟨(i : ℕ) + m, hik⟩
      have hk₀ : (k₀ : ℕ) = i + m := rfl
      rw [ite_eq_left hij, Finset.sum_eq_single k₀]
      · rw [ite_eq_left hk₀, ite_eq_left (by omega), one_mul]
      · intro k _ hk
        have hne : (k : ℕ) ≠ (i : ℕ) + m := fun h ↦ hk (Fin.ext h)
        simp [hne]
      · intro hk; exact False.elim (hk (Finset.mem_univ k₀))
    · rw [ite_eq_right hij]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with h1 h2
      · omega
      · simp
      · simp
      · simp

/-- Polynomial representation of a finite semicirculant matrix in the superdiagonal Jordan block.
-/
theorem semicirculant_eq_sum_superdiagonalShift_pow [Semiring R] (n : ℕ) (a : Fin n → R) :
    semicirculant n a =
      ∑ m : Fin n, a m • (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) R) ^ (m : ℕ) := by
  ext i j
  rw [semicirculant_apply, Matrix.sum_apply]
  simp_rw [Matrix.smul_apply, smul_eq_mul, superdiagonalShift_pow_apply]
  split_ifs with hij
  · let m₀ : Fin n := ⟨(j : ℕ) - i, by omega⟩
    have hm₀ : (j : ℕ) = i + m₀ := by dsimp [m₀]; omega
    rw [Finset.sum_eq_single m₀]
    · rw [ite_eq_left hm₀, mul_one]
    · intro m _ hm
      have hne : (j : ℕ) ≠ (i : ℕ) + (m : ℕ) := fun h ↦ hm (Fin.ext (by omega))
      simp [hne]
    · intro hm; exact False.elim (hm (Finset.mem_univ m₀))
  · symm
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hne : (j : ℕ) ≠ (i : ℕ) + (m : ℕ) := by omega
    simp [hne]

/-- An `n × n` semicirculant matrix determined by the first `n` terms of a sequence `a : ℕ → R`.
-/
def semicirculantSeq [Zero R] (n : ℕ) (a : ℕ → R) : Matrix (Fin n) (Fin n) R :=
  semicirculant n fun j ↦ a j.val

theorem semicirculantSeq_def [Zero R] (n : ℕ) (a : ℕ → R) :
    semicirculantSeq n a = semicirculant n fun j ↦ a j.val :=
  rfl

@[simp, grind =]
theorem semicirculantSeq_apply [Zero R] (n : ℕ) (a : ℕ → R) (i j : Fin n) :
    semicirculantSeq n a i j = if (i : ℕ) ≤ j then a (j - i) else 0 :=
  rfl

theorem semicirculantSeq_eq_rCirculantSeq_zero [MulZeroClass R] (n : ℕ) (a : ℕ → R) :
    semicirculantSeq n a = rCirculantSeq n 0 a :=
  semicirculant_eq_rCirculant_zero n fun j ↦ a j.val

end Semicirculant

section InfSemicirculant

section ColFiniteDef

variable {I : Type*} {R : Type*}

/-- A square `(I × I)`-matrix is column-finite if each column has finitely many nonzero entries. -/
def IsColFinite [Zero R] (A : Matrix I I R) : Prop :=
  ∀ j : I, {i : I | A i j ≠ 0}.Finite

theorem isColFinite_def [Zero R] (A : Matrix I I R) :
    IsColFinite A = ∀ j : I, {i : I | A i j ≠ 0}.Finite :=
  rfl

theorem isColFinite_iff [Zero R] {A : Matrix I I R} :
    IsColFinite A ↔ ∀ j : I, {i : I | A i j ≠ 0}.Finite :=
  Iff.rfl

theorem isColFinite_zero [Zero R] : IsColFinite (0 : Matrix I I R) := by
  intro j
  simp

theorem IsColFinite.add [Ring R] {A B : Matrix I I R} (hA : IsColFinite A) (hB : IsColFinite B) :
    IsColFinite (A + B) := by
  intro j
  refine ((hA j).union (hB j)).subset fun i hi ↦ ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, Classical.not_not] at h
  exact hi (by simp [h.1, h.2])

theorem IsColFinite.neg [Ring R] {A : Matrix I I R} (hA : IsColFinite A) :
    IsColFinite (-A) := by
  intro j
  simpa [IsColFinite] using hA j

theorem IsColFinite.sub [Ring R] {A B : Matrix I I R} (hA : IsColFinite A) (hB : IsColFinite B) :
    IsColFinite (A - B) :=
  sub_eq_add_neg A B ▸ hA.add hB.neg

/-- The ring of column-finite `(I × I)`-matrices over `R`. -/
def ColFinite (I : Type*) (R : Type*) [Ring R] :=
  {A : Matrix I I R // IsColFinite A}

namespace ColFinite

variable {I : Type*} {R : Type*} [Ring R]

instance instFunLike : FunLike (ColFinite I R) I (I → R) where
  coe A := A.1
  coe_injective := Subtype.val_injective

/-- Every `A : ColFinite I R` has finite column support in each column `j`. -/
theorem col_finite (A : ColFinite I R) (j : I) : {i : I | A i j ≠ 0}.Finite :=
  A.2 j

/-- Construct an element of `ColFinite I R` from a matrix and its column-finiteness proof. -/
def ofMatrix (A : Matrix I I R) (hA : IsColFinite A) : ColFinite I R :=
  ⟨A, hA⟩

@[simp, grind =]
theorem ofMatrix_apply (A : Matrix I I R) (hA : IsColFinite A) (i j : I) :
    ofMatrix A hA i j = A i j :=
  rfl

/-- The underlying `Matrix I I R` of a column-finite matrix. -/
def toMatrix (A : ColFinite I R) : Matrix I I R :=
  A.1

theorem toMatrix_def (A : ColFinite I R) : A.toMatrix = A.1 :=
  rfl

@[simp, grind =]
theorem toMatrix_apply (A : ColFinite I R) (i j : I) : A.toMatrix i j = A i j :=
  rfl

theorem toMatrix_isColFinite (A : ColFinite I R) : IsColFinite A.toMatrix :=
  A.2

theorem toMatrix_injective : Function.Injective (toMatrix (I := I) (R := R)) :=
  Subtype.val_injective

@[ext]
theorem ext {A B : ColFinite I R} (h : ∀ i j : I, A i j = B i j) : A = B :=
  Subtype.ext (Matrix.ext h)

instance instZero : Zero (ColFinite I R) :=
  ⟨⟨0, isColFinite_zero⟩⟩

@[simp, norm_cast]
theorem coe_zero : ⇑(0 : ColFinite I R) = 0 :=
  rfl

theorem zero_apply (i j : I) : (0 : ColFinite I R) i j = 0 :=
  rfl

instance instAdd : Add (ColFinite I R) :=
  ⟨fun A B ↦ ⟨A.1 + B.1, A.2.add B.2⟩⟩

@[simp, grind =]
theorem add_apply (A B : ColFinite I R) (i j : I) : (A + B) i j = A i j + B i j :=
  rfl

instance instNeg : Neg (ColFinite I R) :=
  ⟨fun A ↦ ⟨-A.1, A.2.neg⟩⟩

@[simp, grind =]
theorem neg_apply (A : ColFinite I R) (i j : I) : (-A) i j = -A i j :=
  rfl

instance instSub : Sub (ColFinite I R) :=
  ⟨fun A B ↦ ⟨A.1 - B.1, A.2.sub B.2⟩⟩

@[simp, grind =]
theorem sub_apply (A B : ColFinite I R) (i j : I) : (A - B) i j = A i j - B i j :=
  rfl

instance instSMulNat : SMul ℕ (ColFinite I R) :=
  ⟨fun n A ↦ ⟨n • A.1, fun j ↦ (A.2 j).subset fun _ hi h0 ↦ hi (by simp [h0])⟩⟩

@[simp, grind =]
theorem nsmul_apply (n : ℕ) (A : ColFinite I R) (i j : I) : (n • A) i j = n • A i j :=
  rfl

instance instSMulInt : SMul ℤ (ColFinite I R) :=
  ⟨fun n A ↦ ⟨n • A.1, fun j ↦ (A.2 j).subset fun _ hi h0 ↦ hi (by simp [h0])⟩⟩

@[simp, grind =]
theorem zsmul_apply (n : ℤ) (A : ColFinite I R) (i j : I) : (n • A) i j = n • A i j :=
  rfl

instance instAddCommGroup : AddCommGroup (ColFinite I R) :=
  toMatrix_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Diagonal column-finite matrix associated to a diagonal entry family `d : I → R`. -/
noncomputable def diagonal (d : I → R) : ColFinite I R :=
  ⟨Matrix.of fun i j ↦ @ite R (i = j) (Classical.propDecidable _) (d i) 0, fun j ↦ by
    refine (Set.finite_singleton j).subset fun i hi ↦ ?_
    rw [Set.mem_singleton_iff]
    by_contra hij
    exact hi (by simp [Matrix.of_apply, hij])⟩

theorem diagonal_def (d : I → R) (i j : I) :
    diagonal d i j = @ite R (i = j) (Classical.propDecidable _) (d i) 0 :=
  rfl

@[simp]
theorem diagonal_apply_same (d : I → R) (i : I) : diagonal d i i = d i := by
  classical
  change (if i = i then d i else 0) = d i
  simp

theorem diagonal_apply_ne (d : I → R) {i j : I} (h : i ≠ j) : diagonal d i j = 0 := by
  classical
  change (if i = j then d i else 0) = 0
  simp [h]

noncomputable instance instOne : One (ColFinite I R) :=
  ⟨diagonal fun _ ↦ 1⟩

theorem one_def : (1 : ColFinite I R) = diagonal fun _ ↦ 1 :=
  rfl

@[simp]
theorem one_apply_same (i : I) : (1 : ColFinite I R) i i = 1 :=
  diagonal_apply_same _ i

theorem one_apply_ne {i j : I} (h : i ≠ j) : (1 : ColFinite I R) i j = 0 :=
  diagonal_apply_ne _ h

/-- Product of two column-finite matrices is column-finite. -/
theorem mul_isColFinite (A B : ColFinite I R) :
    IsColFinite (Matrix.of fun i j ↦ ∑ᶠ k : I, A i k * B k j) := by
  classical
  intro j
  let S : Finset I := (B.col_finite j).toFinset
  let U : Finset I := S.biUnion fun k ↦ (A.col_finite k).toFinset
  refine U.finite_toSet.subset fun i hi ↦ ?_
  rw [Finset.mem_coe]
  by_contra hiU
  apply hi
  rw [Matrix.of_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_
  by_cases hkS : k ∈ S
  · have hik : A i k = 0 := by
      by_contra hne
      exact hiU (Finset.mem_biUnion.mpr ⟨k, hkS, (A.col_finite k).mem_toFinset.mpr hne⟩)
    simp [hik]
  · have hbk : B k j = 0 := by
      by_contra hne
      exact hkS ((B.col_finite j).mem_toFinset.mpr hne)
    simp [hbk]

noncomputable instance instMul : Mul (ColFinite I R) :=
  ⟨fun A B ↦ ⟨Matrix.of fun i j ↦ ∑ᶠ k : I, A i k * B k j, mul_isColFinite A B⟩⟩

@[simp, grind =]
theorem mul_apply (A B : ColFinite I R) (i j : I) : (A * B) i j = ∑ᶠ k : I, A i k * B k j :=
  rfl

theorem mul_apply_eq_sum_finset (A B : ColFinite I R) (i j : I) {s : Finset I}
    (hs : ∀ k : I, B k j ≠ 0 → k ∈ s) :
    (A * B) i j = ∑ k ∈ s, A i k * B k j := by
  rw [mul_apply, finsum_eq_sum_of_support_subset]
  exact fun k hk ↦ hs k fun h0 ↦ hk (by simp [h0])

noncomputable instance instRing : Ring (ColFinite I R) where
  __ := instAddCommGroup
  one := 1
  mul := (· * ·)
  zero_mul A := by
    ext i j
    simp [mul_apply]
  mul_zero A := by
    ext i j
    simp [mul_apply]
  one_mul A := by
    classical
    ext i j
    rw [mul_apply_eq_sum_finset 1 A i j (s := insert i (A.col_finite j).toFinset)]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        rw [one_apply_ne (Ne.symm hki), zero_mul]
      · intro hi
        exact False.elim (hi (Finset.mem_insert_self i _))
    · intro k hk
      exact Finset.mem_insert_of_mem ((A.col_finite j).mem_toFinset.mpr hk)
  mul_one A := by
    classical
    ext i j
    rw [mul_apply_eq_sum_finset A 1 i j (s := {j})]
    · simp
    · intro k hk
      rw [Finset.mem_singleton]
      by_contra hkj
      exact hk (one_apply_ne hkj)
  left_distrib A B C := by
    classical
    ext i j
    let s : Finset I := (B.col_finite j).toFinset ∪ (C.col_finite j).toFinset
    have hB : ∀ k, B k j ≠ 0 → k ∈ s := fun k hk ↦
      Finset.mem_union_left _ ((B.col_finite j).mem_toFinset.mpr hk)
    have hC : ∀ k, C k j ≠ 0 → k ∈ s := fun k hk ↦
      Finset.mem_union_right _ ((C.col_finite j).mem_toFinset.mpr hk)
    have hBC : ∀ k, (B + C) k j ≠ 0 → k ∈ s := by
      intro k hk
      by_contra hks
      have hBk : B k j = 0 := by
        by_contra h
        exact hks (hB k h)
      have hCk : C k j = 0 := by
        by_contra h
        exact hks (hC k h)
      exact hk (by simp [hBk, hCk])
    rw [add_apply, mul_apply_eq_sum_finset A (B + C) i j hBC,
      mul_apply_eq_sum_finset A B i j hB, mul_apply_eq_sum_finset A C i j hC,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_add]
  right_distrib A B C := by
    classical
    ext i j
    let s : Finset I := (C.col_finite j).toFinset
    have hC : ∀ k, C k j ≠ 0 → k ∈ s := fun k hk ↦ (C.col_finite j).mem_toFinset.mpr hk
    rw [add_apply, mul_apply_eq_sum_finset (A + B) C i j hC,
      mul_apply_eq_sum_finset A C i j hC, mul_apply_eq_sum_finset B C i j hC,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [add_mul]
  mul_assoc A B C := by
    classical
    ext i j
    let S : Finset I := (C.col_finite j).toFinset
    let T : Finset I := S.biUnion fun l ↦ (B.col_finite l).toFinset
    have hC : ∀ l, C l j ≠ 0 → l ∈ S := fun l hl ↦ (C.col_finite j).mem_toFinset.mpr hl
    have hBC : ∀ k, (B * C) k j ≠ 0 → k ∈ T := by
      intro k hk
      by_contra hkT
      apply hk
      rw [mul_apply_eq_sum_finset B C k j hC]
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hBkl : B k l = 0 := by
        by_contra hne
        exact hkT (Finset.mem_biUnion.mpr ⟨l, hl, (B.col_finite l).mem_toFinset.mpr hne⟩)
      simp [hBkl]
    rw [mul_apply_eq_sum_finset (A * B) C i j hC, mul_apply_eq_sum_finset A (B * C) i j hBC]
    have hlhs : ∑ l ∈ S, (A * B) i l * C l j =
        ∑ l ∈ S, ∑ k ∈ T, A i k * B k l * C l j := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [mul_apply_eq_sum_finset A B i l (s := T) fun k hk ↦
        Finset.mem_biUnion.mpr ⟨l, hl, (B.col_finite l).mem_toFinset.mpr hk⟩, Finset.sum_mul]
    have hrhs : ∑ k ∈ T, A i k * (B * C) k j =
        ∑ k ∈ T, ∑ l ∈ S, A i k * (B k l * C l j) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_apply_eq_sum_finset B C k j hC, Finset.mul_sum]
    rw [hlhs, hrhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ mul_assoc _ _ _

end ColFinite

end ColFiniteDef

section ColFiniteModule

variable {I : Type*} {R : Type*} [Ring R]

private theorem smul_isColFinite (c : R) (A : ColFinite I R) :
    IsColFinite (Matrix.of fun i j ↦ c * A i j) := by
  intro j
  refine (A.col_finite j).subset fun i hi ↦ ?_
  by_contra hij
  have h0 : A i j = 0 := Classical.not_not.mp hij
  exact hi (by simp [Matrix.of_apply, h0])

/-- Left scalar multiplication on column-finite `(I × I)`-matrices over a ring `R`. -/
instance instSMulColFinite : SMul R (ColFinite I R) where
  smul c A := ColFinite.ofMatrix (Matrix.of fun i j ↦ c * A i j) <| by
    exact smul_isColFinite c A

@[simp, grind =]
theorem colFinite_smul_apply (c : R) (A : ColFinite I R) (i j : I) :
    (c • A) i j = c * A i j :=
  rfl

/-- Left `R`-module structure on column-finite `(I × I)`-matrices over a ring `R`. -/
instance instModuleColFinite : Module R (ColFinite I R) where
  one_smul A := by ext i j; simp
  mul_smul c d A := by ext i j; simp [mul_assoc]
  smul_zero c := by ext i j; simp
  smul_add c A B := by ext i j; simp [mul_add]
  add_smul c d A := by ext i j; simp [add_mul]
  zero_smul A := by ext i j; simp

end ColFiniteModule

section RingTheory

variable {R : Type*} [Ring R]

/-- Upper-triangular Toeplitz matrices indexed by `ℕ` are column-finite. -/
theorem infSemicirculant_isColFinite (a : ℕ → R) :
    IsColFinite (Matrix.of fun i j ↦ if i ≤ j then a (j - i) else 0) := by
  intro j
  refine (Finset.range (j + 1)).finite_toSet.subset fun i hi ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hij
  exact hi (by simp [Matrix.of_apply, show ¬ i ≤ j by omega])

/-- The infinite semicirculant matrix `[a₀, a₁, a₂, ...]` in `ColFinite ℕ R`. -/
def infSemicirculant (a : ℕ → R) : ColFinite ℕ R :=
  ColFinite.ofMatrix (Matrix.of fun i j ↦ if i ≤ j then a (j - i) else 0)
    (infSemicirculant_isColFinite a)

theorem infSemicirculant_def (a : ℕ → R) :
    infSemicirculant a =
      ColFinite.ofMatrix (Matrix.of fun i j ↦ if i ≤ j then a (j - i) else 0)
        (infSemicirculant_isColFinite a) :=
  rfl

@[simp, grind =]
theorem infSemicirculant_apply (a : ℕ → R) (i j : ℕ) :
    infSemicirculant a i j = if i ≤ j then a (j - i) else 0 :=
  rfl

/-- Two infinite semicirculant matrices are equal if their generating sequences agree. -/
theorem infSemicirculant_ext {a b : ℕ → R} (h : ∀ m : ℕ, a m = b m) :
    infSemicirculant a = infSemicirculant b := by
  congr 1
  exact funext h

/-- `infSemicirculant` is injective because row `0` recovers the generating sequence. -/
theorem infSemicirculant_injective : Function.Injective (infSemicirculant (R := R)) := by
  intro a b h
  ext m
  have h0m := congrFun (DFunLike.congr_fun h 0) m
  simpa [infSemicirculant_apply] using h0m

@[simp]
theorem infSemicirculant_zero : infSemicirculant (0 : ℕ → R) = 0 := by
  ext i j
  simp

@[simp]
theorem infSemicirculant_one :
    infSemicirculant (fun m ↦ if m = 0 then (1 : R) else 0) = 1 := by
  ext i j
  rw [infSemicirculant_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · rw [ColFinite.one_apply_ne hij]
    by_cases hle : i ≤ j
    · simp [hle, show j - i ≠ 0 by omega]
    · simp [hle]

theorem infSemicirculant_add (a b : ℕ → R) :
    infSemicirculant (a + b) = infSemicirculant a + infSemicirculant b := by
  ext i j
  simp only [infSemicirculant_apply, Pi.add_apply, ColFinite.add_apply]
  split_ifs <;> simp

theorem infSemicirculant_sub (a b : ℕ → R) :
    infSemicirculant (a - b) = infSemicirculant a - infSemicirculant b := by
  ext i j
  simp only [infSemicirculant_apply, Pi.sub_apply, ColFinite.sub_apply]
  split_ifs <;> simp

theorem infSemicirculant_neg (a : ℕ → R) :
    infSemicirculant (-a) = -infSemicirculant a := by
  ext i j
  simp only [infSemicirculant_apply, Pi.neg_apply, ColFinite.neg_apply]
  split_ifs <;> simp

theorem infSemicirculant_smul (s : R) (a : ℕ → R) :
    infSemicirculant (s • a) = s • infSemicirculant a := by
  ext i j
  simp only [infSemicirculant_apply, Pi.smul_apply, colFinite_smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Product of two infinite semicirculant matrices is the infinite semicirculant matrix of their
Cauchy product. -/
theorem infSemicirculant_mul (a b : ℕ → R) :
    infSemicirculant a * infSemicirculant b =
      infSemicirculant fun m ↦ ∑ i ∈ Finset.range (m + 1), a i * b (m - i) := by
  ext p q
  rw [ColFinite.mul_apply_eq_sum_finset (infSemicirculant a) (infSemicirculant b) p q
    (s := Finset.range (q + 1))]
  · simp only [infSemicirculant_apply]
    split_ifs with hpq
    · have hq : q + 1 = p + (q - p + 1) := by omega
      rw [hq, Finset.sum_range_add]
      have hzero : (∑ k ∈ Finset.range p,
          (if p ≤ k then a (k - p) else 0) * (if k ≤ q then b (q - k) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        simp [show ¬ p ≤ k by omega]
      rw [hzero, zero_add]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have h1 : p ≤ p + i := by omega
      have h2 : p + i ≤ q := by omega
      simp [h1, h2, show q - (p + i) = q - p - i by omega]
    · refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hpk : ¬ p ≤ k := by omega
      simp [hpk]
  · intro k hk
    rw [Finset.mem_range]
    by_contra hkq
    exact hk (by simp [infSemicirculant_apply, show ¬ k ≤ q by omega])

/-- Multiplication of infinite semicirculant matrices is commutative over a commutative ring. -/
theorem infSemicirculant_comm {S : Type*} [CommRing S] (a b : ℕ → S) :
    infSemicirculant a * infSemicirculant b = infSemicirculant b * infSemicirculant a := by
  rw [infSemicirculant_mul, infSemicirculant_mul]
  congr 1
  ext m
  rw [← Finset.sum_range_reflect (fun j ↦ b j * a (m - j)) (m + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hjm : j ≤ m := Nat.lt_succ_iff.mp hj
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hjm]
  exact mul_comm _ _

/-- The infinite Jordan shift matrix `[0, 1, 0, ...]` in `ColFinite ℕ R`. -/
def infJordanShift : ColFinite ℕ R :=
  infSemicirculant fun m ↦ if m = 1 then 1 else 0

theorem infJordanShift_def :
    (infJordanShift : ColFinite ℕ R) =
      infSemicirculant fun m ↦ if m = 1 then 1 else 0 :=
  rfl

@[simp, grind =]
theorem infJordanShift_apply (i j : ℕ) :
    (infJordanShift : ColFinite ℕ R) i j = if j = i + 1 then 1 else 0 := by
  rw [infJordanShift_def, infSemicirculant_apply]
  by_cases hij : j = i + 1
  · simp [hij]
  · by_cases hle : i ≤ j
    · simp [hij, hle, show j - i ≠ 1 by omega]
    · simp [hij, hle]

/-- The `k`-th power of `infJordanShift` has `1` on the `k`-th superdiagonal and `0` elsewhere. -/
theorem infJordanShift_pow (k : ℕ) :
    (infJordanShift : ColFinite ℕ R) ^ k =
      infSemicirculant fun m ↦ if m = k then 1 else 0 := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ, ih, infJordanShift_def, infSemicirculant_mul]
    congr 1
    ext m
    by_cases hm : m = k + 1
    · subst hm
      rw [ite_eq_left rfl, Finset.sum_eq_single k]
      · simp
      · intro i _ hik
        simp [hik]
      · intro hk
        exact False.elim (hk (Finset.mem_range.mpr (by omega)))
    · rw [ite_eq_right hm]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      split_ifs with h1 h2
      · omega
      · simp
      · simp
      · simp

/-- Left multiplication by `infJordanShift ^ k` shifts the generating sequence of an infinite
semicirculant matrix right by `k` positions. -/
theorem infJordanShift_pow_mul_infSemicirculant (k : ℕ) (a : ℕ → R) :
    (infJordanShift : ColFinite ℕ R) ^ k * infSemicirculant a =
      infSemicirculant fun m ↦ if k ≤ m then a (m - k) else 0 := by
  rw [infJordanShift_pow, infSemicirculant_mul]
  congr 1
  ext m
  by_cases hkm : k ≤ m
  · rw [ite_eq_left hkm, Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      simp [hik]
    · intro hk
      exact False.elim (hk (Finset.mem_range.mpr (by omega)))
  · rw [ite_eq_right hkm]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    split_ifs with hik
    · omega
    · simp

/-- Compatibility between powers of finite semicirculant matrices and powers of the associated
infinite semicirculant matrix. -/
theorem semicirculantSeq_pow_apply_eq_infSemicirculant_pow (n k : ℕ) (a : ℕ → R) (i j : Fin n) :
    ((semicirculantSeq n a) ^ k) i j = ((infSemicirculant a) ^ k) i.val j.val := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      rw [ite_eq_right hij, ColFinite.one_apply_ne hne]
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply]
    rw [ColFinite.mul_apply_eq_sum_finset ((infSemicirculant a) ^ k) (infSemicirculant a)
      i.val j.val (s := Finset.range n)]
    · rw [← Fin.sum_univ_eq_sum_range fun l ↦
        ((infSemicirculant a) ^ k) i.val l * (infSemicirculant a) l j.val]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [ih i l]
      rfl
    · intro l hl
      rw [Finset.mem_range]
      by_contra hln
      have hjlt : j.val < n := j.isLt
      exact hl (by simp [infSemicirculant_apply, show ¬ l ≤ j.val by omega])

/-- Equality of finite semicirculant matrix powers deduced from an identity of infinite
semicirculant matrix powers. -/
theorem semicirculantSeq_pow_eq_of_infSemicirculant_pow (n k : ℕ) {a b : ℕ → R}
    (h : (infSemicirculant a) ^ k = infSemicirculant b) :
    (semicirculantSeq n a) ^ k = semicirculantSeq n b := by
  ext i j
  rw [semicirculantSeq_pow_apply_eq_infSemicirculant_pow, h]
  rfl

end RingTheory

section SubringAndPowerSeries

/-- The subring of infinite semicirculant matrices in `ColFinite ℕ R`. -/
def infSemicirculantSubring (R : Type*) [CommRing R] : Subring (ColFinite ℕ R) where
  carrier := Set.range (infSemicirculant (R := R))
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨_, (infSemicirculant_mul a b).symm⟩
  one_mem' := ⟨_, infSemicirculant_one⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, infSemicirculant_add a b⟩
  zero_mem' := ⟨0, infSemicirculant_zero⟩
  neg_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, infSemicirculant_neg a⟩

theorem infSemicirculantSubring_def (R : Type*) [CommRing R] :
    (infSemicirculantSubring R : Set (ColFinite ℕ R)) =
      Set.range (infSemicirculant (R := R)) :=
  rfl

@[simp]
theorem mem_infSemicirculantSubring {R : Type*} [CommRing R] {A : ColFinite ℕ R} :
    A ∈ infSemicirculantSubring R ↔ ∃ a : ℕ → R, infSemicirculant a = A :=
  Iff.rfl

theorem infSemicirculant_mem_infSemicirculantSubring {R : Type*} [CommRing R] (a : ℕ → R) :
    infSemicirculant a ∈ infSemicirculantSubring R :=
  ⟨a, rfl⟩

/-- Canonical ring isomorphism between `PowerSeries R` and `infSemicirculantSubring R` sending a
formal power series `f` to `infSemicirculant (fun m ↦ PowerSeries.coeff m f)`. -/
noncomputable def powerSeriesEquivInfSemicirculant (R : Type*) [CommRing R] :
    PowerSeries R ≃+* infSemicirculantSubring R where
  toFun f := ⟨infSemicirculant fun m ↦ PowerSeries.coeff m f,
    infSemicirculant_mem_infSemicirculantSubring _⟩
  invFun A := PowerSeries.mk fun m ↦ (A : ColFinite ℕ R) 0 m
  left_inv f := by
    ext m
    simp
  right_inv A := by
    rcases A with ⟨A, a, rfl⟩
    refine Subtype.ext ?_
    change infSemicirculant (fun m ↦ PowerSeries.coeff m (PowerSeries.mk fun k ↦
      infSemicirculant a 0 k)) = infSemicirculant a
    congr 1
    ext m
    simp
  map_mul' f g := by
    refine Subtype.ext ?_
    change infSemicirculant (fun m ↦ PowerSeries.coeff m (f * g)) =
      infSemicirculant (fun m ↦ PowerSeries.coeff m f) *
        infSemicirculant (fun m ↦ PowerSeries.coeff m g)
    rw [infSemicirculant_mul]
    congr 1
    ext m
    rw [PowerSeries.coeff_mul]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y ↦ PowerSeries.coeff x f * PowerSeries.coeff y g) m
  map_add' f g := by
    refine Subtype.ext ?_
    change infSemicirculant (fun m ↦ PowerSeries.coeff m (f + g)) =
      infSemicirculant (fun m ↦ PowerSeries.coeff m f) +
        infSemicirculant (fun m ↦ PowerSeries.coeff m g)
    rw [← infSemicirculant_add]
    congr 1

@[simp]
theorem powerSeriesEquivInfSemicirculant_apply (R : Type*) [CommRing R] (f : PowerSeries R) :
    (powerSeriesEquivInfSemicirculant R f : ColFinite ℕ R) =
      infSemicirculant fun m ↦ PowerSeries.coeff m f :=
  rfl

end SubringAndPowerSeries

end InfSemicirculant

section HadamardFloorPow

variable {R : Type*} [CommRing R]

/-- Scaling entries `(i, j)` of a column-finite matrix by `r ^ (⌊|j - i| / n⌋)` preserves
column-finiteness. -/
theorem hadamardFloorPow_isColFinite (n : ℕ) (r : R) (A : ColFinite ℕ R) :
    IsColFinite (Matrix.of fun (i j : ℕ) ↦
      r ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) / n) * A i j) := by
  intro j
  refine (A.col_finite j).subset fun i hi ↦ ?_
  by_contra hij
  have h0 : A i j = 0 := Classical.not_not.mp hij
  exact hi (by simp [Matrix.of_apply, h0])

/-- The `R`-linear Hadamard floor-power operator `T_{n,r}` on `ColFinite ℕ R`, scaling the
`(i, j)`-entry by `r ^ (⌊|j - i| / n⌋)`. -/
def hadamardFloorPow (n : ℕ) (r : R) : ColFinite ℕ R →ₗ[R] ColFinite ℕ R where
  toFun A := ColFinite.ofMatrix
    (Matrix.of fun (i j : ℕ) ↦ r ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) / n) * A i j)
    (hadamardFloorPow_isColFinite n r A)
  map_add' A B := by
    ext i j
    simp [ColFinite.ofMatrix_apply, mul_add]
  map_smul' c A := by
    ext i j
    simp only [ColFinite.ofMatrix_apply, Matrix.of_apply, colFinite_smul_apply,
      RingHom.id_apply]
    exact mul_left_comm _ c _

theorem hadamardFloorPow_def (n : ℕ) (r : R) (A : ColFinite ℕ R) :
    hadamardFloorPow n r A = ColFinite.ofMatrix
      (Matrix.of fun (i j : ℕ) ↦ r ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) / n) * A i j)
      (hadamardFloorPow_isColFinite n r A) :=
  rfl

@[simp, grind =]
theorem hadamardFloorPow_apply (n : ℕ) (r : R) (A : ColFinite ℕ R) (i j : ℕ) :
    hadamardFloorPow n r A i j = r ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) / n) * A i j :=
  rfl

@[simp]
theorem hadamardFloorPow_infSemicirculant (n : ℕ) (r : R) (a : ℕ → R) :
    hadamardFloorPow n r (infSemicirculant a) =
      infSemicirculant fun m ↦ r ^ (m / n) * a m := by
  ext i j
  rw [hadamardFloorPow_apply, infSemicirculant_apply, infSemicirculant_apply]
  split_ifs with hij
  · have hsub : ((j : ℤ) - (i : ℤ)) = ((j - i : ℕ) : ℤ) := (Int.ofNat_sub hij).symm
    rw [hsub, Int.natAbs_natCast]
  · simp

end HadamardFloorPow

section RCirculantShift

variable {R : Type*}

/-- The basic `n × n` `r`-circulant shift matrix `E_{n,r}`. -/
def rCirculantShift [Zero R] [One R] (n : ℕ) (r : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun (i j : Fin n) ↦
    if (j : ℕ) = i + 1 then 1 else if (j : ℕ) = 0 ∧ (i : ℕ) + 1 = n then r else 0

theorem rCirculantShift_def [Zero R] [One R] (n : ℕ) (r : R) :
    rCirculantShift n r = Matrix.of fun (i j : Fin n) ↦
      if (j : ℕ) = i + 1 then 1 else if (j : ℕ) = 0 ∧ (i : ℕ) + 1 = n then r else 0 :=
  rfl

@[simp, grind =]
theorem rCirculantShift_apply [Zero R] [One R] (n : ℕ) (r : R) (i j : Fin n) :
    rCirculantShift n r i j =
      if (j : ℕ) = i + 1 then 1 else if (j : ℕ) = 0 ∧ (i : ℕ) + 1 = n then r else 0 :=
  rfl

/-- For `n ≥ 2`, `E_{n,r}` coincides with `rCirculantSeq n r (fun m ↦ if m = 1 then 1 else 0)`. -/
theorem rCirculantShift_eq_rCirculantSeq [Semiring R] {n : ℕ} (hn : 2 ≤ n) (r : R) :
    rCirculantShift n r = rCirculantSeq n r fun m ↦ if m = 1 then 1 else 0 := by
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  rw [rCirculantShift_apply, rCirculantSeq_apply]
  by_cases h1 : (j : ℕ) = i + 1
  · have hle : (i : ℕ) ≤ j := by omega
    have hsub : (j : ℕ) - i = 1 := by omega
    rw [ite_eq_left h1, ite_eq_left hle, ite_eq_left hsub]
  · by_cases h2 : (j : ℕ) = 0 ∧ (i : ℕ) + 1 = n
    · rcases h2 with ⟨hj0, hin⟩
      have hnle : ¬ (i : ℕ) ≤ j := by omega
      have hsub : n + (j : ℕ) - i = 1 := by omega
      rw [ite_eq_right h1, ite_eq_left ⟨hj0, hin⟩, ite_eq_right hnle, ite_eq_left hsub, mul_one]
    · rw [ite_eq_right h1, ite_eq_right h2]
      by_cases hle : (i : ℕ) ≤ j
      · have hne : (j : ℕ) - i ≠ 1 := by omega
        rw [ite_eq_left hle, ite_eq_right hne]
      · have hne : n + (j : ℕ) - i ≠ 1 := by omega
        rw [ite_eq_right hle, ite_eq_right hne, mul_zero]

/-- Explicit entries of `E_{n,r}^m` for `0 ≤ m < n`. -/
theorem rCirculantShift_pow_apply_of_lt [Semiring R] {n m : ℕ} (hm : m < n) (r : R)
    (i j : Fin n) :
    ((rCirculantShift n r) ^ m) i j =
      if (j : ℕ) = i + m then 1 else if (i : ℕ) + m = n + j then r else 0 := by
  induction m generalizing i j with
  | zero =>
    simp only [pow_zero, add_zero, Matrix.one_apply, Fin.ext_iff]
    by_cases hij : (i : ℕ) = j
    · have hne : (i : ℕ) ≠ n + j := by omega
      rw [ite_eq_left hij, ite_eq_left hij.symm]
    · have hne1 : (j : ℕ) ≠ i := fun h ↦ hij h.symm
      have hne2 : (i : ℕ) ≠ n + j := by omega
      rw [ite_eq_right hij, ite_eq_right hne1, ite_eq_right hne2]
  | succ m ih =>
    have hm' : m < n := Nat.lt_of_succ_lt hm
    have hi := i.isLt
    have hj := j.isLt
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih hm', rCirculantShift_apply]
    by_cases him : (i : ℕ) + m < n
    · let k₀ : Fin n := ⟨(i : ℕ) + m, him⟩
      have hk₀ : (k₀ : ℕ) = i + m := rfl
      rw [Finset.sum_eq_single k₀]
      · rw [ite_eq_left hk₀, one_mul, hk₀]
        by_cases h1 : (j : ℕ) = i + (m + 1)
        · have h1' : (j : ℕ) = (i : ℕ) + m + 1 := by omega
          rw [ite_eq_left h1', ite_eq_left h1]
        · have h1' : (j : ℕ) ≠ (i : ℕ) + m + 1 := by omega
          rw [ite_eq_right h1', ite_eq_right h1]
          by_cases h2 : (j : ℕ) = 0 ∧ (i : ℕ) + m + 1 = n
          · rcases h2 with ⟨hj0, hin⟩
            have h2' : (i : ℕ) + (m + 1) = n + j := by omega
            rw [ite_eq_left ⟨hj0, hin⟩, ite_eq_left h2']
          · have h2' : (i : ℕ) + (m + 1) ≠ n + j := by omega
            rw [ite_eq_right h2, ite_eq_right h2']
      · intro k _ hk
        have hne1 : (k : ℕ) ≠ i + m := fun h ↦ hk (Fin.ext h)
        have hne2 : (i : ℕ) + m ≠ n + k := by omega
        simp [hne1, hne2]
      · intro hk
        exact False.elim (hk (Finset.mem_univ k₀))
    · have hik : (i : ℕ) + m - n < n := by omega
      let k₀ : Fin n := ⟨(i : ℕ) + m - n, hik⟩
      have hk₀ : (k₀ : ℕ) = (i : ℕ) + m - n := rfl
      rw [Finset.sum_eq_single k₀]
      · have h1 : (k₀ : ℕ) ≠ i + m := by omega
        have h2 : (i : ℕ) + m = n + k₀ := by omega
        rw [ite_eq_right h1, ite_eq_left h2, hk₀]
        have hkn : ¬ ((j : ℕ) = 0 ∧ (i : ℕ) + m - n + 1 = n) := by omega
        have hjne : (j : ℕ) ≠ i + (m + 1) := by omega
        rw [ite_eq_right hjne]
        by_cases h3 : (j : ℕ) = (i : ℕ) + m - n + 1
        · have h3' : (i : ℕ) + (m + 1) = n + j := by omega
          rw [ite_eq_left h3, ite_eq_left h3', mul_one]
        · have h3' : (i : ℕ) + (m + 1) ≠ n + j := by omega
          rw [ite_eq_right h3, ite_eq_right hkn, ite_eq_right h3', mul_zero]
      · intro k _ hk
        have hne1 : (k : ℕ) ≠ i + m := by omega
        have hne2 : (i : ℕ) + m ≠ n + k := fun h ↦ hk (Fin.ext (by omega))
        simp [hne1, hne2]
      · intro hk
        exact False.elim (hk (Finset.mem_univ k₀))

/-- For positive `n`, `E_{n,r} ^ n = r • I_n`. -/
@[simp]
theorem rCirculantShift_pow_self [Semiring R] (n : ℕ) [NeZero n] (r : R) :
    (rCirculantShift n r) ^ n = r • (1 : Matrix (Fin n) (Fin n) R) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hpow : ∀ m : ℕ, m + 1 = n →
      (rCirculantShift n r) ^ n = (rCirculantShift n r) ^ m * rCirculantShift n r := by
    rintro m rfl
    exact pow_succ _ _
  rw [hpow (n - 1) hsub]
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp_rw [rCirculantShift_pow_apply_of_lt (Nat.sub_lt hn Nat.one_pos) r, rCirculantShift_apply]
  by_cases hi0 : (i : ℕ) = 0
  · let k₀ : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    have hk₀ : (k₀ : ℕ) = n - 1 := rfl
    rw [Finset.sum_eq_single k₀]
    · have h1 : (k₀ : ℕ) = i + (n - 1) := by omega
      rw [ite_eq_left h1, one_mul, hk₀, ite_eq_right (by omega)]
      by_cases hij : i = j
      · subst hij
        simp [hi0, hsub]
      · have hj0 : (j : ℕ) ≠ 0 := fun h ↦ hij (Fin.ext (by omega))
        simp [hij, hj0]
    · intro k _ hk
      have hne1 : (k : ℕ) ≠ i + (n - 1) := fun h ↦ hk (Fin.ext (by omega))
      have hne2 : (i : ℕ) + (n - 1) ≠ n + k := by omega
      simp [hne1, hne2]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k₀))
  · let k₀ : Fin n := ⟨(i : ℕ) - 1, by omega⟩
    have hk₀ : (k₀ : ℕ) = (i : ℕ) - 1 := rfl
    rw [Finset.sum_eq_single k₀]
    · have h1 : (k₀ : ℕ) ≠ i + (n - 1) := by omega
      have h2 : (i : ℕ) + (n - 1) = n + k₀ := by omega
      rw [ite_eq_right h1, ite_eq_left h2, hk₀]
      have hkn : (i : ℕ) - 1 + 1 ≠ n := by omega
      by_cases hij : i = j
      · subst hij
        have hisub : (i : ℕ) = (i : ℕ) - 1 + 1 := by omega
        rw [ite_eq_left hisub, mul_one, ite_eq_left rfl, mul_one]
      · have hjne : (j : ℕ) ≠ (i : ℕ) - 1 + 1 := fun h ↦ hij (Fin.ext (by omega))
        simp [hij, hjne, hkn]
    · intro k _ hk
      have hne1 : (k : ℕ) ≠ i + (n - 1) := by omega
      have hne2 : (i : ℕ) + (n - 1) ≠ n + k := fun h ↦ hk (Fin.ext (by omega))
      simp [hne1, hne2]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k₀))

/-- Periodicity of powers of `E_{n,r}`: `E_{n,r} ^ (k + n) = r • E_{n,r} ^ k`. -/
theorem rCirculantShift_pow_add_self [Semiring R] (n : ℕ) [NeZero n] (r : R) (k : ℕ) :
    (rCirculantShift n r) ^ (k + n) = r • (rCirculantShift n r) ^ k := by
  rw [add_comm, pow_add, rCirculantShift_pow_self, Matrix.smul_mul, one_mul]

/-- Reduction of arbitrary powers of `E_{n,r}` modulo `n`. -/
theorem rCirculantShift_pow_eq [Semiring R] (n : ℕ) [NeZero n] (r : R) (k : ℕ) :
    (rCirculantShift n r) ^ k = r ^ (k / n) • (rCirculantShift n r) ^ (k % n) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < n
    · rw [Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, pow_zero, one_smul]
    · have hnk : n ≤ k := le_of_not_gt hk
      have hlt : k - n < k := Nat.sub_lt (lt_of_lt_of_le hn hnk) hn
      have hsub : k - n + n = k := Nat.sub_add_cancel hnk
      conv_lhs => rw [← hsub]
      rw [rCirculantShift_pow_add_self, ih (k - n) hlt, smul_smul, ← pow_succ',
        ← Nat.div_eq_sub_div hn hnk, Nat.mod_eq_sub_mod hnk]

/-- Piecewise form of `rCirculantShift_pow_eq` separating multiples of `n` from nonzero remainders.
-/
theorem rCirculantShift_pow_eq_ite [Semiring R] (n : ℕ) [NeZero n] (r : R) (k : ℕ) :
    (rCirculantShift n r) ^ k =
      if k % n = 0 then r ^ (k / n) • (1 : Matrix (Fin n) (Fin n) R)
      else r ^ (k / n) • (rCirculantShift n r) ^ (k % n) := by
  rw [rCirculantShift_pow_eq]
  split_ifs with h
  · rw [h, pow_zero]
  · rfl

/-- Polynomial representation of an `r`-circulant matrix in the basic shift `E_{n,r}`. -/
theorem rCirculant_eq_sum_shift_pow [CommSemiring R] (n : ℕ) (r : R) (c : Fin n → R) :
    rCirculant n r c = ∑ p : Fin n, c p • (rCirculantShift n r) ^ (p : ℕ) := by
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  rw [rCirculant_apply, Matrix.sum_apply]
  simp_rw [Matrix.smul_apply, smul_eq_mul]
  split_ifs with hij
  · let p₀ : Fin n := ⟨(j : ℕ) - i, by omega⟩
    have hp₀ : (p₀ : ℕ) = (j : ℕ) - i := rfl
    rw [Finset.sum_eq_single p₀]
    · rw [rCirculantShift_pow_apply_of_lt p₀.isLt]
      have h1 : (j : ℕ) = i + p₀ := by omega
      rw [ite_eq_left h1, mul_one]
    · intro p _ hp
      rw [rCirculantShift_pow_apply_of_lt p.isLt]
      have h1 : (j : ℕ) ≠ i + p := fun h ↦ hp (Fin.ext (by omega))
      have h2 : (i : ℕ) + p ≠ n + j := by omega
      simp [h1, h2]
    · intro hp
      exact False.elim (hp (Finset.mem_univ p₀))
  · let p₀ : Fin n := ⟨n + (j : ℕ) - i, by omega⟩
    have hp₀ : (p₀ : ℕ) = n + (j : ℕ) - i := rfl
    rw [Finset.sum_eq_single p₀]
    · rw [rCirculantShift_pow_apply_of_lt p₀.isLt]
      have h1 : (j : ℕ) ≠ i + p₀ := by omega
      have h2 : (i : ℕ) + p₀ = n + j := by omega
      rw [ite_eq_right h1, ite_eq_left h2, mul_comm]
    · intro p _ hp
      rw [rCirculantShift_pow_apply_of_lt p.isLt]
      have h1 : (j : ℕ) ≠ i + p := by omega
      have h2 : (i : ℕ) + p ≠ n + j := fun h ↦ hp (Fin.ext (by omega))
      simp [h1, h2]
    · intro hp
      exact False.elim (hp (Finset.mem_univ p₀))

private theorem smul_rCirculantShift_pow [CommSemiring R] (n : ℕ) (r s : R) (m : Fin n) :
    s • (rCirculantShift n r) ^ (m : ℕ) =
      rCirculant n r fun x ↦ if x = m then s else 0 := by
  rw [rCirculant_eq_sum_shift_pow]
  simp

private theorem exists_rCirculant_mul [CommSemiring R] (n : ℕ) [NeZero n] (r : R)
    (a b : Fin n → R) :
    ∃ d : Fin n → R, rCirculant n r a * rCirculant n r b = rCirculant n r d := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [rCirculant_eq_sum_shift_pow n r a, rCirculant_eq_sum_shift_pow n r b, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hterm : ∀ p q : Fin n,
      (a p • (rCirculantShift n r) ^ (p : ℕ)) * (b q • (rCirculantShift n r) ^ (q : ℕ)) =
      rCirculant n r fun x ↦
        if x = ⟨((p : ℕ) + q) % n, Nat.mod_lt _ hn⟩ then
          a p * b q * r ^ (((p : ℕ) + q) / n)
        else 0 := by
    intro p q
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add, rCirculantShift_pow_eq,
      smul_smul]
    exact smul_rCirculantShift_pow n r _ ⟨((p : ℕ) + q) % n, Nat.mod_lt _ hn⟩
  simp_rw [hterm, ← rCirculant_sum]
  exact ⟨_, rfl⟩

private theorem exists_rCirculant_pow [CommSemiring R] (n k : ℕ) [NeZero n] (r : R)
    (c : Fin n → R) :
    ∃ d : Fin n → R, (rCirculant n r c) ^ k = rCirculant n r d := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  induction k with
  | zero =>
    refine ⟨fun x ↦ if x = ⟨0, hn⟩ then 1 else 0, ?_⟩
    have h0 := smul_rCirculantShift_pow n r (1 : R) ⟨0, hn⟩
    simpa only [Fin.val_mk, pow_zero, one_smul] using h0
  | succ k ih =>
    rcases ih with ⟨d, hd⟩
    rw [pow_succ, hd]
    exact exists_rCirculant_mul n r d c

/-- Every nonnegative power of an `r`-circulant matrix is again an `r`-circulant matrix,
determined by its first-row `strip`. -/
theorem rCirculant_pow_eq_rCirculant [CommSemiring R] (n k : ℕ) (r : R) (c : Fin n → R) :
    (rCirculant n r c) ^ k = rCirculant n r (strip ((rCirculant n r c) ^ k)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · ext i
    exact i.elim0
  · have hne : NeZero n := ⟨hn⟩
    rcases exists_rCirculant_pow n k r c with ⟨d, hd⟩
    rw [hd, strip_rCirculant]

end RCirculantShift

end Papers.arxiv_2006_15048
