module

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Algebra.Order.Star.Real

/-!
# First-Row Circulants, Chord Matrices, and the Wheel-Rim Laplacian Block for Even Helm Graphs

First-row circulant matrix calculus (extending `Matrix.rowCirculant` from
`PaperLib.LinearAlgebra.Matrix.CirculantSpectral`), the case-split rank-one matrix determinant
identity over commutative rings (combining `Matrix.det_add_vecMulVec` from
`PaperLib.LinearAlgebra.Matrix.Woodbury` and `Matrix.det_add_vecMulVec_adjugate` from
`PaperLib.Combinatorics.SpectralGraph.JoinSpectrum`), alternating odd sums, cycle and chord
circulant blocks, and the positive-definite wheel-rim Laplacian block underlying the determinant and
inverse formulas for distance matrices of helm graphs `H_n` built from even wheel graphs `W_n`,
following Goel (2021), *"On distance matrices of helm graphs obtained from wheel graphs with an even
number of vertices"* (`main.tex`). All paper-specific declarations are scoped inside
`namespace Papers.«arxiv_2012_12705»`.

## Main declarations

* **First-row circulant calculus**:
  `rowCirculant_const`, `rowCirculant_transpose`, `isSymm_rowCirculant_of_neg`,
  `rowCirculant_mul_rowCirculant`, `rowCirculant_mulVec_one`, `one_vecMul_rowCirculant`.
* **Case-split rank-one matrix determinant lemma**:
  `det_add_vecMulVec_ite`.
* **Cycle and chord circulant blocks**:
  `helm_alternating_odd_sum`, `helmCycleVec`, `helmCycleVec_def`, `helmCycleVec_apply`,
  `helmCycleCirculant`, `helmCycleCirculant_def`, `isSymm_helmCycleCirculant`,
  `helmCycleCirculant_apply_eq_cycleGraph`, `helmCycleCirculant_mulVec_one`,
  `one_vecMul_helmCycleCirculant`, `helmChordVec`, `helmChordVec_def`, `helmChordVec_apply`,
  `helmChordVec_three_one`, `helmChordVec_five_one`, `helmChordVec_five_two`,
  `helmChordCirculant`, `helmChordCirculant_def`, `isSymm_helmChordCirculant`,
  `helmChordCirculant_mulVec_one`, `one_vecMul_helmChordCirculant`,
  `two_smul_one_add_helmChordCirculant_one`.
* **Telescoping vector, auxiliary circulant, and wheel-rim Laplacian**:
  `helmFVec`, `helmFVec_def`, `helmFVec_apply`, `helmMatrixB`, `helmMatrixB_def`, `helmMatrixB_eq`,
  `wheelRimLaplacian`, `wheelRimLaplacian_def`, `isSymm_wheelRimLaplacian`,
  `wheelRimLaplacian_mulVec_one`, `wheelRimLaplacian_mul_helmCycleCirculant`,
  `wheelRimLaplacian_mul_two_add_chord`, `det_two_smul_one_add_helmChordCirculant_one`,
  `det_wheelRimLaplacian`, `posDef_wheelRimLaplacian`.

## Source correspondence

Anchored to `main.tex`:

* Preliminary `(P6)` (first-row circulant `\mathrm{circ}(s')` and `\mathrm{circ}(s') C =
  \mathrm{circ}(s' C)`): reuses `Matrix.rowCirculant` from
  `PaperLib.LinearAlgebra.Matrix.CirculantSpectral`, together with `rowCirculant_const`,
  `rowCirculant_transpose`, `isSymm_rowCirculant_of_neg`, `rowCirculant_mul_rowCirculant`,
  `rowCirculant_mulVec_one`, `one_vecMul_rowCirculant`.
* Preliminary `(P7)` (truncated wheel-rim distance circulant `\widetilde{D} = \mathrm{circ}(v')`
  and `\widetilde{D}\mathbf{1} = 2(n-3)\mathbf{1}`): `helmCycleVec`, `helmCycleCirculant`,
  `helmCycleCirculant_apply_eq_cycleGraph`, `helmCycleCirculant_mulVec_one`,
  `one_vecMul_helmCycleCirculant`.
* Preliminary `(P8)` (alternating odd sum): `helm_alternating_odd_sum`.
* Preliminary `(P10)` (rank-one matrix determinant lemma in invertible and singular cases): reuses
  `Matrix.det_add_vecMulVec` (`PaperLib.LinearAlgebra.Matrix.Woodbury`) and
  `Matrix.det_add_vecMulVec_adjugate` (`PaperLib.Combinatorics.SpectralGraph.JoinSpectrum`),
  combined into `det_add_vecMulVec_ite`.
* Section 2.1, Eq. `(2)`, and Section 3.2 examples (`H_4` and `H_6` chord vectors):
  `helmChordVec`, `helmChordVec_three_one`, `helmChordVec_five_one`, `helmChordVec_five_two`,
  `helmChordCirculant`, `helmChordCirculant_mulVec_one`,
  `two_smul_one_add_helmChordCirculant_one`.
* Lemma 1 (explicit formula for row vector `f`, proved for all even `n ≥ 4`):
  `helmFVec`, `helmFVec_apply`.
* Lemma 2 (`B = -2I - \frac{1}{2}J`, proved for all even `n ≥ 4`):
  `helmMatrixB`, `helmMatrixB_eq`.
* Eq. `(3)` (principal `(n - 1) × (n - 1)` rim block of `\widetilde{L}` and `\mathcal{L}`, its row
  sum, product with `\widetilde{D}`, determinant `2^{n-3}`, and positive definiteness):
  `wheelRimLaplacian`, `isSymm_wheelRimLaplacian`, `wheelRimLaplacian_mulVec_one`,
  `wheelRimLaplacian_mul_helmCycleCirculant`, `wheelRimLaplacian_mul_two_add_chord`,
  `det_two_smul_one_add_helmChordCirculant_one`, `det_wheelRimLaplacian`,
  `posDef_wheelRimLaplacian`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.«arxiv_2012_12705»

/-! ### 1. First-row circulant matrices -/

/-- First-row circulant matrix of a constant vector is the constant matrix. -/
theorem rowCirculant_const {m : ℕ} {R : Type*} (c : R) :
    Matrix.rowCirculant (fun _ : Fin m ↦ c) = Matrix.of fun _ _ ↦ c := by ext; rfl

/-- Transpose of a first-row circulant matrix reverses indices via negation. -/
theorem rowCirculant_transpose {m : ℕ} {R : Type*} (s : Fin m → R) :
    (Matrix.rowCirculant s)ᵀ = Matrix.rowCirculant fun x ↦ s (-x) := by
  cases m with
  | zero => ext i; exact i.elim0
  | succ m => ext i j; simp only [Matrix.transpose_apply, Matrix.rowCirculant_apply, neg_sub]

/-- A first-row circulant matrix is symmetric if its generating vector is negation-invariant. -/
theorem isSymm_rowCirculant_of_neg {m : ℕ} {R : Type*} {s : Fin m → R}
    (hs : ∀ x, s (-x) = s x) : (Matrix.rowCirculant s).IsSymm := by
  rw [Matrix.IsSymm, rowCirculant_transpose]; congr 1; ext x; exact hs x

/-- Product of two first-row circulant matrices is the first-row circulant of
`s ᵥ* Matrix.rowCirculant t`. -/
theorem rowCirculant_mul_rowCirculant {m : ℕ} {R : Type*} [Semiring R] (s t : Fin m → R) :
    Matrix.rowCirculant s * Matrix.rowCirculant t =
      Matrix.rowCirculant (s ᵥ* Matrix.rowCirculant t) := by
  cases m with
  | zero => ext i; exact i.elim0
  | succ m =>
    ext i j
    simp only [Matrix.mul_apply, Matrix.rowCirculant_apply, Matrix.vecMul, dotProduct]
    refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun k ↦ ?_
    simp only [Equiv.subRight_apply]; congr 2; abel

/-- Multiplying a first-row circulant matrix on the right by the all-ones vector scales `1` by the
sum of entries of the generating vector. -/
theorem rowCirculant_mulVec_one {m : ℕ} {R : Type*} [Semiring R] (s : Fin m → R) :
    Matrix.rowCirculant s *ᵥ 1 = (∑ x, s x) • (1 : Fin m → R) := by
  cases m with
  | zero => ext i; exact i.elim0
  | succ m =>
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.rowCirculant_apply, Pi.one_apply, mul_one,
      Pi.smul_apply, smul_eq_mul]
    exact (Equiv.subRight i).sum_comp s

/-- Multiplying a first-row circulant matrix on the left by the all-ones vector scales `1` by the
sum of entries of the generating vector. -/
theorem one_vecMul_rowCirculant {m : ℕ} {R : Type*} [Semiring R] (s : Fin m → R) :
    (1 : Fin m → R) ᵥ* Matrix.rowCirculant s = (∑ x, s x) • (1 : Fin m → R) := by
  cases m with
  | zero => ext i; exact i.elim0
  | succ m =>
    ext j
    simp only [Matrix.vecMul, dotProduct, Matrix.rowCirculant_apply, Pi.one_apply, one_mul,
      Pi.smul_apply, smul_eq_mul, mul_one]
    exact (Equiv.subLeft j).sum_comp s

/-! ### 2. Case-split rank-one matrix determinant lemma over commutative rings -/

/-- Case-split rank-one matrix determinant formula over any commutative ring `R`, expressing
`(A + vecMulVec u v).det` via `A⁻¹` when `IsUnit A` and via `A.adjugate` otherwise. -/
theorem det_add_vecMulVec_ite {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) [Decidable (IsUnit A)] (u v : ι → R) :
    (A + Matrix.vecMulVec u v).det =
      if IsUnit A then (1 + v ⬝ᵥ (A⁻¹ *ᵥ u)) * A.det else A.det + v ⬝ᵥ (A.adjugate *ᵥ u) := by
  split_ifs with hA
  · rw [Matrix.det_add_vecMulVec hA u v, mul_comm]
  · exact Matrix.det_add_vecMulVec_adjugate A u v

/-! ### 3. Alternating odd sum and cycle/chord circulants -/

private theorem helm_alternating_odd_sum_aux (d : ℕ) :
    (∑ i ∈ Finset.range d,
      (-1 : ℝ) ^ (1 + i) * (2 * (d : ℝ) + 1 - 2 * ((1 + i : ℕ) : ℝ))) = -(d : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ']
    have hcongr :
        (∑ i ∈ Finset.range d,
          (-1 : ℝ) ^ (1 + (i + 1)) *
            (2 * ((d + 1 : ℕ) : ℝ) + 1 - 2 * ((1 + (i + 1) : ℕ) : ℝ))) =
        -(∑ i ∈ Finset.range d,
          (-1 : ℝ) ^ (1 + i) * (2 * (d : ℝ) + 1 - 2 * ((1 + i : ℕ) : ℝ))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpow : (-1 : ℝ) ^ (1 + (i + 1)) = -((-1 : ℝ) ^ (1 + i)) := by
        rw [show 1 + (i + 1) = (1 + i) + 1 by omega, pow_succ]
        ring
      rw [hpow]
      push_cast
      ring
    rw [hcongr, ih]
    push_cast
    ring

/-- Closed form `(2 - n) / 2` for the alternating odd sum
`∑ k ∈ Finset.Icc 1 (n / 2 - 1), (-1)^k * (n - 1 - 2k)` when `n ≥ 2` is even. -/
theorem helm_alternating_odd_sum {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (∑ k ∈ Finset.Icc 1 (n / 2 - 1), (-1 : ℝ) ^ k * ((n : ℝ) - 1 - 2 * (k : ℝ))) =
      (2 - (n : ℝ)) / 2 := by
  obtain ⟨m, rfl⟩ := heven
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  have hdiv : (d + 1 + (d + 1)) / 2 - 1 = d := by omega
  have hIcc : Finset.Icc 1 d = Finset.Ico 1 (d + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hdiv, hIcc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  have hcongr :
      (∑ i ∈ Finset.range d,
        (-1 : ℝ) ^ (1 + i) * (((d + 1 + (d + 1) : ℕ) : ℝ) - 1 - 2 * ((1 + i : ℕ) : ℝ))) =
      ∑ i ∈ Finset.range d,
        (-1 : ℝ) ^ (1 + i) * (2 * (d : ℝ) + 1 - 2 * ((1 + i : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  rw [hcongr, helm_alternating_odd_sum_aux]
  push_cast
  ring

/-- Generating vector `Fin m → ℝ` for the wheel-rim distance circulant block: `0` at index `0`,
`1` at unit cycle steps (`x.val = 1` or `(-x).val = 1`), and `2` elsewhere. -/
def helmCycleVec (m : ℕ) : Fin m → ℝ :=
  fun x ↦ if x.val = 0 then 0 else if x.val = 1 ∨ (-x).val = 1 then 1 else 2

/-- Definitional equation for `SimpleGraph.helmCycleVec`. -/
theorem helmCycleVec_def (m : ℕ) :
    helmCycleVec m =
      fun x ↦ if x.val = 0 then 0 else if x.val = 1 ∨ (-x).val = 1 then 1 else 2 := rfl

@[simp, grind =]
theorem helmCycleVec_apply (m : ℕ) (x : Fin m) :
    helmCycleVec m x =
      if x.val = 0 then 0 else if x.val = 1 ∨ (-x).val = 1 then 1 else 2 := rfl

/-- First-row circulant matrix on `Fin m` generated by `SimpleGraph.helmCycleVec m`, representing
the wheel-rim pairwise distance block when `m = n - 1`. -/
def helmCycleCirculant (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.rowCirculant (helmCycleVec m)

/-- Definitional equation for `SimpleGraph.helmCycleCirculant`. -/
theorem helmCycleCirculant_def (m : ℕ) :
    helmCycleCirculant m = Matrix.rowCirculant (helmCycleVec m) := rfl

/-- The wheel-rim distance circulant `SimpleGraph.helmCycleCirculant m` is symmetric. -/
theorem isSymm_helmCycleCirculant (m : ℕ) : (helmCycleCirculant m).IsSymm := by
  refine isSymm_rowCirculant_of_neg fun x ↦ ?_
  cases m with
  | zero => exact x.elim0
  | succ m =>
    have h0 : (-x).val = 0 ↔ x.val = 0 := by
      simp only [Fin.val_eq_zero_iff, neg_eq_zero]
    simp only [helmCycleVec_apply, h0, neg_neg, or_comm]

/-- For `2 ≤ m`, the `(i, j)`-entry of `SimpleGraph.helmCycleCirculant m` is `0` on the diagonal,
`1` on edges of `SimpleGraph.cycleGraph m`, and `2` on non-adjacent distinct vertices. -/
theorem helmCycleCirculant_apply_eq_cycleGraph {m : ℕ} (hm : 2 ≤ m) (i j : Fin m) :
    helmCycleCirculant m i j =
      if i = j then 0 else if (SimpleGraph.cycleGraph m).Adj i j then 1 else 2 := by
  have : NeZero m := ⟨by omega⟩
  rw [helmCycleCirculant_def, Matrix.rowCirculant_apply, helmCycleVec_apply]
  have h0 : (j - i).val = 0 ↔ i = j := by
    rw [Fin.val_eq_zero_iff, sub_eq_zero, eq_comm]
  have hadj : ((j - i).val = 1 ∨ (-(j - i)).val = 1) ↔ (SimpleGraph.cycleGraph m).Adj i j := by
    rw [neg_sub, SimpleGraph.cycleGraph_adj', or_comm]
  simp only [h0, hadj]

private theorem fin_neg_mk {m k : ℕ} [NeZero m] (hk1 : 1 ≤ k) (hkm : k < m) :
    -(⟨k, hkm⟩ : Fin m) = ⟨m - k, by omega⟩ := by
  symm; apply eq_neg_of_add_eq_zero_left; ext
  simp only [Fin.add_def, Fin.val_zero, show m - k + k = m by omega, Nat.mod_self]

private theorem helmCycleVec_eq_sub {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    helmCycleVec m =
      (2 : ℝ) • (1 : Fin m → ℝ) - (2 : ℝ) • Pi.single (0 : Fin m) 1 -
        Pi.single (⟨1, by omega⟩ : Fin m) 1 - Pi.single (-(⟨1, by omega⟩ : Fin m)) 1 := by
  set u₁ : Fin m := ⟨1, by omega⟩
  have hu₁_neg : -u₁ = ⟨m - 1, by omega⟩ := fin_neg_mk (by omega) (by omega)
  ext x
  simp only [helmCycleVec_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  by_cases hx0 : x = 0
  · subst hx0
    have h1 : (0 : Fin m) ≠ u₁ := by simp [u₁, Fin.ext_iff]
    have h2 : (0 : Fin m) ≠ -u₁ := by rw [hu₁_neg]; simp [Fin.ext_iff]; omega
    simp only [Fin.val_zero, ↓reduceIte, Pi.single_eq_same, Pi.single_eq_of_ne h1,
      Pi.single_eq_of_ne h2]; ring
  · have hx0v : x.val ≠ 0 := fun h ↦ hx0 (Fin.val_eq_zero_iff.mp h)
    by_cases hx1 : x = u₁
    · subst hx1
      have hne : u₁ ≠ -u₁ := by rw [hu₁_neg]; simp [u₁, Fin.ext_iff]; omega
      simp only [hx0v, ↓reduceIte, u₁, true_or, Pi.single_eq_of_ne hx0, Pi.single_eq_same,
        Pi.single_eq_of_ne hne]; ring
    · by_cases hx2 : x = -u₁
      · subst hx2
        have hnegv : (-(-u₁)).val = 1 := by rw [neg_neg]
        simp only [hx0v, ↓reduceIte, hnegv, or_true, Pi.single_eq_of_ne hx0,
          Pi.single_eq_of_ne hx1, Pi.single_eq_same]; ring
      · have hv1 : x.val ≠ 1 := fun h ↦ hx1 (Fin.ext h)
        have hv2 : (-x).val ≠ 1 := fun h ↦ hx2 (neg_eq_iff_eq_neg.mp (Fin.ext h))
        simp only [hx0v, hv1, hv2, or_self, ↓reduceIte, Pi.single_eq_of_ne hx0,
          Pi.single_eq_of_ne hx1, Pi.single_eq_of_ne hx2]; ring

private theorem sum_pi_single_one {m : ℕ} (u : Fin m) :
    (∑ x : Fin m, (Pi.single u (1 : ℝ) : Fin m → ℝ) x) = 1 := by
  simp [Pi.single_apply]

private theorem sum_helmCycleVec {m : ℕ} (hm : 3 ≤ m) :
    (∑ x : Fin m, helmCycleVec m x) = 2 * (m : ℝ) - 4 := by
  have : NeZero m := ⟨by omega⟩
  rw [helmCycleVec_eq_sub hm]
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, sum_pi_single_one]
  ring

/-- Right row-sum identity for the wheel-rim distance circulant:
`helmCycleCirculant (n - 1) *ᵥ 1 = (2 * (n - 3)) • 1` for `4 ≤ n`. -/
theorem helmCycleCirculant_mulVec_one {n : ℕ} (hn : 4 ≤ n) :
    helmCycleCirculant (n - 1) *ᵥ 1 = (2 * ((n : ℝ) - 3)) • (1 : Fin (n - 1) → ℝ) := by
  rw [helmCycleCirculant_def, rowCirculant_mulVec_one, sum_helmCycleVec (by omega)]
  congr 1; rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring

/-- Left column-sum identity for the wheel-rim distance circulant:
`1 ᵥ* helmCycleCirculant (n - 1) = (2 * (n - 3)) • 1` for `4 ≤ n`. -/
theorem one_vecMul_helmCycleCirculant {n : ℕ} (hn : 4 ≤ n) :
    (1 : Fin (n - 1) → ℝ) ᵥ* helmCycleCirculant (n - 1) =
      (2 * ((n : ℝ) - 3)) • (1 : Fin (n - 1) → ℝ) := by
  rw [helmCycleCirculant_def, one_vecMul_rowCirculant, sum_helmCycleVec (by omega)]
  congr 1; rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring

/-- Generating vector `Fin m → ℝ` for the `k`-th chord circulant matrix, equal to `1` at indices
`x` with `x.val = k` or `(-x).val = k` and `0` elsewhere. -/
def helmChordVec (m k : ℕ) : Fin m → ℝ :=
  fun x ↦ if x.val = k ∨ (-x).val = k then 1 else 0

/-- Definitional equation for `SimpleGraph.helmChordVec`. -/
theorem helmChordVec_def (m k : ℕ) :
    helmChordVec m k = fun x ↦ if x.val = k ∨ (-x).val = k then 1 else 0 := rfl

@[simp, grind =]
theorem helmChordVec_apply (m k : ℕ) (x : Fin m) :
    helmChordVec m k x = if x.val = k ∨ (-x).val = k then 1 else 0 := rfl

/-- Concrete evaluation `helmChordVec 3 1 = ![0, 1, 1]` for the four-vertex wheel rim. -/
theorem helmChordVec_three_one : helmChordVec 3 1 = ![0, 1, 1] := by
  ext i; revert i; simp [Fin.forall_fin_succ, helmChordVec, Fin.neg_def]

/-- Concrete evaluation `helmChordVec 5 1 = ![0, 1, 0, 0, 1]` for the six-vertex wheel rim. -/
theorem helmChordVec_five_one : helmChordVec 5 1 = ![0, 1, 0, 0, 1] := by
  ext i; revert i; simp [Fin.forall_fin_succ, helmChordVec, Fin.neg_def]

/-- Concrete evaluation `helmChordVec 5 2 = ![0, 0, 1, 1, 0]` for the six-vertex wheel rim. -/
theorem helmChordVec_five_two : helmChordVec 5 2 = ![0, 0, 1, 1, 0] := by
  ext i; revert i; simp [Fin.forall_fin_succ, helmChordVec, Fin.neg_def]

/-- First-row circulant matrix on `Fin m` generated by `SimpleGraph.helmChordVec m k`. -/
def helmChordCirculant (m k : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.rowCirculant (helmChordVec m k)

/-- Definitional equation for `SimpleGraph.helmChordCirculant`. -/
theorem helmChordCirculant_def (m k : ℕ) :
    helmChordCirculant m k = Matrix.rowCirculant (helmChordVec m k) := rfl

/-- Every chord circulant matrix `SimpleGraph.helmChordCirculant m k` is symmetric. -/
theorem isSymm_helmChordCirculant (m k : ℕ) : (helmChordCirculant m k).IsSymm := by
  refine isSymm_rowCirculant_of_neg fun x ↦ ?_
  cases m with
  | zero => exact x.elim0
  | succ m => simp only [helmChordVec_apply, neg_neg, or_comm]

private theorem helmChordVec_eq_add_single {m k : ℕ} [NeZero m] (hk1 : 1 ≤ k)
    (hkm : 2 * k + 1 ≤ m) :
    helmChordVec m k =
      Pi.single (⟨k, by omega⟩ : Fin m) 1 + Pi.single (-(⟨k, by omega⟩ : Fin m)) 1 := by
  set uk : Fin m := ⟨k, by omega⟩
  have huk_neg : -uk = ⟨m - k, by omega⟩ := fin_neg_mk hk1 (by omega)
  have hne : uk ≠ -uk := by
    rw [huk_neg]
    simp only [uk, ne_eq, Fin.ext_iff]
    omega
  ext x
  simp only [helmChordVec_apply, Pi.add_apply]
  by_cases hx1 : x = uk
  · subst hx1
    simp only [uk, true_or, ↓reduceIte, Pi.single_eq_same, Pi.single_eq_of_ne hne, add_zero]
  · by_cases hx2 : x = -uk
    · subst hx2
      have hnegv : (-(-uk)).val = k := by rw [neg_neg]
      simp only [hnegv, or_true, ↓reduceIte, Pi.single_eq_of_ne hx1, Pi.single_eq_same, zero_add]
    · have hv1 : x.val ≠ k := fun h ↦ hx1 (Fin.ext h)
      have hv2 : (-x).val ≠ k := fun h ↦ hx2 (neg_eq_iff_eq_neg.mp (Fin.ext h))
      simp only [hv1, hv2, or_self, ↓reduceIte, Pi.single_eq_of_ne hx1, Pi.single_eq_of_ne hx2,
        add_zero]

private theorem sum_helmChordVec {m k : ℕ} (hk1 : 1 ≤ k) (hkm : 2 * k + 1 ≤ m) :
    (∑ x : Fin m, helmChordVec m k x) = 2 := by
  have : NeZero m := ⟨by omega⟩
  rw [helmChordVec_eq_add_single hk1 hkm]
  simp only [Pi.add_apply, Finset.sum_add_distrib, sum_pi_single_one]; norm_num

/-- Right row-sum identity for non-antipodal chord circulants:
`helmChordCirculant m k *ᵥ 1 = 2 • 1` whenever `1 ≤ k` and `2 * k + 1 ≤ m`. -/
theorem helmChordCirculant_mulVec_one {m k : ℕ} (hk1 : 1 ≤ k) (hkm : 2 * k + 1 ≤ m) :
    helmChordCirculant m k *ᵥ 1 = (2 : ℝ) • (1 : Fin m → ℝ) := by
  rw [helmChordCirculant_def, rowCirculant_mulVec_one, sum_helmChordVec hk1 hkm]

/-- Left column-sum identity for non-antipodal chord circulants:
`1 ᵥ* helmChordCirculant m k = 2 • 1` whenever `1 ≤ k` and `2 * k + 1 ≤ m`. -/
theorem one_vecMul_helmChordCirculant {m k : ℕ} (hk1 : 1 ≤ k) (hkm : 2 * k + 1 ≤ m) :
    (1 : Fin m → ℝ) ᵥ* helmChordCirculant m k = (2 : ℝ) • (1 : Fin m → ℝ) := by
  rw [helmChordCirculant_def, one_vecMul_rowCirculant, sum_helmChordVec hk1 hkm]

/-- For `3 ≤ m`, `2 • 1 + helmChordCirculant m 1` equals
`2 • Matrix.of (fun _ _ ↦ 1) - helmCycleCirculant m`. -/
theorem two_smul_one_add_helmChordCirculant_one {m : ℕ} (hm : 3 ≤ m) :
    (2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) + helmChordCirculant m 1 =
      (2 : ℝ) • Matrix.of (fun _ _ ↦ 1) - helmCycleCirculant m := by
  have : NeZero m := ⟨by omega⟩
  have hvec :
      (2 : ℝ) • Pi.single (0 : Fin m) (1 : ℝ) + helmChordVec m 1 =
        (2 : ℝ) • (fun _ : Fin m ↦ (1 : ℝ)) - helmCycleVec m := by
    rw [helmChordVec_eq_add_single (by omega) (by omega), helmCycleVec_eq_sub hm]; ext x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]; ring
  simpa only [Matrix.rowCirculant_add, Matrix.rowCirculant_sub, Matrix.rowCirculant_smul,
    Matrix.rowCirculant_single_one, rowCirculant_const, ← helmChordCirculant_def,
    ← helmCycleCirculant_def] using congrArg Matrix.rowCirculant hvec

/-! ### 4. Telescoping vector, auxiliary circulant `B`, and wheel-rim Laplacian -/

/-- Alternating weighted sum `f : Fin (n - 1) → ℝ` of `helmChordVec (n - 1) k ᵥ*
helmCycleCirculant (n - 1)` across `1 ≤ k ≤ n / 2 - 1`. -/
noncomputable def helmFVec (n : ℕ) : Fin (n - 1) → ℝ :=
  ∑ k ∈ Finset.Icc 1 (n / 2 - 1),
    ((-1 : ℝ) ^ k * (((n : ℝ) - 1 - 2 * (k : ℝ)) / 2)) •
      (helmChordVec (n - 1) k ᵥ* helmCycleCirculant (n - 1))

/-- Definitional equation for `SimpleGraph.helmFVec`. -/
theorem helmFVec_def (n : ℕ) :
    helmFVec n =
      ∑ k ∈ Finset.Icc 1 (n / 2 - 1),
        ((-1 : ℝ) ^ k * (((n : ℝ) - 1 - 2 * (k : ℝ)) / 2)) •
          (helmChordVec (n - 1) k ᵥ* helmCycleCirculant (n - 1)) := rfl

private theorem single_vecMul_rowCirculant {m : ℕ} {R : Type*} [Semiring R]
    (u : Fin m) (s : Fin m → R) :
    Pi.single u (1 : R) ᵥ* Matrix.rowCirculant s = fun j ↦ s (j - u) := by
  ext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply]

private theorem pi_single_sub_apply {m : ℕ} [NeZero m] (x y j : Fin m) :
    (Pi.single y (1 : ℝ) : Fin m → ℝ) (j - x) = (Pi.single (x + y) (1 : ℝ) : Fin m → ℝ) j := by
  simp only [Pi.single_apply, sub_eq_iff_eq_add', add_comm x y]

private theorem helmFVec_eq_linear_comb {n : ℕ} [NeZero (n - 1)] (hn : 4 ≤ n) (heven : Even n) :
    helmFVec n =
      (2 - (n : ℝ)) • (1 : Fin (n - 1) → ℝ) +
        ((n : ℝ) - 3) • (Pi.single (0 : Fin (n - 1)) (1 : ℝ) : Fin (n - 1) → ℝ) +
        (((n : ℝ) - 1) / 2) • helmChordVec (n - 1) 1 := by
  obtain ⟨r, hr⟩ := heven
  have hr2 : 2 ≤ r := by omega
  have hm_eq : n - 1 = 2 * r - 1 := by omega
  have hdiv : n / 2 - 1 = r - 1 := by omega
  let u : ℕ → Fin (n - 1) := fun t ↦ ⟨t % (n - 1), Nat.mod_lt _ (by omega)⟩
  let w : ℕ → Fin (n - 1) → ℝ := fun t ↦ Pi.single (u t) 1 + Pi.single (-u t) 1
  let a : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * (((n : ℝ) - 1 - 2 * (k : ℝ)) / 2)
  let F : ℕ → Fin (n - 1) → ℝ := fun k ↦ -a k • w (k - 1) + a (k - 1) • w k
  have hu_val : ∀ {t : ℕ}, t ≤ r → (u t).val = t := fun ht ↦ Nat.mod_eq_of_lt (by omega)
  have hu0 : u 0 = 0 := Fin.ext (hu_val (by omega))
  have hu1 : u 1 = ⟨1, by omega⟩ := Fin.ext (hu_val (by omega))
  have hchord : ∀ {k : ℕ}, 1 ≤ k → k ≤ r - 1 → helmChordVec (n - 1) k = w k :=
    fun {k} hk1 hkr ↦ by
      rw [helmChordVec_eq_add_single hk1 (by omega)]
      have huk : (⟨k, by omega⟩ : Fin (n - 1)) = u k := Fin.ext (hu_val (by omega : k ≤ r)).symm
      simp only [w, huk]
  have hqk : ∀ {k : ℕ}, 1 ≤ k → k ≤ r - 1 →
      w k ᵥ* helmCycleCirculant (n - 1) =
        (4 : ℝ) • (1 : Fin (n - 1) → ℝ) - (w (k - 1) + (2 : ℝ) • w k + w (k + 1)) :=
    fun {k} hk1 hkr ↦ by
      have huk_add : u k + u 1 = u (k + 1) := Fin.ext (by
        simp only [Fin.add_def, hu_val (by omega : k ≤ r), hu_val (by omega : 1 ≤ r),
          hu_val (by omega : k + 1 ≤ r), Nat.mod_eq_of_lt (by omega : k + 1 < n - 1)])
      have huk_sub : u k - u 1 = u (k - 1) := sub_eq_of_eq_add <| Fin.ext (by
        simp only [Fin.add_def, hu_val (by omega : k - 1 ≤ r), hu_val (by omega : 1 ≤ r),
          hu_val (by omega : k ≤ r), show k - 1 + 1 = k by omega,
          Nat.mod_eq_of_lt (by omega : k < n - 1)])
      rw [helmCycleCirculant_def, Matrix.add_vecMul, single_vecMul_rowCirculant,
        single_vecMul_rowCirculant]; ext x
      simp only [helmCycleVec_eq_sub (by omega : 3 ≤ n - 1), ← hu1, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, pi_single_sub_apply, add_zero, huk_add,
        ← sub_eq_add_neg, huk_sub]
      have hneg1 : -u k + u 1 = -u (k - 1) := by rw [← huk_sub]; abel
      have hneg2 : -u k - u 1 = -u (k + 1) := by rw [← huk_add]; abel
      rw [hneg1, hneg2]; simp only [w, Pi.add_apply]; ring
  have ha_rec : ∀ {k : ℕ}, 1 ≤ k → -a (k + 1) - a (k - 1) = 2 * a k := fun {k} hk1 ↦ by
    obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
    have hp1 : (-1 : ℝ) ^ (t + 1) = -((-1 : ℝ) ^ t) := by rw [pow_succ]; ring
    have hp2 : (-1 : ℝ) ^ (t + 1 + 1) = (-1 : ℝ) ^ t := by rw [pow_succ, hp1]; ring
    simp only [a, Nat.add_sub_cancel, hp2, hp1]; push_cast; ring
  have hF_step : ∀ {k : ℕ}, 1 ≤ k →
      F (k + 1) - F k = a k • (w (k - 1) + (2 : ℝ) • w k + w (k + 1)) := by
    intro k hk1
    ext x
    simp only [F, Nat.add_sub_cancel, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (w k x) * ha_rec hk1
  have hFr : F r = 0 := by
    have hrm : r < n - 1 := by omega
    have hur : -u r = u (r - 1) := by
      rw [show u r = ⟨r, hrm⟩ from Fin.ext (hu_val le_rfl), fin_neg_mk (by omega) hrm]
      ext
      simp only [hu_val (by omega : r - 1 ≤ r)]
      omega
    have hwr : w r = w (r - 1) := by
      dsimp only [w]
      rw [hur, neg_eq_iff_eq_neg.mp hur, add_comm]
    have har : a r = a (r - 1) := by
      obtain ⟨t, hrt⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
      have hn_eq : (n : ℝ) = 2 * ((t + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n = 2 * (t + 1))
      simp only [a, hrt, Nat.add_sub_cancel, hn_eq, pow_succ]
      push_cast
      ring
    ext x
    simp only [F, hwr, har, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    ring
  have hsum_F :
      (∑ k ∈ Finset.Icc 1 (r - 1), a k • (w (k - 1) + (2 : ℝ) • w k + w (k + 1))) = -F 1 := by
    have hIcc : Finset.Icc 1 (r - 1) = Finset.Ico 1 r := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc]
    have hcongr :
        (∑ k ∈ Finset.Ico 1 r, a k • (w (k - 1) + (2 : ℝ) • w k + w (k + 1))) =
          ∑ k ∈ Finset.Ico 1 r, (F (k + 1) - F k) :=
      Finset.sum_congr rfl fun k hk ↦ (hF_step (Finset.mem_Ico.mp hk).1).symm
    rw [hcongr, Finset.sum_Ico_sub F (by omega), hFr, zero_sub]
  have hsum_a : (∑ k ∈ Finset.Icc 1 (r - 1), a k) = (2 - (n : ℝ)) / 4 := by
    have hdiv_sum :
        (∑ k ∈ Finset.Icc 1 (r - 1), a k) =
          (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (n / 2 - 1),
            (-1 : ℝ) ^ k * ((n : ℝ) - 1 - 2 * (k : ℝ)) := by
      rw [hdiv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [a]; ring
    rw [hdiv_sum, helm_alternating_odd_sum (by omega) ⟨r, hr⟩]
    ring
  have hFvec_eq : helmFVec n = (2 - (n : ℝ)) • (1 : Fin (n - 1) → ℝ) + F 1 := by
    rw [helmFVec_def, hdiv]
    have hcongr :
        (∑ k ∈ Finset.Icc 1 (r - 1), a k • (helmChordVec (n - 1) k ᵥ* helmCycleCirculant (n - 1))) =
          ∑ k ∈ Finset.Icc 1 (r - 1),
            (a k • ((4 : ℝ) • (1 : Fin (n - 1) → ℝ)) -
              a k • (w (k - 1) + (2 : ℝ) • w k + w (k + 1))) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [hchord hk.1 hk.2, hqk hk.1 hk.2, smul_sub]
    rw [hcongr, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_a, smul_smul, hsum_F,
      sub_neg_eq_add]
    congr 2; ring
  rw [hFvec_eq]
  have hw1 : w 1 = helmChordVec (n - 1) 1 := (hchord le_rfl (by omega)).symm
  ext x
  simp only [F, Nat.sub_self, hw1, w, hu0, neg_zero, a, pow_zero, pow_one, Nat.cast_zero,
    Nat.cast_one, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
  ring

/-- Explicit coordinate formula for `SimpleGraph.helmFVec n` for every even `n ≥ 4`:
`-1` at index `0`, `(3 - n) / 2` at unit cycle steps, and `2 - n` elsewhere. -/
theorem helmFVec_apply {n : ℕ} (hn : 4 ≤ n) (heven : Even n) (j : Fin (n - 1)) :
    helmFVec n j =
      if j.val = 0 then -1
      else if j.val = 1 ∨ (-j).val = 1 then (3 - (n : ℝ)) / 2
      else 2 - (n : ℝ) := by
  have : NeZero (n - 1) := ⟨by omega⟩
  rw [congrFun (helmFVec_eq_linear_comb hn heven) j]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Pi.single_apply,
    ← Fin.val_eq_zero_iff, helmChordVec_apply]
  split_ifs with h0 h1
  · exfalso
    have hj0 : j = 0 := Fin.val_eq_zero_iff.mp h0
    subst hj0; simp only [Fin.val_zero, neg_zero, or_self] at h1; omega
  all_goals ring

/-- Auxiliary circulant matrix generated by
`((n - 1) / 2) • helmCycleVec (n - 1) - (3 / 2) • 1 + helmFVec n`. -/
noncomputable def helmMatrixB (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  Matrix.rowCirculant
    ((((n : ℝ) - 1) / 2) • helmCycleVec (n - 1) - (3 / 2 : ℝ) • (1 : Fin (n - 1) → ℝ) +
      helmFVec n)

/-- Definitional equation for `SimpleGraph.helmMatrixB`. -/
theorem helmMatrixB_def (n : ℕ) :
    helmMatrixB n =
      Matrix.rowCirculant
        ((((n : ℝ) - 1) / 2) • helmCycleVec (n - 1) - (3 / 2 : ℝ) • (1 : Fin (n - 1) → ℝ) +
          helmFVec n) := rfl

/-- Closed form `helmMatrixB n = -2 • 1 - (1 / 2) • Matrix.of (fun _ _ ↦ 1)` for every even
`n ≥ 4`. -/
theorem helmMatrixB_eq {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    helmMatrixB n =
      (-2 : ℝ) • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) -
        (1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ 1) := by
  have : NeZero (n - 1) := ⟨by omega⟩
  have hvec :
      (((n : ℝ) - 1) / 2) • helmCycleVec (n - 1) - (3 / 2 : ℝ) • (1 : Fin (n - 1) → ℝ) +
        helmFVec n =
      (-2 : ℝ) • Pi.single (0 : Fin (n - 1)) (1 : ℝ) -
        (1 / 2 : ℝ) • (fun _ : Fin (n - 1) ↦ (1 : ℝ)) := by
    ext j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      helmCycleVec_apply, helmFVec_apply hn heven j, Pi.single_apply, ← Fin.val_eq_zero_iff]
    split_ifs <;> ring
  rw [helmMatrixB_def, hvec, Matrix.rowCirculant_sub, Matrix.rowCirculant_smul,
    Matrix.rowCirculant_single_one, Matrix.rowCirculant_smul, rowCirculant_const]

/-- Principal `(n - 1) × (n - 1)` wheel-rim Laplacian block, equal to
`((n - 1) / 2) • 1 + ∑ k ∈ Icc 1 (n / 2 - 1), (-1)^k * ((n - 1 - 2k) / 2) •
helmChordCirculant (n - 1) k`. -/
noncomputable def wheelRimLaplacian (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  (((n : ℝ) - 1) / 2) • 1 +
    ∑ k ∈ Finset.Icc 1 (n / 2 - 1),
      ((-1 : ℝ) ^ k * (((n : ℝ) - 1 - 2 * (k : ℝ)) / 2)) • helmChordCirculant (n - 1) k

/-- Definitional equation for `SimpleGraph.wheelRimLaplacian`. -/
theorem wheelRimLaplacian_def (n : ℕ) :
    wheelRimLaplacian n =
      (((n : ℝ) - 1) / 2) • 1 +
        ∑ k ∈ Finset.Icc 1 (n / 2 - 1),
          ((-1 : ℝ) ^ k * (((n : ℝ) - 1 - 2 * (k : ℝ)) / 2)) •
            helmChordCirculant (n - 1) k := rfl

/-- The wheel-rim Laplacian block `SimpleGraph.wheelRimLaplacian n` is symmetric. -/
theorem isSymm_wheelRimLaplacian (n : ℕ) : (wheelRimLaplacian n).IsSymm := by
  rw [wheelRimLaplacian_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.transpose_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.transpose_smul, (isSymm_helmChordCirculant (n - 1) k).eq]

/-- Right row-sum identity `wheelRimLaplacian n *ᵥ 1 = (1 / 2) • 1` for every even `n ≥ 4`. -/
theorem wheelRimLaplacian_mulVec_one {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    wheelRimLaplacian n *ᵥ 1 = (1 / 2 : ℝ) • (1 : Fin (n - 1) → ℝ) := by
  rw [wheelRimLaplacian_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.sum_mulVec]
  have hsum :
      (∑ k ∈ Finset.Icc 1 (n / 2 - 1),
        (((-1 : ℝ) ^ k * (((n : ℝ) - 1 - 2 * (k : ℝ)) / 2)) •
          helmChordCirculant (n - 1) k) *ᵥ (1 : Fin (n - 1) → ℝ)) =
      (∑ k ∈ Finset.Icc 1 (n / 2 - 1),
        (-1 : ℝ) ^ k * ((n : ℝ) - 1 - 2 * (k : ℝ))) • (1 : Fin (n - 1) → ℝ) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk; obtain ⟨r, rfl⟩ := heven
    rw [Matrix.smul_mulVec, helmChordCirculant_mulVec_one hk.1 (by omega), smul_smul]; congr 1; ring
  rw [hsum, helm_alternating_odd_sum (by omega) heven, ← add_smul]; congr 1; ring

/-- Product identity `wheelRimLaplacian n * helmCycleCirculant (n - 1) =
-2 • 1 + Matrix.of (fun _ _ ↦ 1)` for every even `n ≥ 4`. -/
theorem wheelRimLaplacian_mul_helmCycleCirculant {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    wheelRimLaplacian n * helmCycleCirculant (n - 1) =
      (-2 : ℝ) • 1 + Matrix.of (fun _ _ ↦ 1) := by
  have hprod :
      wheelRimLaplacian n * helmCycleCirculant (n - 1) =
        helmMatrixB n + (3 / 2 : ℝ) • Matrix.of (fun _ _ ↦ 1) := by
    rw [wheelRimLaplacian_def, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Finset.sum_mul]
    have hsum :
        (∑ k ∈ Finset.Icc 1 (n / 2 - 1),
          ((-1 : ℝ) ^ k * (((n : ℝ) - 1 - 2 * (k : ℝ)) / 2)) • helmChordCirculant (n - 1) k *
            helmCycleCirculant (n - 1)) =
        Matrix.rowCirculant (helmFVec n) := by
      have hcongr :
          (∑ k ∈ Finset.Icc 1 (n / 2 - 1),
            ((-1 : ℝ) ^ k * (((n : ℝ) - 1 - 2 * (k : ℝ)) / 2)) • helmChordCirculant (n - 1) k *
              helmCycleCirculant (n - 1)) =
          ∑ k ∈ Finset.Icc 1 (n / 2 - 1),
            ((-1 : ℝ) ^ k * (((n : ℝ) - 1 - 2 * (k : ℝ)) / 2)) •
              Matrix.rowCirculant (helmChordVec (n - 1) k ᵥ* helmCycleCirculant (n - 1)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.smul_mul, helmChordCirculant_def, helmCycleCirculant_def,
          rowCirculant_mul_rowCirculant]
      rw [hcongr, helmFVec_def]; ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.rowCirculant_apply, Finset.sum_apply,
        Pi.smul_apply]
    rw [hsum, helmCycleCirculant_def, ← Matrix.rowCirculant_smul, ← Matrix.rowCirculant_add,
      helmMatrixB_def]; ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.rowCirculant_apply, Matrix.of_apply,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]; ring
  rw [hprod, helmMatrixB_eq hn heven]; ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul]; ring

/-- Inverse-up-to-scale identity `wheelRimLaplacian n * (2 • 1 + helmChordCirculant (n - 1) 1) =
2 • 1` for every even `n ≥ 4`. -/
theorem wheelRimLaplacian_mul_two_add_chord {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    wheelRimLaplacian n * ((2 : ℝ) • 1 + helmChordCirculant (n - 1) 1) = (2 : ℝ) • 1 := by
  rw [two_smul_one_add_helmChordCirculant_one (by omega), Matrix.mul_sub,
    wheelRimLaplacian_mul_helmCycleCirculant hn heven]
  have hmulJ :
      wheelRimLaplacian n * ((2 : ℝ) • Matrix.of (fun _ _ : Fin (n - 1) ↦ (1 : ℝ))) =
        Matrix.of (fun _ _ ↦ 1) := by
    ext i j
    have hrow := congrFun (wheelRimLaplacian_mulVec_one hn heven) i
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.smul_apply,
      smul_eq_mul] at hrow
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, smul_eq_mul,
      ← Finset.sum_mul, hrow]; norm_num
  rw [hmulJ]; ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul]; ring

/-! ### 5. Odd-cycle shift determinant, rim Laplacian determinant, and positive definiteness -/

private theorem perm_eq_one_or_finRotate {m : ℕ} (hm : 3 ≤ m) (σ : Equiv.Perm (Fin m))
    (hσ : ∀ i : Fin m, σ i = i ∨ σ i = finRotate m i) :
    σ = 1 ∨ σ = finRotate m := by
  have : NeZero m := ⟨by omega⟩
  have hrot : ∀ x : Fin m, finRotate m x = x + 1 := fun x ↦ finRotate_apply x
  have h1_val : (1 : Fin m).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have h1_ne : (1 : Fin m) ≠ 0 := fun h0 ↦ by rw [h0, Fin.val_zero] at h1_val; omega
  by_cases h1 : σ = 1
  · exact Or.inl h1
  · right
    have hex : ∃ i₀ : Fin m, σ i₀ ≠ i₀ := by
      by_contra hall; push Not at hall; exact h1 (Equiv.ext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hi₀_eq : σ i₀ = i₀ + 1 := (hσ i₀).resolve_left hi₀ ▸ hrot i₀
    have hstep : ∀ x : Fin m, σ x = x + 1 → σ (x + 1) = (x + 1) + 1 := by
      intro x hx
      rcases hσ (x + 1) with h | h
      · exfalso
        have hinj := σ.injective (h.trans hx.symm)
        have hzero : (1 : Fin m) = 0 := by
          calc (1 : Fin m) = (x + 1) - x := (add_sub_cancel_left x 1).symm
            _ = x - x := by rw [hinj]
            _ = 0 := sub_self x
        exact h1_ne hzero
      · rwa [hrot] at h
    have hiter : ∀ t : ℕ, σ (i₀ + t • (1 : Fin m)) = (i₀ + t • (1 : Fin m)) + 1 := fun t ↦ by
      induction t with
      | zero => simpa using hi₀_eq
      | succ t ih => rw [succ_nsmul, ← add_assoc]; exact hstep _ ih
    apply Equiv.ext; intro y; rw [hrot]
    have hnsmul : ∀ (k : ℕ) (hk : k < m), k • (1 : Fin m) = ⟨k, hk⟩ := fun k ↦ by
      induction k with
      | zero => intro hk; rfl
      | succ k ih =>
        intro hk; rw [succ_nsmul, ih (by omega)]; ext
        simp only [Fin.add_def, h1_val, Nat.mod_eq_of_lt hk]
    have hy : i₀ + (y - i₀).val • (1 : Fin m) = y := by
      rw [hnsmul (y - i₀).val (y - i₀).isLt, Fin.eta, add_sub_cancel]
    simpa only [hy] using hiter (y - i₀).val

private theorem det_one_add_shift_rowCirculant {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    ((1 : Matrix (Fin m) (Fin m) ℝ) +
      Matrix.rowCirculant (Pi.single (⟨1, by omega⟩ : Fin m) (1 : ℝ))).det = 2 := by
  have : NeZero m := ⟨by omega⟩
  let P : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.rowCirculant (Pi.single (⟨1, by omega⟩ : Fin m) (1 : ℝ))
  have hu1 : (⟨1, by omega⟩ : Fin m) = 1 :=
    Fin.ext (by simp only [Fin.val_one']; exact (Nat.mod_eq_of_lt (by omega)).symm)
  have h1_ne : (1 : Fin m) ≠ 0 := by rw [← hu1]; simp [Fin.ext_iff]
  have hrot : ∀ x : Fin m, finRotate m x = x + 1 := fun x ↦ finRotate_apply x
  rw [← Matrix.det_transpose, Matrix.det_apply]
  have hentry : ∀ (σ : Equiv.Perm (Fin m)) (i : Fin m),
      ((1 : Matrix (Fin m) (Fin m) ℝ) + P)ᵀ (σ i) i =
        if σ i = i ∨ σ i = finRotate m i then 1 else 0 := by
    intro σ i
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply, P,
      Matrix.rowCirculant_apply, hu1, Pi.single_apply, hrot]
    by_cases h_eq : σ i = i
    · have hsub : σ i - i ≠ (1 : Fin m) := by rw [h_eq, sub_self]; exact h1_ne.symm
      rw [ite_eq_left h_eq.symm, ite_eq_right hsub, ite_eq_left (Or.inl h_eq), add_zero]
    · have h_ne : i ≠ σ i := Ne.symm h_eq
      by_cases h_rot : σ i = i + 1
      · have hsub : σ i - i = 1 := by rw [h_rot, add_sub_cancel_left]
        rw [ite_eq_right h_ne, ite_eq_left hsub, ite_eq_left (Or.inr h_rot), zero_add]
      · have hsub : σ i - i ≠ 1 := fun hs ↦ h_rot (eq_add_of_sub_eq' hs)
        have hor : ¬(σ i = i ∨ σ i = i + 1) := not_or.mpr ⟨h_eq, h_rot⟩
        rw [ite_eq_right h_ne, ite_eq_right hsub, ite_eq_right hor, add_zero]
  let ρ : Equiv.Perm (Fin m) := finRotate m
  have hρ_ne : (1 : Equiv.Perm (Fin m)) ≠ ρ := fun h ↦ by
    have h0 := Equiv.congr_fun h 0
    simp only [Equiv.Perm.coe_one, id_eq, ρ, hrot, zero_add] at h0; exact h1_ne h0.symm
  have hprod : ∀ σ : Equiv.Perm (Fin m),
      (∏ i : Fin m, ((1 : Matrix (Fin m) (Fin m) ℝ) + P)ᵀ (σ i) i) =
        if σ = 1 ∨ σ = ρ then 1 else 0 := by
    intro σ; simp_rw [hentry σ]
    by_cases h_all : ∀ i : Fin m, σ i = i ∨ σ i = ρ i
    · have hmem : σ = 1 ∨ σ = ρ := perm_eq_one_or_finRotate hm σ h_all
      simp only [hmem, ↓reduceIte]
      exact Finset.prod_eq_one fun i _ ↦ by
        have hi : σ i = i ∨ σ i = finRotate m i := h_all i; simp only [hi, ↓reduceIte]
    · have hnot : ¬(σ = 1 ∨ σ = ρ) := by
        rintro (rfl | rfl) <;> [exact h_all fun i ↦ Or.inl rfl; exact h_all fun i ↦ Or.inr rfl]
      simp only [hnot, ↓reduceIte]; push Not at h_all; obtain ⟨i₀, hi₀⟩ := h_all
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      have hnot_i₀ : ¬(σ i₀ = i₀ ∨ σ i₀ = finRotate m i₀) := not_or.mpr hi₀
      simp only [hnot_i₀, ↓reduceIte]
  change (∑ σ : Equiv.Perm (Fin m),
    Equiv.Perm.sign σ • ∏ i : Fin m, ((1 : Matrix (Fin m) (Fin m) ℝ) + P)ᵀ (σ i) i) = 2
  simp_rw [hprod]
  have hsub_sum :
      (∑ σ : Equiv.Perm (Fin m),
        Equiv.Perm.sign σ • (if σ = 1 ∨ σ = ρ then (1 : ℝ) else 0)) =
      ∑ σ ∈ ({1, ρ} : Finset (Equiv.Perm (Fin m))),
        Equiv.Perm.sign σ • (if σ = 1 ∨ σ = ρ then (1 : ℝ) else 0) := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnotmem ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hnotmem
    simp only [hnotmem, ↓reduceIte, smul_zero]
  rw [hsub_sum, Finset.sum_pair hρ_ne]; obtain ⟨k, hk⟩ := hodd
  have hsign_ρ : Equiv.Perm.sign ρ = 1 := by
    dsimp only [ρ]; rw [sign_finRotate, hk, Nat.add_sub_cancel]
    exact Even.neg_one_pow ⟨k, by omega⟩
  simp [hsign_ρ]; norm_num

private theorem two_smul_one_add_chord_eq_mul_transpose {m : ℕ} (hm : 3 ≤ m) :
    (2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) + helmChordCirculant m 1 =
      ((1 : Matrix (Fin m) (Fin m) ℝ) +
        Matrix.rowCirculant (Pi.single (⟨1, by omega⟩ : Fin m) (1 : ℝ))) *
      ((1 : Matrix (Fin m) (Fin m) ℝ) +
        Matrix.rowCirculant (Pi.single (⟨1, by omega⟩ : Fin m) (1 : ℝ)))ᵀ := by
  have : NeZero m := ⟨by omega⟩
  let u₁ : Fin m := ⟨1, by omega⟩
  let P : Matrix (Fin m) (Fin m) ℝ := Matrix.rowCirculant (Pi.single u₁ 1)
  have hPT : Pᵀ = Matrix.rowCirculant (Pi.single (-u₁) 1) := by
    rw [rowCirculant_transpose]; congr 1; ext x
    simp only [Pi.single_apply, neg_eq_iff_eq_neg]
  have hPPT : P * Pᵀ = 1 := by
    rw [hPT, rowCirculant_mul_rowCirculant, single_vecMul_rowCirculant]
    have h0 :
        (fun j : Fin m ↦ (Pi.single (-u₁) (1 : ℝ) : Fin m → ℝ) (j - u₁)) =
          (Pi.single 0 (1 : ℝ) : Fin m → ℝ) := by
      ext j; simp only [pi_single_sub_apply, add_neg_cancel]
    rw [h0, Matrix.rowCirculant_single_one]
  have hadd : P + Pᵀ = helmChordCirculant m 1 := by
    rw [hPT, ← Matrix.rowCirculant_add, ← helmChordVec_eq_add_single (by omega) (by omega),
      helmChordCirculant_def]
  change (2 : ℝ) • 1 + helmChordCirculant m 1 = (1 + P) * (1 + P)ᵀ
  simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.mul_add, Matrix.add_mul,
    Matrix.one_mul, Matrix.mul_one, hPPT]
  have hrearr : (1 : Matrix (Fin m) (Fin m) ℝ) + P + (Pᵀ + 1) = (1 + 1) + (P + Pᵀ) := by abel
  rw [hrearr, hadd, two_smul]

/-- Determinant `(2 • 1 + helmChordCirculant (n - 1) 1).det = 4` for every even `n ≥ 4`. -/
theorem det_two_smul_one_add_helmChordCirculant_one {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    ((2 : ℝ) • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) +
      helmChordCirculant (n - 1) 1).det = 4 := by
  have hodd : Odd (n - 1) := by obtain ⟨r, rfl⟩ := heven; exact ⟨r - 1, by omega⟩
  rw [two_smul_one_add_chord_eq_mul_transpose (by omega), Matrix.det_mul, Matrix.det_transpose,
    det_one_add_shift_rowCirculant (by omega) hodd]; norm_num

/-- Determinant `(wheelRimLaplacian n).det = 2 ^ (n - 3)` for every even `n ≥ 4`. -/
theorem det_wheelRimLaplacian {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (wheelRimLaplacian n).det = 2 ^ (n - 3) := by
  have hdet := congrArg Matrix.det (wheelRimLaplacian_mul_two_add_chord hn heven)
  rw [Matrix.det_mul, det_two_smul_one_add_helmChordCirculant_one hn heven, Matrix.det_smul,
    Fintype.card_fin, Matrix.det_one, mul_one] at hdet
  have hpow : (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ (n - 3) * 4 := by
    rw [show n - 1 = (n - 3) + 2 by omega, pow_add]; norm_num
  linarith

/-- The wheel-rim Laplacian block `SimpleGraph.wheelRimLaplacian n` is positive definite for every
even `n ≥ 4`. -/
theorem posDef_wheelRimLaplacian {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (wheelRimLaplacian n).PosDef := by
  let C : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := (2 : ℝ) • 1 + helmChordCirculant (n - 1) 1
  have hC_psd : C.PosSemidef := by
    change ((2 : ℝ) • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) +
      helmChordCirculant (n - 1) 1).PosSemidef
    rw [two_smul_one_add_chord_eq_mul_transpose (by omega)]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose
        ((1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) +
          Matrix.rowCirculant (Pi.single (⟨1, by omega⟩ : Fin (n - 1)) (1 : ℝ)))
  have hC_det : C.det = 4 := det_two_smul_one_add_helmChordCirculant_one hn heven
  have hC_pd : C.PosDef := hC_psd.posDef_iff_det_ne_zero.mpr (by linarith)
  have hC_unit : IsUnit C.det := isUnit_iff_ne_zero.mpr (by linarith)
  have hL_eq : wheelRimLaplacian n = (2 : ℝ) • C⁻¹ := by
    calc wheelRimLaplacian n
        = wheelRimLaplacian n * (C * C⁻¹) := by
          rw [Matrix.mul_nonsing_inv C hC_unit, Matrix.mul_one]
      _ = (wheelRimLaplacian n * C) * C⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = ((2 : ℝ) • 1) * C⁻¹ := by rw [wheelRimLaplacian_mul_two_add_chord hn heven]
      _ = (2 : ℝ) • C⁻¹ := by rw [Matrix.smul_mul, Matrix.one_mul]
  rw [hL_eq]; exact hC_pd.inv.smul (by norm_num)

end Papers.«arxiv_2012_12705»
