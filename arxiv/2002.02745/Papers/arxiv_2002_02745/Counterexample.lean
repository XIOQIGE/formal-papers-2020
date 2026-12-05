module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Skutin, "Maximal Lie subalgebras
   of locally nilpotent derivations", arXiv:2002.02745v1, https://arxiv.org/abs/2002.02745, DOI:
   https://doi.org/10.1070/SM9360. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_02745.TriangularLie

/-!
# Counterexample to Freudenburg's Second Conjecture via the Weitzenböck Derivation

This module formalizes Freudenburg's second conjecture on maximal Lie subalgebras of locally
nilpotent derivations of polynomial rings, defines the Weitzenböck derivation
$D = x \partial_y + y \partial_z$ on $\mathbb{K}[x, y, z]$ and its $(m + 3)$-variable extensions
on $\mathbb{K}[X_0, \dots, X_{m+2}]$, computes the exact three-variable kernel
$\ker(x \partial_y + y \partial_z) = \mathbb{K}[x, 2xz - y^2]$, proves that $(\ker D)[z']$ can
never equal the full polynomial ring for any single polynomial $z'$, and refutes Freudenburg's
second conjecture for $n = 3$ and every $n > 2$, while verifying the low-dimensional base cases
$n = 0$ and $n = 1$, for A. Skutin,
*Maximal Lie subalgebras of locally nilpotent derivations* (`arXiv:2002.02745v1`, Sections 1 and 3).

## Main declarations

- `Derivation.FreudenburgConjecture2`, `Derivation.freudenburgConjecture2_def`,
  `Derivation.freudenburgConjecture2_iff`: statement of Freudenburg's conjugacy conjecture that
  every maximal Lie subalgebra of locally nilpotent derivations of $\mathbb{K}[X_0, \dots, X_{n-1}]$
  is algebraically conjugate to `Derivation.triangularLieSubalgebra K (Fin n)`.
- `Derivation.weitzenboeckDeriv`, `Derivation.weitzenboeckThree`,
  `Derivation.weitzenboeckDeriv_def`, `Derivation.weitzenboeckDeriv_apply`,
  `Derivation.weitzenboeckDeriv_X_zero`, `Derivation.weitzenboeckDeriv_X_one`,
  `Derivation.weitzenboeckDeriv_X_two`, `Derivation.weitzenboeckDeriv_X_add_three`,
  `Derivation.weitzenboeckDeriv_ne_zero`, `Derivation.isTriangular_weitzenboeckDeriv`,
  `Derivation.isLocallyNilpotent_weitzenboeckDeriv`: the Weitzenböck derivation
  $X_0 \partial_1 + X_1 \partial_2$ in $m + 3$ variables, its coordinate evaluations, nonvanishing,
  triangularity, and local nilpotency.
- `Derivation.kerSubalgebra_weitzenboeckThree`: exact three-variable kernel identity
  $\ker(X_0 \partial_1 + X_1 \partial_2) = \mathbb{K}[X_0, 2 X_0 X_2 - X_1^2]$ over any
  characteristic-zero field.
- `Derivation.adjoin_insert_kerSubalgebra_weitzenboeckDeriv_ne_top`,
  `Derivation.adjoin_kerSubalgebra_weitzenboeckThree_ne_top`: single-generator non-extendability
  of $\ker(X_0 \partial_1 + X_1 \partial_2)$ to the full polynomial ring.
- `Derivation.not_freudenburgConjecture2_add_three`, `Derivation.not_freudenburgConjecture2_three`,
  `Derivation.not_freudenburgConjecture2_of_gt_two`: refutation of Freudenburg's second conjecture
  for $n = m + 3$, $n = 3$, and all $n > 2$ over characteristic-zero fields.
- `Derivation.freudenburgConjecture2_zero`, `Derivation.freudenburgConjecture2_one`: positive
  low-dimensional cases $n = 0$ and $n = 1$.

## Source correspondence

- Section 1, Conjecture 2 (`main.tex`, lines 70–74, 104–108):
  conjugacy conjecture for maximal Lie subalgebras of $\mathrm{LND}(\mathbb{K}[x_1, \dots, x_n])$
  via `Derivation.FreudenburgConjecture2`.
- Section 3, Corollary 1 (`main.tex`, lines 221–226): three-variable Weitzenböck derivation
  $D = x \partial_y + y \partial_z$, exact kernel $\ker D = \mathbb{K}[x, 2xz - y^2]$,
  non-extendability $(\ker D)[z'] \ne \mathbb{K}[x, y, z]$, and refutation for $n = 3$ via
  `Derivation.weitzenboeckThree`, `Derivation.kerSubalgebra_weitzenboeckThree`,
  `Derivation.adjoin_kerSubalgebra_weitzenboeckThree_ne_top`, and
  `Derivation.not_freudenburgConjecture2_three`.
- Section 1 (`main.tex`, line 75): refutation of Conjecture 2 for all $n > 2$ via
  `Derivation.not_freudenburgConjecture2_add_three` and
  `Derivation.not_freudenburgConjecture2_of_gt_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2002_02745

namespace Derivation

open _root_.Derivation

/-! ### 1. Freudenburg's second conjecture -/

section Conjecture

/-- Freudenburg's second conjecture in `n` variables over a commutative ring `K`: every maximal Lie
subalgebra of locally nilpotent `K`-derivations of `K[X_0, ..., X_{n-1}]` is algebraically
conjugate to the triangular Lie subalgebra `Derivation.triangularLieSubalgebra K (Fin n)`. -/
@[expose] def FreudenburgConjecture2 (K : Type*) [CommRing K] (n : ℕ) : Prop :=
  ∀ 𝒜 : LieSubalgebra K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)),
    Maximal LieSubalgebra.IsLND 𝒜 → LieSubalgebra.AreAlgConj 𝒜 (triangularLieSubalgebra K (Fin n))

/-- Definitional unfolding of `Derivation.FreudenburgConjecture2`. -/
theorem freudenburgConjecture2_def (K : Type*) [CommRing K] (n : ℕ) :
    FreudenburgConjecture2 K n =
      (∀ 𝒜 : LieSubalgebra K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)),
        Maximal LieSubalgebra.IsLND 𝒜 →
          LieSubalgebra.AreAlgConj 𝒜 (triangularLieSubalgebra K (Fin n))) :=
  rfl

@[grind =]
theorem freudenburgConjecture2_iff (K : Type*) [CommRing K] (n : ℕ) :
    FreudenburgConjecture2 K n ↔
      ∀ 𝒜 : LieSubalgebra K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)),
        Maximal LieSubalgebra.IsLND 𝒜 →
          LieSubalgebra.AreAlgConj 𝒜 (triangularLieSubalgebra K (Fin n)) :=
  Iff.rfl

end Conjecture

/-! ### 2. The Weitzenböck derivation and its elementary properties -/

section Weitzenboeck

private theorem fin_add_three_val_one (m : ℕ) : ((1 : Fin (m + 3)) : ℕ) = 1 := by
  change 1 % (m + 3) = 1
  exact Nat.mod_eq_of_lt (by omega)

private theorem fin_add_three_val_two (m : ℕ) : ((2 : Fin (m + 3)) : ℕ) = 2 := by
  change 2 % (m + 3) = 2
  exact Nat.mod_eq_of_lt (by omega)

private theorem fin_add_three_zero_ne_one (m : ℕ) : (0 : Fin (m + 3)) ≠ 1 :=
  Fin.ne_of_val_ne (by rw [Fin.val_zero, fin_add_three_val_one]; omega)

private theorem fin_add_three_zero_ne_two (m : ℕ) : (0 : Fin (m + 3)) ≠ 2 :=
  Fin.ne_of_val_ne (by rw [Fin.val_zero, fin_add_three_val_two]; omega)

private theorem fin_add_three_one_ne_two (m : ℕ) : (1 : Fin (m + 3)) ≠ 2 :=
  Fin.ne_of_val_ne (by rw [fin_add_three_val_one, fin_add_three_val_two]; omega)

/-- The Weitzenböck derivation $X_0 \partial_1 + X_1 \partial_2$ on the polynomial ring
`R[X_0, ..., X_{m+2}]` over a commutative semiring `R`. -/
@[expose] noncomputable def weitzenboeckDeriv (R : Type*) [CommSemiring R] (m : ℕ) :
    Derivation R (MvPolynomial (Fin (m + 3)) R) (MvPolynomial (Fin (m + 3)) R) :=
  (MvPolynomial.X 0 : MvPolynomial (Fin (m + 3)) R) •
      (MvPolynomial.pderiv 1 :
        Derivation R (MvPolynomial (Fin (m + 3)) R) (MvPolynomial (Fin (m + 3)) R)) +
    (MvPolynomial.X 1 : MvPolynomial (Fin (m + 3)) R) •
      (MvPolynomial.pderiv 2 :
        Derivation R (MvPolynomial (Fin (m + 3)) R) (MvPolynomial (Fin (m + 3)) R))

/-- The three-variable Weitzenböck derivation $X_0 \partial_1 + X_1 \partial_2$ on
`R[X_0, X_1, X_2]`. -/
noncomputable abbrev weitzenboeckThree (R : Type*) [CommSemiring R] :
    Derivation R (MvPolynomial (Fin 3) R) (MvPolynomial (Fin 3) R) :=
  weitzenboeckDeriv R 0

/-- Definitional unfolding of `Derivation.weitzenboeckDeriv`. -/
theorem weitzenboeckDeriv_def (R : Type*) [CommSemiring R] (m : ℕ) :
    weitzenboeckDeriv R m =
      (MvPolynomial.X 0 : MvPolynomial (Fin (m + 3)) R) •
          (MvPolynomial.pderiv 1 :
            Derivation R (MvPolynomial (Fin (m + 3)) R) (MvPolynomial (Fin (m + 3)) R)) +
        (MvPolynomial.X 1 : MvPolynomial (Fin (m + 3)) R) •
          (MvPolynomial.pderiv 2 :
            Derivation R (MvPolynomial (Fin (m + 3)) R) (MvPolynomial (Fin (m + 3)) R)) :=
  rfl

/-- Explicit formula for `Derivation.weitzenboeckDeriv R m` acting on a polynomial `p`. -/
theorem weitzenboeckDeriv_apply (R : Type*) [CommSemiring R] (m : ℕ)
    (p : MvPolynomial (Fin (m + 3)) R) :
    weitzenboeckDeriv R m p =
      MvPolynomial.X 0 * MvPolynomial.pderiv 1 p + MvPolynomial.X 1 * MvPolynomial.pderiv 2 p := by
  rw [weitzenboeckDeriv_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]

@[simp, grind =]
theorem weitzenboeckDeriv_X_zero (R : Type*) [CommSemiring R] (m : ℕ) :
    weitzenboeckDeriv R m (MvPolynomial.X 0) = 0 := by
  rw [weitzenboeckDeriv_apply, MvPolynomial.pderiv_X_of_ne (fin_add_three_zero_ne_one m),
    MvPolynomial.pderiv_X_of_ne (fin_add_three_zero_ne_two m), mul_zero, mul_zero, add_zero]

@[simp, grind =]
theorem weitzenboeckDeriv_X_one (R : Type*) [CommSemiring R] (m : ℕ) :
    weitzenboeckDeriv R m (MvPolynomial.X 1) = MvPolynomial.X 0 := by
  rw [weitzenboeckDeriv_apply, MvPolynomial.pderiv_X_self,
    MvPolynomial.pderiv_X_of_ne (fin_add_three_one_ne_two m), mul_one, mul_zero, add_zero]

@[simp, grind =]
theorem weitzenboeckDeriv_X_two (R : Type*) [CommSemiring R] (m : ℕ) :
    weitzenboeckDeriv R m (MvPolynomial.X 2) = MvPolynomial.X 1 := by
  rw [weitzenboeckDeriv_apply, MvPolynomial.pderiv_X_of_ne (fin_add_three_one_ne_two m).symm,
    MvPolynomial.pderiv_X_self, mul_zero, mul_one, zero_add]

@[simp, grind =]
theorem weitzenboeckDeriv_X_add_three (R : Type*) [CommSemiring R] {m j : ℕ}
    (hj : j + 3 < m + 3) :
    weitzenboeckDeriv R m (MvPolynomial.X ⟨j + 3, hj⟩) = 0 := by
  have hj1 : (⟨j + 3, hj⟩ : Fin (m + 3)) ≠ 1 :=
    Fin.ne_of_val_ne (by rw [fin_add_three_val_one]; dsimp only; omega)
  have hj2 : (⟨j + 3, hj⟩ : Fin (m + 3)) ≠ 2 :=
    Fin.ne_of_val_ne (by rw [fin_add_three_val_two]; dsimp only; omega)
  rw [weitzenboeckDeriv_apply, MvPolynomial.pderiv_X_of_ne hj1, MvPolynomial.pderiv_X_of_ne hj2,
    mul_zero, mul_zero, add_zero]

/-- Over any field `K`, the Weitzenböck derivation `Derivation.weitzenboeckDeriv K m` is
nonzero. -/
theorem weitzenboeckDeriv_ne_zero (K : Type*) [Field K] (m : ℕ) :
    weitzenboeckDeriv K m ≠ 0 := by
  intro h0
  have h1 := DFunLike.congr_fun h0 (MvPolynomial.X 1)
  rw [weitzenboeckDeriv_X_one, zero_apply] at h1
  exact MvPolynomial.X_ne_zero 0 h1

/-- Over any commutative semiring `K`, `Derivation.weitzenboeckDeriv K m` is triangular with
respect to the standard order on `Fin (m + 3)`. -/
theorem isTriangular_weitzenboeckDeriv (K : Type*) [CommSemiring K] (m : ℕ) :
    (weitzenboeckDeriv K m).IsTriangular := by
  rw [isTriangular_iff]
  intro i
  rcases i with ⟨k, hk⟩
  rcases k with _ | _ | _ | j
  · change weitzenboeckDeriv K m (MvPolynomial.X 0) ∈ _
    rw [weitzenboeckDeriv_X_zero]
    exact Subalgebra.zero_mem _
  · have h1 : (⟨1, hk⟩ : Fin (m + 3)) = 1 := Fin.ext (fin_add_three_val_one m).symm
    have h01 : (0 : Fin (m + 3)) < 1 := by
      rw [Fin.lt_def, Fin.val_zero, fin_add_three_val_one]
      exact Nat.zero_lt_one
    rw [h1, weitzenboeckDeriv_X_one]
    exact Algebra.subset_adjoin (Set.mem_image_of_mem MvPolynomial.X h01)
  · have h2 : (⟨2, hk⟩ : Fin (m + 3)) = 2 := Fin.ext (fin_add_three_val_two m).symm
    have h12 : (1 : Fin (m + 3)) < 2 := by
      rw [Fin.lt_def, fin_add_three_val_one, fin_add_three_val_two]
      exact Nat.one_lt_two
    rw [h2, weitzenboeckDeriv_X_two]
    exact Algebra.subset_adjoin (Set.mem_image_of_mem MvPolynomial.X h12)
  · rw [weitzenboeckDeriv_X_add_three K hk]
    exact Subalgebra.zero_mem _

/-- Over any commutative semiring `K`, the Weitzenböck derivation `Derivation.weitzenboeckDeriv K m`
is locally nilpotent. -/
theorem isLocallyNilpotent_weitzenboeckDeriv (K : Type*) [CommSemiring K] (m : ℕ) :
    (weitzenboeckDeriv K m).IsLocallyNilpotent :=
  (isTriangular_weitzenboeckDeriv K m).isLocallyNilpotent

end Weitzenboeck

/-! ### 3. Exact kernel in three variables and single-polynomial non-extendability -/

section WeitzenboeckKernel

private theorem eval_zero_pderiv_one_eq_zero_of_mem_ker_weitzenboeck {K : Type*} [CommSemiring K]
    {m : ℕ} {f : MvPolynomial (Fin (m + 3)) K}
    (hf : f ∈ (weitzenboeckDeriv K m).kerSubalgebra) :
    MvPolynomial.eval 0 (MvPolynomial.pderiv 1 f) = 0 := by
  have hDf : weitzenboeckDeriv K m f = 0 := (mem_kerSubalgebra_iff _ f).mp hf
  rw [weitzenboeckDeriv_apply] at hDf
  have hcoeff := congrArg (fun p : MvPolynomial (Fin (m + 3)) K ↦ p.coeff (Finsupp.single 0 1)) hDf
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at hcoeff
  have h1 : (MvPolynomial.X 0 * MvPolynomial.pderiv 1 f).coeff (Finsupp.single 0 1) =
      (MvPolynomial.pderiv 1 f).coeff 0 := by
    rw [MvPolynomial.coeff_X_mul']
    simp
  have h2 : (MvPolynomial.X 1 * MvPolynomial.pderiv 2 f).coeff (Finsupp.single 0 1) = 0 := by
    rw [MvPolynomial.coeff_X_mul']
    simp
  rw [h1, h2, add_zero] at hcoeff
  simpa [MvPolynomial.constantCoeff_eq] using hcoeff

private theorem eval_zero_pderiv_two_eq_zero_of_mem_ker_weitzenboeck {K : Type*} [CommSemiring K]
    {m : ℕ} {f : MvPolynomial (Fin (m + 3)) K}
    (hf : f ∈ (weitzenboeckDeriv K m).kerSubalgebra) :
    MvPolynomial.eval 0 (MvPolynomial.pderiv 2 f) = 0 := by
  have hDf : weitzenboeckDeriv K m f = 0 := (mem_kerSubalgebra_iff _ f).mp hf
  rw [weitzenboeckDeriv_apply] at hDf
  have hcoeff := congrArg (fun p : MvPolynomial (Fin (m + 3)) K ↦ p.coeff (Finsupp.single 1 1)) hDf
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at hcoeff
  have h1 : (MvPolynomial.X 0 * MvPolynomial.pderiv 1 f).coeff (Finsupp.single 1 1) = 0 := by
    rw [MvPolynomial.coeff_X_mul']
    simp
  have h2 : (MvPolynomial.X 1 * MvPolynomial.pderiv 2 f).coeff (Finsupp.single 1 1) =
      (MvPolynomial.pderiv 2 f).coeff 0 := by
    rw [MvPolynomial.coeff_X_mul']
    simp
  rw [h1, h2, zero_add] at hcoeff
  simpa [MvPolynomial.constantCoeff_eq] using hcoeff

/-- Over any nontrivial commutative semiring `K`, the kernel subalgebra of
`Derivation.weitzenboeckDeriv K m` cannot be extended to the full polynomial ring
`K[X_0, ..., X_{m+2}]` by adjoining a single polynomial `z'`. -/
theorem adjoin_insert_kerSubalgebra_weitzenboeckDeriv_ne_top {K : Type*} [CommSemiring K]
    [Nontrivial K] (m : ℕ) (z' : MvPolynomial (Fin (m + 3)) K) :
    Algebra.adjoin K
        (insert z' ((weitzenboeckDeriv K m).kerSubalgebra : Set (MvPolynomial (Fin (m + 3)) K))) ≠
      ⊤ := by
  let L : MvPolynomial (Fin (m + 3)) K → K × K := fun p ↦
    (MvPolynomial.eval 0 (MvPolynomial.pderiv 1 p), MvPolynomial.eval 0 (MvPolynomial.pderiv 2 p))
  have hmem_colinear : ∀ p ∈ Algebra.adjoin K
      (insert z' ((weitzenboeckDeriv K m).kerSubalgebra : Set (MvPolynomial (Fin (m + 3)) K))),
      ∃ c : K, L p = (c * (L z').1, c * (L z').2) := by
    intro p hp
    induction hp using Algebra.adjoin_induction with
    | mem x hx =>
      rcases Set.mem_insert_iff.mp hx with rfl | hx_ker
      · exact ⟨1, by simp⟩
      · refine ⟨0, ?_⟩
        dsimp only [L]
        rw [eval_zero_pderiv_one_eq_zero_of_mem_ker_weitzenboeck hx_ker,
          eval_zero_pderiv_two_eq_zero_of_mem_ker_weitzenboeck hx_ker]
        simp
    | algebraMap r =>
      exact ⟨0, by simp [L, MvPolynomial.algebraMap_eq]⟩
    | add x y _ _ hx hy =>
      obtain ⟨c₁, hc₁⟩ := hx
      obtain ⟨c₂, hc₂⟩ := hy
      refine ⟨c₁ + c₂, ?_⟩
      have hL_add : L (x + y) = ((L x).1 + (L y).1, (L x).2 + (L y).2) := by
        simp [L, map_add]
      rw [hL_add, hc₁, hc₂]
      ext <;> simp [add_mul]
    | mul x y _ _ hx hy =>
      obtain ⟨c₁, hc₁⟩ := hx
      obtain ⟨c₂, hc₂⟩ := hy
      refine ⟨MvPolynomial.eval 0 x * c₂ + MvPolynomial.eval 0 y * c₁, ?_⟩
      have hL1 : (L (x * y)).1 =
          MvPolynomial.eval 0 x * (L y).1 + MvPolynomial.eval 0 y * (L x).1 := by
        simp [L, map_add, map_mul, smul_eq_mul]
      have hL2 : (L (x * y)).2 =
          MvPolynomial.eval 0 x * (L y).2 + MvPolynomial.eval 0 y * (L x).2 := by
        simp [L, map_add, map_mul, smul_eq_mul]
      ext
      · rw [hL1, hc₁, hc₂]; ring
      · rw [hL2, hc₁, hc₂]; ring
  intro htop
  obtain ⟨c₁, hc₁⟩ := hmem_colinear (MvPolynomial.X 1) (htop ▸ Algebra.mem_top)
  obtain ⟨c₂, hc₂⟩ := hmem_colinear (MvPolynomial.X 2) (htop ▸ Algebra.mem_top)
  have hLX1 : L (MvPolynomial.X 1) = (1, 0) := by
    simp [L, MvPolynomial.pderiv_X_of_ne (fin_add_three_one_ne_two m)]
  have hLX2 : L (MvPolynomial.X 2) = (0, 1) := by
    simp [L, MvPolynomial.pderiv_X_of_ne (fin_add_three_one_ne_two m).symm]
  rw [hLX1] at hc₁
  rw [hLX2] at hc₂
  have h1a : (1 : K) = c₁ * (L z').1 := congrArg Prod.fst hc₁
  have h0b : (0 : K) = c₁ * (L z').2 := congrArg Prod.snd hc₁
  have h0a : (0 : K) = c₂ * (L z').1 := congrArg Prod.fst hc₂
  have h1b : (1 : K) = c₂ * (L z').2 := congrArg Prod.snd hc₂
  have h10 : (1 : K) = 0 := by
    calc
      (1 : K) = (c₁ * (L z').1) * (c₂ * (L z').2) := by rw [← h1a, ← h1b, mul_one]
      _ = (c₁ * (L z').2) * (c₂ * (L z').1) := by ring
      _ = 0 := by rw [← h0b, ← h0a, mul_zero]
  exact one_ne_zero h10

/-- Over any characteristic-zero field `K`, the kernel subalgebra of the three-variable Weitzenböck
derivation `Derivation.weitzenboeckThree K` cannot be extended to `K[X_0, X_1, X_2]` by adjoining
a single polynomial `z'`. -/
theorem adjoin_kerSubalgebra_weitzenboeckThree_ne_top {K : Type*} [Field K] [CharZero K]
    (z' : MvPolynomial (Fin 3) K) :
    Algebra.adjoin K
        (insert z' ((weitzenboeckThree K).kerSubalgebra : Set (MvPolynomial (Fin 3) K))) ≠
      ⊤ :=
  adjoin_insert_kerSubalgebra_weitzenboeckDeriv_ne_top 0 z'

private theorem weitzenboeckThree_w_eq_zero {K : Type*} [CommRing K] :
    weitzenboeckThree K
        ((2 : K) • (MvPolynomial.X 0 * MvPolynomial.X 2) - MvPolynomial.X 1 ^ 2) =
      0 := by
  have hDx1_sq :
      weitzenboeckThree K (MvPolynomial.X 1 ^ 2) =
        (2 : K) • (MvPolynomial.X 1 * MvPolynomial.X 0) := by
    rw [Derivation.leibniz_pow]
    simp only [Nat.reduceSub, pow_one, weitzenboeckDeriv_X_one, smul_eq_mul]
    rw [← Nat.cast_smul_eq_nsmul K, Nat.cast_ofNat]
  rw [map_sub, (weitzenboeckThree K).map_smul, (weitzenboeckThree K).leibniz,
    weitzenboeckDeriv_X_zero, weitzenboeckDeriv_X_two, smul_zero, add_zero, smul_eq_mul, hDx1_sq,
    mul_comm (MvPolynomial.X 1), sub_self]

private theorem weitzenboeckThree_aeval_triple {K : Type*} [CommRing K]
    (Q : MvPolynomial (Fin 3) K) :
    let x₀ : MvPolynomial (Fin 3) K := MvPolynomial.X 0
    let x₁ : MvPolynomial (Fin 3) K := MvPolynomial.X 1
    let x₂ : MvPolynomial (Fin 3) K := MvPolynomial.X 2
    let w : MvPolynomial (Fin 3) K := (2 : K) • (x₀ * x₂) - x₁ ^ 2
    weitzenboeckThree K (MvPolynomial.aeval ![x₀, w, x₁] Q) =
      MvPolynomial.aeval ![x₀, w, x₁] (MvPolynomial.pderiv 2 Q) * x₀ := by
  intro x₀ x₁ x₂ w
  have hDw : weitzenboeckThree K w = 0 := weitzenboeckThree_w_eq_zero
  induction Q using MvPolynomial.induction_on with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, (weitzenboeckThree K).map_algebraMap,
      MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_C, map_zero, zero_mul]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, hp, hq, add_mul]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X, (weitzenboeckThree K).leibniz, smul_eq_mul, smul_eq_mul,
      hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      MvPolynomial.aeval_X, add_mul]
    fin_cases i
    · have h02 : (0 : Fin 3) ≠ 2 := by decide
      simp [MvPolynomial.pderiv_X_of_ne h02, x₀, mul_assoc]
    · have h12 : (1 : Fin 3) ≠ 2 := by decide
      simp [MvPolynomial.pderiv_X_of_ne h12, hDw, mul_assoc]
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two, MvPolynomial.pderiv_X_self, map_one,
        mul_one, Matrix.tail_cons, Matrix.head_cons, weitzenboeckDeriv_X_one, x₀, x₁]
      ring

private theorem mul_X_zero_mem_adjoin_weitzenboeck_generators_imp {K : Type*} [Field K]
    (p : MvPolynomial (Fin 3) K) :
    let x₀ : MvPolynomial (Fin 3) K := MvPolynomial.X 0
    let x₁ : MvPolynomial (Fin 3) K := MvPolynomial.X 1
    let x₂ : MvPolynomial (Fin 3) K := MvPolynomial.X 2
    let w : MvPolynomial (Fin 3) K := (2 : K) • (x₀ * x₂) - x₁ ^ 2
    x₀ * p ∈ Algebra.adjoin K ({x₀, w} : Set (MvPolynomial (Fin 3) K)) →
      p ∈ Algebra.adjoin K ({x₀, w} : Set (MvPolynomial (Fin 3) K)) := by
  intro x₀ x₁ x₂ w hmul
  let A : Subalgebra K (MvPolynomial (Fin 3) K) := Algebra.adjoin K {x₀, w}
  have hex_R : ∀ q ∈ A, ∃ R : MvPolynomial (Fin 2) K, MvPolynomial.aeval ![x₀, w] R = q := by
    intro q hq
    induction hq using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨MvPolynomial.X 0, by simp⟩
      · exact ⟨MvPolynomial.X 1, by simp⟩
    | algebraMap r => exact ⟨MvPolynomial.C r, by simp⟩
    | add _ _ _ _ hp₁ hp₂ =>
      obtain ⟨R₁, rfl⟩ := hp₁
      obtain ⟨R₂, rfl⟩ := hp₂
      exact ⟨R₁ + R₂, map_add _ _ _⟩
    | mul _ _ _ _ hp₁ hp₂ =>
      obtain ⟨R₁, rfl⟩ := hp₁
      obtain ⟨R₂, rfl⟩ := hp₂
      exact ⟨R₁ * R₂, map_mul _ _ _⟩
  obtain ⟨R, hR⟩ := hex_R (x₀ * p) hmul
  have hsplit : ∀ Q : MvPolynomial (Fin 2) K,
      ∃ (P : Polynomial K) (Q₁ : MvPolynomial (Fin 2) K),
        Q = Polynomial.aeval (MvPolynomial.X 1) P + MvPolynomial.X 0 * Q₁ := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C r => exact ⟨Polynomial.C r, 0, by simp⟩
    | add q₁ q₂ hq₁ hq₂ =>
      obtain ⟨P₁, R₁, rfl⟩ := hq₁
      obtain ⟨P₂, R₂, rfl⟩ := hq₂
      exact ⟨P₁ + P₂, R₁ + R₂, by rw [map_add]; ring⟩
    | mul_X q i hq =>
      obtain ⟨P, R₁, hq_eq⟩ := hq
      fin_cases i
      · exact ⟨0, q, by simp [mul_comm]⟩
      · refine ⟨P * Polynomial.X, R₁ * MvPolynomial.X 1, ?_⟩
        conv_lhs => rw [hq_eq]
        simp [map_mul]
        ring
  obtain ⟨P, R₁, hR_split⟩ := hsplit R
  have haeval_P_all : ∀ Q : Polynomial K,
      MvPolynomial.aeval ![x₀, w]
          (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) Q) =
        Polynomial.aeval w Q := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, map_add, hp₁, hp₂]
    | monomial n a => simp [← Polynomial.C_mul_X_pow_eq_monomial, x₀, w]
  have hx0p_eq : x₀ * p = Polynomial.aeval w P + x₀ * MvPolynomial.aeval ![x₀, w] R₁ := by
    rw [← hR, hR_split, map_add, map_mul, MvPolynomial.aeval_X, haeval_P_all P]
    simp
  let ψ : MvPolynomial (Fin 3) K →ₐ[K] Polynomial K :=
    MvPolynomial.aeval ![0, Polynomial.X, 0]
  have hψ_w : ψ w = -Polynomial.X ^ 2 := by
    simp [ψ, w, x₀, x₁, x₂, Algebra.smul_def]
  have hψ_P : ψ (Polynomial.aeval w P) = P.comp (-Polynomial.X ^ 2) := by
    rw [← Polynomial.aeval_algHom_apply ψ w P, hψ_w, Polynomial.comp_eq_aeval]
  have hcomp0 : P.comp (-Polynomial.X ^ 2) = 0 := by
    have hψ_eq := congrArg ψ hx0p_eq
    have hψ_x0 : ψ x₀ = 0 := by simp [ψ, x₀]
    rw [map_mul, hψ_x0, zero_mul, map_add, map_mul, hψ_x0, zero_mul, add_zero, hψ_P] at hψ_eq
    exact hψ_eq.symm
  have hP0 : P = 0 := by
    by_contra hPne
    have hQ_deg : (-Polynomial.X ^ 2 : Polynomial K).natDegree = 2 := by
      rw [Polynomial.natDegree_neg, Polynomial.natDegree_X_pow]
    rcases eq_or_ne P.natDegree 0 with hdeg0 | hdeg_ne
    · have hPC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      rw [hPC, Polynomial.C_comp] at hcomp0
      exact hPne (hPC.trans hcomp0)
    · have hdeg_pos : 0 < (P.comp (-Polynomial.X ^ 2)).natDegree := by
        rw [Polynomial.natDegree_comp, hQ_deg]
        exact Nat.mul_pos (Nat.pos_of_ne_zero hdeg_ne) (by decide)
      rw [hcomp0, Polynomial.natDegree_zero] at hdeg_pos
      exact lt_irrefl 0 hdeg_pos
  rw [hP0, map_zero, zero_add] at hx0p_eq
  have hp_eq : p = MvPolynomial.aeval ![x₀, w] R₁ :=
    mul_left_cancel₀ (MvPolynomial.X_ne_zero 0) hx0p_eq
  have haeval_mem : ∀ Q : MvPolynomial (Fin 2) K, MvPolynomial.aeval ![x₀, w] Q ∈ A := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.aeval_C]
      exact Subalgebra.algebraMap_mem A r
    | add q₁ q₂ hq₁ hq₂ =>
      rw [map_add]
      exact Subalgebra.add_mem A hq₁ hq₂
    | mul_X q i hq =>
      rw [map_mul, MvPolynomial.aeval_X]
      refine Subalgebra.mul_mem A hq ?_
      fin_cases i
      · exact Algebra.subset_adjoin (Set.mem_insert x₀ _)
      · exact Algebra.subset_adjoin (Set.mem_insert_of_mem x₀ (Set.mem_singleton w))
  rw [hp_eq]
  exact haeval_mem R₁

private theorem algebraicIndependent_weitzenboeck_triple_pderiv2 {K : Type*} [Field K] [CharZero K]
    {Q : MvPolynomial (Fin 3) K}
    (haeval :
      MvPolynomial.aeval
        ![(MvPolynomial.X 0 : MvPolynomial (Fin 3) K),
          (2 : K) • (MvPolynomial.X 0 * MvPolynomial.X 2) - MvPolynomial.X 1 ^ 2,
          MvPolynomial.X 1]
        (MvPolynomial.pderiv 2 Q) = 0) :
    MvPolynomial.pderiv 2 Q = 0 := by
  let R := MvPolynomial (Fin 3) K
  let F := FractionRing R
  let ι : R →ₐ[K] F := IsScalarTower.toAlgHom K R F
  let x₀ : R := MvPolynomial.X 0
  let x₁ : R := MvPolynomial.X 1
  let x₂ : R := MvPolynomial.X 2
  let w : R := (2 : K) • (x₀ * x₂) - x₁ ^ 2
  let u : F := ι x₀
  let v : F := ι x₁
  let t : F := ι x₂
  have h2F_ne : (2 : F) ≠ 0 := by
    have h2K : (2 : F) = algebraMap K F 2 := by rw [← map_ofNat (algebraMap K F) 2]
    rw [h2K, ← map_zero (algebraMap K F)]
    exact (algebraMap K F).injective.ne two_ne_zero
  have h2u_ne : (2 : F) * u ≠ 0 :=
    mul_ne_zero h2F_ne fun h0 ↦ MvPolynomial.X_ne_zero 0
      (IsFractionRing.injective R F (h0.trans (map_zero ι).symm))
  let Φ : R →ₐ[K] F := MvPolynomial.aeval ![u, t, (v + t ^ 2) * (2 * u)⁻¹]
  have hΦ_w : Φ w = v := by
    have hΦ_x₀ : Φ x₀ = u := by dsimp only [Φ, x₀]; rw [MvPolynomial.aeval_X]; rfl
    have hΦ_x₁ : Φ x₁ = t := by dsimp only [Φ, x₁]; rw [MvPolynomial.aeval_X]; rfl
    have hΦ_x₂ : Φ x₂ = (v + t ^ 2) * (2 * u)⁻¹ := by
      dsimp only [Φ, x₂]; rw [MvPolynomial.aeval_X]; rfl
    dsimp only [w]
    rw [map_sub, _root_.map_smul, map_mul, map_pow, hΦ_x₀, hΦ_x₁, hΦ_x₂]
    have hsmul : (2 : K) • (u * ((v + t ^ 2) * (2 * u)⁻¹)) =
        (v + t ^ 2) * ((2 * u) * (2 * u)⁻¹) := by
      rw [Algebra.smul_def, map_ofNat]; ring
    rw [hsmul, mul_inv_cancel₀ h2u_ne, mul_one, add_sub_cancel_right]
  have hΦ_comp : Φ.comp (MvPolynomial.aeval ![x₀, w, x₁]) = ι := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
    fin_cases i
    · change Φ x₀ = ι x₀; dsimp only [Φ, x₀, u]; rw [MvPolynomial.aeval_X]; rfl
    · exact hΦ_w
    · change Φ x₁ = ι x₂; dsimp only [Φ, x₁, t]; rw [MvPolynomial.aeval_X]; rfl
  apply IsFractionRing.injective R F
  have h0 : ι (MvPolynomial.pderiv 2 Q) = 0 := by
    rw [← hΦ_comp, AlgHom.comp_apply, haeval, map_zero]
  simpa [ι] using h0

/-- Exact three-variable kernel of the Weitzenböck derivation: over any characteristic-zero field
`K`, $\ker(X_0 \partial_1 + X_1 \partial_2) = K[X_0, 2 X_0 X_2 - X_1^2]$. -/
theorem kerSubalgebra_weitzenboeckThree (K : Type*) [Field K] [CharZero K] :
    (weitzenboeckThree K).kerSubalgebra =
      Algebra.adjoin K
        ({MvPolynomial.X 0,
          (2 : K) • (MvPolynomial.X 0 * MvPolynomial.X 2) - MvPolynomial.X 1 ^ 2} :
          Set (MvPolynomial (Fin 3) K)) := by
  classical
  let x₀ : MvPolynomial (Fin 3) K := MvPolynomial.X 0
  let x₁ : MvPolynomial (Fin 3) K := MvPolynomial.X 1
  let x₂ : MvPolynomial (Fin 3) K := MvPolynomial.X 2
  let w : MvPolynomial (Fin 3) K := (2 : K) • (x₀ * x₂) - x₁ ^ 2
  let A : Subalgebra K (MvPolynomial (Fin 3) K) := Algebra.adjoin K {x₀, w}
  change (weitzenboeckThree K).kerSubalgebra = A
  have hA_le : A ≤ (weitzenboeckThree K).kerSubalgebra := by
    refine Algebra.adjoin_le ?_
    rintro p (rfl | rfl)
    · rw [SetLike.mem_coe, mem_kerSubalgebra_iff, weitzenboeckDeriv_X_zero]
    · rw [SetLike.mem_coe, mem_kerSubalgebra_iff]; exact weitzenboeckThree_w_eq_zero
  refine le_antisymm (fun f hf ↦ ?_) hA_le
  let S : Subalgebra K (MvPolynomial (Fin 3) K) := Algebra.adjoin K {x₀, w, x₁}
  let N : ℕ := f.degreeOf 2
  have hmul_S : ((2 : K) • x₀) ^ N * f ∈ S := by
    rw [f.as_sum, Finset.mul_sum]
    refine Subalgebra.sum_mem S fun d hd ↦ ?_
    have hd2 : d 2 ≤ N := MvPolynomial.monomial_le_degreeOf 2 hd
    have hprod : ((2 : K) • x₀) ^ N * MvPolynomial.monomial d (f.coeff d) =
        MvPolynomial.C (f.coeff d) * ((2 : K) • x₀) ^ (N - d 2) * x₀ ^ d 0 * x₁ ^ d 1 *
          (w + x₁ ^ 2) ^ d 2 := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype d _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_three]
      have h2x0x2 : (2 : K) • x₀ * x₂ = w + x₁ ^ 2 := by
        dsimp only [w]; rw [smul_mul_assoc, sub_add_cancel]
      have hN : N = (N - d 2) + d 2 := (Nat.sub_add_cancel hd2).symm
      calc
        ((2 : K) • x₀) ^ N *
            (MvPolynomial.C (f.coeff d) * (x₀ ^ d 0 * x₁ ^ d 1 * x₂ ^ d 2))
          = MvPolynomial.C (f.coeff d) * ((2 : K) • x₀) ^ (N - d 2) * x₀ ^ d 0 * x₁ ^ d 1 *
              (((2 : K) • x₀) ^ d 2 * x₂ ^ d 2) := by
            conv_lhs => rw [hN, pow_add]
            ring
        _ = MvPolynomial.C (f.coeff d) * ((2 : K) • x₀) ^ (N - d 2) * x₀ ^ d 0 * x₁ ^ d 1 *
              (w + x₁ ^ 2) ^ d 2 := by rw [← mul_pow, h2x0x2]
    rw [hprod]
    have hx₀_S : x₀ ∈ S := Algebra.subset_adjoin (Set.mem_insert x₀ _)
    have hw_S : w ∈ S := Algebra.subset_adjoin (Set.mem_insert_of_mem x₀ (Set.mem_insert w _))
    have hx₁_S : x₁ ∈ S := Algebra.subset_adjoin
      (Set.mem_insert_of_mem x₀ (Set.mem_insert_of_mem w (Set.mem_singleton x₁)))
    refine Subalgebra.mul_mem S (Subalgebra.mul_mem S (Subalgebra.mul_mem S
      (Subalgebra.mul_mem S ?_ ?_) ?_) ?_) ?_
    · rw [← MvPolynomial.algebraMap_eq]; exact Subalgebra.algebraMap_mem S (f.coeff d)
    · exact Subalgebra.pow_mem S (Subalgebra.smul_mem S hx₀_S 2) _
    · exact Subalgebra.pow_mem S hx₀_S _
    · exact Subalgebra.pow_mem S hx₁_S _
    · exact Subalgebra.pow_mem S (Subalgebra.add_mem S hw_S (Subalgebra.pow_mem S hx₁_S 2)) _
  have hex_Q : ∀ q ∈ S, ∃ Q : MvPolynomial (Fin 3) K, MvPolynomial.aeval ![x₀, w, x₁] Q = q := by
    intro q hq
    induction hq using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with rfl | rfl | rfl
      · exact ⟨MvPolynomial.X 0, by simp⟩
      · exact ⟨MvPolynomial.X 1, by simp⟩
      · exact ⟨MvPolynomial.X 2, by simp⟩
    | algebraMap r => exact ⟨MvPolynomial.C r, by simp⟩
    | add _ _ _ _ hp₁ hp₂ =>
      obtain ⟨Q₁, rfl⟩ := hp₁; obtain ⟨Q₂, rfl⟩ := hp₂; exact ⟨Q₁ + Q₂, map_add _ _ _⟩
    | mul _ _ _ _ hp₁ hp₂ =>
      obtain ⟨Q₁, rfl⟩ := hp₁; obtain ⟨Q₂, rfl⟩ := hp₂; exact ⟨Q₁ * Q₂, map_mul _ _ _⟩
  obtain ⟨Q, hQ⟩ := hex_Q (((2 : K) • x₀) ^ N * f) hmul_S
  have hD_Q : weitzenboeckThree K (MvPolynomial.aeval ![x₀, w, x₁] Q) = 0 := by
    rw [hQ, (weitzenboeckThree K).leibniz, smul_eq_mul, smul_eq_mul,
      (mem_kerSubalgebra_iff _ f).mp hf, mul_zero, zero_add]
    have hx₀_ker : ((2 : K) • x₀) ^ N ∈ (weitzenboeckThree K).kerSubalgebra :=
      Subalgebra.pow_mem _ (Subalgebra.smul_mem _
        (hA_le (Algebra.subset_adjoin (Set.mem_insert x₀ _))) 2) N
    rw [(mem_kerSubalgebra_iff _ _).mp hx₀_ker, mul_zero]
  rw [weitzenboeckThree_aeval_triple] at hD_Q
  have hpderiv2_zero : MvPolynomial.pderiv 2 Q = 0 :=
    algebraicIndependent_weitzenboeck_triple_pderiv2
      ((mul_eq_zero.mp hD_Q).resolve_right (MvPolynomial.X_ne_zero 0))
  have hQ_adjoin : Q ∈ Algebra.adjoin K (MvPolynomial.X '' ({(2 : Fin 3)}ᶜ : Set (Fin 3))) := by
    rw [← MvPolynomial.kerSubalgebra_pderiv]
    exact (mem_kerSubalgebra_iff _ Q).mpr hpderiv2_zero
  have haeval_mem_A : ∀ P : MvPolynomial (Fin 3) K,
      P ∈ Algebra.adjoin K (MvPolynomial.X '' ({(2 : Fin 3)}ᶜ : Set (Fin 3))) →
      MvPolynomial.aeval ![x₀, w, x₁] P ∈ A := by
    intro P hP
    induction hP using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with ⟨j, hj, rfl⟩
      rw [MvPolynomial.aeval_X]
      fin_cases j
      · exact Algebra.subset_adjoin (Set.mem_insert x₀ _)
      · exact Algebra.subset_adjoin (Set.mem_insert_of_mem x₀ (Set.mem_singleton w))
      · exact False.elim (hj rfl)
    | algebraMap r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem A r
    | add _ _ _ _ hp₁ hp₂ => rw [map_add]; exact Subalgebra.add_mem A hp₁ hp₂
    | mul _ _ _ _ hp₁ hp₂ => rw [map_mul]; exact Subalgebra.mul_mem A hp₁ hp₂
  have hpow_mul_A : ((2 : K) • x₀) ^ N * f ∈ A := hQ ▸ haeval_mem_A Q hQ_adjoin
  have hx0_pow_A : x₀ ^ N * f ∈ A := by
    have hsmul_eq : ((2 : K) • x₀) ^ N * f = (2 : K) ^ N • (x₀ ^ N * f) := by
      rw [smul_pow, smul_mul_assoc]
    rw [hsmul_eq] at hpow_mul_A
    have hinv := Subalgebra.smul_mem A hpow_mul_A ((2 : K) ^ N)⁻¹
    rwa [smul_smul, inv_mul_cancel₀ (pow_ne_zero N two_ne_zero), one_smul] at hinv
  have hcancel : ∀ M : ℕ, x₀ ^ M * f ∈ A → f ∈ A := fun M ↦ by
    induction M with
    | zero => intro h0; rwa [pow_zero, one_mul] at h0
    | succ k ih =>
      intro hk
      exact ih (mul_X_zero_mem_adjoin_weitzenboeck_generators_imp _
        (by rwa [← mul_assoc, ← pow_succ']))
  exact hcancel N hx0_pow_A

end WeitzenboeckKernel

/-! ### 4. Refutation of Freudenburg's second conjecture for $n > 2$ and positive base cases -/

section RefutationAndBaseCases

private lemma exists_adjoin_insert_kerSubalgebra_eq_top_of_freudenburgConjecture2
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hconj : FreudenburgConjecture2 K (n + 1))
    {D : Derivation K (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin (n + 1)) K)}
    (hD_ln : D.IsLocallyNilpotent) (hD_ne : D ≠ 0) :
    ∃ z' : MvPolynomial (Fin (n + 1)) K,
      Algebra.adjoin K (insert z' (D.kerSubalgebra : Set (MvPolynomial (Fin (n + 1)) K))) = ⊤ := by
  obtain ⟨ℳ, hD_le, hℳ_max⟩ :=
    LieSubalgebra.exists_le_maximal_isLND (LieSubalgebra.isLND_kerSmulLieSubalgebra hD_ln)
  obtain ⟨σ, hℳ_eq⟩ := (freudenburgConjecture2_iff K (n + 1)).mp hconj ℳ hℳ_max
  let D' := conjAlgEquivOfEquiv σ.symm D
  have hle : kerSmulLieSubalgebra D' ≤ triangularLieSubalgebra K (Fin (n + 1)) := by
    intro E hE
    rw [← map_conjLieEquiv_kerSmulLieSubalgebra σ.symm D, LieSubalgebra.mem_map] at hE
    obtain ⟨F, hF, rfl⟩ := hE
    have hF_M : F ∈ ℳ := hD_le hF
    rw [hℳ_eq, LieSubalgebra.mem_map] at hF_M
    obtain ⟨T, hT, rfl⟩ := hF_M
    have hinv : conjLieEquiv σ.symm ((conjLieEquiv σ).toLieHom T) = T := by
      ext p
      simp
    rwa [LieEquiv.coe_toLieHom, hinv]
  have hD'_ln : D'.IsLocallyNilpotent :=
    (isLocallyNilpotent_conjAlgEquivOfEquiv_iff σ.symm D).mpr hD_ln
  have hD'_ne : D' ≠ 0 := by
    intro h0
    apply hD_ne
    refine Derivation.ext fun p ↦ ?_
    have hp := DFunLike.congr_fun h0 (σ.symm p)
    simp only [D', conjAlgEquivOfEquiv_apply, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply,
      zero_apply] at hp
    exact σ.symm.injective (hp.trans (map_zero σ.symm).symm)
  have hker_eq := (kerSubalgebra_eq_and_exists_smul_pderiv_last hD'_ln hD'_ne hle).1
  let z' := σ (MvPolynomial.X (Fin.last n))
  refine ⟨z', eq_top_iff.mpr fun p _ ↦ ?_⟩
  let S : Subalgebra K (MvPolynomial (Fin (n + 1)) K) :=
    Algebra.adjoin K (insert z' (D.kerSubalgebra : Set (MvPolynomial (Fin (n + 1)) K)))
  have hgen : ∀ j : Fin (n + 1), σ (MvPolynomial.X j) ∈ S := by
    intro j
    by_cases hj : j = Fin.last n
    · subst hj
      exact Algebra.subset_adjoin (Set.mem_insert z' _)
    · have hj_lt : j < Fin.last n := Fin.lt_last_iff_ne_last.mpr hj
      have hXj_ker' : MvPolynomial.X j ∈ D'.kerSubalgebra := by
        rw [hker_eq]
        exact Algebra.subset_adjoin (Set.mem_image_of_mem MvPolynomial.X hj_lt)
      have hXj_ker : σ (MvPolynomial.X j) ∈ D.kerSubalgebra := by
        rw [mem_kerSubalgebra_iff] at hXj_ker' ⊢
        simp only [D', conjAlgEquivOfEquiv_apply, AlgEquiv.symm_symm] at hXj_ker'
        exact σ.symm.injective (hXj_ker'.trans (map_zero σ.symm).symm)
      exact Algebra.subset_adjoin (Set.mem_insert_of_mem z' hXj_ker)
  have hσ_mem : ∀ q : MvPolynomial (Fin (n + 1)) K, σ q ∈ S := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r =>
      rw [← MvPolynomial.algebraMap_eq, σ.commutes]
      exact Subalgebra.algebraMap_mem S r
    | add q₁ q₂ hq₁ hq₂ =>
      rw [map_add]
      exact Subalgebra.add_mem S hq₁ hq₂
    | mul_X q₁ j hq₁ =>
      rw [map_mul]
      exact Subalgebra.mul_mem S hq₁ (hgen j)
  rw [← σ.apply_symm_apply p]
  exact hσ_mem (σ.symm p)

/-- Over any characteristic-zero field `K` and any `m : ℕ`, Freudenburg's second conjecture fails
in `m + 3` variables. -/
theorem not_freudenburgConjecture2_add_three (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    ¬ FreudenburgConjecture2 K (m + 3) := by
  intro hconj
  obtain ⟨z', hz'⟩ := exists_adjoin_insert_kerSubalgebra_eq_top_of_freudenburgConjecture2 hconj
    (isLocallyNilpotent_weitzenboeckDeriv K m) (weitzenboeckDeriv_ne_zero K m)
  exact adjoin_insert_kerSubalgebra_weitzenboeckDeriv_ne_top m z' hz'

/-- **Refutation in three variables (`n = 3`)**: over any characteristic-zero field `K`,
Freudenburg's second conjecture fails for `n = 3`. -/
theorem not_freudenburgConjecture2_three (K : Type*) [Field K] [CharZero K] :
    ¬ FreudenburgConjecture2 K 3 := by
  intro hconj
  obtain ⟨z', hz'⟩ := exists_adjoin_insert_kerSubalgebra_eq_top_of_freudenburgConjecture2 hconj
    (isLocallyNilpotent_weitzenboeckDeriv K 0) (weitzenboeckDeriv_ne_zero K 0)
  rw [kerSubalgebra_weitzenboeckThree] at hz'
  exact adjoin_kerSubalgebra_weitzenboeckThree_ne_top z' (by
    rwa [kerSubalgebra_weitzenboeckThree])

/-- **Refutation for all $n > 2$**: over any characteristic-zero field `K`, Freudenburg's second
conjecture fails whenever `2 < n`. -/
theorem not_freudenburgConjecture2_of_gt_two (K : Type*) [Field K] [CharZero K] {n : ℕ}
    (hn : 2 < n) : ¬ FreudenburgConjecture2 K n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact not_freudenburgConjecture2_add_three K m

/-- Over any field `K`, Freudenburg's second conjecture holds in zero variables (`n = 0`). -/
theorem freudenburgConjecture2_zero (K : Type*) [Field K] : FreudenburgConjecture2 K 0 := by
  intro 𝒜 _
  have h𝒜_eq : 𝒜 = triangularLieSubalgebra K (Fin 0) := by
    ext D
    have hD0 : D = 0 := by
      rw [eq_sum_smul_pderiv D]
      exact Finset.sum_eq_zero fun i _ ↦ i.elim0
    subst hD0
    simp
  rw [h𝒜_eq]
  exact LieSubalgebra.AreAlgConj.refl _

/-- Over any characteristic-zero field `K`, Freudenburg's second conjecture holds in one variable
(`n = 1`). -/
theorem freudenburgConjecture2_one (K : Type*) [Field K] [CharZero K] :
    FreudenburgConjecture2 K 1 := by
  intro 𝒜 h𝒜_max
  have h𝒜_le : 𝒜 ≤ triangularLieSubalgebra K (Fin 1) := by
    intro D hD
    have hD_ln : D.IsLocallyNilpotent := (LieSubalgebra.isLND_iff _).mp h𝒜_max.1 D hD
    have hD_eq : D = D (MvPolynomial.X 0) • MvPolynomial.pderiv 0 := by
      conv_lhs => rw [eq_sum_smul_pderiv D]
      rw [Fintype.sum_unique]
      rfl
    by_cases hf : D (MvPolynomial.X 0) = 0
    · have hD0 : D = 0 := by rw [hD_eq, hf, zero_smul]
      rw [hD0]
      exact (triangularLieSubalgebra K (Fin 1)).zero_mem
    · have hsmul_ln :
          (D (MvPolynomial.X 0) • (MvPolynomial.pderiv (0 : Fin 1) :
            Derivation K (MvPolynomial (Fin 1) K) (MvPolynomial (Fin 1) K))).IsLocallyNilpotent :=
        hD_eq ▸ hD_ln
      have hf_ker := ((smul_isLocallyNilpotent_iff _ hf).mp hsmul_ln).1
      rw [MvPolynomial.kerSubalgebra_pderiv] at hf_ker
      have hempty : ({(0 : Fin 1)}ᶜ : Set (Fin 1)) = ∅ := by
        ext j
        simp [Subsingleton.elim j 0]
      rw [hempty, Set.image_empty, Algebra.adjoin_empty] at hf_ker
      rw [mem_triangularLieSubalgebra_iff, isTriangular_iff]
      intro i
      rw [Subsingleton.elim i 0]
      have hlt_empty : {j : Fin 1 | j < 0} = ∅ := by
        ext j
        simp [Subsingleton.elim j 0]
      rwa [hlt_empty, Set.image_empty, Algebra.adjoin_empty]
  have htri_le : triangularLieSubalgebra K (Fin 1) ≤ 𝒜 :=
    h𝒜_max.2 (LieSubalgebra.isLND_triangularLieSubalgebra K (Fin 1)) h𝒜_le
  rw [le_antisymm h𝒜_le htri_le]
  exact LieSubalgebra.AreAlgConj.refl _

end RefutationAndBaseCases

end Derivation

end Papers.arxiv_2002_02745
