module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aninda Chakraborty, "Abundance of Matrices
   In Gaussian Integers", arXiv:2010.10305 (v1), https://arxiv.org/abs/2010.10305v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.CentralSet.Basic
public import PaperLib.Combinatorics.IPSet.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Localization.FractionRing

import PaperLib.Combinatorics.Ramsey.VanDerWaerden
import PaperLib.NumberTheory.Zsqrtd.GaussianValuation
import Mathlib.Combinatorics.Hindman
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Foundations: Gaussian Rationals, Image Partition Regularity, and Semigroup Largeness

This module establishes the core definitions, preliminary Gaussian integer and matrix APIs,
semigroup largeness duals, and Stone-Čech ultrafilter characterizations under standard Lean axioms
for Aninda Chakraborty's *"Abundance of Matrices In Gaussian Integers"* (`arXiv:2010.10305v1`).

## Main declarations

1. **Gaussian rationals (`ℚ[i]`) and `ℤ[i]` arithmetic**: `FractionRing GaussianInt` denominator
   clearing (`exists_pos_nat_smul_entries_gaussianInt`), matrix evaluation (`mulVecGaussian`),
   infinitely many rational primes `p ≡ 3 (mod 4)` (`exists_prime_mod_four_eq_three`), and
   finiteness of `GaussianInt ⧸ Ideal.span {r}` for `r ≠ 0` (`finite_quotient_span_singleton`).
2. **Image partition regularity (`IPR/T` and over `ℚ[i]` on `ℤ[i] \ {0}`)**:
   `IsImagePartitionRegularOn` and `IsImagePartitionRegularGaussian`, their finite-cover and
   arbitrary finite-palette characterizations, scaling and no-zero-row lemmas, and concrete
   positive (`1 × 1` identity, `3 × 2` arithmetic progression) and negative (`[1; 2]`) witnesses.
3. **Semigroup largeness families and duals**: canonical upstream `Set.IsAddSyndeticSet`,
   `Set.IsAddPiecewiseSyndeticSet`, `Set.IsAddThickSet`, `Set.IsAddCentralSet`, `Set.IsIPSet`, and
   `Set.IsIPStar`, together with semigroup `Δ`-sets (`IsSemigroupDeltaSet`) and dual families
   `IsCentralStar`, `IsPSStar`, `IsSyndeticStar`, and `IsSemigroupDeltaStar`.
4. **Stone-Čech ultrafilter characterizations**: closure membership (`mem_closure_pure_image_iff`),
   all eight `βS` characterizations of piecewise syndetic, `IP`, syndetic, central, `central*`,
   thick, `IP*`, and `PS*` sets, and `PS*`/`central*` largeness of `{z : GaussianInt | z ≠ 0}`.

## Source correspondence

- `main.tex` (`arXiv:2010.10305v1`):
  - Definition 1.1 (`main.tex:71-78`): `IsImagePartitionRegularOn`,
    `isImagePartitionRegularOn_iff_finite_cover`, `IsImagePartitionRegularGaussian`,
    `isImagePartitionRegularGaussian_iff_finite_cover`
  - Definition 2.1 (`main.tex:169-188`) and remarks (`main.tex:190-199`): `Set.IsAddSyndeticSet`,
    `Set.IsAddPiecewiseSyndeticSet`, `Set.IsIPSet`, `IsSemigroupDeltaSet`,
    `isSemigroupDeltaSet_iff_sub_mem`, `isSemigroupDeltaSet_of_isIPSet`
  - Definition 2.2 (`main.tex:200-214`): `IsCentralStar`, `IsPSStar`, `Set.IsIPStar`,
    `IsSyndeticStar`, `IsSemigroupDeltaStar`, `isSyndeticStar_iff_isAddThickSet`
  - Lemma 2.3 (, `main.tex:220-244`):
    `isAddPiecewiseSyndeticSet_iff_closure_inter_minimalIdeal_nonempty` (a),
    `isIPSet_iff_exists_idempotent_mem_closure` (b),
    `isAddSyndeticSet_iff_forall_isLeftIdeal_closure_inter_nonempty` (c),
    `isAddCentralSet_iff_exists_minimalIdempotent_mem_closure` (d),
    `isCentralStar_iff_forall_minimalIdempotent_mem_closure` (e),
    `isAddThickSet_iff_exists_isLeftIdeal_subset_closure` (f),
    `isIPStar_iff_forall_idempotent_mem_closure` (g),
    `isPSStar_iff_minimalIdeal_subset_closure` (h)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2010_10305

open Filter Set Topology Matrix
open scoped PaperLib.UltrafilterSemigroup

/-! ### 1. Gaussian Rationals, Matrix Evaluation, and Gaussian Primes -/

/-- Infinitely many rational primes `p ≥ N` satisfy `p % 4 = 3`, remaining prime in
`GaussianInt`. -/
theorem exists_prime_mod_four_eq_three (N : ℕ) :
    ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧ p % 4 = 3 := by
  have hex : ∀ m : ℕ, m % 4 = 3 → ∃ p : ℕ, Nat.Prime p ∧ p ∣ m ∧ p % 4 = 3 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      by_cases hp : Nat.Prime m
      · exact ⟨m, hp, dvd_rfl, hm⟩
      · obtain ⟨q, hqm, hq⟩ := Nat.exists_dvd_of_not_prime (by omega) hp
        have hq_lt : q < m := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hqm) hq.2
        rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
        · have : 2 ∣ m := dvd_trans (Nat.dvd_of_mod_eq_zero h0) hqm
          omega
        · rcases (by omega : q % 4 = 1 ∨ q % 4 = 3) with h41 | h43
          · let r := m / q
            have hr_eq : q * r = m := Nat.mul_div_cancel' hqm
            have hr_lt : r < m := Nat.div_lt_self (by omega) (by have := hq.1; omega)
            have hr_mod4 : r % 4 = 3 := by
              have hmul : (q * r) % 4 = 3 := hr_eq ▸ hm
              rwa [Nat.mul_mod, h41, one_mul, Nat.mod_mod] at hmul
            obtain ⟨p, hp_prime, hpr, hp3⟩ := ih r hr_lt hr_mod4
            exact ⟨p, hp_prime, dvd_trans hpr ⟨q, by linarith⟩, hp3⟩
          · obtain ⟨p, hp_prime, hpq, hp3⟩ := ih q hq_lt h43
            exact ⟨p, hp_prime, dvd_trans hpq hqm, hp3⟩
  let P : ℕ := 4 * (N + 1).factorial - 1
  have hfac_pos : 1 ≤ (N + 1).factorial := Nat.factorial_pos _
  obtain ⟨p, hp_prime, hpP, hp3⟩ := hex P (by dsimp [P]; omega)
  refine ⟨p, ?_, hp_prime, hp3⟩
  by_contra hlt
  push Not at hlt
  have hpdvd_4fac : p ∣ 4 * (N + 1).factorial :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial hp_prime.pos (by omega)) 4
  have hP1 : P + 1 = 4 * (N + 1).factorial := by dsimp [P]; omega
  have hpdvd1 : p ∣ 1 := by
    have hsub : p ∣ (P + 1) - P := Nat.dvd_sub (hP1 ▸ hpdvd_4fac) hpP
    simpa [show P + 1 - P = 1 by omega] using hsub
  exact hp_prime.ne_one (Nat.eq_one_of_dvd_one hpdvd1)

/-- For every nonzero Gaussian integer `r`, `GaussianInt ⧸ Ideal.span {r}` is finite. -/
theorem finite_quotient_span_singleton (r : GaussianInt) (hr : r ≠ 0) :
    Finite (GaussianInt ⧸ Ideal.span {r}) := by
  let B : ℤ := r.norm
  let _ : Finite (Set.Icc (-B) B) := (Set.finite_Icc (-B) B).to_subtype
  refine Finite.of_surjective
    (fun x : Set.Icc (-B) B × Set.Icc (-B) B ↦
      Ideal.Quotient.mk (Ideal.span {r}) ⟨(x.1 : ℤ), (x.2 : ℤ)⟩) fun q ↦ ?_
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hlt : (z % r).norm < B := GaussianInt.norm_mod_lt z hr
  have h1 : (z % r).re * (z % r).re + (z % r).im * (z % r).im < B := by
    simpa [Zsqrtd.norm] using hlt
  refine ⟨(⟨(z % r).re, Set.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩⟩,
    ⟨(z % r).im, Set.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩⟩), ?_⟩
  dsimp only
  rw [show (⟨(z % r).re, (z % r).im⟩ : GaussianInt) = z % r by ext <;> rfl,
    Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact ⟨-(z / r), by rw [GaussianInt.mod_def]; ring⟩

/-- Evaluation of a matrix `A` over `FractionRing GaussianInt` on `z : Fin v → GaussianInt`. -/
def mulVecGaussian {u v : ℕ} (A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt))
    (z : Fin v → GaussianInt) : Fin u → FractionRing GaussianInt :=
  A.mulVec (fun j ↦ algebraMap GaussianInt (FractionRing GaussianInt) (z j))

/-- Definitional formula for `mulVecGaussian`. -/
theorem mulVecGaussian_def {u v : ℕ} (A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt))
    (z : Fin v → GaussianInt) :
    mulVecGaussian A z =
      A.mulVec (fun j ↦ algebraMap GaussianInt (FractionRing GaussianInt) (z j)) := by rfl

/-- Coordinate formula for `mulVecGaussian`. -/
@[simp, grind =] theorem mulVecGaussian_apply {u v : ℕ}
    (A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)) (z : Fin v → GaussianInt) (i : Fin u) :
    mulVecGaussian A z i =
      ∑ j : Fin v, A i j * algebraMap GaussianInt (FractionRing GaussianInt) (z j) := by rfl

/-- Evaluating `mulVecGaussian A` on `0` yields `0`. -/
@[simp] theorem mulVecGaussian_zero {u v : ℕ}
    (A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)) :
    mulVecGaussian A 0 = 0 := by ext i; simp

/-- Additive linearity of `mulVecGaussian`. -/
@[simp] theorem mulVecGaussian_add {u v : ℕ}
    (A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)) (z w : Fin v → GaussianInt) :
    mulVecGaussian A (z + w) = mulVecGaussian A z + mulVecGaussian A w := by
  ext i; simp [mul_add, Finset.sum_add_distrib]

/-- Subtractive linearity of `mulVecGaussian`. -/
@[simp] theorem mulVecGaussian_sub {u v : ℕ}
    (A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)) (z w : Fin v → GaussianInt) :
    mulVecGaussian A (z - w) = mulVecGaussian A z - mulVecGaussian A w := by
  ext i; simp [mul_sub, Finset.sum_sub_distrib]

/-- Negation linearity of `mulVecGaussian`. -/
@[simp] theorem mulVecGaussian_neg {u v : ℕ}
    (A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)) (z : Fin v → GaussianInt) :
    mulVecGaussian A (-z) = -mulVecGaussian A z := by ext i; simp [Finset.sum_neg_distrib]

/-- Scalar-multiplication linearity of `mulVecGaussian` over `GaussianInt`. -/
@[simp] theorem mulVecGaussian_smul {u v : ℕ}
    (A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)) (c : GaussianInt)
    (z : Fin v → GaussianInt) :
    mulVecGaussian A (fun j ↦ c * z j) =
      fun i ↦ algebraMap GaussianInt (FractionRing GaussianInt) c * mulVecGaussian A z i := by
  ext i; simp only [mulVecGaussian_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul]; ring

/-- Clearing denominators of a finite matrix `A` over `FractionRing GaussianInt` using a single
positive natural number `0 < d`. -/
theorem exists_pos_nat_smul_entries_gaussianInt {u v : ℕ}
    (A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)) :
    ∃ (d : ℕ) (B : Matrix (Fin u) (Fin v) GaussianInt), 0 < d ∧
      ∀ i j, (d : FractionRing GaussianInt) * A i j =
        algebraMap GaussianInt (FractionRing GaussianInt) (B i j) := by
  classical
  have hentry : ∀ p : Fin u × Fin v, ∃ (d : ℕ) (b : GaussianInt), 0 < d ∧
      (d : FractionRing GaussianInt) * A p.1 p.2 =
        algebraMap GaussianInt (FractionRing GaussianInt) b := fun p ↦ by
    obtain ⟨num, den, hden_mem, hden_eq⟩ :=
      IsFractionRing.div_surjective (A := GaussianInt) (A p.1 p.2)
    have hnorm_pos : 0 < den.norm := GaussianInt.norm_pos.mpr (nonZeroDivisors.ne_zero hden_mem)
    let d : ℕ := den.norm.natAbs
    have hd_cast : (d : GaussianInt) = den * star den := by
      have hmul : den * star den = (den.norm : GaussianInt) := by
        ext <;> simp [Zsqrtd.norm]; ring
      rw [hmul, GaussianInt.natCast_natAbs_norm]
    refine ⟨d, num * star den, Int.natAbs_pos.mpr hnorm_pos.ne', ?_⟩
    have hdenC : algebraMap GaussianInt (FractionRing GaussianInt) den ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hden_mem
    rw [show (d : FractionRing GaussianInt) =
        algebraMap GaussianInt (FractionRing GaussianInt) (d : GaussianInt) by simp,
      hd_cast, map_mul, map_mul, ← hden_eq]
    field_simp [hdenC]
  choose d b hd_pos hb using hentry
  let D : ℕ := ∏ p : Fin u × Fin v, d p
  have hdvd : ∀ p : Fin u × Fin v, d p ∣ D :=
    fun p ↦ Finset.dvd_prod_of_mem d (Finset.mem_univ p)
  refine ⟨D, Matrix.of (fun i j ↦ ((D / d (i, j) : ℕ) : GaussianInt) * b (i, j)),
    Finset.prod_pos fun p _ ↦ hd_pos p, fun i j ↦ ?_⟩
  have hDc : (D : FractionRing GaussianInt) =
      ((D / d (i, j) : ℕ) : FractionRing GaussianInt) * (d (i, j) : FractionRing GaussianInt) := by
    exact_mod_cast (Nat.div_mul_cancel (hdvd (i, j))).symm
  rw [hDc, mul_assoc, hb (i, j)]
  simp only [Matrix.of_apply, map_mul, map_natCast]

/-! ### 2. Image Partition Regularity (`IPR/T` and over `ℚ[i]`) -/

/-- Image partition regularity of `M : Matrix (Fin r) (Fin s) ℕ` on an additive commutative monoid
`T` (`IPR/T`). -/
def IsImagePartitionRegularOn (T : Type*) [AddCommMonoid T] {r s : ℕ}
    (M : Matrix (Fin r) (Fin s) ℕ) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ c : T → Fin k,
    ∃ (j : Fin k) (u : Fin s → T), (∀ b : Fin s, u b ≠ 0) ∧
      ∀ a : Fin r, c (∑ b : Fin s, M a b • u b) = j
/-- Definitional unfolding of `IsImagePartitionRegularOn`. -/
theorem isImagePartitionRegularOn_def (T : Type*) [AddCommMonoid T] {r s : ℕ}
    (M : Matrix (Fin r) (Fin s) ℕ) :
    IsImagePartitionRegularOn T M =
      (∀ (k : ℕ), 0 < k → ∀ c : T → Fin k,
        ∃ (j : Fin k) (u : Fin s → T), (∀ b : Fin s, u b ≠ 0) ∧
          ∀ a : Fin r, c (∑ b : Fin s, M a b • u b) = j) := by rfl
/-- Unfolding equivalence for `IsImagePartitionRegularOn`. -/
@[simp, grind =] theorem isImagePartitionRegularOn_iff {T : Type*} [AddCommMonoid T] {r s : ℕ}
    {M : Matrix (Fin r) (Fin s) ℕ} :
    IsImagePartitionRegularOn T M ↔
      ∀ (k : ℕ), 0 < k → ∀ c : T → Fin k,
        ∃ (j : Fin k) (u : Fin s → T), (∀ b : Fin s, u b ≠ 0) ∧
          ∀ a : Fin r, c (∑ b : Fin s, M a b • u b) = j := Iff.rfl

/-- Finite-cover characterization of `IsImagePartitionRegularOn`. -/
theorem isImagePartitionRegularOn_iff_finite_cover {T : Type*} [AddCommMonoid T] {r s : ℕ}
    {M : Matrix (Fin r) (Fin s) ℕ} :
    IsImagePartitionRegularOn T M ↔
      ∀ (k : ℕ), 0 < k → ∀ D : Fin k → Set T, (⋃ j : Fin k, D j) = Set.univ →
        ∃ (j : Fin k) (u : Fin s → T), (∀ b : Fin s, u b ≠ 0) ∧
          ∀ a : Fin r, (∑ b : Fin s, M a b • u b) ∈ D j := by
  classical
  refine ⟨fun hM k hk D hcov ↦ ?_, fun hM k hk c ↦
    hM k hk (fun j ↦ {t : T | c t = j})
      (Set.eq_univ_iff_forall.mpr fun t ↦ Set.mem_iUnion.mpr ⟨c t, rfl⟩)⟩
  choose c hc using fun t : T ↦ Set.mem_iUnion.mp (hcov ▸ Set.mem_univ t)
  obtain ⟨j, u, hu_ne, hu_col⟩ := hM k hk c
  exact ⟨j, u, hu_ne, fun a ↦ hu_col a ▸ hc _⟩

/-- Arbitrary nonempty finite-palette characterization of `IsImagePartitionRegularOn`. -/
theorem isImagePartitionRegularOn_iff_forall_finite {T : Type*} [AddCommMonoid T] {r s : ℕ}
    {M : Matrix (Fin r) (Fin s) ℕ} :
    IsImagePartitionRegularOn T M ↔
      ∀ (κ : Type*) [Finite κ] [Nonempty κ] (c : T → κ),
        ∃ (j : κ) (u : Fin s → T), (∀ b : Fin s, u b ≠ 0) ∧
          ∀ a : Fin r, c (∑ b : Fin s, M a b • u b) = j := by
  refine ⟨fun hM κ _ _ c ↦ ?_, fun hM k hk c ↦ ?_⟩
  · obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
    have hk : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
      subst hk0; exact Fin.elim0 (e (Classical.arbitrary κ))
    obtain ⟨j, u, hu_ne, hu_col⟩ := hM k hk (fun t ↦ e (c t))
    exact ⟨e.symm j, u, hu_ne, fun a ↦ e.injective (by simpa using hu_col a)⟩
  · have _ : Nonempty (ULift (Fin k)) := ⟨ULift.up ⟨0, hk⟩⟩
    obtain ⟨⟨j⟩, u, hu_ne, hu_col⟩ := hM (ULift (Fin k)) (fun t ↦ ULift.up (c t))
    exact ⟨j, u, hu_ne, fun a ↦ ULift.up.inj (hu_col a)⟩

/-- Image partition regularity over `ℚ[i]` (on `ℤ[i] \ {0}`) for matrices with entries in
`FractionRing GaussianInt`. -/
def IsImagePartitionRegularGaussian {u v : ℕ}
    (A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ c : GaussianInt → Fin k,
    ∃ (j : Fin k) (z : Fin v → GaussianInt) (y : Fin u → GaussianInt),
      (∀ b : Fin v, z b ≠ 0) ∧
      (∀ a : Fin u, y a ≠ 0 ∧ c (y a) = j ∧
        mulVecGaussian A z a = algebraMap GaussianInt (FractionRing GaussianInt) (y a))
/-- Definitional unfolding of `IsImagePartitionRegularGaussian`. -/
theorem isImagePartitionRegularGaussian_def {u v : ℕ}
    (A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)) :
    IsImagePartitionRegularGaussian A =
      (∀ (k : ℕ), 0 < k → ∀ c : GaussianInt → Fin k,
        ∃ (j : Fin k) (z : Fin v → GaussianInt) (y : Fin u → GaussianInt),
          (∀ b : Fin v, z b ≠ 0) ∧
          (∀ a : Fin u, y a ≠ 0 ∧ c (y a) = j ∧
            mulVecGaussian A z a = algebraMap GaussianInt (FractionRing GaussianInt) (y a))) := by
  rfl
/-- Unfolding equivalence for `IsImagePartitionRegularGaussian`. -/
@[simp, grind =] theorem isImagePartitionRegularGaussian_iff {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)} :
    IsImagePartitionRegularGaussian A ↔
      ∀ (k : ℕ), 0 < k → ∀ c : GaussianInt → Fin k,
        ∃ (j : Fin k) (z : Fin v → GaussianInt) (y : Fin u → GaussianInt),
          (∀ b : Fin v, z b ≠ 0) ∧
          (∀ a : Fin u, y a ≠ 0 ∧ c (y a) = j ∧
            mulVecGaussian A z a = algebraMap GaussianInt (FractionRing GaussianInt) (y a)) :=
  Iff.rfl

/-- Finite-cover characterization of `IsImagePartitionRegularGaussian` on `ℤ[i] \ {0}`. -/
theorem isImagePartitionRegularGaussian_iff_finite_cover {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)} :
    IsImagePartitionRegularGaussian A ↔
      ∀ (k : ℕ), 0 < k → ∀ D : Fin k → Set GaussianInt,
        {z : GaussianInt | z ≠ 0} ⊆ ⋃ j : Fin k, D j →
          ∃ (j : Fin k) (z : Fin v → GaussianInt) (y : Fin u → GaussianInt),
            (∀ b : Fin v, z b ≠ 0) ∧
            ∀ a : Fin u, y a ≠ 0 ∧ y a ∈ D j ∧
              mulVecGaussian A z a =
                algebraMap GaussianInt (FractionRing GaussianInt) (y a) := by
  classical
  refine ⟨fun hA k hk D hcov ↦ ?_, fun hA k hk c ↦
    hA k hk (fun j ↦ {w : GaussianInt | c w = j})
      (fun w _ ↦ Set.mem_iUnion.mpr ⟨c w, rfl⟩)⟩
  have hmem : ∀ w : GaussianInt, ∃ j : Fin k, w ≠ 0 → w ∈ D j := fun w ↦
    if hw : w = 0 then ⟨⟨0, hk⟩, fun hne ↦ absurd hw hne⟩
    else let ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov hw); ⟨j, fun _ ↦ hj⟩
  choose c hc using hmem
  obtain ⟨j, z, y, hz, hy⟩ := hA k hk c
  exact ⟨j, z, y, hz, fun a ↦ ⟨(hy a).1, (hy a).2.1 ▸ hc (y a) (hy a).1, (hy a).2.2⟩⟩

/-- Arbitrary finite-palette characterization of `IsImagePartitionRegularGaussian`. -/
theorem isImagePartitionRegularGaussian_iff_forall_finite {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)} :
    IsImagePartitionRegularGaussian A ↔
      ∀ (κ : Type*) [Finite κ] [Nonempty κ] (c : GaussianInt → κ),
        ∃ (j : κ) (z : Fin v → GaussianInt) (y : Fin u → GaussianInt),
          (∀ b : Fin v, z b ≠ 0) ∧
          (∀ a : Fin u, y a ≠ 0 ∧ c (y a) = j ∧
            mulVecGaussian A z a = algebraMap GaussianInt (FractionRing GaussianInt) (y a)) := by
  refine ⟨fun hA κ _ _ c ↦ ?_, fun hA k hk c ↦ ?_⟩
  · obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
    have hk : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
      subst hk0; exact Fin.elim0 (e (Classical.arbitrary κ))
    obtain ⟨j, z, y, hz, hy⟩ := hA k hk (fun t ↦ e (c t))
    exact ⟨e.symm j, z, y, hz, fun a ↦
      ⟨(hy a).1, e.injective (by simpa using (hy a).2.1), (hy a).2.2⟩⟩
  · have _ : Nonempty (ULift (Fin k)) := ⟨ULift.up ⟨0, hk⟩⟩
    obtain ⟨⟨j⟩, z, y, hz, hy⟩ := hA (ULift (Fin k)) (fun t ↦ ULift.up (c t))
    exact ⟨j, z, y, hz, fun a ↦ ⟨(hy a).1, ULift.up.inj (hy a).2.1, (hy a).2.2⟩⟩

/-- Positive-integer scaling preserves `IsImagePartitionRegularGaussian`. -/
theorem IsImagePartitionRegularGaussian.smul_pos {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)}
    (hA : IsImagePartitionRegularGaussian A) {d : ℕ} (hd : 0 < d) :
    IsImagePartitionRegularGaussian ((d : FractionRing GaussianInt) • A) := by
  intro k hk c
  obtain ⟨j, z, y, hz, hy⟩ := hA k hk (fun w ↦ c ((d : GaussianInt) * w))
  refine ⟨j, z, fun a ↦ (d : GaussianInt) * y a, hz, fun a ↦ ?_⟩
  refine ⟨mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (hy a).1, (hy a).2.1, ?_⟩
  have hmul : mulVecGaussian ((d : FractionRing GaussianInt) • A) z a =
      (d : FractionRing GaussianInt) * mulVecGaussian A z a := by
    simp only [mulVecGaussian_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hmul, (hy a).2.2, map_mul, map_natCast]

/-- Every image partition regular matrix over `ℚ[i]` has no zero row. -/
theorem IsImagePartitionRegularGaussian.no_zero_row {u v : ℕ}
    {A : Matrix (Fin u) (Fin v) (FractionRing GaussianInt)}
    (hA : IsImagePartitionRegularGaussian A) (i : Fin u) : ∃ j : Fin v, A i j ≠ 0 := by
  by_contra hzero; push Not at hzero
  obtain ⟨_, z, y, _, hy⟩ := hA 1 Nat.one_pos (fun _ ↦ 0)
  have heq : mulVecGaussian A z i = 0 := by simp [mulVecGaussian_apply, hzero]
  have hyi := (hy i).2.2
  rw [heq, eq_comm, ← map_zero (algebraMap GaussianInt (FractionRing GaussianInt))] at hyi
  exact (hy i).1 (IsFractionRing.injective GaussianInt (FractionRing GaussianInt) hyi)

/-- Positive witness: the `1 × 1` identity matrix is image partition regular over `ℚ[i]`. -/
theorem isImagePartitionRegularGaussian_one_by_one :
    IsImagePartitionRegularGaussian
      (Matrix.of fun _ _ : Fin 1 ↦ (1 : FractionRing GaussianInt)) :=
  fun _ _ c ↦ ⟨c 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ one_ne_zero, fun _ ↦
    ⟨one_ne_zero, rfl, by simp [mulVecGaussian_apply]⟩⟩

/-- Positive witness: the `3 × 2` arithmetic progression matrix is image partition regular over
`ℚ[i]` via van der Waerden's theorem (`Combinatorics.exists_mono_homothetic_copy_of_finite`). -/
theorem isImagePartitionRegularGaussian_arithProg :
    IsImagePartitionRegularGaussian (Matrix.of fun (i : Fin 3) (j : Fin 2) ↦
      if j = 0 then (1 : FractionRing GaussianInt)
      else ((i : ℕ) : FractionRing GaussianInt)) := by
  intro k hk c
  obtain ⟨a, d, j, hd_pos, hmono⟩ := Combinatorics.exists_mono_homothetic_copy_of_finite
    (M := ℕ) (F := ({1, 2, 3} : Set ℕ)) (Set.toFinite _) (fun n : ℕ ↦ c (n : GaussianInt))
  refine ⟨j, ![(↑(a + d) : GaussianInt), (d : GaussianInt)],
    fun i ↦ ((a + d * (i.1 + 1) : ℕ) : GaussianInt), fun b ↦ ?_, fun i ↦ ?_⟩
  · fin_cases b <;> exact Nat.cast_ne_zero.mpr (by omega)
  · refine ⟨Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.add_pos_right a
        (Nat.mul_pos hd_pos (Nat.succ_pos _)))), ?_, ?_⟩
    · have hi : i.1 + 1 ∈ ({1, 2, 3} : Set ℕ) := by fin_cases i <;> simp
      simpa [smul_eq_mul, mul_comm, add_assoc] using hmono (i.1 + 1) hi
    · rw [mulVecGaussian_apply, Fin.sum_univ_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_natCast,
        ↓reduceIte, one_mul]
      rw [ite_eq_right_iff.mpr (fun h10 ↦ absurd h10 (by decide))]
      push_cast; ring

/-- Negative witness: the `2 × 1` doubling matrix `[1; 2]` is not image partition regular over
`ℚ[i]` (witnessed by `2`-adic valuation parity in `GaussianInt`). -/
theorem not_isImagePartitionRegularGaussian_double :
    ¬ IsImagePartitionRegularGaussian (Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦
      if i = 0 then (1 : FractionRing GaussianInt)
      else (2 : FractionRing GaussianInt)) := by
  intro h
  let c : GaussianInt → Fin 2 := fun z ↦ ⟨GaussianInt.twoVal z % 2, by omega⟩
  obtain ⟨j, z, y, hz, hy⟩ := h 2 (by omega) c
  have hz0 : z 0 ≠ 0 := hz 0
  have hy0 : y 0 = z 0 := by
    have h0 := (hy 0).2.2
    rw [mulVecGaussian_apply, Fin.sum_univ_one] at h0
    simp only [Matrix.of_apply, ↓reduceIte, one_mul] at h0
    exact (IsFractionRing.injective GaussianInt (FractionRing GaussianInt) h0).symm
  have hy1 : y 1 = 2 * z 0 := by
    have h1 := (hy 1).2.2
    rw [mulVecGaussian_apply, Fin.sum_univ_one] at h1
    simp only [Matrix.of_apply] at h1
    rw [ite_eq_right_iff.mpr (fun h10 ↦ absurd h10 (by decide)),
      show (2 : FractionRing GaussianInt) =
        algebraMap GaussianInt (FractionRing GaussianInt) (2 : GaussianInt) by
        simp only [map_ofNat], ← map_mul] at h1
    exact (IsFractionRing.injective GaussianInt (FractionRing GaussianInt) h1).symm
  have hv_y1 : GaussianInt.twoVal (y 1) = GaussianInt.twoVal (z 0) + 1 := by
    rw [hy1]
    refine Nat.le_antisymm ?_ ?_
    · rw [Nat.le_iff_lt_or_eq]
      by_contra hnot
      have hdvd : (2 : GaussianInt) ^ (GaussianInt.twoVal (z 0) + 2) ∣ 2 * z 0 := by
        rw [GaussianInt.two_pow_dvd_iff_le_twoVal (mul_ne_zero (by decide) hz0)]; omega
      rw [pow_succ', mul_dvd_mul_iff_left (by decide : (2 : GaussianInt) ≠ 0),
        GaussianInt.two_pow_dvd_iff_le_twoVal hz0] at hdvd; omega
    · rw [← GaussianInt.two_pow_dvd_iff_le_twoVal (mul_ne_zero (by decide) hz0), pow_succ',
        mul_dvd_mul_iff_left (by decide : (2 : GaussianInt) ≠ 0),
        GaussianInt.two_pow_dvd_iff_le_twoVal hz0]
  have hcol := congrArg Fin.val ((hy 1).2.1.trans (hy 0).2.1.symm)
  dsimp only [c] at hcol
  rw [hy0, hv_y1] at hcol; omega

/-! ### 3. Semigroup Largeness Families and Dual Notions -/

section SemigroupLargeness

variable {S : Type*} [AddSemigroup S]

/-- A subset `B : Set S` of an additive semigroup `S` is a semigroup `Δ`-set if there exists a
sequence `x : ℕ → S` with `x m ∈ (x n + ·) '' B` for all `n < m`. -/
def IsSemigroupDeltaSet (B : Set S) : Prop :=
  ∃ x : ℕ → S, ∀ n m : ℕ, n < m → ∃ b ∈ B, x n + b = x m
/-- Definitional unfolding of `IsSemigroupDeltaSet`. -/
theorem isSemigroupDeltaSet_def (B : Set S) :
    IsSemigroupDeltaSet B = (∃ x : ℕ → S, ∀ n m : ℕ, n < m → ∃ b ∈ B, x n + b = x m) := by rfl
/-- Unfolding equivalence for `IsSemigroupDeltaSet`. -/
@[simp, grind =] theorem isSemigroupDeltaSet_iff {B : Set S} :
    IsSemigroupDeltaSet B ↔ ∃ x : ℕ → S, ∀ n m : ℕ, n < m → ∃ b ∈ B, x n + b = x m := Iff.rfl
/-- Upward closure of `IsSemigroupDeltaSet`. -/
theorem IsSemigroupDeltaSet.mono {A B : Set S} (hA : IsSemigroupDeltaSet A) (hAB : A ⊆ B) :
    IsSemigroupDeltaSet B :=
  let ⟨x, hx⟩ := hA; ⟨x, fun n m hnm ↦ let ⟨b, hbA, hxb⟩ := hx n m hnm; ⟨b, hAB hbA, hxb⟩⟩

/-- Difference-set characterization of `IsSemigroupDeltaSet` in an additive commutative group. -/
theorem isSemigroupDeltaSet_iff_sub_mem {G : Type*} [AddCommGroup G] {B : Set G} :
    IsSemigroupDeltaSet B ↔ ∃ x : ℕ → G, ∀ n m : ℕ, n < m → x m - x n ∈ B := by
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, fun n m hnm ↦ ?_⟩, fun ⟨x, hx⟩ ↦ ⟨x, fun n m hnm ↦ ?_⟩⟩
  · obtain ⟨b, hb, hxb⟩ := hx n m hnm; rwa [show x m - x n = b by rw [← hxb]; abel]
  · exact ⟨x m - x n, hx n m hnm, by abel⟩

/-- Every `IP`-set in a commutative additive monoid is a semigroup `Δ`-set. -/
theorem isSemigroupDeltaSet_of_isIPSet {M : Type*} [AddCommMonoid M] {B : Set M}
    (hB : B.IsIPSet) : IsSemigroupDeltaSet B := by
  obtain ⟨x, hx⟩ := hB
  refine ⟨fun n ↦ ∑ k ∈ Finset.range (n + 1), x.get k, fun n m hnm ↦ ?_⟩
  have hne : (Finset.Ico (n + 1) (m + 1)).Nonempty :=
    Finset.nonempty_Ico.mpr (Nat.add_lt_add_right hnm 1)
  refine ⟨∑ k ∈ Finset.Ico (n + 1) (m + 1), x.get k,
    hx _ ((Hindman.fs_iff_exists_finsetSum).mpr ⟨Finset.Ico (n + 1) (m + 1), hne, rfl⟩), ?_⟩
  have hsplit : Finset.range (n + 1) ∪ Finset.Ico (n + 1) (m + 1) = Finset.range (m + 1) := by
    ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (n + 1)) (Finset.Ico (n + 1) (m + 1)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
  rw [← Finset.sum_union hdisj, hsplit]

/-- A subset `B : Set S` is `central*` if it intersects every additively central set in `S`. -/
def IsCentralStar (B : Set S) : Prop := ∀ ⦃A : Set S⦄, A.IsAddCentralSet → (B ∩ A).Nonempty
/-- Definitional unfolding of `IsCentralStar`. -/
theorem isCentralStar_def (B : Set S) :
    IsCentralStar B = (∀ ⦃A : Set S⦄, A.IsAddCentralSet → (B ∩ A).Nonempty) := by rfl
/-- Unfolding equivalence for `IsCentralStar`. -/
@[simp, grind =] theorem isCentralStar_iff {B : Set S} :
    IsCentralStar B ↔ ∀ ⦃A : Set S⦄, A.IsAddCentralSet → (B ∩ A).Nonempty := Iff.rfl
/-- Upward closure of `IsCentralStar`. -/
theorem IsCentralStar.mono {A B : Set S} (hA : IsCentralStar A) (hAB : A ⊆ B) : IsCentralStar B :=
  fun _ hC ↦ (hA hC).mono (Set.inter_subset_inter_left _ hAB)

/-- A subset `B : Set S` is `PS*` if it intersects every additively piecewise syndetic set. -/
def IsPSStar (B : Set S) : Prop := ∀ ⦃A : Set S⦄, A.IsAddPiecewiseSyndeticSet → (B ∩ A).Nonempty
/-- Definitional unfolding of `IsPSStar`. -/
theorem isPSStar_def (B : Set S) :
    IsPSStar B = (∀ ⦃A : Set S⦄, A.IsAddPiecewiseSyndeticSet → (B ∩ A).Nonempty) := by rfl
/-- Unfolding equivalence for `IsPSStar`. -/
@[simp, grind =] theorem isPSStar_iff {B : Set S} :
    IsPSStar B ↔ ∀ ⦃A : Set S⦄, A.IsAddPiecewiseSyndeticSet → (B ∩ A).Nonempty := Iff.rfl
/-- Upward closure of `IsPSStar`. -/
theorem IsPSStar.mono {A B : Set S} (hA : IsPSStar A) (hAB : A ⊆ B) : IsPSStar B :=
  fun _ hC ↦ (hA hC).mono (Set.inter_subset_inter_left _ hAB)
/-- Every `PS*` set is `central*`. -/
theorem isCentralStar_of_isPSStar {B : Set S} (hB : IsPSStar B) : IsCentralStar B :=
  fun _ hA ↦ hB hA.isAddPiecewiseSyndeticSet

/-- A subset `B : Set S` is `syndetic*` if it intersects every additively syndetic set in `S`. -/
def IsSyndeticStar (B : Set S) : Prop := ∀ ⦃A : Set S⦄, A.IsAddSyndeticSet → (B ∩ A).Nonempty
/-- Definitional unfolding of `IsSyndeticStar`. -/
theorem isSyndeticStar_def (B : Set S) :
    IsSyndeticStar B = (∀ ⦃A : Set S⦄, A.IsAddSyndeticSet → (B ∩ A).Nonempty) := by rfl
/-- Unfolding equivalence for `IsSyndeticStar`. -/
@[simp, grind =] theorem isSyndeticStar_iff {B : Set S} :
    IsSyndeticStar B ↔ ∀ ⦃A : Set S⦄, A.IsAddSyndeticSet → (B ∩ A).Nonempty := Iff.rfl
/-- Upward closure of `IsSyndeticStar`. -/
theorem IsSyndeticStar.mono {A B : Set S} (hA : IsSyndeticStar A) (hAB : A ⊆ B) :
    IsSyndeticStar B := fun _ hC ↦ (hA hC).mono (Set.inter_subset_inter_left _ hAB)
/-- `syndetic*` coincides with additive thickness in every additive semigroup. -/
theorem isSyndeticStar_iff_isAddThickSet {B : Set S} : IsSyndeticStar B ↔ B.IsAddThickSet :=
  Set.isAddThickSet_iff_forall_isAddSyndeticSet_inter_nonempty.symm

/-- A subset `B : Set S` is `Δ*` if it intersects every semigroup `Δ`-set in `S`. -/
def IsSemigroupDeltaStar (B : Set S) : Prop :=
  ∀ ⦃A : Set S⦄, IsSemigroupDeltaSet A → (B ∩ A).Nonempty
/-- Definitional unfolding of `IsSemigroupDeltaStar`. -/
theorem isSemigroupDeltaStar_def (B : Set S) :
    IsSemigroupDeltaStar B = (∀ ⦃A : Set S⦄, IsSemigroupDeltaSet A → (B ∩ A).Nonempty) := by rfl
/-- Unfolding equivalence for `IsSemigroupDeltaStar`. -/
@[simp, grind =] theorem isSemigroupDeltaStar_iff {B : Set S} :
    IsSemigroupDeltaStar B ↔ ∀ ⦃A : Set S⦄, IsSemigroupDeltaSet A → (B ∩ A).Nonempty := Iff.rfl
/-- Upward closure of `IsSemigroupDeltaStar`. -/
theorem IsSemigroupDeltaStar.mono {A B : Set S} (hA : IsSemigroupDeltaStar A) (hAB : A ⊆ B) :
    IsSemigroupDeltaStar B := fun _ hC ↦ (hA hC).mono (Set.inter_subset_inter_left _ hAB)
/-- Every `Δ*` set in a commutative additive monoid is `IP*`. -/
theorem isIPStar_of_isSemigroupDeltaStar {M : Type*} [AddCommMonoid M] {B : Set M}
    (hB : IsSemigroupDeltaStar B) : B.IsIPStar :=
  fun _ hA ↦ hB (isSemigroupDeltaSet_of_isIPSet hA)

end SemigroupLargeness

/-! ### 4. Stone-Čech Ultrafilter Characterizations and Nonzero Gaussian Helpers -/

/-- A point `p : Ultrafilter S` lies in `closure (pure '' A)` iff `A ∈ p`. -/
theorem mem_closure_pure_image_iff {S : Type*} {p : Ultrafilter S} {A : Set S} :
    p ∈ closure (pure '' A) ↔ A ∈ p := by
  have hcl : IsClosed {q : Ultrafilter S | A ∈ q} := ultrafilter_isClosed_basic A
  refine ⟨fun hp ↦ (hcl.closure_subset_iff.mpr ?_) hp, fun hAp ↦ ?_⟩
  · rintro _ ⟨a, ha, rfl⟩; exact Ultrafilter.mem_pure.mpr ha
  · rw [mem_closure_iff]; intro U hU hpU
    obtain ⟨V, ⟨B, rfl⟩, hpV, hVU⟩ := ultrafilterBasis_is_basis.isOpen_iff.mp hU p hpU
    obtain ⟨a, haA, haB⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hAp hpV)
    exact ⟨pure a, hVU (Ultrafilter.mem_pure.mpr haB), ⟨a, haA, rfl⟩⟩

section StoneCechCharacterizations
variable {S : Type*} [AddSemigroup S]

private theorem exists_isMinimalLeftIdeal_subset_ultrafilter
    {I : Set (Ultrafilter S)} (hI : AddSemigroup.IsLeftIdeal (Ultrafilter S) I) :
    ∃ L ⊆ I, AddSemigroup.IsMinimalLeftIdeal (Ultrafilter S) L := by
  let e := Ultrafilter.multiplicativeHomeomorph S
  have hpre : e ⁻¹' (e.symm ⁻¹' I) = I := by
    ext p; exact Iff.of_eq (congrArg (· ∈ I) (e.symm_apply_apply p))
  have hI' : Semigroup.IsLeftIdeal (Ultrafilter (Multiplicative S)) (e.symm ⁻¹' I) :=
    Ultrafilter.isLeftIdeal_preimage_multiplicativeHomeomorph_iff.mp (hpre.symm ▸ hI)
  obtain ⟨L', hL'sub, hL'min⟩ := Semigroup.exists_isMinimalLeftIdeal_subset hI'
  refine ⟨e ⁻¹' L', fun p hp ↦ ?_,
    Ultrafilter.isMinimalLeftIdeal_preimage_multiplicativeHomeomorph_iff.mpr hL'min⟩
  have hp' : e.symm (e p) ∈ I := hL'sub hp
  rwa [e.symm_apply_apply] at hp'

/-- Closure characterization of additive piecewise syndeticity via `K(βS)`. -/
theorem isAddPiecewiseSyndeticSet_iff_closure_inter_minimalIdeal_nonempty [Nonempty S]
    {A : Set S} : A.IsAddPiecewiseSyndeticSet ↔
      (closure (pure '' A) ∩ AddSemigroup.minimalIdeal (Ultrafilter S)).Nonempty := by
  rw [Set.isAddPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal]
  exact ⟨fun ⟨p, hpK, hAp⟩ ↦ ⟨p, mem_closure_pure_image_iff.mpr hAp, hpK⟩,
    fun ⟨p, hpA, hpK⟩ ↦ ⟨p, hpK, mem_closure_pure_image_iff.mp hpA⟩⟩

/-- Ultrafilter membership characterization of `IP`-sets via idempotents. -/
theorem isIPSet_iff_exists_idempotent {A : Set S} :
    A.IsIPSet ↔ ∃ p : Ultrafilter S, p + p = p ∧ A ∈ p := by
  rw [Set.isIPSet_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨p, hp, hAp⟩ ↦ Hindman.exists_FS_of_large p hp A hAp⟩
  obtain ⟨p, hp, hFS⟩ := Hindman.exists_idempotent_ultrafilter_le_FS x
  exact ⟨p, hp, Filter.mem_of_superset hFS hx⟩
/-- Closure characterization of `IP`-sets via idempotents in `βS`. -/
theorem isIPSet_iff_exists_idempotent_mem_closure {A : Set S} :
    A.IsIPSet ↔ ∃ p : Ultrafilter S, p + p = p ∧ p ∈ closure (pure '' A) := by
  simp only [mem_closure_pure_image_iff, isIPSet_iff_exists_idempotent]

/-- Ultrafilter membership characterization of additive syndeticity via left ideals of `βS`. -/
theorem isAddSyndeticSet_iff_forall_isLeftIdeal_inter_nonempty [Nonempty S] {A : Set S} :
    A.IsAddSyndeticSet ↔ ∀ L : Set (Ultrafilter S), AddSemigroup.IsLeftIdeal (Ultrafilter S) L →
      ({p : Ultrafilter S | A ∈ p} ∩ L).Nonempty := by
  rw [Set.isAddSyndeticSet_iff_forall_isMinimalLeftIdeal_inter_nonempty]
  refine ⟨fun hA L hL ↦ ?_, fun hA L hL ↦ ?_⟩
  · obtain ⟨L₀, hL₀sub, hL₀min⟩ := exists_isMinimalLeftIdeal_subset_ultrafilter hL
    obtain ⟨p, hpL₀, hpA⟩ := hA L₀ hL₀min; exact ⟨p, hpA, hL₀sub hpL₀⟩
  · obtain ⟨p, hpA, hpL⟩ := hA L hL.isLeftIdeal; exact ⟨p, hpL, hpA⟩
/-- Closure characterization of additive syndeticity via left ideals of `βS`. -/
theorem isAddSyndeticSet_iff_forall_isLeftIdeal_closure_inter_nonempty [Nonempty S] {A : Set S} :
    A.IsAddSyndeticSet ↔ ∀ L : Set (Ultrafilter S), AddSemigroup.IsLeftIdeal (Ultrafilter S) L →
      (closure (pure '' A) ∩ L).Nonempty := by
  rw [isAddSyndeticSet_iff_forall_isLeftIdeal_inter_nonempty,
    show closure (pure '' A) = {p : Ultrafilter S | A ∈ p} by ext; exact mem_closure_pure_image_iff]

/-- Ultrafilter membership characterization of additive central sets via minimal idempotents. -/
theorem isAddCentralSet_iff_exists_minimalIdempotent {A : Set S} :
    A.IsAddCentralSet ↔ ∃ p : Ultrafilter S, AddSemigroup.IsMinimalIdempotentElem p ∧ A ∈ p := by
  rw [Set.isAddCentralSet_def]
/-- Closure characterization of additive central sets via minimal idempotents in `βS`. -/
theorem isAddCentralSet_iff_exists_minimalIdempotent_mem_closure {A : Set S} :
    A.IsAddCentralSet ↔
      ∃ p : Ultrafilter S, AddSemigroup.IsMinimalIdempotentElem p ∧ p ∈ closure (pure '' A) := by
  simp only [mem_closure_pure_image_iff, isAddCentralSet_iff_exists_minimalIdempotent]

/-- Ultrafilter membership characterization of `central*` sets via minimal idempotents. -/
theorem isCentralStar_iff_forall_minimalIdempotent {A : Set S} :
    IsCentralStar A ↔ ∀ p : Ultrafilter S, AddSemigroup.IsMinimalIdempotentElem p → A ∈ p := by
  refine ⟨fun hA p hp ↦ ?_, fun hA B hB ↦ ?_⟩
  · by_contra hnot
    obtain ⟨x, hxA, hxAc⟩ := hA (isAddCentralSet_iff_exists_minimalIdempotent.mpr
      ⟨p, hp, Ultrafilter.compl_mem_iff_notMem.mpr hnot⟩)
    exact hxAc hxA
  · obtain ⟨p, hp, hBp⟩ := isAddCentralSet_iff_exists_minimalIdempotent.mp hB
    exact Ultrafilter.nonempty_of_mem (Filter.inter_mem (hA p hp) hBp)
/-- Closure characterization of `central*` sets via minimal idempotents in `βS`. -/
theorem isCentralStar_iff_forall_minimalIdempotent_mem_closure {A : Set S} :
    IsCentralStar A ↔
      ∀ p : Ultrafilter S, AddSemigroup.IsMinimalIdempotentElem p → p ∈ closure (pure '' A) := by
  simp only [mem_closure_pure_image_iff, isCentralStar_iff_forall_minimalIdempotent]

/-- Ultrafilter membership characterization of additive thickness via left ideals of `βS`. -/
theorem isAddThickSet_iff_exists_isLeftIdeal_subset [Nonempty S] {A : Set S} :
    A.IsAddThickSet ↔ ∃ L : Set (Ultrafilter S),
      AddSemigroup.IsLeftIdeal (Ultrafilter S) L ∧ L ⊆ {p : Ultrafilter S | A ∈ p} := by
  rw [Set.isAddThickSet_iff_exists_isMinimalLeftIdeal_subset]
  refine ⟨fun ⟨L, hL, hLA⟩ ↦ ⟨L, hL.isLeftIdeal, hLA⟩, fun ⟨I, hI, hIA⟩ ↦ ?_⟩
  obtain ⟨L, hLI, hLmin⟩ := exists_isMinimalLeftIdeal_subset_ultrafilter hI
  exact ⟨L, hLmin, hLI.trans hIA⟩
/-- Closure characterization of additive thickness via left ideals of `βS`. -/
theorem isAddThickSet_iff_exists_isLeftIdeal_subset_closure [Nonempty S] {A : Set S} :
    A.IsAddThickSet ↔ ∃ L : Set (Ultrafilter S),
      AddSemigroup.IsLeftIdeal (Ultrafilter S) L ∧ L ⊆ closure (pure '' A) := by
  rw [isAddThickSet_iff_exists_isLeftIdeal_subset,
    show closure (pure '' A) = {p : Ultrafilter S | A ∈ p} by ext; exact mem_closure_pure_image_iff]

/-- Ultrafilter membership characterization of `IP*` sets via idempotents of `βS`. -/
theorem isIPStar_iff_forall_idempotent {A : Set S} :
    A.IsIPStar ↔ ∀ p : Ultrafilter S, p + p = p → A ∈ p := by
  refine ⟨fun hA p hp ↦ ?_, fun hA B hB ↦ ?_⟩
  · by_contra hnot
    obtain ⟨x, hxA, hxAc⟩ := hA (isIPSet_iff_exists_idempotent.mpr
      ⟨p, hp, Ultrafilter.compl_mem_iff_notMem.mpr hnot⟩)
    exact hxAc hxA
  · obtain ⟨p, hp, hBp⟩ := isIPSet_iff_exists_idempotent.mp hB
    exact Ultrafilter.nonempty_of_mem (Filter.inter_mem (hA p hp) hBp)
/-- Closure characterization of `IP*` sets via idempotents of `βS`. -/
theorem isIPStar_iff_forall_idempotent_mem_closure {A : Set S} :
    A.IsIPStar ↔ ∀ p : Ultrafilter S, p + p = p → p ∈ closure (pure '' A) := by
  simp only [mem_closure_pure_image_iff, isIPStar_iff_forall_idempotent]

/-- Ultrafilter membership characterization of `PS*` sets via `K(βS)`. -/
theorem isPSStar_iff_forall_mem_minimalIdeal [Nonempty S] {A : Set S} :
    IsPSStar A ↔ ∀ p ∈ AddSemigroup.minimalIdeal (Ultrafilter S), A ∈ p := by
  refine ⟨fun hA p hp ↦ ?_, fun hA B hB ↦ ?_⟩
  · by_contra hnot
    obtain ⟨x, hxA, hxAc⟩ := hA (Set.isAddPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal.mpr
      ⟨p, hp, Ultrafilter.compl_mem_iff_notMem.mpr hnot⟩)
    exact hxAc hxA
  · obtain ⟨p, hp, hBp⟩ := Set.isAddPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal.mp hB
    exact Ultrafilter.nonempty_of_mem (Filter.inter_mem (hA p hp) hBp)
/-- Closure characterization of `PS*` sets via containment of `K(βS)`. -/
theorem isPSStar_iff_minimalIdeal_subset_closure [Nonempty S] {A : Set S} :
    IsPSStar A ↔ AddSemigroup.minimalIdeal (Ultrafilter S) ⊆ closure (pure '' A) := by
  rw [isPSStar_iff_forall_mem_minimalIdeal]
  exact ⟨fun h p hp ↦ mem_closure_pure_image_iff.mpr (h p hp),
    fun h p hp ↦ mem_closure_pure_image_iff.mp (h hp)⟩

end StoneCechCharacterizations

/-- For any `p ∈ AddSemigroup.minimalIdeal (Ultrafilter GaussianInt)`, `{0}ᶜ ∈ p`. -/
theorem compl_singleton_zero_mem_of_mem_minimalIdeal {p : Ultrafilter GaussianInt}
    (hp : p ∈ AddSemigroup.minimalIdeal (Ultrafilter GaussianInt)) :
    ({0}ᶜ : Set GaussianInt) ∈ p := by
  let _ : Infinite GaussianInt :=
    Infinite.of_injective (fun n : ℤ ↦ (n : GaussianInt)) Int.cast_injective
  have hrem := Ultrafilter.addMinimalIdeal_subset_remainderSet_of_isCancelAdd hp
  have hne : p ≠ pure 0 := Ultrafilter.mem_remainderSet_iff.mp hrem 0
  rcases Ultrafilter.mem_or_compl_mem p {0} with h0 | h0c
  · exact False.elim (hne (Ultrafilter.eq_of_le (Filter.le_pure_iff.mpr h0)))
  · exact h0c

/-- `{z : GaussianInt | z ≠ 0}` is `PS*` in `GaussianInt`. -/
theorem compl_singleton_zero_isPSStar : IsPSStar {z : GaussianInt | z ≠ 0} :=
  isPSStar_iff_forall_mem_minimalIdeal.mpr fun _ hp ↦
    compl_singleton_zero_mem_of_mem_minimalIdeal hp

/-- `{z : GaussianInt | z ≠ 0}` is `central*` in `GaussianInt`. -/
theorem compl_singleton_zero_isCentralStar : IsCentralStar {z : GaussianInt | z ≠ 0} :=
  isCentralStar_of_isPSStar compl_singleton_zero_isPSStar

end Papers.arxiv_2010_10305
