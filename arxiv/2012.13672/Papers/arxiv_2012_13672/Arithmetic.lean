module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor J. W. Guo, Ji-Cai Liu, Michael J.
   Schlosser, "An extension of a supercongruence of Long and Ramakrishna", arXiv:2012.13672,
   https://arxiv.org/abs/2012.13672v1, DOI: https://doi.org/10.1090/proc/16179. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumberTheory.Padics.MoritaPochhammer
public import PaperLib.NumberTheory.Supercongruence.CyclotomicExtension
public import PaperLib.NumberTheory.Supercongruence.CyclotomicPochhammer

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shared Pochhammer, Local-Ring, and $p$-Adic Arithmetic Helpers (`arXiv:2012.13672v1`)

Shared internal arithmetic infrastructure for the formalization of Victor J. W. Guo, Ji-Cai Liu,
and Michael J. Schlosser, *An extension of a supercongruence of Long and Ramakrishna*
(`arXiv:2012.13672v1`):

1. Rising Pochhammer identities over commutative rings and fields
   (`ascPochhammer_eval_eq_prod_range`, `map_ascPochhammer_eval`, `ascPochhammer_eval_one_eq_fac`,
   `ascPochhammer_eval_add_split`, `ascPochhammer_eval_neg_sub_eq`,
   `ascPochhammer_eval_one_add_div_field`).
2. Unit division `udiv` and divisibility congruences in commutative rings (`udiv_mul_cancel`,
   `map_udiv`, `dvd_udiv`, `dvd_sub_udiv`, `dvd_sub_mul`, `dvd_ascPochhammer_sub`).
3. $p$-local rational subring $\mathbb{Z}_{(p)}$ membership, unit, factorial, and `Rat.QModEq`
   helpers (`int_div_nat_mem_pLocalSubring`, `int_div_nat_isUnit_pLocalSubring`,
   `factorial_isUnit_pLocalSubring`, `qModEq_div_of_isUnit`, `norm_sub_le_of_qModEq`).
4. Divisibility-by-$3$ and Morita $p$-adic Gamma congruence helpers (`not_dvd_den_div_three`,
   `not_dvd_padicInt_liftRat_add_nat`, `dvd_moritaGamma_sub_of_div_three`).

## Main declarations

- `Papers.arxiv_2012_13672.ascPochhammer_eval_eq_prod_range`,
  `Papers.arxiv_2012_13672.udiv`, `Papers.arxiv_2012_13672.qModEq_div_of_isUnit`,
  `Papers.arxiv_2012_13672.norm_sub_le_of_qModEq`
- `Papers.arxiv_2012_13672.not_dvd_den_div_three`,
  `Papers.arxiv_2012_13672.not_dvd_padicInt_liftRat_add_nat`,
  `Papers.arxiv_2012_13672.dvd_moritaGamma_sub_of_div_three`

## Source correspondence

- `main.tex` (`arXiv:2012.13672v1`, Sections 1–4): shared
  $p$-local, rising Pochhammer, and Morita $p$-adic Gamma congruence plumbing.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_13672

open Finset Polynomial
open scoped Nat

/-! ### 1. Rising Pochhammer Identities and Ring Divisibility -/

/-- Rising Pochhammer evaluation as a finite product over `Finset.range k`. -/
lemma ascPochhammer_eval_eq_prod_range {A : Type*} [CommRing A] (k : ℕ) (a : A) :
    (ascPochhammer A k).eval a = ∏ j ∈ Finset.range k, (a + (j : A)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

/-- Ring homomorphism compatibility for rising Pochhammer evaluation. -/
lemma map_ascPochhammer_eval {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (k : ℕ) (a : A) :
    f ((ascPochhammer A k).eval a) = (ascPochhammer B k).eval (f a) := by
  rw [← Polynomial.eval_map_apply, ascPochhammer_map]

/-- Evaluation of `(ascPochhammer A k).eval 1` as `k !`. -/
lemma ascPochhammer_eval_one_eq_fac {A : Type*} [CommRing A] (k : ℕ) :
    (ascPochhammer A k).eval 1 = (k.factorial : A) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]; push_cast; ring

/-- Additive splitting of `(ascPochhammer A (m + k)).eval a`. -/
lemma ascPochhammer_eval_add_split {A : Type*} [CommRing A] (a : A) (m k : ℕ) :
    (ascPochhammer A (m + k)).eval a =
      (ascPochhammer A m).eval a * (ascPochhammer A k).eval (a + (m : A)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih, Nat.cast_add]
    ring

/-- Reflection identity
`(ascPochhammer A n).eval (-n - u) = (-1)^n * (ascPochhammer A n).eval (1 + u)`. -/
lemma ascPochhammer_eval_neg_sub_eq {A : Type*} [CommRing A] (n : ℕ) (u : A) :
    (ascPochhammer A n).eval (-(n : A) - u) = (-1 : A) ^ n * (ascPochhammer A n).eval (1 + u) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    have hsplit : (ascPochhammer A (n + 1)).eval (-((n + 1 : ℕ) : A) - u) =
        (-((n + 1 : ℕ) : A) - u) * (ascPochhammer A n).eval (-(n : A) - u) := by
      have h1 := ascPochhammer_eval_add_split (-((n + 1 : ℕ) : A) - u) 1 n
      rw [Nat.add_comm 1 n, ascPochhammer_one, Polynomial.eval_X] at h1
      rw [h1]
      congr 2
      push_cast; ring
    rw [hsplit, ih u, ascPochhammer_succ_eval, pow_succ]
    push_cast; ring

/-- Nonvanishing of `(ascPochhammer K n).eval a` when all factors `a + j` (`j < n`) are nonzero. -/
lemma ascPochhammer_eval_ne_zero_of_forall {K : Type*} [Field K] {n : ℕ} {a : K}
    (h : ∀ j < n, a + (j : K) ≠ 0) : (ascPochhammer K n).eval a ≠ 0 := by
  rw [ascPochhammer_eval_eq_prod_range]
  exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ h j (Finset.mem_range.mp hj)

/-- Ratio `(1 + a)_k / (a)_k = (a + k) / a` over a field. -/
lemma ascPochhammer_eval_one_add_div_field {K : Type*} [Field K] (a : K) (k : ℕ)
    (ha : a ≠ 0) (hak : (ascPochhammer K k).eval a ≠ 0) :
    (ascPochhammer K k).eval (1 + a) / (ascPochhammer K k).eval a = (a + k) / a := by
  rw [div_eq_div_iff hak ha]
  calc
    (ascPochhammer K k).eval (1 + a) * a
        = a * (ascPochhammer K k).eval (a + 1) := by rw [mul_comm, add_comm]
    _ = (ascPochhammer K (k + 1)).eval a := (Hypergeometric.ascPochhammer_eval_succ_left k a).symm
    _ = (a + k) * (ascPochhammer K k).eval a := by rw [ascPochhammer_succ_eval, mul_comm]

/-- Division by a unit in a commutative ring `A`. -/
noncomputable def udiv {A : Type*} [CommRing A] (a b : A) (hb : IsUnit b) : A :=
  a * ↑hb.unit⁻¹

/-- Definitional unfolding of `udiv`. -/
lemma udiv_def {A : Type*} [CommRing A] (a b : A) (hb : IsUnit b) :
    udiv a b hb = a * ↑hb.unit⁻¹ :=
  rfl

/-- Right multiplication cancels `udiv`. -/
lemma udiv_mul_cancel {A : Type*} [CommRing A] (a b : A) (hb : IsUnit b) :
    udiv a b hb * b = a := by
  rw [udiv_def, mul_assoc, mul_comm (↑hb.unit⁻¹ : A) b, hb.mul_val_inv, mul_one]

/-- Ring homomorphisms to a field carry `udiv` to field division. -/
lemma map_udiv {A K : Type*} [CommRing A] [Field K]
    (f : A →+* K) (a b : A) (hb : IsUnit b) :
    f (udiv a b hb) = f a / f b := by
  rw [eq_div_iff (hb.map f).ne_zero, ← map_mul, udiv_mul_cancel]

/-- Divisibility passes through `udiv`. -/
lemma dvd_udiv {A : Type*} [CommRing A] {d a b : A} (hb : IsUnit b) (h : d ∣ a) :
    d ∣ udiv a b hb := by
  rw [udiv_def]
  exact dvd_mul_of_dvd_left h _

/-- Congruence of `udiv` modulo `d` when numerators and denominators are congruent modulo `d`. -/
lemma dvd_sub_udiv {A : Type*} [CommRing A] {d a₁ a₂ b₁ b₂ : A}
    (hb₁ : IsUnit b₁) (hb₂ : IsUnit b₂) (ha : d ∣ a₁ - a₂) (hb : d ∣ b₁ - b₂) :
    d ∣ udiv a₁ b₁ hb₁ - udiv a₂ b₂ hb₂ := by
  have h1 : b₁ * ↑hb₁.unit⁻¹ = 1 := hb₁.mul_val_inv
  have h2 : b₂ * ↑hb₂.unit⁻¹ = 1 := hb₂.mul_val_inv
  have hEq : udiv a₁ b₁ hb₁ - udiv a₂ b₂ hb₂ =
      ((a₁ - a₂) * b₂ + a₂ * (b₂ - b₁)) * (↑hb₁.unit⁻¹ * ↑hb₂.unit⁻¹) := by
    rw [udiv_def, udiv_def]
    linear_combination -a₁ * ↑hb₁.unit⁻¹ * h2 + a₂ * ↑hb₂.unit⁻¹ * h1
  rw [hEq]
  refine dvd_mul_of_dvd_left (dvd_add (dvd_mul_of_dvd_left ha b₂) ?_) _
  exact dvd_mul_of_dvd_right (by simpa [neg_sub] using dvd_neg.mpr hb) a₂

/-- Multiplicative congruence modulo `d` in a commutative ring. -/
lemma dvd_sub_mul {A : Type*} [CommRing A] {d a₁ a₂ b₁ b₂ : A}
    (ha : d ∣ a₁ - a₂) (hb : d ∣ b₁ - b₂) : d ∣ a₁ * b₁ - a₂ * b₂ := by
  rw [show a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) by ring]
  exact dvd_add (dvd_mul_of_dvd_left ha b₁) (dvd_mul_of_dvd_right hb a₂)

/-- Rising Pochhammer evaluation preserves congruences modulo `d`. -/
lemma dvd_ascPochhammer_sub {A : Type*} [CommRing A] {d x y : A} (k : ℕ)
    (h : d ∣ x - y) : d ∣ (ascPochhammer A k).eval x - (ascPochhammer A k).eval y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact dvd_sub_mul ih (by simpa [add_sub_add_right_eq_sub] using h)

/-- Product of units gives a unit rising Pochhammer evaluation. -/
lemma isUnit_ascPochhammer_eval {A : Type*} [CommRing A] {k : ℕ} {a : A}
    (h : ∀ j < k, IsUnit (a + (j : A))) : IsUnit ((ascPochhammer A k).eval a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact (ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)).mul (h k (Nat.lt_succ_self k))

/-- If some factor `a + j` (`j < k`) is divisible by `t`, then `t ∣ (a)_k`. -/
lemma dvd_ascPochhammer_eval_of_exists {A : Type*} [CommRing A] {t a : A} {k : ℕ}
    (h : ∃ j < k, t ∣ a + (j : A)) : t ∣ (ascPochhammer A k).eval a := by
  obtain ⟨j, hj, hjdvd⟩ := h
  rw [ascPochhammer_eval_eq_prod_range]
  exact dvd_trans hjdvd (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hj))

/-! ### 2. $p$-Local Rational Subring and `Rat.QModEq` Helpers -/

/-- For a prime `p` and `k < p`, `p` does not divide `k !`. -/
lemma prime_not_dvd_factorial_of_lt {p k : ℕ} (hp : p.Prime) (hkp : k < p) :
    ¬ p ∣ k.factorial := by
  induction k with
  | zero => simp [hp.not_dvd_one]
  | succ k ih =>
    rw [Nat.factorial_succ]; intro hd
    rcases hp.dvd_mul.mp hd with h1 | h2
    · have := Nat.le_of_dvd (Nat.succ_pos k) h1; omega
    · exact ih (Nat.lt_of_succ_lt hkp) h2

/-- An integer divided by a `p`-coprime nonzero natural lies in `Rat.pLocalSubring p`. -/
lemma int_div_nat_mem_pLocalSubring {p d : ℕ} (a : ℤ)
    (hd0 : d ≠ 0) (hd : d.Coprime p) : ((a : ℚ) / (d : ℚ)) ∈ Rat.pLocalSubring p :=
  Rat.mem_pLocalSubring_iff.mpr (Rat.isModIntegral_and_dvd_num_of_eq_div hd0 hd rfl).1

/-- Criterion for `(a : ℚ) / (d : ℚ)` to be a unit in `Rat.pLocalSubring p`. -/
lemma int_div_nat_isUnit_pLocalSubring {p d : ℕ} [hp : Fact p.Prime] {a : ℤ}
    (hd0 : d ≠ 0) (hd : d.Coprime p) (ha : ¬ (p : ℤ) ∣ a) :
    IsUnit (⟨(a : ℚ) / (d : ℚ), int_div_nat_mem_pLocalSubring a hd0 hd⟩ : Rat.pLocalSubring p) := by
  rw [Rat.pLocalSubring_isUnit_iff]
  set q : ℚ := (a : ℚ) / (d : ℚ)
  have ha0 : a ≠ 0 := fun h0 ↦ ha (by rw [h0]; exact dvd_zero _)
  refine ⟨div_ne_zero (Int.cast_ne_zero.mpr ha0) (Nat.cast_ne_zero.mpr hd0), fun hpdvd ↦ ha ?_⟩
  have hCrossQ : (q.num : ℚ) * (d : ℚ) = (a : ℚ) * (q.den : ℚ) :=
    (div_eq_div_iff (Nat.cast_ne_zero.mpr q.den_ne_zero) (Nat.cast_ne_zero.mpr hd0)).mp
      (Rat.num_div_den q)
  have hCrossZ : q.num * (d : ℤ) = a * (q.den : ℤ) := by exact_mod_cast hCrossQ
  have hpdvd_prod : (p : ℤ) ∣ a * (q.den : ℤ) := hCrossZ ▸ dvd_mul_of_dvd_left hpdvd (d : ℤ)
  have hqden : q.den.Coprime p :=
    Rat.isModIntegral_iff.mp (Rat.mem_pLocalSubring_iff.mp (int_div_nat_mem_pLocalSubring a hd0 hd))
  rcases (Nat.prime_iff_prime_int.mp hp.out).dvd_or_dvd hpdvd_prod with hpa | hpden
  · exact hpa
  · exfalso
    exact hp.out.not_dvd_one
      (hqden.gcd_eq_one ▸ Nat.dvd_gcd (by exact_mod_cast hpden) (dvd_refl p))

/-- If `(p : ℤ) ∣ a`, then `(a : ℚ) / (d : ℚ)` is divisible by `p` in `Rat.pLocalSubring p`. -/
lemma pLocalSubring_dvd_int_div_nat {p d : ℕ} {a : ℤ}
    (hd0 : d ≠ 0) (hd : d.Coprime p) (ha : (p : ℤ) ∣ a) :
    (p : Rat.pLocalSubring p) ∣
      (⟨(a : ℚ) / (d : ℚ), int_div_nat_mem_pLocalSubring a hd0 hd⟩ : Rat.pLocalSubring p) := by
  obtain ⟨c, hc⟩ := ha
  refine ⟨⟨(c : ℚ) / (d : ℚ), int_div_nat_mem_pLocalSubring c hd0 hd⟩, Subtype.ext ?_⟩
  change (a : ℚ) / (d : ℚ) = (p : ℚ) * ((c : ℚ) / (d : ℚ))
  rw [hc]; push_cast; ring

/-- For a prime `p` and `k < p`, `k !` is a unit in `Rat.pLocalSubring p`. -/
lemma factorial_isUnit_pLocalSubring {p k : ℕ} [hp : Fact p.Prime] (hkp : k < p) :
    IsUnit (k.factorial : Rat.pLocalSubring p) := by
  have hu := int_div_nat_isUnit_pLocalSubring (p := p) (d := 1) (a := (k.factorial : ℤ))
    one_ne_zero (Nat.coprime_one_left p) fun hd ↦
      prime_not_dvd_factorial_of_lt hp.out hkp (by exact_mod_cast hd)
  convert hu using 1; exact Subtype.ext (by simp)

/-- Coercion of rising Pochhammer evaluation from `Rat.pLocalSubring p` to `ℚ`. -/
lemma coe_ascPochhammer_pLocalSubring {p : ℕ} (x : Rat.pLocalSubring p) (k : ℕ) :
    (((ascPochhammer (Rat.pLocalSubring p) k).eval x : Rat.pLocalSubring p) : ℚ) =
      (ascPochhammer ℚ k).eval (x : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]; push_cast; rw [ih]

/-- Rising Pochhammer evaluation preserves membership in `Rat.pLocalSubring p`. -/
lemma ascPochhammer_mem_pLocalSubring {p : ℕ} {x : ℚ} (hx : x ∈ Rat.pLocalSubring p)
    (k : ℕ) : (ascPochhammer ℚ k).eval x ∈ Rat.pLocalSubring p :=
  coe_ascPochhammer_pLocalSubring ⟨x, hx⟩ k ▸ ((ascPochhammer (Rat.pLocalSubring p) k).eval _).2

/-- Membership in `Rat.pLocalSubring p` implies `Rat.IsModIntegral (p ^ e)`. -/
lemma isModIntegral_pow_of_mem {p : ℕ} {x : ℚ} (hx : x ∈ Rat.pLocalSubring p) (e : ℕ) :
    Rat.IsModIntegral (p ^ e) x :=
  Rat.isModIntegral_iff.mpr
    ((Rat.isModIntegral_iff.mp (Rat.mem_pLocalSubring_iff.mp hx)).pow_right e)

/-- Quotient congruence modulo `p ^ e` when denominators are units in `Rat.pLocalSubring p`. -/
lemma qModEq_div_of_isUnit {p e : ℕ} {x₁ x₂ y₁ y₂ : ℚ}
    (hx₁ : x₁ ∈ Rat.pLocalSubring p) (hy₁ : y₁ ∈ Rat.pLocalSubring p)
    (hy₂ : y₂ ∈ Rat.pLocalSubring p) (hu₁ : IsUnit (⟨y₁, hy₁⟩ : Rat.pLocalSubring p))
    (hu₂ : IsUnit (⟨y₂, hy₂⟩ : Rat.pLocalSubring p))
    (hx : Rat.QModEq (p ^ e) x₁ x₂) (hy : Rat.QModEq (p ^ e) y₁ y₂) :
    Rat.QModEq (p ^ e) (x₁ / y₁) (x₂ / y₂) := by
  let Y₁ : Rat.pLocalSubring p := ⟨y₁, hy₁⟩; let Y₂ : Rat.pLocalSubring p := ⟨y₂, hy₂⟩
  let U₁ : Rat.pLocalSubring p := (hu₁.unit⁻¹ : Units (Rat.pLocalSubring p))
  let U₂ : Rat.pLocalSubring p := (hu₂.unit⁻¹ : Units (Rat.pLocalSubring p))
  have hU₁_eq : (U₁ : ℚ) = y₁⁻¹ := eq_inv_of_mul_eq_one_right (congrArg Subtype.val hu₁.mul_val_inv)
  have hU₂_eq : (U₂ : ℚ) = y₂⁻¹ := eq_inv_of_mul_eq_one_right (congrArg Subtype.val hu₂.mul_val_inv)
  have hDiffU : U₁ - U₂ = U₁ * U₂ * (Y₂ - Y₁) := by
    calc U₁ - U₂ = U₁ * (Y₂ * U₂) - (Y₁ * U₁) * U₂ := by
          rw [hu₁.mul_val_inv, hu₂.mul_val_inv]; ring
      _ = U₁ * U₂ * (Y₂ - Y₁) := by ring
  have hDvdU : (p : Rat.pLocalSubring p) ^ e ∣ U₁ - U₂ := hDiffU ▸ dvd_mul_of_dvd_right
    (by simpa using dvd_neg.mpr ((Rat.pLocalSubring_pow_dvd_iff (p := p) (m := e)).mpr hy)) _
  have hInvMod : Rat.QModEq (p ^ e) y₁⁻¹ y₂⁻¹ := by
    have h := (Rat.pLocalSubring_pow_dvd_iff (p := p) (m := e) (x := U₁) (y := U₂)).mp hDvdU
    rwa [hU₁_eq, hU₂_eq] at h
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact hx.mul (isModIntegral_pow_of_mem hx₁ e)
    (isModIntegral_pow_of_mem (hU₂_eq ▸ U₂.2) e) hInvMod

/-- Second-order Pochhammer perturbation congruence in `Rat.QModEq (p ^ 2)`. -/
lemma ascPochhammer_mul_sub_add_qModEq {p : ℕ} {x t : ℚ}
    (hx : x ∈ Rat.pLocalSubring p) (ht : t ∈ Rat.pLocalSubring p) (ht0 : Rat.QModEq p t 0)
    (k : ℕ) :
    Rat.QModEq (p ^ 2)
      ((ascPochhammer ℚ k).eval (x + t) * (ascPochhammer ℚ k).eval (x - t))
      (((ascPochhammer ℚ k).eval x) ^ 2) := by
  let x' : Rat.pLocalSubring p := ⟨x, hx⟩; let t' : Rat.pLocalSubring p := ⟨t, ht⟩
  have hp_dvd_t : (p : Rat.pLocalSubring p) ∣ t' := by
    simpa [pow_one, sub_zero] using (Rat.pLocalSubring_pow_dvd_iff (p := p) (m := 1)
      (x := t') (y := (0 : Rat.pLocalSubring p))).mpr (by simpa using ht0)
  have hp2_dvd := dvd_trans (pow_dvd_pow_of_dvd hp_dvd_t 2)
    (by simpa [one_mul] using NumberTheory.ascPochhammer_mul_sub_add_mod x' 1 t' k)
  simpa [x', t', coe_ascPochhammer_pLocalSubring, sq] using
    (Rat.pLocalSubring_pow_dvd_iff (p := p) (m := 2)).mp hp2_dvd

/-- Conversion from `Rat.QModEq (p ^ e) x y` to the `p`-adic norm bound `‖x - y‖ ≤ p^(-e)`. -/
lemma norm_sub_le_of_qModEq {p e : ℕ} [hp : Fact p.Prime] (he : 1 ≤ e) {x y : ℚ}
    (h : Rat.QModEq (p ^ e) x y) :
    ‖(x : ℚ_[p]) - (y : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(e : ℤ)) := by
  rw [← Rat.cast_sub]
  obtain ⟨hCop, hDvd⟩ := Rat.qModEq_iff.mp h
  have hden : ¬ p ∣ (x - y).den := fun hd ↦
    hp.out.not_dvd_one (hCop.gcd_eq_one ▸ Nat.dvd_gcd hd (dvd_pow_self p (by omega)))
  exact (PadicInt.pow_p_dvd_liftRat_iff_norm_le hden e).mp
    ((PadicInt.pow_p_dvd_liftRat_iff hden e).mpr (by simpa [Nat.cast_pow] using hDvd))

/-! ### 3. Base-3 Arithmetic and Morita $p$-Adic Gamma Helpers -/

/-- If $\gcd(r, 3) = 1$ and $3 \mid p + r$, then $p \ne 3$. -/
theorem prime_ne_three_of_dvd {r : ℤ} {p : ℕ}
    (hr_coprime : Int.gcd r 3 = 1) (hp_mod : (3 : ℤ) ∣ (p : ℤ) + r) : p ≠ 3 := by
  intro hp3; subst hp3
  obtain ⟨k, hk⟩ := hp_mod
  have h3r : (3 : ℤ) ∣ r := ⟨k - 1, by omega⟩
  have h3g : 3 ∣ Int.gcd r 3 := Nat.dvd_gcd (Int.natCast_dvd.mp h3r) (dvd_refl 3)
  rw [hr_coprime] at h3g; omega

/-- Coprimality of `3` and a prime `p ≠ 3`. -/
lemma coprime_three_of_ne_three {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    (3 : ℕ).Coprime p :=
  (hp.coprime_iff_not_dvd.mpr fun hd ↦
    hp3 ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd |>.resolve_left hp.ne_one)).symm

/-- Non-divisibility of `r` by `3` from `Int.gcd r 3 = 1`. -/
lemma three_not_dvd_of_gcd {r : ℤ} (hcop : Int.gcd r 3 = 1) : ¬ (3 : ℤ) ∣ r := by
  intro ⟨k, hk⟩
  have h1 : 3 ∣ Int.gcd r 3 := Nat.dvd_gcd (Int.natCast_dvd.mp ⟨k, hk⟩) (dvd_refl 3)
  rw [hcop] at h1; omega

/-- For any prime `p ≠ 3`, any rational of the form `(n : ℚ) / 3` (`n : ℤ`) has denominator
coprime to `p`. -/
theorem not_dvd_den_div_three {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) {q : ℚ} {n : ℤ}
    (hq : q = (n : ℚ) / 3) : ¬ p ∣ q.den := by
  have h3cop := coprime_three_of_ne_three hp hp3
  have hInt : Rat.IsModIntegral p q :=
    (Rat.isModIntegral_and_dvd_num_of_eq_div (by decide) h3cop (by simpa using hq)).1
  exact hp.coprime_iff_not_dvd.mp (Rat.isModIntegral_iff.mp hInt).symm

/-- Non-divisibility criterion in `ℤ_[p]` for `PadicInt.liftRat q hq + j`. -/
lemma not_dvd_padicInt_liftRat_add_nat {p : ℕ} [hp : Fact p.Prime] (b : ℕ)
    (hb0 : b ≠ 0) (hbp : ¬ p ∣ b) {q : ℚ} (hq : ¬ p ∣ q.den) {a : ℤ}
    (hqa : q = (a : ℚ) / (b : ℕ)) (j : ℕ) (hnd : ¬ (p : ℤ) ∣ a + (b : ℤ) * (j : ℤ)) :
    ¬ (p : ℤ_[p]) ∣ PadicInt.liftRat q hq + (j : ℤ_[p]) := by
  intro hdvd
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have haddEq : q + (j : ℚ) = ((a + (b : ℤ) * (j : ℤ) : ℤ) : ℚ) / (b : ℕ) := by
    rw [hqa]; push_cast; field_simp [hbQ]
  have hcop : b.Coprime p := (hp.out.coprime_iff_not_dvd.mpr hbp).symm
  have hInt := (Rat.isModIntegral_and_dvd_num_of_eq_div hb0 hcop haddEq).1
  have hdenAdd : ¬ p ∣ (q + (j : ℚ)).den :=
    hp.out.coprime_iff_not_dvd.mp (Rat.isModIntegral_iff.mp hInt).symm
  have hLift : PadicInt.liftRat q hq + (j : ℤ_[p]) = PadicInt.liftRat (q + (j : ℚ)) hdenAdd := by
    apply PadicInt.ext; simp
  rw [hLift, ← pow_one (p : ℤ_[p]), PadicInt.pow_p_dvd_liftRat_iff, pow_one] at hdvd
  have hCrossQ : ((q + (j : ℚ)).num : ℚ) * (b : ℚ) =
      ((a + (b : ℤ) * (j : ℤ) : ℤ) : ℚ) * ((q + (j : ℚ)).den : ℚ) :=
    (div_eq_div_iff (Nat.cast_ne_zero.mpr (q + (j : ℚ)).den_ne_zero) hbQ).mp
      (by rw [Rat.num_div_den, haddEq])
  have hCrossZ :
      (q + (j : ℚ)).num * (b : ℤ) = (a + (b : ℤ) * (j : ℤ)) * ((q + (j : ℚ)).den : ℤ) := by
    exact_mod_cast hCrossQ
  have hpdvd : (p : ℤ) ∣ (a + (b : ℤ) * (j : ℤ)) * ((q + (j : ℚ)).den : ℤ) :=
    hCrossZ ▸ dvd_mul_of_dvd_left (by simpa using hdvd) (b : ℤ)
  rcases (Nat.prime_iff_prime_int.mp hp.out).dvd_or_dvd hpdvd with h1 | h2
  · exact hnd h1
  · exact hdenAdd (by exact_mod_cast h2)

/-- Congruence of `PadicInt.moritaGamma` modulo `p` when `q₁ - q₂ = (k * p) / 3`. -/
lemma dvd_moritaGamma_sub_of_div_three {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) {q₁ q₂ : ℚ} (hq₁ : ¬ p ∣ q₁.den) (hq₂ : ¬ p ∣ q₂.den) {k : ℤ}
    (hdiff : q₁ - q₂ = (k * (p : ℤ) : ℚ) / (3 : ℕ)) :
    (p : ℤ_[p]) ∣ PadicInt.moritaGamma (PadicInt.liftRat q₁ hq₁) -
      PadicInt.moritaGamma (PadicInt.liftRat q₂ hq₂) := by
  refine PadicInt.dvd_moritaGamma_sub hp2 ?_
  have hden_d : ¬ p ∣ (q₁ - q₂).den :=
    not_dvd_den_div_three hp.out hp3 (n := k * (p : ℤ)) (by simpa [Int.cast_mul] using hdiff)
  have hLift :
      PadicInt.liftRat q₁ hq₁ - PadicInt.liftRat q₂ hq₂ = PadicInt.liftRat (q₁ - q₂) hden_d :=
    PadicInt.ext (by simp)
  rw [hLift, ← pow_one (p : ℤ_[p]), PadicInt.pow_p_dvd_liftRat_iff, pow_one]
  exact (Rat.isModIntegral_and_dvd_num_of_eq_div (by decide)
    (coprime_three_of_ne_three hp.out hp3) (by simpa [Int.cast_mul] using hdiff)).2
    (dvd_mul_left _ _)

end Papers.arxiv_2012_13672
