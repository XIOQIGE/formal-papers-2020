module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lewis Nkenyereye, S. M. Riazul Islam,
   Mahmud Hossain, M. Abdullah-Al-Wadud, Atif Alamri, "Fog based Secure Framework for Personal
   Health Records Systems", arXiv:2011.06211, https://arxiv.org/abs/2011.06211. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Lagrange

import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Prime-Order Multiplicative Bilinear Pairings

This module formalizes the bilinear pairing primitive of Section 3.3.1 of
Nkenyereye et al., *Fog based Secure Framework for Personal Health Records Systems*
(`arXiv:2011.06211`, `paper.md:93-99`).

## Main definitions

* `Papers.arxiv_2011_06211.gpow`: exponentiation `x ^ a` of an element `x` in a prime-order
  multiplicative group by a scalar `a : ZMod p`.
* `Papers.arxiv_2011_06211.BilinearPairing`: a symmetric bilinear pairing `e : G₁ → G₁ → G₂` on
  multiplicative cyclic groups `G₁, G₂` of prime order `p` satisfying bilinearity and
  non-degeneracy.
* `Papers.arxiv_2011_06211.canonicalPairing`: concrete non-degenerate bilinear pairing on
  `Multiplicative (ZMod p)` for every prime `p`.

## Main results

* `Papers.arxiv_2011_06211.BilinearPairing.pair_symm`, `pair_mul_left`, `pair_mul_right`:
  symmetry and bimultiplicativity derived directly from the cyclic prime-order bilinearity axiom.
* `Papers.arxiv_2011_06211.BilinearPairing.pair_gen_gpow_inj`: injectivity of `a ↦ e(g, g)^a`
  on `ZMod p`.
* `Papers.arxiv_2011_06211.lagrange_gpow_reconstruct` and
  `Papers.arxiv_2011_06211.lagrangeWeightAtZero_gpow_reconstruct`: Lagrange interpolation in the
  exponent over `ZMod p`, reusing `Lagrange.eval_eq_sum_eval_basis_mul_eval` and
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.lagrangeWeightAtZero`.
-/

public section

namespace Papers.arxiv_2011_06211

open Polynomial

section PrimeOrderPow

variable {p : ℕ} {G : Type*} [CommGroup G]

/-- Exponentiation `x ^ a` of a group element `x : G` by a scalar `a : ZMod p`. -/
def gpow (p : ℕ) (x : G) (a : ZMod p) : G :=
  x ^ a.val

private theorem pow_mod_eq_of_pow_prime {x : G} (hx : x ^ p = 1) (n : ℕ) :
    x ^ (n % p) = x ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n p, pow_add, pow_mul, hx, one_pow, mul_one]

/-- Raising any group element to `0 : ZMod p` yields `1`. -/
@[simp]
theorem gpow_zero (x : G) : gpow p x 0 = 1 := by
  simp [gpow]

/-- Raising `1 : G` to any exponent `a : ZMod p` yields `1`. -/
@[simp]
theorem gpow_one_left (a : ZMod p) : gpow p (1 : G) a = 1 := by
  simp [gpow]

/-- Raising `x : G` to `1 : ZMod p` yields `x` when `p` is prime. -/
@[simp]
theorem gpow_one [Fact p.Prime] (x : G) : gpow p x 1 = x := by
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  simp [gpow, ZMod.val_one]

/-- Exponent addition law `x ^ (a + b) = x ^ a * x ^ b` in a group of exponent dividing `p`. -/
theorem gpow_add [NeZero p] {x : G} (hx : x ^ p = 1) (a b : ZMod p) :
    gpow p x (a + b) = gpow p x a * gpow p x b := by
  simp only [gpow, ZMod.val_add]
  rw [pow_mod_eq_of_pow_prime hx, pow_add]

/-- Exponent multiplication law `x ^ (a * b) = (x ^ a) ^ b` in a group of exponent dividing `p`. -/
theorem gpow_mul {x : G} (hx : x ^ p = 1) (a b : ZMod p) :
    gpow p x (a * b) = gpow p (gpow p x a) b := by
  simp only [gpow, ZMod.val_mul]
  rw [pow_mod_eq_of_pow_prime hx, pow_mul]

/-- Commutativity of iterated exponents `(x ^ a) ^ b = (x ^ b) ^ a`. -/
theorem gpow_comm {x : G} (hx : x ^ p = 1) (a b : ZMod p) :
    gpow p (gpow p x a) b = gpow p (gpow p x b) a := by
  rw [← gpow_mul hx, ← gpow_mul hx, mul_comm]

/-- Negation law `x ^ (-a) = (x ^ a)⁻¹` in a group of exponent dividing `p`. -/
theorem gpow_neg [NeZero p] {x : G} (hx : x ^ p = 1) (a : ZMod p) :
    gpow p x (-a) = (gpow p x a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← gpow_add hx, neg_add_cancel, gpow_zero]

/-- Subtraction law `x ^ (a - b) = x ^ a / x ^ b` in a group of exponent dividing `p`. -/
theorem gpow_sub [NeZero p] {x : G} (hx : x ^ p = 1) (a b : ZMod p) :
    gpow p x (a - b) = gpow p x a / gpow p x b := by
  rw [sub_eq_add_neg, gpow_add hx, gpow_neg hx, div_eq_mul_inv]

/-- Exponentiation distributes over multiplication in a commutative group. -/
theorem gpow_mul_left (x y : G) (a : ZMod p) :
    gpow p (x * y) a = gpow p x a * gpow p y a := by
  simp [gpow, mul_pow]

/-- Exponentiation distributes over inverses in a commutative group. -/
theorem gpow_inv_left (x : G) (a : ZMod p) :
    gpow p x⁻¹ a = (gpow p x a)⁻¹ := by
  simp [gpow, inv_pow]

/-- Exponentiation distributes over division in a commutative group. -/
theorem gpow_div_left (x y : G) (a : ZMod p) :
    gpow p (x / y) a = gpow p x a / gpow p y a := by
  simp [gpow, div_pow]

/-- Exponentiation turns finite sums in `ZMod p` into finite products in `G`. -/
theorem gpow_sum [NeZero p] {ι : Type*} (s : Finset ι) {x : G} (hx : x ^ p = 1)
    (f : ι → ZMod p) :
    gpow p x (∑ i ∈ s, f i) = ∏ i ∈ s, gpow p x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, gpow_add hx, ih, Finset.prod_insert ha]

/-- For a nontrivial element `g ≠ 1` in a group of prime order `p`, exponentiation `a ↦ g ^ a`
is injective on `ZMod p`. -/
theorem gpow_injective_of_ne_one [Fact p.Prime] {g : G} (hg : g ^ p = 1) (hg1 : g ≠ 1) :
    Function.Injective (gpow p g) := by
  intro a b hab
  have hord : orderOf g = p := orderOf_eq_prime hg hg1
  have hmod : a.val ≡ b.val [MOD orderOf g] := pow_eq_pow_iff_modEq.mp hab
  rw [hord] at hmod
  have hlt_a : a.val < p := a.val_lt
  have hlt_b : b.val < p := b.val_lt
  have hval : a.val = b.val := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hlt_a, Nat.mod_eq_of_lt hlt_b] using hmod
  exact ZMod.val_injective p hval

/-- For a nontrivial element `g ≠ 1` in a group of prime order `p`, `g ^ a = g ^ b ↔ a = b`. -/
theorem gpow_eq_gpow_iff [Fact p.Prime] {g : G} (hg : g ^ p = 1) (hg1 : g ≠ 1) (a b : ZMod p) :
    gpow p g a = gpow p g b ↔ a = b :=
  (gpow_injective_of_ne_one hg hg1).eq_iff

/-- Every element of a group of prime order `p` is a `ZMod p`-power of any nontrivial element. -/
theorem exists_gpow_of_card_eq_prime [Fact p.Prime] (hcard : Nat.card G = p) {g : G}
    (hg1 : g ≠ 1) (x : G) : ∃ a : ZMod p, gpow p g a = x := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact (Fact.out : p.Prime).ne_zero)
  let _ : Fintype G := Fintype.ofFinite G
  have hg : g ^ p = 1 := by
    rw [← hcard]
    exact pow_card_eq_one'
  have hinj : Function.Injective (gpow p g) := gpow_injective_of_ne_one hg hg1
  have hcard_eq : Fintype.card (ZMod p) = Fintype.card G := by
    rw [ZMod.card, Fintype.card_eq_nat_card, hcard]
  exact ((Fintype.bijective_iff_injective_and_card (gpow p g)).mpr ⟨hinj, hcard_eq⟩).2 x

/-- **Lagrange interpolation in the exponent** over `ZMod p`: for injective evaluation nodes `v` on
a finite index set `s`, a polynomial `f : (ZMod p)[X]` of degree strictly less than `#s`, and any
element `h : G` with `h ^ p = 1`, weighting the shares `h ^ f(v i)` by the Lagrange basis weights
`(Lagrange.basis s v i).eval x` recovers `h ^ f(x)`.

Directly lifts `Lagrange.eval_eq_sum_eval_basis_mul_eval` from
`CslibFrontier.Foundations.Data.Polynomial.LagrangeEval`. -/
theorem lagrange_gpow_reconstruct [Fact p.Prime] {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {v : ι → ZMod p} (hv : Set.InjOn v s) {f : (ZMod p)[X]}
    (hf : f.degree < s.card) (x : ZMod p) {h : G} (hh : h ^ p = 1) :
    ∏ i ∈ s, gpow p (gpow p h (f.eval (v i))) ((Lagrange.basis s v i).eval x) =
      gpow p h (f.eval x) := by
  calc
    ∏ i ∈ s, gpow p (gpow p h (f.eval (v i))) ((Lagrange.basis s v i).eval x)
      = ∏ i ∈ s, gpow p h ((Lagrange.basis s v i).eval x * f.eval (v i)) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← gpow_mul hh, mul_comm]
    _ = gpow p h (∑ i ∈ s, (Lagrange.basis s v i).eval x * f.eval (v i)) := by
          rw [gpow_sum s hh]
    _ = gpow p h (f.eval x) := by
          rw [← Lagrange.eval_eq_sum_eval_basis_mul_eval hv hf x]

/-- Specialization of Lagrange interpolation in the exponent at `x = 0` using
`Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.lagrangeWeightAtZero`. -/
theorem lagrangeWeightAtZero_gpow_reconstruct [Fact p.Prime] {ι : Type*} [Fintype ι]
    {v : ι → ZMod p} (hv : Function.Injective v) {f : (ZMod p)[X]}
    (hf : f.degree < Fintype.card ι) {h : G} (hh : h ^ p = 1) :
    ∏ i : ι, gpow p (gpow p h (f.eval (v i)))
        (Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.lagrangeWeightAtZero v i) =
      gpow p h (f.eval 0) := by
  classical
  have hsum :
      ∑ i : ι, f.eval (v i) *
          Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.lagrangeWeightAtZero v i =
        f.eval 0 := by
    open Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial in
    rw [← reconstruct_eq_sum_lagrangeWeightAtZero,
      reconstruct_eq_constantCoeff_of_eval_eq hv hf,
      Polynomial.constantCoeff_apply, Polynomial.coeff_zero_eq_eval_zero]
  calc
    ∏ i : ι, gpow p (gpow p h (f.eval (v i)))
        (Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.lagrangeWeightAtZero v i)
      = ∏ i : ι, gpow p h (f.eval (v i) *
          Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.lagrangeWeightAtZero v i) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← gpow_mul hh]
    _ = gpow p h (∑ i : ι, f.eval (v i) *
          Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial.lagrangeWeightAtZero v i) := by
          rw [gpow_sum Finset.univ hh]
    _ = gpow p h (f.eval 0) := by
          rw [hsum]

end PrimeOrderPow

/-- A prime-order multiplicative bilinear pairing `e : G₁ × G₁ → G₂` as defined in Section 3.3.1
of `arXiv:2011.06211` (`paper.md:93-99`): two multiplicative cyclic groups `G₁, G₂` of prime
order `p`, a generator `gen` of `G₁`, and a bilinear non-degenerate map `pair`. -/
@[ext]
structure BilinearPairing (p : ℕ) (G₁ G₂ : Type*) [Fact p.Prime] [CommGroup G₁]
    [CommGroup G₂] where
  /-- Order of the source group `G₁` equals the prime `p`. -/
  card_G₁ : Nat.card G₁ = p
  /-- Order of the target group `G₂` equals the prime `p`. -/
  card_G₂ : Nat.card G₂ = p
  /-- Fixed generator `g₁` of `G₁`. -/
  gen : G₁
  /-- The generator is nontrivial (hence generates the prime-order group `G₁`). -/
  gen_ne_one : gen ≠ 1
  /-- Bilinear pairing map `e : G₁ × G₁ → G₂`. -/
  pair : G₁ → G₁ → G₂
  /-- Bilinearity axiom (`paper.md:97`): `e(w^a, s^b) = e(w, s)^(a * b)`. -/
  bilinear : ∀ (w s : G₁) (a b : ZMod p),
    pair (gpow p w a) (gpow p s b) = gpow p (pair w s) (a * b)
  /-- Non-degeneracy axiom (`paper.md:98`): `e(g₁, g₁) ≠ 1`. -/
  nondegenerate : pair gen gen ≠ 1

namespace BilinearPairing

variable {p : ℕ} {G₁ G₂ : Type*} [Fact p.Prime] [CommGroup G₁] [CommGroup G₂]
variable (bp : BilinearPairing p G₁ G₂)

/-- Every element of `G₁` satisfies `x ^ p = 1`. -/
theorem pow_prime_eq_one_G₁ (bp : BilinearPairing p G₁ G₂) (x : G₁) : x ^ p = 1 := by
  rw [← bp.card_G₁]
  exact pow_card_eq_one'

/-- Every element of `G₂` satisfies `y ^ p = 1`. -/
theorem pow_prime_eq_one_G₂ (bp : BilinearPairing p G₁ G₂) (y : G₂) : y ^ p = 1 := by
  rw [← bp.card_G₂]
  exact pow_card_eq_one'

/-- Every element of `G₁` is a `ZMod p`-power of the generator `bp.gen`. -/
theorem exists_gpow_gen (u : G₁) : ∃ a : ZMod p, gpow p bp.gen a = u :=
  exists_gpow_of_card_eq_prime bp.card_G₁ bp.gen_ne_one u

/-- Exponentiation by `bp.gen` is injective on `ZMod p`. -/
theorem gpow_gen_injective : Function.Injective (gpow p bp.gen) :=
  gpow_injective_of_ne_one (bp.pow_prime_eq_one_G₁ bp.gen) bp.gen_ne_one

/-- Exponentiation by `e(g₁, g₁)` is injective on `ZMod p`. -/
theorem pair_gen_gpow_injective : Function.Injective (gpow p (bp.pair bp.gen bp.gen)) :=
  gpow_injective_of_ne_one (bp.pow_prime_eq_one_G₂ _) bp.nondegenerate

/-- `e(g₁, g₁)^a = e(g₁, g₁)^b ↔ a = b` in `ZMod p`. -/
theorem pair_gen_gpow_eq_iff (a b : ZMod p) :
    gpow p (bp.pair bp.gen bp.gen) a = gpow p (bp.pair bp.gen bp.gen) b ↔ a = b :=
  bp.pair_gen_gpow_injective.eq_iff

/-- Symmetry of a prime-order cyclic bilinear pairing: `e(u, v) = e(v, u)`. -/
theorem pair_symm (u v : G₁) : bp.pair u v = bp.pair v u := by
  obtain ⟨a, rfl⟩ := bp.exists_gpow_gen u
  obtain ⟨b, rfl⟩ := bp.exists_gpow_gen v
  rw [bp.bilinear, bp.bilinear, mul_comm]

/-- Left multiplicativity of the bilinear pairing: `e(u₁ * u₂, v) = e(u₁, v) * e(u₂, v)`. -/
theorem pair_mul_left (u₁ u₂ v : G₁) :
    bp.pair (u₁ * u₂) v = bp.pair u₁ v * bp.pair u₂ v := by
  obtain ⟨a, rfl⟩ := bp.exists_gpow_gen u₁
  obtain ⟨b, rfl⟩ := bp.exists_gpow_gen u₂
  obtain ⟨c, rfl⟩ := bp.exists_gpow_gen v
  rw [← gpow_add (bp.pow_prime_eq_one_G₁ _), bp.bilinear, bp.bilinear, bp.bilinear,
    add_mul, gpow_add (bp.pow_prime_eq_one_G₂ _)]

/-- Right multiplicativity of the bilinear pairing: `e(u, v₁ * v₂) = e(u, v₁) * e(u, v₂)`. -/
theorem pair_mul_right (u v₁ v₂ : G₁) :
    bp.pair u (v₁ * v₂) = bp.pair u v₁ * bp.pair u v₂ := by
  rw [bp.pair_symm, bp.pair_mul_left, bp.pair_symm v₁ u, bp.pair_symm v₂ u]

/-- Left exponent extraction: `e(u^a, v) = e(u, v)^a`. -/
theorem pair_gpow_left (u v : G₁) (a : ZMod p) :
    bp.pair (gpow p u a) v = gpow p (bp.pair u v) a := by
  simpa only [gpow_one, mul_one] using bp.bilinear u v a 1

/-- Right exponent extraction: `e(u, v^b) = e(u, v)^b`. -/
theorem pair_gpow_right (u v : G₁) (b : ZMod p) :
    bp.pair u (gpow p v b) = gpow p (bp.pair u v) b := by
  simpa only [gpow_one, one_mul] using bp.bilinear u v 1 b

/-- Pairing with the identity on the left gives `1`. -/
@[simp]
theorem pair_one_left (v : G₁) : bp.pair 1 v = 1 := by
  simpa only [gpow_zero, gpow_one, zero_mul] using bp.bilinear 1 v 0 1

/-- Pairing with the identity on the right gives `1`. -/
@[simp]
theorem pair_one_right (u : G₁) : bp.pair u 1 = 1 := by
  rw [bp.pair_symm, bp.pair_one_left]

/-- Left inverse compatibility: `e(u⁻¹, v) = e(u, v)⁻¹`. -/
theorem pair_inv_left (u v : G₁) : bp.pair u⁻¹ v = (bp.pair u v)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← bp.pair_mul_left, inv_mul_cancel, bp.pair_one_left]

/-- Right inverse compatibility: `e(u, v⁻¹) = e(u, v)⁻¹`. -/
theorem pair_inv_right (u v : G₁) : bp.pair u v⁻¹ = (bp.pair u v)⁻¹ := by
  rw [bp.pair_symm, bp.pair_inv_left, bp.pair_symm]

end BilinearPairing

/-- Concrete non-degenerate prime-order bilinear pairing on `Multiplicative (ZMod p)`:
`e(ofAdd a, ofAdd b) = ofAdd (a * b)` with generator `ofAdd 1`. -/
def canonicalPairing (p : ℕ) [Fact p.Prime] :
    BilinearPairing p (Multiplicative (ZMod p)) (Multiplicative (ZMod p)) where
  card_G₁ := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  card_G₂ := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  gen := Multiplicative.ofAdd 1
  gen_ne_one := by
    intro h
    have h1 : (1 : ZMod p) = 0 := Multiplicative.ofAdd.injective h
    exact one_ne_zero h1
  pair u v := Multiplicative.ofAdd (Multiplicative.toAdd u * Multiplicative.toAdd v)
  bilinear w s a b := by
    change Multiplicative.ofAdd
        (Multiplicative.toAdd (w ^ a.val) * Multiplicative.toAdd (s ^ b.val)) =
      (Multiplicative.ofAdd (Multiplicative.toAdd w * Multiplicative.toAdd s)) ^ (a * b).val
    simp only [toAdd_pow, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]
    congr 1
    ring
  nondegenerate := by
    intro h
    have h1 : (1 : ZMod p) * 1 = 0 := Multiplicative.ofAdd.injective h
    simp at h1

/-- Evaluation of `gpow` on `Multiplicative (ZMod p)`. -/
theorem gpow_ofAdd {p : ℕ} [Fact p.Prime] (x a : ZMod p) :
    gpow p (Multiplicative.ofAdd x) a = Multiplicative.ofAdd (a * x) := by
  change (Multiplicative.ofAdd x) ^ a.val = Multiplicative.ofAdd (a * x)
  rw [← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]

/-- Evaluation of `canonicalPairing.pair` on `Multiplicative.ofAdd`. -/
@[simp]
theorem canonicalPairing_pair_ofAdd {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    (canonicalPairing p).pair (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) =
      Multiplicative.ofAdd (a * b) := by
  rfl

/-- The generator of `canonicalPairing p` is `Multiplicative.ofAdd 1`. -/
@[simp]
theorem canonicalPairing_gen {p : ℕ} [Fact p.Prime] :
    (canonicalPairing p).gen = Multiplicative.ofAdd 1 := by
  rfl

end Papers.arxiv_2011_06211
