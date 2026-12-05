module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Dahari, Nati Linial, "Hyperpaths", arXiv:2011.09936 (arXiv:2011.09936v1),
https://arxiv.org/abs/2011.09936. Original paper copyright (c) 2020 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
public import Mathlib.FieldTheory.Finite.Basic

import TauCeti.Data.ZMod.OrderOf
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Log
import TauCeti.GroupTheory.SpecificGroups.Cyclic.OrderCount

/-!
# Multiplicative Orders, Discrete Logarithms, and Totient Identities for Hyperpaths

This module formalizes the number-theoretic infrastructure over $\mathbb{F}_n^*$ used in
Amir Dahari and Nati Linial, *Hyperpaths* (`arXiv:2011.09936v1`), covering Section 2.1, the
discrete-logarithm sign and inverse identities underlying Section 4, the GCD and divisibility
criteria of Section 5, the totient ratio identities of Section 5.1, the sub-polynomial divisor
bound recalled in Section 3.1, and concrete table checks for the running example
$n = 13$, $\lambda = 2$, $c = 5$.

## Main declarations

- **Section 2.1 — Multiplicative orders & generators in $\mathbb{F}_n^*$**:
  - `Papers.arxiv_2011_09936.orderOf_zpow_eq_div_gcd`,
    `Papers.arxiv_2011_09936.zmod_unit_orderOf_zpow`,
    `Papers.arxiv_2011_09936.zmod_orderOf_zpow`,
    `Papers.arxiv_2011_09936.zmod_orderOf_zpow_val`: order of integer powers
    $o(x^j) = o(x) / \gcd(j, o(x))$ in $(\mathbb{Z}/n\mathbb{Z})^\times$ and for nonzero
    $x \in \mathbb{Z}/n\mathbb{Z}$.
  - `Papers.arxiv_2011_09936.exists_generator_zmod_units`,
    `Papers.arxiv_2011_09936.card_generators_zmod_units`,
    `Papers.arxiv_2011_09936.card_primitiveRoots_zmod`: existence and exact count $\varphi(n - 1)$
    of primitive elements of $\mathbb{F}_n^*$.
- **Section 2.1 & Section 4 — Discrete logarithm $\log_\lambda : \mathbb{F}_n^* \to \mathbb{N}$**:
  - `Papers.arxiv_2011_09936.dlog`, `Papers.arxiv_2011_09936.dlogFin`,
    `Papers.arxiv_2011_09936.dlogFinEquiv`, `Papers.arxiv_2011_09936.dlogZMod`:
    canonical discrete logarithm in $\{0, \dots, n - 2\}$ with respect to a generator
    $\lambda \in (\mathbb{Z}/n\mathbb{Z})^\times$ of order $n - 1$, bundled equivalence
    $(\mathbb{Z}/n\mathbb{Z})^\times \simeq \mathrm{Fin}(n - 1)$, and nonzero `ZMod n` interface.
  - `Papers.arxiv_2011_09936.dlog_lt`, `Papers.arxiv_2011_09936.pow_dlog`,
    `Papers.arxiv_2011_09936.dlog_eq_iff`, `Papers.arxiv_2011_09936.dlog_injective`,
    `Papers.arxiv_2011_09936.dlog_pow`, `Papers.arxiv_2011_09936.dlog_zpow`,
    `Papers.arxiv_2011_09936.dlog_one`, `Papers.arxiv_2011_09936.dlog_self`,
    `Papers.arxiv_2011_09936.dlog_mul`, `Papers.arxiv_2011_09936.dlog_inv`,
    `Papers.arxiv_2011_09936.dlog_neg_one`, `Papers.arxiv_2011_09936.dlog_neg`: defining
    bounds, uniqueness, homomorphic laws, negation shift by $(n - 1)/2$ for odd primes, and inverse
    rules.
- **Section 5 — GCD identities, divisibility, and non-acyclicity order criteria**:
  - `Papers.arxiv_2011_09936.gcd_dlog_half_eq_gcd_div_orderOf`:
    $\gcd(\log_\lambda(c), (n-1)/2) = \gcd((n-1)/o(c), (n-1)/2)$ for odd primes $n > 2$.
  - `Papers.arxiv_2011_09936.gcd_dlog_neg_half_eq_gcd_div_orderOf`:
    $\gcd(\log_\lambda(-c), (n-1)/2) = \gcd((n-1)/o(c), (n-1)/2)$ for odd primes $n > 2$.
  - `Papers.arxiv_2011_09936.one_lt_gcd_div_orderOf_half_iff_of_mod_four_eq_one`,
    `Papers.arxiv_2011_09936.one_lt_gcd_div_orderOf_half_iff_of_mod_four_eq_three`,
    `Papers.arxiv_2011_09936.one_lt_gcd_div_orderOf_half_iff`: characterization of
    $\gcd((n-1)/o(c), (n-1)/2) > 1$ modulo $4$.
  - `Papers.arxiv_2011_09936.dvd_half_of_dvd_gcd_div_orderOf`,
    `Papers.arxiv_2011_09936.dvd_dlog_of_dvd_gcd_div_orderOf`,
    `Papers.arxiv_2011_09936.dvd_dlog_neg_of_dvd_gcd_div_orderOf`,
    `Papers.arxiv_2011_09936.dvd_half_and_dlog_of_dvd_gcd_div_orderOf`: divisibility of
    $(n-1)/2$, $\log_\lambda(c)$, and $\log_\lambda(-c)$ by any divisor of
    $\gcd((n-1)/o(c), (n-1)/2)$.
- **Section 5.1 — Totient GCD identity & totient ratio formulas**:
  - `Papers.arxiv_2011_09936.totient_mul_eq_gcd_mul`,
    `Papers.arxiv_2011_09936.totient_mul_eq_gcd_mul_rat`:
    totient identity $\varphi(\gcd(m, k)) \varphi(m k) = \gcd(m, k)\varphi(m)\varphi(k)$ and exact
    rational form $\varphi(m k) = \gcd(m, k)\varphi(m)\varphi(k)/\varphi(\gcd(m, k))$.
  - `Papers.arxiv_2011_09936.totient_sub_one_of_mod_four_eq_one`,
    `Papers.arxiv_2011_09936.totient_sub_one_of_mod_four_eq_three`,
    `Papers.arxiv_2011_09936.totient_half_div_half_eq_of_mod_four_eq_one`,
    `Papers.arxiv_2011_09936.totient_half_div_half_eq_of_mod_four_eq_three`:
    exact totient identities for $n - 1$ and $(n - 1)/2$ when $n \equiv 1, 3 \pmod{4}$.
  - `Papers.arxiv_2011_09936.card_orderOf_eq_sub_one_div_eq_totient_half_ratio`,
    `Papers.arxiv_2011_09936.card_orderOf_eq_sub_one_or_half_div_eq_totient_half_ratio`:
    fraction of elements in $\mathbb{F}_n^*$ not excluded by the Theorem 5.3 criterion equals
    $\varphi((n-1)/2) / ((n-1)/2)$.
- **Section 3.1 & Running Example ($n = 13, \lambda = 2, c = 5$)**:
  - `Papers.arxiv_2011_09936.card_divisors_le_const_mul_rpow`: sub-polynomial divisor bound
    $d(r) \le C_\varepsilon r^\varepsilon$ for $\varepsilon > 0$.
  - `Papers.arxiv_2011_09936.unitTwo13`, `Papers.arxiv_2011_09936.unitFive13`,
    `Papers.arxiv_2011_09936.orderOf_unitTwo13`,
    `Papers.arxiv_2011_09936.orderOf_unitFive13`,
    `Papers.arxiv_2011_09936.dlog_unitFive13`,
    `Papers.arxiv_2011_09936.gcd_runningExample13`: verified running-example values in
    $(\mathbb{Z}/13\mathbb{Z})^\times$.

## Source correspondence

- Lemma 2.1 (`main_extended.tex:153–162`):
  `orderOf_zpow_eq_div_gcd`, `zmod_unit_orderOf_zpow`, `zmod_orderOf_zpow`,
  `zmod_orderOf_zpow_val`
- Generators & discrete logarithm (`main_extended.tex:164–167`, `612–635`):
  `exists_generator_zmod_units`, `card_generators_zmod_units`, `card_primitiveRoots_zmod`, `dlog`,
  `dlogFin`, `dlogFinEquiv`, `dlogZMod`, `dlog_lt`, `pow_dlog`, `dlog_pow`, `dlog_zpow`,
  `dlog_one`, `dlog_self`, `dlog_mul`, `dlog_inv`, `dlog_neg_one`, `dlog_neg`
- Divisor bound in Section 3.1 (`main_extended.tex:436–437`): `card_divisors_le_const_mul_rpow`
- Running example table (`main_extended.tex:747–760`, `873`):
  `unitTwo13`, `unitFive13`, `orderOf_unitTwo13`, `orderOf_unitFive13`, `dlog_unitFive13`,
  `gcd_runningExample13`
- Lemma 5.1 (`main_extended.tex:806–833`): `gcd_dlog_half_eq_gcd_div_orderOf`
- Corollary 5.2 (`main_extended.tex:835–843`):
  `gcd_dlog_neg_half_eq_gcd_div_orderOf`
- Order-vs-GCD classification & left-kernel divisibility (`main_extended.tex:858–860`, `935–939`):
  `one_lt_gcd_div_orderOf_half_iff_of_mod_four_eq_one`,
  `one_lt_gcd_div_orderOf_half_iff_of_mod_four_eq_three`, `one_lt_gcd_div_orderOf_half_iff`,
  `dvd_half_of_dvd_gcd_div_orderOf`, `dvd_dlog_of_dvd_gcd_div_orderOf`,
  `dvd_dlog_neg_of_dvd_gcd_div_orderOf`, `dvd_half_and_dlog_of_dvd_gcd_div_orderOf`
- Claim 5.6 & Equation (5.4) (`main_extended.tex:998–1017`):
  `totient_mul_eq_gcd_mul`, `totient_mul_eq_gcd_mul_rat`, `totient_sub_one_of_mod_four_eq_one`,
  `totient_sub_one_of_mod_four_eq_three`, `totient_half_div_half_eq_of_mod_four_eq_one`,
  `totient_half_div_half_eq_of_mod_four_eq_three`,
  `card_orderOf_eq_sub_one_div_eq_totient_half_ratio`,
  `card_orderOf_eq_sub_one_or_half_div_eq_totient_half_ratio`

## Formalization Notes

None. (In Section 5, $(n - 1)/2$ is an integer because $n$ is an odd prime throughout the
$2$-dimensional hyperpath analysis where $t = (n - 3)/2 \ge 1$; the hypothesis $2 < n$ is stated
explicitly on lemmas involving $(n - 1)/2$.)
-/

public section

namespace Papers.arxiv_2011_09936

open Finset

/-! ### Section 2.1: Multiplicative orders and primitive elements in $\mathbb{F}_n^*$ -/

section OrderAndGenerators

variable {n : ℕ} [Fact n.Prime]

/-- For a prime `n`, a unit `x : (ZMod n)ˣ`, and any integer `j`, the multiplicative order of
`x ^ j` equals `orderOf x / Int.gcd j (orderOf x)`. -/
theorem orderOf_zpow_eq_div_gcd (x : (ZMod n)ˣ) (j : ℤ) :
    orderOf (x ^ j) = orderOf x / Int.gcd j (orderOf x) := by
  rw [orderOf_zpow, Int.gcd_comm]
  rfl

/-- Unit-order formulation of the integer-power order formula in `(ZMod n)ˣ`, expressed with
`Nat.gcd (orderOf x) j.natAbs`. -/
theorem zmod_unit_orderOf_zpow (x : (ZMod n)ˣ) (j : ℤ) :
    orderOf (x ^ j) = orderOf x / (orderOf x).gcd j.natAbs :=
  orderOf_zpow x j

/-- Nonzero residue formulation of the integer-power order formula in `ZMod n`: for `x ≠ 0` and
`j : ℤ`, the multiplicative order of `(Units.mk0 x hx ^ j : ZMod n)` is
`orderOf x / Int.gcd j (orderOf x)`. -/
theorem zmod_orderOf_zpow {x : ZMod n} (hx : x ≠ 0) (j : ℤ) :
    orderOf (((Units.mk0 x hx ^ j : (ZMod n)ˣ) : ZMod n)) =
      orderOf x / Int.gcd j (orderOf x) := by
  rw [orderOf_units, orderOf_zpow_eq_div_gcd]
  have hord : orderOf (Units.mk0 x hx) = orderOf x := by
    rw [← orderOf_units, Units.val_mk0]
  rw [hord]

/-- Nonzero field-power formulation in `ZMod n`: for `x ≠ 0` and `j : ℤ`, `orderOf (x ^ j)` equals
`orderOf x / Int.gcd j (orderOf x)`. -/
theorem zmod_orderOf_zpow_val {x : ZMod n} (hx : x ≠ 0) (j : ℤ) :
    orderOf (x ^ j) = orderOf x / Int.gcd j (orderOf x) := by
  have hcoe : (x ^ j : ZMod n) = ((Units.mk0 x hx ^ j : (ZMod n)ˣ) : ZMod n) := by
    simp
  rw [hcoe, zmod_orderOf_zpow hx j]

/-- For every prime `n`, the multiplicative group `(ZMod n)ˣ` admits a generator of order
`n - 1`. -/
theorem exists_generator_zmod_units : ∃ lam : (ZMod n)ˣ, orderOf lam = n - 1 := by
  obtain ⟨lam, hlam⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp
    (inferInstance : IsCyclic (ZMod n)ˣ)
  refine ⟨lam, ?_⟩
  rw [hlam, Nat.card_eq_fintype_card, ZMod.card_units n]

/-- The number of generators (elements of order `n - 1`) in `(ZMod n)ˣ` is `φ(n - 1)`. -/
theorem card_generators_zmod_units :
    #{g : (ZMod n)ˣ | orderOf g = n - 1} = (n - 1).totient := by
  have hcard : n - 1 ∣ Fintype.card (ZMod n)ˣ := by
    rw [ZMod.card_units n]
  simpa using IsCyclic.card_orderOf_eq_totient (α := (ZMod n)ˣ) hcard

/-- The number of primitive elements (elements of multiplicative order `n - 1`) in `ZMod n` is
`φ(n - 1)`. -/
theorem card_primitiveRoots_zmod :
    #{x : ZMod n | orderOf x = n - 1} = (n - 1).totient := by
  have hn1 : 0 < n - 1 := by
    have hp := (Fact.out : n.Prime).two_le
    omega
  rw [← card_generators_zmod_units (n := n)]
  refine Finset.card_bij (fun (x : ZMod n) hx ↦ Units.mk0 x ?_) ?_ ?_ ?_
  · simp only [mem_filter, mem_univ, true_and] at hx
    rintro rfl
    rw [orderOf_zero] at hx
    omega
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rwa [← orderOf_units, Units.val_mk0]
  · intro x₁ _ x₂ _ h
    exact congrArg Units.val h
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    exact ⟨(u : ZMod n), by simp [orderOf_units, hu], Units.ext rfl⟩

end OrderAndGenerators

/-! ### Section 2.1 & Section 4: Discrete logarithm $\log_\lambda$ in $\mathbb{F}_n^*$ -/

section DiscreteLog

variable {n : ℕ} [Fact n.Prime] {lam : (ZMod n)ˣ}

private theorem mem_zpowers_of_orderOf_eq_sub_one (hlam : orderOf lam = n - 1)
    (u : (ZMod n)ˣ) : u ∈ Subgroup.zpowers lam := by
  have htop : Subgroup.zpowers lam = ⊤ := by
    apply ZMod.zpowers_eq_top_of_orderOf_eq_totient
    rw [hlam, Nat.totient_prime (Fact.out : n.Prime)]
  rw [htop]
  trivial

/-- Given a prime `n` and a generator `lam : (ZMod n)ˣ` of order `n - 1`, `dlog hlam u` is the
unique natural number `k < n - 1` such that `lam ^ k = u`. -/
noncomputable def dlog (hlam : orderOf lam = n - 1) (u : (ZMod n)ˣ) : ℕ :=
  TauCeti.cyclicLog lam (mem_zpowers_of_orderOf_eq_sub_one hlam) u

/-- The discrete logarithm `dlog hlam u` lies strictly below `n - 1`. -/
@[simp]
theorem dlog_lt (hlam : orderOf lam = n - 1) (u : (ZMod n)ˣ) :
    dlog hlam u < n - 1 := by
  rw [dlog, ← hlam]
  exact TauCeti.cyclicLog_lt lam (mem_zpowers_of_orderOf_eq_sub_one hlam) u

/-- Raising the generator `lam` to `dlog hlam u` recovers `u`. -/
@[simp, grind =]
theorem pow_dlog (hlam : orderOf lam = n - 1) (u : (ZMod n)ˣ) :
    lam ^ dlog hlam u = u :=
  TauCeti.pow_cyclicLog lam (mem_zpowers_of_orderOf_eq_sub_one hlam) u

/-- The discrete logarithm of `lam ^ k` is `k % (n - 1)`. -/
@[simp, grind =]
theorem dlog_pow (hlam : orderOf lam = n - 1) (k : ℕ) :
    dlog hlam (lam ^ k) = k % (n - 1) := by
  rw [dlog, TauCeti.cyclicLog_pow lam (mem_zpowers_of_orderOf_eq_sub_one hlam) k, hlam]

/-- Uniqueness characterization of the discrete logarithm: `dlog hlam u = k` if and only if
`k < n - 1` and `lam ^ k = u`. -/
theorem dlog_eq_iff (hlam : orderOf lam = n - 1) {u : (ZMod n)ˣ} {k : ℕ} :
    dlog hlam u = k ↔ k < n - 1 ∧ lam ^ k = u := by
  constructor
  · rintro rfl
    exact ⟨dlog_lt hlam u, pow_dlog hlam u⟩
  · rintro ⟨hk, rfl⟩
    rw [dlog_pow hlam k, Nat.mod_eq_of_lt hk]

/-- Discrete logarithm with respect to a generator is injective on `(ZMod n)ˣ`. -/
theorem dlog_injective (hlam : orderOf lam = n - 1) : Function.Injective (dlog hlam) := by
  intro u v huv
  rw [← pow_dlog hlam u, ← pow_dlog hlam v, huv]

@[simp, grind =]
theorem dlog_eq_dlog_iff (hlam : orderOf lam = n - 1) {u v : (ZMod n)ˣ} :
    dlog hlam u = dlog hlam v ↔ u = v :=
  (dlog_injective hlam).eq_iff

/-- The discrete logarithm of an integer power `lam ^ j` is `(j % (n - 1)).toNat`. -/
@[simp, grind =]
theorem dlog_zpow (hlam : orderOf lam = n - 1) (j : ℤ) :
    dlog hlam (lam ^ j) = (j % (n - 1 : ℕ)).toNat := by
  have hn1 : (0 : ℤ) < (n - 1 : ℕ) := by
    have hp := (Fact.out : n.Prime).two_le
    omega
  have hnn : 0 ≤ j % (n - 1 : ℕ) := Int.emod_nonneg j hn1.ne'
  have hlt : (j % (n - 1 : ℕ)).toNat < n - 1 := by
    have hlt' : j % (n - 1 : ℕ) < (n - 1 : ℕ) := Int.emod_lt_of_pos j hn1
    omega
  rw [dlog_eq_iff hlam]
  refine ⟨hlt, ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
  rw [zpow_eq_zpow_iff_modEq, hlam]
  exact Int.mod_modEq j (n - 1 : ℕ)

/-- The discrete logarithm of `1` is `0`. -/
@[simp, grind =]
theorem dlog_one (hlam : orderOf lam = n - 1) : dlog hlam 1 = 0 := by
  simpa using dlog_pow hlam 0

/-- For `n > 2`, the discrete logarithm of the generator `lam` itself is `1`. -/
@[simp, grind =]
theorem dlog_self (hn : 2 < n) (hlam : orderOf lam = n - 1) : dlog hlam lam = 1 := by
  have h1 : 1 < n - 1 := by omega
  simpa [Nat.mod_eq_of_lt h1] using dlog_pow hlam 1

/-- Discrete logarithms turn multiplication in `(ZMod n)ˣ` into addition modulo `n - 1`. -/
@[simp, grind =]
theorem dlog_mul (hlam : orderOf lam = n - 1) (u v : (ZMod n)ˣ) :
    dlog hlam (u * v) = (dlog hlam u + dlog hlam v) % (n - 1) := by
  rw [dlog, dlog, dlog,
    TauCeti.cyclicLog_mul lam (mem_zpowers_of_orderOf_eq_sub_one hlam) u v, hlam]

/-- Discrete logarithm of the multiplicative inverse: `log(u⁻¹) = (n - 1 - log(u)) % (n - 1)`. -/
@[simp, grind =]
theorem dlog_inv (hlam : orderOf lam = n - 1) (u : (ZMod n)ˣ) :
    dlog hlam u⁻¹ = (n - 1 - dlog hlam u) % (n - 1) := by
  have hlt : dlog hlam u < n - 1 := dlog_lt hlam u
  have hpow : lam ^ (n - 1 - dlog hlam u) = u⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    have hmul : lam ^ (n - 1 - dlog hlam u) * lam ^ dlog hlam u = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hlt.le, ← hlam, pow_orderOf_eq_one]
    rwa [pow_dlog hlam u] at hmul
  rw [← hpow, dlog_pow]

/-- For an odd prime `n > 2`, the discrete logarithm of `-1` in `(ZMod n)ˣ` is `(n - 1) / 2`. -/
@[grind =]
theorem dlog_neg_one (hn : 2 < n) (hlam : orderOf lam = n - 1) :
    dlog hlam (-1) = (n - 1) / 2 := by
  have hodd : Odd n := (Fact.out : n.Prime).odd_of_ne_two (by omega)
  obtain ⟨m, hm⟩ := hodd
  have hm_pos : m ≠ 0 := by omega
  have hsub : n - 1 = 2 * m := by omega
  have hhalf : (n - 1) / 2 = m := by omega
  have hval_ord : orderOf (lam : ZMod n) = 2 * m := by
    rw [orderOf_units, hlam, hsub]
  have hpow_val : (lam : ZMod n) ^ m = -1 :=
    TauCeti.pow_eq_neg_one_of_orderOf_eq_two_mul hval_ord hm_pos
  have hpow : lam ^ ((n - 1) / 2) = -1 := by
    ext
    simpa [hhalf] using hpow_val
  rw [dlog_eq_iff hlam]
  exact ⟨by omega, hpow⟩

/-- For an odd prime `n > 2`, negating `u : (ZMod n)ˣ` shifts its discrete logarithm by
`(n - 1) / 2` modulo `n - 1`. -/
@[simp, grind =]
theorem dlog_neg (hn : 2 < n) (hlam : orderOf lam = n - 1) (u : (ZMod n)ˣ) :
    dlog hlam (-u) = (dlog hlam u + (n - 1) / 2) % (n - 1) := by
  have hneg : -u = u * (-1) := by simp
  rw [hneg, dlog_mul, dlog_neg_one hn hlam]

/-- Bundled `Fin (n - 1)`-valued discrete logarithm with respect to `lam`. -/
noncomputable def dlogFin (hlam : orderOf lam = n - 1) (u : (ZMod n)ˣ) : Fin (n - 1) :=
  ⟨dlog hlam u, dlog_lt hlam u⟩

theorem dlogFin_def (hlam : orderOf lam = n - 1) (u : (ZMod n)ˣ) :
    dlogFin hlam u = ⟨dlog hlam u, dlog_lt hlam u⟩ := by
  rw [dlogFin]

@[simp, grind =]
theorem val_dlogFin (hlam : orderOf lam = n - 1) (u : (ZMod n)ˣ) :
    (dlogFin hlam u : ℕ) = dlog hlam u := by
  rw [dlogFin]

/-- Bundled bijection between `(ZMod n)ˣ` and `Fin (n - 1)` given by the discrete logarithm with
respect to a generator `lam`. -/
noncomputable def dlogFinEquiv (hlam : orderOf lam = n - 1) : (ZMod n)ˣ ≃ Fin (n - 1) where
  toFun := dlogFin hlam
  invFun k := lam ^ (k : ℕ)
  left_inv u := pow_dlog hlam u
  right_inv k := by
    ext
    rw [val_dlogFin, dlog_pow, Nat.mod_eq_of_lt k.isLt]

@[simp, grind =]
theorem dlogFinEquiv_apply (hlam : orderOf lam = n - 1) (u : (ZMod n)ˣ) :
    dlogFinEquiv hlam u = dlogFin hlam u := by
  rw [dlogFinEquiv]
  rfl

@[simp, grind =]
theorem dlogFinEquiv_symm_apply (hlam : orderOf lam = n - 1) (k : Fin (n - 1)) :
    (dlogFinEquiv hlam).symm k = lam ^ (k : ℕ) := by
  rw [dlogFinEquiv]
  rfl

/-- Discrete logarithm for a nonzero element `u : ZMod n` (`hu : u ≠ 0`), defined via
`Units.mk0 u hu`. -/
noncomputable def dlogZMod (hlam : orderOf lam = n - 1) (u : ZMod n) (hu : u ≠ 0) : ℕ :=
  dlog hlam (Units.mk0 u hu)

theorem dlogZMod_def (hlam : orderOf lam = n - 1) (u : ZMod n) (hu : u ≠ 0) :
    dlogZMod hlam u hu = dlog hlam (Units.mk0 u hu) := by
  rw [dlogZMod]

@[simp, grind =]
theorem dlogZMod_coe_unit (hlam : orderOf lam = n - 1) (u : (ZMod n)ˣ) (hu : (u : ZMod n) ≠ 0) :
    dlogZMod hlam (u : ZMod n) hu = dlog hlam u := by
  simp [dlogZMod_def]

@[simp]
theorem dlogZMod_lt (hlam : orderOf lam = n - 1) (u : ZMod n) (hu : u ≠ 0) :
    dlogZMod hlam u hu < n - 1 := by
  rw [dlogZMod_def]
  exact dlog_lt hlam (Units.mk0 u hu)

@[simp, grind =]
theorem pow_dlogZMod (hlam : orderOf lam = n - 1) (u : ZMod n) (hu : u ≠ 0) :
    (lam : ZMod n) ^ dlogZMod hlam u hu = u := by
  rw [dlogZMod_def]
  have h := congrArg (Units.val : (ZMod n)ˣ → ZMod n) (pow_dlog hlam (Units.mk0 u hu))
  rwa [Units.val_pow_eq_pow_val, Units.val_mk0] at h

end DiscreteLog

/-! ### Section 5: GCD identities, order criteria, and left-kernel divisibility -/

section GcdIdentities

variable {n : ℕ} [Fact n.Prime]

/-- For an odd prime `n > 2`, any generator `lam : (ZMod n)ˣ` of order `n - 1`, and any
`c : (ZMod n)ˣ`,
`gcd(log_lam(c), (n - 1) / 2) = gcd((n - 1) / orderOf c, (n - 1) / 2)`. -/
theorem gcd_dlog_half_eq_gcd_div_orderOf (hn : 2 < n) {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) (c : (ZMod n)ˣ) :
    Nat.gcd (dlog hlam c) ((n - 1) / 2) =
      Nat.gcd ((n - 1) / orderOf c) ((n - 1) / 2) := by
  have hodd : Odd n := (Fact.out : n.Prime).odd_of_ne_two (by omega)
  have h2dvd : 2 ∣ n - 1 := by
    obtain ⟨m, hm⟩ := hodd
    exact ⟨m, by omega⟩
  have hodvd : orderOf c ∣ n - 1 := ZMod.orderOf_units_dvd_card_sub_one c
  have hopos : 0 < orderOf c := orderOf_pos c
  have hord_c : orderOf c = (n - 1) / (n - 1).gcd (dlog hlam c) := by
    conv_lhs => rw [← pow_dlog hlam c]
    rw [orderOf_pow, hlam]
  have hdiv_eq : (n - 1) / orderOf c = (n - 1).gcd (dlog hlam c) := by
    have hgdvd : (n - 1).gcd (dlog hlam c) ∣ n - 1 := Nat.gcd_dvd_left _ _
    have hmul : orderOf c * (n - 1).gcd (dlog hlam c) = n - 1 := by
      rw [hord_c]
      exact Nat.div_mul_cancel hgdvd
    calc
      (n - 1) / orderOf c = (orderOf c * (n - 1).gcd (dlog hlam c)) / orderOf c := by rw [hmul]
      _ = (n - 1).gcd (dlog hlam c) := Nat.mul_div_right _ hopos
  rw [hdiv_eq]
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_left _ _)
    exact (Nat.gcd_dvd_right _ _).trans (Nat.div_dvd_of_dvd h2dvd)
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)

/-- For an odd prime `n > 2`, any generator `lam : (ZMod n)ˣ` of order `n - 1`, and any
`c : (ZMod n)ˣ`,
`gcd(log_lam(-c), (n - 1) / 2) = gcd((n - 1) / orderOf c, (n - 1) / 2)`. -/
theorem gcd_dlog_neg_half_eq_gcd_div_orderOf (hn : 2 < n) {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) (c : (ZMod n)ˣ) :
    Nat.gcd (dlog hlam (-c)) ((n - 1) / 2) =
      Nat.gcd ((n - 1) / orderOf c) ((n - 1) / 2) := by
  have hodd : Odd n := (Fact.out : n.Prime).odd_of_ne_two (by omega)
  have hsub : 2 * ((n - 1) / 2) = n - 1 := by
    obtain ⟨m, hm⟩ := hodd
    omega
  rw [← gcd_dlog_half_eq_gcd_div_orderOf hn hlam c, dlog_neg hn hlam c]
  have hdvd : (n - 1) / 2 ∣ n - 1 := ⟨2, by linarith⟩
  rw [Nat.gcd_comm, Nat.gcd_rec, Nat.mod_mod_of_dvd _ hdvd, ← Nat.gcd_rec, Nat.gcd_comm,
    Nat.gcd_add_self_left]

/-- When `n ≡ 1 (mod 4)` (`n` prime), `(n - 1) / 2` contains every prime factor of `n - 1`, so
`1 < gcd((n - 1) / orderOf c, (n - 1) / 2)` holds if and only if `c` is not primitive
(`orderOf c ≠ n - 1`). -/
theorem one_lt_gcd_div_orderOf_half_iff_of_mod_four_eq_one (hmod : n % 4 = 1) (c : (ZMod n)ˣ) :
    1 < Nat.gcd ((n - 1) / orderOf c) ((n - 1) / 2) ↔ orderOf c ≠ n - 1 := by
  have hp2 : 2 < n := by
    have hp := (Fact.out : n.Prime).two_le
    omega
  have hodvd : orderOf c ∣ n - 1 := ZMod.orderOf_units_dvd_card_sub_one c
  set q := (n - 1) / orderOf c
  have hq_mul : orderOf c * q = n - 1 := Nat.mul_div_cancel' hodvd
  have hq_pos : 0 < q := by
    by_contra hq0
    simp only [not_lt, Nat.le_zero] at hq0
    rw [hq0, mul_zero] at hq_mul
    omega
  constructor
  · intro hgt heq
    have hq1 : q = 1 := by
      dsimp [q]
      rw [heq, Nat.div_self (by omega)]
    rw [hq1, Nat.gcd_one_left] at hgt
    omega
  · intro hne
    have hq_gt : 1 < q := by
      by_contra hle
      have hq1 : q = 1 := by omega
      rw [hq1, mul_one] at hq_mul
      exact hne hq_mul
    obtain ⟨p, hp_prime, hp_dvd_q⟩ := Nat.exists_prime_and_dvd hq_gt.ne'
    have hp_dvd_n1 : p ∣ n - 1 := hp_dvd_q.trans ⟨orderOf c, by linarith⟩
    have hp_dvd_half : p ∣ (n - 1) / 2 := by
      have h4 : 4 ∣ n - 1 := by omega
      obtain ⟨t, ht⟩ : ∃ t, n - 1 = 4 * t := h4
      have hhalf_eq : (n - 1) / 2 = 2 * t := by omega
      rw [ht] at hp_dvd_n1
      rcases hp_prime.dvd_mul.mp hp_dvd_n1 with hp4 | hpt
      · have hp2' : p ∣ 2 ^ 2 := by simpa using hp4
        have hp_dvd_2 : p ∣ 2 := hp_prime.dvd_of_dvd_pow hp2'
        rw [hhalf_eq]
        exact hp_dvd_2.trans (dvd_mul_right 2 t)
      · rw [hhalf_eq]
        exact dvd_mul_of_dvd_right hpt 2
    have hp_dvd_gcd : p ∣ Nat.gcd q ((n - 1) / 2) := Nat.dvd_gcd hp_dvd_q hp_dvd_half
    have hgcd_pos : 0 < Nat.gcd q ((n - 1) / 2) := Nat.gcd_pos_of_pos_left _ hq_pos
    exact lt_of_lt_of_le hp_prime.one_lt (Nat.le_of_dvd hgcd_pos hp_dvd_gcd)

/-- When `n ≡ 3 (mod 4)` (`n` prime), `(n - 1) / 2` is odd, so
`1 < gcd((n - 1) / orderOf c, (n - 1) / 2)` holds if and only if `c` has neither order `n - 1`
nor order `(n - 1) / 2`. -/
theorem one_lt_gcd_div_orderOf_half_iff_of_mod_four_eq_three (hmod : n % 4 = 3) (c : (ZMod n)ˣ) :
    1 < Nat.gcd ((n - 1) / orderOf c) ((n - 1) / 2) ↔
      orderOf c ≠ n - 1 ∧ orderOf c ≠ (n - 1) / 2 := by
  have hodvd : orderOf c ∣ n - 1 := ZMod.orderOf_units_dvd_card_sub_one c
  set q := (n - 1) / orderOf c
  have hq_mul : orderOf c * q = n - 1 := Nat.mul_div_cancel' hodvd
  have hq_pos : 0 < q := by
    by_contra hq0
    simp only [not_lt, Nat.le_zero] at hq0
    rw [hq0, mul_zero] at hq_mul
    omega
  have hhalf_odd : ¬ 2 ∣ (n - 1) / 2 := by omega
  have hsub_eq : n - 1 = 2 * ((n - 1) / 2) := by omega
  constructor
  · intro hgt
    refine ⟨?_, ?_⟩
    · intro heq
      have hq1 : q = 1 := by
        dsimp [q]
        rw [heq, Nat.div_self (by omega)]
      rw [hq1, Nat.gcd_one_left] at hgt
      omega
    · intro heq
      have hq2 : q = 2 := by
        have hmul2 : ((n - 1) / 2) * q = ((n - 1) / 2) * 2 := by linarith [heq ▸ hq_mul]
        exact Nat.eq_of_mul_eq_mul_left (by omega) hmul2
      rw [hq2] at hgt
      have hdvd2 : Nat.gcd 2 ((n - 1) / 2) ∣ 2 := Nat.gcd_dvd_left _ _
      have hle2 : Nat.gcd 2 ((n - 1) / 2) ≤ 2 := Nat.le_of_dvd (by omega) hdvd2
      have hgcd2 : Nat.gcd 2 ((n - 1) / 2) = 2 := by omega
      have h2half : 2 ∣ (n - 1) / 2 := by
        have hdvd_right : Nat.gcd 2 ((n - 1) / 2) ∣ (n - 1) / 2 := Nat.gcd_dvd_right 2 ((n - 1) / 2)
        rwa [hgcd2] at hdvd_right
      exact hhalf_odd h2half
  · rintro ⟨hne1, hne2⟩
    have hq_ne1 : q ≠ 1 := by
      intro hq1
      rw [hq1, mul_one] at hq_mul
      exact hne1 hq_mul
    have hq_ne2 : q ≠ 2 := by
      intro hq2
      rw [hq2] at hq_mul
      exact hne2 (by omega)
    by_contra hnot_gt
    have hgcd_eq1 : Nat.gcd q ((n - 1) / 2) = 1 := by
      have hpos : 0 < Nat.gcd q ((n - 1) / 2) := Nat.gcd_pos_of_pos_left _ hq_pos
      omega
    have hcop : Nat.Coprime q ((n - 1) / 2) := hgcd_eq1
    have hq_dvd_n1 : q ∣ 2 * ((n - 1) / 2) := by
      rw [← hsub_eq]
      exact ⟨orderOf c, by linarith⟩
    have hq_dvd_2 : q ∣ 2 := hcop.dvd_of_dvd_mul_right hq_dvd_n1
    have hq_le_2 : q ≤ 2 := Nat.le_of_dvd (by omega) hq_dvd_2
    omega

/-- Combined modulo-`4` classification of `1 < gcd((n - 1) / orderOf c, (n - 1) / 2)` for every odd
prime `n > 2`. -/
theorem one_lt_gcd_div_orderOf_half_iff (hn : 2 < n) (c : (ZMod n)ˣ) :
    1 < Nat.gcd ((n - 1) / orderOf c) ((n - 1) / 2) ↔
      (n % 4 = 1 ∧ orderOf c ≠ n - 1) ∨
        (n % 4 = 3 ∧ orderOf c ≠ n - 1 ∧ orderOf c ≠ (n - 1) / 2) := by
  have hodd : Odd n := (Fact.out : n.Prime).odd_of_ne_two (by omega)
  obtain ⟨m, hm⟩ := hodd
  have hmod4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
  rcases hmod4 with h1 | h3
  · simp [h1, one_lt_gcd_div_orderOf_half_iff_of_mod_four_eq_one h1 c]
  · simp [h3, one_lt_gcd_div_orderOf_half_iff_of_mod_four_eq_three h3 c]

/-- Any divisor `k` of `gcd((n - 1) / orderOf c, (n - 1) / 2)` divides `(n - 1) / 2`. -/
theorem dvd_half_of_dvd_gcd_div_orderOf {c : (ZMod n)ˣ} {k : ℕ}
    (hk : k ∣ Nat.gcd ((n - 1) / orderOf c) ((n - 1) / 2)) :
    k ∣ (n - 1) / 2 :=
  hk.trans (Nat.gcd_dvd_right _ _)

/-- For an odd prime `n > 2`, any divisor `k` of `gcd((n - 1) / orderOf c, (n - 1) / 2)` divides
`dlog hlam c`. -/
theorem dvd_dlog_of_dvd_gcd_div_orderOf (hn : 2 < n) {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) {c : (ZMod n)ˣ} {k : ℕ}
    (hk : k ∣ Nat.gcd ((n - 1) / orderOf c) ((n - 1) / 2)) :
    k ∣ dlog hlam c := by
  rw [← gcd_dlog_half_eq_gcd_div_orderOf hn hlam c] at hk
  exact hk.trans (Nat.gcd_dvd_left _ _)

/-- For an odd prime `n > 2`, any divisor `k` of `gcd((n - 1) / orderOf c, (n - 1) / 2)` divides
`dlog hlam (-c)`. -/
theorem dvd_dlog_neg_of_dvd_gcd_div_orderOf (hn : 2 < n) {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) {c : (ZMod n)ˣ} {k : ℕ}
    (hk : k ∣ Nat.gcd ((n - 1) / orderOf c) ((n - 1) / 2)) :
    k ∣ dlog hlam (-c) := by
  rw [← gcd_dlog_neg_half_eq_gcd_div_orderOf hn hlam c] at hk
  exact hk.trans (Nat.gcd_dvd_left _ _)

/-- Simultaneous divisibility of `(n - 1) / 2`, `dlog hlam c`, and `dlog hlam (-c)` by any divisor
`k` of `gcd((n - 1) / orderOf c, (n - 1) / 2)` for an odd prime `n > 2`. -/
theorem dvd_half_and_dlog_of_dvd_gcd_div_orderOf (hn : 2 < n) {lam : (ZMod n)ˣ}
    (hlam : orderOf lam = n - 1) {c : (ZMod n)ˣ} {k : ℕ}
    (hk : k ∣ Nat.gcd ((n - 1) / orderOf c) ((n - 1) / 2)) :
    k ∣ (n - 1) / 2 ∧ k ∣ dlog hlam c ∧ k ∣ dlog hlam (-c) :=
  ⟨dvd_half_of_dvd_gcd_div_orderOf hk,
    dvd_dlog_of_dvd_gcd_div_orderOf hn hlam hk,
    dvd_dlog_neg_of_dvd_gcd_div_orderOf hn hlam hk⟩

end GcdIdentities

/-! ### Section 5.1: Multiplicative totient GCD identity and totient ratios -/

section TotientRatios

/-- Multiplicative GCD identity for Euler's totient function:
`φ(gcd(m, k)) * φ(m * k) = gcd(m, k) * φ(m) * φ(k)`. -/
theorem totient_mul_eq_gcd_mul (m k : ℕ) :
    (m.gcd k).totient * (m * k).totient = m.gcd k * m.totient * k.totient := by
  linarith [Nat.totient_gcd_mul_totient_mul m k]

/-- Exact rational form of the multiplicative totient GCD identity: for positive integers `m` and
`k` with `d = gcd(m, k)`, `φ(m * k) = d * φ(m) * φ(k) / φ(d)` in `ℚ`. -/
theorem totient_mul_eq_gcd_mul_rat {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    ((m * k).totient : ℚ) =
      (m.gcd k : ℚ) * m.totient * k.totient / (m.gcd k).totient := by
  have hmk_pos : 0 < m * k := Nat.mul_pos hm hk
  have hd_pos : 0 < m.gcd k := by
    by_contra hd0
    simp only [not_lt, Nat.le_zero, Nat.gcd_eq_zero_iff] at hd0
    omega
  have hphi_pos : 0 < (m.gcd k).totient := Nat.totient_pos.mpr hd_pos
  have hphi_ne : ((m.gcd k).totient : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hphi_pos.ne'
  rw [eq_div_iff hphi_ne]
  have hid := congrArg (Nat.cast : ℕ → ℚ) (totient_mul_eq_gcd_mul m k)
  push_cast at hid
  linarith

/-- If `n ≡ 1 (mod 4)`, then `φ(n - 1) = 2 * φ((n - 1) / 2)`. -/
theorem totient_sub_one_of_mod_four_eq_one {n : ℕ} (hmod : n % 4 = 1) :
    (n - 1).totient = 2 * ((n - 1) / 2).totient := by
  set k := (n - 1) / 2
  have heven : Even k := ⟨(n - 1) / 4, by omega⟩
  have hmul : n - 1 = 2 * k := by omega
  rw [hmul, Nat.totient_two_mul_of_even heven]

/-- If `n ≡ 3 (mod 4)`, then `φ(n - 1) = φ((n - 1) / 2)`. -/
theorem totient_sub_one_of_mod_four_eq_three {n : ℕ} (hmod : n % 4 = 3) :
    (n - 1).totient = ((n - 1) / 2).totient := by
  set k := (n - 1) / 2
  have hodd : Odd k := ⟨(n - 3) / 4, by omega⟩
  have hmul : n - 1 = 2 * k := by omega
  rw [hmul, Nat.totient_two_mul_of_odd hodd]

/-- If `n ≡ 3 (mod 4)`, then
`φ((n - 1) / 2) / ((n - 1) / 2) = (φ(n - 1) + φ((n - 1) / 2)) / (n - 1)` in `ℚ`. -/
theorem totient_half_div_half_eq_of_mod_four_eq_three {n : ℕ} (hmod : n % 4 = 3) :
    (((n - 1) / 2).totient : ℚ) / ((n - 1) / 2 : ℕ) =
      (((n - 1).totient + ((n - 1) / 2).totient : ℕ) : ℚ) / (n - 1 : ℕ) := by
  have htot := totient_sub_one_of_mod_four_eq_three hmod
  set k := (n - 1) / 2
  have hk_pos : 0 < k := by omega
  have hn1_eq : n - 1 = 2 * k := by omega
  rw [htot, hn1_eq]
  push_cast
  have hne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  field_simp
  ring

section PrimeModFour

variable {n : ℕ} [Fact n.Prime]

/-- When `n ≡ 1 (mod 4)` (`n` prime), `φ((n - 1) / 2) / ((n - 1) / 2) = φ(n - 1) / (n - 1)` in
`ℚ`. -/
theorem totient_half_div_half_eq_of_mod_four_eq_one (hmod : n % 4 = 1) :
    (((n - 1) / 2).totient : ℚ) / ((n - 1) / 2 : ℕ) =
      ((n - 1).totient : ℚ) / (n - 1 : ℕ) := by
  have hp : 2 < n := by
    have h2 := (Fact.out : n.Prime).two_le
    omega
  have htot := totient_sub_one_of_mod_four_eq_one hmod
  set k := (n - 1) / 2
  have hk_pos : 0 < k := by omega
  have hn1_eq : n - 1 = 2 * k := by omega
  rw [htot, hn1_eq]
  push_cast
  have hne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  field_simp

/-- When `n ≡ 1 (mod 4)` (`n` prime), the fraction of units in `(ZMod n)ˣ` that are primitive
(`orderOf c = n - 1`) equals `φ((n - 1) / 2) / ((n - 1) / 2)`. -/
theorem card_orderOf_eq_sub_one_div_eq_totient_half_ratio (hmod : n % 4 = 1) :
    (#{c : (ZMod n)ˣ | orderOf c = n - 1} : ℚ) / (n - 1 : ℕ) =
      (((n - 1) / 2).totient : ℚ) / ((n - 1) / 2 : ℕ) := by
  rw [card_generators_zmod_units, totient_half_div_half_eq_of_mod_four_eq_one hmod]

/-- When `n ≡ 3 (mod 4)` (`n` prime), the fraction of units in `(ZMod n)ˣ` having order `n - 1` or
`(n - 1) / 2` equals `φ((n - 1) / 2) / ((n - 1) / 2)`. -/
theorem card_orderOf_eq_sub_one_or_half_div_eq_totient_half_ratio (hmod : n % 4 = 3) :
    (#{c : (ZMod n)ˣ | orderOf c = n - 1 ∨ orderOf c = (n - 1) / 2} : ℚ) / (n - 1 : ℕ) =
      (((n - 1) / 2).totient : ℚ) / ((n - 1) / 2 : ℕ) := by
  have hne : n - 1 ≠ (n - 1) / 2 := by omega
  have hdvd_half : (n - 1) / 2 ∣ Fintype.card (ZMod n)ˣ := by
    rw [ZMod.card_units n]
    exact ⟨2, by omega⟩
  have hcard_half : #{c : (ZMod n)ˣ | orderOf c = (n - 1) / 2} = ((n - 1) / 2).totient := by
    simpa using IsCyclic.card_orderOf_eq_totient (α := (ZMod n)ˣ) hdvd_half
  let s1 : Finset (ZMod n)ˣ := {c : (ZMod n)ˣ | orderOf c = n - 1}
  let s2 : Finset (ZMod n)ˣ := {c : (ZMod n)ˣ | orderOf c = (n - 1) / 2}
  let s12 : Finset (ZMod n)ˣ := {c : (ZMod n)ˣ | orderOf c = n - 1 ∨ orderOf c = (n - 1) / 2}
  have hunion : s12 = s1 ∪ s2 := by
    ext c
    simp [s12, s1, s2]
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [s1, s2, mem_filter, mem_univ, true_and] at hc1 hc2
    exact hne (hc1.symm.trans hc2)
  have hcard : #s12 = (n - 1).totient + ((n - 1) / 2).totient := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    exact congrArg₂ (· + ·) card_generators_zmod_units hcard_half
  change (#s12 : ℚ) / (n - 1 : ℕ) = (((n - 1) / 2).totient : ℚ) / ((n - 1) / 2 : ℕ)
  rw [hcard, totient_half_div_half_eq_of_mod_four_eq_three hmod]

end PrimeModFour

end TotientRatios

/-! ### Section 3.1: Sub-polynomial divisor bound -/

section DivisorBound

/-- Sub-polynomial upper bound on the number of divisors `d(r) = #r.divisors`: for every `ε > 0`,
`#r.divisors ≤ Nat.divisorRpowBoundConst ε * r ^ ε` for all `r : ℕ`. -/
theorem card_divisors_le_const_mul_rpow {ε : ℝ} (hε : 0 < ε) (r : ℕ) :
    (#r.divisors : ℝ) ≤ Nat.divisorRpowBoundConst ε * (r : ℝ) ^ ε :=
  Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε r

end DivisorBound

/-! ### Running Example ($n = 13$, $\lambda = 2$, $c = 5$) -/

section RunningExample

/-- Primality certificate for `13` used over `ZMod 13`. -/
scoped instance instFactPrimeThirteen : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- The primitive root `λ = 2` in `(ZMod 13)ˣ`. -/
def unitTwo13 : (ZMod 13)ˣ := ZMod.unitOfCoprime 2 (by decide)

theorem unitTwo13_def : unitTwo13 = ZMod.unitOfCoprime 2 (by decide) := by
  rw [unitTwo13]

@[simp, grind =]
theorem val_unitTwo13 : (unitTwo13 : ZMod 13) = 2 := by
  rw [unitTwo13, ZMod.coe_unitOfCoprime]
  rfl

/-- The unit `c = 5` in `(ZMod 13)ˣ`. -/
def unitFive13 : (ZMod 13)ˣ := ZMod.unitOfCoprime 5 (by decide)

theorem unitFive13_def : unitFive13 = ZMod.unitOfCoprime 5 (by decide) := by
  rw [unitFive13]

@[simp, grind =]
theorem val_unitFive13 : (unitFive13 : ZMod 13) = 5 := by
  rw [unitFive13, ZMod.coe_unitOfCoprime]
  rfl

/-- In `(ZMod 13)ˣ`, `λ = 2` is a generator of order `12 = 13 - 1`. -/
theorem orderOf_unitTwo13 : orderOf unitTwo13 = 12 := by
  rw [← orderOf_units, val_unitTwo13, orderOf_eq_iff (by decide)]
  refine ⟨by decide, fun m hm1 hm2 ↦ ?_⟩
  interval_cases m <;> decide

/-- In `(ZMod 13)ˣ`, `c = 5` has multiplicative order `4`. -/
theorem orderOf_unitFive13 : orderOf unitFive13 = 4 := by
  rw [← orderOf_units, val_unitFive13, orderOf_eq_iff (by decide)]
  refine ⟨by decide, fun m hm1 hm2 ↦ ?_⟩
  interval_cases m <;> decide

/-- With respect to `λ = 2` in `(ZMod 13)ˣ`, `log_2(5) = 9`. -/
theorem dlog_unitFive13 : dlog orderOf_unitTwo13 unitFive13 = 9 := by
  rw [dlog_eq_iff orderOf_unitTwo13]
  refine ⟨by decide, ?_⟩
  ext
  rw [Units.val_pow_eq_pow_val, val_unitTwo13, val_unitFive13]
  decide

/-- For `n = 13` and `c = 5`, `gcd((13 - 1) / o(5), (13 - 1) / 2) = gcd(3, 6) = 3`. -/
theorem gcd_runningExample13 :
    Nat.gcd ((13 - 1) / orderOf unitFive13) ((13 - 1) / 2) = 3 := by
  rw [orderOf_unitFive13]
  decide

end RunningExample

end Papers.arxiv_2011_09936
