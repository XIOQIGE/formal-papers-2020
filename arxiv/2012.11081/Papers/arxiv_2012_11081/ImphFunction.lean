module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mizan R. Khan, Riaz R. Khan, "To count
   clean triangles we count on $imph(n)$", arXiv:2012.11081, https://arxiv.org/abs/2012.11081.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11081.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factorization.Basic

import Mathlib.Algebra.BigOperators.Finprod

/-!
# The Arithmetic Function `imph` (Section 3.1)

This module formalizes Section 3.1 of Mizan R. Khan and Riaz R. Khan, *"To count clean triangles
we count on $imph(n)$"* (`arXiv:2012.11081`):

1. **Modular unit characterization**: `ipEquivUnits` and `imph_eq_card_units`, identifying
   `ipFinset n` with `{ u : ZMod n // IsUnit u ∧ IsUnit (u - 1) }`.
2. **Multiplicativity via CRT**: `ipMulEquiv`, `imph_mul_of_coprime`, and
   `imphFn_isMultiplicative`, proved using `ZMod.chineseRemainder`.
3. **Prime-power and factorization formulas**: `imph_prime_pow`, `imph_two_pow`, `imph_prime`,
   `imph_eq_prod_primeFactors`, `imph_cast_rat_eq_mul_prod`, and `imph_cast_real_eq_mul_prod`.
4. **Parity characterizations**: `imph_eq_zero_of_even`, `imph_pos_of_odd`, `imph_eq_zero_iff`,
   and `imph_pos_iff`.

## Source correspondence

* `main.tex` (`arXiv:2012.11081`, Section 3.1):
  - Lemma (, `main.tex:267-275`): `ipMulEquiv`, `imph_mul_of_coprime`,
    `imphFn_isMultiplicative`.
  - Lemma (`main.tex:280-294`, ): `imph_two_pow`, `imph_prime_pow`,
    `imph_prime`, `imph_eq_prod_primeFactors`, `imph_cast_rat_eq_mul_prod`,
    `imph_cast_real_eq_mul_prod`.

## Formalization Notes

None for the declarations in this module.
-/

public section

namespace Papers.arxiv_2012_11081

/-! ### Unit Characterization of `IP(n)` -/

section UnitCharacterization

private lemma zmod_rep_mem_ipFinset {n : ℕ} [NeZero n] {u : ZMod n}
    (hu : IsUnit u) (hu1 : IsUnit (u - 1)) :
    (if u = 0 then n else u.val) ∈ ipFinset n := by
  rw [mem_ipFinset]
  have hy_pos : 1 ≤ if u = 0 then n else u.val := by
    split_ifs with h
    · exact NeZero.pos n
    · exact ZMod.val_pos.mpr h
  have hy_le : (if u = 0 then n else u.val) ≤ n := by
    split_ifs
    · exact le_rfl
    · exact (ZMod.val_lt u).le
  have hy_cast : ((if u = 0 then n else u.val : ℕ) : ZMod n) = u := by
    split_ifs with h
    · simp [h]
    · exact ZMod.natCast_zmod_val u
  have hcop1 : Nat.Coprime ((if u = 0 then n else u.val) - 1) n := by
    rw [← ZMod.isUnit_iff_coprime, Nat.cast_sub hy_pos, Nat.cast_one, hy_cast]
    exact hu1
  have hcop0 : Nat.Coprime (if u = 0 then n else u.val) n := by
    rw [← ZMod.isUnit_iff_coprime, hy_cast]
    exact hu
  exact ⟨hy_pos, hy_le, hcop1, hcop0⟩

private lemma zmod_cast_sub_one_isUnit {n x : ℕ} (hx : x ∈ ipFinset n) :
    IsUnit (x : ZMod n) ∧ IsUnit ((x : ZMod n) - 1) := by
  rw [mem_ipFinset] at hx
  rcases hx with ⟨hx1, _, hcop1, hcop0⟩
  refine ⟨(ZMod.isUnit_iff_coprime x n).mpr hcop0, ?_⟩
  rw [← Nat.cast_one, ← Nat.cast_sub hx1]
  exact (ZMod.isUnit_iff_coprime (x - 1) n).mpr hcop1

/-- Equivalence between `ipFinset n` and `{ u : ZMod n // IsUnit u ∧ IsUnit (u - 1) }` for
`n ≠ 0`. -/
def ipEquivUnits (n : ℕ) [NeZero n] :
    ipFinset n ≃ { u : ZMod n // IsUnit u ∧ IsUnit (u - 1) } where
  toFun x := ⟨(x : ZMod n), zmod_cast_sub_one_isUnit x.2⟩
  invFun u := ⟨if (u : ZMod n) = 0 then n else (u : ZMod n).val,
    zmod_rep_mem_ipFinset u.2.1 u.2.2⟩
  left_inv x := by
    ext
    have hx := (mem_ipFinset).mp x.2
    by_cases h : ((x : ℕ) : ZMod n) = 0
    · have hdvd : n ∣ (x : ℕ) := (ZMod.natCast_eq_zero_iff (x : ℕ) n).mp h
      have hxn : (x : ℕ) = n := Nat.le_antisymm hx.2.1 (Nat.le_of_dvd hx.1 hdvd)
      simp [hxn]
    · have hlt : (x : ℕ) < n := by
        refine lt_of_le_of_ne hx.2.1 ?_
        intro heq
        exact h (by simp [heq])
      simp [h, ZMod.val_natCast_of_lt hlt]
  right_inv u := by
    ext
    by_cases h : (u : ZMod n) = 0
    · simp [h]
    · simp [h]

/-- Evaluation of `ipEquivUnits n` in `ZMod n`. -/
@[simp]
theorem ipEquivUnits_apply (n : ℕ) [NeZero n] (x : ipFinset n) :
    ((ipEquivUnits n x : { u : ZMod n // IsUnit u ∧ IsUnit (u - 1) }) : ZMod n) =
      ((x : ℕ) : ZMod n) := by
  rfl

/-- Evaluation of `(ipEquivUnits n).symm` in `ℕ`. -/
theorem ipEquivUnits_symm_apply (n : ℕ) [NeZero n]
    (u : { u : ZMod n // IsUnit u ∧ IsUnit (u - 1) }) :
    ((ipEquivUnits n).symm u : ℕ) = if (u : ZMod n) = 0 then n else (u : ZMod n).val := by
  rfl

/-- Casting `(ipEquivUnits n).symm u` back to `ZMod n` recovers `u`. -/
@[simp]
theorem ipEquivUnits_symm_cast (n : ℕ) [NeZero n]
    (u : { u : ZMod n // IsUnit u ∧ IsUnit (u - 1) }) :
    (((ipEquivUnits n).symm u : ℕ) : ZMod n) = (u : ZMod n) := by
  rw [ipEquivUnits_symm_apply]
  split_ifs with h
  · simp [h]
  · simp

/-- For `n ≠ 0`, `imph n` is the cardinality of `{ u : ZMod n // IsUnit u ∧ IsUnit (u - 1) }`. -/
theorem imph_eq_card_units (n : ℕ) [NeZero n] :
    imph n = Fintype.card { u : ZMod n // IsUnit u ∧ IsUnit (u - 1) } := by
  rw [imph_def, ← Fintype.card_coe (ipFinset n)]
  exact Fintype.card_congr (ipEquivUnits n)

end UnitCharacterization

/-! ### Multiplicativity via the Chinese Remainder Theorem (`main.tex:267-275`) -/

section Multiplicativity

private lemma ringEquiv_isUnit_iff {R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) (x : R) : IsUnit (e x) ↔ IsUnit x :=
  ⟨fun h ↦ by simpa using h.map e.symm.toRingHom, fun h ↦ h.map e.toRingHom⟩

private def crtUnitsEquiv {m n : ℕ} (hcop : m.Coprime n) :
    { u : ZMod (m * n) // IsUnit u ∧ IsUnit (u - 1) } ≃
      { u : ZMod m // IsUnit u ∧ IsUnit (u - 1) } ×
      { v : ZMod n // IsUnit v ∧ IsUnit (v - 1) } where
  toFun u :=
    let e := ZMod.chineseRemainder hcop
    have h0 : IsUnit (e u.1) := (ringEquiv_isUnit_iff e u.1).mpr u.2.1
    have h1 : IsUnit (e u.1 - 1) := by
      rw [← map_one e, ← map_sub e]
      exact (ringEquiv_isUnit_iff e (u.1 - 1)).mpr u.2.2
    (⟨(e u.1).1, (Prod.isUnit_iff.mp h0).1, (Prod.isUnit_iff.mp h1).1⟩,
     ⟨(e u.1).2, (Prod.isUnit_iff.mp h0).2, (Prod.isUnit_iff.mp h1).2⟩)
  invFun p :=
    let e := ZMod.chineseRemainder hcop
    ⟨e.symm (p.1.1, p.2.1),
      (ringEquiv_isUnit_iff e.symm (p.1.1, p.2.1)).mpr (Prod.isUnit_iff.mpr ⟨p.1.2.1, p.2.2.1⟩),
      by
        rw [← map_one e.symm, ← map_sub e.symm]
        exact (ringEquiv_isUnit_iff e.symm ((p.1.1, p.2.1) - 1)).mpr
          (Prod.isUnit_iff.mpr ⟨p.1.2.2, p.2.2.2⟩)⟩
  left_inv u := by
    ext
    exact (ZMod.chineseRemainder hcop).symm_apply_apply u.1
  right_inv p := by
    ext <;> simp

/-- The CRT bijection `IP(m * n) ≃ IP(m) × IP(n)` for coprime positive integers
(`main.tex:272-274`). -/
def ipMulEquiv {m n : ℕ} [NeZero m] [NeZero n] (hcop : m.Coprime n) :
    ipFinset (m * n) ≃ ipFinset m × ipFinset n :=
  (ipEquivUnits (m * n)).trans
    ((crtUnitsEquiv hcop).trans ((ipEquivUnits m).symm.prodCongr (ipEquivUnits n).symm))

/-- The first coordinate of `ipMulEquiv hcop x` is congruent to `x` modulo `m`. -/
theorem ipMulEquiv_fst_cast {m n : ℕ} [NeZero m] [NeZero n] (hcop : m.Coprime n)
    (x : ipFinset (m * n)) :
    (((ipMulEquiv hcop x).1 : ℕ) : ZMod m) = ((x : ℕ) : ZMod m) := by
  have hfst : (ipMulEquiv hcop x).1 =
      (ipEquivUnits m).symm (crtUnitsEquiv hcop (ipEquivUnits (m * n) x)).1 := by
    rfl
  have hcrt : ((crtUnitsEquiv hcop (ipEquivUnits (m * n) x)).1 : ZMod m) =
      (ZMod.chineseRemainder hcop ((x : ℕ) : ZMod (m * n))).1 := by
    rfl
  rw [hfst, ipEquivUnits_symm_cast, hcrt]
  have hmap : ZMod.chineseRemainder hcop ((x : ℕ) : ZMod (m * n)) =
      (((x : ℕ) : ZMod m), ((x : ℕ) : ZMod n)) := by
    rw [map_natCast]
    rfl
  exact congrArg Prod.fst hmap

/-- The second coordinate of `ipMulEquiv hcop x` is congruent to `x` modulo `n`. -/
theorem ipMulEquiv_snd_cast {m n : ℕ} [NeZero m] [NeZero n] (hcop : m.Coprime n)
    (x : ipFinset (m * n)) :
    (((ipMulEquiv hcop x).2 : ℕ) : ZMod n) = ((x : ℕ) : ZMod n) := by
  have hsnd : (ipMulEquiv hcop x).2 =
      (ipEquivUnits n).symm (crtUnitsEquiv hcop (ipEquivUnits (m * n) x)).2 := by
    rfl
  have hcrt : ((crtUnitsEquiv hcop (ipEquivUnits (m * n) x)).2 : ZMod n) =
      (ZMod.chineseRemainder hcop ((x : ℕ) : ZMod (m * n))).2 := by
    rfl
  rw [hsnd, ipEquivUnits_symm_cast, hcrt]
  have hmap : ZMod.chineseRemainder hcop ((x : ℕ) : ZMod (m * n)) =
      (((x : ℕ) : ZMod m), ((x : ℕ) : ZMod n)) := by
    rw [map_natCast]
    rfl
  exact congrArg Prod.snd hmap

/-- `imph` is multiplicative on coprime natural numbers
(, `main.tex:267-275`). -/
theorem imph_mul_of_coprime {m n : ℕ} (hcop : m.Coprime n) :
    imph (m * n) = imph m * imph n := by
  by_cases hm : m = 0
  · subst hm; simp
  by_cases hn : n = 0
  · subst hn; simp
  have : NeZero m := ⟨hm⟩
  have : NeZero n := ⟨hn⟩
  rw [imph_eq_card_units (m * n), imph_eq_card_units m, imph_eq_card_units n,
    Fintype.card_congr (crtUnitsEquiv hcop), Fintype.card_prod]

/-- `imphFn` is a multiplicative arithmetic function (, `main.tex:267-275`). -/
theorem imphFn_isMultiplicative : imphFn.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simpa only [imphFn_apply] using imph_one, fun _ _ hcop ↦ ?_⟩
  simpa only [imphFn_apply] using imph_mul_of_coprime hcop

end Multiplicativity

/-! ### Prime Powers, Factorization Product, and Parity (`main.tex:280-294`) -/

section PrimePowersAndProduct

private lemma isUnit_zmod_pow_iff {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (u : ZMod (p ^ k)) :
    IsUnit u ↔ ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hk)) (ZMod p) u ≠ 0 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val u]
  rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp hk]
  conv_rhs => rw [← ZMod.natCast_zmod_val u, map_natCast, ne_eq, ZMod.natCast_eq_zero_iff]

private def primePowUnitsEquiv {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    { u : ZMod (p ^ k) // IsUnit u ∧ IsUnit (u - 1) } ≃
      { a : ZMod p // a ≠ 0 ∧ a ≠ 1 } × Fin (p ^ (k - 1)) :=
  let π : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hk)) (ZMod p)
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpk : p ^ k = p * p ^ (k - 1) := by
    calc
      p ^ k = p ^ ((k - 1) + 1) := by rw [Nat.sub_add_cancel hk]
      _ = p ^ (k - 1) * p := pow_succ p (k - 1)
      _ = p * p ^ (k - 1) := mul_comm _ _
  { toFun := fun u ↦
      have h0 : π u.1 ≠ 0 := (isUnit_zmod_pow_iff hp hk u.1).mp u.2.1
      have h1 : π u.1 ≠ 1 := by
        have hsub := (isUnit_zmod_pow_iff hp hk (u.1 - 1)).mp u.2.2
        rw [map_sub, map_one, sub_ne_zero] at hsub
        exact hsub
      have hdiv : u.1.val / p < p ^ (k - 1) := by
        refine Nat.div_lt_of_lt_mul ?_
        rw [← hpk]
        exact ZMod.val_lt u.1
      (⟨π u.1, h0, h1⟩, ⟨u.1.val / p, hdiv⟩)
    invFun := fun ab ↦
      have hlt : ab.1.1.val + p * ab.2.val < p ^ k := by
        have h1 : ab.1.1.val < p := ZMod.val_lt ab.1.1
        have h2 : ab.2.val + 1 ≤ p ^ (k - 1) := ab.2.isLt
        calc
          ab.1.1.val + p * ab.2.val < p + p * ab.2.val := Nat.add_lt_add_right h1 _
          _ = p * (ab.2.val + 1) := by ring
          _ ≤ p * p ^ (k - 1) := Nat.mul_le_mul_left p h2
          _ = p ^ k := hpk.symm
      have hπ : π ((ab.1.1.val + p * ab.2.val : ℕ) : ZMod (p ^ k)) = ab.1.1 := by
        rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
          ZMod.natCast_self, zero_mul, add_zero]
      have hu0 : IsUnit ((ab.1.1.val + p * ab.2.val : ℕ) : ZMod (p ^ k)) := by
        rw [isUnit_zmod_pow_iff hp hk, hπ]
        exact ab.1.2.1
      have hu1 : IsUnit (((ab.1.1.val + p * ab.2.val : ℕ) : ZMod (p ^ k)) - 1) := by
        rw [isUnit_zmod_pow_iff hp hk, map_sub, map_one, hπ, sub_ne_zero]
        exact ab.1.2.2
      ⟨((ab.1.1.val + p * ab.2.val : ℕ) : ZMod (p ^ k)), hu0, hu1⟩
    left_inv := fun u ↦ by
      apply Subtype.ext
      dsimp only
      have hπ_val : (π u.1).val = u.1.val % p := by
        conv_lhs => rw [← ZMod.natCast_zmod_val u.1, map_natCast, ZMod.val_natCast]
      rw [hπ_val, Nat.mod_add_div, ZMod.natCast_zmod_val]
    right_inv := fun ab ↦ by
      refine Prod.ext (Subtype.ext ?_) (Fin.ext ?_) <;> dsimp only
      · rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
          ZMod.natCast_self, zero_mul, add_zero]
      · have hlt : ab.1.1.val + p * ab.2.val < p ^ k := by
          have h1 : ab.1.1.val < p := ZMod.val_lt ab.1.1
          have h2 : ab.2.val + 1 ≤ p ^ (k - 1) := ab.2.isLt
          calc
            ab.1.1.val + p * ab.2.val < p + p * ab.2.val := Nat.add_lt_add_right h1 _
            _ = p * (ab.2.val + 1) := by ring
            _ ≤ p * p ^ (k - 1) := Nat.mul_le_mul_left p h2
            _ = p ^ k := hpk.symm
        rw [ZMod.val_natCast_of_lt hlt, Nat.add_mul_div_left _ _ hp.pos,
          Nat.div_eq_of_lt (ZMod.val_lt ab.1.1), zero_add] }

private lemma card_zmod_ne_zero_ne_one {p : ℕ} [NeZero p] (hp : p.Prime) :
    Fintype.card { a : ZMod p // a ≠ 0 ∧ a ≠ 1 } = p - 2 := by
  have hne : (0 : ZMod p) ≠ 1 := by
    intro h
    exact hp.ne_one (ZMod.one_eq_zero_iff.mp h.symm)
  have heq : Fintype.card { a : ZMod p // a ≠ 0 ∧ a ≠ 1 } =
      ((Finset.univ : Finset (ZMod p)) \ {0, 1}).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext a
    simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
    Finset.card_pair hne]

/-- Prime-power evaluation `imph(p^k) = p^(k - 1) * (p - 2)` for `p` prime and `1 ≤ k`
(, `main.tex:285-288`). -/
theorem imph_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    imph (p ^ k) = p ^ (k - 1) * (p - 2) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  rw [imph_eq_card_units (p ^ k), Fintype.card_congr (primePowUnitsEquiv hp hk),
    Fintype.card_prod, card_zmod_ne_zero_ne_one hp, Fintype.card_fin, mul_comm]

/-- For every `k ≥ 1`, `imph(2^k) = 0` (`main.tex:284`). -/
theorem imph_two_pow {k : ℕ} (hk : 1 ≤ k) : imph (2 ^ k) = 0 := by
  simpa using imph_prime_pow Nat.prime_two hk

/-- For every prime `p`, `imph(p) = p - 2`. -/
theorem imph_prime {p : ℕ} (hp : p.Prime) : imph p = p - 2 := by
  simpa using imph_prime_pow hp (le_refl 1)

/-- Factorization product formula for `imph m` in `ℕ`. -/
theorem imph_eq_prod_primeFactors (m : ℕ) :
    imph m =
      if m = 0 then 0 else ∏ p ∈ m.primeFactors, p ^ (m.factorization p - 1) * (p - 2) := by
  by_cases hm : m = 0
  · subst hm; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm, ← imphFn_apply,
      imphFn_isMultiplicative.multiplicative_factorization imphFn hm,
      Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hk : 1 ≤ m.factorization p :=
      hp_prime.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hp)
    rw [imphFn_apply]
    exact imph_prime_pow hp_prime hk

/-- Rational product formula `imph(m) = m * ∏ p ∈ m.primeFactors, (1 - 2 / p)` for `1 ≤ m`
(`main.tex:289-294`). -/
theorem imph_cast_rat_eq_mul_prod {m : ℕ} (hm : 1 ≤ m) :
    (imph m : ℚ) = (m : ℚ) * ∏ p ∈ m.primeFactors, (1 - 2 / (p : ℚ)) := by
  have hm0 : m ≠ 0 := by omega
  rw [imph_eq_prod_primeFactors, ite_eq_right_iff.mpr fun h ↦ absurd h hm0, Nat.cast_prod]
  have hterm :
      (∏ p ∈ m.primeFactors, ((p ^ (m.factorization p - 1) * (p - 2) : ℕ) : ℚ)) =
        ∏ p ∈ m.primeFactors, ((p : ℚ) ^ m.factorization p * (1 - 2 / (p : ℚ))) := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hk : 1 ≤ m.factorization p :=
      hp_prime.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hp)
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp_prime.two_le, Nat.cast_ofNat]
    conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    field_simp [hp0]
  rw [hterm, Finset.prod_mul_distrib]
  congr 1
  have hfac := congrArg (Nat.cast (R := ℚ)) (Nat.prod_primeFactors_pow_factorization hm0)
  simpa only [Nat.cast_prod, Nat.cast_pow] using hfac.symm

/-- Real product formula `imph(m) = m * ∏ p ∈ m.primeFactors, (1 - 2 / p)` for `1 ≤ m`
(`main.tex:289-294`). -/
theorem imph_cast_real_eq_mul_prod {m : ℕ} (hm : 1 ≤ m) :
    (imph m : ℝ) = (m : ℝ) * ∏ p ∈ m.primeFactors, (1 - 2 / (p : ℝ)) := by
  have hq := congrArg (Rat.cast (K := ℝ)) (imph_cast_rat_eq_mul_prod hm)
  push_cast at hq
  exact hq

/-- `imph(n) = 0` for every even `n : ℕ`. -/
theorem imph_eq_zero_of_even {n : ℕ} (hn : Even n) : imph n = 0 := by
  by_cases hn0 : n = 0
  · subst hn0; exact imph_zero
  · rw [imph_eq_prod_primeFactors, ite_eq_right_iff.mpr fun h ↦ absurd h hn0]
    refine Finset.prod_eq_zero
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp hn, hn0⟩) ?_
    simp

/-- `0 < imph(n)` for every odd `n : ℕ`. -/
theorem imph_pos_of_odd {n : ℕ} (hn : Odd n) : 0 < imph n := by
  have hn0 : n ≠ 0 := hn.pos.ne'
  rw [imph_eq_prod_primeFactors, ite_eq_right_iff.mpr fun h ↦ absurd h hn0]
  refine Finset.prod_pos fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hp_ne_two : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr hp_dvd)
  have hp_gt_two : 2 < p := lt_of_le_of_ne hp_prime.two_le hp_ne_two.symm
  exact Nat.mul_pos (pow_pos hp_prime.pos _) (Nat.sub_pos_of_lt hp_gt_two)

/-- `imph(n) = 0` if and only if `n` is even. -/
@[simp]
theorem imph_eq_zero_iff {n : ℕ} : imph n = 0 ↔ Even n := by
  refine ⟨fun h ↦ ?_, imph_eq_zero_of_even⟩
  rcases Nat.even_or_odd n with he | ho
  · exact he
  · exact absurd h (imph_pos_of_odd ho).ne'

/-- `0 < imph(n)` if and only if `n` is odd. -/
@[simp]
theorem imph_pos_iff {n : ℕ} : 0 < imph n ↔ Odd n := by
  rw [Nat.pos_iff_ne_zero, ne_eq, imph_eq_zero_iff, Nat.not_even_iff_odd]

end PrimePowersAndProduct

end Papers.arxiv_2012_11081
