module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoming Sun, Yuan Sun, Jiaheng Wang, Kewen
   Wu, Zhiyu Xia, and Yufan Zheng, "On the Degree of Boolean Functions as Polynomials over
   $\mathbb{Z}_{m}$", lipics-icalp-2020-100, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2020.100.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2020_100.Basics
public import Mathlib.Data.Nat.Totient

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mahler Expansion, Wilson's Prime-Power Bounds, and `MOD` Functions

This module formalizes Section 2.2 (Mahler expansion and Wilson's lemma) and Section 2.3
(`MOD` functions and their Mahler coefficients over `ZMod (p ^ k)`) of `lipics-icalp-2020-100`:

- Forward difference operator `fwdDiff` and polynomial operator calculus on `ℕ → ℤ`.
- Theorem 2.9: Existence and uniqueness of the Mahler expansion over `ZMod m`.
- Fact 2.10: `modDegree m f` equals the largest `ℓ ≤ n` with nonzero `ℓ`-th Mahler coefficient.
- Example 2.11: Mahler expansion of `x₀ ∨ x₁` over `ZMod 5`.
- Theorem 2.12 (Wilson's Lemma 1): Degree upper bound and `p`-adic divisibility of Mahler
  coefficients for `p ^ t`-periodic symmetric functions (together with a counterexample witness
  for zero-padded indices `ℓ > n`).
- Theorem 2.13 (Wilson's Theorem 10): Exact leading Mahler coefficient modulo `p ^ k` and exact
  degree `d = (k - 1) * φ(p ^ t) + p ^ t - 1` of `MOD_n^{0, p ^ t}`.
- Equation (1) and Corollary 2.14: Generalized binomial shift formula for `MOD_n^{a, p ^ t}` and
  its exact modulo-`p ^ k` degree.
-/

public section

namespace Papers.lipics_icalp_2020_100

open Cslib Cslib.BitString Finset Polynomial

/-! ### Forward difference operator and polynomial calculus on `ℕ → ℤ` -/

/-- Forward difference operator `(Δ F)(a) = F(a + 1) - F(a)`. -/
@[expose] def fwdDiff (F : ℕ → ℤ) (a : ℕ) : ℤ :=
  F (a + 1) - F a

/-- Forward difference as a `ℤ`-linear endomorphism of `ℕ → ℤ`. -/
def fwdDiffLin : Module.End ℤ (ℕ → ℤ) where
  toFun := fwdDiff
  map_add' F G := by funext a; simp [fwdDiff]; ring
  map_smul' c F := by funext a; simp [fwdDiff]; ring

/-- Action of a polynomial `P ∈ ℤ[X]` on `ℕ → ℤ` via `X ↦ Δ`. -/
noncomputable def polyOp (P : ℤ[X]) : Module.End ℤ (ℕ → ℤ) :=
  Polynomial.aeval fwdDiffLin P

lemma polyOp_one (F : ℕ → ℤ) : polyOp 1 F = F := by
  simp [polyOp]

lemma polyOp_X (F : ℕ → ℤ) : polyOp X F = fwdDiff F := by
  simp [polyOp, fwdDiffLin]

lemma polyOp_C (c : ℤ) (F : ℕ → ℤ) (a : ℕ) : polyOp (C c) F a = c * F a := by
  simp [polyOp]

lemma polyOp_add (P Q : ℤ[X]) (F : ℕ → ℤ) : polyOp (P + Q) F = polyOp P F + polyOp Q F := by
  simp [polyOp]

lemma polyOp_sub (P Q : ℤ[X]) (F : ℕ → ℤ) : polyOp (P - Q) F = polyOp P F - polyOp Q F := by
  simp [polyOp]

lemma polyOp_mul (P Q : ℤ[X]) (F : ℕ → ℤ) : polyOp (P * Q) F = polyOp P (polyOp Q F) := by
  simp [polyOp]

lemma polyOp_X_pow (k : ℕ) (F : ℕ → ℤ) : polyOp (X ^ k) F = fwdDiff^[k] F := by
  induction k with
  | zero => simp [polyOp]
  | succ k ih =>
    rw [pow_succ', polyOp_mul, polyOp_X, ih, Function.iterate_succ_apply']

lemma polyOp_one_add_X (F : ℕ → ℤ) (a : ℕ) : polyOp (1 + X) F a = F (a + 1) := by
  simp [polyOp_add, polyOp_one, polyOp_X, fwdDiff]

lemma polyOp_one_add_X_pow (m : ℕ) (F : ℕ → ℤ) (a : ℕ) :
    polyOp ((1 + X) ^ m) F a = F (a + m) := by
  induction m generalizing a with
  | zero => simp [polyOp]
  | succ m ih =>
    rw [pow_succ', polyOp_mul, polyOp_one_add_X, ih]
    congr 1; omega

lemma polyOp_sum {ι : Type*} (s : Finset ι) (P : ι → ℤ[X]) (F : ℕ → ℤ) (a : ℕ) :
    polyOp (∑ i ∈ s, P i) F a = ∑ i ∈ s, polyOp (P i) F a := by
  simp [polyOp, map_sum, LinearMap.sum_apply, Finset.sum_apply]

lemma polyOp_dvd {d : ℤ} {F : ℕ → ℤ} (hF : ∀ a, d ∣ F a) (P : ℤ[X]) (a : ℕ) :
    d ∣ polyOp P F a := by
  induction P using Polynomial.induction_on' generalizing a with
  | add p q hp hq =>
    rw [polyOp_add, Pi.add_apply]
    exact dvd_add (hp a) (hq a)
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, polyOp_mul, polyOp_C]
    refine dvd_mul_of_dvd_right ?_ c
    rw [polyOp_X_pow]
    induction n generalizing a with
    | zero => exact hF a
    | succ n ihn =>
      rw [Function.iterate_succ_apply']
      exact dvd_sub (ihn (a + 1)) (ihn a)

lemma fwdDiff_iter_eq_sum (k : ℕ) (F : ℕ → ℤ) (a : ℕ) :
    fwdDiff^[k] F a =
      ∑ i ∈ range (k + 1), (-1 : ℤ) ^ (k - i) * (k.choose i : ℤ) * F (a + i) := by
  have hpoly : (X : ℤ[X]) ^ k =
      ∑ i ∈ range (k + 1), C ((-1 : ℤ) ^ (k - i) * (k.choose i : ℤ)) * (1 + X) ^ i := by
    have h1 : (X : ℤ[X]) = (1 + X) + (-1) := by ring
    conv_lhs => rw [h1, add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  rw [← polyOp_X_pow, hpoly, polyOp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polyOp_mul, polyOp_C, polyOp_one_add_X_pow]

lemma sum_choose_mul_fwdDiff_iter (t : ℕ) (F : ℕ → ℤ) :
    ∑ j ∈ range (t + 1), (t.choose j : ℤ) * fwdDiff^[j] F 0 = F t := by
  have hpoly : ((1 + X : ℤ[X]) ^ t) =
      ∑ j ∈ range (t + 1), C (t.choose j : ℤ) * X ^ j := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_comm]
  have h := congrArg (fun P => polyOp P F 0) hpoly
  rw [polyOp_one_add_X_pow, zero_add, polyOp_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [polyOp_mul, polyOp_C, polyOp_X_pow]

lemma fwdDiff_iter_eq_of_eq_on {F G : ℕ → ℤ} {k : ℕ} (h : ∀ i ≤ k, F i = G i) :
    fwdDiff^[k] F 0 = fwdDiff^[k] G 0 := by
  rw [fwdDiff_iter_eq_sum, fwdDiff_iter_eq_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [zero_add, h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

/-! ### Mahler expansion (Theorem 2.9), Fact 2.10, and Example 2.11 -/

/-- Zero-padded univariate integer values of a Boolean function `f` on `n` bits. -/
@[expose] def paddedUnivariate {n : ℕ} (f : BooleanFunction n) (t : ℕ) : ℤ :=
  if t ≤ n then bitVal ℤ (univariate f t) else 0

/-- The `j`-th integer Mahler coefficient of `f` (zero-padded above `n`). -/
@[expose] def mahlerCoeffZ {n : ℕ} (f : BooleanFunction n) (j : ℕ) : ℤ :=
  fwdDiff^[j] (paddedUnivariate f) 0

/-- The `j`-th Mahler coefficient of `f` over `ZMod m` (Theorem 2.9). -/
@[expose] def mahlerCoeff (m : ℕ) {n : ℕ} (f : BooleanFunction n) (j : ℕ) : ZMod m :=
  (mahlerCoeffZ f j : ZMod m)

lemma mahlerCoeffZ_eval {n : ℕ} (f : BooleanFunction n) {d t : ℕ} (htd : t ≤ d) :
    ∑ j ∈ range (d + 1), mahlerCoeffZ f j * (t.choose j : ℤ) = paddedUnivariate f t := by
  have hsum := sum_choose_mul_fwdDiff_iter t (paddedUnivariate f)
  rw [← hsum]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ htd)) (fun j _ hj => ?_) |>.trans
    (Finset.sum_congr rfl fun j _ => mul_comm _ _)
  have hlt : t < j := by
    rw [Finset.mem_range] at hj
    omega
  simp [Nat.choose_eq_zero_of_lt hlt]

/-- **Theorem 2.9 (Mahler expansion)**: For any symmetric Boolean function `f` on `n` bits and
`d = max n (m - 1)`, there is a unique sequence `α : Fin (d + 1) → ZMod m` whose binomial
expansion equals `F(t)` on `0 ≤ t ≤ n` and `0` on `n < t ≤ d`. -/
theorem existsUnique_mahler_expansion (m : ℕ) {n : ℕ} (f : BooleanFunction n) :
    let d := max n (m - 1)
    ∃! α : Fin (d + 1) → ZMod m,
      ∀ t : Fin (d + 1),
        ∑ j : Fin (d + 1), α j * ((t.1.choose j.1 : ℕ) : ZMod m) =
          if t.1 ≤ n then bitVal (ZMod m) (univariate f t.1) else 0 := by
  intro d
  have hα_eval : ∀ t : ℕ, t ≤ d →
      ∑ j ∈ range (d + 1), mahlerCoeff m f j * ((t.choose j : ℕ) : ZMod m) =
        if t ≤ n then bitVal (ZMod m) (univariate f t) else 0 := by
    intro t ht
    have hZ := mahlerCoeffZ_eval f ht
    have hcast := congrArg (Int.cast : ℤ → ZMod m) hZ
    push_cast at hcast
    rw [show (∑ j ∈ range (d + 1), mahlerCoeff m f j * ((t.choose j : ℕ) : ZMod m)) =
      ∑ j ∈ range (d + 1), (mahlerCoeffZ f j : ZMod m) * ((t.choose j : ℕ) : ZMod m) from rfl,
      hcast, paddedUnivariate]
    split_ifs <;> simp [bitVal]
  refine ⟨fun j => mahlerCoeff m f j.1, ?_, ?_⟩
  · intro t
    rw [Fin.sum_univ_eq_sum_range (fun j => mahlerCoeff m f j * ((t.1.choose j : ℕ) : ZMod m))]
    exact hα_eval t.1 (Nat.le_of_lt_succ t.2)
  · intro β hβ
    have hagree : ∀ t : ℕ, (ht : t < d + 1) → β ⟨t, ht⟩ = mahlerCoeff m f t := by
      intro t
      induction t using Nat.strongRecOn with
      | ind t ih =>
        intro ht
        have hβt := hβ ⟨t, ht⟩
        have hαt : ∑ j : Fin (d + 1),
            mahlerCoeff m f j.1 * ((t.choose j.1 : ℕ) : ZMod m) =
            if t ≤ n then bitVal (ZMod m) (univariate f t) else 0 := by
          rw [Fin.sum_univ_eq_sum_range (fun j => mahlerCoeff m f j * ((t.choose j : ℕ) : ZMod m))]
          exact hα_eval t (Nat.le_of_lt_succ ht)
        have hdiff : ∑ j : Fin (d + 1),
            (β j - mahlerCoeff m f j.1) * ((t.choose j.1 : ℕ) : ZMod m) = 0 := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, hβt, hαt, sub_self]
        rw [Finset.sum_eq_single ⟨t, ht⟩] at hdiff
        · exact sub_eq_zero.mp (by simpa using hdiff)
        · intro j _ hjt
          by_cases hlt : j.1 < t
          · rw [ih j.1 hlt j.2, sub_self, zero_mul]
          · have hgt : t < j.1 := by
              have hne : j.1 ≠ t := fun h => hjt (Fin.ext h)
              omega
            simp [Nat.choose_eq_zero_of_lt hgt]
        · intro h; exact absurd (Finset.mem_univ _) h
    funext j
    exact hagree j.1 j.2

/-- For a symmetric function `f`, the subset Möbius coefficient on any set `S` equals the
`#S`-th Mahler coefficient `mahlerCoeffZ f #S`. -/
lemma mobiusCoeff_eq_mahlerCoeffZ {n : ℕ} {f : BooleanFunction n} (hf : IsSymmetric f)
    (S : Finset (Fin n)) :
    mobiusCoeff ℤ f S = mahlerCoeffZ f #S := by
  classical
  rw [mobiusCoeff_eq, mahlerCoeffZ, fwdDiff_iter_eq_sum]
  have hcardS : #S ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  have hpart :
      ∑ T ∈ S.powerset, (-1 : ℤ) ^ (#S - #T) •
          bitVal ℤ (f fun i => decide (i ∈ T)) =
      ∑ i ∈ range (#S + 1),
        ∑ T ∈ S.powerset.filter (fun T => #T = i),
          (-1 : ℤ) ^ (#S - #T) * bitVal ℤ (f fun i => decide (i ∈ T)) := by
    simp_rw [zsmul_eq_mul]
    exact (Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := range (#S + 1))
      (fun T hT => Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hT)))) _).symm
  rw [hpart]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiS : i ≤ #S := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hin : i ≤ n := hiS.trans hcardS
  have hfilt : S.powerset.filter (fun T => #T = i) = S.powersetCard i := by
    ext T; simp [Finset.mem_powersetCard]
  rw [hfilt]
  have hconst : ∀ T ∈ S.powersetCard i,
      (-1 : ℤ) ^ (#S - #T) * bitVal ℤ (f fun j => decide (j ∈ T)) =
        (-1 : ℤ) ^ (#S - i) * bitVal ℤ (univariate f i) := by
    intro T hT
    have hTi : #T = i := (Finset.mem_powersetCard.mp hT).2
    have hwt : weight (fun j : Fin n => decide (j ∈ T)) = i := by
      rw [weight]
      have heq : ({j : Fin n | decide (j ∈ T) = true} : Finset (Fin n)) = T := by
        ext j; simp
      rw [heq, hTi]
    rw [hTi, hf.apply_eq_univariate, hwt]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul,
    zero_add]
  simp only [paddedUnivariate, hin, ↓reduceIte]
  ring

lemma mobiusCoeff_zmod_eq_mahlerCoeff (m : ℕ) {n : ℕ} {f : BooleanFunction n}
    (hf : IsSymmetric f) (S : Finset (Fin n)) :
    mobiusCoeff (ZMod m) f S = mahlerCoeff m f #S := by
  rw [← mobiusCoeff_intCast (ZMod m) f S, mobiusCoeff_eq_mahlerCoeffZ hf S, mahlerCoeff]

/-- **Fact 2.10**: For a symmetric Boolean function `f` on `n` bits, `deg_m(f) ≤ D` if and only
if `mahlerCoeff m f ℓ = 0` for all `D < ℓ ≤ n`. -/
theorem modDegree_le_iff_mahlerCoeff (m : ℕ) {n : ℕ} {f : BooleanFunction n}
    (hf : IsSymmetric f) (D : ℕ) :
    modDegree m f ≤ D ↔ ∀ ℓ, D < ℓ → ℓ ≤ n → mahlerCoeff m f ℓ = 0 := by
  rw [modDegree_le_iff_mobiusCoeff]
  constructor
  · intro h ℓ hD hℓn
    obtain ⟨S, -, hSc⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (by simpa using hℓn)
    have h0 := h S (hSc ▸ hD)
    rwa [mobiusCoeff_zmod_eq_mahlerCoeff m hf S, hSc] at h0
  · intro h S hS
    rw [mobiusCoeff_zmod_eq_mahlerCoeff m hf S]
    exact h #S hS ((Finset.card_le_univ S).trans_eq (Fintype.card_fin n))

/-- **Fact 2.10 (supremum form)**: `deg_m(f) = max { ℓ ≤ n | α_ℓ ≢ 0 (mod m) }`. -/
theorem modDegree_eq_sup_mahlerCoeff (m : ℕ) {n : ℕ} {f : BooleanFunction n}
    (hf : IsSymmetric f) :
    modDegree m f = ((range (n + 1)).filter (fun ℓ => mahlerCoeff m f ℓ ≠ 0)).sup id := by
  refine le_antisymm ?_ ?_
  · rw [modDegree_le_iff_mahlerCoeff m hf]
    intro ℓ hgt hℓn
    by_contra hne
    have hle : ℓ ≤ ((range (n + 1)).filter (fun ℓ => mahlerCoeff m f ℓ ≠ 0)).sup id :=
      Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩)
    omega
  · refine Finset.sup_le fun ℓ hℓ => ?_
    obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hℓ
    by_contra hgt
    push Not at hgt
    exact hne ((modDegree_le_iff_mahlerCoeff m hf (modDegree m f)).mp le_rfl ℓ hgt
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)))

lemma le_modDegree_of_mahlerCoeff_ne_zero {m n ℓ : ℕ} {f : BooleanFunction n}
    (hf : IsSymmetric f) (hℓn : ℓ ≤ n) (hne : mahlerCoeff m f ℓ ≠ 0) :
    ℓ ≤ modDegree m f := by
  by_contra hlt
  push Not at hlt
  exact hne ((modDegree_le_iff_mahlerCoeff m hf (modDegree m f)).mp le_rfl ℓ hlt hℓn)

/-- **Example 2.11**: For `n = 2` and `f(x) = x₀ ∨ x₁` over `ZMod 5`, the Mahler coefficients are
`(0, 1, 4, 0, 2)` and `deg_5(f) = 2`. -/
theorem example_2_11 :
    let f : BooleanFunction 2 := fun x => x 0 || x 1
    IsSymmetric f ∧
      mahlerCoeff 5 f 0 = 0 ∧ mahlerCoeff 5 f 1 = 1 ∧ mahlerCoeff 5 f 2 = 4 ∧
      mahlerCoeff 5 f 3 = 0 ∧ mahlerCoeff 5 f 4 = 2 ∧ modDegree 5 f = 2 := by
  intro f
  have hf : IsSymmetric f := by
    intro x y hxy
    have hiff : ∀ z : BitString 2, f z = decide (0 < weight z) := by
      intro z
      simp only [f, weight, Finset.card_filter, Fin.sum_univ_two]
      cases z 0 <;> cases z 1 <;> rfl
    rw [hiff x, hiff y, hxy]
  have hu0 : paddedUnivariate f 0 = 0 := by
    simp [paddedUnivariate, univariate_eq, canonBitString_apply, f]
  have hu1 : paddedUnivariate f 1 = 1 := by
    simp [paddedUnivariate, univariate_eq, canonBitString_apply, f]
  have hu2 : paddedUnivariate f 2 = 1 := by
    simp [paddedUnivariate, univariate_eq, canonBitString_apply, f]
  have hu3 : paddedUnivariate f 3 = 0 := by simp [paddedUnivariate]
  have hu4 : paddedUnivariate f 4 = 0 := by simp [paddedUnivariate]
  have h0 : mahlerCoeff 5 f 0 = 0 := by
    simp [mahlerCoeff, mahlerCoeffZ, hu0]
  have h1 : mahlerCoeff 5 f 1 = 1 := by
    simp [mahlerCoeff, mahlerCoeffZ, fwdDiff, hu0, hu1]
  have h2 : mahlerCoeff 5 f 2 = 4 := by
    have hz : mahlerCoeffZ f 2 = -1 := by
      simp [mahlerCoeffZ, fwdDiff, hu0, hu1, hu2]
    rw [mahlerCoeff, hz]; decide
  have h3 : mahlerCoeff 5 f 3 = 0 := by
    have hz : mahlerCoeffZ f 3 = 0 := by
      simp [mahlerCoeffZ, fwdDiff, hu0, hu1, hu2, hu3]
    rw [mahlerCoeff, hz]; decide
  have h4 : mahlerCoeff 5 f 4 = 2 := by
    have hz : mahlerCoeffZ f 4 = 2 := by
      simp [mahlerCoeffZ, fwdDiff, hu0, hu1, hu2, hu3, hu4]
    rw [mahlerCoeff, hz]; decide
  refine ⟨hf, h0, h1, h2, h3, h4, ?_⟩
  refine le_antisymm (modDegree_le_length 5 f) ?_
  refine le_modDegree_of_mahlerCoeff_ne_zero hf le_rfl ?_
  rw [h2]; decide

/-! ### Wilson's Lemma 1 (Theorem 2.12) and Wilson's Theorem 10 (Theorem 2.13) -/

/-- Periodic extension of a function `F : ℕ → ℤ` with period `L > 0`. -/
def periodicExt (L : ℕ) (F : ℕ → ℤ) (a : ℕ) : ℤ :=
  F (a % L)

lemma periodicExt_add (L : ℕ) (F : ℕ → ℤ) (a : ℕ) :
    periodicExt L F (a + L) = periodicExt L F a := by
  simp [periodicExt]

/-- Cyclotomic-type operator polynomial `∑_{r=0}^{p-1} (1 + X)^{r p^{t-1}}`. -/
noncomputable def cycloShiftPoly (p t : ℕ) : ℤ[X] :=
  ∑ r ∈ range p, ((1 + X : ℤ[X]) ^ (p ^ (t - 1))) ^ r

private lemma mul_cycloShiftPoly (p t : ℕ) (ht : 1 ≤ t) :
    ((1 + X : ℤ[X]) ^ (p ^ (t - 1)) - 1) * cycloShiftPoly p t =
      (1 + X : ℤ[X]) ^ (p ^ t) - 1 := by
  unfold cycloShiftPoly
  rw [mul_comm, geom_sum_mul, ← pow_mul]
  have hexp : p ^ (t - 1) * p = p ^ t := by
    rw [← pow_succ, Nat.sub_add_cancel ht]
  rw [hexp]

private lemma one_add_X_pow_prime_pow_sub_one (p : ℕ) [hp : Fact p.Prime] (a : ℕ) :
    ∃ R : ℤ[X], (1 + X : ℤ[X]) ^ (p ^ a) - 1 = X ^ (p ^ a) + C (p : ℤ) * R := by
  have hmod : Polynomial.map (Int.castRingHom (ZMod p))
      ((1 + X : ℤ[X]) ^ (p ^ a) - 1 - X ^ (p ^ a)) = 0 := by
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one,
      Polynomial.map_X]
    rw [add_pow_char_pow]
    ring
  have hcoeff : ∀ k, (p : ℤ) ∣ (((1 + X : ℤ[X]) ^ (p ^ a) - 1 - X ^ (p ^ a)).coeff k) := by
    intro k
    have hk := congrArg (fun P => P.coeff k) hmod
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hk
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by simpa using hk)
  set D := (1 + X : ℤ[X]) ^ (p ^ a) - 1 - X ^ (p ^ a)
  refine ⟨∑ k ∈ D.support, Polynomial.monomial k (D.coeff k / p), ?_⟩
  have hD : D = C (p : ℤ) * ∑ k ∈ D.support, Polynomial.monomial k (D.coeff k / p) := by
    ext k
    rw [Polynomial.coeff_C_mul]
    change D.coeff k = (p : ℤ) * (Polynomial.lcoeff ℤ k) _
    rw [map_sum]
    simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    split_ifs with hk
    · exact (Int.mul_ediv_cancel' (hcoeff k)).symm
    · rw [mul_zero]
      exact Polynomial.notMem_support_iff.mp hk
  linear_combination hD

private lemma cycloShiftPoly_decomp (p t : ℕ) [hp : Fact p.Prime] (ht : 1 ≤ t) :
    ∃ Q : ℤ[X], cycloShiftPoly p t = X ^ Nat.totient (p ^ t) + C (p : ℤ) * Q ∧
      Q.eval 0 = 1 := by
  have htot : Nat.totient (p ^ t) = (p - 1) * p ^ (t - 1) := by
    rw [Nat.totient_prime_pow hp.out ht]
    ring
  have hadd : p ^ (t - 1) + Nat.totient (p ^ t) = p ^ t := by
    rw [htot]
    have hp1 : 1 ≤ p := hp.out.one_le
    calc p ^ (t - 1) + (p - 1) * p ^ (t - 1) = (1 + (p - 1)) * p ^ (t - 1) := by ring
      _ = p * p ^ (t - 1) := by rw [Nat.add_sub_cancel' hp1]
      _ = p ^ t := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel ht]
  have hmul_mod : Polynomial.map (Int.castRingHom (ZMod p))
      (((1 + X : ℤ[X]) ^ (p ^ (t - 1)) - 1) * cycloShiftPoly p t) =
      Polynomial.map (Int.castRingHom (ZMod p)) ((1 + X : ℤ[X]) ^ (p ^ t) - 1) :=
    congrArg _ (mul_cycloShiftPoly p t ht)
  rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_one, Polynomial.map_X, add_pow_char_pow, one_pow,
    add_sub_cancel_left] at hmul_mod
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one,
    Polynomial.map_X, add_pow_char_pow, one_pow, add_sub_cancel_left] at hmul_mod
  have hXne : (X : (ZMod p)[X]) ^ (p ^ (t - 1)) ≠ 0 :=
    pow_ne_zero _ Polynomial.X_ne_zero
  have hmod_eq : Polynomial.map (Int.castRingHom (ZMod p)) (cycloShiftPoly p t) =
      X ^ Nat.totient (p ^ t) := by
    apply mul_left_cancel₀ hXne
    rw [hmul_mod, ← pow_add, hadd]
  set D := cycloShiftPoly p t - X ^ Nat.totient (p ^ t)
  have hcoeff : ∀ k, (p : ℤ) ∣ D.coeff k := by
    intro k
    have hk : (Polynomial.map (Int.castRingHom (ZMod p)) D).coeff k = 0 := by
      simp [D, hmod_eq]
    rw [Polynomial.coeff_map] at hk
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by simpa using hk)
  set Q : ℤ[X] := ∑ k ∈ D.support, Polynomial.monomial k (D.coeff k / p)
  have hD : D = C (p : ℤ) * Q := by
    ext k
    rw [Polynomial.coeff_C_mul]
    change D.coeff k = (p : ℤ) * (Polynomial.lcoeff ℤ k) _
    rw [map_sum]
    simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    split_ifs with hk
    · exact (Int.mul_ediv_cancel' (hcoeff k)).symm
    · rw [mul_zero]
      exact Polynomial.notMem_support_iff.mp hk
  have hdecomp : cycloShiftPoly p t = X ^ Nat.totient (p ^ t) + C (p : ℤ) * Q := by
    linear_combination hD
  have hQ0 : Q.eval 0 = 1 := by
    have hev := congrArg (Polynomial.eval 0) hdecomp
    have htot_pos : 0 < Nat.totient (p ^ t) := by
      rw [htot]
      exact Nat.mul_pos (Nat.sub_pos_of_lt hp.out.one_lt) (Nat.pow_pos hp.out.pos)
    have hL : (cycloShiftPoly p t).eval 0 = p := by
      change Polynomial.evalRingHom 0 (cycloShiftPoly p t) = p
      rw [cycloShiftPoly, map_sum]
      simp
    rw [hL, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow htot_pos.ne', zero_add, Polynomial.eval_mul, Polynomial.eval_C] at hev
    have hpne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    exact mul_left_cancel₀ hpne (by linarith)
  exact ⟨Q, hdecomp, hQ0⟩

/-- Core Wilson divisibility lemma for any `p ^ t`-periodic integer sequence `F : ℕ → ℤ`:
for every `j : ℕ`, `ℓ ≥ j * φ(p ^ t) + p ^ t`, and `a : ℕ`, `p ^ (j + 1) ∣ (Δ^ℓ F)(a)`. -/
theorem wilson_fwdDiff_dvd {p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t) {F : ℕ → ℤ}
    (hper : ∀ a, F (a + p ^ t) = F a) :
    ∀ j ℓ a, j * Nat.totient (p ^ t) + p ^ t ≤ ℓ →
      ((p ^ (j + 1) : ℕ) : ℤ) ∣ fwdDiff^[ℓ] F a := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨Q, hQ, _⟩ := cycloShiftPoly_decomp p t ht
  obtain ⟨R, hR⟩ := one_add_X_pow_prime_pow_sub_one p (t - 1)
  obtain ⟨S, hS⟩ := one_add_X_pow_prime_pow_sub_one p t
  have htot : Nat.totient (p ^ t) = (p - 1) * p ^ (t - 1) := by
    rw [Nat.totient_prime_pow hp ht]; ring
  have hadd : p ^ (t - 1) + Nat.totient (p ^ t) = p ^ t := by
    rw [htot]
    have hp1 : 1 ≤ p := hp.one_le
    calc p ^ (t - 1) + (p - 1) * p ^ (t - 1) = (1 + (p - 1)) * p ^ (t - 1) := by ring
      _ = p * p ^ (t - 1) := by rw [Nat.add_sub_cancel' hp1]
      _ = p ^ t := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel ht]
  have hann : polyOp ((1 + X : ℤ[X]) ^ (p ^ t) - 1) F = 0 := by
    funext a
    simp [polyOp_sub, polyOp_one_add_X_pow, polyOp_one, hper a]
  set G : ℕ → ℤ := polyOp ((1 + X : ℤ[X]) ^ (p ^ (t - 1)) - 1) F
  have hPG : polyOp (cycloShiftPoly p t) G = 0 := by
    rw [← polyOp_mul, mul_comm, mul_cycloShiftPoly p t ht, hann]
  have hG_step : ∀ r a, ((p ^ r : ℕ) : ℤ) ∣ fwdDiff^[r * Nat.totient (p ^ t)] G a := by
    intro r
    induction r with
    | zero => intro a; simp
    | succ r ihr =>
      intro a
      have hexp : (r + 1) * Nat.totient (p ^ t) = r * Nat.totient (p ^ t) + Nat.totient (p ^ t) :=
        by ring
      have heq : fwdDiff^[(r + 1) * Nat.totient (p ^ t)] G a =
          polyOp (X ^ (r * Nat.totient (p ^ t))) (polyOp (X ^ Nat.totient (p ^ t)) G) a := by
        rw [← polyOp_mul, ← pow_add, polyOp_X_pow, hexp]
      have hXtot : polyOp (X ^ Nat.totient (p ^ t)) G = polyOp (-C (p : ℤ) * Q) G := by
        have h1 : (X : ℤ[X]) ^ Nat.totient (p ^ t) = cycloShiftPoly p t + (-C (p : ℤ) * Q) := by
          linear_combination -hQ
        rw [h1, polyOp_add, hPG, zero_add]
      rw [heq, hXtot, ← polyOp_mul,
        show X ^ (r * Nat.totient (p ^ t)) * (-C (p : ℤ) * Q) =
          C (-(p : ℤ)) * (Q * X ^ (r * Nat.totient (p ^ t))) by simp [map_neg]; ring,
        polyOp_mul, polyOp_C, polyOp_mul]
      have hdvd_inner : ∀ b, ((p ^ r : ℕ) : ℤ) ∣ polyOp (X ^ (r * Nat.totient (p ^ t))) G b := by
        intro b; rw [polyOp_X_pow]; exact ihr b
      have hdvd_Q := polyOp_dvd hdvd_inner Q a
      rw [pow_succ, Nat.cast_mul]
      obtain ⟨c, hc⟩ := hdvd_Q
      refine ⟨-c, ?_⟩
      rw [hc]; ring
  have hbase : ∀ ℓ a, p ^ t ≤ ℓ → (p : ℤ) ∣ fwdDiff^[ℓ] F a := by
    intro ℓ a hℓ
    have hpt : ∀ b, (p : ℤ) ∣ fwdDiff^[p ^ t] F b := by
      intro b
      have h1 : (X : ℤ[X]) ^ (p ^ t) = ((1 + X) ^ (p ^ t) - 1) - C (p : ℤ) * S := by
        linear_combination -hS
      rw [← polyOp_X_pow, h1, polyOp_sub, hann, Pi.sub_apply, Pi.zero_apply, zero_sub,
        polyOp_mul, polyOp_C]
      exact dvd_neg.mpr (dvd_mul_right _ _)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hℓ
    rw [Nat.add_comm, Function.iterate_add_apply, ← polyOp_X_pow]
    exact polyOp_dvd hpt (X ^ m) a
  intro j
  induction j with
  | zero =>
    intro ℓ a hℓ
    simpa using hbase ℓ a (by simpa using hℓ)
  | succ j ih =>
    intro ℓ a hℓ
    suffices hstep : ∀ b, ((p ^ (j + 2) : ℕ) : ℤ) ∣
        fwdDiff^[(j + 1) * Nat.totient (p ^ t) + p ^ t] F b by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hℓ
      have hiter : fwdDiff^[(j + 1) * Nat.totient (p ^ t) + p ^ t + m] F a =
          polyOp (X ^ m) (fwdDiff^[(j + 1) * Nat.totient (p ^ t) + p ^ t] F) a := by
        rw [Nat.add_comm, Function.iterate_add_apply, polyOp_X_pow]
      rw [hiter]
      exact polyOp_dvd hstep (X ^ m) a
    intro b
    have hXprev : polyOp (X ^ (p ^ (t - 1))) F = G - polyOp (C (p : ℤ) * R) F := by
      have h1 : (X : ℤ[X]) ^ (p ^ (t - 1)) = ((1 + X) ^ (p ^ (t - 1)) - 1) - C (p : ℤ) * R := by
        linear_combination -hR
      rw [h1, polyOp_sub]
    have hexp2 : (j + 1) * Nat.totient (p ^ t) + p ^ t =
        (j + 2) * Nat.totient (p ^ t) + p ^ (t - 1) := by
      calc (j + 1) * Nat.totient (p ^ t) + p ^ t
          = (j + 1) * Nat.totient (p ^ t) + (p ^ (t - 1) + Nat.totient (p ^ t)) := by rw [hadd]
        _ = (j + 2) * Nat.totient (p ^ t) + p ^ (t - 1) := by ring
    have hsplit : fwdDiff^[(j + 1) * Nat.totient (p ^ t) + p ^ t] F b =
        polyOp (X ^ ((j + 2) * Nat.totient (p ^ t))) (polyOp (X ^ (p ^ (t - 1))) F) b := by
      rw [← polyOp_mul, ← pow_add, polyOp_X_pow, hexp2]
    rw [hsplit, hXprev, map_sub, Pi.sub_apply]
    refine dvd_sub ?_ ?_
    · rw [polyOp_X_pow]
      exact hG_step (j + 2) b
    · rw [← polyOp_mul,
        show X ^ ((j + 2) * Nat.totient (p ^ t)) * (C (p : ℤ) * R) =
          C (p : ℤ) * (R * X ^ ((j + 2) * Nat.totient (p ^ t))) by ring,
        polyOp_mul, polyOp_C, polyOp_mul]
      have h2tot : p ^ t ≤ 2 * Nat.totient (p ^ t) := by
        rw [htot]
        have hp2 : 2 ≤ p := hp.two_le
        have hmul : p ≤ 2 * (p - 1) := by omega
        calc p ^ t = p * p ^ (t - 1) := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel ht]
          _ ≤ (2 * (p - 1)) * p ^ (t - 1) := Nat.mul_le_mul_right _ hmul
          _ = 2 * ((p - 1) * p ^ (t - 1)) := by ring
      have hge : j * Nat.totient (p ^ t) + p ^ t ≤ (j + 2) * Nat.totient (p ^ t) := by
        linarith
      have hdvd_inner : ∀ c, ((p ^ (j + 1) : ℕ) : ℤ) ∣
          polyOp (X ^ ((j + 2) * Nat.totient (p ^ t))) F c := by
        intro c
        rw [polyOp_X_pow]
        exact ih _ c hge
      have hdvd_R := polyOp_dvd hdvd_inner R b
      rw [pow_succ, Nat.cast_mul]
      obtain ⟨c, hc⟩ := hdvd_R
      refine ⟨c, ?_⟩
      rw [hc]; ring

/-- **Theorem 2.12 (strong `ℓ ≤ n` divisibility form)**: For a `p ^ t`-periodic symmetric Boolean
function `f` on `n` bits and any `j : ℕ`, `ℓ` with `j * φ(p ^ t) + p ^ t ≤ ℓ ≤ n`, the `ℓ`-th
Mahler coefficient is divisible by `p ^ (j + 1)` (hence also by `p ^ j`). -/
theorem wilson_mahlerCoeffZ_dvd {p t n : ℕ} (hp : p.Prime) (ht : 1 ≤ t)
    {f : BooleanFunction n} (hper : IsPeriodic f (p ^ t))
    {j ℓ : ℕ} (hℓ_lo : j * Nat.totient (p ^ t) + p ^ t ≤ ℓ) (hℓ_hi : ℓ ≤ n) :
    ((p ^ (j + 1) : ℕ) : ℤ) ∣ mahlerCoeffZ f ℓ := by
  set F := periodicExt (p ^ t) (paddedUnivariate f)
  have hFper : ∀ a, F (a + p ^ t) = F a := periodicExt_add (p ^ t) _
  have hagree : ∀ i ≤ ℓ, paddedUnivariate f i = F i := by
    intro i hi
    have hin : i ≤ n := hi.trans hℓ_hi
    have hmod_le : i % p ^ t ≤ i := Nat.mod_le i (p ^ t)
    have hmod_n : i % p ^ t ≤ n := hmod_le.trans hin
    have hdvd : ((p ^ t : ℕ) : ℤ) ∣ (i : ℤ) - (i % p ^ t : ℕ) := by
      refine ⟨(i / p ^ t : ℕ), ?_⟩
      have hdiv := Nat.div_add_mod i (p ^ t)
      omega
    have hu : univariate f i = univariate f (i % p ^ t) := hper i (i % p ^ t) hin hmod_n hdvd
    simp [F, periodicExt, paddedUnivariate, hin, hmod_n, hu]
  rw [mahlerCoeffZ, fwdDiff_iter_eq_of_eq_on hagree]
  exact wilson_fwdDiff_dvd hp ht hFper j ℓ 0 hℓ_lo

/-- **Theorem 2.12 (Wilson [36, Lemma 1])**: If a symmetric Boolean function `f` is
`p ^ t`-periodic, then `deg_{p ^ k}(f) ≤ (k - 1) * φ(p ^ t) + p ^ t - 1`. -/
theorem modDegree_le_of_isPeriodic_prime_pow {p t k n : ℕ} (hp : p.Prime) (ht : 1 ≤ t)
    (hk : 1 ≤ k) {f : BooleanFunction n} (hfs : IsSymmetric f)
    (hper : IsPeriodic f (p ^ t)) :
    modDegree (p ^ k) f ≤ (k - 1) * Nat.totient (p ^ t) + p ^ t - 1 := by
  rw [modDegree_le_iff_mahlerCoeff (p ^ k) hfs]
  intro ℓ hgt hℓn
  have hlo : (k - 1) * Nat.totient (p ^ t) + p ^ t ≤ ℓ := by
    have hpos : 0 < p ^ t := Nat.pow_pos hp.pos
    omega
  have hdvd := wilson_mahlerCoeffZ_dvd hp ht hper hlo hℓn
  rw [Nat.sub_add_cancel hk] at hdvd
  rw [mahlerCoeff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hdvd

/-- Counterexample witness for the zero-padded (`ℓ > n`) reading of Theorem 2.12's second
statement: for `p = 2, k = 3, t = 1, n = 1` and `f(x) = x₀`, `f` is `2`-periodic, `ℓ = 3 ≥
1 * φ(2) + 2`, yet the padded coefficient `α_3 = 3` is not divisible by `2`. -/
theorem theorem_2_12_padded_counterexample :
    let f : BooleanFunction 1 := fun x => x 0
    IsSymmetric f ∧ IsPeriodic f (2 ^ 1) ∧
      1 * Nat.totient (2 ^ 1) + 2 ^ 1 ≤ 3 ∧ 3 < 2 ^ 3 ∧
      ¬((2 ^ 1 : ℕ) : ℤ) ∣ mahlerCoeffZ f 3 := by
  intro f
  have hfs : IsSymmetric f := by
    intro x y hxy
    have hiff : ∀ z : BitString 1, f z = decide (weight z = 1) := by
      intro z
      simp only [f, weight, Finset.card_filter, Fin.sum_univ_one]
      cases z 0 <;> rfl
    rw [hiff x, hiff y, hxy]
  have hper : IsPeriodic f (2 ^ 1) := isPeriodicOn_of_gt (by norm_num) _
  have hu0 : paddedUnivariate f 0 = 0 := by
    simp [paddedUnivariate, univariate_eq, canonBitString_apply, f]
  have hu1 : paddedUnivariate f 1 = 1 := by
    simp [paddedUnivariate, univariate_eq, canonBitString_apply, f]
  have hu2 : paddedUnivariate f 2 = 0 := by simp [paddedUnivariate]
  have hu3 : paddedUnivariate f 3 = 0 := by simp [paddedUnivariate]
  have h3 : mahlerCoeffZ f 3 = 3 := by
    simp [mahlerCoeffZ, fwdDiff, hu0, hu1, hu2, hu3]
  refine ⟨hfs, hper, by decide, by norm_num, ?_⟩
  rw [h3]
  norm_num

/-- Indicator sequence `a ↦ [m ∣ a]` on `ℕ → ℤ`. -/
@[expose] def dvdIndicator (m : ℕ) (a : ℕ) : ℤ :=
  if m ∣ a then 1 else 0

lemma dvdIndicator_add (m a : ℕ) : dvdIndicator m (a + m) = dvdIndicator m a := by
  simp [dvdIndicator, Nat.dvd_add_self_right]

lemma polyOp_cycloShiftPoly_dvdIndicator {p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t) :
    polyOp (cycloShiftPoly p t) (dvdIndicator (p ^ t)) = dvdIndicator (p ^ (t - 1)) := by
  funext a
  unfold cycloShiftPoly
  rw [polyOp_sum]
  have hterm : ∀ r : ℕ,
      polyOp (((1 + X : ℤ[X]) ^ (p ^ (t - 1))) ^ r) (dvdIndicator (p ^ t)) a =
        dvdIndicator (p ^ t) (a + r * p ^ (t - 1)) := by
    intro r
    rw [← pow_mul, mul_comm, polyOp_one_add_X_pow]
  simp_rw [hterm]
  have hpt : p ^ t = p ^ (t - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel ht]
  unfold dvdIndicator
  by_cases hdiv : p ^ (t - 1) ∣ a
  · simp only [hdiv, ↓reduceIte]
    obtain ⟨q, rfl⟩ := hdiv
    set r₀ := (p - q % p) % p
    have hr₀_lt : r₀ < p := Nat.mod_lt _ hp.pos
    rw [Finset.sum_eq_single r₀]
    · have hmul : p ^ t ∣ p ^ (t - 1) * q + r₀ * p ^ (t - 1) := by
        rw [hpt, show p ^ (t - 1) * q + r₀ * p ^ (t - 1) = p ^ (t - 1) * (q + r₀) by ring]
        refine mul_dvd_mul_left _ ?_
        have hqmod : (q + r₀) % p = 0 := by
          have h1 : q % p < p := Nat.mod_lt q hp.pos
          by_cases hq0 : q % p = 0
          · simp [r₀, hq0]
          · have hr₀_eq : r₀ = p - q % p := Nat.mod_eq_of_lt (by omega)
            have hlt_sub : p - q % p < p := by omega
            rw [hr₀_eq, Nat.add_mod, Nat.mod_eq_of_lt hlt_sub,
              Nat.add_sub_cancel' (le_of_lt h1), Nat.mod_self]
        exact Nat.dvd_of_mod_eq_zero hqmod
      simp [hmul]
    · intro r hr hne
      have hr_lt : r < p := Finset.mem_range.mp hr
      have hndiv : ¬ p ^ t ∣ p ^ (t - 1) * q + r * p ^ (t - 1) := by
        intro h
        rw [hpt, show p ^ (t - 1) * q + r * p ^ (t - 1) = p ^ (t - 1) * (q + r) by ring] at h
        have hqr : p ∣ q + r := (mul_dvd_mul_iff_left (Nat.pow_pos hp.pos).ne').mp h
        have hqrmod : (q + r) % p = 0 := Nat.mod_eq_zero_of_dvd hqr
        have h1 : q % p < p := Nat.mod_lt q hp.pos
        apply hne
        by_cases hq0 : q % p = 0
        · rw [Nat.add_mod, hq0, zero_add, Nat.mod_eq_of_lt hr_lt,
            Nat.mod_eq_of_lt hr_lt] at hqrmod
          simp [r₀, hq0, hqrmod]
        · have hqr' : (q % p + r) % p = 0 := by
            rwa [Nat.add_mod, Nat.mod_eq_of_lt hr_lt] at hqrmod
          obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hqr'
          have hqpos : 0 < q % p := Nat.pos_of_ne_zero hq0
          have hc1 : c = 1 := by nlinarith
          have hr_eq : r = p - q % p := by
            rw [hc1, mul_one] at hc
            omega
          have hsub : r₀ = p - q % p := Nat.mod_eq_of_lt (by omega)
          exact hr_eq.trans hsub.symm
      simp [hndiv]
    · intro h; exact absurd (Finset.mem_range.mpr hr₀_lt) h
  · simp only [hdiv, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hndiv : ¬ p ^ t ∣ a + r * p ^ (t - 1) := by
      intro h
      apply hdiv
      have h1 : p ^ (t - 1) ∣ a + r * p ^ (t - 1) :=
        dvd_trans (hpt ▸ dvd_mul_right _ _) h
      exact (Nat.dvd_add_left (dvd_mul_left _ _)).mp h1
    simp [hndiv]

/-- **Exact leading Mahler coefficient of `MOD^{0, p ^ t}` modulo `p ^ k`**:
for prime `p`, `t ≥ 1`, `k ≥ 1`, and `d = (k - 1) * φ(p ^ t) + p ^ t - 1`,
`Δ^d (dvdIndicator (p ^ t)) 0 ≡ (-p) ^ (k - 1) * (-1) ^ (p ^ t - 1) [ZMOD p ^ k]`. -/
theorem fwdDiff_dvdIndicator_leading_modEq {p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t) :
    ∀ k : ℕ, 1 ≤ k →
      fwdDiff^[(k - 1) * Nat.totient (p ^ t) + p ^ t - 1] (dvdIndicator (p ^ t)) 0 ≡
        (-(p : ℤ)) ^ (k - 1) * (-1 : ℤ) ^ (p ^ t - 1) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨Q, hQ, hQ0⟩ := cycloShiftPoly_decomp p t ht
  have hQ_sub : ∃ Q' : ℤ[X], Q = 1 + X * Q' := by
    have hroot : (Q - 1).IsRoot 0 := by simp [Polynomial.IsRoot, hQ0]
    obtain ⟨Q', hQ'⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    refine ⟨Q', ?_⟩
    have h1 : Q - 1 = X * Q' := by simpa using hQ'
    linear_combination h1
  obtain ⟨Q', hQ'⟩ := hQ_sub
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, zero_mul, zero_add, pow_zero, one_mul]
    rw [fwdDiff_iter_eq_sum]
    rw [Finset.sum_eq_single 0]
    · simp [dvdIndicator]
    · intro i hi hi0
      have hilt : i < p ^ t := by
        have hpos : 0 < p ^ t := Nat.pow_pos hp.pos
        have := Finset.mem_range.mp hi
        omega
      have hndiv : ¬ p ^ t ∣ i := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hi0) hilt
      simp [dvdIndicator, hndiv]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
  | succ k hk ih =>
    set dprev := (k - 1) * Nat.totient (p ^ t) + p ^ t - 1
    set dcur := k * Nat.totient (p ^ t) + p ^ t - 1
    have hd_eq : dcur = dprev + Nat.totient (p ^ t) := by
      have hpos : 1 ≤ p ^ t := Nat.pow_pos hp.pos
      have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
      calc dcur = ((k - 1) + 1) * Nat.totient (p ^ t) + p ^ t - 1 := by rw [← hk1]
        _ = (k - 1) * Nat.totient (p ^ t) + p ^ t - 1 + Nat.totient (p ^ t) := by
            have := Nat.add_mul (k - 1) 1 (Nat.totient (p ^ t))
            omega
    have hsplit : fwdDiff^[dcur] (dvdIndicator (p ^ t)) 0 =
        polyOp (X ^ dprev) (polyOp (X ^ Nat.totient (p ^ t)) (dvdIndicator (p ^ t))) 0 := by
      rw [← polyOp_mul, ← pow_add, polyOp_X_pow, hd_eq]
    have hXtot : polyOp (X ^ Nat.totient (p ^ t)) (dvdIndicator (p ^ t)) =
        dvdIndicator (p ^ (t - 1)) - polyOp (C (p : ℤ) * Q) (dvdIndicator (p ^ t)) := by
      have h1 : (X : ℤ[X]) ^ Nat.totient (p ^ t) = cycloShiftPoly p t - C (p : ℤ) * Q := by
        linear_combination -hQ
      rw [h1, polyOp_sub, polyOp_cycloShiftPoly_dvdIndicator hp ht]
    rw [show (k + 1 - 1) * Nat.totient (p ^ t) + p ^ t - 1 = dcur by simp [dcur]]
    rw [hsplit, hXtot, map_sub, Pi.sub_apply]
    -- Part 1: `p ^ (k + 1) ∣ polyOp (X ^ dprev) (dvdIndicator (p ^ (t - 1))) 0`
    have hpart1 : ((p ^ (k + 1) : ℕ) : ℤ) ∣
        polyOp (X ^ dprev) (dvdIndicator (p ^ (t - 1))) 0 := by
      rw [polyOp_X_pow]
      by_cases ht1 : t = 1
      · subst ht1
        have hdpos : 1 ≤ dprev := by
          have hp2 : 2 ≤ p := hp.two_le
          have h1 : p ^ 1 = p := pow_one p
          omega
        have hconst : fwdDiff^[dprev] (dvdIndicator 1) 0 = 0 := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hdpos
          rw [hm, Function.iterate_add_apply, Function.iterate_one]
          have h1 : fwdDiff (dvdIndicator 1) = 0 := by
            funext a; simp [fwdDiff, dvdIndicator]
          rw [h1]
          have hzero_iter : ∀ s : ℕ, fwdDiff^[s] (0 : ℕ → ℤ) = 0 := by
            intro s
            induction s with
            | zero => rfl
            | succ s ihs =>
              rw [Function.iterate_succ_apply', ihs]
              funext a; simp [fwdDiff]
          simp [hzero_iter]
        simp [hconst]
      · have ht2 : 2 ≤ t := by omega
        have htprev : 1 ≤ t - 1 := by omega
        have hge : k * Nat.totient (p ^ (t - 1)) + p ^ (t - 1) ≤ dprev := by
          have htot1 : Nat.totient (p ^ t) = (p - 1) * p ^ (t - 1) := by
            rw [Nat.totient_prime_pow hp ht]; ring
          have htot2 : Nat.totient (p ^ (t - 1)) = (p - 1) * p ^ (t - 2) := by
            rw [Nat.totient_prime_pow hp htprev, show t - 1 - 1 = t - 2 by omega]; ring
          have hpt : p ^ t = p * p ^ (t - 1) := by
            rw [mul_comm, ← pow_succ, Nat.sub_add_cancel ht]
          have hpt1 : p ^ (t - 1) = p * p ^ (t - 2) := by
            rw [mul_comm, ← pow_succ, show t - 2 + 1 = t - 1 by omega]
          have hp2 : 2 ≤ p := hp.two_le
          have hpm1 : 1 ≤ p - 1 := by omega
          have hp_pow_pos : 1 ≤ p ^ (t - 2) := Nat.pow_pos hp.pos
          have hdiff : (k * Nat.totient (p ^ (t - 1)) + p ^ (t - 1)) + 1 ≤
              (k - 1) * Nat.totient (p ^ t) + p ^ t := by
            rw [htot1, htot2, hpt, hpt1]
            have hsq : 1 ≤ (p - 1) * (p - 1) * p ^ (t - 2) := by nlinarith
            have h2 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
            have h3 : (p - 1) + 1 = p := Nat.sub_add_cancel hp.one_le
            have hZ : (((k * ((p - 1) * p ^ (t - 2)) + p * p ^ (t - 2)) + 1 : ℕ) : ℤ) ≤
                (((k - 1) * ((p - 1) * (p * p ^ (t - 2))) + p * (p * p ^ (t - 2)) : ℕ) : ℤ) := by
              have hsqZ : (1 : ℤ) ≤ ((p - 1 : ℕ) : ℤ) * ((p - 1 : ℕ) : ℤ) * (p ^ (t - 2) : ℤ) := by
                exact_mod_cast hsq
              have hkZ : (k : ℤ) = ((k - 1 : ℕ) : ℤ) + 1 := by exact_mod_cast h2
              have hpZ : (p : ℤ) = ((p - 1 : ℕ) : ℤ) + 1 := by exact_mod_cast h3.symm
              have hk1Z : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
              have hdiff_eq :
                  (((k - 1) * ((p - 1) * (p * p ^ (t - 2))) + p * (p * p ^ (t - 2)) : ℕ) : ℤ) -
                  (((k * ((p - 1) * p ^ (t - 2)) + p * p ^ (t - 2)) + 1 : ℕ) : ℤ) =
                    (k : ℤ) * (((p - 1 : ℕ) : ℤ) * ((p - 1 : ℕ) : ℤ) * (p ^ (t - 2) : ℤ)) - 1 := by
                push_cast
                rw [hkZ, hpZ]
                ring
              nlinarith
            exact_mod_cast hZ
          omega
        exact wilson_fwdDiff_dvd hp htprev (dvdIndicator_add (p ^ (t - 1))) k dprev 0 hge
    -- Part 2: `polyOp (X ^ dprev) (polyOp (C p * Q) F) 0 ≡ p * fwdDiff^[dprev] F 0 [ZMOD p^(k+1)]`
    have hpart2 : polyOp (X ^ dprev) (polyOp (C (p : ℤ) * Q) (dvdIndicator (p ^ t))) 0 ≡
        (p : ℤ) * fwdDiff^[dprev] (dvdIndicator (p ^ t)) 0 [ZMOD ((p ^ (k + 1) : ℕ) : ℤ)] := by
      rw [← polyOp_mul, hQ',
        show X ^ dprev * (C (p : ℤ) * (1 + X * Q')) =
          C (p : ℤ) * X ^ dprev + C (p : ℤ) * (Q' * X ^ (dprev + 1)) by rw [pow_succ]; ring,
        polyOp_add, Pi.add_apply, polyOp_mul, polyOp_C, polyOp_X_pow,
        polyOp_mul, polyOp_C, polyOp_mul]
      have hdvd_rem : ((p ^ (k + 1) : ℕ) : ℤ) ∣
          (p : ℤ) * polyOp Q' (polyOp (X ^ (dprev + 1)) (dvdIndicator (p ^ t))) 0 := by
        have hd1 : dprev + 1 = (k - 1) * Nat.totient (p ^ t) + p ^ t := by
          have hpos : 1 ≤ p ^ t := Nat.pow_pos hp.pos
          omega
        have hinner : ∀ c, ((p ^ k : ℕ) : ℤ) ∣
            polyOp (X ^ (dprev + 1)) (dvdIndicator (p ^ t)) c := by
          intro c
          rw [polyOp_X_pow, hd1]
          have h := wilson_fwdDiff_dvd hp ht (dvdIndicator_add (p ^ t)) (k - 1) _ c le_rfl
          rwa [Nat.sub_add_cancel hk] at h
        have hdvdQ' := polyOp_dvd hinner Q' 0
        rw [pow_succ, Nat.cast_mul]
        obtain ⟨c, hc⟩ := hdvdQ'
        refine ⟨c, ?_⟩
        rw [hc]; ring
      have hzero : (p : ℤ) * polyOp Q' (polyOp (X ^ (dprev + 1)) (dvdIndicator (p ^ t))) 0 ≡
          0 [ZMOD ((p ^ (k + 1) : ℕ) : ℤ)] := Int.modEq_zero_iff_dvd.mpr hdvd_rem
      simpa using hzero.add_left ((p : ℤ) * fwdDiff^[dprev] (dvdIndicator (p ^ t)) 0)
    -- Combine Part 1, Part 2, and IH
    have h1zero : polyOp (X ^ dprev) (dvdIndicator (p ^ (t - 1))) 0 ≡
        0 [ZMOD ((p ^ (k + 1) : ℕ) : ℤ)] := Int.modEq_zero_iff_dvd.mpr hpart1
    have hmul_ih : (-(p : ℤ)) * fwdDiff^[dprev] (dvdIndicator (p ^ t)) 0 ≡
        (-(p : ℤ)) * ((-(p : ℤ)) ^ (k - 1) * (-1 : ℤ) ^ (p ^ t - 1))
          [ZMOD ((p ^ (k + 1) : ℕ) : ℤ)] := by
      have hdiff := Int.modEq_iff_dvd.mp ih
      refine Int.modEq_iff_dvd.mpr ?_
      rw [pow_succ, Nat.cast_mul]
      obtain ⟨c, hc⟩ := hdiff
      refine ⟨-c, ?_⟩
      linear_combination -(p : ℤ) * hc
    have hcomb := h1zero.sub hpart2
    rw [zero_sub, show -((p : ℤ) * fwdDiff^[dprev] (dvdIndicator (p ^ t)) 0) =
      (-(p : ℤ)) * fwdDiff^[dprev] (dvdIndicator (p ^ t)) 0 by ring] at hcomb
    refine hcomb.trans (hmul_ih.trans ?_)
    have heq_rhs : (-(p : ℤ)) * ((-(p : ℤ)) ^ (k - 1) * (-1 : ℤ) ^ (p ^ t - 1)) =
        (-(p : ℤ)) ^ (k + 1 - 1) * (-1 : ℤ) ^ (p ^ t - 1) := by
      rw [Nat.add_sub_cancel, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk]
    rw [heq_rhs]

/-- **Theorem 2.13 (Wilson [36, Theorem 10])**: For prime `p`, `t, k ≥ 1`, `d = (k - 1) * φ(p ^ t)
+ p ^ t - 1`, and `n ≥ d`, we have `deg_{p ^ k}(MOD_n^{0, p ^ t}) = d`. -/
theorem modDegree_modFun_zero {p t k n : ℕ} (hp : p.Prime) (ht : 1 ≤ t) (hk : 1 ≤ k)
    (hn : (k - 1) * Nat.totient (p ^ t) + p ^ t - 1 ≤ n) :
    modDegree (p ^ k) (modFun n 0 (p ^ t)) = (k - 1) * Nat.totient (p ^ t) + p ^ t - 1 := by
  set d := (k - 1) * Nat.totient (p ^ t) + p ^ t - 1
  refine le_antisymm
    (modDegree_le_of_isPeriodic_prime_pow hp ht hk (isSymmetric_modFun n 0 (p ^ t))
      (isPeriodic_modFun n 0 (p ^ t))) ?_
  refine le_modDegree_of_mahlerCoeff_ne_zero (isSymmetric_modFun n 0 (p ^ t)) hn ?_
  have hagree : ∀ i ≤ d, paddedUnivariate (modFun n 0 (p ^ t)) i = dvdIndicator (p ^ t) i := by
    intro i hi
    have hin : i ≤ n := hi.trans hn
    simp only [paddedUnivariate, hin, ↓reduceIte, univariate_modFun hin, Nat.zero_mod,
      Nat.dvd_iff_mod_eq_zero, dvdIndicator, bitVal]
    split_ifs <;> simp_all
  rw [mahlerCoeff, mahlerCoeffZ, fwdDiff_iter_eq_of_eq_on hagree]
  intro hzero
  have hdvd : ((p ^ k : ℕ) : ℤ) ∣ fwdDiff^[d] (dvdIndicator (p ^ t)) 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ k)).mp hzero
  have hmod := fwdDiff_dvdIndicator_leading_modEq hp ht k hk
  have hdvd_rhs : ((p ^ k : ℕ) : ℤ) ∣ (-(p : ℤ)) ^ (k - 1) * (-1 : ℤ) ^ (p ^ t - 1) :=
    (Int.modEq_zero_iff_dvd.mp (hmod.symm.trans (Int.modEq_zero_iff_dvd.mpr hdvd)))
  have hnat_dvd : p ^ k ∣ p ^ (k - 1) := by
    have h1 := Int.ofNat_dvd_left.mp hdvd_rhs
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
  have hle : p ^ k ≤ p ^ (k - 1) := Nat.le_of_dvd (Nat.pow_pos hp.pos) hnat_dvd
  have hlt : p ^ (k - 1) < p ^ k :=
    Nat.pow_lt_pow_right hp.one_lt (by omega)
  omega

/-! ### Equation (1) and Corollary 2.14: Generalized binomial shift for `MOD_n^{a, p ^ t}` -/

/-- Generalized binomial coefficient `C(-a, i)` for `a, i : ℕ`. -/
@[expose] def negNatChoose (a : ℕ) : ℕ → ℤ
  | 0 => 1
  | i + 1 => (-1 : ℤ) ^ (i + 1) * ((a + i).choose (i + 1) : ℤ)

lemma negNatChoose_zero (a : ℕ) : negNatChoose a 0 = 1 := rfl

lemma negNatChoose_zero_left {i : ℕ} (hi : 1 ≤ i) : negNatChoose 0 i = 0 := by
  cases i with
  | zero => omega
  | succ i => simp [negNatChoose]

lemma negNatChoose_succ_sub (a i : ℕ) :
    negNatChoose (a + 1) (i + 1) - negNatChoose a (i + 1) = -negNatChoose (a + 1) i := by
  cases i with
  | zero =>
    simp [negNatChoose]
  | succ i =>
    simp only [negNatChoose]
    have hpas : (a + 1 + (i + 1)).choose (i + 2) =
        (a + (i + 1)).choose (i + 2) + (a + (i + 1)).choose (i + 1) := by
      have h := Nat.choose_succ_succ (a + (i + 1)) (i + 1)
      have heq : a + 1 + (i + 1) = (a + (i + 1)) + 1 := by omega
      rw [heq, h, add_comm]
    have hadd : a + 1 + i = a + (i + 1) := by omega
    rw [hpas, hadd]
    push_cast
    rw [pow_succ (-1 : ℤ) (i + 1)]
    ring

lemma descFactorial_mul_negNatChoose (a i : ℕ) :
    (i.factorial : ℤ) * negNatChoose a i = ∏ r ∈ range i, (-(a : ℤ) - (r : ℤ)) := by
  cases i with
  | zero => simp [negNatChoose]
  | succ i =>
    simp only [negNatChoose]
    have hprod : ∏ r ∈ range (i + 1), (-(a : ℤ) - (r : ℤ)) =
        (-1 : ℤ) ^ (i + 1) * ∏ r ∈ range (i + 1), ((a + r : ℕ) : ℤ) := by
      have h1 : ∀ r : ℕ, (-(a : ℤ) - (r : ℤ)) = (-1 : ℤ) * ((a + r : ℕ) : ℤ) := by
        intro r; push_cast; ring
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [hprod]
    have hnat : (i + 1).factorial * (a + i).choose (i + 1) = ∏ r ∈ range (i + 1), (a + r) := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      have hdesc : ∀ n k, n.descFactorial k = ∏ r ∈ range k, (n - r) := by
        intro n k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih, Nat.mul_comm]
      rw [hdesc (a + i) (i + 1)]
      refine Finset.prod_nbij (fun r => i - r)
        (fun r hr => Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega))
        (fun r₁ hr₁ r₂ hr₂ h => by
          dsimp only at h
          have := Finset.mem_range.mp hr₁; have := Finset.mem_range.mp hr₂; omega)
        (fun r hr => ⟨i - r, Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega),
          by dsimp only; have := Finset.mem_range.mp hr; omega⟩)
        (fun r hr => by have := Finset.mem_range.mp hr; omega)
    have hnatZ : ((i + 1).factorial : ℤ) * ((a + i).choose (i + 1) : ℤ) =
        ∏ r ∈ range (i + 1), ((a + r : ℕ) : ℤ) := by
      exact_mod_cast hnat
    calc ((i + 1).factorial : ℤ) * ((-1 : ℤ) ^ (i + 1) * ((a + i).choose (i + 1) : ℤ))
        = (-1 : ℤ) ^ (i + 1) * (((i + 1).factorial : ℤ) * ((a + i).choose (i + 1) : ℤ)) := by ring
      _ = (-1 : ℤ) ^ (i + 1) * ∏ r ∈ range (i + 1), ((a + r : ℕ) : ℤ) := by rw [hnatZ]

/-- Shift indicator sequence `a ↦ [x ≡ a (mod m)]` on `ℕ → ℤ`. -/
@[expose] def modIndicator (a m : ℕ) (x : ℕ) : ℤ :=
  if x % m = a % m then 1 else 0

lemma modIndicator_zero (m : ℕ) : modIndicator 0 m = dvdIndicator m := by
  funext x
  simp only [modIndicator, dvdIndicator, Nat.zero_mod, Nat.dvd_iff_mod_eq_zero]
  rfl

/-- **Equation (1)**: For prime `p`, `t, k ≥ 1`, `d = (k - 1) * φ(p ^ t) + p ^ t - 1`,
`0 ≤ a < p ^ t`, and `ℓ ≤ d`, the `ℓ`-th Mahler coefficient of `MOD^{a, p ^ t}` over `ZMod (p ^ k)`
satisfies `α_ℓ^{(a, p ^ t)} = ∑_{i=0}^{d - ℓ} C(-a, i) * α_{i + ℓ}^{(0, p ^ t)}`. -/
theorem modIndicator_mahler_shift {p t k a ℓ : ℕ} (hp : p.Prime) (ht : 1 ≤ t) (hk : 1 ≤ k)
    (hℓ : ℓ ≤ (k - 1) * Nat.totient (p ^ t) + p ^ t - 1) :
    ((fwdDiff^[ℓ] (modIndicator a (p ^ t)) 0 : ℤ) : ZMod (p ^ k)) =
      ∑ i ∈ range ((k - 1) * Nat.totient (p ^ t) + p ^ t - 1 - ℓ + 1),
        (negNatChoose a i : ZMod (p ^ k)) *
          ((fwdDiff^[i + ℓ] (dvdIndicator (p ^ t)) 0 : ℤ) : ZMod (p ^ k)) := by
  set d := (k - 1) * Nat.totient (p ^ t) + p ^ t - 1
  set M := (a + 1) * p ^ t * p ^ k * d.factorial
  have hM_pos : 0 < M := by
    refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos a) (Nat.pow_pos hp.pos))
      (Nat.pow_pos hp.pos)) (Nat.factorial_pos d)
  have ha_le_M : a ≤ M := by
    have h1 : 1 ≤ p ^ t * p ^ k * d.factorial :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hp.pos) (Nat.pow_pos hp.pos)) (Nat.factorial_pos d)
    calc a ≤ a + 1 := Nat.le_succ a
      _ = (a + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (a + 1) * (p ^ t * p ^ k * d.factorial) := Nat.mul_le_mul_left _ h1
      _ = M := by ring
  have hpt_dvd_M : p ^ t ∣ M := ⟨(a + 1) * p ^ k * d.factorial, by ring⟩
  have hshift : modIndicator a (p ^ t) =
      polyOp ((1 + X : ℤ[X]) ^ (M - a)) (dvdIndicator (p ^ t)) := by
    funext x
    rw [polyOp_one_add_X_pow]
    simp only [modIndicator, dvdIndicator, Nat.dvd_iff_mod_eq_zero]
    have heq : (x + (M - a)) % p ^ t = 0 ↔ x % p ^ t = a % p ^ t := by
      have hMa : x + (M - a) + a = x + M := by omega
      have hMmod : M % p ^ t = 0 := Nat.mod_eq_zero_of_dvd hpt_dvd_M
      constructor
      · intro h
        have h1 : (x + (M - a) + a) % p ^ t = a % p ^ t := by
          rw [Nat.add_mod, h, zero_add, Nat.mod_mod]
        rw [hMa, Nat.add_mod, hMmod, add_zero, Nat.mod_mod] at h1
        exact h1
      · intro h
        have h1 : (x + (M - a) + a) % p ^ t = a % p ^ t := by
          rw [hMa, Nat.add_mod, hMmod, add_zero, Nat.mod_mod, h]
        have h2 : ((x + (M - a)) % p ^ t + a % p ^ t) % p ^ t = a % p ^ t := by
          rwa [Nat.add_mod] at h1
        have hlt1 : (x + (M - a)) % p ^ t < p ^ t := Nat.mod_lt _ (Nat.pow_pos hp.pos)
        have hlt2 : a % p ^ t < p ^ t := Nat.mod_lt _ (Nat.pow_pos hp.pos)
        by_contra hne
        have hpos : 0 < (x + (M - a)) % p ^ t := Nat.pos_of_ne_zero hne
        by_cases hsum : (x + (M - a)) % p ^ t + a % p ^ t < p ^ t
        · rw [Nat.mod_eq_of_lt hsum] at h2; omega
        · have hmod' : ((x + (M - a)) % p ^ t + a % p ^ t) % p ^ t =
              (x + (M - a)) % p ^ t + a % p ^ t - p ^ t := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmod'] at h2; omega
    simp [heq]
  have hexp : fwdDiff^[ℓ] (modIndicator a (p ^ t)) 0 =
      ∑ i ∈ range (M - a + 1),
        ((M - a).choose i : ℤ) * fwdDiff^[i + ℓ] (dvdIndicator (p ^ t)) 0 := by
    rw [← polyOp_X_pow, hshift, ← polyOp_mul]
    have hpoly : (X : ℤ[X]) ^ ℓ * (1 + X) ^ (M - a) =
        ∑ i ∈ range (M - a + 1), C (((M - a).choose i : ℕ) : ℤ) * X ^ (i + ℓ) := by
      rw [add_comm (1 : ℤ[X]) X, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [one_pow, mul_one, pow_add, ← map_natCast C]
      ring
    rw [hpoly, polyOp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [polyOp_mul, polyOp_C, polyOp_X_pow]
  rw [hexp, Int.cast_sum]
  have htrunc : ∀ i ∈ range (M - a + 1), d - ℓ < i →
      ((((M - a).choose i : ℤ) * fwdDiff^[i + ℓ] (dvdIndicator (p ^ t)) 0 : ℤ) : ZMod (p ^ k)) =
        0 := by
    intro i _ hgt
    rw [Int.cast_mul]
    have hlo : (k - 1) * Nat.totient (p ^ t) + p ^ t ≤ i + ℓ := by
      have hpos : 1 ≤ p ^ t := Nat.pow_pos hp.pos
      omega
    have hdvd := wilson_fwdDiff_dvd hp ht (dvdIndicator_add (p ^ t)) (k - 1) (i + ℓ) 0 hlo
    rw [Nat.sub_add_cancel hk] at hdvd
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ k)).mpr hdvd, mul_zero]
  have hsub : range (d - ℓ + 1) ⊆ range (M - a + 1) := by
    refine Finset.range_mono (Nat.succ_le_succ ?_)
    have hd_le_M : d ≤ M - a := by
      have h1 : 2 ≤ p ^ t * p ^ k := by
        have hp2 : 2 ≤ p := hp.two_le
        have hpt : 2 ≤ p ^ t := calc 2 ≤ p ^ 1 := by simpa using hp2
          _ ≤ p ^ t := Nat.pow_le_pow_right hp.pos ht
        have hpk : 1 ≤ p ^ k := Nat.pow_pos hp.pos
        nlinarith
      have hd_le_fac : d ≤ d.factorial := Nat.self_le_factorial d
      have hM_ge : (a + 1) * (2 * d) ≤ M := by
        calc (a + 1) * (2 * d) = (a + 1) * 2 * d := by ring
          _ ≤ (a + 1) * (p ^ t * p ^ k) * d.factorial :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) hd_le_fac
          _ = M := by ring
      have hd_pos : 1 ≤ d ∨ d = 0 := by omega
      rcases hd_pos with hd1 | hd0
      · have h2 : a + d ≤ (a + 1) * (2 * d) := by nlinarith
        omega
      · omega
    omega
  rw [← Finset.sum_subset hsub (fun i hi hni => htrunc i hi (by
    rw [Finset.mem_range] at hni; omega))]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le_d : i ≤ d := by
    have := Finset.mem_range.mp hi; omega
  rw [Int.cast_mul]
  congr 1
  -- Show `((M - a).choose i : ZMod (p ^ k)) = (negNatChoose a i : ZMod (p ^ k))`
  have hfac_dvd : ((p ^ k : ℕ) : ℤ) * (i.factorial : ℤ) ∣ (M : ℤ) := by
    have hid : i.factorial ∣ d.factorial := Nat.factorial_dvd_factorial hi_le_d
    obtain ⟨q, hq⟩ := hid
    refine ⟨((a + 1) * p ^ t * q : ℕ), ?_⟩
    have hMnat : M = p ^ k * i.factorial * ((a + 1) * p ^ t * q) := by
      calc M = (a + 1) * p ^ t * p ^ k * d.factorial := rfl
        _ = (a + 1) * p ^ t * p ^ k * (i.factorial * q) := by rw [hq]
        _ = p ^ k * i.factorial * ((a + 1) * p ^ t * q) := by ring
    exact_mod_cast hMnat
  have hprod_mod : (i.factorial : ℤ) * ((M - a).choose i : ℤ) ≡
      (i.factorial : ℤ) * negNatChoose a i [ZMOD (M : ℤ)] := by
    rw [descFactorial_mul_negNatChoose]
    have hdesc : (i.factorial : ℤ) * ((M - a).choose i : ℤ) =
        ∏ r ∈ range i, (((M - a : ℕ) : ℤ) - (r : ℤ)) := by
      have hdesc_nat : ∀ u v, u.descFactorial v = ∏ r ∈ range v, (u - r) := by
        intro u v
        induction v with
        | zero => simp
        | succ v ih => rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih, Nat.mul_comm]
      have hnat : i.factorial * (M - a).choose i = ∏ r ∈ range i, (M - a - r) := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose, hdesc_nat]
      have hcast : ∀ r ∈ range i, ((M - a - r : ℕ) : ℤ) = ((M - a : ℕ) : ℤ) - (r : ℤ) := by
        intro r hr
        have hr_lt : r < i := Finset.mem_range.mp hr
        have hle : r ≤ M - a := by
          have : i ≤ M - a := by
            have := Finset.mem_range.mp (hsub hi)
            omega
          omega
        omega
      calc (i.factorial : ℤ) * ((M - a).choose i : ℤ)
          = ((i.factorial * (M - a).choose i : ℕ) : ℤ) := by push_cast; rfl
        _ = ((∏ r ∈ range i, (M - a - r) : ℕ) : ℤ) := by rw [hnat]
        _ = ∏ r ∈ range i, ((M - a - r : ℕ) : ℤ) := by push_cast; rfl
        _ = ∏ r ∈ range i, (((M - a : ℕ) : ℤ) - (r : ℤ)) := Finset.prod_congr rfl hcast
    rw [hdesc]
    have hprod_cong : ∀ s : Finset ℕ,
        ∏ r ∈ s, (((M - a : ℕ) : ℤ) - (r : ℤ)) ≡
          ∏ r ∈ s, (-(a : ℤ) - (r : ℤ)) [ZMOD (M : ℤ)] := by
      intro s
      refine Finset.induction_on s (by simp [Int.ModEq.refl]) fun r s hrs ih => ?_
      rw [Finset.prod_insert hrs, Finset.prod_insert hrs]
      refine Int.ModEq.mul ?_ ih
      refine Int.modEq_iff_dvd.mpr ⟨-1, ?_⟩
      have : ((M - a : ℕ) : ℤ) = (M : ℤ) - (a : ℤ) := by omega
      linarith
    exact hprod_cong (range i)
  have hdvd_mul : ((p ^ k : ℕ) : ℤ) * (i.factorial : ℤ) ∣
      (i.factorial : ℤ) * (((M - a).choose i : ℤ) - negNatChoose a i) := by
    have h1 := dvd_trans hfac_dvd (Int.modEq_iff_dvd.mp hprod_mod.symm)
    simpa [mul_sub] using h1
  have hdvd_diff : ((p ^ k : ℕ) : ℤ) ∣ (((M - a).choose i : ℤ) - negNatChoose a i) := by
    have hfac_ne : (i.factorial : ℤ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos i).ne'
    obtain ⟨c, hc⟩ := hdvd_mul
    refine ⟨c, ?_⟩
    exact mul_left_cancel₀ hfac_ne (by linarith)
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (p ^ k)).mpr (by simpa using dvd_neg.mpr hdvd_diff)

/-- **Corollary 2.14**: For prime `p`, `t, k ≥ 1`, `d = (k - 1) * φ(p ^ t) + p ^ t - 1`,
`n ≥ d`, and any `0 ≤ a < p ^ t`, we have `deg_{p ^ k}(MOD_n^{a, p ^ t}) = d`. -/
theorem modDegree_modFun {p t k n a : ℕ} (hp : p.Prime) (ht : 1 ≤ t) (hk : 1 ≤ k)
    (hn : (k - 1) * Nat.totient (p ^ t) + p ^ t - 1 ≤ n) :
    modDegree (p ^ k) (modFun n a (p ^ t)) = (k - 1) * Nat.totient (p ^ t) + p ^ t - 1 := by
  set d := (k - 1) * Nat.totient (p ^ t) + p ^ t - 1
  refine le_antisymm
    (modDegree_le_of_isPeriodic_prime_pow hp ht hk (isSymmetric_modFun n a (p ^ t))
      (isPeriodic_modFun n a (p ^ t))) ?_
  refine le_modDegree_of_mahlerCoeff_ne_zero (isSymmetric_modFun n a (p ^ t)) hn ?_
  have hagree : ∀ i ≤ d, paddedUnivariate (modFun n a (p ^ t)) i = modIndicator a (p ^ t) i := by
    intro i hi
    have hin : i ≤ n := hi.trans hn
    simp only [paddedUnivariate, hin, ↓reduceIte, univariate_modFun hin, modIndicator, bitVal]
    split_ifs <;> simp_all
  rw [mahlerCoeff, mahlerCoeffZ, fwdDiff_iter_eq_of_eq_on hagree]
  have hshift := modIndicator_mahler_shift (a := a) (ℓ := d) hp ht hk le_rfl
  change ((fwdDiff^[d] (modIndicator a (p ^ t)) 0 : ℤ) : ZMod (p ^ k)) =
    ∑ i ∈ range (d - d + 1),
      (negNatChoose a i : ZMod (p ^ k)) *
        ((fwdDiff^[i + d] (dvdIndicator (p ^ t)) 0 : ℤ) : ZMod (p ^ k)) at hshift
  simp only [Nat.sub_self, zero_add, range_one, sum_singleton, negNatChoose_zero, Int.cast_one,
    one_mul] at hshift
  rw [hshift]
  -- Compare with `modDegree_modFun_zero`
  have hagree0 : ∀ i ≤ d, paddedUnivariate (modFun n 0 (p ^ t)) i = dvdIndicator (p ^ t) i := by
    intro i hi
    have hin : i ≤ n := hi.trans hn
    simp only [paddedUnivariate, hin, ↓reduceIte, univariate_modFun hin, Nat.zero_mod,
      Nat.dvd_iff_mod_eq_zero, dvdIndicator, bitVal]
    split_ifs <;> simp_all
  intro hzero
  have hzero0 : mahlerCoeff (p ^ k) (modFun n 0 (p ^ t)) d = 0 := by
    rwa [mahlerCoeff, mahlerCoeffZ, fwdDiff_iter_eq_of_eq_on hagree0]
  have hdeg0 := modDegree_modFun_zero hp ht hk hn
  have hle : modDegree (p ^ k) (modFun n 0 (p ^ t)) ≤ d - 1 := by
    rw [modDegree_le_iff_mahlerCoeff (p ^ k) (isSymmetric_modFun n 0 (p ^ t))]
    intro ℓ hgt hℓn
    by_cases hℓd : ℓ = d
    · exact hℓd ▸ hzero0
    · have hgt' : d < ℓ := by omega
      exact (modDegree_le_iff_mahlerCoeff (p ^ k) (isSymmetric_modFun n 0 (p ^ t)) d).mp
        hdeg0.le ℓ hgt' hℓn
  have hdpos : 1 ≤ d := by
    have hp2 : 2 ≤ p := hp.two_le
    have hpt : 2 ≤ p ^ t := by
      calc 2 ≤ p ^ 1 := by simpa using hp2
        _ ≤ p ^ t := Nat.pow_le_pow_right hp.pos ht
    omega
  omega

/-! ### Semantic characterization lemmas -/

lemma fwdDiff_apply (F : ℕ → ℤ) (a : ℕ) : fwdDiff F a = F (a + 1) - F a := rfl

lemma paddedUnivariate_apply {n : ℕ} (f : BooleanFunction n) (t : ℕ) :
    paddedUnivariate f t = if t ≤ n then bitVal ℤ (univariate f t) else 0 := rfl

lemma mahlerCoeffZ_eq {n : ℕ} (f : BooleanFunction n) (j : ℕ) :
    mahlerCoeffZ f j = fwdDiff^[j] (paddedUnivariate f) 0 := rfl

lemma mahlerCoeff_eq (m : ℕ) {n : ℕ} (f : BooleanFunction n) (j : ℕ) :
    mahlerCoeff m f j = (mahlerCoeffZ f j : ZMod m) := rfl

lemma modIndicator_apply (a m x : ℕ) :
    modIndicator a m x = if x % m = a % m then 1 else 0 := rfl

end Papers.lipics_icalp_2020_100
