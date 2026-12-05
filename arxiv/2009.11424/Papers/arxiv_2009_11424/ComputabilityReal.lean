module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anggha Nugraha, Maarten McKubre-Jordens,
   Hannes Diener, "Na\"ive Infinitesimal Analysis: Its Construction and Its Properties",
   arXiv:2009.11424, https://arxiv.org/abs/2009.11424. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_11424.Defs
public import PaperLib.Computability.ComputableAnalysis.CauchyReal
public import PaperLib.Computability.ComputableAnalysis.RepresentedSpace
public import PaperLib.Computability.ComputableAnalysis.WordMachine
public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
public import PaperLib.Computability.Weihrauch.Representation
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Computable Real Numbers and Decimal Representation

This module formalizes the real-number computability background from Section 6 of the paper using
canonical Type-2 representations on `PaperLib.Computability`:

- Equivalence between rapid Cauchy-sequence computable reals (`Computability.cauchyRepReal`) and
  integer-approximation computability (`IsIntApproxComputableReal`).
- Computable Taylor partial sums `expOneApprox` and computability of $e = \exp 1$.
- Decimal representation $\mathbb{R}_d$: non-computability of addition on `decimalRepIci` together
  with equivalence of computable points (`decimalRepIci` vs `cauchyRepIci`) and pointwise closure
  of computable decimal reals under addition.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2009_11424

open Computability Weihrauch

/-! ### Private Combinators -/

private abbrev encodeRat (q : ℚ) : ℕ := @Encodable.encode ℚ Primcodable.toEncodable q

private theorem ofNat_encodeRat (q : ℚ) : Denumerable.ofNat ℚ (encodeRat q) = q :=
  Denumerable.ofNat_encode q

private theorem nat_le_two_pow (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  exact_mod_cast Nat.lt_two_pow_self.le

private theorem computable_two_pow : Computable fun n : ℕ ↦ 2 ^ n := by
  have hrec := Computable.nat_rec (α := ℕ) Computable.id (Computable.const 1)
    (Primrec.nat_mul.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.const 2)).to₂
  refine hrec.of_eq fun n ↦ ?_
  dsimp only [id]
  induction n with
  | zero => rfl
  | succ k ih => simp [pow_succ, ih]

private def ratLtBool (p : ℚ × ℚ) : Bool := decide (p.1 < p.2)

private theorem ratLtBool_eq_true_iff (p : ℚ × ℚ) : ratLtBool p = true ↔ p.1 < p.2 := by
  simp [ratLtBool]

private theorem computable_ratLtBool : Computable ratLtBool := by
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.mp computablePred_rat_lt
  refine hf.of_eq fun p ↦ ?_
  have h : (p.1 < p.2) = (f p = true) := congrFun hfeq p
  cases hfp : f p <;> simp [ratLtBool, h, hfp]

/-! ### Computable Real Numbers and Integer-Approximation Characterization -/

/-- A real number `a` is integer-approximation computable if a computable function `f : ℕ → ℤ`
approximates `a` within `1 / n` for every positive integer `n`. -/
def IsIntApproxComputableReal (a : ℝ) : Prop :=
  ∃ f : ℕ → ℤ, Computable f ∧
    ∀ n : ℕ+, ((f n : ℝ) - 1) / (n : ℝ) ≤ a ∧ a ≤ ((f n : ℝ) + 1) / (n : ℝ)

theorem isIntApproxComputableReal_def (a : ℝ) :
    IsIntApproxComputableReal a =
      (∃ f : ℕ → ℤ, Computable f ∧
        ∀ n : ℕ+, ((f n : ℝ) - 1) / (n : ℝ) ≤ a ∧ a ≤ ((f n : ℝ) + 1) / (n : ℝ)) := by
  rfl

private def roundRat (q : ℚ) : ℤ :=
  let k : ℕ := (2 * q.num.natAbs + q.den) / (2 * q.den)
  if q.num < 0 then -(k : ℤ) else (k : ℤ)

private theorem computable_roundRat : Computable roundRat := by
  have hnum : Computable Rat.num := computable_rat_num
  have hden : Computable Rat.den := computable_rat_den
  have hk : Computable fun q : ℚ ↦ (2 * q.num.natAbs + q.den) / (2 * q.den) :=
    Primrec.nat_div.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) (primrec_int_natAbs.to_comp.comp hnum))
        hden)
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) hden)
  have hneg : Computable fun q : ℚ ↦ ratLtBool (q, 0) :=
    computable_ratLtBool.comp (Computable.id.pair (Computable.const (0 : ℚ)))
  refine (Computable.cond hneg
    (primrec_int_neg.to_comp.comp (primrec_int_ofNat.to_comp.comp hk))
    (primrec_int_ofNat.to_comp.comp hk)).of_eq fun q ↦ ?_
  have hiff : q < 0 ↔ q.num < 0 := by
    rw [← Rat.cast_lt_zero (K := ℝ), Rat.cast_def, div_neg_iff]
    have hd : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
      · linarith
      · exact_mod_cast h1
    · intro h
      exact Or.inr ⟨by exact_mod_cast h, hd⟩
  dsimp only [roundRat]
  cases hb : ratLtBool (q, 0)
  · have hnot : ¬ q.num < 0 := fun h ↦ by
      have := (ratLtBool_eq_true_iff (q, 0)).mpr (hiff.mpr h)
      simp [hb] at this
    simp [hnot]
  · have hlt : q.num < 0 := hiff.mp ((ratLtBool_eq_true_iff (q, 0)).mp hb)
    simp [hlt]

private theorem abs_sub_roundRat_le_half (q : ℚ) :
    |(q : ℝ) - (roundRat q : ℝ)| ≤ (1 : ℝ) / 2 := by
  set d : ℕ := q.den
  have hd_pos : 0 < d := q.den_pos
  have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  set u : ℕ := q.num.natAbs
  set k : ℕ := (2 * u + d) / (2 * d)
  have hdiv_le : 2 * d * k ≤ 2 * u + d := Nat.mul_div_le (2 * u + d) (2 * d)
  have hdiv_lt : 2 * u + d < 2 * d * (k + 1) := by
    have := Nat.lt_mul_div_succ (2 * u + d) (show 0 < 2 * d by omega)
    simpa [k, mul_comm, mul_left_comm, mul_assoc] using this
  have hdiv_leR : (2 : ℝ) * d * k ≤ 2 * u + d := by exact_mod_cast hdiv_le
  have hdiv_ltR : (2 : ℝ) * u + d < 2 * d * (k + 1) := by exact_mod_cast hdiv_lt
  have hq_cast : (q : ℝ) = (q.num : ℝ) / (d : ℝ) := Rat.cast_def q
  rw [hq_cast]
  by_cases hneg : q.num < 0
  · have hnum_eq : (q.num : ℝ) = -(u : ℝ) := by
      have : q.num = -(u : ℤ) := by omega
      exact_mod_cast this
    have hr : (roundRat q : ℝ) = -(k : ℝ) := by
      simp only [roundRat, hneg, ↓reduceIte, Int.cast_neg, Int.cast_natCast, k, u, d]
    rw [hnum_eq, hr, abs_le]
    constructor
    · field_simp [hd_posR.ne']; linarith
    · field_simp [hd_posR.ne']; linarith
  · have hnum_eq : (q.num : ℝ) = (u : ℝ) := by
      have : q.num = (u : ℤ) := by omega
      exact_mod_cast this
    have hr : (roundRat q : ℝ) = (k : ℝ) := by
      simp only [roundRat, hneg, ↓reduceIte, Int.cast_natCast, k, u, d]
    rw [hnum_eq, hr, abs_le]
    constructor
    · field_simp [hd_posR.ne']; linarith
    · field_simp [hd_posR.ne']; linarith

/-- Equivalence between rapid Cauchy-sequence computable reals and integer-approximation
computable reals. -/
theorem isComputablePoint_cauchyRepReal_iff_intApprox (a : ℝ) :
    Computability.cauchyRepReal.IsComputablePoint a ↔ IsIntApproxComputableReal a := by
  rw [Representation.isComputablePoint_iff]
  constructor
  · rintro ⟨p, hp, ha⟩
    refine ⟨fun n ↦ roundRat ((n : ℚ) * Denumerable.ofNat ℚ (p (n + 1))), ?_, fun n ↦ ?_⟩
    · exact computable_roundRat.comp
        (computable_rat_mul.comp computable_rat_ofNat
          ((Computable.ofNat ℚ).comp (hp.comp Computable.succ)))
    · set q : ℚ := Denumerable.ofNat ℚ (p ((n : ℕ) + 1))
      have hq : |a - (q : ℝ)| ≤ (2 : ℝ) ^ (-(((n : ℕ) + 1 : ℕ) : ℤ)) :=
        abs_sub_ofNat_le_of_mem_cauchyRepReal ha ((n : ℕ) + 1)
      have hn_pos : (0 : ℝ) < ((n : ℕ) : ℝ) := Nat.cast_pos.mpr n.pos
      have hpow : ((n : ℕ) : ℝ) * (2 : ℝ) ^ (-(((n : ℕ) + 1 : ℕ) : ℤ)) ≤ 1 / 2 := by
        rw [zpow_neg, zpow_natCast, pow_succ, ← div_eq_mul_inv,
          div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        have := nat_le_two_pow (n : ℕ)
        linarith
      have hcast : (((n : ℕ) : ℚ) * q : ℝ) = ((n : ℕ) : ℝ) * (q : ℝ) := by push_cast; rfl
      have h1 : |((n : ℕ) : ℝ) * a - ((n : ℕ) : ℝ) * (q : ℝ)| ≤ 1 / 2 := by
        rw [← mul_sub, abs_mul, abs_of_pos hn_pos]
        exact (mul_le_mul_of_nonneg_left hq hn_pos.le).trans hpow
      have h2 : |((n : ℕ) : ℝ) * (q : ℝ) - (roundRat ((n : ℕ) * q) : ℝ)| ≤ 1 / 2 := by
        have := abs_sub_roundRat_le_half ((n : ℕ) * q)
        rwa [Rat.cast_mul, Rat.cast_natCast] at this
      have htri : |((n : ℕ) : ℝ) * a - (roundRat ((n : ℕ) * q) : ℝ)| ≤ 1 := by
        calc |((n : ℕ) : ℝ) * a - (roundRat ((n : ℕ) * q) : ℝ)|
            = |(((n : ℕ) : ℝ) * a - ((n : ℕ) : ℝ) * (q : ℝ)) +
                (((n : ℕ) : ℝ) * (q : ℝ) - (roundRat ((n : ℕ) * q) : ℝ))| := by ring_nf
          _ ≤ |((n : ℕ) : ℝ) * a - ((n : ℕ) : ℝ) * (q : ℝ)| +
                |((n : ℕ) : ℝ) * (q : ℝ) - (roundRat ((n : ℕ) * q) : ℝ)| := abs_add_le _ _
          _ ≤ 1 / 2 + 1 / 2 := add_le_add h1 h2
          _ = 1 := by norm_num
      have habs := abs_le.mp htri
      constructor
      · rw [div_le_iff₀ hn_pos]; linarith
      · rw [le_div_iff₀ hn_pos]; linarith
  · rintro ⟨f, hf, hbound⟩
    let q : ℕ → ℚ := fun m ↦ (f (2 ^ (m + 1)) : ℚ) / ((2 ^ (m + 1) : ℕ) : ℚ)
    have hq_comp : Computable q :=
      computable_rat_div.comp
        (computable_rat_ofInt.comp (hf.comp (computable_two_pow.comp Computable.succ)))
        (computable_rat_ofNat.comp (computable_two_pow.comp Computable.succ))
    refine ⟨fun m ↦ encodeRat (q m), Computable.encode.comp hq_comp, ?_⟩
    apply mem_cauchyRepReal_of_abs_sub_le
    intro m
    have hpos : 0 < 2 ^ (m + 1) := pow_pos (by norm_num) (m + 1)
    obtain ⟨hlo, hhi⟩ := hbound ⟨2 ^ (m + 1), hpos⟩
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
    have hq_eq : (Denumerable.ofNat ℚ (encodeRat (q m)) : ℝ) =
        (f (2 ^ (m + 1)) : ℝ) / (2 : ℝ) ^ (m + 1) := by
      rw [ofNat_encodeRat]; simp [q]
    rw [hq_eq, abs_le]
    have hpow_inv : (2 : ℝ) ^ (-((m : ℤ) + 1)) = 1 / (2 : ℝ) ^ (m + 1) := by
      rw [show -((m : ℤ) + 1) = -((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
        one_div]
    rw [hpow_inv]
    simp only [PNat.mk_coe, Nat.cast_pow, Nat.cast_ofNat] at hlo hhi
    constructor <;> linarith [sub_div (f (2 ^ (m + 1)) : ℝ) 1 ((2 : ℝ) ^ (m + 1)),
      add_div (f (2 ^ (m + 1)) : ℝ) 1 ((2 : ℝ) ^ (m + 1))]

/-! ### Taylor Partial Sums and Computability of $e = \exp 1$ -/

/-- The `n`-th Taylor partial sum $\sum_{k=0}^{n-1} 1 / k!$ approximating $e = \exp 1$. -/
def expOneApprox : ℕ → ℚ
  | 0 => 0
  | n + 1 => expOneApprox n + (1 : ℚ) / (n.factorial : ℚ)

theorem expOneApprox_zero : expOneApprox 0 = 0 := by rfl

theorem expOneApprox_succ (n : ℕ) :
    expOneApprox (n + 1) = expOneApprox n + (1 : ℚ) / (n.factorial : ℚ) := by rfl

theorem expOneApprox_eq_sum (n : ℕ) :
    expOneApprox n = ∑ k ∈ Finset.range n, (1 : ℚ) / (k.factorial : ℚ) := by
  induction n with
  | zero => simp [expOneApprox_zero]
  | succ k ih => simp [expOneApprox_succ, Finset.sum_range_succ, ih]

/-- The sequence of rational Taylor partial sums `expOneApprox` is computable. -/
theorem computable_expOneApprox : Computable expOneApprox := by
  have hfac : Computable Nat.factorial := by
    have hrec := Computable.nat_rec (α := ℕ) Computable.id (Computable.const 1)
      (Primrec.nat_mul.to_comp.comp
        (Computable.succ.comp (Computable.fst.comp Computable.snd))
        (Computable.snd.comp Computable.snd)).to₂
    refine hrec.of_eq fun n ↦ ?_
    dsimp only [id]
    induction n with
    | zero => rfl
    | succ k ih => simp [Nat.factorial_succ, ih]
  have hrec := Computable.nat_rec (α := ℕ) Computable.id (Computable.const (0 : ℚ))
    (computable_rat_add.comp (Computable.snd.comp Computable.snd)
      (computable_rat_div.comp (Computable.const (1 : ℚ))
        (computable_rat_ofNat.comp (hfac.comp (Computable.fst.comp Computable.snd))))).to₂
  refine hrec.of_eq fun n ↦ ?_
  dsimp only [id]
  induction n with
  | zero => rfl
  | succ k ih => dsimp only; rw [expOneApprox_succ, ih]

/-- Error bound for `expOneApprox (m + 4)` approximating `Real.exp 1`. -/
theorem abs_exp_one_sub_approx_le (m : ℕ) :
    |Real.exp 1 - (expOneApprox (m + 4) : ℝ)| ≤ (2 : ℝ) ^ (-((m : ℤ) + 1)) := by
  have hsum_cast : (expOneApprox (m + 4) : ℝ) =
      ∑ k ∈ Finset.range (m + 4), (1 : ℝ) ^ k / (k.factorial : ℝ) := by
    rw [expOneApprox_eq_sum, Rat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by simp
  rw [hsum_cast]
  have hlo : ∑ k ∈ Finset.range (m + 4), (1 : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp 1 :=
    Real.sum_le_exp_of_nonneg (by norm_num) (m + 4)
  have hhi : Real.exp 1 ≤ (∑ k ∈ Finset.range (m + 4), (1 : ℝ) ^ k / (k.factorial : ℝ)) +
      (1 : ℝ) ^ (m + 4) * ((m + 4 : ℕ) + 1) / (((m + 4).factorial : ℝ) * (m + 4 : ℕ)) :=
    Real.exp_bound' (by norm_num) le_rfl (by omega)
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  have htwo_le_fac : ∀ k : ℕ, 2 ^ (k + 1) ≤ (k + 3).factorial := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ, show k + 1 + 3 = (k + 3) + 1 by omega, Nat.factorial_succ]
      nlinarith
  have hrem : (1 : ℝ) ^ (m + 4) * ((m + 4 : ℕ) + 1) /
      (((m + 4).factorial : ℝ) * (m + 4 : ℕ)) ≤ (2 : ℝ) ^ (-((m : ℤ) + 1)) := by
    rw [one_pow, one_mul, show -((m : ℤ) + 1) = -((m + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, ← one_div]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [one_mul]
    have hfac_eq : ((m + 4).factorial : ℝ) = ((m + 4 : ℕ) : ℝ) * ((m + 3).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (m + 3)
    have htwoR : (2 : ℝ) ^ (m + 1) ≤ ((m + 3).factorial : ℝ) := by exact_mod_cast htwo_le_fac m
    rw [hfac_eq]
    have hm1 : (4 : ℝ) ≤ ((m + 4 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ m + 4 by omega)
    nlinarith
  linarith

/-- Euler's constant `Real.exp 1` is a computable real number. -/
theorem isComputablePoint_cauchyRepReal_exp_one :
    Computability.cauchyRepReal.IsComputablePoint (Real.exp 1) := by
  rw [Representation.isComputablePoint_iff]
  refine ⟨fun m ↦ encodeRat (expOneApprox (m + 4)),
    Computable.encode.comp (computable_expOneApprox.comp
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 4))), ?_⟩
  apply mem_cauchyRepReal_of_abs_sub_le
  intro m
  rw [ofNat_encodeRat]
  exact abs_exp_one_sub_approx_le m

/-! ### Decimal Representation $\mathbb{R}_d$ -/

/-- Addition is not computable with respect to the decimal representation on `[0, ∞)`. -/
theorem not_isComputableMap_add_decimalRepIci :
    ¬ Computability.IsComputableMap
      (Computability.decimalRepIci.prod Computability.decimalRepIci)
      Computability.decimalRepIci
      (((fun xy : Set.Ici (0 : ℝ) × Set.Ici (0 : ℝ) ↦
        (⟨xy.1.1 + xy.2.1, add_nonneg xy.1.2 xy.2.2⟩ : Set.Ici (0 : ℝ))) :
        Set.Ici (0 : ℝ) × Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ)) : _ →. _) := by
  intro hadd
  let addFn : Set.Ici (0 : ℝ) × Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ) :=
    fun xy ↦ ⟨xy.1.1 + xy.2.1, add_nonneg xy.1.2 xy.2.2⟩
  have hadd' : IsComputableMap (decimalRepIci.prod decimalRepIci) decimalRepIci
      (addFn : Set.Ici (0 : ℝ) × Set.Ici (0 : ℝ) →. Set.Ici (0 : ℝ)) := hadd
  have hid : IsComputableMap decimalRepIci decimalRepIci
      ((id : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ)) : _ →. _) :=
    IsComputableMap.id decimalRepIci
  have hdbl := hadd'.comp_total (IsComputableMap.prodMk_total hid hid)
  have htri := hadd'.comp_total (IsComputableMap.prodMk_total hdbl hid)
  have heq : (addFn ∘ fun x : Set.Ici (0 : ℝ) ↦
      ((addFn ∘ fun z : Set.Ici (0 : ℝ) ↦ (id z, id z)) x, id x)) = mulThreeIci := by
    funext x
    apply Subtype.ext
    change (x.1 + x.1) + x.1 = (mulThreeIci x : ℝ)
    rw [coe_mulThreeIci]; ring
  rw [heq] at htri
  exact not_isComputableMap_mulThree_decimalRepIci htri

private def ratDecimalRem (a b : ℕ) : ℕ → ℕ
  | 0 => a % b
  | k + 1 => (10 * ratDecimalRem a b k) % b

private def ratDecimalStream (a b : ℕ) : ℕ → ℕ
  | 0 => a / b
  | k + 1 => (10 * ratDecimalRem a b k) / b

private theorem computable_ratDecimalStream (a b : ℕ) : Computable (ratDecimalStream a b) := by
  have hrem : Computable (ratDecimalRem a b) := by
    have hrec := Computable.nat_rec (α := ℕ) Computable.id (Computable.const (a % b))
      (Primrec.nat_mod.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 10) (Computable.snd.comp Computable.snd))
        (Computable.const b)).to₂
    refine hrec.of_eq fun n ↦ ?_
    dsimp only [id]
    induction n with
    | zero => rfl
    | succ k ih => simp [ratDecimalRem, ih]
  have hcases := Computable.nat_rec (α := ℕ) Computable.id (Computable.const (a / b))
    (Primrec.nat_div.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 10)
        (hrem.comp (Computable.fst.comp Computable.snd)))
      (Computable.const b)).to₂
  exact hcases.of_eq fun n ↦ by cases n <;> rfl

private theorem isDecimalStream_ratDecimalStream (a : ℕ) {b : ℕ} (hb : 0 < b) :
    IsDecimalStream (ratDecimalStream a b) := by
  rw [isDecimalStream_iff]
  intro k
  have hlt : ratDecimalRem a b k < b := by
    cases k with
    | zero => exact Nat.mod_lt a hb
    | succ k => exact Nat.mod_lt _ hb
  change (10 * ratDecimalRem a b k) / b ≤ 9
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hb).mpr (by omega))

private theorem ratDecimalStream_partial_sum (a : ℕ) {b : ℕ} (hb : 0 < b) (N : ℕ) :
    (ratDecimalStream a b 0 : ℝ) +
      (∑ k ∈ Finset.range N, (ratDecimalStream a b (k + 1) : ℝ) / (10 : ℝ) ^ (k + 1)) +
      (ratDecimalRem a b N : ℝ) / ((b : ℝ) * (10 : ℝ) ^ N) = (a : ℝ) / (b : ℝ) := by
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, pow_zero, mul_one,
      ratDecimalStream, ratDecimalRem]
    have hdiv : (b : ℝ) * (a / b : ℕ) + (a % b : ℕ) = (a : ℝ) := by
      exact_mod_cast Nat.div_add_mod a b
    field_simp [hbR]; linarith
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hstep : (b : ℝ) * (ratDecimalStream a b (N + 1) : ℝ) +
        (ratDecimalRem a b (N + 1) : ℝ) = 10 * (ratDecimalRem a b N : ℝ) := by
      exact_mod_cast Nat.div_add_mod (10 * ratDecimalRem a b N) b
    have h10 : (10 : ℝ) ^ N ≠ 0 := by positivity
    have h10' : (10 : ℝ) ^ (N + 1) = (10 : ℝ) ^ N * 10 := pow_succ 10 N
    rw [h10']
    field_simp [hbR, h10]
    linarith

private theorem decimalStreamEval_ratDecimalStream (a : ℕ) {b : ℕ} (hb : 0 < b) :
    decimalStreamEval (ratDecimalStream a b) = (a : ℝ) / (b : ℝ) := by
  have hdec := isDecimalStream_ratDecimalStream a hb
  have htend : Filter.Tendsto (fun N ↦ (ratDecimalStream a b 0 : ℝ) +
      ∑ k ∈ Finset.range N, (ratDecimalStream a b (k + 1) : ℝ) / (10 : ℝ) ^ (k + 1))
      Filter.atTop (nhds (decimalStreamEval (ratDecimalStream a b))) := by
    rw [decimalStreamEval_def]
    exact tendsto_const_nhds.add hdec.summable_decimalDigits.hasSum.tendsto_sum_nat
  have hrem_tend : Filter.Tendsto
      (fun N ↦ (ratDecimalRem a b N : ℝ) / ((b : ℝ) * (10 : ℝ) ^ N))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun N ↦ by positivity) (fun N ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num))
    have hlt : ratDecimalRem a b N < b := by
      cases N with
      | zero => exact Nat.mod_lt a hb
      | succ k => exact Nat.mod_lt _ hb
    have hltR : (ratDecimalRem a b N : ℝ) ≤ (b : ℝ) := by exact_mod_cast hlt.le
    rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 10) N]
  have hsum_tend := htend.add hrem_tend
  have hconst : (fun N ↦ (ratDecimalStream a b 0 : ℝ) +
      (∑ k ∈ Finset.range N, (ratDecimalStream a b (k + 1) : ℝ) / (10 : ℝ) ^ (k + 1)) +
      (ratDecimalRem a b N : ℝ) / ((b : ℝ) * (10 : ℝ) ^ N)) = fun _ ↦ (a : ℝ) / (b : ℝ) :=
    funext (ratDecimalStream_partial_sum a hb)
  rw [hconst, add_zero] at hsum_tend
  exact tendsto_nhds_unique hsum_tend tendsto_const_nhds

/-- A nonnegative real number has a computable decimal representation iff it is Cauchy-computable.
-/
theorem isComputablePoint_decimalRepIci_iff_cauchyRepIci (x : Set.Ici (0 : ℝ)) :
    Computability.decimalRepIci.IsComputablePoint x ↔
      Computability.cauchyRepIci.IsComputablePoint x := by
  constructor
  · intro hx
    exact isComputableMap_id_decimalRepIci_cauchyRepIci.isComputablePoint_of_mem hx
      (by simp [PFun.id])
  · intro hx
    rw [Representation.isComputablePoint_iff]
    by_cases hrat : ∃ q : ℚ, x.1 = (q : ℝ)
    · rcases hrat with ⟨q, hq⟩
      have hq_nonneg : 0 ≤ q := by exact_mod_cast (hq ▸ x.2 : (0 : ℝ) ≤ (q : ℝ))
      have hnum_nonneg : 0 ≤ q.num := Rat.num_nonneg.mpr hq_nonneg
      set a : ℕ := q.num.toNat
      have ha : (a : ℝ) / (q.den : ℝ) = x.1 := by
        rw [hq, Rat.cast_def]
        have haZ : (a : ℤ) = q.num := Int.toNat_of_nonneg hnum_nonneg
        have haR : (a : ℝ) = (q.num : ℝ) := by exact_mod_cast haZ
        rw [haR]
      refine ⟨ratDecimalStream a q.den, computable_ratDecimalStream a q.den, ?_⟩
      rw [mem_decimalRepIci_iff]
      exact ⟨isDecimalStream_ratDecimalStream a q.den_pos,
        (decimalStreamEval_ratDecimalStream a q.den_pos).trans ha⟩
    · obtain ⟨p, hp, hxp⟩ := Representation.isComputablePoint_iff.mp hx
      rw [mem_cauchyRepIci_iff] at hxp
      let pred : ℕ × ℕ → Bool := fun ks ↦
        let k := ks.1
        let m := ks.2.unpair.1
        let z := ks.2.unpair.2
        let q := Denumerable.ofNat ℚ (p m)
        let err : ℚ := (2 : ℚ) ^ (-(m : ℤ))
        ratLtBool ((z : ℚ), (10 : ℚ) ^ k * (q - err)) &&
          ratLtBool ((10 : ℚ) ^ k * (q + err), ((z + 1 : ℕ) : ℚ))
      have hpred_comp : Computable pred := by
        have hk : Computable fun ks : ℕ × ℕ ↦ ks.1 := Computable.fst
        have hm : Computable fun ks : ℕ × ℕ ↦ ks.2.unpair.1 :=
          Computable.fst.comp (Primrec.unpair.to_comp.comp Computable.snd)
        have hz : Computable fun ks : ℕ × ℕ ↦ ks.2.unpair.2 :=
          Computable.snd.comp (Primrec.unpair.to_comp.comp Computable.snd)
        have hq : Computable fun ks : ℕ × ℕ ↦ Denumerable.ofNat ℚ (p ks.2.unpair.1) :=
          (Computable.ofNat ℚ).comp (hp.comp hm)
        have herr : Computable fun ks : ℕ × ℕ ↦ (2 : ℚ) ^ (-(ks.2.unpair.1 : ℤ)) :=
          computable_rat_zpow.comp (Computable.const (2 : ℚ))
            (primrec_int_neg.to_comp.comp (primrec_int_ofNat.to_comp.comp hm))
        have h10 : Computable fun ks : ℕ × ℕ ↦ (10 : ℚ) ^ ks.1 :=
          computable_rat_pow.comp (Computable.const (10 : ℚ)) hk
        have hlo := computable_ratLtBool.comp
          ((computable_rat_ofNat.comp hz).pair
            (computable_rat_mul.comp h10 (computable_rat_sub.comp hq herr)))
        have hhi := computable_ratLtBool.comp
          ((computable_rat_mul.comp h10 (computable_rat_add.comp hq herr)).pair
            (computable_rat_ofNat.comp (Computable.succ.comp hz)))
        exact (Computable.cond hlo hhi (Computable.const false)).of_eq fun ks ↦ by
          dsimp only [pred]; cases ratLtBool _ <;> simp
      have hexists : ∀ k : ℕ, ∃ s : ℕ, pred (k, s) = true := by
        intro k
        set y : ℝ := (10 : ℝ) ^ k * x.1
        have hy_nonneg : 0 ≤ y := mul_nonneg (by positivity) x.2
        set z : ℕ := ⌊y⌋₊
        have hz_le : (z : ℝ) ≤ y := Nat.floor_le hy_nonneg
        have hz_lt : (z : ℝ) < y := lt_of_le_of_ne hz_le fun heq ↦ hrat
          ⟨(z : ℚ) / (10 : ℚ) ^ k, by
            have h10 : ((10 : ℝ) ^ k) ≠ 0 := by positivity
            push_cast; rw [eq_div_iff h10, mul_comm]; exact heq.symm⟩
        have hy_lt : y < (z + 1 : ℕ) := by exact_mod_cast Nat.lt_floor_add_one y
        set δ : ℝ := min (y - z) ((z + 1 : ℕ) - y)
        have hδ : 0 < δ := lt_min (sub_pos.mpr hz_lt) (sub_pos.mpr hy_lt)
        obtain ⟨m, hm⟩ := exists_nat_gt ((2 * (10 : ℝ) ^ k) / δ)
        have h2m : (2 : ℝ) ^ (-(m : ℤ)) < δ / (2 * (10 : ℝ) ^ k) := by
          rw [zpow_neg, zpow_natCast, ← one_div,
            div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
          calc (2 * (10 : ℝ) ^ k) = ((2 * (10 : ℝ) ^ k) / δ) * δ := by
                field_simp [hδ.ne']
            _ < (m : ℝ) * δ := mul_lt_mul_of_pos_right hm hδ
            _ ≤ (2 : ℝ) ^ m * δ := mul_le_mul_of_nonneg_right (nat_le_two_pow m) hδ.le
            _ = δ * (2 : ℝ) ^ m := mul_comm _ _
        have hxm := abs_sub_ofNat_le_of_mem_cauchyRepReal hxp m
        set q : ℚ := Denumerable.ofNat ℚ (p m)
        have h10_err : (10 : ℝ) ^ k * (2 * (2 : ℝ) ^ (-(m : ℤ))) < δ := by
          have := mul_lt_mul_of_pos_left h2m (by positivity : (0 : ℝ) < 2 * (10 : ℝ) ^ k)
          rw [mul_div_cancel₀ _ (by positivity)] at this
          linarith
        refine ⟨Nat.pair m z, ?_⟩
        simp only [pred, Nat.unpair_pair, Bool.and_eq_true, ratLtBool_eq_true_iff]
        constructor
        · rw [← Rat.cast_lt (K := ℝ)]; push_cast
          have := (abs_le.mp hxm).2
          have hmin : δ ≤ y - z := min_le_left _ _
          have hmul := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ k)
          linarith
        · rw [← Rat.cast_lt (K := ℝ)]; push_cast
          have := (abs_le.mp hxm).1
          have hmin : δ ≤ (z + 1 : ℕ) - y := min_le_right _ _
          have hmul := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ k)
          push_cast at hmin; linarith
      let pfun : ℕ → ℕ →. Bool := fun k s ↦ Part.some (pred (k, s))
      have hpart : Partrec fun k : ℕ ↦ Nat.rfind (pfun k) :=
        Partrec.rfind hpred_comp.partrec
      let sFun : ℕ → ℕ := fun k ↦ Nat.find (hexists k)
      have hsFun_comp : Computable sFun := by
        rw [Computable]
        refine hpart.of_eq fun k ↦ ?_
        ext v
        change v ∈ Nat.rfind (pfun k) ↔ v ∈ Part.some (sFun k)
        rw [Nat.mem_rfind, Part.mem_some_iff]
        simp only [pfun, Part.mem_some_iff, sFun]
        constructor
        · rintro ⟨hv, hmin⟩
          exact ((Nat.find_eq_iff (hexists k)).mpr ⟨hv.symm, fun j hj ↦ by
            have := hmin hj; simp_all⟩).symm
        · rintro rfl
          exact ⟨(Nat.find_spec (hexists k)).symm, fun {j} hj ↦ by
            have hne := Nat.find_min (hexists k) hj
            cases hb : pred (k, j) <;> simp_all⟩
      let F : ℕ → ℕ := fun k ↦ (sFun k).unpair.2
      have hF_comp : Computable F :=
        Computable.snd.comp (Primrec.unpair.to_comp.comp hsFun_comp)
      have hF_eq : ∀ k : ℕ, F k = ⌊(10 : ℝ) ^ k * x.1⌋₊ := by
        intro k
        have hspec : pred (k, sFun k) = true := Nat.find_spec (hexists k)
        simp only [pred, Bool.and_eq_true, ratLtBool_eq_true_iff] at hspec
        set m := (sFun k).unpair.1
        set z := F k
        set q : ℚ := Denumerable.ofNat ℚ (p m)
        have hxm := abs_sub_ofNat_le_of_mem_cauchyRepReal hxp m
        have hlo : (z : ℝ) < (10 : ℝ) ^ k * ((q : ℝ) - (2 : ℝ) ^ (-(m : ℤ))) := by
          have h1 : (((z : ℚ) : ℝ)) < (((10 : ℚ) ^ k * (q - (2 : ℚ) ^ (-(m : ℤ))) : ℚ) : ℝ) :=
            (Rat.cast_lt (K := ℝ)).mpr hspec.1
          push_cast at h1; exact h1
        have hhi : (10 : ℝ) ^ k * ((q : ℝ) + (2 : ℝ) ^ (-(m : ℤ))) < ((z + 1 : ℕ) : ℝ) := by
          have h2 : (((10 : ℚ) ^ k * (q + (2 : ℚ) ^ (-(m : ℤ))) : ℚ) : ℝ) <
              ((((z + 1 : ℕ) : ℚ) : ℝ)) :=
            (Rat.cast_lt (K := ℝ)).mpr hspec.2
          push_cast at h2; push_cast; exact h2
        have h10_nonneg : (0 : ℝ) ≤ (10 : ℝ) ^ k := by positivity
        have hy_lo : (z : ℝ) ≤ (10 : ℝ) ^ k * x.1 := by
          have := mul_le_mul_of_nonneg_left (abs_le.mp hxm).1 h10_nonneg
          linarith
        have hy_hi : (10 : ℝ) ^ k * x.1 < (z : ℝ) + 1 := by
          have := mul_le_mul_of_nonneg_left (abs_le.mp hxm).2 h10_nonneg
          push_cast at hhi; linarith
        exact (Nat.floor_eq_iff (mul_nonneg h10_nonneg x.2)).mpr ⟨hy_lo, hy_hi⟩ |>.symm
      let d : ℕ → ℕ := fun n ↦ match n with
        | 0 => F 0
        | k + 1 => F (k + 1) - 10 * F k
      have hd_comp : Computable d := by
        have hcases := Computable.nat_rec (α := ℕ) Computable.id (Computable.const (F 0))
          (Primrec.nat_sub.to_comp.comp
            (hF_comp.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))
            (Primrec.nat_mul.to_comp.comp (Computable.const 10)
              (hF_comp.comp (Computable.fst.comp Computable.snd)))).to₂
        exact hcases.of_eq fun n ↦ by cases n <;> rfl
      have h10F_le : ∀ k : ℕ, 10 * F k ≤ F (k + 1) := by
        intro k
        rw [hF_eq, hF_eq]
        exact (Nat.le_floor_iff (mul_nonneg (by positivity) x.2)).mpr (by
          have := Nat.floor_le (mul_nonneg (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ k) x.2)
          push_cast; rw [pow_succ]; nlinarith)
      have hd_dec : IsDecimalStream d := by
        rw [isDecimalStream_iff]
        intro k
        change F (k + 1) - 10 * F k ≤ 9
        have hlt : F (k + 1) < 10 * F k + 10 := by
          rw [hF_eq, hF_eq]
          have h1 : ((⌊(10 : ℝ) ^ (k + 1) * x.1⌋₊ : ℕ) : ℝ) ≤ (10 : ℝ) ^ (k + 1) * x.1 :=
            Nat.floor_le (mul_nonneg (by positivity) x.2)
          have h2 : (10 : ℝ) ^ k * x.1 < (⌊(10 : ℝ) ^ k * x.1⌋₊ : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          have h3 : (10 : ℝ) ^ (k + 1) * x.1 = 10 * ((10 : ℝ) ^ k * x.1) := by
            rw [pow_succ]; ring
          have hreal : ((⌊(10 : ℝ) ^ (k + 1) * x.1⌋₊ : ℕ) : ℝ) <
              ((10 * ⌊(10 : ℝ) ^ k * x.1⌋₊ + 10 : ℕ) : ℝ) := by
            push_cast; linarith
          exact_mod_cast hreal
        omega
      have hpart_sum : ∀ N : ℕ,
          (d 0 : ℝ) + ∑ k ∈ Finset.range N, (d (k + 1) : ℝ) / (10 : ℝ) ^ (k + 1) =
            (F N : ℝ) / (10 : ℝ) ^ N := by
        intro N
        induction N with
        | zero => simp [d]
        | succ N ih =>
          rw [Finset.sum_range_succ, ← add_assoc, ih]
          have hsub : (d (N + 1) : ℝ) = (F (N + 1) : ℝ) - 10 * (F N : ℝ) := by
            change ((F (N + 1) - 10 * F N : ℕ) : ℝ) = _
            rw [Nat.cast_sub (h10F_le N)]; push_cast; rfl
          rw [hsub, pow_succ]
          have h10 : (10 : ℝ) ^ N ≠ 0 := by positivity
          field_simp [h10]; ring
      have heval : decimalStreamEval d = x.1 := by
        have htend : Filter.Tendsto (fun N ↦ (d 0 : ℝ) +
            ∑ k ∈ Finset.range N, (d (k + 1) : ℝ) / (10 : ℝ) ^ (k + 1))
            Filter.atTop (nhds (decimalStreamEval d)) := by
          rw [decimalStreamEval_def]
          exact tendsto_const_nhds.add hd_dec.summable_decimalDigits.hasSum.tendsto_sum_nat
        have hF_tend : Filter.Tendsto (fun N ↦ (F N : ℝ) / (10 : ℝ) ^ N)
            Filter.atTop (nhds x.1) := by
          refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
          obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
          refine ⟨N₀, fun N hN ↦ ?_⟩
          rw [Real.dist_eq, abs_lt]
          have h10 : (0 : ℝ) < (10 : ℝ) ^ N := by positivity
          have hlo : (F N : ℝ) ≤ (10 : ℝ) ^ N * x.1 := by
            rw [hF_eq]; exact Nat.floor_le (mul_nonneg h10.le x.2)
          have hhi : (10 : ℝ) ^ N * x.1 < (F N : ℝ) + 1 := by
            rw [hF_eq]; exact Nat.lt_floor_add_one _
          have hinv : 1 / (10 : ℝ) ^ N < ε := by
            rw [div_lt_iff₀ h10]
            have hN_le : (N : ℝ) ≤ (10 : ℝ) ^ N :=
              (nat_le_two_pow N).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) N)
            have hN₀N : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
            have : 1 < ε * (N₀ : ℝ) := (div_lt_iff₀ hε).mp hN₀ |> fun h ↦ by linarith
            nlinarith
          constructor
          · have hlt : x.1 - 1 / (10 : ℝ) ^ N < (F N : ℝ) / (10 : ℝ) ^ N := by
              rw [lt_div_iff₀ h10, sub_mul, one_div_mul_cancel h10.ne']; linarith
            linarith
          · have : (F N : ℝ) / (10 : ℝ) ^ N ≤ x.1 := (div_le_iff₀ h10).mpr (by linarith)
            linarith
        simp_rw [hpart_sum] at htend
        exact tendsto_nhds_unique htend hF_tend
      exact ⟨d, hd_comp, mem_decimalRepIci_iff.mpr ⟨hd_dec, heval⟩⟩

/-- The set of nonnegative reals with computable decimal representations is closed under addition.
-/
theorem isComputablePoint_decimalRepIci_add {x y : Set.Ici (0 : ℝ)}
    (hx : Computability.decimalRepIci.IsComputablePoint x)
    (hy : Computability.decimalRepIci.IsComputablePoint y) :
    Computability.decimalRepIci.IsComputablePoint ⟨x.1 + y.1, add_nonneg x.2 y.2⟩ := by
  rw [isComputablePoint_decimalRepIci_iff_cauchyRepIci] at hx hy ⊢
  obtain ⟨p₁, hp₁, hxp₁⟩ := Representation.isComputablePoint_iff.mp hx
  obtain ⟨p₂, hp₂, hyp₂⟩ := Representation.isComputablePoint_iff.mp hy
  rw [mem_cauchyRepIci_iff] at hxp₁ hyp₂
  have hxy : Computability.cauchyRepReal.IsComputablePoint (x.1 + y.1) := by
    have hprod : (cauchyRepReal.prod cauchyRepReal).IsComputablePoint (x.1, y.1) :=
      Representation.isComputablePoint_iff.mpr
        ⟨pairStream p₁ p₂, computable_pairStream hp₁ hp₂,
          Representation.mem_prod_iff.mpr ⟨by simpa [evenSubseq_pairStream] using hxp₁,
            by simpa [oddSubseq_pairStream] using hyp₂⟩⟩
    exact isComputableMap_realAdd.isComputablePoint_apply hprod
  obtain ⟨p, hp, hp_mem⟩ := Representation.isComputablePoint_iff.mp hxy
  exact Representation.isComputablePoint_iff.mpr ⟨p, hp, mem_cauchyRepIci_iff.mpr hp_mem⟩

end Papers.arxiv_2009_11424
