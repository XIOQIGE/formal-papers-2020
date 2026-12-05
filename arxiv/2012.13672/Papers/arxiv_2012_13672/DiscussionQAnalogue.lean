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

public import PaperLib.RingTheory.HabiroRing.Cyclotomic
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.RatFunc.Basic

/-!
# Conjectural $q$-Analogue of Theorem 1 (`arXiv:2012.13672v1`)

Formalization of the conjectural $q$-analogue (`\eqref{eq:conj}`, Section 4, lines 504–525) of
Victor J. W. Guo, Ji-Cai Liu, and Michael J. Schlosser, *An extension of a supercongruence of
Long and Ramakrishna* (`arXiv:2012.13672v1`):

1. **Local rational-function congruence (`qCongruentZero`)**: divisibility modulo `[p] ^ m` in
   `ℚ[X]_{([p])} ⊂ RatFunc ℚ`, prime irreducibility characterization
   (`qCongruentZero_prime_iff`), and positive/negative sanity checks.
2. **Conjectural $q$-analogue (`conjectureQAnalogueSum`, `ConjectureQAnalogue`)**: defined via
   `QAnalogue.signedQInt` and `QAnalogue.qPochhammer` as a `Prop` predicate (not an axiom),
   together with concrete polynomial verifications at `(r, p) = (1, 2)` and `(r, p) = (-1, 3)`.

## Main declarations

- `Papers.arxiv_2012_13672.qCongruentZero`
- `Papers.arxiv_2012_13672.qCongruentZero_prime_iff`
- `Papers.arxiv_2012_13672.conjectureQAnalogueSum`
- `Papers.arxiv_2012_13672.conjectureQAnalogue`
- `Papers.arxiv_2012_13672.ConjectureQAnalogue`
- `Papers.arxiv_2012_13672.conjectureQAnalogue_one_two`
- `Papers.arxiv_2012_13672.conjectureQAnalogue_neg_one_three`

## Source correspondence

- `main.tex` (`arXiv:2012.13672v1`, Section 4, `\eqref{eq:conj}`,
  lines 504–525):
  `qCongruentZero`, `qCongruentZero_def`, `qCongruentZero_zero`, `qCongruentZero.add`,
  `qCongruentZero_prime_iff`, `qCongruentZero_polyQInt_pow`, `not_qCongruentZero_one`,
  `not_qCongruentZero_inv_polyQInt`, `conjectureQAnalogueSum`, `conjectureQAnalogueSum_def`,
  `conjectureQAnalogue`, `conjectureQAnalogue_def`, `ConjectureQAnalogue`,
  `conjectureQAnalogue_forall_def`, `conjectureQAnalogue_one_two`,
  `conjectureQAnalogue_neg_one_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_13672

open scoped Polynomial

section QAnalogueConjecture

/-- A rational function `f : RatFunc ℚ` is congruent to `0` modulo `[p] ^ m`
(`QAnalogue.polyQInt ℚ p ^ m`) if `f = ([p] ^ m * A) / B` for polynomials `A, B : ℚ[X]` with
`B ≠ 0` and `IsCoprime B (QAnalogue.polyQInt ℚ p)`. -/
def qCongruentZero (p m : ℕ) (f : RatFunc ℚ) : Prop :=
  ∃ A B : ℚ[X], B ≠ 0 ∧ IsCoprime B (QAnalogue.polyQInt ℚ p) ∧
    f = algebraMap ℚ[X] (RatFunc ℚ) (QAnalogue.polyQInt ℚ p ^ m * A) /
        algebraMap ℚ[X] (RatFunc ℚ) B

/-- Definitional unfolding of `qCongruentZero`. -/
theorem qCongruentZero_def (p m : ℕ) (f : RatFunc ℚ) :
    qCongruentZero p m f =
      (∃ A B : ℚ[X], B ≠ 0 ∧ IsCoprime B (QAnalogue.polyQInt ℚ p) ∧
        f = algebraMap ℚ[X] (RatFunc ℚ) (QAnalogue.polyQInt ℚ p ^ m * A) /
            algebraMap ℚ[X] (RatFunc ℚ) B) := rfl

/-- Zero is congruent to `0` modulo `[p] ^ m` for every `p, m : ℕ`. -/
@[simp]
theorem qCongruentZero_zero (p m : ℕ) : qCongruentZero p m 0 :=
  ⟨0, 1, one_ne_zero, isCoprime_one_left, by simp⟩

/-- Addition preserves `qCongruentZero`. -/
theorem qCongruentZero.add {p m : ℕ} {f g : RatFunc ℚ}
    (hf : qCongruentZero p m f) (hg : qCongruentZero p m g) :
    qCongruentZero p m (f + g) := by
  obtain ⟨A₁, B₁, hB₁0, hB₁, rfl⟩ := hf
  obtain ⟨A₂, B₂, hB₂0, hB₂, rfl⟩ := hg
  refine ⟨A₁ * B₂ + A₂ * B₁, B₁ * B₂, mul_ne_zero hB₁0 hB₂0, hB₁.mul_left hB₂, ?_⟩
  have h1 : algebraMap ℚ[X] (RatFunc ℚ) B₁ ≠ 0 := RatFunc.algebraMap_ne_zero hB₁0
  have h2 : algebraMap ℚ[X] (RatFunc ℚ) B₂ ≠ 0 := RatFunc.algebraMap_ne_zero hB₂0
  simp only [map_mul, map_add]; field_simp [h1, h2]

/-- For a prime `p`, `IsCoprime B (QAnalogue.polyQInt ℚ p)` holds iff
`¬ QAnalogue.polyQInt ℚ p ∣ B`. -/
theorem qCongruentZero_prime_iff {p : ℕ} (hp : p.Prime) (m : ℕ) (f : RatFunc ℚ) :
    qCongruentZero p m f ↔
      ∃ A B : ℚ[X], B ≠ 0 ∧ ¬ QAnalogue.polyQInt ℚ p ∣ B ∧
        f = algebraMap ℚ[X] (RatFunc ℚ) (QAnalogue.polyQInt ℚ p ^ m * A) /
            algebraMap ℚ[X] (RatFunc ℚ) B := by
  have hirr : Irreducible (QAnalogue.polyQInt ℚ p) := by
    rw [← QAnalogue.cyclotomic_prime_eq_polyQInt ℚ hp]
    exact Polynomial.cyclotomic.irreducible_rat hp.pos
  simp only [qCongruentZero_def,
    show ∀ B : ℚ[X], IsCoprime B (QAnalogue.polyQInt ℚ p) ↔ ¬ QAnalogue.polyQInt ℚ p ∣ B from
      fun B ↦ by rw [isCoprime_comm, hirr.coprime_iff_not_dvd]]

/-- Positive sanity check: `[p] ^ m` is congruent to `0` modulo `[p] ^ m`. -/
theorem qCongruentZero_polyQInt_pow (p m : ℕ) :
    qCongruentZero p m (algebraMap ℚ[X] (RatFunc ℚ) (QAnalogue.polyQInt ℚ p ^ m)) :=
  ⟨1, 1, one_ne_zero, isCoprime_one_left, by simp⟩

/-- Negative sanity check: for a prime `p` and `1 ≤ m`, `1` is not congruent to `0` modulo
`[p] ^ m`. -/
theorem not_qCongruentZero_one {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    ¬ qCongruentZero p m 1 := by
  rintro ⟨A, B, hB0, hcop, hEq⟩
  have hBne : algebraMap ℚ[X] (RatFunc ℚ) B ≠ 0 := RatFunc.algebraMap_ne_zero hB0
  have hPoly : B = QAnalogue.polyQInt ℚ p ^ m * A :=
    IsFractionRing.injective ℚ[X] (RatFunc ℚ) (by simpa [one_mul] using (eq_div_iff hBne).mp hEq)
  have hirr : Irreducible (QAnalogue.polyQInt ℚ p) := by
    rw [← QAnalogue.cyclotomic_prime_eq_polyQInt ℚ hp]
    exact Polynomial.cyclotomic.irreducible_rat hp.pos
  exact (hirr.coprime_iff_not_dvd.mp hcop.symm)
    (hPoly ▸ dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) A)

/-- Negative sanity check: for a prime `p`, `1 / [p]` is not congruent to `0` modulo `[p]`. -/
theorem not_qCongruentZero_inv_polyQInt {p : ℕ} (hp : p.Prime) :
    ¬ qCongruentZero p 1 (1 / algebraMap ℚ[X] (RatFunc ℚ) (QAnalogue.polyQInt ℚ p)) := by
  rintro ⟨A, B, hB0, hcop, hEq⟩
  have hPne : algebraMap ℚ[X] (RatFunc ℚ) (QAnalogue.polyQInt ℚ p) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (QAnalogue.monic_polyQInt ℚ hp.pos).ne_zero
  have hBne : algebraMap ℚ[X] (RatFunc ℚ) B ≠ 0 := RatFunc.algebraMap_ne_zero hB0
  have hCross : algebraMap ℚ[X] (RatFunc ℚ) B =
      algebraMap ℚ[X] (RatFunc ℚ)
        (QAnalogue.polyQInt ℚ p * (QAnalogue.polyQInt ℚ p ^ 1 * A)) := by
    simpa [map_mul, one_mul, mul_comm] using (div_eq_div_iff hPne hBne).mp hEq
  have hirr : Irreducible (QAnalogue.polyQInt ℚ p) := by
    rw [← QAnalogue.cyclotomic_prime_eq_polyQInt ℚ hp]
    exact Polynomial.cyclotomic.irreducible_rat hp.pos
  exact (hirr.coprime_iff_not_dvd.mp hcop.symm)
    ⟨QAnalogue.polyQInt ℚ p ^ 1 * A, IsFractionRing.injective ℚ[X] (RatFunc ℚ) hCross⟩

private lemma one_sub_ratFunc_X_ne_zero : (1 - (RatFunc.X : RatFunc ℚ)) ≠ 0 := by
  intro h0; apply TauCeti.RatFunc.X_sub_C_ne_zero (1 : ℚ)
  rw [show (RatFunc.X - RatFunc.C (1 : ℚ) : RatFunc ℚ) = -(1 - RatFunc.X) by
    simp only [map_one]; ring, h0, neg_zero]

private lemma signedQInt_ratFunc_eq (n : ℤ) :
    QAnalogue.signedQInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) n =
      (1 - (RatFunc.X : RatFunc ℚ) ^ n) / (1 - (RatFunc.X : RatFunc ℚ)) := by
  let q₀ : (RatFunc ℚ)ˣ := Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero
  have h := QAnalogue.one_sub_mul_signedQInt q₀ n
  rw [show (q₀ : RatFunc ℚ) = RatFunc.X from rfl,
    show ((q₀ ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) = (RatFunc.X : RatFunc ℚ) ^ n by simp [q₀]] at h
  exact eq_div_of_mul_eq one_sub_ratFunc_X_ne_zero (by simpa [mul_comm] using h)

private lemma signedQInt_ratFunc_natCast (n : ℕ) :
    QAnalogue.signedQInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (n : ℤ) =
      algebraMap ℚ[X] (RatFunc ℚ) (QAnalogue.polyQInt ℚ n) := by
  rw [QAnalogue.signedQInt_natCast, QAnalogue.qInt_def, QAnalogue.polyQInt_def, QAnalogue.qInt_def,
    map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [RatFunc.algebraMap_X]

/-- The $q$-hypergeometric truncated sum
$\sum_{k=0}^{p-1} [10k+r] \frac{(q^r; q^5)_k^5}{(q^5; q^5)_k^5} q^{\frac{5(3-r)k}{2}}$
in `RatFunc ℚ`. -/
noncomputable def conjectureQAnalogueSum (r : ℤ) (p : ℕ) : RatFunc ℚ :=
  ∑ k ∈ Finset.range p,
    QAnalogue.signedQInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (10 * (k : ℤ) + r) *
    (QAnalogue.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ r) ((RatFunc.X : RatFunc ℚ) ^ 5) k /
      QAnalogue.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ 5) ((RatFunc.X : RatFunc ℚ) ^ 5) k) ^ 5 *
    (RatFunc.X : RatFunc ℚ) ^ (5 * (3 - r) * (k : ℤ) / 2)

/-- Definitional unfolding of `conjectureQAnalogueSum`. -/
theorem conjectureQAnalogueSum_def (r : ℤ) (p : ℕ) :
    conjectureQAnalogueSum r p =
      ∑ k ∈ Finset.range p,
        QAnalogue.signedQInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (10 * (k : ℤ) + r) *
        (QAnalogue.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ r) ((RatFunc.X : RatFunc ℚ) ^ 5) k /
          QAnalogue.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ 5) ((RatFunc.X : RatFunc ℚ) ^ 5) k) ^
            5 *
        (RatFunc.X : RatFunc ℚ) ^ (5 * (3 - r) * (k : ℤ) / 2) := rfl

/-- Instance predicate at fixed `(r, p)` asserting
`conjectureQAnalogueSum r p ≡ 0 (mod [p]^4)`. -/
def conjectureQAnalogue (r : ℤ) (p : ℕ) : Prop :=
  qCongruentZero p 4 (conjectureQAnalogueSum r p)

/-- Definitional unfolding of `conjectureQAnalogue`. -/
theorem conjectureQAnalogue_def (r : ℤ) (p : ℕ) :
    conjectureQAnalogue r p = qCongruentZero p 4 (conjectureQAnalogueSum r p) := rfl

/-- **Conjectural $q$-supercongruence modulo $[p]^4$**:
for every odd integer $r \le 1$ coprime to $5$ and every prime $p$ with $5 \mid 2p + r$ and
$5 - r \le 2p$, the sum `conjectureQAnalogueSum r p` is congruent to $0$ modulo $[p]^4$. -/
def ConjectureQAnalogue : Prop :=
  ∀ (r : ℤ) (p : ℕ), r ≤ 1 → Odd r → Int.gcd r 5 = 1 → p.Prime →
    (5 : ℤ) ∣ 2 * (p : ℤ) + r → 5 - r ≤ 2 * (p : ℤ) →
    conjectureQAnalogue r p

/-- Definitional unfolding of `ConjectureQAnalogue`. -/
theorem conjectureQAnalogue_forall_def :
    ConjectureQAnalogue =
      (∀ (r : ℤ) (p : ℕ), r ≤ 1 → Odd r → Int.gcd r 5 = 1 → p.Prime →
        (5 : ℤ) ∣ 2 * (p : ℤ) + r → 5 - r ≤ 2 * (p : ℤ) →
        conjectureQAnalogue r p) := rfl

/-- Concrete verification of `conjectureQAnalogue` at `r = 1, p = 2`:
`1 + [11] * ((1 - q)/(1 - q^5))^5 * q^5 ≡ 0 (mod [2]^4)`. -/
theorem conjectureQAnalogue_one_two : conjectureQAnalogue 1 2 := by
  rw [conjectureQAnalogue_def, conjectureQAnalogueSum_def]
  let Xq : ℚ[X] := Polynomial.X
  let A : ℚ[X] := 1 + Xq + 5 * Xq ^ 2 + 5 * Xq ^ 3 + 15 * Xq ^ 4 + 11 * Xq ^ 5 + 27 * Xq ^ 6 +
    17 * Xq ^ 7 + 32 * Xq ^ 8 + 17 * Xq ^ 9 + 27 * Xq ^ 10 + 11 * Xq ^ 11 + 15 * Xq ^ 12 +
    5 * Xq ^ 13 + 5 * Xq ^ 14 + Xq ^ 15 + Xq ^ 16
  let B : ℚ[X] := (1 + Xq + Xq ^ 2 + Xq ^ 3 + Xq ^ 4) ^ 5
  have hP2 : QAnalogue.polyQInt ℚ 2 = 1 + Xq := by
    simp [Xq, QAnalogue.polyQInt_def, QAnalogue.qInt_def, Finset.sum_range_succ]
  have hB_cop : IsCoprime B (QAnalogue.polyQInt ℚ 2) := by
    rw [hP2]; exact (show IsCoprime (1 + Xq + Xq ^ 2 + Xq ^ 3 + Xq ^ 4) (1 + Xq) from
      ⟨1, -(Xq ^ 3 + Xq), by ring⟩).pow_left
  have hB_ne : B ≠ 0 := fun h0 ↦ by
    have h := congrArg (Polynomial.eval (0 : ℚ)) h0; norm_num [B, Xq] at h
  have hPolyId : (QAnalogue.polyQInt ℚ 2) ^ 4 * A = B + QAnalogue.polyQInt ℚ 11 * Xq ^ 5 := by
    simp only [Xq, QAnalogue.polyQInt_def, QAnalogue.qInt_def, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, pow_zero, pow_one]; dsimp only [A, B]; ring
  have h15_ne : (1 - (RatFunc.X : RatFunc ℚ) ^ 5) ≠ 0 := by
    rw [show (1 - (RatFunc.X : RatFunc ℚ) ^ 5) =
        algebraMap ℚ[X] (RatFunc ℚ) ((1 - Xq) * (1 + Xq + Xq ^ 2 + Xq ^ 3 + Xq ^ 4)) by
      simp only [Xq, map_mul, map_sub, map_add, map_one, map_pow, RatFunc.algebraMap_X]; ring]
    exact RatFunc.algebraMap_ne_zero fun h0 ↦ by
      have h := congrArg (Polynomial.eval (2 : ℚ)) h0; norm_num [Xq] at h
  refine ⟨A, B, hB_ne, hB_cop, ?_⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    show (10 * ((0 : ℕ) : ℤ) + 1 : ℤ) = ((1 : ℕ) : ℤ) by norm_num,
    show (10 * ((1 : ℕ) : ℤ) + 1 : ℤ) = ((11 : ℕ) : ℤ) by norm_num,
    show (5 * (3 - (1 : ℤ)) * ((0 : ℕ) : ℤ) / 2 : ℤ) = 0 by norm_num,
    show (5 * (3 - (1 : ℤ)) * ((1 : ℕ) : ℤ) / 2 : ℤ) = 5 by norm_num,
    signedQInt_ratFunc_natCast 1, signedQInt_ratFunc_natCast 11]
  simp only [QAnalogue.qPochhammer_zero, QAnalogue.qPochhammer_one, div_one, one_pow, zpow_one,
    zpow_zero, mul_one]
  have hratio : (1 - (RatFunc.X : RatFunc ℚ)) / (1 - (RatFunc.X : RatFunc ℚ) ^ 5) =
      1 / algebraMap ℚ[X] (RatFunc ℚ) (1 + Xq + Xq ^ 2 + Xq ^ 3 + Xq ^ 4) := by
    have hfac : (1 - (RatFunc.X : RatFunc ℚ) ^ 5) = (1 - (RatFunc.X : RatFunc ℚ)) *
        algebraMap ℚ[X] (RatFunc ℚ) (1 + Xq + Xq ^ 2 + Xq ^ 3 + Xq ^ 4) := by
      simp only [Xq, map_add, map_one, map_pow, RatFunc.algebraMap_X]; ring
    have hden1 : algebraMap ℚ[X] (RatFunc ℚ) (1 + Xq + Xq ^ 2 + Xq ^ 3 + Xq ^ 4) ≠ 0 :=
      RatFunc.algebraMap_ne_zero fun h0 ↦ by
        have h := congrArg (Polynomial.eval (0 : ℚ)) h0; norm_num [Xq] at h
    rw [eq_div_iff hden1, div_mul_eq_mul_div, div_eq_iff h15_ne, one_mul, hfac]
  rw [hratio, div_pow, one_pow, ← map_pow,
    show (1 + Xq + Xq ^ 2 + Xq ^ 3 + Xq ^ 4) ^ 5 = B from rfl]
  have hPolyMap : algebraMap ℚ[X] (RatFunc ℚ) (QAnalogue.polyQInt ℚ 2 ^ 4 * A) =
      algebraMap ℚ[X] (RatFunc ℚ) B +
        algebraMap ℚ[X] (RatFunc ℚ) (QAnalogue.polyQInt ℚ 11) * (RatFunc.X : RatFunc ℚ) ^ 5 := by
    rw [hPolyId]; simp only [Xq, map_add, map_mul, map_pow, RatFunc.algebraMap_X]
  rw [show (RatFunc.X : RatFunc ℚ) ^ (5 : ℤ) = (RatFunc.X : RatFunc ℚ) ^ (5 : ℕ) from by simp,
    QAnalogue.polyQInt_def, QAnalogue.qInt_one_right, map_one, hPolyMap]
  field_simp [RatFunc.algebraMap_ne_zero hB_ne]

/-- Concrete negative-$r$ verification of `conjectureQAnalogue` at `r = -1, p = 3`. -/
theorem conjectureQAnalogue_neg_one_three : conjectureQAnalogue (-1) 3 := by
  rw [conjectureQAnalogue_def, conjectureQAnalogueSum_def]
  let Xq : ℚ[X] := Polynomial.X
  let A : ℚ[X] := -1 - 6 * Xq - 21 * Xq ^ 2 - 60 * Xq ^ 3 - 150 * Xq ^ 4 - 331 * Xq ^ 5 -
    667 * Xq ^ 6 - 1253 * Xq ^ 7 - 2208 * Xq ^ 8 - 3688 * Xq ^ 9 - 5889 * Xq ^ 10 - 9024 * Xq ^ 11 -
    13329 * Xq ^ 12 - 19053 * Xq ^ 13 - 26408 * Xq ^ 14 - 35569 * Xq ^ 15 - 46654 * Xq ^ 16 -
    59659 * Xq ^ 17 - 74468 * Xq ^ 18 - 90858 * Xq ^ 19 - 108430 * Xq ^ 20 - 126656 * Xq ^ 21 -
    144942 * Xq ^ 22 - 162551 * Xq ^ 23 - 178716 * Xq ^ 24 - 192747 * Xq ^ 25 - 203932 * Xq ^ 26 -
    211702 * Xq ^ 27 - 215716 * Xq ^ 28 - 215716 * Xq ^ 29 - 211702 * Xq ^ 30 - 203932 * Xq ^ 31 -
    192747 * Xq ^ 32 - 178716 * Xq ^ 33 - 162551 * Xq ^ 34 - 144942 * Xq ^ 35 - 126656 * Xq ^ 36 -
    108430 * Xq ^ 37 - 90858 * Xq ^ 38 - 74468 * Xq ^ 39 - 59659 * Xq ^ 40 - 46654 * Xq ^ 41 -
    35569 * Xq ^ 42 - 26408 * Xq ^ 43 - 19053 * Xq ^ 44 - 13329 * Xq ^ 45 - 9024 * Xq ^ 46 -
    5889 * Xq ^ 47 - 3688 * Xq ^ 48 - 2208 * Xq ^ 49 - 1253 * Xq ^ 50 - 667 * Xq ^ 51 -
    331 * Xq ^ 52 - 150 * Xq ^ 53 - 60 * Xq ^ 54 - 21 * Xq ^ 55 - 6 * Xq ^ 56 - Xq ^ 57
  let D5 : ℚ[X] := 1 + Xq + Xq ^ 2 + Xq ^ 3 + Xq ^ 4
  let D10 : ℚ[X] := 1 + Xq + Xq ^ 2 + Xq ^ 3 + Xq ^ 4 + Xq ^ 5 + Xq ^ 6 + Xq ^ 7 + Xq ^ 8 + Xq ^ 9
  let B : ℚ[X] := Xq * D5 ^ 5 * D10 ^ 5
  have hP3 : QAnalogue.polyQInt ℚ 3 = 1 + Xq + Xq ^ 2 := by
    simp only [Xq, QAnalogue.polyQInt_def, QAnalogue.qInt_def, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  have hB_cop : IsCoprime B (QAnalogue.polyQInt ℚ 3) := by
    rw [hP3]
    have hX : IsCoprime Xq (1 + Xq + Xq ^ 2) := ⟨-(1 + Xq), 1, by ring⟩
    have hD5 : IsCoprime D5 (1 + Xq + Xq ^ 2) := ⟨-Xq, 1 + Xq ^ 3, by dsimp [D5]; ring⟩
    have hD10 : IsCoprime D10 (1 + Xq + Xq ^ 2) :=
      ⟨1, -(Xq ^ 7 + Xq ^ 4 + Xq), by dsimp [D10]; ring⟩
    exact (hX.mul_left hD5.pow_left).mul_left hD10.pow_left
  have hD5_poly : D5 ≠ 0 := fun h0 ↦ by
    have h := congrArg (Polynomial.eval (0 : ℚ)) h0; norm_num [D5, Xq] at h
  have hD10_poly : D10 ≠ 0 := fun h0 ↦ by
    have h := congrArg (Polynomial.eval (0 : ℚ)) h0; norm_num [D10, Xq] at h
  have hB_ne : B ≠ 0 := mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 5 hD5_poly))
    (pow_ne_zero 5 hD10_poly)
  have hP3_4_A : (QAnalogue.polyQInt ℚ 3) ^ 4 * A = -(D5 ^ 5 * D10 ^ 5) -
      QAnalogue.polyQInt ℚ 9 * D10 ^ 5 * Xq ^ 6 -
      QAnalogue.polyQInt ℚ 19 * (QAnalogue.polyQInt ℚ 4) ^ 5 * Xq ^ 16 := by
    simp only [Xq, QAnalogue.polyQInt_def, QAnalogue.qInt_def, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, pow_zero, pow_one]; dsimp only [A, D5, D10]; ring
  refine ⟨A, B, hB_ne, hB_cop, ?_⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  have hnorm : (10 * ((0 : ℕ) : ℤ) + (-1) : ℤ) = -1 ∧
      (10 * ((1 : ℕ) : ℤ) + (-1) : ℤ) = ((9 : ℕ) : ℤ) ∧
      (10 * ((2 : ℕ) : ℤ) + (-1) : ℤ) = ((19 : ℕ) : ℤ) ∧
      (5 * (3 - (-1 : ℤ)) * ((0 : ℕ) : ℤ) / 2 : ℤ) = 0 ∧
      (5 * (3 - (-1 : ℤ)) * ((1 : ℕ) : ℤ) / 2 : ℤ) = 10 ∧
      (5 * (3 - (-1 : ℤ)) * ((2 : ℕ) : ℤ) / 2 : ℤ) = 20 := by norm_num
  rw [hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2.1, hnorm.2.2.2.2.1, hnorm.2.2.2.2.2,
    signedQInt_ratFunc_eq (-1), signedQInt_ratFunc_natCast 9, signedQInt_ratFunc_natCast 19]
  simp only [QAnalogue.qPochhammer_zero, div_one, one_pow, zpow_zero, mul_one,
    QAnalogue.qPochhammer_succ_right, pow_zero, pow_one, one_mul]
  set q : RatFunc ℚ := RatFunc.X
  have hq0 : q ≠ 0 := RatFunc.X_ne_zero
  have hD5_ne := RatFunc.algebraMap_ne_zero hD5_poly
  have hD10_ne := RatFunc.algebraMap_ne_zero hD10_poly
  have h1q : 1 - q ≠ 0 := one_sub_ratFunc_X_ne_zero
  have h_1_sub_5 : 1 - q ^ 5 = (1 - q) * algebraMap ℚ[X] (RatFunc ℚ) D5 := by
    simp only [D5, Xq, q, map_add, map_one, map_pow, RatFunc.algebraMap_X]; ring
  have h_1_sub_10 : 1 - q ^ 10 = (1 - q) * algebraMap ℚ[X] (RatFunc ℚ) D10 := by
    simp only [D10, Xq, q, map_add, map_one, map_pow, RatFunc.algebraMap_X]; ring
  have h_1_sub_neg1 : 1 - q ^ (-1 : ℤ) = -((1 - q) / q) := by
    rw [zpow_neg_one, eq_neg_iff_add_eq_zero]; field_simp [hq0]; ring
  have h_1_sub_4 : 1 - q ^ (-1 : ℤ) * q ^ 5 =
      (1 - q) * algebraMap ℚ[X] (RatFunc ℚ) (QAnalogue.polyQInt ℚ 4) := by
    rw [zpow_neg_one, show algebraMap ℚ[X] (RatFunc ℚ) (QAnalogue.polyQInt ℚ 4) =
        1 + q + q ^ 2 + q ^ 3 by
      simp only [QAnalogue.polyQInt_def, QAnalogue.qInt_def, Finset.sum_range_succ,
        Finset.sum_range_zero, zero_add, pow_zero, pow_one, map_add, map_one, map_pow,
        RatFunc.algebraMap_X, q]]; field_simp [hq0]; ring
  have hPolyMap : algebraMap ℚ[X] (RatFunc ℚ) (QAnalogue.polyQInt ℚ 3 ^ 4 * A) =
      -(algebraMap ℚ[X] (RatFunc ℚ) D5 ^ 5 * algebraMap ℚ[X] (RatFunc ℚ) D10 ^ 5) -
        algebraMap ℚ[X] (RatFunc ℚ) (QAnalogue.polyQInt ℚ 9) *
          algebraMap ℚ[X] (RatFunc ℚ) D10 ^ 5 * q ^ 6 -
        algebraMap ℚ[X] (RatFunc ℚ) (QAnalogue.polyQInt ℚ 19) *
          algebraMap ℚ[X] (RatFunc ℚ) (QAnalogue.polyQInt ℚ 4) ^ 5 * q ^ 16 := by
    dsimp only [Xq] at hP3_4_A; rw [hP3_4_A]
    simp only [map_sub, map_neg, map_mul, map_pow, RatFunc.algebraMap_X, q]
  rw [show (1 - q ^ (-1 : ℤ)) / (1 - q) = -1 / q by
      rw [zpow_neg_one, div_eq_div_iff h1q hq0, sub_mul, one_mul, inv_mul_cancel₀ hq0]; ring,
    show (1 - q ^ (-1 : ℤ)) / (1 - q ^ 5) = -(1 / (q * algebraMap ℚ[X] (RatFunc ℚ) D5)) by
      rw [h_1_sub_neg1, h_1_sub_5]; field_simp [hq0, h1q, hD5_ne],
    show (1 - q ^ (-1 : ℤ)) * (1 - q ^ (-1 : ℤ) * q ^ 5) / ((1 - q ^ 5) * (1 - q ^ 5 * q ^ 5)) =
      -(algebraMap ℚ[X] (RatFunc ℚ) (QAnalogue.polyQInt ℚ 4) /
        (q * algebraMap ℚ[X] (RatFunc ℚ) D5 * algebraMap ℚ[X] (RatFunc ℚ) D10)) by
      rw [show q ^ 5 * q ^ 5 = q ^ 10 by ring, h_1_sub_neg1, h_1_sub_4, h_1_sub_5, h_1_sub_10]
      field_simp [hq0, h1q, hD5_ne, hD10_ne],
    show q ^ (10 : ℤ) = q ^ (10 : ℕ) from by simp,
    show q ^ (20 : ℤ) = q ^ (20 : ℕ) from by simp,
    show algebraMap ℚ[X] (RatFunc ℚ) B =
      q * algebraMap ℚ[X] (RatFunc ℚ) D5 ^ 5 * algebraMap ℚ[X] (RatFunc ℚ) D10 ^ 5 by
      simp only [B, Xq, map_mul, map_pow, RatFunc.algebraMap_X, q], hPolyMap]
  field_simp [hq0, hD5_ne, hD10_ne, RatFunc.algebraMap_ne_zero hB_ne]; ring

end QAnalogueConjecture

end Papers.arxiv_2012_13672
