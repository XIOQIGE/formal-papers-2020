module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Lynch, "Derangements and Continued
   Fractions for $e$", arXiv:2012.12692 (v1), https://arxiv.org/abs/2012.12692v1. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.Equivalence
public import Mathlib.Algebra.ContinuedFractions.Basic
public import Mathlib.Algebra.Order.Ring.Defs

import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Algebra.ContinuedFractions.Translations
import Mathlib.Tactic.Ring

/-!
# Generalized Continued Fractions, Convergents, and Inverse Coefficients

This module formalizes the generalized continued fraction foundations from Peter Lynch's
*Derangements and Continued Fractions for $e$* (`arXiv:2012.12692v1`) under standard Lean axioms:

* `ofPaperCoeff`: constructs a `GenContFract K` from `1`-based partial numerator and denominator
  sequences `a b : ℕ → K` together with head term `b₀ : K`, matching the classical recurrences
  for numerators `nums` and denominators `dens`.
* `tailEval`, `rem`, `tailEval_homographic`, `ofPaperCoeff_convs'_step`, and
  `ofPaperCoeff_convs'_eq_convs_of_ne_zero`: Möbius / homographic evaluation establishing
  `convs' = convs` under nonvanishing intermediate tail denominators, allowing negative partial
  numerators and intermediate zero partial denominators such as `b 1 = 0`.
* `tailEval_eq_div_of_rec` and `ofPaperCoeff_convs'_eq_div_of_rec`: exact closed-form evaluation
  of partial remainders `tailEval` and direct convergents `convs'` in terms of continuants.
* `invPartNum`, `invPartDen`, `invCoeff_unique`, `ofPaperCoeff_inv_nums`,
  `ofPaperCoeff_inv_dens`, `ofPaperCoeff_inv_convs`, and `ofPaperCoeff_inv_convs'`: inversion
  formulas recovering `(a, b)` uniquely from convergent numerator and denominator sequences
  `(p, q)`.
* `ofPaperCoeff_equivTransform` and clearing-denominator invariance lemmas via
  `GenContFract.equivTransform` (`PaperLib.Algebra.ContinuedFractions.Equivalence`).

## Main declarations

- `ofPaperCoeff`, `ofPaperCoeff_nums_zero`, `ofPaperCoeff_dens_zero`, `ofPaperCoeff_nums_one`,
  `ofPaperCoeff_dens_one`, `ofPaperCoeff_nums_add_two`, `ofPaperCoeff_dens_add_two`,
  `ofPaperCoeff_nums_eq_dens_eq_of_rec`.
- `tailEval`, `rem`, `convs'_ofPaperCoeff_eq_add_tailEval`, `tailEval_homographic`,
  `ofPaperCoeff_convs'_step`, `ofPaperCoeff_convs'_eq_convs_of_ne_zero`,
  `ofPaperCoeff_convs'_eq_convs_of_pos_of_nonneg`, `tailEval_eq_div_of_rec`,
  `ofPaperCoeff_convs'_eq_div_of_rec`.
- `invPartNum`, `invPartDen`, `invCoeff_unique_one`, `invCoeff_unique_add_two`,
  `invCoeff_unique`, `ofPaperCoeff_inv_nums`, `ofPaperCoeff_inv_dens`, `ofPaperCoeff_inv_convs`,
  `ofPaperCoeff_inv_convs'`.
- `ofPaperCoeff_equivTransform`, `ofPaperCoeff_inv_equivTransform_eq`,
  `ofPaperCoeff_inv_equivTransform_convs`, `ofPaperCoeff_inv_equivTransform_convs'`.

## Source correspondence

- `ArXiV-Derangements-01.tex` (`arXiv:2012.12692v1`), *Continued Fractions and Convergents*
  (lines 117–161):
  -  (lines 128–150): `ofPaperCoeff`,
    `ofPaperCoeff_nums_eq_dens_eq_of_rec`, `convs'_ofPaperCoeff_eq_add_tailEval`,
    `ofPaperCoeff_convs'_eq_convs_of_ne_zero`, `ofPaperCoeff_convs'_eq_convs_of_pos_of_nonneg`,
    `ofPaperCoeff_convs'_eq_div_of_rec`.
  -  (lines 151–160): `invPartNum`, `invPartDen`, `invCoeff_unique`,
    `ofPaperCoeff_inv_nums`, `ofPaperCoeff_inv_dens`, `ofPaperCoeff_inv_convs`,
    `ofPaperCoeff_inv_convs'`, `ofPaperCoeff_inv_equivTransform_convs`,
    `ofPaperCoeff_inv_equivTransform_convs'`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_12692

section PaperIndexing

variable {K : Type*}

/-- Constructs a non-terminating generalized continued fraction with head term `b₀` and
`1`-based partial numerator and denominator pairs `⟨a (k + 1), b (k + 1)⟩` for `k : ℕ`. -/
def ofPaperCoeff (b₀ : K) (a b : ℕ → K) : GenContFract K :=
  ⟨b₀, Stream'.Seq.ofStream fun k ↦ ⟨a (k + 1), b (k + 1)⟩⟩

/-- Definitional formula for `ofPaperCoeff`. -/
theorem ofPaperCoeff_def (b₀ : K) (a b : ℕ → K) :
    ofPaperCoeff b₀ a b = ⟨b₀, Stream'.Seq.ofStream fun k ↦ ⟨a (k + 1), b (k + 1)⟩⟩ := by
  rfl

/-- The head term of `ofPaperCoeff b₀ a b` is `b₀`. -/
@[simp]
theorem ofPaperCoeff_h (b₀ : K) (a b : ℕ → K) : (ofPaperCoeff b₀ a b).h = b₀ := by
  rfl

/-- The partial pair stream of `ofPaperCoeff b₀ a b`. -/
theorem ofPaperCoeff_s (b₀ : K) (a b : ℕ → K) :
    (ofPaperCoeff b₀ a b).s = Stream'.Seq.ofStream fun k ↦ ⟨a (k + 1), b (k + 1)⟩ := by
  rfl

/-- The `k`-th partial pair of `ofPaperCoeff b₀ a b` is `some ⟨a (k + 1), b (k + 1)⟩`. -/
@[simp]
theorem ofPaperCoeff_s_get? (b₀ : K) (a b : ℕ → K) (k : ℕ) :
    (ofPaperCoeff b₀ a b).s.get? k = some ⟨a (k + 1), b (k + 1)⟩ := by
  rfl

/-- The `k`-th partial numerator of `ofPaperCoeff b₀ a b` is `some (a (k + 1))`. -/
@[simp]
theorem ofPaperCoeff_partNums_get? (b₀ : K) (a b : ℕ → K) (k : ℕ) :
    (ofPaperCoeff b₀ a b).partNums.get? k = some (a (k + 1)) := by
  rfl

/-- The `k`-th partial denominator of `ofPaperCoeff b₀ a b` is `some (b (k + 1))`. -/
@[simp]
theorem ofPaperCoeff_partDens_get? (b₀ : K) (a b : ℕ → K) (k : ℕ) :
    (ofPaperCoeff b₀ a b).partDens.get? k = some (b (k + 1)) := by
  rfl

/-- `ofPaperCoeff b₀ a b` never terminates at any index `k : ℕ`. -/
@[simp]
theorem not_terminatedAt_ofPaperCoeff (b₀ : K) (a b : ℕ → K) (k : ℕ) :
    ¬(ofPaperCoeff b₀ a b).TerminatedAt k := by
  rw [GenContFract.terminatedAt_iff_s_none, ofPaperCoeff_s_get?]
  exact Option.some_ne_none _

section DivisionRing

variable [DivisionRing K]

/-- Base auxiliary continuant `(ofPaperCoeff b₀ a b).contsAux 0 = ⟨1, 0⟩`. -/
theorem ofPaperCoeff_contsAux_zero (b₀ : K) (a b : ℕ → K) :
    (ofPaperCoeff b₀ a b).contsAux 0 = ⟨1, 0⟩ := by
  rfl

/-- Base auxiliary continuant `(ofPaperCoeff b₀ a b).contsAux 1 = ⟨b₀, 1⟩`. -/
theorem ofPaperCoeff_contsAux_one (b₀ : K) (a b : ℕ → K) :
    (ofPaperCoeff b₀ a b).contsAux 1 = ⟨b₀, 1⟩ := by
  rfl

/-- Second-order recurrence for auxiliary continuants of `ofPaperCoeff b₀ a b`. -/
theorem ofPaperCoeff_contsAux_add_two (b₀ : K) (a b : ℕ → K) (k : ℕ) :
    (ofPaperCoeff b₀ a b).contsAux (k + 2) =
      ⟨b (k + 1) * ((ofPaperCoeff b₀ a b).contsAux (k + 1)).a +
          a (k + 1) * ((ofPaperCoeff b₀ a b).contsAux k).a,
        b (k + 1) * ((ofPaperCoeff b₀ a b).contsAux (k + 1)).b +
          a (k + 1) * ((ofPaperCoeff b₀ a b).contsAux k).b⟩ :=
  GenContFract.contsAux_recurrence (ofPaperCoeff_s_get? b₀ a b k) rfl rfl

/-- The `0`-th convergent numerator of `ofPaperCoeff b₀ a b` is `b₀`. -/
theorem ofPaperCoeff_nums_zero (b₀ : K) (a b : ℕ → K) :
    (ofPaperCoeff b₀ a b).nums 0 = b₀ := by
  rfl

/-- The `0`-th convergent denominator of `ofPaperCoeff b₀ a b` is `1`. -/
theorem ofPaperCoeff_dens_zero (b₀ : K) (a b : ℕ → K) :
    (ofPaperCoeff b₀ a b).dens 0 = 1 := by
  rfl

/-- The `1`-st convergent numerator of `ofPaperCoeff b₀ a b` is `b 1 * b₀ + a 1`. -/
theorem ofPaperCoeff_nums_one (b₀ : K) (a b : ℕ → K) :
    (ofPaperCoeff b₀ a b).nums 1 = b 1 * b₀ + a 1 := by
  simpa [ofPaperCoeff_h] using GenContFract.first_num_eq (ofPaperCoeff_s_get? b₀ a b 0)

/-- The `1`-st convergent denominator of `ofPaperCoeff b₀ a b` is `b 1`. -/
theorem ofPaperCoeff_dens_one (b₀ : K) (a b : ℕ → K) :
    (ofPaperCoeff b₀ a b).dens 1 = b 1 :=
  GenContFract.first_den_eq (ofPaperCoeff_s_get? b₀ a b 0)

/-- Second-order recurrence for convergent numerators of `ofPaperCoeff b₀ a b`. -/
theorem ofPaperCoeff_nums_add_two (b₀ : K) (a b : ℕ → K) (k : ℕ) :
    (ofPaperCoeff b₀ a b).nums (k + 2) =
      b (k + 2) * (ofPaperCoeff b₀ a b).nums (k + 1) +
        a (k + 2) * (ofPaperCoeff b₀ a b).nums k :=
  GenContFract.nums_recurrence (ofPaperCoeff_s_get? b₀ a b (k + 1)) rfl rfl

/-- Second-order recurrence for convergent denominators of `ofPaperCoeff b₀ a b`. -/
theorem ofPaperCoeff_dens_add_two (b₀ : K) (a b : ℕ → K) (k : ℕ) :
    (ofPaperCoeff b₀ a b).dens (k + 2) =
      b (k + 2) * (ofPaperCoeff b₀ a b).dens (k + 1) +
        a (k + 2) * (ofPaperCoeff b₀ a b).dens k :=
  GenContFract.dens_recurrence (ofPaperCoeff_s_get? b₀ a b (k + 1)) rfl rfl

/-- Any sequence `p` satisfying the convergent numerator initial values and recurrence agrees
with `(ofPaperCoeff b₀ a b).nums`. -/
theorem ofPaperCoeff_nums_eq_of_rec {b₀ : K} {a b p : ℕ → K} (hp0 : p 0 = b₀)
    (hp1 : p 1 = b 1 * b₀ + a 1)
    (hprec : ∀ k, p (k + 2) = b (k + 2) * p (k + 1) + a (k + 2) * p k) {n : ℕ} :
    (ofPaperCoeff b₀ a b).nums n = p n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simpa [ofPaperCoeff_nums_zero] using hp0.symm
    | 1 => simpa [ofPaperCoeff_nums_one] using hp1.symm
    | k + 2 =>
      rw [ofPaperCoeff_nums_add_two, hprec k, ih (k + 1) (by omega), ih k (by omega)]

/-- Any sequence `q` satisfying the convergent denominator initial values and recurrence agrees
with `(ofPaperCoeff b₀ a b).dens`. -/
theorem ofPaperCoeff_dens_eq_of_rec {b₀ : K} {a b q : ℕ → K} (hq0 : q 0 = 1) (hq1 : q 1 = b 1)
    (hqrec : ∀ k, q (k + 2) = b (k + 2) * q (k + 1) + a (k + 2) * q k) {n : ℕ} :
    (ofPaperCoeff b₀ a b).dens n = q n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simpa [ofPaperCoeff_dens_zero] using hq0.symm
    | 1 => simpa [ofPaperCoeff_dens_one] using hq1.symm
    | k + 2 =>
      rw [ofPaperCoeff_dens_add_two, hqrec k, ih (k + 1) (by omega), ih k (by omega)]

/-- Combined characterization of both `(ofPaperCoeff b₀ a b).nums` and `.dens` from initial
values and the second-order continuant recurrence. -/
theorem ofPaperCoeff_nums_eq_dens_eq_of_rec {b₀ : K} {a b p q : ℕ → K} (hp0 : p 0 = b₀)
    (hq0 : q 0 = 1) (hp1 : p 1 = b 1 * b₀ + a 1) (hq1 : q 1 = b 1)
    (hprec : ∀ k, p (k + 2) = b (k + 2) * p (k + 1) + a (k + 2) * p k)
    (hqrec : ∀ k, q (k + 2) = b (k + 2) * q (k + 1) + a (k + 2) * q k) {n : ℕ} :
    (ofPaperCoeff b₀ a b).nums n = p n ∧ (ofPaperCoeff b₀ a b).dens n = q n :=
  ⟨ofPaperCoeff_nums_eq_of_rec hp0 hp1 hprec, ofPaperCoeff_dens_eq_of_rec hq0 hq1 hqrec⟩

end DivisionRing

end PaperIndexing

section TailEvaluation

variable {K : Type*}

/-- Direct finite tail evaluation `a start / (b start + a (start + 1) / (... + x))` of length
`len` starting at index `start`, with terminal value `x`. -/
def tailEval [DivisionRing K] (a b : ℕ → K) (start : ℕ) : ℕ → K → K
  | 0, x => x
  | len + 1, x => a start / (b start + tailEval a b (start + 1) len x)

/-- Definitional formula for `tailEval`. -/
theorem tailEval_def [DivisionRing K] (a b : ℕ → K) (start len : ℕ) (x : K) :
    tailEval a b start len x =
      match len with
      | 0 => x
      | m + 1 => a start / (b start + tailEval a b (start + 1) m x) := by
  cases len <;> rfl

/-- Zero-length `tailEval` returns the terminal parameter `x`. -/
@[simp]
theorem tailEval_zero [DivisionRing K] (a b : ℕ → K) (start : ℕ) (x : K) :
    tailEval a b start 0 x = x := by
  rfl

/-- Successor step for `tailEval`. -/
@[simp]
theorem tailEval_succ [DivisionRing K] (a b : ℕ → K) (start len : ℕ) (x : K) :
    tailEval a b start (len + 1) x = a start / (b start + tailEval a b (start + 1) len x) := by
  rfl

private theorem convs'Aux_ofStream_shift [DivisionRing K] (a b : ℕ → K) (m n : ℕ) :
    GenContFract.convs'Aux (Stream'.Seq.ofStream fun k ↦ ⟨a (k + m), b (k + m)⟩) n =
      tailEval a b m n 0 := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    let s : Stream'.Seq (GenContFract.Pair K) :=
      Stream'.Seq.ofStream fun k ↦ ⟨a (k + m), b (k + m)⟩
    have hsHead : s.head = some ⟨a m, b m⟩ := by
      change s.get? 0 = some ⟨a m, b m⟩
      change some (GenContFract.Pair.mk (a (0 + m)) (b (0 + m))) = some ⟨a m, b m⟩
      rw [Nat.zero_add]
    have hsTail : s.tail = Stream'.Seq.ofStream fun k ↦ ⟨a (k + (m + 1)), b (k + (m + 1))⟩ := by
      apply Stream'.Seq.ext
      intro k
      change some (GenContFract.Pair.mk (a (k + 1 + m)) (b (k + 1 + m))) =
        some (GenContFract.Pair.mk (a (k + (m + 1))) (b (k + (m + 1))))
      rw [show k + 1 + m = k + (m + 1) by omega]
    rw [GenContFract.convs'Aux_succ_some hsHead, hsTail, ih (m + 1), tailEval_succ]

/-- Direct convergent `(ofPaperCoeff b₀ a b).convs' n` equals `b₀ + tailEval a b 1 n 0`. -/
theorem convs'_ofPaperCoeff_eq_add_tailEval [DivisionRing K] (b₀ : K) (a b : ℕ → K) (n : ℕ) :
    (ofPaperCoeff b₀ a b).convs' n = b₀ + tailEval a b 1 n 0 := by
  rw [GenContFract.convs', ofPaperCoeff_h, ofPaperCoeff_s]
  exact congrArg (b₀ + ·) (convs'Aux_ofStream_shift a b 1 n)

/-- Partial remainder `tailEval a b (k + 1) (n - k) 0` of a depth-`n` continued fraction at
intermediate step `k`. -/
def rem [DivisionRing K] (a b : ℕ → K) (n k : ℕ) : K :=
  tailEval a b (k + 1) (n - k) 0

/-- Definitional formula for `rem`. -/
theorem rem_def [DivisionRing K] (a b : ℕ → K) (n k : ℕ) :
    rem a b n k = tailEval a b (k + 1) (n - k) 0 := by
  rfl

/-- At `k = n`, the remainder `rem a b n n` vanishes. -/
@[simp]
theorem rem_self [DivisionRing K] (a b : ℕ → K) (n : ℕ) : rem a b n n = 0 := by
  simp [rem]

/-- Recurrence relation for `rem a b n k` when `k < n`. -/
theorem rem_lt [DivisionRing K] {a b : ℕ → K} {n k : ℕ} (hk : k < n) :
    rem a b n k = a (k + 1) / (b (k + 1) + rem a b n (k + 1)) := by
  have hsub : n - k = n - (k + 1) + 1 := by omega
  rw [rem_def, hsub, tailEval_succ, rem_def, show k + 1 + 1 = k + 2 from rfl]

/-- General Möbius / homographic evaluation identity along an arbitrary `ofPaperCoeff` expansion
with terminal parameter `x`: if all partial denominator remainders `b (j + 1) + tailEval ...`
for `j < n` are nonzero, then the homographic representation holds at every intermediate index
`k ≤ n`. -/
theorem tailEval_homographic [Field K] {b₀ : K} {a b : ℕ → K} {n : ℕ} (x : K)
    (hne : ∀ j < n, b (j + 1) + tailEval a b (j + 2) (n - j - 1) x ≠ 0)
    {k : ℕ} (hk : k ≤ n) :
    ((ofPaperCoeff b₀ a b).contsAux (k + 1)).b +
        tailEval a b (k + 1) (n - k) x * ((ofPaperCoeff b₀ a b).contsAux k).b ≠ 0 ∧
      b₀ + tailEval a b 1 n x =
        (((ofPaperCoeff b₀ a b).contsAux (k + 1)).a +
            tailEval a b (k + 1) (n - k) x * ((ofPaperCoeff b₀ a b).contsAux k).a) /
          (((ofPaperCoeff b₀ a b).contsAux (k + 1)).b +
            tailEval a b (k + 1) (n - k) x * ((ofPaperCoeff b₀ a b).contsAux k).b) := by
  induction k with
  | zero =>
    rw [ofPaperCoeff_contsAux_zero, ofPaperCoeff_contsAux_one]
    simp
  | succ k ih =>
    have hk_lt : k < n := hk
    obtain ⟨hden_k, heq_k⟩ := ih (Nat.le_of_lt hk_lt)
    have hsub : n - k = (n - k - 1) + 1 := by omega
    have hsub' : n - (k + 1) = n - k - 1 := by omega
    set t := tailEval a b (k + 2) (n - k - 1) x
    set d := b (k + 1) + t
    have hd : d ≠ 0 := hne k hk_lt
    have htail : tailEval a b (k + 1) (n - k) x = a (k + 1) / d := by
      rw [hsub, tailEval_succ, show k + 1 + 1 = k + 2 from rfl]
    have hconts := ofPaperCoeff_contsAux_add_two b₀ a b k
    set c1 := (ofPaperCoeff b₀ a b).contsAux (k + 1)
    set c0 := (ofPaperCoeff b₀ a b).contsAux k
    have hden_k' : c1.b + (a (k + 1) / d) * c0.b ≠ 0 := by
      rwa [← htail]
    have hden_mul : d * (c1.b + (a (k + 1) / d) * c0.b) = d * c1.b + a (k + 1) * c0.b := by
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hd]
    have hnum_mul : d * (c1.a + (a (k + 1) / d) * c0.a) = d * c1.a + a (k + 1) * c0.a := by
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hd]
    have hden_next :
        ((ofPaperCoeff b₀ a b).contsAux (k + 2)).b +
          tailEval a b (k + 2) (n - (k + 1)) x * c1.b =
            d * (c1.b + (a (k + 1) / d) * c0.b) := by
      rw [hsub', hconts, hden_mul]
      change b (k + 1) * c1.b + a (k + 1) * c0.b + t * c1.b =
        (b (k + 1) + t) * c1.b + a (k + 1) * c0.b
      ring
    have hden_succ :
        ((ofPaperCoeff b₀ a b).contsAux (k + 2)).b +
          tailEval a b (k + 2) (n - (k + 1)) x * c1.b ≠ 0 := by
      rw [hden_next]
      exact mul_ne_zero hd hden_k'
    refine ⟨hden_succ, ?_⟩
    rw [heq_k, htail, hsub', hconts]
    change (c1.a + (a (k + 1) / d) * c0.a) / (c1.b + (a (k + 1) / d) * c0.b) =
      (b (k + 1) * c1.a + a (k + 1) * c0.a + t * c1.a) /
        (b (k + 1) * c1.b + a (k + 1) * c0.b + t * c1.b)
    rw [← mul_div_mul_left (c1.a + (a (k + 1) / d) * c0.a)
      (c1.b + (a (k + 1) / d) * c0.b) hd, hnum_mul, hden_mul]
    congr 1 <;> · dsimp only [d]; ring

/-- Step-by-step Möbius / homographic identity for `(ofPaperCoeff b₀ a b).convs' n`. -/
theorem ofPaperCoeff_convs'_step [Field K] {b₀ : K} {a b : ℕ → K} {n : ℕ}
    (hne : ∀ j < n, b (j + 1) + tailEval a b (j + 2) (n - j - 1) 0 ≠ 0)
    {k : ℕ} (hk : k ≤ n) :
    ((ofPaperCoeff b₀ a b).contsAux (k + 1)).b +
        tailEval a b (k + 1) (n - k) 0 * ((ofPaperCoeff b₀ a b).contsAux k).b ≠ 0 ∧
      (ofPaperCoeff b₀ a b).convs' n =
        (((ofPaperCoeff b₀ a b).contsAux (k + 1)).a +
            tailEval a b (k + 1) (n - k) 0 * ((ofPaperCoeff b₀ a b).contsAux k).a) /
          (((ofPaperCoeff b₀ a b).contsAux (k + 1)).b +
            tailEval a b (k + 1) (n - k) 0 * ((ofPaperCoeff b₀ a b).contsAux k).b) := by
  simpa [convs'_ofPaperCoeff_eq_add_tailEval] using tailEval_homographic (b₀ := b₀) 0 hne hk

/-- Equivalence of direct (`convs'`) and recursive (`convs`) convergents for arbitrary
`ofPaperCoeff` continued fractions over any field whenever all intermediate tail denominators
`b (j + 1) + tailEval a b (j + 2) (n - j - 1) 0` for `j < n` are nonzero. -/
theorem ofPaperCoeff_convs'_eq_convs_of_ne_zero [Field K] {b₀ : K} {a b : ℕ → K} {n : ℕ}
    (hne : ∀ j < n, b (j + 1) + tailEval a b (j + 2) (n - j - 1) 0 ≠ 0) :
    (ofPaperCoeff b₀ a b).dens n ≠ 0 ∧
      (ofPaperCoeff b₀ a b).convs' n = (ofPaperCoeff b₀ a b).convs n := by
  obtain ⟨hden, heq⟩ := ofPaperCoeff_convs'_step (b₀ := b₀) hne (le_refl n)
  simp only [Nat.sub_self, tailEval_zero, zero_mul, add_zero] at hden heq
  change (ofPaperCoeff b₀ a b).dens n ≠ 0 at hden
  refine ⟨hden, ?_⟩
  rw [GenContFract.conv_eq_conts_a_div_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux]
  exact heq

section OrderedField

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Nonnegativity of `tailEval` when partial numerators, partial denominators, and the terminal
parameter are nonnegative. -/
theorem tailEval_nonneg {a b : ℕ → K} {start len : ℕ} {x : K}
    (ha : ∀ i < len, 0 ≤ a (start + i)) (hb : ∀ i < len, 0 ≤ b (start + i)) (hx : 0 ≤ x) :
    0 ≤ tailEval a b start len x := by
  induction len generalizing start with
  | zero => simpa using hx
  | succ len ih =>
    rw [tailEval_succ]
    have ha0 : 0 ≤ a start := by simpa using ha 0 (Nat.zero_lt_succ len)
    have hb0 : 0 ≤ b start := by simpa using hb 0 (Nat.zero_lt_succ len)
    have htail : 0 ≤ tailEval a b (start + 1) len x :=
      ih (fun i hi ↦ by rw [Nat.add_right_comm, Nat.add_assoc]; exact ha _ (Nat.succ_lt_succ hi))
        (fun i hi ↦ by rw [Nat.add_right_comm, Nat.add_assoc]; exact hb _ (Nat.succ_lt_succ hi))
    exact div_nonneg ha0 (add_nonneg hb0 htail)

/-- Strict positivity of `tailEval` when all active partial numerators are positive, all active
partial denominators are nonnegative, `len > 0`, and the final partial denominator
`b (start + len - 1)` is strictly positive (allowing earlier partial denominators to vanish). -/
theorem tailEval_pos_of_pos_of_nonneg {a b : ℕ → K} {start len : ℕ} (hlen : 0 < len)
    (ha : ∀ i < len, 0 < a (start + i)) (hb : ∀ i < len, 0 ≤ b (start + i))
    (hblast : 0 < b (start + len - 1)) :
    0 < tailEval a b start len 0 := by
  induction len generalizing start with
  | zero => exact (Nat.lt_irrefl 0 hlen).elim
  | succ len ih =>
    rw [tailEval_succ]
    have ha0 : 0 < a start := by simpa using ha 0 (Nat.zero_lt_succ len)
    cases len with
    | zero =>
      simp only [tailEval_zero, add_zero]
      exact div_pos ha0 (by simpa using hblast)
    | succ m =>
      have hb0 : 0 ≤ b start := by simpa using hb 0 (Nat.zero_lt_succ (m + 1))
      have htail : 0 < tailEval a b (start + 1) (m + 1) 0 :=
        ih (Nat.zero_lt_succ m)
          (fun i hi ↦ by rw [Nat.add_right_comm, Nat.add_assoc]; exact ha _ (Nat.succ_lt_succ hi))
          (fun i hi ↦ by rw [Nat.add_right_comm, Nat.add_assoc]; exact hb _ (Nat.succ_lt_succ hi))
          (by rw [show start + 1 + (m + 1) - 1 = start + (m + 1) by omega]; simpa using hblast)
      exact div_pos ha0 (add_pos_of_nonneg_of_pos hb0 htail)

/-- Equivalence of `convs'` and `convs` when `a (k + 1) > 0` and `b (k + 1) ≥ 0` for `k < n`
and either `n = 0` or `b n > 0` (covering continued fractions with `b 1 = 0` for `n ≥ 2`). -/
theorem ofPaperCoeff_convs'_eq_convs_of_pos_of_nonneg {b₀ : K} {a b : ℕ → K} {n : ℕ}
    (ha : ∀ k < n, 0 < a (k + 1)) (hb : ∀ k < n, 0 ≤ b (k + 1)) (hbn : n = 0 ∨ 0 < b n) :
    (ofPaperCoeff b₀ a b).dens n ≠ 0 ∧
      (ofPaperCoeff b₀ a b).convs' n = (ofPaperCoeff b₀ a b).convs n := by
  refine ofPaperCoeff_convs'_eq_convs_of_ne_zero fun j hj ↦ ne_of_gt ?_
  have hbn_pos : 0 < b n := hbn.resolve_left (by omega)
  by_cases hlast : j + 1 = n
  · rw [show n - j - 1 = 0 by omega, tailEval_zero, add_zero, hlast]
    exact hbn_pos
  · have hlen : 0 < n - j - 1 := by omega
    have htail : 0 < tailEval a b (j + 2) (n - j - 1) 0 :=
      tailEval_pos_of_pos_of_nonneg hlen
        (fun i hi ↦ by rw [show j + 2 + i = j + 1 + i + 1 by omega]; exact ha _ (by omega))
        (fun i hi ↦ by rw [show j + 2 + i = j + 1 + i + 1 by omega]; exact hb _ (by omega))
        (by rw [show j + 2 + (n - j - 1) - 1 = n by omega]; exact hbn_pos)
    exact add_pos_of_nonneg_of_pos (hb j hj) htail

end OrderedField

section PluckerAndRecurrenceTail

private theorem plucker_four [CommRing K] (p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ : K) :
    (p₂ * q₀ - p₀ * q₂) * (p₃ * q₁ - p₁ * q₃) -
        (p₃ * q₂ - p₂ * q₃) * (p₁ * q₀ - p₀ * q₁) =
      (p₂ * q₁ - p₁ * q₂) * (p₃ * q₀ - p₀ * q₃) := by
  ring

/-- Closed-form expression for `tailEval a b (k + 1) (n - k) 0` and nonvanishing of intermediate
tail denominators for any `(p, q, a, b)` satisfying the continuant recurrence with `q 0 = 1`,
`q n ≠ 0`, `a (j + 1) ≠ 0`, and `p n * q j - p j * q n ≠ 0` for `j < n`. -/
theorem tailEval_eq_div_of_rec [Field K] {p q a b : ℕ → K} {n : ℕ}
    (hq0 : q 0 = 1) (hp1 : p 1 = b 1 * p 0 + a 1) (hq1 : q 1 = b 1)
    (hprec : ∀ j, p (j + 2) = b (j + 2) * p (j + 1) + a (j + 2) * p j)
    (hqrec : ∀ j, q (j + 2) = b (j + 2) * q (j + 1) + a (j + 2) * q j)
    (hqn : q n ≠ 0) (ha : ∀ j < n, a (j + 1) ≠ 0)
    (hcross : ∀ j < n, p n * q j - p j * q n ≠ 0) :
    (∀ k, 1 ≤ k → k ≤ n →
        tailEval a b (k + 1) (n - k) 0 =
          (p n * q k - p k * q n) / (p (k - 1) * q n - p n * q (k - 1))) ∧
      tailEval a b 1 n 0 = (p n - p 0 * q n) / q n ∧
      (∀ k < n, b (k + 1) + tailEval a b (k + 2) (n - k - 1) 0 ≠ 0) := by
  have hstep : ∀ m, m < n →
      tailEval a b (n - m + 1) m 0 =
        (p n * q (n - m) - p (n - m) * q n) /
          (p (n - m - 1) * q n - p n * q (n - m - 1)) ∧
      (0 < m → b (n - m + 1) + tailEval a b (n - m + 2) (m - 1) 0 ≠ 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨by simp, fun h ↦ (Nat.lt_irrefl 0 h).elim⟩
    | succ m ih =>
      intro hm
      obtain ⟨ih_eq, _⟩ := ih (Nat.lt_of_succ_lt hm)
      set k := n - (m + 1)
      set j := n - (m + 2)
      have hk_eq : k = j + 1 := by omega
      have hsucc_k : n - m = j + 2 := by omega
      have hk_succ1 : k + 1 = j + 2 := by omega
      have hk_succ2 : k + 2 = j + 3 := by omega
      have ha_j1 : a (j + 2) ≠ 0 := ha (j + 1) (by omega)
      have hcr_j : p n * q j - p j * q n ≠ 0 := hcross j (by omega)
      have hcr_j' : p j * q n - p n * q j ≠ 0 :=
        fun h ↦ hcr_j (sub_eq_zero.mpr (sub_eq_zero.mp h).symm)
      have hcr_j1' : p (j + 1) * q n - p n * q (j + 1) ≠ 0 :=
        fun h ↦ hcross (j + 1) (by omega) (sub_eq_zero.mpr (sub_eq_zero.mp h).symm)
      have hnum_id :
          b (j + 2) * (p (j + 1) * q n - p n * q (j + 1)) +
            (p n * q (j + 2) - p (j + 2) * q n) =
              a (j + 2) * (p n * q j - p j * q n) := by
        rw [hprec j, hqrec j]; ring
      have htail_j2 :
          tailEval a b (j + 3) m 0 =
            (p n * q (j + 2) - p (j + 2) * q n) /
              (p (j + 1) * q n - p n * q (j + 1)) := by
        simpa [hsucc_k] using ih_eq
      have hsum_eq :
          b (j + 2) + tailEval a b (j + 3) m 0 =
            a (j + 2) * (p n * q j - p j * q n) /
              (p (j + 1) * q n - p n * q (j + 1)) := by
        rw [htail_j2, add_div' _ _ _ hcr_j1', hnum_id]
      have hsum_ne : b (j + 2) + tailEval a b (j + 3) m 0 ≠ 0 := by
        rw [hsum_eq]; exact div_ne_zero (mul_ne_zero ha_j1 hcr_j) hcr_j1'
      refine ⟨?_, fun _ ↦ by simpa [k, hk_succ1, hk_succ2] using hsum_ne⟩
      rw [hk_succ1, hk_eq, Nat.add_sub_cancel, tailEval_succ, show j + 2 + 1 = j + 3 from rfl,
        hsum_eq, div_div_eq_mul_div,
        div_eq_div_iff (mul_ne_zero ha_j1 hcr_j) hcr_j']
      ring
  have h1 : ∀ k, 1 ≤ k → k ≤ n →
      tailEval a b (k + 1) (n - k) 0 =
        (p n * q k - p k * q n) / (p (k - 1) * q n - p n * q (k - 1)) := by
    intro k hk1 hkn
    have hst := (hstep (n - k) (by omega)).1
    rwa [show n - (n - k) = k by omega] at hst
  have hsum0 : 2 ≤ n →
      p 0 * q n - p n ≠ 0 ∧
        b 1 + tailEval a b 2 (n - 1) 0 = -(q n * a 1) / (p 0 * q n - p n) := by
    intro hn2
    have h1_val := h1 1 (by omega) (by omega)
    have hcr0' : p 0 * q n - p n ≠ 0 := fun h ↦
      hcross 0 (by omega) (by rw [hq0, mul_one]; exact sub_eq_zero.mpr (sub_eq_zero.mp h).symm)
    refine ⟨hcr0', ?_⟩
    rw [show (1 + 1 : ℕ) = 2 from rfl, Nat.sub_self, hq0, mul_one] at h1_val
    rw [h1_val, ← hq1, add_div' _ _ _ hcr0']
    congr 1; rw [hp1, hq1]; ring
  have hden0 : n ≠ 0 → b 1 + tailEval a b 2 (n - 1) 0 ≠ 0 := by
    intro hn0
    rcases eq_or_ne n 1 with rfl | hn1
    · simpa [hq1] using hqn
    · obtain ⟨hcr0', hsum⟩ := hsum0 (by omega)
      rw [hsum]
      exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hqn (ha 0 (by omega)))) hcr0'
  have h0_eq : tailEval a b 1 n 0 = (p n - p 0 * q n) / q n := by
    cases n with
    | zero => simp [hq0]
    | succ m =>
      rcases eq_or_ne m 0 with rfl | hm0
      · rw [tailEval_succ, tailEval_zero, add_zero, hq1]
        rw [show a 1 = p 1 - p 0 * q 1 by rw [hp1, hq1]; ring, hq1]
      · obtain ⟨_, hsum⟩ := hsum0 (by omega)
        rw [show m + 1 - 1 = m from rfl] at hsum
        rw [tailEval_succ, show (1 + 1 : ℕ) = 2 from rfl, hsum, div_div_eq_mul_div,
          div_eq_div_iff (neg_ne_zero.mpr (mul_ne_zero hqn (ha 0 (by omega)))) hqn]
        ring
  refine ⟨h1, h0_eq, ?_⟩
  intro k hk
  cases k with
  | zero => exact hden0 (by omega)
  | succ j =>
    have hst := (hstep (n - (j + 1)) (by omega)).2 (by omega)
    rw [show n - (n - (j + 1)) + 1 = j + 2 by omega,
      show n - (n - (j + 1)) + 2 = j + 3 by omega] at hst
    simpa [show j + 1 + 1 = j + 2 from rfl, show j + 1 + 2 = j + 3 from rfl] using hst

/-- Under the hypotheses of `tailEval_eq_div_of_rec`, `(ofPaperCoeff (p 0) a b).convs' n` equals
`p n / q n` and coincides with `(ofPaperCoeff (p 0) a b).convs n`. -/
theorem ofPaperCoeff_convs'_eq_div_of_rec [Field K] {p q a b : ℕ → K} {n : ℕ}
    (hq0 : q 0 = 1) (hp1 : p 1 = b 1 * p 0 + a 1) (hq1 : q 1 = b 1)
    (hprec : ∀ j, p (j + 2) = b (j + 2) * p (j + 1) + a (j + 2) * p j)
    (hqrec : ∀ j, q (j + 2) = b (j + 2) * q (j + 1) + a (j + 2) * q j)
    (hqn : q n ≠ 0) (ha : ∀ j < n, a (j + 1) ≠ 0)
    (hcross : ∀ j < n, p n * q j - p j * q n ≠ 0) :
    (ofPaperCoeff (p 0) a b).convs' n = p n / q n ∧
      (ofPaperCoeff (p 0) a b).convs' n = (ofPaperCoeff (p 0) a b).convs n := by
  obtain ⟨_, h0, hne⟩ := tailEval_eq_div_of_rec hq0 hp1 hq1 hprec hqrec hqn ha hcross
  have hconvs' : (ofPaperCoeff (p 0) a b).convs' n = p n / q n := by
    rw [convs'_ofPaperCoeff_eq_add_tailEval, h0, add_div' _ _ _ hqn]
    congr 1
    ring
  exact ⟨hconvs', (ofPaperCoeff_convs'_eq_convs_of_ne_zero hne).2⟩

end PluckerAndRecurrenceTail

end TailEvaluation

section InverseFormulas

variable {K : Type*}

/-- Inverse partial numerator formula recovering `a n` from convergent numerator and denominator
sequences `(p, q)`. Value at `0` is unused and set to `0`. -/
def invPartNum [DivisionRing K] (p q : ℕ → K) : ℕ → K
  | 0 => 0
  | 1 => p 1 - p 0 * q 1
  | k + 2 =>
    (p (k + 1) * q (k + 2) - p (k + 2) * q (k + 1)) /
      (p (k + 1) * q k - p k * q (k + 1))

/-- Definitional formula for `invPartNum`. -/
theorem invPartNum_def [DivisionRing K] (p q : ℕ → K) (n : ℕ) :
    invPartNum p q n =
      match n with
      | 0 => 0
      | 1 => p 1 - p 0 * q 1
      | k + 2 =>
        (p (k + 1) * q (k + 2) - p (k + 2) * q (k + 1)) /
          (p (k + 1) * q k - p k * q (k + 1)) := by
  rcases n with _ | _ | k <;> rfl

/-- Value of `invPartNum` at `0`. -/
@[simp]
theorem invPartNum_zero [DivisionRing K] (p q : ℕ → K) : invPartNum p q 0 = 0 := by
  rfl

/-- Value of `invPartNum` at `1`. -/
@[simp]
theorem invPartNum_one [DivisionRing K] (p q : ℕ → K) : invPartNum p q 1 = p 1 - p 0 * q 1 := by
  rfl

/-- Value of `invPartNum` at `k + 2`. -/
@[simp]
theorem invPartNum_add_two [DivisionRing K] (p q : ℕ → K) (k : ℕ) :
    invPartNum p q (k + 2) =
      (p (k + 1) * q (k + 2) - p (k + 2) * q (k + 1)) /
        (p (k + 1) * q k - p k * q (k + 1)) := by
  rfl

/-- Inverse partial denominator formula recovering `b n` (including head `b 0 = p 0`) from
convergent numerator and denominator sequences `(p, q)`. -/
def invPartDen [DivisionRing K] (p q : ℕ → K) : ℕ → K
  | 0 => p 0
  | 1 => q 1
  | k + 2 =>
    (p (k + 2) * q k - p k * q (k + 2)) /
      (p (k + 1) * q k - p k * q (k + 1))

/-- Definitional formula for `invPartDen`. -/
theorem invPartDen_def [DivisionRing K] (p q : ℕ → K) (n : ℕ) :
    invPartDen p q n =
      match n with
      | 0 => p 0
      | 1 => q 1
      | k + 2 =>
        (p (k + 2) * q k - p k * q (k + 2)) /
          (p (k + 1) * q k - p k * q (k + 1)) := by
  rcases n with _ | _ | k <;> rfl

/-- Value of `invPartDen` at `0`. -/
@[simp]
theorem invPartDen_zero [DivisionRing K] (p q : ℕ → K) : invPartDen p q 0 = p 0 := by
  rfl

/-- Value of `invPartDen` at `1`. -/
@[simp]
theorem invPartDen_one [DivisionRing K] (p q : ℕ → K) : invPartDen p q 1 = q 1 := by
  rfl

/-- Value of `invPartDen` at `k + 2`. -/
@[simp]
theorem invPartDen_add_two [DivisionRing K] (p q : ℕ → K) (k : ℕ) :
    invPartDen p q (k + 2) =
      (p (k + 2) * q k - p k * q (k + 2)) /
        (p (k + 1) * q k - p k * q (k + 1)) := by
  rfl

section Field

variable [Field K]

/-- Uniqueness of the first pair `(a 1, b 1)` satisfying the continuant equations at index `1`. -/
theorem invCoeff_unique_one {p q a b : ℕ → K} (hp1 : p 1 = b 1 * p 0 + a 1) (hq1 : q 1 = b 1) :
    a 1 = invPartNum p q 1 ∧ b 1 = invPartDen p q 1 := by
  refine ⟨?_, hq1.symm⟩
  rw [invPartNum_one, hp1, hq1]
  ring

/-- Uniqueness of `(a (k + 2), b (k + 2))` satisfying the second-order continuant recurrence when
the determinant `p (k + 1) * q k - p k * q (k + 1)` is nonzero. -/
theorem invCoeff_unique_add_two {p q a b : ℕ → K} {k : ℕ}
    (hprec : p (k + 2) = b (k + 2) * p (k + 1) + a (k + 2) * p k)
    (hqrec : q (k + 2) = b (k + 2) * q (k + 1) + a (k + 2) * q k)
    (hdet : p (k + 1) * q k - p k * q (k + 1) ≠ 0) :
    a (k + 2) = invPartNum p q (k + 2) ∧ b (k + 2) = invPartDen p q (k + 2) := by
  constructor
  · rw [invPartNum_add_two, eq_div_iff hdet, hprec, hqrec]
    ring
  · rw [invPartDen_add_two, eq_div_iff hdet, hprec, hqrec]
    ring

/-- Uniqueness of all inverse continued fraction coefficients `(a, b)` solving the continuant
recurrence for `(p, q)`. -/
theorem invCoeff_unique {p q a b : ℕ → K} (hp1 : p 1 = b 1 * p 0 + a 1)
    (hq1 : q 1 = b 1)
    (hprec : ∀ k, p (k + 2) = b (k + 2) * p (k + 1) + a (k + 2) * p k)
    (hqrec : ∀ k, q (k + 2) = b (k + 2) * q (k + 1) + a (k + 2) * q k) :
    a 1 = invPartNum p q 1 ∧ b 1 = invPartDen p q 1 ∧
      ∀ k, p (k + 1) * q k - p k * q (k + 1) ≠ 0 →
        a (k + 2) = invPartNum p q (k + 2) ∧ b (k + 2) = invPartDen p q (k + 2) :=
  ⟨(invCoeff_unique_one hp1 hq1).1, (invCoeff_unique_one hp1 hq1).2,
    fun k hdet ↦ invCoeff_unique_add_two (hprec k) (hqrec k) hdet⟩

/-- The inverse coefficients `(invPartNum p q, invPartDen p q)` satisfy the index-`1` continuant
equations. -/
theorem invCoeff_rec_one (p q : ℕ → K) :
    invPartDen p q 1 * p 0 + invPartNum p q 1 = p 1 ∧ invPartDen p q 1 = q 1 := by
  constructor
  · rw [invPartDen_one, invPartNum_one]
    ring
  · exact invPartDen_one p q

/-- The inverse coefficients `(invPartNum p q, invPartDen p q)` satisfy the second-order
continuant recurrence at index `k + 2` whenever `p (k + 1) * q k - p k * q (k + 1) ≠ 0`. -/
theorem invCoeff_rec_add_two {p q : ℕ → K} {k : ℕ}
    (hdet : p (k + 1) * q k - p k * q (k + 1) ≠ 0) :
    invPartDen p q (k + 2) * p (k + 1) + invPartNum p q (k + 2) * p k = p (k + 2) ∧
      invPartDen p q (k + 2) * q (k + 1) + invPartNum p q (k + 2) * q k = q (k + 2) := by
  simp only [invPartDen_add_two, invPartNum_add_two]
  constructor
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]
    ring
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]
    ring

/-- Reconstruction of convergent numerators for
`ofPaperCoeff (p 0) (invPartNum p q) (invPartDen p q)`. -/
theorem ofPaperCoeff_inv_nums {p q : ℕ → K}
    (hdet : ∀ k, p (k + 1) * q k - p k * q (k + 1) ≠ 0) (n : ℕ) :
    (ofPaperCoeff (p 0) (invPartNum p q) (invPartDen p q)).nums n = p n :=
  ofPaperCoeff_nums_eq_of_rec rfl (invCoeff_rec_one p q).1.symm
    (fun k ↦ (invCoeff_rec_add_two (hdet k)).1.symm)

/-- Reconstruction of convergent denominators for
`ofPaperCoeff (p 0) (invPartNum p q) (invPartDen p q)`. -/
theorem ofPaperCoeff_inv_dens {p q : ℕ → K} (hq0 : q 0 = 1)
    (hdet : ∀ k, p (k + 1) * q k - p k * q (k + 1) ≠ 0) (n : ℕ) :
    (ofPaperCoeff (p 0) (invPartNum p q) (invPartDen p q)).dens n = q n :=
  ofPaperCoeff_dens_eq_of_rec hq0 (invCoeff_rec_one p q).2.symm
    (fun k ↦ (invCoeff_rec_add_two (hdet k)).2.symm)

/-- Reconstruction of recursive convergents `convs n = p n / q n` for
`ofPaperCoeff (p 0) (invPartNum p q) (invPartDen p q)`. -/
theorem ofPaperCoeff_inv_convs {p q : ℕ → K} (hq0 : q 0 = 1)
    (hdet : ∀ k, p (k + 1) * q k - p k * q (k + 1) ≠ 0) (n : ℕ) :
    (ofPaperCoeff (p 0) (invPartNum p q) (invPartDen p q)).convs n = p n / q n := by
  rw [GenContFract.conv_eq_num_div_den, ofPaperCoeff_inv_nums hdet,
    ofPaperCoeff_inv_dens hq0 hdet]

/-- Direct convergent evaluation `convs' n = p n / q n` (and equality with `convs n`) for the
inverse continued fraction `ofPaperCoeff (p 0) (invPartNum p q) (invPartDen p q)` when
`q n ≠ 0`, `p (j + 1) * q j - p j * q (j + 1) ≠ 0`, and `p n * q j - p j * q n ≠ 0`
for `j < n`. -/
theorem ofPaperCoeff_inv_convs' {p q : ℕ → K} {n : ℕ} (hq0 : q 0 = 1) (hqn : q n ≠ 0)
    (hdet : ∀ k, p (k + 1) * q k - p k * q (k + 1) ≠ 0)
    (hcross : ∀ j < n, p n * q j - p j * q n ≠ 0) :
    (ofPaperCoeff (p 0) (invPartNum p q) (invPartDen p q)).convs' n = p n / q n ∧
      (ofPaperCoeff (p 0) (invPartNum p q) (invPartDen p q)).convs' n =
        (ofPaperCoeff (p 0) (invPartNum p q) (invPartDen p q)).convs n := by
  have ha : ∀ j < n, invPartNum p q (j + 1) ≠ 0 := by
    intro j _
    cases j with
    | zero =>
      rw [invPartNum_one]
      simpa [hq0] using hdet 0
    | succ m =>
      rw [invPartNum_add_two]
      have hnum : p (m + 1) * q (m + 2) - p (m + 2) * q (m + 1) ≠ 0 := by
        intro h
        exact hdet (m + 1) (sub_eq_zero.mpr (sub_eq_zero.mp h).symm)
      exact div_ne_zero hnum (hdet m)
  exact ofPaperCoeff_convs'_eq_div_of_rec hq0 (invCoeff_rec_one p q).1.symm
    (invCoeff_rec_one p q).2.symm (fun k ↦ (invCoeff_rec_add_two (hdet k)).1.symm)
    (fun k ↦ (invCoeff_rec_add_two (hdet k)).2.symm) hqn ha hcross

end Field

end InverseFormulas

section EquivalenceGauge

variable {K : Type*}

/-- Explicit form of `GenContFract.equivTransform` on `ofPaperCoeff b₀ a b`. -/
theorem ofPaperCoeff_equivTransform [Mul K] (b₀ : K) (a b c : ℕ → K) :
    (ofPaperCoeff b₀ a b).equivTransform c =
      ofPaperCoeff b₀
        (fun n ↦
          match n with
          | 0 => a 0
          | 1 => c 0 * a 1
          | k + 2 => c (k + 1) * (c k * a (k + 2)))
        (fun n ↦
          match n with
          | 0 => b 0
          | 1 => c 0 * b 1
          | k + 2 => c (k + 1) * b (k + 2)) := by
  ext (_ | k) : 2
  · rw [GenContFract.equivTransform_h, ofPaperCoeff_h, ofPaperCoeff_h]
  · simp [GenContFract.equivTransform_s_zero]
  · simp [GenContFract.equivTransform_s_succ]

/-- Congruence form of `ofPaperCoeff_equivTransform` matching concrete scaled coefficient
sequences `(a', b')`. -/
theorem ofPaperCoeff_equivTransform_eq [Mul K] {b₀ : K} {a b a' b' c : ℕ → K}
    (ha1 : a' 1 = c 0 * a 1) (hb1 : b' 1 = c 0 * b 1)
    (ha2 : ∀ k, a' (k + 2) = c (k + 1) * (c k * a (k + 2)))
    (hb2 : ∀ k, b' (k + 2) = c (k + 1) * b (k + 2)) :
    (ofPaperCoeff b₀ a b).equivTransform c = ofPaperCoeff b₀ a' b' := by
  ext (_ | k) : 2
  · rw [GenContFract.equivTransform_h, ofPaperCoeff_h, ofPaperCoeff_h]
  · simp [GenContFract.equivTransform_s_zero, ha1, hb1]
  · simp [GenContFract.equivTransform_s_succ, ha2 k, hb2 k]

/-- Invariance of recursive convergents `convs` under `ofPaperCoeff` equivalence gauge
transformations with nonzero scaling factors. -/
theorem ofPaperCoeff_convs_equivTransform [Field K] {b₀ : K} {a b a' b' c : ℕ → K} {n : ℕ}
    (ha1 : a' 1 = c 0 * a 1) (hb1 : b' 1 = c 0 * b 1)
    (ha2 : ∀ k, a' (k + 2) = c (k + 1) * (c k * a (k + 2)))
    (hb2 : ∀ k, b' (k + 2) = c (k + 1) * b (k + 2))
    (hc : ∀ i < n, c i ≠ 0) :
    (ofPaperCoeff b₀ a' b').convs n = (ofPaperCoeff b₀ a b).convs n := by
  rw [← ofPaperCoeff_equivTransform_eq ha1 hb1 ha2 hb2]
  exact GenContFract.convs_equivTransform hc

/-- Invariance of direct convergents `convs'` under `ofPaperCoeff` equivalence gauge
transformations with nonzero scaling factors. -/
theorem ofPaperCoeff_convs'_equivTransform [Field K] {b₀ : K} {a b a' b' c : ℕ → K} {n : ℕ}
    (ha1 : a' 1 = c 0 * a 1) (hb1 : b' 1 = c 0 * b 1)
    (ha2 : ∀ k, a' (k + 2) = c (k + 1) * (c k * a (k + 2)))
    (hb2 : ∀ k, b' (k + 2) = c (k + 1) * b (k + 2))
    (hc : ∀ i < n, c i ≠ 0) :
    (ofPaperCoeff b₀ a' b').convs' n = (ofPaperCoeff b₀ a b).convs' n := by
  rw [← ofPaperCoeff_equivTransform_eq ha1 hb1 ha2 hb2]
  exact GenContFract.convs'_equivTransform hc

/-- Gauge transformation clearing denominators of the inverse continued fraction
`ofPaperCoeff (p 0) (invPartNum p q) (invPartDen p q)` into polynomial expressions `(a', b')` in
`(p, q)`. -/
theorem ofPaperCoeff_inv_equivTransform_eq [Field K] {p q a' b' : ℕ → K}
    (hdet : ∀ k, p (k + 1) * q k - p k * q (k + 1) ≠ 0)
    (ha1 : a' 1 = p 1 - p 0 * q 1)
    (ha2 : a' 2 = p 1 * q 2 - p 2 * q 1)
    (ha3 : ∀ k, a' (k + 3) =
      (p (k + 1) * q k - p k * q (k + 1)) * (p (k + 2) * q (k + 3) - p (k + 3) * q (k + 2)))
    (hb1 : b' 1 = q 1)
    (hb2 : ∀ k, b' (k + 2) = p (k + 2) * q k - p k * q (k + 2)) :
    (ofPaperCoeff (p 0) (invPartNum p q) (invPartDen p q)).equivTransform
        (fun k ↦ match k with | 0 => 1 | m + 1 => p (m + 1) * q m - p m * q (m + 1)) =
      ofPaperCoeff (p 0) a' b' := by
  refine ofPaperCoeff_equivTransform_eq ?_ ?_ ?_ ?_
  · simp [ha1]
  · simp [hb1]
  · intro k
    cases k with
    | zero =>
      simp only [invPartNum_add_two]
      rw [ha2, one_mul, mul_div_cancel₀ _ (hdet 0)]
    | succ k =>
      simp only [invPartNum_add_two]
      rw [ha3 k, mul_left_comm, mul_div_cancel₀ _ (hdet (k + 1))]
  · intro k
    simp only [invPartDen_add_two]
    rw [hb2 k, mul_div_cancel₀ _ (hdet k)]

/-- Convergent evaluation `convs n = p n / q n` for the denominator-cleared continued fraction
`ofPaperCoeff (p 0) a' b'`. -/
theorem ofPaperCoeff_inv_equivTransform_convs [Field K] {p q a' b' : ℕ → K}
    (hq0 : q 0 = 1) (hdet : ∀ k, p (k + 1) * q k - p k * q (k + 1) ≠ 0)
    (ha1 : a' 1 = p 1 - p 0 * q 1)
    (ha2 : a' 2 = p 1 * q 2 - p 2 * q 1)
    (ha3 : ∀ k, a' (k + 3) =
      (p (k + 1) * q k - p k * q (k + 1)) * (p (k + 2) * q (k + 3) - p (k + 3) * q (k + 2)))
    (hb1 : b' 1 = q 1)
    (hb2 : ∀ k, b' (k + 2) = p (k + 2) * q k - p k * q (k + 2))
    (n : ℕ) :
    (ofPaperCoeff (p 0) a' b').convs n = p n / q n := by
  rw [← ofPaperCoeff_inv_equivTransform_eq hdet ha1 ha2 ha3 hb1 hb2,
    GenContFract.convs_equivTransform
      (fun i _ ↦ match i with | 0 => one_ne_zero | m + 1 => hdet m),
    ofPaperCoeff_inv_convs hq0 hdet]

/-- Direct convergent evaluation `convs' n = p n / q n` (and equality with `convs n`) for the
denominator-cleared continued fraction `ofPaperCoeff (p 0) a' b'`. -/
theorem ofPaperCoeff_inv_equivTransform_convs' [Field K] {p q a' b' : ℕ → K} {n : ℕ}
    (hq0 : q 0 = 1) (hqn : q n ≠ 0) (hdet : ∀ k, p (k + 1) * q k - p k * q (k + 1) ≠ 0)
    (hcross : ∀ j < n, p n * q j - p j * q n ≠ 0)
    (ha1 : a' 1 = p 1 - p 0 * q 1)
    (ha2 : a' 2 = p 1 * q 2 - p 2 * q 1)
    (ha3 : ∀ k, a' (k + 3) =
      (p (k + 1) * q k - p k * q (k + 1)) * (p (k + 2) * q (k + 3) - p (k + 3) * q (k + 2)))
    (hb1 : b' 1 = q 1)
    (hb2 : ∀ k, b' (k + 2) = p (k + 2) * q k - p k * q (k + 2)) :
    (ofPaperCoeff (p 0) a' b').convs' n = p n / q n ∧
      (ofPaperCoeff (p 0) a' b').convs' n = (ofPaperCoeff (p 0) a' b').convs n := by
  obtain ⟨h1, h2⟩ := ofPaperCoeff_inv_convs' hq0 hqn hdet hcross
  rw [← ofPaperCoeff_inv_equivTransform_eq hdet ha1 ha2 ha3 hb1 hb2,
    GenContFract.convs'_equivTransform
      (fun i _ ↦ match i with | 0 => one_ne_zero | m + 1 => hdet m),
    GenContFract.convs_equivTransform
      (fun i _ ↦ match i with | 0 => one_ne_zero | m + 1 => hdet m)]
  exact ⟨h1, h2⟩

end EquivalenceGauge

end Papers.arxiv_2012_12692
