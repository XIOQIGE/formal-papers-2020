module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Lemonnier, John van de Wetering,
   Aleks Kissinger, "Hypergraph Simplification: Linking the Path-sum Approach to the
   ZH-calculus", arXiv:2003.13564, https://arxiv.org/abs/2003.13564, DOI:
   https://doi.org/10.4204/EPTCS.340.10. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Boolean Polynomials, Lifting, and Combinatorial Identities

This module formalizes the Boolean polynomial algebra, integer lifting operator $\overline{P}$,
canonical multilinear (Möbius) expansion of semi-Boolean functions, and the combinatorial
identities used throughout Lemonnier, van de Wetering, and Kissinger,
*"Hypergraph Simplification: Linking the Path-sum Approach to the ZH-calculus"*
(`arXiv:2003.13564`, EPTCS 340.10).

## Main definitions

* `Papers.arxiv_2003_13564.bitToInt`, `Papers.arxiv_2003_13564.bitToReal`:
  embeddings of `Bool` into `ℤ` and `ℝ`.
* `Papers.arxiv_2003_13564.hammingWeight`, `Papers.arxiv_2003_13564.nonzeroBitStrings`:
  weight $\lvert \mathbf{b} \rvert$ and the set $\mathbb{B}^n_*$ of nonzero bitstrings (§2).
* `Papers.arxiv_2003_13564.BoolPoly`: syntactic Boolean polynomials over `Fin k` with
  `evalBool` and inductive lifting `lift : BoolPoly k → MvPolynomial (Fin k) ℤ` (Figure 1).
* `Papers.arxiv_2003_13564.monomialEval`, `Papers.arxiv_2003_13564.mobiusCoeff`:
  Boolean monomial evaluation and canonical multilinear coefficients (Remark 3.3).

## Main results

* `Papers.arxiv_2003_13564.BoolPoly.eval_lift`: lifting agrees with Boolean evaluation over
  `{0, 1}` (Figure 1).
* `Papers.arxiv_2003_13564.xor_monomials_lift_eval_powerset`,
  `Papers.arxiv_2003_13564.xor_monomials_lift_eval_bitStrings`:
  the closed-form lifting formulas of Eq. (5) (`eq:lifting-Q`) and §4.2.
* `Papers.arxiv_2003_13564.semiBoolean_eq_sum_mobiusCoeff`,
  `Papers.arxiv_2003_13564.multilinear_coeff_unique`:
  existence and uniqueness of canonical multilinear representations (Remark 3.3).
* `Papers.arxiv_2003_13564.case_hyper_pivot_binomial_sum`:
  the Appendix C binomial cancellation identity
  $\sum_{q=p}^{2n} \sum_{r=1}^{p} \binom{p}{r}\binom{r}{q-p}(-2)^{q-1} = -(-2)^{p-1}$.
-/

public section

namespace Papers.arxiv_2003_13564

open Cslib Finset BigOperators

/-- Embed a Boolean bit into `ℤ` (`false ↦ 0`, `true ↦ 1`). -/
@[expose] def bitToInt (b : Bool) : ℤ :=
  if b then 1 else 0

/-- Embed a Boolean bit into `ℝ` (`false ↦ 0`, `true ↦ 1`). -/
@[expose] def bitToReal (b : Bool) : ℝ :=
  if b then 1 else 0

@[simp] theorem bitToInt_false : bitToInt false = 0 := rfl
@[simp] theorem bitToInt_true : bitToInt true = 1 := rfl
@[simp] theorem bitToReal_false : bitToReal false = 0 := rfl
@[simp] theorem bitToReal_true : bitToReal true = 1 := rfl

/-- Casting `bitToInt` to `ℝ` yields `bitToReal`. -/
@[simp, norm_cast] theorem bitToInt_cast_real (b : Bool) : (bitToInt b : ℝ) = bitToReal b := by
  cases b <;> simp [bitToInt, bitToReal]

/-- `bitToInt` is idempotent under multiplication. -/
@[simp] theorem bitToInt_mul_self (b : Bool) : bitToInt b * bitToInt b = bitToInt b := by
  cases b <;> simp

/-- `bitToReal` is idempotent under multiplication. -/
@[simp] theorem bitToReal_mul_self (b : Bool) : bitToReal b * bitToReal b = bitToReal b := by
  cases b <;> simp

/-- Lifting formula for Boolean XOR: `x ⊕ y = x + y - 2xy` over `ℤ`. -/
theorem bitToInt_xor (a b : Bool) :
    bitToInt (a ^^ b) = bitToInt a + bitToInt b - 2 * bitToInt a * bitToInt b := by
  cases a <;> cases b <;> norm_num

/-- Lifting formula for Boolean XOR over `ℝ`. -/
theorem bitToReal_xor (a b : Bool) :
    bitToReal (a ^^ b) = bitToReal a + bitToReal b - 2 * bitToReal a * bitToReal b := by
  cases a <;> cases b <;> norm_num

/-- Lifting formula for Boolean AND over `ℤ`. -/
@[simp] theorem bitToInt_and (a b : Bool) :
    bitToInt (a && b) = bitToInt a * bitToInt b := by
  cases a <;> cases b <;> norm_num

/-- Lifting formula for Boolean AND over `ℝ`. -/
@[simp] theorem bitToReal_and (a b : Bool) :
    bitToReal (a && b) = bitToReal a * bitToReal b := by
  cases a <;> cases b <;> norm_num

/-- Lifting formula for Boolean negation over `ℤ`. -/
@[simp] theorem bitToInt_not (a : Bool) :
    bitToInt (!a) = 1 - bitToInt a := by
  cases a <;> norm_num

/-- Lifting formula for Boolean negation over `ℝ`. -/
@[simp] theorem bitToReal_not (a : Bool) :
    bitToReal (!a) = 1 - bitToReal a := by
  cases a <;> norm_num

/-- The Hamming weight $\lvert \mathbf{b} \rvert$ of a bitstring $\mathbf{b} \in \mathbb{B}^n$. -/
@[expose] def hammingWeight {n : ℕ} (b : BitString n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ b i = true).card

/-- The support of a bitstring as a finite subset of `Fin n`. -/
@[expose] def bitSupport {n : ℕ} (b : BitString n) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ b i = true

@[simp] theorem mem_bitSupport {n : ℕ} (b : BitString n) (i : Fin n) :
    i ∈ bitSupport b ↔ b i = true := by
  simp [bitSupport]

theorem hammingWeight_eq_card_bitSupport {n : ℕ} (b : BitString n) :
    hammingWeight b = (bitSupport b).card :=
  rfl

/-- Indicator bitstring of a subset `S ⊆ Fin n`. -/
@[expose] def indicatorBit {n : ℕ} (S : Finset (Fin n)) : BitString n :=
  fun i ↦ decide (i ∈ S)

@[simp] theorem indicatorBit_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    indicatorBit S i = decide (i ∈ S) :=
  rfl

@[simp] theorem bitSupport_indicatorBit {n : ℕ} (S : Finset (Fin n)) :
    bitSupport (indicatorBit S) = S := by
  ext i
  simp [bitSupport, indicatorBit]

@[simp] theorem indicatorBit_bitSupport {n : ℕ} (b : BitString n) :
    indicatorBit (bitSupport b) = b := by
  funext i
  cases h : b i <;> simp [indicatorBit, bitSupport, h]

/-- Canonical equivalence between bitstrings `BitString n` and subsets `Finset (Fin n)`. -/
def bitStringEquivFinset (n : ℕ) : BitString n ≃ Finset (Fin n) where
  toFun := bitSupport
  invFun := indicatorBit
  left_inv := indicatorBit_bitSupport
  right_inv := bitSupport_indicatorBit

/-- The set $\mathbb{B}^n_*$ of all non-zero bitstrings of length `n` (§2). -/
@[expose] def nonzeroBitStrings (n : ℕ) : Finset (BitString n) :=
  Finset.univ.filter fun b : BitString n ↦ ∃ i : Fin n, b i = true

theorem mem_nonzeroBitStrings_iff {n : ℕ} (b : BitString n) :
    b ∈ nonzeroBitStrings n ↔ ∃ i : Fin n, b i = true := by
  simp [nonzeroBitStrings]

theorem hammingWeight_pos_of_mem_nonzeroBitStrings {n : ℕ} {b : BitString n}
    (hb : b ∈ nonzeroBitStrings n) : 0 < hammingWeight b := by
  rw [mem_nonzeroBitStrings_iff] at hb
  rcases hb with ⟨i, hi⟩
  exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩

theorem mem_nonzeroBitStrings_iff_bitSupport_nonempty {n : ℕ} (b : BitString n) :
    b ∈ nonzeroBitStrings n ↔ (bitSupport b).Nonempty := by
  simp [nonzeroBitStrings, Finset.Nonempty, bitSupport]

/-- The Boolean monomial $\prod_{i \in S} x_i$ evaluated as a `Bool`. -/
@[expose] def monomialBool {k : ℕ} (S : Finset (Fin k)) (x : BitString k) : Bool :=
  decide (∀ i ∈ S, x i = true)

/-- The Boolean monomial $\prod_{i \in S} x_i$ evaluated as an integer in `{0, 1}`. -/
@[expose] def monomialInt {k : ℕ} (S : Finset (Fin k)) (x : BitString k) : ℤ :=
  bitToInt (monomialBool S x)

/-- The Boolean monomial $\prod_{i \in S} x_i$ evaluated as a real number in `{0, 1}`. -/
@[expose] def monomialReal {k : ℕ} (S : Finset (Fin k)) (x : BitString k) : ℝ :=
  bitToReal (monomialBool S x)

theorem monomialBool_eq_true_iff {k : ℕ} (S : Finset (Fin k)) (x : BitString k) :
    monomialBool S x = true ↔ ∀ i ∈ S, x i = true := by
  simp [monomialBool]

theorem monomialBool_eq_decide {k : ℕ} (S : Finset (Fin k)) (x : BitString k) :
    monomialBool S x = decide (∀ i ∈ S, x i = true) := rfl

theorem monomialReal_eq_bitToReal {k : ℕ} (S : Finset (Fin k)) (x : BitString k) :
    monomialReal S x = bitToReal (monomialBool S x) := rfl

theorem monomialInt_eq_prod {k : ℕ} (S : Finset (Fin k)) (x : BitString k) :
    monomialInt S x = ∏ i ∈ S, bitToInt (x i) := by
  classical
  by_cases h : ∀ i ∈ S, x i = true
  · have h1 : monomialBool S x = true := (monomialBool_eq_true_iff S x).mpr h
    rw [monomialInt, h1, bitToInt_true]
    symm
    exact Finset.prod_eq_one fun i hi ↦ by simp [h i hi]
  · have h0 : monomialBool S x = false := by
      cases h' : monomialBool S x
      · rfl
      · exfalso; exact h ((monomialBool_eq_true_iff S x).mp h')
    rw [monomialInt, h0, bitToInt_false]
    push Not at h
    rcases h with ⟨i, hi, hxi⟩
    have hxf : x i = false := Bool.eq_false_iff.mpr hxi
    symm
    exact Finset.prod_eq_zero hi (by simp [hxf])

theorem monomialReal_eq_prod {k : ℕ} (S : Finset (Fin k)) (x : BitString k) :
    monomialReal S x = ∏ i ∈ S, bitToReal (x i) := by
  have h := congrArg (Int.cast (R := ℝ)) (monomialInt_eq_prod S x)
  simpa [monomialInt, monomialReal] using h

@[simp] theorem monomialBool_empty {k : ℕ} (x : BitString k) :
    monomialBool (∅ : Finset (Fin k)) x = true := by
  simp [monomialBool]

@[simp] theorem monomialInt_empty {k : ℕ} (x : BitString k) :
    monomialInt (∅ : Finset (Fin k)) x = 1 := by
  simp [monomialInt]

@[simp] theorem monomialReal_empty {k : ℕ} (x : BitString k) :
    monomialReal (∅ : Finset (Fin k)) x = 1 := by
  simp [monomialReal]

theorem monomialBool_union {k : ℕ} (S T : Finset (Fin k)) (x : BitString k) :
    monomialBool (S ∪ T) x = (monomialBool S x && monomialBool T x) := by
  by_cases hS : ∀ i ∈ S, x i = true <;> by_cases hT : ∀ i ∈ T, x i = true <;>
    simp [monomialBool, hS, hT, or_imp, forall_and]

theorem monomialInt_union {k : ℕ} (S T : Finset (Fin k)) (x : BitString k) :
    monomialInt (S ∪ T) x = monomialInt S x * monomialInt T x := by
  simp [monomialInt, monomialBool_union]

theorem monomialReal_union {k : ℕ} (S T : Finset (Fin k)) (x : BitString k) :
    monomialReal (S ∪ T) x = monomialReal S x * monomialReal T x := by
  simp [monomialReal, monomialBool_union]

/-- Inductive syntax of Boolean polynomials over `k` variables (Figure 1, §3). -/
inductive BoolPoly (k : ℕ) : Type
  | const (b : Bool) : BoolPoly k
  | var (i : Fin k) : BoolPoly k
  | xor (p q : BoolPoly k) : BoolPoly k
  | mul (p q : BoolPoly k) : BoolPoly k
  deriving DecidableEq

namespace BoolPoly

/-- Evaluate a Boolean polynomial on a bitstring `x : BitString k`. -/
@[expose] def evalBool {k : ℕ} : BoolPoly k → BitString k → Bool
  | const b, _ => b
  | var i, x => x i
  | xor p q, x => Bool.xor (evalBool p x) (evalBool q x)
  | mul p q, x => evalBool p x && evalBool q x

theorem evalBool_const {k : ℕ} (b : Bool) (x : BitString k) :
    (const b).evalBool x = b := rfl

theorem evalBool_var {k : ℕ} (i : Fin k) (x : BitString k) :
    (var i).evalBool x = x i := rfl

theorem evalBool_xor {k : ℕ} (p q : BoolPoly k) (x : BitString k) :
    (xor p q).evalBool x = Bool.xor (p.evalBool x) (q.evalBool x) := rfl

theorem evalBool_mul {k : ℕ} (p q : BoolPoly k) (x : BitString k) :
    (mul p q).evalBool x = (p.evalBool x && q.evalBool x) := rfl

/-- Lift a Boolean polynomial `P` to an integer polynomial $\overline{P} \in \mathbb{Z}[\mathbf{x}]$
defined inductively by $\overline{x} = x$, $\overline{PQ} = \overline{P}\cdot\overline{Q}$, and
$\overline{P \oplus Q} = \overline{P} + \overline{Q} - 2\overline{PQ}$ (Figure 1, §3). -/
noncomputable def lift {k : ℕ} : BoolPoly k → MvPolynomial (Fin k) ℤ
  | const false => 0
  | const true => 1
  | var i => MvPolynomial.X i
  | xor p q => lift p + lift q - 2 * (lift p * lift q)
  | mul p q => lift p * lift q

/-- Evaluate the lifted polynomial $\overline{P}$ at a bitstring `x` as an integer. -/
noncomputable def evalLiftInt {k : ℕ} (p : BoolPoly k) (x : BitString k) : ℤ :=
  MvPolynomial.eval (fun i ↦ bitToInt (x i)) (lift p)

/-- Evaluate the lifted polynomial $\overline{P}$ at a bitstring `x` as a real number. -/
noncomputable def evalLiftReal {k : ℕ} (p : BoolPoly k) (x : BitString k) : ℝ :=
  (evalLiftInt p x : ℝ)

/-- Fundamental soundness property of Boolean polynomial lifting (Figure 1):
the integer polynomial $\overline{P}$ takes the exact same `{0, 1}` value as `P` over all
Boolean assignments `x : BitString k`. -/
theorem eval_lift {k : ℕ} (p : BoolPoly k) (x : BitString k) :
    evalLiftInt p x = bitToInt (p.evalBool x) := by
  induction p with
  | const b =>
    cases b <;> simp [evalLiftInt, lift, evalBool]
  | var i =>
    simp [evalLiftInt, lift, evalBool]
  | xor p q ihp ihq =>
    simp only [evalLiftInt, lift, evalBool, map_sub, map_add, map_mul, map_ofNat]
    rw [show MvPolynomial.eval (fun i ↦ bitToInt (x i)) (lift p) = evalLiftInt p x from rfl,
      show MvPolynomial.eval (fun i ↦ bitToInt (x i)) (lift q) = evalLiftInt q x from rfl,
      ihp, ihq, bitToInt_xor]
    ring
  | mul p q ihp ihq =>
    simp only [evalLiftInt, lift, evalBool, map_mul]
    rw [show MvPolynomial.eval (fun i ↦ bitToInt (x i)) (lift p) = evalLiftInt p x from rfl,
      show MvPolynomial.eval (fun i ↦ bitToInt (x i)) (lift q) = evalLiftInt q x from rfl,
      ihp, ihq, bitToInt_and]

/-- Real-valued soundness of Boolean polynomial lifting. -/
theorem eval_lift_real {k : ℕ} (p : BoolPoly k) (x : BitString k) :
    evalLiftReal p x = bitToReal (p.evalBool x) := by
  rw [evalLiftReal, eval_lift, bitToInt_cast_real]

/-- Construct the Boolean monomial $\prod_{i \in S} x_i$ as a `BoolPoly k`. -/
noncomputable def ofMonomial {k : ℕ} (S : Finset (Fin k)) : BoolPoly k :=
  S.toList.foldl (fun acc i ↦ mul acc (var i)) (const true)

private theorem evalBool_foldl_mul {k : ℕ} (l : List (Fin k)) (acc : BoolPoly k) (x : BitString k) :
    (l.foldl (fun a i ↦ mul a (var i)) acc).evalBool x =
      (acc.evalBool x && decide (∀ i ∈ l, x i = true)) := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, ih, evalBool, List.mem_cons, forall_eq_or_imp]
    cases acc.evalBool x <;> cases h : x a <;> simp

theorem evalBool_ofMonomial {k : ℕ} (S : Finset (Fin k)) (x : BitString k) :
    (ofMonomial S).evalBool x = monomialBool S x := by
  unfold ofMonomial
  rw [evalBool_foldl_mul]
  simp [evalBool, monomialBool]

/-- XOR of a family of `n` Boolean polynomials. -/
def bigXor {k : ℕ} : {n : ℕ} → (Fin n → BoolPoly k) → BoolPoly k
  | 0, _ => const false
  | _ + 1, f => xor (f 0) (bigXor (fun i ↦ f i.succ))

/-- Boolean fold XOR of a family of `n` bits. -/
@[expose] def boolXorFin : {n : ℕ} → (Fin n → Bool) → Bool
  | 0, _ => false
  | _ + 1, f => Bool.xor (f 0) (boolXorFin (fun i ↦ f i.succ))

theorem boolXorFin_zero (f : Fin 0 → Bool) : boolXorFin f = false := rfl

theorem boolXorFin_succ {n : ℕ} (f : Fin (n + 1) → Bool) :
    boolXorFin f = Bool.xor (f 0) (boolXorFin (fun i ↦ f i.succ)) := rfl

theorem evalBool_bigXor {k n : ℕ} (f : Fin n → BoolPoly k) (x : BitString k) :
    (bigXor f).evalBool x = boolXorFin (fun i ↦ (f i).evalBool x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [bigXor, boolXorFin, evalBool, ih]

end BoolPoly

/-! ### Closed-form Lifting Formulas (Eq. `eq:lifting-Q` and §4.2) -/

/-- Exact parity-lifting identity for a finite family of bits `f : Fin n → Bool`:
the Boolean XOR `boolXorFin f` lifted to `ℤ` equals
$\sum_{E \subseteq [n], E \neq \emptyset} (-2)^{\lvert E \rvert - 1} \prod_{i \in E} f(i)$. -/
theorem bitToInt_boolXorFin_eq_sum_nonempty {n : ℕ} (f : Fin n → Bool) :
    bitToInt (BoolPoly.boolXorFin f) =
      ∑ E ∈ (Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty,
        (-2 : ℤ) ^ (E.card - 1) * ∏ i ∈ E, bitToInt (f i) := by
  have hprod :
      ∏ i : Fin n, (1 - 2 * bitToInt (f i)) = 1 - 2 * bitToInt (BoolPoly.boolXorFin f) := by
    induction n with
    | zero => simp [BoolPoly.boolXorFin]
    | succ n ih =>
      rw [Fin.prod_univ_succ, ih]
      simp only [BoolPoly.boolXorFin, bitToInt_xor]
      ring
  have hexpand : ∏ i : Fin n, (1 + (-2 : ℤ) * bitToInt (f i)) =
      ∑ E ∈ (Finset.univ : Finset (Fin n)).powerset,
        ∏ i ∈ E, ((-2 : ℤ) * bitToInt (f i)) := by
    rw [Finset.prod_one_add]
  have h1 : 1 - 2 * bitToInt (BoolPoly.boolXorFin f) =
      ∑ E ∈ (Finset.univ : Finset (Fin n)).powerset,
        (-2 : ℤ) ^ E.card * ∏ i ∈ E, bitToInt (f i) := by
    rw [← hprod]
    have hsub : (∏ i : Fin n, (1 - 2 * bitToInt (f i))) =
        ∏ i : Fin n, (1 + (-2 : ℤ) * bitToInt (f i)) := by
      congr 1; funext i; ring
    rw [hsub, hexpand]
    refine Finset.sum_congr rfl fun E _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hsplit : ∑ E ∈ (Finset.univ : Finset (Fin n)).powerset,
        (-2 : ℤ) ^ E.card * ∏ i ∈ E, bitToInt (f i) =
      1 + ∑ E ∈ (Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty,
        (-2 : ℤ) ^ E.card * ∏ i ∈ E, bitToInt (f i) := by
    have hmem : (∅ : Finset (Fin n)) ∈ (Finset.univ : Finset (Fin n)).powerset :=
      Finset.empty_mem_powerset _
    rw [← Finset.add_sum_erase _ _ hmem]
    simp only [Finset.card_empty, pow_zero, Finset.prod_empty, mul_one]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext E
    simp [Finset.nonempty_iff_ne_empty, and_comm]
  rw [hsplit] at h1
  have hfactor : ∑ E ∈ (Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty,
        (-2 : ℤ) ^ E.card * ∏ i ∈ E, bitToInt (f i) =
      (-2 : ℤ) * ∑ E ∈ (Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty,
        (-2 : ℤ) ^ (E.card - 1) * ∏ i ∈ E, bitToInt (f i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun E hE ↦ ?_
    have hpos : 1 ≤ E.card := Finset.Nonempty.card_pos (Finset.mem_filter.mp hE).2
    have hpow : (-2 : ℤ) ^ E.card = (-2 : ℤ) * (-2 : ℤ) ^ (E.card - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
    rw [hpow, mul_assoc]
  rw [hfactor] at h1
  linarith

/-- Eq. (5) (`eq:lifting-Q`, `main.tex:807`): for any family of Boolean monomials
$m'_1, \dots, m'_n$, the lifting of $Q = \bigoplus_{i=1}^n m'_i$ evaluates to
$\sum_{r=1}^n \sum_{E \in \mathcal{P}_r([n])} (-2)^{r-1} \prod_{i \in E} m'_i(\mathbf{x})$. -/
theorem xor_monomials_lift_eval_powerset {k n : ℕ}
    (ms : Fin n → Finset (Fin k)) (x : BitString k) :
    (BoolPoly.bigXor (fun i ↦ BoolPoly.ofMonomial (ms i))).evalLiftInt x =
      ∑ r ∈ Finset.Icc 1 n, ∑ E ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        (-2 : ℤ) ^ (r - 1) * ∏ i ∈ E, monomialInt (ms i) x := by
  rw [BoolPoly.eval_lift, BoolPoly.evalBool_bigXor]
  have hf : (fun i ↦ (BoolPoly.ofMonomial (ms i)).evalBool x) =
      fun i ↦ monomialBool (ms i) x := by
    funext i; exact BoolPoly.evalBool_ofMonomial (ms i) x
  rw [hf, bitToInt_boolXorFin_eq_sum_nonempty]
  have hbiUnion :
      (Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty =
        (Finset.Icc 1 n).biUnion (fun r ↦ (Finset.univ : Finset (Fin n)).powersetCard r) := by
    ext E
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard]
    constructor
    · intro hE
      refine ⟨E.card, ⟨Finset.Nonempty.card_pos hE, ?_⟩, rfl⟩
      simpa using Finset.card_le_univ E
    · rintro ⟨r, ⟨hr1, _⟩, rfl⟩
      exact Finset.card_pos.mp hr1
  rw [hbiUnion, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun E hE ↦ ?_
    rw [(Finset.mem_powersetCard.mp hE).2]
    rfl
  · intro r₁ _ r₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro E hE1 hE2
    exact hne ((Finset.mem_powersetCard.mp hE1).2.symm.trans (Finset.mem_powersetCard.mp hE2).2)

/-- §4.2 (`main.tex:865`): bitstring form of the lifting formula:
$\overline{Q}(\mathbf{x}) = \sum_{\mathbf{b} \in \mathbb{B}^n_*} (-2)^{\lvert\mathbf{b}\rvert - 1}
\prod_{i \in [n]} (m'_i(\mathbf{x}))^{b_i}$. -/
theorem xor_monomials_lift_eval_bitStrings {k n : ℕ}
    (ms : Fin n → Finset (Fin k)) (x : BitString k) :
    (BoolPoly.bigXor (fun i ↦ BoolPoly.ofMonomial (ms i))).evalLiftInt x =
      ∑ b ∈ nonzeroBitStrings n,
        (-2 : ℤ) ^ (hammingWeight b - 1) *
          ∏ i : Fin n, if b i then monomialInt (ms i) x else 1 := by
  rw [BoolPoly.eval_lift, BoolPoly.evalBool_bigXor]
  have hf : (fun i ↦ (BoolPoly.ofMonomial (ms i)).evalBool x) =
      fun i ↦ monomialBool (ms i) x := by
    funext i; exact BoolPoly.evalBool_ofMonomial (ms i) x
  rw [hf, bitToInt_boolXorFin_eq_sum_nonempty]
  symm
  refine Finset.sum_nbij bitSupport ?_ ?_ ?_ ?_
  · intro b hb
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      (mem_nonzeroBitStrings_iff_bitSupport_nonempty b).mp hb⟩
  · intro b₁ _ b₂ _ h
    exact (bitStringEquivFinset n).injective h
  · intro E hE
    refine ⟨indicatorBit E, ?_, bitSupport_indicatorBit E⟩
    rw [Finset.mem_coe, mem_nonzeroBitStrings_iff_bitSupport_nonempty, bitSupport_indicatorBit]
    exact (Finset.mem_filter.mp hE).2
  · intro b _
    rw [hammingWeight_eq_card_bitSupport]
    congr 1
    rw [← Finset.prod_filter]
    rfl

/-- General bit-family version of the bitstring lifting identity. -/
theorem bitToInt_boolXorFin_eq_sum_bitStrings {n : ℕ} (f : Fin n → Bool) :
    bitToInt (BoolPoly.boolXorFin f) =
      ∑ b ∈ nonzeroBitStrings n,
        (-2 : ℤ) ^ (hammingWeight b - 1) *
          ∏ i : Fin n, if b i then bitToInt (f i) else 1 := by
  rw [bitToInt_boolXorFin_eq_sum_nonempty]
  symm
  refine Finset.sum_nbij bitSupport ?_ ?_ ?_ ?_
  · intro b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      (mem_nonzeroBitStrings_iff_bitSupport_nonempty b).mp hb⟩
  · intro b₁ _ b₂ _ h
    exact (bitStringEquivFinset n).injective h
  · intro E hE
    refine ⟨indicatorBit E, ?_, bitSupport_indicatorBit E⟩
    rw [Finset.mem_coe, mem_nonzeroBitStrings_iff_bitSupport_nonempty, bitSupport_indicatorBit]
    exact (Finset.mem_filter.mp hE).2
  · intro b _
    rw [hammingWeight_eq_card_bitSupport]
    congr 1
    rw [← Finset.prod_filter]
    rfl

/-! ### Canonical Multilinear Expansion (Remark 3.3, `remark:monomials`) -/

/-- The canonical Möbius coefficient of a semi-Boolean function `φ : BitString k → ℝ`
on monomial `S ⊆ Fin k` (Remark 3.3). -/
def mobiusCoeff {k : ℕ} (φ : BitString k → ℝ) (S : Finset (Fin k)) : ℝ :=
  ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * φ (indicatorBit T)

/-- Integer Möbius coefficient of a Boolean function `f : BooleanFunction k` on monomial `S`. -/
def mobiusCoeffInt {k : ℕ} (f : BooleanFunction k) (S : Finset (Fin k)) : ℤ :=
  ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) * bitToInt (f (indicatorBit T))

private theorem sum_neg_one_pow_card_sdiff {k : ℕ} {T U : Finset (Fin k)} (hTU : T ⊆ U) :
    (∑ S ∈ U.powerset.filter (fun S ↦ T ⊆ S), (-1 : ℝ) ^ (S.card - T.card)) =
      if T = U then 1 else 0 := by
  classical
  have hbij :
      (∑ S ∈ U.powerset.filter (fun S ↦ T ⊆ S), (-1 : ℝ) ^ (S.card - T.card)) =
        ∑ D ∈ (U \ T).powerset, (-1 : ℝ) ^ D.card := by
    refine Finset.sum_nbij (fun S ↦ S \ T) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hS.1 subset_rfl)
    · intro S₁ hS₁ S₂ hS₂ h
      rw [Finset.mem_coe, Finset.mem_filter] at hS₁ hS₂
      dsimp only at h
      have h1 : S₁ = (S₁ \ T) ∪ T := (Finset.sdiff_union_of_subset hS₁.2).symm
      have h2 : S₂ = (S₂ \ T) ∪ T := (Finset.sdiff_union_of_subset hS₂.2).symm
      rw [h1, h2, h]
    · intro D hD
      rw [Finset.mem_coe, Finset.mem_powerset] at hD
      refine ⟨D ∪ T, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.union_subset (hD.trans Finset.sdiff_subset) hTU, Finset.subset_union_right⟩
      · have hdisj : Disjoint D T :=
          Finset.disjoint_of_subset_left hD Finset.sdiff_disjoint
        exact Finset.union_sdiff_cancel_right hdisj
    · intro S hS
      rw [Finset.mem_filter] at hS
      rw [Finset.card_sdiff_of_subset hS.2]
  rw [hbij]
  have hpow : ∑ D ∈ (U \ T).powerset, (-1 : ℝ) ^ D.card =
      ∏ _i ∈ U \ T, ((1 : ℝ) + (-1 : ℝ)) := by
    rw [Finset.prod_one_add]
    simp only [Finset.prod_const]
  rw [hpow]
  by_cases hEq : T = U
  · subst hEq; simp
  · have hne : (U \ T).Nonempty := Finset.sdiff_nonempty.mpr (fun h ↦ hEq (hTU.antisymm h))
    simp only [hEq, ↓reduceIte, add_neg_cancel]
    exact Finset.prod_eq_zero hne.choose_spec rfl

/-- Existence of the canonical multilinear monomial representation for every semi-Boolean function
$\phi : \mathbb{B}^k \to \mathbb{R}$ (Remark 3.3, `remark:monomials`). -/
theorem semiBoolean_eq_sum_mobiusCoeff {k : ℕ} (φ : BitString k → ℝ) (x : BitString k) :
    φ x = ∑ S : Finset (Fin k), mobiusCoeff φ S * monomialReal S x := by
  classical
  set U := bitSupport x
  have hx : x = indicatorBit U := (indicatorBit_bitSupport x).symm
  have hmon : ∀ S : Finset (Fin k),
      monomialReal S x = if S ⊆ U then 1 else 0 := by
    intro S
    by_cases hSU : S ⊆ U
    · have h1 : monomialBool S x = true := by
        rw [monomialBool_eq_true_iff]
        intro i hi
        exact (mem_bitSupport x i).mp (hSU hi)
      simp [monomialReal, h1, hSU]
    · have h0 : monomialBool S x = false := by
        cases h' : monomialBool S x
        · rfl
        · exfalso
          apply hSU
          intro i hi
          exact (mem_bitSupport x i).mpr ((monomialBool_eq_true_iff S x).mp h' i hi)
      simp [monomialReal, h0, hSU]
  simp_rw [hmon, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ.filter fun S : Finset (Fin k) ↦ S ⊆ U) = U.powerset := by
    ext S; simp
  rw [hfilt]
  simp only [mobiusCoeff]
  have hswap :
      (∑ S ∈ U.powerset, ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * φ (indicatorBit T)) =
        ∑ T ∈ U.powerset,
          (∑ S ∈ U.powerset.filter (fun S ↦ T ⊆ S), (-1 : ℝ) ^ (S.card - T.card)) *
            φ (indicatorBit T) := by
    simp_rw [Finset.sum_mul]
    have h1 : ∀ S ∈ U.powerset,
        (∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * φ (indicatorBit T)) =
          ∑ T ∈ U.powerset, if T ⊆ S then (-1 : ℝ) ^ (S.card - T.card) * φ (indicatorBit T)
            else 0 := by
      intro S hS
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext T
      simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun hTS ↦ ⟨hTS.trans (Finset.mem_powerset.mp hS), hTS⟩, fun h ↦ h.2⟩
    calc
      ∑ S ∈ U.powerset, ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * φ (indicatorBit T)
          = ∑ S ∈ U.powerset, ∑ T ∈ U.powerset,
              if T ⊆ S then (-1 : ℝ) ^ (S.card - T.card) * φ (indicatorBit T) else 0 :=
            Finset.sum_congr rfl h1
      _ = ∑ T ∈ U.powerset, ∑ S ∈ U.powerset,
              if T ⊆ S then (-1 : ℝ) ^ (S.card - T.card) * φ (indicatorBit T) else 0 :=
            Finset.sum_comm
      _ = ∑ T ∈ U.powerset, ∑ S ∈ U.powerset.filter (fun S ↦ T ⊆ S),
              (-1 : ℝ) ^ (S.card - T.card) * φ (indicatorBit T) := by
            refine Finset.sum_congr rfl fun T _ ↦ ?_
            rw [Finset.sum_filter]
  rw [hswap]
  have heval : ∀ T ∈ U.powerset,
      (∑ S ∈ U.powerset.filter (fun S ↦ T ⊆ S), (-1 : ℝ) ^ (S.card - T.card)) *
          φ (indicatorBit T) =
        if T = U then φ (indicatorBit U) else 0 := by
    intro T hT
    rw [sum_neg_one_pow_card_sdiff (Finset.mem_powerset.mp hT)]
    split_ifs with hEq
    · subst hEq; simp
    · simp
  rw [Finset.sum_congr rfl heval]
  simp [hx]

/-- Uniqueness of the canonical multilinear coefficients of a semi-Boolean function
(Remark 3.3 and §4 uniqueness of reconstruction). -/
theorem multilinear_coeff_unique {k : ℕ} (c₁ c₂ : Finset (Fin k) → ℝ)
    (h : ∀ x : BitString k,
      (∑ S : Finset (Fin k), c₁ S * monomialReal S x) =
        ∑ S : Finset (Fin k), c₂ S * monomialReal S x) :
    c₁ = c₂ := by
  classical
  have hstep : ∀ n : ℕ, ∀ S : Finset (Fin k), S.card = n → c₁ S = c₂ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hcard
      have hx := h (indicatorBit S)
      have hmon : ∀ T : Finset (Fin k),
          monomialReal T (indicatorBit S) = if T ⊆ S then 1 else 0 := by
        intro T
        by_cases hTS : T ⊆ S
        · have h1 : monomialBool T (indicatorBit S) = true := by
            rw [monomialBool_eq_true_iff]
            intro i hi; simp [hTS hi]
          simp [monomialReal, h1, hTS]
        · have h0 : monomialBool T (indicatorBit S) = false := by
            cases h' : monomialBool T (indicatorBit S)
            · rfl
            · exfalso
              apply hTS
              intro i hi
              have := (monomialBool_eq_true_iff T (indicatorBit S)).mp h' i hi
              simpa using this
          simp [monomialReal, h0, hTS]
      simp_rw [hmon, mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at hx
      have hfilt : (Finset.univ.filter fun T : Finset (Fin k) ↦ T ⊆ S) = S.powerset := by
        ext T; simp
      rw [hfilt] at hx
      have hmem : S ∈ S.powerset := Finset.mem_powerset_self S
      rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem] at hx
      have hrest :
          ∑ T ∈ S.powerset.erase S, c₁ T = ∑ T ∈ S.powerset.erase S, c₂ T := by
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        rw [Finset.mem_erase, Finset.mem_powerset] at hT
        have hlt : T.card < n := by
          rw [← hcard]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hT.2, hT.1⟩)
        exact ih T.card hlt T rfl
      linarith
  funext S
  exact hstep S.card S rfl

/-- Every Boolean function $f : \mathbb{B}^k \to \mathbb{B}$ is represented over `ℤ` (hence `ℝ`)
as an integer linear combination of Boolean monomials (Remark 3.3). -/
theorem booleanFunction_eq_sum_mobiusCoeffInt {k : ℕ} (f : BooleanFunction k) (x : BitString k) :
    bitToReal (f x) = ∑ S : Finset (Fin k), (mobiusCoeffInt f S : ℝ) * monomialReal S x := by
  have h := semiBoolean_eq_sum_mobiusCoeff (fun y ↦ bitToReal (f y)) x
  rw [h]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 1
  simp [mobiusCoeff, mobiusCoeffInt]

/-! ### Appendix C Binomial Cancellation Identity (`main.tex:1289-1300`) -/

/-- The alternating binomial sum $\sum_{q=0}^r \binom{r}{q} (-2)^q = (-1)^r$. -/
theorem sum_choose_mul_neg_two_pow (r : ℕ) :
    ∑ q ∈ Finset.range (r + 1), (Nat.choose r q : ℤ) * (-2 : ℤ) ^ q = (-1 : ℤ) ^ r := by
  have h := add_pow (-2 : ℤ) (1 : ℤ) r
  simp only [one_pow, mul_one] at h
  have h1 : (-2 : ℤ) + 1 = -1 := by norm_num
  rw [h1] at h
  rw [h]
  refine Finset.sum_congr rfl fun q _ ↦ by ring

/-- The alternating binomial sum $\sum_{r=0}^p \binom{p}{r} (-1)^r = 0$ for `p ≥ 1`. -/
theorem sum_choose_mul_neg_one_pow {p : ℕ} (hp : 1 ≤ p) :
    ∑ r ∈ Finset.range (p + 1), (Nat.choose p r : ℤ) * (-1 : ℤ) ^ r = 0 := by
  have h := add_pow (-1 : ℤ) (1 : ℤ) p
  simp only [one_pow, mul_one, neg_add_cancel] at h
  rw [zero_pow (by omega : p ≠ 0)] at h
  rw [h]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

/-- Appendix C binomial cancellation identity (`main.tex:1289-1300`):
for all $1 \le p \le n$,
$$\sum_{q=p}^{2n}\sum_{r=1}^{p} \binom{p}{r}\binom{r}{q-p} (-2)^{q-1} = -(-2)^{p-1}.$$ -/
theorem case_hyper_pivot_binomial_sum {p n : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    ∑ q ∈ Finset.Icc p (2 * n), ∑ r ∈ Finset.Icc 1 p,
      (Nat.choose p r : ℤ) * (Nat.choose r (q - p) : ℤ) * (-2 : ℤ) ^ (q - 1) =
      -((-2 : ℤ) ^ (p - 1)) := by
  -- Step 1: swap sums and restrict the inner `q` range from `[p, 2n]` to `[p, p + r]`.
  rw [Finset.sum_comm]
  have hinner : ∀ r ∈ Finset.Icc 1 p,
      (∑ q ∈ Finset.Icc p (2 * n),
        (Nat.choose p r : ℤ) * (Nat.choose r (q - p) : ℤ) * (-2 : ℤ) ^ (q - 1)) =
      (Nat.choose p r : ℤ) * (-2 : ℤ) ^ (p - 1) * (-1 : ℤ) ^ r := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hsub : Finset.Icc p (p + r) ⊆ Finset.Icc p (2 * n) := by
      intro q hq
      rw [Finset.mem_Icc] at hq ⊢
      omega
    have hzero : ∀ q ∈ Finset.Icc p (2 * n), q ∉ Finset.Icc p (p + r) →
        (Nat.choose p r : ℤ) * (Nat.choose r (q - p) : ℤ) * (-2 : ℤ) ^ (q - 1) = 0 := by
      intro q hq hnq
      rw [Finset.mem_Icc] at hq
      rw [Finset.mem_Icc] at hnq
      have hgt : r < q - p := by omega
      simp [Nat.choose_eq_zero_of_lt hgt]
    rw [← Finset.sum_subset hsub hzero]
    -- Step 2: reindex `q = p + j` for `j ∈ range (r + 1)`.
    have hshift :
        (∑ q ∈ Finset.Icc p (p + r),
          (Nat.choose p r : ℤ) * (Nat.choose r (q - p) : ℤ) * (-2 : ℤ) ^ (q - 1)) =
        (Nat.choose p r : ℤ) * (-2 : ℤ) ^ (p - 1) *
          ∑ j ∈ Finset.range (r + 1), (Nat.choose r j : ℤ) * (-2 : ℤ) ^ j := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_nbij (fun j ↦ p + j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Icc]; omega
      · intro j₁ _ j₂ _ h
        dsimp only at h
        omega
      · intro q hq
        rw [Finset.mem_coe, Finset.mem_Icc] at hq
        refine ⟨q - p, ?_, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_range]; omega
        · dsimp only; omega
      · intro j _
        have hsub' : p + j - p = j := by omega
        have hpow : (-2 : ℤ) ^ (p + j - 1) = (-2 : ℤ) ^ (p - 1) * (-2 : ℤ) ^ j := by
          rw [← pow_add]
          congr 1; omega
        rw [hsub', hpow]
        ring
    rw [hshift, sum_choose_mul_neg_two_pow]
  rw [Finset.sum_congr rfl hinner]
  -- Step 3: factor out `(-2)^(p - 1)` and complete the `r = 0` term.
  have hfactor :
      (∑ r ∈ Finset.Icc 1 p, (Nat.choose p r : ℤ) * (-2 : ℤ) ^ (p - 1) * (-1 : ℤ) ^ r) =
      (-2 : ℤ) ^ (p - 1) * ∑ r ∈ Finset.Icc 1 p, (Nat.choose p r : ℤ) * (-1 : ℤ) ^ r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hfactor]
  have hrange :
      ∑ r ∈ Finset.range (p + 1), (Nat.choose p r : ℤ) * (-1 : ℤ) ^ r =
        1 + ∑ r ∈ Finset.Icc 1 p, (Nat.choose p r : ℤ) * (-1 : ℤ) ^ r := by
    have h0 : (0 : ℕ) ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ h0]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext r
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
    omega
  have hsum0 := sum_choose_mul_neg_one_pow hp
  rw [hrange] at hsum0
  have hsum1 : ∑ r ∈ Finset.Icc 1 p, (Nat.choose p r : ℤ) * (-1 : ℤ) ^ r = -1 := by linarith
  rw [hsum1]
  ring

end Papers.arxiv_2003_13564
