module

/- Source paper attribution (adapted work):
Will Boultinghouse, Jane Long, Olena Kozhushkina, and Justin Trulen,
"2-Adic Valuations of Quadratic Sequences", arXiv:2012.10332 (2020-12-18;
Journal of Integer Sequences 24 (2021), 22), https://arxiv.org/abs/2012.10332.
Copyright (c) 2020 The authors. Licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import Papers.arxiv_2012_10332.Defs
public import Papers.arxiv_2012_10332.FiniteTrees

/-!
# Structure of Finite $2$-Adic Valuation Trees

Formalization of Section 5 of Boultinghouse, Long, Kozhushkina, and Trulen (arXiv:2012.10332):
translation, $S$-, and dilation operators on quadratic polynomials (`translatePoly`, `sOpInt`,
`sInvOpInt`, `dilatePoly`), level-invariance and terminal-level residue-class transport under
translation and the $S$-operator (Proposition `\ref{FinPropStruc1}`, Lemma `\ref{FinLemStruc2}`,
Proposition `\ref{FinPropStruc2}`), trees of type $(\ell, 1)$ (`IsTypeEllOneTree` and
Proposition `\ref{FinPropStruc3}`), and the explicit closed-form $2$-adic valuation formula for
general Case 3(c) quadratics with $\ell \ge 2$ (Corollary `\ref{FinCor}`).

## Main declarations

- Polynomial operators:
  `translatePoly`, `translatePoly_def`,
  `translatePoly_eval`, `translatePoly_quadPoly`,
  `disc_translate`, `dilatePoly`,
  `dilatePoly_def`, `dilatePoly_eval`,
  `dilatePoly_quadPoly`, `sOpInt`,
  `sOpInt_def`, `sOpInt_quadPoly`,
  `sOpInt_eval_mul`, `disc_sOp`,
  `sInvOpInt`, `sInvOpInt_def`,
  `sInvOpInt_quadPoly`, `sOpInt_sInvOpInt`,
  `sInvOpInt_sOpInt`, `sOpRat`,
  `sOpRat_def`, `sOpRat_eval`,
  `sInvOpRat`, `sInvOpRat_def`,
  `sInvOpRat_eval`, `sOpRat_sInvOpRat`,
  `sInvOpRat_sOpRat`.
- Residue-class transport and operator structure theorems:
  `exists_odd_mul_inv_mod_two_pow`, `shiftRes`,
  `shiftRes_def`, `shiftRes_lt`,
  `shiftRes_modEq`, `mulRes`, `mulRes_def`,
  `mulRes_lt`, `mulRes_modEq`,
  `enatVal_quadEval_eq_of_modEq`,
  `isTerminalNode_translate_iff`,
  `mem_valTreeNodes_translate_iff`,
  `isFiniteValTree_translate_iff`,
  `isTerminalNode_sOp_iff`,
  `mem_valTreeNodes_sOp_iff`,
  `isFiniteValTree_sOp_iff`,
  `finPropStruc1`, `erratum_finPropStruc1_counterexample`,
  `finLemStruc2`, `finPropStruc2`,
  `erratum_finPropStruc2_counterexample`.
- Type $(\ell, 1)$ trees and general Case 3(c) closed form:
  `sum_two_pow_range`, `IsTypeEllOneTree`,
  `isTypeEllOneTree_def`, `isTypeEllOneTree_iff`,
  `odd_c_of_type_ell_one`, `finPropStruc3`,
  `sOpInt_translate_typeEllOne`, `finCor`,
  `finCor_exhaustive_cases`.

## Source correspondence

- `arxiv3.tex` (Section 5, lines 534–675):
  - Translation operator (`lines 538–540`): `translatePoly`, `translatePoly_quadPoly`.
  - Proposition `\label{FinPropStruc1}` (`lines 541–553`): `isTerminalNode_translate_iff`,
    `mem_valTreeNodes_translate_iff`, `finPropStruc1`, `erratum_finPropStruc1_counterexample`.
  - $S$-operator `\label{defn-S-operator}` (`lines 555–560`): `sOpInt`, `sInvOpInt`,
    `sOpRat`, `sInvOpRat`.
  - Dilation operator (`lines 561–563`): `dilatePoly`, `dilatePoly_quadPoly`.
  - Lemma `\label{FinLemStruc2}` (`lines 565–571`): `disc_translate`, `disc_sOp`,
    `isFiniteValTree_translate_iff`, `isFiniteValTree_sOp_iff`, `finLemStruc2`.
  - Proposition `\label{FinPropStruc2}` (`lines 573–585`): `isTerminalNode_sOp_iff`,
    `mem_valTreeNodes_sOp_iff`, `finPropStruc2`, `erratum_finPropStruc2_counterexample`.
  - Type $(\ell, 1)$ trees and Figure 2 `\label{fig:ell_1_tree}` (`lines 587–619`):
    `IsTypeEllOneTree`, `odd_c_of_type_ell_one`.
  - Proposition `\label{FinPropStruc3}` (`lines 621–651`): `finPropStruc3`.
  - Operator reduction (`lines 653–654`): `sOpInt_translate_typeEllOne`.
  - Corollary `\label{FinCor}` (`lines 656–674`): `finCor`, `finCor_exhaustive_cases`.

## Formalization Notes

- In Proposition `\label{FinPropStruc1}` (`arxiv3.tex`, lines 545–546) and Proposition
  `\label{FinPropStruc2}` (`arxiv3.tex`, lines 576–578), the pointwise-in-$q$ identities
  $\nu_2(f(2^i q + r_{i-1})) = \nu_2(\tau^s f(2^i q + ((r_{i-1} + s) \bmod 2^i)))$ and
  $\nu_2(f(2^i q + r_{i-1})) = \nu_2(S^a(f)(2^i q + (a^{-1} r_{i-1} \bmod 2^i)))$ are stated for
  arbitrary level $i$ without restricting to $i \ge \ell$. When $i < \ell$ at a nonterminal node,
  the two sides evaluate $f$ at distinct quotients $q$ and can differ, as witnessed by
  $f(n) = n^2 - 20$ with $s = -1, i = 1, r = 0, q = 0$ (`erratum_finPropStruc1_counterexample`)
  and $f(n) = n^2 + 2n - 95$ with $a = 5, i = 2, r = 3, q = 0$
  (`erratum_finPropStruc2_counterexample`). At all levels $i \ge \ell$ (and at every terminal
  node at any level $i$), the pointwise-in-$q$ identities hold (`finPropStruc1`, `finPropStruc2`),
  and at all levels $i \ge 0$ the residue-class shifts induce bijections on `valTreeNodes`,
  `terminalTreeNodes`, and `nonterminalTreeNodes` (`mem_valTreeNodes_translate_iff`,
  `mem_valTreeNodes_sOp_iff`).
- In the prose definition of a tree of type $(\ell, 1)$ (`arxiv3.tex`, line 587), the text writes
  that the non-terminating node at level $i < \ell$ has the form $n = 2q$ or
  $n = 2^i q + 2^{i-2} + \cdots + 2^1 + 2^0$; as Figure 2 (`\label{fig:ell_1_tree}`, lines
  592–612) and the proof of Proposition `\ref{FinPropStruc3}` (lines 636 and 646) show, those
  residue classes are the *terminating* nodes, while the *non-terminating* nodes are
  $n = 2^i q + \sum_{k=0}^{i-1} 2^k = 2^i q + (2^i - 1)$ (`IsTypeEllOneTree`).
- In the proof of Proposition `\label{FinPropStruc3}` (`arxiv3.tex`, line 650), the final branch
  $n = 2^\ell q + 2^{\ell-1} + \cdots + 2^1 + 2^0$ is printed as
  $n = 2^\ell q + 2^{\ell-2} + \cdots + 2^1 + 2^0$ (the statement at lines 630–631 is unaffected).
-/

public section

open Polynomial

namespace Papers.arxiv_2012_10332

section Operators

/-- Translation operator $\tau^s(P)(X) = P(X - s)$ on polynomials over a commutative ring. -/
noncomputable def translatePoly {R : Type*} [CommRing R] (s : R) (P : R[X]) : R[X] :=
  P.comp (Polynomial.X - Polynomial.C s)

/-- Definitional unfolding of `Papers.arxiv_2012_10332.translatePoly`. -/
theorem translatePoly_def {R : Type*} [CommRing R] (s : R) (P : R[X]) :
    translatePoly s P = P.comp (Polynomial.X - Polynomial.C s) := by
  rw [translatePoly]

/-- Evaluation of `translatePoly s P` at $x$ equals `P.eval (x - s)`. -/
@[simp, grind =]
theorem translatePoly_eval {R : Type*} [CommRing R] (s : R) (P : R[X]) (x : R) :
    (translatePoly s P).eval x = P.eval (x - s) := by
  simp [translatePoly_def]

/-- Action of $\tau^s$ on integer quadratic polynomials:
$\tau^s(a X^2 + b X + c) = a X^2 + (b - 2 a s) X + (c + a s^2 - b s)$. -/
theorem translatePoly_quadPoly (a b c s : ℤ) :
    translatePoly s (quadPoly a b c) =
      quadPoly a (b - 2 * a * s) (c + a * s ^ 2 - b * s) := by
  have hC2 : Polynomial.C (2 : ℤ) = (2 : ℤ[X]) := by norm_num
  rw [translatePoly_def, quadPoly_def, quadPoly_def]
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.C_comp, Polynomial.X_comp, Polynomial.C_add, Polynomial.C_sub,
    Polynomial.C_mul, Polynomial.C_pow, hC2]
  ring

/-- The quadratic discriminant is invariant under translation $\tau^s$. -/
theorem disc_translate (a b c s : ℤ) :
    (b - 2 * a * s) ^ 2 - 4 * a * (c + a * s ^ 2 - b * s) = b ^ 2 - 4 * a * c := by
  ring

/-- Dilation operator $\delta^s(P)(X) = P(s X)$ on polynomials over a commutative ring. -/
noncomputable def dilatePoly {R : Type*} [CommRing R] (s : R) (P : R[X]) : R[X] :=
  P.comp (Polynomial.C s * Polynomial.X)

/-- Definitional unfolding of `Papers.arxiv_2012_10332.dilatePoly`. -/
theorem dilatePoly_def {R : Type*} [CommRing R] (s : R) (P : R[X]) :
    dilatePoly s P = P.comp (Polynomial.C s * Polynomial.X) := by
  rw [dilatePoly]

/-- Evaluation of `dilatePoly s P` at $x$ equals `P.eval (s * x)`. -/
@[simp, grind =]
theorem dilatePoly_eval {R : Type*} [CommRing R] (s : R) (P : R[X]) (x : R) :
    (dilatePoly s P).eval x = P.eval (s * x) := by
  simp [dilatePoly_def]

/-- Action of $\delta^s$ on integer quadratic polynomials:
$\delta^s(a X^2 + b X + c) = (a s^2) X^2 + (b s) X + c$. -/
theorem dilatePoly_quadPoly (a b c s : ℤ) :
    dilatePoly s (quadPoly a b c) = quadPoly (a * s ^ 2) (b * s) c := by
  rw [dilatePoly_def, quadPoly_def, quadPoly_def]
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.C_comp, Polynomial.X_comp, Polynomial.C_mul, Polynomial.C_pow]
  ring

/-- Integer $S^a$-operator sending $X^2 + b X + a c$ to $a X^2 + b X + c$. -/
noncomputable def sOpInt (a : ℤ) (P : ℤ[X]) : ℤ[X] :=
  quadPoly (a * P.coeff 2) (P.coeff 1) (P.coeff 0 / a)

/-- Definitional unfolding of `Papers.arxiv_2012_10332.sOpInt`. -/
theorem sOpInt_def (a : ℤ) (P : ℤ[X]) :
    sOpInt a P = quadPoly (a * P.coeff 2) (P.coeff 1) (P.coeff 0 / a) := by
  rw [sOpInt]

/-- For $a \neq 0$, `sOpInt a` maps `quadPoly 1 b (a * c)` to `quadPoly a b c`. -/
theorem sOpInt_quadPoly {a b c : ℤ} (ha : a ≠ 0) :
    sOpInt a (quadPoly 1 b (a * c)) = quadPoly a b c := by
  rw [sOpInt_def, quadPoly_coeff_two, quadPoly_coeff_one, quadPoly_coeff_zero,
    mul_one, Int.mul_ediv_cancel_left c ha]

/-- Dilation relation $a \cdot S^a(f)(n) = \delta^a(f)(n) = f(a n)$ for $f(n) = n^2 + b n + a c$.
-/
theorem sOpInt_eval_mul {a b c : ℤ} (ha : a ≠ 0) (n : ℤ) :
    a * (sOpInt a (quadPoly 1 b (a * c))).eval n =
      (dilatePoly a (quadPoly 1 b (a * c))).eval n := by
  rw [sOpInt_quadPoly ha, dilatePoly_eval, quadPoly_eval, quadPoly_eval]
  ring

/-- The quadratic discriminant is invariant under the $S$-operator:
$b^2 - 4 \cdot 1 \cdot (a c) = b^2 - 4 a c$. -/
theorem disc_sOp (a b c : ℤ) : b ^ 2 - 4 * 1 * (a * c) = b ^ 2 - 4 * a * c := by
  ring

/-- Integer $S^{a^{-1}}$-operator sending $a X^2 + b X + c$ to $X^2 + b X + a c$. -/
noncomputable def sInvOpInt (a : ℤ) (P : ℤ[X]) : ℤ[X] :=
  quadPoly 1 (P.coeff 1) (a * P.coeff 0)

/-- Definitional unfolding of `Papers.arxiv_2012_10332.sInvOpInt`. -/
theorem sInvOpInt_def (a : ℤ) (P : ℤ[X]) :
    sInvOpInt a P = quadPoly 1 (P.coeff 1) (a * P.coeff 0) := by
  rw [sInvOpInt]

/-- `sInvOpInt a` maps `quadPoly a b c` to `quadPoly 1 b (a * c)`. -/
theorem sInvOpInt_quadPoly (a b c : ℤ) :
    sInvOpInt a (quadPoly a b c) = quadPoly 1 b (a * c) := by
  rw [sInvOpInt_def, quadPoly_coeff_one, quadPoly_coeff_zero]

/-- For $a \neq 0$, `sOpInt a` is a left inverse to `sInvOpInt a` on `quadPoly a b c`. -/
theorem sOpInt_sInvOpInt {a b c : ℤ} (ha : a ≠ 0) :
    sOpInt a (sInvOpInt a (quadPoly a b c)) = quadPoly a b c := by
  rw [sInvOpInt_quadPoly, sOpInt_quadPoly ha]

/-- For $a \neq 0$, `sInvOpInt a` is a left inverse to `sOpInt a` on `quadPoly 1 b (a * c)`. -/
theorem sInvOpInt_sOpInt {a b c : ℤ} (ha : a ≠ 0) :
    sInvOpInt a (sOpInt a (quadPoly 1 b (a * c))) = quadPoly 1 b (a * c) := by
  rw [sOpInt_quadPoly ha, sInvOpInt_quadPoly]

/-- Rational $S^a$-operator $S^a_{\mathbb{Q}}(P)(X) = a^{-1} P(a X)$ on $\mathbb{Q}[X]$. -/
noncomputable def sOpRat (a : ℚ) (P : ℚ[X]) : ℚ[X] :=
  Polynomial.C a⁻¹ * P.comp (Polynomial.C a * Polynomial.X)

/-- Definitional unfolding of `Papers.arxiv_2012_10332.sOpRat`. -/
theorem sOpRat_def (a : ℚ) (P : ℚ[X]) :
    sOpRat a P = Polynomial.C a⁻¹ * P.comp (Polynomial.C a * Polynomial.X) := by
  rw [sOpRat]

/-- Evaluation of `sOpRat a P` at $x \in \mathbb{Q}$. -/
@[simp, grind =]
theorem sOpRat_eval (a : ℚ) (P : ℚ[X]) (x : ℚ) :
    (sOpRat a P).eval x = a⁻¹ * P.eval (a * x) := by
  simp [sOpRat_def]

/-- Rational $S^{a^{-1}}$-operator $S^{a^{-1}}_{\mathbb{Q}}(P)(X) = a P(a^{-1} X)$ on
$\mathbb{Q}[X]$. -/
noncomputable def sInvOpRat (a : ℚ) (P : ℚ[X]) : ℚ[X] :=
  Polynomial.C a * P.comp (Polynomial.C a⁻¹ * Polynomial.X)

/-- Definitional unfolding of `Papers.arxiv_2012_10332.sInvOpRat`. -/
theorem sInvOpRat_def (a : ℚ) (P : ℚ[X]) :
    sInvOpRat a P = Polynomial.C a * P.comp (Polynomial.C a⁻¹ * Polynomial.X) := by
  rw [sInvOpRat]

/-- Evaluation of `sInvOpRat a P` at $x \in \mathbb{Q}$. -/
@[simp, grind =]
theorem sInvOpRat_eval (a : ℚ) (P : ℚ[X]) (x : ℚ) :
    (sInvOpRat a P).eval x = a * P.eval (a⁻¹ * x) := by
  simp [sInvOpRat_def]

/-- For nonzero $a \in \mathbb{Q}$, `sOpRat a` and `sInvOpRat a` are mutual inverses on
$\mathbb{Q}[X]$. -/
theorem sOpRat_sInvOpRat {a : ℚ} (ha : a ≠ 0) (P : ℚ[X]) :
    sOpRat a (sInvOpRat a P) = P := by
  rw [sOpRat_def, sInvOpRat_def, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
    ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ ha, Polynomial.C_1, one_mul,
    ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ ha, Polynomial.C_1, one_mul,
    Polynomial.comp_X]

/-- For nonzero $a \in \mathbb{Q}$, `sInvOpRat a` is a left inverse to `sOpRat a` on
$\mathbb{Q}[X]$. -/
theorem sInvOpRat_sOpRat {a : ℚ} (ha : a ≠ 0) (P : ℚ[X]) :
    sInvOpRat a (sOpRat a P) = P := by
  rw [sInvOpRat_def, sOpRat_def, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
    ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ ha, Polynomial.C_1, one_mul,
    ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ ha, Polynomial.C_1, one_mul,
    Polynomial.comp_X]

end Operators

section ResidueTransport

private lemma nat_eq_of_lt_of_int_modEq {x y m : ℕ} (hx : x < m) (hy : y < m)
    (h : (x : ℤ) ≡ (y : ℤ) [ZMOD (m : ℤ)]) : x = y := by
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp h
  have hx_lt : (x : ℤ) < (m : ℤ) := by exact_mod_cast hx
  have hy_lt : (y : ℤ) < (m : ℤ) := by exact_mod_cast hy
  have hq0 : q = 0 := by nlinarith
  have heq : (x : ℤ) = (y : ℤ) := by nlinarith
  exact_mod_cast heq

private lemma eq_or_eq_add_pow_of_lt_of_modEq {x y i : ℕ} (hx : x < 2 ^ (i + 1)) (hy : y < 2 ^ i)
    (h : (x : ℤ) ≡ (y : ℤ) [ZMOD (2 : ℤ) ^ i]) : x = y ∨ x = y + 2 ^ i := by
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp h
  have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ i := by positivity
  have hx_lt : (x : ℤ) < 2 * (2 : ℤ) ^ i := by
    have hlt : (x : ℤ) < (2 : ℤ) ^ (i + 1) := by exact_mod_cast hx
    rwa [pow_succ'] at hlt
  have hy_lt : (y : ℤ) < (2 : ℤ) ^ i := by exact_mod_cast hy
  have hq_cases : q = 0 ∨ q = -1 := by
    have hlt1 : q < 1 := by nlinarith
    have hgt2 : -2 < q := by nlinarith
    omega
  rcases hq_cases with rfl | rfl
  · left
    have heq : (x : ℤ) = (y : ℤ) := by linarith
    exact_mod_cast heq
  · right
    have heq : (x : ℤ) = (y : ℤ) + (2 : ℤ) ^ i := by linarith
    exact_mod_cast heq

/-- Every odd integer $a$ admits a multiplicative inverse modulo $2^k$ for every $k \in \mathbb{N}$.
-/
theorem exists_odd_mul_inv_mod_two_pow {a : ℤ} (ha : Odd a) (k : ℕ) :
    ∃ aInv : ℤ, a * aInv ≡ 1 [ZMOD (2 : ℤ) ^ k] := by
  have hcop : IsCoprime ((2 : ℤ) ^ k) a := by
    obtain ⟨t, rfl⟩ := ha
    have h2 : IsCoprime (2 : ℤ) (2 * t + 1) := ⟨-t, 1, by ring⟩
    exact h2.pow_left
  obtain ⟨u, v, huv⟩ := hcop
  refine ⟨v, Int.modEq_iff_dvd.mpr ⟨u, ?_⟩⟩
  linarith

/-- Canonical residue representative in $\{0, \dots, 2^i - 1\}$ of $r + s \pmod{2^i}$. -/
def shiftRes (i : ℕ) (s : ℤ) (r : ℕ) : ℕ :=
  (((r : ℤ) + s) % (2 : ℤ) ^ i).toNat

/-- Definitional unfolding of `Papers.arxiv_2012_10332.shiftRes`. -/
theorem shiftRes_def (i : ℕ) (s : ℤ) (r : ℕ) :
    shiftRes i s r = (((r : ℤ) + s) % (2 : ℤ) ^ i).toNat := by
  rw [shiftRes]

/-- `shiftRes i s r` is strictly less than $2^i$. -/
theorem shiftRes_lt (i : ℕ) (s : ℤ) (r : ℕ) : shiftRes i s r < 2 ^ i := by
  have hpos : (0 : ℤ) < (2 : ℤ) ^ i := by positivity
  have hlt : ((r : ℤ) + s) % (2 : ℤ) ^ i < (2 : ℤ) ^ i := Int.emod_lt_of_pos _ hpos
  have hnonneg : 0 ≤ ((r : ℤ) + s) % (2 : ℤ) ^ i := Int.emod_nonneg _ hpos.ne'
  rw [shiftRes_def]
  have hcast : ((((r : ℤ) + s) % (2 : ℤ) ^ i).toNat : ℤ) = ((r : ℤ) + s) % (2 : ℤ) ^ i :=
    Int.toNat_of_nonneg hnonneg
  exact_mod_cast hcast.trans_lt hlt

/-- `shiftRes i s r` is congruent to $r + s$ modulo $2^i$. -/
theorem shiftRes_modEq (i : ℕ) (s : ℤ) (r : ℕ) :
    (shiftRes i s r : ℤ) ≡ (r : ℤ) + s [ZMOD (2 : ℤ) ^ i] := by
  have hpos : (0 : ℤ) < (2 : ℤ) ^ i := by positivity
  have hnonneg : 0 ≤ ((r : ℤ) + s) % (2 : ℤ) ^ i := Int.emod_nonneg _ hpos.ne'
  rw [shiftRes_def, Int.toNat_of_nonneg hnonneg]
  exact Int.mod_modEq _ _

/-- `shiftRes i (-s)` inverts `shiftRes i s` on residues $r < 2^i$. -/
theorem shiftRes_neg_shiftRes (i : ℕ) (s : ℤ) {r : ℕ} (hr : r < 2 ^ i) :
    shiftRes i (-s) (shiftRes i s r) = r := by
  refine nat_eq_of_lt_of_int_modEq (shiftRes_lt i (-s) _) hr ?_
  calc
    (shiftRes i (-s) (shiftRes i s r) : ℤ) ≡ (shiftRes i s r : ℤ) + (-s) [ZMOD (2 : ℤ) ^ i] :=
      shiftRes_modEq i (-s) _
    _ ≡ ((r : ℤ) + s) + (-s) [ZMOD (2 : ℤ) ^ i] := (shiftRes_modEq i s r).add_right (-s)
    _ = (r : ℤ) := by ring

/-- Parent–child compatibility of `shiftRes` between levels $i$ and $i + 1$. -/
theorem shiftRes_succ (i : ℕ) (s : ℤ) (r : ℕ) :
    shiftRes (i + 1) s r = shiftRes i s r ∨ shiftRes (i + 1) s r = shiftRes i s r + 2 ^ i := by
  refine eq_or_eq_add_pow_of_lt_of_modEq (shiftRes_lt (i + 1) s r) (shiftRes_lt i s r) ?_
  have h1 : (shiftRes (i + 1) s r : ℤ) ≡ (r : ℤ) + s [ZMOD (2 : ℤ) ^ i] :=
    Int.ModEq.of_dvd (pow_dvd_pow (2 : ℤ) (Nat.le_succ i)) (shiftRes_modEq (i + 1) s r)
  exact h1.trans (shiftRes_modEq i s r).symm

/-- Canonical residue representative in $\{0, \dots, 2^i - 1\}$ of $a^{-1} r \pmod{2^i}$. -/
def mulRes (i : ℕ) (aInv : ℤ) (r : ℕ) : ℕ :=
  ((aInv * (r : ℤ)) % (2 : ℤ) ^ i).toNat

/-- Definitional unfolding of `Papers.arxiv_2012_10332.mulRes`. -/
theorem mulRes_def (i : ℕ) (aInv : ℤ) (r : ℕ) :
    mulRes i aInv r = ((aInv * (r : ℤ)) % (2 : ℤ) ^ i).toNat := by
  rw [mulRes]

/-- `mulRes i aInv r` is strictly less than $2^i$. -/
theorem mulRes_lt (i : ℕ) (aInv : ℤ) (r : ℕ) : mulRes i aInv r < 2 ^ i := by
  have hpos : (0 : ℤ) < (2 : ℤ) ^ i := by positivity
  have hlt : (aInv * (r : ℤ)) % (2 : ℤ) ^ i < (2 : ℤ) ^ i := Int.emod_lt_of_pos _ hpos
  have hnonneg : 0 ≤ (aInv * (r : ℤ)) % (2 : ℤ) ^ i := Int.emod_nonneg _ hpos.ne'
  rw [mulRes_def]
  have hcast : (((aInv * (r : ℤ)) % (2 : ℤ) ^ i).toNat : ℤ) = (aInv * (r : ℤ)) % (2 : ℤ) ^ i :=
    Int.toNat_of_nonneg hnonneg
  exact_mod_cast hcast.trans_lt hlt

/-- `mulRes i aInv r` is congruent to $a^{-1} r$ modulo $2^i$. -/
theorem mulRes_modEq (i : ℕ) (aInv : ℤ) (r : ℕ) :
    (mulRes i aInv r : ℤ) ≡ aInv * (r : ℤ) [ZMOD (2 : ℤ) ^ i] := by
  have hpos : (0 : ℤ) < (2 : ℤ) ^ i := by positivity
  have hnonneg : 0 ≤ (aInv * (r : ℤ)) % (2 : ℤ) ^ i := Int.emod_nonneg _ hpos.ne'
  rw [mulRes_def, Int.toNat_of_nonneg hnonneg]
  exact Int.mod_modEq _ _

/-- `mulRes i a` inverts `mulRes i aInv` on residues $r < 2^i$ whenever
$a \cdot a^{-1} \equiv 1 \pmod{2^i}$. -/
theorem mulRes_inv_mulRes {a aInv : ℤ} {i r : ℕ}
    (haInv : a * aInv ≡ 1 [ZMOD (2 : ℤ) ^ i]) (hr : r < 2 ^ i) :
    mulRes i a (mulRes i aInv r) = r := by
  refine nat_eq_of_lt_of_int_modEq (mulRes_lt i a _) hr ?_
  calc
    (mulRes i a (mulRes i aInv r) : ℤ) ≡ a * (mulRes i aInv r : ℤ) [ZMOD (2 : ℤ) ^ i] :=
      mulRes_modEq i a _
    _ ≡ a * (aInv * (r : ℤ)) [ZMOD (2 : ℤ) ^ i] := (mulRes_modEq i aInv r).mul_left a
    _ = (a * aInv) * (r : ℤ) := by ring
    _ ≡ 1 * (r : ℤ) [ZMOD (2 : ℤ) ^ i] := haInv.mul_right (r : ℤ)
    _ = (r : ℤ) := one_mul _

/-- Parent–child compatibility of `mulRes` between levels $i$ and $i + 1$. -/
theorem mulRes_succ (i : ℕ) (aInv : ℤ) (r : ℕ) :
    mulRes (i + 1) aInv r = mulRes i aInv r ∨
      mulRes (i + 1) aInv r = mulRes i aInv r + 2 ^ i := by
  refine eq_or_eq_add_pow_of_lt_of_modEq (mulRes_lt (i + 1) aInv r) (mulRes_lt i aInv r) ?_
  have h1 : (mulRes (i + 1) aInv r : ℤ) ≡ aInv * (r : ℤ) [ZMOD (2 : ℤ) ^ i] :=
    Int.ModEq.of_dvd (pow_dvd_pow (2 : ℤ) (Nat.le_succ i)) (mulRes_modEq (i + 1) aInv r)
  exact h1.trans (mulRes_modEq i aInv r).symm

/-- If $a \neq 0$ and $\nu_2(f(2^i q + r)) = v$ for all $q \in \mathbb{N}$, then $\nu_2(f(m)) = v$
for every integer $m \in \mathbb{Z}$ (positive or negative) satisfying $m \equiv r \pmod{2^i}$. -/
theorem enatVal_quadEval_eq_of_modEq {a b c m : ℤ} {i r : ℕ} {v : ℕ∞}
    (ha : a ≠ 0) (hv : ∀ q : ℕ, quadValSeq a b c (2 ^ i * q + r) = v)
    (hm : m ≡ (r : ℤ) [ZMOD (2 : ℤ) ^ i]) :
    PadicInt.enatVal ((quadEval a b c m : ℤ) : ℤ_[2]) = v := by
  have hv_ne : v ≠ ⊤ := isTerminalNode_val_ne_top ha hv
  set k := v.toNat
  have hv_eq : v = (k : ℕ∞) := (ENat.natCast_toNat hv_ne).symm
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hm
  have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ (k + 1) := by positivity
  let q : ℕ := ((-t) % (2 : ℤ) ^ (k + 1)).toNat
  have hq_nonneg : 0 ≤ (-t) % (2 : ℤ) ^ (k + 1) := Int.emod_nonneg (-t) hpow_pos.ne'
  have hq_cast : (q : ℤ) = (-t) % (2 : ℤ) ^ (k + 1) := Int.toNat_of_nonneg hq_nonneg
  have hqt_dvd : (2 : ℤ) ^ (k + 1) ∣ (q : ℤ) + t := by
    refine ⟨-((-t) / (2 : ℤ) ^ (k + 1)), ?_⟩
    have hdiv := Int.mul_ediv_add_emod (-t) ((2 : ℤ) ^ (k + 1))
    linarith
  set n : ℕ := 2 ^ i * q + r
  have hnm_dvd : (2 : ℤ) ^ (k + 1) ∣ (n : ℤ) - m := by
    have hdiff : (n : ℤ) - m = (2 : ℤ) ^ i * ((q : ℤ) + t) := by
      have hn_cast : (n : ℤ) = (2 : ℤ) ^ i * (q : ℤ) + (r : ℤ) := by
        simp only [n]
        push_cast
        ring
      calc
        (n : ℤ) - m = (2 : ℤ) ^ i * (q : ℤ) + ((r : ℤ) - m) := by linarith
        _ = (2 : ℤ) ^ i * ((q : ℤ) + t) := by rw [ht]; ring
    rw [hdiff]
    exact dvd_mul_of_dvd_right hqt_dvd _
  have heval_diff : quadEval a b c (n : ℤ) - quadEval a b c m =
      ((n : ℤ) - m) * (a * ((n : ℤ) + m) + b) := by
    rw [quadEval_apply, quadEval_apply]
    ring
  have heval_dvd : (2 : ℤ) ^ (k + 1) ∣ quadEval a b c (n : ℤ) - quadEval a b c m := by
    rw [heval_diff]
    exact dvd_mul_of_dvd_left hnm_dvd _
  have hdiff_ge : ((k + 1 : ℕ) : ℕ∞) ≤
      PadicInt.enatVal ((quadEval a b c m - quadEval a b c (n : ℤ) : ℤ) : ℤ_[2]) := by
    rw [PadicInt.le_enatVal_iff_pow_dvd]
    exact (PadicInt.pow_p_dvd_int_iff (p := 2) (k + 1) _).mpr (by simpa using dvd_neg.mpr heval_dvd)
  have hn_val : PadicInt.enatVal ((quadEval a b c (n : ℤ) : ℤ) : ℤ_[2]) = (k : ℕ∞) := by
    rw [← quadValSeq_eq_enatVal_eval, hv q, hv_eq]
  have hlt : PadicInt.enatVal ((quadEval a b c (n : ℤ) : ℤ) : ℤ_[2]) <
      PadicInt.enatVal ((quadEval a b c m - quadEval a b c (n : ℤ) : ℤ) : ℤ_[2]) := by
    rw [hn_val]
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) hdiff_ge
  have hsum : ((quadEval a b c m : ℤ) : ℤ_[2]) =
      ((quadEval a b c (n : ℤ) : ℤ) : ℤ_[2]) +
        ((quadEval a b c m - quadEval a b c (n : ℤ) : ℤ) : ℤ_[2]) := by
    push_cast
    ring
  rw [hsum, PadicInt.enatVal_add_eq_min_of_ne hlt.ne, min_eq_left hlt.le, hn_val, ← hv_eq]

private lemma quadEval_translate (a b c s m : ℤ) :
    quadEval a (b - 2 * a * s) (c + a * s ^ 2 - b * s) m = quadEval a b c (m - s) := by
  rw [quadEval_apply, quadEval_apply]
  ring

private lemma isTerminalNode_translate_imp {a b c s : ℤ} (ha : a ≠ 0) (i r : ℕ)
    (ht : isTerminalNode a b c i r) :
    isTerminalNode a (b - 2 * a * s) (c + a * s ^ 2 - b * s) i (shiftRes i s r) := by
  obtain ⟨v, hv⟩ := (isTerminalNode_iff a b c i r).mp ht
  refine (isTerminalNode_iff _ _ _ i (shiftRes i s r)).mpr ⟨v, fun q ↦ ?_⟩
  rw [quadValSeq_eq_enatVal_eval, quadEval_translate]
  refine enatVal_quadEval_eq_of_modEq ha hv ?_
  have hmod : (shiftRes i s r : ℤ) ≡ (r : ℤ) + s [ZMOD (2 : ℤ) ^ i] := shiftRes_modEq i s r
  obtain ⟨t, ht'⟩ := Int.modEq_iff_dvd.mp hmod
  refine Int.modEq_iff_dvd.mpr ⟨t - (q : ℤ), ?_⟩
  push_cast
  calc
    (r : ℤ) - ((2 : ℤ) ^ i * (q : ℤ) + (shiftRes i s r : ℤ) - s) =
        ((r : ℤ) + s - (shiftRes i s r : ℤ)) - (2 : ℤ) ^ i * (q : ℤ) := by ring
    _ = (2 : ℤ) ^ i * (t - (q : ℤ)) := by rw [ht']; ring

/-- For $a \neq 0$, node $(i, r)$ is terminal for $f(n) = a n^2 + b n + c$ if and only if
node $(i, (r + s) \bmod 2^i)$ is terminal for $\tau^s(f)$. -/
theorem isTerminalNode_translate_iff {a b c s : ℤ} (ha : a ≠ 0) (i r : ℕ) :
    isTerminalNode a b c i r ↔
      isTerminalNode a (b - 2 * a * s) (c + a * s ^ 2 - b * s) i (shiftRes i s r) := by
  constructor
  · exact isTerminalNode_translate_imp ha i r
  · intro ht
    have hback := isTerminalNode_translate_imp (s := -s) ha i (shiftRes i s r) ht
    have hcoeff1 : (b - 2 * a * s) - 2 * a * (-s) = b := by ring
    have hcoeff2 : (c + a * s ^ 2 - b * s) + a * (-s) ^ 2 - (b - 2 * a * s) * (-s) = c := by ring
    rw [hcoeff1, hcoeff2] at hback
    obtain ⟨v, hv⟩ := (isTerminalNode_iff a b c i _).mp hback
    refine (isTerminalNode_iff a b c i r).mpr ⟨v, fun q ↦ ?_⟩
    rw [quadValSeq_eq_enatVal_eval]
    refine enatVal_quadEval_eq_of_modEq ha hv ?_
    have hmod : (shiftRes i (-s) (shiftRes i s r) : ℤ) ≡ (r : ℤ) [ZMOD (2 : ℤ) ^ i] := by
      calc
        (shiftRes i (-s) (shiftRes i s r) : ℤ)
            ≡ (shiftRes i s r : ℤ) + (-s) [ZMOD (2 : ℤ) ^ i] := shiftRes_modEq i (-s) _
        _ ≡ ((r : ℤ) + s) + (-s) [ZMOD (2 : ℤ) ^ i] := (shiftRes_modEq i s r).add_right (-s)
        _ = (r : ℤ) := by ring
    obtain ⟨t, ht'⟩ := Int.modEq_iff_dvd.mp hmod
    refine Int.modEq_iff_dvd.mpr ⟨-t - (q : ℤ), ?_⟩
    push_cast
    calc
      (shiftRes i (-s) (shiftRes i s r) : ℤ) - ((2 : ℤ) ^ i * (q : ℤ) + (r : ℤ)) =
          -((r : ℤ) - (shiftRes i (-s) (shiftRes i s r) : ℤ)) - (2 : ℤ) ^ i * (q : ℤ) := by ring
      _ = (2 : ℤ) ^ i * (-t - (q : ℤ)) := by rw [ht']; ring

/-- For $a \neq 0$ and $r < 2^i$, $r$ lies in `valTreeNodes` of $f$ if and only if
`shiftRes i s r` lies in `valTreeNodes` of $\tau^s(f)$. -/
theorem mem_valTreeNodes_translate_iff {a b c s : ℤ} (ha : a ≠ 0) {i r : ℕ} (hr : r < 2 ^ i) :
    r ∈ valTreeNodes a b c i ↔
      shiftRes i s r ∈ valTreeNodes a (b - 2 * a * s) (c + a * s ^ 2 - b * s) i := by
  induction i generalizing r with
  | zero =>
    have hr0 : r = 0 := by
      rw [pow_zero] at hr
      omega
    subst hr0
    have hs0 : shiftRes 0 s 0 = 0 := by
      have hlt := shiftRes_lt 0 s 0
      rw [pow_zero] at hlt
      omega
    rw [hs0, valTreeNodes_zero, valTreeNodes_zero]
  | succ i ih =>
    rw [valTreeNodes_succ, valTreeNodes_succ]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨r₀, hr₀, hnt, hchoice⟩
      have hr₀_lt : r₀ < 2 ^ i := lt_two_pow_of_mem_valTreeNodes hr₀
      have hshift_eq : shiftRes i s r = shiftRes i s r₀ := by
        refine nat_eq_of_lt_of_int_modEq (shiftRes_lt i s r) (shiftRes_lt i s r₀) ?_
        have hrr₀ : (r : ℤ) ≡ (r₀ : ℤ) [ZMOD (2 : ℤ) ^ i] := by
          rcases hchoice with rfl | rfl
          · rfl
          · exact Int.modEq_iff_dvd.mpr ⟨-1, by push_cast; ring⟩
        exact (shiftRes_modEq i s r).trans ((hrr₀.add_right s).trans (shiftRes_modEq i s r₀).symm)
      refine ⟨shiftRes i s r₀, (ih hr₀_lt).mp hr₀, ?_, ?_⟩
      · intro ht'
        exact hnt ((isTerminalNode_translate_iff ha i r₀).mpr ht')
      · rw [← hshift_eq]
        exact shiftRes_succ i s r
    · rintro ⟨r₀', hr₀', hnt', hchoice⟩
      have hr₀'_lt : r₀' < 2 ^ i := lt_two_pow_of_mem_valTreeNodes hr₀'
      let r₀ : ℕ := shiftRes i (-s) r₀'
      have hr₀_lt : r₀ < 2 ^ i := shiftRes_lt i (-s) r₀'
      have hshift_r₀ : shiftRes i s r₀ = r₀' := by
        dsimp [r₀]
        have hmod : (shiftRes i s (shiftRes i (-s) r₀') : ℤ) ≡ (r₀' : ℤ) [ZMOD (2 : ℤ) ^ i] := by
          calc
            (shiftRes i s (shiftRes i (-s) r₀') : ℤ)
                ≡ (shiftRes i (-s) r₀' : ℤ) + s [ZMOD (2 : ℤ) ^ i] := shiftRes_modEq i s _
            _ ≡ ((r₀' : ℤ) + (-s)) + s [ZMOD (2 : ℤ) ^ i] :=
              (shiftRes_modEq i (-s) r₀').add_right s
            _ = (r₀' : ℤ) := by ring
        exact nat_eq_of_lt_of_int_modEq (shiftRes_lt i s _) hr₀'_lt hmod
      refine ⟨r₀, (ih hr₀_lt).mpr (by rwa [hshift_r₀]), ?_, ?_⟩
      · intro ht
        apply hnt'
        rw [← hshift_r₀]
        exact (isTerminalNode_translate_iff ha i r₀).mp ht
      · refine eq_or_eq_add_pow_of_lt_of_modEq hr hr₀_lt ?_
        have h1 : (shiftRes (i + 1) s r : ℤ) ≡ (r : ℤ) + s [ZMOD (2 : ℤ) ^ i] :=
          Int.ModEq.of_dvd (pow_dvd_pow (2 : ℤ) (Nat.le_succ i)) (shiftRes_modEq (i + 1) s r)
        have h2 : (shiftRes (i + 1) s r : ℤ) ≡ (r₀' : ℤ) [ZMOD (2 : ℤ) ^ i] := by
          rcases hchoice with h | h
          · rw [h]
          · rw [h]
            exact Int.modEq_iff_dvd.mpr ⟨-1, by push_cast; ring⟩
        have h3 : (r₀ : ℤ) ≡ (r₀' : ℤ) - s [ZMOD (2 : ℤ) ^ i] := by
          simpa [sub_eq_add_neg] using shiftRes_modEq i (-s) r₀'
        obtain ⟨t1, ht1⟩ := Int.modEq_iff_dvd.mp h1
        obtain ⟨t2, ht2⟩ := Int.modEq_iff_dvd.mp h2
        obtain ⟨t3, ht3⟩ := Int.modEq_iff_dvd.mp h3
        refine Int.modEq_iff_dvd.mpr ⟨-t1 + t2 - t3, ?_⟩
        linarith

/-- For $a \neq 0$, $\tau^s$ preserves the finite-tree level count `IsFiniteValTree`. -/
theorem isFiniteValTree_translate_iff {a b c s : ℤ} (ha : a ≠ 0) (ℓ : ℕ) :
    IsFiniteValTree a b c ℓ ↔
      IsFiniteValTree a (b - 2 * a * s) (c + a * s ^ 2 - b * s) ℓ := by
  have hlevel : ∀ k : ℕ, (∀ r < 2 ^ k, isTerminalNode a b c k r) ↔
      (∀ r' < 2 ^ k, isTerminalNode a (b - 2 * a * s) (c + a * s ^ 2 - b * s) k r') := by
    intro k
    constructor
    · intro hall r' hr'
      have hback :=
        (isTerminalNode_translate_iff ha k (shiftRes k (-s) r') (s := s)).mp
          (hall (shiftRes k (-s) r') (shiftRes_lt k (-s) r'))
      have hinv : shiftRes k s (shiftRes k (-s) r') = r' := by
        simpa [neg_neg] using shiftRes_neg_shiftRes k (-s) hr'
      rwa [hinv] at hback
    · intro hall r hr
      exact (isTerminalNode_translate_iff ha k r).mpr (hall (shiftRes k s r) (shiftRes_lt k s r))
  rw [isFiniteValTree_iff, isFiniteValTree_iff]
  simp only [hlevel]

/-- Terminal-level translation transport: under Case 3(c) with $\ell \ge 1$, for every level
$i \ge \ell$ and all $r, q \in \mathbb{N}$,
$\nu_2(f(2^i q + r)) = \nu_2(\tau^s(f)(2^i q + ((r + s) \bmod 2^i)))$. -/
theorem finPropStruc1 {a b c Δ m s : ℤ} {ℓ i r q : ℕ}
    (ha : Odd a) (hb : Even b) (hℓ : 1 ≤ ℓ) (hi : ℓ ≤ i)
    (hdisc : b ^ 2 - 4 * a * c = 4 ^ ℓ * Δ)
    (hm : m ∈ ({2, 3, 5, 6, 7} : Set ℤ)) (hΔ : Δ ≡ m [ZMOD 8]) :
    quadValSeq a b c (2 ^ i * q + r) =
      quadValSeq a (b - 2 * a * s) (c + a * s ^ 2 - b * s)
        (2 ^ i * q + shiftRes i s r) := by
  have ha_ne : a ≠ 0 := by
    rintro rfl
    exact Int.not_odd_zero ha
  have hfin : IsFiniteValTree a b c ℓ := finThm_isFiniteValTree ha hb hℓ hdisc hm hΔ
  obtain ⟨_, hterm, _⟩ := (isFiniteValTree_iff a b c ℓ).mp hfin
  set n : ℕ := 2 ^ i * q + r
  set r₀ : ℕ := n % 2 ^ ℓ
  have hr₀_lt : r₀ < 2 ^ ℓ := Nat.mod_lt n (pow_pos (by decide) ℓ)
  obtain ⟨v, hv⟩ := (isTerminalNode_iff a b c ℓ r₀).mp (hterm r₀ hr₀_lt)
  have hn_val : quadValSeq a b c n = v := by
    have hdecomp : 2 ^ ℓ * (n / 2 ^ ℓ) + r₀ = n := Nat.div_add_mod n (2 ^ ℓ)
    rw [← hdecomp, hv (n / 2 ^ ℓ)]
  rw [hn_val, quadValSeq_eq_enatVal_eval, quadEval_translate]
  refine (enatVal_quadEval_eq_of_modEq ha_ne hv ?_).symm
  have hdvd : (2 : ℤ) ^ ℓ ∣ (2 : ℤ) ^ i := pow_dvd_pow (2 : ℤ) hi
  have hmod1 : (shiftRes i s r : ℤ) ≡ (r : ℤ) + s [ZMOD (2 : ℤ) ^ ℓ] :=
    Int.ModEq.of_dvd hdvd (shiftRes_modEq i s r)
  have hmod2 : (r₀ : ℤ) ≡ (n : ℤ) [ZMOD (2 : ℤ) ^ ℓ] := by
    have hdiv : 2 ^ ℓ * (n / 2 ^ ℓ) + r₀ = n := Nat.div_add_mod n (2 ^ ℓ)
    refine Int.modEq_iff_dvd.mpr ⟨((n / 2 ^ ℓ : ℕ) : ℤ), ?_⟩
    have hcast : (2 : ℤ) ^ ℓ * ((n / 2 ^ ℓ : ℕ) : ℤ) + (r₀ : ℤ) = (n : ℤ) := by
      exact_mod_cast hdiv
    linarith
  obtain ⟨t1, ht1⟩ := Int.modEq_iff_dvd.mp hmod1
  obtain ⟨t2, ht2⟩ := Int.modEq_iff_dvd.mp hmod2
  refine Int.modEq_iff_dvd.mpr ⟨t1 - t2, ?_⟩
  have hn_cast : (n : ℤ) = (2 : ℤ) ^ i * (q : ℤ) + (r : ℤ) := by
    simp only [n]
    push_cast
    ring
  push_cast
  linear_combination ht1 - ht2 + hn_cast

/-- Counterexample witnessing why `i ≥ ℓ` is required for the pointwise-in-$q$ formula in
Proposition `\ref{FinPropStruc1}`: for $f(n) = n^2 - 20$ ($\ell = 2, \Delta = 5, m = 5$) and
$s = -1$, at level $i = 1 < \ell$ with $r = 0, q = 0$,
$\nu_2(f(0)) = 2 \neq 4 = \nu_2(\tau^{-1}f(1))$. -/
theorem erratum_finPropStruc1_counterexample :
    quadValSeq 1 0 (-20) (2 ^ 1 * 0 + 0) = 2 ∧
      quadValSeq 1 (0 - 2 * 1 * (-1)) (-20 + 1 * (-1) ^ 2 - 0 * (-1))
        (2 ^ 1 * 0 + shiftRes 1 (-1) 0) = 4 := by
  have hs : shiftRes 1 (-1) 0 = 1 := by decide
  rw [hs]
  constructor
  · rw [quadValSeq_eq_enatVal_eval, quadEval_apply]
    have heq : (1 : ℤ) * ((2 ^ 1 * 0 + 0 : ℕ) : ℤ) ^ 2 + 0 * ((2 ^ 1 * 0 + 0 : ℕ) : ℤ) + (-20) =
        2 ^ 2 * (-5) := by norm_num
    rw [heq, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, PadicInt.enatVal_mul,
      PadicInt.enatVal_pow]
    have hp2 : PadicInt.enatVal (2 : ℤ_[2]) = 1 := by
      simpa only [Nat.cast_ofNat] using PadicInt.enatVal_p (p := 2)
    have hodd : PadicInt.enatVal ((-5 : ℤ) : ℤ_[2]) = 0 := by
      simpa only [mul_one, Int.cast_one, PadicInt.enatVal_one] using
        enatVal_odd_mul ⟨-3, by norm_num⟩ (z := 1)
    rw [hp2, hodd]
    norm_num
  · rw [quadValSeq_eq_enatVal_eval, quadEval_apply]
    have heq : (1 : ℤ) * ((2 ^ 1 * 0 + 1 : ℕ) : ℤ) ^ 2 +
        (0 - 2 * 1 * (-1)) * ((2 ^ 1 * 0 + 1 : ℕ) : ℤ) +
        (-20 + 1 * (-1) ^ 2 - 0 * (-1)) = 2 ^ 4 * (-1) := by norm_num
    rw [heq, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, PadicInt.enatVal_mul,
      PadicInt.enatVal_pow]
    have hp2 : PadicInt.enatVal (2 : ℤ_[2]) = 1 := by
      simpa only [Nat.cast_ofNat] using PadicInt.enatVal_p (p := 2)
    have hodd : PadicInt.enatVal ((-1 : ℤ) : ℤ_[2]) = 0 := by
      simpa only [mul_one, Int.cast_one, PadicInt.enatVal_one] using
        enatVal_odd_mul ⟨-1, by norm_num⟩ (z := 1)
    rw [hp2, hodd]
    norm_num

private lemma quadEval_sOp_mul (a b c m : ℤ) :
    quadEval 1 b (a * c) (a * m) = a * quadEval a b c m := by
  rw [quadEval_apply, quadEval_apply]
  ring

private lemma isTerminalNode_sOp_imp {a b c aInv : ℤ} (ha : Odd a) {i r : ℕ}
    (haInv : a * aInv ≡ 1 [ZMOD (2 : ℤ) ^ i])
    (ht : isTerminalNode 1 b (a * c) i r) :
    isTerminalNode a b c i (mulRes i aInv r) := by
  obtain ⟨v, hv⟩ := (isTerminalNode_iff 1 b (a * c) i r).mp ht
  refine (isTerminalNode_iff a b c i (mulRes i aInv r)).mpr ⟨v, fun q ↦ ?_⟩
  rw [quadValSeq_eq_enatVal_eval, ← enatVal_odd_mul ha, ← quadEval_sOp_mul]
  refine enatVal_quadEval_eq_of_modEq one_ne_zero hv ?_
  have hmod1 : (mulRes i aInv r : ℤ) ≡ aInv * (r : ℤ) [ZMOD (2 : ℤ) ^ i] := mulRes_modEq i aInv r
  have hmod2 : a * (mulRes i aInv r : ℤ) ≡ (r : ℤ) [ZMOD (2 : ℤ) ^ i] := by
    calc
      a * (mulRes i aInv r : ℤ) ≡ a * (aInv * (r : ℤ)) [ZMOD (2 : ℤ) ^ i] := hmod1.mul_left a
      _ = (a * aInv) * (r : ℤ) := by ring
      _ ≡ 1 * (r : ℤ) [ZMOD (2 : ℤ) ^ i] := haInv.mul_right (r : ℤ)
      _ = (r : ℤ) := one_mul _
  obtain ⟨t, ht'⟩ := Int.modEq_iff_dvd.mp hmod2
  refine Int.modEq_iff_dvd.mpr ⟨t - a * (q : ℤ), ?_⟩
  push_cast
  linear_combination ht'

/-- For odd $a$ and $a \cdot a^{-1} \equiv 1 \pmod{2^i}$, node $(i, r)$ is terminal for
$f(n) = n^2 + b n + a c$ if and only if node $(i, (a^{-1} r) \bmod 2^i)$ is terminal for
$S^a(f)(n) = a n^2 + b n + c$. -/
theorem isTerminalNode_sOp_iff {a b c aInv : ℤ} (ha : Odd a) {i : ℕ}
    (haInv : a * aInv ≡ 1 [ZMOD (2 : ℤ) ^ i]) (r : ℕ) :
    isTerminalNode 1 b (a * c) i r ↔ isTerminalNode a b c i (mulRes i aInv r) := by
  constructor
  · exact isTerminalNode_sOp_imp ha haInv
  · intro ht
    obtain ⟨v, hv⟩ := (isTerminalNode_iff a b c i (mulRes i aInv r)).mp ht
    have ha_ne : a ≠ 0 := by
      rintro rfl
      exact Int.not_odd_zero ha
    have hv_ne : v ≠ ⊤ := isTerminalNode_val_ne_top ha_ne hv
    set k := v.toNat
    have hv_eq : v = (k : ℕ∞) := (ENat.natCast_toNat hv_ne).symm
    obtain ⟨u, hu⟩ := exists_odd_mul_inv_mod_two_pow ha (i + k + 1)
    refine (isTerminalNode_iff 1 b (a * c) i r).mpr ⟨v, fun q ↦ ?_⟩
    rw [quadValSeq_eq_enatVal_eval]
    set n : ℕ := 2 ^ i * q + r
    have hu_mod_i : a * u ≡ 1 [ZMOD (2 : ℤ) ^ i] :=
      Int.ModEq.of_dvd (pow_dvd_pow (2 : ℤ) (by omega)) hu
    have hmod_inv : u * (n : ℤ) ≡ (mulRes i aInv r : ℤ) [ZMOD (2 : ℤ) ^ i] := by
      have h1 : (mulRes i aInv r : ℤ) ≡ aInv * (r : ℤ) [ZMOD (2 : ℤ) ^ i] := mulRes_modEq i aInv r
      have h2 : aInv ≡ u [ZMOD (2 : ℤ) ^ i] := by
        calc
          aInv = aInv * 1 := (mul_one aInv).symm
          _ ≡ aInv * (a * u) [ZMOD (2 : ℤ) ^ i] := hu_mod_i.symm.mul_left aInv
          _ = (a * aInv) * u := by ring
          _ ≡ 1 * u [ZMOD (2 : ℤ) ^ i] := haInv.mul_right u
          _ = u := one_mul u
      have h3 : u * (n : ℤ) ≡ u * (r : ℤ) [ZMOD (2 : ℤ) ^ i] := by
        refine Int.modEq_iff_dvd.mpr ⟨-u * (q : ℤ), ?_⟩
        simp only [n]
        push_cast
        ring
      exact h3.trans ((h2.symm.mul_right (r : ℤ)).trans h1.symm)
    have hval_u : PadicInt.enatVal ((quadEval a b c (u * (n : ℤ)) : ℤ) : ℤ_[2]) = (k : ℕ∞) := by
      rw [enatVal_quadEval_eq_of_modEq ha_ne hv hmod_inv, hv_eq]
    have hval_au : PadicInt.enatVal ((quadEval 1 b (a * c) (a * (u * (n : ℤ))) : ℤ) : ℤ_[2]) =
        (k : ℕ∞) := by
      rw [quadEval_sOp_mul, enatVal_odd_mul ha, hval_u]
    have hnm_dvd : (2 : ℤ) ^ (i + k + 1) ∣ a * (u * (n : ℤ)) - (n : ℤ) := by
      obtain ⟨t, ht'⟩ := Int.modEq_iff_dvd.mp hu
      refine ⟨-t * (n : ℤ), ?_⟩
      linear_combination -(n : ℤ) * ht'
    have heval_diff : quadEval 1 b (a * c) (a * (u * (n : ℤ))) - quadEval 1 b (a * c) (n : ℤ) =
        (a * (u * (n : ℤ)) - (n : ℤ)) * (1 * (a * (u * (n : ℤ)) + (n : ℤ)) + b) := by
      rw [quadEval_apply, quadEval_apply]
      ring
    have heval_dvd : (2 : ℤ) ^ (k + 1) ∣
        quadEval 1 b (a * c) (a * (u * (n : ℤ))) - quadEval 1 b (a * c) (n : ℤ) := by
      rw [heval_diff]
      exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) hnm_dvd) _
    have hdiff_ge : ((k + 1 : ℕ) : ℕ∞) ≤ PadicInt.enatVal
        ((quadEval 1 b (a * c) (n : ℤ) -
          quadEval 1 b (a * c) (a * (u * (n : ℤ))) : ℤ) : ℤ_[2]) := by
      rw [PadicInt.le_enatVal_iff_pow_dvd]
      exact (PadicInt.pow_p_dvd_int_iff (p := 2) (k + 1) _).mpr
        (by simpa using dvd_neg.mpr heval_dvd)
    have hlt : PadicInt.enatVal ((quadEval 1 b (a * c) (a * (u * (n : ℤ))) : ℤ) : ℤ_[2]) <
        PadicInt.enatVal ((quadEval 1 b (a * c) (n : ℤ) -
          quadEval 1 b (a * c) (a * (u * (n : ℤ))) : ℤ) : ℤ_[2]) := by
      rw [hval_au]
      exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) hdiff_ge
    have hsum : ((quadEval 1 b (a * c) (n : ℤ) : ℤ) : ℤ_[2]) =
        ((quadEval 1 b (a * c) (a * (u * (n : ℤ))) : ℤ) : ℤ_[2]) +
          ((quadEval 1 b (a * c) (n : ℤ) -
            quadEval 1 b (a * c) (a * (u * (n : ℤ))) : ℤ) : ℤ_[2]) := by
      push_cast
      ring
    rw [hsum, PadicInt.enatVal_add_eq_min_of_ne hlt.ne, min_eq_left hlt.le, hval_au, ← hv_eq]

/-- For odd $a$, $a \cdot a^{-1} \equiv 1 \pmod{2^i}$, and $r < 2^i$, $r$ lies in `valTreeNodes`
of $n^2 + b n + a c$ if and only if `mulRes i aInv r` lies in `valTreeNodes` of
$a n^2 + b n + c$. -/
theorem mem_valTreeNodes_sOp_iff {a b c aInv : ℤ} (ha : Odd a) {i r : ℕ}
    (haInv : a * aInv ≡ 1 [ZMOD (2 : ℤ) ^ i]) (hr : r < 2 ^ i) :
    r ∈ valTreeNodes 1 b (a * c) i ↔ mulRes i aInv r ∈ valTreeNodes a b c i := by
  induction i generalizing r with
  | zero =>
    have hr0 : r = 0 := by
      rw [pow_zero] at hr
      omega
    subst hr0
    have hm0 : mulRes 0 aInv 0 = 0 := by
      have hlt := mulRes_lt 0 aInv 0
      rw [pow_zero] at hlt
      omega
    rw [hm0, valTreeNodes_zero, valTreeNodes_zero]
  | succ i ih =>
    have haInv_i : a * aInv ≡ 1 [ZMOD (2 : ℤ) ^ i] :=
      Int.ModEq.of_dvd (pow_dvd_pow (2 : ℤ) (Nat.le_succ i)) haInv
    rw [valTreeNodes_succ, valTreeNodes_succ]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨r₀, hr₀, hnt, hchoice⟩
      have hr₀_lt : r₀ < 2 ^ i := lt_two_pow_of_mem_valTreeNodes hr₀
      have hmul_eq : mulRes i aInv r = mulRes i aInv r₀ := by
        refine nat_eq_of_lt_of_int_modEq (mulRes_lt i aInv r) (mulRes_lt i aInv r₀) ?_
        have hrr₀ : (r : ℤ) ≡ (r₀ : ℤ) [ZMOD (2 : ℤ) ^ i] := by
          rcases hchoice with rfl | rfl
          · rfl
          · exact Int.modEq_iff_dvd.mpr ⟨-1, by push_cast; ring⟩
        exact (mulRes_modEq i aInv r).trans
          ((hrr₀.mul_left aInv).trans (mulRes_modEq i aInv r₀).symm)
      refine ⟨mulRes i aInv r₀, (ih haInv_i hr₀_lt).mp hr₀, ?_, ?_⟩
      · intro ht'
        exact hnt ((isTerminalNode_sOp_iff ha haInv_i r₀).mpr ht')
      · rw [← hmul_eq]
        exact mulRes_succ i aInv r
    · rintro ⟨r₀', hr₀', hnt', hchoice⟩
      have hr₀'_lt : r₀' < 2 ^ i := lt_two_pow_of_mem_valTreeNodes hr₀'
      let r₀ : ℕ := mulRes i a r₀'
      have hr₀_lt : r₀ < 2 ^ i := mulRes_lt i a r₀'
      have hmul_r₀ : mulRes i aInv r₀ = r₀' := by
        have haInv_comm : aInv * a ≡ 1 [ZMOD (2 : ℤ) ^ i] := by
          simpa [mul_comm] using haInv_i
        exact mulRes_inv_mulRes haInv_comm hr₀'_lt
      refine ⟨r₀, (ih haInv_i hr₀_lt).mpr (by rwa [hmul_r₀]), ?_, ?_⟩
      · intro ht
        apply hnt'
        rw [← hmul_r₀]
        exact (isTerminalNode_sOp_iff ha haInv_i r₀).mp ht
      · refine eq_or_eq_add_pow_of_lt_of_modEq hr hr₀_lt ?_
        have h1 : (mulRes (i + 1) aInv r : ℤ) ≡ aInv * (r : ℤ) [ZMOD (2 : ℤ) ^ i] :=
          Int.ModEq.of_dvd (pow_dvd_pow (2 : ℤ) (Nat.le_succ i)) (mulRes_modEq (i + 1) aInv r)
        have h2 : (mulRes (i + 1) aInv r : ℤ) ≡ (r₀' : ℤ) [ZMOD (2 : ℤ) ^ i] := by
          rcases hchoice with h | h
          · rw [h]
          · rw [h]
            exact Int.modEq_iff_dvd.mpr ⟨-1, by push_cast; ring⟩
        have h3 : (r₀ : ℤ) ≡ a * (r₀' : ℤ) [ZMOD (2 : ℤ) ^ i] := mulRes_modEq i a r₀'
        have h4 : a * (mulRes (i + 1) aInv r : ℤ) ≡ a * (aInv * (r : ℤ)) [ZMOD (2 : ℤ) ^ i] :=
          h1.mul_left a
        have h5 : (r : ℤ) ≡ a * (r₀' : ℤ) [ZMOD (2 : ℤ) ^ i] := by
          calc
            (r : ℤ) = 1 * (r : ℤ) := (one_mul _).symm
            _ ≡ (a * aInv) * (r : ℤ) [ZMOD (2 : ℤ) ^ i] := haInv_i.symm.mul_right (r : ℤ)
            _ = a * (aInv * (r : ℤ)) := by ring
            _ ≡ a * (mulRes (i + 1) aInv r : ℤ) [ZMOD (2 : ℤ) ^ i] := h4.symm
            _ ≡ a * (r₀' : ℤ) [ZMOD (2 : ℤ) ^ i] := h2.mul_left a
        exact h5.trans h3.symm

/-- For odd $a$, $S^a$ preserves the finite-tree level count `IsFiniteValTree`. -/
theorem isFiniteValTree_sOp_iff {a b c : ℤ} (ha : Odd a) (ℓ : ℕ) :
    IsFiniteValTree 1 b (a * c) ℓ ↔ IsFiniteValTree a b c ℓ := by
  have hlevel : ∀ k : ℕ, (∀ r < 2 ^ k, isTerminalNode 1 b (a * c) k r) ↔
      (∀ r' < 2 ^ k, isTerminalNode a b c k r') := by
    intro k
    obtain ⟨aInv, haInv⟩ := exists_odd_mul_inv_mod_two_pow ha k
    constructor
    · intro hall r' hr'
      let r : ℕ := mulRes k a r'
      have hr : r < 2 ^ k := mulRes_lt k a r'
      have hback := (isTerminalNode_sOp_iff ha haInv r).mp (hall r hr)
      have haInv_comm : aInv * a ≡ 1 [ZMOD (2 : ℤ) ^ k] := by
        simpa [mul_comm] using haInv
      have hinv : mulRes k aInv r = r' := mulRes_inv_mulRes haInv_comm hr'
      rwa [hinv] at hback
    · intro hall r hr
      exact (isTerminalNode_sOp_iff ha haInv r).mpr (hall (mulRes k aInv r) (mulRes_lt k aInv r))
  rw [isFiniteValTree_iff, isFiniteValTree_iff]
  simp only [hlevel]

/-- Level-count invariance under $S^a$ and $\tau^s$: in Case 3(c), $f(n) = n^2 + b n + a c$ and
$S^a(f)(n) = a n^2 + b n + c$ both have finite trees of $\ell$ levels, and $g(n) = a n^2 + b n + c$
and $\tau^s(g)$ both have finite trees of $\ell$ levels. -/
theorem finLemStruc2 {a b c Δ m s : ℤ} {ℓ : ℕ}
    (ha : Odd a) (hb : Even b) (hℓ : 1 ≤ ℓ)
    (hdisc : b ^ 2 - 4 * a * c = 4 ^ ℓ * Δ)
    (hm : m ∈ ({2, 3, 5, 6, 7} : Set ℤ)) (hΔ : Δ ≡ m [ZMOD 8]) :
    (IsFiniteValTree 1 b (a * c) ℓ ∧ IsFiniteValTree a b c ℓ) ∧
      (IsFiniteValTree a b c ℓ ∧
        IsFiniteValTree a (b - 2 * a * s) (c + a * s ^ 2 - b * s) ℓ) := by
  have hfin : IsFiniteValTree a b c ℓ := finThm_isFiniteValTree ha hb hℓ hdisc hm hΔ
  have ha_ne : a ≠ 0 := by
    rintro rfl
    exact Int.not_odd_zero ha
  refine ⟨⟨(isFiniteValTree_sOp_iff ha ℓ).mpr hfin, hfin⟩,
    ⟨hfin, (isFiniteValTree_translate_iff ha_ne ℓ).mp hfin⟩⟩

/-- Terminal-level $S^a$-operator transport: under Case 3(c) with $\ell \ge 1$ and $f(n) = n^2 +
b n + a c$, for every level $i \ge \ell$, $a \cdot a^{-1} \equiv 1 \pmod{2^i}$, and $r, q \in
\mathbb{N}$, $\nu_2(f(2^i q + r)) = \nu_2(S^a(f)(2^i q + (a^{-1} r \bmod 2^i)))$. -/
theorem finPropStruc2 {a b c Δ m aInv : ℤ} {ℓ i r q : ℕ}
    (ha : Odd a) (hb : Even b) (hℓ : 1 ≤ ℓ) (hi : ℓ ≤ i)
    (hdisc : b ^ 2 - 4 * a * c = 4 ^ ℓ * Δ)
    (hm : m ∈ ({2, 3, 5, 6, 7} : Set ℤ)) (hΔ : Δ ≡ m [ZMOD 8])
    (haInv : a * aInv ≡ 1 [ZMOD (2 : ℤ) ^ i]) :
    quadValSeq 1 b (a * c) (2 ^ i * q + r) =
      quadValSeq a b c (2 ^ i * q + mulRes i aInv r) := by
  have hfin : IsFiniteValTree a b c ℓ := finThm_isFiniteValTree ha hb hℓ hdisc hm hΔ
  have ha_ne : a ≠ 0 := by
    rintro rfl
    exact Int.not_odd_zero ha
  obtain ⟨_, hterm, _⟩ := (isFiniteValTree_iff a b c ℓ).mp hfin
  set m' : ℕ := 2 ^ i * q + mulRes i aInv r
  set r₀ : ℕ := m' % 2 ^ ℓ
  have hr₀_lt : r₀ < 2 ^ ℓ := Nat.mod_lt m' (pow_pos (by decide) ℓ)
  obtain ⟨v, hv⟩ := (isTerminalNode_iff a b c ℓ r₀).mp (hterm r₀ hr₀_lt)
  have hm'_val : quadValSeq a b c m' = v := by
    have hdecomp : 2 ^ ℓ * (m' / 2 ^ ℓ) + r₀ = m' := Nat.div_add_mod m' (2 ^ ℓ)
    rw [← hdecomp, hv (m' / 2 ^ ℓ)]
  rw [hm'_val, quadValSeq_eq_enatVal_eval]
  have hv_ne : v ≠ ⊤ := isTerminalNode_val_ne_top ha_ne hv
  set k := v.toNat
  have hv_eq : v = (k : ℕ∞) := (ENat.natCast_toNat hv_ne).symm
  obtain ⟨w, hw⟩ := exists_odd_mul_inv_mod_two_pow ha (i + k + 1)
  have hw_mod_i : a * w ≡ 1 [ZMOD (2 : ℤ) ^ i] :=
    Int.ModEq.of_dvd (pow_dvd_pow (2 : ℤ) (by omega)) hw
  set n : ℕ := 2 ^ i * q + r
  have hdvd_i_ell : (2 : ℤ) ^ ℓ ∣ (2 : ℤ) ^ i := pow_dvd_pow (2 : ℤ) hi
  have hmod_inv_ell : w * (n : ℤ) ≡ (r₀ : ℤ) [ZMOD (2 : ℤ) ^ ℓ] := by
    have h1 : (r₀ : ℤ) ≡ (m' : ℤ) [ZMOD (2 : ℤ) ^ ℓ] := by
      have hdiv : 2 ^ ℓ * (m' / 2 ^ ℓ) + r₀ = m' := Nat.div_add_mod m' (2 ^ ℓ)
      refine Int.modEq_iff_dvd.mpr ⟨((m' / 2 ^ ℓ : ℕ) : ℤ), ?_⟩
      have hcast : (2 : ℤ) ^ ℓ * ((m' / 2 ^ ℓ : ℕ) : ℤ) + (r₀ : ℤ) = (m' : ℤ) := by
        exact_mod_cast hdiv
      linarith
    have h2 : (m' : ℤ) ≡ (mulRes i aInv r : ℤ) [ZMOD (2 : ℤ) ^ ℓ] := by
      refine Int.ModEq.of_dvd hdvd_i_ell ?_
      refine Int.modEq_iff_dvd.mpr ⟨-(q : ℤ), ?_⟩
      simp only [m']
      push_cast
      ring
    have h3 : (mulRes i aInv r : ℤ) ≡ aInv * (r : ℤ) [ZMOD (2 : ℤ) ^ ℓ] :=
      Int.ModEq.of_dvd hdvd_i_ell (mulRes_modEq i aInv r)
    have haInv_ell : a * aInv ≡ 1 [ZMOD (2 : ℤ) ^ ℓ] := Int.ModEq.of_dvd hdvd_i_ell haInv
    have hw_ell : a * w ≡ 1 [ZMOD (2 : ℤ) ^ ℓ] := Int.ModEq.of_dvd hdvd_i_ell hw_mod_i
    have h4 : aInv ≡ w [ZMOD (2 : ℤ) ^ ℓ] := by
      calc
        aInv = aInv * 1 := (mul_one aInv).symm
        _ ≡ aInv * (a * w) [ZMOD (2 : ℤ) ^ ℓ] := hw_ell.symm.mul_left aInv
        _ = (a * aInv) * w := by ring
        _ ≡ 1 * w [ZMOD (2 : ℤ) ^ ℓ] := haInv_ell.mul_right w
        _ = w := one_mul w
    have h5 : w * (n : ℤ) ≡ w * (r : ℤ) [ZMOD (2 : ℤ) ^ ℓ] := by
      refine Int.ModEq.of_dvd hdvd_i_ell ?_
      refine Int.modEq_iff_dvd.mpr ⟨-w * (q : ℤ), ?_⟩
      simp only [n]
      push_cast
      ring
    exact h5.trans ((h4.symm.mul_right (r : ℤ)).trans (h3.symm.trans (h2.symm.trans h1.symm)))
  have hval_w : PadicInt.enatVal ((quadEval a b c (w * (n : ℤ)) : ℤ) : ℤ_[2]) = (k : ℕ∞) := by
    rw [enatVal_quadEval_eq_of_modEq ha_ne hv hmod_inv_ell, hv_eq]
  have hval_aw : PadicInt.enatVal ((quadEval 1 b (a * c) (a * (w * (n : ℤ))) : ℤ) : ℤ_[2]) =
      (k : ℕ∞) := by
    rw [quadEval_sOp_mul, enatVal_odd_mul ha, hval_w]
  have hnm_dvd : (2 : ℤ) ^ (i + k + 1) ∣ a * (w * (n : ℤ)) - (n : ℤ) := by
    obtain ⟨t, ht'⟩ := Int.modEq_iff_dvd.mp hw
    refine ⟨-t * (n : ℤ), ?_⟩
    linear_combination -(n : ℤ) * ht'
  have heval_diff : quadEval 1 b (a * c) (a * (w * (n : ℤ))) - quadEval 1 b (a * c) (n : ℤ) =
      (a * (w * (n : ℤ)) - (n : ℤ)) * (1 * (a * (w * (n : ℤ)) + (n : ℤ)) + b) := by
    rw [quadEval_apply, quadEval_apply]
    ring
  have heval_dvd : (2 : ℤ) ^ (k + 1) ∣
      quadEval 1 b (a * c) (a * (w * (n : ℤ))) - quadEval 1 b (a * c) (n : ℤ) := by
    rw [heval_diff]
    exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) hnm_dvd) _
  have hdiff_ge : ((k + 1 : ℕ) : ℕ∞) ≤ PadicInt.enatVal
      ((quadEval 1 b (a * c) (n : ℤ) -
        quadEval 1 b (a * c) (a * (w * (n : ℤ))) : ℤ) : ℤ_[2]) := by
    rw [PadicInt.le_enatVal_iff_pow_dvd]
    exact (PadicInt.pow_p_dvd_int_iff (p := 2) (k + 1) _).mpr
      (by simpa using dvd_neg.mpr heval_dvd)
  have hlt : PadicInt.enatVal ((quadEval 1 b (a * c) (a * (w * (n : ℤ))) : ℤ) : ℤ_[2]) <
      PadicInt.enatVal ((quadEval 1 b (a * c) (n : ℤ) -
        quadEval 1 b (a * c) (a * (w * (n : ℤ))) : ℤ) : ℤ_[2]) := by
    rw [hval_aw]
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) hdiff_ge
  have hsum : ((quadEval 1 b (a * c) (n : ℤ) : ℤ) : ℤ_[2]) =
      ((quadEval 1 b (a * c) (a * (w * (n : ℤ))) : ℤ) : ℤ_[2]) +
        ((quadEval 1 b (a * c) (n : ℤ) -
          quadEval 1 b (a * c) (a * (w * (n : ℤ))) : ℤ) : ℤ_[2]) := by
    push_cast
    ring
  rw [hsum, PadicInt.enatVal_add_eq_min_of_ne hlt.ne, min_eq_left hlt.le, hval_aw, ← hv_eq]

/-- Counterexample witnessing why $i \ge \ell$ is required for the pointwise-in-$q$ $S^a$-operator
valuation identity: for $f(n) = n^2 + 2n - 95$ ($\ell = 3, \Delta = 6, m = 6$) and $a = 5$,
with $a^{-1} = 1 \pmod 4$, at level $i = 2 < \ell$ with $r = 3, q = 0$,
$\nu_2(f(3)) = 4 \neq 5 = \nu_2(S^5(f)(3))$. -/
theorem erratum_finPropStruc2_counterexample :
    quadValSeq 1 2 (5 * (-19)) (2 ^ 2 * 0 + 3) = 4 ∧
      (5 : ℤ) * 1 ≡ 1 [ZMOD (2 : ℤ) ^ 2] ∧
      quadValSeq 5 2 (-19) (2 ^ 2 * 0 + mulRes 2 1 3) = 5 := by
  have hm : mulRes 2 1 3 = 3 := by decide
  have hinv : (5 : ℤ) * 1 ≡ 1 [ZMOD (2 : ℤ) ^ 2] := Int.modEq_iff_dvd.mpr ⟨-1, by norm_num⟩
  rw [hm]
  refine ⟨?_, hinv, ?_⟩
  · rw [quadValSeq_eq_enatVal_eval, quadEval_apply]
    have heq : (1 : ℤ) * ((2 ^ 2 * 0 + 3 : ℕ) : ℤ) ^ 2 + 2 * ((2 ^ 2 * 0 + 3 : ℕ) : ℤ) +
        5 * (-19) = 2 ^ 4 * (-5) := by norm_num
    rw [heq, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, PadicInt.enatVal_mul,
      PadicInt.enatVal_pow]
    have hp2 : PadicInt.enatVal (2 : ℤ_[2]) = 1 := by
      simpa only [Nat.cast_ofNat] using PadicInt.enatVal_p (p := 2)
    have hodd : PadicInt.enatVal ((-5 : ℤ) : ℤ_[2]) = 0 := by
      simpa only [mul_one, Int.cast_one, PadicInt.enatVal_one] using
        enatVal_odd_mul ⟨-3, by norm_num⟩ (z := 1)
    rw [hp2, hodd]
    simp
  · rw [quadValSeq_eq_enatVal_eval, quadEval_apply]
    have heq : (5 : ℤ) * ((2 ^ 2 * 0 + 3 : ℕ) : ℤ) ^ 2 + 2 * ((2 ^ 2 * 0 + 3 : ℕ) : ℤ) +
        (-19) = 2 ^ 5 * 1 := by norm_num
    rw [heq, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, PadicInt.enatVal_mul,
      PadicInt.enatVal_pow, Int.cast_one, PadicInt.enatVal_one]
    have hp2 : PadicInt.enatVal (2 : ℤ_[2]) = 1 := by
      simpa only [Nat.cast_ofNat] using PadicInt.enatVal_p (p := 2)
    rw [hp2]
    simp

end ResidueTransport

section TypeEllOne

/-- Geometric sum identity $\sum_{k=0}^{j-1} 2^k = 2^j - 1$. -/
theorem sum_two_pow_range (j : ℕ) : (∑ k ∈ Finset.range j, 2 ^ k) = 2 ^ j - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    have hpos : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
    omega

/-- A quadratic $a n^2 + b n + c$ creates a finite tree of type $(\ell, 1)$ ($\ell \ge 2$) if the
tree is finite of $\ell$ levels and at every intermediate level $1 \le i < \ell$ the unique
nonterminal node is $2^i - 1 = \sum_{k=0}^{i-1} 2^k$ (while the terminal node is $2^{i-1} - 1$). -/
def IsTypeEllOneTree (a b c : ℤ) (ℓ : ℕ) : Prop :=
  2 ≤ ℓ ∧ IsFiniteValTree a b c ℓ ∧
    ∀ i : ℕ, 1 ≤ i → i < ℓ → nonterminalTreeNodes a b c i = {2 ^ i - 1}

/-- Definitional unfolding of `Papers.arxiv_2012_10332.IsTypeEllOneTree`. -/
theorem isTypeEllOneTree_def (a b c : ℤ) (ℓ : ℕ) :
    IsTypeEllOneTree a b c ℓ ↔
      2 ≤ ℓ ∧ IsFiniteValTree a b c ℓ ∧
        ∀ i : ℕ, 1 ≤ i → i < ℓ → nonterminalTreeNodes a b c i = {2 ^ i - 1} :=
  Iff.rfl

/-- Unfolding characterization of `Papers.arxiv_2012_10332.IsTypeEllOneTree`. -/
@[simp, grind =]
theorem isTypeEllOneTree_iff (a b c : ℤ) (ℓ : ℕ) :
    IsTypeEllOneTree a b c ℓ ↔
      2 ≤ ℓ ∧ IsFiniteValTree a b c ℓ ∧
        ∀ i : ℕ, 1 ≤ i → i < ℓ → nonterminalTreeNodes a b c i = {2 ^ i - 1} :=
  Iff.rfl

/-- If $a$ is odd, $\ell \ge 2$, and $4 a^2 - 4 a c = 4^\ell \Delta$, then $c$ is odd. -/
theorem odd_c_of_type_ell_one {a c Δ : ℤ} {ℓ : ℕ}
    (ha : Odd a) (hℓ : 2 ≤ ℓ)
    (hdisc : (2 * a) ^ 2 - 4 * a * c = 4 ^ ℓ * Δ) : Odd c := by
  have h16 : (16 : ℤ) ∣ (4 : ℤ) ^ ℓ * Δ := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
    rw [pow_add, show (4 : ℤ) ^ 2 = 16 by norm_num]
    exact dvd_mul_of_dvd_left (dvd_mul_left 16 _) Δ
  have hsub : (16 : ℤ) ∣ 4 * a * (a - c) := by
    have heq : 4 * a * (a - c) = (2 * a) ^ 2 - 4 * a * c := by ring
    rwa [heq, hdisc]
  have h4 : (4 : ℤ) ∣ a * (a - c) := by
    obtain ⟨q, hq⟩ := hsub
    exact ⟨q, by linarith⟩
  have hcop : IsCoprime (4 : ℤ) a := by
    obtain ⟨t, rfl⟩ := ha
    have h2 : IsCoprime (2 : ℤ) (2 * t + 1) := ⟨-t, 1, by ring⟩
    have h2sq : IsCoprime ((2 : ℤ) ^ 2) (2 * t + 1) := h2.pow_left
    simpa [show (2 : ℤ) ^ 2 = 4 by norm_num] using h2sq
  have hdvd : (4 : ℤ) ∣ a - c := hcop.dvd_of_dvd_mul_left h4
  obtain ⟨q, hq⟩ := hdvd
  obtain ⟨t, rfl⟩ := ha
  exact ⟨t - 2 * q, by linarith⟩

/-- Explicit valuation classification for quadratics $f(n) = a n^2 + 2 a n + c$ generating
type $(\ell, 1)$ trees ($\ell \ge 2$): the $2$-adic valuation tree is of type $(\ell, 1)$ and
`quadValSeq a (2 * a) c` obeys the exact congruence-class valuation table. -/
theorem finPropStruc3 {a c Δ m : ℤ} {ℓ : ℕ}
    (ha : Odd a) (hℓ : 2 ≤ ℓ)
    (hdisc : (2 * a) ^ 2 - 4 * a * c = 4 ^ ℓ * Δ)
    (hm : m ∈ ({2, 3, 5, 6, 7} : Set ℤ)) (hΔ : Δ ≡ m [ZMOD 8]) :
    IsTypeEllOneTree a (2 * a) c ℓ ∧
      ∀ n : ℕ,
        (((n : ℤ) ≡ 0 [ZMOD 2]) → quadValSeq a (2 * a) c n = 0) ∧
        (∀ i : ℕ, 2 ≤ i → i < ℓ →
          ((n : ℤ) ≡ (∑ k ∈ Finset.range (i - 1), (2 : ℤ) ^ k) [ZMOD (2 : ℤ) ^ i]) →
          quadValSeq a (2 * a) c n = ((2 * (i - 1) : ℕ) : ℕ∞)) ∧
        (((n : ℤ) ≡ (∑ k ∈ Finset.range (ℓ - 1), (2 : ℤ) ^ k) [ZMOD (2 : ℤ) ^ ℓ]) →
          ((m = 2 ∨ m = 6) → quadValSeq a (2 * a) c n = ((2 * (ℓ - 1) : ℕ) : ℕ∞)) ∧
          ((m = 3 ∨ m = 7) → quadValSeq a (2 * a) c n = ((2 * ℓ - 1 : ℕ) : ℕ∞)) ∧
          (m = 5 → quadValSeq a (2 * a) c n = ((2 * ℓ : ℕ) : ℕ∞))) ∧
        (((n : ℤ) ≡ (∑ k ∈ Finset.range ℓ, (2 : ℤ) ^ k) [ZMOD (2 : ℤ) ^ ℓ]) →
          ((m = 2 ∨ m = 6) → quadValSeq a (2 * a) c n = ((2 * ℓ - 1 : ℕ) : ℕ∞)) ∧
          ((m = 3 ∨ m = 5 ∨ m = 7) → quadValSeq a (2 * a) c n = ((2 * (ℓ - 1) : ℕ) : ℕ∞))) := by
  have hb : Even (2 * a) := ⟨a, by ring⟩
  have hℓ1 : 1 ≤ ℓ := by omega
  have hfin : IsFiniteValTree a (2 * a) c ℓ := finThm_isFiniteValTree ha hb hℓ1 hdisc hm hΔ
  have hlin_id : ∀ x : ℤ, a * x + a = a * (x + 1) := fun x ↦ by ring
  have hnt_tree : IsTypeEllOneTree a (2 * a) c ℓ := by
    rw [isTypeEllOneTree_iff]
    refine ⟨hℓ, hfin, fun i hi hil ↦ ?_⟩
    obtain ⟨r, hr_lt, hr_dvd, hsing⟩ :=
      nonterminalTreeNodes_eq_singleton_case3c ha (k := a) rfl hℓ1 hil hdisc hm hΔ
    have hcop : IsCoprime ((2 : ℤ) ^ i) a := by
      obtain ⟨t, rfl⟩ := ha
      have h2 : IsCoprime (2 : ℤ) (2 * t + 1) := ⟨-t, 1, by ring⟩
      exact h2.pow_left
    have hdvd1 : (2 : ℤ) ^ i ∣ (r : ℤ) + 1 := by
      rw [hlin_id] at hr_dvd
      exact hcop.dvd_of_dvd_mul_left hr_dvd
    obtain ⟨t, ht⟩ := hdvd1
    have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ i := by positivity
    have hr_cast : (r : ℤ) < (2 : ℤ) ^ i := by exact_mod_cast hr_lt
    have ht1 : t = 1 := by nlinarith
    have hr_eq_int : (r : ℤ) = (2 : ℤ) ^ i - 1 := by
      rw [ht1, mul_one] at ht
      linarith
    have hpow1 : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
    have hr_cast_nat : (r : ℤ) = ((2 ^ i - 1 : ℕ) : ℤ) := by
      push_cast [hpow1]
      exact hr_eq_int
    have hr_eq : r = 2 ^ i - 1 := Int.ofNat.inj hr_cast_nat
    rwa [← hr_eq]
  refine ⟨hnt_tree, fun n ↦ ?_⟩
  have hc_odd : Odd c := odd_c_of_type_ell_one ha hℓ hdisc
  have hsum_int : ∀ j : ℕ, (∑ k ∈ Finset.range j, (2 : ℤ) ^ k) = (2 : ℤ) ^ j - 1 := fun j ↦ by
    have hnat := sum_two_pow_range j
    have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
    have hcast : ((∑ k ∈ Finset.range j, 2 ^ k : ℕ) : ℤ) = ((2 ^ j - 1 : ℕ) : ℤ) :=
      congrArg Nat.cast hnat
    push_cast [h1] at hcast
    exact hcast
  have hpow_dvd_sub_iff : ∀ j : ℕ,
      ((2 : ℤ) ^ j ∣ a * (n : ℤ) + a) ↔ ((n : ℤ) ≡ (2 : ℤ) ^ j - 1 [ZMOD (2 : ℤ) ^ j]) := by
    intro j
    rw [hlin_id]
    have hcop : IsCoprime ((2 : ℤ) ^ j) a := by
      obtain ⟨t, rfl⟩ := ha
      have h2 : IsCoprime (2 : ℤ) (2 * t + 1) := ⟨-t, 1, by ring⟩
      exact h2.pow_left
    constructor
    · intro hdvd
      have hd1 : (2 : ℤ) ^ j ∣ (n : ℤ) + 1 := hcop.dvd_of_dvd_mul_left hdvd
      obtain ⟨q, hq⟩ := hd1
      exact Int.modEq_iff_dvd.mpr ⟨1 - q, by linarith⟩
    · intro hmod
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod
      exact dvd_mul_of_dvd_right ⟨1 - q, by linarith⟩ a
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hn0
    obtain ⟨q, hq⟩ := Int.modEq_zero_iff_dvd.mp hn0
    refine quadValSeq_eq_zero_of_odd ?_
    obtain ⟨t, rfl⟩ := hc_odd
    refine ⟨a * 2 * q ^ 2 + 2 * a * q + t, ?_⟩
    rw [quadEval_apply, hq]
    ring
  · intro i hi hil hmod
    rw [hsum_int] at hmod
    have hpow_prev : (2 : ℤ) ^ (i - 1) ∣ (2 : ℤ) ^ i := pow_dvd_pow (2 : ℤ) (Nat.sub_le i 1)
    have hpow_i : (2 : ℤ) ^ i = (2 : ℤ) ^ (i - 1) * 2 := by
      calc
        (2 : ℤ) ^ i = (2 : ℤ) ^ ((i - 1) + 1) := by rw [Nat.sub_add_cancel (by omega)]
        _ = (2 : ℤ) ^ (i - 1) * 2 := pow_succ _ _
    have hmod_prev : (n : ℤ) ≡ (2 : ℤ) ^ (i - 1) - 1 [ZMOD (2 : ℤ) ^ (i - 1)] :=
      Int.ModEq.of_dvd hpow_prev hmod
    have hdvd_prev : (2 : ℤ) ^ (i - 1) ∣ a * (n : ℤ) + a := (hpow_dvd_sub_iff (i - 1)).mpr hmod_prev
    have hndvd : ¬ ((2 : ℤ) ^ i ∣ a * (n : ℤ) + a) := by
      rw [hpow_dvd_sub_iff]
      intro hdiv
      have hdiff : (2 : ℤ) ^ (i - 1) ≡ 0 [ZMOD (2 : ℤ) ^ i] := by
        have hs := hmod.symm.trans hdiv
        obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hs
        exact Int.modEq_iff_dvd.mpr ⟨-q, by linarith⟩
      obtain ⟨q, hq⟩ := Int.modEq_zero_iff_dvd.mp hdiff
      have hpos : (0 : ℤ) < (2 : ℤ) ^ (i - 1) := by positivity
      have heq : (2 : ℤ) ^ (i - 1) * 1 = (2 : ℤ) ^ (i - 1) * (2 * q) := by
        calc
          (2 : ℤ) ^ (i - 1) * 1 = (2 : ℤ) ^ i * q := by linarith
          _ = (2 : ℤ) ^ (i - 1) * (2 * q) := by rw [hpow_i]; ring
      have h2q := mul_left_cancel₀ hpos.ne' heq
      omega
    exact (quadValSeq_of_mod_two_pow_eq_half ha (k := a) rfl hℓ (by omega) hil hdisc).1
      hdvd_prev hndvd
  · intro hmod
    rw [hsum_int] at hmod
    have hpow_prev : (2 : ℤ) ^ (ℓ - 1) ∣ (2 : ℤ) ^ ℓ := pow_dvd_pow (2 : ℤ) (Nat.sub_le ℓ 1)
    have hpow_ell : (2 : ℤ) ^ ℓ = (2 : ℤ) ^ (ℓ - 1) * 2 := by
      calc
        (2 : ℤ) ^ ℓ = (2 : ℤ) ^ ((ℓ - 1) + 1) := by rw [Nat.sub_add_cancel hℓ1]
        _ = (2 : ℤ) ^ (ℓ - 1) * 2 := pow_succ _ _
    have hmod_prev : (n : ℤ) ≡ (2 : ℤ) ^ (ℓ - 1) - 1 [ZMOD (2 : ℤ) ^ (ℓ - 1)] :=
      Int.ModEq.of_dvd hpow_prev hmod
    have hdvd_prev : (2 : ℤ) ^ (ℓ - 1) ∣ a * (n : ℤ) + a := (hpow_dvd_sub_iff (ℓ - 1)).mpr hmod_prev
    have hndvd : ¬ ((2 : ℤ) ^ ℓ ∣ a * (n : ℤ) + a) := by
      rw [hpow_dvd_sub_iff]
      intro hdiv
      have hdiff : (2 : ℤ) ^ (ℓ - 1) ≡ 0 [ZMOD (2 : ℤ) ^ ℓ] := by
        have hs := hmod.symm.trans hdiv
        obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hs
        exact Int.modEq_iff_dvd.mpr ⟨-q, by linarith⟩
      obtain ⟨q, hq⟩ := Int.modEq_zero_iff_dvd.mp hdiff
      have hpos : (0 : ℤ) < (2 : ℤ) ^ (ℓ - 1) := by positivity
      have heq : (2 : ℤ) ^ (ℓ - 1) * 1 = (2 : ℤ) ^ (ℓ - 1) * (2 * q) := by
        calc
          (2 : ℤ) ^ (ℓ - 1) * 1 = (2 : ℤ) ^ ℓ * q := by linarith
          _ = (2 : ℤ) ^ (ℓ - 1) * (2 * q) := by rw [hpow_ell]; ring
      have h2q := mul_left_cancel₀ hpos.ne' heq
      omega
    exact quadValSeq_level_ell_of_not_dvd ha (k := a) rfl hℓ1 hdisc hΔ hdvd_prev hndvd
  · intro hmod
    rw [hsum_int] at hmod
    have hdvd : (2 : ℤ) ^ ℓ ∣ a * (n : ℤ) + a := (hpow_dvd_sub_iff ℓ).mpr hmod
    have hres := quadValSeq_level_ell_of_dvd ha (k := a) rfl hℓ1 hdisc hΔ hdvd
    exact ⟨hres.2, hres.1⟩

/-- Reduction of any Case 3(c) quadratic $a n^2 + b n + c$ ($b = 2k$) to a type $(\ell, 1)$
monic quadratic $g(n) = n^2 + 2 n - (1 - k)^2 + 2(1 - k) + a c$ via translation and $S^a$:
$S^a(\tau^{1 - k}(g)) = a X^2 + b X + c$, with the same discriminant and finite tree structure. -/
theorem sOpInt_translate_typeEllOne {a b c k Δ : ℤ} {ℓ : ℕ}
    (ha : Odd a) (hb : b = 2 * k) (hℓ : 2 ≤ ℓ)
    (hdisc : b ^ 2 - 4 * a * c = 4 ^ ℓ * Δ) :
    let cG : ℤ := -(1 - k) ^ 2 + 2 * (1 - k) + a * c
    sOpInt a (translatePoly (1 - k) (quadPoly 1 2 cG)) = quadPoly a b c ∧
      (2 * 1 : ℤ) ^ 2 - 4 * 1 * cG = 4 ^ ℓ * Δ ∧
      Odd cG := by
  have ha_ne : a ≠ 0 := by
    rintro rfl
    exact Int.not_odd_zero ha
  intro cG
  have htr : translatePoly (1 - k) (quadPoly 1 2 cG) = quadPoly 1 b (a * c) := by
    rw [translatePoly_quadPoly]
    have hb_eq : 2 - 2 * 1 * (1 - k) = b := by rw [hb]; ring
    have hc_eq : cG + 1 * (1 - k) ^ 2 - 2 * (1 - k) = a * c := by simp only [cG]; ring
    rw [hb_eq, hc_eq]
  have hsop : sOpInt a (translatePoly (1 - k) (quadPoly 1 2 cG)) = quadPoly a b c := by
    rw [htr, sOpInt_quadPoly ha_ne]
  have hdiscG : (2 * 1 : ℤ) ^ 2 - 4 * 1 * cG = 4 ^ ℓ * Δ := by
    have heq : (2 * 1 : ℤ) ^ 2 - 4 * 1 * cG = b ^ 2 - 4 * a * c := by
      simp only [cG]
      rw [hb]
      ring
    rwa [heq]
  have hcG_odd : Odd cG := odd_c_of_type_ell_one ⟨0, by norm_num⟩ hℓ hdiscG
  exact ⟨hsop, hdiscG, hcG_odd⟩

/-- Explicit closed-form $2$-adic valuation formula for Case 3(c) quadratics with $\ell \ge 2$
and $a \cdot a^{-1} \equiv 1 \pmod{2^\ell}$, transported from the type $(\ell, 1)$ reduction via
translation and $S^a$. -/
theorem finCor {a b c k Δ m aInv : ℤ} {ℓ : ℕ}
    (ha : Odd a) (hb : b = 2 * k) (hℓ : 2 ≤ ℓ)
    (hdisc : b ^ 2 - 4 * a * c = 4 ^ ℓ * Δ) (hΔ : Δ ≡ m [ZMOD 8])
    (haInv : a * aInv ≡ 1 [ZMOD (2 : ℤ) ^ ℓ]) (n : ℕ) :
    (((n : ℤ) ≡ aInv * (1 - k) [ZMOD 2]) → quadValSeq a b c n = 0) ∧
    (∀ i : ℕ, 2 ≤ i → i < ℓ →
      ((n : ℤ) ≡ aInv * ((2 : ℤ) ^ (i - 1) - k) [ZMOD (2 : ℤ) ^ i]) →
      quadValSeq a b c n = ((2 * (i - 1) : ℕ) : ℕ∞)) ∧
    (((n : ℤ) ≡ aInv * ((2 : ℤ) ^ (ℓ - 1) - k) [ZMOD (2 : ℤ) ^ ℓ]) →
      ((m = 2 ∨ m = 6) → quadValSeq a b c n = ((2 * (ℓ - 1) : ℕ) : ℕ∞)) ∧
      ((m = 3 ∨ m = 7) → quadValSeq a b c n = ((2 * ℓ - 1 : ℕ) : ℕ∞)) ∧
      (m = 5 → quadValSeq a b c n = ((2 * ℓ : ℕ) : ℕ∞))) ∧
    (((n : ℤ) ≡ aInv * ((2 : ℤ) ^ ℓ - k) [ZMOD (2 : ℤ) ^ ℓ]) →
      ((m = 2 ∨ m = 6) → quadValSeq a b c n = ((2 * ℓ - 1 : ℕ) : ℕ∞)) ∧
      ((m = 3 ∨ m = 5 ∨ m = 7) → quadValSeq a b c n = ((2 * (ℓ - 1) : ℕ) : ℕ∞))) := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have hpow2_dvd_ell : ∀ j : ℕ, j ≤ ℓ → (2 : ℤ) ^ j ∣ (2 : ℤ) ^ ℓ := fun j hj ↦ pow_dvd_pow 2 hj
  have hmod_inv : ∀ {j : ℕ} (hj : j ≤ ℓ) {x : ℤ},
      ((n : ℤ) ≡ aInv * (x - k) [ZMOD (2 : ℤ) ^ j]) →
      a * (n : ℤ) + k ≡ x [ZMOD (2 : ℤ) ^ j] := by
    intro j hj x hmod
    have haInv_j : a * aInv ≡ 1 [ZMOD (2 : ℤ) ^ j] := Int.ModEq.of_dvd (hpow2_dvd_ell j hj) haInv
    calc
      a * (n : ℤ) + k ≡ a * (aInv * (x - k)) + k [ZMOD (2 : ℤ) ^ j] :=
        (hmod.mul_left a).add_right k
      _ = (a * aInv) * (x - k) + k := by ring
      _ ≡ 1 * (x - k) + k [ZMOD (2 : ℤ) ^ j] := (haInv_j.mul_right (x - k)).add_right k
      _ = x := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hn1
    have hlin : a * (n : ℤ) + k ≡ 1 [ZMOD 2] := by
      simpa using hmod_inv (j := 1) hℓ1 (x := 1) (by simpa using hn1)
    have ha_n_odd : Odd (a * (n : ℤ) + k) := by
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hlin
      exact ⟨-q, by linarith⟩
    refine quadValSeq_eq_zero_of_odd ?_
    have hkac : k ^ 2 - a * c = (2 : ℤ) ^ (2 * (ℓ - 1)) * Δ := by
      have h4 : 4 * (k ^ 2 - a * c) = 4 * (4 ^ (ℓ - 1) * Δ) := by
        calc
          4 * (k ^ 2 - a * c) = b ^ 2 - 4 * a * c := by rw [hb]; ring
          _ = 4 ^ ℓ * Δ := hdisc
          _ = 4 ^ ((ℓ - 1) + 1) * Δ := by rw [Nat.sub_add_cancel hℓ1]
          _ = 4 * (4 ^ (ℓ - 1) * Δ) := by rw [pow_succ']; ring
      have hk : k ^ 2 - a * c = 4 ^ (ℓ - 1) * Δ := mul_left_cancel₀ (by norm_num) h4
      rw [hk, show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]
    have hkac_even : Even (k ^ 2 - a * c) := by
      rw [hkac]
      have hexp : 2 * (ℓ - 1) = (2 * (ℓ - 1) - 1) + 1 := by omega
      rw [hexp, pow_succ']
      exact ⟨(2 : ℤ) ^ (2 * (ℓ - 1) - 1) * Δ, by ring⟩
    obtain ⟨t, ht⟩ := ha_n_odd
    obtain ⟨u, hu⟩ := hkac_even
    have hmul_odd : Odd (a * quadEval a b c (n : ℤ)) := by
      rw [quadEval_completing_square hb, ht, hu]
      exact ⟨2 * t ^ 2 + 2 * t - u, by ring⟩
    rcases Int.even_or_odd (quadEval a b c (n : ℤ)) with ⟨w, hw⟩ | he_odd
    · exfalso
      obtain ⟨v, hv⟩ := hmul_odd
      obtain ⟨s, rfl⟩ := ha
      have h2 : (2 * s + 1) * (w + w) = 2 * v + 1 := by rw [← hw, hv]
      have h2' : 2 * ((2 * s + 1) * w - v) = 1 := by linarith
      omega
    · exact he_odd
  · intro i hi hil hni
    have hlin : a * (n : ℤ) + k ≡ (2 : ℤ) ^ (i - 1) [ZMOD (2 : ℤ) ^ i] :=
      hmod_inv (j := i) hil.le (x := (2 : ℤ) ^ (i - 1)) hni
    have hpow : (2 : ℤ) ^ i = (2 : ℤ) ^ (i - 1) * 2 := by
      calc
        (2 : ℤ) ^ i = (2 : ℤ) ^ ((i - 1) + 1) := by rw [Nat.sub_add_cancel (by omega)]
        _ = (2 : ℤ) ^ (i - 1) * 2 := pow_succ _ _
    have hprev : (2 : ℤ) ^ (i - 1) ∣ a * (n : ℤ) + k := by
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hlin
      refine ⟨1 - 2 * q, ?_⟩
      rw [hpow] at hq
      linarith
    have hndvd : ¬ ((2 : ℤ) ^ i ∣ a * (n : ℤ) + k) := by
      intro hdiv
      have hdiff : (2 : ℤ) ^ (i - 1) ≡ 0 [ZMOD (2 : ℤ) ^ i] :=
        hlin.symm.trans (Int.modEq_zero_iff_dvd.mpr hdiv)
      obtain ⟨q, hq⟩ := Int.modEq_zero_iff_dvd.mp hdiff
      have hpos : (0 : ℤ) < (2 : ℤ) ^ (i - 1) := by positivity
      have heq : (2 : ℤ) ^ (i - 1) * 1 = (2 : ℤ) ^ (i - 1) * (2 * q) := by
        calc
          (2 : ℤ) ^ (i - 1) * 1 = (2 : ℤ) ^ i * q := by linarith
          _ = (2 : ℤ) ^ (i - 1) * (2 * q) := by rw [hpow]; ring
      have h2q := mul_left_cancel₀ hpos.ne' heq
      omega
    exact (quadValSeq_of_mod_two_pow_eq_half ha hb hℓ (by omega) hil hdisc).1 hprev hndvd
  · intro hn_half
    have hlin : a * (n : ℤ) + k ≡ (2 : ℤ) ^ (ℓ - 1) [ZMOD (2 : ℤ) ^ ℓ] :=
      hmod_inv (j := ℓ) le_rfl (x := (2 : ℤ) ^ (ℓ - 1)) hn_half
    have hpow : (2 : ℤ) ^ ℓ = (2 : ℤ) ^ (ℓ - 1) * 2 := by
      calc
        (2 : ℤ) ^ ℓ = (2 : ℤ) ^ ((ℓ - 1) + 1) := by rw [Nat.sub_add_cancel hℓ1]
        _ = (2 : ℤ) ^ (ℓ - 1) * 2 := pow_succ _ _
    have hprev : (2 : ℤ) ^ (ℓ - 1) ∣ a * (n : ℤ) + k := by
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hlin
      refine ⟨1 - 2 * q, ?_⟩
      rw [hpow] at hq
      linarith
    have hndvd : ¬ ((2 : ℤ) ^ ℓ ∣ a * (n : ℤ) + k) := by
      intro hdiv
      have hdiff : (2 : ℤ) ^ (ℓ - 1) ≡ 0 [ZMOD (2 : ℤ) ^ ℓ] :=
        hlin.symm.trans (Int.modEq_zero_iff_dvd.mpr hdiv)
      obtain ⟨q, hq⟩ := Int.modEq_zero_iff_dvd.mp hdiff
      have hpos : (0 : ℤ) < (2 : ℤ) ^ (ℓ - 1) := by positivity
      have heq : (2 : ℤ) ^ (ℓ - 1) * 1 = (2 : ℤ) ^ (ℓ - 1) * (2 * q) := by
        calc
          (2 : ℤ) ^ (ℓ - 1) * 1 = (2 : ℤ) ^ ℓ * q := by linarith
          _ = (2 : ℤ) ^ (ℓ - 1) * (2 * q) := by rw [hpow]; ring
      have h2q := mul_left_cancel₀ hpos.ne' heq
      omega
    exact quadValSeq_level_ell_of_not_dvd ha hb hℓ1 hdisc hΔ hprev hndvd
  · intro hn_full
    have hlin : a * (n : ℤ) + k ≡ (2 : ℤ) ^ ℓ [ZMOD (2 : ℤ) ^ ℓ] :=
      hmod_inv (j := ℓ) le_rfl (x := (2 : ℤ) ^ ℓ) hn_full
    have hdvd : (2 : ℤ) ^ ℓ ∣ a * (n : ℤ) + k := by
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hlin
      exact ⟨1 - q, by linarith⟩
    have hres := quadValSeq_level_ell_of_dvd ha hb hℓ1 hdisc hΔ hdvd
    exact ⟨hres.2, hres.1⟩

/-- Every $n \in \mathbb{N}$ satisfies at least one of the congruence conditions of `finCor`
(and at most one, making the piecewise closed-form valuation table a partition of $\mathbb{N}$). -/
theorem finCor_exhaustive_cases {a k aInv : ℤ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (haInv : a * aInv ≡ 1 [ZMOD (2 : ℤ) ^ ℓ]) (n : ℕ) :
    ((n : ℤ) ≡ aInv * (1 - k) [ZMOD 2]) ∨
      (∃ i : ℕ, 2 ≤ i ∧ i < ℓ ∧
        ((n : ℤ) ≡ aInv * ((2 : ℤ) ^ (i - 1) - k) [ZMOD (2 : ℤ) ^ i])) ∨
      ((n : ℤ) ≡ aInv * ((2 : ℤ) ^ (ℓ - 1) - k) [ZMOD (2 : ℤ) ^ ℓ]) ∨
      ((n : ℤ) ≡ aInv * ((2 : ℤ) ^ ℓ - k) [ZMOD (2 : ℤ) ^ ℓ]) := by
  have hpow_dvd_ell : ∀ j : ℕ, j ≤ ℓ → (2 : ℤ) ^ j ∣ (2 : ℤ) ^ ℓ := fun j hj ↦ pow_dvd_pow 2 hj
  have hlin_iff : ∀ {j : ℕ} (hj : j ≤ ℓ) (x : ℤ),
      ((n : ℤ) ≡ aInv * (x - k) [ZMOD (2 : ℤ) ^ j]) ↔
        a * (n : ℤ) + k ≡ x [ZMOD (2 : ℤ) ^ j] := by
    intro j hj x
    have haInv_j : a * aInv ≡ 1 [ZMOD (2 : ℤ) ^ j] := Int.ModEq.of_dvd (hpow_dvd_ell j hj) haInv
    constructor
    · intro hmod
      calc
        a * (n : ℤ) + k ≡ a * (aInv * (x - k)) + k [ZMOD (2 : ℤ) ^ j] :=
          (hmod.mul_left a).add_right k
        _ = (a * aInv) * (x - k) + k := by ring
        _ ≡ 1 * (x - k) + k [ZMOD (2 : ℤ) ^ j] := (haInv_j.mul_right (x - k)).add_right k
        _ = x := by ring
    · intro hmod
      calc
        (n : ℤ) = 1 * (n : ℤ) := (one_mul _).symm
        _ ≡ (aInv * a) * (n : ℤ) [ZMOD (2 : ℤ) ^ j] := by
          simpa [mul_comm] using haInv_j.symm.mul_right (n : ℤ)
        _ = aInv * ((a * (n : ℤ) + k) - k) := by ring
        _ ≡ aInv * (x - k) [ZMOD (2 : ℤ) ^ j] := (hmod.sub_right k).mul_left aInv
  by_cases hfull : (2 : ℤ) ^ ℓ ∣ a * (n : ℤ) + k
  · right; right; right
    rw [hlin_iff le_rfl]
    obtain ⟨q, hq⟩ := hfull
    exact Int.modEq_iff_dvd.mpr ⟨1 - q, by linarith⟩
  · have hex_not : ∃ i : ℕ, 1 ≤ i ∧ i ≤ ℓ ∧ ¬ ((2 : ℤ) ^ i ∣ a * (n : ℤ) + k) :=
      ⟨ℓ, by omega, le_rfl, hfull⟩
    classical
    let i := Nat.find hex_not
    have hi_spec := Nat.find_spec hex_not
    have hi1 : 1 ≤ i := hi_spec.1
    have hil : i ≤ ℓ := hi_spec.2.1
    have hindvd : ¬ ((2 : ℤ) ^ i ∣ a * (n : ℤ) + k) := hi_spec.2.2
    have hpow_i : (2 : ℤ) ^ i = (2 : ℤ) ^ (i - 1) * 2 := by
      calc
        (2 : ℤ) ^ i = (2 : ℤ) ^ ((i - 1) + 1) := by rw [Nat.sub_add_cancel hi1]
        _ = (2 : ℤ) ^ (i - 1) * 2 := pow_succ _ _
    have hprev_dvd : (2 : ℤ) ^ (i - 1) ∣ a * (n : ℤ) + k := by
      rcases eq_or_lt_of_le hi1 with hi_eq1 | hgt
      · rw [← hi_eq1]
        simp
      · by_contra hnot
        have hle := Nat.find_min' hex_not ⟨by omega, by omega, hnot⟩
        omega
    obtain ⟨u, hu⟩ := hprev_dvd
    have hu_odd : Odd u := by
      rw [← Int.not_even_iff_odd]
      rintro ⟨t, rfl⟩
      apply hindvd
      refine ⟨t, ?_⟩
      rw [hu, hpow_i]
      ring
    have hlin_pow : a * (n : ℤ) + k ≡ (2 : ℤ) ^ (i - 1) [ZMOD (2 : ℤ) ^ i] := by
      obtain ⟨t, rfl⟩ := hu_odd
      refine Int.modEq_iff_dvd.mpr ⟨-t, ?_⟩
      rw [hu, hpow_i]
      ring
    rcases eq_or_lt_of_le hi1 with hi_eq1 | hgt1
    · left
      have h1 : ((n : ℤ) ≡ aInv * ((2 : ℤ) ^ (1 - 1) - k) [ZMOD (2 : ℤ) ^ 1]) := by
        rw [← hi_eq1] at hlin_pow
        exact (hlin_iff (by omega : 1 ≤ ℓ) _).mpr hlin_pow
      simpa using h1
    · rcases eq_or_lt_of_le hil with hi_eq_ell | hlt_ell
      · right; right; left
        rw [hi_eq_ell] at hlin_pow
        exact (hlin_iff le_rfl _).mpr hlin_pow
      · right; left
        exact ⟨i, hgt1, hlt_ell, (hlin_iff hil _).mpr hlin_pow⟩

end TypeEllOne

end Papers.arxiv_2012_10332

