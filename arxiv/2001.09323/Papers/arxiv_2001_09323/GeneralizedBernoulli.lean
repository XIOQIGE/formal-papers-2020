module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Redha Chellal, Farid Bencherif, Mohamed
   Mehbali, "Identity for generalized Bernoulli polynomials", arXiv:2001.09323,
   https://arxiv.org/abs/2001.09323v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.UmbralCalculus.Sheffer
public import PaperLib.NumberTheory.BernoulliPolynomial.DiscreteAntidifference
public import PaperLib.NumberTheory.BernoulliPolynomial.HigherOrderBernoulli
public import TauCeti.RingTheory.PowerSeries.Log

/-!
# Generalized Bernoulli Polynomials and Umbral Operators

This module formalizes the foundational definitions, formal generating series, Appell sequence
identities, umbral operators, and classical Bernoulli specializations from Sections 1 and 2 of
Redha Chellal, Farid Bencherif, and Mohamed Mehbali, *"Une identité pour les polynômes de
Bernoulli généralisés"* (`arXiv:2001.09323v1`), proved under standard Lean axioms:

* **Formal complex-power Bernoulli series and generalized Bernoulli polynomials**: the formal
  exponential-logarithmic series `bernoulliPowerSeriesPow α` representing
  $\bigl(\frac{t}{e^t - 1}\bigr)^{\alpha} \in \mathbb{C}\llbracket t \rrbracket$ for arbitrary
  $\alpha \in \mathbb{C}$, its equivalence with `PowerSeries.binomialSeries`, the generalized
  Bernoulli polynomials `genBernoulliPoly α n` in $\mathbb{C}[X]$, the generalized Bernoulli
  numbers `genBernoulliNum α n = (genBernoulliPoly α n).eval 0`, the bilateral alternating sums
  `bernoulliSum α n ℓ r x y z`, and their specializations to $\alpha = 0$, $\alpha = 1$, and
  natural-number orders $\alpha = k \in \mathbb{N}$;
* **Appell sequence structure and polynomial identities**: the Appell sequence property
  `isAppellSequence_genBernoulliPoly`, the derivative law, the order-addition and binomial
  translation formulas, the unit forward-difference relation, and the reflection symmetry
  $B_n^{(\alpha)}(\alpha - x) = (-1)^n B_n^{(\alpha)}(x)$;
* **Umbral operators on $\mathbb{C}[X]$**: the $\mathbb{C}$-linear endomorphism
  `umbralBernoulliOp γ` sending $X^n \mapsto B_n^{(\gamma)}(X)$, its action on shifted powers
  $(X + \gamma)^n$, and its commutation and intertwining identities with formal differentiation
  and unit forward difference;
* **Classical Bernoulli identities**: the recurrence, parity sign, and odd-index vanishing laws
  for classical Bernoulli numbers, together with the corrected binomial-sum identity for classical
  Bernoulli polynomials.

## Main declarations

- `Papers.arxiv_2001_09323.bernoulliPowerSeries_mul_exp_sub_one_complex`,
  `Papers.arxiv_2001_09323.bernoulliPowerSeriesPow`,
  `Papers.arxiv_2001_09323.bernoulliPowerSeriesPow_def`,
  `Papers.arxiv_2001_09323.constantCoeff_bernoulliPowerSeriesPow`,
  `Papers.arxiv_2001_09323.logOf_bernoulliPowerSeriesPow`,
  `Papers.arxiv_2001_09323.bernoulliPowerSeriesPow_zero`,
  `Papers.arxiv_2001_09323.bernoulliPowerSeriesPow_one`,
  `Papers.arxiv_2001_09323.bernoulliPowerSeriesPow_add`,
  `Papers.arxiv_2001_09323.bernoulliPowerSeriesPow_neg_mul_cancel`,
  `Papers.arxiv_2001_09323.bernoulliPowerSeriesPow_mul_neg_cancel`,
  `Papers.arxiv_2001_09323.bernoulliPowerSeriesPow_natCast`,
  `Papers.arxiv_2001_09323.bernoulliPowerSeriesPow_eq_subst_binomialSeries`: formal complex
  powers of the Bernoulli generating series and their algebraic laws.
- `Papers.arxiv_2001_09323.genBernoulliPoly`, `Papers.arxiv_2001_09323.genBernoulliPoly_def`,
  `Papers.arxiv_2001_09323.genBernoulliNum`, `Papers.arxiv_2001_09323.genBernoulliNum_def`,
  `Papers.arxiv_2001_09323.eval_zero_genBernoulliPoly`,
  `Papers.arxiv_2001_09323.genBernoulliNum_eq_factorial_mul_coeff`,
  `Papers.arxiv_2001_09323.coeff_bernoulliPowerSeriesPow`,
  `Papers.arxiv_2001_09323.genBernoulliPoly_eq_sum`,
  `Papers.arxiv_2001_09323.eval_genBernoulliPoly`,
  `Papers.arxiv_2001_09323.genBernoulliPoly_generating_series`,
  `Papers.arxiv_2001_09323.genBernoulliPoly_zero_left`,
  `Papers.arxiv_2001_09323.genBernoulliNum_zero_left`,
  `Papers.arxiv_2001_09323.genBernoulliPoly_one_left`,
  `Papers.arxiv_2001_09323.eval_genBernoulliPoly_one_left`,
  `Papers.arxiv_2001_09323.genBernoulliNum_one_left`,
  `Papers.arxiv_2001_09323.genBernoulliPoly_natCast_left`,
  `Papers.arxiv_2001_09323.genBernoulliNum_natCast_left`: generalized Bernoulli polynomials and
  numbers of complex order $\alpha \in \mathbb{C}$, explicit expansions, and specializations.
- `Papers.arxiv_2001_09323.bernoulliSum`, `Papers.arxiv_2001_09323.bernoulliSum_def`,
  `Papers.arxiv_2001_09323.bernoulliSum_one_eq`,
  `Papers.arxiv_2001_09323.bernoulliSum_zero_zero_eq`,
  `Papers.arxiv_2001_09323.bernoulliSum_one_zero_zero_eq`: the bilateral sum
  $S_{n,\ell,r}^{(\alpha)}(x, y, z)$.
- `Papers.arxiv_2001_09323.isAppellSequence_genBernoulliPoly`,
  `Papers.arxiv_2001_09323.genBernoulliPoly_zero_right`,
  `Papers.arxiv_2001_09323.genBernoulliNum_zero_right`,
  `Papers.arxiv_2001_09323.derivative_genBernoulliPoly`,
  `Papers.arxiv_2001_09323.derivative_genBernoulliPoly_of_pos`,
  `Papers.arxiv_2001_09323.eval_genBernoulliPoly_add_order`,
  `Papers.arxiv_2001_09323.eval_genBernoulliPoly_add`,
  `Papers.arxiv_2001_09323.genBernoulliPoly_comp_X_add_C`,
  `Papers.arxiv_2001_09323.eval_genBernoulliPoly_add_one_sub`,
  `Papers.arxiv_2001_09323.fwdDiffLinearMap_genBernoulliPoly`,
  `Papers.arxiv_2001_09323.eval_genBernoulliPoly_sub`,
  `Papers.arxiv_2001_09323.genBernoulliPoly_comp_C_sub_X`: Appell, translation, forward
  difference, and reflection identities.
- `Papers.arxiv_2001_09323.id_X_pow`, `Papers.arxiv_2001_09323.fwdDiffLinearMap_X_pow`,
  `Papers.arxiv_2001_09323.umbralBernoulliOp`,
  `Papers.arxiv_2001_09323.umbralBernoulliOp_def`,
  `Papers.arxiv_2001_09323.umbralBernoulliOp_monomial`,
  `Papers.arxiv_2001_09323.umbralBernoulliOp_X_pow`,
  `Papers.arxiv_2001_09323.umbralBernoulliOp_C`,
  `Papers.arxiv_2001_09323.umbralBernoulliOp_one`,
  `Papers.arxiv_2001_09323.umbralBernoulliOp_X`,
  `Papers.arxiv_2001_09323.umbralBernoulliOp_zero`,
  `Papers.arxiv_2001_09323.umbralBernoulliOp_X_add_C_pow`,
  `Papers.arxiv_2001_09323.eval_umbralBernoulliOp_X_add_C_pow`,
  `Papers.arxiv_2001_09323.derivative_comp_umbralBernoulliOp`,
  `Papers.arxiv_2001_09323.derivative_umbralBernoulliOp_apply`,
  `Papers.arxiv_2001_09323.umbralBernoulliOp_comp_fwdDiffLinearMap`,
  `Papers.arxiv_2001_09323.umbralBernoulliOp_fwdDiffLinearMap_apply`: umbral operators on
  $\mathbb{C}[X]$ and their operator relations.
- `Papers.arxiv_2001_09323.sum_choose_bernoulli_eq`,
  `Papers.arxiv_2001_09323.neg_one_pow_mul_bernoulli_eq`,
  `Papers.arxiv_2001_09323.bernoulli_two_mul_add_one_eq_zero`,
  `Papers.arxiv_2001_09323.sum_choose_aeval_bernoulli_eq`,
  `Papers.arxiv_2001_09323.counterexample_sum_choose_bernoulli_poly_printed`: classical Bernoulli
  number and polynomial relations.

## Source correspondence

Source file: `An_identity_for_generalized_bernoulli_polynomials.tex`
(`arXiv:2001.09323v1`):

- Section 1,  (lines 90–101): `bernoulliPowerSeries_mul_exp_sub_one_complex`,
  `bernoulliPowerSeriesPow`, `bernoulliPowerSeriesPow_eq_subst_binomialSeries`, `genBernoulliPoly`,
  `genBernoulliPoly_eq_sum`, `eval_genBernoulliPoly`, `genBernoulliPoly_generating_series`.
- Section 1,  (lines 102–109): `genBernoulliNum`, `eval_zero_genBernoulliPoly`,
  `genBernoulliPoly_zero_left`, `genBernoulliNum_zero_left`, `genBernoulliPoly_one_left`,
  `eval_genBernoulliPoly_one_left`, `genBernoulliNum_one_left`, `genBernoulliPoly_natCast_left`,
  `genBernoulliNum_natCast_left`.
- Section 1,  (lines 110–118): `bernoulliSum`, `bernoulliSum_def`,
  `bernoulliSum_one_eq`, `bernoulliSum_zero_zero_eq`, `bernoulliSum_one_zero_zero_eq`.
- Section 2, operators $I$ and $\Delta$ (lines 172–180) and Appell property (line 182):
  `id_X_pow`, `fwdDiffLinearMap_X_pow`, `isAppellSequence_genBernoulliPoly`.
- Section 2,  (lines 186–190): `genBernoulliPoly_zero_right`,
  `genBernoulliNum_zero_right`, `derivative_genBernoulliPoly`,
  `derivative_genBernoulliPoly_of_pos`.
- Section 2,  (lines 191–194): `eval_genBernoulliPoly_add_order`,
  `eval_genBernoulliPoly_add`, `genBernoulliPoly_comp_X_add_C`.
- Section 2,  (lines 196–199): `eval_genBernoulliPoly_add_one_sub`,
  `fwdDiffLinearMap_genBernoulliPoly`.
- Section 2,  (lines 200–203): `eval_genBernoulliPoly_sub`,
  `genBernoulliPoly_comp_C_sub_X`.
- Section 2, operator $\Omega_{\gamma}$ (lines 205–224): `umbralBernoulliOp`,
  `umbralBernoulliOp_X_pow`, `umbralBernoulliOp_zero`.
- Section 2, Lemme 1 (, , lines 226–244):
  `umbralBernoulliOp_X_add_C_pow`, `eval_umbralBernoulliOp_X_add_C_pow`.
- Section 2, Lemme 2 (, , , lines 249–292):
  `derivative_comp_umbralBernoulliOp`, `derivative_umbralBernoulliOp_apply`,
  `umbralBernoulliOp_comp_fwdDiffLinearMap`, `umbralBernoulliOp_fwdDiffLinearMap_apply`.
- Section 2, , ,  (lines 294–308):
  `sum_choose_bernoulli_eq`, `neg_one_pow_mul_bernoulli_eq`,
  `bernoulli_two_mul_add_one_eq_zero`.
- Section 2, unnumbered display on line 313: `sum_choose_aeval_bernoulli_eq`,
  `counterexample_sum_choose_bernoulli_poly_printed`.

## Formalization Notes

In Section 2, line 313 of `arXiv:2001.09323v1`, the unnumbered display recalling the classical
Bernoulli polynomial binomial sum writes $\sum_{k=0}^n \binom{n}{k} B_k(x) = B_n(x) + x^n$.
Expanding $(e^t - 1) \sum_{n=0}^{\infty} B_n(x) t^n / n! = t e^{tx}$ yields $n x^{n-1}$ rather
than $x^n$ for the difference $B_n(x + 1) - B_n(x) = \sum_{k=0}^{n-1} \binom{n}{k} B_k(x)$, so the
exact identity is $\sum_{k=0}^n \binom{n}{k} B_k(x) = B_n(x) + n x^{n-1}$
(`sum_choose_aeval_bernoulli_eq`), whereas the printed $+ x^n$ term disagrees already at
$n = 1, x = 2$ (`counterexample_sum_choose_bernoulli_poly_printed`). This remark in Section 2 is
not invoked in the proofs of the main results in Section 4.
-/

@[expose] public section

namespace Papers.arxiv_2001_09323

open Finset
open PaperLib

/-! ### 1. Formal complex-power Bernoulli series and generalized Bernoulli polynomials -/

private lemma constantCoeff_bernoulliPowerSeries_complex :
    PowerSeries.constantCoeff (bernoulliPowerSeries ℂ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, bernoulliPowerSeries, PowerSeries.coeff_mk]
  simp

private lemma constantCoeff_smul_logOf_bernoulli (α : ℂ) :
    PowerSeries.constantCoeff (α • PowerSeries.logOf (bernoulliPowerSeries ℂ)) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_smul,
    PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.constantCoeff_logOf constantCoeff_bernoulliPowerSeries_complex, smul_zero]

private lemma algebraMap_inv_factorial_mul_complex (n : ℕ) :
    algebraMap ℚ ℂ (1 / (n.factorial : ℚ)) * (n.factorial : ℂ) = 1 := by
  rw [← map_natCast (algebraMap ℚ ℂ) n.factorial, ← map_mul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]

/-- Formal quotient characterization of the Bernoulli power series over $\mathbb{C}$:
`bernoulliPowerSeries ℂ * (PowerSeries.exp ℂ - 1) = PowerSeries.X`. -/
theorem bernoulliPowerSeries_mul_exp_sub_one_complex :
    bernoulliPowerSeries ℂ * (PowerSeries.exp ℂ - 1) = PowerSeries.X :=
  bernoulliPowerSeries_mul_exp_sub_one ℂ

/-- Formal complex power $\bigl(\frac{t}{e^t - 1}\bigr)^{\alpha} \in \mathbb{C}\llbracket t
\rrbracket$ of the Bernoulli generating series for $\alpha \in \mathbb{C}$, defined by
$\exp\bigl(\alpha \log(B_{\mathbb{C}}(t))\bigr)$ where $B_{\mathbb{C}}(0) = 1$. -/
noncomputable def bernoulliPowerSeriesPow (α : ℂ) : PowerSeries ℂ :=
  (PowerSeries.exp ℂ).subst (α • PowerSeries.logOf (bernoulliPowerSeries ℂ))

/-- Definitional unfolding of `bernoulliPowerSeriesPow`. -/
theorem bernoulliPowerSeriesPow_def (α : ℂ) :
    bernoulliPowerSeriesPow α =
      (PowerSeries.exp ℂ).subst (α • PowerSeries.logOf (bernoulliPowerSeries ℂ)) := rfl

/-- For every $\alpha \in \mathbb{C}$, the constant coefficient of `bernoulliPowerSeriesPow α` is
$1$. -/
@[simp, grind =]
theorem constantCoeff_bernoulliPowerSeriesPow (α : ℂ) :
    PowerSeries.constantCoeff (bernoulliPowerSeriesPow α) = 1 := by
  rw [bernoulliPowerSeriesPow_def,
    PowerSeries.constantCoeff_subst_exp (constantCoeff_smul_logOf_bernoulli α)]

/-- The formal logarithm of `bernoulliPowerSeriesPow α` is $\alpha \log(B_{\mathbb{C}}(t))$. -/
@[simp, grind =]
theorem logOf_bernoulliPowerSeriesPow (α : ℂ) :
    PowerSeries.logOf (bernoulliPowerSeriesPow α) =
      α • PowerSeries.logOf (bernoulliPowerSeries ℂ) := by
  rw [bernoulliPowerSeriesPow_def,
    PowerSeries.logOf_subst_exp (constantCoeff_smul_logOf_bernoulli α)]

/-- At exponent $\alpha = 0$, `bernoulliPowerSeriesPow 0` equals $1$. -/
@[simp, grind =]
theorem bernoulliPowerSeriesPow_zero : bernoulliPowerSeriesPow 0 = 1 := by
  rw [← PowerSeries.logOf_inj (constantCoeff_bernoulliPowerSeriesPow 0) (by simp)]
  simp

/-- At exponent $\alpha = 1$, `bernoulliPowerSeriesPow 1` recovers `bernoulliPowerSeries ℂ`. -/
@[simp, grind =]
theorem bernoulliPowerSeriesPow_one : bernoulliPowerSeriesPow 1 = bernoulliPowerSeries ℂ := by
  rw [← PowerSeries.logOf_inj (constantCoeff_bernoulliPowerSeriesPow 1)
    constantCoeff_bernoulliPowerSeries_complex]
  simp

/-- Exponent-addition law for `bernoulliPowerSeriesPow`: for all $\alpha, \beta \in \mathbb{C}$,
`bernoulliPowerSeriesPow (α + β) = bernoulliPowerSeriesPow α * bernoulliPowerSeriesPow β`. -/
theorem bernoulliPowerSeriesPow_add (α β : ℂ) :
    bernoulliPowerSeriesPow (α + β) =
      bernoulliPowerSeriesPow α * bernoulliPowerSeriesPow β := by
  have hmul : PowerSeries.constantCoeff
      (bernoulliPowerSeriesPow α * bernoulliPowerSeriesPow β) = 1 := by simp
  rw [← PowerSeries.logOf_inj (constantCoeff_bernoulliPowerSeriesPow (α + β)) hmul,
    PowerSeries.logOf_mul (constantCoeff_bernoulliPowerSeriesPow α)
      (constantCoeff_bernoulliPowerSeriesPow β),
    logOf_bernoulliPowerSeriesPow, logOf_bernoulliPowerSeriesPow,
    logOf_bernoulliPowerSeriesPow, add_smul]

/-- Multiplicative inverse identity `bernoulliPowerSeriesPow (-α) * bernoulliPowerSeriesPow α = 1`.
-/
theorem bernoulliPowerSeriesPow_neg_mul_cancel (α : ℂ) :
    bernoulliPowerSeriesPow (-α) * bernoulliPowerSeriesPow α = 1 := by
  rw [← bernoulliPowerSeriesPow_add, neg_add_cancel, bernoulliPowerSeriesPow_zero]

/-- Multiplicative inverse identity `bernoulliPowerSeriesPow α * bernoulliPowerSeriesPow (-α) = 1`.
-/
theorem bernoulliPowerSeriesPow_mul_neg_cancel (α : ℂ) :
    bernoulliPowerSeriesPow α * bernoulliPowerSeriesPow (-α) = 1 := by
  rw [← bernoulliPowerSeriesPow_add, add_neg_cancel, bernoulliPowerSeriesPow_zero]

/-- For every natural number $k \in \mathbb{N}$, `bernoulliPowerSeriesPow (k : ℂ)` agrees with the
ordinary $k$-th power `bernoulliPowerSeries ℂ ^ k`. -/
@[simp, grind =]
theorem bernoulliPowerSeriesPow_natCast (k : ℕ) :
    bernoulliPowerSeriesPow (k : ℂ) = bernoulliPowerSeries ℂ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, bernoulliPowerSeriesPow_add, ih, bernoulliPowerSeriesPow_one, pow_succ]

/-- Equivalence of `bernoulliPowerSeriesPow α` with substituting `bernoulliPowerSeries ℂ - 1` into
the formal binomial series $(1 + X)^{\alpha}$. -/
theorem bernoulliPowerSeriesPow_eq_subst_binomialSeries (α : ℂ) :
    bernoulliPowerSeriesPow α =
      (PowerSeries.binomialSeries ℂ α).subst (bernoulliPowerSeries ℂ - 1) := by
  have hL : PowerSeries.HasSubst (PowerSeries.C α * PowerSeries.log ℂ) :=
    PowerSeries.HasSubst.log.mul_right
  have hU : PowerSeries.HasSubst (bernoulliPowerSeries ℂ - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero'
      (by simp [constantCoeff_bernoulliPowerSeries_complex])
  rw [← PowerSeries.subst_exp_C_mul_log α, PowerSeries.subst_comp_subst_apply hL hU,
    ← PowerSeries.smul_eq_C_mul, PowerSeries.subst_smul hU, ← PowerSeries.logOf_eq,
    ← bernoulliPowerSeriesPow_def]

/-- The generalized Bernoulli polynomial $B_n^{(\alpha)}(X) \in \mathbb{C}[X]$ of complex order
$\alpha \in \mathbb{C}$ and degree index $n \in \mathbb{N}$, extracted directly as $n!$ times the
$n$-th coefficient of $\bigl(\frac{t}{e^t - 1}\bigr)^{\alpha} e^{tX} \in
(\mathbb{C}[X])\llbracket t \rrbracket$. -/
noncomputable def genBernoulliPoly (α : ℂ) (n : ℕ) : Polynomial ℂ :=
  (n.factorial : ℂ) • PowerSeries.coeff n
    (PowerSeries.map Polynomial.C (bernoulliPowerSeriesPow α) *
      PowerSeries.rescale Polynomial.X (PowerSeries.exp (Polynomial ℂ)))

/-- Definitional formula for `genBernoulliPoly`. -/
theorem genBernoulliPoly_def (α : ℂ) (n : ℕ) :
    genBernoulliPoly α n =
      (n.factorial : ℂ) • PowerSeries.coeff n
        (PowerSeries.map Polynomial.C (bernoulliPowerSeriesPow α) *
          PowerSeries.rescale Polynomial.X (PowerSeries.exp (Polynomial ℂ))) := rfl

/-- The generalized Bernoulli number $B_n^{(\alpha)} = B_n^{(\alpha)}(0) \in \mathbb{C}$ of complex
order $\alpha \in \mathbb{C}$ and index $n \in \mathbb{N}$. -/
noncomputable def genBernoulliNum (α : ℂ) (n : ℕ) : ℂ :=
  (genBernoulliPoly α n).eval 0

/-- Definitional formula `genBernoulliNum α n = (genBernoulliPoly α n).eval 0`. -/
theorem genBernoulliNum_def (α : ℂ) (n : ℕ) :
    genBernoulliNum α n = (genBernoulliPoly α n).eval 0 := rfl

/-- Evaluating `genBernoulliPoly α n` at $0$ yields `genBernoulliNum α n`. -/
@[simp, grind =]
theorem eval_zero_genBernoulliPoly (α : ℂ) (n : ℕ) :
    (genBernoulliPoly α n).eval 0 = genBernoulliNum α n := rfl

private lemma genBernoulliPoly_eq_sum_coeff (α : ℂ) (n : ℕ) :
    genBernoulliPoly α n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose k : ℂ) *
          ((k.factorial : ℂ) * PowerSeries.coeff k (bernoulliPowerSeriesPow α))) *
          Polynomial.X ^ (n - k) := by
  rw [genBernoulliPoly_def, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    IsScalarTower.algebraMap_apply ℚ ℂ (Polynomial ℂ), Polynomial.algebraMap_eq,
    Algebra.smul_def, Polynomial.algebraMap_eq]
  have hch : (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) =
      (n.factorial : ℂ) := mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hfac : (n.factorial : ℂ) * algebraMap ℚ ℂ (1 / ((n - k).factorial : ℚ)) =
      (n.choose k : ℂ) * (k.factorial : ℂ) := by
    have hinv : algebraMap ℚ ℂ (1 / ((n - k).factorial : ℚ)) * ((n - k).factorial : ℂ) = 1 :=
      algebraMap_inv_factorial_mul_complex (n - k)
    calc
      (n.factorial : ℂ) * algebraMap ℚ ℂ (1 / ((n - k).factorial : ℚ))
          = ((n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ)) *
              algebraMap ℚ ℂ (1 / ((n - k).factorial : ℚ)) := by rw [hch]
      _ = (n.choose k : ℂ) * (k.factorial : ℂ) *
            (algebraMap ℚ ℂ (1 / ((n - k).factorial : ℚ)) * ((n - k).factorial : ℂ)) := by ring
      _ = (n.choose k : ℂ) * (k.factorial : ℂ) := by rw [hinv, mul_one]
  calc
    Polynomial.C (n.factorial : ℂ) *
        (Polynomial.C (PowerSeries.coeff k (bernoulliPowerSeriesPow α)) *
          (Polynomial.X ^ (n - k) *
            Polynomial.C (algebraMap ℚ ℂ (1 / ((n - k).factorial : ℚ)))))
        = (Polynomial.C (n.factorial : ℂ) *
            Polynomial.C (algebraMap ℚ ℂ (1 / ((n - k).factorial : ℚ))) *
            Polynomial.C (PowerSeries.coeff k (bernoulliPowerSeriesPow α))) *
            Polynomial.X ^ (n - k) := by ring
    _ = Polynomial.C ((n.factorial : ℂ) * algebraMap ℚ ℂ (1 / ((n - k).factorial : ℚ)) *
          PowerSeries.coeff k (bernoulliPowerSeriesPow α)) * Polynomial.X ^ (n - k) := by
          rw [← map_mul, ← map_mul]
    _ = Polynomial.C ((n.choose k : ℂ) *
          ((k.factorial : ℂ) * PowerSeries.coeff k (bernoulliPowerSeriesPow α))) *
          Polynomial.X ^ (n - k) := by rw [hfac, mul_assoc]

/-- Coefficient formula for `genBernoulliNum α n`:
$B_n^{(\alpha)} = n!\, [t^n]\bigl(\bigl(\frac{t}{e^t - 1}\bigr)^{\alpha}\bigr)$. -/
theorem genBernoulliNum_eq_factorial_mul_coeff (α : ℂ) (n : ℕ) :
    genBernoulliNum α n =
      (n.factorial : ℂ) * PowerSeries.coeff n (bernoulliPowerSeriesPow α) := by
  rw [genBernoulliNum_def, genBernoulliPoly_eq_sum_coeff, Polynomial.eval_finsetSum,
    Finset.sum_eq_single n]
  · simp
  · intro k hk hkn
    have hlt : k < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkn
    simp [zero_pow (Nat.sub_ne_zero_of_lt hlt)]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot

/-- Recovering the $n$-th coefficient of `bernoulliPowerSeriesPow α` as $B_n^{(\alpha)} / n!$. -/
theorem coeff_bernoulliPowerSeriesPow (α : ℂ) (n : ℕ) :
    PowerSeries.coeff n (bernoulliPowerSeriesPow α) = genBernoulliNum α n / (n.factorial : ℂ) := by
  rw [genBernoulliNum_eq_factorial_mul_coeff,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Explicit monomial expansion of `genBernoulliPoly α n` in $\mathbb{C}[X]$:
$B_n^{(\alpha)}(X) = \sum_{k=0}^n \binom{n}{k} B_k^{(\alpha)} X^{n-k}$. -/
theorem genBernoulliPoly_eq_sum (α : ℂ) (n : ℕ) :
    genBernoulliPoly α n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose k : ℂ) * genBernoulliNum α k) * Polynomial.X ^ (n - k) := by
  rw [genBernoulliPoly_eq_sum_coeff]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← genBernoulliNum_eq_factorial_mul_coeff]

/-- Explicit binomial sum evaluation of `genBernoulliPoly α n` at $x \in \mathbb{C}$:
$B_n^{(\alpha)}(x) = \sum_{k=0}^n \binom{n}{k} B_k^{(\alpha)} x^{n-k}$. -/
theorem eval_genBernoulliPoly (α : ℂ) (n : ℕ) (x : ℂ) :
    (genBernoulliPoly α n).eval x =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * genBernoulliNum α k * x ^ (n - k) := by
  rw [genBernoulliPoly_eq_sum, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- Formal exponential generating series identity for `genBernoulliPoly α` evaluated at
$x \in \mathbb{C}$:
$\sum_{n=0}^{\infty} B_n^{(\alpha)}(x) \frac{t^n}{n!} =
\bigl(\frac{t}{e^t - 1}\bigr)^{\alpha} e^{tx}$ in $\mathbb{C}\llbracket t \rrbracket$. -/
theorem genBernoulliPoly_generating_series (α x : ℂ) :
    PowerSeries.mk (fun n ↦ (genBernoulliPoly α n).eval x / (n.factorial : ℂ)) =
      bernoulliPowerSeriesPow α * PowerSeries.rescale x (PowerSeries.exp ℂ) := by
  ext n
  rw [PowerSeries.coeff_mk, eval_genBernoulliPoly, Finset.sum_div, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_bernoulliPowerSeriesPow, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  have hch : (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) =
      (n.factorial : ℂ) := mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hmap : algebraMap ℚ ℂ (1 / ((n - k).factorial : ℚ)) =
      1 / ((n - k).factorial : ℂ) := by simp
  rw [hmap]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))]
  rw [← hch]
  ring

/-- At order $\alpha = 0$, $B_n^{(0)} = \delta_{n,0}$. -/
@[simp, grind =]
theorem genBernoulliNum_zero_left (n : ℕ) :
    genBernoulliNum 0 n = if n = 0 then 1 else 0 := by
  rw [genBernoulliNum_eq_factorial_mul_coeff, bernoulliPowerSeriesPow_zero, PowerSeries.coeff_one]
  split_ifs with hn
  · subst hn; simp
  · simp

/-- At order $\alpha = 0$, $B_n^{(0)}(X) = X^n$ in $\mathbb{C}[X]$. -/
@[simp, grind =]
theorem genBernoulliPoly_zero_left (n : ℕ) :
    genBernoulliPoly 0 n = Polynomial.X ^ n := by
  rw [genBernoulliPoly_eq_sum, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0
    simp [hk0]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) hnot

/-- For every natural-number order $k \in \mathbb{N}$, `genBernoulliNum (k : ℂ) n` agrees with
the rational higher-order Bernoulli number `(higherOrderBernoulli k n : ℂ)`. -/
theorem genBernoulliNum_natCast_left (k n : ℕ) :
    genBernoulliNum (k : ℂ) n = (higherOrderBernoulli k n : ℂ) := by
  have hmap : PowerSeries.map (algebraMap ℚ ℂ) (bernoulliPowerSeries ℚ) =
      bernoulliPowerSeries ℂ := by
    ext m
    simp [bernoulliPowerSeries]
  rw [genBernoulliNum_eq_factorial_mul_coeff, bernoulliPowerSeriesPow_natCast, ← hmap, ← map_pow,
    PowerSeries.coeff_map, higherOrderBernoulli_def]
  simp

/-- For every natural-number order $k \in \mathbb{N}$, `genBernoulliPoly (k : ℂ) n` is the base
change to $\mathbb{C}[X]$ of `Polynomial.higherOrderBernoulli k n`. -/
theorem genBernoulliPoly_natCast_left (k n : ℕ) :
    genBernoulliPoly (k : ℂ) n =
      (Polynomial.higherOrderBernoulli k n).map (algebraMap ℚ ℂ) := by
  rw [genBernoulliPoly_eq_sum, Polynomial.higherOrderBernoulli_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [genBernoulliNum_natCast_left, Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
  congr 2
  simp [mul_comm]

/-- At order $\alpha = 1$, `genBernoulliPoly 1 n` is the base change to $\mathbb{C}[X]$ of the
classical Bernoulli polynomial `Polynomial.bernoulli n`. -/
theorem genBernoulliPoly_one_left (n : ℕ) :
    genBernoulliPoly 1 n = (Polynomial.bernoulli n).map (algebraMap ℚ ℂ) := by
  simpa using genBernoulliPoly_natCast_left 1 n

/-- Evaluating `genBernoulliPoly 1 n` at $x \in \mathbb{C}$ agrees with
`Polynomial.aeval x (Polynomial.bernoulli n)`. -/
@[simp, grind =]
theorem eval_genBernoulliPoly_one_left (n : ℕ) (x : ℂ) :
    (genBernoulliPoly 1 n).eval x = Polynomial.aeval x (Polynomial.bernoulli n) := by
  rw [genBernoulliPoly_one_left, Polynomial.eval_map_algebraMap]

/-- At order $\alpha = 1$, `genBernoulliNum 1 n` recovers the classical Bernoulli number
`(_root_.bernoulli n : ℂ)`. -/
@[simp, grind =]
theorem genBernoulliNum_one_left (n : ℕ) :
    genBernoulliNum 1 n = (_root_.bernoulli n : ℂ) := by
  simpa using genBernoulliNum_natCast_left 1 n

/-! ### 2. Bilateral alternating Bernoulli sum `bernoulliSum` -/

/-- The bilateral alternating sum $S_{n,\ell,r}^{(\alpha)}(x, y, z) \in \mathbb{C}$ associated to
generalized Bernoulli polynomials of complex order $\alpha \in \mathbb{C}$:
$$S_{n,\ell,r}^{(\alpha)}(x, y, z) =
  \sum_{k=0}^{n+r} x^{n+r-k} \binom{n+r}{k} \binom{\ell+k+r}{r} B_{\ell+k}^{(\alpha)}(y)
  + (-1)^{\ell+n+r+1} \sum_{k=0}^{\ell+r} x^{\ell+r-k} \binom{\ell+r}{k}
      \binom{n+k+r}{r} B_{n+k}^{(\alpha)}(z).$$ -/
noncomputable def bernoulliSum (α : ℂ) (n ℓ r : ℕ) (x y z : ℂ) : ℂ :=
  (∑ k ∈ Finset.range (n + r + 1),
    x ^ (n + r - k) * (Nat.choose (n + r) k : ℂ) *
      (Nat.choose (ℓ + k + r) r : ℂ) * (genBernoulliPoly α (ℓ + k)).eval y) +
  (-1 : ℂ) ^ (ℓ + n + r + 1) *
    ∑ k ∈ Finset.range (ℓ + r + 1),
      x ^ (ℓ + r - k) * (Nat.choose (ℓ + r) k : ℂ) *
        (Nat.choose (n + k + r) r : ℂ) * (genBernoulliPoly α (n + k)).eval z

/-- Definitional formula for `bernoulliSum`. -/
theorem bernoulliSum_def (α : ℂ) (n ℓ r : ℕ) (x y z : ℂ) :
    bernoulliSum α n ℓ r x y z =
      (∑ k ∈ Finset.range (n + r + 1),
        x ^ (n + r - k) * (Nat.choose (n + r) k : ℂ) *
          (Nat.choose (ℓ + k + r) r : ℂ) * (genBernoulliPoly α (ℓ + k)).eval y) +
      (-1 : ℂ) ^ (ℓ + n + r + 1) *
        ∑ k ∈ Finset.range (ℓ + r + 1),
          x ^ (ℓ + r - k) * (Nat.choose (ℓ + r) k : ℂ) *
            (Nat.choose (n + k + r) r : ℂ) * (genBernoulliPoly α (n + k)).eval z := rfl

/-- Specialization of `bernoulliSum` at order $\alpha = 1$ in terms of classical Bernoulli
polynomials `Polynomial.bernoulli`. -/
theorem bernoulliSum_one_eq (n ℓ r : ℕ) (x y z : ℂ) :
    bernoulliSum 1 n ℓ r x y z =
      (∑ k ∈ Finset.range (n + r + 1),
        x ^ (n + r - k) * (Nat.choose (n + r) k : ℂ) *
          (Nat.choose (ℓ + k + r) r : ℂ) *
            Polynomial.aeval y (Polynomial.bernoulli (ℓ + k))) +
      (-1 : ℂ) ^ (ℓ + n + r + 1) *
        ∑ k ∈ Finset.range (ℓ + r + 1),
          x ^ (ℓ + r - k) * (Nat.choose (ℓ + r) k : ℂ) *
            (Nat.choose (n + k + r) r : ℂ) *
              Polynomial.aeval z (Polynomial.bernoulli (n + k)) := by
  simp [bernoulliSum_def]

/-- Specialization of `bernoulliSum` at $y = 0$ and $z = 0$ in terms of `genBernoulliNum α`. -/
theorem bernoulliSum_zero_zero_eq (α : ℂ) (n ℓ r : ℕ) (x : ℂ) :
    bernoulliSum α n ℓ r x 0 0 =
      (∑ k ∈ Finset.range (n + r + 1),
        x ^ (n + r - k) * (Nat.choose (n + r) k : ℂ) *
          (Nat.choose (ℓ + k + r) r : ℂ) * genBernoulliNum α (ℓ + k)) +
      (-1 : ℂ) ^ (ℓ + n + r + 1) *
        ∑ k ∈ Finset.range (ℓ + r + 1),
          x ^ (ℓ + r - k) * (Nat.choose (ℓ + r) k : ℂ) *
            (Nat.choose (n + k + r) r : ℂ) * genBernoulliNum α (n + k) := by
  simp [bernoulliSum_def]

/-- Specialization of `bernoulliSum` at $\alpha = 1$, $y = 0$, and $z = 0$ in terms of classical
Bernoulli numbers `_root_.bernoulli`. -/
theorem bernoulliSum_one_zero_zero_eq (n ℓ r : ℕ) (x : ℂ) :
    bernoulliSum 1 n ℓ r x 0 0 =
      (∑ k ∈ Finset.range (n + r + 1),
        x ^ (n + r - k) * (Nat.choose (n + r) k : ℂ) *
          (Nat.choose (ℓ + k + r) r : ℂ) * (_root_.bernoulli (ℓ + k) : ℂ)) +
      (-1 : ℂ) ^ (ℓ + n + r + 1) *
        ∑ k ∈ Finset.range (ℓ + r + 1),
          x ^ (ℓ + r - k) * (Nat.choose (ℓ + r) k : ℂ) *
            (Nat.choose (n + k + r) r : ℂ) * (_root_.bernoulli (n + k) : ℂ) := by
  simp [bernoulliSum_zero_zero_eq]

/-! ### 3. Appell sequence property and fundamental identities -/

/-- For every $\alpha \in \mathbb{C}$, the generalized Bernoulli polynomial sequence
`genBernoulliPoly α` is an Appell sequence for `bernoulliPowerSeriesPow (-α)`. -/
theorem isAppellSequence_genBernoulliPoly (α : ℂ) :
    Polynomial.IsAppellSequence (bernoulliPowerSeriesPow (-α)) (genBernoulliPoly α) := by
  have hg : IsUnit (PowerSeries.constantCoeff (bernoulliPowerSeriesPow (-α))) := by simp
  have hf : PowerSeries.IsDeltaSeries (PowerSeries.X : PowerSeries ℂ) :=
    PowerSeries.isDeltaSeries_X
  rw [Polynomial.isAppellSequence_def,
    Polynomial.IsShefferSequence.iff_generating_function hg hf]
  have hinv : hf.substInv = (PowerSeries.X : PowerSeries ℂ) :=
    (hf.eq_substInv_of_subst_eq_X_left (PowerSeries.X_subst PowerSeries.X)).symm
  have hu : IsUnit (bernoulliPowerSeriesPow (-α)) :=
    IsUnit.of_mul_eq_one (bernoulliPowerSeriesPow α) (bernoulliPowerSeriesPow_neg_mul_cancel α)
  have hring_inv : Ring.inverse (bernoulliPowerSeriesPow (-α)) = bernoulliPowerSeriesPow α := by
    calc
      Ring.inverse (bernoulliPowerSeriesPow (-α))
          = Ring.inverse (bernoulliPowerSeriesPow (-α)) *
              (bernoulliPowerSeriesPow (-α) * bernoulliPowerSeriesPow α) := by
            rw [bernoulliPowerSeriesPow_neg_mul_cancel, mul_one]
      _ = (Ring.inverse (bernoulliPowerSeriesPow (-α)) * bernoulliPowerSeriesPow (-α)) *
            bernoulliPowerSeriesPow α := by ring
      _ = bernoulliPowerSeriesPow α := by
            rw [Ring.inverse_mul_cancel _ hu, one_mul]
  have hmapX : PowerSeries.map Polynomial.C (PowerSeries.X : PowerSeries ℂ) =
      (PowerSeries.X : PowerSeries (Polynomial ℂ)) := by
    ext m
    simp [PowerSeries.coeff_X]
  rw [Polynomial.shefferGen_def, hinv, PowerSeries.X_subst, hring_inv, hmapX,
    PowerSeries.X_subst]
  ext n
  rw [PowerSeries.coeff_mk, genBernoulliPoly_def, smul_smul,
    algebraMap_inv_factorial_mul_complex, one_smul]

/-- At index $n = 0$, $B_0^{(\alpha)} = 1$ for every $\alpha \in \mathbb{C}$. -/
@[simp, grind =]
theorem genBernoulliNum_zero_right (α : ℂ) : genBernoulliNum α 0 = 1 := by
  rw [genBernoulliNum_eq_factorial_mul_coeff, Nat.factorial_zero, Nat.cast_one, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_bernoulliPowerSeriesPow]

/-- At degree $n = 0$, $B_0^{(\alpha)}(X) = 1$ in $\mathbb{C}[X]$ for every
$\alpha \in \mathbb{C}$. -/
@[simp, grind =]
theorem genBernoulliPoly_zero_right (α : ℂ) : genBernoulliPoly α 0 = 1 := by
  rw [genBernoulliPoly_eq_sum, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
    Nat.cast_one, one_mul, genBernoulliNum_zero_right, map_one, Nat.sub_self, pow_zero, mul_one]

/-- Appell derivative identity for generalized Bernoulli polynomials:
$D\bigl(B_n^{(\alpha)}(X)\bigr) = n B_{n-1}^{(\alpha)}(X)$ for all $\alpha \in \mathbb{C}$ and
$n \in \mathbb{N}$ (vanishing at $n = 0$). -/
@[simp, grind =]
theorem derivative_genBernoulliPoly (α : ℂ) (n : ℕ) :
    Polynomial.derivative (genBernoulliPoly α n) = (n : ℂ) • genBernoulliPoly α (n - 1) :=
  (isAppellSequence_genBernoulliPoly α).derivative_eq n

/-- Positive-degree Appell derivative formula: for $\alpha \in \mathbb{C}$ and $n \ge 1$,
$D\bigl(B_n^{(\alpha)}(X)\bigr) = n B_{n-1}^{(\alpha)}(X)$. -/
theorem derivative_genBernoulliPoly_of_pos (α : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.derivative (genBernoulliPoly α n) = (n : ℂ) • genBernoulliPoly α (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact derivative_genBernoulliPoly α (m + 1)

/-- Order-addition binomial convolution for generalized Bernoulli polynomials of complex orders
$\alpha, \beta \in \mathbb{C}$:
$B_n^{(\alpha + \beta)}(x + y) = \sum_{k=0}^n \binom{n}{k} B_k^{(\alpha)}(x)
B_{n-k}^{(\beta)}(y)$. -/
theorem eval_genBernoulliPoly_add_order (α β : ℂ) (n : ℕ) (x y : ℂ) :
    (genBernoulliPoly (α + β) n).eval (x + y) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * (genBernoulliPoly α k).eval x *
          (genBernoulliPoly β (n - k)).eval y := by
  have hps :
      PowerSeries.mk (fun m ↦ (genBernoulliPoly (α + β) m).eval (x + y) / (m.factorial : ℂ)) =
        PowerSeries.mk (fun m ↦ (genBernoulliPoly α m).eval x / (m.factorial : ℂ)) *
          PowerSeries.mk (fun m ↦ (genBernoulliPoly β m).eval y / (m.factorial : ℂ)) := by
    rw [genBernoulliPoly_generating_series, genBernoulliPoly_generating_series,
      genBernoulliPoly_generating_series, bernoulliPowerSeriesPow_add,
      ← PowerSeries.exp_mul_exp_eq_exp_add]
    ring
  have hc := congrArg (fun F : PowerSeries ℂ ↦ (n.factorial : ℂ) * PowerSeries.coeff n F) hps
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [PowerSeries.coeff_mk, mul_div_cancel₀ _ hn0, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum] at hc
  rw [hc]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have hch : (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) =
      (n.factorial : ℂ) := mod_cast Nat.choose_mul_factorial_mul_factorial hle
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))]
  rw [← hch]
  ring

/-- Binomial shift identity for generalized Bernoulli polynomials evaluated at $x + y \in
\mathbb{C}$:
$B_n^{(\alpha)}(x + y) = \sum_{k=0}^n \binom{n}{k} y^{n-k} B_k^{(\alpha)}(x)$. -/
theorem eval_genBernoulliPoly_add (α : ℂ) (n : ℕ) (x y : ℂ) :
    (genBernoulliPoly α n).eval (x + y) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * y ^ (n - k) * (genBernoulliPoly α k).eval x := by
  have h := eval_genBernoulliPoly_add_order α 0 n x y
  rw [add_zero] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [genBernoulliPoly_zero_left, Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-- Polynomial binomial translation identity in $\mathbb{C}[X]$:
$B_n^{(\alpha)}(X + y) = \sum_{k=0}^n \binom{n}{k} y^{n-k} B_k^{(\alpha)}(X)$. -/
theorem genBernoulliPoly_comp_X_add_C (α : ℂ) (n : ℕ) (y : ℂ) :
    (genBernoulliPoly α n).comp (Polynomial.X + Polynomial.C y) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose k : ℂ) * y ^ (n - k)) * genBernoulliPoly α k := by
  apply Polynomial.funext
  intro x
  simp [Polynomial.eval_finsetSum, eval_genBernoulliPoly_add]

/-- Evaluated unit forward-difference identity for generalized Bernoulli polynomials:
$B_n^{(\alpha)}(x + 1) - B_n^{(\alpha)}(x) = D\bigl(B_n^{(\alpha - 1)}(X)\bigr)(x)$. -/
theorem eval_genBernoulliPoly_add_one_sub (α : ℂ) (n : ℕ) (x : ℂ) :
    (genBernoulliPoly α n).eval (x + 1) - (genBernoulliPoly α n).eval x =
      (Polynomial.derivative (genBernoulliPoly (α - 1) n)).eval x := by
  have hps :
      PowerSeries.mk (fun m ↦ (genBernoulliPoly α m).eval (x + 1) / (m.factorial : ℂ)) -
        PowerSeries.mk (fun m ↦ (genBernoulliPoly α m).eval x / (m.factorial : ℂ)) =
        PowerSeries.X *
          PowerSeries.mk (fun m ↦ (genBernoulliPoly (α - 1) m).eval x / (m.factorial : ℂ)) := by
    have hα : bernoulliPowerSeriesPow α =
        bernoulliPowerSeriesPow (α - 1) * bernoulliPowerSeries ℂ := by
      conv_lhs => rw [show α = (α - 1) + 1 by ring]
      rw [bernoulliPowerSeriesPow_add, bernoulliPowerSeriesPow_one]
    rw [genBernoulliPoly_generating_series, genBernoulliPoly_generating_series,
      genBernoulliPoly_generating_series, hα, ← PowerSeries.exp_mul_exp_eq_exp_add x 1,
      PowerSeries.rescale_one, RingHom.id_apply]
    calc
      bernoulliPowerSeriesPow (α - 1) * bernoulliPowerSeries ℂ *
          (PowerSeries.rescale x (PowerSeries.exp ℂ) * PowerSeries.exp ℂ) -
        bernoulliPowerSeriesPow (α - 1) * bernoulliPowerSeries ℂ *
          PowerSeries.rescale x (PowerSeries.exp ℂ)
          = bernoulliPowerSeriesPow (α - 1) *
              (bernoulliPowerSeries ℂ * (PowerSeries.exp ℂ - 1)) *
              PowerSeries.rescale x (PowerSeries.exp ℂ) := by ring
      _ = PowerSeries.X *
            (bernoulliPowerSeriesPow (α - 1) * PowerSeries.rescale x (PowerSeries.exp ℂ)) := by
            rw [bernoulliPowerSeries_mul_exp_sub_one]; ring
  cases n with
  | zero => simp
  | succ m =>
    have hc := congrArg
      (fun F : PowerSeries ℂ ↦ ((m + 1).factorial : ℂ) * PowerSeries.coeff (m + 1) F) hps
    have hm1 : ((m + 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    have hm0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mk, mul_sub, mul_div_cancel₀ _ hm1, mul_div_cancel₀ _ hm1] at hc
    have hfac : ((m + 1).factorial : ℂ) * ((genBernoulliPoly (α - 1) m).eval x /
        (m.factorial : ℂ)) = ((m + 1 : ℕ) : ℂ) * (genBernoulliPoly (α - 1) m).eval x := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp [hm0]
    rw [hc, hfac, derivative_genBernoulliPoly, Nat.add_sub_cancel, Polynomial.eval_smul,
      smul_eq_mul]

/-- Polynomial unit forward-difference identity in $\mathbb{C}[X]$:
$\Delta\bigl(B_n^{(\alpha)}(X)\bigr) = D\bigl(B_n^{(\alpha - 1)}(X)\bigr)$. -/
theorem fwdDiffLinearMap_genBernoulliPoly (α : ℂ) (n : ℕ) :
    Polynomial.fwdDiffLinearMap (genBernoulliPoly α n) =
      Polynomial.derivative (genBernoulliPoly (α - 1) n) := by
  apply Polynomial.funext
  intro x
  rw [Polynomial.eval_fwdDiffLinearMap, eval_genBernoulliPoly_add_one_sub]

private lemma rescale_neg_one_bernoulliPowerSeries_complex :
    PowerSeries.rescale (-1 : ℂ) (bernoulliPowerSeries ℂ) =
      bernoulliPowerSeries ℂ * PowerSeries.exp ℂ := by
  let G := bernoulliPowerSeries ℂ
  let E := PowerSeries.exp ℂ
  have hres := congrArg (PowerSeries.rescale (-1 : ℂ)) (bernoulliPowerSeries_mul_exp_sub_one ℂ)
  rw [map_mul, map_sub, map_one, PowerSeries.rescale_X, map_neg, map_one] at hres
  have hexp_inv : E * PowerSeries.rescale (-1 : ℂ) E = 1 := by
    have h1 := PowerSeries.exp_mul_exp_eq_exp_add (A := ℂ) (1 : ℂ) (-1 : ℂ)
    simpa [PowerSeries.rescale_one, PowerSeries.rescale_zero] using h1
  have hmul : PowerSeries.rescale (-1 : ℂ) G * (E - 1) = PowerSeries.X * E := by
    linear_combination -E * hres + PowerSeries.rescale (-1 : ℂ) G * hexp_inv
  rw [← PowerSeries.X_mul_inj]
  linear_combination G * hmul - PowerSeries.rescale (-1 : ℂ) G *
    bernoulliPowerSeries_mul_exp_sub_one ℂ

private lemma rescale_neg_one_bernoulliPowerSeriesPow (α : ℂ) :
    PowerSeries.rescale (-1 : ℂ) (bernoulliPowerSeriesPow α) =
      bernoulliPowerSeriesPow α * PowerSeries.rescale α (PowerSeries.exp ℂ) := by
  let u : PowerSeries ℂ := (-1 : ℂ) • PowerSeries.X
  have hu : PowerSeries.HasSubst u :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_smul,
        PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_X, smul_zero])
  have hG1 : PowerSeries.HasSubst (bernoulliPowerSeries ℂ - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero'
      (by simp [constantCoeff_bernoulliPowerSeries_complex])
  have hlog : PowerSeries.HasSubst (α • PowerSeries.logOf (bernoulliPowerSeries ℂ)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_smul_logOf_bernoulli α)
  have hlog_sub : (PowerSeries.logOf (bernoulliPowerSeries ℂ)).subst u =
      PowerSeries.logOf (bernoulliPowerSeries ℂ) + PowerSeries.X := by
    have h1u : (1 : PowerSeries ℂ).subst u = 1 := by
      rw [← PowerSeries.coe_substAlgHom hu, map_one]
    have hsub1 : (bernoulliPowerSeries ℂ - 1).subst u =
        bernoulliPowerSeries ℂ * PowerSeries.exp ℂ - 1 := by
      rw [PowerSeries.subst_sub hu, h1u, ← PowerSeries.rescale_eq_subst,
        rescale_neg_one_bernoulliPowerSeries_complex]
    nth_rw 1 [PowerSeries.logOf_eq]
    rw [PowerSeries.subst_comp_subst_apply hG1 hu, hsub1, ← PowerSeries.logOf_eq,
      PowerSeries.logOf_mul constantCoeff_bernoulliPowerSeries_complex (by simp),
      PowerSeries.logOf_exp]
  have hcc_lhs : PowerSeries.constantCoeff
      (PowerSeries.rescale (-1 : ℂ) (bernoulliPowerSeriesPow α)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_bernoulliPowerSeriesPow]
  have hcc_exp : PowerSeries.constantCoeff (PowerSeries.rescale α (PowerSeries.exp ℂ)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp]
  have hcc_rhs : PowerSeries.constantCoeff
      (bernoulliPowerSeriesPow α * PowerSeries.rescale α (PowerSeries.exp ℂ)) = 1 := by
    rw [map_mul, constantCoeff_bernoulliPowerSeriesPow, hcc_exp, one_mul]
  have hcc_αX : PowerSeries.constantCoeff (α • (PowerSeries.X : PowerSeries ℂ)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_smul,
      PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_X, smul_zero]
  have hcc_sum : PowerSeries.constantCoeff
      (α • PowerSeries.logOf (bernoulliPowerSeries ℂ) + α • PowerSeries.X) = 0 := by
    rw [map_add, constantCoeff_smul_logOf_bernoulli, hcc_αX, add_zero]
  rw [← PowerSeries.logOf_inj hcc_lhs hcc_rhs]
  nth_rw 1 [PowerSeries.rescale_eq_subst, bernoulliPowerSeriesPow_def]
  rw [PowerSeries.subst_comp_subst_apply hlog hu, PowerSeries.subst_smul hu, hlog_sub, smul_add,
    PowerSeries.logOf_subst_exp hcc_sum,
    PowerSeries.logOf_mul (constantCoeff_bernoulliPowerSeriesPow α) hcc_exp,
    logOf_bernoulliPowerSeriesPow, PowerSeries.rescale_eq_subst,
    PowerSeries.logOf_subst_exp hcc_αX]

/-- Reflection symmetry of generalized Bernoulli polynomials evaluated at $\alpha - x \in
\mathbb{C}$:
$B_n^{(\alpha)}(\alpha - x) = (-1)^n B_n^{(\alpha)}(x)$. -/
theorem eval_genBernoulliPoly_sub (α : ℂ) (n : ℕ) (x : ℂ) :
    (genBernoulliPoly α n).eval (α - x) = (-1 : ℂ) ^ n * (genBernoulliPoly α n).eval x := by
  have hps :
      PowerSeries.mk (fun m ↦ (genBernoulliPoly α m).eval (α - x) / (m.factorial : ℂ)) =
        PowerSeries.rescale (-1 : ℂ)
          (PowerSeries.mk (fun m ↦ (genBernoulliPoly α m).eval x / (m.factorial : ℂ))) := by
    rw [genBernoulliPoly_generating_series, genBernoulliPoly_generating_series, map_mul,
      rescale_neg_one_bernoulliPowerSeriesPow, PowerSeries.rescale_rescale, mul_neg, mul_one,
      mul_assoc, PowerSeries.exp_mul_exp_eq_exp_add, sub_eq_add_neg]
  have hc := congrArg (fun F : PowerSeries ℂ ↦ (n.factorial : ℂ) * PowerSeries.coeff n F) hps
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_rescale, PowerSeries.coeff_mk,
    mul_div_cancel₀ _ hn0] at hc
  rw [hc]
  field_simp [hn0]

/-- Polynomial reflection symmetry in $\mathbb{C}[X]$:
$B_n^{(\alpha)}(\alpha - X) = (-1)^n B_n^{(\alpha)}(X)$. -/
theorem genBernoulliPoly_comp_C_sub_X (α : ℂ) (n : ℕ) :
    (genBernoulliPoly α n).comp (Polynomial.C α - Polynomial.X) =
      (-1 : Polynomial ℂ) ^ n * genBernoulliPoly α n := by
  apply Polynomial.funext
  intro x
  simp [eval_genBernoulliPoly_sub]

/-! ### 4. Umbral Bernoulli operators on $\mathbb{C}[X]$ and Lemmas 1–2 -/

/-- Action of the identity operator $I$ on monomials $X^n \in \mathbb{C}[X]$:
$I(X^n) = X^n$. -/
theorem id_X_pow (n : ℕ) :
    (LinearMap.id : Module.End ℂ (Polynomial ℂ)) (Polynomial.X ^ n) = Polynomial.X ^ n := rfl

/-- Action of the forward difference operator $\Delta$ on monomials $X^n \in \mathbb{C}[X]$:
$\Delta(X^n) = (X + 1)^n - X^n$. -/
theorem fwdDiffLinearMap_X_pow (n : ℕ) :
    Polynomial.fwdDiffLinearMap (Polynomial.X ^ n : Polynomial ℂ) =
      (Polynomial.X + 1) ^ n - Polynomial.X ^ n := by
  simp

/-- The umbral Bernoulli $\mathbb{C}$-linear operator $\Omega_{\gamma} : \mathbb{C}[X] \to
\mathbb{C}[X]$ determined on the monomial basis by $\Omega_{\gamma}(X^n) = B_n^{(\gamma)}(X)$ for
all $n \in \mathbb{N}$. -/
noncomputable def umbralBernoulliOp (γ : ℂ) : Module.End ℂ (Polynomial ℂ) :=
  Polynomial.lsum fun n : ℕ ↦ LinearMap.toSpanSingleton ℂ (Polynomial ℂ) (genBernoulliPoly γ n)

/-- Definitional `Polynomial.lsum` formula for `umbralBernoulliOp`. -/
theorem umbralBernoulliOp_def (γ : ℂ) :
    umbralBernoulliOp γ =
      Polynomial.lsum fun n : ℕ ↦
        LinearMap.toSpanSingleton ℂ (Polynomial ℂ) (genBernoulliPoly γ n) := rfl

/-- Action of `umbralBernoulliOp γ` on a scaled monomial `Polynomial.monomial n c`. -/
@[simp, grind =]
theorem umbralBernoulliOp_monomial (γ : ℂ) (n : ℕ) (c : ℂ) :
    umbralBernoulliOp γ (Polynomial.monomial n c) = c • genBernoulliPoly γ n := by
  simp [umbralBernoulliOp_def, Polynomial.lsum_apply]

/-- Action of `umbralBernoulliOp γ` on pure powers $X^n$:
$\Omega_{\gamma}(X^n) = B_n^{(\gamma)}(X)$. -/
@[simp, grind =]
theorem umbralBernoulliOp_X_pow (γ : ℂ) (n : ℕ) :
    umbralBernoulliOp γ (Polynomial.X ^ n) = genBernoulliPoly γ n := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, umbralBernoulliOp_monomial, one_smul]

/-- Action of `umbralBernoulliOp γ` on constant polynomials: $\Omega_{\gamma}(C(c)) = C(c)$. -/
@[simp, grind =]
theorem umbralBernoulliOp_C (γ c : ℂ) :
    umbralBernoulliOp γ (Polynomial.C c) = Polynomial.C c := by
  nth_rw 1 [← Polynomial.monomial_zero_left]
  rw [umbralBernoulliOp_monomial, genBernoulliPoly_zero_right, Algebra.smul_def, mul_one,
    Polynomial.algebraMap_eq]

/-- Action of `umbralBernoulliOp γ` on $1 \in \mathbb{C}[X]$: $\Omega_{\gamma}(1) = 1$. -/
@[simp, grind =]
theorem umbralBernoulliOp_one (γ : ℂ) :
    umbralBernoulliOp γ 1 = 1 := by
  simpa using umbralBernoulliOp_X_pow γ 0

/-- Action of `umbralBernoulliOp γ` on $X \in \mathbb{C}[X]$:
$\Omega_{\gamma}(X) = B_1^{(\gamma)}(X)$. -/
@[simp, grind =]
theorem umbralBernoulliOp_X (γ : ℂ) :
    umbralBernoulliOp γ Polynomial.X = genBernoulliPoly γ 1 := by
  simpa using umbralBernoulliOp_X_pow γ 1

private lemma end_ext_X_pow {T₁ T₂ : Module.End ℂ (Polynomial ℂ)}
    (h : ∀ n : ℕ, T₁ (Polynomial.X ^ n) = T₂ (Polynomial.X ^ n)) : T₁ = T₂ := by
  refine Polynomial.lhom_ext' fun n ↦ LinearMap.ext fun c ↦ ?_
  simp only [LinearMap.comp_apply, ← Polynomial.C_mul_X_pow_eq_monomial,
    ← Polynomial.smul_eq_C_mul, map_smul, h]

/-- At parameter $\gamma = 0$, the umbral operator $\Omega_0$ is the identity endomorphism on
$\mathbb{C}[X]$. -/
@[simp, grind =]
theorem umbralBernoulliOp_zero : umbralBernoulliOp 0 = LinearMap.id := by
  refine end_ext_X_pow fun n ↦ ?_
  simp

/-- Action of $\Omega_{\alpha}$ on shifted powers $(X + \gamma)^n$ in $\mathbb{C}[X]$:
$\Omega_{\alpha}\bigl((X + \gamma)^n\bigr) = B_n^{(\alpha)}(X + \gamma)$. -/
theorem umbralBernoulliOp_X_add_C_pow (n : ℕ) (α γ : ℂ) :
    umbralBernoulliOp α ((Polynomial.X + Polynomial.C γ) ^ n) =
      (genBernoulliPoly α n).comp (Polynomial.X + Polynomial.C γ) := by
  rw [add_pow, map_sum, genBernoulliPoly_comp_X_add_C]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm :
      Polynomial.X ^ k * Polynomial.C γ ^ (n - k) * (n.choose k : Polynomial ℂ) =
        ((n.choose k : ℂ) * γ ^ (n - k)) • Polynomial.X ^ k := by
    rw [← map_pow, ← Polynomial.C_eq_natCast, Algebra.smul_def, Polynomial.algebraMap_eq,
      map_mul]
    ring
  rw [hterm, map_smul, umbralBernoulliOp_X_pow, Algebra.smul_def, Polynomial.algebraMap_eq]

/-- Evaluated action of $\Omega_{\alpha}$ on $(X + \gamma)^n$ at $x \in \mathbb{C}$:
$\Omega_{\alpha}\bigl((X + \gamma)^n\bigr)(x) = B_n^{(\alpha)}(x + \gamma)$. -/
theorem eval_umbralBernoulliOp_X_add_C_pow (n : ℕ) (α γ x : ℂ) :
    (umbralBernoulliOp α ((Polynomial.X + Polynomial.C γ) ^ n)).eval x =
      (genBernoulliPoly α n).eval (x + γ) := by
  rw [umbralBernoulliOp_X_add_C_pow, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C]

/-- Commutation of formal differentiation $D$ and the umbral Bernoulli operator $\Omega_{\alpha}$
on $\mathbb{C}[X]$: $D \circ \Omega_{\alpha} = \Omega_{\alpha} \circ D$. -/
theorem derivative_comp_umbralBernoulliOp (α : ℂ) :
    (Polynomial.derivative : Module.End ℂ (Polynomial ℂ)) ∘ₗ umbralBernoulliOp α =
      umbralBernoulliOp α ∘ₗ Polynomial.derivative := by
  refine end_ext_X_pow fun n ↦ ?_
  cases n with
  | zero => simp
  | succ m =>
    simp only [LinearMap.comp_apply, umbralBernoulliOp_X_pow, derivative_genBernoulliPoly,
      Nat.add_sub_cancel, Polynomial.derivative_X_pow]
    rw [← Polynomial.smul_eq_C_mul, map_smul, umbralBernoulliOp_X_pow]

/-- Pointwise commutation of `Polynomial.derivative` with `umbralBernoulliOp α` on every polynomial
$P \in \mathbb{C}[X]$. -/
theorem derivative_umbralBernoulliOp_apply (α : ℂ) (P : Polynomial ℂ) :
    Polynomial.derivative (umbralBernoulliOp α P) =
      umbralBernoulliOp α (Polynomial.derivative P) :=
  DFunLike.congr_fun (derivative_comp_umbralBernoulliOp α) P

/-- Operator intertwining relation $\Omega_{\alpha} \circ \Delta = \Omega_{\alpha - 1} \circ D$
on $\mathbb{C}[X]$. -/
theorem umbralBernoulliOp_comp_fwdDiffLinearMap (α : ℂ) :
    umbralBernoulliOp α ∘ₗ Polynomial.fwdDiffLinearMap =
      umbralBernoulliOp (α - 1) ∘ₗ Polynomial.derivative := by
  refine end_ext_X_pow fun n ↦ ?_
  simp only [LinearMap.comp_apply]
  rw [fwdDiffLinearMap_X_pow, map_sub, ← Polynomial.C_1, umbralBernoulliOp_X_add_C_pow,
    Polynomial.C_1, umbralBernoulliOp_X_pow, ← Polynomial.fwdDiffLinearMap_apply,
    fwdDiffLinearMap_genBernoulliPoly, ← umbralBernoulliOp_X_pow (α - 1) n,
    derivative_umbralBernoulliOp_apply]

/-- Pointwise intertwining relation $\Omega_{\alpha}(\Delta P) = \Omega_{\alpha - 1}(D P)$ for
every polynomial $P \in \mathbb{C}[X]$. -/
theorem umbralBernoulliOp_fwdDiffLinearMap_apply (α : ℂ) (P : Polynomial ℂ) :
    umbralBernoulliOp α (Polynomial.fwdDiffLinearMap P) =
      umbralBernoulliOp (α - 1) (Polynomial.derivative P) :=
  DFunLike.congr_fun (umbralBernoulliOp_comp_fwdDiffLinearMap α) P

/-! ### 5. Classical Bernoulli properties and Section 2 line 313 discrepancy -/

/-- Classical Bernoulli recurrence identity:
$\sum_{k=0}^n \binom{n}{k} B_k = B_n + \delta_{n,1}$. -/
theorem sum_choose_bernoulli_eq (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * _root_.bernoulli k =
      _root_.bernoulli n + if n = 1 then 1 else 0 := by
  rw [Finset.sum_range_succ, _root_.sum_bernoulli, Nat.choose_self, Nat.cast_one, one_mul,
    add_comm]

/-- Parity sign relation for classical Bernoulli numbers:
$(-1)^n B_n = B_n + \delta_{n,1}$. -/
theorem neg_one_pow_mul_bernoulli_eq (n : ℕ) :
    (-1 : ℚ) ^ n * _root_.bernoulli n = _root_.bernoulli n + if n = 1 then 1 else 0 := by
  rw [← _root_.bernoulli'_eq_bernoulli]
  by_cases hn : n = 1
  · subst hn
    norm_num
  · rw [ite_eq_right hn, add_zero, _root_.bernoulli_eq_bernoulli'_of_ne_one hn]

/-- Vanishing of odd-index classical Bernoulli numbers beyond index $1$:
for every $n \ge 1$, $B_{2n+1} = 0$. -/
theorem bernoulli_two_mul_add_one_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    _root_.bernoulli (2 * n + 1) = 0 :=
  _root_.bernoulli_eq_zero_of_odd ⟨n, rfl⟩ (by omega)

/-- Exact binomial sum identity for classical Bernoulli polynomials evaluated at $x \in
\mathbb{C}$:
$\sum_{k=0}^n \binom{n}{k} B_k(x) = B_n(x) + n x^{n-1}$. -/
theorem sum_choose_aeval_bernoulli_eq (n : ℕ) (x : ℂ) :
    ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℂ) * Polynomial.aeval x (Polynomial.bernoulli k) =
      Polynomial.aeval x (Polynomial.bernoulli n) + (n : ℂ) * x ^ (n - 1) := by
  have h1 := eval_genBernoulliPoly_add 1 n x 1
  simp only [eval_genBernoulliPoly_one_left, one_pow, mul_one] at h1
  have hcomp := congrArg (Polynomial.aeval x) (Polynomial.bernoulli_comp_one_add_X n)
  rw [Polynomial.aeval_comp, map_add, map_one, Polynomial.aeval_X, add_comm 1 x, map_add,
    map_nsmul, map_pow, Polynomial.aeval_X, nsmul_eq_mul] at hcomp
  exact h1.symm.trans hcomp

/-- Concrete witness at $n = 1, x = 2$ showing that the binomial sum
$\sum_{k=0}^n \binom{n}{k} B_k(x)$ does not equal $B_n(x) + x^n$. -/
theorem counterexample_sum_choose_bernoulli_poly_printed :
    (∑ k ∈ Finset.range (1 + 1),
      ((1 : ℕ).choose k : ℂ) * Polynomial.aeval (2 : ℂ) (Polynomial.bernoulli k)) ≠
      Polynomial.aeval (2 : ℂ) (Polynomial.bernoulli 1) + (2 : ℂ) ^ (1 : ℕ) := by
  rw [sum_choose_aeval_bernoulli_eq 1 (2 : ℂ)]
  intro h
  have h12 : (1 : ℂ) = 2 := by linear_combination h
  norm_num at h12

end Papers.arxiv_2001_09323
