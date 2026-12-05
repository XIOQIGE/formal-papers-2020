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

public import Papers.arxiv_2001_09323.MainIdentity

/-!
# Applications 3 and 4: Generalized Sun, Chen, Wu–Sun–Pan, and Chang–Ha Identities

This module formalizes Sections 4.3 and 4.4 (Applications 3 and 4) of Redha Chellal, Farid
Bencherif, and Mohamed Mehbali, *"Une identité pour les polynômes de Bernoulli généralisés"*
(`arXiv:2001.09323v1`), proved under standard Lean axioms:

* **Application 3 (`Corollaire 2`–`5`, lines 687–790)**: vanishing of `bernoulliSum α n ℓ r x y z`
  under `x + y + z = α`, symmetric duality identities, the natural-
  and integer-indexed Gessel-type evaluation, the sharp repaired truncated forms
  (`Corollaire 3`, `Corollaire 4`), the symmetric odd-`r` specialization (`Corollaire 5`,
  ), and specializations to Neto, Sun, Chen, and Wu–Sun–Pan identities;
* **Application 4 (`Corollaire 6`, lines 792–828)**: the intermediate Nielsen–Agoh evaluation for
  `α = 1, m = 2`, the sharp repaired generalized Chang–Ha polynomial identity,
  the classical Bernoulli number identity in both `ℂ` and `ℚ`, and Chang–Ha
  Corollary 1(b);
* **Errata and non-integer complex benchmark witnesses**: compiling counterexamples to the three
  printed discrepancies in Corollaries 3, 4, and 6, together with a concrete
  non-integer complex-order witness at $\alpha = \frac{1}{2} + i$.

## Main declarations

- `Papers.arxiv_2001_09323.bernoulliSum_eq_zero_of_add_eq`,
  `Papers.arxiv_2001_09323.corollaire_two_s1`,
  `Papers.arxiv_2001_09323.eval_genBernoulliPoly_of_add_eq_alpha`,
  `Papers.arxiv_2001_09323.corollaire_two_s2`: vanishing of `bernoulliSum` at $x + y + z = \alpha$
  and its equivalent symmetric duality forms.
- `Papers.arxiv_2001_09323.app3_neto_generalized_identity`,
  `Papers.arxiv_2001_09323.app3_neto_r_eq_one`,
  `Papers.arxiv_2001_09323.app3_sun_duality_identity`,
  `Papers.arxiv_2001_09323.app3_chen_binomial_transform_identity`,
  `Papers.arxiv_2001_09323.app3_wu_sun_pan_identity_six`: specializations to Neto, Sun, Chen,
  and Wu–Sun–Pan identities.
- `Papers.arxiv_2001_09323.corollaire_two_s4_nat`,
  `Papers.arxiv_2001_09323.corollaire_two_s4_int`: natural and oriented integer evaluations of
  `bernoulliSum 1 n ℓ r x y z` when $x + y + z = s + 1$.
- `Papers.arxiv_2001_09323.corollaire_three_repaired`,
  `Papers.arxiv_2001_09323.app3_sun_relation_1_16`,
  `Papers.arxiv_2001_09323.counterexample_corollaire_three_printed`: sharp truncated duality
  identity, Sun specialization, and counterexample to the printed $B_{n+\ell+1}^{(\alpha)}$ term.
- `Papers.arxiv_2001_09323.corollaire_four_repaired`,
  `Papers.arxiv_2001_09323.app3_wu_sun_pan_identity_eight`,
  `Papers.arxiv_2001_09323.counterexample_corollaire_four_printed`: sharp classical truncated
  identity, Wu–Sun–Pan specialization, and counterexample to the printed $(n+\ell+1) t^{n+\ell}$
  term.
- `Papers.arxiv_2001_09323.sum_choose_alpha_sub_two_mul_genBernoulliPoly_eq_zero`,
  `Papers.arxiv_2001_09323.corollaire_five_s20`,
  `Papers.arxiv_2001_09323.app3_sun_relation_1_18`: odd-`r` vanishing, truncated identity, and
  Sun specialization.
- `Papers.arxiv_2001_09323.chang_ha_proof_key_identity`,
  `Papers.arxiv_2001_09323.corollaire_six_cor1_repaired`,
  `Papers.arxiv_2001_09323.counterexample_corollaire_six_cor1_printed`,
  `Papers.arxiv_2001_09323.corollaire_six_fi2`,
  `Papers.arxiv_2001_09323.corollaire_six_fi2_rat`,
  `Papers.arxiv_2001_09323.app4_chang_ha_cor1b`: generalized Chang–Ha polynomial and classical
  Bernoulli number identities and counterexample to the printed sign and power of $2$.
- `Papers.arxiv_2001_09323.non_integer_complex_order_benchmark`: explicit evaluation at
  $\alpha = \frac{1}{2} + i$ and joint satisfiability benchmark.

## Source correspondence

Source file: `An_identity_for_generalized_bernoulli_polynomials.tex`
(`arXiv:2001.09323v1`, lines 687–829):

- Section 4.3, `Corollaire 2`, , ,  (lines 693–735):
  `bernoulliSum_eq_zero_of_add_eq`, `corollaire_two_s1`, `eval_genBernoulliPoly_of_add_eq_alpha`,
  `corollaire_two_s2`, `app3_neto_generalized_identity`, `app3_neto_r_eq_one`,
  `app3_sun_duality_identity`, `app3_chen_binomial_transform_identity`,
  `app3_wu_sun_pan_identity_six`, `corollaire_two_s4_nat`, `corollaire_two_s4_int`.
- Section 4.3, `Corollaire 3` and Sun (1.16) (lines 739–753): `corollaire_three_repaired`,
  `app3_sun_relation_1_16`, `counterexample_corollaire_three_printed`.
- Section 4.3, `Corollaire 4` and Wu–Sun–Pan (8) (lines 758–770): `corollaire_four_repaired`,
  `app3_wu_sun_pan_identity_eight`, `counterexample_corollaire_four_printed`.
- Section 4.3, line 775, `Corollaire 5`, and Sun (1.18) (lines 772–790):
  `sum_choose_alpha_sub_two_mul_genBernoulliPoly_eq_zero`, `corollaire_five_s20`,
  `app3_sun_relation_1_18`.
- Section 4.4, `Corollaire 6`, intermediate proof identity, and
  Chang–Ha Corollary 1(b) (lines 792–828): `chang_ha_proof_key_identity`,
  `corollaire_six_cor1_repaired`, `counterexample_corollaire_six_cor1_printed`,
  `corollaire_six_fi2`, `corollaire_six_fi2_rat`, `app4_chang_ha_cor1b`.

## Formalization Notes

1. In Section 4.3 (`Corollaire 3`, lines 746–748 of `arXiv:2001.09323v1`), the right-hand side
   prints $B_{n+\ell+1}^{(\alpha)}(x+y) - B_{n+\ell+1}^{(\alpha)}(y)$ instead of
   $B_{n+\ell+r}^{(\alpha)}(x+y) - B_{n+\ell+r}^{(\alpha)}(y)$ (`corollaire_three_repaired`).
   The two agree when $r = 1$ (`app3_sun_relation_1_16`), whereas for $r \ge 2$ the printed
   expression disagrees with the left-hand side, as witnessed at $\alpha = 1$, $x = 1$, $y = 1$,
   $z = -1$, $n = 1$, $\ell = 1$, $r = 2$ (`counterexample_corollaire_three_printed`).
2. In Section 4.3 (`Corollaire 4`, lines 764–765 of `arXiv:2001.09323v1`), specializing the
   preceding corollary prints $(n + \ell + 1) t^{n+\ell}$ on the right-hand side instead of
   $(n + \ell + r) t^{n+\ell+r-1}$ (`corollaire_four_repaired`). The two agree at $r = 1$
   (`app3_wu_sun_pan_identity_eight`), whereas for $r \ge 2$ they differ, as witnessed at
   $t = 1$, $n = 1$, $\ell = 1$, $r = 2$ (`counterexample_corollaire_four_printed`).
3. In Section 4.4 (`Corollaire 6`, , lines 798–800 of `arXiv:2001.09323v1`),
   dividing lines 816–821 by $2 \cdot 2^{n+r} (1 - x)^{2n+r-1}$ gives
   $(-1)^{n+(r-1)/2} \frac{r+1}{2^{n+r+1}} \binom{n+r}{(r+1)/2}$
   (`corollaire_six_cor1_repaired`), whereas the printed formula displays
   $(-1)^{n+(r+1)/2} \frac{r+1}{2^{n+r}} \binom{n+r}{(r+1)/2}$, reversing the sign and omitting a
   factor of $1/2$ (`counterexample_corollaire_six_cor1_printed` at $x = 0$, $n = 1$, $r = 1$).
   The derived classical identity (, lines 802–806) has the exact sign and exponent.
-/

@[expose] public section

namespace Papers.arxiv_2001_09323

open Finset

/-! ### 1. Application 3: `Corollaire 2` and literature specializations -/

/-- Vanishing of the bilateral sum $S_{n,\ell,r}^{(\alpha)}(x, y, z)$ when $x + y + z = \alpha$.
-/
theorem bernoulliSum_eq_zero_of_add_eq {α x y z : ℂ} (hxyz : x + y + z = α) (n ℓ r : ℕ) :
    bernoulliSum α n ℓ r x y z = 0 := by
  have hz : α + ((0 : ℕ) : ℂ) - x - y = z := by
    rw [Nat.cast_zero, add_zero]
    linear_combination -hxyz
  rw [← hz, bernoulliSum_main_identity α x y ℓ n r 0]
  have hIcc : (Finset.Icc 1 0 : Finset ℕ) = ∅ := Finset.Icc_eq_empty (by omega)
  rw [hIcc]
  simp

/-- Symmetric duality identity for generalized Bernoulli polynomials when $x + y + z = \alpha$. -/
theorem corollaire_two_s1 {α x y z : ℂ} (hxyz : x + y + z = α) (n ℓ r : ℕ) :
    (-1 : ℂ) ^ n *
      (∑ k ∈ Finset.range (n + r + 1),
        (Nat.choose (n + r) k : ℂ) * (Nat.choose (ℓ + k + r) r : ℂ) *
          x ^ (n + r - k) * (genBernoulliPoly α (ℓ + k)).eval y) =
    (-1 : ℂ) ^ (ℓ + r) *
      (∑ k ∈ Finset.range (ℓ + r + 1),
        (Nat.choose (ℓ + r) k : ℂ) * (Nat.choose (n + k + r) r : ℂ) *
          x ^ (ℓ + r - k) * (genBernoulliPoly α (n + k)).eval z) := by
  have h0 := bernoulliSum_eq_zero_of_add_eq hxyz n ℓ r
  rw [bernoulliSum_def] at h0
  have hsum1 :
      (∑ k ∈ Finset.range (n + r + 1),
        x ^ (n + r - k) * (Nat.choose (n + r) k : ℂ) *
          (Nat.choose (ℓ + k + r) r : ℂ) * (genBernoulliPoly α (ℓ + k)).eval y) =
      ∑ k ∈ Finset.range (n + r + 1),
        (Nat.choose (n + r) k : ℂ) * (Nat.choose (ℓ + k + r) r : ℂ) *
          x ^ (n + r - k) * (genBernoulliPoly α (ℓ + k)).eval y :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum2 :
      (∑ k ∈ Finset.range (ℓ + r + 1),
        x ^ (ℓ + r - k) * (Nat.choose (ℓ + r) k : ℂ) *
          (Nat.choose (n + k + r) r : ℂ) * (genBernoulliPoly α (n + k)).eval z) =
      ∑ k ∈ Finset.range (ℓ + r + 1),
        (Nat.choose (ℓ + r) k : ℂ) * (Nat.choose (n + k + r) r : ℂ) *
          x ^ (ℓ + r - k) * (genBernoulliPoly α (n + k)).eval z :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum1, hsum2] at h0
  have hmul := congrArg ((-1 : ℂ) ^ n * ·) h0
  have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (ℓ + n + r + 1) = -((-1 : ℂ) ^ (ℓ + r)) := by
    rw [← pow_add, show n + (ℓ + n + r + 1) = 2 * n + (ℓ + r) + 1 by omega, pow_succ, pow_add,
      pow_mul]
    norm_num
  linear_combination hmul - (∑ k ∈ Finset.range (ℓ + r + 1),
    (Nat.choose (ℓ + r) k : ℂ) * (Nat.choose (n + k + r) r : ℂ) *
      x ^ (ℓ + r - k) * (genBernoulliPoly α (n + k)).eval z) * hsign

/-- Reflection relation $B_{n+k}^{(\alpha)}(z) = (-1)^{n+k} B_{n+k}^{(\alpha)}(x + y)$ whenever
$x + y + z = \alpha$. -/
theorem eval_genBernoulliPoly_of_add_eq_alpha {α x y z : ℂ} (hxyz : x + y + z = α)
    (n k : ℕ) :
    (genBernoulliPoly α (n + k)).eval z =
      (-1 : ℂ) ^ (n + k) * (genBernoulliPoly α (n + k)).eval (x + y) := by
  rw [show z = α - (x + y) by linear_combination hxyz, eval_genBernoulliPoly_sub]

/-- Equivalent sign-free duality identity obtained by substituting $z = \alpha - x - y$ and
applying reflection symmetry. -/
theorem corollaire_two_s2 (α x y : ℂ) (n ℓ r : ℕ) :
    ∑ k ∈ Finset.range (n + r + 1),
      (Nat.choose (n + r) k : ℂ) * (Nat.choose (ℓ + k + r) r : ℂ) *
        x ^ (n + r - k) * (genBernoulliPoly α (ℓ + k)).eval y =
    ∑ k ∈ Finset.range (ℓ + r + 1),
      (Nat.choose (ℓ + r) k : ℂ) * (Nat.choose (n + k + r) r : ℂ) *
        (-x) ^ (ℓ + r - k) * (genBernoulliPoly α (n + k)).eval (x + y) := by
  have hxyz : x + y + (α - (x + y)) = α := by ring
  have hs1 := congrArg ((-1 : ℂ) ^ n * ·) (corollaire_two_s1 hxyz n ℓ r)
  have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  rw [← mul_assoc, hsq, one_mul, ← mul_assoc, Finset.mul_sum] at hs1
  rw [hs1]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ ℓ + r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [eval_genBernoulliPoly_of_add_eq_alpha hxyz n k]
  have hneg : (-x) ^ (ℓ + r - k) = (-1 : ℂ) ^ (ℓ + r - k) * x ^ (ℓ + r - k) := by
    rw [neg_eq_neg_one_mul, mul_pow]
  have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (ℓ + r) * (-1 : ℂ) ^ (n + k) =
      (-1 : ℂ) ^ (ℓ + r - k) := by
    rw [← pow_add, ← pow_add, show n + (ℓ + r) + (n + k) = 2 * (n + k) + (ℓ + r - k) by omega,
      pow_add, pow_mul]
    norm_num
  rw [hneg]
  linear_combination (Nat.choose (ℓ + r) k : ℂ) * (Nat.choose (n + k + r) r : ℂ) *
    x ^ (ℓ + r - k) * (genBernoulliPoly α (n + k)).eval (x + y) * hsign

/-- Generalized Neto identity for generalized Bernoulli numbers at $x = \alpha, y = z = 0$. -/
theorem app3_neto_generalized_identity (α : ℂ) (n ℓ r : ℕ) :
    (-1 : ℂ) ^ n *
      (∑ k ∈ Finset.range (n + r + 1),
        (Nat.choose (n + r) k : ℂ) * (Nat.choose (ℓ + k + r) r : ℂ) *
          α ^ (n + r - k) * genBernoulliNum α (ℓ + k)) =
    (-1 : ℂ) ^ (ℓ + r) *
      (∑ k ∈ Finset.range (ℓ + r + 1),
        (Nat.choose (ℓ + r) k : ℂ) * (Nat.choose (n + k + r) r : ℂ) *
          α ^ (ℓ + r - k) * genBernoulliNum α (n + k)) := by
  have h := corollaire_two_s1 (α := α) (x := α) (y := 0) (z := 0) (by ring) n ℓ r
  simpa only [eval_zero_genBernoulliPoly] using h

/-- Specialization at $r = 1$ of the generalized Neto identity for generalized Bernoulli numbers. -/
theorem app3_neto_r_eq_one (α : ℂ) (n ℓ : ℕ) :
    (-1 : ℂ) ^ n *
      (∑ k ∈ Finset.range (n + 2),
        (Nat.choose (n + 1) k : ℂ) * (Nat.choose (ℓ + k + 1) 1 : ℂ) *
          α ^ (n + 1 - k) * genBernoulliNum α (ℓ + k)) =
    (-1 : ℂ) ^ (ℓ + 1) *
      (∑ k ∈ Finset.range (ℓ + 2),
        (Nat.choose (ℓ + 1) k : ℂ) * (Nat.choose (n + k + 1) 1 : ℂ) *
          α ^ (ℓ + 1 - k) * genBernoulliNum α (n + k)) :=
  app3_neto_generalized_identity α n ℓ 1

/-- Sun and Chen–Sun duality identity for classical Bernoulli polynomials when $x + y + z = 1$
($\alpha = 1, r = 0$). -/
theorem app3_sun_duality_identity {x y z : ℂ} (hxyz : x + y + z = 1) (n ℓ : ℕ) :
    (-1 : ℂ) ^ n *
      (∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℂ) * x ^ (n - k) *
          Polynomial.aeval y (Polynomial.bernoulli (ℓ + k))) =
    (-1 : ℂ) ^ ℓ *
      (∑ k ∈ Finset.range (ℓ + 1),
        (Nat.choose ℓ k : ℂ) * x ^ (ℓ - k) *
          Polynomial.aeval z (Polynomial.bernoulli (n + k))) := by
  have h := corollaire_two_s1 hxyz n ℓ 0
  simpa only [add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    eval_genBernoulliPoly_one_left] using h

/-- Chen's binomial transform identity for classical Bernoulli polynomials ($\alpha = 1$). -/
theorem app3_chen_binomial_transform_identity (x y : ℂ) (n ℓ r : ℕ) :
    ∑ k ∈ Finset.range (n + r + 1),
      (Nat.choose (n + r) k : ℂ) * (Nat.choose (ℓ + k + r) r : ℂ) *
        x ^ (n + r - k) * Polynomial.aeval y (Polynomial.bernoulli (ℓ + k)) =
    ∑ k ∈ Finset.range (ℓ + r + 1),
      (Nat.choose (ℓ + r) k : ℂ) * (Nat.choose (n + k + r) r : ℂ) *
        (-x) ^ (ℓ + r - k) * Polynomial.aeval (x + y) (Polynomial.bernoulli (n + k)) := by
  have h := corollaire_two_s2 1 x y n ℓ r
  simpa only [eval_genBernoulliPoly_one_left] using h

/-- Wu–Sun–Pan symmetric identity for classical Bernoulli polynomials at $x = 1, z = -y, r = 0$.
-/
theorem app3_wu_sun_pan_identity_six (y : ℂ) (n ℓ : ℕ) :
    (-1 : ℂ) ^ n *
      (∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℂ) * Polynomial.aeval y (Polynomial.bernoulli (ℓ + k))) =
    (-1 : ℂ) ^ ℓ *
      (∑ k ∈ Finset.range (ℓ + 1),
        (Nat.choose ℓ k : ℂ) * Polynomial.aeval (-y) (Polynomial.bernoulli (n + k))) := by
  have h := app3_sun_duality_identity (x := 1) (y := y) (z := -y) (by ring) n ℓ
  simpa only [one_pow, mul_one] using h

/-- Explicit Gessel-type evaluation of $S_{n,\ell,r}^{(1)}(x, y, z)$ when $x + y + z = s + 1$
for a natural number $s \in \mathbb{N}$. -/
theorem corollaire_two_s4_nat {x y z : ℂ} {s : ℕ} (hxyz : x + y + z = (s : ℂ) + 1)
    (n ℓ r : ℕ) :
    bernoulliSum 1 n ℓ r x y z =
      ((r + 1 : ℕ) : ℂ) *
        ∑ k ∈ Finset.Icc 1 s, ∑ j ∈ Finset.range (r + 2),
          (Nat.choose (n + r) j : ℂ) * (Nat.choose (ℓ + r) (r + 1 - j) : ℂ) *
            (y - (k : ℂ)) ^ ((ℓ : ℤ) + (j : ℤ) - 1) *
              (x + y - (k : ℂ)) ^ ((n : ℤ) + (r : ℤ) - (j : ℤ)) := by
  have hz : z = 1 + (s : ℂ) - x - y := by linear_combination hxyz
  rw [hz, bernoulliSum_one_shifted_eq x y ℓ n r s]
  refine congrArg (((r + 1 : ℕ) : ℂ) * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_comm y x]

private lemma bernoulliSum_one_reflect (n ℓ r : ℕ) (x y z : ℂ) :
    bernoulliSum 1 n ℓ r x y z =
      (-1 : ℂ) ^ (ℓ + n + r) * bernoulliSum 1 n ℓ r (-x) (1 - y) (1 - z) := by
  rw [bernoulliSum_def, bernoulliSum_def, mul_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ n + r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [eval_genBernoulliPoly_sub 1 (ℓ + k) y, neg_eq_neg_one_mul x, mul_pow]
    have hsign : (-1 : ℂ) ^ (ℓ + n + r) * ((-1 : ℂ) ^ (n + r - k) * (-1 : ℂ) ^ (ℓ + k)) = 1 := by
      rw [← pow_add, ← pow_add, show ℓ + n + r + (n + r - k + (ℓ + k)) = 2 * (ℓ + n + r) by omega,
        pow_mul]
      norm_num
    linear_combination x ^ (n + r - k) * (Nat.choose (n + r) k : ℂ) *
      (Nat.choose (ℓ + k + r) r : ℂ) * (genBernoulliPoly 1 (ℓ + k)).eval y * (-hsign)
  · rw [mul_left_comm ((-1 : ℂ) ^ (ℓ + n + r))]
    refine congrArg (((-1 : ℂ) ^ (ℓ + n + r + 1)) * ·) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ ℓ + r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [eval_genBernoulliPoly_sub 1 (n + k) z, neg_eq_neg_one_mul x, mul_pow]
    have hsign : (-1 : ℂ) ^ (ℓ + n + r) * ((-1 : ℂ) ^ (ℓ + r - k) * (-1 : ℂ) ^ (n + k)) = 1 := by
      rw [← pow_add, ← pow_add, show ℓ + n + r + (ℓ + r - k + (n + k)) = 2 * (ℓ + n + r) by omega,
        pow_mul]
      norm_num
    linear_combination x ^ (ℓ + r - k) * (Nat.choose (ℓ + r) k : ℂ) *
      (Nat.choose (n + k + r) r : ℂ) * (genBernoulliPoly 1 (n + k)).eval z * (-hsign)

/-- Oriented integer-parameter extension of the Gessel-type evaluation of
$S_{n,\ell,r}^{(1)}(x, y, z)$ when $x + y + z = s + 1$ for any integer $s \in \mathbb{Z}$. -/
theorem corollaire_two_s4_int {x y z : ℂ} {s : ℤ} (hxyz : x + y + z = (s : ℂ) + 1)
    (n ℓ r : ℕ) :
    bernoulliSum 1 n ℓ r x y z =
      ((r + 1 : ℕ) : ℂ) *
        (if 0 ≤ s then
          ∑ k ∈ Finset.Icc (1 : ℤ) s, ∑ j ∈ Finset.range (r + 2),
            (Nat.choose (n + r) j : ℂ) * (Nat.choose (ℓ + r) (r + 1 - j) : ℂ) *
              (y - (k : ℂ)) ^ ((ℓ : ℤ) + (j : ℤ) - 1) *
                (x + y - (k : ℂ)) ^ ((n : ℤ) + (r : ℤ) - (j : ℤ))
        else
          -∑ k ∈ Finset.Icc (s + 1) 0, ∑ j ∈ Finset.range (r + 2),
            (Nat.choose (n + r) j : ℂ) * (Nat.choose (ℓ + r) (r + 1 - j) : ℂ) *
              (y - (k : ℂ)) ^ ((ℓ : ℤ) + (j : ℤ) - 1) *
                (x + y - (k : ℂ)) ^ ((n : ℤ) + (r : ℤ) - (j : ℤ))) := by
  split_ifs with hs
  · let m : ℕ := s.toNat
    have hm : (m : ℤ) = s := Int.toNat_of_nonneg hs
    have hxyz' : x + y + z = (m : ℂ) + 1 := by
      have hsc : (m : ℂ) = (s : ℂ) := by exact_mod_cast hm
      rw [hsc]
      exact hxyz
    rw [corollaire_two_s4_nat hxyz' n ℓ r]
    congr 1
    refine Finset.sum_bij (fun k _ ↦ (k : ℤ)) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk ⊢
      omega
    · intro a₁ _ a₂ _ h
      exact Int.ofNat.inj h
    · intro b hb
      rw [Finset.mem_Icc] at hb
      refine ⟨b.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k _
      rfl
  · let m : ℕ := (-1 - s).toNat
    have hm : (m : ℤ) = -1 - s := Int.toNat_of_nonneg (by omega)
    have hsc : (s : ℂ) = -(m : ℂ) - 1 := by exact_mod_cast (by omega : s = -(m : ℤ) - 1)
    have hxyz' : (-x) + (1 - y) + (1 - z) = ((m + 1 : ℕ) : ℂ) + 1 := by
      push_cast
      linear_combination -hxyz - hsc
    rw [bernoulliSum_one_reflect n ℓ r x y z, corollaire_two_s4_nat hxyz' n ℓ r,
      mul_left_comm ((-1 : ℂ) ^ (ℓ + n + r))]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k' _ ↦ 1 - (k' : ℤ)) ?_ ?_ ?_ ?_
    · intro k' hk'
      rw [Finset.mem_Icc] at hk' ⊢
      omega
    · intro a₁ _ a₂ _ h
      omega
    · intro b hb
      rw [Finset.mem_Icc] at hb
      refine ⟨(1 - b).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k' _
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hy : (1 : ℂ) - y - (k' : ℂ) =
          (-1 : ℂ) * (y - (((1 - (k' : ℤ) : ℤ) : ℂ))) := by
        push_cast
        ring
      have hxy : (-x) + (1 - y) - (k' : ℂ) =
          (-1 : ℂ) * (x + y - (((1 - (k' : ℤ) : ℤ) : ℂ))) := by
        push_cast
        ring
      have hneg1 : (-1 : ℂ) ≠ 0 := by norm_num
      have hsign :
          (-1 : ℂ) ^ (ℓ + n + r) *
            ((-1 : ℂ) ^ ((ℓ : ℤ) + (j : ℤ) - 1) * (-1 : ℂ) ^ ((n : ℤ) + (r : ℤ) - (j : ℤ))) =
          -1 := by
        rw [← zpow_natCast, ← zpow_add₀ hneg1, ← zpow_add₀ hneg1,
          show ((ℓ + n + r : ℕ) : ℤ) + (((ℓ : ℤ) + (j : ℤ) - 1) + ((n : ℤ) + (r : ℤ) - (j : ℤ))) =
            2 * ((ℓ : ℤ) + (n : ℤ) + (r : ℤ)) - 1 by push_cast; ring,
          sub_eq_add_neg, zpow_add₀ hneg1, zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num,
          one_zpow, one_mul, zpow_neg_one, inv_neg, inv_one]
      rw [hy, hxy, mul_zpow, mul_zpow]
      linear_combination (Nat.choose (n + r) j : ℂ) * (Nat.choose (ℓ + r) (r + 1 - j) : ℂ) *
        (y - (((1 - (k' : ℤ) : ℤ) : ℂ))) ^ ((ℓ : ℤ) + (j : ℤ) - 1) *
        (x + y - (((1 - (k' : ℤ) : ℤ) : ℂ))) ^ ((n : ℤ) + (r : ℤ) - (j : ℤ)) * hsign

/-! ### 2. Repaired `Corollaire 3`, `Corollaire 4`, `Corollaire 5`, and witnesses -/

/-- Sharp repaired truncated duality identity for generalized Bernoulli polynomials when
$x + y + z = \alpha$ and $r \ge 1$ (correcting the printed subscript $n + \ell + 1$ to
$n + \ell + r$). -/
theorem corollaire_three_repaired {α x y z : ℂ} (hxyz : x + y + z = α) (n ℓ : ℕ) {r : ℕ}
    (hr : 1 ≤ r) :
    (-1 : ℂ) ^ n *
      (∑ k ∈ Finset.range (n + r),
        (Nat.choose (n + r) k : ℂ) * (Nat.choose (ℓ + k + r) r : ℂ) *
          x ^ (n + r - k) * (genBernoulliPoly α (ℓ + k)).eval y) +
    (-1 : ℂ) ^ (ℓ + r + 1) *
      (∑ k ∈ Finset.range (ℓ + r),
        (Nat.choose (ℓ + r) k : ℂ) * (Nat.choose (n + k + r) r : ℂ) *
          x ^ (ℓ + r - k) * (genBernoulliPoly α (n + k)).eval z) =
    (-1 : ℂ) ^ n * (Nat.choose (ℓ + n + 2 * r) r : ℂ) *
      ((genBernoulliPoly α (n + ℓ + r)).eval (x + y) -
        (genBernoulliPoly α (n + ℓ + r)).eval y) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hs1 := corollaire_two_s1 hxyz n ℓ (r' + 1)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.choose_self,
    Nat.cast_one, one_mul, mul_one, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
    one_mul, mul_one, mul_add, mul_add, eval_genBernoulliPoly_of_add_eq_alpha hxyz n (ℓ + (r' + 1))]
    at hs1
  have hsign1 : (-1 : ℂ) ^ (ℓ + (r' + 1) + 1) = -((-1 : ℂ) ^ (ℓ + (r' + 1))) := by
    rw [pow_succ, mul_neg_one]
  have hsign2 : (-1 : ℂ) ^ (ℓ + (r' + 1)) * (-1 : ℂ) ^ (n + (ℓ + (r' + 1))) = (-1 : ℂ) ^ n := by
    rw [← pow_add, show ℓ + (r' + 1) + (n + (ℓ + (r' + 1))) = 2 * (ℓ + (r' + 1)) + n by omega,
      pow_add, pow_mul]
    norm_num
  have hcomb1 : ℓ + (n + (r' + 1)) + (r' + 1) = ℓ + n + 2 * (r' + 1) := by omega
  have hcomb2 : n + (ℓ + (r' + 1)) + (r' + 1) = ℓ + n + 2 * (r' + 1) := by omega
  have hidx1 : ℓ + (n + (r' + 1)) = n + ℓ + (r' + 1) := by omega
  have hidx2 : n + (ℓ + (r' + 1)) = n + ℓ + (r' + 1) := by omega
  rw [hcomb1, hcomb2, hidx1, hidx2] at hs1
  rw [hsign1, neg_mul]
  linear_combination hs1 +
    (Nat.choose (ℓ + n + 2 * (r' + 1)) (r' + 1) : ℂ) *
      (genBernoulliPoly α (n + ℓ + (r' + 1))).eval (x + y) * hsign2

/-- Sun's relation for classical Bernoulli polynomials ($r = 1, \alpha = 1$). -/
theorem app3_sun_relation_1_16 {x y z : ℂ} (hxyz : x + y + z = 1) (n ℓ : ℕ) :
    (-1 : ℂ) ^ n *
      (∑ k ∈ Finset.range (n + 1),
        (Nat.choose (n + 1) k : ℂ) * (Nat.choose (ℓ + k + 1) 1 : ℂ) *
          x ^ (n + 1 - k) * Polynomial.aeval y (Polynomial.bernoulli (ℓ + k))) +
    (-1 : ℂ) ^ ℓ *
      (∑ k ∈ Finset.range (ℓ + 1),
        (Nat.choose (ℓ + 1) k : ℂ) * (Nat.choose (n + k + 1) 1 : ℂ) *
          x ^ (ℓ + 1 - k) * Polynomial.aeval z (Polynomial.bernoulli (n + k))) =
    (-1 : ℂ) ^ n * (Nat.choose (ℓ + n + 2) 1 : ℂ) *
      (Polynomial.aeval (x + y) (Polynomial.bernoulli (n + ℓ + 1)) -
        Polynomial.aeval y (Polynomial.bernoulli (n + ℓ + 1))) := by
  have h := corollaire_three_repaired hxyz n ℓ (r := 1) (le_refl 1)
  have hsign : (-1 : ℂ) ^ (ℓ + 1 + 1) = (-1 : ℂ) ^ ℓ := by
    rw [show ℓ + 1 + 1 = ℓ + 2 by omega, pow_add]
    norm_num
  simpa only [eval_genBernoulliPoly_one_left, mul_one, hsign] using h

private lemma aeval_bernoulli_add_one_sub (d : ℕ) (t : ℂ) :
    Polynomial.aeval (t + 1) (Polynomial.bernoulli d) -
      Polynomial.aeval t (Polynomial.bernoulli d) = (d : ℂ) * t ^ (d - 1) := by
  rw [← eval_genBernoulliPoly_one_left, ← eval_genBernoulliPoly_one_left,
    eval_genBernoulliPoly_add_one_sub, sub_self, genBernoulliPoly_zero_left,
    Polynomial.derivative_X_pow]
  simp

/-- Counterexample witnessing that the printed $B_{n+\ell+1}^{(\alpha)}$ subscript in Section 4.3
disagrees with the left-hand side at $\alpha = 1, x = 1, y = 1, z = -1, n = 1, \ell = 1, r = 2$.
-/
theorem counterexample_corollaire_three_printed :
    (1 : ℂ) + 1 + (-1) = 1 ∧ (1 : ℕ) ≤ 2 ∧
    (-1 : ℂ) ^ (1 : ℕ) *
      (∑ k ∈ Finset.range (1 + 2),
        (Nat.choose (1 + 2) k : ℂ) * (Nat.choose (1 + k + 2) 2 : ℂ) *
          (1 : ℂ) ^ (1 + 2 - k) * (genBernoulliPoly 1 (1 + k)).eval 1) +
    (-1 : ℂ) ^ (1 + 2 + 1 : ℕ) *
      (∑ k ∈ Finset.range (1 + 2),
        (Nat.choose (1 + 2) k : ℂ) * (Nat.choose (1 + k + 2) 2 : ℂ) *
          (1 : ℂ) ^ (1 + 2 - k) * (genBernoulliPoly 1 (1 + k)).eval (-1)) ≠
    (-1 : ℂ) ^ (1 : ℕ) * (Nat.choose (1 + 1 + 2 * 2) 2 : ℂ) *
      ((genBernoulliPoly 1 (1 + 1 + 1)).eval (1 + 1) -
        (genBernoulliPoly 1 (1 + 1 + 1)).eval 1) := by
  refine ⟨by norm_num, by decide, ?_⟩
  rw [corollaire_three_repaired (α := 1) (x := 1) (y := 1) (z := -1) (by norm_num) 1 1 (r := 2)
    (by decide)]
  simp only [eval_genBernoulliPoly_one_left]
  rw [aeval_bernoulli_add_one_sub 4 1, aeval_bernoulli_add_one_sub 3 1]
  have hch : (Nat.choose (1 + 1 + 2 * 2) 2 : ℂ) = 15 := by
    exact_mod_cast (by decide : Nat.choose (1 + 1 + 2 * 2) 2 = 15)
  rw [hch]
  intro heq
  norm_num at heq

/-- Sharp repaired classical truncated Bernoulli polynomial identity for $r \ge 1$ (correcting
the printed factor $(n + \ell + 1) t^{n+\ell}$ to $(n + \ell + r) t^{n+\ell+r-1}$). -/
theorem corollaire_four_repaired (t : ℂ) (n ℓ : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (-1 : ℂ) ^ n *
      (∑ k ∈ Finset.range (n + r),
        (Nat.choose (n + r) k : ℂ) * (Nat.choose (ℓ + k + r) r : ℂ) *
          Polynomial.aeval t (Polynomial.bernoulli (ℓ + k))) +
    (-1 : ℂ) ^ (ℓ + r + 1) *
      (∑ k ∈ Finset.range (ℓ + r),
        (Nat.choose (ℓ + r) k : ℂ) * (Nat.choose (n + k + r) r : ℂ) *
          Polynomial.aeval (-t) (Polynomial.bernoulli (n + k))) =
    (-1 : ℂ) ^ n * (Nat.choose (n + ℓ + 2 * r) r : ℂ) *
      ((n + ℓ + r : ℕ) : ℂ) * t ^ (n + ℓ + r - 1) := by
  have h := corollaire_three_repaired (α := 1) (x := 1) (y := t) (z := -t) (by ring) n ℓ hr
  simp only [one_pow, mul_one, eval_genBernoulliPoly_one_left] at h
  rw [add_comm 1 t, aeval_bernoulli_add_one_sub (n + ℓ + r) t, add_comm ℓ n] at h
  rw [h]
  ring

/-- Wu–Sun–Pan identity for classical Bernoulli polynomials ($r = 1$). -/
theorem app3_wu_sun_pan_identity_eight (t : ℂ) (n ℓ : ℕ) :
    (-1 : ℂ) ^ n *
      (∑ k ∈ Finset.range (n + 1),
        (Nat.choose (n + 1) k : ℂ) * (Nat.choose (ℓ + k + 1) 1 : ℂ) *
          Polynomial.aeval t (Polynomial.bernoulli (ℓ + k))) +
    (-1 : ℂ) ^ ℓ *
      (∑ k ∈ Finset.range (ℓ + 1),
        (Nat.choose (ℓ + 1) k : ℂ) * (Nat.choose (n + k + 1) 1 : ℂ) *
          Polynomial.aeval (-t) (Polynomial.bernoulli (n + k))) =
    (-1 : ℂ) ^ n * (Nat.choose (n + ℓ + 2) 1 : ℂ) *
      ((n + ℓ + 1 : ℕ) : ℂ) * t ^ (n + ℓ) := by
  have h := corollaire_four_repaired t n ℓ (r := 1) (le_refl 1)
  have hsign : (-1 : ℂ) ^ (ℓ + 1 + 1) = (-1 : ℂ) ^ ℓ := by
    rw [show ℓ + 1 + 1 = ℓ + 2 by omega, pow_add]
    norm_num
  simpa only [mul_one, Nat.add_sub_cancel, hsign] using h

/-- Counterexample witnessing that the printed $(n + \ell + 1) t^{n+\ell}$ right-hand side in
Section 4.3 disagrees with the left-hand side at $t = 1, n = 1, \ell = 1, r = 2$. -/
theorem counterexample_corollaire_four_printed :
    (1 : ℕ) ≤ 2 ∧
    (-1 : ℂ) ^ (1 : ℕ) *
      (∑ k ∈ Finset.range (1 + 2),
        (Nat.choose (1 + 2) k : ℂ) * (Nat.choose (1 + k + 2) 2 : ℂ) *
          Polynomial.aeval (1 : ℂ) (Polynomial.bernoulli (1 + k))) +
    (-1 : ℂ) ^ (1 + 2 + 1 : ℕ) *
      (∑ k ∈ Finset.range (1 + 2),
        (Nat.choose (1 + 2) k : ℂ) * (Nat.choose (1 + k + 2) 2 : ℂ) *
          Polynomial.aeval (-1 : ℂ) (Polynomial.bernoulli (1 + k))) ≠
    (-1 : ℂ) ^ (1 : ℕ) * (Nat.choose (1 + 1 + 2 * 2) 2 : ℂ) *
      ((1 + 1 + 1 : ℕ) : ℂ) * (1 : ℂ) ^ (1 + 1) := by
  refine ⟨by decide, ?_⟩
  rw [corollaire_four_repaired (1 : ℂ) 1 1 (r := 2) (by decide)]
  have hch : (Nat.choose (1 + 1 + 2 * 2) 2 : ℂ) = 15 := by
    exact_mod_cast (by decide : Nat.choose (1 + 1 + 2 * 2) 2 = 15)
  rw [hch]
  intro heq
  norm_num at heq

/-- Vanishing of the diagonal binomial sum with $(\alpha - 2t)^{n+r-k}$ when $r$ is odd. -/
theorem sum_choose_alpha_sub_two_mul_genBernoulliPoly_eq_zero
    (α t : ℂ) (n : ℕ) {r : ℕ} (hr : Odd r) :
    ∑ k ∈ Finset.range (n + r + 1),
      (Nat.choose (n + r) k : ℂ) * (Nat.choose (n + k + r) r : ℂ) *
        (α - 2 * t) ^ (n + r - k) * (genBernoulliPoly α (n + k)).eval t = 0 := by
  have hs1 := corollaire_two_s1 (α := α) (x := α - 2 * t) (y := t) (z := t) (by ring) n n r
  have hodd : (-1 : ℂ) ^ r = -1 := hr.neg_one_pow
  have hsign : (-1 : ℂ) ^ (n + r) = -((-1 : ℂ) ^ n) := by
    rw [pow_add, hodd, mul_neg_one]
  rw [hsign] at hs1
  have h2 :
      2 * ((-1 : ℂ) ^ n *
        ∑ k ∈ Finset.range (n + r + 1),
          (Nat.choose (n + r) k : ℂ) * (Nat.choose (n + k + r) r : ℂ) *
            (α - 2 * t) ^ (n + r - k) * (genBernoulliPoly α (n + k)).eval t) = 0 := by
    linear_combination hs1
  have h0 : (-1 : ℂ) ^ n *
      ∑ k ∈ Finset.range (n + r + 1),
        (Nat.choose (n + r) k : ℂ) * (Nat.choose (n + k + r) r : ℂ) *
          (α - 2 * t) ^ (n + r - k) * (genBernoulliPoly α (n + k)).eval t = 0 :=
    (mul_eq_zero.mp h2).resolve_left (by norm_num)
  exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero n (by norm_num))

/-- Truncated diagonal generalized Bernoulli polynomial identity for odd $r$. -/
theorem corollaire_five_s20 (α t : ℂ) (n : ℕ) {r : ℕ} (hr : Odd r) :
    ∑ k ∈ Finset.range (n + r),
      (Nat.choose (n + r) k : ℂ) * (Nat.choose (n + k + r) r : ℂ) *
        (α - 2 * t) ^ (n + r - k) * (genBernoulliPoly α (n + k)).eval t =
    -(Nat.choose (2 * n + 2 * r) r : ℂ) * (genBernoulliPoly α (2 * n + r)).eval t := by
  have h := sum_choose_alpha_sub_two_mul_genBernoulliPoly_eq_zero α t n hr
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul,
    mul_one, show n + (n + r) + r = 2 * n + 2 * r by omega,
    show n + (n + r) = 2 * n + r by omega] at h
  linear_combination h

/-- Sun's relation for classical Bernoulli polynomials ($\alpha = 1, r = 1$). -/
theorem app3_sun_relation_1_18 (t : ℂ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (Nat.choose (n + 1) k : ℂ) * (Nat.choose (n + k + 1) 1 : ℂ) *
        (1 - 2 * t) ^ (n + 1 - k) * Polynomial.aeval t (Polynomial.bernoulli (n + k)) =
    -(Nat.choose (2 * n + 2) 1 : ℂ) *
      Polynomial.aeval t (Polynomial.bernoulli (2 * n + 1)) := by
  have h := corollaire_five_s20 1 t n (r := 1) (by decide)
  simpa only [eval_genBernoulliPoly_one_left, mul_one] using h

/-! ### 3. Application 4: generalized Chang–Ha identities (`Corollaire 6`) -/

private lemma eval_zero_inv_factorial_deriv_X_pow (m r : ℕ) :
    ((r.factorial : ℂ)⁻¹ •
      (Polynomial.derivative ^ (r + 1) : Module.End ℂ (Polynomial ℂ))
        (Polynomial.X ^ m)).eval 0 =
      if m = r + 1 then ((r + 1 : ℕ) : ℂ) else 0 := by
  have hfac : (r.factorial : ℂ)⁻¹ = ((r + 1 : ℕ) : ℂ) * ((r + 1).factorial : ℂ)⁻¹ := by
    rw [Nat.factorial_succ r, Nat.cast_mul, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)), one_mul]
  rw [hfac, mul_smul, show (Polynomial.X : Polynomial ℂ) ^ m = (Polynomial.X + Polynomial.C 0) ^ m
      by simp,
    inv_factorial_smul_derivative_pow_X_add_C_pow 0 m (r + 1), Polynomial.C_0, add_zero,
    smul_smul, Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul]
  rcases lt_trichotomy m (r + 1) with hlt | heq | hgt
  · simp [Nat.choose_eq_zero_of_lt hlt, show m ≠ r + 1 by omega]
  · subst heq
    simp
  · simp [zero_pow (by omega : m - (r + 1) ≠ 0), show m ≠ r + 1 by omega]

/-- Key intermediate evaluation of the shifted Nielsen–Agoh identity at $\alpha = 1, m = 2, x = 0$
for odd $r$. -/
theorem chang_ha_proof_key_identity (β : ℂ) (n : ℕ) {r : ℕ} (hr : Odd r) :
    2 * ∑ k ∈ Finset.range (n + r + 1),
      (2 - 2 * β) ^ (n + r - k) * (Nat.choose (n + r) k : ℂ) *
        (Nat.choose (n + k + r) r : ℂ) *
          Polynomial.aeval β (Polynomial.bernoulli (n + k)) =
    ((r + 1 : ℕ) : ℂ) * (Nat.choose (n + r) ((r + 1) / 2) : ℂ) *
      (-(β - 1) ^ 2) ^ (n + (r - 1) / 2) := by
  have h := corollaire_one_nielsen_agoh_eval 1 β 0 n n 2 r
  simp only [Nat.cast_ofNat, zero_add, zero_sub, sub_self, umbralBernoulliOp_zero,
    LinearMap.id_apply, eval_genBernoulliPoly_one_left] at h
  have hLHS :
      (∑ k ∈ Finset.range (n + r + 1),
        (2 - 2 * β) ^ (n + r - k) * (Nat.choose (n + r) k : ℂ) *
          (Nat.choose (n + k + r) r : ℂ) * Polynomial.aeval β (Polynomial.bernoulli (n + k))) -
      (∑ k ∈ Finset.range (n + r + 1),
        (-1 : ℂ) ^ (r + n + k) * (2 - 2 * β) ^ (n + r - k) *
          (Nat.choose (n + r) k : ℂ) * (Nat.choose (n + k + r) r : ℂ) *
          Polynomial.aeval (-β + 2 - 1) (Polynomial.bernoulli (n + k))) =
      2 * ∑ k ∈ Finset.range (n + r + 1),
        (2 - 2 * β) ^ (n + r - k) * (Nat.choose (n + r) k : ℂ) *
          (Nat.choose (n + k + r) r : ℂ) *
          Polynomial.aeval β (Polynomial.bernoulli (n + k)) := by
    have hsum :
        ∑ k ∈ Finset.range (n + r + 1),
          (-1 : ℂ) ^ (r + n + k) * (2 - 2 * β) ^ (n + r - k) *
            (Nat.choose (n + r) k : ℂ) * (Nat.choose (n + k + r) r : ℂ) *
            Polynomial.aeval (-β + 2 - 1) (Polynomial.bernoulli (n + k)) =
        -(∑ k ∈ Finset.range (n + r + 1),
          (2 - 2 * β) ^ (n + r - k) * (Nat.choose (n + r) k : ℂ) *
            (Nat.choose (n + k + r) r : ℂ) *
            Polynomial.aeval β (Polynomial.bernoulli (n + k))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show -β + 2 - 1 = 1 - β by ring, ← eval_genBernoulliPoly_one_left,
        eval_genBernoulliPoly_sub 1 (n + k) β, eval_genBernoulliPoly_one_left]
      have hsign : (-1 : ℂ) ^ (r + n + k) * (-1 : ℂ) ^ (n + k) = -1 := by
        rw [← pow_add, show r + n + k + (n + k) = 2 * (n + k) + r by omega, pow_add, pow_mul,
          hr.neg_one_pow]
        norm_num
      calc
        (-1 : ℂ) ^ (r + n + k) * (2 - 2 * β) ^ (n + r - k) * (Nat.choose (n + r) k : ℂ) *
            (Nat.choose (n + k + r) r : ℂ) *
            ((-1 : ℂ) ^ (n + k) * Polynomial.aeval β (Polynomial.bernoulli (n + k)))
            = ((-1 : ℂ) ^ (r + n + k) * (-1 : ℂ) ^ (n + k)) *
                ((2 - 2 * β) ^ (n + r - k) * (Nat.choose (n + r) k : ℂ) *
                  (Nat.choose (n + k + r) r : ℂ) *
                  Polynomial.aeval β (Polynomial.bernoulli (n + k))) := by ring
        _ = -((2 - 2 * β) ^ (n + r - k) * (Nat.choose (n + r) k : ℂ) *
              (Nat.choose (n + k + r) r : ℂ) *
              Polynomial.aeval β (Polynomial.bernoulli (n + k))) := by rw [hsign, neg_one_mul]
    rw [hsum, sub_neg_eq_add, ← two_mul]
  have hpoly :
      (Polynomial.X + Polynomial.C β - 1) ^ (n + r) *
        (Polynomial.X - Polynomial.C β + Polynomial.C (2 : ℂ) - 1) ^ (n + r) =
      ∑ j ∈ Finset.range (n + r + 1),
        ((Nat.choose (n + r) j : ℂ) * (-(β - 1) ^ 2) ^ (n + r - j)) • Polynomial.X ^ (2 * j) := by
    have hprod :
        (Polynomial.X + Polynomial.C β - 1) *
          (Polynomial.X - Polynomial.C β + Polynomial.C (2 : ℂ) - 1) =
        Polynomial.X ^ 2 + Polynomial.C (-(β - 1) ^ 2) := by
      simp only [map_neg, map_pow, map_sub, map_one, map_ofNat]
      ring
    rw [← mul_pow, hprod, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← pow_mul, mul_comm 2 j, Polynomial.smul_eq_C_mul, ← Polynomial.C_pow,
      ← Polynomial.C_eq_natCast, map_mul]
    ring
  have hRHS :
      ((r.factorial : ℂ)⁻¹ •
        (Polynomial.derivative ^ (r + 1) : Module.End ℂ (Polynomial ℂ))
          ((Polynomial.X + Polynomial.C β - 1) ^ (n + r) *
            (Polynomial.X - Polynomial.C β + Polynomial.C (2 : ℂ) - 1) ^ (n + r))).eval 0 =
      ((r + 1 : ℕ) : ℂ) * (Nat.choose (n + r) ((r + 1) / 2) : ℂ) *
        (-(β - 1) ^ 2) ^ (n + (r - 1) / 2) := by
    obtain ⟨q, rfl⟩ := hr
    have hq1 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
    have hq2 : (2 * q + 1 - 1) / 2 = q := by omega
    rw [hq1, hq2, hpoly, map_sum, Finset.smul_sum, Polynomial.eval_finsetSum,
      Finset.sum_eq_single (q + 1)]
    · rw [map_smul, smul_comm, Polynomial.eval_smul, smul_eq_mul,
        eval_zero_inv_factorial_deriv_X_pow (2 * (q + 1)) (2 * q + 1),
        ite_eq_left (by omega), show n + (2 * q + 1) - (q + 1) = n + q by omega]
      ring
    · intro j _ hne
      rw [map_smul, smul_comm, Polynomial.eval_smul, smul_eq_mul,
        eval_zero_inv_factorial_deriv_X_pow (2 * j) (2 * q + 1),
        ite_eq_right (by omega), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega : q + 1 < n + (2 * q + 1) + 1)) hnot
  rw [← hLHS, h, hRHS]

/-- Sharp repaired generalized Chang–Ha polynomial identity for $x \ne 1$ and odd $r$ (correcting
the printed sign $(-1)^{n+(r+1)/2}$ to $(-1)^{n+(r-1)/2}$ and the denominator $2^{n+r}$ to
$2^{n+r+1}$). -/
theorem corollaire_six_cor1_repaired {x : ℂ} (hx : x ≠ 1) (n : ℕ) {r : ℕ} (hr : Odd r) :
    ∑ k ∈ Finset.range (n + r + 1),
      (Nat.choose (n + r) k : ℂ) * (Nat.choose (n + k + r) r : ℂ) *
        (Polynomial.aeval x (Polynomial.bernoulli (n + k)) /
          ((2 : ℂ) ^ k * (1 - x) ^ ((n : ℤ) + (k : ℤ) - 1))) =
    (-1 : ℂ) ^ (n + (r - 1) / 2) * (((r + 1 : ℕ) : ℂ) / (2 : ℂ) ^ (n + r + 1)) *
      (Nat.choose (n + r) ((r + 1) / 2) : ℂ) := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hr1 : 1 ≤ r := hr.pos
  have hkey := congrArg
    (fun z : ℂ ↦ z / (2 * (2 : ℂ) ^ (n + r) * (1 - x) ^ (2 * n + r - 1)))
    (chang_ha_proof_key_identity x n hr)
  have hLHS :
      (2 * ∑ k ∈ Finset.range (n + r + 1),
        (2 - 2 * x) ^ (n + r - k) * (Nat.choose (n + r) k : ℂ) *
          (Nat.choose (n + k + r) r : ℂ) *
            Polynomial.aeval x (Polynomial.bernoulli (n + k))) /
        (2 * (2 : ℂ) ^ (n + r) * (1 - x) ^ (2 * n + r - 1)) =
      ∑ k ∈ Finset.range (n + r + 1),
        (Nat.choose (n + r) k : ℂ) * (Nat.choose (n + k + r) r : ℂ) *
          (Polynomial.aeval x (Polynomial.bernoulli (n + k)) /
            ((2 : ℂ) ^ k * (1 - x) ^ ((n : ℤ) + (k : ℤ) - 1))) := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ n + r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h2x : (2 - 2 * x) ^ (n + r - k) = (2 : ℂ) ^ (n + r - k) * (1 - x) ^ (n + r - k) := by
      rw [show 2 - 2 * x = 2 * (1 - x) by ring, mul_pow]
    have h2pow : (2 : ℂ) ^ (n + r) = (2 : ℂ) ^ (n + r - k) * (2 : ℂ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkle]
    have hzpow :
        (1 - x) ^ (n + r - k) / (1 - x) ^ (2 * n + r - 1) =
          ((1 - x) ^ ((n : ℤ) + (k : ℤ) - 1))⁻¹ := by
      rw [← zpow_natCast (1 - x) (n + r - k), ← zpow_natCast (1 - x) (2 * n + r - 1),
        ← zpow_sub₀ h1x,
        show ((n + r - k : ℕ) : ℤ) - ((2 * n + r - 1 : ℕ) : ℤ) =
          -((n : ℤ) + (k : ℤ) - 1) by omega,
        zpow_neg]
    have h2pow_ne : (2 : ℂ) ^ (n + r - k) ≠ 0 := pow_ne_zero _ h2
    have h2k_ne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ h2
    have h1x_pow_ne : (1 - x) ^ (2 * n + r - 1) ≠ 0 := pow_ne_zero _ h1x
    have h1x_zpow_ne : (1 - x) ^ ((n : ℤ) + (k : ℤ) - 1) ≠ 0 := zpow_ne_zero _ h1x
    rw [h2x, h2pow]
    calc
      2 * (2 ^ (n + r - k) * (1 - x) ^ (n + r - k) * (Nat.choose (n + r) k : ℂ) *
          (Nat.choose (n + k + r) r : ℂ) * Polynomial.aeval x (Polynomial.bernoulli (n + k))) /
          (2 * (2 ^ (n + r - k) * 2 ^ k) * (1 - x) ^ (2 * n + r - 1))
          = (Nat.choose (n + r) k : ℂ) * (Nat.choose (n + k + r) r : ℂ) *
              Polynomial.aeval x (Polynomial.bernoulli (n + k)) *
              ((1 - x) ^ (n + r - k) / (1 - x) ^ (2 * n + r - 1)) * ((2 : ℂ) ^ k)⁻¹ := by
              field_simp [h2, h2pow_ne, h2k_ne, h1x_pow_ne]
      _ = (Nat.choose (n + r) k : ℂ) * (Nat.choose (n + k + r) r : ℂ) *
            (Polynomial.aeval x (Polynomial.bernoulli (n + k)) /
              ((2 : ℂ) ^ k * (1 - x) ^ ((n : ℤ) + (k : ℤ) - 1))) := by
            rw [hzpow]
            field_simp [h2k_ne, h1x_zpow_ne]
  have hRHS :
      (((r + 1 : ℕ) : ℂ) * (Nat.choose (n + r) ((r + 1) / 2) : ℂ) *
        (-(x - 1) ^ 2) ^ (n + (r - 1) / 2)) /
          (2 * (2 : ℂ) ^ (n + r) * (1 - x) ^ (2 * n + r - 1)) =
      (-1 : ℂ) ^ (n + (r - 1) / 2) * (((r + 1 : ℕ) : ℂ) / (2 : ℂ) ^ (n + r + 1)) *
        (Nat.choose (n + r) ((r + 1) / 2) : ℂ) := by
    obtain ⟨q, rfl⟩ := hr
    have hq1 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
    have hq2 : (2 * q + 1 - 1) / 2 = q := by omega
    have hsq : -(x - 1) ^ 2 = (-1 : ℂ) * (1 - x) ^ 2 := by ring
    have hexp : 2 * (n + q) = 2 * n + (2 * q + 1) - 1 := by omega
    rw [hq1, hq2, hsq, mul_pow, ← pow_mul, hexp, pow_succ']
    have h1x_pow_ne : (1 - x) ^ (2 * n + (2 * q + 1) - 1) ≠ 0 := pow_ne_zero _ h1x
    have h2_pow_ne : (2 : ℂ) ^ (n + (2 * q + 1)) ≠ 0 := pow_ne_zero _ h2
    field_simp [h2, h2_pow_ne, h1x_pow_ne]
  rw [hLHS, hRHS] at hkey
  exact hkey

/-- Counterexample witnessing that the printed sign $(-1)^{n+(r+1)/2}$ and power $2^{n+r}$ in
Section 4.4 disagree with the left-hand side at $x = 0, n = 1, r = 1$. -/
theorem counterexample_corollaire_six_cor1_printed :
    (0 : ℂ) ≠ 1 ∧ Odd (1 : ℕ) ∧
    ∑ k ∈ Finset.range (1 + 1 + 1),
      (Nat.choose (1 + 1) k : ℂ) * (Nat.choose (1 + k + 1) 1 : ℂ) *
        (Polynomial.aeval (0 : ℂ) (Polynomial.bernoulli (1 + k)) /
          ((2 : ℂ) ^ k * (1 - (0 : ℂ)) ^ ((1 : ℤ) + (k : ℤ) - 1))) ≠
    (-1 : ℂ) ^ (1 + (1 + 1) / 2) * (((1 + 1 : ℕ) : ℂ) / (2 : ℂ) ^ (1 + 1)) *
      (Nat.choose (1 + 1) ((1 + 1) / 2) : ℂ) := by
  refine ⟨by norm_num, by decide, ?_⟩
  have h := corollaire_six_cor1_repaired (x := 0) (by norm_num) 1 (r := 1) (by decide)
  simp only [Nat.cast_one] at h
  rw [h]
  intro heq
  norm_num at heq

/-- Classical Bernoulli number identity from Application 4 over $\mathbb{C}$ for odd $r$. -/
theorem corollaire_six_fi2 (n : ℕ) {r : ℕ} (hr : Odd r) :
    ∑ k ∈ Finset.Icc n (2 * n + r),
      (Nat.choose (n + r) (k - n) : ℂ) * (Nat.choose (k + r) r : ℂ) *
        ((_root_.bernoulli k : ℂ) / (2 : ℂ) ^ k) =
    ((-1 : ℂ) ^ (n + (r - 1) / 2) * ((r + 1 : ℕ) : ℂ) / (2 : ℂ) ^ (2 * n + r + 1)) *
      (Nat.choose (n + r) ((r + 1) / 2) : ℂ) := by
  have h := congrArg (· / (2 : ℂ) ^ n)
    (corollaire_six_cor1_repaired (x := (0 : ℂ)) (by norm_num) n hr)
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n h2
  have hLHS :
      (∑ k ∈ Finset.range (n + r + 1),
        (Nat.choose (n + r) k : ℂ) * (Nat.choose (n + k + r) r : ℂ) *
          (Polynomial.aeval (0 : ℂ) (Polynomial.bernoulli (n + k)) /
            ((2 : ℂ) ^ k * (1 - (0 : ℂ)) ^ ((n : ℤ) + (k : ℤ) - 1)))) / (2 : ℂ) ^ n =
      ∑ k ∈ Finset.Icc n (2 * n + r),
        (Nat.choose (n + r) (k - n) : ℂ) * (Nat.choose (k + r) r : ℂ) *
          ((_root_.bernoulli k : ℂ) / (2 : ℂ) ^ k) := by
    rw [Finset.sum_div]
    refine Finset.sum_bij (fun k _ ↦ n + k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc]
      omega
    · intro a₁ _ a₂ _ ha
      omega
    · intro b hb
      rw [Finset.mem_Icc] at hb
      refine ⟨b - n, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _
      have h0 : Polynomial.aeval (0 : ℂ) (Polynomial.bernoulli (n + k)) =
          (_root_.bernoulli (n + k) : ℂ) := by
        rw [← eval_genBernoulliPoly_one_left, eval_zero_genBernoulliPoly, genBernoulliNum_one_left]
      have h2k : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k h2
      rw [h0, sub_zero, one_zpow, mul_one, Nat.add_sub_cancel_left, add_right_comm n k r, pow_add]
      field_simp [h2n, h2k]
  have hRHS :
      ((-1 : ℂ) ^ (n + (r - 1) / 2) * (((r + 1 : ℕ) : ℂ) / (2 : ℂ) ^ (n + r + 1)) *
        (Nat.choose (n + r) ((r + 1) / 2) : ℂ)) / (2 : ℂ) ^ n =
      ((-1 : ℂ) ^ (n + (r - 1) / 2) * ((r + 1 : ℕ) : ℂ) / (2 : ℂ) ^ (2 * n + r + 1)) *
        (Nat.choose (n + r) ((r + 1) / 2) : ℂ) := by
    have hpow : (2 : ℂ) ^ (2 * n + r + 1) = (2 : ℂ) ^ (n + r + 1) * (2 : ℂ) ^ n := by
      rw [← pow_add, show n + r + 1 + n = 2 * n + r + 1 by omega]
    have h2nr : (2 : ℂ) ^ (n + r + 1) ≠ 0 := pow_ne_zero _ h2
    rw [hpow]
    field_simp [h2n, h2nr]
  rw [hLHS, hRHS] at h
  exact h

/-- Classical Bernoulli number identity from Application 4 over $\mathbb{Q}$ for odd $r$. -/
theorem corollaire_six_fi2_rat (n : ℕ) {r : ℕ} (hr : Odd r) :
    ∑ k ∈ Finset.Icc n (2 * n + r),
      (Nat.choose (n + r) (k - n) : ℚ) * (Nat.choose (k + r) r : ℚ) *
        (_root_.bernoulli k / (2 : ℚ) ^ k) =
    ((-1 : ℚ) ^ (n + (r - 1) / 2) * ((r + 1 : ℕ) : ℚ) / (2 : ℚ) ^ (2 * n + r + 1)) *
      (Nat.choose (n + r) ((r + 1) / 2) : ℚ) := by
  apply Rat.cast_injective (α := ℂ)
  have h := corollaire_six_fi2 n hr
  push_cast at h ⊢
  exact h

/-- Chang–Ha recurrence identity for classical Bernoulli numbers ($r = 1, n \ge 1$). -/
theorem app4_chang_ha_cor1b {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc n (2 * n),
      (Nat.choose (n + 1) (k - n) : ℚ) * ((k + 1 : ℕ) : ℚ) *
        (_root_.bernoulli k / (2 : ℚ) ^ k) =
    (-1 : ℚ) ^ n * ((n + 1 : ℕ) : ℚ) / (2 : ℚ) ^ (2 * n + 1) := by
  have h := corollaire_six_fi2_rat n (r := 1) (by decide)
  rw [show 2 * n + 1 = (2 * n) + 1 by rfl, Finset.sum_Icc_succ_top (by omega : n ≤ 2 * n + 1),
    bernoulli_two_mul_add_one_eq_zero hn, zero_div, mul_zero, add_zero] at h
  have hsum :
      ∑ k ∈ Finset.Icc n (2 * n),
        (Nat.choose (n + 1) (k - n) : ℚ) * (Nat.choose (k + 1) 1 : ℚ) *
          (_root_.bernoulli k / (2 : ℚ) ^ k) =
      ∑ k ∈ Finset.Icc n (2 * n),
        (Nat.choose (n + 1) (k - n) : ℚ) * ((k + 1 : ℕ) : ℚ) *
          (_root_.bernoulli k / (2 : ℚ) ^ k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.choose_one_right]
  rw [hsum] at h
  have hRHS :
      ((-1 : ℚ) ^ (n + (1 - 1) / 2) * ((1 + 1 : ℕ) : ℚ) / (2 : ℚ) ^ (2 * n + 1 + 1)) *
        (Nat.choose (n + 1) ((1 + 1) / 2) : ℚ) =
      (-1 : ℚ) ^ n * ((n + 1 : ℕ) : ℚ) / (2 : ℚ) ^ (2 * n + 1) := by
    rw [show (1 - 1) / 2 = 0 by decide, show (1 + 1) / 2 = 1 by decide, add_zero,
      Nat.choose_one_right, pow_succ (2 : ℚ) (2 * n + 1)]
    have h2 : (2 : ℚ) ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [h2]
    ring
  exact h.trans hRHS

/-! ### 4. Non-integer complex-order benchmark witness -/

private lemma genBernoulliNum_one_right (α : ℂ) : genBernoulliNum α 1 = -α / 2 := by
  have href := eval_genBernoulliPoly_sub α 1 0
  rw [sub_zero, pow_one, eval_zero_genBernoulliPoly, eval_genBernoulliPoly α 1 α] at href
  rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton] at href
  simp only [Nat.sub_zero, Nat.sub_self, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one,
    one_mul, pow_one, pow_zero, mul_one, genBernoulliNum_zero_right] at href
  linear_combination href / 2

private lemma eval_genBernoulliPoly_one_right (α x : ℂ) :
    (genBernoulliPoly α 1).eval x = x - α / 2 := by
  rw [eval_genBernoulliPoly, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  simp only [Nat.sub_zero, Nat.sub_self, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one,
    one_mul, pow_one, pow_zero, mul_one, genBernoulliNum_zero_right, genBernoulliNum_one_right]
  ring

/-- Non-degenerate intended-domain witness evaluating `genBernoulliPoly (1 / 2 + Complex.I) 1` at
$x = i$ and verifying joint satisfiability of `main_identity_eval`, `corollaire_three_repaired`,
`corollaire_five_s20`, and `corollaire_six_cor1_repaired` at non-integer complex parameters. -/
theorem non_integer_complex_order_benchmark :
    let α : ℂ := 1 / 2 + Complex.I
    let x : ℂ := Complex.I
    let y : ℂ := 2 - Complex.I
    let z : ℂ := α - x - y
    (genBernoulliPoly α 1).eval x = -1 / 4 + Complex.I / 2 ∧
    (genBernoulliPoly α 1).eval x ≠ 0 ∧
    x + y + z = α ∧ (1 : ℕ) ≤ 3 ∧ Odd (3 : ℕ) ∧ x ≠ 1 ∧
    ((∑ k ∈ Finset.range (1 + 3 + 1),
      x ^ (1 + 3 - k) * (Nat.choose (1 + 3) k : ℂ) *
        (Nat.choose (1 + k + 3) 3 : ℂ) * (genBernoulliPoly α (1 + k)).eval y) +
    (-1 : ℂ) ^ (1 + 1 + 3 + 1) *
      (∑ k ∈ Finset.range (1 + 3 + 1),
        x ^ (1 + 3 - k) * (Nat.choose (1 + 3) k : ℂ) *
          (Nat.choose (1 + k + 3) 3 : ℂ) *
            (genBernoulliPoly α (1 + k)).eval (α + (2 : ℕ) - x - y)) =
    (umbralBernoulliOp (α - 1)
      (((3 : ℕ).factorial : ℂ)⁻¹ •
        (Polynomial.derivative ^ (3 + 1) : Module.End ℂ (Polynomial ℂ))
          (∑ k ∈ Finset.Icc (1 : ℕ) 2,
            (Polynomial.X - Polynomial.C (k : ℂ)) ^ (1 + 3) *
              (Polynomial.X + Polynomial.C x - Polynomial.C (k : ℂ)) ^ (1 + 3)))).eval y) ∧
    ((-1 : ℂ) ^ (1 : ℕ) *
      (∑ k ∈ Finset.range (1 + 3),
        (Nat.choose (1 + 3) k : ℂ) * (Nat.choose (1 + k + 3) 3 : ℂ) *
          x ^ (1 + 3 - k) * (genBernoulliPoly α (1 + k)).eval y) +
    (-1 : ℂ) ^ (1 + 3 + 1 : ℕ) *
      (∑ k ∈ Finset.range (1 + 3),
        (Nat.choose (1 + 3) k : ℂ) * (Nat.choose (1 + k + 3) 3 : ℂ) *
          x ^ (1 + 3 - k) * (genBernoulliPoly α (1 + k)).eval z) =
    (-1 : ℂ) ^ (1 : ℕ) * (Nat.choose (1 + 1 + 2 * 3) 3 : ℂ) *
      ((genBernoulliPoly α (1 + 1 + 3)).eval (x + y) -
        (genBernoulliPoly α (1 + 1 + 3)).eval y)) ∧
    (∑ k ∈ Finset.range (1 + 3),
      (Nat.choose (1 + 3) k : ℂ) * (Nat.choose (1 + k + 3) 3 : ℂ) *
        (α - 2 * x) ^ (1 + 3 - k) * (genBernoulliPoly α (1 + k)).eval x =
    -(Nat.choose (2 * 1 + 2 * 3) 3 : ℂ) * (genBernoulliPoly α (2 * 1 + 3)).eval x) ∧
    (∑ k ∈ Finset.range (1 + 3 + 1),
      (Nat.choose (1 + 3) k : ℂ) * (Nat.choose (1 + k + 3) 3 : ℂ) *
        (Polynomial.aeval x (Polynomial.bernoulli (1 + k)) /
          ((2 : ℂ) ^ k * (1 - x) ^ ((1 : ℤ) + (k : ℤ) - 1))) = 3 / 4) := by
  intro α x y z
  have hxyz : x + y + z = α := by dsimp [α, x, y, z]; ring
  have hx1 : x ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    simp [x] at him
  have hmain := main_identity_eval α x y 1 1 3 2
  have hcor3 := corollaire_three_repaired hxyz 1 1 (r := 3) (by decide)
  have hcor5 := corollaire_five_s20 α x 1 (r := 3) (by decide)
  have hcor6 := corollaire_six_cor1_repaired hx1 1 (r := 3) (by decide)
  simp only [Nat.cast_one] at hcor6
  have heval : (genBernoulliPoly α 1).eval x = -1 / 4 + Complex.I / 2 := by
    rw [eval_genBernoulliPoly_one_right]
    dsimp [α, x]
    ring
  have hne : (genBernoulliPoly α 1).eval x ≠ 0 := by
    rw [heval]
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre
  have hcor6_val :
      (-1 : ℂ) ^ (1 + (3 - 1) / 2) * (((3 + 1 : ℕ) : ℂ) / (2 : ℂ) ^ (1 + 3 + 1)) *
        (Nat.choose (1 + 3) ((3 + 1) / 2) : ℂ) = 3 / 4 := by
    have hch : (Nat.choose (1 + 3) ((3 + 1) / 2) : ℂ) = 6 := by
      exact_mod_cast (by decide : Nat.choose (1 + 3) ((3 + 1) / 2) = 6)
    rw [hch]
    norm_num
  exact ⟨heval, hne, hxyz, by decide, by decide, hx1, hmain, hcor3, hcor5,
    hcor6.trans hcor6_val⟩

end Papers.arxiv_2001_09323
