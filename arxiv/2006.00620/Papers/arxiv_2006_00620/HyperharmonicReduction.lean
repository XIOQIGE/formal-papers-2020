module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mümün Can, Levent Kargın, Ayhan Dil, Gültekin Soylu, "Euler sums of generalized harmonic numbers
and connected extensions", arXiv:2006.00620v2 (revised March 17, 2021),
https://arxiv.org/abs/2006.00620. Original paper copyright (c) 2020-2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2006_00620.PolylogGenerating
public import Papers.arxiv_2006_00620.Stirling

/-!
# Theorem 2: Elementary-Symmetric Reduction and Stirling Formula for $H_n^{(p, q + 1)}$

This module formalizes the reduction from generalized hyperharmonic numbers $H_n^{(p, q + 1)}$
to generalized harmonic numbers $H_n^{(p - k)}$ from Section 2 (Theorem 2) of Mümün Can,
Levent Kargın, Ayhan Dil, and Gültekin Soylu, *"Euler sums of generalized harmonic numbers and
connected extensions"* (`arXiv:2006.00620v2`):
* the inductive partial elementary-symmetric reduction
  (`descFactorial_mul_genHyperharmonic_succ`, Eq. `(18)`);
* Theorem 2 (`factorial_mul_genHyperharmonic_succ`, Eq. `(17)`), expressing
  $q!\, H_n^{(p, q + 1)}$ via $(n + 1)$-Stirling numbers of the first kind;
* the expanded ordinary-Stirling representation (`genHyperharmonic_succ_eq_sum_stirlingFirst`)
  via the Nyul--Rácz identity.

## Main declarations

- `Papers.arxiv_2006_00620.descFactorial_mul_genHyperharmonic_succ`: inductive
  elementary-symmetric reduction of $\bigl(\prod_{i=0}^{r-1} (q + 1 - r + i)\bigr)
  H_n^{(p, q + 1)}$.
- `Papers.arxiv_2006_00620.factorial_mul_genHyperharmonic_succ`: Theorem 2 closed formula for
  $q!\, H_n^{(p, q + 1)}$.
- `Papers.arxiv_2006_00620.genHyperharmonic_succ_eq_sum_stirlingFirst`: ordinary-Stirling
  and binomial expansion of $H_n^{(p, q + 1)}$.

## Source correspondence

- `arXiv:2006.00620v2`, Section 2, Theorem 2 (Eq. `(17)`, Eq. `(18)`, `main.tex` lines 433–499):
  `descFactorial_mul_genHyperharmonic_succ`, `factorial_mul_genHyperharmonic_succ`,
  `genHyperharmonic_succ_eq_sum_stirlingFirst`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2006_00620

open Harmonic

private lemma multiset_esymm_cons {R : Type*} [CommSemiring R] (a : R) (s : Multiset R) (m : ℕ) :
    (a ::ₘ s).esymm (m + 1) = s.esymm (m + 1) + a * s.esymm m := by
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]

private lemma eval_esymm_fin_succ_shift (a r m : ℕ) :
    MvPolynomial.eval (fun i : Fin (r + 1) ↦ a + i.val)
        (MvPolynomial.esymm (Fin (r + 1)) ℕ (m + 1)) =
      MvPolynomial.eval (fun i : Fin r ↦ a + 1 + i.val) (MvPolynomial.esymm (Fin r) ℕ (m + 1)) +
        a * MvPolynomial.eval (fun i : Fin r ↦ a + 1 + i.val) (MvPolynomial.esymm (Fin r) ℕ m) := by
  let g : Fin (r + 1) → ℕ := fun i ↦ a + i.val
  let g' : Fin r → ℕ := fun i ↦ a + 1 + i.val
  have he1 : MvPolynomial.eval g (MvPolynomial.esymm (Fin (r + 1)) ℕ (m + 1)) =
      (((Finset.univ : Finset (Fin (r + 1))).val.map g).esymm (m + 1)) := by
    simpa using MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin (r + 1)) ℕ (m + 1) g
  have he2 : MvPolynomial.eval g' (MvPolynomial.esymm (Fin r) ℕ (m + 1)) =
      (((Finset.univ : Finset (Fin r)).val.map g').esymm (m + 1)) := by
    simpa using MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin r) ℕ (m + 1) g'
  have he3 : MvPolynomial.eval g' (MvPolynomial.esymm (Fin r) ℕ m) =
      (((Finset.univ : Finset (Fin r)).val.map g').esymm m) := by
    simpa using MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin r) ℕ m g'
  have huniv :
      (Finset.univ : Finset (Fin (r + 1))).val.map g =
        a ::ₘ ((Finset.univ : Finset (Fin r)).val.map g') := by
    rw [Fin.univ_succ, Finset.cons_val, Multiset.map_cons, Finset.map_val, Multiset.map_map]
    refine congrArg (a ::ₘ ·) ?_
    refine congrArg (fun h ↦ Multiset.map h (Finset.univ : Finset (Fin r)).val) ?_
    ext i
    dsimp [g, g']
    omega
  rw [he1, he2, he3, huniv, multiset_esymm_cons]

private lemma eval_esymm_fin_eq_zero_of_lt {r m : ℕ} (h : r < m) (f : Fin r → ℕ) :
    MvPolynomial.eval f (MvPolynomial.esymm (Fin r) ℕ m) = 0 := by
  have he : MvPolynomial.eval f (MvPolynomial.esymm (Fin r) ℕ m) =
      (((Finset.univ : Finset (Fin r)).val.map f).esymm m) := by
    simpa using MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin r) ℕ m f
  rw [he]
  exact Multiset.esymm_of_card_lt (by simpa using h)

/-- Partial elementary-symmetric reduction identity for $H_n^{(p, q + 1)}$ ($r \le q$):
$\bigl(\prod_{i=0}^{r-1} (q + 1 - r + i)\bigr) H_n^{(p, q + 1)} =
\sum_{k=0}^r (-1)^k e_{r - k}(n + q + 1 - r, \dots, n + q) H_n^{(p - k, q + 1 - r)}$. -/
theorem descFactorial_mul_genHyperharmonic_succ (p : ℤ) {q r : ℕ} (hr : r ≤ q) (n : ℕ) :
    (∏ i ∈ Finset.range r, ((q + 1 - r + i : ℕ) : ℝ)) *
        genHyperharmonic p ((q : ℤ) + 1) n =
      ∑ k ∈ Finset.range (r + 1),
        (-1 : ℝ) ^ k *
          (MvPolynomial.eval (fun i : Fin r ↦ n + (q + 1 - r) + i.val)
            (MvPolynomial.esymm (Fin r) ℕ (r - k)) : ℝ) *
          genHyperharmonic (p - (k : ℤ)) ((q : ℤ) + 1 - (r : ℤ)) n := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    have hr_le : r ≤ q := Nat.le_of_succ_le hr
    have hprod :
        ∏ i ∈ Finset.range (r + 1), ((q + 1 - (r + 1) + i : ℕ) : ℝ) =
          ((q - r : ℕ) : ℝ) * ∏ i ∈ Finset.range r, ((q + 1 - r + i : ℕ) : ℝ) := by
      rw [Finset.prod_range_succ', add_zero, show q + 1 - (r + 1) = q - r by omega, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      congr 1
      omega
    rw [hprod, mul_assoc, ih hr_le, Finset.mul_sum]
    let f_prev : Fin r → ℕ := fun i ↦ n + (q + 1 - r) + i.val
    let f_next : Fin (r + 1) → ℕ := fun i ↦ n + (q + 1 - (r + 1)) + i.val
    have hstep_red : ∀ k : ℕ,
        ((q - r : ℕ) : ℝ) * genHyperharmonic (p - (k : ℤ)) ((q : ℤ) + 1 - (r : ℤ)) n =
          ((n + (q - r) : ℕ) : ℝ) *
              genHyperharmonic (p - (k : ℤ)) ((q : ℤ) + 1 - ((r + 1 : ℕ) : ℤ)) n -
            genHyperharmonic (p - ((k + 1 : ℕ) : ℤ)) ((q : ℤ) + 1 - ((r + 1 : ℕ) : ℤ)) n := by
      intro k
      have hred := genHyperharmonic_reduction (p - (k : ℤ)) ((q : ℤ) + 1 - (r : ℤ)) n
      have hq1 : (((q : ℤ) + 1 - (r : ℤ) : ℤ) : ℝ) - 1 = ((q - r : ℕ) : ℝ) := by
        rw [Nat.cast_sub hr_le]; push_cast; ring
      have hq2 : (n : ℝ) + (((q : ℤ) + 1 - (r : ℤ) : ℤ) : ℝ) - 1 = ((n + (q - r) : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_sub hr_le]; push_cast; ring
      have hq3 : (q : ℤ) + 1 - (r : ℤ) - 1 = (q : ℤ) + 1 - ((r + 1 : ℕ) : ℤ) := by
        push_cast; ring
      have hp3 : p - (k : ℤ) - 1 = p - ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hq1, hq2, hq3, hp3] at hred
      exact hred
    have hsplit :
        ∑ k ∈ Finset.range (r + 1),
            ((q - r : ℕ) : ℝ) *
              ((-1 : ℝ) ^ k *
                (MvPolynomial.eval f_prev (MvPolynomial.esymm (Fin r) ℕ (r - k)) : ℝ) *
                genHyperharmonic (p - (k : ℤ)) ((q : ℤ) + 1 - (r : ℤ)) n) =
          (∑ k ∈ Finset.range (r + 1),
              (-1 : ℝ) ^ k *
                (((n + (q - r) : ℕ) : ℝ) *
                  (MvPolynomial.eval f_prev (MvPolynomial.esymm (Fin r) ℕ (r - k)) : ℝ)) *
                genHyperharmonic (p - (k : ℤ)) ((q : ℤ) + 1 - ((r + 1 : ℕ) : ℤ)) n) +
          ∑ k ∈ Finset.range (r + 1),
            (-1 : ℝ) ^ (k + 1) *
              (MvPolynomial.eval f_prev (MvPolynomial.esymm (Fin r) ℕ (r - k)) : ℝ) *
              genHyperharmonic (p - ((k + 1 : ℕ) : ℤ)) ((q : ℤ) + 1 - ((r + 1 : ℕ) : ℤ)) n := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hrk := hstep_red k
      have hmul :
          ((q - r : ℕ) : ℝ) *
              ((-1 : ℝ) ^ k *
                (MvPolynomial.eval f_prev (MvPolynomial.esymm (Fin r) ℕ (r - k)) : ℝ) *
                genHyperharmonic (p - (k : ℤ)) ((q : ℤ) + 1 - (r : ℤ)) n) =
            (-1 : ℝ) ^ k *
              (MvPolynomial.eval f_prev (MvPolynomial.esymm (Fin r) ℕ (r - k)) : ℝ) *
              (((q - r : ℕ) : ℝ) *
                genHyperharmonic (p - (k : ℤ)) ((q : ℤ) + 1 - (r : ℤ)) n) := by ring
      rw [hmul, hrk, pow_succ]
      ring
    change ∑ k ∈ Finset.range (r + 1),
        ((q - r : ℕ) : ℝ) *
          ((-1 : ℝ) ^ k *
            (MvPolynomial.eval f_prev (MvPolynomial.esymm (Fin r) ℕ (r - k)) : ℝ) *
            genHyperharmonic (p - (k : ℤ)) ((q : ℤ) + 1 - (r : ℤ)) n) =
      ∑ k ∈ Finset.range (r + 2),
        (-1 : ℝ) ^ k *
          (MvPolynomial.eval f_next (MvPolynomial.esymm (Fin (r + 1)) ℕ (r + 1 - k)) : ℝ) *
          genHyperharmonic (p - (k : ℤ)) ((q : ℤ) + 1 - ((r + 1 : ℕ) : ℤ)) n
    rw [hsplit]
    rw [Finset.sum_range_succ' _ (r + 1), Finset.sum_range_succ' _ r]
    have hf_eq : f_next = fun i : Fin (r + 1) ↦ (n + (q - r)) + i.val := by
      ext i; dsimp [f_next]; omega
    have hf_prev_eq : f_prev = fun i : Fin r ↦ (n + (q - r)) + 1 + i.val := by
      ext i; dsimp [f_prev]; omega
    have h0_term :
        (MvPolynomial.eval f_next (MvPolynomial.esymm (Fin (r + 1)) ℕ (r + 1)) : ℝ) =
          ((n + (q - r) : ℕ) : ℝ) *
            (MvPolynomial.eval f_prev (MvPolynomial.esymm (Fin r) ℕ r) : ℝ) := by
      rw [hf_eq, hf_prev_eq, eval_esymm_fin_succ_shift (n + (q - r)) r r,
        eval_esymm_fin_eq_zero_of_lt r.lt_succ_self]
      simp
    simp only [Nat.sub_zero, pow_zero, one_mul, Int.ofNat_zero, sub_zero]
    rw [h0_term]
    rw [Finset.sum_range_succ _ r]
    have hr_top :
        (-1 : ℝ) ^ (r + 1) *
          (MvPolynomial.eval f_next (MvPolynomial.esymm (Fin (r + 1)) ℕ (r + 1 - (r + 1))) : ℝ) *
          genHyperharmonic (p - ((r + 1 : ℕ) : ℤ)) ((q : ℤ) + 1 - ((r + 1 : ℕ) : ℤ)) n =
        (-1 : ℝ) ^ (r + 1) *
          (MvPolynomial.eval f_prev (MvPolynomial.esymm (Fin r) ℕ (r - r)) : ℝ) *
          genHyperharmonic (p - ((r + 1 : ℕ) : ℤ)) ((q : ℤ) + 1 - ((r + 1 : ℕ) : ℤ)) n := by
      simp
    rw [Finset.sum_range_succ _ r, hr_top]
    have hmid :
        ∑ k ∈ Finset.range r,
            (-1 : ℝ) ^ (k + 1) *
              (((n + (q - r) : ℕ) : ℝ) *
                (MvPolynomial.eval f_prev (MvPolynomial.esymm (Fin r) ℕ (r - (k + 1))) : ℝ)) *
              genHyperharmonic (p - ((k + 1 : ℕ) : ℤ)) ((q : ℤ) + 1 - ((r + 1 : ℕ) : ℤ)) n +
          ∑ k ∈ Finset.range r,
            (-1 : ℝ) ^ (k + 1) *
              (MvPolynomial.eval f_prev (MvPolynomial.esymm (Fin r) ℕ (r - k)) : ℝ) *
              genHyperharmonic (p - ((k + 1 : ℕ) : ℤ)) ((q : ℤ) + 1 - ((r + 1 : ℕ) : ℤ)) n =
        ∑ k ∈ Finset.range r,
          (-1 : ℝ) ^ (k + 1) *
            (MvPolynomial.eval f_next (MvPolynomial.esymm (Fin (r + 1)) ℕ (r + 1 - (k + 1))) : ℝ) *
            genHyperharmonic (p - ((k + 1 : ℕ) : ℤ)) ((q : ℤ) + 1 - ((r + 1 : ℕ) : ℤ)) n := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkr : k < r := Finset.mem_range.mp hk
      have hsub1 : r + 1 - (k + 1) = (r - (k + 1)) + 1 := by omega
      have hsub2 : r - k = (r - (k + 1)) + 1 := by omega
      rw [hsub1, hsub2, hf_eq, hf_prev_eq,
        eval_esymm_fin_succ_shift (n + (q - r)) r (r - (k + 1))]
      push_cast
      ring
    linarith

/-- Closed formula expressing $q!\, H_n^{(p, q + 1)}$ as a signed linear combination of generalized
harmonic numbers $H_n^{(p - k)}$ weighted by $(n + 1)$-Stirling numbers of the first kind:
$q!\, H_n^{(p, q + 1)} = \sum_{k=0}^q (-1)^k \genfrac{[}{]}{0pt}{}{q}{k}_{n + 1} H_n^{(p - k)}$. -/
theorem factorial_mul_genHyperharmonic_succ (p : ℤ) (q n : ℕ) :
    (q.factorial : ℝ) * genHyperharmonic p ((q : ℤ) + 1) n =
      ∑ k ∈ Finset.range (q + 1),
        (-1 : ℝ) ^ k * (rStirlingFirst (n + 1) q k : ℝ) *
          genHarmonic n (((p - (k : ℤ)) : ℤ) : ℝ) := by
  have hnat : ∀ m : ℕ, ∏ i ∈ Finset.range m, (i + 1) = m.factorial := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm => rw [Finset.prod_range_succ, ihm, Nat.factorial_succ, mul_comm]
  have hfac : ∏ i ∈ Finset.range q, ((q + 1 - q + i : ℕ) : ℝ) = (q.factorial : ℝ) := by
    rw [← hnat q, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1
    omega
  have h := descFactorial_mul_genHyperharmonic_succ p (le_rfl : q ≤ q) n
  rw [hfac] at h
  rw [h]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkq : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfun : (fun i : Fin q ↦ n + (q + 1 - q) + i.val) = fun i : Fin q ↦ n + 1 + i.val := by
    ext i; omega
  have hord : (q : ℤ) + 1 - (q : ℤ) = 1 := by ring
  rw [hfun, esymm_nat_add_one_eq_rStirlingFirst n q k hkq, hord, genHyperharmonic_one_mid]

/-- Expanded closed formula for $H_n^{(p, q + 1)}$ in terms of ordinary unsigned Stirling numbers of
the first kind $\genfrac{[}{]}{0pt}{}{q + 1}{m + 1}$, binomial coefficients, powers of $n$, and
generalized harmonic numbers $H_n^{(p - k)}$:
$H_n^{(p, q + 1)} = \frac{1}{q!} \sum_{m=0}^q \sum_{k=0}^m (-1)^k
\genfrac{[}{]}{0pt}{}{q + 1}{m + 1} \binom{m}{k} n^{m - k} H_n^{(p - k)}$. -/
theorem genHyperharmonic_succ_eq_sum_stirlingFirst (p : ℤ) (q n : ℕ) :
    genHyperharmonic p ((q : ℤ) + 1) n =
      1 / (q.factorial : ℝ) *
        ∑ m ∈ Finset.range (q + 1), ∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ k * (Nat.stirlingFirst (q + 1) (m + 1) : ℝ) * (m.choose k : ℝ) *
            (n : ℝ) ^ (m - k) * genHarmonic n (((p - (k : ℤ)) : ℤ) : ℝ) := by
  have hfac_ne : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  have hmain := factorial_mul_genHyperharmonic_succ p q n
  have hdiv : genHyperharmonic p ((q : ℤ) + 1) n =
      1 / (q.factorial : ℝ) *
        ∑ k ∈ Finset.range (q + 1),
          (-1 : ℝ) ^ k * (rStirlingFirst (n + 1) q k : ℝ) *
            genHarmonic n (((p - (k : ℤ)) : ℤ) : ℝ) := by
    rw [← hmain, ← mul_assoc, one_div_mul_cancel hfac_ne, one_mul]
  rw [hdiv]
  congr 1
  calc
    ∑ k ∈ Finset.range (q + 1),
        (-1 : ℝ) ^ k * (rStirlingFirst (n + 1) q k : ℝ) *
          genHarmonic n (((p - (k : ℤ)) : ℤ) : ℝ)
        = ∑ k ∈ Finset.range (q + 1), ∑ m ∈ Finset.range (q + 1),
            (-1 : ℝ) ^ k * (Nat.stirlingFirst (q + 1) (m + 1) : ℝ) * (m.choose k : ℝ) *
              (n : ℝ) ^ (m - k) * genHarmonic n (((p - (k : ℤ)) : ℤ) : ℝ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [rStirlingFirst_succ_eq_sum_range n q k, Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      push_cast
      ring
    _ = ∑ m ∈ Finset.range (q + 1), ∑ k ∈ Finset.range (q + 1),
          (-1 : ℝ) ^ k * (Nat.stirlingFirst (q + 1) (m + 1) : ℝ) * (m.choose k : ℝ) *
            (n : ℝ) ^ (m - k) * genHarmonic n (((p - (k : ℤ)) : ℤ) : ℝ) := Finset.sum_comm
    _ = ∑ m ∈ Finset.range (q + 1), ∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ k * (Nat.stirlingFirst (q + 1) (m + 1) : ℝ) * (m.choose k : ℝ) *
            (n : ℝ) ^ (m - k) * genHarmonic n (((p - (k : ℤ)) : ℤ) : ℝ) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmq : m + 1 ≤ q + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
      symm
      refine Finset.sum_subset (Finset.range_mono hmq) fun k _ hk_not ↦ ?_
      have hmk : m < k := by simp only [Finset.mem_range, not_lt] at hk_not; omega
      simp [Nat.choose_eq_zero_of_lt hmk]

end Papers.arxiv_2006_00620
