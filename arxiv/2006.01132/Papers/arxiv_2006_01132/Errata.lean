module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Levent Kargın, Ayhan Dil, Mümün Can,
   "Formulas for sums of powers of integers and their reciprocals", arXiv:2006.01132 (v1),
   https://arxiv.org/abs/2006.01132. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.NegativeOrder
public import Papers.arxiv_2006_01132.GeneralizedHarmonic

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Source Discrepancies and Repaired Identities for `arXiv:2006.01132v1`

This module formalizes counterexamples and sharp repaired identities for two compiled-source
discrepancies in Levent Kargın, Ayhan Dil, and Mümün Can, *Formulas for sums of powers of integers
and their reciprocals* (`arXiv:2006.01132v1`):

1. **Lower summation index in the poly-Bernoulli exponential generating series**:
   Equation (6) in `main.tex` (`arXiv:2006.01132v1`, Section 1, lines 176–178) writes
   $\sum_{k=1}^{\infty} B_k^{(p)} \frac{t^k}{k!} = \frac{\mathrm{Li}_p(1 - e^{-t})}{1 - e^{-t}}$,
   beginning at $k = 1$ rather than $k = 0$ and thereby omitting the constant term
   $B_0^{(p)} \frac{t^0}{0!} = 1$. We establish both a formal power-series counterexample over
   $\mathbb{Q}\llbracket X \rrbracket$ for all $p \in \mathbb{Z}$ and an explicit real
   counterexample at $p = 0, t = 1$ (where the $k \ge 1$ series sums to $e - 1$ while
   $\mathrm{Li}_0(1 - e^{-1}) / (1 - e^{-1}) = e$), together with the repaired formal identity and
   convergent real identities on $|t| < \log 2$.
2. **Binomial index in Gould's second power-sum identity**:
   The second equality in the display of Section 1 (`main.tex`, `arXiv:2006.01132v1`,
   lines 96–101) prints
   $\sum_{k=1}^n k^p = \sum_{j=0}^p (-1)^{p+j} j! \genfrac{\{}{\}}{0pt}{}{p}{j} \binom{n+j}{j}$,
   writing $\binom{n+j}{j}$ in place of $\binom{n+j}{j+1}$. We record a counterexample at
   $p = 1, n = 1$ (where the left-hand side is $1$ and the printed right-hand side is $2$) and
   prove the repaired formula over $\mathbb{Z}$ and arbitrary rings $R$ for all $p > 0$.

## Main declarations

- `Papers.arxiv_2006_01132.erratum_pb_formal_counterexample`: formal counterexample in
  $\mathbb{Q}\llbracket X \rrbracket$ showing that omitting the $k = 0$ term in the exponential
  generating series of $B_k^{(p)}$ fails for every $p \in \mathbb{Z}$.
- `Papers.arxiv_2006_01132.erratum_pb_real_counterexample`: explicit real counterexample at
  $p = 0, t = 1$ showing that $\sum_{k=1}^\infty B_k^{(0)} \frac{1^k}{k!} = e - 1 \neq e =
  \frac{\mathrm{Li}_0(1 - e^{-1})}{1 - e^{-1}}$.
- `Papers.arxiv_2006_01132.erratum_pb_repaired_formal`: repaired formal identity
  $\mathrm{Li}_p(1 - e^{-X}) = (1 - e^{-X}) \sum_{k=0}^\infty B_k^{(p)} \frac{X^k}{k!}$ in
  $\mathbb{Q}\llbracket X \rrbracket$.
- `Papers.arxiv_2006_01132.erratum_pb_repaired_real_mul`,
  `Papers.arxiv_2006_01132.erratum_pb_repaired_real`: repaired convergent real identities on
  $|t| < \log 2$ in multiplicative form and (for $t \neq 0$) quotient form.
- `Papers.arxiv_2006_01132.erratum_gould_second_counterexample`: explicit counterexample at
  $p = 1, n = 1$ to the printed second power-sum formula of Gould in Section 1.
- `Papers.arxiv_2006_01132.erratum_gould_second_repaired`,
  `Papers.arxiv_2006_01132.erratum_gould_second_repaired_ring`: repaired Gould identity
  $\sum_{k=1}^n k^p = \sum_{j=0}^p (-1)^{p+j} j! \genfrac{\{}{\}}{0pt}{}{p}{j} \binom{n+j}{j+1}$
  for all $p > 0$ over $\mathbb{Z}$ and over any ring $R$.

## Source correspondence

- `main.tex` (`arXiv:2006.01132v1`):
  - Section 1, lines 96–101: `erratum_gould_second_counterexample`,
    `erratum_gould_second_repaired`, `erratum_gould_second_repaired_ring`.
  - Section 1, Equation (6), lines 176–178: `erratum_pb_formal_counterexample`,
    `erratum_pb_real_counterexample`, `erratum_pb_repaired_formal`,
    `erratum_pb_repaired_real_mul`, `erratum_pb_repaired_real`.
-/

@[expose] public section

namespace Papers.arxiv_2006_01132

/-! ### Item 1: Poly-Bernoulli generating series lower summation index -/

/-- Formal counterexample to the $1$-indexed exponential generating identity for poly-Bernoulli
numbers: omitting the $k = 0$ term $B_0^{(p)} = 1$ yields a series whose product with
$1 - e^{-X}$ has linear coefficient $0$, whereas $\mathrm{Li}_p(1 - e^{-X})$ has linear
coefficient $1$ for every $p \in \mathbb{Z}$. -/
theorem erratum_pb_formal_counterexample (p : ℤ) :
    (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) *
        (PowerSeries.mk fun k ↦
          if k = 0 then (0 : ℚ) else Bernoulli.intPolyBernoulli p k / (k.factorial : ℚ)) ≠
      PowerSeries.subst (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ))
        (PowerSeries.polylogSeries p) := by
  intro heq
  rw [PowerSeries.subst_one_sub_exp_neg_polylogSeries p] at heq
  have hcoeff := congrArg (PowerSeries.coeff 1) heq
  simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at hcoeff
  have hu0 : PowerSeries.coeff 0 (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) = 0 := by
    rw [map_sub, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_one,
      PowerSeries.evalNegHom, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale,
      pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp,
      sub_self]
  have hu1 : PowerSeries.coeff 1 (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) = 1 := by
    simp [PowerSeries.evalNegHom, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp only [hu0, hu1, zero_mul, zero_add, one_mul, PowerSeries.coeff_mk, ↓reduceIte,
    PowerSeries.coeff_intPolyBernoulliSeries, Bernoulli.intPolyBernoulli_zero_right,
    Nat.factorial_zero, Nat.cast_one, div_one] at hcoeff
  exact zero_ne_one hcoeff

/-- Real counterexample at $p = 0, t = 1$: the $1$-indexed series
$\sum_{k=1}^{\infty} B_k^{(0)} \frac{1^k}{k!}$ converges to $e - 1$, whereas
$\frac{\mathrm{Li}_0(1 - e^{-1})}{1 - e^{-1}} = e$. -/
theorem erratum_pb_real_counterexample :
    HasSum
        (fun k : ℕ ↦
          if k = 0 then (0 : ℝ)
          else (Bernoulli.intPolyBernoulli 0 k : ℝ) * (1 : ℝ) ^ k / (k.factorial : ℝ))
        (Real.exp 1 - 1) ∧
      polylogReal 0 (1 - Real.exp (-1)) / (1 - Real.exp (-1)) = Real.exp 1 ∧
      Real.exp 1 - 1 ≠ Real.exp 1 := by
  have hsum_lhs :
      HasSum
        (fun k : ℕ ↦
          if k = 0 then (0 : ℝ)
          else (Bernoulli.intPolyBernoulli 0 k : ℝ) * (1 : ℝ) ^ k / (k.factorial : ℝ))
        (Real.exp 1 - 1) := by
    have hst :
        HasSum
          (fun k : ℕ ↦
            if k = 0 then (0 : ℝ)
            else (Bernoulli.intPolyBernoulli 0 k : ℝ) * (1 : ℝ) ^ k / (k.factorial : ℝ))
          ((Real.exp 1 - 1) ^ 1 / ((1 : ℕ).factorial : ℝ)) := by
      refine (Real.hasSum_stirlingSecond_div_factorial 1 1).congr_fun fun k ↦ ?_
      cases k with
      | zero => simp
      | succ k =>
        simp [Nat.stirlingSecond_one_right, Bernoulli.intPolyBernoulli_zero_left]
    simpa using hst
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hu_abs : |1 - Real.exp (-1)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hpoly : polylogReal 0 (1 - Real.exp (-1)) = Real.exp 1 - 1 := by
    have hp0 := hasSum_polylogReal 0 hu_abs
    have hgeom := (hasSum_geometric_of_abs_lt_one hu_abs).add (hasSum_ite_eq 0 (-1 : ℝ))
    have hterm :
        (fun k : ℕ ↦ (1 - Real.exp (-1)) ^ k + if k = 0 then (-1 : ℝ) else 0) =
          (fun k : ℕ ↦
            if k = 0 then (0 : ℝ) else (1 - Real.exp (-1)) ^ k / (k : ℝ) ^ (0 : ℤ)) := by
      ext k
      cases k with
      | zero => simp
      | succ k => simp
    rw [hterm] at hgeom
    have hlim : (1 - (1 - Real.exp (-1)))⁻¹ + (-1 : ℝ) = Real.exp 1 - 1 := by
      rw [sub_sub_cancel, Real.exp_neg, inv_inv, sub_eq_add_neg]
    rw [hlim] at hgeom
    exact hp0.unique hgeom
  have hdiv : polylogReal 0 (1 - Real.exp (-1)) / (1 - Real.exp (-1)) = Real.exp 1 := by
    rw [hpoly, Real.exp_neg]
    have hexp_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have hsub_ne : Real.exp 1 - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr zero_lt_one).ne'
    field_simp [hexp_ne, hsub_ne]
  exact ⟨hsum_lhs, hdiv, by linarith⟩

/-- Repaired formal exponential generating identity in $\mathbb{Q}\llbracket X \rrbracket$:
$\mathrm{Li}_p(1 - e^{-X}) = (1 - e^{-X}) \sum_{k=0}^{\infty} B_k^{(p)} \frac{X^k}{k!}$
for every integer order $p \in \mathbb{Z}$. -/
theorem erratum_pb_repaired_formal (p : ℤ) :
    PowerSeries.subst (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ))
        (PowerSeries.polylogSeries p) =
      (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) *
        PowerSeries.intPolyBernoulliSeries p :=
  PowerSeries.subst_one_sub_exp_neg_polylogSeries p

private lemma abs_one_sub_exp_le (x : ℝ) : |1 - Real.exp x| ≤ Real.exp |x| - 1 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx))]
  · rw [abs_of_nonpos hx, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hx))]
    have hexp_mul : Real.exp x * (Real.exp (-x) - 1) = 1 - Real.exp x := by
      rw [mul_sub, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [← hexp_mul]
    exact mul_le_of_le_one_left (sub_nonneg.mpr (Real.one_le_exp (neg_nonneg.mpr hx)))
      (Real.exp_le_one_iff.mpr hx)

private lemma abs_one_sub_exp_neg_lt_one {t : ℝ} (ht : |t| < Real.log 2) :
    |1 - Real.exp (-t)| < 1 := by
  calc
    |1 - Real.exp (-t)| ≤ Real.exp |-t| - 1 := abs_one_sub_exp_le (-t)
    _ = Real.exp |t| - 1 := by rw [abs_neg]
    _ < Real.exp (Real.log 2) - 1 := by gcongr
    _ = 1 := by
      rw [Real.exp_log (by norm_num)]
      norm_num

private lemma genHarmonic_succ_nonneg (n : ℕ) (p : ℤ) :
    0 ≤ Harmonic.genHarmonic (n + 1) (p : ℝ) := by
  rw [← ratCast_genHarmonicRat, genHarmonicRat_def]
  push_cast
  exact Finset.sum_nonneg fun k _ ↦ zpow_nonneg (Nat.cast_nonneg k) (-p)

private lemma genHarmonic_succ_le_pow (n : ℕ) (p : ℤ) :
    Harmonic.genHarmonic (n + 1) (p : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (p.natAbs + 1) := by
  rw [← ratCast_genHarmonicRat, genHarmonicRat_def]
  have hterm : ∀ k ∈ Finset.Icc 1 (n + 1),
      (k : ℚ) ^ (-p) ≤ ((n + 1 : ℕ) : ℚ) ^ p.natAbs := fun k hk ↦ by
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    have hk1_q : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk1
    have hkn_q : (k : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := by exact_mod_cast hkn
    have hp_le : -p ≤ (p.natAbs : ℤ) := by omega
    have hzn : (k : ℚ) ^ (p.natAbs : ℤ) = (k : ℚ) ^ p.natAbs := zpow_ofNat (k : ℚ) p.natAbs
    calc
      (k : ℚ) ^ (-p) ≤ (k : ℚ) ^ (p.natAbs : ℤ) := zpow_le_zpow_right₀ hk1_q hp_le
      _ = (k : ℚ) ^ p.natAbs := hzn
      _ ≤ ((n + 1 : ℕ) : ℚ) ^ p.natAbs := pow_le_pow_left₀ (Nat.cast_nonneg k) hkn_q _
  have hsum_q :
      (∑ k ∈ Finset.Icc 1 (n + 1), (k : ℚ) ^ (-p)) ≤
        ((n + 1 : ℕ) : ℚ) ^ (p.natAbs + 1) := by
    calc
      (∑ k ∈ Finset.Icc 1 (n + 1), (k : ℚ) ^ (-p))
          ≤ (Finset.Icc 1 (n + 1)).card • ((n + 1 : ℕ) : ℚ) ^ p.natAbs :=
        Finset.sum_le_card_nsmul _ _ _ hterm
      _ = ((n + 1 : ℕ) : ℚ) * ((n + 1 : ℕ) : ℚ) ^ p.natAbs := by
        rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ = ((n + 1 : ℕ) : ℚ) ^ (p.natAbs + 1) := (pow_succ' _ _).symm
  exact_mod_cast hsum_q

private lemma hasSum_factorial_mul_stirlingSecond_mul_pow (n : ℕ) (x : ℝ) :
    HasSum
      (fun k : ℕ ↦
        (n.factorial : ℝ) * (Nat.stirlingSecond (k + 1) (n + 1) : ℝ) * x ^ k /
          (k.factorial : ℝ))
      (Real.exp x * (Real.exp x - 1) ^ n) := by
  have h1 := (Real.hasSum_stirlingSecond_div_factorial (n + 1) x).mul_left (n + 1 : ℝ)
  have h2 := Real.hasSum_stirlingSecond_div_factorial n x
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hsum :
      HasSum
        (fun k : ℕ ↦
          (n.factorial : ℝ) * (Nat.stirlingSecond (k + 1) (n + 1) : ℝ) * x ^ k /
            (k.factorial : ℝ))
        ((n.factorial : ℝ) *
          ((n + 1 : ℝ) * ((Real.exp x - 1) ^ (n + 1) / ((n + 1).factorial : ℝ)) +
            (Real.exp x - 1) ^ n / (n.factorial : ℝ))) := by
    refine ((h1.add h2).mul_left (n.factorial : ℝ)).congr_fun fun k ↦ ?_
    rw [Nat.stirlingSecond_succ_succ k n]
    push_cast
    ring
  have hlim :
      (n.factorial : ℝ) *
          ((n + 1 : ℝ) * ((Real.exp x - 1) ^ (n + 1) / ((n + 1).factorial : ℝ)) +
            (Real.exp x - 1) ^ n / (n.factorial : ℝ)) =
        Real.exp x * (Real.exp x - 1) ^ n := by
    rw [Nat.factorial_succ n]
    push_cast
    field_simp [hfn, hn1]
    ring
  rwa [hlim] at hsum

private lemma hasSum_neg_one_pow_mul_factorial_mul_stirlingSecond_mul_pow (n : ℕ) (t : ℝ) :
    HasSum
      (fun k : ℕ ↦
        (-1 : ℝ) ^ (k - n) * (n.factorial : ℝ) * (Nat.stirlingSecond (k + 1) (n + 1) : ℝ) *
          t ^ k / (k.factorial : ℝ))
      (Real.exp (-t) * (1 - Real.exp (-t)) ^ n) := by
  have h :
      HasSum
        (fun k : ℕ ↦
          (-1 : ℝ) ^ (k - n) * (n.factorial : ℝ) * (Nat.stirlingSecond (k + 1) (n + 1) : ℝ) *
            t ^ k / (k.factorial : ℝ))
        ((-1 : ℝ) ^ n * (Real.exp (-t) * (Real.exp (-t) - 1) ^ n)) := by
    refine ((hasSum_factorial_mul_stirlingSecond_mul_pow n (-t)).mul_left ((-1 : ℝ) ^ n)).congr_fun
      fun k ↦ ?_
    rcases lt_or_ge k n with hkn | hnk
    · have h0 : Nat.stirlingSecond (k + 1) (n + 1) = 0 :=
        Nat.stirlingSecond_eq_zero_of_lt (by omega)
      simp [h0]
    · have hpow : (-1 : ℝ) ^ n * (-t) ^ k = (-1 : ℝ) ^ (k - n) * t ^ k := by
        have hexp : n + k = (k - n) + 2 * n := by omega
        calc
          (-1 : ℝ) ^ n * (-t) ^ k
              = (-1 : ℝ) ^ n * ((-1 : ℝ) ^ k * t ^ k) := by rw [neg_eq_neg_one_mul t, mul_pow]
          _ = (-1 : ℝ) ^ (n + k) * t ^ k := by rw [← mul_assoc, ← pow_add]
          _ = ((-1 : ℝ) ^ (k - n) * ((-1 : ℝ) ^ 2) ^ n) * t ^ k := by
            rw [hexp, pow_add, pow_mul]
          _ = (-1 : ℝ) ^ (k - n) * t ^ k := by norm_num
      calc
        (-1 : ℝ) ^ (k - n) * (n.factorial : ℝ) *
            (Nat.stirlingSecond (k + 1) (n + 1) : ℝ) * t ^ k / (k.factorial : ℝ)
            = ((-1 : ℝ) ^ (k - n) * t ^ k) * (n.factorial : ℝ) *
                (Nat.stirlingSecond (k + 1) (n + 1) : ℝ) / (k.factorial : ℝ) := by ring
        _ = (-1 : ℝ) ^ n * ((n.factorial : ℝ) * (Nat.stirlingSecond (k + 1) (n + 1) : ℝ) *
              (-t) ^ k / (k.factorial : ℝ)) := by
          rw [← hpow]
          ring
  have hlim :
      (-1 : ℝ) ^ n * (Real.exp (-t) * (Real.exp (-t) - 1) ^ n) =
        Real.exp (-t) * (1 - Real.exp (-t)) ^ n := by
    calc
      (-1 : ℝ) ^ n * (Real.exp (-t) * (Real.exp (-t) - 1) ^ n)
          = Real.exp (-t) * ((-1 : ℝ) * (Real.exp (-t) - 1)) ^ n := by
        rw [mul_pow]
        ring
      _ = Real.exp (-t) * (1 - Real.exp (-t)) ^ n := by ring
  rwa [hlim] at h

private lemma summable_natCast_add_one_pow_mul_pow (d : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ d * r ^ n := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := Finset.notMem_singleton.mp hn
    simp [zero_pow hn0]
  · let f : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) ^ d * r ^ n
    change Summable f
    have hf_ne : ∀ᶠ n in Filter.atTop, f n ≠ 0 :=
      Filter.Eventually.of_forall fun n ↦ by positivity
    have h_base :
        Filter.Tendsto (fun n : ℕ ↦ (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))
          Filter.atTop (nhds 1) := by
      have h_eq :
          (fun n : ℕ ↦ (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) =
            fun n : ℕ ↦ 1 + 1 / ((n + 1 : ℕ) : ℝ) := by
        ext n
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hn1]
        ring
      rw [h_eq]
      have h_inv :
          Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
      simpa using tendsto_const_nhds.add h_inv
    have hratio : Filter.Tendsto (fun n : ℕ ↦ ‖f (n + 1)‖ / ‖f n‖) Filter.atTop (nhds r) := by
      have h_eq :
          (fun n : ℕ ↦ ‖f (n + 1)‖ / ‖f n‖) =
            fun n : ℕ ↦ (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ d * r := by
        ext n
        have hfn_pos : 0 < f n := by positivity
        have hfn1_pos : 0 < f (n + 1) := by positivity
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [Real.norm_of_nonneg hfn1_pos.le, Real.norm_of_nonneg hfn_pos.le]
        dsimp only [f]
        rw [pow_succ r n, div_pow]
        field_simp [hn1, hr_pos.ne']
      rw [h_eq]
      simpa using (h_base.pow d).mul_const r
    exact summable_of_ratio_test_tendsto_lt_one hr1 hf_ne hratio

private noncomputable def pbDoubleTerm (p : ℤ) (t : ℝ) (n k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (k - n) * (n.factorial : ℝ) * (Nat.stirlingSecond (k + 1) (n + 1) : ℝ) *
    Harmonic.genHarmonic (n + 1) (p : ℝ) * t ^ k / (k.factorial : ℝ)

private noncomputable def pbMajorantTerm (p : ℤ) (t : ℝ) (n k : ℕ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) ^ (p.natAbs + 1) *
    ((n.factorial : ℝ) * (Nat.stirlingSecond (k + 1) (n + 1) : ℝ) * |t| ^ k / (k.factorial : ℝ))

private lemma pbMajorantTerm_nonneg (p : ℤ) (t : ℝ) (n k : ℕ) :
    0 ≤ pbMajorantTerm p t n k := by
  unfold pbMajorantTerm
  positivity

private lemma norm_pbDoubleTerm_le (p : ℤ) (t : ℝ) (n k : ℕ) :
    ‖pbDoubleTerm p t n k‖ ≤ pbMajorantTerm p t n k := by
  have hgh_nonneg := genHarmonic_succ_nonneg n p
  have hgh_le := genHarmonic_succ_le_pow n p
  unfold pbDoubleTerm pbMajorantTerm
  rw [Real.norm_eq_abs]
  simp only [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    Nat.abs_cast, abs_of_nonneg hgh_nonneg]
  calc
    (n.factorial : ℝ) * (Nat.stirlingSecond (k + 1) (n + 1) : ℝ) *
        Harmonic.genHarmonic (n + 1) (p : ℝ) * |t| ^ k / (k.factorial : ℝ)
        ≤ (n.factorial : ℝ) * (Nat.stirlingSecond (k + 1) (n + 1) : ℝ) *
            ((n + 1 : ℕ) : ℝ) ^ (p.natAbs + 1) * |t| ^ k / (k.factorial : ℝ) := by
      gcongr
    _ = ((n + 1 : ℕ) : ℝ) ^ (p.natAbs + 1) *
          ((n.factorial : ℝ) * (Nat.stirlingSecond (k + 1) (n + 1) : ℝ) * |t| ^ k /
            (k.factorial : ℝ)) := by ring

private lemma hasSum_pbMajorantTerm_row (p : ℤ) (t : ℝ) (n : ℕ) :
    HasSum (fun k ↦ pbMajorantTerm p t n k)
      (Real.exp |t| * (((n + 1 : ℕ) : ℝ) ^ (p.natAbs + 1) * (Real.exp |t| - 1) ^ n)) := by
  have h :
      HasSum (fun k ↦ pbMajorantTerm p t n k)
        (((n + 1 : ℕ) : ℝ) ^ (p.natAbs + 1) * (Real.exp |t| * (Real.exp |t| - 1) ^ n)) := by
    refine ((hasSum_factorial_mul_stirlingSecond_mul_pow n |t|).mul_left
      (((n + 1 : ℕ) : ℝ) ^ (p.natAbs + 1))).congr_fun fun k ↦ ?_
    rfl
  have hlim :
      ((n + 1 : ℕ) : ℝ) ^ (p.natAbs + 1) * (Real.exp |t| * (Real.exp |t| - 1) ^ n) =
        Real.exp |t| * (((n + 1 : ℕ) : ℝ) ^ (p.natAbs + 1) * (Real.exp |t| - 1) ^ n) := by
    ring
  rwa [hlim] at h

private lemma summable_pbDoubleTerm (p : ℤ) {t : ℝ} (ht : |t| < Real.log 2) :
    Summable fun q : ℕ × ℕ ↦ pbDoubleTerm p t q.1 q.2 := by
  have hr0 : 0 ≤ Real.exp |t| - 1 := sub_nonneg.mpr (Real.one_le_exp (abs_nonneg t))
  have hr1 : Real.exp |t| - 1 < 1 := by
    have hexp2 : Real.exp |t| < 2 := by
      calc
        Real.exp |t| < Real.exp (Real.log 2) := Real.exp_strictMono ht
        _ = 2 := Real.exp_log (by norm_num)
    linarith
  have hM_sum : Summable fun q : ℕ × ℕ ↦ pbMajorantTerm p t q.1 q.2 := by
    refine (summable_prod_of_nonneg fun q ↦ pbMajorantTerm_nonneg p t q.1 q.2).mpr
      ⟨fun n ↦ HasSum.summable (hasSum_pbMajorantTerm_row p t n), ?_⟩
    have htsum :
        (fun n ↦ ∑' k, pbMajorantTerm p t n k) =
          fun n ↦ Real.exp |t| * (((n + 1 : ℕ) : ℝ) ^ (p.natAbs + 1) * (Real.exp |t| - 1) ^ n) :=
      funext fun n ↦ HasSum.tsum_eq (hasSum_pbMajorantTerm_row p t n)
    rw [htsum]
    exact (summable_natCast_add_one_pow_mul_pow (p.natAbs + 1) hr0 hr1).mul_left (Real.exp |t|)
  exact Summable.of_norm_bounded hM_sum fun q ↦ norm_pbDoubleTerm_le p t q.1 q.2

private lemma hasSum_pbDoubleTerm_row (p : ℤ) (t : ℝ) (n : ℕ) :
    HasSum (fun k ↦ pbDoubleTerm p t n k)
      (Harmonic.genHarmonic (n + 1) (p : ℝ) * (Real.exp (-t) * (1 - Real.exp (-t)) ^ n)) := by
  have h := (hasSum_neg_one_pow_mul_factorial_mul_stirlingSecond_mul_pow n t).mul_left
    (Harmonic.genHarmonic (n + 1) (p : ℝ))
  refine h.congr_fun fun k ↦ ?_
  unfold pbDoubleTerm
  ring

private lemma hasSum_pbDoubleTerm_col (p : ℤ) (t : ℝ) (k : ℕ) :
    HasSum (fun n ↦ pbDoubleTerm p t n k)
      ((Bernoulli.intPolyBernoulli p k : ℝ) * t ^ k / (k.factorial : ℝ)) := by
  have hfin :
      HasSum (fun n ↦ pbDoubleTerm p t n k) (∑ n ∈ Finset.range (k + 1), pbDoubleTerm p t n k) := by
    refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
    rw [Finset.mem_range, not_lt] at hn
    have h0 : Nat.stirlingSecond (k + 1) (n + 1) = 0 :=
      Nat.stirlingSecond_eq_zero_of_lt (by omega)
    simp [pbDoubleTerm, h0]
  have hsum_eq :
      (∑ n ∈ Finset.range (k + 1), pbDoubleTerm p t n k) =
        (Bernoulli.intPolyBernoulli p k : ℝ) * t ^ k / (k.factorial : ℝ) := by
    have hpoly := congrArg (Rat.cast (K := ℝ))
      (intPolyBernoulli_eq_sum_stirlingSecond_genHarmonic p k)
    push_cast at hpoly
    simp_rw [ratCast_genHarmonicRat] at hpoly
    rw [hpoly, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    unfold pbDoubleTerm
    ring
  rwa [hsum_eq] at hfin

private lemma hasSum_intPolyBernoulli_mul_pow_div_factorial (p : ℤ) {t : ℝ}
    (ht : |t| < Real.log 2) :
    HasSum
      (fun k : ℕ ↦ (Bernoulli.intPolyBernoulli p k : ℝ) * t ^ k / (k.factorial : ℝ))
      (∑' n : ℕ,
        Harmonic.genHarmonic (n + 1) (p : ℝ) * (Real.exp (-t) * (1 - Real.exp (-t)) ^ n)) := by
  have ha_sum := summable_pbDoubleTerm p ht
  have hsigma_n := ha_sum.hasSum.prod_fiberwise (hasSum_pbDoubleTerm_row p t)
  have hsigma_k :=
    ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr ha_sum.hasSum).prod_fiberwise
      (hasSum_pbDoubleTerm_col p t)
  rwa [hsigma_n.tsum_eq]

private lemma mul_tsum_genHarmonic_eq_polylogReal (p : ℤ) {t : ℝ} (ht : |t| < Real.log 2) :
    (1 - Real.exp (-t)) *
        (∑' n : ℕ,
          Harmonic.genHarmonic (n + 1) (p : ℝ) * (Real.exp (-t) * (1 - Real.exp (-t)) ^ n)) =
      polylogReal p (1 - Real.exp (-t)) := by
  let u : ℝ := 1 - Real.exp (-t)
  have hu : |u| < 1 := abs_one_sub_exp_neg_lt_one ht
  have h1 := (hasSum_genHarmonic_mul_pow p hu).mul_left (Real.exp (-t))
  have hexp_ne : Real.exp (-t) ≠ 0 := Real.exp_ne_zero (-t)
  have hlim : Real.exp (-t) * (polylogReal p u / (1 - u)) = polylogReal p u := by
    have h1u : 1 - u = Real.exp (-t) := by
      dsimp only [u]
      ring
    rw [h1u, mul_div_cancel₀ _ hexp_ne]
  rw [hlim] at h1
  have h2_shift := (hasSum_nat_add_iff' 1).mpr h1
  have h2_lim :
      polylogReal p u -
          ∑ i ∈ Finset.range 1, Real.exp (-t) * (Harmonic.genHarmonic i (p : ℝ) * u ^ i) =
        polylogReal p u := by
    simp
  rw [h2_lim] at h2_shift
  have h_row_sum :
      Summable fun n : ℕ ↦ Harmonic.genHarmonic (n + 1) (p : ℝ) * (Real.exp (-t) * u ^ n) :=
    HasSum.summable
      ((summable_pbDoubleTerm p ht).hasSum.prod_fiberwise (hasSum_pbDoubleTerm_row p t))
  have h3 :
      HasSum (fun n : ℕ ↦ Real.exp (-t) * (Harmonic.genHarmonic (n + 1) (p : ℝ) * u ^ (n + 1)))
        (u * ∑' n : ℕ, Harmonic.genHarmonic (n + 1) (p : ℝ) * (Real.exp (-t) * u ^ n)) := by
    refine (h_row_sum.hasSum.mul_left u).congr_fun fun n ↦ ?_
    rw [pow_succ']
    ring
  exact h3.unique h2_shift

/-- Repaired convergent real identity on $|t| < \log 2$ (multiplicative form):
$\sum_{k=0}^{\infty} (1 - e^{-t}) B_k^{(p)} \frac{t^k}{k!} = \mathrm{Li}_p(1 - e^{-t})$
for every $p \in \mathbb{Z}$. -/
theorem erratum_pb_repaired_real_mul (p : ℤ) {t : ℝ} (ht : |t| < Real.log 2) :
    HasSum
      (fun k : ℕ ↦
        (1 - Real.exp (-t)) * ((Bernoulli.intPolyBernoulli p k : ℝ) * t ^ k / (k.factorial : ℝ)))
      (polylogReal p (1 - Real.exp (-t))) := by
  have h := (hasSum_intPolyBernoulli_mul_pow_div_factorial p ht).mul_left (1 - Real.exp (-t))
  rwa [mul_tsum_genHarmonic_eq_polylogReal p ht] at h

/-- Repaired convergent real identity on $|t| < \log 2$ (quotient form for $t \neq 0$):
$\sum_{k=0}^{\infty} B_k^{(p)} \frac{t^k}{k!} = \frac{\mathrm{Li}_p(1 - e^{-t})}{1 - e^{-t}}$
for every $p \in \mathbb{Z}$. -/
theorem erratum_pb_repaired_real (p : ℤ) {t : ℝ} (ht0 : t ≠ 0) (ht : |t| < Real.log 2) :
    HasSum
      (fun k : ℕ ↦ (Bernoulli.intPolyBernoulli p k : ℝ) * t ^ k / (k.factorial : ℝ))
      (polylogReal p (1 - Real.exp (-t)) / (1 - Real.exp (-t))) := by
  have hne : 1 - Real.exp (-t) ≠ 0 := by
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · have hexp : 1 < Real.exp (-t) := Real.one_lt_exp_iff.mpr (neg_pos.mpr ht_neg)
      linarith
    · exact absurd rfl ht0
    · have hexp : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht_pos)
      linarith
  have h := hasSum_intPolyBernoulli_mul_pow_div_factorial p ht
  have hdiv :
      (∑' n : ℕ, Harmonic.genHarmonic (n + 1) (p : ℝ) * (Real.exp (-t) * (1 - Real.exp (-t)) ^ n)) =
        polylogReal p (1 - Real.exp (-t)) / (1 - Real.exp (-t)) := by
    rw [eq_div_iff_mul_eq hne, mul_comm]
    exact mul_tsum_genHarmonic_eq_polylogReal p ht
  rwa [hdiv] at h

/-! ### Item 2: Gould's second power-sum formula in Section 1 -/

/-- Counterexample at $p = 1, n = 1$ to the printed second power-sum formula in Section 1:
$\sum_{k=1}^1 k^1 = 1$, whereas $\sum_{j=0}^1 (-1)^{1+j} j! \genfrac{\{}{\}}{0pt}{}{1}{j}
\binom{1+j}{j} = 2$. -/
theorem erratum_gould_second_counterexample :
    (∑ k ∈ Finset.Icc 1 1, (k : ℤ) ^ 1) = 1 ∧
      (∑ j ∈ Finset.range (1 + 1),
        (-1 : ℤ) ^ (1 + j) * (j.factorial : ℤ) * (Nat.stirlingSecond 1 j : ℤ) *
          ((1 + j).choose j : ℤ)) = 2 ∧
      (∑ k ∈ Finset.Icc 1 1, (k : ℤ) ^ 1) ≠
        ∑ j ∈ Finset.range (1 + 1),
          (-1 : ℤ) ^ (1 + j) * (j.factorial : ℤ) * (Nat.stirlingSecond 1 j : ℤ) *
            ((1 + j).choose j : ℤ) := by
  have hlhs : (∑ k ∈ Finset.Icc 1 1, (k : ℤ) ^ 1) = 1 := by simp
  have hrhs :
      (∑ j ∈ Finset.range (1 + 1),
        (-1 : ℤ) ^ (1 + j) * (j.factorial : ℤ) * (Nat.stirlingSecond 1 j : ℤ) *
          ((1 + j).choose j : ℤ)) = 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [Nat.stirlingSecond_succ_zero, Nat.stirlingSecond_self]
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

private lemma mul_choose_sub_mul_choose (n m : ℕ) :
    (m + 2 : ℤ) * ((n + m + 2).choose (m + 2) : ℤ) -
        (m + 1 : ℤ) * ((n + m + 1).choose (m + 1) : ℤ) =
      (n + 1 : ℤ) * ((n + m + 1).choose (m + 1) : ℤ) := by
  have h := Nat.add_one_mul_choose_eq (n + m + 1) (m + 1)
  have hnat : (m + 2) * (n + m + 2).choose (m + 2) =
      (n + 1) * (n + m + 1).choose (m + 1) + (m + 1) * (n + m + 1).choose (m + 1) := by
    calc
      (m + 2) * (n + m + 2).choose (m + 2)
          = (n + m + 2).choose (m + 2) * (m + 2) := Nat.mul_comm _ _
      _ = (n + m + 2) * (n + m + 1).choose (m + 1) := h.symm
      _ = (n + 1) * (n + m + 1).choose (m + 1) + (m + 1) * (n + m + 1).choose (m + 1) := by
        ring
  have hz := congrArg (Nat.cast (R := ℤ)) hnat
  push_cast at hz
  linarith

private lemma succ_pow_succ_eq_sum_stirlingSecond_choose (p n : ℕ) :
    ((n + 1 : ℕ) : ℤ) ^ (p + 1) =
      ∑ m ∈ Finset.range (p + 1),
        (-1 : ℤ) ^ ((p + 1) + (m + 1)) * ((m + 1).factorial : ℤ) *
          (Nat.stirlingSecond (p + 1) (m + 1) : ℤ) * ((n + m + 1).choose (m + 1) : ℤ) := by
  induction p with
  | zero =>
    rw [Finset.sum_range_one]
    simp [Nat.stirlingSecond_self]
  | succ p ih =>
    have hsplit : ∀ m ∈ Finset.range (p + 2),
        (-1 : ℤ) ^ ((p + 2) + (m + 1)) * ((m + 1).factorial : ℤ) *
            (Nat.stirlingSecond (p + 2) (m + 1) : ℤ) * ((n + m + 1).choose (m + 1) : ℤ) =
          -((-1 : ℤ) ^ ((p + 1) + (m + 1)) * ((m + 1).factorial : ℤ) * (m + 1 : ℤ) *
              (Nat.stirlingSecond (p + 1) (m + 1) : ℤ) * ((n + m + 1).choose (m + 1) : ℤ)) +
            (-1 : ℤ) ^ ((p + 2) + (m + 1)) * ((m + 1).factorial : ℤ) *
              (Nat.stirlingSecond (p + 1) m : ℤ) * ((n + m + 1).choose (m + 1) : ℤ) :=
      fun m _ ↦ by
        rw [Nat.stirlingSecond_succ_succ (p + 1) m]
        have hpow : (-1 : ℤ) ^ ((p + 2) + (m + 1)) = -((-1 : ℤ) ^ ((p + 1) + (m + 1))) := by
          rw [show (p + 2) + (m + 1) = ((p + 1) + (m + 1)) + 1 by omega, pow_succ]
          ring
        push_cast
        rw [mul_add, add_mul]
        congr 1
        rw [hpow]
        ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hsum1 :
        (∑ m ∈ Finset.range (p + 2),
            -((-1 : ℤ) ^ ((p + 1) + (m + 1)) * ((m + 1).factorial : ℤ) * (m + 1 : ℤ) *
                (Nat.stirlingSecond (p + 1) (m + 1) : ℤ) * ((n + m + 1).choose (m + 1) : ℤ))) =
          ∑ m ∈ Finset.range (p + 1),
            -((-1 : ℤ) ^ ((p + 1) + (m + 1)) * ((m + 1).factorial : ℤ) * (m + 1 : ℤ) *
                (Nat.stirlingSecond (p + 1) (m + 1) : ℤ) * ((n + m + 1).choose (m + 1) : ℤ)) := by
      rw [Finset.sum_range_succ _ (p + 1),
        Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self (p + 1))]
      simp
    have hsum2 :
        (∑ m ∈ Finset.range (p + 2),
            (-1 : ℤ) ^ ((p + 2) + (m + 1)) * ((m + 1).factorial : ℤ) *
              (Nat.stirlingSecond (p + 1) m : ℤ) * ((n + m + 1).choose (m + 1) : ℤ)) =
          ∑ m ∈ Finset.range (p + 1),
            (-1 : ℤ) ^ ((p + 1) + (m + 1)) * ((m + 1).factorial : ℤ) * (m + 2 : ℤ) *
              (Nat.stirlingSecond (p + 1) (m + 1) : ℤ) * ((n + m + 2).choose (m + 2) : ℤ) := by
      rw [Finset.sum_range_succ' _ (p + 1), Nat.stirlingSecond_succ_zero]
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hpow : (-1 : ℤ) ^ ((p + 2) + (m + 1 + 1)) = (-1 : ℤ) ^ ((p + 1) + (m + 1)) := by
        rw [show (p + 2) + (m + 1 + 1) = ((p + 1) + (m + 1)) + 2 by omega, pow_add]
        norm_num
      have hfac : ((m + 1 + 1).factorial : ℤ) = (m + 2 : ℤ) * ((m + 1).factorial : ℤ) := by
        rw [Nat.factorial_succ (m + 1)]
        push_cast
        ring
      rw [hpow, hfac, show n + (m + 1) + 1 = n + m + 2 by omega]
      ring
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    have hcomb : ∀ m ∈ Finset.range (p + 1),
        -((-1 : ℤ) ^ ((p + 1) + (m + 1)) * ((m + 1).factorial : ℤ) * (m + 1 : ℤ) *
            (Nat.stirlingSecond (p + 1) (m + 1) : ℤ) * ((n + m + 1).choose (m + 1) : ℤ)) +
          (-1 : ℤ) ^ ((p + 1) + (m + 1)) * ((m + 1).factorial : ℤ) * (m + 2 : ℤ) *
            (Nat.stirlingSecond (p + 1) (m + 1) : ℤ) * ((n + m + 2).choose (m + 2) : ℤ) =
          ((n + 1 : ℕ) : ℤ) *
            ((-1 : ℤ) ^ ((p + 1) + (m + 1)) * ((m + 1).factorial : ℤ) *
              (Nat.stirlingSecond (p + 1) (m + 1) : ℤ) * ((n + m + 1).choose (m + 1) : ℤ)) :=
      fun m _ ↦ by
        have hch := mul_choose_sub_mul_choose n m
        calc
          -((-1 : ℤ) ^ ((p + 1) + (m + 1)) * ((m + 1).factorial : ℤ) * (m + 1 : ℤ) *
              (Nat.stirlingSecond (p + 1) (m + 1) : ℤ) * ((n + m + 1).choose (m + 1) : ℤ)) +
            (-1 : ℤ) ^ ((p + 1) + (m + 1)) * ((m + 1).factorial : ℤ) * (m + 2 : ℤ) *
              (Nat.stirlingSecond (p + 1) (m + 1) : ℤ) * ((n + m + 2).choose (m + 2) : ℤ)
              = (-1 : ℤ) ^ ((p + 1) + (m + 1)) * ((m + 1).factorial : ℤ) *
                  (Nat.stirlingSecond (p + 1) (m + 1) : ℤ) *
                  ((m + 2 : ℤ) * ((n + m + 2).choose (m + 2) : ℤ) -
                    (m + 1 : ℤ) * ((n + m + 1).choose (m + 1) : ℤ)) := by ring
          _ = (-1 : ℤ) ^ ((p + 1) + (m + 1)) * ((m + 1).factorial : ℤ) *
                (Nat.stirlingSecond (p + 1) (m + 1) : ℤ) *
                ((n + 1 : ℤ) * ((n + m + 1).choose (m + 1) : ℤ)) := by rw [hch]
          _ = ((n + 1 : ℕ) : ℤ) *
                ((-1 : ℤ) ^ ((p + 1) + (m + 1)) * ((m + 1).factorial : ℤ) *
                  (Nat.stirlingSecond (p + 1) (m + 1) : ℤ) * ((n + m + 1).choose (m + 1) : ℤ)) := by
            push_cast
            ring
    rw [Finset.sum_congr rfl hcomb, ← Finset.mul_sum, ← ih, pow_succ']

/-- Repaired Gould power-sum identity over $\mathbb{Z}$ for all $p > 0$:
$\sum_{k=1}^n k^p = \sum_{j=0}^p (-1)^{p+j} j! \genfrac{\{}{\}}{0pt}{}{p}{j} \binom{n+j}{j+1}$. -/
theorem erratum_gould_second_repaired (n : ℕ) {p : ℕ} (hp : 0 < p) :
    (∑ k ∈ Finset.Icc 1 n, (k : ℤ) ^ p) =
      ∑ j ∈ Finset.range (p + 1),
        (-1 : ℤ) ^ (p + j) * (j.factorial : ℤ) * (Nat.stirlingSecond p j : ℤ) *
          ((n + j).choose (j + 1) : ℤ) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hrhs_shift : ∀ m : ℕ,
      (∑ j ∈ Finset.range (q + 1 + 1),
          (-1 : ℤ) ^ (q + 1 + j) * (j.factorial : ℤ) * (Nat.stirlingSecond (q + 1) j : ℤ) *
            ((m + j).choose (j + 1) : ℤ)) =
        ∑ r ∈ Finset.range (q + 1),
          (-1 : ℤ) ^ ((q + 1) + (r + 1)) * ((r + 1).factorial : ℤ) *
            (Nat.stirlingSecond (q + 1) (r + 1) : ℤ) * ((m + r + 1).choose (r + 2) : ℤ) :=
    fun m ↦ by
      rw [Finset.sum_range_succ' _ (q + 1), Nat.stirlingSecond_succ_zero]
      simp [add_assoc]
  rw [hrhs_shift n]
  induction n with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, zero_add]
    refine (Finset.sum_eq_zero fun r _ ↦ ?_).symm
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self (r + 1))]
    simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih,
      succ_pow_succ_eq_sum_stirlingSecond_choose q n, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hch : ((n + 1 + r + 1).choose (r + 2) : ℤ) =
        ((n + r + 1).choose (r + 1) : ℤ) + ((n + r + 1).choose (r + 2) : ℤ) := by
      rw [show n + 1 + r + 1 = (n + r + 1) + 1 by omega,
        Nat.choose_succ_succ (n + r + 1) (r + 1)]
      push_cast
      ring
    rw [hch]
    ring

/-- Repaired Gould power-sum identity over an arbitrary ring $R$ for all $p > 0$:
$\sum_{k=1}^n k^p = \sum_{j=0}^p (-1)^{p+j} j! \genfrac{\{}{\}}{0pt}{}{p}{j} \binom{n+j}{j+1}$. -/
theorem erratum_gould_second_repaired_ring {R : Type*} [Ring R] (n : ℕ) {p : ℕ} (hp : 0 < p) :
    (∑ k ∈ Finset.Icc 1 n, (k : R) ^ p) =
      ∑ j ∈ Finset.range (p + 1),
        (-1 : R) ^ (p + j) * (j.factorial : R) * (Nat.stirlingSecond p j : R) *
          ((n + j).choose (j + 1) : R) := by
  have h := congrArg (Int.castRingHom R) (erratum_gould_second_repaired n hp)
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_natCast] at h
  exact h

end Papers.arxiv_2006_01132
