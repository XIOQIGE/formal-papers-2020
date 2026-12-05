module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Varchenko, "Determinant of
   $\mathbb F_p$-hypergeometric solutions under ample reduction", arXiv:2010.11275,
   https://arxiv.org/abs/2010.11275. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SimplexBeta.VarchenkoDeterminant
public import PaperLib.NumberTheory.Padics.MoritaGamma
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Papers.arxiv_2010_11275.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# $\mathbb{F}_p$-Gamma Function, $\mathbb{F}_p$-Beta Integral, and $n = 2$ KZ Solutions

This module formalizes Section 4 of Alexander Varchenko, *Determinant of
$\mathbb{F}_p$-hypergeometric solutions under ample reduction*
(`main.tex`, `arXiv:2010.11275v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2010_11275.complex_beta_integral`,
  `Papers.arxiv_2010_11275.complex_kz_two_solution_beta`,
  `Papers.arxiv_2010_11275.complex_kz_two_solution_paper_typo_counterexample`,
  `Papers.arxiv_2010_11275.complex_beta_integral_nat`,
  `Papers.arxiv_2010_11275.complex_kz_two_solution_nat`: the complex beta integral
  Eq. (4.4), the two-point complex hypergeometric KZ evaluation Eq. (4.3) (with a
  counterexample to the repeated $\Gamma(-m_1/q + 1)$ factor), and its positive-integer
  specialization Eq. (4.5).
- `Papers.arxiv_2010_11275.padicFactorial`, `Papers.arxiv_2010_11275.fpGammaNat`,
  `Papers.arxiv_2010_11275.fpGamma`: the $p$-adic factorial $(x!)_p$ (`Nat.coprimeFactorial`)
  and the $\mathbb{F}_p$-gamma function $\Gamma_{\mathbb{F}_p}$ via `PadicInt.moritaSeq` and
  `PadicInt.moritaGamma`.
- `Papers.arxiv_2010_11275.fpGamma_add_prime`,
  `Papers.arxiv_2010_11275.fpGamma_mul_one_sub_general`,
  `Papers.arxiv_2010_11275.fpGamma_mul_one_sub`,
  `Papers.arxiv_2010_11275.fpGamma_mul_one_sub_paper_counterexample`,
  `Papers.arxiv_2010_11275.fpGamma_nat_succ`,
  `Papers.arxiv_2010_11275.moritaGamma_succ_paper_sign_counterexample`,
  `Papers.arxiv_2010_11275.fpGamma_eq_toZMod_moritaGamma`: $p$-periodicity, reflection formula
  (with $p \mid x$ and shifted-residue counterexample), factorial evaluation (with $p$-adic sign
  counterexample), and identification with `PadicInt.toZMod ∘ PadicInt.moritaGamma`.
- `Papers.arxiv_2010_11275.lem_ga_repaired`,
  `Papers.arxiv_2010_11275.lem_ga_paper_sign_counterexample`: the repaired
  binomial-factorial-gamma identity of Lemma 4.2 and a counterexample to the paper's
  sign in the last term.
- `Papers.arxiv_2010_11275.thm_beta_repaired`,
  `Papers.arxiv_2010_11275.thm_beta_paper_sign_counterexample`: the repaired explicit formula of
  Theorem 4.3 for the $n = 2$ $\mathbb{F}_p$-hypergeometric solution
  $I^{[1]}(z_1, z_2)$ under ample reduction, together with a counterexample to the paper's sign.
- `Papers.arxiv_2010_11275.fpBetaIntegral`: the $\mathbb{F}_p$-beta integral formula
  Eq. (4.11).

## Source correspondence

- `main.tex` (Section 4.1, Eq. (4.3), Eq. (4.4),
  Eq. (4.5)): `complex_beta_integral`, `complex_kz_two_solution_beta`,
  `complex_kz_two_solution_paper_typo_counterexample`, `complex_beta_integral_nat`,
  `complex_kz_two_solution_nat`.
- `main.tex` (Section 4.2, Lemma 4.2):
  `padicFactorial`, `fpGammaNat`, `fpGamma`, `fpGamma_add_prime`, `fpGamma_mul_one_sub_general`,
  `fpGamma_mul_one_sub`, `fpGamma_mul_one_sub_paper_counterexample`, `fpGamma_nat_succ`,
  `moritaGamma_succ_paper_sign_counterexample`, `fpGammaNat_eq_toZMod_moritaGamma`,
  `fpGamma_eq_toZMod_moritaGamma`, `lem_ga_repaired`, `lem_ga_paper_sign_counterexample`.
- `main.tex` (Section 4.3, Theorem 4.3,
  Eq. (4.11)): `thm_beta_repaired`, `thm_beta_paper_sign_counterexample`, `fpBetaIntegral`.

## Formalization notes

- In Eq. (4.3) (`arXiv:2010.11275v1`, Section 4.1, line 1098), the numerator displays
  $\Gamma(-m_1/q + 1)\Gamma(-m_1/q + 1)$ with $m_1$ repeated; the intended second factor is
  $\Gamma(-m_2/q + 1)$ (matching Eq. (4.5) immediately below), formalized in
  `complex_kz_two_solution_beta` with prime-$q$ counterexample at $q = 5, m = (1, 3)$ in
  `complex_kz_two_solution_paper_typo_counterexample`.
- In Section 4.2 (`arXiv:2010.11275v1`, line 1155), the text deduces
  $\Gamma_p(x+1) = (-1)^x (x!)_p$ for positive integers $x$, whereas $\Gamma_p(x)$ has $(-1)^x$
  so $\Gamma_p(x+1) = (-1)^{x+1} (x!)_p$ for $0 < x < p$ (disproved in $\mathbb{Z}_3$ at
  $x = 1$ by `moritaGamma_succ_paper_sign_counterexample`).
- In Section 4.2 (`arXiv:2010.11275v1`, line 1178), after extending $\Gamma_{\mathbb{F}_p}$ to
  $\mathbb{Z}$ by $p$-periodicity, the display asserts
  $\Gamma_{\mathbb{F}_p}(x)\Gamma_{\mathbb{F}_p}(1-x) = (-1)^x$ for all $x \in \mathbb{Z}$. This
  fails when $p \mid x$ with $x$ even (since $\Gamma_{\mathbb{F}_p}(0)\Gamma_{\mathbb{F}_p}(1) =
  -1 \neq 1$) and when $p \nmid x$ with $\lfloor x/p \rfloor$ odd (since the LHS is $p$-periodic
  whereas $(-1)^x$ changes sign under $x \mapsto x + p$); repaired in `fpGamma_mul_one_sub_general`
  and `fpGamma_mul_one_sub` and disproved at $p = 3$ ($x = 0, 4, -1$) in
  `fpGamma_mul_one_sub_paper_counterexample`.
- In Lemma 4.2 (Eq. (4.6), `arXiv:2010.11275v1`, Section 4.2), for an odd prime $p$
  and $0 < A, B < p$ with $p \le A + B$, $\Gamma_{\mathbb{F}_p}(A+1) = (-1)^{A+1} A!$,
  $\Gamma_{\mathbb{F}_p}(B+1) = (-1)^{B+1} B!$, and
  $\Gamma_{\mathbb{F}_p}(A+B-p+1) = (-1)^{A+B-p+1}(A+B-p)!$, so
  $\Gamma_{\mathbb{F}_p}(A+1)\Gamma_{\mathbb{F}_p}(B+1)/\Gamma_{\mathbb{F}_p}(A+B-p+1) =
  (-1)^{p+1} A! B!/(A+B-p)! = + A! B!/(A+B-p)!$. Thus the prefactor before the
  $\Gamma_{\mathbb{F}_p}$-quotient in Eq. (4.6) is $(-1)^{A+1}$ rather than $(-1)^A$
  (counterexample at $p = 3, A = 2, B = 2$ in `lem_ga_paper_sign_counterexample`).
- In Theorem 4.3 (Eq. (4.9), `arXiv:2010.11275v1`, Section 4.3), propagating
  the sign from Lemma 4.2 replaces $(-1)^{M_2}$ by $(-1)^{M_2+1}$ in the first
  expression and $(-1)^{M_1}$ by $(-1)^{M_1+1}$ in the second expression (counterexample at
  $n = 2, p = 7, q = 3, m = (2, 2)$ in `thm_beta_paper_sign_counterexample`).
-/

public section

namespace Papers.arxiv_2010_11275

open Finset

/-! ### Section 4.1: Complex Beta Integral and Two-Point Complex Hypergeometric Evaluation -/

/-- Euler's complex beta integral identity: for $\mathrm{Re}(\alpha) > 0$ and
$\mathrm{Re}(\beta) > 0$,
$\int_0^1 t^{\alpha - 1} (1 - t)^{\beta - 1}\,dt =
\Gamma(\alpha)\Gamma(\beta)/\Gamma(\alpha + \beta)$. -/
theorem complex_beta_integral {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) :
    Complex.betaIntegral α β = Complex.Gamma α * Complex.Gamma β / Complex.Gamma (α + β) :=
  Complex.betaIntegral_eq_Gamma_mul_div α β hα hβ

/-- Two-point complex hypergeometric KZ evaluation on $z_1 < z_2$ for exponents
$\alpha_i = -m_i / q$ with $0 < m_i < q$: each $\alpha_r$ is nonzero, the analytically continued
coordinate vector $r \mapsto \alpha_r^{-1} B^{\mathrm{reg}}_{0, r}$ equals
$(z_2 - z_1)^{-m_1/q} (z_1 - z_2)^{-m_2/q} \Gamma(-m_1/q + 1)\Gamma(-m_2/q + 1)
\mathrm{reciprocalGamma}(-m_1/q - m_2/q + 1) ((-m_1/q)^{-1}, -(-m_2/q)^{-1})$, and when
$m_1 + m_2 \neq q$ the denominator $\Gamma(-m_1/q - m_2/q + 1)$ is nonzero. -/
theorem complex_kz_two_solution_beta {q : ℕ} (hq : 0 < q) {m : Fin 2 → ℕ}
    (hm₀ : ∀ i, 0 < m i) (hmq : ∀ i, m i < q) {z : Fin 2 → ℝ} (hz : StrictMono z)
    (cNeg cPos : Fin 2 → ℂ) :
    let α : Fin 2 → ℂ := fun i ↦ -(m i : ℂ) / (q : ℂ)
    (∀ r : Fin 2, α r ≠ 0) ∧
    ((fun r : Fin 2 ↦ (α r)⁻¹ * Complex.regArrangementBetaEntry z α cNeg cPos 0 r) =
      fun r : Fin 2 ↦
        Complex.rayPowerBranch (α 0) (cNeg 0) (cPos 0) (z 1 - z 0) *
          Complex.rayPowerBranch (α 1) (cNeg 1) (cPos 1) (z 0 - z 1) *
          (Complex.Gamma (α 0 + 1) * Complex.Gamma (α 1 + 1) *
            Complex.reciprocalGamma (α 0 + α 1 + 1)) *
          (if r = 0 then (α 0)⁻¹ else -(α 1)⁻¹)) ∧
    (m 0 + m 1 ≠ q →
      Complex.Gamma (α 0 + α 1 + 1) ≠ 0 ∧
        Complex.Gamma (α 0 + 1) * Complex.Gamma (α 1 + 1) *
          Complex.reciprocalGamma (α 0 + α 1 + 1) =
          Complex.Gamma (α 0 + 1) * Complex.Gamma (α 1 + 1) /
            Complex.Gamma (α 0 + α 1 + 1)) := by
  intro α
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hq_cne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hα_ne : ∀ r : Fin 2, α r ≠ 0 := fun r ↦
    div_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (hm₀ r).ne')) hq_cne
  have hα_re : ∀ i : Fin 2, -1 < (α i).re := by
    intro i
    have hmi : (m i : ℝ) < q := Nat.cast_lt.mpr (hmq i)
    have hre : (α i).re = -(m i : ℝ) / (q : ℝ) := by
      have hc : α i = ((-(m i : ℝ) / (q : ℝ) : ℝ) : ℂ) := by
        dsimp only [α]
        push_cast
        ring
      rw [hc, Complex.ofReal_re]
    rw [hre, neg_div, neg_lt_neg_iff, div_lt_one hq_pos]
    exact hmi
  refine ⟨hα_ne, ?_, ?_⟩
  · funext r
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
    · simp only [↓reduceIte]
      rw [Complex.regArrangementBetaEntry_two_zero hz hα_re cNeg cPos]
      ring
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h10,
        Complex.regArrangementBetaEntry_two_one hz hα_re cNeg cPos,
        Complex.regArrangementBetaEntry_two_zero hz hα_re cNeg cPos]
      ring
  · intro hsum_ne
    have hnot_neg_nat : ∀ k : ℕ, α 0 + α 1 + 1 ≠ -(k : ℂ) := by
      intro k hk
      have hsum_lt : (m 0 : ℝ) + (m 1 : ℝ) < 2 * (q : ℝ) := by
        have h0 : (m 0 : ℝ) < q := Nat.cast_lt.mpr (hmq 0)
        have h1 : (m 1 : ℝ) < q := Nat.cast_lt.mpr (hmq 1)
        linarith
      have hre_eq : (α 0 + α 1 + 1).re = 1 - ((m 0 : ℝ) + (m 1 : ℝ)) / (q : ℝ) := by
        have hsum_c : α 0 + α 1 + 1 = ((1 - ((m 0 : ℝ) + (m 1 : ℝ)) / (q : ℝ) : ℝ) : ℂ) := by
          dsimp only [α]
          push_cast
          field_simp [hq_cne]
          ring
        rw [hsum_c, Complex.ofReal_re]
      have hre_gt : -1 < (α 0 + α 1 + 1).re := by
        rw [hre_eq]
        have hdiv : ((m 0 : ℝ) + (m 1 : ℝ)) / (q : ℝ) < 2 :=
          (div_lt_iff₀ hq_pos).mpr hsum_lt
        linarith
      have hk_re : (α 0 + α 1 + 1).re = -(k : ℝ) := by
        rw [hk, Complex.neg_re, Complex.natCast_re]
      have hk0 : k = 0 := by
        have hlt : (k : ℝ) < 1 := by linarith
        have hlt' : (k : ℝ) < ((1 : ℕ) : ℝ) := by simpa using hlt
        have hk1 : k < 1 := Nat.cast_lt.mp hlt'
        omega
      subst hk0
      have hzero : α 0 + α 1 + 1 = 0 := by simpa using hk
      have hmul : (q : ℂ) * (α 0 + α 1 + 1) = 0 := by rw [hzero, mul_zero]
      have hmul_eq : (q : ℂ) * (α 0 + α 1 + 1) = (q : ℂ) - ((m 0 + m 1 : ℕ) : ℂ) := by
        dsimp only [α]
        push_cast
        field_simp [hq_cne]
        ring
      rw [hmul_eq, sub_eq_zero] at hmul
      exact hsum_ne (Nat.cast_injective hmul.symm)
    refine ⟨Complex.Gamma_ne_zero hnot_neg_nat, ?_⟩
    rw [Complex.reciprocalGamma_of_ne_neg_nat hnot_neg_nat, div_eq_mul_inv]

/-- Counterexample showing that repeating $\Gamma(-m_1/q + 1)$ in the second Gamma factor of
Eq. (4.3) disagrees with the true two-point complex KZ integral at the prime $q = 5$,
$m = (1, 3)$, $z = (0, 1)$, and unit branch coefficients. -/
theorem complex_kz_two_solution_paper_typo_counterexample :
    let q : ℕ := 5
    let m : Fin 2 → ℕ := ![1, 3]
    let z : Fin 2 → ℝ := ![0, 1]
    let α : Fin 2 → ℂ := fun i ↦ -(m i : ℂ) / (q : ℂ)
    Nat.Prime q ∧ StrictMono z ∧ (∀ i, 0 < m i) ∧ (∀ i, m i < q) ∧
      (fun r : Fin 2 ↦ (α r)⁻¹ * Complex.regArrangementBetaEntry z α 1 1 0 r) ≠
        fun r : Fin 2 ↦
          Complex.rayPowerBranch (α 0) 1 1 (z 1 - z 0) *
            Complex.rayPowerBranch (α 1) 1 1 (z 0 - z 1) *
            (Complex.Gamma (α 0 + 1) * Complex.Gamma (α 0 + 1) /
              Complex.Gamma (α 0 + α 1 + 1)) *
            (if r = 0 then (α 0)⁻¹ else -(α 1)⁻¹) := by
  intro q m z α
  have hq : Nat.Prime q := by decide
  have hz : StrictMono z := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i; norm_num [z]
  have hm₀ : ∀ i, 0 < m i := fun i ↦ by fin_cases i <;> decide
  have hmq : ∀ i, m i < q := fun i ↦ by fin_cases i <;> decide
  refine ⟨hq, hz, hm₀, hmq, ?_⟩
  intro heq
  have hrep := complex_kz_two_solution_beta (q := 5) (by decide) hm₀ hmq hz 1 1
  have hdiff := congr_fun (hrep.2.1.symm.trans heq) 0
  rw [(hrep.2.2 (by decide)).2] at hdiff
  dsimp only [α, m, z, q] at hdiff
  simp only [↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.one_apply,
    Nat.cast_ofNat, Nat.cast_one] at hdiff
  have hα0_ne : (-(1 : ℂ) / 5)⁻¹ ≠ 0 := inv_ne_zero (by norm_num)
  have hray1 : Complex.rayPowerBranch (-(1 : ℂ) / 5) 1 1 ((1 : ℝ) - 0) ≠ 0 :=
    Complex.rayPowerBranch_ne_zero one_ne_zero one_ne_zero (by norm_num)
  have hray2 : Complex.rayPowerBranch (-(3 : ℂ) / 5) 1 1 ((0 : ℝ) - 1) ≠ 0 :=
    Complex.rayPowerBranch_ne_zero one_ne_zero one_ne_zero (by norm_num)
  have h_prod := mul_right_cancel₀ hα0_ne hdiff
  have h_div := mul_left_cancel₀ (mul_ne_zero hray1 hray2) (by
    simpa [mul_assoc] using h_prod)
  have hden_ne : Complex.Gamma (-(1 : ℂ) / 5 + -(3 : ℂ) / 5 + 1) ≠ 0 := by
    simpa [α, m, q] using (hrep.2.2 (by decide)).1
  rw [div_eq_mul_inv, div_eq_mul_inv] at h_div
  have hnum := mul_right_cancel₀ (inv_ne_zero hden_ne) h_div
  have hgam0_ne : Complex.Gamma (-(1 : ℂ) / 5 + 1) ≠ 0 := by
    have hc : -(1 : ℂ) / 5 + 1 = ((4 / 5 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, Complex.Gamma_ofReal]
    exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hgam_eq : Complex.Gamma (-(3 : ℂ) / 5 + 1) = Complex.Gamma (-(1 : ℂ) / 5 + 1) :=
    mul_left_cancel₀ hgam0_ne hnum
  have hreal_eq : Real.Gamma (2 / 5 : ℝ) = Real.Gamma (4 / 5 : ℝ) := by
    have hc1 : -(3 : ℂ) / 5 + 1 = ((2 / 5 : ℝ) : ℂ) := by push_cast; ring
    have hc2 : -(1 : ℂ) / 5 + 1 = ((4 / 5 : ℝ) : ℂ) := by push_cast; ring
    rw [hc1, hc2, Complex.Gamma_ofReal, Complex.Gamma_ofReal] at hgam_eq
    exact Complex.ofReal_injective hgam_eq
  have h95_le : Real.Gamma (9 / 5 : ℝ) ≤ 1 := by
    have hconv := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (0 : ℝ) ≤ 1 / 5 by norm_num)
      (show (0 : ℝ) ≤ 4 / 5 by norm_num) (by norm_num)
    have hpt : (1 / 5 : ℝ) • (1 : ℝ) + (4 / 5 : ℝ) • (2 : ℝ) = 9 / 5 := by norm_num
    rw [hpt, smul_eq_mul, smul_eq_mul, Real.Gamma_one, Real.Gamma_two] at hconv
    linarith
  have h45_le : Real.Gamma (4 / 5 : ℝ) ≤ 5 / 4 := by
    have hstep := Real.Gamma_add_one (show (4 / 5 : ℝ) ≠ 0 by norm_num)
    rw [show (4 / 5 : ℝ) + 1 = 9 / 5 by norm_num] at hstep
    linarith
  have hhalf_le : Real.Gamma (1 / 2 : ℝ) ≤ 5 / 6 * Real.Gamma (2 / 5 : ℝ) + 1 / 6 := by
    have hconv := Real.convexOn_Gamma.2 (show (2 / 5 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (0 : ℝ) ≤ 5 / 6 by norm_num)
      (show (0 : ℝ) ≤ 1 / 6 by norm_num) (by norm_num)
    have hpt : (5 / 6 : ℝ) • (2 / 5 : ℝ) + (1 / 6 : ℝ) • (1 : ℝ) = 1 / 2 := by norm_num
    rw [hpt, smul_eq_mul, smul_eq_mul, Real.Gamma_one] at hconv
    linarith
  have hhalf_pos : 0 < Real.Gamma (1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hhalf_sq : Real.Gamma (1 / 2 : ℝ) ^ 2 = Real.pi := by
    rw [Real.Gamma_one_half_eq, Real.sq_sqrt Real.pi_nonneg]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  nlinarith [hreal_eq]

/-- Positive-integer specialization of the complex beta integral: for $M_1, M_2 \in \mathbb{N}$,
$\Gamma(M_1 + 1)\Gamma(M_2 + 1)/\Gamma(M_1 + M_2 + 1) = M_1! M_2! / (M_1 + M_2)!$ and
$\mathrm{B}(M_1 + 1, M_2 + 1) = M_1! M_2! / (M_1 + M_2 + 1)!$. -/
theorem complex_beta_integral_nat (M₁ M₂ : ℕ) :
    (Complex.Gamma (M₁ + 1) * Complex.Gamma (M₂ + 1) / Complex.Gamma (M₁ + M₂ + 1) =
      (M₁.factorial : ℂ) * (M₂.factorial : ℂ) / ((M₁ + M₂).factorial : ℂ)) ∧
    (Complex.betaIntegral (M₁ + 1) (M₂ + 1) =
      (M₁.factorial : ℂ) * (M₂.factorial : ℂ) / ((M₁ + M₂ + 1).factorial : ℂ)) := by
  have h1 : Complex.Gamma ((M₁ : ℂ) + 1) = (M₁.factorial : ℂ) :=
    Complex.Gamma_nat_eq_factorial M₁
  have h2 : Complex.Gamma ((M₂ : ℂ) + 1) = (M₂.factorial : ℂ) :=
    Complex.Gamma_nat_eq_factorial M₂
  have h12 : Complex.Gamma (((M₁ + M₂ : ℕ) : ℂ) + 1) = ((M₁ + M₂).factorial : ℂ) :=
    Complex.Gamma_nat_eq_factorial (M₁ + M₂)
  have h12' : Complex.Gamma (((M₁ + M₂ + 1 : ℕ) : ℂ) + 1) = ((M₁ + M₂ + 1).factorial : ℂ) :=
    Complex.Gamma_nat_eq_factorial (M₁ + M₂ + 1)
  push_cast at h12 h12'
  refine ⟨?_, ?_⟩
  · rw [h1, h2, h12]
  · have hre₁ : 0 < ((M₁ : ℂ) + 1).re := by
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
      positivity
    have hre₂ : 0 < ((M₂ : ℂ) + 1).re := by
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
      positivity
    rw [complex_beta_integral hre₁ hre₂, h1, h2]
    have hsum : (M₁ : ℂ) + 1 + ((M₂ : ℂ) + 1) = (M₁ : ℂ) + (M₂ : ℂ) + 1 + 1 := by ring
    rw [hsum, h12']

/-- Positive-integer specialization of the two-point complex hypergeometric KZ integral: for
positive integers $M_1, M_2$ and $z_1 < z_2$, the unregularized chamber integral
$r \mapsto M_r^{-1} B_{0, r}$ coincides with its analytic continuation and evaluates to
$(z_2 - z_1)^{M_1} (z_1 - z_2)^{M_2} \frac{\Gamma(M_1 + 1)\Gamma(M_2 + 1)}{\Gamma(M_1 + M_2 + 1)}
(M_1^{-1}, -M_2^{-1})$. -/
theorem complex_kz_two_solution_nat {M : Fin 2 → ℕ} (hM : ∀ i, 0 < M i)
    {z : Fin 2 → ℝ} (hz : StrictMono z) (cNeg cPos : Fin 2 → ℂ) :
    let α : Fin 2 → ℂ := fun i ↦ (M i : ℂ)
    (fun r : Fin 2 ↦ (α r)⁻¹ * Complex.arrangementBetaEntry z α cNeg cPos 0 r) =
      fun r : Fin 2 ↦
        Complex.rayPowerBranch (α 0) (cNeg 0) (cPos 0) (z 1 - z 0) *
          Complex.rayPowerBranch (α 1) (cNeg 1) (cPos 1) (z 0 - z 1) *
          (Complex.Gamma (α 0 + 1) * Complex.Gamma (α 1 + 1) /
            Complex.Gamma (α 0 + α 1 + 1)) *
          (if r = 0 then (α 0)⁻¹ else -(α 1)⁻¹) := by
  intro α
  have hα_pos : ∀ i : Fin 2, 0 < (α i).re := by
    intro i
    dsimp only [α]
    rw [Complex.natCast_re]
    exact Nat.cast_pos.mpr (hM i)
  have hα_gt : ∀ i : Fin 2, -1 < (α i).re := fun i ↦ by linarith [hα_pos i]
  have hsum_pos : 0 < (α 0 + α 1 + 1).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith [hα_pos 0, hα_pos 1]
  funext r
  rw [Complex.arrangementBetaEntry_two_eq_reg hz hα_pos cNeg cPos r]
  rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
  · simp only [↓reduceIte]
    rw [Complex.regArrangementBetaEntry_two_zero hz hα_gt cNeg cPos,
      Complex.reciprocalGamma_of_re_pos hsum_pos, div_eq_mul_inv]
    ring
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h10,
      Complex.regArrangementBetaEntry_two_one hz hα_gt cNeg cPos,
      Complex.regArrangementBetaEntry_two_zero hz hα_gt cNeg cPos,
      Complex.reciprocalGamma_of_re_pos hsum_pos, div_eq_mul_inv]
    ring

/-! ### Section 4.2: $p$-adic Factorial and $\mathbb{F}_p$-Gamma Function -/

/-- The $p$-adic factorial $(x!)_p = \prod_{1 \le j \le x,\, p \nmid j} j$, defined via
`Nat.coprimeFactorial`. -/
abbrev padicFactorial (p x : ℕ) : ℕ :=
  Nat.coprimeFactorial p x

theorem padicFactorial_apply (p x : ℕ) :
    padicFactorial p x = ∏ j ∈ Finset.Icc 1 x with ¬ (p ∣ j), j :=
  Nat.coprimeFactorial_def p x

theorem padicFactorial_zero (p : ℕ) : padicFactorial p 0 = 1 :=
  Nat.coprimeFactorial_zero p

theorem padicFactorial_succ_of_not_dvd {p x : ℕ} (hx : ¬ (p ∣ x + 1)) :
    padicFactorial p (x + 1) = (x + 1) * padicFactorial p x :=
  Nat.coprimeFactorial_succ_of_not_dvd hx

theorem padicFactorial_succ_of_dvd {p x : ℕ} (hx : p ∣ x + 1) :
    padicFactorial p (x + 1) = padicFactorial p x :=
  Nat.coprimeFactorial_succ_of_dvd hx

theorem padicFactorial_eq_factorial_of_lt {p x : ℕ} (hx : x < p) :
    padicFactorial p x = x.factorial := by
  rw [padicFactorial, Nat.coprimeFactorial_eq_prod_Ico]
  have hfilt : (Finset.Ico 1 (x + 1)).filter (fun j ↦ ¬ (p ∣ j)) = Finset.Ico 1 (x + 1) := by
    rw [Finset.filter_eq_self]
    intro j hj
    rw [Finset.mem_Ico] at hj
    exact Nat.not_dvd_of_pos_of_lt hj.1 (lt_of_lt_of_le hj.2 hx)
  rw [hfilt, Finset.prod_Ico_id_eq_factorial]

/-- The $\mathbb{F}_p$-gamma function $\Gamma_{\mathbb{F}_p} : \mathbb{Z}_{\ge 0} \to \mathbb{F}_p$,
given by reducing Morita's signed factorial sequence `PadicInt.moritaSeq p x` modulo $p$ (so
$\Gamma_{\mathbb{F}_p}(0) = 1$, $\Gamma_{\mathbb{F}_p}(1) = -1$, and
$\Gamma_{\mathbb{F}_p}(x) = (-1)^x \prod_{1 \le j < x,\, p \nmid j} j \bmod p$ for $x > 1$). -/
def fpGammaNat (p x : ℕ) : ZMod p :=
  (PadicInt.moritaSeq p x : ZMod p)

theorem fpGammaNat_apply (p x : ℕ) :
    fpGammaNat p x = (PadicInt.moritaSeq p x : ZMod p) := by
  rfl

@[simp]
theorem fpGammaNat_zero (p : ℕ) : fpGammaNat p 0 = 1 := by
  simp [fpGammaNat]

@[simp]
theorem fpGammaNat_one (p : ℕ) : fpGammaNat p 1 = -1 := by
  simp [fpGammaNat]

theorem fpGammaNat_eq (p x : ℕ) :
    fpGammaNat p x =
      (-1 : ZMod p) ^ x * ∏ j ∈ Finset.Ico 1 x with ¬ (p ∣ j), (j : ZMod p) := by
  rw [fpGammaNat, PadicInt.moritaSeq_def]
  push_cast
  rfl

/-- Periodicity $\Gamma_{\mathbb{F}_p}(x + p) = \Gamma_{\mathbb{F}_p}(x)$ on $\mathbb{N}$
for any odd prime $p$, deduced from Morita's prime-power congruence
`PadicInt.moritaSeq_add_pow_modEq`. -/
theorem fpGammaNat_add_prime {p : ℕ} [Fact p.Prime] (hp : Odd p) (x : ℕ) :
    fpGammaNat p (x + p) = fpGammaNat p x := by
  have hp2 : p ≠ 2 := fun h ↦ by subst h; revert hp; decide
  have hmod := PadicInt.moritaSeq_add_pow_modEq (p := p) (m := 1) le_rfl (Or.inl hp2) x
  simp only [pow_one] at hmod
  simpa [fpGammaNat] using (ZMod.intCast_eq_intCast_iff _ _ p).mpr hmod

private theorem fpGammaNat_mod {p : ℕ} [Fact p.Prime] (hp : Odd p) (x : ℕ) :
    fpGammaNat p (x % p) = fpGammaNat p x := by
  have hx : x = x % p + (x / p) * p := by
    have h := Nat.mod_add_div x p
    linarith [mul_comm p (x / p)]
  conv_rhs => rw [hx]
  induction (x / p) with
  | zero => simp
  | succ q ih =>
    have hstep : x % p + (q + 1) * p = (x % p + q * p) + p := by ring
    rw [hstep, fpGammaNat_add_prime hp, ih]

/-- The periodic extension $\Gamma_{\mathbb{F}_p} : \mathbb{Z} \to \mathbb{F}_p$ of
$\Gamma_{\mathbb{F}_p}$ modulo $p$. -/
def fpGamma (p : ℕ) (x : ℤ) : ZMod p :=
  fpGammaNat p (x.natMod p)

theorem fpGamma_apply (p : ℕ) (x : ℤ) :
    fpGamma p x = fpGammaNat p (x.natMod p) := by
  rfl

theorem fpGamma_natCast {p : ℕ} [Fact p.Prime] (hp : Odd p) (x : ℕ) :
    fpGamma p (x : ℤ) = fpGammaNat p x := by
  dsimp only [fpGamma]
  have hmod : ((x : ℤ)).natMod p = x % p := by
    simp only [Int.natMod]
    omega
  rw [hmod, fpGammaNat_mod hp]

/-- Periodicity $\Gamma_{\mathbb{F}_p}(x + p) = \Gamma_{\mathbb{F}_p}(x)$ for all
$x \in \mathbb{Z}$. -/
@[simp]
theorem fpGamma_add_prime (p : ℕ) (x : ℤ) :
    fpGamma p (x + p) = fpGamma p x := by
  dsimp only [fpGamma]
  have hmod : (x + (p : ℤ)).natMod p = x.natMod p := by
    simp [Int.natMod, Int.add_emod_right]
  rw [hmod]

/-- On $\mathbb{N}$, `fpGammaNat p x` equals the modulo-$p$ reduction
`PadicInt.toZMod (PadicInt.moritaGamma (x : ℤ_[p]))`. -/
theorem fpGammaNat_eq_toZMod_moritaGamma {p : ℕ} [Fact p.Prime] (x : ℕ) :
    fpGammaNat p x = PadicInt.toZMod (PadicInt.moritaGamma (x : ℤ_[p])) := by
  rw [PadicInt.moritaGamma_natCast, fpGammaNat, map_intCast]

/-- For every odd prime $p$ and $x \in \mathbb{Z}$, `fpGamma p x` is the modulo-$p$ reduction of
Morita's $p$-adic gamma function `PadicInt.moritaGamma (x : ℤ_[p])`. -/
theorem fpGamma_eq_toZMod_moritaGamma {p : ℕ} [Fact p.Prime] (hp : Odd p) (x : ℤ) :
    fpGamma p x = PadicInt.toZMod (PadicInt.moritaGamma (x : ℤ_[p])) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp2 : p ≠ 2 := fun h ↦ by subst h; revert hp; decide
  set r : ℕ := x.natMod p
  have hr_eq : (r : ℤ) = x % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg x (Int.natCast_ne_zero.mpr hp_pos.ne'))
  have hdvdZ : (p : ℤ) ∣ x - (r : ℤ) := by
    rw [hr_eq, Int.emod_def]
    refine ⟨x / (p : ℤ), by ring⟩
  have hdvdP : (p : ℤ_[p]) ∣ (x : ℤ_[p]) - ((r : ℕ) : ℤ_[p]) := by
    simpa [Int.cast_natCast] using map_dvd (Int.castRingHom ℤ_[p]) hdvdZ
  have hnorm_x : ‖(x : ℤ_[p]) - ((r : ℕ) : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(1 : ℤ)) :=
    (PadicInt.norm_le_pow_iff_mem_span_pow _ 1).mpr
      (by simpa [pow_one, Ideal.mem_span_singleton] using hdvdP)
  have hnorm_gam :
      ‖PadicInt.moritaGamma (x : ℤ_[p]) - PadicInt.moritaGamma ((r : ℕ) : ℤ_[p])‖ ≤
        (p : ℝ) ^ (-(1 : ℤ)) :=
    (PadicInt.norm_moritaGamma_sub_le hp2 (x : ℤ_[p]) ((r : ℕ) : ℤ_[p])).trans hnorm_x
  have hdvd_gam :
      (p : ℤ_[p]) ∣ PadicInt.moritaGamma (x : ℤ_[p]) - PadicInt.moritaGamma ((r : ℕ) : ℤ_[p]) :=
    Ideal.mem_span_singleton.mp
      (by simpa using (PadicInt.norm_le_pow_iff_mem_span_pow _ 1).mp hnorm_gam)
  have hsub0 :
      PadicInt.toZMod (PadicInt.moritaGamma (x : ℤ_[p]) -
        PadicInt.moritaGamma ((r : ℕ) : ℤ_[p])) = 0 :=
    (PadicInt.toZMod_eq_zero_iff_dvd _).mpr hdvd_gam
  rw [map_sub, sub_eq_zero] at hsub0
  rw [fpGamma_apply, fpGammaNat_eq_toZMod_moritaGamma, hsub0]

/-- Factorial evaluation $\Gamma_{\mathbb{F}_p}(k + 1) = (-1)^{k + 1} k!$ for $0 \le k < p$. -/
theorem fpGamma_nat_succ {p : ℕ} [Fact p.Prime] (hp : Odd p) {k : ℕ} (hk : k < p) :
    fpGamma p ((k + 1 : ℕ) : ℤ) = (-1 : ZMod p) ^ (k + 1) * (k.factorial : ZMod p) := by
  rw [fpGamma_natCast hp, fpGammaNat_eq]
  have hfilt : (Finset.Ico 1 (k + 1)).filter (fun j ↦ ¬ (p ∣ j)) = Finset.Ico 1 (k + 1) := by
    rw [Finset.filter_eq_self]
    intro j hj
    rw [Finset.mem_Ico] at hj
    exact Nat.not_dvd_of_pos_of_lt hj.1 (lt_of_lt_of_le hj.2 hk)
  rw [hfilt, ← Finset.prod_natCast, Finset.prod_Ico_id_eq_factorial]

/-- Counterexample showing that `main.tex:1155`, asserting
$\Gamma_p(x + 1) = (-1)^x (x!)_p$ for positive integers $x$, fails in $\mathbb{Z}_p$ at
$p = 3$ and $x = 1$, where $\Gamma_3(2) = 1 \neq -1 = (-1)^1 (1!)_3$. -/
theorem moritaGamma_succ_paper_sign_counterexample :
    let _inst : Fact (Nat.Prime 3) := ⟨by decide⟩
    Odd 3 ∧ 0 < (1 : ℕ) ∧
      PadicInt.moritaGamma (p := 3) ((1 + 1 : ℕ) : ℤ_[3]) ≠
        (-1 : ℤ_[3]) ^ (1 : ℕ) * (padicFactorial 3 1 : ℤ_[3]) := by
  let _inst : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨by decide, Nat.zero_lt_one, fun heq ↦ ?_⟩
  have hmod := congr_arg (PadicInt.toZMod (p := 3)) heq
  rw [← fpGammaNat_eq_toZMod_moritaGamma, fpGammaNat_eq, map_mul, map_pow, map_neg, map_one,
    map_natCast, padicFactorial_eq_factorial_of_lt (by decide : 1 < 3)] at hmod
  revert hmod
  decide

private theorem factorial_mul_complement_factorial (p : ℕ) [Fact p.Prime] {a : ℕ}
    (ha : a ≤ p - 1) :
    (a.factorial : ZMod p) * ((p - 1 - a).factorial : ZMod p) = (-1 : ZMod p) ^ (a + 1) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have ha1 : 1 ≤ a + 1 := Nat.succ_pos a
  have hap : a + 1 ≤ p := by omega
  have hsplit := Finset.prod_Ico_consecutive (fun j ↦ (j : ZMod p)) ha1 hap
  rw [ZMod.prod_Ico_one_prime, ← Finset.prod_natCast, Finset.prod_Ico_id_eq_factorial] at hsplit
  have hcomp :
      ∏ j ∈ Finset.Ico (a + 1) p, (j : ZMod p) =
        (-1 : ZMod p) ^ (p - 1 - a) * ((p - 1 - a).factorial : ZMod p) := by
    calc
      ∏ j ∈ Finset.Ico (a + 1) p, (j : ZMod p)
        = ∏ k ∈ Finset.Ico 1 (p - a), ((p - k : ℕ) : ZMod p) := by
            refine Finset.prod_bij (fun j _ ↦ p - j) ?_ ?_ ?_ ?_
            · intro j hj
              rw [Finset.mem_Ico] at hj ⊢
              omega
            · intro j₁ hj₁ j₂ hj₂ h
              rw [Finset.mem_Ico] at hj₁ hj₂
              omega
            · intro k hk
              rw [Finset.mem_Ico] at hk
              refine ⟨p - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro j hj
              rw [Finset.mem_Ico] at hj
              congr 1
              omega
      _ = ∏ k ∈ Finset.Ico 1 (p - a), (-(k : ZMod p)) := by
            refine Finset.prod_congr rfl fun k hk ↦ ?_
            rw [Finset.mem_Ico] at hk
            rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
      _ = (-1 : ZMod p) ^ (p - 1 - a) * ((p - 1 - a).factorial : ZMod p) := by
            rw [Finset.prod_neg, Nat.card_Ico, show p - a - 1 = p - 1 - a by omega,
              ← Finset.prod_natCast, show p - a = (p - 1 - a) + 1 by omega,
              Finset.prod_Ico_id_eq_factorial]
  rw [hcomp] at hsplit
  have hpow : (-1 : ZMod p) ^ (p - 1 - a) * (-1 : ZMod p) ^ (a + 1) = (-1 : ZMod p) ^ p := by
    rw [← pow_add, show p - 1 - a + (a + 1) = p by omega]
  have hp_neg : (-1 : ZMod p) ^ p = -1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd' with rfl | hodd
    · rfl
    · exact hodd.neg_one_pow
  have hmul := congr_arg (fun z : ZMod p ↦ (-1 : ZMod p) ^ (a + 1) * z) hsplit
  have hmul' :
      -((a.factorial : ZMod p) * ((p - 1 - a).factorial : ZMod p)) =
        -((-1 : ZMod p) ^ (a + 1)) := by
    calc
      -((a.factorial : ZMod p) * ((p - 1 - a).factorial : ZMod p))
        = (-1 : ZMod p) ^ p * ((a.factorial : ZMod p) * ((p - 1 - a).factorial : ZMod p)) := by
            rw [hp_neg]; ring
      _ = (-1 : ZMod p) ^ (a + 1) *
            ((a.factorial : ZMod p) *
              ((-1 : ZMod p) ^ (p - 1 - a) * ((p - 1 - a).factorial : ZMod p))) := by
            rw [← hpow]; ring
      _ = (-1 : ZMod p) ^ (a + 1) * (-1 : ZMod p) := hmul
      _ = -((-1 : ZMod p) ^ (a + 1)) := by ring
  exact neg_injective hmul'

private theorem factorial_ne_zero_of_lt {p n : ℕ} [Fact p.Prime] (hn : n < p) :
    (n.factorial : ZMod p) ≠ 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    refine mul_ne_zero ?_ (ih (Nat.lt_of_succ_lt hn))
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos m) hn

/-- General reflection formula for $\Gamma_{\mathbb{F}_p}(x)\Gamma_{\mathbb{F}_p}(1 - x)$ on all
$x \in \mathbb{Z}$ (returning $-1$ when $p \mid x$, and $(-1)^{x \bmod p}$ otherwise). -/
theorem fpGamma_mul_one_sub_general {p : ℕ} [Fact p.Prime] (hp : Odd p) (x : ℤ) :
    fpGamma p x * fpGamma p (1 - x) =
      if (p : ℤ) ∣ x then -1 else (-1 : ZMod p) ^ (x.natMod p) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  set r : ℕ := x.natMod p
  have hr_lt : r < p := by
    dsimp only [r, Int.natMod]
    exact Int.toNat_lt_toNat (Int.natCast_pos.mpr hp_pos) |>.mpr
      (Int.emod_lt_of_pos x (Int.natCast_pos.mpr hp_pos))
  have hr_eq : (r : ℤ) = x % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg x (Int.natCast_ne_zero.mpr hp_pos.ne'))
  have hx_mod : fpGamma p x = fpGammaNat p r := by rfl
  by_cases hdvd : (p : ℤ) ∣ x
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h)]
    have hr0 : r = 0 := by
      have h0 : x % (p : ℤ) = 0 := Int.emod_eq_zero_of_dvd hdvd
      dsimp only [r, Int.natMod]
      simp [h0]
    have h1x : fpGamma p (1 - x) = fpGamma p (1 : ℤ) := by
      dsimp only [fpGamma]
      have hmod1 : (1 - x).natMod p = (1 : ℤ).natMod p := by
        obtain ⟨k, rfl⟩ := hdvd
        have h1 : 1 - (p : ℤ) * k = 1 + (p : ℤ) * (-k) := by ring
        simp [Int.natMod, h1]
      rw [hmod1]
    rw [hx_mod, hr0, fpGammaNat_zero, one_mul, h1x]
    have h1 : fpGamma p ((1 : ℕ) : ℤ) = -1 := by
      rw [fpGamma_natCast hp, fpGammaNat_one]
    simpa using h1
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdvd)]
    have hr_pos : 1 ≤ r := by
      refine Nat.one_le_iff_ne_zero.mpr fun hr0 ↦ hdvd ?_
      have h0 : x % (p : ℤ) = 0 := by
        rw [← hr_eq, hr0, Nat.cast_zero]
      exact Int.dvd_of_emod_eq_zero h0
    have h1x : fpGamma p (1 - x) = fpGammaNat p (p + 1 - r) := by
      have hnat : fpGamma p ((p + 1 - r : ℕ) : ℤ) = fpGammaNat p (p + 1 - r) :=
        fpGamma_natCast hp (p + 1 - r)
      rw [← hnat]
      dsimp only [fpGamma]
      congr 1
      have hcast : ((p + 1 - r : ℕ) : ℤ) = (p : ℤ) + 1 - (r : ℤ) := by omega
      rw [hcast, hr_eq]
      have hq : x % (p : ℤ) = x - (p : ℤ) * (x / (p : ℤ)) := Int.emod_def x p
      have hdiff : (p : ℤ) + 1 - (x - (p : ℤ) * (x / (p : ℤ))) =
          (1 - x) + (p : ℤ) * (x / (p : ℤ) + 1) := by ring
      simp [Int.natMod, hq, hdiff]
    rw [hx_mod, h1x]
    have hr1 : fpGammaNat p r = (-1 : ZMod p) ^ r * ((r - 1).factorial : ZMod p) := by
      have heq : r = (r - 1) + 1 := by omega
      conv_lhs => rw [heq, ← fpGamma_natCast hp, fpGamma_nat_succ hp (by omega)]
      rw [← heq]
    have hr2 : fpGammaNat p (p + 1 - r) =
        (-1 : ZMod p) ^ (p + 1 - r) * ((p - r).factorial : ZMod p) := by
      have heq : p + 1 - r = (p - r) + 1 := by omega
      conv_lhs => rw [heq, ← fpGamma_natCast hp, fpGamma_nat_succ hp (by omega)]
      rw [← heq]
    rw [hr1, hr2]
    have hfac := factorial_mul_complement_factorial p (a := r - 1) (by omega)
    rw [show p - 1 - (r - 1) = p - r by omega, show r - 1 + 1 = r by omega] at hfac
    have hpow_even : (-1 : ZMod p) ^ (p + 1) = 1 :=
      (hp.add_odd odd_one).neg_one_pow
    calc
      ((-1 : ZMod p) ^ r * ((r - 1).factorial : ZMod p)) *
          ((-1 : ZMod p) ^ (p + 1 - r) * ((p - r).factorial : ZMod p))
        = ((-1 : ZMod p) ^ r * (-1 : ZMod p) ^ (p + 1 - r)) *
            (((r - 1).factorial : ZMod p) * ((p - r).factorial : ZMod p)) := by ring
      _ = (-1 : ZMod p) ^ (p + 1) * (-1 : ZMod p) ^ r := by
            rw [← pow_add, show r + (p + 1 - r) = p + 1 by omega, hfac]
      _ = (-1 : ZMod p) ^ r := by rw [hpow_even, one_mul]

/-- Reflection identity $\Gamma_{\mathbb{F}_p}(x)\,\Gamma_{\mathbb{F}_p}(1 - x) = (-1)^x$
for integers $1 \le x < p$. -/
theorem fpGamma_mul_one_sub {p : ℕ} [Fact p.Prime] (hp : Odd p) {x : ℤ}
    (hx1 : 1 ≤ x) (hxp : x < p) :
    fpGamma p x * fpGamma p (1 - x) = (-1 : ZMod p) ^ x := by
  have hdvd : ¬ ((p : ℤ) ∣ x) := by
    intro h
    have hle := Int.le_of_dvd (by omega) h
    omega
  have hx_nonneg : 0 ≤ x := by omega
  have hmod : x.natMod p = x.toNat := by
    simp [Int.natMod, Int.emod_eq_of_lt hx_nonneg hxp]
  rw [fpGamma_mul_one_sub_general hp x, ite_eq_right_iff.mpr (fun h ↦ absurd h hdvd), hmod]
  conv_rhs => rw [← Int.toNat_of_nonneg hx_nonneg, zpow_natCast]

/-- Counterexample showing that `main.tex:1178`, asserting
$\Gamma_{\mathbb{F}_p}(x)\,\Gamma_{\mathbb{F}_p}(1 - x) = (-1)^x$ for all $x \in \mathbb{Z}$,
fails both when $p \mid x$ with $x$ even (at $p = 3, x = 0$) and when $p \nmid x$ with odd quotient
$\lfloor x / p \rfloor$ (at $p = 3, x = 4$ and $x = -1$). -/
theorem fpGamma_mul_one_sub_paper_counterexample :
    let _inst : Fact (Nat.Prime 3) := ⟨by decide⟩
    Odd 3 ∧
      fpGamma 3 (0 : ℤ) * fpGamma 3 (1 - (0 : ℤ)) ≠ (-1 : ZMod 3) ^ (0 : ℤ) ∧
      fpGamma 3 (4 : ℤ) * fpGamma 3 (1 - (4 : ℤ)) ≠ (-1 : ZMod 3) ^ (4 : ℤ) ∧
      fpGamma 3 (-1 : ℤ) * fpGamma 3 (1 - (-1 : ℤ)) ≠ (-1 : ZMod 3) ^ (-1 : ℤ) := by
  let _inst : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hodd : Odd 3 := by decide
  refine ⟨hodd, ?_, ?_, ?_⟩
  · rw [fpGamma_mul_one_sub_general hodd 0]
    decide
  · rw [fpGamma_mul_one_sub_general hodd 4]
    decide
  · rw [fpGamma_mul_one_sub_general hodd (-1)]
    have hndvd : ¬ (((3 : ℕ) : ℤ) ∣ -1) := by decide
    have hnat : (-1 : ℤ).natMod 3 = 2 := by decide
    have hzp : (-1 : ZMod 3) ^ (-1 : ℤ) = -1 := by
      rw [show (-1 : ℤ) = -(1 : ℕ) by rfl, zpow_neg, zpow_natCast, pow_one, inv_neg, inv_one]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hndvd)]
    change (-1 : ZMod 3) ^ ((-1 : ℤ).natMod 3) ≠ (-1 : ZMod 3) ^ (-1 : ℤ)
    rw [hnat, hzp]
    decide

/-- Binomial-factorial-$\Gamma_{\mathbb{F}_p}$ identity in $\mathbb{F}_p$: for an odd prime $p$ and
integers $0 < A, B < p$ with $p \le A + B$,
$$B \binom{B-1}{A+B-p} = B \binom{B-1}{p-A-1} = (-1)^{A+1} \frac{A!\,B!}{(A+B-p)!}
  = (-1)^{A+1} \frac{\Gamma_{\mathbb{F}_p}(A+1)\,\Gamma_{\mathbb{F}_p}(B+1)}
    {\Gamma_{\mathbb{F}_p}(A+B-p+1)}.$$ -/
theorem lem_ga_repaired {p : ℕ} [Fact p.Prime] (hp : Odd p) {A B : ℕ}
    (hA0 : 0 < A) (hAp : A < p) (hB0 : 0 < B) (hBp : B < p) (hAB : p ≤ A + B) :
    ((B : ZMod p) * ((B - 1).choose (A + B - p) : ZMod p) =
      (B : ZMod p) * ((B - 1).choose (p - A - 1) : ZMod p)) ∧
    ((B : ZMod p) * ((B - 1).choose (p - A - 1) : ZMod p) =
      (-1 : ZMod p) ^ (A + 1) *
        ((A.factorial : ZMod p) * (B.factorial : ZMod p) / ((A + B - p).factorial : ZMod p))) ∧
    ((-1 : ZMod p) ^ (A + 1) *
        ((A.factorial : ZMod p) * (B.factorial : ZMod p) / ((A + B - p).factorial : ZMod p)) =
      (-1 : ZMod p) ^ (A + 1) *
        (fpGamma p ((A + 1 : ℕ) : ℤ) * fpGamma p ((B + 1 : ℕ) : ℤ) /
          fpGamma p ((A + B - p + 1 : ℕ) : ℤ))) := by
  have hchoose_symm : (B - 1).choose (A + B - p) = (B - 1).choose (p - A - 1) := by
    have hsub : (B - 1) - (A + B - p) = p - A - 1 := by omega
    rw [← hsub]
    exact (Nat.choose_symm (k := A + B - p) (n := B - 1) (by omega)).symm
  have h1 : (B : ZMod p) * ((B - 1).choose (A + B - p) : ZMod p) =
      (B : ZMod p) * ((B - 1).choose (p - A - 1) : ZMod p) := by
    rw [hchoose_symm]
  have h2 : (B : ZMod p) * ((B - 1).choose (p - A - 1) : ZMod p) =
      (-1 : ZMod p) ^ (A + 1) *
        ((A.factorial : ZMod p) * (B.factorial : ZMod p) / ((A + B - p).factorial : ZMod p)) := by
    have hnat_choose :=
      Nat.choose_mul_factorial_mul_factorial (n := B - 1) (k := p - A - 1) (by omega)
    rw [show (B - 1) - (p - A - 1) = A + B - p by omega] at hnat_choose
    have hnat_mul :
        B * (B - 1).choose (p - A - 1) * (p - A - 1).factorial * (A + B - p).factorial =
          B.factorial := by
      calc
        B * (B - 1).choose (p - A - 1) * (p - A - 1).factorial * (A + B - p).factorial
          = B * ((B - 1).choose (p - A - 1) * (p - A - 1).factorial * (A + B - p).factorial) := by
              ring
        _ = B * (B - 1).factorial := by rw [hnat_choose]
        _ = B.factorial := Nat.mul_factorial_pred hB0.ne'
    have hcast_mul :
        (B : ZMod p) * ((B - 1).choose (p - A - 1) : ZMod p) *
            ((p - A - 1).factorial : ZMod p) * ((A + B - p).factorial : ZMod p) =
          (B.factorial : ZMod p) := by
      have hc := congr_arg (Nat.cast : ℕ → ZMod p) hnat_mul
      simpa [Nat.cast_mul] using hc
    have hcomp := factorial_mul_complement_factorial p (a := A) (by omega)
    rw [show p - 1 - A = p - A - 1 by omega] at hcomp
    have hpA_ne : ((p - A - 1).factorial : ZMod p) ≠ 0 := factorial_ne_zero_of_lt (by omega)
    have hABp_ne : ((A + B - p).factorial : ZMod p) ≠ 0 := factorial_ne_zero_of_lt (by omega)
    apply mul_right_cancel₀ hABp_ne
    rw [mul_assoc ((-1 : ZMod p) ^ (A + 1)), div_mul_cancel₀ _ hABp_ne]
    apply mul_right_cancel₀ hpA_ne
    rw [mul_right_comm _ ((A + B - p).factorial : ZMod p) ((p - A - 1).factorial : ZMod p),
      hcast_mul]
    calc
      (B.factorial : ZMod p)
        = ((-1 : ZMod p) ^ (A + 1) * (-1 : ZMod p) ^ (A + 1)) * (B.factorial : ZMod p) := by
            rw [← pow_add, show A + 1 + (A + 1) = 2 * (A + 1) by ring, pow_mul]
            norm_num
      _ = (-1 : ZMod p) ^ (A + 1) *
            (((A.factorial : ZMod p) * ((p - A - 1).factorial : ZMod p)) *
              (B.factorial : ZMod p)) := by
            rw [hcomp]; ring
      _ = (-1 : ZMod p) ^ (A + 1) * ((A.factorial : ZMod p) * (B.factorial : ZMod p)) *
            ((p - A - 1).factorial : ZMod p) := by ring
  have h3 : (-1 : ZMod p) ^ (A + 1) *
        ((A.factorial : ZMod p) * (B.factorial : ZMod p) / ((A + B - p).factorial : ZMod p)) =
      (-1 : ZMod p) ^ (A + 1) *
        (fpGamma p ((A + 1 : ℕ) : ℤ) * fpGamma p ((B + 1 : ℕ) : ℤ) /
          fpGamma p ((A + B - p + 1 : ℕ) : ℤ)) := by
    rw [fpGamma_nat_succ hp hAp, fpGamma_nat_succ hp hBp, fpGamma_nat_succ hp (by omega)]
    congr 1
    have hpow_ne : (-1 : ZMod p) ^ (A + B - p + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hpow_eq :
        (-1 : ZMod p) ^ (A + 1) * (-1 : ZMod p) ^ (B + 1) =
          (-1 : ZMod p) ^ (A + B - p + 1) := by
      have heven : (-1 : ZMod p) ^ (p + 1) = 1 := (hp.add_odd odd_one).neg_one_pow
      calc
        (-1 : ZMod p) ^ (A + 1) * (-1 : ZMod p) ^ (B + 1)
          = (-1 : ZMod p) ^ (A + 1 + (B + 1)) := by rw [← pow_add]
        _ = (-1 : ZMod p) ^ ((p + 1) + (A + B - p + 1)) := by
              congr 1; omega
        _ = (-1 : ZMod p) ^ (p + 1) * (-1 : ZMod p) ^ (A + B - p + 1) := by rw [pow_add]
        _ = (-1 : ZMod p) ^ (A + B - p + 1) := by rw [heven, one_mul]
    calc
      (A.factorial : ZMod p) * (B.factorial : ZMod p) / ((A + B - p).factorial : ZMod p)
        = ((-1 : ZMod p) ^ (A + B - p + 1) *
            ((A.factorial : ZMod p) * (B.factorial : ZMod p))) /
            ((-1 : ZMod p) ^ (A + B - p + 1) * ((A + B - p).factorial : ZMod p)) := by
            rw [mul_div_mul_left _ _ hpow_ne]
      _ = _ := by
            rw [← hpow_eq]
            ring
  exact ⟨h1, h2, h3⟩

/-- Counterexample showing that replacing $(-1)^{A+1}$ with $(-1)^A$ before the
$\Gamma_{\mathbb{F}_p}$-quotient fails at $p = 3, A = 2, B = 2$, where
$B\binom{B-1}{A+B-p} = 2 \neq 1 =
(-1)^A \Gamma_{\mathbb{F}_p}(A+1)\Gamma_{\mathbb{F}_p}(B+1)/\Gamma_{\mathbb{F}_p}(A+B-p+1)$
in $\mathbb{F}_3$. -/
theorem lem_ga_paper_sign_counterexample :
    let p : ℕ := 3
    let A : ℕ := 2
    let B : ℕ := 2
    (B : ZMod p) * ((B - 1).choose (A + B - p) : ZMod p) ≠
      (-1 : ZMod p) ^ A *
        (fpGamma p ((A + 1 : ℕ) : ℤ) * fpGamma p ((B + 1 : ℕ) : ℤ) /
          fpGamma p ((A + B - p + 1 : ℕ) : ℤ)) := by
  dsimp only
  intro heq
  have hp_odd : Odd 3 := by decide
  rw [fpGamma_nat_succ hp_odd (by decide : 2 < 3),
    fpGamma_nat_succ hp_odd (by decide : 2 + 2 - 3 < 3)] at heq
  have hden : (-1 : ZMod 3) ^ (2 + 2 - 3 + 1) * ((2 + 2 - 3).factorial : ZMod 3) = 1 := by
    decide
  rw [hden, div_one] at heq
  revert heq
  decide

/-! ### Section 4.3: $n = 2$ $\mathbb{F}_p$-Hypergeometric Solution and $\mathbb{F}_p$-Beta Integral
-/

private theorem coeff_X_add_C_pow_of_le {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    [CharP R p] (c : R) {d : ℕ} (hd : d ≤ 2 * p - 2) :
    ((Polynomial.X + Polynomial.C c) ^ d).coeff (p - 1) = if d = p - 1 then 1 else 0 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hdeg_lin : (Polynomial.X + Polynomial.C c).natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) ?_
    simp [Polynomial.natDegree_X_le]
  split_ifs with heq
  · subst heq
    have hmonic : ((Polynomial.X + Polynomial.C c) ^ (p - 1)).Monic :=
      (Polynomial.monic_X_add_C c).pow (p - 1)
    have hdeg : ((Polynomial.X + Polynomial.C c) ^ (p - 1)).natDegree = p - 1 := by
      rcases subsingleton_or_nontrivial R with hsub | hnontriv
      · exfalso
        have h10 : (1 : R) = 0 := Subsingleton.elim 1 0
        have hdvd : p ∣ 1 := (CharP.cast_eq_zero_iff R p 1).mp (by simpa using h10)
        exact (Fact.out : p.Prime).not_dvd_one hdvd
      · rw [(Polynomial.monic_X_add_C c).natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
    have hc := hmonic.coeff_natDegree
    rwa [hdeg] at hc
  · by_cases hlt : d < p - 1
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      calc
        ((Polynomial.X + Polynomial.C c) ^ d).natDegree
          ≤ d * (Polynomial.X + Polynomial.C c).natDegree := Polynomial.natDegree_pow_le
        _ ≤ d * 1 := Nat.mul_le_mul_left _ hdeg_lin
        _ = d := mul_one d
        _ < p - 1 := hlt
    · have hge : p ≤ d := by omega
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hge
      have hr : r < p - 1 := by omega
      rw [pow_add, add_pow_char, add_mul, Polynomial.coeff_add]
      have h1 : (Polynomial.X ^ p * (Polynomial.X + Polynomial.C c) ^ r).coeff (p - 1) = 0 := by
        rw [Polynomial.coeff_X_pow_mul']
        simp [show ¬ (p ≤ p - 1) by omega]
      have h2 : (Polynomial.C c ^ p * (Polynomial.X + Polynomial.C c) ^ r).coeff (p - 1) = 0 := by
        rw [← Polynomial.C_pow, Polynomial.coeff_C_mul]
        have hzero : ((Polynomial.X + Polynomial.C c) ^ r).coeff (p - 1) = 0 := by
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          calc
            ((Polynomial.X + Polynomial.C c) ^ r).natDegree
              ≤ r * (Polynomial.X + Polynomial.C c).natDegree := Polynomial.natDegree_pow_le
            _ ≤ r * 1 := Nat.mul_le_mul_left _ hdeg_lin
            _ = r := mul_one r
            _ < p - 1 := hr
        rw [hzero, mul_zero]
      rw [h1, h2, add_zero]

/-- Shifting $x \mapsto x + c$ preserves the $\mathbb{F}_p$-integral $\int_{[1]_p} f(x)\,dx$ for
every polynomial $f(x)$ of degree at most $2p - 2$ over a commutative ring of characteristic $p$. -/
theorem fpIntegral_comp_X_add_C {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    (c : R) (f : Polynomial R) (hf : f.natDegree ≤ 2 * p - 2) :
    fpIntegral p 1 (f.comp (Polynomial.X + Polynomial.C c)) = fpIntegral p 1 f := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  rw [fpIntegral_of_one_le le_rfl, fpIntegral_of_one_le le_rfl, one_mul]
  conv_lhs => rw [f.as_sum_range]
  have hcomp_sum :
      (∑ i ∈ Finset.range (f.natDegree + 1), Polynomial.monomial i (f.coeff i)).comp
          (Polynomial.X + Polynomial.C c) =
        ∑ i ∈ Finset.range (f.natDegree + 1),
          (Polynomial.monomial i (f.coeff i)).comp (Polynomial.X + Polynomial.C c) :=
    map_sum (Polynomial.compRingHom (Polynomial.X + Polynomial.C c)) _ _
  have hcoeff_sum :
      (∑ i ∈ Finset.range (f.natDegree + 1),
          (Polynomial.monomial i (f.coeff i)).comp (Polynomial.X + Polynomial.C c)).coeff (p - 1) =
        ∑ i ∈ Finset.range (f.natDegree + 1),
          ((Polynomial.monomial i (f.coeff i)).comp
            (Polynomial.X + Polynomial.C c)).coeff (p - 1) :=
    map_sum (Polynomial.lcoeff R (p - 1)) _ _
  rw [hcomp_sum, hcoeff_sum]
  have hsum :
      ∑ i ∈ Finset.range (f.natDegree + 1),
        ((Polynomial.monomial i (f.coeff i)).comp
          (Polynomial.X + Polynomial.C c)).coeff (p - 1) =
      ∑ i ∈ Finset.range (f.natDegree + 1),
        if i = p - 1 then f.coeff (p - 1) else 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [Polynomial.monomial_comp, Polynomial.coeff_C_mul,
      coeff_X_add_C_pow_of_le c (by omega)]
    split_ifs with hip
    · subst hip; ring
    · ring
  rw [hsum, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · rw [Finset.mem_range] at hmem
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

private theorem coeff_X_pow_mul_X_add_C_pow {R : Type*} [CommRing R] (c : R) (A B k : ℕ)
    (hkA : A ≤ k) (hkAB : k ≤ A + B) :
    (Polynomial.X ^ A * (Polynomial.X + Polynomial.C c) ^ B).coeff k =
      ((B.choose (k - A) : ℕ) : R) * c ^ (A + B - k) := by
  rw [Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ absurd hkA h),
    add_comm Polynomial.X (Polynomial.C c), add_pow]
  have hcoeff_sum :
      (∑ i ∈ Finset.range (B + 1),
          (Polynomial.C c ^ i * Polynomial.X ^ (B - i) * (B.choose i : Polynomial R) :
            Polynomial R)).coeff (k - A) =
        ∑ i ∈ Finset.range (B + 1),
          (Polynomial.C c ^ i * Polynomial.X ^ (B - i) *
            (B.choose i : Polynomial R)).coeff (k - A) :=
    map_sum (Polynomial.lcoeff R (k - A)) _ _
  rw [hcoeff_sum]
  have hterm :
      ∑ i ∈ Finset.range (B + 1),
        (Polynomial.C c ^ i * Polynomial.X ^ (B - i) *
          (B.choose i : Polynomial R)).coeff (k - A) =
      ∑ i ∈ Finset.range (B + 1),
        if i = A + B - k then ((B.choose (k - A) : ℕ) : R) * c ^ (A + B - k) else 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hcoeff :
        (Polynomial.C c ^ i * Polynomial.X ^ (B - i) *
            (B.choose i : Polynomial R)).coeff (k - A) =
          (if B - i = k - A then (1 : R) else 0) * (c ^ i * ((B.choose i : ℕ) : R)) := by
      have hcomm :
          (Polynomial.C c ^ i * Polynomial.X ^ (B - i) * (B.choose i : Polynomial R) :
              Polynomial R) =
            Polynomial.C (c ^ i * ((B.choose i : ℕ) : R)) * Polynomial.X ^ (B - i) := by
        rw [← Polynomial.C_pow, ← map_natCast Polynomial.C, map_mul]
        ring
      rw [hcomm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases h : B - i = k - A <;> simp [h, eq_comm]
    rw [hcoeff]
    by_cases hBi : B - i = k - A
    · have hi_eq : i = A + B - k := by omega
      have hchoose_eq : B.choose i = B.choose (k - A) := by
        rw [← hBi, Nat.choose_symm (show i ≤ B by omega)]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hBi h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hi_eq h), hchoose_eq, hi_eq]
      ring
    · have hi_ne : i ≠ A + B - k := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hBi),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hi_ne), zero_mul]
  rw [hterm, Finset.sum_ite_eq']
  have hmem : A + B - k ∈ Finset.range (B + 1) := Finset.mem_range.mpr (by omega)
  exact ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)

/-- Explicit two-point $\mathbb{F}_p$-hypergeometric solution under ample reduction: for $n = 2$,
an odd prime $p$, a prime $q < p$, $0 < m_1, m_2 < q$, and $\lfloor(M_1 + M_2)/p\rfloor = 1$,
$$I^{[1]}(z_1, z_2) = (-1)^{M_2 + 1} (z_2 - z_1)^{M_1 + M_2 - p}
  \frac{\Gamma_{\mathbb{F}_p}(M_1 + 1)\,\Gamma_{\mathbb{F}_p}(M_2 + 1)}
    {\Gamma_{\mathbb{F}_p}(M_1 + M_2 - p + 1)}
  \left(\frac{f^{(1)}v}{M_1} - \frac{f^{(2)}v}{M_2}\right)$$
$$= (-1)^{M_1 + 1} (z_1 - z_2)^{M_1 + M_2 - p}
  \frac{\Gamma_{\mathbb{F}_p}(M_1 + 1)\,\Gamma_{\mathbb{F}_p}(M_2 + 1)}
    {\Gamma_{\mathbb{F}_p}(M_1 + M_2 - p + 1)}
  \left(\frac{f^{(2)}v}{M_2} - \frac{f^{(1)}v}{M_1}\right).$$ -/
theorem thm_beta_repaired {p q : ℕ} [Fact p.Prime] (hp : Odd p) (hq : q.Prime) (hqp : q < p)
    {m : Fin 2 → ℕ} (hm₀ : ∀ i, 0 < m i) (hmq : ∀ i, m i < q)
    (hamp : HasAmpleReduction p q m) :
    let M₀ := exponentM p q m 0
    let M₁ := exponentM p q m 1
    (hypergeomSol p q m 1 = fun j : Fin 2 ↦
      (MvPolynomial.C ((-1 : ZMod p) ^ (M₁ + 1) *
        (fpGamma p ((M₀ + 1 : ℕ) : ℤ) * fpGamma p ((M₁ + 1 : ℕ) : ℤ) /
          fpGamma p ((M₀ + M₁ - p + 1 : ℕ) : ℤ)) *
        (if j = 0 then (M₀ : ZMod p)⁻¹ else -(M₁ : ZMod p)⁻¹)) :
          MvPolynomial (Fin 2) (ZMod p)) *
        (MvPolynomial.X 1 - MvPolynomial.X 0) ^ (M₀ + M₁ - p)) ∧
    ((fun j : Fin 2 ↦
      (MvPolynomial.C ((-1 : ZMod p) ^ (M₁ + 1) *
        (fpGamma p ((M₀ + 1 : ℕ) : ℤ) * fpGamma p ((M₁ + 1 : ℕ) : ℤ) /
          fpGamma p ((M₀ + M₁ - p + 1 : ℕ) : ℤ)) *
        (if j = 0 then (M₀ : ZMod p)⁻¹ else -(M₁ : ZMod p)⁻¹)) :
          MvPolynomial (Fin 2) (ZMod p)) *
        (MvPolynomial.X 1 - MvPolynomial.X 0) ^ (M₀ + M₁ - p)) =
    fun j : Fin 2 ↦
      (MvPolynomial.C ((-1 : ZMod p) ^ (M₀ + 1) *
        (fpGamma p ((M₀ + 1 : ℕ) : ℤ) * fpGamma p ((M₁ + 1 : ℕ) : ℤ) /
          fpGamma p ((M₀ + M₁ - p + 1 : ℕ) : ℤ)) *
        (if j = 0 then -(M₀ : ZMod p)⁻¹ else (M₁ : ZMod p)⁻¹)) :
          MvPolynomial (Fin 2) (ZMod p)) *
        (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (M₀ + M₁ - p)) := by
  intro M₀ M₁
  have hchar : CharP (MvPolynomial (Fin 2) (ZMod p)) p :=
    charP_of_injective_ringHom (@MvPolynomial.C_injective (Fin 2) (ZMod p) _) p
  have hq_pos : 0 < q := hq.pos
  have hM₀_pos : 0 < M₀ := exponentM_pos hq_pos hqp (hm₀ 0) (hmq 0)
  have hM₁_pos : 0 < M₁ := exponentM_pos hq_pos hqp (hm₀ 1) (hmq 1)
  have hM₀_lt : M₀ < p := exponentM_lt m 0
  have hM₁_lt : M₁ < p := exponentM_lt m 1
  have hdiv : (M₀ + M₁) / p = 1 := by
    have h : (∑ i : Fin 2, exponentM p q m i) / p = 2 - 1 := hamp
    rwa [Fin.sum_univ_two] at h
  have hsum_lo : p ≤ M₀ + M₁ := by
    by_contra hlt
    rw [Nat.div_eq_of_lt (by omega)] at hdiv
    omega
  have hga := lem_ga_repaired hp hM₀_pos hM₀_lt hM₁_pos hM₁_lt hsum_lo
  have hga_eq :
      (M₁ : ZMod p) * ((M₁ - 1).choose (p - M₀ - 1) : ZMod p) =
        (-1 : ZMod p) ^ (M₀ + 1) *
          (fpGamma p ((M₀ + 1 : ℕ) : ℤ) * fpGamma p ((M₁ + 1 : ℕ) : ℤ) /
            fpGamma p ((M₀ + M₁ - p + 1 : ℕ) : ℤ)) :=
    hga.2.1.trans hga.2.2
  have hM₀_ne : (M₀ : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hM₀_pos hM₀_lt
  have hM₁_ne : (M₁ : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hM₁_pos hM₁_lt
  have herase0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have herase1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have hshift_sol :
      hypergeomSol p q m 1 = fun j : Fin 2 ↦
        (MvPolynomial.C (if j = 0 then (M₁.choose (p - M₀) : ZMod p)
          else ((M₁ - 1).choose (p - M₀ - 1) : ZMod p)) :
            MvPolynomial (Fin 2) (ZMod p)) *
          (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (M₀ + M₁ - p) := by
    funext j
    let z0 : MvPolynomial (Fin 2) (ZMod p) := MvPolynomial.X 0
    let z1 : MvPolynomial (Fin 2) (ZMod p) := MvPolynomial.X 1
    change fpIntegral p 1 (integrandPoly p q m j) = _
    have hdeg : (integrandPoly p q m j).natDegree ≤ 2 * p - 2 := by
      change Polynomial.natDegree
        ((Polynomial.X - Polynomial.C (MvPolynomial.X j : MvPolynomial (Fin 2) (ZMod p))) ^
            (exponentM p q m j - 1) *
          ∏ i ∈ Finset.univ.erase j,
            (Polynomial.X - Polynomial.C (MvPolynomial.X i)) ^ exponentM p q m i) ≤
        2 * p - 2
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
      · rw [herase0, Finset.prod_singleton]
        change ((Polynomial.X - Polynomial.C z0) ^ (M₀ - 1) *
          (Polynomial.X - Polynomial.C z1) ^ M₁).natDegree ≤ 2 * p - 2
        calc
          ((Polynomial.X - Polynomial.C z0) ^ (M₀ - 1) *
              (Polynomial.X - Polynomial.C z1) ^ M₁).natDegree
            ≤ ((Polynomial.X - Polynomial.C z0) ^ (M₀ - 1)).natDegree +
                ((Polynomial.X - Polynomial.C z1) ^ M₁).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ (M₀ - 1) * (Polynomial.X - Polynomial.C z0).natDegree +
                M₁ * (Polynomial.X - Polynomial.C z1).natDegree := by
              gcongr
              · exact Polynomial.natDegree_pow_le
              · exact Polynomial.natDegree_pow_le
          _ = (M₀ - 1) + M₁ := by
              rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C, mul_one, mul_one]
          _ ≤ 2 * p - 2 := by omega
      · rw [herase1, Finset.prod_singleton]
        change ((Polynomial.X - Polynomial.C z1) ^ (M₁ - 1) *
          (Polynomial.X - Polynomial.C z0) ^ M₀).natDegree ≤ 2 * p - 2
        calc
          ((Polynomial.X - Polynomial.C z1) ^ (M₁ - 1) *
              (Polynomial.X - Polynomial.C z0) ^ M₀).natDegree
            ≤ ((Polynomial.X - Polynomial.C z1) ^ (M₁ - 1)).natDegree +
                ((Polynomial.X - Polynomial.C z0) ^ M₀).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ (M₁ - 1) * (Polynomial.X - Polynomial.C z1).natDegree +
                M₀ * (Polynomial.X - Polynomial.C z0).natDegree := by
              gcongr
              · exact Polynomial.natDegree_pow_le
              · exact Polynomial.natDegree_pow_le
          _ = (M₁ - 1) + M₀ := by
              rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C, mul_one, mul_one]
          _ ≤ 2 * p - 2 := by omega
    rw [← fpIntegral_comp_X_add_C z0 (integrandPoly p q m j) hdeg,
      fpIntegral_of_one_le le_rfl, one_mul]
    change (Polynomial.comp
      ((Polynomial.X - Polynomial.C (MvPolynomial.X j : MvPolynomial (Fin 2) (ZMod p))) ^
          (exponentM p q m j - 1) *
        ∏ i ∈ Finset.univ.erase j,
          (Polynomial.X - Polynomial.C (MvPolynomial.X i)) ^ exponentM p q m i)
        (Polynomial.X + Polynomial.C z0)).coeff (p - 1) = _
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rw [herase0, Finset.prod_singleton, Polynomial.mul_comp, Polynomial.pow_comp,
        Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp, Polynomial.C_comp]
      change ((Polynomial.X + Polynomial.C z0 - Polynomial.C z0) ^ (M₀ - 1) *
        (Polynomial.X + Polynomial.C z0 - Polynomial.C z1) ^ M₁).coeff (p - 1) = _
      have hsub0 : Polynomial.X + Polynomial.C z0 - Polynomial.C z0 = Polynomial.X := by ring
      have hsub1 : Polynomial.X + Polynomial.C z0 - Polynomial.C z1 =
          Polynomial.X + Polynomial.C (z0 - z1) := by
        rw [map_sub]; ring
      rw [hsub0, hsub1,
        coeff_X_pow_mul_X_add_C_pow (z0 - z1) (M₀ - 1) M₁ (p - 1) (by omega) (by omega)]
      have hidx1 : p - 1 - (M₀ - 1) = p - M₀ := by omega
      have hidx2 : M₀ - 1 + M₁ - (p - 1) = M₀ + M₁ - p := by omega
      simp [hidx1, hidx2, z0, z1]
    · rw [herase1, Finset.prod_singleton, Polynomial.mul_comp, Polynomial.pow_comp,
        Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp, Polynomial.C_comp]
      change ((Polynomial.X + Polynomial.C z0 - Polynomial.C z1) ^ (M₁ - 1) *
        (Polynomial.X + Polynomial.C z0 - Polynomial.C z0) ^ M₀).coeff (p - 1) = _
      have hsub1 : Polynomial.X + Polynomial.C z0 - Polynomial.C z1 =
          Polynomial.X + Polynomial.C (z0 - z1) := by
        rw [map_sub]; ring
      have hsub0 : Polynomial.X + Polynomial.C z0 - Polynomial.C z0 = Polynomial.X := by ring
      rw [hsub1, hsub0, mul_comm,
        coeff_X_pow_mul_X_add_C_pow (z0 - z1) M₀ (M₁ - 1) (p - 1) (by omega) (by omega)]
      have hidx1 : p - 1 - M₀ = p - M₀ - 1 := by omega
      have hidx2 : M₀ + (M₁ - 1) - (p - 1) = M₀ + M₁ - p := by omega
      simp [hidx1, hidx2, z0, z1]
  have hsecond :
      hypergeomSol p q m 1 = fun j : Fin 2 ↦
        (MvPolynomial.C ((-1 : ZMod p) ^ (M₀ + 1) *
          (fpGamma p ((M₀ + 1 : ℕ) : ℤ) * fpGamma p ((M₁ + 1 : ℕ) : ℤ) /
            fpGamma p ((M₀ + M₁ - p + 1 : ℕ) : ℤ)) *
          (if j = 0 then -(M₀ : ZMod p)⁻¹ else (M₁ : ZMod p)⁻¹)) :
            MvPolynomial (Fin 2) (ZMod p)) *
          (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (M₀ + M₁ - p) := by
    rw [hshift_sol]
    funext j
    congr 2
    rw [← hga_eq]
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · simp only [↓reduceIte]
      have hnat_bin : (p - M₀) * M₁.choose (p - M₀) = M₁ * (M₁ - 1).choose (p - M₀ - 1) := by
        have hc1 := Nat.choose_mul_factorial_mul_factorial (n := M₁) (k := p - M₀) (by omega)
        have hc2 :=
          Nat.choose_mul_factorial_mul_factorial (n := M₁ - 1) (k := p - M₀ - 1) (by omega)
        rw [show M₁ - (p - M₀) = M₀ + M₁ - p by omega] at hc1
        rw [show M₁ - 1 - (p - M₀ - 1) = M₀ + M₁ - p by omega] at hc2
        have hfac_pos :
            0 < (p - M₀ - 1).factorial * (M₀ + M₁ - p).factorial :=
          Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
        apply Nat.eq_of_mul_eq_mul_right hfac_pos
        calc
          (p - M₀) * M₁.choose (p - M₀) * ((p - M₀ - 1).factorial * (M₀ + M₁ - p).factorial)
            = M₁.choose (p - M₀) * ((p - M₀) * (p - M₀ - 1).factorial) *
                (M₀ + M₁ - p).factorial := by ring
          _ = M₁.choose (p - M₀) * (p - M₀).factorial * (M₀ + M₁ - p).factorial := by
                rw [Nat.mul_factorial_pred (by omega)]
          _ = M₁.factorial := hc1
          _ = M₁ * (M₁ - 1).factorial := (Nat.mul_factorial_pred hM₁_pos.ne').symm
          _ = M₁ * ((M₁ - 1).choose (p - M₀ - 1) * (p - M₀ - 1).factorial *
                (M₀ + M₁ - p).factorial) := by rw [hc2]
          _ = M₁ * (M₁ - 1).choose (p - M₀ - 1) *
                ((p - M₀ - 1).factorial * (M₀ + M₁ - p).factorial) := by ring
      have hcast_bin :
           ((p - M₀ : ℕ) : ZMod p) * (M₁.choose (p - M₀) : ZMod p) =
            (M₁ : ZMod p) * ((M₁ - 1).choose (p - M₀ - 1) : ZMod p) := by
        have hc := congr_arg (Nat.cast : ℕ → ZMod p) hnat_bin
        simpa [Nat.cast_mul] using hc
      have hpM₀ : ((p - M₀ : ℕ) : ZMod p) = -(M₀ : ZMod p) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
      rw [hpM₀] at hcast_bin
      apply mul_left_cancel₀ (neg_ne_zero.mpr hM₀_ne)
      rw [hcast_bin]
      calc
        (M₁ : ZMod p) * ((M₁ - 1).choose (p - M₀ - 1) : ZMod p)
          = ((M₀ : ZMod p) * (M₀ : ZMod p)⁻¹) *
              ((M₁ : ZMod p) * ((M₁ - 1).choose (p - M₀ - 1) : ZMod p)) := by
              rw [mul_inv_cancel₀ hM₀_ne, one_mul]
        _ = -(M₀ : ZMod p) * ((M₁ : ZMod p) * ((M₁ - 1).choose (p - M₀ - 1) : ZMod p) *
              -(M₀ : ZMod p)⁻¹) := by ring
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h10,
        ite_eq_right_iff.mpr fun h ↦ absurd h h10]
      calc
        (((M₁ - 1).choose (p - M₀ - 1) : ℕ) : ZMod p)
          = ((M₁ : ZMod p) * (M₁ : ZMod p)⁻¹) *
              ((M₁ - 1).choose (p - M₀ - 1) : ZMod p) := by
              rw [mul_inv_cancel₀ hM₁_ne, one_mul]
        _ = (M₁ : ZMod p) * ((M₁ - 1).choose (p - M₀ - 1) : ZMod p) * (M₁ : ZMod p)⁻¹ := by ring
  have hswap :
      (fun j : Fin 2 ↦
        (MvPolynomial.C ((-1 : ZMod p) ^ (M₁ + 1) *
          (fpGamma p ((M₀ + 1 : ℕ) : ℤ) * fpGamma p ((M₁ + 1 : ℕ) : ℤ) /
            fpGamma p ((M₀ + M₁ - p + 1 : ℕ) : ℤ)) *
          (if j = 0 then (M₀ : ZMod p)⁻¹ else -(M₁ : ZMod p)⁻¹)) :
            MvPolynomial (Fin 2) (ZMod p)) *
          (MvPolynomial.X 1 - MvPolynomial.X 0) ^ (M₀ + M₁ - p)) =
      fun j : Fin 2 ↦
        (MvPolynomial.C ((-1 : ZMod p) ^ (M₀ + 1) *
          (fpGamma p ((M₀ + 1 : ℕ) : ℤ) * fpGamma p ((M₁ + 1 : ℕ) : ℤ) /
            fpGamma p ((M₀ + M₁ - p + 1 : ℕ) : ℤ)) *
          (if j = 0 then -(M₀ : ZMod p)⁻¹ else (M₁ : ZMod p)⁻¹)) :
            MvPolynomial (Fin 2) (ZMod p)) *
          (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (M₀ + M₁ - p) := by
    funext j
    have hdiff :
        (MvPolynomial.X 1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)) ^ (M₀ + M₁ - p) =
          MvPolynomial.C ((-1 : ZMod p) ^ (M₀ + M₁ - p)) *
            (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (M₀ + M₁ - p) := by
      have hneg :
          (MvPolynomial.X 1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)) =
            MvPolynomial.C (-1 : ZMod p) * (MvPolynomial.X 0 - MvPolynomial.X 1) := by
        simp [sub_eq_add_neg]
      rw [hneg, mul_pow, ← map_pow]
    rw [hdiff, ← mul_assoc, ← map_mul]
    congr 2
    have hsign_diff :
        (if j = 0 then (M₀ : ZMod p)⁻¹ else -(M₁ : ZMod p)⁻¹) =
          (-1 : ZMod p) * (if j = 0 then -(M₀ : ZMod p)⁻¹ else (M₁ : ZMod p)⁻¹) := by
      fin_cases j <;> simp
    have hexp_eq : (M₁ + 1) + (M₀ + M₁ - p) + p = 2 * M₁ + (M₀ + 1) := by
      have hsub : M₀ + M₁ - p + p = M₀ + M₁ := Nat.sub_add_cancel hsum_lo
      linarith
    have hpow_rel :
        (-1 : ZMod p) ^ (M₁ + 1) * (-1 : ZMod p) ^ (M₀ + M₁ - p) * (-1 : ZMod p) =
          (-1 : ZMod p) ^ (M₀ + 1) := by
      have heven : (-1 : ZMod p) ^ (2 * M₁) = 1 := by
        rw [pow_mul]
        norm_num
      have hp_odd : (-1 : ZMod p) ^ p = -1 := hp.neg_one_pow
      calc
        (-1 : ZMod p) ^ (M₁ + 1) * (-1 : ZMod p) ^ (M₀ + M₁ - p) * (-1 : ZMod p)
          = (-1 : ZMod p) ^ (M₁ + 1) * (-1 : ZMod p) ^ (M₀ + M₁ - p) * (-1 : ZMod p) ^ p := by
              rw [hp_odd]
        _ = (-1 : ZMod p) ^ ((M₁ + 1) + (M₀ + M₁ - p) + p) := by rw [← pow_add, ← pow_add]
        _ = (-1 : ZMod p) ^ (2 * M₁ + (M₀ + 1)) := by rw [hexp_eq]
        _ = (-1 : ZMod p) ^ (2 * M₁) * (-1 : ZMod p) ^ (M₀ + 1) := by rw [pow_add]
        _ = (-1 : ZMod p) ^ (M₀ + 1) := by rw [heven, one_mul]
    rw [hsign_diff]
    calc
      (-1 : ZMod p) ^ (M₁ + 1) *
          (fpGamma p ((M₀ + 1 : ℕ) : ℤ) * fpGamma p ((M₁ + 1 : ℕ) : ℤ) /
            fpGamma p ((M₀ + M₁ - p + 1 : ℕ) : ℤ)) *
          ((-1 : ZMod p) * (if j = 0 then -(M₀ : ZMod p)⁻¹ else (M₁ : ZMod p)⁻¹)) *
          (-1 : ZMod p) ^ (M₀ + M₁ - p)
        = ((-1 : ZMod p) ^ (M₁ + 1) * (-1 : ZMod p) ^ (M₀ + M₁ - p) * (-1 : ZMod p)) *
            (fpGamma p ((M₀ + 1 : ℕ) : ℤ) * fpGamma p ((M₁ + 1 : ℕ) : ℤ) /
              fpGamma p ((M₀ + M₁ - p + 1 : ℕ) : ℤ)) *
            (if j = 0 then -(M₀ : ZMod p)⁻¹ else (M₁ : ZMod p)⁻¹) := by ring
      _ = _ := by rw [hpow_rel]
  rw [hsecond, hswap]
  exact ⟨rfl, rfl⟩

/-- Counterexample showing that replacing $(-1)^{M_2 + 1}$ with $(-1)^{M_2}$ in the two-point
$\mathbb{F}_p$-hypergeometric formula gives the negative of $I^{[1]}(z_1, z_2)$ at
$n = 2, p = 7, q = 3, m = (2, 2)$ (where $M = (4, 4)$ has ample reduction). -/
theorem thm_beta_paper_sign_counterexample :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    let m : Fin 2 → ℕ := ![2, 2]
    HasAmpleReduction 7 3 m ∧
      hypergeomSol 7 3 m 1 ≠ fun j : Fin 2 ↦
        (MvPolynomial.C ((-1 : ZMod 7) ^ (exponentM 7 3 m 1) *
          (fpGamma 7 ((exponentM 7 3 m 0 + 1 : ℕ) : ℤ) *
            fpGamma 7 ((exponentM 7 3 m 1 + 1 : ℕ) : ℤ) /
            fpGamma 7 ((exponentM 7 3 m 0 + exponentM 7 3 m 1 - 7 + 1 : ℕ) : ℤ)) *
          (if j = 0 then (exponentM 7 3 m 0 : ZMod 7)⁻¹
           else -(exponentM 7 3 m 1 : ZMod 7)⁻¹)) :
            MvPolynomial (Fin 2) (ZMod 7)) *
          (MvPolynomial.X 1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 7)) ^
            (exponentM 7 3 m 0 + exponentM 7 3 m 1 - 7) := by
  dsimp only
  let hp_fact : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hp_odd : Odd 7 := by decide
  have hq_prime : Nat.Prime 3 := by decide
  have hqp : 3 < 7 := by decide
  have hm₀ : ∀ i : Fin 2, 0 < (![2, 2] : Fin 2 → ℕ) i := by intro i; fin_cases i <;> decide
  have hmq : ∀ i : Fin 2, (![2, 2] : Fin 2 → ℕ) i < 3 := by intro i; fin_cases i <;> decide
  have h43 : (4 : ZMod 7) = -((2 : ZMod 7) / (3 : ZMod 7)) := by
    rw [eq_neg_iff_add_eq_zero]
    apply mul_right_cancel₀ (by decide : (3 : ZMod 7) ≠ 0)
    rw [add_mul, zero_mul, div_mul_cancel₀ _ (by decide : (3 : ZMod 7) ≠ 0)]
    decide
  have hM0 : exponentM 7 3 (![2, 2]) 0 = 4 :=
    (exponentM_unique (![2, 2]) 0 (by decide) (by simpa using h43)).symm
  have hM1 : exponentM 7 3 (![2, 2]) 1 = 4 :=
    (exponentM_unique (![2, 2]) 1 (by decide) (by simpa using h43)).symm
  have hamp : HasAmpleReduction 7 3 (![2, 2]) := by
    change (∑ i : Fin 2, exponentM 7 3 (![2, 2]) i) / 7 = 2 - 1
    simp [Fin.sum_univ_two, hM0, hM1]
  refine ⟨hamp, ?_⟩
  have hrep := (thm_beta_repaired hp_odd hq_prime hqp hm₀ hmq hamp).1
  intro heq
  have h0 := congr_fun (hrep.symm.trans heq) 0
  have h0_eval := congr_arg (fun f : MvPolynomial (Fin 2) (ZMod 7) ↦
    MvPolynomial.eval (![0, 1] : Fin 2 → ZMod 7) f) h0
  simp only [hM0, hM1, ↓reduceIte, map_mul, MvPolynomial.eval_C, map_pow, map_sub,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, one_pow,
    mul_one] at h0_eval
  rw [fpGamma_nat_succ hp_odd (by decide : 4 < 7),
    fpGamma_nat_succ hp_odd (by decide : 4 + 4 - 7 < 7)] at h0_eval
  have hden : (-1 : ZMod 7) ^ (4 + 4 - 7 + 1) * ((4 + 4 - 7).factorial : ZMod 7) = 1 := by
    decide
  rw [hden, div_one] at h0_eval
  have h0_cancel :=
    mul_right_cancel₀ (inv_ne_zero (by decide : ((4 : ℕ) : ZMod 7) ≠ 0)) h0_eval
  revert h0_cancel
  decide

/-- The $\mathbb{F}_p$-beta integral evaluation: for $a, b < p$ with $p - 1 \le a + b$
(generalizing the positive-integer case $0 < a, b < p$),
$$\int_{[1]_p} x^a (1 - x)^b\,dx = -\,\frac{a!\,b!}{(a + b + 1 - p)!}$$
in $\mathbb{F}_p$. -/
theorem fpBetaIntegral {p : ℕ} [Fact p.Prime] {a b : ℕ}
    (hap : a < p) (hbp : b < p) (hab : p - 1 ≤ a + b) :
    fpIntegral p 1 ((Polynomial.X : Polynomial (ZMod p)) ^ a * (1 - Polynomial.X) ^ b) =
      -((a.factorial : ZMod p) * (b.factorial : ZMod p) /
        ((a + b + 1 - p).factorial : ZMod p)) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have hk_le : p - 1 - a ≤ b := by omega
  rw [fpIntegral_of_one_le le_rfl, one_mul]
  have hsub : (1 - Polynomial.X : Polynomial (ZMod p)) ^ b =
      Polynomial.C ((-1 : ZMod p) ^ b) * (Polynomial.X + Polynomial.C (-1 : ZMod p)) ^ b := by
    have h1 : (1 - Polynomial.X : Polynomial (ZMod p)) =
        Polynomial.C (-1 : ZMod p) * (Polynomial.X + Polynomial.C (-1 : ZMod p)) := by
      simp [sub_eq_add_neg]
    rw [h1, mul_pow, ← map_pow]
  rw [hsub, mul_left_comm, Polynomial.coeff_C_mul,
    coeff_X_pow_mul_X_add_C_pow (-1 : ZMod p) a b (p - 1) (by omega) (by omega)]
  have hnat_choose :=
    Nat.choose_mul_factorial_mul_factorial (n := b) (k := p - 1 - a) hk_le
  have hidx_eq : b - (p - 1 - a) = a + b + 1 - p := by omega
  rw [hidx_eq] at hnat_choose
  have hcast_choose :
      ((b.choose (p - 1 - a) : ℕ) : ZMod p) * ((p - 1 - a).factorial : ZMod p) *
          ((a + b + 1 - p).factorial : ZMod p) =
        (b.factorial : ZMod p) := by
    have hc := congr_arg (Nat.cast : ℕ → ZMod p) hnat_choose
    simpa [Nat.cast_mul] using hc
  have hcomp := factorial_mul_complement_factorial p (a := a) (by omega)
  have hp_neg : (-1 : ZMod p) ^ p = -1 := by
    rcases hp_prime.eq_two_or_odd' with rfl | hodd
    · rfl
    · exact hodd.neg_one_pow
  have hpow :
      (-1 : ZMod p) ^ b * (-1 : ZMod p) ^ (a + b - (p - 1)) * (-1 : ZMod p) ^ (a + 1) = -1 := by
    have heven : (-1 : ZMod p) ^ (2 * (a + 1) + 2 * b) = 1 := by
      rw [show 2 * (a + 1) + 2 * b = 2 * (a + 1 + b) by ring, pow_mul]
      norm_num
    have hexp : b + (a + b - (p - 1)) + (a + 1) + p = 2 * (a + 1) + 2 * b := by omega
    apply mul_right_cancel₀ (pow_ne_zero p (show (-1 : ZMod p) ≠ 0 by norm_num))
    calc
      (-1 : ZMod p) ^ b * (-1 : ZMod p) ^ (a + b - (p - 1)) * (-1 : ZMod p) ^ (a + 1) *
          (-1 : ZMod p) ^ p
        = (-1 : ZMod p) ^ (b + (a + b - (p - 1)) + (a + 1) + p) := by
            rw [← pow_add, ← pow_add, ← pow_add]
      _ = (-1 : ZMod p) ^ (2 * (a + 1) + 2 * b) := by rw [hexp]
      _ = 1 := heven
      _ = (-1 : ZMod p) * (-1 : ZMod p) ^ p := by
            rw [hp_neg]; norm_num
  have hpa_ne : ((p - 1 - a).factorial : ZMod p) ≠ 0 := factorial_ne_zero_of_lt (by omega)
  have habp_ne : ((a + b + 1 - p).factorial : ZMod p) ≠ 0 := factorial_ne_zero_of_lt (by omega)
  have ha1_sq : (-1 : ZMod p) ^ (a + 1) * (-1 : ZMod p) ^ (a + 1) = 1 := by
    rw [← pow_add, show a + 1 + (a + 1) = 2 * (a + 1) by ring, pow_mul]
    norm_num
  apply mul_right_cancel₀ habp_ne
  rw [neg_mul, div_mul_cancel₀ _ habp_ne]
  apply mul_right_cancel₀ hpa_ne
  calc
    (-1 : ZMod p) ^ b *
        (((b.choose (p - 1 - a) : ℕ) : ZMod p) * (-1 : ZMod p) ^ (a + b - (p - 1))) *
        ((a + b + 1 - p).factorial : ZMod p) * ((p - 1 - a).factorial : ZMod p)
      = (((b.choose (p - 1 - a) : ℕ) : ZMod p) * ((p - 1 - a).factorial : ZMod p) *
          ((a + b + 1 - p).factorial : ZMod p)) *
          ((-1 : ZMod p) ^ b * (-1 : ZMod p) ^ (a + b - (p - 1))) := by ring
    _ = (b.factorial : ZMod p) * ((-1 : ZMod p) ^ b * (-1 : ZMod p) ^ (a + b - (p - 1))) := by
          rw [hcast_choose]
    _ = (b.factorial : ZMod p) * ((-1 : ZMod p) ^ b * (-1 : ZMod p) ^ (a + b - (p - 1))) *
          ((-1 : ZMod p) ^ (a + 1) * (-1 : ZMod p) ^ (a + 1)) := by
          rw [ha1_sq, mul_one]
    _ = (b.factorial : ZMod p) *
          ((-1 : ZMod p) ^ b * (-1 : ZMod p) ^ (a + b - (p - 1)) * (-1 : ZMod p) ^ (a + 1)) *
          (-1 : ZMod p) ^ (a + 1) := by ring
    _ = (b.factorial : ZMod p) * (-1 : ZMod p) *
          ((a.factorial : ZMod p) * ((p - 1 - a).factorial : ZMod p)) := by
          rw [hpow, hcomp]
    _ = -((a.factorial : ZMod p) * (b.factorial : ZMod p)) *
          ((p - 1 - a).factorial : ZMod p) := by ring

end Papers.arxiv_2010_11275
end
