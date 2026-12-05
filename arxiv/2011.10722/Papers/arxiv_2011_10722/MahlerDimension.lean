module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Coons and James Evans, "A sequential
   view of self--similar measures, or, What the ghosts of Mahler and Cantor can teach us about
   dimension", arXiv:2011.10722 (v1), https://arxiv.org/abs/2011.10722v1. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Transcendental.MahlerFunction.Basic
public import PaperLib.NumberTheory.Transcendental.MahlerFunction.Product
public import PaperLib.NumberTheory.Transcendental.MahlerFunction.RadialAsymptotics
public import Papers.arxiv_2011_10722.AutomaticSeq
public import Papers.arxiv_2011_10722.DigitIFS

/-!
# Mahler Eigenvalues, Generating Series, and Hausdorff Dimension (`arXiv:2011.10722v1`)

This module formalizes Section 2 and Theorem 1.1 of Michael Coons and James
Evans, *"A sequential view of self--similar measures, or, What the ghosts of Mahler and Cantor can
teach us about dimension"* (`arXiv:2011.10722v1`,
`CoonsEvansIFSghostarXiv.tex`), connecting the generating function
$M_f(z) = \sum_{n \ge 0} f(n) z^n$ of the missing-digit $q$-automatic sequence $f$ to the
Hausdorff dimension $\dim_{\mathrm{H}}(F)$ of the missing-digit attractor $F \subseteq [0, 1]$.

All declarations live in `namespace Papers.arxiv_2011_10722` and are proved under standard Lean
axioms:

1. **Generating power series and infinite product factorization**: definition of
   `digitGenSeries q A` ($M_f(z) = \sum_{n \ge 0} f(n) z^n \in \mathbb{Z}[\![X]\!]$) and the formal
   product identity $M_f(X) = \prod_{j \ge 0} p_f(X^{q^j})$ (`digitGenSeries_eq_mahlerProd`).
2. **Degree-one $q$-Mahler equation, Mahler degree, and Mahler eigenvalue**: the functional
   equation $M_f(X) - p_f(X) M_f(X^q) = 0$ (`digitGenSeries_eq_mul_mahlerShift`), exact Mahler
   degree `1` (`mahlerDegree_digitGenSeries`), characteristic polynomial $\chi_{M_f}(\lambda) =
   \lambda - |A|$, and canonical Mahler eigenvalue $\lambda_f = p_f(1) = |A|$
   (`mahlerEigenvalue_digitGenSeries`).
3. **Analytic unit-disc evaluation and radial $\Theta$-asymptotics as $z \to 1^-$**: absolute
   convergence and infinite-product evaluation on $(-1, 1)$ and $\{z \in \mathbb{C} : \|z\| < 1\}$,
   two-sided uniform radial bounds on $[0, 1)$, and $M_f(z) = \Theta((1 - z)^{-\log_q |A|})$ as
   $z \to 1^-$ (`isTheta_evalDigitGenSeries`).
4. **Main Theorem 1.1**: for every integer $q \ge 2$ and subset
   $A \subseteq \{0, \ldots, q - 1\}$ containing $0$,
   $\dim_{\mathrm{H}}(F) = \log_q(|A|) = \log_q(\lambda_f)$
   (`dimH_missingDigitSet_eq_logb_mahlerEigenvalue`).
5. **Middle-thirds Cantor specialization ($q = 3$, $A = \{0, 2\}$)**: infinite product
   $M_c(z) = \prod_{j \ge 0} (1 + z^{2 \cdot 3^j})$, functional equation
   $M_c(z) - (1 + z^2) M_c(z^3) = 0$, Mahler eigenvalue $\lambda_c = 2$, radial asymptotics
   $M_c(z) = \Theta((1 - z)^{-\log_3 2})$, and
   $\dim_{\mathrm{H}}(C) = \log_3(2) = \log_3(\lambda_c)$.

## Main declarations

- `digitGenSeries`, `coeff_digitGenSeries`, `digitGenSeries_ne_zero`,
  `digitGenSeries_eq_mahlerProd`: formal generating series $M_f$ and Mahler infinite product.
- `digitGenSeries_eq_mul_mahlerShift`, `isMahlerEq_one_digitGenSeries`,
  `isMahlerOfDeg_one_digitGenSeries`, `mahlerDegree_digitGenSeries`,
  `mahlerCharPoly_digitGenSeries`, `mahlerEigenvalue_digitGenSeries`: Mahler functional equation,
  Mahler degree `1`, characteristic polynomial, and Mahler eigenvalue $\lambda_f = |A|$.
- `evalDigitGenSeries`, `evalDigitGenSeriesComplex`, `evalDigitGenSeries_eq_evalMahlerProd`,
  `evalDigitGenSeriesComplex_eq_evalMahlerProdComplex`, `evalDigitGenSeries_eq_tprod`,
  `evalDigitGenSeriesComplex_eq_tprod`, `exists_radial_bounds_evalDigitGenSeries`,
  `isTheta_evalDigitGenSeries`, `not_isTheta_mahlerRootCounterexample`: analytic evaluation,
  radial $\Theta$-asymptotics as $z \to 1^-$, and positivity sharpness counterexample.
- `dimH_missingDigitSet_eq_logb_card`, `logb_card_eq_logb_mahlerEigenvalue`,
  `dimH_missingDigitSet_eq_logb_mahlerEigenvalue`,
  `dimH_missingDigitSet_eq_logb_mahlerEigenvalue'`,
  `exists_automatic_binary_seq_dimH_eq_logb_mahlerEigenvalue`: Theorem 1.1.
- `cantorGenSeries`, `cantorGenSeries_eq_mahlerProd`, `cantorGenSeries_eq_mul_mahlerShift`,
  `cantorGenSeries_sub_mul_mahlerShift_eq_zero`, `evalCantorGenSeries_eq_tprod`,
  `mahlerDegree_cantorGenSeries`, `mahlerEigenvalue_cantorGenSeries`,
  `isTheta_evalCantorGenSeries`, `dimH_cantorSet_eq_logb_mahlerEigenvalue`: Cantor specialization.

## Source correspondence

- Section 1 (`CoonsEvansIFSghostarXiv.tex`, lines 153–158):
  `cantorGenSeries`, `cantorGenSeries_eq_mahlerProd`, `cantorGenSeries_eq_mul_mahlerShift`,
  `cantorGenSeries_sub_mul_mahlerShift_eq_zero`, `evalCantorGenSeries_eq_tprod`,
  `mahlerEigenvalue_cantorGenSeries`, `isTheta_evalCantorGenSeries`,
  `dimH_cantorSet_eq_logb_mahlerEigenvalue`, `dimH_missingDigitSet_eq_logb_mahlerEigenvalue`,
  `exists_automatic_binary_seq_dimH_eq_logb_mahlerEigenvalue`.
- Section 2 (`CoonsEvansIFSghostarXiv.tex`, lines 180–187,
  , ): `digitGenSeries`, `digitGenSeries_eq_mahlerProd`,
  `digitGenSeries_eq_mul_mahlerShift`, `mahlerDegree_digitGenSeries`,
  `mahlerCharPoly_digitGenSeries`, `mahlerEigenvalue_digitGenSeries`,
  `exists_radial_bounds_evalDigitGenSeries`, `isTheta_evalDigitGenSeries`,
  `not_isTheta_mahlerRootCounterexample`.

## Formalization Notes

- In Section 2 (`CoonsEvansIFSghostarXiv.tex`, `arXiv:2011.10722v1`,
  lines 184–185, Eq. `\eqref{fos}`), the general degree-one product asymptotic
  $M(z) \asymp (1 - z)^{-\log_q p(1)}$ as $z \to 1^-$ is stated assuming only
  $p(z) \in \mathbb{Z}[z]$ with $p(0) = 1$ and $p(1) \ne 0$. Without requiring $p$ to be strictly
  positive (equivalently, zero-free) on $[0, 1]$, a root inside $(0, 1)$ produces infinitely many
  zeros $z_k \to 1^-$ of $M(z)$ (`not_isTheta_mahlerRootCounterexample` for $q = 2$,
  $p(z) = 1 - 5z + 6z^2$). For the paper's digit polynomials $p_f(z) = \sum_{a \in A} z^a$ with
  $0 \in A$, $p_f(x) \ge 1 > 0$ holds on $[0, 1]$ (`pos_eval_map_digitPoly`), so Eq. `\eqref{fos}`
  holds unconditionally for $M_f(z)$ (`isTheta_evalDigitGenSeries`). See
  `README.md#formalization-notes`.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Topology
open scoped ENNReal NNReal Polynomial PowerSeries

namespace Papers.arxiv_2011_10722

/-! ### 1. Formal Generating Series $M_f$ and Infinite Product Factorization -/

section GeneratingSeries

/-- The formal power series generating function
$M_f(X) = \sum_{n \ge 0} f(n) X^n \in \mathbb{Z}[\![X]\!]$ of the missing-digit sequence
`digitSeq q A`. -/
noncomputable def digitGenSeries (q : ℕ) (A : Finset ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (digitSeq q A n : ℤ)

/-- Definitional unfolding of `digitGenSeries`. -/
theorem digitGenSeries_def (q : ℕ) (A : Finset ℕ) :
    digitGenSeries q A = PowerSeries.mk fun n ↦ (digitSeq q A n : ℤ) :=
  rfl

/-- The $n$-th coefficient of `digitGenSeries q A` is `(digitSeq q A n : ℤ)`. -/
@[simp, grind =]
theorem coeff_digitGenSeries (q : ℕ) (A : Finset ℕ) (n : ℕ) :
    (digitGenSeries q A).coeff n = (digitSeq q A n : ℤ) := by
  simp [digitGenSeries_def]

/-- For every nonzero base `q ≠ 0`, `digitGenSeries q A` has constant coefficient `1` and is
therefore nonzero in `ℤ⟦X⟧`. -/
theorem digitGenSeries_ne_zero {q : ℕ} (hq : q ≠ 0) (A : Finset ℕ) :
    digitGenSeries q A ≠ 0 := by
  intro h0
  have hc : (digitGenSeries q A).coeff 0 = 0 := by rw [h0, map_zero]
  rw [coeff_digitGenSeries, digitSeq_zero_of_ne_zero hq] at hc
  norm_num at hc

/-- **Infinite product representation of $M_f(X)$** (Section 2, line 180): for $q \ge 2$,
$A \subseteq \{0, \ldots, q - 1\}$, and $0 \in A$,
$$M_f(X) = \prod_{j \ge 0} p_f(X^{q^j})$$
in $\mathbb{Z}[\![X]\!]$. -/
theorem digitGenSeries_eq_mahlerProd {q : ℕ} [NeZero q] {A : Finset ℕ} (hq : 2 ≤ q)
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    digitGenSeries q A = PowerSeries.mahlerProd q (digitPoly A) := by
  ext n
  have hn_lt : n < q ^ (n + 1) := by
    calc n < n + 1 := Nat.lt_succ_self n
      _ < 2 ^ (n + 1) := (n + 1).lt_two_pow_self
      _ ≤ q ^ (n + 1) := Nat.pow_le_pow_left hq (n + 1)
  rw [coeff_digitGenSeries,
    PowerSeries.coeff_mahlerProd_eq_coeff_prod hq (eval_zero_digitPoly h0) (n + 1) hn_lt,
    ← sum_range_pow_digitSeq_poly hq hA h0 (n + 1), Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single n]
  · simp
  · intro j _ hjn
    simp [Polynomial.coeff_X_pow, Ne.symm hjn]
  · intro hn_not
    exact absurd (Finset.mem_range.mpr hn_lt) hn_not

end GeneratingSeries

/-! ### 2. Degree-One $q$-Mahler Functional Equation and Eigenvalue $\lambda_f = |A|$ -/

section MahlerEigenvalue

/-- **Degree-one $q$-Mahler functional equation for $M_f$** (, $d = 1$):
$M_f(X) = p_f(X) M_f(X^q)$ in $\mathbb{Z}[\![X]\!]$. -/
theorem digitGenSeries_eq_mul_mahlerShift {q : ℕ} [NeZero q] {A : Finset ℕ} (hq : 2 ≤ q)
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    digitGenSeries q A =
      (digitPoly A : ℤ⟦X⟧) * PowerSeries.mahlerShift q 1 (digitGenSeries q A) := by
  rw [digitGenSeries_eq_mahlerProd hq hA h0]
  exact PowerSeries.mahlerProd_eq_mul_mahlerShift hq (eval_zero_digitPoly h0)

/-- `digitGenSeries q A` satisfies the degree-one $q$-Mahler functional equation with coefficient
pair `(1, -digitPoly A)` (`M_f(X) - p_f(X) M_f(X^q) = 0`). -/
theorem isMahlerEq_one_digitGenSeries {q : ℕ} [NeZero q] {A : Finset ℕ} (hq : 2 ≤ q)
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    PowerSeries.IsMahlerEq q 1 ![1, -digitPoly A] (digitGenSeries q A) := by
  have hP_ne : digitPoly A ≠ 0 := by
    intro h0P
    have hev := congrArg (fun P : ℤ[X] ↦ P.eval 0) h0P
    rw [eval_zero_digitPoly h0, Polynomial.eval_zero] at hev
    exact one_ne_zero hev
  rw [PowerSeries.isMahlerEq_one_iff]
  refine ⟨one_ne_zero, neg_ne_zero.mpr hP_ne, ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.coe_one, one_mul,
    Polynomial.coe_neg, neg_mul, ← sub_eq_add_neg, sub_eq_zero]
  exact digitGenSeries_eq_mul_mahlerShift hq hA h0

/-- `digitGenSeries q A` is $q$-Mahler of degree `1`. -/
theorem isMahlerOfDeg_one_digitGenSeries {q : ℕ} [NeZero q] {A : Finset ℕ} (hq : 2 ≤ q)
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    PowerSeries.IsMahlerOfDeg q 1 (digitGenSeries q A) :=
  ⟨le_rfl, ![1, -digitPoly A], isMahlerEq_one_digitGenSeries hq hA h0⟩

/-- The minimal Mahler degree of `digitGenSeries q A` is `1`. -/
theorem mahlerDegree_digitGenSeries {q : ℕ} [NeZero q] {A : Finset ℕ} (hq : 2 ≤ q)
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    PowerSeries.mahlerDegree q (digitGenSeries q A) = 1 :=
  PowerSeries.mahlerDegree_eq_one_of_isMahlerOfDeg_one (isMahlerOfDeg_one_digitGenSeries hq hA h0)

/-- The Mahler characteristic polynomial of the degree-one equation `(1, -p_f)` for $M_f$ is
$\chi_{M_f}(T) = T - |A| \in \mathbb{Z}[T]$. -/
theorem mahlerCharPoly_digitGenSeries (A : Finset ℕ) :
    PowerSeries.mahlerCharPoly ![1, -digitPoly A] =
      Polynomial.X - Polynomial.C (A.card : ℤ) := by
  rw [PowerSeries.mahlerCharPoly_one]
  simp [sub_eq_add_neg]

/-- **Mahler eigenvalue of $M_f$** (Section 2, line 186): for $q \ge 2$,
$A \subseteq \{0, \ldots, q - 1\}$, and $0 \in A$, the canonical degree-one Mahler eigenvalue of
$M_f$ equals $\lambda_f = p_f(1) = |A|$. -/
theorem mahlerEigenvalue_digitGenSeries {q : ℕ} [NeZero q] {A : Finset ℕ} (hq : 2 ≤ q)
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    PowerSeries.mahlerEigenvalue q (digitGenSeries q A) = (A.card : ℚ) := by
  rw [digitGenSeries_eq_mahlerProd hq hA h0,
    PowerSeries.mahlerEigenvalue_mahlerProd hq (eval_zero_digitPoly h0), eval_one_digitPoly]
  simp

end MahlerEigenvalue

/-! ### 3. Analytic Evaluation on the Unit Disc and Radial Asymptotics as $z \to 1^-$ -/

section RadialAsymptotics

/-- Analytic evaluation $M_f(z) = \sum_{n=0}^{\infty} f(n) z^n \in \mathbb{R}$ of the generating
series of `digitSeq q A` on $(-1, 1)$. -/
noncomputable def evalDigitGenSeries (q : ℕ) (A : Finset ℕ) (z : ℝ) : ℝ :=
  ∑' n : ℕ, (digitSeq q A n : ℝ) * z ^ n

/-- Analytic evaluation $M_f(z) = \sum_{n=0}^{\infty} f(n) z^n \in \mathbb{C}$ of the generating
series of `digitSeq q A` on the open complex unit disc $\{z \in \mathbb{C} : \|z\| < 1\}$. -/
noncomputable def evalDigitGenSeriesComplex (q : ℕ) (A : Finset ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (digitSeq q A n : ℂ) * z ^ n

/-- Real generating function evaluation agrees with
`PowerSeries.evalMahlerProd q ((digitPoly A).map (Int.castRingHom ℝ))` for $q \ge 2$,
$A \subseteq \{0, \ldots, q - 1\}$, and $0 \in A$. -/
theorem evalDigitGenSeries_eq_evalMahlerProd {q : ℕ} [NeZero q] {A : Finset ℕ} (hq : 2 ≤ q)
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (z : ℝ) :
    evalDigitGenSeries q A z =
      PowerSeries.evalMahlerProd q ((digitPoly A).map (Int.castRingHom ℝ)) z := by
  rw [evalDigitGenSeries, PowerSeries.evalMahlerProd_def]
  refine tsum_congr fun n ↦ ?_
  have hcoeff := congrArg (fun F : ℤ⟦X⟧ ↦ F.coeff n) (digitGenSeries_eq_mahlerProd hq hA h0)
  rw [coeff_digitGenSeries] at hcoeff
  rw [PowerSeries.coeff_mahlerProd_map (Int.castRingHom ℝ) hq (digitPoly A) n]
  have hcast :
      ((digitSeq q A n : ℤ) : ℝ) = ((PowerSeries.mahlerProd q (digitPoly A)).coeff n : ℝ) := by
    exact_mod_cast hcoeff
  simpa using congrArg (· * z ^ n) hcast

/-- Complex generating function evaluation agrees with
`PowerSeries.evalMahlerProdComplex q ((digitPoly A).map (Int.castRingHom ℂ))` for $q \ge 2$,
$A \subseteq \{0, \ldots, q - 1\}$, and $0 \in A$. -/
theorem evalDigitGenSeriesComplex_eq_evalMahlerProdComplex {q : ℕ} [NeZero q] {A : Finset ℕ}
    (hq : 2 ≤ q) (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (z : ℂ) :
    evalDigitGenSeriesComplex q A z =
      PowerSeries.evalMahlerProdComplex q ((digitPoly A).map (Int.castRingHom ℂ)) z := by
  rw [evalDigitGenSeriesComplex, PowerSeries.evalMahlerProdComplex_def]
  refine tsum_congr fun n ↦ ?_
  have hcoeff := congrArg (fun F : ℤ⟦X⟧ ↦ F.coeff n) (digitGenSeries_eq_mahlerProd hq hA h0)
  rw [coeff_digitGenSeries] at hcoeff
  rw [PowerSeries.coeff_mahlerProd_map (Int.castRingHom ℂ) hq (digitPoly A) n]
  have hcast :
      ((digitSeq q A n : ℤ) : ℂ) = ((PowerSeries.mahlerProd q (digitPoly A)).coeff n : ℂ) := by
    exact_mod_cast hcoeff
  simpa using congrArg (· * z ^ n) hcast

/-- Real infinite product identity $M_f(z) = \prod_{j=0}^{\infty} p_f(z^{q^j})$ for $|z| < 1$. -/
theorem evalDigitGenSeries_eq_tprod {q : ℕ} [NeZero q] {A : Finset ℕ} (hq : 2 ≤ q)
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) {z : ℝ} (hz : |z| < 1) :
    evalDigitGenSeries q A z =
      ∏' j : ℕ, ((digitPoly A).map (Int.castRingHom ℝ)).eval (z ^ (q ^ j)) := by
  have hP0 : ((digitPoly A).map (Int.castRingHom ℝ)).eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
      Polynomial.coeff_zero_eq_eval_zero, eval_zero_digitPoly h0, map_one]
  rw [evalDigitGenSeries_eq_evalMahlerProd hq hA h0 z,
    PowerSeries.evalMahlerProd_eq_tprod hq hP0 hz]

/-- Complex infinite product identity $M_f(z) = \prod_{j=0}^{\infty} p_f(z^{q^j})$ for
$\|z\| < 1$. -/
theorem evalDigitGenSeriesComplex_eq_tprod {q : ℕ} [NeZero q] {A : Finset ℕ} (hq : 2 ≤ q)
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) {z : ℂ} (hz : ‖z‖ < 1) :
    evalDigitGenSeriesComplex q A z =
      ∏' j : ℕ, ((digitPoly A).map (Int.castRingHom ℂ)).eval (z ^ (q ^ j)) := by
  have hP0 : ((digitPoly A).map (Int.castRingHom ℂ)).eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
      Polynomial.coeff_zero_eq_eval_zero, eval_zero_digitPoly h0, map_one]
  rw [evalDigitGenSeriesComplex_eq_evalMahlerProdComplex hq hA h0 z,
    PowerSeries.evalMahlerProdComplex_eq_tprod hq hP0 hz]

/-- **Uniform two-sided radial power-law bounds for $M_f(z)$ on $[0, 1)$**: there exist constants
$c_1, c_2 > 0$ such that
$$c_1 (1 - z)^{-\log_q |A|} \le M_f(z) \le c_2 (1 - z)^{-\log_q |A|}$$
for all $z \in [0, 1)$. -/
theorem exists_radial_bounds_evalDigitGenSeries {q : ℕ} {A : Finset ℕ} (hq : 2 ≤ q)
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ z ∈ Set.Ico (0 : ℝ) 1,
      c₁ / (1 - z) ^ Real.logb q A.card ≤ evalDigitGenSeries q A z ∧
        evalDigitGenSeries q A z ≤ c₂ / (1 - z) ^ Real.logb q A.card := by
  have _ : NeZero q := ⟨by omega⟩
  have hP0 : ((digitPoly A).map (Int.castRingHom ℝ)).eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
      Polynomial.coeff_zero_eq_eval_zero, eval_zero_digitPoly h0, map_one]
  have hraw := PowerSeries.exists_radial_bounds_evalMahlerProd hq hP0
    (fun x hx ↦ pos_eval_map_digitPoly h0 hx)
  simp only [eval_map_digitPoly, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hraw
  obtain ⟨c₁, hc₁, c₂, hc₂, hbounds⟩ := hraw
  refine ⟨c₁, hc₁, c₂, hc₂, fun z hz ↦ ?_⟩
  rw [evalDigitGenSeries_eq_evalMahlerProd hq hA h0 z]
  exact hbounds z hz

/-- **Radial $\Theta$-asymptotics of $M_f(z)$ as $z \to 1^-$**:
$$M_f(z) = \Theta\!\left((1 - z)^{-\log_q |A|}\right) \qquad (z \to 1^-).$$ -/
theorem isTheta_evalDigitGenSeries {q : ℕ} {A : Finset ℕ} (hq : 2 ≤ q)
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    evalDigitGenSeries q A =Θ[𝓝[<] (1 : ℝ)]
      (fun z : ℝ ↦ 1 / (1 - z) ^ Real.logb q A.card) := by
  have _ : NeZero q := ⟨by omega⟩
  have hP0 : ((digitPoly A).map (Int.castRingHom ℝ)).eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
      Polynomial.coeff_zero_eq_eval_zero, eval_zero_digitPoly h0, map_one]
  have hraw := PowerSeries.isTheta_evalMahlerProd hq hP0
    (fun x hx ↦ pos_eval_map_digitPoly h0 hx)
  simp only [eval_map_digitPoly, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hraw
  have hfun : evalDigitGenSeries q A =
      PowerSeries.evalMahlerProd q ((digitPoly A).map (Int.castRingHom ℝ)) :=
    funext (evalDigitGenSeries_eq_evalMahlerProd hq hA h0)
  rwa [hfun]

/-- **Sharpness counterexample for Eq. `\eqref{fos}` without positivity on $[0, 1]$** (Section 2,
lines 184–185): the integer polynomial $p(X) = 1 - 5X + 6X^2 \in \mathbb{Z}[X]$ satisfies
$p(0) = 1$ and $p(1) = 2 \ne 0$, yet $M(z) = \prod_{j \ge 0} p(z^{2^j})$ fails
$M(z) = \Theta((1 - z)^{-\log_2 p(1)})$ as $z \to 1^-$. -/
theorem not_isTheta_mahlerRootCounterexample :
    ∃ p : ℤ[X], p.eval 0 = 1 ∧ p.eval 1 ≠ 0 ∧
      ¬ (PowerSeries.evalMahlerProd 2 (p.map (Int.castRingHom ℝ)) =Θ[𝓝[<] (1 : ℝ)]
        (fun z : ℝ ↦ 1 / (1 - z) ^ Real.logb 2 (p.eval 1 : ℤ))) :=
  ⟨PowerSeries.mahlerRootCounterexamplePoly,
    PowerSeries.eval_zero_mahlerRootCounterexamplePoly,
    by rw [PowerSeries.eval_one_mahlerRootCounterexamplePoly]; decide,
    by
      simpa [PowerSeries.eval_one_mahlerRootCounterexamplePoly] using
        PowerSeries.not_isTheta_mahlerRootCounterexamplePoly⟩

end RadialAsymptotics

/-! ### 4. Main Theorem 1.1:
$\dim_{\mathrm{H}}(F) = \log_q(|A|) = \log_q(\lambda_f)$ -/

section MainTheorem1

/-- First equality of Theorem 1.1: $\dim_{\mathrm{H}}(F) = \log_q(|A|)$. -/
theorem dimH_missingDigitSet_eq_logb_card {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    dimH (missingDigitSet q A) = ENNReal.ofReal (Real.logb q A.card) :=
  dimH_missingDigitSet hq hA h0

/-- Second equality of Theorem 1.1: $\log_q(|A|) = \log_q(\lambda_f)$, where
$\lambda_f$ is the Mahler eigenvalue of $M_f(z)$. -/
theorem logb_card_eq_logb_mahlerEigenvalue {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    Real.logb q A.card =
      Real.logb q (@PowerSeries.mahlerEigenvalue q ⟨by omega⟩ (digitGenSeries q A) : ℝ) := by
  have _ : NeZero q := ⟨by omega⟩
  rw [mahlerEigenvalue_digitGenSeries hq hA h0]
  norm_cast

/-- **Theorem 1.1**: Let $q \ge 2$ be an integer,
$A \subseteq \{0, \ldots, q - 1\}$ containing $0$, and $F \subseteq [0, 1]$ the
missing-$q$-ary-digit set for $A$. For the naturally associated $q$-automatic binary sequence
$f = \mathrm{digitSeq}(q, A)$,
$$\dim_{\mathrm{H}}(F) = \log_q(|A|) = \log_q(\lambda_f),$$
where $\lambda_f$ is the Mahler eigenvalue of the generating function $M_f(z)$ of $f$. -/
theorem dimH_missingDigitSet_eq_logb_mahlerEigenvalue {q : ℕ} (hq : 2 ≤ q)
    {A : Finset ℕ} (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    dimH (missingDigitSet q A) = ENNReal.ofReal (Real.logb q A.card) ∧
      ENNReal.ofReal (Real.logb q A.card) =
        ENNReal.ofReal
          (Real.logb q (@PowerSeries.mahlerEigenvalue q ⟨by omega⟩ (digitGenSeries q A) : ℝ)) :=
  ⟨dimH_missingDigitSet_eq_logb_card hq hA h0,
    congrArg ENNReal.ofReal (logb_card_eq_logb_mahlerEigenvalue hq hA h0)⟩

/-- Direct equality $\dim_{\mathrm{H}}(F) = \log_q(\lambda_f)$ from Theorem 1.1. -/
theorem dimH_missingDigitSet_eq_logb_mahlerEigenvalue' {q : ℕ} (hq : 2 ≤ q)
    {A : Finset ℕ} (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    dimH (missingDigitSet q A) =
      ENNReal.ofReal
        (Real.logb q (@PowerSeries.mahlerEigenvalue q ⟨by omega⟩ (digitGenSeries q A) : ℝ)) :=
  (dimH_missingDigitSet_eq_logb_mahlerEigenvalue hq hA h0).1.trans
    (dimH_missingDigitSet_eq_logb_mahlerEigenvalue hq hA h0).2

/-- **Existential automatic-sequence formulation of Theorem 1.1**: for every
integer $q \ge 2$ and digit set $A \subseteq \{0, \ldots, q - 1\}$ containing $0$, there exists a
binary $q$-automatic sequence $f : \mathbb{N} \to \mathbb{N}$ (specifically
$f = \mathrm{digitSeq}(q, A)$) whose generating power series
$M_f(X) = \sum_{n \ge 0} f(n) X^n \in \mathbb{Z}[\![X]\!]$ is degree-one $q$-Mahler and satisfies
$\dim_{\mathrm{H}}(F) = \log_q(|A|) = \log_q(\lambda_f)$. -/
theorem exists_automatic_binary_seq_dimH_eq_logb_mahlerEigenvalue {q : ℕ} (hq : 2 ≤ q)
    {A : Finset ℕ} (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    ∃ f : ℕ → ℕ,
      (∀ n : ℕ, f n = 0 ∨ f n = 1) ∧
      @TauCeti.IsAutomatic q ⟨by omega⟩ ℕ f ∧
      @PowerSeries.IsMahlerOfDeg ℤ _ q 1 ⟨by omega⟩ (PowerSeries.mk fun n ↦ (f n : ℤ)) ∧
      dimH (missingDigitSet q A) = ENNReal.ofReal (Real.logb q A.card) ∧
      Real.logb q A.card =
        Real.logb q (@PowerSeries.mahlerEigenvalue q ⟨by omega⟩
          (PowerSeries.mk fun n ↦ (f n : ℤ)) : ℝ) :=
  ⟨digitSeq q A,
    digitSeq_eq_zero_or_one q A,
    isAutomatic_digitSeq hq A,
    @isMahlerOfDeg_one_digitGenSeries q ⟨by omega⟩ A hq hA h0,
    dimH_missingDigitSet_eq_logb_card hq hA h0,
    logb_card_eq_logb_mahlerEigenvalue hq hA h0⟩

end MainTheorem1

/-! ### 5. Middle-Thirds Cantor Generating Series Specialization ($q = 3$, $A = \{0, 2\}$) -/

section CantorMahlerSpecialization

/-- The generating power series $M_c(X) = \sum_{n \ge 0} c(n) X^n \in \mathbb{Z}[\![X]\!]$ of the
Cantor sequence. -/
noncomputable def cantorGenSeries : ℤ⟦X⟧ :=
  digitGenSeries 3 {0, 2}

/-- Definitional unfolding of `cantorGenSeries`. -/
theorem cantorGenSeries_def : cantorGenSeries = digitGenSeries 3 {0, 2} :=
  rfl

/-- Infinite product identity $M_c(X) = \prod_{j \ge 0} (1 + X^{2 \cdot 3^j})$ in
$\mathbb{Z}[\![X]\!]$. -/
theorem cantorGenSeries_eq_mahlerProd :
    cantorGenSeries = PowerSeries.mahlerProd 3 (1 + Polynomial.X ^ 2) := by
  have hA : ({0, 2} : Finset ℕ) ⊆ Finset.range 3 := by decide
  rw [cantorGenSeries_def, digitGenSeries_eq_mahlerProd (by decide) hA (by simp),
    ← cantorPoly_def, cantorPoly_eq]

/-- Multiplicative functional equation $M_c(X) = (1 + X^2) M_c(X^3)$ in $\mathbb{Z}[\![X]\!]$. -/
theorem cantorGenSeries_eq_mul_mahlerShift :
    cantorGenSeries =
      ((1 + Polynomial.X ^ 2 : ℤ[X]) : ℤ⟦X⟧) * PowerSeries.mahlerShift 3 1 cantorGenSeries := by
  have hA : ({0, 2} : Finset ℕ) ⊆ Finset.range 3 := by decide
  conv_lhs =>
    rw [cantorGenSeries_def, digitGenSeries_eq_mul_mahlerShift (by decide) hA (by simp),
      ← cantorPoly_def, cantorPoly_eq]
  rfl

/-- Additive Mahler functional equation $M_c(X) - (1 + X^2) M_c(X^3) = 0$ in $\mathbb{Z}[\![X]\!]$
(Introduction, line 153). -/
theorem cantorGenSeries_sub_mul_mahlerShift_eq_zero :
    cantorGenSeries -
      ((1 + Polynomial.X ^ 2 : ℤ[X]) : ℤ⟦X⟧) * PowerSeries.mahlerShift 3 1 cantorGenSeries = 0 :=
  sub_eq_zero.mpr cantorGenSeries_eq_mul_mahlerShift

/-- Analytic infinite product identity $M_c(z) = \prod_{j=0}^{\infty} (1 + z^{2 \cdot 3^j})$ on
$(-1, 1)$ (Introduction, line 153). -/
theorem evalCantorGenSeries_eq_tprod {z : ℝ} (hz : |z| < 1) :
    evalDigitGenSeries 3 {0, 2} z = ∏' j : ℕ, (1 + z ^ (2 * 3 ^ j)) := by
  have hA : ({0, 2} : Finset ℕ) ⊆ Finset.range 3 := by decide
  rw [evalDigitGenSeries_eq_tprod (by decide) hA (by simp) hz]
  congr 1
  ext j
  rw [← cantorPoly_def, cantorPoly_eq]
  simp [← pow_mul, mul_comm]

/-- The Cantor generating series $M_c$ has Mahler degree `1` in base `3`. -/
theorem mahlerDegree_cantorGenSeries : PowerSeries.mahlerDegree 3 cantorGenSeries = 1 := by
  have hA : ({0, 2} : Finset ℕ) ⊆ Finset.range 3 := by decide
  exact mahlerDegree_digitGenSeries (by decide) hA (by simp)

/-- The Mahler eigenvalue of the Cantor generating series $M_c$ is $\lambda_c = 2$. -/
theorem mahlerEigenvalue_cantorGenSeries :
    PowerSeries.mahlerEigenvalue 3 cantorGenSeries = 2 := by
  have hA : ({0, 2} : Finset ℕ) ⊆ Finset.range 3 := by decide
  have hcard : ({0, 2} : Finset ℕ).card = 2 := by decide
  rw [cantorGenSeries_def]
  simpa [hcard] using mahlerEigenvalue_digitGenSeries (by decide) hA (by simp)

/-- Radial $\Theta$-asymptotics $M_c(z) = \Theta((1 - z)^{-\log_3 2})$ as $z \to 1^-$. -/
theorem isTheta_evalCantorGenSeries :
    evalDigitGenSeries 3 {0, 2} =Θ[𝓝[<] (1 : ℝ)]
      (fun z : ℝ ↦ 1 / (1 - z) ^ Real.logb 3 2) := by
  have hA : ({0, 2} : Finset ℕ) ⊆ Finset.range 3 := by decide
  have hcard : ({0, 2} : Finset ℕ).card = 2 := by decide
  simpa [hcard] using isTheta_evalDigitGenSeries (by decide) hA (by simp)

/-- Specialization of Theorem 1.1 to the middle-thirds Cantor set $C$ and Cantor
sequence $c$: $\dim_{\mathrm{H}}(C) = \log_3(2) = \log_3(\lambda_c)$. -/
theorem dimH_cantorSet_eq_logb_mahlerEigenvalue :
    dimH cantorSet = ENNReal.ofReal (Real.logb 3 2) ∧
      ENNReal.ofReal (Real.logb 3 2) =
        ENNReal.ofReal (Real.logb 3 (PowerSeries.mahlerEigenvalue 3 cantorGenSeries : ℝ)) := by
  have hA : ({0, 2} : Finset ℕ) ⊆ Finset.range 3 := by decide
  have hcard : ({0, 2} : Finset ℕ).card = 2 := by decide
  have hmain := dimH_missingDigitSet_eq_logb_mahlerEigenvalue (by decide) hA (by simp)
  simpa [hcard, missingDigitSet_cantor, cantorGenSeries_def] using hmain

end CantorMahlerSpecialization

end Papers.arxiv_2011_10722
