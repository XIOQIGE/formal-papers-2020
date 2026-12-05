module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurentiu Leustean, Pedro Pinto,
   "Quantitative results on a Halpern-type proximal point algorithm", arXiv:2001.10040 (v4),
   https://arxiv.org/abs/2001.10040, DOI: https://doi.org/10.1007/s10589-021-00263-w. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2001_10040.MainResults

/-!
# Polynomial Quantitative Example for the Halpern-Type Proximal Point Algorithm

Formalization of Section 5 of Lauren\c{t}iu Leu\c{s}tean and Pedro Pinto, *Quantitative results on a
Halpern-type proximal point algorithm* (`arXiv:2001.10040v4`), together with a non-degenerate
intended-domain joint witness on `EuclideanSpace ℝ (Fin 2)`:

- **Example schedules**: $\alpha_n = (n + 2)^{-3/4}$ (`exAlpha`),
  $\beta_n = 1 + (-1)^n / (n + 1)$ (`exBeta`), and $e_n = 0$, verifying monotonicity and
  quantitative conditions `(C0_q)`–`(C6_q)` (`antitone_exAlpha`, `condC0q_exAlpha`,
  `condC1q_exAlpha`, `condC2q_exAlpha`, `condC3q_exAlpha`, `condC4q_exBeta`, `condC5q_exErr`,
  `condC6q_exErr`).
- **Explicit polynomial rates**: $\Theta_0$ (`exThetaZero`), $\overline{\Sigma}$ (`exSigma`),
  $\overline{\Sigma}^*$ (`exSigmaStar`), and $\overline{\Delta}_L$ (`exDeltaL`), proving
  `thetaCor1_ex_le_exThetaZero`, convergence of $\|x_n - z_n\| \to 0$ with rate `exThetaZero b`
  (`isRateOfConvergence_ex_hppaSeq_sub_zSeq`), asymptotic regularity with respect to $J_A$,
  $(J_{\beta_n A})$, and each $J_{\beta_i A}$ (`isRateOfAsymptoticRegularityWrt_ex_resolvent`,
  `isRateOfAsymptoticRegularitySeq_ex_resolvent`,
  `isRateOfAsymptoticRegularityWrt_ex_resolvent_at`, `example_rate_asympt_reg`), and uniform
  polynomial $L$-metastability (`isRateOfLMetastability_ex_hppaSeq`).
- **Intended-domain joint witness**: `intended_domain_joint_witness_euclidean2` on
  `EuclideanSpace ℝ (Fin 2)` with `MonotoneOperator.ofFun id`, `u ≠ 0`, `x₀ ≠ 0`, `u ≠ x₀`,
  explicit `(C2_q)` lower-bound schedules `δ₀` and `δStar₀`, and simultaneous verification of all
  quantitative main theorems, quasi-rate variants, zero-error corollaries, and Section 5 rates.

## Main declarations

- Schedules & conditions: `exAlpha`, `exBeta`, `exAlpha_pos`, `exAlpha_lt_one`, `exAlpha_mem_Ioc`,
  `exBeta_pos`, `abs_one_sub_exBeta_le_one`, `antitone_exAlpha`, `condC0q_exAlpha`,
  `condC1q_exAlpha`, `condC2q_exAlpha`, `condC3q_exAlpha`, `condC4q_exBeta`, `condC5q_exErr`,
  `condC6q_exErr`
- Polynomial rates & propositions: `exThetaZero`, `exSigma`, `exSigmaStar`, `exSigmaStar_eq`,
  `exDeltaL`, `thetaCor1_ex_le_exThetaZero`, `isRateOfConvergence_ex_hppaSeq_sub_zSeq`,
  `isRateOfAsymptoticRegularityWrt_ex_resolvent`, `isRateOfAsymptoticRegularitySeq_ex_resolvent`,
  `isRateOfAsymptoticRegularityWrt_ex_resolvent_at`, `example_rate_asympt_reg`,
  `isRateOfLMetastability_ex_hppaSeq`
- Joint witness: `intended_domain_joint_witness_euclidean2`

## Source correspondence

- `main.tex` (`arXiv:2001.10040v4`), Section 5:
  - Parameter definitions and items (i)–(vii): `exAlpha`, `exBeta`, `antitone_exAlpha`,
    `condC0q_exAlpha`, `condC1q_exAlpha`, `condC2q_exAlpha`, `condC3q_exAlpha`, `condC4q_exBeta`,
    `condC5q_exErr`, `condC6q_exErr`.
  - Proposition 5.1: `exThetaZero`, `thetaCor1_ex_le_exThetaZero`,
    `isRateOfConvergence_ex_hppaSeq_sub_zSeq`.
  - Proposition 5.2: `exSigma`, `exSigmaStar`, `exSigmaStar_eq`,
    `isRateOfAsymptoticRegularityWrt_ex_resolvent`,
    `isRateOfAsymptoticRegularitySeq_ex_resolvent`,
    `isRateOfAsymptoticRegularityWrt_ex_resolvent_at`, `example_rate_asympt_reg`.
  - Proposition 5.3: `exDeltaL`, `isRateOfLMetastability_ex_hppaSeq`.

## Formalization notes

- In `main.tex` (`arXiv:2001.10040v4`), Section 5, line 1075, the intermediate display for
  $\Theta(k)$ omits the $+1$ from $\sigma_1(n) = (n + 1)^4$ and writes
  $\bigl(18^4 b^4 (k + 1)^4 + 1 + \lceil \ln(3(1 + 5b)(k + 1)) \rceil\bigr)^4 + 1$ in place of
  $\bigl(18^4 b^4 (k + 1)^4 + 2 + \lceil \ln(3(1 + 5b)(k + 1)) \rceil\bigr)^4 + 1$. Proposition 5.1
  ($\Theta(k) \le \Theta_0(k)$) holds verbatim with the corrected `+2` term.
-/

@[expose] public section

open Filter Finset Set

namespace Papers.arxiv_2001_10040

/-! ### Example Parameter Schedules and Quantitative Conditions (i)–(vii) -/

section Schedules

/-- Step-size schedule $\alpha_n = (n + 2)^{-3/4}$ for the polynomial example. -/
noncomputable def exAlpha (n : ℕ) : ℝ := ((n : ℝ) + 2) ^ (-(3 : ℝ) / 4)

/-- Definitional equality for `exAlpha`. -/
theorem exAlpha_def : exAlpha = fun n : ℕ ↦ ((n : ℝ) + 2) ^ (-(3 : ℝ) / 4) := rfl

/-- Pointwise evaluation formula for `exAlpha`. -/
@[simp, grind =]
theorem exAlpha_apply (n : ℕ) : exAlpha n = ((n : ℝ) + 2) ^ (-(3 : ℝ) / 4) := rfl

/-- Proximal-parameter schedule $\beta_n = 1 + (-1)^n / (n + 1)$ for the polynomial example. -/
noncomputable def exBeta (n : ℕ) : ℝ := 1 + (-1 : ℝ) ^ n / ((n : ℝ) + 1)

/-- Definitional equality for `exBeta`. -/
theorem exBeta_def : exBeta = fun n : ℕ ↦ 1 + (-1 : ℝ) ^ n / ((n : ℝ) + 1) := rfl

/-- Pointwise evaluation formula for `exBeta`. -/
@[simp, grind =]
theorem exBeta_apply (n : ℕ) : exBeta n = 1 + (-1 : ℝ) ^ n / ((n : ℝ) + 1) := rfl

/-- Every term of `exAlpha` is strictly positive. -/
theorem exAlpha_pos (n : ℕ) : 0 < exAlpha n := by
  rw [exAlpha_apply]
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Every term of `exAlpha` is strictly less than `1`. -/
theorem exAlpha_lt_one (n : ℕ) : exAlpha n < 1 := by
  rw [exAlpha_apply]
  exact Real.rpow_lt_one_of_one_lt_of_neg
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)

/-- Every term of `exAlpha` lies in `(0, 1]`. -/
theorem exAlpha_mem_Ioc (n : ℕ) : exAlpha n ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨exAlpha_pos n, (exAlpha_lt_one n).le⟩

/-- Every term of `exBeta` is strictly positive. -/
theorem exBeta_pos (n : ℕ) : 0 < exBeta n := by
  rw [exBeta_apply]
  cases n with
  | zero => norm_num
  | succ m =>
    have hdiv : |(-1 : ℝ) ^ (m + 1) / (((m + 1 : ℕ) : ℝ) + 1)| ≤ 1 / 2 := by
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1)]
      refine one_div_le_one_div_of_le (by norm_num) ?_
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) m]
    linarith [(abs_le.mp hdiv).1]

/-- For every `n : ℕ`, `|1 - exBeta n| ≤ 1`. -/
theorem abs_one_sub_exBeta_le_one (n : ℕ) : |1 - exBeta n| ≤ 1 := by
  rw [exBeta_apply, show 1 - (1 + (-1 : ℝ) ^ n / ((n : ℝ) + 1)) =
    -((-1 : ℝ) ^ n / ((n : ℝ) + 1)) by ring, abs_neg, abs_div, abs_pow, abs_neg, abs_one,
    one_pow, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)

private lemma rpow_three_fourths_pow_four {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((3 : ℝ) / 4)) ^ 4 = x ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- Monotonicity of `exAlpha`: $(\alpha_n)$ is nonincreasing. -/
theorem antitone_exAlpha : Antitone exAlpha := by
  intro m n hmn
  rw [exAlpha_apply, exAlpha_apply]
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hmn 2) (by norm_num)

/-- Quantitative condition `(C0_q)` for `exAlpha` with rate `fun k ↦ (k + 1) ^ 2`. -/
theorem condC0q_exAlpha : CondC0q exAlpha (fun k ↦ (k + 1) ^ 2) := by
  rw [condC0q_iff]
  intro k n hn
  rw [abs_of_pos (exAlpha_pos n), exAlpha_apply, show (-(3 : ℝ) / 4) = -((3 : ℝ) / 4) by norm_num,
    Real.rpow_neg (by positivity), ← one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
  have hpow4 : ((k + 1) ^ 2) ^ 3 ≤ (n + 2) ^ 3 :=
    Nat.pow_le_pow_left (hn.trans (Nat.le_add_right n 2)) 3
  have hpow_nat : (k + 1) ^ 4 ≤ (n + 2) ^ 3 := by
    calc (k + 1) ^ 4 ≤ (k + 1) ^ 6 := Nat.pow_le_pow_right hk1 (by decide)
      _ = ((k + 1) ^ 2) ^ 3 := by ring
      _ ≤ (n + 2) ^ 3 := hpow4
  have hpow_real : ((k : ℝ) + 1) ^ 4 ≤ (((n : ℝ) + 2) ^ ((3 : ℝ) / 4)) ^ 4 := by
    rw [rpow_three_fourths_pow_four (by positivity)]
    exact_mod_cast hpow_nat
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow_real

/-- Quantitative condition `(C1_q)` for `exAlpha` with rate `fun k ↦ (k + 1) ^ 4`. -/
theorem condC1q_exAlpha : CondC1q exAlpha (fun k ↦ (k + 1) ^ 4) := by
  rw [condC1q_iff]
  intro k
  cases k with
  | zero =>
    rw [Nat.cast_zero]
    exact Finset.sum_nonneg fun i _ ↦ (exAlpha_pos i).le
  | succ t =>
    set N : ℕ := (t + 2) ^ 4
    have hterm : ∀ i ∈ Finset.range (N + 1), exAlpha N ≤ exAlpha i := fun i hi ↦
      antitone_exAlpha (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have hsum_ge : ((N : ℝ) + 1) * exAlpha N ≤ ∑ i ∈ Finset.range (N + 1), exAlpha i := by
      calc ((N : ℝ) + 1) * exAlpha N
          = ∑ _i ∈ Finset.range (N + 1), exAlpha N := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
        _ ≤ ∑ i ∈ Finset.range (N + 1), exAlpha i := Finset.sum_le_sum hterm
    refine le_trans ?_ hsum_ge
    rw [exAlpha_apply, show (-(3 : ℝ) / 4) = -((3 : ℝ) / 4) by norm_num,
      Real.rpow_neg (by positivity), ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
    have hpoly : (t + 1) ^ 4 * ((t + 2) ^ 4 + 2) ^ 3 ≤ ((t + 2) ^ 4 + 1) ^ 4 := by
      have hid : ((t + 2) ^ 4 + 1) ^ 4 = (t + 1) ^ 4 * ((t + 2) ^ 4 + 2) ^ 3 +
          (4 * t ^ 15 + 114 * t ^ 14 + 1516 * t ^ 13 + 12477 * t ^ 12 + 71088 * t ^ 11 +
            297140 * t ^ 10 + 941960 * t ^ 9 + 2308164 * t ^ 8 + 4412400 * t ^ 7 +
            6588056 * t ^ 6 + 7629456 * t ^ 5 + 6738928 * t ^ 4 + 4400928 * t ^ 3 +
            2009232 * t ^ 2 + 574432 * t + 77689) := by
        ring
      omega
    have hpow_real : (((t + 1 : ℕ) : ℝ) * (((N : ℝ) + 2) ^ ((3 : ℝ) / 4))) ^ 4 ≤
        ((N : ℝ) + 1) ^ 4 := by
      rw [mul_pow, rpow_three_fourths_pow_four (by positivity)]
      dsimp only [N]
      exact_mod_cast hpoly
    simpa [Nat.cast_add, Nat.cast_one] using
      le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow_real

private lemma prod_one_sub_exAlpha_pos (m : ℕ) :
    0 < ∏ j ∈ Finset.range m, (1 - exAlpha j) :=
  Finset.prod_pos fun j _ ↦ sub_pos.mpr (exAlpha_lt_one j)

private lemma one_sub_exAlpha_zero_lt_half : 1 - exAlpha 0 < 1 / 2 := by
  have hpow : ((2 : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 < (2 : ℝ) ^ 4 := by
    rw [rpow_three_fourths_pow_four (by norm_num)]
    norm_num
  have hlt2 : (2 : ℝ) ^ ((3 : ℝ) / 4) < 2 := by
    by_contra! hge
    exact not_lt_of_ge (pow_le_pow_left₀ (by norm_num) hge 4) hpow
  have hgt_half : (1 / 2 : ℝ) < exAlpha 0 := by
    rw [exAlpha_apply, Nat.cast_zero, zero_add,
      show (-(3 : ℝ) / 4) = -((3 : ℝ) / 4) by norm_num, Real.rpow_neg (by norm_num), ← one_div]
    exact one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos (by norm_num) _) hlt2
  linarith

private lemma one_sub_exAlpha_succ_le (m : ℕ) :
    1 - exAlpha (m + 2) ≤ ((m : ℝ) + 2) / ((m : ℝ) + 3) := by
  have hpoly : (m + 4) ^ 3 ≤ (m + 3) ^ 4 := by
    have hid : (m + 3) ^ 4 = (m + 4) ^ 3 + m ^ 4 + 11 * m ^ 3 + 42 * m ^ 2 + 60 * m + 17 := by
      ring
    omega
  have hpow : (((m : ℝ) + 4) ^ ((3 : ℝ) / 4)) ^ 4 ≤ ((m : ℝ) + 3) ^ 4 := by
    rw [rpow_three_fourths_pow_four (by positivity)]
    exact_mod_cast hpoly
  have hle : ((m : ℝ) + 4) ^ ((3 : ℝ) / 4) ≤ (m : ℝ) + 3 :=
    le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
  have hinv : 1 / ((m : ℝ) + 3) ≤ exAlpha (m + 2) := by
    rw [exAlpha_apply, show (-(3 : ℝ) / 4) = -((3 : ℝ) / 4) by norm_num,
      Real.rpow_neg (by positivity), ← one_div]
    have hcast : (((m + 2 : ℕ) : ℝ) + 2) = (m : ℝ) + 4 := by push_cast; ring
    rw [hcast]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _) hle
  have heq : 1 - 1 / ((m : ℝ) + 3) = ((m : ℝ) + 2) / ((m : ℝ) + 3) := by
    have hne : (m : ℝ) + 3 ≠ 0 := by positivity
    field_simp
    ring
  linarith

/-- Quantitative condition `(C2_q)` for `exAlpha` with rate `id`. -/
theorem condC2q_exAlpha : CondC2q exAlpha id := by
  rw [condC2q_iff]
  have hprod_le : ∀ n : ℕ,
      ∏ j ∈ Finset.range (n + 1), (1 - exAlpha j) ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
    cases n with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.prod_singleton, Nat.cast_zero, div_one]
      exact one_sub_exAlpha_zero_lt_half.le.trans (by norm_num)
    | succ m =>
      induction m with
      | zero =>
        rw [Finset.prod_range_succ, Finset.range_one, Finset.prod_singleton]
        have h1 : 1 - exAlpha 1 ≤ 1 := by linarith [exAlpha_pos 1]
        have h0 : 0 ≤ 1 - exAlpha 0 := sub_nonneg.mpr (exAlpha_lt_one 0).le
        calc (1 - exAlpha 0) * (1 - exAlpha 1)
            ≤ (1 - exAlpha 0) * 1 := mul_le_mul_of_nonneg_left h1 h0
          _ ≤ 1 / 2 := by linarith [one_sub_exAlpha_zero_lt_half]
          _ = 1 / (((0 + 1 : ℕ) : ℝ) + 1) := by norm_num
      | succ m ih =>
        rw [Finset.prod_range_succ]
        have hstep := one_sub_exAlpha_succ_le m
        have h1a : 0 ≤ 1 - exAlpha (m + 2) := sub_nonneg.mpr (exAlpha_lt_one (m + 2)).le
        have hmul : (∏ j ∈ Finset.range (m + 1 + 1), (1 - exAlpha j)) * (1 - exAlpha (m + 2)) ≤
            (1 / (((m + 1 : ℕ) : ℝ) + 1)) * (((m : ℝ) + 2) / ((m : ℝ) + 3)) :=
          mul_le_mul ih hstep h1a (by positivity)
        refine hmul.trans_eq ?_
        have hne : (m : ℝ) + 2 ≠ 0 := by positivity
        push_cast
        field_simp
        ring
  intro k n hn
  rw [abs_of_pos (prod_one_sub_exAlpha_pos (n + 1))]
  exact (hprod_le n).trans (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hn 1))

/-- Quantitative condition `(C3_q)` for `exAlpha` with rate `fun k ↦ (k + 1) ^ 4 + 1`. -/
theorem condC3q_exAlpha : CondC3q exAlpha (fun k ↦ (k + 1) ^ 4 + 1) := by
  rw [condC3q_iff]
  intro k n hn
  set a : ℝ := (n : ℝ) + 2
  set b : ℝ := (n : ℝ) + 3
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  set A : ℝ := a ^ ((3 : ℝ) / 4)
  set B : ℝ := b ^ ((3 : ℝ) / 4)
  have hA : 0 < A := Real.rpow_pos_of_pos ha _
  have hB : 0 < B := Real.rpow_pos_of_pos hb _
  have hanti : exAlpha (n + 1) ≤ exAlpha n := antitone_exAlpha (Nat.le_succ n)
  have hdiff : |exAlpha (n + 1) - exAlpha n| / (exAlpha n) ^ 2 =
      A * (1 - (a / b) ^ ((3 : ℝ) / 4)) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hanti), neg_sub, exAlpha_apply, exAlpha_apply]
    have ha_eq : ((n : ℝ) + 2) ^ (-(3 : ℝ) / 4) = A⁻¹ := by
      dsimp only [A, a]
      rw [show (-(3 : ℝ) / 4) = -((3 : ℝ) / 4) by norm_num, Real.rpow_neg ha.le]
    have hb_eq : (((n + 1 : ℕ) : ℝ) + 2) ^ (-(3 : ℝ) / 4) = B⁻¹ := by
      dsimp only [B, b]
      push_cast
      rw [show (n : ℝ) + 1 + 2 = (n : ℝ) + 3 by ring,
        show (-(3 : ℝ) / 4) = -((3 : ℝ) / 4) by norm_num, Real.rpow_neg hb.le]
    have hdiv : (a / b) ^ ((3 : ℝ) / 4) = A / B := Real.div_rpow ha.le hb.le _
    rw [ha_eq, hb_eq, hdiv]
    field_simp
  have hx_mem : a / b ≤ 1 := div_le_one_of_le₀ (by dsimp [a, b]; linarith) hb.le
  have hrpow_ge : a / b ≤ (a / b) ^ ((3 : ℝ) / 4) := by
    have h := Real.rpow_le_rpow_of_exponent_ge (by positivity : 0 < a / b) hx_mem
      (by norm_num : ((3 : ℝ) / 4) ≤ 1)
    simpa only [Real.rpow_one] using h
  have h1sub : 1 - (a / b) ^ ((3 : ℝ) / 4) ≤ 1 / b := by
    have hsub : 1 - a / b = 1 / b := by dsimp [a, b]; field_simp; ring
    linarith
  have hle_Ab : A * (1 - (a / b) ^ ((3 : ℝ) / 4)) ≤ A / b := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left h1sub hA.le
  have hpow_nat : (n + 2) ^ 3 * (k + 1) ^ 4 ≤ (n + 3) ^ 4 := by
    have hk_le : (k + 1) ^ 4 ≤ n + 2 := by omega
    calc (n + 2) ^ 3 * (k + 1) ^ 4 ≤ (n + 2) ^ 3 * (n + 2) :=
          Nat.mul_le_mul_left _ hk_le
      _ = (n + 2) ^ 4 := by ring
      _ ≤ (n + 3) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ _) 4
  have hpow_real : (A * ((k : ℝ) + 1)) ^ 4 ≤ b ^ 4 := by
    rw [mul_pow]
    dsimp only [A]
    rw [rpow_three_fourths_pow_four ha.le]
    dsimp only [a, b]
    exact_mod_cast hpow_nat
  have hAk_le_b : A * ((k : ℝ) + 1) ≤ b :=
    le_of_pow_le_pow_left₀ (by norm_num) hb.le hpow_real
  have hAb_le : A / b ≤ 1 / ((k : ℝ) + 1) := by
    rw [div_le_div_iff₀ hb (by positivity), one_mul]
    exact hAk_le_b
  linarith

/-- Quantitative condition `(C4_q)` for `exBeta` with limit `1` and rate `id`. -/
theorem condC4q_exBeta : CondC4q exBeta 1 id := by
  rw [condC4q_iff]
  refine ⟨zero_lt_one, fun k n hn ↦ ?_⟩
  rw [exBeta_apply, show 1 + (-1 : ℝ) ^ n / ((n : ℝ) + 1) - 1 = (-1 : ℝ) ^ n / ((n : ℝ) + 1) by
    ring, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)

/-- Quantitative condition `(C5_q)` for the zero error sequence with rate `fun _ ↦ 0`. -/
theorem condC5q_exErr {H : Type*} [SeminormedAddGroup H] :
    CondC5q (fun _ : ℕ ↦ (0 : H)) (fun _ ↦ 0) := by
  rw [condC5q_iff]
  intro k n p _
  simp only [norm_zero, Finset.sum_const_zero, sub_self, abs_zero]
  positivity

/-- Quantitative condition `(C6_q)` for the zero error sequence and `exAlpha` with rate
`fun _ ↦ 0`. -/
theorem condC6q_exErr {H : Type*} [SeminormedAddGroup H] :
    CondC6q (fun _ : ℕ ↦ (0 : H)) exAlpha (fun _ ↦ 0) := by
  rw [condC6q_iff]
  intro k n _
  simp only [norm_zero, zero_div, abs_zero]
  positivity

end Schedules

/-! ### Explicit Polynomial Rates and Quantitative Example Propositions -/

section PolynomialRates

/-- Explicit polynomial rate $\Theta_0(b, k) = (18^4 b^4 (k + 1)^4 + 18 b (k + 1) + 1)^4 + 1$
for $\|x_n - z_n\| \to 0$. -/
def exThetaZero (b k : ℕ) : ℕ :=
  (18 ^ 4 * b ^ 4 * (k + 1) ^ 4 + 18 * b * (k + 1) + 1) ^ 4 + 1

/-- Definitional equality for `exThetaZero`. -/
theorem exThetaZero_def (b : ℕ) :
    exThetaZero b = fun k ↦ (18 ^ 4 * b ^ 4 * (k + 1) ^ 4 + 18 * b * (k + 1) + 1) ^ 4 + 1 := rfl

/-- Pointwise evaluation formula for `exThetaZero`. -/
@[simp, grind =]
theorem exThetaZero_apply (b k : ℕ) :
    exThetaZero b k = (18 ^ 4 * b ^ 4 * (k + 1) ^ 4 + 18 * b * (k + 1) + 1) ^ 4 + 1 := rfl

/-- Explicit polynomial rate of asymptotic regularity
$\overline{\Sigma}(b, k) = ((72 b)^4 (k + 1)^4 + 72 b (k + 1) + 1)^4 + 1$ wrt $J_A$. -/
def exSigma (b k : ℕ) : ℕ :=
  ((72 * b) ^ 4 * (k + 1) ^ 4 + 72 * b * (k + 1) + 1) ^ 4 + 1

/-- Definitional equality for `exSigma`. -/
theorem exSigma_def (b : ℕ) :
    exSigma b = fun k ↦ ((72 * b) ^ 4 * (k + 1) ^ 4 + 72 * b * (k + 1) + 1) ^ 4 + 1 := rfl

/-- Pointwise evaluation formula for `exSigma`. -/
@[simp, grind =]
theorem exSigma_apply (b k : ℕ) :
    exSigma b k = ((72 * b) ^ 4 * (k + 1) ^ 4 + 72 * b * (k + 1) + 1) ^ 4 + 1 := rfl

/-- Explicit polynomial rate of asymptotic regularity
$\overline{\Sigma}^*(b, k) = \overline{\Sigma}(b, 2 k + 1)$ wrt $(J_{\beta_n A})$ and each
$J_{\beta_i A}$. -/
def exSigmaStar (b k : ℕ) : ℕ := exSigma b (2 * k + 1)

/-- Definitional equality for `exSigmaStar`. -/
theorem exSigmaStar_def (b : ℕ) :
    exSigmaStar b = fun k ↦ exSigma b (2 * k + 1) := rfl

/-- Pointwise evaluation formula for `exSigmaStar`. -/
@[simp, grind =]
theorem exSigmaStar_apply (b k : ℕ) :
    exSigmaStar b k = exSigma b (2 * k + 1) := rfl

/-- Expanded polynomial formula for `exSigmaStar`. -/
theorem exSigmaStar_eq (b k : ℕ) :
    exSigmaStar b k = (16 * (72 * b) ^ 4 * (k + 1) ^ 4 + 2 * (72 * b) * (k + 1) + 1) ^ 4 + 1 := by
  rw [exSigmaStar_apply, exSigma_apply]
  ring

/-- Explicit polynomial rate of $L$-metastability
$\overline{\Delta}_L(b, L, k) = (54^4 b^4 (k + 1)^4 + 54 b (k + 1) + 1)^4 + 81 b^2 (k + 1)^2 L + 1$.
-/
def exDeltaL (b L k : ℕ) : ℕ :=
  (54 ^ 4 * b ^ 4 * (k + 1) ^ 4 + 54 * b * (k + 1) + 1) ^ 4 + 81 * b ^ 2 * (k + 1) ^ 2 * L + 1

/-- Definitional equality for `exDeltaL`. -/
theorem exDeltaL_def (b L : ℕ) :
    exDeltaL b L = fun k ↦
      (54 ^ 4 * b ^ 4 * (k + 1) ^ 4 + 54 * b * (k + 1) + 1) ^ 4 +
        81 * b ^ 2 * (k + 1) ^ 2 * L + 1 := rfl

/-- Pointwise evaluation formula for `exDeltaL`. -/
@[simp, grind =]
theorem exDeltaL_apply (b L k : ℕ) :
    exDeltaL b L k =
      (54 ^ 4 * b ^ 4 * (k + 1) ^ 4 + 54 * b * (k + 1) + 1) ^ 4 +
        81 * b ^ 2 * (k + 1) ^ 2 * L + 1 := rfl

private lemma psiV1_ex_eq {b : ℕ} (hb : 1 ≤ b) (n : ℕ) :
    psiV1 b 0 (fun m ↦ (m + 1) ^ 4 + 1) id n = (6 * b * (n + 1)) ^ 4 + 1 := by
  rw [psiV1_apply]
  have hpos : 1 ≤ 6 * b * (n + 1) := by nlinarith
  have hcast : 6 * b * (n + 1) - 1 + 1 = 6 * b * (n + 1) := Nat.sub_add_cancel hpos
  dsimp only [id]
  rw [hcast]
  have h1 : 6 * b * (0 + 1) * (n + 1) - 1 ≤ (6 * b * (n + 1)) ^ 4 + 1 := by
    have hle1 : 6 * b * (0 + 1) * (n + 1) - 1 ≤ 6 * b * (n + 1) := by
      rw [zero_add, mul_one]
      exact Nat.sub_le _ 1
    have hle2 : 6 * b * (n + 1) ≤ (6 * b * (n + 1)) ^ 4 :=
      Nat.le_self_pow (by decide) (6 * b * (n + 1))
    exact hle1.trans (hle2.trans (Nat.le_add_right _ 1))
  exact max_eq_right h1

private lemma deltaCor1_ex_eq {b : ℕ} (hb : 1 ≤ b) (k : ℕ) :
    deltaCor1 b 0 (fun m ↦ (m + 1) ^ 4 + 1) id k = 18 ^ 4 * b ^ 4 * (k + 1) ^ 4 + 1 := by
  rw [deltaCor1_apply, psiV1_ex_eq hb (3 * k + 2)]
  have h1 : 1 ≤ (6 * b * (3 * k + 2 + 1)) ^ 4 + 1 := Nat.le_add_left 1 _
  rw [max_eq_left h1]
  ring

/-- Key polynomial upper bound showing `thetaCor1` on the example schedules is dominated by
`exThetaZero`. -/
theorem thetaCor1_ex_le_exThetaZero {b : ℕ} (hb : 1 ≤ b) (k : ℕ) :
    thetaCor1 b 0 (fun n ↦ (n + 1) ^ 4) (fun n ↦ (n + 1) ^ 4 + 1) id k ≤ exThetaZero b k := by
  rw [thetaCor1_apply, thetaV1_apply, xuSigma_apply, ← deltaV1_apply, ← deltaCor1_eq_deltaV1,
    deltaCor1_ex_eq hb k, exThetaZero_apply]
  have harg_pos : (0 : ℝ) < 3 * ((1 : ℝ) + 5 * (b : ℝ)) * ((k : ℝ) + 1) := by positivity
  have harg_le : 3 * ((1 : ℝ) + 5 * (b : ℝ)) * ((k : ℝ) + 1) ≤
      18 * (b : ℝ) * ((k : ℝ) + 1) := by
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    nlinarith [show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity]
  have hlog_le : Real.log (3 * ((1 : ℝ) + 5 * (b : ℝ)) * ((k : ℝ) + 1)) ≤
      18 * (b : ℝ) * ((k : ℝ) + 1) - 1 := by
    have hmono := Real.log_le_log harg_pos harg_le
    have hexp : 18 * (b : ℝ) * ((k : ℝ) + 1) ≤ Real.exp (18 * (b : ℝ) * ((k : ℝ) + 1) - 1) := by
      simpa only [sub_add_cancel] using Real.add_one_le_exp (18 * (b : ℝ) * ((k : ℝ) + 1) - 1)
    exact hmono.trans ((Real.log_le_iff_le_exp (by positivity)).mpr hexp)
  have hpos18 : 1 ≤ 18 * b * (k + 1) := by nlinarith
  have hceil_le : Nat.ceil (Real.log (3 * ((1 : ℝ) + 5 * (b : ℝ)) * ((k : ℝ) + 1))) ≤
      18 * b * (k + 1) - 1 := by
    rw [Nat.ceil_le]
    have hcast : ((18 * b * (k + 1) - 1 : ℕ) : ℝ) = 18 * (b : ℝ) * ((k : ℝ) + 1) - 1 := by
      rw [Nat.cast_sub hpos18]
      push_cast
      ring
    rwa [hcast]
  have hbase : 18 ^ 4 * b ^ 4 * (k + 1) ^ 4 + 1 +
      Nat.ceil (Real.log (3 * (((1 + 5 * b : ℕ) : ℝ)) * ((k : ℝ) + 1))) + 1 ≤
      18 ^ 4 * b ^ 4 * (k + 1) ^ 4 + 18 * b * (k + 1) + 1 := by
    push_cast at hceil_le ⊢
    omega
  exact Nat.add_le_add_right (Nat.pow_le_pow_left hbase 4) 1

/-- Convergence rate `exThetaZero b` for $\|x_n - z_n\| \to 0$ on the polynomial-example parameter
schedules. -/
theorem isRateOfConvergence_ex_hppaSeq_sub_zSeq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u x₀ : H) {b : ℕ} (hb_pos : 1 ≤ b)
    (hb : ∃ p ∈ MonotoneOperator.zeroSet A, max ‖x₀ - p‖ ‖u - p‖ ≤ (b : ℝ)) :
    IsRateOfConvergence
      (fun n ↦ ‖hppaSeq A u x₀ exAlpha exBeta (fun _ ↦ 0) n - zSeq A u 1 exAlpha n‖)
      0 (exThetaZero b) := by
  have hrate := isRateOfConvergence_hppaSeq_sub_zSeq_sum_div hA u x₀ (D := 1) (l := 0)
    (σ₁ := fun n ↦ (n + 1) ^ 4) (σ₃ := fun n ↦ (n + 1) ^ 4 + 1) (σ₄ := id) (σ₅ := fun _ ↦ 0)
    hb_pos le_rfl hb exAlpha_mem_Ioc exBeta_pos condC1q_exAlpha condC3q_exAlpha condC4q_exBeta
    condC5q_exErr (by norm_num) (by simp)
  rw [isRateOfConvergence_iff] at hrate ⊢
  intro k n hn
  refine hrate k n ?_
  have hle := thetaCor1_ex_le_exThetaZero hb_pos k
  rw [thetaCor1_apply] at hle
  exact hle.trans hn

private lemma sigmaAsympReg_ex_eq {b : ℕ} (hb : 1 ≤ b) :
    sigmaAsympReg b (fun k ↦ (k + 1) ^ 2) (exThetaZero b) = exSigma b := by
  ext k
  rw [sigmaAsympReg_apply, exThetaZero_apply, exSigma_apply]
  have hpos : 1 ≤ 6 * b * (k + 1) := by nlinarith
  rw [Nat.sub_add_cancel hpos]
  have hle1 : 6 * b * (k + 1) ≤ (72 * b) ^ 4 * (k + 1) ^ 4 + 72 * b * (k + 1) + 1 := by
    have h1 : 6 * b * (k + 1) ≤ 72 * b * (k + 1) := by nlinarith
    omega
  have hle2 : (6 * b * (k + 1)) ^ 2 ≤
      ((72 * b) ^ 4 * (k + 1) ^ 4 + 72 * b * (k + 1) + 1) ^ 4 + 1 := by
    have hsq : (6 * b * (k + 1)) ^ 2 ≤ (6 * b * (k + 1)) ^ 4 :=
      Nat.pow_le_pow_right hpos (by decide)
    exact hsq.trans ((Nat.pow_le_pow_left hle1 4).trans (Nat.le_add_right _ 1))
  have hring : (18 ^ 4 * b ^ 4 * (4 * k + 3 + 1) ^ 4 + 18 * b * (4 * k + 3 + 1) + 1) ^ 4 + 1 =
      ((72 * b) ^ 4 * (k + 1) ^ 4 + 72 * b * (k + 1) + 1) ^ 4 + 1 := by
    ring
  rw [hring]
  exact max_eq_right hle2

private lemma sigmaAsympRegSeq_ex_eq {b : ℕ} (hb : 1 ≤ b) :
    sigmaAsympRegSeq b 0 (fun k ↦ (k + 1) ^ 2) id (exThetaZero b) = exSigmaStar b := by
  ext k
  rw [sigmaAsympRegSeq_apply, sigmaAsympReg_ex_eq hb, exSigmaStar_apply]
  dsimp only [id]
  exact Nat.zero_max _

private lemma sigmaAsympRegAt_ex_eq {b : ℕ} (hb : 1 ≤ b) :
    sigmaAsympRegAt b 0 1 (fun k ↦ (k + 1) ^ 2) (exThetaZero b) = exSigmaStar b := by
  ext k
  rw [sigmaAsympRegAt_apply, sigmaAsympReg_ex_eq hb, exSigmaStar_apply]
  have hidx : (1 + (0 + 1) * 1) * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [hidx]

/-- Rate `exSigma b` of asymptotic regularity of the error-free polynomial-example HPPA sequence
with respect to $J_A$. -/
theorem isRateOfAsymptoticRegularityWrt_ex_resolvent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u x₀ : H) {b : ℕ} (hb_pos : 1 ≤ b)
    (hb : ∃ p ∈ MonotoneOperator.zeroSet A, max ‖x₀ - p‖ ‖u - p‖ ≤ (b : ℝ)) :
    IsRateOfAsymptoticRegularityWrt (hppaSeq A u x₀ exAlpha exBeta (fun _ ↦ 0))
      (MonotoneOperator.resolvent A 1) (exSigma b) := by
  rw [← sigmaAsympReg_ex_eq hb_pos]
  exact isRateOfAsymptoticRegularityWrt_resolvent_hppaSeq hA u x₀ hb_pos hb zero_lt_one
    exAlpha_mem_Ioc condC0q_exAlpha (isRateOfConvergence_ex_hppaSeq_sub_zSeq hA u x₀ hb_pos hb)

/-- Rate `exSigmaStar b` of asymptotic regularity of the error-free polynomial-example HPPA
sequence with respect to the family $(J_{\beta_n A})$. -/
theorem isRateOfAsymptoticRegularitySeq_ex_resolvent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u x₀ : H) {b : ℕ} (hb_pos : 1 ≤ b)
    (hb : ∃ p ∈ MonotoneOperator.zeroSet A, max ‖x₀ - p‖ ‖u - p‖ ≤ (b : ℝ)) :
    IsRateOfAsymptoticRegularitySeq (hppaSeq A u x₀ exAlpha exBeta (fun _ ↦ 0))
      (fun n ↦ MonotoneOperator.resolvent A (exBeta n)) (exSigmaStar b) := by
  rw [← sigmaAsympRegSeq_ex_eq hb_pos]
  exact isRateOfAsymptoticRegularitySeq_resolvent_hppaSeq hA u x₀ hb_pos hb exAlpha_mem_Ioc
    exBeta_pos condC0q_exAlpha condC4q_exBeta (by norm_num)
    (isRateOfConvergence_ex_hppaSeq_sub_zSeq hA u x₀ hb_pos hb)

/-- Rate `exSigmaStar b` of asymptotic regularity of the error-free polynomial-example HPPA
sequence with respect to every individual resolvent $J_{\beta_i A}$. -/
theorem isRateOfAsymptoticRegularityWrt_ex_resolvent_at {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u x₀ : H) {b : ℕ} (hb_pos : 1 ≤ b)
    (hb : ∃ p ∈ MonotoneOperator.zeroSet A, max ‖x₀ - p‖ ‖u - p‖ ≤ (b : ℝ)) (i : ℕ) :
    IsRateOfAsymptoticRegularityWrt (hppaSeq A u x₀ exAlpha exBeta (fun _ ↦ 0))
      (MonotoneOperator.resolvent A (exBeta i)) (exSigmaStar b) := by
  rw [← sigmaAsympRegAt_ex_eq hb_pos]
  exact isRateOfAsymptoticRegularityWrt_resolvent_at_hppaSeq hA u x₀ hb_pos hb zero_lt_one
    (exBeta_pos i) exAlpha_mem_Ioc condC0q_exAlpha (by norm_num)
    (by simpa only [Nat.cast_one] using abs_one_sub_exBeta_le_one i)
    (isRateOfConvergence_ex_hppaSeq_sub_zSeq hA u x₀ hb_pos hb)

/-- Combined polynomial asymptotic regularity result for the error-free polynomial-example
parameter schedules with respect to $J_A$, the family $(J_{\beta_n A})$, and every
$J_{\beta_i A}$. -/
theorem example_rate_asympt_reg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A) (u x₀ : H)
    {b : ℕ} (hb_pos : 1 ≤ b)
    (hb : ∃ p ∈ MonotoneOperator.zeroSet A, max ‖x₀ - p‖ ‖u - p‖ ≤ (b : ℝ)) :
    IsRateOfAsymptoticRegularityWrt (hppaSeq A u x₀ exAlpha exBeta (fun _ ↦ 0))
        (MonotoneOperator.resolvent A 1) (exSigma b) ∧
      IsRateOfAsymptoticRegularitySeq (hppaSeq A u x₀ exAlpha exBeta (fun _ ↦ 0))
        (fun n ↦ MonotoneOperator.resolvent A (exBeta n)) (exSigmaStar b) ∧
      ∀ i : ℕ, IsRateOfAsymptoticRegularityWrt (hppaSeq A u x₀ exAlpha exBeta (fun _ ↦ 0))
        (MonotoneOperator.resolvent A (exBeta i)) (exSigmaStar b) :=
  ⟨isRateOfAsymptoticRegularityWrt_ex_resolvent hA u x₀ hb_pos hb,
    isRateOfAsymptoticRegularitySeq_ex_resolvent hA u x₀ hb_pos hb,
    isRateOfAsymptoticRegularityWrt_ex_resolvent_at hA u x₀ hb_pos hb⟩

/-- Explicit polynomial rate `exDeltaL b L` of $L$-metastability for the error-free HPPA on the
polynomial-example parameter schedules. -/
theorem isRateOfLMetastability_ex_hppaSeq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u x₀ : H) {b : ℕ} (L : ℕ) (hb_pos : 1 ≤ b)
    (hb : ∃ p ∈ MonotoneOperator.zeroSet A, max ‖x₀ - p‖ ‖u - p‖ ≤ (b : ℝ)) :
    IsRateOfLMetastability (hppaSeq A u x₀ exAlpha exBeta (fun _ ↦ 0)) L (exDeltaL b L) := by
  have hm := isRateOfLMetastability_hppaSeq_zeroErr_div hA u x₀ (l := 0) (σ₁ := fun n ↦ (n + 1) ^ 4)
    (σ₃ := fun n ↦ (n + 1) ^ 4 + 1) (σ₄ := id) L hb_pos hb exAlpha_mem_Ioc exBeta_pos
    antitone_exAlpha condC1q_exAlpha condC3q_exAlpha condC4q_exBeta (by norm_num)
  rw [isRateOfLMetastability_iff] at hm ⊢
  intro k
  obtain ⟨N, hNle, hN⟩ := hm k
  refine ⟨N, hNle.trans ?_, hN⟩
  rw [deltaL_apply, exDeltaL_apply]
  have hle := Nat.add_le_add_right
    (thetaCor1_ex_le_exThetaZero hb_pos (3 * k + 2)) (81 * b ^ 2 * (k + 1) ^ 2 * L)
  refine hle.trans_eq ?_
  rw [exThetaZero_apply]
  ring

end PolynomialRates

/-! ### Non-Degenerate Intended-Domain Joint Non-Vacuity Witness -/

section Witness

private lemma one_le_ceil_inv_prod_and_le (m : ℕ) :
    1 ≤ Nat.ceil ((∏ j ∈ Finset.range m, (1 - exAlpha j))⁻¹) ∧
      1 / ((Nat.ceil ((∏ j ∈ Finset.range m, (1 - exAlpha j))⁻¹) : ℕ) : ℝ) ≤
        ∏ j ∈ Finset.range m, (1 - exAlpha j) := by
  have hpos : 0 < ∏ j ∈ Finset.range m, (1 - exAlpha j) := prod_one_sub_exAlpha_pos m
  have hinv_pos : 0 < (∏ j ∈ Finset.range m, (1 - exAlpha j))⁻¹ := inv_pos.mpr hpos
  refine ⟨Nat.one_le_ceil_iff.mpr hinv_pos, ?_⟩
  rw [one_div]
  exact inv_le_of_inv_le₀ hpos (Nat.le_ceil _)

/-- Joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with maximally
monotone operator `MonotoneOperator.ofFun id`, distinct nonzero anchor and starting iterate
`u = ![1, 0]` and `x₀ = ![0, 1]`, and `b = 1, l = 0, D = 1, DStar = 1`: all hypotheses and
conclusions of the quantitative main theorems (both `(C1_q)` and `(C2_q)`, `(C5_q)` and `(C6_q)`),
the `(C0^*_q)` quasi-rate variants, the zero-error metastability and $L$-metastability corollaries,
and all concrete polynomial rates from the example hold simultaneously. -/
theorem intended_domain_joint_witness_euclidean2 :
    let H := EuclideanSpace ℝ (Fin 2)
    let A : H → Set H := MonotoneOperator.ofFun id
    let u : H := WithLp.toLp 2 ![1, 0]
    let x₀ : H := WithLp.toLp 2 ![0, 1]
    let e : ℕ → H := fun _ ↦ 0
    let σ₀ : ℕ → ℕ := fun k ↦ (k + 1) ^ 2
    let σ₀Star : ℕ → (ℕ → ℕ) → ℕ := fun k _ ↦ (k + 1) ^ 2
    let h : ℕ → ℕ := fun n ↦ (n + 2) ^ 2
    let σ₁ : ℕ → ℕ := fun k ↦ (k + 1) ^ 4
    let σ₂ : ℕ → ℕ := id
    let σ₃ : ℕ → ℕ := fun k ↦ (k + 1) ^ 4 + 1
    let σ₄ : ℕ → ℕ := id
    let σ₅ : ℕ → ℕ := fun _ ↦ 0
    let σ₆ : ℕ → ℕ := fun _ ↦ 0
    let δ₀ : ℕ → ℕ := fun k ↦
      Nat.ceil ((∏ j ∈ Finset.range (deltaV1 1 0 σ₃ σ₄ σ₅ k), (1 - exAlpha j))⁻¹)
    let δStar₀ : ℕ → ℕ := fun k ↦
      Nat.ceil ((∏ j ∈ Finset.range (deltaStar 1 0 σ₃ σ₄ σ₆ k), (1 - exAlpha j))⁻¹)
    let x : ℕ → H := hppaSeq A u x₀ exAlpha exBeta e
    u ≠ 0 ∧ x₀ ≠ 0 ∧ u ≠ x₀ ∧
      MonotoneOperator.IsMaximalMonotone A ∧
      ((0 : H) ∈ MonotoneOperator.zeroSet A ∧ max ‖x₀ - 0‖ ‖u - 0‖ ≤ (1 : ℝ)) ∧
      (∀ n, exAlpha n ∈ Set.Ioc (0 : ℝ) 1) ∧ (∀ n, 0 < exBeta n) ∧ Antitone exAlpha ∧
      CondC0q exAlpha σ₀ ∧ CondC0qStar exAlpha σ₀Star ∧
      (∀ n, 1 / ((h n : ℝ) + 1) ≤ exAlpha n) ∧
      CondC1q exAlpha σ₁ ∧ CondC2q exAlpha σ₂ ∧ CondC3q exAlpha σ₃ ∧ CondC4q exBeta 1 σ₄ ∧
      CondC5q e σ₅ ∧ CondC6q e exAlpha σ₆ ∧
      (1 : ℝ) / ((0 : ℝ) + 1) ≤ 1 ∧
      (∑ i ∈ Finset.range (σ₅ 0 + 1), ‖e i‖) + 1 ≤ (1 : ℝ) ∧
      (∀ i ≤ σ₆ 0, ‖e i‖ / exAlpha i ≤ (1 : ℝ)) ∧
      (∀ k, 1 ≤ δ₀ k) ∧
      (∀ k, 1 / (δ₀ k : ℝ) ≤ ∏ j ∈ Finset.range (deltaV1 1 0 σ₃ σ₄ σ₅ k), (1 - exAlpha j)) ∧
      (∀ k, 1 ≤ δStar₀ k) ∧
      (∀ k, 1 / (δStar₀ k : ℝ) ≤
        ∏ j ∈ Finset.range (deltaStar 1 0 σ₃ σ₄ σ₆ k), (1 - exAlpha j)) ∧
      IsRateOfMetastability x (phiV1 1 0 1 σ₁ σ₃ σ₄ σ₅) ∧
      IsRateOfMetastability x (phiTildeV1 1 0 1 σ₂ σ₃ σ₄ σ₅ δ₀) ∧
      IsRateOfMetastability x (phiStar 1 0 1 σ₁ σ₃ σ₄ σ₆) ∧
      IsRateOfMetastability x (phiStarTilde 1 0 1 σ₂ σ₃ σ₄ σ₆ δStar₀) ∧
      IsRateOfMetastability x (phiQuasiV1 1 0 1 σ₀Star h σ₁ σ₃ σ₄ σ₅) ∧
      IsRateOfMetastability x (phiQuasiTildeV1 1 0 1 σ₀Star h σ₂ σ₃ σ₄ σ₅ δ₀) ∧
      IsRateOfMetastability x (phiQuasiStar 1 0 1 σ₀Star h σ₁ σ₃ σ₄ σ₆) ∧
      IsRateOfMetastability x (phiQuasiStarTilde 1 0 1 σ₀Star h σ₂ σ₃ σ₄ σ₆ δStar₀) ∧
      IsRateOfMetastability x (phiCor1 1 0 σ₁ σ₃ σ₄) ∧
      IsRateOfMetastability x (phiTildeCor1 1 0 σ₂ σ₃ σ₄ δ₀) ∧
      (∀ L : ℕ, IsRateOfLMetastability x L (deltaL 1 0 L σ₁ σ₃ σ₄)) ∧
      (∀ L : ℕ, IsRateOfLMetastability x L (deltaLTilde 1 0 L σ₂ σ₃ σ₄ δ₀)) ∧
      IsRateOfConvergence (fun n ↦ ‖x n - zSeq A u 1 exAlpha n‖) 0 (exThetaZero 1) ∧
      IsRateOfAsymptoticRegularityWrt x (MonotoneOperator.resolvent A 1) (exSigma 1) ∧
      IsRateOfAsymptoticRegularitySeq x (fun n ↦ MonotoneOperator.resolvent A (exBeta n))
        (exSigmaStar 1) ∧
      (∀ i : ℕ,
        IsRateOfAsymptoticRegularityWrt x (MonotoneOperator.resolvent A (exBeta i))
          (exSigmaStar 1)) ∧
      (∀ L : ℕ, IsRateOfLMetastability x L (exDeltaL 1 L)) := by
  intro H A u x₀ e σ₀ σ₀Star h σ₁ σ₂ σ₃ σ₄ σ₅ σ₆ δ₀ δStar₀ x
  have hA : MonotoneOperator.IsMaximalMonotone A := MonotoneOperator.isMaximalMonotone_ofFun_id
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have := congr_arg (fun v : H ↦ v 0) h0
    norm_num [u] at this
  have hx0_ne : x₀ ≠ 0 := fun h0 ↦ by
    have := congr_arg (fun v : H ↦ v 1) h0
    norm_num [x₀] at this
  have hux : u ≠ x₀ := fun heq ↦ by
    have := congr_arg (fun v : H ↦ v 0) heq
    norm_num [u, x₀] at this
  have hu_norm : ‖u‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num [u]
  have hx0_norm : ‖x₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num [x₀]
  have hb_mem : (0 : H) ∈ MonotoneOperator.zeroSet A ∧ max ‖x₀ - 0‖ ‖u - 0‖ ≤ (1 : ℝ) := by
    refine ⟨by simp [A], ?_⟩
    rw [sub_zero, sub_zero, hx0_norm, hu_norm, max_self]
  have hb : ∃ p ∈ MonotoneOperator.zeroSet A, max ‖x₀ - p‖ ‖u - p‖ ≤ ((1 : ℕ) : ℝ) :=
    ⟨0, by simpa only [Nat.cast_one] using hb_mem⟩
  have hC0Star : CondC0qStar exAlpha σ₀Star := by
    rw [condC0qStar_def]
    exact IsRateOfConvergence.isQuasiRateOfConvergence
      (by simpa only [condC0q_def] using condC0q_exAlpha)
  have hh : ∀ n, 1 / ((h n : ℝ) + 1) ≤ exAlpha n := fun n ↦ by
    rw [exAlpha_apply, show (-(3 : ℝ) / 4) = -((3 : ℝ) / 4) by norm_num,
      Real.rpow_neg (by positivity), ← one_div]
    refine one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _) ?_
    have hle1 : ((n : ℝ) + 2) ^ ((3 : ℝ) / 4) ≤ ((n : ℝ) + 2) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
    rw [Real.rpow_one] at hle1
    have hle2 : (n : ℝ) + 2 ≤ (h n : ℝ) + 1 := by
      dsimp only [h]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact hle1.trans hle2
  have hδ₀_pos : ∀ k, 1 ≤ δ₀ k := fun k ↦ (one_le_ceil_inv_prod_and_le _).1
  have hδ₀_le : ∀ k,
      1 / (δ₀ k : ℝ) ≤ ∏ j ∈ Finset.range (deltaV1 1 0 σ₃ σ₄ σ₅ k), (1 - exAlpha j) :=
    fun k ↦ (one_le_ceil_inv_prod_and_le _).2
  have hδStar₀_pos : ∀ k, 1 ≤ δStar₀ k := fun k ↦ (one_le_ceil_inv_prod_and_le _).1
  have hδStar₀_le : ∀ k,
      1 / (δStar₀ k : ℝ) ≤ ∏ j ∈ Finset.range (deltaStar 1 0 σ₃ σ₄ σ₆ k), (1 - exAlpha j) :=
    fun k ↦ (one_le_ceil_inv_prod_and_le _).2
  have hl_real : (1 : ℝ) / ((0 : ℝ) + 1) ≤ 1 := by norm_num
  have hl : (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) ≤ 1 := by norm_num
  have hD_real : (∑ i ∈ Finset.range (σ₅ 0 + 1), ‖e i‖) + 1 ≤ (1 : ℝ) := by simp [e]
  have hD : (∑ i ∈ Finset.range (σ₅ 0 + 1), ‖e i‖) + 1 ≤ ((1 : ℕ) : ℝ) := by simp [e]
  have hDStar_real : ∀ i ≤ σ₆ 0, ‖e i‖ / exAlpha i ≤ (1 : ℝ) := fun i _ ↦ by simp [e]
  have hDStar : ∀ i ≤ σ₆ 0, ‖e i‖ / exAlpha i ≤ ((1 : ℕ) : ℝ) := fun i _ ↦ by simp [e]
  have hC5 : CondC5q e σ₅ := condC5q_exErr
  have hC6 : CondC6q e exAlpha σ₆ := condC6q_exErr
  exact ⟨hu_ne, hx0_ne, hux, hA, hb_mem, exAlpha_mem_Ioc, exBeta_pos, antitone_exAlpha,
    condC0q_exAlpha, hC0Star, hh, condC1q_exAlpha, condC2q_exAlpha, condC3q_exAlpha,
    condC4q_exBeta, hC5, hC6, hl_real, hD_real, hDStar_real, hδ₀_pos, hδ₀_le, hδStar₀_pos,
    hδStar₀_le,
    isRateOfMetastability_hppaSeq_sum_div hA u x₀ le_rfl le_rfl hb exAlpha_mem_Ioc exBeta_pos
      antitone_exAlpha condC1q_exAlpha condC3q_exAlpha condC4q_exBeta hC5 hl hD,
    isRateOfMetastability_hppaSeq_sum_prod hA u x₀ le_rfl le_rfl hb exAlpha_mem_Ioc exBeta_pos
      antitone_exAlpha condC2q_exAlpha condC3q_exAlpha condC4q_exBeta hC5 hl hD hδ₀_pos hδ₀_le,
    isRateOfMetastability_hppaSeq_frac_div hA u x₀ le_rfl le_rfl hb exAlpha_mem_Ioc exBeta_pos
      antitone_exAlpha condC1q_exAlpha condC3q_exAlpha condC4q_exBeta hC6 hl hDStar,
    isRateOfMetastability_hppaSeq_frac_prod hA u x₀ le_rfl le_rfl hb exAlpha_mem_Ioc exBeta_pos
      antitone_exAlpha condC2q_exAlpha condC3q_exAlpha condC4q_exBeta hC6 hl hDStar
      hδStar₀_pos hδStar₀_le,
    isRateOfMetastability_hppaSeq_sum_div_of_quasiRate hA u x₀ le_rfl le_rfl hb exAlpha_mem_Ioc
      exBeta_pos hC0Star hh condC1q_exAlpha condC3q_exAlpha condC4q_exBeta hC5 hl hD,
    isRateOfMetastability_hppaSeq_sum_prod_of_quasiRate hA u x₀ le_rfl le_rfl hb exAlpha_mem_Ioc
      exBeta_pos hC0Star hh condC2q_exAlpha condC3q_exAlpha condC4q_exBeta hC5 hl hD hδ₀_pos
      hδ₀_le,
    isRateOfMetastability_hppaSeq_frac_div_of_quasiRate hA u x₀ le_rfl le_rfl hb exAlpha_mem_Ioc
      exBeta_pos hC0Star hh condC1q_exAlpha condC3q_exAlpha condC4q_exBeta hC6 hl hDStar,
    isRateOfMetastability_hppaSeq_frac_prod_of_quasiRate hA u x₀ le_rfl le_rfl hb exAlpha_mem_Ioc
      exBeta_pos hC0Star hh condC2q_exAlpha condC3q_exAlpha condC4q_exBeta hC6 hl hDStar
      hδStar₀_pos hδStar₀_le,
    isRateOfMetastability_hppaSeq_zeroErr_div hA u x₀ le_rfl hb exAlpha_mem_Ioc exBeta_pos
      antitone_exAlpha condC1q_exAlpha condC3q_exAlpha condC4q_exBeta hl,
    isRateOfMetastability_hppaSeq_zeroErr_prod hA u x₀ le_rfl hb exAlpha_mem_Ioc exBeta_pos
      antitone_exAlpha condC2q_exAlpha condC3q_exAlpha condC4q_exBeta hl hδ₀_pos
      (fun k ↦ by simpa only [deltaCor1_eq_deltaV1] using hδ₀_le k),
    fun L ↦ isRateOfLMetastability_hppaSeq_zeroErr_div hA u x₀ L le_rfl hb exAlpha_mem_Ioc
      exBeta_pos antitone_exAlpha condC1q_exAlpha condC3q_exAlpha condC4q_exBeta hl,
    fun L ↦ isRateOfLMetastability_hppaSeq_zeroErr_prod hA u x₀ L le_rfl hb exAlpha_mem_Ioc
      exBeta_pos antitone_exAlpha condC2q_exAlpha condC3q_exAlpha condC4q_exBeta hl hδ₀_pos
      (fun k ↦ by simpa only [deltaCor1_eq_deltaV1] using hδ₀_le k),
    isRateOfConvergence_ex_hppaSeq_sub_zSeq hA u x₀ le_rfl hb,
    isRateOfAsymptoticRegularityWrt_ex_resolvent hA u x₀ le_rfl hb,
    isRateOfAsymptoticRegularitySeq_ex_resolvent hA u x₀ le_rfl hb,
    isRateOfAsymptoticRegularityWrt_ex_resolvent_at hA u x₀ le_rfl hb,
    fun L ↦ isRateOfLMetastability_ex_hppaSeq hA u x₀ L le_rfl hb⟩

end Witness

end Papers.arxiv_2001_10040
