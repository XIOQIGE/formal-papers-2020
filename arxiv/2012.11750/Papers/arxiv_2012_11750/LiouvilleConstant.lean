module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Juan Luis Varona, "A Couple of Transcendental Prime-Representing Constants", arXiv:2012.11750v2,
https://arxiv.org/abs/2012.11750 (Amer. Math. Monthly 128 (2021), no. 10, 922–928;
DOI: 10.1080/00029890.2021.1977885). Original paper copyright (c) 2020 Juan Luis Varona, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2012_11750.ApproximationTheorems
public import Papers.arxiv_2012_11750.PrimeSeries

/-!
# Liouville-Type Transcendental Prime-Representing Constant (`arXiv:2012.11750v2`, Theorem 1)

Formalization of Varona's first transcendental prime-representing constant (Theorem 1 and Eq. (3)
in `main.tex`):
$$\mu = \sum_{k = 1}^{\infty} \frac{p_k}{a^{k + k!}}, \qquad a \ge 2.$$

## Main declarations

- `Papers.arxiv_2012_11750.liouvillePrimeConst`,
  `Papers.arxiv_2012_11750.liouvillePrimeConst_def`,
  `Papers.arxiv_2012_11750.liouvillePrimeConst_eq_primeSeries`,
  `Papers.arxiv_2012_11750.liouvillePrimeConst_toNat`: definition, series expression via
  `primeSeries`, and integer-base cast compatibility.
- `Papers.arxiv_2012_11750.liouvillePrimeConst_floor_one`,
  `Papers.arxiv_2012_11750.liouvillePrimeConst_prime_recurrence`: prime-representing identities
  `p_1 = ⌊a ^ 2 * μ⌋` and
  `p_n = ⌊a ^ (n + n!) * μ⌋ - a ^ (1 + n! - (n - 1)!) * ⌊a ^ ((n - 1) + (n - 1)!) * μ⌋`
  valid for every `a ≥ 2` and `n ≥ 2`.
- `Papers.arxiv_2012_11750.liouvillePrimeConst_scale_growth_two_false`: verification that the
  `k = 2` growth hypothesis `2 ^ 3 * f(1) ≤ f(2)` fails for `f(k) = 2 ^ (k + k!)` at `a = 2`
  (`32 > 16`), so the `n = 1` floor identity is established by splitting off the `k = 2` term
  rather than by applying the Preliminary Lemma directly at `k = 2`.
- `Papers.arxiv_2012_11750.irrational_liouvillePrimeConst`: irrationality of
  `liouvillePrimeConst a` for `a ≥ 2` via `irrational_primeSeries_of_tail_lt`.
- `Papers.arxiv_2012_11750.liouvillePrimeConst_rational_approx`: explicit `K / s_j ^ (n + 1)`
  rational-approximation bound for all `a ≥ 2`, `n ≥ 2`, and `j ≥ 1`.
- `Papers.arxiv_2012_11750.transcendental_rat_liouvillePrimeConst`,
  `Papers.arxiv_2012_11750.transcendental_int_liouvillePrimeConst`,
  `Papers.arxiv_2012_11750.theorem_one`, `Papers.arxiv_2012_11750.theorem_one_int`: transcendence
  over `ℚ` and `ℤ` via Liouville's theorem (`liouville_theorem_pairs`), and full statements of
  Theorem 1 for both natural and integer bases `a ≥ 2`.

## Source correspondence

All references are to `main.tex` (`arXiv:2012.11750v2`):
- Section 1 (Theorem 1, Eq. (3), lines 156–168):
  `Papers.arxiv_2012_11750.liouvillePrimeConst`,
  `Papers.arxiv_2012_11750.liouvillePrimeConst_floor_one`,
  `Papers.arxiv_2012_11750.liouvillePrimeConst_prime_recurrence`,
  `Papers.arxiv_2012_11750.theorem_one`, `Papers.arxiv_2012_11750.theorem_one_int`.
- Section 2 (remark on `f(k) = r ^ k * a ^ (k!)`, lines 251–255):
  `Papers.arxiv_2012_11750.liouvillePrimeConst_scale_growth_two_false`.
- Section 3 (Proof of Theorem 1, lines 284–318):
  `Papers.arxiv_2012_11750.irrational_liouvillePrimeConst`,
  `Papers.arxiv_2012_11750.liouvillePrimeConst_rational_approx`,
  `Papers.arxiv_2012_11750.transcendental_rat_liouvillePrimeConst`,
  `Papers.arxiv_2012_11750.transcendental_int_liouvillePrimeConst`.

## Formalization notes

- In `main.tex` lines 251–255 and line 317, the proof invokes the Preliminary Lemma directly for
  `f(k) = a ^ (k + k!)` for all `a ≥ 2`. When `a = 2`, the `k = 2` growth inequality
  `2 ^ 3 * f(1) ≤ f(2)` fails (`32 > 16`, `liouvillePrimeConst_scale_growth_two_false`). It holds
  for all `k ≥ 3` (`powMulPowFactorial_growth_of_three_le`) and for all `k ≥ 2` when `a ≥ 3`.
  Nevertheless, Theorem 1 remains valid for `a = 2` because at `n = 1` the `k = 2` tail term is
  `3 / 4` and the remaining tail (`k ≥ 3`) is at most `9 / 64`, giving scaled tail `< 1`.
- In `main.tex` lines 285–286, irrationality is inferred from non-periodicity of the base-`a`
  expansion; here it is proved directly via `irrational_primeSeries_of_tail_lt`.
- In `main.tex` line 312, the text proves `|μ - r_j / s_j| ≤ K_{a, n} / s_j ^ (n + 1)` with `≤`,
  whereas `liouville_theorem_pairs` requires strict `<`; enlarging the constant by `+ 1` yields
  strict inequality (`liouvillePrimeConst_rational_approx`).
-/

@[expose] public section

namespace Papers.arxiv_2012_11750

section Definition

/-- Varona's first transcendental prime-representing constant:
`μ = ∑_{k = 1}^∞ p_k / a ^ (k + k!)`, indexed over `k : ℕ` from `0` as
`Nat.nth Nat.Prime k / (a : ℝ) ^ ((k + 1) + Nat.factorial (k + 1))`. -/
noncomputable def liouvillePrimeConst (a : ℕ) : ℝ :=
  ∑' k : ℕ, (Nat.nth Nat.Prime k : ℝ) / (a : ℝ) ^ ((k + 1) + Nat.factorial (k + 1))

/-- Defining series formula for `Papers.arxiv_2012_11750.liouvillePrimeConst`. -/
theorem liouvillePrimeConst_def (a : ℕ) :
    liouvillePrimeConst a =
      ∑' k : ℕ, (Nat.nth Nat.Prime k : ℝ) / (a : ℝ) ^ ((k + 1) + Nat.factorial (k + 1)) := rfl

/-- Expression of `liouvillePrimeConst a` as `primeSeries (fun k ↦ a ^ (k + Nat.factorial k))`. -/
theorem liouvillePrimeConst_eq_primeSeries (a : ℕ) :
    liouvillePrimeConst a = primeSeries (fun k ↦ a ^ (k + Nat.factorial k)) := by
  simp only [liouvillePrimeConst_def, primeSeries_def]
  refine tsum_congr fun k ↦ ?_
  push_cast
  rfl

/-- For a nonnegative integer `a : ℤ`, `liouvillePrimeConst a.toNat` equals the defining series
with real base `(a : ℝ)`. -/
theorem liouvillePrimeConst_toNat {a : ℤ} (ha : 0 ≤ a) :
    liouvillePrimeConst a.toNat =
      ∑' k : ℕ, (Nat.nth Nat.Prime k : ℝ) / (a : ℝ) ^ ((k + 1) + Nat.factorial (k + 1)) := by
  have ha_cast : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg ha
  simp only [liouvillePrimeConst_def, ha_cast]

end Definition

section PrimeRepresentation

private lemma liouvilleScale_pos {a : ℕ} (ha : 2 ≤ a) (k : ℕ) :
    0 < a ^ (k + Nat.factorial k) :=
  pow_pos (by omega) _

private lemma liouvilleScale_growth_three_le {a k : ℕ} (ha : 2 ≤ a) (hk : 3 ≤ k) :
    2 ^ (k + 1) * a ^ ((k - 1) + Nat.factorial (k - 1)) ≤ a ^ (k + Nat.factorial k) := by
  simpa only [pow_add] using powMulPowFactorial_growth_of_three_le ha ha hk

private lemma liouvilleScale_dvd {a k : ℕ} (hk : 2 ≤ k) :
    a ^ ((k - 1) + Nat.factorial (k - 1)) ∣ a ^ (k + Nat.factorial k) :=
  Nat.pow_dvd_pow a (Nat.add_le_add (by omega) (Nat.factorial_le (by omega)))

private lemma liouvilleScale_summable {a : ℕ} (ha : 2 ≤ a) :
    Summable (fun k : ℕ ↦
      (Nat.nth Nat.Prime k : ℝ) / ((a ^ ((k + 1) + Nat.factorial (k + 1)) : ℕ) : ℝ)) := by
  let f : ℕ → ℕ := fun k ↦ a ^ (k + Nat.factorial k)
  exact summable_primeSeries_of_eventually_ge_two_pow_mul (f := f)
    (fun k _ ↦ liouvilleScale_pos ha k) (N := 3) (by norm_num)
    (fun _ hk ↦ liouvilleScale_growth_three_le ha hk)

private lemma liouvilleScale_tail_lt_one {a n : ℕ} (ha : 2 ≤ a) (hn : 1 ≤ n) :
    ∑' j : ℕ, ((a ^ (n + Nat.factorial n) : ℕ) : ℝ) *
        ((Nat.nth Nat.Prime (n + j) : ℝ) /
          ((a ^ ((n + j + 1) + Nat.factorial (n + j + 1)) : ℕ) : ℝ)) < 1 := by
  let f : ℕ → ℕ := fun k ↦ a ^ (k + Nat.factorial k)
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hsum := liouvilleScale_summable ha
    have hsum_tail : Summable
        (fun j : ℕ ↦ (f 1 : ℝ) * ((Nat.nth Nat.Prime (1 + j) : ℝ) / (f (1 + j + 1) : ℝ))) := by
      have hshift : Summable (fun j : ℕ ↦ (Nat.nth Nat.Prime (j + 1) : ℝ) / (f (j + 1 + 1) : ℝ)) :=
        (summable_nat_add_iff 1).mpr hsum
      simpa only [add_comm _ 1] using hshift.mul_left (f 1 : ℝ)
    rw [hsum_tail.tsum_eq_zero_add]
    have ha2_pos : (0 : ℝ) < (a : ℝ) ^ 2 := by positivity
    have ha2_ge : (4 : ℝ) ≤ (a : ℝ) ^ 2 := by
      have : 4 ≤ a ^ 2 := by nlinarith
      exact_mod_cast this
    have hf1_eq : (f 1 : ℝ) = (a : ℝ) ^ 2 := by
      simp only [f, Nat.factorial_one, Nat.cast_pow]
    have hf2_eq : (f 2 : ℝ) = (a : ℝ) ^ 4 := by
      simp only [f, Nat.factorial_two, Nat.cast_pow]
    have hfirst : (f 1 : ℝ) * ((Nat.nth Nat.Prime (1 + 0) : ℝ) / (f (1 + 0 + 1) : ℝ)) ≤ 3 / 4 := by
      rw [add_zero, Nat.nth_prime_one_eq_three, Nat.cast_ofNat, hf1_eq, hf2_eq]
      have hsimp : (a : ℝ) ^ 2 * ((3 : ℝ) / (a : ℝ) ^ 4) = 3 / (a : ℝ) ^ 2 := by
        field_simp
      rw [hsimp]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha2_ge
    have hratio_nonneg : 0 ≤ (f 1 : ℝ) / (f 2 : ℝ) := by positivity
    have hratio_le : (f 1 : ℝ) / (f 2 : ℝ) ≤ 1 / 4 := by
      rw [hf1_eq, hf2_eq]
      have hsimp : (a : ℝ) ^ 2 / (a : ℝ) ^ 4 = 1 / (a : ℝ) ^ 2 := by
        field_simp
      rw [hsimp]
      exact one_div_le_one_div_of_le (by norm_num) ha2_ge
    have htail2_le :
        ∑' j : ℕ, (f 2 : ℝ) * ((Nat.nth Nat.Prime (2 + j) : ℝ) / (f (2 + j + 1) : ℝ)) ≤
          1 / 2 + 1 / (2 : ℝ) ^ (2 + 2) :=
      primeSeries_tail_le (f := f) (n := 2) (by norm_num) (fun k _ ↦ liouvilleScale_pos ha k)
        (fun k hk ↦ liouvilleScale_growth_three_le ha hk)
    have htail2_nonneg :
        0 ≤ ∑' j : ℕ, (f 2 : ℝ) * ((Nat.nth Nat.Prime (2 + j) : ℝ) / (f (2 + j + 1) : ℝ)) := by
      refine tsum_nonneg fun j ↦ ?_
      positivity
    have hrest_eq :
        ∑' j : ℕ, (f 1 : ℝ) * ((Nat.nth Nat.Prime (1 + (j + 1)) : ℝ) /
            (f (1 + (j + 1) + 1) : ℝ)) =
          ((f 1 : ℝ) / (f 2 : ℝ)) *
            ∑' j : ℕ, (f 2 : ℝ) * ((Nat.nth Nat.Prime (2 + j) : ℝ) / (f (2 + j + 1) : ℝ)) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      have hf2_ne : (f 2 : ℝ) ≠ 0 := by
        exact_mod_cast (liouvilleScale_pos ha 2).ne'
      have hidx1 : 1 + (j + 1) = 2 + j := by omega
      rw [hidx1]
      field_simp
    have hrest_le :
        ∑' j : ℕ, (f 1 : ℝ) * ((Nat.nth Nat.Prime (1 + (j + 1)) : ℝ) /
            (f (1 + (j + 1) + 1) : ℝ)) ≤ 9 / 64 := by
      rw [hrest_eq]
      calc
        ((f 1 : ℝ) / (f 2 : ℝ)) *
            ∑' j : ℕ, (f 2 : ℝ) * ((Nat.nth Nat.Prime (2 + j) : ℝ) / (f (2 + j + 1) : ℝ))
          ≤ (1 / 4) * (1 / 2 + 1 / (2 : ℝ) ^ (2 + 2)) :=
            mul_le_mul hratio_le htail2_le htail2_nonneg (by norm_num)
        _ = 9 / 64 := by norm_num
    linarith
  · exact primeSeries_tail_lt_one (f := f) (by omega)
      (fun k _ ↦ liouvilleScale_pos ha k)
      (fun k hk ↦ liouvilleScale_growth_three_le ha (by omega))

/-- Witness showing that at `a = 2`, the `k = 2` growth inequality
`2 ^ 3 * f(1) ≤ f(2)` fails for `f(k) = a ^ (k + k!)` (`32 > 16`). -/
theorem liouvillePrimeConst_scale_growth_two_false :
    ¬ (2 ^ (2 + 1) * 2 ^ (1 + Nat.factorial 1) ≤ 2 ^ (2 + Nat.factorial 2)) := by
  have hiff := powMulPowFactorial_growth_iff_at_two (r := 2) (a := 2) (by norm_num) (by norm_num)
  rw [show 2 ^ (2 + 1) = 2 ^ 3 by rfl, pow_add 2 1 (Nat.factorial 1),
    pow_add 2 2 (Nat.factorial 2), hiff]
  norm_num

/-- Base case `p_1 = ⌊a ^ 2 * liouvillePrimeConst a⌋` for all `a ≥ 2`. -/
theorem liouvillePrimeConst_floor_one {a : ℕ} (ha : 2 ≤ a) :
    (Nat.nth Nat.Prime 0 : ℤ) = ⌊(a : ℝ) ^ 2 * liouvillePrimeConst a⌋ := by
  let f : ℕ → ℕ := fun k ↦ a ^ (k + Nat.factorial k)
  have hdvd1 : ∀ k, 1 ≤ k → k ≤ 1 → f k ∣ f 1 := fun k hk1 hk2 ↦ by
    have : k = 1 := by omega
    subst this
    exact dvd_rfl
  have hfloor := floor_mul_primeSeries_eq_sum (f := f) (n := 1) le_rfl
    (fun k _ ↦ liouvilleScale_pos ha k) hdvd1
    (liouvilleScale_summable ha) (liouvilleScale_tail_lt_one ha le_rfl)
  rw [Finset.range_one, Finset.sum_singleton, Nat.div_self (liouvilleScale_pos ha 1),
    Int.natCast_one, one_mul, ← liouvillePrimeConst_eq_primeSeries] at hfloor
  have hf1_eq : (f 1 : ℝ) = (a : ℝ) ^ 2 := by
    simp only [f, Nat.factorial_one, Nat.cast_pow]
  simpa only [hf1_eq] using hfloor.symm

/-- Prime recurrence for `liouvillePrimeConst a` valid for all `a ≥ 2` and `n ≥ 2`. -/
theorem liouvillePrimeConst_prime_recurrence {a : ℕ} (ha : 2 ≤ a) {n : ℕ} (hn : 2 ≤ n) :
    (Nat.nth Nat.Prime (n - 1) : ℤ) =
      ⌊(a : ℝ) ^ (n + Nat.factorial n) * liouvillePrimeConst a⌋ -
        (a : ℤ) ^ (1 + Nat.factorial n - Nat.factorial (n - 1)) *
          ⌊(a : ℝ) ^ ((n - 1) + Nat.factorial (n - 1)) * liouvillePrimeConst a⌋ := by
  let f : ℕ → ℕ := fun k ↦ a ^ (k + Nat.factorial k)
  have hpos : ∀ k, 1 ≤ k → 0 < f k := fun k _ ↦ liouvilleScale_pos ha k
  have hdvd_succ : ∀ k, 2 ≤ k → f (k - 1) ∣ f k := fun _ hk ↦ liouvilleScale_dvd hk
  have hdvd_n : ∀ k, 1 ≤ k → k ≤ n → f k ∣ f n := fun _ hk1 hkn ↦ dvd_of_dvd_succ hdvd_succ hk1 hkn
  have hdvd_pred : ∀ k, 1 ≤ k → k ≤ n - 1 → f k ∣ f (n - 1) :=
    fun _ hk1 hkn ↦ dvd_of_dvd_succ hdvd_succ hk1 hkn
  have hsum := liouvilleScale_summable ha
  have htail_n := liouvilleScale_tail_lt_one ha (by omega : 1 ≤ n)
  have htail_pred := liouvilleScale_tail_lt_one ha (by omega : 1 ≤ n - 1)
  have hfloor_n := floor_mul_primeSeries_eq_sum (by omega : 1 ≤ n) hpos hdvd_n hsum htail_n
  have hfloor_pred :=
    floor_mul_primeSeries_eq_sum (by omega : 1 ≤ n - 1) hpos hdvd_pred hsum htail_pred
  have hrec := prime_eq_floor_sub_mul_floor_of_eq_sum hn (hpos (n - 1) (by omega))
    (hpos n (by omega)) (hdvd_succ n hn) hdvd_pred hfloor_n hfloor_pred
  have hfact_le : Nat.factorial (n - 1) ≤ Nat.factorial n := Nat.factorial_le (by omega)
  have hexp : n + Nat.factorial n =
      (1 + Nat.factorial n - Nat.factorial (n - 1)) + ((n - 1) + Nat.factorial (n - 1)) := by
    omega
  have hsplit : f n = a ^ (1 + Nat.factorial n - Nat.factorial (n - 1)) * f (n - 1) := by
    dsimp only [f]
    rw [hexp, pow_add]
  have hdiv : f n / f (n - 1) = a ^ (1 + Nat.factorial n - Nat.factorial (n - 1)) := by
    rw [hsplit]
    exact Nat.mul_div_left _ (hpos (n - 1) (by omega))
  rw [hdiv, ← liouvillePrimeConst_eq_primeSeries] at hrec
  simpa only [f, Nat.cast_pow] using hrec

end PrimeRepresentation

section IrrationalityAndTranscendence

private lemma factorial_add_le_factorial_add {m t : ℕ} (hm : 1 ≤ m) :
    Nat.factorial m + t ≤ Nat.factorial (m + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hpos : 0 < Nat.factorial (m + t) := Nat.factorial_pos _
    calc
      Nat.factorial m + (t + 1) = (Nat.factorial m + t) + 1 := by omega
      _ ≤ Nat.factorial (m + t) + 1 := Nat.add_le_add_right ih 1
      _ ≤ 2 * Nat.factorial (m + t) := by omega
      _ ≤ (m + t + 1) * Nat.factorial (m + t) := Nat.mul_le_mul_right _ (by omega)
      _ = Nat.factorial (m + t + 1) := (Nat.factorial_succ (m + t)).symm

private lemma liouvillePrimeConst_tail_le {a : ℕ} (ha : 2 ≤ a) (m : ℕ) :
    ∑' t : ℕ, (Nat.nth Nat.Prime (m + t) : ℝ) /
        ((a ^ ((m + t + 1) + Nat.factorial (m + t + 1)) : ℕ) : ℝ) ≤
      ((a : ℝ) / ((a : ℝ) - 1)) / (a : ℝ) ^ Nat.factorial (m + 1) := by
  have ha1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 1 < a)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith
  have ha_sub_ne : (a : ℝ) - 1 ≠ 0 := by linarith
  have hinv_nonneg : 0 ≤ (1 / (a : ℝ)) := by positivity
  have hinv_lt_one : 1 / (a : ℝ) < 1 := (div_lt_one ha_pos).mpr ha1
  have hmaj : Summable (fun t : ℕ ↦ (1 / (a : ℝ) ^ Nat.factorial (m + 1)) * (1 / (a : ℝ)) ^ t) :=
    (summable_geometric_of_lt_one hinv_nonneg hinv_lt_one).mul_left _
  have hsum_tail : Summable (fun t : ℕ ↦
      (Nat.nth Nat.Prime (m + t) : ℝ) /
        ((a ^ ((m + t + 1) + Nat.factorial (m + t + 1)) : ℕ) : ℝ)) := by
    simpa only [add_comm _ m] using (summable_nat_add_iff m).mpr (liouvilleScale_summable ha)
  have hle :
      ∑' t : ℕ, (Nat.nth Nat.Prime (m + t) : ℝ) /
          ((a ^ ((m + t + 1) + Nat.factorial (m + t + 1)) : ℕ) : ℝ) ≤
        ∑' t : ℕ, (1 / (a : ℝ) ^ Nat.factorial (m + 1)) * (1 / (a : ℝ)) ^ t := by
    refine hsum_tail.tsum_le_tsum (fun t ↦ ?_) hmaj
    have hp : (Nat.nth Nat.Prime (m + t) : ℝ) ≤ (a : ℝ) ^ (m + t + 1) := by
      exact_mod_cast (nth_prime_le_two_pow (m + t)).trans (Nat.pow_le_pow_left ha _)
    have hfact : Nat.factorial (m + 1) + t ≤ Nat.factorial (m + t + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm 1 t] using
        factorial_add_le_factorial_add (m := m + 1) (t := t) (Nat.succ_pos m)
    have hpow_den : (a : ℝ) ^ Nat.factorial (m + 1) * (a : ℝ) ^ t ≤
        (a : ℝ) ^ Nat.factorial (m + t + 1) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ ha1.le hfact
    have hden_eq :
        ((a ^ ((m + t + 1) + Nat.factorial (m + t + 1)) : ℕ) : ℝ) =
          (a : ℝ) ^ (m + t + 1) * (a : ℝ) ^ Nat.factorial (m + t + 1) := by
      rw [Nat.cast_pow, pow_add]
    have hden_pos1 : (0 : ℝ) < (a : ℝ) ^ (m + t + 1) := by positivity
    have hden_pos2 : (0 : ℝ) < (a : ℝ) ^ Nat.factorial (m + t + 1) := by positivity
    have hden_pos3 : (0 : ℝ) < (a : ℝ) ^ Nat.factorial (m + 1) * (a : ℝ) ^ t := by positivity
    rw [hden_eq]
    calc
      (Nat.nth Nat.Prime (m + t) : ℝ) /
          ((a : ℝ) ^ (m + t + 1) * (a : ℝ) ^ Nat.factorial (m + t + 1))
        ≤ (a : ℝ) ^ (m + t + 1) /
            ((a : ℝ) ^ (m + t + 1) * (a : ℝ) ^ Nat.factorial (m + t + 1)) :=
          div_le_div_of_nonneg_right hp (by positivity)
      _ = 1 / (a : ℝ) ^ Nat.factorial (m + t + 1) := by
          field_simp
      _ ≤ 1 / ((a : ℝ) ^ Nat.factorial (m + 1) * (a : ℝ) ^ t) :=
          one_div_le_one_div_of_le hden_pos3 hpow_den
      _ = (1 / (a : ℝ) ^ Nat.factorial (m + 1)) * (1 / (a : ℝ)) ^ t := by
          rw [one_div_pow]
          ring
  refine hle.trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hinv_nonneg hinv_lt_one]
  field_simp

private lemma add_one_lt_two_pow_add_two (M : ℕ) : M + 1 < 2 ^ (M + 2) := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    have hpos : 1 ≤ 2 ^ (M + 2) := Nat.one_le_two_pow
    calc
      M + 1 + 1 < 2 ^ (M + 2) + 1 := Nat.add_lt_add_right ih 1
      _ ≤ 2 ^ (M + 2) + 2 ^ (M + 2) := Nat.add_le_add_left hpos _
      _ = 2 ^ (M + 1 + 2) := by
        rw [← two_mul, ← pow_succ', show M + 2 + 1 = M + 1 + 2 by omega]

/-- For every `a ≥ 2`, `liouvillePrimeConst a` is irrational. -/
theorem irrational_liouvillePrimeConst {a : ℕ} (ha : 2 ≤ a) :
    Irrational (liouvillePrimeConst a) := by
  let f : ℕ → ℕ := fun k ↦ a ^ (k + Nat.factorial k)
  rw [liouvillePrimeConst_eq_primeSeries]
  refine irrational_primeSeries_of_tail_lt (f := f) (fun k _ ↦ liouvilleScale_pos ha k)
    (fun _ hk ↦ liouvilleScale_dvd hk) (liouvilleScale_summable ha) ?_
  intro M
  refine ⟨M + 3, by omega, ?_⟩
  set j : ℕ := M + 3
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
  have ha_sub_pos : (0 : ℝ) < (a : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith
  have hratio_le : (a : ℝ) / ((a : ℝ) - 1) ≤ 2 := by
    have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    exact (div_le_iff₀ ha_sub_pos).mpr (by linarith)
  have hexp : j + Nat.factorial j + j ≤ Nat.factorial (j + 1) := by
    have hj3 : 3 ≤ j := by omega
    have hself : j ≤ Nat.factorial j := Nat.self_le_factorial j
    have hfact_succ : Nat.factorial (j + 1) = (j + 1) * Nat.factorial j := Nat.factorial_succ j
    have h4 : 4 * Nat.factorial j ≤ (j + 1) * Nat.factorial j := Nat.mul_le_mul_right _ (by omega)
    omega
  have htail_le := liouvillePrimeConst_tail_le ha j
  have hpow_le :
      (a : ℝ) ^ (j + Nat.factorial j) * (a : ℝ) ^ j ≤ (a : ℝ) ^ Nat.factorial (j + 1) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ ha1 hexp
  have ha_pow_pos : (0 : ℝ) < (a : ℝ) ^ j := by positivity
  have hfact_pos : (0 : ℝ) < (a : ℝ) ^ Nat.factorial (j + 1) := by positivity
  have hdiv_pow : (a : ℝ) ^ (j + Nat.factorial j) / (a : ℝ) ^ Nat.factorial (j + 1) ≤
      1 / (a : ℝ) ^ j := by
    rw [div_le_div_iff₀ hfact_pos ha_pow_pos, one_mul]
    exact hpow_le
  have h2pow : (2 : ℝ) ^ j ≤ (a : ℝ) ^ j := by
    exact_mod_cast Nat.pow_le_pow_left ha j
  have h1_div_pow : 1 / (a : ℝ) ^ j ≤ 1 / (2 : ℝ) ^ j :=
    one_div_le_one_div_of_le (by positivity) h2pow
  have hM_ltR : ((M : ℝ) + 1) < (2 : ℝ) ^ (M + 2) := by
    exact_mod_cast add_one_lt_two_pow_add_two M
  have hfinal_lt : 2 / (2 : ℝ) ^ j < 1 / ((M : ℝ) + 1) := by
    have hj_eq : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (M + 2) := by
      simp only [j, show M + 3 = (M + 2) + 1 by omega, pow_succ']
    rw [hj_eq]
    have hsimp : 2 / (2 * (2 : ℝ) ^ (M + 2)) = 1 / (2 : ℝ) ^ (M + 2) := by
      field_simp
    rw [hsimp]
    exact one_div_lt_one_div_of_lt (by positivity) hM_ltR
  rw [tsum_mul_left]
  have hf_eq : (f j : ℝ) = (a : ℝ) ^ (j + Nat.factorial j) := by
    simp only [f, Nat.cast_pow]
  rw [hf_eq]
  calc
    (a : ℝ) ^ (j + Nat.factorial j) *
        ∑' t : ℕ, (Nat.nth Nat.Prime (j + t) : ℝ) / (f (j + t + 1) : ℝ)
      ≤ (a : ℝ) ^ (j + Nat.factorial j) *
          (((a : ℝ) / ((a : ℝ) - 1)) / (a : ℝ) ^ Nat.factorial (j + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa only [f] using htail_le
    _ = ((a : ℝ) / ((a : ℝ) - 1)) *
          ((a : ℝ) ^ (j + Nat.factorial j) / (a : ℝ) ^ Nat.factorial (j + 1)) := by ring
    _ ≤ 2 * (1 / (2 : ℝ) ^ j) :=
        mul_le_mul hratio_le (hdiv_pow.trans h1_div_pow) (by positivity) (by norm_num)
    _ = 2 / (2 : ℝ) ^ j := by ring
    _ < 1 / ((M : ℝ) + 1) := hfinal_lt

private lemma add_one_le_factorial {k : ℕ} (hk : 3 ≤ k) : k + 1 ≤ Nat.factorial k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ t ht ih =>
    rw [Nat.factorial_succ]
    have h2 : 2 ≤ Nat.factorial t := le_trans (by omega) ih
    nlinarith

private lemma liouville_exp_bound {n j : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ j) :
    (n + 1) * (n + j - 1) + (n + 1) * Nat.factorial (n + j - 1) ≤
      n * (n + 1) + Nat.factorial (n + j) := by
  set m : ℕ := n + j - 1
  have hm_succ : n + j = m + 1 := by omega
  have hfact_split : Nat.factorial (n + j) =
      (n + 1) * Nat.factorial m + (j - 1) * Nat.factorial m := by
    rw [hm_succ, Nat.factorial_succ]
    have hjn : m + 1 = (n + 1) + (j - 1) := by omega
    rw [hjn, add_mul]
  rw [hfact_split]
  suffices h : (n + 1) * m ≤ n * (n + 1) + (j - 1) * Nat.factorial m by omega
  rcases eq_or_lt_of_le hj with rfl | hj2
  · have hm_eq : m = n := by omega
    rw [hm_eq, mul_comm]
    omega
  · by_cases hjn22 : j = 2 ∧ n = 2
    · rcases hjn22 with ⟨rfl, rfl⟩
      have hm3 : m = 3 := by omega
      rw [hm3]
      norm_num [Nat.factorial]
    · have hm_pos : 0 < m := by omega
      have hpred : n + 1 ≤ Nat.factorial (m - 1) := by
        by_cases hj3 : 3 ≤ j
        · exact le_trans (by omega : n + 1 ≤ m - 1) (Nat.self_le_factorial (m - 1))
        · have hj_eq2 : j = 2 := by omega
          have hn3 : 3 ≤ n := by omega
          rw [show n + 1 = (m - 1) + 1 by omega]
          exact add_one_le_factorial (by omega : 3 ≤ m - 1)
      have hfact_m : m * (n + 1) ≤ Nat.factorial m := by
        have hm1 : Nat.factorial m = m * Nat.factorial (m - 1) :=
          (Nat.mul_factorial_pred hm_pos.ne').symm
        rw [hm1]
        exact Nat.mul_le_mul_left m hpred
      have hmul_j : Nat.factorial m ≤ (j - 1) * Nat.factorial m :=
        Nat.le_mul_of_pos_left _ (by omega)
      calc
        (n + 1) * m = m * (n + 1) := Nat.mul_comm _ _
        _ ≤ Nat.factorial m := hfact_m
        _ ≤ (j - 1) * Nat.factorial m := hmul_j
        _ ≤ n * (n + 1) + (j - 1) * Nat.factorial m := Nat.le_add_left _ _

/-- For `a ≥ 2` and `n ≥ 2`, there exists `K > 0` such that the partial-sum approximants
`r_j / s_j` of `liouvillePrimeConst a` satisfy
`|liouvillePrimeConst a - r_j / s_j| < K / s_j ^ (n + 1)` for all `j ≥ 1`. -/
theorem liouvillePrimeConst_rational_approx {a : ℕ} (ha : 2 ≤ a) {n : ℕ} (hn : 2 ≤ n) :
    ∃ K > (0 : ℝ), ∀ j, 1 ≤ j →
      |liouvillePrimeConst a -
          ((∑ k ∈ Finset.range (n + j - 1),
              (a ^ ((n + j - 1) + Nat.factorial (n + j - 1)) /
                a ^ ((k + 1) + Nat.factorial (k + 1))) *
                Nat.nth Nat.Prime k : ℕ) : ℝ) /
            (a : ℝ) ^ ((n + j - 1) + Nat.factorial (n + j - 1))| <
        K / ((a : ℝ) ^ ((n + j - 1) + Nat.factorial (n + j - 1))) ^ (n + 1) := by
  refine ⟨2 * (a : ℝ) ^ (n * (n + 1)) + 1, by positivity, fun j hj ↦ ?_⟩
  let f : ℕ → ℕ := fun k ↦ a ^ (k + Nat.factorial k)
  set m : ℕ := n + j - 1
  have hm1 : 1 ≤ m := by omega
  have hm_succ : m + 1 = n + j := by omega
  have hpos : ∀ k, 1 ≤ k → 0 < f k := fun k _ ↦ liouvilleScale_pos ha k
  have hdvd : ∀ k, 1 ≤ k → k ≤ m → f k ∣ f m :=
    fun _ hk1 hkm ↦ dvd_of_dvd_succ (fun _ hk ↦ liouvilleScale_dvd hk) hk1 hkm
  have habs := abs_primeSeries_sub_div_eq_tail (f := f) hm1 hpos hdvd (liouvilleScale_summable ha)
  rw [← liouvillePrimeConst_eq_primeSeries] at habs
  have hfm_cast : (f m : ℝ) = (a : ℝ) ^ (m + Nat.factorial m) := by
    simp only [f, Nat.cast_pow]
  have htail_le := liouvillePrimeConst_tail_le ha m
  have habs_le :
      |liouvillePrimeConst a -
          ((∑ k ∈ Finset.range m,
              (f m / f (k + 1)) * Nat.nth Nat.Prime k : ℕ) : ℝ) /
            (a : ℝ) ^ (m + Nat.factorial m)| ≤
        ((a : ℝ) / ((a : ℝ) - 1)) / (a : ℝ) ^ Nat.factorial (n + j) := by
    rw [← hfm_cast, habs, ← hm_succ]
    simpa only [f] using htail_le
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
  have ha_sub_pos : (0 : ℝ) < (a : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith
  have hratio_le : (a : ℝ) / ((a : ℝ) - 1) ≤ 2 := by
    have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    exact (div_le_iff₀ ha_sub_pos).mpr (by linarith)
  have hexp : (m + Nat.factorial m) * (n + 1) ≤ n * (n + 1) + Nat.factorial (n + j) := by
    have h1 := liouville_exp_bound hn hj
    have hm_eq : m = n + j - 1 := rfl
    nlinarith
  have hpow_le : ((a : ℝ) ^ (m + Nat.factorial m)) ^ (n + 1) ≤
      (a : ℝ) ^ (n * (n + 1)) * (a : ℝ) ^ Nat.factorial (n + j) := by
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ ha1 hexp
  have hs_pos : (0 : ℝ) < ((a : ℝ) ^ (m + Nat.factorial m)) ^ (n + 1) := by positivity
  have hfact_pos : (0 : ℝ) < (a : ℝ) ^ Nat.factorial (n + j) := by positivity
  have hinv_le : 1 / (a : ℝ) ^ Nat.factorial (n + j) ≤
      (a : ℝ) ^ (n * (n + 1)) / ((a : ℝ) ^ (m + Nat.factorial m)) ^ (n + 1) := by
    rw [div_le_div_iff₀ hfact_pos hs_pos, one_mul]
    exact hpow_le
  have hbound :
      ((a : ℝ) / ((a : ℝ) - 1)) / (a : ℝ) ^ Nat.factorial (n + j) ≤
        (2 * (a : ℝ) ^ (n * (n + 1))) / ((a : ℝ) ^ (m + Nat.factorial m)) ^ (n + 1) := by
    calc
      ((a : ℝ) / ((a : ℝ) - 1)) / (a : ℝ) ^ Nat.factorial (n + j)
        = ((a : ℝ) / ((a : ℝ) - 1)) * (1 / (a : ℝ) ^ Nat.factorial (n + j)) := by ring
      _ ≤ 2 * ((a : ℝ) ^ (n * (n + 1)) / ((a : ℝ) ^ (m + Nat.factorial m)) ^ (n + 1)) :=
          mul_le_mul hratio_le hinv_le (by positivity) (by norm_num)
      _ = (2 * (a : ℝ) ^ (n * (n + 1))) / ((a : ℝ) ^ (m + Nat.factorial m)) ^ (n + 1) := by ring
  have hstrict :
      (2 * (a : ℝ) ^ (n * (n + 1))) / ((a : ℝ) ^ (m + Nat.factorial m)) ^ (n + 1) <
        (2 * (a : ℝ) ^ (n * (n + 1)) + 1) / ((a : ℝ) ^ (m + Nat.factorial m)) ^ (n + 1) :=
    div_lt_div_of_pos_right (lt_add_one _) hs_pos
  exact (habs_le.trans hbound).trans_lt hstrict

/-- For every `a ≥ 2`, `liouvillePrimeConst a` is transcendental over `ℚ`. -/
theorem transcendental_rat_liouvillePrimeConst {a : ℕ} (ha : 2 ≤ a) :
    Transcendental ℚ (liouvillePrimeConst a) := by
  intro hξ
  set n : ℕ := (minpoly ℚ (liouvillePrimeConst a)).natDegree
  have hn_pos : 1 ≤ n := minpoly.natDegree_pos hξ.isIntegral
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    obtain ⟨q, hq⟩ := minpoly.natDegree_eq_one_iff.mp hn1
    exact irrational_liouvillePrimeConst ha ⟨q, by simpa only [eq_ratCast] using hq⟩
  obtain ⟨K, -, happrox⟩ := liouvillePrimeConst_rational_approx ha hn2
  have hfin := liouville_theorem_pairs hξ hn2 (ε := 1) zero_lt_one K
  let s : ℕ → ℕ := fun j ↦ a ^ ((n + j - 1) + Nat.factorial (n + j - 1))
  let r : ℕ → ℕ := fun j ↦
    ∑ k ∈ Finset.range (n + j - 1),
      (s j / a ^ ((k + 1) + Nat.factorial (k + 1))) * Nat.nth Nat.Prime k
  let φ : ℕ → ℤ × ℕ := fun j ↦ ((r j : ℤ), s j)
  obtain ⟨B, hB⟩ := (hfin.image Prod.snd).bddAbove
  set j : ℕ := B + 1
  have hj1 : 1 ≤ j := by omega
  have hs_pos : 0 < s j := pow_pos (by omega) _
  have hpow : (s j : ℝ) ^ ((n : ℝ) + 1) = (s j : ℝ) ^ (n + 1) := by
    rw [← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast]
  have hmem : φ j ∈
      {pq : ℤ × ℕ | 0 < pq.2 ∧
        |liouvillePrimeConst a - (pq.1 : ℝ) / (pq.2 : ℝ)| <
          K / (pq.2 : ℝ) ^ ((n : ℝ) + 1)} := by
    rw [Set.mem_ofPred_eq]
    refine ⟨hs_pos, ?_⟩
    dsimp only [φ]
    rw [Int.cast_natCast, hpow]
    simpa only [s, r, Nat.cast_pow] using happrox j hj1
  have hs_le_B : s j ≤ B := hB ⟨φ j, hmem, rfl⟩
  have hlt_pow : (n + j - 1) + Nat.factorial (n + j - 1) < s j :=
    Nat.lt_pow_self (by omega : 1 < a)
  have hj_le : B < n + j - 1 := by omega
  omega

/-- For every `a ≥ 2`, `liouvillePrimeConst a` is transcendental over `ℤ`. -/
theorem transcendental_int_liouvillePrimeConst {a : ℕ} (ha : 2 ≤ a) :
    Transcendental ℤ (liouvillePrimeConst a) :=
  (transcendental_rat_iff_int _).mp (transcendental_rat_liouvillePrimeConst ha)

end IrrationalityAndTranscendence

section TheoremOne

/-- Transcendence and prime-representing identities for `liouvillePrimeConst a` when `a ≥ 2`:
`liouvillePrimeConst a` is transcendental over both `ℚ` and `ℤ`, satisfies
`p_1 = ⌊a ^ 2 * μ⌋`, and generates `p_n` for all `n ≥ 2` via
`p_n = ⌊a ^ (n + n!) * μ⌋ - a ^ (1 + n! - (n - 1)!) * ⌊a ^ ((n - 1) + (n - 1)!) * μ⌋`. -/
theorem theorem_one {a : ℕ} (ha : 2 ≤ a) :
    Transcendental ℚ (liouvillePrimeConst a) ∧
      Transcendental ℤ (liouvillePrimeConst a) ∧
      (Nat.nth Nat.Prime 0 : ℤ) = ⌊(a : ℝ) ^ 2 * liouvillePrimeConst a⌋ ∧
      ∀ n, 2 ≤ n →
        (Nat.nth Nat.Prime (n - 1) : ℤ) =
          ⌊(a : ℝ) ^ (n + Nat.factorial n) * liouvillePrimeConst a⌋ -
            (a : ℤ) ^ (1 + Nat.factorial n - Nat.factorial (n - 1)) *
              ⌊(a : ℝ) ^ ((n - 1) + Nat.factorial (n - 1)) * liouvillePrimeConst a⌋ :=
  ⟨transcendental_rat_liouvillePrimeConst ha,
    transcendental_int_liouvillePrimeConst ha,
    liouvillePrimeConst_floor_one ha,
    fun _ hn ↦ liouvillePrimeConst_prime_recurrence ha hn⟩

/-- Integer-base transcendence and prime-representing identities for `a : ℤ` with `a ≥ 2`:
`liouvillePrimeConst a.toNat` (which equals `∑_{k = 1}^∞ p_k / a ^ (k + k!)`) is transcendental
over both `ℚ` and `ℤ`, satisfies `p_1 = ⌊a ^ 2 * μ⌋`, and generates `p_n` for all `n ≥ 2` via
`p_n = ⌊a ^ (n + n!) * μ⌋ - a ^ (1 + n! - (n - 1)!) * ⌊a ^ ((n - 1) + (n - 1)!) * μ⌋`. -/
theorem theorem_one_int {a : ℤ} (ha : 2 ≤ a) :
    Transcendental ℚ (liouvillePrimeConst a.toNat) ∧
      Transcendental ℤ (liouvillePrimeConst a.toNat) ∧
      (Nat.nth Nat.Prime 0 : ℤ) = ⌊(a : ℝ) ^ 2 * liouvillePrimeConst a.toNat⌋ ∧
      ∀ n, 2 ≤ n →
        (Nat.nth Nat.Prime (n - 1) : ℤ) =
          ⌊(a : ℝ) ^ (n + Nat.factorial n) * liouvillePrimeConst a.toNat⌋ -
            a ^ (1 + Nat.factorial n - Nat.factorial (n - 1)) *
              ⌊(a : ℝ) ^ ((n - 1) + Nat.factorial (n - 1)) * liouvillePrimeConst a.toNat⌋ := by
  have ha_nonneg : 0 ≤ a := by omega
  have ha_nat : 2 ≤ a.toNat := by omega
  have ha_int : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha_nonneg
  have ha_real : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast ha_int
  simpa only [ha_int, ha_real] using theorem_one ha_nat

end TheoremOne

end Papers.arxiv_2012_11750
