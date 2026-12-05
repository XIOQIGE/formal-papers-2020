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
# Roth-Type Transcendental Prime-Representing Constants (`arXiv:2012.11750v2`, Theorem 2)

Formalization of Theorem 2 from Juan Luis Varona, *A Couple of Transcendental
Prime-Representing Constants* (`main.tex`, `arXiv:2012.11750v2`):

1. **Definition and series connection**:
   `rothPrimeConst a m = ∑' k, p_{k+1} / a ^ ((k+1) + m^(k+1))`
   expressed via `primeSeries (fun k ↦ a ^ (k + m ^ k))` (`rothPrimeConst_eq_primeSeries`) and its
   integer-exponent form (`rothPrimeConst_toNat`).
2. **Prime-representing properties (`a ≥ 2, m ≥ 2`)**: base case `rothPrimeConst_floor_one` and
   recurrence `rothPrimeConst_prime_recurrence`, proved from the Preliminary Lemma via
   `powMulPowPow_growth` and `powMulPowPow_dvd`.
3. **Irrationality, rational tail approximation, and transcendence (`a ≥ 2, m ≥ 3`)**:
   - `irrational_rothPrimeConst` (valid for all `a ≥ 2, m ≥ 2`) via
     `irrational_primeSeries_of_tail_lt`;
   - `rothPrimeConst_tail_approx` bounding `|rothPrimeConst a m - r_j / s_j|` by
     `1 / ((a ^ (m ^ j)) ^ m - 1)`;
   - Proof-body note formalization for `main.tex` line 344 at `m = 3, j = 2`
     (`roth_proof_exponent_two_three_lt`, `roth_proof_step_two_three_false`), together with the
     valid exponent bounds `roth_proof_exponent_le` (`m ≥ 3, j ≥ 3`) and
     `roth_proof_exponent_le_of_four_le` (`m ≥ 4, j ≥ 2`);
   - Strict approximation bound `rothPrimeConst_approx_bound` (`j ≥ 3`) with exponent `2 + 1 / 4`,
     yielding transcendence over `ℚ` and `ℤ` via `roth_theorem_pairs`
     (`transcendental_rat_rothPrimeConst`, `transcendental_int_rothPrimeConst`), and the bundled
     theorems `theorem_two` (`ℕ` parameters) and `theorem_two_int` (`ℤ` parameters).

## Main declarations

- `Papers.arxiv_2012_11750.rothPrimeConst`, `Papers.arxiv_2012_11750.rothPrimeConst_def`,
  `Papers.arxiv_2012_11750.rothPrimeConst_eq_primeSeries`,
  `Papers.arxiv_2012_11750.rothPrimeConst_toNat`
- `Papers.arxiv_2012_11750.rothPrimeConst_floor_one`,
  `Papers.arxiv_2012_11750.rothPrimeConst_prime_recurrence`
- `Papers.arxiv_2012_11750.irrational_rothPrimeConst`,
  `Papers.arxiv_2012_11750.rothPrimeConst_tail_approx`
- `Papers.arxiv_2012_11750.roth_proof_exponent_two_three_lt`,
  `Papers.arxiv_2012_11750.roth_proof_step_two_three_false`,
  `Papers.arxiv_2012_11750.roth_proof_exponent_le`,
  `Papers.arxiv_2012_11750.roth_proof_exponent_le_of_four_le`
- `Papers.arxiv_2012_11750.rothPrimeConst_approx_bound`,
  `Papers.arxiv_2012_11750.transcendental_rat_rothPrimeConst`,
  `Papers.arxiv_2012_11750.transcendental_int_rothPrimeConst`
- `Papers.arxiv_2012_11750.theorem_two`, `Papers.arxiv_2012_11750.theorem_two_int`

## Source correspondence

All references are to `main.tex` (`arXiv:2012.11750v2`):
- Section 1, Theorem 2 (Eq. (4), lines 170–183):
  `Papers.arxiv_2012_11750.rothPrimeConst`, `Papers.arxiv_2012_11750.rothPrimeConst_floor_one`,
  `Papers.arxiv_2012_11750.rothPrimeConst_prime_recurrence`, `Papers.arxiv_2012_11750.theorem_two`,
  `Papers.arxiv_2012_11750.theorem_two_int`.
- Section 3, Proof of Theorem 2 (lines 320–355):
  `Papers.arxiv_2012_11750.irrational_rothPrimeConst`,
  `Papers.arxiv_2012_11750.rothPrimeConst_tail_approx`,
  `Papers.arxiv_2012_11750.roth_proof_exponent_le`,
  `Papers.arxiv_2012_11750.rothPrimeConst_approx_bound`,
  `Papers.arxiv_2012_11750.transcendental_rat_rothPrimeConst`,
  `Papers.arxiv_2012_11750.transcendental_int_rothPrimeConst`.

## Formalization notes

- In the proof of Theorem 2 (`main.tex` line 344), it is stated that `j + m ^ j ≥ 2 * j * m`
  holds for all `j ≥ 2` and `m ≥ 3`, and consequently `(s_j / a ^ j) ^ m ≥ s_j ^ (m - 1 / 2)`.
  At `m = 3, j = 2`, we have `2 + 3 ^ 2 = 11 < 12 = 2 * 2 * 3`
  (`Papers.arxiv_2012_11750.roth_proof_exponent_two_three_lt`), and for every `a ≥ 2`,
  `((a : ℝ) ^ (3 ^ 2)) ^ 3 < ((a : ℝ) ^ (2 + 3 ^ 2)) ^ ((3 : ℝ) - 1 / 2)`
  (`roth_proof_step_two_three_false`). The inequality `2 * j * m ≤ j + m ^ j`
  holds for all `m ≥ 3, j ≥ 3` (`Papers.arxiv_2012_11750.roth_proof_exponent_le`) and for all
  `m ≥ 4, j ≥ 2` (`Papers.arxiv_2012_11750.roth_proof_exponent_le_of_four_le`). Restricting the
  proof to `j ≥ 3` (`Papers.arxiv_2012_11750.rothPrimeConst_approx_bound`) still produces infinitely
  many rational approximations, so the statement of Theorem 2 remains valid.
-/

@[expose] public section

namespace Papers.arxiv_2012_11750

section Definition

/-- The Roth-type prime-representing constant `∑_{k = 1}^∞ p_k / a ^ (k + m ^ k)`, indexed over
`k : ℕ` from `0` as `Nat.nth Nat.Prime k / (a : ℝ) ^ ((k + 1) + m ^ (k + 1))`. -/
noncomputable def rothPrimeConst (a m : ℕ) : ℝ :=
  ∑' k : ℕ, (Nat.nth Nat.Prime k : ℝ) / (a : ℝ) ^ ((k + 1) + m ^ (k + 1))

/-- Defining series formula for `Papers.arxiv_2012_11750.rothPrimeConst`. -/
theorem rothPrimeConst_def (a m : ℕ) :
    rothPrimeConst a m =
      ∑' k : ℕ, (Nat.nth Nat.Prime k : ℝ) / (a : ℝ) ^ ((k + 1) + m ^ (k + 1)) := rfl

/-- Expression of `rothPrimeConst a m` as `primeSeries (fun k ↦ a ^ (k + m ^ k))`. -/
theorem rothPrimeConst_eq_primeSeries (a m : ℕ) :
    rothPrimeConst a m = primeSeries (fun k ↦ a ^ (k + m ^ k)) := by
  simp only [rothPrimeConst_def, primeSeries_def]
  refine tsum_congr fun k ↦ ?_
  push_cast
  rfl

/-- Agreement between `rothPrimeConst a.toNat m.toNat` and the integer-exponent series for
nonnegative integers `a, m : ℤ`. -/
theorem rothPrimeConst_toNat {a m : ℤ} (ha : 0 ≤ a) (hm : 0 ≤ m) :
    rothPrimeConst a.toNat m.toNat =
      ∑' k : ℕ, (Nat.nth Nat.Prime k : ℝ) / (a : ℝ) ^ ((k + 1 : ℤ) + m ^ (k + 1)) := by
  rw [rothPrimeConst_def]
  refine tsum_congr fun k ↦ ?_
  have ha_cast : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast Int.toNat_of_nonneg ha
  have hm_cast : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm
  have hexp : ((k + 1 : ℤ) + m ^ (k + 1)) = (((k + 1) + m.toNat ^ (k + 1) : ℕ) : ℤ) := by
    conv_lhs => rw [← hm_cast]
    push_cast
    rfl
  rw [ha_cast, hexp, zpow_natCast]

end Definition

section Helpers

private lemma rothScale_pos {a m : ℕ} (ha : 2 ≤ a) (k : ℕ) : 0 < a ^ (k + m ^ k) :=
  pow_pos (by omega) _

private lemma rothScale_growth {a m k : ℕ} (ha : 2 ≤ a) (hm : 2 ≤ m) (hk : 2 ≤ k) :
    2 ^ (k + 1) * a ^ ((k - 1) + m ^ (k - 1)) ≤ a ^ (k + m ^ k) := by
  have h := powMulPowPow_growth ha ha hm hk
  simpa only [← pow_add] using h

private lemma rothScale_dvd {a m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) :
    a ^ ((k - 1) + m ^ (k - 1)) ∣ a ^ (k + m ^ k) := by
  have h := powMulPowPow_dvd (r := a) (a := a) (m := m) hm hk
  simpa only [← pow_add] using h

private lemma summable_rothPrimeConst {a m : ℕ} (ha : 2 ≤ a) (hm : 2 ≤ m) :
    Summable (fun k : ℕ ↦ (Nat.nth Nat.Prime k : ℝ) / (a : ℝ) ^ ((k + 1) + m ^ (k + 1))) := by
  have h := summable_primeSeries_of_ge_two_pow_mul (f := fun k ↦ a ^ (k + m ^ k))
    (rothScale_pos ha 1) (fun _ hk ↦ rothScale_growth ha hm hk)
  simpa only [Nat.cast_pow] using h

private lemma two_mul_le_two_pow {j : ℕ} (hj : 2 ≤ j) : 2 * j ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 2 ≤ 2 ^ k := by
      have hle : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      omega
    calc
      2 * (k + 1) = 2 * k + 2 := by ring
      _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add ih hpow
      _ = 2 ^ (k + 1) := by rw [pow_succ, mul_two]

private lemma exp_gap_le {m j : ℕ} (hm : 2 ≤ m) (hj : 2 ≤ j) (t : ℕ) :
    (j + m ^ j) + (j + t) ≤ m ^ (j + t + 1) := by
  induction t with
  | zero =>
    have h2j : 2 * j ≤ m ^ j :=
      le_trans (two_mul_le_two_pow hj) (Nat.pow_le_pow_left hm j)
    calc
      (j + m ^ j) + (j + 0) = 2 * j + m ^ j := by omega
      _ ≤ m ^ j + m ^ j := Nat.add_le_add_right h2j _
      _ = 2 * m ^ j := by ring
      _ ≤ m * m ^ j := Nat.mul_le_mul_right _ hm
      _ = m ^ (j + 0 + 1) := by rw [add_zero, pow_succ']
  | succ t ih =>
    have hpos : 1 ≤ m ^ (j + t + 1) := Nat.one_le_pow _ _ (by omega)
    calc
      (j + m ^ j) + (j + (t + 1)) = ((j + m ^ j) + (j + t)) + 1 := by omega
      _ ≤ m ^ (j + t + 1) + m ^ (j + t + 1) := Nat.add_le_add ih hpos
      _ = 2 * m ^ (j + t + 1) := by ring
      _ ≤ m * m ^ (j + t + 1) := Nat.mul_le_mul_right _ hm
      _ = m ^ (j + (t + 1) + 1) := by
        have hexp : j + (t + 1) + 1 = (j + t + 1) + 1 := by omega
        rw [← pow_succ', ← hexp]

private lemma mul_le_pow_succ {m : ℕ} (hm : 2 ≤ m) (t : ℕ) : m * (t + 1) ≤ m ^ (t + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hpow : m ≤ m ^ (t + 1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ m) (Nat.succ_pos t)
    calc
      m * (t + 1 + 1) = m * (t + 1) + m := by ring
      _ ≤ m ^ (t + 1) + m ^ (t + 1) := Nat.add_le_add ih hpow
      _ = 2 * m ^ (t + 1) := by ring
      _ ≤ m * m ^ (t + 1) := Nat.mul_le_mul_right _ hm
      _ = m ^ (t + 1 + 1) := (pow_succ' _ _).symm

end Helpers

section PrimeRepresenting

/-- Base case `p_1 = ⌊a ^ (1 + m) * rothPrimeConst a m⌋` for all `a ≥ 2` and `m ≥ 2`. -/
theorem rothPrimeConst_floor_one {a m : ℕ} (ha : 2 ≤ a) (hm : 2 ≤ m) :
    (Nat.nth Nat.Prime 0 : ℤ) = ⌊(a : ℝ) ^ (1 + m) * rothPrimeConst a m⌋ := by
  have hfloor := primeSeries_floor_one (f := fun k ↦ a ^ (k + m ^ k))
    (rothScale_pos ha 1) (fun _ hk ↦ rothScale_growth ha hm hk)
  rw [← rothPrimeConst_eq_primeSeries] at hfloor
  simpa only [pow_one, Nat.cast_pow] using hfloor

/-- Prime recurrence for `rothPrimeConst a m` valid for all `a ≥ 2`, `m ≥ 2`, and `n ≥ 2`. -/
theorem rothPrimeConst_prime_recurrence {a m : ℕ} (ha : 2 ≤ a) (hm : 2 ≤ m)
    {n : ℕ} (hn : 2 ≤ n) :
    (Nat.nth Nat.Prime (n - 1) : ℤ) =
      ⌊(a : ℝ) ^ (n + m ^ n) * rothPrimeConst a m⌋ -
        (a : ℤ) ^ (1 + m ^ n - m ^ (n - 1)) *
          ⌊(a : ℝ) ^ ((n - 1) + m ^ (n - 1)) * rothPrimeConst a m⌋ := by
  let f : ℕ → ℕ := fun k ↦ a ^ (k + m ^ k)
  have hrec := primeSeries_recurrence (f := f) (rothScale_pos ha 1)
    (fun _ hk ↦ rothScale_growth ha hm hk)
    (fun _ hk ↦ rothScale_dvd (by omega : 1 ≤ m) hk) hn
  rw [← rothPrimeConst_eq_primeSeries] at hrec
  have hpow_le : m ^ (n - 1) ≤ m ^ n :=
    Nat.pow_le_pow_right (by omega : 1 ≤ m) (by omega : n - 1 ≤ n)
  have hexp : n + m ^ n = (1 + m ^ n - m ^ (n - 1)) + ((n - 1) + m ^ (n - 1)) := by omega
  have hdiv : f n / f (n - 1) = a ^ (1 + m ^ n - m ^ (n - 1)) := by
    have hsplit : f n = a ^ (1 + m ^ n - m ^ (n - 1)) * f (n - 1) := by
      dsimp only [f]
      rw [hexp, pow_add]
    rw [hsplit]
    exact Nat.mul_div_left _ (rothScale_pos ha (n - 1))
  rw [hdiv] at hrec
  simpa only [f, Nat.cast_pow] using hrec

end PrimeRepresenting

section IrrationalityAndApproximation

/-- Irrationality of `rothPrimeConst a m` for all `a ≥ 2` and `m ≥ 2`, proved from
`irrational_primeSeries_of_tail_lt`. -/
theorem irrational_rothPrimeConst {a m : ℕ} (ha : 2 ≤ a) (hm : 2 ≤ m) :
    Irrational (rothPrimeConst a m) := by
  rw [rothPrimeConst_eq_primeSeries]
  let f : ℕ → ℕ := fun k ↦ a ^ (k + m ^ k)
  refine irrational_primeSeries_of_tail_lt (f := f) (fun k _ ↦ rothScale_pos ha k)
    (fun _ hk ↦ rothScale_dvd (by omega : 1 ≤ m) hk)
    (by simpa only [f, Nat.cast_pow] using summable_rothPrimeConst ha hm) ?_
  intro M
  refine ⟨M + 2, by omega, ?_⟩
  set j : ℕ := M + 2
  have hj2 : 2 ≤ j := by omega
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have ha_ge2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hterm_le : ∀ t : ℕ,
      (f j : ℝ) * ((Nat.nth Nat.Prime (j + t) : ℝ) / (f (j + t + 1) : ℝ)) ≤
        (1 / (2 : ℝ) ^ j) * (1 / 2 : ℝ) ^ t := by
    intro t
    have hp_nat : Nat.nth Nat.Prime (j + t) ≤ a ^ (j + t + 1) :=
      le_trans (nth_prime_le_two_pow (j + t)) (Nat.pow_le_pow_left ha _)
    have hp : (Nat.nth Nat.Prime (j + t) : ℝ) ≤ (a : ℝ) ^ (j + t + 1) := by
      exact_mod_cast hp_nat
    have hgap : (j + m ^ j) + (j + t) ≤ m ^ (j + t + 1) := exp_gap_le hm hj2 t
    have hpow_le : (a : ℝ) ^ (j + m ^ j) * (a : ℝ) ^ (j + t) ≤ (a : ℝ) ^ (m ^ (j + t + 1)) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by linarith) hgap
    have h2pow : (2 : ℝ) ^ (j + t) ≤ (a : ℝ) ^ (j + t) := pow_le_pow_left₀ (by norm_num) ha_ge2 _
    have hfj_eq : (f j : ℝ) = (a : ℝ) ^ (j + m ^ j) := by simp only [f, Nat.cast_pow]
    have hfj1_eq : (f (j + t + 1) : ℝ) = (a : ℝ) ^ (j + t + 1) * (a : ℝ) ^ (m ^ (j + t + 1)) := by
      dsimp only [f]
      rw [pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    have hden_pos : (0 : ℝ) < (a : ℝ) ^ (j + t + 1) * (a : ℝ) ^ (m ^ (j + t + 1)) := by positivity
    rw [hfj_eq, hfj1_eq]
    calc
      (a : ℝ) ^ (j + m ^ j) * ((Nat.nth Nat.Prime (j + t) : ℝ) /
          ((a : ℝ) ^ (j + t + 1) * (a : ℝ) ^ (m ^ (j + t + 1))))
        ≤ (a : ℝ) ^ (j + m ^ j) * ((a : ℝ) ^ (j + t + 1) /
            ((a : ℝ) ^ (j + t + 1) * (a : ℝ) ^ (m ^ (j + t + 1)))) := by gcongr
      _ = (a : ℝ) ^ (j + m ^ j) / (a : ℝ) ^ (m ^ (j + t + 1)) := by
          field_simp
      _ ≤ 1 / (a : ℝ) ^ (j + t) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
      _ ≤ 1 / (2 : ℝ) ^ (j + t) := by gcongr
      _ = (1 / (2 : ℝ) ^ j) * (1 / 2 : ℝ) ^ t := by
          rw [pow_add, one_div_pow]
          ring
  have hsum_lhs : Summable
      (fun t : ℕ ↦ (f j : ℝ) * ((Nat.nth Nat.Prime (j + t) : ℝ) / (f (j + t + 1) : ℝ))) := by
    have hshift : Summable (fun t : ℕ ↦
        (Nat.nth Nat.Prime (t + j) : ℝ) / (f (t + j + 1) : ℝ)) := by
      have h0 : Summable (fun k : ℕ ↦ (Nat.nth Nat.Prime k : ℝ) / (f (k + 1) : ℝ)) := by
        simpa only [f, Nat.cast_pow] using summable_rothPrimeConst ha hm
      exact (summable_nat_add_iff j).mpr h0
    simpa only [add_comm _ j] using hshift.mul_left (f j : ℝ)
  have hmaj : Summable (fun t : ℕ ↦ (1 / (2 : ℝ) ^ j) * (1 / 2 : ℝ) ^ t) :=
    summable_geometric_two.mul_left _
  have htsum_le : ∑' t : ℕ, (f j : ℝ) * ((Nat.nth Nat.Prime (j + t) : ℝ) / (f (j + t + 1) : ℝ)) ≤
      1 / (2 : ℝ) ^ (M + 1) := by
    calc
      ∑' t : ℕ, (f j : ℝ) * ((Nat.nth Nat.Prime (j + t) : ℝ) / (f (j + t + 1) : ℝ))
        ≤ ∑' t : ℕ, (1 / (2 : ℝ) ^ j) * (1 / 2 : ℝ) ^ t := hsum_lhs.tsum_le_tsum hterm_le hmaj
      _ = (1 / (2 : ℝ) ^ j) * ∑' t : ℕ, (1 / 2 : ℝ) ^ t := tsum_mul_left
      _ = 1 / (2 : ℝ) ^ (M + 1) := by
        rw [tsum_geometric_two, show j = (M + 1) + 1 by omega, pow_succ]
        ring
  have hlt_pow : ((M : ℝ) + 1) < (2 : ℝ) ^ (M + 1) := by
    exact_mod_cast Nat.lt_two_pow_self (n := M + 1)
  have hdiv_lt : 1 / (2 : ℝ) ^ (M + 1) < 1 / ((M : ℝ) + 1) :=
    one_div_lt_one_div_of_lt (by positivity) hlt_pow
  exact htsum_le.trans_lt hdiv_lt

/-- Tail approximation bound for `rothPrimeConst a m`: for `a ≥ 2`, `m ≥ 3`, and `j ≥ 1`, the
partial-sum rational approximation `r_j / s_j` with `s_j = a ^ (j + m ^ j)` satisfies
`|rothPrimeConst a m - r_j / s_j| ≤ 1 / ((a ^ (m ^ j)) ^ m - 1)`. -/
theorem rothPrimeConst_tail_approx {a m j : ℕ} (ha : 2 ≤ a) (hm : 3 ≤ m) (hj : 1 ≤ j) :
    |rothPrimeConst a m -
        ((∑ k ∈ Finset.range j,
            (a ^ (j + m ^ j) / a ^ ((k + 1) + m ^ (k + 1))) * Nat.nth Nat.Prime k : ℕ) : ℝ) /
          (a : ℝ) ^ (j + m ^ j)| ≤
      1 / (((a : ℝ) ^ (m ^ j)) ^ m - 1) := by
  let f : ℕ → ℕ := fun k ↦ a ^ (k + m ^ k)
  have hsum : Summable (fun k : ℕ ↦ (Nat.nth Nat.Prime k : ℝ) / (f (k + 1) : ℝ)) := by
    simpa only [f, Nat.cast_pow] using summable_rothPrimeConst ha (by omega : 2 ≤ m)
  have hdvd : ∀ k, 1 ≤ k → k ≤ j → f k ∣ f j := fun k hk1 hkj ↦
    dvd_of_dvd_succ (fun _ hk ↦ rothScale_dvd (by omega : 1 ≤ m) hk) hk1 hkj
  have heq := abs_primeSeries_sub_div_eq_tail (f := f) hj (fun k _ ↦ rothScale_pos ha k) hdvd hsum
  rw [← rothPrimeConst_eq_primeSeries] at heq
  have hf_cast : (f j : ℝ) = (a : ℝ) ^ (j + m ^ j) := by simp only [f, Nat.cast_pow]
  rw [hf_cast] at heq
  rw [heq]
  set x : ℝ := 1 / ((a : ℝ) ^ (m ^ j)) ^ m
  have ha_ge2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hm_ge1 : 1 ≤ m := by omega
  have hmj_pos : 1 ≤ m ^ j := Nat.one_le_pow _ _ hm_ge1
  have hbase_gt1 : (1 : ℝ) < ((a : ℝ) ^ (m ^ j)) ^ m := by
    have h2pow : (2 : ℝ) ^ m ≤ ((a : ℝ) ^ (m ^ j)) ^ m := by
      have h1 : (2 : ℝ) ≤ (a : ℝ) ^ (m ^ j) := by
        calc
          (2 : ℝ) ≤ (a : ℝ) := ha_ge2
          _ = (a : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (a : ℝ) ^ (m ^ j) := pow_le_pow_right₀ (by linarith) hmj_pos
      exact pow_le_pow_left₀ (by norm_num) h1 m
    have h8 : (1 : ℝ) < (2 : ℝ) ^ m := by
      have : (2 : ℝ) ^ 1 < (2 : ℝ) ^ m := pow_lt_pow_right₀ (by norm_num) (by omega)
      linarith
    linarith
  have hx_nonneg : 0 ≤ x := by positivity
  have hx_lt1 : x < 1 := by
    dsimp [x]
    rw [div_lt_one (by linarith)]
    exact hbase_gt1
  have hterm_le : ∀ t : ℕ,
      (Nat.nth Nat.Prime (j + t) : ℝ) / (f (j + t + 1) : ℝ) ≤ x * x ^ t := by
    intro t
    have hp_nat : Nat.nth Nat.Prime (j + t) ≤ a ^ (j + t + 1) :=
      le_trans (nth_prime_le_two_pow (j + t)) (Nat.pow_le_pow_left ha _)
    have hp : (Nat.nth Nat.Prime (j + t) : ℝ) ≤ (a : ℝ) ^ (j + t + 1) := by exact_mod_cast hp_nat
    have hexp_mul : m ^ j * (m * (t + 1)) ≤ m ^ (j + t + 1) := by
      have hm2 : 2 ≤ m := by omega
      have hmul := mul_le_pow_succ hm2 t
      calc
        m ^ j * (m * (t + 1)) ≤ m ^ j * m ^ (t + 1) := Nat.mul_le_mul_left _ hmul
        _ = m ^ (j + (t + 1)) := (pow_add _ _ _).symm
        _ = m ^ (j + t + 1) := by ring_nf
    have hpow_le : (((a : ℝ) ^ (m ^ j)) ^ m) ^ (t + 1) ≤ (a : ℝ) ^ (m ^ (j + t + 1)) := by
      rw [← pow_mul, ← pow_mul]
      exact pow_le_pow_right₀ (by linarith) hexp_mul
    have hf1_eq : (f (j + t + 1) : ℝ) = (a : ℝ) ^ (j + t + 1) * (a : ℝ) ^ (m ^ (j + t + 1)) := by
      dsimp only [f]
      rw [pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    rw [hf1_eq]
    calc
      (Nat.nth Nat.Prime (j + t) : ℝ) /
          ((a : ℝ) ^ (j + t + 1) * (a : ℝ) ^ (m ^ (j + t + 1)))
        ≤ (a : ℝ) ^ (j + t + 1) /
            ((a : ℝ) ^ (j + t + 1) * (a : ℝ) ^ (m ^ (j + t + 1))) := by gcongr
      _ = 1 / (a : ℝ) ^ (m ^ (j + t + 1)) := by
          have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith
          field_simp
      _ ≤ 1 / (((a : ℝ) ^ (m ^ j)) ^ m) ^ (t + 1) :=
          one_div_le_one_div_of_le (by positivity) hpow_le
      _ = x ^ (t + 1) := by
          dsimp [x]
          rw [one_div_pow]
      _ = x * x ^ t := pow_succ' x t
  have htail_sum :
      Summable (fun t : ℕ ↦ (Nat.nth Nat.Prime (j + t) : ℝ) / (f (j + t + 1) : ℝ)) := by
    simpa only [add_comm _ j] using (summable_nat_add_iff j).mpr hsum
  have hmaj_sum : Summable (fun t : ℕ ↦ x * x ^ t) :=
    (summable_geometric_of_lt_one hx_nonneg hx_lt1).mul_left x
  calc
    ∑' t : ℕ, (Nat.nth Nat.Prime (j + t) : ℝ) / (f (j + t + 1) : ℝ)
      ≤ ∑' t : ℕ, x * x ^ t := htail_sum.tsum_le_tsum hterm_le hmaj_sum
    _ = x * ∑' t : ℕ, x ^ t := tsum_mul_left
    _ = x * (1 - x)⁻¹ := by rw [tsum_geometric_of_lt_one hx_nonneg hx_lt1]
    _ = 1 / (((a : ℝ) ^ (m ^ j)) ^ m - 1) := by
        dsimp [x]
        have hne1 : (((a : ℝ) ^ (m ^ j)) ^ m : ℝ) ≠ 0 := by linarith
        have hne2 : (((a : ℝ) ^ (m ^ j)) ^ m : ℝ) - 1 ≠ 0 := by linarith
        field_simp

/-- Exponent witness at `m = 3, j = 2` showing `j + m ^ j < 2 * j * m`:
`2 + 3 ^ 2 = 11 < 12 = 2 * 2 * 3`. -/
theorem roth_proof_exponent_two_three_lt : (2 + 3 ^ 2 : ℕ) < 2 * 2 * 3 := by
  norm_num

/-- Witness at `m = 3, j = 2` showing
`((a : ℝ) ^ (3 ^ 2)) ^ 3 < ((a : ℝ) ^ (2 + 3 ^ 2)) ^ ((3 : ℝ) - 1 / 2)` for every `a ≥ 2`. -/
theorem roth_proof_step_two_three_false {a : ℕ} (ha : 2 ≤ a) :
    ((a : ℝ) ^ (3 ^ 2)) ^ 3 < ((a : ℝ) ^ (2 + 3 ^ 2)) ^ ((3 : ℝ) - 1 / 2) := by
  have ha1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 1 < a)
  have hlhs : ((a : ℝ) ^ (3 ^ 2)) ^ 3 = (a : ℝ) ^ (27 : ℝ) := by
    rw [← pow_mul, ← Real.rpow_natCast]
    norm_num
  have hrhs : ((a : ℝ) ^ (2 + 3 ^ 2)) ^ ((3 : ℝ) - 1 / 2) = (a : ℝ) ^ (55 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hlhs, hrhs]
  exact Real.rpow_lt_rpow_of_exponent_lt ha1 (by norm_num)

/-- Corrected exponent inequality `2 * j * m ≤ j + m ^ j` for `m ≥ 3` and `j ≥ 3`. -/
theorem roth_proof_exponent_le {m j : ℕ} (hm : 3 ≤ m) (hj : 3 ≤ j) :
    2 * j * m ≤ j + m ^ j := by
  suffices h : 2 * j * m ≤ m ^ j by omega
  induction j, hj using Nat.le_induction with
  | base =>
    have h6 : 6 ≤ m ^ 2 := by
      have h9 : 9 ≤ m ^ 2 := by nlinarith
      omega
    calc
      2 * 3 * m = 6 * m := by ring
      _ ≤ m ^ 2 * m := Nat.mul_le_mul_right m h6
      _ = m ^ 3 := by ring
  | succ k hk ih =>
    calc
      2 * (k + 1) * m = 2 * k * m + 2 * m := by ring
      _ ≤ 2 * k * m + 2 * k * m := by
        refine Nat.add_le_add_left ?_ _
        nlinarith
      _ = 2 * (2 * k * m) := by ring
      _ ≤ 2 * m ^ k := Nat.mul_le_mul_left 2 ih
      _ ≤ m * m ^ k := Nat.mul_le_mul_right _ (by omega)
      _ = m ^ (k + 1) := (pow_succ' _ _).symm

/-- Exponent inequality `2 * j * m ≤ j + m ^ j` also holds from `j ≥ 2` whenever `m ≥ 4`. -/
theorem roth_proof_exponent_le_of_four_le {m j : ℕ} (hm : 4 ≤ m) (hj : 2 ≤ j) :
    2 * j * m ≤ j + m ^ j := by
  suffices h : 2 * j * m ≤ m ^ j by omega
  induction j, hj using Nat.le_induction with
  | base =>
    calc
      2 * 2 * m = 4 * m := by ring
      _ ≤ m * m := Nat.mul_le_mul_right m hm
      _ = m ^ 2 := by ring
  | succ k hk ih =>
    calc
      2 * (k + 1) * m = 2 * k * m + 2 * m := by ring
      _ ≤ 2 * k * m + 2 * k * m := by
        refine Nat.add_le_add_left ?_ _
        nlinarith
      _ = 2 * (2 * k * m) := by ring
      _ ≤ 2 * m ^ k := Nat.mul_le_mul_left 2 ih
      _ ≤ m * m ^ k := Nat.mul_le_mul_right _ (by omega)
      _ = m ^ (k + 1) := (pow_succ' _ _).symm

/-- Strict Roth-exponent approximation bound at exponent `2 + 1 / 4` for `a ≥ 2`, `m ≥ 3`, and
`j ≥ 3`. -/
theorem rothPrimeConst_approx_bound {a m j : ℕ} (ha : 2 ≤ a) (hm : 3 ≤ m) (hj : 3 ≤ j) :
    |rothPrimeConst a m -
        ((∑ k ∈ Finset.range j,
            (a ^ (j + m ^ j) / a ^ ((k + 1) + m ^ (k + 1))) * Nat.nth Nat.Prime k : ℕ) : ℝ) /
          (a : ℝ) ^ (j + m ^ j)| <
      1 / ((a : ℝ) ^ (j + m ^ j)) ^ ((2 : ℝ) + 1 / 4) := by
  have htail := rothPrimeConst_tail_approx ha hm (by omega : 1 ≤ j)
  set s : ℝ := (a : ℝ) ^ (j + m ^ j)
  have hs_ge16 : (16 : ℝ) ≤ s := by
    have hexp : 4 ≤ j + m ^ j := by
      have : 3 ^ 3 ≤ m ^ j := by
        calc
          3 ^ 3 ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) hj
          _ ≤ m ^ j := Nat.pow_le_pow_left hm j
      omega
    have hnat : 16 ≤ a ^ (j + m ^ j) := by
      calc
        16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (j + m ^ j) := Nat.pow_le_pow_right (by norm_num) hexp
        _ ≤ a ^ (j + m ^ j) := Nat.pow_le_pow_left ha _
    dsimp [s]
    exact_mod_cast hnat
  have hs_pos : 0 < s := by linarith
  have hs_gt1 : 1 < s := by linarith
  have hs_qtr : (2 : ℝ) ≤ s ^ (1 / 4 : ℝ) := by
    have h16 : (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
      have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
      rw [this, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h16]
    exact Real.rpow_le_rpow (by norm_num) hs_ge16 (by norm_num)
  have hs_94_gt1 : 1 < s ^ ((2 : ℝ) + 1 / 4) :=
    Real.one_lt_rpow hs_gt1 (by norm_num)
  have hs_94_pos : 0 < s ^ ((2 : ℝ) + 1 / 4) := by linarith
  have hstep1 : s ^ ((2 : ℝ) + 1 / 4) + 1 < s ^ ((2 : ℝ) + 1 / 2) := by
    calc
      s ^ ((2 : ℝ) + 1 / 4) + 1
        < s ^ ((2 : ℝ) + 1 / 4) + s ^ ((2 : ℝ) + 1 / 4) := by linarith
      _ = s ^ ((2 : ℝ) + 1 / 4) * 2 := by ring
      _ ≤ s ^ ((2 : ℝ) + 1 / 4) * s ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hs_qtr hs_94_pos.le
      _ = s ^ ((2 : ℝ) + 1 / 2) := by
          rw [← Real.rpow_add hs_pos]
          congr 1
          norm_num
  have hm_real : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hstep2 : s ^ ((2 : ℝ) + 1 / 2) ≤ s ^ ((m : ℝ) - 1 / 2) :=
    Real.rpow_le_rpow_of_exponent_le hs_gt1.le (by linarith)
  have hexp_main : ((j + m ^ j : ℕ) : ℝ) * ((m : ℝ) - 1 / 2) ≤ ((m * m ^ j : ℕ) : ℝ) := by
    have hnat : (j + m ^ j) * (2 * m - 1) ≤ 2 * m * m ^ j := by
      have hle := roth_proof_exponent_le hm hj
      zify [show 1 ≤ 2 * m by omega]
      have hle_z : (2 * j * m : ℤ) ≤ j + (m ^ j : ℤ) := by exact_mod_cast hle
      nlinarith
    have hreal : ((j + m ^ j : ℕ) : ℝ) * (2 * (m : ℝ) - 1) ≤ 2 * ((m * m ^ j : ℕ) : ℝ) := by
      have hcast : ((j + m ^ j : ℕ) : ℝ) * ((2 * m - 1 : ℕ) : ℝ) ≤ ((2 * m * m ^ j : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have hsub : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
        have h1 : 1 ≤ 2 * m := by omega
        rw [Nat.cast_sub h1]
        push_cast
        ring
      rw [hsub] at hcast
      rw [mul_assoc] at hcast
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcast
    linarith
  have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
  have hstep3 : s ^ ((m : ℝ) - 1 / 2) ≤ ((a : ℝ) ^ (m ^ j)) ^ m := by
    have hs_rpow : s = (a : ℝ) ^ ((j + m ^ j : ℕ) : ℝ) := by
      dsimp [s]
      rw [Real.rpow_natCast]
    have hrhs_rpow : ((a : ℝ) ^ (m ^ j)) ^ m = (a : ℝ) ^ ((m * m ^ j : ℕ) : ℝ) := by
      rw [← pow_mul, mul_comm (m ^ j) m, Real.rpow_natCast]
    rw [hs_rpow, ← Real.rpow_mul (by positivity), hrhs_rpow]
    exact Real.rpow_le_rpow_of_exponent_le ha_ge1 hexp_main
  have hden_lt : s ^ ((2 : ℝ) + 1 / 4) < ((a : ℝ) ^ (m ^ j)) ^ m - 1 := by linarith
  have hinv_lt : 1 / (((a : ℝ) ^ (m ^ j)) ^ m - 1) < 1 / s ^ ((2 : ℝ) + 1 / 4) :=
    one_div_lt_one_div_of_lt hs_94_pos hden_lt
  exact htail.trans_lt hinv_lt

end IrrationalityAndApproximation

section Transcendence

/-- Transcendence over `ℚ` of `rothPrimeConst a m` for all `a ≥ 2` and `m ≥ 3`, proved from
Roth's theorem (`roth_theorem_pairs`). -/
theorem transcendental_rat_rothPrimeConst {a m : ℕ} (ha : 2 ≤ a) (hm : 3 ≤ m) :
    Transcendental ℚ (rothPrimeConst a m) := by
  intro hAlg
  have hirr : Irrational (rothPrimeConst a m) := irrational_rothPrimeConst ha (by omega : 2 ≤ m)
  have hfin : {pq : ℤ × ℕ | 0 < pq.2 ∧
      |rothPrimeConst a m - (pq.1 : ℝ) / (pq.2 : ℝ)| <
        1 / (pq.2 : ℝ) ^ ((2 : ℝ) + 1 / 4)}.Finite :=
    roth_theorem_pairs hAlg hirr (by norm_num)
  let r : ℕ → ℕ := fun j ↦
    ∑ k ∈ Finset.range j,
      (a ^ (j + m ^ j) / a ^ ((k + 1) + m ^ (k + 1))) * Nat.nth Nat.Prime k
  let s : ℕ → ℕ := fun j ↦ a ^ (j + m ^ j)
  let φ : ℕ → ℤ × ℕ := fun t ↦ ((r (t + 3) : ℤ), s (t + 3))
  have hinj : Function.Injective φ := by
    intro t₁ t₂ h
    have hs_eq : s (t₁ + 3) = s (t₂ + 3) := congrArg Prod.snd h
    have hexp_eq : (t₁ + 3) + m ^ (t₁ + 3) = (t₂ + 3) + m ^ (t₂ + 3) :=
      Nat.pow_right_injective ha hs_eq
    have hmono : StrictMono (fun k : ℕ ↦ k + m ^ k) := by
      intro x y hxy
      have hpow : m ^ x ≤ m ^ y := Nat.pow_le_pow_right (by omega : 1 ≤ m) hxy.le
      dsimp only
      omega
    have ht_eq : t₁ + 3 = t₂ + 3 := hmono.injective hexp_eq
    omega
  have hsub : Set.range φ ⊆
      {pq : ℤ × ℕ | 0 < pq.2 ∧
        |rothPrimeConst a m - (pq.1 : ℝ) / (pq.2 : ℝ)| <
          1 / (pq.2 : ℝ) ^ ((2 : ℝ) + 1 / 4)} := by
    rintro _ ⟨t, rfl⟩
    refine ⟨pow_pos (by omega) _, ?_⟩
    have hbound := rothPrimeConst_approx_bound ha hm (by omega : 3 ≤ t + 3)
    simpa only [φ, r, s, Int.cast_natCast, Nat.cast_pow] using hbound
  exact (Set.infinite_range_of_injective hinj) (hfin.subset hsub)

/-- Transcendence over `ℤ` of `rothPrimeConst a m` for all `a ≥ 2` and `m ≥ 3`. -/
theorem transcendental_int_rothPrimeConst {a m : ℕ} (ha : 2 ≤ a) (hm : 3 ≤ m) :
    Transcendental ℤ (rothPrimeConst a m) :=
  (transcendental_rat_iff_int (rothPrimeConst a m)).mp (transcendental_rat_rothPrimeConst ha hm)

/-- Transcendence and prime-representing recurrence for `rothPrimeConst a m` (`a ≥ 2, m ≥ 3`,
natural-number parameters). -/
theorem theorem_two {a m : ℕ} (ha : 2 ≤ a) (hm : 3 ≤ m) :
    Transcendental ℤ (rothPrimeConst a m) ∧
      (Nat.nth Nat.Prime 0 : ℤ) = ⌊(a : ℝ) ^ (1 + m) * rothPrimeConst a m⌋ ∧
        ∀ n, 2 ≤ n →
          (Nat.nth Nat.Prime (n - 1) : ℤ) =
            ⌊(a : ℝ) ^ (n + m ^ n) * rothPrimeConst a m⌋ -
              (a : ℤ) ^ (1 + m ^ n - m ^ (n - 1)) *
                ⌊(a : ℝ) ^ ((n - 1) + m ^ (n - 1)) * rothPrimeConst a m⌋ :=
  ⟨transcendental_int_rothPrimeConst ha hm, rothPrimeConst_floor_one ha (by omega),
    fun _ hn ↦ rothPrimeConst_prime_recurrence ha (by omega) hn⟩

/-- Transcendence and prime-representing recurrence for `rothPrimeConst` with integer parameters
`a ≥ 2` and `m ≥ 3`. -/
theorem theorem_two_int {a m : ℤ} (ha : 2 ≤ a) (hm : 3 ≤ m) :
    Transcendental ℤ (rothPrimeConst a.toNat m.toNat) ∧
      (Nat.nth Nat.Prime 0 : ℤ) =
        ⌊(a : ℝ) ^ (1 + m) * rothPrimeConst a.toNat m.toNat⌋ ∧
        ∀ n : ℕ, 2 ≤ n →
          (Nat.nth Nat.Prime (n - 1) : ℤ) =
            ⌊(a : ℝ) ^ ((n : ℤ) + m ^ n) * rothPrimeConst a.toNat m.toNat⌋ -
              a ^ (1 + m ^ n - m ^ (n - 1)).toNat *
                ⌊(a : ℝ) ^ (((n - 1 : ℕ) : ℤ) + m ^ (n - 1)) *
                  rothPrimeConst a.toNat m.toNat⌋ := by
  have ha_nat : 2 ≤ a.toNat := by omega
  have hm_nat : 3 ≤ m.toNat := by omega
  obtain ⟨htrans, hfloor1, hrec⟩ := theorem_two ha_nat hm_nat
  have ha_castR : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
  have hm_castZ : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hpow1 : ((a.toNat : ℝ) ^ (1 + m.toNat)) = (a : ℝ) ^ (1 + m) := by
    rw [ha_castR, ← zpow_natCast, ← hm_castZ]
    push_cast
    rfl
  refine ⟨htrans, ?_, fun n hn ↦ ?_⟩
  · rwa [hpow1] at hfloor1
  · have hpow_n : ((a.toNat : ℝ) ^ (n + m.toNat ^ n)) = (a : ℝ) ^ ((n : ℤ) + m ^ n) := by
      rw [ha_castR, ← zpow_natCast, ← hm_castZ]
      push_cast
      rfl
    have hpow_pred :
        ((a.toNat : ℝ) ^ ((n - 1) + m.toNat ^ (n - 1))) =
          (a : ℝ) ^ (((n - 1 : ℕ) : ℤ) + m ^ (n - 1)) := by
      rw [ha_castR, ← zpow_natCast, ← hm_castZ]
      push_cast
      rfl
    have hpow_diff :
        (a.toNat : ℤ) ^ (1 + m.toNat ^ n - m.toNat ^ (n - 1)) =
          a ^ (1 + m ^ n - m ^ (n - 1)).toNat := by
      have ha_castZ : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
      have hle : m.toNat ^ (n - 1) ≤ m.toNat ^ n :=
        Nat.pow_le_pow_right (by omega : 1 ≤ m.toNat) (by omega : n - 1 ≤ n)
      have hexp_nat : 1 + m.toNat ^ n - m.toNat ^ (n - 1) = (1 + m ^ n - m ^ (n - 1)).toNat := by
        zify [show m.toNat ^ (n - 1) ≤ 1 + m.toNat ^ n by omega]
        conv_rhs => rw [← hm_castZ]
        have hnonneg : (0 : ℤ) ≤ 1 + (m.toNat : ℤ) ^ n - (m.toNat : ℤ) ^ (n - 1) := by
          have : (m.toNat : ℤ) ^ (n - 1) ≤ (m.toNat : ℤ) ^ n := by exact_mod_cast hle
          omega
        rw [Int.toNat_of_nonneg hnonneg]
      rw [ha_castZ, hexp_nat]
    have hrec_n := hrec n hn
    rwa [hpow_n, hpow_pred, hpow_diff] at hrec_n

end Transcendence

end Papers.arxiv_2012_11750
